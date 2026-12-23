module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.CryptoFoundations.ReplayFork

@[expose] public section

/-!
# The committed soundness game and its collision reduction

The game that isolates the core of code binding (after fv-pq-da, `CommittedSoundness/Defs.lean`).
A vector commits deterministically (`commit`); a code checker tests a vector against check
randomness (`CodeChecker`). The adversary (`Adversary`) queries coins and a random oracle `H` from
commitments to check randomness, and returns a commitment `com` and a vector `c`; it wins if `c` is
outside the code, passes the check on `H(com)`, and commits to `com` (`winOn`, `withChallenge`).

The collision reduction (`forkCollisionReduction`) rewinds the adversary at its query of `com`
(after fv-pq-da, `CommittedSoundness/Fork.lean`, and VCVio's `FiatShamir.Fork.runTrace`). The
random oracle's entropy is exposed through one counted challenge oracle `Unit →ₒ L` that the replay
fork can rewind: coins are forwarded; a random-oracle query hits the cache, or misses, queries the
challenge oracle, caches its answer and appends the commitment to a miss log (`roImpl`). The run
queries the oracle once more on the adversary's commitment, so its challenge is cached and its first
miss is in the log (`runTrace`). The fork point is the position of that first miss, when the run
wins (`forkPoint`). The game and its forking bound are in `Proof/CommittedSoundness/`.
-/

open OracleComp OracleSpec

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type}

/-! ## The game's parts -/

/-- A code checker for vectors of type `Vec` with check randomness `L`. -/
structure CodeChecker (Vec L : Type) where
  /-- The check of a vector on randomness `l`. -/
  check : L → Vec → Bool

/-- A committed soundness adversary: it queries coins and the random oracle, and returns a
commitment and a vector. -/
abbrev Adversary (Com L Vec : Type) := OracleComp (unifSpec + (Com →ₒ L)) (Com × Vec)

/-- The winning condition on a commitment, a vector and the check randomness of the commitment. -/
def winOn (code : Set Vec) [DecidablePred (· ∈ code)] [DecidableEq Com] (commit : Vec → Com)
    (checker : CodeChecker Vec L) (out : Com × Vec × L) : Bool :=
  decide (out.2.1 ∉ code) && checker.check out.2.2 out.2.1 && decide (commit out.2.1 = out.1)

/-- The adversary, then the random oracle's answer on its commitment. -/
def withChallenge [DecidableEq Com] (adversary : Adversary Com L Vec) :
    OracleComp (unifSpec + (Com →ₒ L)) (Com × Vec × L) := do
  let (com, c) ← adversary
  let l ← (Com →ₒ L).query com
  return (com, c, l)

/-! ## The run, ready to fork -/

/-- Coins and one counted challenge oracle. -/
abbrev wrappedSpec (L : Type) : OracleSpec (ℕ ⊕ Unit) := unifSpec + (Unit →ₒ L)

/-- The simulator's state: the random oracle's cache and the list of cache misses. -/
abbrev SimState (Com L : Type) : Type := (Com →ₒ L).QueryCache × List Com

/-- Coins forwarded. -/
def unifForward (Com L : Type) :
    QueryImpl unifSpec (StateT (SimState Com L) (OracleComp (wrappedSpec L))) :=
  fun i ↦ (wrappedSpec L).query (Sum.inl i)

/-- The caching random oracle: a hit returns the cached answer; a miss queries the challenge
oracle, caches the answer and logs the commitment. -/
def roImpl (Com L : Type) [DecidableEq Com] :
    QueryImpl (Com →ₒ L) (StateT (SimState Com L) (OracleComp (wrappedSpec L))) :=
  fun com ↦ do
    let (cache, log) ← get
    match cache com with
    | some v => pure v
    | none =>
        let v ← (wrappedSpec L).query (Sum.inr ())
        set (cache.cacheQuery com v, log ++ [com])
        pure v

/-- The record of one run. -/
structure Trace (Com L Vec : Type) where
  /-- The adversary's commitment. -/
  com : Com
  /-- The adversary's vector. -/
  vec : Vec
  /-- The challenge of the commitment. -/
  chal : L
  /-- The final cache. -/
  roCache : (Com →ₒ L).QueryCache
  /-- The cache misses, oldest first. -/
  queryLog : List Com
  /-- Whether the run wins. -/
  win : Bool

section Run

variable (code : Set Vec) [DecidablePred (· ∈ code)] [DecidableEq Com]
  (commit : Vec → Com) (checker : CodeChecker Vec L)

/-- The run through the caching simulator, recorded. -/
def runTrace (adversary : Adversary Com L Vec) : OracleComp (wrappedSpec L) (Trace Com L Vec) := do
  let (out, st) ← StateT.run
    (simulateQ (unifForward Com L + roImpl Com L) (withChallenge adversary)) (∅, [])
  pure { com := out.1, vec := out.2.1, chal := out.2.2, roCache := st.1, queryLog := st.2,
         win := winOn code commit checker out }

end Run

/-- The fork point: the position of the first miss on the commitment, when the run wins and the
position is within the budget `Q`. -/
def forkPoint [DecidableEq Com] (Q : ℕ) (trace : Trace Com L Vec) : Option (Fin (Q + 1)) :=
  if trace.win then
    if trace.com ∈ trace.queryLog then
      let idx := trace.queryLog.findIdx (· == trace.com)
      if hidx : idx < Q + 1 then some ⟨idx, hidx⟩ else none
    else none
  else none

/-! ## The collision reduction -/

/-- **The collision reduction.** Fork the recorded run `runTrace` at the fork point (VCVio's replay
fork `contextFork`, which resamples the challenge of the fork point's query) and return the
vectors of the two runs; if the fork fails, return a pair of equal vectors, which is not a
collision. Coins and the challenge oracle are answered by uniform sampling. -/
noncomputable def forkCollisionReduction [DecidableEq Com] [DecidableEq L] [SampleableType L]
    [Inhabited Vec] (code : Set Vec) [DecidablePred (· ∈ code)] (commit : Vec → Com)
    (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec) (Q : ℕ) :
    ProbComp (Vec × Vec) :=
  simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ L)))
    ((fun r ↦ match r with
      | some (x₁, x₂) => (x₁.vec, x₂.vec)
      | none => (default, default)) <$>
      contextFork (runTrace code commit checker adversary)
        (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
        (forkPoint Q))

end LeanDa.CommittedSoundness

end
