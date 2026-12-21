module

public import Proof.CommittedSoundness.Defs
public import VCVio.CryptoFoundations.ReplayFork

@[expose] public section

/-!
# The committed soundness game, ready to fork

The random oracle's entropy is exposed through one counted challenge oracle `Unit →ₒ L` that the
replay fork can rewind (after fv-pq-da, `CommittedSoundness/Fork.lean`, and VCVio's
`FiatShamir.Fork.runTrace`). Coins are forwarded; a random-oracle query hits the cache, or misses,
queries the challenge oracle, caches its answer and appends the commitment to a miss log. The run
queries the oracle once more on the adversary's commitment, so its challenge is cached and its
first miss is in the log. The fork point is the position of that first miss, when the run wins.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type}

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

theorem roImpl_run_hit [DecidableEq Com] {com : Com} {cache : (Com →ₒ L).QueryCache}
    {log : List Com} {v : L} (h : cache com = some v) :
    (roImpl Com L com).run (cache, log) = pure (v, cache, log) := by
  simp [roImpl, StateT.run_bind, StateT.run_get, h]

theorem roImpl_run_miss [DecidableEq Com] {com : Com} {cache : (Com →ₒ L).QueryCache}
    {log : List Com} (h : cache com = none) :
    (roImpl Com L com).run (cache, log) =
      (query (spec := wrappedSpec L) (Sum.inr ()) : OracleComp (wrappedSpec L) L) >>=
        fun v ↦ pure (v, cache.cacheQuery com v, log ++ [com]) := by
  simp only [roImpl, StateT.run_bind, StateT.run_get, pure_bind, h, StateT.run_set,
    bind_assoc, StateT.run_monadLift]
  rfl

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

variable (code : Set Vec) [DecidablePred (· ∈ code)] [DecidableEq Com]
  (commit : Vec → Com) (checker : CodeChecker Vec L)

/-- The run through the caching simulator, recorded. -/
def runTrace (adversary : Adversary Com L Vec) : OracleComp (wrappedSpec L) (Trace Com L Vec) := do
  let (out, st) ← StateT.run
    (simulateQ (unifForward Com L + roImpl Com L) (withChallenge adversary)) (∅, [])
  pure { com := out.1, vec := out.2.1, chal := out.2.2, roCache := st.1, queryLog := st.2,
         win := winOn code commit checker out }

variable {code commit checker}

/-- The fork point: the position of the first miss on the commitment, when the run wins and the
position is within the budget `Q`. -/
def forkPoint (Q : ℕ) (trace : Trace Com L Vec) : Option (Fin (Q + 1)) :=
  if trace.win then
    if trace.com ∈ trace.queryLog then
      let idx := trace.queryLog.findIdx (· == trace.com)
      if hidx : idx < Q + 1 then some ⟨idx, hidx⟩ else none
    else none
  else none

theorem win_of_forkPoint_eq_some {Q : ℕ} {trace : Trace Com L Vec} {s : Fin (Q + 1)}
    (hs : forkPoint Q trace = some s) : trace.win = true := by
  simp_all [forkPoint]

theorem com_mem_queryLog_of_forkPoint_eq_some {Q : ℕ} {trace : Trace Com L Vec}
    {s : Fin (Q + 1)} (hs : forkPoint Q trace = some s) : trace.com ∈ trace.queryLog := by
  simp_all [forkPoint]

theorem forkPoint_getElem?_eq_some_com {Q : ℕ} {trace : Trace Com L Vec} {s : Fin (Q + 1)}
    (hs : forkPoint Q trace = some s) : trace.queryLog[(s : ℕ)]? = some trace.com := by
  grind [forkPoint]

/-! ## Query bounds -/

/-- At most `Q` random-oracle queries; coins are free. -/
def HashQueryBound {α : Type} (oa : OracleComp (unifSpec + (Com →ₒ L)) α) (Q : ℕ) : Prop :=
  OracleComp.IsQueryBoundP oa (· matches .inr _) Q

@[simp]
theorem hashQueryBound_query_bind_iff {α : Type} (t : (unifSpec + (Com →ₒ L)).Domain)
    (oa : (unifSpec + (Com →ₒ L)).Range t → OracleComp (unifSpec + (Com →ₒ L)) α) (Q : ℕ) :
    HashQueryBound (liftM ((unifSpec + (Com →ₒ L)).query t) >>= oa) Q ↔
      (match t with
      | .inl _ => True
      | .inr _ => 0 < Q) ∧
      ∀ u, HashQueryBound (oa u) (match t with
        | .inl _ => Q
        | .inr _ => Q - 1) := by
  simp only [HashQueryBound, OracleComp.isQueryBoundP_query_bind_iff]
  cases t <;> simp

/-- With at most `Q` random-oracle queries, the miss log grows by at most `Q`. -/
theorem queryLog_length_le_of_hashQueryBound {α : Type}
    {oa : OracleComp (unifSpec + (Com →ₒ L)) α} {Q : ℕ}
    (hQ : HashQueryBound oa Q) (st : SimState Com L) {z : α × SimState Com L}
    (hz : z ∈ support ((simulateQ (unifForward Com L + roImpl Com L) oa).run st)) :
    z.2.2.length ≤ st.2.length + Q := by
  induction oa using OracleComp.inductionOn generalizing Q st z with
  | pure x =>
      obtain rfl : z = (x, st) := by
        simpa [simulateQ_pure, StateT.run_pure, support_pure] using hz
      simp
  | query_bind t mx ih =>
      rw [hashQueryBound_query_bind_iff] at hQ
      rw [simulateQ_query_bind, StateT.run_bind, support_bind] at hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨us, hus, hz'⟩ := hz
      cases t with
      | inl i =>
          rcases st with ⟨cache, log⟩
          obtain ⟨u, rfl⟩ : us ∈ Set.range (fun u ↦ (u, cache, log)) := by
            simpa [QueryImpl.add_apply_inl, unifForward, support_map] using hus
          simpa using ih u (hQ.2 u) (cache, log) hz'
      | inr com =>
          rcases st with ⟨cache, log⟩
          cases hcache : cache com with
          | some v =>
              simp [QueryImpl.add_apply_inr, roImpl, StateT.run_bind, StateT.run_get,
                hcache] at hus
              subst hus
              have hrec : z.2.2.length ≤ log.length + (Q - 1) := by
                simpa using ih v (hQ.2 v) (cache, log) hz'
              exact le_trans hrec (Nat.add_le_add_left (Nat.sub_le _ _) _)
          | none =>
              simp [QueryImpl.add_apply_inr, roImpl, StateT.run_bind, StateT.run_get,
                hcache, StateT.run_set] at hus
              obtain ⟨u, rfl⟩ := hus
              have hrec : z.2.2.length ≤ (log ++ [com]).length + (Q - 1) := by
                simpa using
                  ih u (hQ.2 u) ((cache.cacheQuery com u : (Com →ₒ L).QueryCache),
                    log ++ [com]) hz'
              have hQpos : 0 < Q := hQ.1
              simp only [List.length_append, List.length_singleton] at hrec ⊢
              omega

end LeanDa.CommittedSoundness

end
