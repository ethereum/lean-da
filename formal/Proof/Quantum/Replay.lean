module

public import Proof.Quantum.Event
public import Proof.Quantum.Sponge.Assembly.Collision

/-! # Replaying the classical verifier against the two capacity oracles -/

@[expose] public section

open Quantum Quantum.Sponge Common OracleComp OracleSpec

namespace leanDA.Proof.Quantum

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Fintype Z]
  (L : Layout X Z) (π : Equiv.Perm (X × Z))

def step := evalRoundM π (fun z ↦ pure (L.mask z)) readKQ readK'Q

def rounds (bs : List X) : OracleComp (spongeOSpec X Z) (X × Z) :=
  bs.foldlM (step L π) (0, 0)

def reads : QueryImpl HashSpec (OracleComp (spongeOSpec X Z)) := fun m ↦
  (fun s ↦ L.output s.1) <$> rounds L π (L.blocks m)

private theorem rounds_bound (bs : List X) (i : SpongePort) :
    IsQueryBoundP (rounds L π bs) (fun q ↦ q.port = i) bs.length := by
  suffices h : ∀ s, IsQueryBoundP (bs.foldlM (step L π) s) (fun q ↦ q.port = i) bs.length from h _
  induction bs with
  | nil => exact fun _ ↦ isQueryBoundP_pure _ _ _
  | cons b bs ih =>
    intro s
    have hb : IsQueryBoundP (step L π s b) (fun q ↦ q.port = i) 1 := by
      cases i <;> simp [step, evalRoundM, readKQ, readK'Q, SpongeQuery.port]
    rw [List.foldlM_cons]
    exact (isQueryBoundP_bind hb fun s' _ ↦ ih s').mono (by simp [Nat.add_comm])

variable (t : SpongeKeys X Z)

def held (D : Dbs X Z) (l : QueryLog (spongeOSpec X Z)) :=
  ∀ e ∈ l.map toSpongeRead, e.HeldBy D

private theorem held_append {D : Dbs X Z} {l r : QueryLog (spongeOSpec X Z)}
    (h : held D (l ++ r)) : held D l ∧ held D r := by
  unfold held at h
  rw [List.map_append] at h
  exact ⟨fun _ he ↦ h _ (List.mem_append_left _ he), fun _ he ↦ h _ (List.mem_append_right _ he)⟩

private theorem rounds_run (bs : List X) :
    let φ := spongePerm (L.mask, t.2) π
    let r := logRun (spongeAns t) (rounds L π bs)
    r.1 = absorb φ bs ∧ ∀ D, held D r.2 → IsTail π D (absorbTail φ bs) (absorb φ bs).2 := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ _ ↦ .nil⟩
  | append_singleton bs b ih =>
    have eq : rounds L π (bs ++ [b]) = rounds L π bs >>= fun s ↦ step L π s b := by
      simp [rounds, List.foldlM_append]
    let φ := spongePerm (L.mask, t.2) π
    let s := absorb φ bs
    let x := s.1 + b
    let p := π (x, s.2 + t.2.1 x)
    have hs : logRun (spongeAns t) (step L π s b) =
        (absorbStep φ s b, [⟨.k x, t.2.1 x⟩, ⟨.k' p.1, t.2.2 p.1⟩]) := by
      simp only [step, evalRoundM, readKQ, readK'Q, logRun_bind, logRun_query, logRun_pure]
      rfl
    dsimp only at ih ⊢
    rw [eq, logRun_bind, ih.1, hs, absorb_append_singleton, absorbTail_append_singleton]
    refine ⟨rfl, fun D h ↦ ?_⟩
    obtain ⟨hp, hr⟩ := held_append h
    have hk : D.k x = some (t.2.1 x) := hr (.k x (t.2.1 x)) (by simp [toSpongeRead])
    have hk' : D.k' p.1 = some (t.2.2 p.1) := hr (.k' p.1 (t.2.2 p.1)) (by simp [toSpongeRead])
    exact .snoc (ih.2 D hp) hk (show π (x, s.2 + t.2.1 x) = (p.1,p.2) from rfl) hk'

def answer (L : Layout X Z) (φ : Equiv.Perm (X × Z)) (m : List UInt8) : DigestBytes :=
  L.output (spongeHash φ (L.blocks m))

private theorem read_run (m : List UInt8) :
    let r := logRun (spongeAns t) (reads L π m)
    r.1 = answer L (spongePerm (L.mask, t.2) π) m ∧
      ∀ D, held D r.2 → recorded L π D m r.1 := by
  constructor
  · simp only [reads, logRun_map, (rounds_run L π t (L.blocks m)).1]
    rfl
  intro D h
  have eq := eq_logRun_of_isTranscript (spongeAns D.fill)
    (isTranscript_logRun (spongeAns t) (reads L π m)) (fill_consistent h)
  rw [eq] at h ⊢
  obtain ⟨he,ht⟩ := rounds_run L π D.fill (L.blocks m)
  simp only [reads, logRun_map, he] at h ⊢
  refine ⟨_,_,ht D h, ?_, ?_⟩ <;> unfold decode <;> rw [unwind_absorbTail]

variable {α : Type}

theorem replay_bound (v : OracleComp HashSpec α) {l : ℕ}
    (hc : ∀ {z}, IsTranscript v z → (z.2.map fun e ↦ (L.blocks e.1).length).sum ≤ l)
    (i : SpongePort) : IsQueryBoundP (simulateQ (reads L π) v) (fun q ↦ q.port = i) l := by
  induction v using OracleComp.inductionOn generalizing l with
  | pure a => simp
  | query_bind m k ih =>
    have h : ∀ d z, IsTranscript (k d) z →
        (L.blocks m).length + (z.2.map fun e ↦ (L.blocks e.1).length).sum ≤ l := by
      intro d z hz
      exact hc (z := (z.1, ⟨m,d⟩ :: z.2)) ((isTranscript_query_bind _ _ _).mpr ⟨d,z.2,rfl,hz⟩)
    have hl := h default _ (isTranscript_logRun (fun _ ↦ default) _)
    rw [simulateQ_bind, simulateQ_spec_query]
    have hm : IsQueryBoundP (reads L π m) (fun q ↦ q.port = i) (L.blocks m).length :=
      (isQueryBoundP_map_iff _ _ _).mpr (rounds_bound L π _ i)
    refine (isQueryBoundP_bind hm (m := l - (L.blocks m).length) fun d _ ↦ ih d ?_).mono ?_
    · intro z hz
      have := h d z hz
      omega
    · omega

theorem replay_run (v : OracleComp HashSpec α) :
    let r := logRun (spongeAns t) (simulateQ (reads L π) v)
    let w := logRun (answer L (spongePerm (L.mask, t.2) π)) v
    r.1 = w.1 ∧ ∀ D, held D r.2 → Covers (recorded L π D) w.2 := by
  induction v using OracleComp.inductionOn with
  | pure a => simp [logRun_pure, Covers]
  | query_bind m k ih =>
    obtain ⟨he,ht⟩ := read_run L π t m
    dsimp only at ih ⊢
    rw [simulateQ_bind, simulateQ_spec_query, logRun_bind, logRun_query_bind, he]
    refine ⟨(ih _).1, fun D h e he' ↦ ?_⟩
    obtain ⟨hp,hr⟩ := held_append h
    rcases List.mem_cons.mp he' with rfl | hmem
    · rw [← he]; exact ht D hp
    · exact (ih _).2 D hr e hmem

end leanDA.Proof.Quantum
