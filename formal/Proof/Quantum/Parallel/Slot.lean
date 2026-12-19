module

public import Proof.Quantum.Parallel.Twist
public import Proof.Quantum.PermutationRuntime
public import VCVio.Quantum.Comp.TotalQueryBound

/-! A coherent choice of direction using four scalar permutation queries. -/

public section

namespace leanDA.Proof.Quantum.Parallel

open _root_.Quantum QuantumRuntime IPFunctor

abbrev Scalar := qrpmSpec State
abbrev Wire := Bool × State × State
abbrev Block (A : QReg) := QComp Scalar A A Unit

variable {A E : QReg} {φ : Equiv.Perm State}

/-- The block acts by a basis permutation, and `f` describes its action in layout `ℓ`.
The equality of instruments includes inputs entangled with the rest of the register. -/
@[expose]
def Implements {T : Type} (φ : Equiv.Perm State) (x : Block A) (ℓ : A ≃ T) (f : T → T) : Prop :=
  ∃ p : Equiv.Perm A,
    (permutationRuntime φ).run₂ .instruments x = (SubInstrument.relabel p).frame (permutationRuntime φ).D ∧
    ∀ a, ℓ (p a) = f (ℓ a)

theorem Implements.seq {T : Type} {ℓ : A ≃ T} {x y : Block A} {f g : T → T}
    (hx : Implements φ x ℓ f) (hy : Implements φ y ℓ g) :
    Implements φ (x.bind fun _ ↦ y) ℓ (fun t ↦ g (f t)) := by
  obtain ⟨p, hp, ep⟩ := hx
  obtain ⟨q, hq, eq⟩ := hy
  refine ⟨p.trans q, ?_, fun a ↦ by rw [Equiv.trans_apply, eq, ep]⟩
  rw [run₂_bind, hp, hq, ← SubInstrument.frame_bind, SubInstrument.relabel_bind_relabel]

private def port (inv : Bool) : PermutationPort := if inv then .inverse else .forward

private def answer (φ : Equiv.Perm State) (inv : Bool) : Equiv.Perm State :=
  if inv then φ.symm else φ

private theorem run_call {X : Type} [Fintype X] [DecidableEq X]
    (R : QuantumRuntime (qrpmSpec X)) (i : PermutationPort) (p : Equiv.Perm (X × X))
    (h : R.step i = (SubInstrument.relabel p).frame R.D)
    (E : QReg) (a : A ≃ (X × X) × E) :
    R.run₂ .instruments ((QuantumComp₂.query (spec := qrpmSpec X) i E a).bind fun _ ↦
      QComp.act (B := A) (SubInstrument.relabel a.symm)) =
        (SubInstrument.relabel ((a.trans (p.prodCongr (Equiv.refl E))).trans a.symm)).frame R.D := by
  rw [run₂_query_bind, queryStep, h]
  simp only [run₂_act, SubInstrument.frame_relabel, SubInstrument.bind_assoc,
    SubInstrument.bind_pure, SubInstrument.pure_bind, SubInstrument.relabel_bind_relabel]
  exact congrArg SubInstrument.relabel (Equiv.ext fun _ ↦ rfl)

variable (ℓ : A ≃ Wire × E)

/-- Expose a single wire's query and encoded answer. Both the direction bit and the
remaining wires stay in the frame. -/
private def exposeWire (e : Bool → Equiv.Perm State) : A ≃ (State × State) × Bool × E :=
  ℓ.trans {
    toFun := fun ((b,x,y),z) ↦ ((x, e b y),b,z)
    invFun := fun ((x,y),b,z) ↦ ((b,x,(e b).symm y),z)
    left_inv := by rintro ⟨⟨b,x,y⟩,z⟩; simp
    right_inv := by rintro ⟨⟨x,y⟩,b,z⟩; simp }

private noncomputable def one (inv : Bool) (e : Bool → Equiv.Perm State) : Block A :=
  (QuantumComp₂.query (spec := Scalar) (port inv) (QReg.of (Bool × E)) (exposeWire ℓ e)).bind
    fun _ ↦ QComp.act (SubInstrument.relabel (exposeWire ℓ e).symm)

private theorem one_bound (inv : Bool) (e : Bool → Equiv.Perm State) :
    QuantumComp.IsTotalQueryBound (one ℓ inv e) 1 :=
  ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩

private theorem one_correct (φ : Equiv.Perm State) (inv : Bool) (e : Bool → Equiv.Perm State) :
    Implements φ (one ℓ inv e) ℓ fun ((b,x,y),z) ↦
      ((b,x,(e b).symm (e b y + answer φ inv x)),z) := by
  let a := exposeWire ℓ e
  let p := ((oracleEquiv (answer φ inv)).prodCongr (Equiv.refl (Bool × E)))
  refine ⟨(a.trans p).trans a.symm, ?_, ?_⟩
  · exact run_call (permutationRuntime φ) (port inv) (oracleEquiv (answer φ inv))
      (by cases inv <;> rfl) (QReg.of (Bool × E)) a
  · intro t
    simp only [a, exposeWire, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl

private noncomputable def two (inv : Bool) : Block A :=
  (one ℓ inv fun b ↦ twist (b == inv)).bind fun _ ↦ one ℓ inv fun b ↦ (twist (b == inv)).symm

private theorem two_bound (inv : Bool) : QuantumComp.IsTotalQueryBound (two ℓ inv) 2 :=
  FreeM₂.isChargeBound_bind (one_bound ℓ inv _) fun _ ↦ one_bound ℓ inv _

private theorem two_correct (φ : Equiv.Perm State) (inv : Bool) :
    Implements φ (two ℓ inv) ℓ fun ((b,x,y),z) ↦
      ((b,x,if b == inv then y + answer φ inv x else y),z) := by
  obtain ⟨p, hp, ep⟩ := (one_correct ℓ φ inv fun b ↦ twist (b == inv)).seq
    (one_correct ℓ φ inv fun b ↦ (twist (b == inv)).symm)
  refine ⟨p, hp, fun t ↦ (ep t).trans ?_⟩
  rcases ℓ t with ⟨⟨b,x,y⟩,z⟩
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (twist_pair (b == inv) y (answer φ inv x)))) rfl

/-- Both directions are called unconditionally. Only the selected one has a net effect. -/
noncomputable def slot (ℓ : A ≃ Wire × E) : Block A :=
  (two ℓ false).bind fun _ ↦ two ℓ true

theorem slot_bound : QuantumComp.IsTotalQueryBound (slot ℓ) 4 :=
  FreeM₂.isChargeBound_bind (two_bound ℓ false) fun _ ↦ two_bound ℓ true

theorem slot_correct (φ : Equiv.Perm State) :
    Implements φ (slot ℓ) ℓ fun ((b,x,y),z) ↦ ((b,x,y + (if b then φ.symm x else φ x)),z) := by
  obtain ⟨p, hp, ep⟩ := (two_correct ℓ φ false).seq (two_correct ℓ φ true)
  refine ⟨p, hp, fun t ↦ (ep t).trans ?_⟩
  rcases ℓ t with ⟨⟨_ | _,x,y⟩,z⟩ <;> rfl

end leanDA.Proof.Quantum.Parallel
