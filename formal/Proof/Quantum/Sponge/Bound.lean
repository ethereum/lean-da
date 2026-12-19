module

public import Proof.Quantum.Sponge.Combinatorics
public import Proof.Quantum.Sponge.Oracle

@[expose] public section

namespace Quantum.Sponge

variable {X Z : Type} {π : Equiv.Perm (X × Z)}

/-- The empty databases: only the empty tail, no intermediate pair, no `h` cell. -/
def emptyDbs : Dbs X Z := ⟨Database.empty, Database.empty, Database.empty⟩

theorem isTail_emptyDbs [AddCommGroup Z] {t : List X} {z : Z} (h : IsTail π emptyDbs t z) :
    t = [] ∧ z = 0 := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ ha => exact absurd ha (by simp [emptyDbs, Database.empty])

theorem good_emptyDbs [AddCommGroup Z] : Good π (emptyDbs : Dbs X Z) := by
  refine ⟨fun z t t' h h' ↦ (isTail_emptyDbs h).1.trans (isTail_emptyDbs h').1.symm, ?_⟩
  rintro s ⟨xp, zp, a, -, ha, -⟩
  exact absurd ha (by simp [emptyDbs, Database.empty])

end Quantum.Sponge

end
