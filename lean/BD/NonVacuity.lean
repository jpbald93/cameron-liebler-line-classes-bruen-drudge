import BD.Theorem11
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Non-vacuity: the hypotheses of the field-model theorems are satisfiable (here `q = 3`). -/

open BD BD.FieldModel
open scoped LinearAlgebra.Projectivization

namespace BD.NonVacuity

local instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

noncomputable local instance instFtGF : Fintype (GaloisField 3 2) := Fintype.ofFinite _

noncomputable local instance instDecGF : DecidableEq (GaloisField 3 2) := Classical.decEq _

theorem card_L : Fintype.card (GaloisField 3 2) = Fintype.card (ZMod 3) ^ 2 := by
  rw [ZMod.card, ← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 2 (by norm_num)

theorem ringChar_three : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

theorem exists_data : ∃ (e : GaloisField 3 2) (a : GaloisField 3 2 →ₗ[ZMod 3] ZMod 3),
    ¬ IsSquare e ∧ a ≠ 0 := by
  have hL2 : ringChar (GaloisField 3 2) ≠ 2 := ringChar_L_ne_two ringChar_three card_L
  obtain ⟨e, he⟩ := FiniteField.exists_nonsquare hL2
  obtain ⟨a, ha⟩ : ∃ a : Module.Dual (ZMod 3) (GaloisField 3 2), a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := (Module.forall_dual_apply_eq_zero_iff (ZMod 3) (1 : GaloisField 3 2)).mp
      (fun φ => by rw [hcon φ]; rfl)
    exact one_ne_zero this
  exact ⟨e, a, he, ha⟩

/-- **Non-vacuity of the main field-model theorem** (`q = 3`): there is a direction and a sign for
which `bd_satisfies_theorem11` applies, giving a `C₀`-invariant Cameron–Liebler class of `PG(3,3)`
with parameter `5`. -/
theorem bd_PG33 : ∃ (e : GaloisField 3 2) (a : GaloisField 3 2 →ₗ[ZMod 3] ZMod 3) (_ : ¬ IsSquare e)
    (_ : a ≠ 0), IsCLClass (bdSet (phiA e a) 1) ∧
      ∑ P : ℙ (ZMod 3) (GaloisField 3 2 × GaloisField 3 2), bdWeight (phiA e a) 1 P = 5 := by
  obtain ⟨e, a, he, ha⟩ := exists_data
  obtain ⟨h1, -, -, -, h5⟩ :=
    bd_satisfies_theorem11 ringChar_three card_L e he a ha 1 (Or.inl rfl)
  refine ⟨e, a, he, ha, h1, ?_⟩
  rw [h5, ZMod.card]; norm_num

end BD.NonVacuity
