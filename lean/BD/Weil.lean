import BD.Lemma63
import BD.Theorem11

/-!
# From (P6) to the three-character bound

`weil3_of_weilBoundSplit`: Weil's bound in the form (P6) of the paper (`WeilBoundSplit`: a character
`θ` of order `m > 1` and a split polynomial `f` that is not `c · g^m`) implies the bound `Weil3` for
`∑_z χ₁(z − r₁) χ₂(z − r₂) χ₃(z − r₃)` used in Lemma 6.2: take `θ` of order `|L| − 1`, so that
`χᵢ = θ^{jᵢ}` with `0 < jᵢ < |L| − 1`, and `f = ∏ (X − rᵢ)^{jᵢ}`, which has three distinct roots and
is not `c · g^m` because the multiplicity `j₁` of `r₁` is not divisible by `m`.
-/

open Finset Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A character of order `|K| − 1` generates the group of characters. -/
theorem exists_generator :
    ∃ θ : MulChar K ℂ, orderOf θ = Fintype.card Kˣ ∧ ∀ χ : MulChar K ℂ,
      ∃ j : ℕ, j < Fintype.card Kˣ ∧ χ = θ ^ j := by
  have hm : 0 < Fintype.card Kˣ := Fintype.card_pos
  obtain ⟨θ, hθ⟩ := MulChar.exists_mulChar_orderOf_eq_card_units K
    (Complex.isPrimitiveRoot_exp (Fintype.card Kˣ) hm.ne')
  refine ⟨θ, hθ, fun χ => ?_⟩
  let f : Fin (Fintype.card Kˣ) → MulChar K ℂ := fun j => θ ^ (j : ℕ)
  have hinj : Function.Injective f := by
    intro i j h
    have := pow_injOn_Iio_orderOf (x := θ) (by rw [hθ]; exact i.2) (by rw [hθ]; exact j.2) h
    exact Fin.ext this
  have hcard : Fintype.card (Fin (Fintype.card Kˣ)) = Fintype.card (MulChar K ℂ) := by
    rw [Fintype.card_fin]
    have := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact this.symm
  obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 χ
  exact ⟨j, j.2, hj.symm⟩

/-- `∏ (X − rᵢ)^{jᵢ}` for three roots. -/
noncomputable def poly3 (r1 r2 r3 : K) (j1 j2 j3 : ℕ) : K[X] :=
  (X - C r1) ^ j1 * (X - C r2) ^ j2 * (X - C r3) ^ j3

theorem poly3_ne_zero (r1 r2 r3 : K) (j1 j2 j3 : ℕ) : poly3 r1 r2 r3 j1 j2 j3 ≠ 0 := by
  simp only [poly3]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))
    (pow_ne_zero _ (X_sub_C_ne_zero _))

theorem poly3_roots (r1 r2 r3 : K) (j1 j2 j3 : ℕ) :
    (poly3 r1 r2 r3 j1 j2 j3).roots = j1 • {r1} + j2 • {r2} + j3 • {r3} := by
  have h12 : (X - C r1) ^ j1 * (X - C r2) ^ j2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  simp only [poly3]
  rw [roots_mul (poly3_ne_zero r1 r2 r3 j1 j2 j3), roots_mul h12, roots_pow, roots_pow, roots_pow,
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]

theorem weil3_of_weilBoundSplit (hW : WeilBoundSplit K) : Weil3 K := by
  intro χ1 χ2 χ3 r1 r2 r3 h1 h2 h3 h12 h13 h23
  obtain ⟨θ, hθ, hgen⟩ := exists_generator (K := K)
  set m := Fintype.card Kˣ with hmdef
  obtain ⟨j1, hj1, rfl⟩ := hgen χ1
  obtain ⟨j2, hj2, rfl⟩ := hgen χ2
  obtain ⟨j3, hj3, rfl⟩ := hgen χ3
  have hj1' : j1 ≠ 0 := by rintro rfl; exact h1 (pow_zero θ)
  have hj2' : j2 ≠ 0 := by rintro rfl; exact h2 (pow_zero θ)
  have hj3' : j3 ≠ 0 := by rintro rfl; exact h3 (pow_zero θ)
  have hm1 : 1 < m := by omega
  set f := poly3 r1 r2 r3 j1 j2 j3 with hf
  have hf0 : f ≠ 0 := poly3_ne_zero r1 r2 r3 j1 j2 j3
  have hsplit : f.Splits (RingHom.id K) := by
    simp only [hf, poly3]
    exact splits_mul _ (splits_mul _ (splits_pow _ (splits_X_sub_C _) _)
      (splits_pow _ (splits_X_sub_C _) _)) (splits_pow _ (splits_X_sub_C _) _)
  have hnot : ¬ ∃ (c : K) (g : K[X]), f = C c * g ^ m := by
    rintro ⟨c, g, hcg⟩
    have hc : c ≠ 0 := by rintro rfl; apply hf0; rw [hcg, C_0, zero_mul]
    have hcount := congrArg (fun p : K[X] => Multiset.count r1 p.roots) hcg
    simp only at hcount
    rw [roots_C_mul _ hc, roots_pow, Multiset.count_nsmul, hf, poly3_roots] at hcount
    simp [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton, h12, h13] at hcount
    have : m ∣ j1 := ⟨_, hcount⟩
    exact hj1' (Nat.eq_zero_of_dvd_of_lt this hj1)
  have hb := hW θ m hm1 hθ f hf0 hsplit hnot
  have hroots : f.roots.toFinset = {r1, r2, r3} := by
    rw [hf, poly3_roots]
    ext x
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton,
      mem_insert, mem_singleton, ne_eq, hj1', hj2', hj3', not_false_eq_true, true_and]
    tauto
  have hcard3 : ({r1, r2, r3} : Finset K).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  rw [hroots, hcard3] at hb
  have heval : ∀ z : K, θ (f.eval z) = (θ ^ j1) (z - r1) * (θ ^ j2) (z - r2) * (θ ^ j3) (z - r3) := by
    intro z
    simp only [hf, poly3, eval_mul, eval_pow, eval_sub, eval_X, eval_C, map_mul, map_pow,
      MulChar.pow_apply' θ hj1', MulChar.pow_apply' θ hj2', MulChar.pow_apply' θ hj3']
  simp only [heval] at hb
  calc _ ≤ ((3 : ℕ) - 1 : ℝ) * Real.sqrt (Fintype.card K) := hb
    _ = 2 * Real.sqrt (Fintype.card K) := by norm_num

end BD.FieldModel
