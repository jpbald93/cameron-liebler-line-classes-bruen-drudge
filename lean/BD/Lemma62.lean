import BD.Lines
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt

/-!
# Lemma 6.2: a character sum over the lines `Y(1, z)`

`L ⊃ F` with `|L| = q²`, `q` odd.  For a complex multiplicative character `ψ` of `L` which is trivial
on `F*` with `ψ² ≠ 1`, put `S(z) = ∑_{α ∈ L} ψ(α² + α^{2q} z)` (`Ssum`; for `α ≠ 0` this is
`ψ(α)² ψ(1 + γ² z)` with `γ = α^{q−1} ∈ U`, i.e. `(q − 1)` times the sum of the paper).  Then
(`lemma62`) `S(z) ≠ 0` for some non-square `z`.

The proof computes `T = ∑_z (1 − η_L(z)) |S(z)|² = ∑_{α,β} I(α,β)`: for the pairs with
`α² β^{2q} = β² α^{2q}` the inner sum is `q²` (`inner_eq`), and for the others its real part is at
least `−(2q + 1)` (`inner_ne_re`), by the Möbius substitution (`sum_mulChar_ratio`) and Weil's bound
for a product of three characters (`Weil3`, an instance of (P6), **assumed**).  At least `2(q − 1)` of
the `β` pair with each `α` (`card_eq_pairs`), so `Re T > 0`; if `S` vanished on the non-squares,
`T = |S(0)|² = 0`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- (P6) for three distinct linear factors and three non-trivial characters:
`|∑_z χ₁(z − r₁) χ₂(z − r₂) χ₃(z − r₃)| ≤ 2 √|L|` — **a hypothesis** (Weil's bound). -/
def Weil3 (L : Type*) [Field L] [Fintype L] : Prop :=
  ∀ (χ1 χ2 χ3 : MulChar L ℂ) (r1 r2 r3 : L), χ1 ≠ 1 → χ2 ≠ 1 → χ3 ≠ 1 →
    r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      ‖∑ z : L, χ1 (z - r1) * χ2 (z - r2) * χ3 (z - r3)‖ ≤ 2 * Real.sqrt (Fintype.card L)

/-! ### Generalities on characters -/

theorem mulChar_norm_le_one (ψ : MulChar L ℂ) (x : L) : ‖ψ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero]; simp
  · have hn : Fintype.card L - 1 ≠ 0 := by have := Fintype.one_lt_card (α := L); omega
    have h1 : ψ x ^ (Fintype.card L - 1) = 1 := by
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one h1 hn]

theorem mulChar_mul_inv (ψ : MulChar L ℂ) (x : L) (hx : x ≠ 0) : ψ x * ψ⁻¹ x = 1 := by
  rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hx, map_one]

/-- Elements fixed by the Frobenius of `L/F` lie in `F`. -/
theorem fixed_mem_F (y : L)
    (hy : y ^ Fintype.card F = y) : ∃ f : F, algebraMap F L f = y := by
  classical
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  set S := univ.filter (fun x : L => x ^ Fintype.card F = x)
  set R := univ.image (algebraMap F L)
  have hRS : R ⊆ S := by
    intro x hx
    obtain ⟨f, -, rfl⟩ := mem_image.mp hx
    simp only [S, mem_filter, mem_univ, true_and, algebraMap_pow_q]
  have hRc : R.card = Fintype.card F := by
    rw [card_image_of_injective _ (algebraMap F L).injective, card_univ]
  have hSc : S.card ≤ Fintype.card F := by
    have hp := FiniteField.X_pow_card_sub_X_ne_zero L hq1
    have hsub : S ⊆ (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial L).roots.toFinset := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and] at hx
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hp, hx]
    calc S.card ≤ _ := card_le_card hsub
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = _ := FiniteField.X_pow_card_sub_X_natDegree_eq L hq1
  have hRS' : R = S := eq_of_subset_of_card_le hRS (by omega)
  have : y ∈ S := by simp [S, hy]
  rw [← hRS'] at this
  obtain ⟨f, -, hf⟩ := mem_image.mp this
  exact ⟨f, hf⟩

variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)

local notation "qq" => Fintype.card F

/-- `η_L` as a complex character. -/
noncomputable def etaC (L : Type*) [Field L] [Fintype L] [DecidableEq L] : MulChar L ℂ :=
  (quadraticChar L).ringHomComp (Int.castRingHom ℂ)

theorem etaC_apply (x : L) : etaC L x = (quadraticChar L x : ℂ) := by
  simp [etaC, MulChar.ringHomComp_apply]

include hF hL in
theorem ringChar_L_ne_two' : ringChar L ≠ 2 := ringChar_L_ne_two hF hL

include hF hL in
theorem etaC_ne_one : etaC L ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (ringChar_L_ne_two hF hL)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx ⟨0, by ring⟩
  have h1 := congrArg (fun χ : MulChar L ℂ => χ x) h
  simp only [etaC_apply, quadraticChar_neg_one_iff_not_isSquare.mpr hx] at h1
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)] at h1
  norm_num at h1

/-- `S(z) = ∑_α ψ(α² + α^{2q} z)`. -/
noncomputable def Ssum (ψ : MulChar L ℂ) (z : L) : ℂ :=
  ∑ α : L, ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)

/-- **The Möbius substitution.**  For `ψ ≠ 1` and `c₁ ≠ c₂`: `∑_z ψ(z + c₁) ψ⁻¹(z + c₂) = −1`. -/
theorem sum_mulChar_ratio (ψ : MulChar L ℂ) (hψ : ψ ≠ 1) (c1 c2 : L) (h : c1 ≠ c2) :
    ∑ z : L, ψ (z + c1) * ψ⁻¹ (z + c2) = -1 := by
  set d := c1 - c2 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr h
  have h1 : ∑ z : L, ψ (z + c1) * ψ⁻¹ (z + c2) = ∑ u : L, ψ (u + d) * ψ⁻¹ u :=
    Fintype.sum_equiv (Equiv.addRight c2) _ _ (fun z => by simp only [Equiv.coe_addRight, hd]; ring_nf)
  have h2 : ∀ u : L, ψ (u + d) * ψ⁻¹ u = ψ (1 + d * u⁻¹) - if u = 0 then 1 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [MulChar.map_zero]
    · rw [if_neg hu, sub_zero, MulChar.inv_apply', ← map_mul]
      congr 1; field_simp
  rw [h1, Finset.sum_congr rfl (fun u _ => h2 u), sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
  have h3 : ∑ u : L, ψ (1 + d * u⁻¹) = ∑ w : L, ψ (1 + w) := by
    refine Fintype.sum_bijective (fun u => d * u⁻¹) ?_ _ _ (fun u => rfl)
    constructor
    · intro u v huv
      simp only at huv
      have := mul_left_cancel₀ hd0 huv
      exact inv_injective this
    · intro w
      exact ⟨d * w⁻¹, by simp only; rw [mul_inv, inv_inv]; field_simp⟩
  have h4 : ∑ w : L, ψ (1 + w) = ∑ y : L, ψ y :=
    Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun w => rfl)
  rw [h3, h4, MulChar.sum_eq_zero_of_ne_one hψ]; ring

include hF hL in
/-- **The diagonal pairs.**  For `α, β ≠ 0` with `α² β^{2q} = β² α^{2q}`:
`∑_z (1 − η(z)) ψ(α² + α^{2q} z) ψ⁻¹(β² + β^{2q} z) = q²`. -/
theorem inner_eq (ψ : MulChar L ℂ) (hψF : ∀ f : F, f ≠ 0 → ψ (algebraMap F L f) = 1)
    (α β : L) (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : α ^ 2 * (β ^ Fintype.card F) ^ 2 = β ^ 2 * (α ^ Fintype.card F) ^ 2) :
    ∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z)) = (Fintype.card F : ℂ) ^ 2 := by
  set q := Fintype.card F with hq
  set A := (α ^ q) ^ 2 with hAdef
  set B := (β ^ q) ^ 2 with hBdef
  have hA : A ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hα)
  have hB : B ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hβ)
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero _ hβ
  -- `ψ(A/B) = 1`, since `A/B ∈ F`
  have hAB : ψ (A / B) = 1 := by
    have e1 : A ^ q = α ^ 2 := by
      rw [hAdef, ← pow_mul, mul_comm, pow_mul, pow_q_pow_q hL]
    have e2 : B ^ q = β ^ 2 := by
      rw [hBdef, ← pow_mul, mul_comm, pow_mul, pow_q_pow_q hL]
    have hfix : (A / B) ^ q = A / B := by
      rw [div_pow, e1, e2, div_eq_div_iff hβ2 hB]; linear_combination heq
    obtain ⟨f, hf⟩ := fixed_mem_F (A / B) hfix
    have hf0 : f ≠ 0 := by
      rintro rfl; rw [map_zero] at hf; exact div_ne_zero hA hB hf.symm
    rw [← hf]; exact hψF f hf0
  have hpt : ∀ z : L, ψ (α ^ 2 + A * z) * ψ⁻¹ (β ^ 2 + B * z)
      = if β ^ 2 + B * z = 0 then 0 else 1 := by
    intro z
    have : α ^ 2 + A * z = (A / B) * (β ^ 2 + B * z) := by
      field_simp; linear_combination heq
    rw [this, map_mul, hAB, one_mul]
    split_ifs with h
    · rw [h, MulChar.map_zero, zero_mul]
    · exact mulChar_mul_inv ψ _ h
  simp_rw [hpt]
  set z0 := -(β ^ 2 / B) with hz0def
  have hz : ∀ z : L, (β ^ 2 + B * z = 0) ↔ z = z0 := by
    intro z; constructor
    · intro h; simp only [z0]; field_simp; linear_combination h
    · rintro rfl; simp only [z0]; field_simp; ring
  simp_rw [hz]
  have hsplit : ∀ z : L, (1 - etaC L z) * (if z = z0 then (0 : ℂ) else 1)
      = (1 - etaC L z) - (if z = z0 then (1 - etaC L z0) else 0) := by
    intro z; split_ifs with h <;> simp [h]
  simp_rw [hsplit]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), sum_sub_distrib]
  have hsum : ∑ z : L, etaC L z = 0 := by
    simp only [etaC_apply]
    exact_mod_cast quadraticChar_sum_zero (ringChar_L_ne_two hF hL)
  -- `z₀ = −(β/β^q)²` is a square
  have hz0 : etaC L z0 = 1 := by
    obtain ⟨r, hr⟩ := neg_one_isSquare hF hL
    have : z0 = (r * (β / β ^ q)) ^ 2 := by
      rw [mul_pow, sq r, ← hr, div_pow, hz0def, hBdef]; ring
    rw [etaC_apply, this, quadraticChar_sq_one']
    · simp
    · have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      exact mul_ne_zero hr0 (div_ne_zero hβ (pow_ne_zero _ hβ))
  rw [hsum, hz0, sum_const, card_univ, hL]
  simp

/-- `−‖w‖ ≤ Re w`. -/
theorem neg_norm_le_re (w : ℂ) : -‖w‖ ≤ w.re := by
  have := Complex.abs_re_le_norm w
  rw [abs_le] at this; exact this.1

include hF hL in
/-- **The other pairs.**  For `α, β ≠ 0` with `α² β^{2q} ≠ β² α^{2q}`, the real part of the inner sum
is at least `−(2q + 1)`: the Möbius substitution and Weil's bound. -/
theorem inner_ne_re (hW3 : Weil3 L) (ψ : MulChar L ℂ) (hψ : ψ ≠ 1) (α β : L) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hne : α ^ 2 * (β ^ Fintype.card F) ^ 2 ≠ β ^ 2 * (α ^ Fintype.card F) ^ 2) :
    -(2 * (Fintype.card F : ℝ) + 1) ≤ (∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z))).re := by
  set q := Fintype.card F with hq
  set A := (α ^ q) ^ 2 with hAdef
  set B := (β ^ q) ^ 2 with hBdef
  have hA : A ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hα)
  have hB : B ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hβ)
  have hsplit : ∀ z : L, ψ (α ^ 2 + A * z) * ψ⁻¹ (β ^ 2 + B * z)
      = (ψ A * ψ⁻¹ B) * (ψ (z + α ^ 2 / A) * ψ⁻¹ (z + β ^ 2 / B)) := by
    intro z
    have e1 : α ^ 2 + A * z = A * (z + α ^ 2 / A) := by field_simp; ring
    have e2 : β ^ 2 + B * z = B * (z + β ^ 2 / B) := by field_simp; ring
    rw [e1, e2, map_mul, map_mul]; ring
  have hc : α ^ 2 / A ≠ β ^ 2 / B := by
    intro h; apply hne; rw [div_eq_div_iff hA hB] at h; linear_combination h
  have hS1 := sum_mulChar_ratio ψ hψ _ _ hc
  have hW := hW3 (etaC L) ψ ψ⁻¹ 0 (-(α ^ 2 / A)) (-(β ^ 2 / B)) (etaC_ne_one hF hL) hψ
    (inv_ne_one.mpr hψ)
    (by intro h; exact div_ne_zero (pow_ne_zero 2 hα) hA (neg_eq_zero.mp h.symm))
    (by intro h; exact div_ne_zero (pow_ne_zero 2 hβ) hB (neg_eq_zero.mp h.symm))
    (by intro h; exact hc (neg_inj.mp h))
  have hcard : Real.sqrt (Fintype.card L) = q := by
    rw [hL]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
  rw [hcard] at hW
  simp only [sub_zero, sub_neg_eq_add, mul_assoc] at hW
  have hrw : ∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + A * z) * ψ⁻¹ (β ^ 2 + B * z))
      = (ψ A * ψ⁻¹ B) * (∑ z : L, ψ (z + α ^ 2 / A) * ψ⁻¹ (z + β ^ 2 / B)
        - ∑ z : L, etaC L z * (ψ (z + α ^ 2 / A) * ψ⁻¹ (z + β ^ 2 / B))) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [hsplit]; ring
  rw [hrw, hS1]
  set J := ∑ z : L, etaC L z * (ψ (z + α ^ 2 / A) * ψ⁻¹ (z + β ^ 2 / B))
  have hn1 : ‖ψ A * ψ⁻¹ B‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (mulChar_norm_le_one ψ A) (norm_nonneg _) (mulChar_norm_le_one ψ⁻¹ B)
  have hn2 : ‖(ψ A * ψ⁻¹ B) * (-1 - J)‖ ≤ 2 * (q : ℝ) + 1 := by
    rw [norm_mul]
    have h3 : ‖(-1 : ℂ) - J‖ ≤ 1 + 2 * q := by
      calc ‖(-1 : ℂ) - J‖ ≤ ‖(-1 : ℂ)‖ + ‖J‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * q := by simp only [norm_neg, norm_one]; linarith
    calc ‖ψ A * ψ⁻¹ B‖ * ‖(-1 : ℂ) - J‖ ≤ 1 * (1 + 2 * q) :=
          mul_le_mul hn1 h3 (norm_nonneg _) zero_le_one
      _ = 2 * q + 1 := by ring
  linarith [neg_norm_le_re ((ψ A * ψ⁻¹ B) * (-1 - J))]

include hF hL in
/-- At least `2(q − 1)` non-zero `β` pair with a given `α ≠ 0`: `β ∈ F* α ∪ F* a₀ α`. -/
theorem card_eq_pairs (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (α : L) (hα : α ≠ 0) :
    2 * (Fintype.card F - 1) ≤ (univ.filter (fun β : L => β ≠ 0 ∧
      α ^ 2 * (β ^ Fintype.card F) ^ 2 = β ^ 2 * (α ^ Fintype.card F) ^ 2)).card := by
  classical
  have h2 := a0q_sq η0 a0 ha0
  have ha00 : a0 ≠ 0 := by
    rintro rfl; have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
    rw [zero_mul] at ha0; exact hη00 ((algebraMap F L).injective (by rw [← ha0, map_zero]))
  set Fs := (univ : Finset F).filter (· ≠ 0)
  have hFs : Fs.card = qq - 1 := by
    simp only [Fs, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  set I1 := Fs.image (fun f : F => algebraMap F L f * α)
  set I2 := Fs.image (fun f : F => algebraMap F L f * a0 * α)
  have hI1 : I1.card = qq - 1 := by
    rw [card_image_of_injective _ (fun f g h => (algebraMap F L).injective (mul_right_cancel₀ hα h)), hFs]
  have hI2 : I2.card = qq - 1 := by
    rw [card_image_of_injective _ (fun f g h => (algebraMap F L).injective
      (mul_right_cancel₀ ha00 (mul_right_cancel₀ hα h))), hFs]
  have hdisj : Disjoint I1 I2 := by
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hx1
    obtain ⟨g, hg, hfg⟩ := mem_image.mp hx2
    simp only [Fs, mem_filter, mem_univ, true_and] at hf hg
    have h1 : algebraMap F L g * a0 = algebraMap F L f := mul_right_cancel₀ hα hfg
    have hg' : algebraMap F L g ≠ 0 := by simpa using hg
    have h3 : a0 = algebraMap F L (f / g) := by
      rw [map_div₀, ← h1]; field_simp
    apply hη0
    refine ⟨f / g, (algebraMap F L).injective ?_⟩
    rw [← ha0, h3, map_mul]
  have hsub : I1 ∪ I2 ⊆ univ.filter (fun β : L => β ≠ 0 ∧
      α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2) := by
    intro β hβ
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.mp hβ with h | h
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
      simp only [Fs, mem_filter, mem_univ, true_and] at hf
      refine ⟨mul_ne_zero (by simpa using hf) hα, ?_⟩
      rw [mul_pow, algebraMap_pow_q]; ring
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
      simp only [Fs, mem_filter, mem_univ, true_and] at hf
      refine ⟨mul_ne_zero (mul_ne_zero (by simpa using hf) ha00) hα, ?_⟩
      simp only [mul_pow, algebraMap_pow_q]
      have : (a0 ^ qq) ^ 2 = a0 ^ 2 := by rw [h2, sq, ha0]
      linear_combination (α ^ 2 * (algebraMap F L f) ^ 2 * (α ^ qq) ^ 2) * this
  calc 2 * (qq - 1) = (I1 ∪ I2).card := by rw [card_union_of_disjoint hdisj, hI1, hI2]; ring
    _ ≤ _ := card_le_card hsub

include hF hL in
/-- **Lemma 6.2** (assuming the case `Weil3` of (P6)).  If `ψ` is trivial on `F*` and `ψ² ≠ 1`, then
`S(z) ≠ 0` for some non-square `z` of `L`. -/
theorem lemma62 (hW3 : Weil3 L) (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (ψ : MulChar L ℂ)
    (hψF : ∀ f : F, f ≠ 0 → ψ (algebraMap F L f) = 1) (hψ2 : ψ ^ 2 ≠ 1) :
    ∃ z : L, ¬ IsSquare z ∧ Ssum (F := F) ψ z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hψ : ψ ≠ 1 := by rintro rfl; exact hψ2 (one_pow 2)
  have hq0 : qq ≠ 0 := Fintype.card_ne_zero
  set I : L → L → ℂ := fun α β => ∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ qq) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ qq) ^ 2 * z)) with hIdef
  -- `∑_{α,β} I = ∑_z (1 − η(z)) |S(z)|² = |S(0)|² = 0`
  have hT : ∑ α : L, ∑ β : L, I α β = 0 := by
    have h1 : ∑ α : L, ∑ β : L, I α β
        = ∑ z : L, (1 - etaC L z) * (Ssum (F := F) ψ z * star (Ssum (F := F) ψ z)) := by
      have hSS : ∀ z : L, Ssum (F := F) ψ z * star (Ssum (F := F) ψ z)
          = ∑ α : L, ∑ β : L, ψ (α ^ 2 + (α ^ qq) ^ 2 * z) * ψ⁻¹ (β ^ 2 + (β ^ qq) ^ 2 * z) := by
        intro z; simp only [Ssum, star_sum, MulChar.star_apply', sum_mul_sum]
      simp_rw [hSS, mul_sum]
      simp only [hIdef]
      symm
      rw [sum_comm]
      refine sum_congr rfl fun α _ => ?_
      rw [sum_comm]
    rw [h1]
    refine sum_eq_zero fun z _ => ?_
    by_cases hz0 : z = 0
    · have hS0 : Ssum (F := F) ψ z = 0 := by
        simp only [Ssum, hz0, mul_zero, add_zero]
        have : ∀ α : L, ψ (α ^ 2) = (ψ ^ 2) α := fun α => by
          rw [MulChar.pow_apply' ψ two_ne_zero, map_pow]
        simp only [this]
        exact MulChar.sum_eq_zero_of_ne_one hψ2
      rw [hS0, zero_mul, mul_zero]
    · by_cases hsq : IsSquare z
      · rw [etaC_apply, (quadraticChar_one_iff_isSquare hz0).mpr hsq]; simp
      · rw [hcon z hsq, zero_mul, mul_zero]
  -- the lower bound for the real parts
  set g : L → L → ℝ := fun α β => if α = 0 ∨ β = 0 then 0 else
    if α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2 then (qq : ℝ) ^ 2 else -(2 * (qq : ℝ) + 1)
  have hg : ∀ α β, g α β ≤ (I α β).re := by
    intro α β
    simp only [g]
    by_cases h0 : α = 0 ∨ β = 0
    · rw [if_pos h0]
      have : I α β = 0 := by
        simp only [hIdef]
        refine sum_eq_zero fun z _ => ?_
        rcases h0 with rfl | rfl
        · simp [zero_pow two_ne_zero, zero_pow hq0, MulChar.map_zero]
        · simp [zero_pow two_ne_zero, zero_pow hq0, MulChar.map_zero]
      rw [this, Complex.zero_re]
    · rw [if_neg h0]
      push_neg at h0
      split_ifs with heq
      · rw [hIdef]; simp only
        rw [inner_eq hF hL ψ hψF α β h0.1 h0.2 heq]
        simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
      · exact inner_ne_re hF hL hW3 ψ hψ α β h0.1 h0.2 heq
  have hrow : ∀ α : L, α ≠ 0 → (qq : ℝ) ^ 2 - 1 ≤ ∑ β : L, g α β := by
    intro α hα
    set E := univ.filter (fun β : L => β ≠ 0 ∧ α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2)
    set N := univ.filter (fun β : L => β ≠ 0 ∧ ¬ α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2)
    have hgα : ∀ β, g α β = (if β ∈ E then (qq : ℝ) ^ 2 else 0)
        + (if β ∈ N then -(2 * (qq : ℝ) + 1) else 0) := by
      intro β
      simp only [g, E, N, mem_filter, mem_univ, true_and, hα, false_or]
      by_cases hβ : β = 0
      · simp [hβ]
      · by_cases he : α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2 <;> simp [hβ, he]
    simp_rw [hgα]
    rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hEN : (E.card : ℝ) + N.card = (qq : ℝ) ^ 2 - 1 := by
      have h := filter_card_add_filter_neg_card_eq_card (s := univ.filter (fun β : L => β ≠ 0))
        (fun β : L => α ^ 2 * (β ^ qq) ^ 2 = β ^ 2 * (α ^ qq) ^ 2)
      simp only [filter_filter] at h
      have hc : (univ.filter (fun β : L => β ≠ 0)).card = qq ^ 2 - 1 := by
        rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, hL]
      rw [hc] at h
      have h1 : 1 ≤ qq ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0)
      have : (E.card : ℝ) + N.card = ((qq ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [this, Nat.cast_sub h1]; push_cast; ring
    have hE : 2 * (qq - 1) ≤ E.card := card_eq_pairs hF hL η0 hη0 a0 ha0 α hα
    have hq1 : 1 ≤ qq := Nat.pos_of_ne_zero hq0
    have hE' : 2 * ((qq : ℝ) - 1) ≤ E.card := by
      have : ((2 * (qq - 1) : ℕ) : ℝ) ≤ E.card := by exact_mod_cast hE
      rw [Nat.cast_mul, Nat.cast_sub hq1] at this; push_cast at this; exact this
    nlinarith [mul_nonneg (sub_nonneg.mpr hE') (sq_nonneg ((qq : ℝ) + 1))]
  have hrow0 : ∀ α : L, 0 ≤ ∑ β : L, g α β := by
    intro α
    by_cases hα : α = 0
    · simp [g, hα]
    · have := hrow α hα
      have hq1 : (1 : ℝ) ≤ qq := by exact_mod_cast Nat.pos_of_ne_zero hq0
      nlinarith
  have hpos : 0 < ∑ α : L, ∑ β : L, g α β := by
    have h1 := single_le_sum (fun α _ => hrow0 α) (mem_univ (1 : L))
    have h2 := hrow 1 one_ne_zero
    have hq2 : (2 : ℝ) ≤ qq := by exact_mod_cast Fintype.one_lt_card
    nlinarith
  have hle : ∑ α : L, ∑ β : L, g α β ≤ (∑ α : L, ∑ β : L, I α β).re := by
    rw [Complex.re_sum]
    refine sum_le_sum fun α _ => ?_
    rw [Complex.re_sum]
    exact sum_le_sum fun β _ => hg α β
  rw [hT, Complex.zero_re] at hle
  linarith

end BD.FieldModel
