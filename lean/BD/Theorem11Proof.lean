import BD.Lemma61
import BD.Weil

/-!
# Theorem 1.1, "only if" part

Let `L` be a `C₀`-invariant Cameron–Liebler line class of `PG(3,q)`, `q` odd (field model), which
contains a line and misses a line.  Then `L = BD^ε(Q_d)` or `L = Ext(Q_d) ∪ T^{−ε}(Q_d)` for some
direction `d = ker a` and sign `ε` (`theorem11_only_if`), assuming the case `Weil3` of (P6);
`theorem11C0_of_weil` derives the statement `Theorem11C0` from (P6) in the form `WeilBoundSplit`.

Proof (§6): with `a`, `ε` from Theorem 1.4(a) and `c₃` from Lemma 6.1, the function `w − w_*` has zero
sums over the sets of `𝒴` and their multiples (`ortho_alpha`, Lemma 6.1), so it vanishes
(`lemma63`, Lemma 6.3 with Lemma 6.2).  Hence `C(z) + C(η₀ z) = w_*(z)/q`, and with equation (5) the
weights are `c = ½ 1_Q + ε/(2q) η ∘ Φ_a` (if `c₃ = 0`) or `c = 1/(q+1) − (½ 1_Q − ε/(2q) η ∘ Φ_a)`
(if `c₃ = 1`): the weights of `BD^ε(Q)` or of the complement of `BD^{−ε}(Q)`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

local notation "ηF" => quadraticChar F
local notation "qq" => Fintype.card F

open Classical

variable (c : ℙ F (L × L) → ℚ)
variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
  (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L)))
  (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
  (hinv : C0Invariant e Lset)

include hF hL he hc hinv in
/-- `w` is a function of the direction. -/
theorem wfun_smul (η0 : F) (hη0 : ¬ IsSquare η0) (f : F) (hf : f ≠ 0) (y : L) :
    wfun c e η0 (algebraMap F L f * y) = wfun c e η0 y := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hsq := Cray_sq_mul c hF hL e he Lset hc hinv
  simp only [wfun]
  by_cases hfs : IsSquare f
  · obtain ⟨μ, rfl⟩ := hfs
    have hμ : μ ≠ 0 := by rintro rfl; exact hf (by ring)
    have h1 : algebraMap F L (μ * μ) * y = algebraMap F L (μ ^ 2) * y := by rw [sq]
    have h2 : algebraMap F L η0 * (algebraMap F L (μ * μ) * y)
        = algebraMap F L (μ ^ 2) * (algebraMap F L η0 * y) := by rw [sq]; ring
    rw [h2, h1, hsq μ hμ, hsq μ hμ]
  · have hq : IsSquare (f / η0) := by
      have h1 : ηF f = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hfs
      have h2 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
      have h3 : ηF f = ηF η0 * ηF (f / η0) := by rw [← map_mul]; congr 1; field_simp
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero hf hη00)]
      rw [h1, h2] at h3; linarith
    obtain ⟨μ, hμ⟩ := hq
    have hμ0 : μ ≠ 0 := by rintro rfl; simp [hf, hη00] at hμ
    have hf' : f = η0 * μ ^ 2 := by rw [sq, ← hμ]; field_simp
    have h1 : algebraMap F L f * y = algebraMap F L (μ ^ 2) * (algebraMap F L η0 * y) := by
      rw [hf', map_mul]; ring
    have h2 : algebraMap F L η0 * (algebraMap F L f * y) = algebraMap F L ((η0 * μ) ^ 2) * y := by
      rw [hf', map_mul, map_pow, map_pow, map_mul]; ring
    rw [h2, h1, hsq μ hμ0, hsq (η0 * μ) (mul_ne_zero hη00 hμ0)]
    ring

theorem wstar_smul (c3 : ZMod 2) (a : L →ₗ[F] F) (f : F) (hf : f ≠ 0) (y : L) :
    wstar c3 a (algebraMap F L f * y) = wstar c3 a y := by
  have : a (algebraMap F L f * y) = f * a y := by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [wstar, this, mul_eq_zero, hf, false_or]

include hF hL he hc hinv in
/-- **Theorem 1.1, "only if" part, in the field model** (assuming the case `Weil3` of (P6)). -/
theorem theorem11_only_if (hW3 : Weil3 L)
    (hin : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ Lset)
    (hout : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) :
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((∀ W : Submodule F (L × L), Module.finrank F W = 2 → (W ∈ Lset ↔ W ∈ bdSet (phiA e a) ε)) ∨
        (∀ W : Submodule F (L × L), Module.finrank F W = 2 →
          (W ∈ Lset ↔ W ∈ bdComplSet (phiA e a) ε))) := by
  obtain ⟨η0, hη0⟩ := FiniteField.exists_nonsquare hF
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  obtain ⟨a0, ha0⟩ := algebraMap_isSquare hF hL η0
  have ha0' : a0 * a0 = algebraMap F L η0 := ha0.symm
  have ha00 : a0 ≠ 0 := by
    rintro rfl; rw [zero_mul] at ha0'; exact hη00 ((algebraMap F L).injective (by rw [← ha0', map_zero]))
  have hx := theorem12_C0_half hF hL e he Lset c hc hinv hin hout
  obtain ⟨a, ha, ε, hε, H5⟩ := theorem14a c hF hL e he Lset hc hinv η0 hη0 a0 ha0' ha00 hx
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  set P0 : ℙ F (L × L) := Projectivization.mk F ((1, 0) : L × L) (by simp)
  set c3 := c3const Lset P0 X
  set G : L → ℚ := fun y => wfun c e η0 y - wstar c3 a y with hGdef
  -- the hypotheses of Lemma 6.3
  have hGinv : ∀ f : F, f ≠ 0 → ∀ y : L, G (algebraMap F L f * y) = G y := by
    intro f hf y
    simp only [hGdef, wfun_smul c hF hL e he Lset hc hinv η0 hη0 f hf, wstar_smul c3 a f hf]
  have hG0 : ∀ c' : L, c' ≠ 0 → ∑ α ∈ univ.filter (fun α : L => α ≠ 0), G (c' * α ^ 2) = 0 := by
    intro c' hc'
    obtain ⟨b, hb⟩ := exists_nu_preimage hF hL e he c' hc'
    have hb0 : nu e b ≠ 0 := by rw [hb]; exact hc'
    have h := ortho_alpha c hF hL e he Lset hc hinv η0 hη0 a0 ha0' a ha ε hε H5 P0 X hX b hb0 1 0
      one_ne_zero
    have hexpr : ∀ α : L, nu e b * (1 ^ 2 * α ^ 2 + (-e * 0 ^ 2) * (α ^ qq) ^ 2) = c' * α ^ 2 := by
      intro α; rw [hb]; ring
    simp only [hexpr] at h
    exact h
  have hG1 : ∀ c' : L, c' ≠ 0 → ∀ z : L, ¬ IsSquare z →
      ∑ α ∈ univ.filter (fun α : L => α ≠ 0), G (c' * (α ^ 2 + (α ^ qq) ^ 2 * z)) = 0 := by
    intro c' hc' z hz
    obtain ⟨b, hb⟩ := exists_nu_preimage hF hL e he c' hc'
    have hb0 : nu e b ≠ 0 := by rw [hb]; exact hc'
    have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
    have hz0 : z ≠ 0 := by rintro rfl; exact hz ⟨0, by ring⟩
    -- `−z/e` is a square: `z = −e l'²`
    have hsq : IsSquare (-z / e) := by
      have hL2 := ringChar_L_ne_two hF hL
      have hm1 : quadraticChar L (-1) = 1 :=
        (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr (neg_one_isSquare hF hL)
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero (neg_ne_zero.mpr hz0) he0), neg_div,
        neg_eq_neg_one_mul, map_mul, hm1, one_mul, div_eq_mul_inv, map_mul, BD.eta_inv,
        quadraticChar_neg_one_iff_not_isSquare.mpr hz, quadraticChar_neg_one_iff_not_isSquare.mpr he]
      norm_num
    obtain ⟨l', hl'⟩ := hsq
    have hz' : -e * l' ^ 2 = z := by rw [sq, ← hl']; field_simp
    have h := ortho_alpha c hF hL e he Lset hc hinv η0 hη0 a0 ha0' a ha ε hε H5 P0 X hX b hb0 1 l'
      one_ne_zero
    have hexpr : ∀ α : L, nu e b * (1 ^ 2 * α ^ 2 + (-e * l' ^ 2) * (α ^ qq) ^ 2)
        = c' * (α ^ 2 + (α ^ qq) ^ 2 * z) := by
      intro α; rw [hb, hz']; ring
    simp only [hexpr] at h
    exact h
  have hGz := lemma63 hF hL hW3 η0 hη0 a0 ha0' G hGinv hG0 hG1
  -- the weights on rays
  have hC : ∀ y : L, y ≠ 0 →
      Cray c e y = (wstar c3 a y + (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ)) / 2 := by
    intro y hy
    have h1 := hGz y hy
    have h2 := H5 y
    simp only [hGdef, wfun] at h1
    linarith
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := by positivity
  have hnl := phiA_noLine hF hL e he a ha
  have hcP : ∀ P : ℙ F (L × L), c P = Cray c e (nu e P.rep) := c_rep c hL e he Lset hc hinv
  have hν : ∀ P : ℙ F (L × L), nu e P.rep ≠ 0 := fun P =>
    (nu_eq_zero_iff e he _).not.mpr P.rep_nonzero
  refine ⟨a, ha, ?_⟩
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases key c3 with h3 | h3
  · -- `c₃ = 0`: `L = BD^ε(Q)`
    refine ⟨ε, hε, Or.inl fun W hW => ?_⟩
    have hw : ∀ P : ℙ F (L × L), c P = bdWeight (phiA e a) ε P := by
      intro P
      rw [hcP, hC _ (hν P), bdWeight, phiA_apply]
      simp only [wstar, h3, if_true]
      split_ifs
      · field_simp
      · field_simp; ring
    have h1 := hc W hW
    rw [sum_congr rfl (fun P _ => hw P), bd_isCLClass_weights (phiA e a) hF hnl ε hε W hW] at h1
    by_cases hW1 : W ∈ Lset <;> by_cases hW2 : W ∈ bdSet (phiA e a) ε <;> simp [hW1, hW2] at h1 ⊢
  · -- `c₃ = 1`: `L` is the complement of `BD^{−ε}(Q)`
    have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
    refine ⟨-ε, hε', Or.inr fun W hW => ?_⟩
    have hw : ∀ P : ℙ F (L × L),
        c P = 1 / ((Fintype.card F : ℚ) + 1) - bdWeight (phiA e a) (-ε) P := by
      intro P
      rw [hcP, hC _ (hν P), bdWeight, phiA_apply]
      simp only [wstar, h3, one_ne_zero, if_false]
      push_cast
      split_ifs <;> field_simp <;> ring
    have h1 := hc W hW
    rw [sum_congr rfl (fun P _ => hw P), sum_sub_distrib,
      bd_isCLClass_weights (phiA e a) hF hnl (-ε) hε' W hW, sum_const, card_ptsOn_line W hW,
      nsmul_eq_mul] at h1
    rw [bd_compl_iff (phiA e a) hF hnl (-ε) hε' W hW]
    have h2 : ((Fintype.card F + 1 : ℕ) : ℚ) * (1 / ((Fintype.card F : ℚ) + 1)) = 1 := by
      push_cast; field_simp
    rw [h2] at h1
    by_cases hW1 : W ∈ Lset <;> by_cases hW2 : W ∈ bdSet (phiA e a) (-ε) <;> simp [hW1, hW2] at h1 ⊢

/-- **Theorem 1.1, "only if" part** (`Theorem11C0`), from Weil's bound (P6) for `L`
(`WeilBoundSplit L`, a hypothesis: Mathlib has no Weil bound). -/
theorem theorem11C0_of_weil (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)
    (hW : WeilBoundSplit L) : Theorem11C0 F L := by
  intro e he Lset hCL hinv hin hout
  obtain ⟨c, hc⟩ := hCL
  exact theorem11_only_if c hF hL e he Lset hc hinv (weil3_of_weilBoundSplit hW) hin hout

end BD.FieldModel
