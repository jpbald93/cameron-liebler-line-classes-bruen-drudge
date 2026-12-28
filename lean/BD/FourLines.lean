import BD.Rays
import BD.Parity

/-!
# Lemma 5.1(ii): of the four lines `ℓ(s,t), ℓ(s,η₀t), ℓ(η₀s,t), ℓ(η₀s,η₀t)` exactly two lie in `L`

For a `C₀`-invariant class with `x = (q²+1)/2`:
* `Cray` — the weight as a function of `ν` (`c_eq_Cray`), invariant under `(F*)²` (`Cray_sq_mul`);
* `sum_Cray` — `(q² + 1) ∑_{y ∈ L} C(y) = (q - 1) x`;
* `four_lines` — the four line equations add up to `2`, hence (`lemma51_ii`) exactly two of the
  four lines belong to `L`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

local notation "ηF" => quadraticChar F

open Classical

theorem exists_nu_preimage (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (y : L) (hy : y ≠ 0) : ∃ v : L × L, nu e v = y := by
  have h := card_nu_fiber (ringChar_L_ne_two hF hL) e he y hy
  have : 0 < (univ.filter fun x : L × L => nu e x = y).card := by
    have : (0 : ℤ) < Fintype.card L + 1 := by positivity
    exact_mod_cast (h ▸ this)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp this
  exact ⟨v, (mem_filter.mp hv).2⟩

variable (c : ℙ F (L × L) → ℚ)

/-- The weight as a function of the norm: `C(y) = c⟨v⟩` for any `v` with `ν(v) = y`. -/
noncomputable def Cray (e : L) (y : L) : ℚ :=
  if h : ∃ v : L × L, v ≠ 0 ∧ nu e v = y then
    c (Projectivization.mk F (Classical.choose h) (Classical.choose_spec h).1) else 0

theorem Cray_zero (e : L) (he : ¬ IsSquare e) : Cray c e 0 = 0 := by
  rw [Cray, dif_neg]
  rintro ⟨v, hv, h⟩
  exact hv ((nu_eq_zero_iff e he v).mp h)

variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
  (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L)))
  (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
  (hinv : C0Invariant e Lset)

include hL he hc hinv in
theorem c_eq_Cray (v : L × L) (hv : v ≠ 0) :
    c (Projectivization.mk F v hv) = Cray c e (nu e v) := by
  have h : ∃ w : L × L, w ≠ 0 ∧ nu e w = nu e v := ⟨v, hv, rfl⟩
  rw [Cray, dif_pos h]
  apply weight_const_on_rays hL e he Lset c hc hinv
  exact ⟨1, one_ne_zero, by rw [(Classical.choose_spec h).2]; simp⟩

include hF hL he hc hinv in
theorem Cray_sq_mul (f : F) (hf : f ≠ 0) (y : L) :
    Cray c e (algebraMap F L (f ^ 2) * y) = Cray c e y := by
  by_cases hy : y = 0
  · rw [hy, mul_zero]
  obtain ⟨v, hv⟩ := exists_nu_preimage hF hL e he y hy
  have hv0 : v ≠ 0 := by rintro rfl; apply hy; rw [← hv]; simp [nu]
  have hfv : f • v ≠ 0 := smul_ne_zero hf hv0
  rw [← hv, ← nu_smul, ← c_eq_Cray c hL e he Lset hc hinv _ hfv, ← c_eq_Cray c hL e he Lset hc hinv _ hv0]
  congr 1
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 f hf, rfl⟩

include hF hL he hc hinv in
/-- `(q² + 1) ∑_{y ∈ L} C(y) = (q - 1) x`. -/
theorem sum_Cray :
    ((Fintype.card F : ℚ) ^ 2 + 1) * ∑ y : L, Cray c e y
      = ((Fintype.card F : ℚ) - 1) * ∑ P : ℙ F (L × L), c P := by
  have hL2 := ringChar_L_ne_two hF hL
  have h1 := sum_ptsOn (R := ℚ) (⊤ : Submodule F (L × L)) (ptVal c) (fun a v => ptVal_smul c a a.ne_zero v)
  have hrep : ∀ P : ℙ F (L × L), ptVal c P.rep = c P := by
    intro P; simp [ptVal, P.rep_nonzero, Projectivization.mk_rep]
  simp_rw [hrep] at h1
  rw [ptsOn_top, sum_sub_nonzero] at h1
  simp only [Submodule.mem_top, filter_true] at h1
  have h0 : ptVal c (0 : L × L) = 0 := by simp [ptVal]
  rw [h0, sub_zero] at h1
  have hpt : ∀ v : L × L, ptVal c v = Cray c e (nu e v) := by
    intro v
    by_cases hv : v = 0
    · rw [hv, h0]; simp [nu, Cray_zero c e he]
    · simp only [ptVal, hv, dif_neg, not_false_eq_true]
      exact c_eq_Cray c hL e he Lset hc hinv v hv
  simp_rw [hpt] at h1
  rw [sum_comp_nu e (Cray c e)] at h1
  rw [← h1, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hy : y = 0
  · rw [hy, Cray_zero c e he]; simp
  · rw [nsmul_eq_mul]
    have := card_nu_fiber hL2 e he y hy
    have h' : ((univ.filter fun x : L × L => nu e x = y).card : ℚ) = Fintype.card F ^ 2 + 1 := by
      rw [hL] at this; exact_mod_cast this
    rw [h']

include hF hL he hc hinv in
/-- Summing `C(α y)` over `α ∈ F*`: `2 ∑ = (q - 1)(C(y) + C(η₀ y))`. -/
theorem sum_units_Cray (η0 : F) (hη0 : ¬ IsSquare η0) (y : L) :
    2 * ∑ α ∈ univ.erase (0 : F), Cray c e (algebraMap F L α * y)
      = ((Fintype.card F : ℚ) - 1) * (Cray c e y + Cray c e (algebraMap F L η0 * y)) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hsplit : univ.erase (0 : F) = (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α) ∪
      (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α) := by
    ext α; by_cases h : IsSquare α <;> simp [h]
  rw [hsplit, sum_union (by
    rw [Finset.disjoint_left]; intro α h1 h2
    simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2)]
  have hsq : ∀ α ∈ univ.filter (fun α : F => α ≠ 0 ∧ IsSquare α),
      Cray c e (algebraMap F L α * y) = Cray c e y := by
    intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα
    obtain ⟨f, rfl⟩ := hα.2
    have hf : f ≠ 0 := by rintro rfl; exact hα.1 (by ring)
    rw [show f * f = f ^ 2 by ring]
    exact Cray_sq_mul c hF hL e he Lset hc hinv f hf y
  have hnsq : ∀ α ∈ univ.filter (fun α : F => α ≠ 0 ∧ ¬ IsSquare α),
      Cray c e (algebraMap F L α * y) = Cray c e (algebraMap F L η0 * y) := by
    intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα
    have hq : IsSquare (α / η0) := by
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero hα.1 hη00), div_eq_mul_inv, map_mul,
        BD.eta_inv, quadraticChar_neg_one_iff_not_isSquare.mpr hα.2,
        quadraticChar_neg_one_iff_not_isSquare.mpr hη0]
      norm_num
    obtain ⟨f, hf⟩ := hq
    have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact div_ne_zero hα.1 hη00 hf
    have : algebraMap F L α * y = algebraMap F L (f ^ 2) * (algebraMap F L η0 * y) := by
      rw [← mul_assoc, ← map_mul, sq, ← hf]; field_simp
    rw [this]
    exact Cray_sq_mul c hF hL e he Lset hc hinv f hf0 _
  rw [sum_congr rfl hsq, sum_congr rfl hnsq, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 := card_nonzero_squares hF
  have hall : (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card
      + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
    rw [← card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro α h1 h2
      simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2), ← hsplit,
      card_erase_of_mem (mem_univ _), card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have h1' : (2 : ℚ) * (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card = Fintype.card F - 1 := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h1
    push_cast [Nat.cast_sub hpos] at this; exact this
  have hall' : ((univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card : ℚ)
      + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hall
    push_cast [Nat.cast_sub hpos] at this; exact this
  linear_combination (Cray c e y - Cray c e (algebraMap F L η0 * y)) * h1'
    + (2 * Cray c e (algebraMap F L η0 * y)) * hall'

/-- `∑_{λ ∈ F*} G(λ²) = ∑_{μ ∈ F*} (1 + η(μ)) G(μ)`. -/
theorem sum_sq_reindex (hF : ringChar F ≠ 2) (G : F → ℚ) :
    ∑ lam ∈ univ.erase (0 : F), G (lam ^ 2) = ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * G μ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : F => lam ^ 2) (t := univ.erase (0 : F))
    (fun lam hlam => mem_erase.mpr ⟨pow_ne_zero 2 (ne_of_mem_erase hlam), mem_univ _⟩)]
  apply sum_congr rfl
  intro μ hμ
  rw [sum_congr rfl (fun lam hlam => by rw [(mem_filter.mp hlam).2]), sum_const, nsmul_eq_mul]
  congr 1
  have hμ0 : μ ≠ 0 := ne_of_mem_erase hμ
  have h := card_sqrt hF μ
  have : ((univ.erase (0 : F)).filter fun lam => lam ^ 2 = μ) = univ.filter fun lam : F => lam ^ 2 = μ := by
    ext lam; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rintro rfl; exact hμ0 (by rw [← h]; ring), h⟩
  rw [this]
  exact_mod_cast h

/-- Sums over `L` in an `F`-basis `s, t`. -/
theorem sum_L_basis (hL : Fintype.card L = Fintype.card F ^ 2) (s t : L)
    (hind : ∀ α β : F, algebraMap F L α * s + algebraMap F L β * t = 0 → α = 0 ∧ β = 0)
    (g : L → ℚ) : ∑ y : L, g y = ∑ α : F, ∑ β : F, g (algebraMap F L α * s + algebraMap F L β * t) := by
  rw [← Fintype.sum_prod_type' (f := fun α β => g (algebraMap F L α * s + algebraMap F L β * t))]
  symm
  apply Fintype.sum_bijective (fun p : F × F => algebraMap F L p.1 * s + algebraMap F L p.2 * t)
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' h => ?_, by rw [Fintype.card_prod, hL, sq]⟩
    have := hind (p.1 - p'.1) (p.2 - p'.2) (by
      simp only [map_sub]; simp only at h; linear_combination h)
    exact Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2)
  · intro p; rfl

theorem sum_erase_mul (k : F) (hk : k ≠ 0) (G : F → ℚ) :
    ∑ μ ∈ univ.erase (0 : F), G (μ * k) = ∑ μ ∈ univ.erase (0 : F), G μ := by
  apply Finset.sum_nbij' (fun μ => μ * k) (fun μ => μ * k⁻¹)
  · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢; exact mul_ne_zero hμ hk
  · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢; exact mul_ne_zero hμ (inv_ne_zero hk)
  · intro μ _; field_simp
  · intro μ _; field_simp
  · intro μ _; rfl

include hF hL he hc hinv in
/-- `2 ∑_{y ∈ L} C(y) = (q-1)(C(s) + C(η₀s) + C(t) + C(η₀t) + ∑_{μ ∈ F*} (C(s+μt) + C(η₀(s+μt))))`. -/
theorem two_sum_Cray (η0 : F) (hη0 : ¬ IsSquare η0) (s t : L)
    (hind : ∀ α β : F, algebraMap F L α * s + algebraMap F L β * t = 0 → α = 0 ∧ β = 0) :
    2 * ∑ y : L, Cray c e y = ((Fintype.card F : ℚ) - 1) *
      (Cray c e s + Cray c e (algebraMap F L η0 * s) + Cray c e t + Cray c e (algebraMap F L η0 * t)
        + ∑ μ ∈ univ.erase (0 : F), (Cray c e (s + algebraMap F L μ * t)
            + Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t)))) := by
  rw [sum_L_basis hL s t hind]
  rw [← Finset.add_sum_erase (s := univ)
    (f := fun α : F => ∑ β : F, Cray c e (algebraMap F L α * s + algebraMap F L β * t)) (mem_univ 0)]
  simp only [map_zero, zero_mul, zero_add]
  -- the column `α = 0`
  have hT0 : ∑ β : F, Cray c e (algebraMap F L β * t) = ∑ β ∈ univ.erase (0 : F), Cray c e (algebraMap F L β * t) := by
    rw [← Finset.add_sum_erase univ (fun β : F => Cray c e (algebraMap F L β * t)) (mem_univ (0 : F))]
    simp [Cray_zero c e he]
  -- the columns `α ≠ 0`
  have hcol : ∀ α ∈ univ.erase (0 : F), ∑ β : F, Cray c e (algebraMap F L α * s + algebraMap F L β * t)
      = Cray c e (algebraMap F L α * s)
        + ∑ μ ∈ univ.erase (0 : F), Cray c e (algebraMap F L α * (s + algebraMap F L μ * t)) := by
    intro α hα
    have hα0 : α ≠ 0 := ne_of_mem_erase hα
    rw [← Fintype.sum_bijective (fun μ : F => α * μ)
      ⟨fun x y h => by simpa [hα0] using h, fun β => ⟨β / α, by field_simp⟩⟩
      (fun μ => Cray c e (algebraMap F L α * (s + algebraMap F L μ * t)))
      (fun β => Cray c e (algebraMap F L α * s + algebraMap F L β * t))
      (fun μ => by simp only [map_mul]; congr 1; ring)]
    rw [← Finset.add_sum_erase univ
      (fun μ : F => Cray c e (algebraMap F L α * (s + algebraMap F L μ * t))) (mem_univ (0 : F))]
    simp
  rw [hT0, sum_congr rfl hcol, sum_add_distrib, sum_comm]
  have e1 := sum_units_Cray c hF hL e he Lset hc hinv η0 hη0 t
  have e2 := sum_units_Cray c hF hL e he Lset hc hinv η0 hη0 s
  have e3 : ∀ μ ∈ univ.erase (0 : F), 2 * ∑ α ∈ univ.erase (0 : F),
      Cray c e (algebraMap F L α * (s + algebraMap F L μ * t))
      = ((Fintype.card F : ℚ) - 1) * (Cray c e (s + algebraMap F L μ * t)
          + Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t))) :=
    fun μ _ => sum_units_Cray c hF hL e he Lset hc hinv η0 hη0 _
  rw [mul_add, mul_add, e1, e2, mul_sum, sum_congr rfl e3, ← mul_sum]
  ring

include hF hL he hc hinv in
/-- The line equation of `ℓ(l,l')` in terms of `C`. -/
theorem line_Cray (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
      = Cray c e (l ^ 2) + Cray c e (-e * l' ^ 2)
        + ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (l ^ 2 + algebraMap F L μ * (-e * l' ^ 2)) := by
  rw [← equation4 Lset c hc l l' hl hl']
  have hpt : ∀ v : L × L, v ≠ 0 → ptVal c v = Cray c e (nu e v) := by
    intro v hv
    simp only [ptVal, hv, dif_neg, not_false_eq_true]
    exact c_eq_Cray c hL e he Lset hc hinv v hv
  rw [hpt _ (by simp [hl]), hpt _ (by simp [hl'])]
  have h1 : nu e ((l, 0) : L × L) = l ^ 2 := by simp [nu]
  have h2 : nu e ((0, l') : L × L) = -e * l' ^ 2 := by simp [nu]
  rw [h1, h2]
  congr 1
  rw [sum_congr rfl (fun lam _ => hpt _ (fun h => hl (congrArg Prod.fst h)))]
  simp_rw [nu_transversal]
  exact sum_sq_reindex hF (fun μ => Cray c e (l ^ 2 + algebraMap F L μ * (-e * l' ^ 2)))

include hF hL he hc hinv in
/-- **The four line equations add up to `2`** (when `x = (q² + 1)/2`).  Here `a₀² = η₀`, so that
the four lines `⟨l⟩⟨ωl'⟩, ⟨l⟩⟨ωa₀l'⟩, ⟨a₀l⟩⟨ωl'⟩, ⟨a₀l⟩⟨ωa₀l'⟩` are `ℓ(s,t), ℓ(s,η₀t), ℓ(η₀s,t),
ℓ(η₀s,η₀t)` with `s = l²`, `t = -e l'²`. -/
theorem four_lines (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
    + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then (1 : ℚ) else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l')]) ∈ Lset then (1 : ℚ) else 0)
      = 2 := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  have ha00 : a0 ≠ 0 := by rintro rfl; apply hη00; simpa using ha0.symm
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  set s := l ^ 2 with hsdef
  set t := -e * l' ^ 2 with htdef
  have hs0 : s ≠ 0 := pow_ne_zero 2 hl
  have ht0 : t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he0) (pow_ne_zero 2 hl')
  have hsq : ∀ z : L, (a0 * z) ^ 2 = algebraMap F L η0 * z ^ 2 := by
    intro z; rw [← ha0]; ring
  rw [line_Cray c hF hL e he Lset hc hinv l l' hl hl',
    line_Cray c hF hL e he Lset hc hinv l (a0 * l') hl (mul_ne_zero ha00 hl'),
    line_Cray c hF hL e he Lset hc hinv (a0 * l) l' (mul_ne_zero ha00 hl) hl',
    line_Cray c hF hL e he Lset hc hinv (a0 * l) (a0 * l') (mul_ne_zero ha00 hl) (mul_ne_zero ha00 hl'),
    hsq l, hsq l']
  have ht' : -e * (algebraMap F L η0 * l' ^ 2) = algebraMap F L η0 * t := by rw [htdef]; ring
  rw [ht', ← hsdef, ← htdef]
  -- reindex the second and third sums
  have hS2 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * (algebraMap F L η0 * t))
      = ∑ μ ∈ univ.erase (0 : F), (-(ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * t) := by
    rw [← sum_erase_mul η0⁻¹ (inv_ne_zero hη00)]
    apply sum_congr rfl; intro μ _
    rw [map_mul, BD.eta_inv, hηη0, map_mul, map_inv₀]
    have : algebraMap F L μ * (algebraMap F L η0)⁻¹ * (algebraMap F L η0 * t) = algebraMap F L μ * t := by
      have : algebraMap F L η0 ≠ 0 := by simpa using hη00
      field_simp
    rw [this]; push_cast; ring
  have hS3 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * s + algebraMap F L μ * t)
      = ∑ μ ∈ univ.erase (0 : F), (-(ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t)) := by
    rw [← sum_erase_mul η0 hη00]
    apply sum_congr rfl; intro μ _
    rw [map_mul, hηη0, map_mul]
    have : algebraMap F L η0 * s + algebraMap F L μ * algebraMap F L η0 * t
        = algebraMap F L η0 * (s + algebraMap F L μ * t) := by ring
    rw [this]; push_cast; ring
  have hS4 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * s + algebraMap F L μ * (algebraMap F L η0 * t))
      = ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t)) := by
    apply sum_congr rfl; intro μ _
    congr 2; ring
  rw [hS2, hS3, hS4]
  -- independence of `s, t` over `F`
  have hind : ∀ α β : F, algebraMap F L α * s + algebraMap F L β * t = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    by_cases hβ : β = 0
    · subst hβ
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact ⟨by simpa using h, rfl⟩
      · exact absurd h hs0
    · exfalso; apply he
      have hβL : algebraMap F L β ≠ 0 := by simpa using hβ
      obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL (α / β)
      refine ⟨r * l / l', ?_⟩
      have h' : e * l' ^ 2 = algebraMap F L (α / β) * l ^ 2 := by
        rw [hsdef, htdef] at h
        rw [map_div₀]; field_simp; linear_combination -h
      rw [hr] at h'
      field_simp
      linear_combination h'
  have hT := two_sum_Cray c hF hL e he Lset hc hinv η0 hη0 s t hind
  have hC := sum_Cray c hF hL e he Lset hc hinv
  rw [hx] at hC
  have hq : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by linarith
  have hq2 : ((Fintype.card F : ℚ) ^ 2 + 1) ≠ 0 := by positivity
  -- `∑ C = (q - 1)/2`
  have hsum : ∑ y : L, Cray c e y = ((Fintype.card F : ℚ) - 1) / 2 := by
    apply mul_left_cancel₀ hq2; rw [hC]; ring
  rw [hsum] at hT
  have hbr : Cray c e s + Cray c e (algebraMap F L η0 * s) + Cray c e t + Cray c e (algebraMap F L η0 * t)
      + ∑ μ ∈ univ.erase (0 : F), (Cray c e (s + algebraMap F L μ * t)
          + Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t))) = 1 := by
    apply mul_left_cancel₀ hq1; rw [← hT]; ring
  rw [sum_add_distrib] at hbr
  have e1 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * t)
      + ∑ μ ∈ univ.erase (0 : F), (-(ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * t)
      = 2 * ∑ μ ∈ univ.erase (0 : F), Cray c e (s + algebraMap F L μ * t) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro μ _; ring
  have e2 : ∑ μ ∈ univ.erase (0 : F), (-(ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t))
      + ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t))
      = 2 * ∑ μ ∈ univ.erase (0 : F), Cray c e (algebraMap F L η0 * (s + algebraMap F L μ * t)) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro μ _; ring
  linear_combination e1 + e2 + 2 * hbr

include hF hL he hc hinv in
/-- **Lemma 5.1(ii).**  Of the four lines `ℓ(s,t), ℓ(s,η₀t), ℓ(η₀s,t), ℓ(η₀s,η₀t)` exactly two
belong to `L` (the number of them in `L`, counted in `ℕ`, is `2`). -/
theorem lemma51_ii (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0)
      = (2 : ℕ) := by
  have h := four_lines c hF hL e he Lset hc hinv η0 hη0 a0 ha0 hx l l' hl hl'
  have hcast : ∀ p : Prop, [Decidable p] → (((if p then 1 else 0 : ℕ)) : ℚ) = if p then (1 : ℚ) else 0 := by
    intro p _; split_ifs <;> simp
  have : (((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0)
    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0)
      : ℕ) : ℚ) = ((2 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hcast, hcast, hcast, hcast]
    rw [h]; norm_num
  exact_mod_cast this

include hF hL he hc hinv in
/-- **Lemma 5.1(iii), point form.**  Write `φ = D mod 2` (i.e. `k mod 2`) and let `O` be the set of
directions whose two rays carry the same value of `φ`.  For `l, l' ≠ 0` the direction of `s = l²`
(in `P₀`) and that of `t = -e l'²` (in `P₁`) are not both in `O`: the rays of `s, η₀s` are those of
`⟨l⟩, ⟨a₀l⟩` and the rays of `t, η₀t` those of `⟨ωl'⟩, ⟨ωa₀l'⟩`.  Hence `O ⊆ P₀` or `O ⊆ P₁`. -/
theorem lemma51_iii (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    ¬ (((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00])))
        ∧ ((kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00])))) := by
  rintro ⟨hA, hB⟩
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl hl'
  have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l (a0 * l') hl (mul_ne_zero ha00 hl')
  have i3 := lemma51_i hL Lset c hc e he hinv hF P0 X hX (a0 * l) l' (mul_ne_zero ha00 hl) hl'
  have i4 := lemma51_i hL Lset c hc e he hinv hF P0 X hX (a0 * l) (a0 * l') (mul_ne_zero ha00 hl)
    (mul_ne_zero ha00 hl')
  have h2 := lemma51_ii c hF hL e he Lset hc hinv η0 hη0 a0 ha0 hx l l' hl hl'
  -- all four indicators are congruent mod 2, hence equal, so their sum is 0 or 4
  rw [← hA] at i3 i4
  rw [← hB] at i2 i4
  have e12 : ((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2)
      = ((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2) := by
    rw [i1, i2]
  have e13 : ((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2)
      = ((if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2) := by
    rw [i1, i3]
  have e14 : ((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2)
      = ((if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2) := by
    rw [i1, i4]
  revert e12 e13 e14 h2
  split_ifs <;> decide

include hF hL he hc hinv in
theorem eta_weight_swap (y z : L) (μ : F) (hμ : μ ≠ 0) :
    ((ηF μ : ℚ) + 1) * Cray c e (y + algebraMap F L μ * z)
      = ((ηF μ : ℚ) + 1) * Cray c e (z + algebraMap F L μ⁻¹ * y) := by
  rcases quadraticChar_dichotomy hμ with h | h
  · obtain ⟨f, hf⟩ := (quadraticChar_one_iff_isSquare hμ).mp h
    have hf0 : f ≠ 0 := by rintro rfl; exact hμ (by rw [hf]; ring)
    have : y + algebraMap F L μ * z = algebraMap F L (f ^ 2) * (z + algebraMap F L μ⁻¹ * y) := by
      have hμL : algebraMap F L μ ≠ 0 := by simpa using hμ
      rw [sq, ← hf, map_inv₀]; field_simp; ring
    rw [this, Cray_sq_mul c hF hL e he Lset hc hinv f hf0]
  · rw [h]; push_cast; ring

include hF hL he hc hinv in
/-- **Lemma 5.2, first identity** (in terms of `C = u/q`): for `s = l²`, `t = -e l'²` and `a₀² = η₀`,
`2 ∑_{μ ∈ F} C(t + μ s) + (C(s) + C(η₀ s)) = χ(s,t) + χ(η₀ s,t)`; here `C(s) + C(η₀s) = w(d)/q`
for the direction `d = ⟨s⟩`. -/
theorem lemma52 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    2 * ∑ μ : F, Cray c e (-e * l' ^ 2 + algebraMap F L μ * l ^ 2)
      + (Cray c e (l ^ 2) + Cray c e (algebraMap F L η0 * l ^ 2))
    = (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
      + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  rw [line_Cray c hF hL e he Lset hc hinv l l' hl hl',
    line_Cray c hF hL e he Lset hc hinv (a0 * l) l' (mul_ne_zero ha00 hl) hl']
  have hsq : (a0 * l) ^ 2 = algebraMap F L η0 * l ^ 2 := by rw [← ha0]; ring
  rw [hsq]
  set s := l ^ 2 with hsdef
  set t := -e * l' ^ 2 with htdef
  -- first line
  have h1 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * t)
      = ∑ ν ∈ univ.erase (0 : F), ((ηF ν : ℚ) + 1) * Cray c e (t + algebraMap F L ν * s) := by
    rw [sum_congr rfl (fun μ hμ => eta_weight_swap c hF hL e he Lset hc hinv s t μ (ne_of_mem_erase hμ))]
    apply Finset.sum_nbij' (fun μ => μ⁻¹) (fun ν => ν⁻¹)
    · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢; exact inv_ne_zero hμ
    · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢; exact inv_ne_zero hμ
    · intro μ _; simp
    · intro μ _; simp
    · intro μ _; simp only [BD.eta_inv]
  -- third line
  have h3 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (algebraMap F L η0 * s + algebraMap F L μ * t)
      = ∑ ν ∈ univ.erase (0 : F), (-(ηF ν : ℚ) + 1) * Cray c e (t + algebraMap F L ν * s) := by
    rw [sum_congr rfl (fun μ hμ => eta_weight_swap c hF hL e he Lset hc hinv
      (algebraMap F L η0 * s) t μ (ne_of_mem_erase hμ))]
    apply Finset.sum_nbij' (fun μ => μ⁻¹ * η0) (fun ν => (ν * η0⁻¹)⁻¹)
    · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢; exact mul_ne_zero (inv_ne_zero hμ) hη00
    · intro μ hμ; simp only [mem_erase, mem_univ, and_true] at hμ ⊢
      exact inv_ne_zero (mul_ne_zero hμ (inv_ne_zero hη00))
    · intro μ hμ; field_simp
    · intro ν hν; field_simp
    · intro μ hμ
      have hμ0 : μ ≠ 0 := ne_of_mem_erase hμ
      rw [map_mul, BD.eta_inv, hηη0, map_mul, map_inv₀]
      have : (algebraMap F L μ)⁻¹ * (algebraMap F L η0 * s) = (algebraMap F L μ)⁻¹ * algebraMap F L η0 * s := by
        ring
      rw [this]
      push_cast; ring
  rw [h1, h3]
  -- the full sum over `μ ∈ F`
  have hfull : ∑ μ : F, Cray c e (t + algebraMap F L μ * s)
      = Cray c e t + ∑ μ ∈ univ.erase (0 : F), Cray c e (t + algebraMap F L μ * s) := by
    rw [← Finset.add_sum_erase univ (fun μ : F => Cray c e (t + algebraMap F L μ * s)) (mem_univ (0 : F))]
    simp
  have hcomb : ∑ ν ∈ univ.erase (0 : F), ((ηF ν : ℚ) + 1) * Cray c e (t + algebraMap F L ν * s)
      + ∑ ν ∈ univ.erase (0 : F), (-(ηF ν : ℚ) + 1) * Cray c e (t + algebraMap F L ν * s)
      = 2 * ∑ ν ∈ univ.erase (0 : F), Cray c e (t + algebraMap F L ν * s) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro ν _; ring
  rw [hfull]
  linear_combination -hcomb

end BD.FieldModel
