import BD.Lemma54
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Theorem 1.4: equation (5) and the special quadric

* `equation5`, `equation5_P1`: if `O = {o}` (`o ∈ P₀` resp. `o ∈ P₁`) and `a = a_o`, then
  `C(y) − C(η₀ y) = (ε_o/q) η(a(y))` for all `y ∈ L`, i.e. `u⁻(z) = ε_o η(a_o(z))` — equation (5).
* `theorem14a`, `theorem14a_points`, `theorem14a_unique`: **Theorem 1.4(a)** — there are a
  non-zero form `a` (the special quadric `Q = {a ∘ ν = 0}`) and `ε = ±1` with
  `c(P) − c(σP) = (ε/q) η(Φ_a(P))`; the quadric is unique.  The direction `o` comes from Lemma 5.4.
* `lineSum_of_points`, `tangents_of_lineSum`, `mem_image_sigma_iff`: the steps of **Theorem 1.4(b)**,
  `L △ L^σ = Tan(Q)` and `L ∩ Tan(Q) = T^ε(Q)`.
* `theorem14`: **Theorem 1.4** as stated in the paper (hypothesis `0 < x < q²+1`), parts (a) and (b).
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

variable (c : ℙ F (L × L) → ℚ)
variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
  (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L)))
  (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
  (hinv : C0Invariant e Lset)

/-- A non-zero linear form on `L` vanishing at a given vector. -/
theorem exists_form_vanishing (hL : Fintype.card L = Fintype.card F ^ 2) (z : L) :
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ a z = 0 := by
  have hlt : (F ∙ z) < ⊤ := by
    rw [lt_top_iff_ne_top]; intro h
    have h1 := finrank_span_le_card (R := F) ({z} : Set L)
    rw [h, finrank_top, card_L_eq hL] at h1
    simp at h1
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨f, hf, ?_⟩
  have : f z ∈ (F ∙ z).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self z)
  rw [hmap] at this; simpa using this

include hF hL he hc hinv in
theorem affine_sum_notO (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (P0 : ℙ F (L × L))
    (V Z : L) (hZ : Z ≠ 0) (hV : ∀ κ : F, V ≠ algebraMap F L κ * Z)
    (hOs : ∀ l : L, ∀ hl : l ≠ 0, Z = l * l → (kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00])))
    (hOt : ∀ l' : L, ∀ hl' : l' ≠ 0, -e * l' ^ 2 = Z → (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00]))) :
    2 * ∑ μ : F, Cray c e (V + algebraMap F L μ * Z) + (Cray c e Z + Cray c e (algebraMap F L η0 * Z)) = 1 := by
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
  have hme : quadraticChar L (-e) = -1 := by
    rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
  -- a non-square `t ≠ 0` is `-e l'²`
  have hns : ∀ t : L, t ≠ 0 → ¬ IsSquare t → ∃ l' : L, l' ≠ 0 ∧ -e * l' ^ 2 = t := by
    intro t ht0 hts
    have hq : IsSquare (t / (-e)) := by
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero ht0 (neg_ne_zero.mpr he0)), div_eq_mul_inv,
        map_mul, BD.eta_inv, hme, quadraticChar_neg_one_iff_not_isSquare.mpr hts]
      norm_num
    obtain ⟨l', hl'⟩ := hq
    have hl'0 : l' ≠ 0 := by
      rintro rfl; apply ht0; rw [mul_zero, div_eq_zero_iff] at hl'
      rcases hl' with h | h
      · exact h
      · exact absurd h (neg_ne_zero.mpr he0)
    exact ⟨l', hl'0, by field_simp at hl'; linear_combination hl'⟩
  -- shifting along the line
  have hshift : ∀ μ0 : F, ∑ μ : F, Cray c e ((V + algebraMap F L μ0 * Z) + algebraMap F L μ * Z)
      = ∑ μ : F, Cray c e (V + algebraMap F L μ * Z) := by
    intro μ0
    exact Fintype.sum_bijective (fun μ : F => μ + μ0)
      ⟨fun x y h => by simpa using h, fun ν => ⟨ν - μ0, by ring⟩⟩ _ _
      (fun μ => by congr 1; rw [map_add]; ring)
  by_cases hZs : IsSquare Z
  · obtain ⟨l, hl⟩ := hZs
    have hl0 : l ≠ 0 := by rintro rfl; exact hZ (by rw [hl]; ring)
    obtain ⟨-, μ0, hμ0⟩ := affine_line_square_nonsquare hF hL V Z hZ hV
    have ht0 : V + algebraMap F L μ0 * Z ≠ 0 := by rintro h; apply hμ0; rw [h]; exact ⟨0, by ring⟩
    obtain ⟨l', hl'0, hl'⟩ := hns _ ht0 hμ0
    have h52 := lemma52 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl0 hl'0
    have hsum : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
        + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
      apply chi_sum_one
      have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl0 hl'0
      have i3 := lemma51_i hL Lset c hc e he hinv hF P0 X hX (a0 * l) l' (mul_ne_zero ha00 hl0) hl'0
      rw [i1, i3]
      have := zmod2_ne_iff _ _ (hOs l hl0 hl)
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination this + ((kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'0])) : ZMod 2)
        + (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)) * h2
    rw [hsum, hl'] at h52
    have hZl : l ^ 2 = Z := by rw [hl]; ring
    rw [hZl] at h52
    rw [← hshift μ0]
    exact h52
  · obtain ⟨l', hl'0, hl'⟩ := hns Z hZ hZs
    obtain ⟨⟨μ0, hμ0⟩, -⟩ := affine_line_square_nonsquare hF hL V Z hZ hV
    obtain ⟨l, hl⟩ := hμ0
    have hl0 : l ≠ 0 := by
      rintro rfl; apply hV (-μ0)
      have : V + algebraMap F L μ0 * Z = 0 := by rw [hl]; ring
      rw [map_neg]; linear_combination this
    have h52 := lemma52_second c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl0 hl'0
    have hsum : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
        + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
      apply chi_sum_one
      have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl0 hl'0
      have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l (a0 * l') hl0 (mul_ne_zero ha00 hl'0)
      rw [i1, i2]
      have := zmod2_ne_iff _ _ (hOt l' hl'0 hl')
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination this + ((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl0])) : ZMod 2)
        + (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)) * h2
    rw [hsum, hl'] at h52
    have hsl : l ^ 2 = V + algebraMap F L μ0 * Z := by rw [hl]; ring
    rw [hsl, hshift μ0] at h52
    exact h52


include hF hL he hc hinv in
/-- **Equation (5) / Theorem 1.4(a).**  Let `o = ⟨l²⟩ ∈ P₀` lie in `O` (`φ⟨l⟩ = φ⟨a₀l⟩`) and let
`a = a_o` (`a ≠ 0`, `a(l²) = 0`).  Then there is `ε = ±1` with
`C(y) - C(η₀ y) = (ε/q) η(a(y))` for every `y ∈ L`. -/
theorem equation5 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l : L) (hl : l ≠ 0)
    (hO : ((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00]))))
    (a : L →ₗ[F] F) (ha : a ≠ 0) (has : a (l ^ 2) = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ y : L,
      Cray c e y - Cray c e (algebraMap F L η0 * y) = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ) := by
  obtain ⟨ε, hε, H⟩ := lemma53 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l hl hO a ha has
  refine ⟨ε, hε, ?_⟩
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hη0L : algebraMap F L η0 ≠ 0 := by simpa using hη00
  have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set s := l ^ 2 with hsdef
  have hs0 : s ≠ 0 := pow_ne_zero 2 hl
  set w := Cray c e s + Cray c e (algebraMap F L η0 * s)
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  -- `ker a = F s`
  obtain ⟨z0', -, -, hker⟩ := ker_one_dim hL a ha
  have hkerS : ∀ y : L, a y = 0 → ∃ κ : F, y = algebraMap F L κ * s := by
    intro y hy
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs0; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  have hamul : ∀ (κ : F) (y : L), a (algebraMap F L κ * y) = κ * a y := by
    intro κ y; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  -- (o-lines) for `a V ≠ 0`: `2 ∑_μ C(V + μ s) + w = 2 [η(a V) = ε]`
  have hoLine : ∀ V : L, a V ≠ 0 → 2 * ∑ μ : F, Cray c e (V + algebraMap F L μ * s) + w
      = 2 * (if ηF (a V) = ε then (1 : ℚ) else 0) := by
    intro V haV
    have hvnot : ∀ κ : F, V ≠ algebraMap F L κ * s := by
      intro κ h; apply haV; rw [h, hamul, has, mul_zero]
    obtain ⟨-, μ0, hμ0⟩ := affine_line_square_nonsquare hF hL V s hs0 hvnot
    -- the non-square `t = V + μ₀ s = -e l'²`
    obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
    have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
    have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
    have hme : quadraticChar L (-e) = -1 := by
      rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
    have ht0 : V + algebraMap F L μ0 * s ≠ 0 := by rintro h; apply hμ0; rw [h]; exact ⟨0, by ring⟩
    have hq : IsSquare ((V + algebraMap F L μ0 * s) / (-e)) := by
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero ht0 (neg_ne_zero.mpr he0)), div_eq_mul_inv,
        map_mul, BD.eta_inv, hme, quadraticChar_neg_one_iff_not_isSquare.mpr hμ0]
      norm_num
    obtain ⟨l', hl'⟩ := hq
    have hl'0 : l' ≠ 0 := by
      rintro rfl; apply ht0; rw [mul_zero, div_eq_zero_iff] at hl'
      rcases hl' with h | h
      · exact h
      · exact absurd h (neg_ne_zero.mpr he0)
    have htl : -e * l' ^ 2 = V + algebraMap F L μ0 * s := by field_simp at hl'; linear_combination hl'
    -- Lemma 5.2 with the parity of `o ∈ O`
    have h52 := lemma52 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl hl'0
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl hl'0
    have i3 := lemma51_i hL Lset c hc e he hinv hF P0 X hX (a0 * l) l' (mul_ne_zero ha00 hl) hl'0
    rw [← hO] at i3
    have hpar := chi_eq_of_parity c hF hL e he Lset hc hinv _ _ (i1.trans i3.symm)
    rw [← hpar] at h52
    have hH := H l' hl'0
    have haeq : a (-e * l' ^ 2) = a V := by rw [htl, map_add, hamul, has, mul_zero, add_zero]
    rw [haeq] at hH
    have hχ : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
        = if ηF (a V) = ε then 1 else 0 := if_congr hH rfl rfl
    rw [hχ, htl] at h52
    have hshift : ∑ μ : F, Cray c e ((V + algebraMap F L μ0 * s) + algebraMap F L μ * s)
        = ∑ μ : F, Cray c e (V + algebraMap F L μ * s) :=
      Fintype.sum_bijective (fun μ : F => μ + μ0)
        ⟨fun x y h => by simpa using h, fun ν => ⟨ν - μ0, by ring⟩⟩ _ _
        (fun μ => by congr 1; rw [map_add]; ring)
    rw [hshift] at h52
    simp only [w]; linear_combination h52
  -- every other direction is not in `O`
  have hnotO_s : ∀ Z : L, a Z ≠ 0 → ∀ l2 : L, ∀ hl2 : l2 ≠ 0, Z = l2 * l2 →
      (kD Lset P0 (Projectivization.mk F ((l2, 0) : L × L) (by simp [hl2])) : ZMod 2)
        ≠ kD Lset P0 (Projectivization.mk F ((a0 * l2, 0) : L × L) (by simp [hl2, ha00])) := by
    intro Z haZ l2 hl2 hZ hO2
    obtain ⟨a2, ha2, ha2s⟩ := exists_form_vanishing hL (l2 ^ 2)
    apply O_P0_le_one c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l l2 hl hl2 ?_ hO hO2 a a2 ha ha2 has ha2s
    intro κ h
    apply haZ
    rw [hZ, show l2 * l2 = l2 ^ 2 by ring, h, hamul, ← hsdef, has, mul_zero]
  have hnotO_t : ∀ l' : L, ∀ hl' : l' ≠ 0,
      (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
        ≠ kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00])) := by
    intro l' hl' hO'
    exact lemma51_iii c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l l' hl hl' ⟨hO, hO'⟩
  -- Radon inversion on `L = F·1 ⊕ F·e`
  let Cm : L → ℚ := fun y => Cray c e y - Cray c e (algebraMap F L η0 * y)
  let hf : L → ℚ := fun y => (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ)
  let T : F × F → L := fun p => algebraMap F L p.1 * 1 + algebraMap F L p.2 * e
  have hind : ∀ α β : F, algebraMap F L α * 1 + algebraMap F L β * e = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    by_cases hβ : β = 0
    · subst hβ; simp only [map_zero, zero_mul, add_zero, mul_one] at h
      exact ⟨by simpa using h, rfl⟩
    · exfalso; apply he
      obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL (-α / β)
      refine ⟨r, ?_⟩
      rw [← hr, map_div₀, map_neg]
      have hβL : algebraMap F L β ≠ 0 := by simpa using hβ
      field_simp; linear_combination h
  have hTinj : Function.Injective T := by
    intro p p' h
    have := hind (p.1 - p'.1) (p.2 - p'.2) (by
      simp only [T] at h; simp only [map_sub]; linear_combination h)
    exact Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2)
  have hTbij : Function.Bijective T := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hTinj, by rw [Fintype.card_prod, hL, sq]⟩
  have hTlin : ∀ (v d : F × F) (t : F), T (v + t • d) = T v + algebraMap F L t * T d := by
    intro v d t
    simp only [T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add, map_mul]
    ring
  -- `Cm` along a line through `0`
  have hCm0 : ∀ V Z : L, (∃ κ : F, V = algebraMap F L κ * Z) → ∑ t : F, Cm (V + algebraMap F L t * Z) = 0 := by
    rintro V Z ⟨κ, hκ⟩
    simp only [Cm, sum_sub_distrib]
    have h1 : ∑ t : F, Cray c e (V + algebraMap F L t * Z) = ∑ t : F, Cray c e (algebraMap F L t * Z) := by
      rw [hκ]
      exact Fintype.sum_bijective (fun t : F => κ + t)
        ⟨fun x y h => by simpa using h, fun t' => ⟨t' - κ, by ring⟩⟩ _ _
        (fun t => by congr 1; rw [map_add]; ring)
    have h2 : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
        = ∑ t : F, Cray c e (algebraMap F L t * Z) := by
      rw [hκ]
      exact Fintype.sum_bijective (fun t : F => η0 * (κ + t))
        ⟨fun x y h => by simpa [hη00] using h, fun t' => ⟨t' / η0 - κ, by field_simp; ring⟩⟩ _ _
        (fun t => by congr 1; rw [map_mul, map_add]; ring)
    rw [h1, h2, sub_self]
  have hline : ∀ v d : F × F, d ≠ 0 → ∑ t : F, (Cm (T (v + t • d)) - hf (T (v + t • d))) = 0 := by
    intro v d hd
    have hZ : T d ≠ 0 := by
      intro h; apply hd; apply hTinj; rw [h]; simp [T]
    simp_rw [hTlin]
    rw [sum_sub_distrib]
    set V := T v
    set Z := T d
    have hfsum : ∀ t : F, hf (V + algebraMap F L t * Z) = (ε : ℚ) / Fintype.card F * (ηF (a V + t * a Z) : ℚ) := by
      intro t; simp only [hf]; rw [map_add, hamul]
    simp_rw [hfsum]
    rw [← mul_sum]
    by_cases haZ : a Z = 0
    · obtain ⟨κ, hκ⟩ := hkerS Z haZ
      have hκ0 : κ ≠ 0 := by rintro rfl; apply hZ; rw [hκ]; simp
      by_cases haV : a V = 0
      · -- a line through `0` inside `o`
        obtain ⟨κ', hκ'⟩ := hkerS V haV
        have hVZ : ∃ κ'' : F, V = algebraMap F L κ'' * Z := ⟨κ' / κ, by
          rw [hκ', hκ, map_div₀]; have : algebraMap F L κ ≠ 0 := by simpa using hκ0
          field_simp⟩
        rw [hCm0 V Z hVZ, haV, haZ]; simp
      · -- a line of direction `o` not through `0`
        have hS1 : ∑ t : F, Cray c e (V + algebraMap F L t * Z) = ∑ μ : F, Cray c e (V + algebraMap F L μ * s) := by
          rw [hκ]
          exact Fintype.sum_bijective (fun t : F => t * κ)
            ⟨fun x y h => by simpa [hκ0] using h, fun μ => ⟨μ / κ, by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul]; ring)
        have hS2 : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
            = ∑ μ : F, Cray c e (algebraMap F L η0 * V + algebraMap F L μ * s) := by
          rw [hκ]
          exact Fintype.sum_bijective (fun t : F => η0 * t * κ)
            ⟨fun x y h => by simpa [hκ0, hη00] using h, fun μ => ⟨μ / (η0 * κ), by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul, map_mul]; ring)
        have haη0V : a (algebraMap F L η0 * V) ≠ 0 := by rw [hamul]; exact mul_ne_zero hη00 haV
        have e1 := hoLine V haV
        have e2 := hoLine _ haη0V
        rw [hamul, map_mul, hηη0] at e2
        simp only [Cm, sum_sub_distrib]
        rw [hS1, hS2, haZ]
        simp only [mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]
        have hηV := quadraticChar_dichotomy haV
        have hS1' : ∑ μ : F, Cray c e (V + algebraMap F L μ * s)
            = (if ηF (a V) = ε then (1 : ℚ) else 0) - w / 2 := by linarith
        have hS2' : ∑ μ : F, Cray c e (algebraMap F L η0 * V + algebraMap F L μ * s)
            = (if -1 * ηF (a V) = ε then (1 : ℚ) else 0) - w / 2 := by linarith
        rw [hS1', hS2']
        field_simp
        rcases hε with rfl | rfl <;> rcases hηV with h | h <;> rw [h] <;> norm_num <;> ring
    · -- a direction `≠ o`: the line sums of `C` and of `C(η₀ ·)` agree
      rw [show ∑ t : F, (ηF (a V + t * a Z) : ℚ) = 0 by
        have := sum_eta_affine hF (a V) (a Z) haZ
        exact_mod_cast this, mul_zero, sub_zero]
      by_cases hVZ : ∃ κ : F, V = algebraMap F L κ * Z
      · exact hCm0 V Z hVZ
      · push_neg at hVZ
        have hV' : ∀ κ : F, algebraMap F L η0 * V ≠ algebraMap F L κ * Z := by
          intro κ h; apply hVZ (κ / η0)
          rw [map_div₀]; field_simp; linear_combination h
        have e1 := affine_sum_notO c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0 V Z hZ hVZ
          (hnotO_s Z haZ) (fun l' hl' _ => hnotO_t l' hl')
        have e2 := affine_sum_notO c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0
          (algebraMap F L η0 * V) Z hZ hV' (hnotO_s Z haZ) (fun l' hl' _ => hnotO_t l' hl')
        have hη0sum : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
            = ∑ t : F, Cray c e (algebraMap F L η0 * V + algebraMap F L t * Z) := by
          exact Fintype.sum_bijective (fun t : F => η0 * t)
            ⟨fun x y h => by simpa [hη00] using h, fun t' => ⟨t' / η0, by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul]; ring)
        simp only [Cm, sum_sub_distrib]
        rw [hη0sum]
        linear_combination (e1 - e2) / 2
  have hzero := radon_inversion (fun p => Cm (T p) - hf (T p)) hline
  intro y
  obtain ⟨p, rfl⟩ := hTbij.2 y
  have := hzero p
  simp only [Cm, hf] at this
  linarith

include hF hL he hc hinv in
/-- **Equation (5) / Theorem 1.4(a), case `o ∈ P₁`.**  Let `o = ⟨-e l'²⟩ ∈ P₁` lie in `O`
(`φ⟨ωl'⟩ = φ⟨ωa₀l'⟩`) and let `a = a_o` (`a ≠ 0`, `a(-e l'²) = 0`).  Then there is `ε = ±1` with
`C(y) - C(η₀ y) = (ε/q) η(a(y))` for every `y ∈ L`. -/
theorem equation5_P1 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l' : L) (hl' : l' ≠ 0)
    (hO : ((kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00]))))
    (a : L →ₗ[F] F) (ha : a ≠ 0) (has : a (-e * l' ^ 2) = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ y : L,
      Cray c e y - Cray c e (algebraMap F L η0 * y) = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ) := by
  obtain ⟨ε, hε, H⟩ := lemma53_P1 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l' hl' hO a ha has
  refine ⟨ε, hε, ?_⟩
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hη0L : algebraMap F L η0 ≠ 0 := by simpa using hη00
  have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set s := -e * l' ^ 2 with hsdef
  have hs0 : s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he0) (pow_ne_zero 2 hl')
  set w := Cray c e s + Cray c e (algebraMap F L η0 * s)
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  -- `ker a = F s`
  obtain ⟨z0', -, -, hker⟩ := ker_one_dim hL a ha
  have hkerS : ∀ y : L, a y = 0 → ∃ κ : F, y = algebraMap F L κ * s := by
    intro y hy
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs0; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  have hamul : ∀ (κ : F) (y : L), a (algebraMap F L κ * y) = κ * a y := by
    intro κ y; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  -- (o-lines) for `a V ≠ 0`: `2 ∑_μ C(V + μ s) + w = 2 [η(a V) = ε]`
  have hoLine : ∀ V : L, a V ≠ 0 → 2 * ∑ μ : F, Cray c e (V + algebraMap F L μ * s) + w
      = 2 * (if ηF (a V) = ε then (1 : ℚ) else 0) := by
    intro V haV
    have hvnot : ∀ κ : F, V ≠ algebraMap F L κ * s := by
      intro κ h; apply haV; rw [h, hamul, has, mul_zero]
    obtain ⟨⟨μ0, hμ0⟩, -⟩ := affine_line_square_nonsquare hF hL V s hs0 hvnot
    obtain ⟨l, hl⟩ := hμ0
    have hl0 : l ≠ 0 := by
      rintro rfl
      apply hvnot (-μ0)
      rw [map_neg]; linear_combination hl
    have htl : l ^ 2 = V + algebraMap F L μ0 * s := by rw [hl]; ring
    have h52 := lemma52_second c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl0 hl'
    rw [← hsdef] at h52
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl0 hl'
    have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l (a0 * l') hl0 (mul_ne_zero ha00 hl')
    rw [← hO] at i2
    have hpar := chi_eq_of_parity c hF hL e he Lset hc hinv _ _ (i1.trans i2.symm)
    rw [← hpar] at h52
    have hH := H l hl0
    have haeq : a (l ^ 2) = a V := by rw [htl, map_add, hamul, has, mul_zero, add_zero]
    rw [haeq] at hH
    have hχ : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
        = if ηF (a V) = ε then 1 else 0 := if_congr hH rfl rfl
    rw [hχ, htl] at h52
    have hshift : ∑ μ : F, Cray c e ((V + algebraMap F L μ0 * s) + algebraMap F L μ * s)
        = ∑ μ : F, Cray c e (V + algebraMap F L μ * s) :=
      Fintype.sum_bijective (fun μ : F => μ + μ0)
        ⟨fun x y h => by simpa using h, fun ν => ⟨ν - μ0, by ring⟩⟩ _ _
        (fun μ => by congr 1; rw [map_add]; ring)
    rw [hshift] at h52
    simp only [w]; linear_combination h52
  -- every other direction is not in `O`
  have hnotO_s : ∀ l2 : L, ∀ hl2 : l2 ≠ 0,
      (kD Lset P0 (Projectivization.mk F ((l2, 0) : L × L) (by simp [hl2])) : ZMod 2)
        ≠ kD Lset P0 (Projectivization.mk F ((a0 * l2, 0) : L × L) (by simp [hl2, ha00])) := by
    intro l2 hl2 hO2
    exact lemma51_iii c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l2 l' hl2 hl' ⟨hO2, hO⟩
  have hnotO_t : ∀ Z : L, a Z ≠ 0 → ∀ l2 : L, ∀ hl2 : l2 ≠ 0, -e * l2 ^ 2 = Z →
      (kD Lset P0 (Projectivization.mk F ((0, l2) : L × L) (by simp [hl2])) : ZMod 2)
        ≠ kD Lset P0 (Projectivization.mk F ((0, a0 * l2) : L × L) (by simp [hl2, ha00])) := by
    intro Z haZ l2 hl2 hZ hO2
    obtain ⟨a2, ha2, ha2s⟩ := exists_form_vanishing hL (-e * l2 ^ 2)
    apply O_P1_le_one c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l' l2 hl' hl2 ?_ hO hO2 a a2 ha ha2 has ha2s
    intro κ h
    apply haZ
    rw [← hZ, h, hamul, ← hsdef, has, mul_zero]
  -- Radon inversion on `L = F·1 ⊕ F·e`
  let Cm : L → ℚ := fun y => Cray c e y - Cray c e (algebraMap F L η0 * y)
  let hf : L → ℚ := fun y => (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ)
  let T : F × F → L := fun p => algebraMap F L p.1 * 1 + algebraMap F L p.2 * e
  have hind : ∀ α β : F, algebraMap F L α * 1 + algebraMap F L β * e = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    by_cases hβ : β = 0
    · subst hβ; simp only [map_zero, zero_mul, add_zero, mul_one] at h
      exact ⟨by simpa using h, rfl⟩
    · exfalso; apply he
      obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL (-α / β)
      refine ⟨r, ?_⟩
      rw [← hr, map_div₀, map_neg]
      have hβL : algebraMap F L β ≠ 0 := by simpa using hβ
      field_simp; linear_combination h
  have hTinj : Function.Injective T := by
    intro p p' h
    have := hind (p.1 - p'.1) (p.2 - p'.2) (by
      simp only [T] at h; simp only [map_sub]; linear_combination h)
    exact Prod.ext (sub_eq_zero.mp this.1) (sub_eq_zero.mp this.2)
  have hTbij : Function.Bijective T := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hTinj, by rw [Fintype.card_prod, hL, sq]⟩
  have hTlin : ∀ (v d : F × F) (t : F), T (v + t • d) = T v + algebraMap F L t * T d := by
    intro v d t
    simp only [T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add, map_mul]
    ring
  -- `Cm` along a line through `0`
  have hCm0 : ∀ V Z : L, (∃ κ : F, V = algebraMap F L κ * Z) → ∑ t : F, Cm (V + algebraMap F L t * Z) = 0 := by
    rintro V Z ⟨κ, hκ⟩
    simp only [Cm, sum_sub_distrib]
    have h1 : ∑ t : F, Cray c e (V + algebraMap F L t * Z) = ∑ t : F, Cray c e (algebraMap F L t * Z) := by
      rw [hκ]
      exact Fintype.sum_bijective (fun t : F => κ + t)
        ⟨fun x y h => by simpa using h, fun t' => ⟨t' - κ, by ring⟩⟩ _ _
        (fun t => by congr 1; rw [map_add]; ring)
    have h2 : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
        = ∑ t : F, Cray c e (algebraMap F L t * Z) := by
      rw [hκ]
      exact Fintype.sum_bijective (fun t : F => η0 * (κ + t))
        ⟨fun x y h => by simpa [hη00] using h, fun t' => ⟨t' / η0 - κ, by field_simp; ring⟩⟩ _ _
        (fun t => by congr 1; rw [map_mul, map_add]; ring)
    rw [h1, h2, sub_self]
  have hline : ∀ v d : F × F, d ≠ 0 → ∑ t : F, (Cm (T (v + t • d)) - hf (T (v + t • d))) = 0 := by
    intro v d hd
    have hZ : T d ≠ 0 := by
      intro h; apply hd; apply hTinj; rw [h]; simp [T]
    simp_rw [hTlin]
    rw [sum_sub_distrib]
    set V := T v
    set Z := T d
    have hfsum : ∀ t : F, hf (V + algebraMap F L t * Z) = (ε : ℚ) / Fintype.card F * (ηF (a V + t * a Z) : ℚ) := by
      intro t; simp only [hf]; rw [map_add, hamul]
    simp_rw [hfsum]
    rw [← mul_sum]
    by_cases haZ : a Z = 0
    · obtain ⟨κ, hκ⟩ := hkerS Z haZ
      have hκ0 : κ ≠ 0 := by rintro rfl; apply hZ; rw [hκ]; simp
      by_cases haV : a V = 0
      · -- a line through `0` inside `o`
        obtain ⟨κ', hκ'⟩ := hkerS V haV
        have hVZ : ∃ κ'' : F, V = algebraMap F L κ'' * Z := ⟨κ' / κ, by
          rw [hκ', hκ, map_div₀]; have : algebraMap F L κ ≠ 0 := by simpa using hκ0
          field_simp⟩
        rw [hCm0 V Z hVZ, haV, haZ]; simp
      · -- a line of direction `o` not through `0`
        have hS1 : ∑ t : F, Cray c e (V + algebraMap F L t * Z) = ∑ μ : F, Cray c e (V + algebraMap F L μ * s) := by
          rw [hκ]
          exact Fintype.sum_bijective (fun t : F => t * κ)
            ⟨fun x y h => by simpa [hκ0] using h, fun μ => ⟨μ / κ, by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul]; ring)
        have hS2 : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
            = ∑ μ : F, Cray c e (algebraMap F L η0 * V + algebraMap F L μ * s) := by
          rw [hκ]
          exact Fintype.sum_bijective (fun t : F => η0 * t * κ)
            ⟨fun x y h => by simpa [hκ0, hη00] using h, fun μ => ⟨μ / (η0 * κ), by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul, map_mul]; ring)
        have haη0V : a (algebraMap F L η0 * V) ≠ 0 := by rw [hamul]; exact mul_ne_zero hη00 haV
        have e1 := hoLine V haV
        have e2 := hoLine _ haη0V
        rw [hamul, map_mul, hηη0] at e2
        simp only [Cm, sum_sub_distrib]
        rw [hS1, hS2, haZ]
        simp only [mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]
        have hηV := quadraticChar_dichotomy haV
        have hS1' : ∑ μ : F, Cray c e (V + algebraMap F L μ * s)
            = (if ηF (a V) = ε then (1 : ℚ) else 0) - w / 2 := by linarith
        have hS2' : ∑ μ : F, Cray c e (algebraMap F L η0 * V + algebraMap F L μ * s)
            = (if -1 * ηF (a V) = ε then (1 : ℚ) else 0) - w / 2 := by linarith
        rw [hS1', hS2']
        field_simp
        rcases hε with rfl | rfl <;> rcases hηV with h | h <;> rw [h] <;> norm_num <;> ring
    · -- a direction `≠ o`: the line sums of `C` and of `C(η₀ ·)` agree
      rw [show ∑ t : F, (ηF (a V + t * a Z) : ℚ) = 0 by
        have := sum_eta_affine hF (a V) (a Z) haZ
        exact_mod_cast this, mul_zero, sub_zero]
      by_cases hVZ : ∃ κ : F, V = algebraMap F L κ * Z
      · exact hCm0 V Z hVZ
      · push_neg at hVZ
        have hV' : ∀ κ : F, algebraMap F L η0 * V ≠ algebraMap F L κ * Z := by
          intro κ h; apply hVZ (κ / η0)
          rw [map_div₀]; field_simp; linear_combination h
        have e1 := affine_sum_notO c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0 V Z hZ hVZ
          (fun l2 hl2 _ => hnotO_s l2 hl2) (hnotO_t Z haZ)
        have e2 := affine_sum_notO c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0
          (algebraMap F L η0 * V) Z hZ hV' (fun l2 hl2 _ => hnotO_s l2 hl2) (hnotO_t Z haZ)
        have hη0sum : ∑ t : F, Cray c e (algebraMap F L η0 * (V + algebraMap F L t * Z))
            = ∑ t : F, Cray c e (algebraMap F L η0 * V + algebraMap F L t * Z) := by
          exact Fintype.sum_bijective (fun t : F => η0 * t)
            ⟨fun x y h => by simpa [hη00] using h, fun t' => ⟨t' / η0, by field_simp⟩⟩ _ _
            (fun t => by congr 1; rw [map_mul]; ring)
        simp only [Cm, sum_sub_distrib]
        rw [hη0sum]
        linear_combination (e1 - e2) / 2
  have hzero := radon_inversion (fun p => Cm (T p) - hf (T p)) hline
  intro y
  obtain ⟨p, rfl⟩ := hTbij.2 y
  have := hzero p
  simp only [Cm, hf] at this
  linarith


include hF hL he hc hinv in
/-- **Theorem 1.4(a), ray form.**  For a `C₀`-invariant Cameron–Liebler class with
`x = (q²+1)/2` there are a non-zero `F`-linear form `a : L → F` (it defines the special quadric
`Q = {a ∘ ν = 0}`) and a sign `ε` with `C(y) − C(η₀ y) = (ε/q) η(a(y))` for every `y ∈ L`, that is,
`c(P) − c(σP) = (ε/q) η(Φ(P))`.  Lemma 5.4 (`O_nonempty`, `lemma51_iii`) supplies the direction
`o`; the two cases are `equation5` and `equation5_P1`. -/
theorem theorem14a (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2) :
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ y : L,
      Cray c e y - Cray c e (algebraMap F L η0 * y) = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ) := by
  let P0 : ℙ F (L × L) := Projectivization.mk F ((1, 0) : L × L) (by simp)
  have hne := O_nonempty c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0
  by_cases hs : ∃ l : L, ∃ hl : l ≠ 0,
      (kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
        = kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00]))
  · obtain ⟨l, hl, hO⟩ := hs
    obtain ⟨a, ha, has⟩ := exists_form_vanishing hL (l ^ 2)
    exact ⟨a, ha, equation5 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l hl hO a ha has⟩
  · by_cases ht : ∃ l' : L, ∃ hl' : l' ≠ 0,
        (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00]))
    · obtain ⟨l', hl', hO⟩ := ht
      obtain ⟨a, ha, has⟩ := exists_form_vanishing hL (-e * l' ^ 2)
      exact ⟨a, ha, equation5_P1 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l' hl' hO a ha has⟩
    · exact absurd ⟨fun l hl h => hs ⟨l, hl, h⟩, fun l' hl' h => ht ⟨l', hl', h⟩⟩ hne

/-- **Uniqueness of the quadric in Theorem 1.4(a).**  If `(a, ε)` and `(a', ε')` both satisfy
equation (5), then `ker a = ker a'`, so they define the same quadric. -/
theorem theorem14a_unique (η0 : F) (a a' : L →ₗ[F] F) (ε ε' : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1)
    (h : ∀ y : L, Cray c e y - Cray c e (algebraMap F L η0 * y)
      = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ))
    (h' : ∀ y : L, Cray c e y - Cray c e (algebraMap F L η0 * y)
      = (ε' : ℚ) / Fintype.card F * (ηF (a' y) : ℚ)) (y : L) :
    a y = 0 ↔ a' y = 0 := by
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hE : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hE' : (ε' : ℚ) ≠ 0 := by rcases hε' with rfl | rfl <;> norm_num
  have hy := (h y).symm.trans (h' y)
  rw [← quadraticChar_eq_zero_iff (F := F), ← quadraticChar_eq_zero_iff (F := F) (a := a' y)]
  constructor
  · intro h0
    rw [h0] at hy
    have : (ε' : ℚ) / Fintype.card F * (ηF (a' y) : ℚ) = 0 := by rw [← hy]; simp
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (div_ne_zero hE' hq0)
    · exact_mod_cast h1
  · intro h0
    rw [h0] at hy
    have : (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ) = 0 := by rw [hy]; simp
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (div_ne_zero hE hq0)
    · exact_mod_cast h1


include hF hL he hc hinv in
/-- **Theorem 1.4(a), point form.**  With `a`, `ε` as in `theorem14a`: for every `σ` given by
multiplication by `b ∈ K` with `ν(b) = η₀` (an element of `C ∖ C₀`) and every point `P = ⟨v⟩`,
`c(P) − c(σP) = (ε/q) η(Φ_a(v))`, where `Φ_a = a ∘ ν` (`phiA`). -/
theorem theorem14a_points (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2) :
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (b : L × L) (hb0 : nu e b ≠ 0), nu e b = algebraMap F L η0 →
        ∀ (v : L × L) (hv : v ≠ 0),
          c (Projectivization.mk F v hv) - c (pmap (mulKEquiv e b hb0) (Projectivization.mk F v hv))
            = (ε : ℚ) / Fintype.card F * (ηF (phiA e a v) : ℚ) := by
  obtain ⟨a, ha, ε, hε, H⟩ := theorem14a c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx
  refine ⟨a, ha, ε, hε, fun b hb0 hb v hv => ?_⟩
  rw [pmap_mk, c_eq_Cray c hL e he Lset hc hinv v hv, c_eq_Cray c hL e he Lset hc hinv _ _,
    mulKEquiv_apply, nu_mulK, hb, phiA_apply]
  exact H (nu e v)


include hc in
/-- **The line identity behind Theorem 1.4(b).**  If `c(P) − c(σP) = (ε/q) η(Φ_a(P))` for every
`σ` given by multiplication by `b` with `ν(b) = η₀`, then for every line `W`:
`χ_L(W) − χ_L(σW) = (ε/q) ∑_{P ∈ W} η(Φ_a(P))`. -/
theorem lineSum_of_points (η0 : F) (a : L →ₗ[F] F) (ε : ℤ)
    (H : ∀ (b : L × L) (hb0 : nu e b ≠ 0), nu e b = algebraMap F L η0 →
        ∀ (v : L × L) (hv : v ≠ 0),
          c (Projectivization.mk F v hv) - c (pmap (mulKEquiv e b hb0) (Projectivization.mk F v hv))
            = (ε : ℚ) / Fintype.card F * (ηF (phiA e a v) : ℚ))
    (b : L × L) (hb0 : nu e b ≠ 0) (hb : nu e b = algebraMap F L η0)
    (W : Submodule F (L × L)) (hW : Module.finrank F W = 2) :
    (if W ∈ Lset then (1 : ℚ) else 0)
      - (if W.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L)) ∈ Lset
          then (1 : ℚ) else 0)
      = (ε : ℚ) / Fintype.card F * (etaSum (phiA e a) W : ℚ) := by
  set σ : (L × L) ≃ₗ[F] (L × L) := mulKEquiv e b hb0
  have h1 := hc W hW
  have h2 := hc (W.map (σ : (L × L) →ₗ[F] (L × L))) (by rw [finrank_map_eq]; exact hW)
  rw [ptsOn_map, sum_image (fun P _ R _ h => pmap_injective σ h)] at h2
  rw [← h1, ← h2, ← sum_sub_distrib, etaSum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have := H b hb0 hb P.rep P.rep_nonzero
  rwa [Projectivization.mk_rep] at this

include hF hL he in
/-- **The tangent analysis behind Theorem 1.4(b).**  If the line identity of `lineSum_of_points`
holds for a line `W`, then `W` lies in exactly one of `L` and `σ⁻¹(L)` iff `W` is a tangent of
`Q = {Φ_a = 0}`, and a tangent lies in `L` iff it is in `T^ε(Q)`. -/
theorem tangents_of_lineSum (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (b : L × L) (hb0 : nu e b ≠ 0) (W : Submodule F (L × L)) (hW : Module.finrank F W = 2)
    (key : (if W ∈ Lset then (1 : ℚ) else 0)
      - (if W.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L)) ∈ Lset
          then (1 : ℚ) else 0)
      = (ε : ℚ) / Fintype.card F * (etaSum (phiA e a) W : ℚ)) :
    (¬ (W ∈ Lset ↔ W.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L))
        ∈ Lset) ↔ W ∈ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1)) ∧
      (W ∈ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1) →
        (W ∈ Lset ↔ W ∈ tangents (phiA e a) ε)) := by
  set σW := W.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L))
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hns := phiA_noLine hF hL e he a ha W hW
  -- a tangent of sign `θ` is not a tangent of sign `-θ`
  have hT : ∀ θ θ' : ℤ, W ∈ tangents (phiA e a) θ → W ∈ tangents (phiA e a) θ' → θ = θ' := by
    rintro θ θ' ⟨-, h1, hθ⟩ ⟨-, -, hθ'⟩
    obtain ⟨P, hP, hP0⟩ := exists_off_point (phiA e a) W hW h1
    rw [← hθ P hP hP0, ← hθ' P hP hP0]
  rcases line_types (phiA e a) hF W hW hns with ⟨h2, hη⟩ | ⟨h0, hη⟩ | ⟨h1, θ, hθ, hθP⟩
  · -- secant
    rw [hη] at key
    have hnt : W ∉ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1) := by
      rintro (⟨-, h, -⟩ | ⟨-, h, -⟩) <;> omega
    refine ⟨?_, fun h => absurd h hnt⟩
    simp only [hnt, iff_false, not_not]
    constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at key
  · -- external
    rw [hη] at key
    have hnt : W ∉ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1) := by
      rintro (⟨-, h, -⟩ | ⟨-, h, -⟩) <;> omega
    refine ⟨?_, fun h => absurd h hnt⟩
    simp only [hnt, iff_false, not_not]
    constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at key
  · -- tangent of sign `θ`
    have hWθ : W ∈ tangents (phiA e a) θ := ⟨hW, h1, hθP⟩
    have hTan : W ∈ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1) := by
      rcases hθ with rfl | rfl
      · exact Or.inl hWθ
      · exact Or.inr hWθ
    rw [etaSum_tangent (phiA e a) W hW θ h1 hθP] at key
    push_cast at key
    rw [show (ε : ℚ) / Fintype.card F * (θ * Fintype.card F) = ε * θ by field_simp] at key
    refine ⟨iff_of_true ?_ hTan, fun _ => ?_⟩
    · intro hiff
      by_cases hW' : W ∈ Lset
      · have := hiff.mp hW'; simp only [hW', this, if_true, sub_self] at key
        rcases hε with rfl | rfl <;> rcases hθ with rfl | rfl <;> norm_num at key
      · have := mt hiff.mpr hW'; simp only [hW', this, if_false, sub_self] at key
        rcases hε with rfl | rfl <;> rcases hθ with rfl | rfl <;> norm_num at key
    · constructor
      · intro hW'
        have hθε : θ = ε := by
          by_cases hσ : σW ∈ Lset
          · simp only [hW', hσ, if_true, sub_self] at key
            rcases hε with rfl | rfl <;> rcases hθ with rfl | rfl <;> norm_num at key
          · simp only [hW', hσ, if_true, if_false, sub_zero] at key
            rcases hε with rfl | rfl <;> rcases hθ with rfl | rfl <;> first | rfl | (norm_num at key)
        rw [← hθε]; exact hWθ
      · intro hWε
        have hθε : θ = ε := hT θ ε hWθ hWε
        subst hθε
        by_contra hW'
        by_cases hσ : σW ∈ Lset
        · simp only [hW', hσ, if_true, if_false, zero_sub] at key
          rcases hθ with rfl | rfl <;> norm_num at key
        · simp only [hW', hσ, if_false, sub_self] at key
          rcases hθ with rfl | rfl <;> norm_num at key


/-- If `ν(b) = η₀` then `σ²` (multiplication by `b²`) lies in `C₀`; hence for a `C₀`-invariant set
of lines, `W ∈ σ(L)` iff `σ(W) ∈ L`. -/
theorem mem_image_sigma_iff (e : L) (Lset : Set (Submodule F (L × L)))
    (hinv : C0Invariant e Lset) (η0 : F) (hη00 : η0 ≠ 0) (b : L × L) (hb0 : nu e b ≠ 0)
    (hb : nu e b = algebraMap F L η0) (W : Submodule F (L × L)) :
    (∃ W' ∈ Lset, W'.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L)) = W)
      ↔ W.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L)) ∈ Lset := by
  set σ : (L × L) ≃ₗ[F] (L × L) := mulKEquiv e b hb0
  have hbb : nu e (mulK e b b) = algebraMap F L (η0 ^ 2) := by
    rw [nu_mulK, hb, map_pow, sq]
  have hsq : ∀ U : Submodule F (L × L),
      (U.map (σ : (L × L) →ₗ[F] (L × L))).map (σ : (L × L) →ₗ[F] (L × L))
        = U.map ((mulKEquiv e (mulK e b b) (by rw [hbb]; simpa using hη00) : (L × L) ≃ₗ[F] (L × L)) :
            (L × L) →ₗ[F] (L × L)) := by
    intro U
    rw [← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, σ, mulKEquiv_apply, mulK_assoc]
  have hC := hinv (mulK e b b) η0 hη00 hbb
  constructor
  · rintro ⟨W', hW', rfl⟩
    rw [hsq, hC]; exact hW'
  · intro h
    refine ⟨W.map (σ.symm : (L × L) →ₗ[F] (L × L)), ?_, map_symm_map σ W⟩
    rw [← hC, ← hsq, map_symm_map]; exact h

include hF hL he hc hinv in
/-- **Theorem 1.4.**  Let `L` be a `C₀`-invariant Cameron–Liebler line class of `PG(3,q)` with
weights `c` and `0 < x < q²+1`, and let `σ` be multiplication by `b ∈ K` with `ν(b) = η₀` (an
element of `C ∖ C₀`).  There are a non-zero `F`-linear `a : L → F` (the special quadric
`Q = {Φ_a = 0}`, `Φ_a = a ∘ ν`) and a sign `ε` such that
(a) `c(P) − c(σP) = (ε/q) η(Φ_a(P))` for every point `P`;
(b) `L △ L^σ = Tan(Q)` and `L ∩ Tan(Q) = T^ε(Q)`.
The quadric is unique (`theorem14a_unique`). -/
theorem theorem14 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hpos : 0 < ∑ P : ℙ F (L × L), c P)
    (hlt : ∑ P : ℙ F (L × L), c P < (Fintype.card F : ℚ) ^ 2 + 1) :
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ (b : L × L) (hb0 : nu e b ≠ 0), nu e b = algebraMap F L η0 →
        ∀ (v : L × L) (hv : v ≠ 0),
          c (Projectivization.mk F v hv) - c (pmap (mulKEquiv e b hb0) (Projectivization.mk F v hv))
            = (ε : ℚ) / Fintype.card F * (ηF (phiA e a v) : ℚ)) ∧
      (∀ (b : L × L) (hb0 : nu e b ≠ 0), nu e b = algebraMap F L η0 →
        ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
          (¬ (W ∈ Lset ↔ ∃ W' ∈ Lset,
              W'.map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L)) = W)
            ↔ W ∈ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1)) ∧
          (W ∈ tangents (phiA e a) 1 ∪ tangents (phiA e a) (-1) →
              (W ∈ Lset ↔ W ∈ tangents (phiA e a) ε))) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 := by
    rcases theorem12_C0 hF hL e he Lset c hc hinv with h | h | h
    · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h
    · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  obtain ⟨a, ha, ε, hε, H⟩ := theorem14a_points c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx
  refine ⟨a, ha, ε, hε, H, fun b hb0 hb W hW => ?_⟩
  rw [mem_image_sigma_iff e Lset hinv η0 hη00 b hb0 hb W]
  exact tangents_of_lineSum hF hL e he Lset a ha ε hε b hb0 W hW
    (lineSum_of_points c e Lset hc η0 a ε H b hb0 hb W hW)

end BD.FieldModel
