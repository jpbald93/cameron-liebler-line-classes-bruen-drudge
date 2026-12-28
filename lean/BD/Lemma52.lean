import BD.FourLines

/-!
# Lemma 5.2

* `lemma52_second` — the second identity: `2 ∑_{μ ∈ F} C(s + μ t) + (C(t) + C(η₀ t))
  = χ(s,t) + χ(s,η₀t)` (the first is `lemma52`);
* `affine_sum_depends` — the sum of `C` (i.e. of `u/q`) over an affine line `v + F z` of `L` not
  through `0` depends only on its direction `d = F z` and on the value of `η ∘ a_d` on the line;
* `affine_line_square_nonsquare` — every affine line of `L` not through `0` contains both a square
  and a non-square of `L`.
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

include hF hL he hc hinv in
/-- **Lemma 5.2, second identity**: `2 ∑_{μ ∈ F} C(s + μ t) + (C(t) + C(η₀ t)) = χ(s,t) + χ(s,η₀t)`. -/
theorem lemma52_second (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    2 * ∑ μ : F, Cray c e (l ^ 2 + algebraMap F L μ * (-e * l' ^ 2))
      + (Cray c e (-e * l' ^ 2) + Cray c e (algebraMap F L η0 * (-e * l' ^ 2)))
    = (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
      + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, a0 * l')]) ∈ Lset then (1 : ℚ) else 0) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  rw [line_Cray c hF hL e he Lset hc hinv l l' hl hl',
    line_Cray c hF hL e he Lset hc hinv l (a0 * l') hl (mul_ne_zero ha00 hl')]
  have hsq : -e * (a0 * l') ^ 2 = algebraMap F L η0 * (-e * l' ^ 2) := by rw [← ha0]; ring
  rw [hsq]
  set s := l ^ 2 with hsdef
  set t := -e * l' ^ 2 with htdef
  have h2 : ∑ μ ∈ univ.erase (0 : F), ((ηF μ : ℚ) + 1) * Cray c e (s + algebraMap F L μ * (algebraMap F L η0 * t))
      = ∑ ν ∈ univ.erase (0 : F), (-(ηF ν : ℚ) + 1) * Cray c e (s + algebraMap F L ν * t) := by
    rw [← sum_erase_mul η0⁻¹ (inv_ne_zero hη00)]
    apply sum_congr rfl; intro μ _
    rw [map_mul, BD.eta_inv, hηη0, map_mul, map_inv₀]
    have : algebraMap F L μ * (algebraMap F L η0)⁻¹ * (algebraMap F L η0 * t) = algebraMap F L μ * t := by
      have : algebraMap F L η0 ≠ 0 := by simpa using hη00
      field_simp
    rw [this]; push_cast; ring
  rw [h2]
  have hfull : ∑ μ : F, Cray c e (s + algebraMap F L μ * t)
      = Cray c e s + ∑ μ ∈ univ.erase (0 : F), Cray c e (s + algebraMap F L μ * t) := by
    rw [← Finset.add_sum_erase univ (fun μ : F => Cray c e (s + algebraMap F L μ * t)) (mem_univ (0 : F))]
    simp
  have hcomb : ∑ ν ∈ univ.erase (0 : F), ((ηF ν : ℚ) + 1) * Cray c e (s + algebraMap F L ν * t)
      + ∑ ν ∈ univ.erase (0 : F), (-(ηF ν : ℚ) + 1) * Cray c e (s + algebraMap F L ν * t)
      = 2 * ∑ ν ∈ univ.erase (0 : F), Cray c e (s + algebraMap F L ν * t) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro ν _; ring
  rw [hfull]
  linear_combination -hcomb

include hF hL he hc hinv in
/-- **Lemma 5.2, invariance.**  Let `z ≠ 0` and let `a : L → F` be a non-zero linear form with
`a z = 0` (so `d = F z = ker a` is a direction and `a = a_d`).  The sum of `C` over the affine line
`v + F z` (`a v ≠ 0`) depends only on `η(a v)`. -/
theorem affine_sum_depends (a : L →ₗ[F] F) (ha : a ≠ 0) (z : L) (hz : z ≠ 0) (haz : a z = 0)
    (v v' : L) (hv : a v ≠ 0) (hv' : a v' ≠ 0) (hη : ηF (a v) = ηF (a v')) :
    ∑ μ : F, Cray c e (v + algebraMap F L μ * z) = ∑ μ : F, Cray c e (v' + algebraMap F L μ * z) := by
  -- `a v' / a v = f²`
  have hq : IsSquare (a v' / a v) := by
    rw [← quadraticChar_one_iff_isSquare (div_ne_zero hv' hv), div_eq_mul_inv, map_mul, BD.eta_inv, ← hη]
    rcases quadraticChar_dichotomy hv with h | h <;> rw [h] <;> norm_num
  obtain ⟨f, hf⟩ := hq
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact div_ne_zero hv' hv hf
  -- `v' - f² v ∈ ker a = F z`
  obtain ⟨z0, hz0, -, hker⟩ := ker_one_dim hL a ha
  have hdiff : a (v' - (f ^ 2) • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, sq, ← hf]; field_simp; ring
  obtain ⟨κ1, hκ1⟩ := hker _ hdiff
  obtain ⟨κ2, hκ2⟩ := hker z haz
  have hκ20 : κ2 ≠ 0 := by rintro rfl; apply hz; rw [hκ2, zero_smul]
  -- so `v' = f² v + κ z`
  set κ : F := κ1 / κ2
  have hv'eq : v' = algebraMap F L (f ^ 2) * v + algebraMap F L κ * z := by
    have h1 : v' = (f ^ 2) • v + κ1 • z0 := by rw [← hκ1]; abel
    have h2 : z0 = κ2⁻¹ • z := by rw [hκ2, smul_smul, inv_mul_cancel₀ hκ20, one_smul]
    rw [h1, h2, smul_smul, Algebra.smul_def, Algebra.smul_def]
    simp only [κ]; rw [div_eq_mul_inv]
  rw [hv'eq]
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  rw [← Fintype.sum_bijective (fun μ : F => (κ + μ) / f ^ 2)
    ⟨fun x y h => by simpa [hf2] using h, fun ν => ⟨ν * f ^ 2 - κ, by field_simp; ring⟩⟩
    (fun μ => Cray c e (algebraMap F L (f ^ 2) * v + algebraMap F L κ * z + algebraMap F L μ * z))
    (fun ν => Cray c e (v + algebraMap F L ν * z)) ?_]
  intro μ
  have : algebraMap F L (f ^ 2) * v + algebraMap F L κ * z + algebraMap F L μ * z
      = algebraMap F L (f ^ 2) * (v + algebraMap F L ((κ + μ) / f ^ 2) * z) := by
    have hf2L : algebraMap F L f ≠ 0 := by simpa using hf0
    have hκ2L : algebraMap F L κ2 ≠ 0 := by simpa using hκ20
    simp only [κ, map_div₀, map_add, map_pow]; field_simp; ring
  simp only
  rw [this, Cray_sq_mul c hF hL e he Lset hc hinv f hf0]

/-- `L` has `(q² - 1)/2` non-squares. -/
theorem card_nonsquares_L (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) :
    2 * ((univ.filter fun y : L => ¬ IsSquare y).card : ℤ) = Fintype.card F ^ 2 - 1 := by
  have hL2 := ringChar_L_ne_two hF hL
  have h1 := card_nonzero_squares (F := L) hL2
  have hpart : (univ.filter fun y : L => ¬ IsSquare y).card
      + (univ.filter fun y : L => y ≠ 0 ∧ IsSquare y).card + 1 = Fintype.card L := by
    have : (univ : Finset L) = (univ.filter fun y : L => ¬ IsSquare y)
        ∪ ((univ.filter fun y : L => y ≠ 0 ∧ IsSquare y) ∪ {0}) := by
      ext y; by_cases h0 : y = 0
      · simp [h0]
      · by_cases hs : IsSquare y <;> simp [h0, hs]
    conv_rhs => rw [← card_univ, this]
    rw [card_union_of_disjoint, card_union_of_disjoint, card_singleton]
    · ring
    · rw [Finset.disjoint_singleton_right]; simp
    · rw [Finset.disjoint_union_right]; constructor
      · rw [Finset.disjoint_left]; intro y h1 h2; simp only [mem_filter] at h1 h2; exact h1.2 h2.2.2
      · rw [Finset.disjoint_singleton_right]; simp
  have hpos : 1 ≤ Fintype.card L := Fintype.card_pos
  have h1' : (2 : ℤ) * (univ.filter fun y : L => y ≠ 0 ∧ IsSquare y).card = Fintype.card L - 1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h1
    push_cast [Nat.cast_sub hpos] at this; exact this
  have hpart' : ((univ.filter fun y : L => ¬ IsSquare y).card : ℤ)
      + (univ.filter fun y : L => y ≠ 0 ∧ IsSquare y).card + 1 = Fintype.card L := by
    exact_mod_cast hpart
  rw [hL] at h1' hpart'; push_cast at h1' hpart'
  linear_combination 2 * hpart' - h1'

/-- **Lemma 5.2, last claim.**  Every affine line `v + F z` of `L` not through `0` contains both a
square and a non-square of `L`. -/
theorem affine_line_square_nonsquare (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)
    (v z : L) (hz : z ≠ 0) (hv : ∀ κ : F, v ≠ algebraMap F L κ * z) :
    (∃ μ : F, IsSquare (v + algebraMap F L μ * z)) ∧ (∃ μ : F, ¬ IsSquare (v + algebraMap F L μ * z)) := by
  have hind : ∀ α β : F, algebraMap F L α * v + algebraMap F L β * z = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    by_cases hα : α = 0
    · subst hα
      simp only [map_zero, zero_mul, zero_add, mul_eq_zero] at h
      rcases h with h | h
      · exact ⟨rfl, by simpa using h⟩
      · exact absurd h hz
    · exfalso; apply hv (-β / α)
      have hαL : algebraMap F L α ≠ 0 := by simpa using hα
      rw [map_div₀, map_neg]; field_simp; linear_combination h
  -- `NS(w)`: the number of non-squares on `w + F z`
  let NS : L → ℕ := fun w => (univ.filter fun μ : F => ¬ IsSquare (w + algebraMap F L μ * z)).card
  have hNS : ∀ α : F, α ≠ 0 → NS (algebraMap F L α * v) = NS v := by
    intro α hα
    obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL α
    have hr0 : r ≠ 0 := by rintro rfl; apply hα; simpa using hr
    have hαL : algebraMap F L α ≠ 0 := by simpa using hα
    simp only [NS]
    apply Finset.card_bij (fun μ _ => μ / α)
    · intro μ hμ
      simp only [mem_filter, mem_univ, true_and] at hμ ⊢
      intro hsq; apply hμ
      obtain ⟨w, hw⟩ := hsq
      refine ⟨r * w, ?_⟩
      have : algebraMap F L α * v + algebraMap F L μ * z
          = algebraMap F L α * (v + algebraMap F L (μ / α) * z) := by
        rw [map_div₀]; field_simp
      rw [this, hw, hr]; ring
    · intro μ1 _ μ2 _ h; simpa [hα] using h
    · intro ν hν
      refine ⟨ν * α, ?_, by field_simp⟩
      simp only [mem_filter, mem_univ, true_and] at hν ⊢
      intro hsq; apply hν
      obtain ⟨w, hw⟩ := hsq
      refine ⟨w / r, ?_⟩
      have : algebraMap F L α * v + algebraMap F L (ν * α) * z
          = (r * r) * (v + algebraMap F L ν * z) := by rw [← hr, map_mul]; ring
      rw [this] at hw
      field_simp
      linear_combination hw
  -- count all non-squares of `L` along the parallel lines
  have htot := card_nonsquares_L hF hL
  rw [Finset.card_filter] at htot
  have htotQ : (2 : ℚ) * ∑ y : L, (if ¬ IsSquare y then (1 : ℚ) else 0) = Fintype.card F ^ 2 - 1 := by
    have : ((2 * ∑ y : L, (if ¬ IsSquare y then (1 : ℕ) else 0) : ℕ) : ℤ) = Fintype.card F ^ 2 - 1 := by
      rw [Nat.cast_mul]; exact htot
    have h' : ((2 * ∑ y : L, (if ¬ IsSquare y then (1 : ℕ) else 0) : ℕ) : ℚ) = Fintype.card F ^ 2 - 1 := by
      exact_mod_cast this
    push_cast at h'; exact h'
  rw [sum_L_basis hL v z hind (fun y => if ¬ IsSquare y then (1 : ℚ) else 0)] at htotQ
  rw [← Finset.add_sum_erase univ (fun α : F => ∑ μ : F,
    (if ¬ IsSquare (algebraMap F L α * v + algebraMap F L μ * z) then (1 : ℚ) else 0)) (mem_univ 0)] at htotQ
  simp only [map_zero, zero_mul, zero_add] at htotQ
  have hcol : ∀ α ∈ univ.erase (0 : F), ∑ μ : F,
      (if ¬ IsSquare (algebraMap F L α * v + algebraMap F L μ * z) then (1 : ℚ) else 0) = NS v := by
    intro α hα
    rw [← hNS α (ne_of_mem_erase hα)]
    simp only [NS]; rw [Finset.card_filter]; push_cast; rfl
  rw [sum_congr rfl hcol, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul] at htotQ
  -- bounds on the line `F z` through `0`
  set M := ∑ μ : F, (if ¬ IsSquare (algebraMap F L μ * z) then (1 : ℚ) else 0)
  have hM0 : 0 ≤ M := sum_nonneg fun μ _ => by split_ifs <;> norm_num
  have hM1 : M ≤ Fintype.card F - 1 := by
    simp only [M]
    rw [← Finset.add_sum_erase univ (fun μ : F => if ¬ IsSquare (algebraMap F L μ * z) then (1 : ℚ) else 0)
      (mem_univ 0)]
    simp only [map_zero, zero_mul]
    have : ¬ ¬ IsSquare (0 : L) := by simp
    rw [if_neg this, zero_add]
    calc ∑ μ ∈ univ.erase (0 : F), (if ¬ IsSquare (algebraMap F L μ * z) then (1 : ℚ) else 0)
        ≤ ∑ μ ∈ univ.erase (0 : F), (1 : ℚ) := sum_le_sum fun μ _ => by split_ifs <;> norm_num
      _ = Fintype.card F - 1 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one]
        have : 1 ≤ Fintype.card F := Fintype.card_pos
        push_cast [Nat.cast_sub this]; ring
  have hq3 : (3 : ℚ) ≤ Fintype.card F := by
    have h3 : 3 ≤ Fintype.card F := by
      have := FiniteField.odd_card_of_char_ne_two hF
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    exact_mod_cast h3
  have hpcast : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub hpcast] at htotQ
  -- `(q-1)/2 ≤ NS(v) ≤ (q+1)/2`
  have hlow : (1 : ℚ) ≤ NS v := by nlinarith
  have hhigh : (NS v : ℚ) ≤ Fintype.card F - 1 := by nlinarith
  constructor
  · by_contra hcon
    push_neg at hcon
    have : NS v = Fintype.card F := by
      simp only [NS]
      rw [Finset.filter_true_of_mem (fun μ _ => hcon μ), card_univ]
    rw [this] at hhigh; linarith
  · by_contra hcon
    push_neg at hcon
    have : NS v = 0 := by
      simp only [NS]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro μ _ h; exact h (hcon μ)
    rw [this] at hlow; norm_num at hlow

include hF hL he hc hinv in
/-- `χ` is a `0/1` value: from `χ₁ ≡ χ₂ (mod 2)` get `χ₁ = χ₂`. -/
theorem chi_eq_of_parity (W1 W2 : Submodule F (L × L))
    (h : (((if W1 ∈ Lset then 1 else 0 : ℤ)) : ZMod 2) = ((if W2 ∈ Lset then 1 else 0 : ℤ) : ZMod 2)) :
    (if W1 ∈ Lset then (1 : ℚ) else 0) = if W2 ∈ Lset then (1 : ℚ) else 0 := by
  revert h; split_ifs <;> decide

include hF hL he hc hinv in
/-- **Lemma 5.3, point form.**  Let `s = l²` (a ray on a direction `o ∈ P₀`) and suppose `o ∈ O`,
i.e. `φ⟨l⟩ = φ⟨a₀l⟩`.  Let `a = a_o` be a non-zero form with `a(s) = 0`.  Then there is a sign
`ε_o` such that for every `l' ≠ 0` (`t = -e l'²` running over `S₁`):
`ℓ(s,t) ∈ L ⟺ η(a(t)) = ε_o`. -/
theorem lemma53 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l : L) (hl : l ≠ 0)
    (hO : ((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00]))))
    (a : L →ₗ[F] F) (ha : a ≠ 0) (has : a (l ^ 2) = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ l' : L, ∀ hl' : l' ≠ 0,
      (Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset ↔ ηF (a (-e * l' ^ 2)) = ε) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  set s := l ^ 2 with hsdef
  have hs0 : s ≠ 0 := pow_ne_zero 2 hl
  set w := Cray c e s + Cray c e (algebraMap F L η0 * s)
  -- (**): for every `l'`, `∑_μ C(t + μ s) = χ(l,l') - w/2`
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  have hstar : ∀ l' : L, l' ≠ 0 → 2 * ∑ μ : F, Cray c e (-e * l' ^ 2 + algebraMap F L μ * s) + w
      = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro l' hl'
    have h52 := lemma52 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl hl'
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl hl'
    have i3 := lemma51_i hL Lset c hc e he hinv hF P0 X hX (a0 * l) l' (mul_ne_zero ha00 hl) hl'
    rw [← hO] at i3
    have hpar := chi_eq_of_parity c hF hL e he Lset hc hinv _ _ (i1.trans i3.symm)
    rw [← hpar] at h52
    simp only [w]; linear_combination h52
  -- the line `F s` is `ker a`
  obtain ⟨z0, z1, hbij, hval⟩ := param_L hL a ha
  obtain ⟨z0', hz0', -, hker⟩ := ker_one_dim hL a ha
  have hkerS : ∀ y : L, a y = 0 → ∃ κ : F, y = algebraMap F L κ * s := by
    intro y hy
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs0; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  have haz1 : a z1 = 1 := by simpa using hval (0, 1)
  -- `G(τ) = ∑_μ C(τ z₁ + μ s)`
  let G : F → ℚ := fun τ => ∑ μ : F, Cray c e (algebraMap F L τ * z1 + algebraMap F L μ * s)
  have haτ : ∀ τ : F, a (algebraMap F L τ * z1) = τ := by
    intro τ; rw [← Algebra.smul_def, map_smul, haz1, smul_eq_mul, mul_one]
  -- `G(τ) = χ - w/2` for a suitable line through `⟨l⟩`
  have hGchi : ∀ τ : F, τ ≠ 0 → ∃ l' : L, l' ≠ 0 ∧ a (-e * l' ^ 2) = τ ∧
      2 * G τ + w = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro τ hτ
    have hvnot : ∀ κ : F, algebraMap F L τ * z1 ≠ algebraMap F L κ * s := by
      intro κ h
      have := congrArg a h
      rw [haτ, ← Algebra.smul_def, map_smul, has, smul_zero] at this
      exact hτ this
    obtain ⟨-, μ0, hμ0⟩ := affine_line_square_nonsquare hF hL (algebraMap F L τ * z1) s hs0 hvnot
    set t := algebraMap F L τ * z1 + algebraMap F L μ0 * s
    -- `t = -e l'²`
    have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
    obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
    have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
    have ht0 : t ≠ 0 := by rintro h; apply hμ0; rw [h]; exact ⟨0, by ring⟩
    have hme : quadraticChar L (-e) = -1 := by
      rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
    have hq : IsSquare (t / (-e)) := by
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero ht0 (neg_ne_zero.mpr he0)), div_eq_mul_inv,
        map_mul, BD.eta_inv, hme, quadraticChar_neg_one_iff_not_isSquare.mpr hμ0]
      norm_num
    obtain ⟨l', hl'⟩ := hq
    have hl'0 : l' ≠ 0 := by
      rintro rfl; apply ht0; rw [mul_zero, div_eq_zero_iff] at hl'
      rcases hl' with h | h
      · exact h
      · exact absurd h (neg_ne_zero.mpr he0)
    have htl : -e * l' ^ 2 = t := by field_simp at hl'; linear_combination hl'
    refine ⟨l', hl'0, ?_, ?_⟩
    · rw [htl]; simp only [t]
      rw [map_add, haτ, ← Algebra.smul_def, map_smul, has, smul_zero, add_zero]
    · rw [← hstar l' hl'0, htl]
      congr 1; congr 1
      simp only [G, t]
      exact Fintype.sum_bijective (fun μ : F => μ - μ0)
        ⟨fun x y h => by simpa using h, fun ν => ⟨ν + μ0, by ring⟩⟩ _ _
        (fun μ => by congr 1; rw [map_sub]; ring)
  -- `G` depends only on `η(τ)`
  have hGdep : ∀ τ τ' : F, τ ≠ 0 → τ' ≠ 0 → ηF τ = ηF τ' → G τ = G τ' := by
    intro τ τ' hτ hτ' hη
    simp only [G]
    exact affine_sum_depends c hF hL e he Lset hc hinv a ha s hs0 has _ _
      (by rw [haτ]; exact hτ) (by rw [haτ]; exact hτ') (by rw [haτ, haτ]; exact hη)
  -- the global count: `G(1) + G(η₀) = 1 - w`
  have hind : ∀ α β : F, algebraMap F L α * z1 + algebraMap F L β * s = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have := congrArg a h
    rw [map_add, haτ, ← Algebra.smul_def, map_smul, has, smul_zero, add_zero, map_zero] at this
    subst this
    simp only [map_zero, zero_mul, zero_add, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨rfl, by simpa using h⟩
    · exact absurd h hs0
  have hsumC : ∑ y : L, Cray c e y = ((Fintype.card F : ℚ) - 1) / 2 := by
    have hC := sum_Cray c hF hL e he Lset hc hinv
    rw [hx] at hC
    have hq2 : ((Fintype.card F : ℚ) ^ 2 + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hq2; rw [hC]; ring
  rw [sum_L_basis hL z1 s hind] at hsumC
  rw [← Finset.add_sum_erase univ (fun α : F => ∑ β : F, Cray c e (algebraMap F L α * z1 + algebraMap F L β * s))
    (mem_univ 0)] at hsumC
  simp only [map_zero, zero_mul, zero_add] at hsumC
  have hcol0 : 2 * ∑ β : F, Cray c e (algebraMap F L β * s) = ((Fintype.card F : ℚ) - 1) * w := by
    rw [← Finset.add_sum_erase univ (fun β : F => Cray c e (algebraMap F L β * s)) (mem_univ 0)]
    simp only [map_zero, zero_mul, Cray_zero c e he, zero_add]
    exact sum_units_Cray c hF hL e he Lset hc hinv η0 hη0 s
  have hGsum : 2 * ∑ τ ∈ univ.erase (0 : F), G τ = ((Fintype.card F : ℚ) - 1) * (G 1 + G η0) := by
    have hsplit : univ.erase (0 : F) = (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α) ∪
        (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α) := by
      ext α; by_cases h : IsSquare α <;> simp [h]
    have hdisj : Disjoint (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α)
        (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α) := by
      rw [Finset.disjoint_left]; intro α h1 h2; simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    rw [hsplit, sum_union hdisj]
    have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
    rw [sum_congr rfl (fun τ hτ => hGdep τ 1 (mem_filter.mp hτ).2.1 one_ne_zero (by
        rw [(quadraticChar_one_iff_isSquare (mem_filter.mp hτ).2.1).mpr (mem_filter.mp hτ).2.2, map_one])),
      sum_congr rfl (fun τ hτ => hGdep τ η0 (mem_filter.mp hτ).2.1 hη00 (by
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mem_filter.mp hτ).2.2, hηη0])),
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := card_nonzero_squares hF
    have hall : (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card
        + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
      rw [← card_union_of_disjoint hdisj, ← hsplit, card_erase_of_mem (mem_univ _), card_univ]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    have h1' : (2 : ℚ) * (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h1
      push_cast [Nat.cast_sub hpos] at this; exact this
    have hall' : ((univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card : ℚ)
        + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hall
      push_cast [Nat.cast_sub hpos] at this; exact this
    linear_combination (G 1 - G η0) * h1' + (2 * G η0) * hall'
  have hq3 : (3 : ℚ) ≤ Fintype.card F := by
    have h3 : 3 ≤ Fintype.card F := by
      have := FiniteField.odd_card_of_char_ne_two hF
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    exact_mod_cast h3
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by linarith
  have hGG : G 1 + G η0 = 1 - w := by
    apply mul_left_cancel₀ hq1
    have : 2 * (∑ β : F, Cray c e (algebraMap F L β * s)
        + ∑ τ ∈ univ.erase (0 : F), G τ) = (Fintype.card F : ℚ) - 1 := by rw [hsumC]; ring
    linear_combination this - hcol0 - hGsum
  -- the two values `χ₊, χ₋`
  obtain ⟨l1, hl1, ha1, hG1⟩ := hGchi 1 one_ne_zero
  obtain ⟨l2, hl2, ha2, hG2⟩ := hGchi η0 hη00
  have hsum2 : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l1)]) ∈ Lset then (1 : ℚ) else 0)
      + (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l2)]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
    linear_combination (-hG1 - hG2) / 2 + hGG
  -- every line `ℓ(l,l')` takes the value of the class of `η(a(t))`
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  have hat : ∀ l' : L, l' ≠ 0 → a (-e * l' ^ 2) ≠ 0 := by
    intro l' hl' h0
    obtain ⟨κ, hκ⟩ := hkerS _ h0
    obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL κ
    apply he
    refine ⟨i * r * l / l', ?_⟩
    have h' : -e * l' ^ 2 = (r * r) * l ^ 2 := by rw [hκ, hr, hsdef]
    have : (i * r * l / l') * (i * r * l / l') = (i * i) * (r * r) * l ^ 2 / l' ^ 2 := by ring
    rw [this, ← hi, eq_div_iff (pow_ne_zero 2 hl')]
    linear_combination -h'
  have hall : ∀ l' : L, l' ≠ 0 →
      2 * G (a (-e * l' ^ 2)) + w
        = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro l' hl'
    rw [← hstar l' hl']
    congr 2
    -- `t = τ z₁ + κ s`
    set τ := a (-e * l' ^ 2)
    obtain ⟨κ, hκ⟩ := hkerS (-e * l' ^ 2 - algebraMap F L τ * z1) (by rw [map_sub, haτ]; ring)
    simp only [G]
    symm
    exact Fintype.sum_bijective (fun μ : F => μ + κ)
      ⟨fun x y h => by simpa using h, fun ν => ⟨ν - κ, by ring⟩⟩ _ _
      (fun μ => by
        congr 1
        have : -e * l' ^ 2 = algebraMap F L τ * z1 + algebraMap F L κ * s := by
          rw [← hκ]; ring
        rw [this, map_add]; ring)
  have hχ01 : ∀ W : Submodule F (L × L), (if W ∈ Lset then (1 : ℚ) else 0) = 0 ∨
      (if W ∈ Lset then (1 : ℚ) else 0) = 1 := by
    intro W; split_ifs <;> simp
  have hηval : ∀ l' : L, l' ≠ 0 → ηF (a (-e * l' ^ 2)) = 1 ∨ ηF (a (-e * l' ^ 2)) = -1 :=
    fun l' hl' => quadraticChar_dichotomy (hat l' hl')
  have hηl1 : ηF (a (-e * l1 ^ 2)) = 1 := by rw [ha1, map_one]
  have hηl2 : ηF (a (-e * l2 ^ 2)) = -1 := by
    rw [ha2]; exact quadraticChar_neg_one_iff_not_isSquare.mpr hη0
  have hGl : ∀ l' : L, l' ≠ 0 → G (a (-e * l' ^ 2)) = if ηF (a (-e * l' ^ 2)) = 1 then G 1 else G η0 := by
    intro l' hl'
    split_ifs with h
    · exact hGdep _ 1 (hat l' hl') one_ne_zero (by rw [h, map_one])
    · exact hGdep _ η0 (hat l' hl') hη00 (by
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr hη0]
        rcases hηval l' hl' with h' | h'
        · exact absurd h' h
        · exact h')
  rcases hχ01 (Submodule.span F (Set.range ![((l, 0) : L × L), (0, l1)])) with h1 | h1
  · -- `χ₊ = 0`, `χ₋ = 1`: `ε = -1`
    refine ⟨-1, Or.inr rfl, fun l' hl' => ?_⟩
    have hx' := hall l' hl'
    have hx1 := hall l1 hl1
    have hx2 := hall l2 hl2
    rw [hGl l' hl'] at hx'
    rw [ha1] at hx1
    rw [ha2] at hx2
    rcases hηval l' hl' with hη | hη
    · rw [if_pos hη] at hx'
      rw [hη]
      constructor
      · intro hW; rw [if_pos hW] at hx'; rw [h1] at hx1; linarith
      · intro h; norm_num at h
    · rw [if_neg (by rw [hη]; norm_num)] at hx'
      rw [hη]
      simp only [eq_self_iff_true, iff_true]
      by_contra hW
      rw [if_neg hW] at hx'
      have : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l2)]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
        linarith
      linarith
  · -- `χ₊ = 1`: `ε = 1`
    refine ⟨1, Or.inl rfl, fun l' hl' => ?_⟩
    have hx' := hall l' hl'
    have hx1 := hall l1 hl1
    have hx2 := hall l2 hl2
    rw [hGl l' hl'] at hx'
    rw [ha1] at hx1
    rw [ha2] at hx2
    rcases hηval l' hl' with hη | hη
    · rw [if_pos hη] at hx'
      rw [hη]
      simp only [eq_self_iff_true, iff_true]
      by_contra hW
      rw [if_neg hW] at hx'; rw [h1] at hx1; linarith
    · rw [if_neg (by rw [hη]; norm_num)] at hx'
      rw [hη]
      constructor
      · intro hW
        rw [if_pos hW] at hx'
        have : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l2)]) ∈ Lset then (1 : ℚ) else 0) = 0 := by
          linarith
        linarith
      · intro h; norm_num at h


include hF hL he hc hinv in
/-- **Lemma 5.3 for `P₁`** (the same statement with the roles of `a` and `a'` exchanged): for
`o ∈ O ∩ P₁` with ray `t = -e l'²` and `a = a_o`, `ℓ(s,t) ∈ L ⟺ η(a(s)) = ε_o` for all `s = l²`. -/
theorem lemma53_P1 (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l' : L) (hl' : l' ≠ 0)
    (hO : ((kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00]))))
    (a : L →ₗ[F] F) (ha : a ≠ 0) (has : a (-e * l' ^ 2) = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ l : L, ∀ hl : l ≠ 0,
      (Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset ↔ ηF (a (l ^ 2)) = ε) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  set s := -e * l' ^ 2 with hsdef
  have hs0 : s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he0) (pow_ne_zero 2 hl')
  set w := Cray c e s + Cray c e (algebraMap F L η0 * s)
  -- (**): for every `l`, `∑_μ C(s' + μ t) = χ(l,l') - w/2`
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  have hstar : ∀ l : L, l ≠ 0 → 2 * ∑ μ : F, Cray c e (l ^ 2 + algebraMap F L μ * s) + w
      = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro l hl
    have h52 := lemma52_second c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 l l' hl hl'
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l' hl hl'
    have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l (a0 * l') hl (mul_ne_zero ha00 hl')
    rw [← hO] at i2
    have hpar := chi_eq_of_parity c hF hL e he Lset hc hinv _ _ (i1.trans i2.symm)
    rw [← hpar] at h52
    simp only [w]; linear_combination h52
  -- the line `F s` is `ker a`
  obtain ⟨z0, z1, hbij, hval⟩ := param_L hL a ha
  obtain ⟨z0', hz0', -, hker⟩ := ker_one_dim hL a ha
  have hkerS : ∀ y : L, a y = 0 → ∃ κ : F, y = algebraMap F L κ * s := by
    intro y hy
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs0; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  have haz1 : a z1 = 1 := by simpa using hval (0, 1)
  -- `G(τ) = ∑_μ C(τ z₁ + μ s)`
  let G : F → ℚ := fun τ => ∑ μ : F, Cray c e (algebraMap F L τ * z1 + algebraMap F L μ * s)
  have haτ : ∀ τ : F, a (algebraMap F L τ * z1) = τ := by
    intro τ; rw [← Algebra.smul_def, map_smul, haz1, smul_eq_mul, mul_one]
  -- `G(τ) = χ - w/2` for a suitable line through `⟨l⟩`
  have hGchi : ∀ τ : F, τ ≠ 0 → ∃ l : L, l ≠ 0 ∧ a (l ^ 2) = τ ∧
      2 * G τ + w = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro τ hτ
    have hvnot : ∀ κ : F, algebraMap F L τ * z1 ≠ algebraMap F L κ * s := by
      intro κ h
      have := congrArg a h
      rw [haτ, ← Algebra.smul_def, map_smul, has, smul_zero] at this
      exact hτ this
    obtain ⟨⟨μ0, hμ0⟩, -⟩ := affine_line_square_nonsquare hF hL (algebraMap F L τ * z1) s hs0 hvnot
    obtain ⟨l, hl⟩ := hμ0
    have hl0 : l ≠ 0 := by
      rintro rfl
      apply hvnot (-μ0)
      rw [map_neg]; linear_combination hl
    have htl : l ^ 2 = algebraMap F L τ * z1 + algebraMap F L μ0 * s := by rw [hl]; ring
    refine ⟨l, hl0, ?_, ?_⟩
    · rw [htl, map_add, haτ, ← Algebra.smul_def, map_smul, has, smul_zero, add_zero]
    · rw [← hstar l hl0, htl]
      congr 1; congr 1
      simp only [G]
      exact Fintype.sum_bijective (fun μ : F => μ - μ0)
        ⟨fun x y h => by simpa using h, fun ν => ⟨ν + μ0, by ring⟩⟩ _ _
        (fun μ => by congr 1; rw [map_sub]; ring)
  -- `G` depends only on `η(τ)`
  have hGdep : ∀ τ τ' : F, τ ≠ 0 → τ' ≠ 0 → ηF τ = ηF τ' → G τ = G τ' := by
    intro τ τ' hτ hτ' hη
    simp only [G]
    exact affine_sum_depends c hF hL e he Lset hc hinv a ha s hs0 has _ _
      (by rw [haτ]; exact hτ) (by rw [haτ]; exact hτ') (by rw [haτ, haτ]; exact hη)
  -- the global count: `G(1) + G(η₀) = 1 - w`
  have hind : ∀ α β : F, algebraMap F L α * z1 + algebraMap F L β * s = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have := congrArg a h
    rw [map_add, haτ, ← Algebra.smul_def, map_smul, has, smul_zero, add_zero, map_zero] at this
    subst this
    simp only [map_zero, zero_mul, zero_add, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨rfl, by simpa using h⟩
    · exact absurd h hs0
  have hsumC : ∑ y : L, Cray c e y = ((Fintype.card F : ℚ) - 1) / 2 := by
    have hC := sum_Cray c hF hL e he Lset hc hinv
    rw [hx] at hC
    have hq2 : ((Fintype.card F : ℚ) ^ 2 + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hq2; rw [hC]; ring
  rw [sum_L_basis hL z1 s hind] at hsumC
  rw [← Finset.add_sum_erase univ (fun α : F => ∑ β : F, Cray c e (algebraMap F L α * z1 + algebraMap F L β * s))
    (mem_univ 0)] at hsumC
  simp only [map_zero, zero_mul, zero_add] at hsumC
  have hcol0 : 2 * ∑ β : F, Cray c e (algebraMap F L β * s) = ((Fintype.card F : ℚ) - 1) * w := by
    rw [← Finset.add_sum_erase univ (fun β : F => Cray c e (algebraMap F L β * s)) (mem_univ 0)]
    simp only [map_zero, zero_mul, Cray_zero c e he, zero_add]
    exact sum_units_Cray c hF hL e he Lset hc hinv η0 hη0 s
  have hGsum : 2 * ∑ τ ∈ univ.erase (0 : F), G τ = ((Fintype.card F : ℚ) - 1) * (G 1 + G η0) := by
    have hsplit : univ.erase (0 : F) = (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α) ∪
        (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α) := by
      ext α; by_cases h : IsSquare α <;> simp [h]
    have hdisj : Disjoint (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α)
        (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α) := by
      rw [Finset.disjoint_left]; intro α h1 h2; simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    rw [hsplit, sum_union hdisj]
    have hηη0 : ηF η0 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη0
    rw [sum_congr rfl (fun τ hτ => hGdep τ 1 (mem_filter.mp hτ).2.1 one_ne_zero (by
        rw [(quadraticChar_one_iff_isSquare (mem_filter.mp hτ).2.1).mpr (mem_filter.mp hτ).2.2, map_one])),
      sum_congr rfl (fun τ hτ => hGdep τ η0 (mem_filter.mp hτ).2.1 hη00 (by
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mem_filter.mp hτ).2.2, hηη0])),
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := card_nonzero_squares hF
    have hall : (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card
        + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
      rw [← card_union_of_disjoint hdisj, ← hsplit, card_erase_of_mem (mem_univ _), card_univ]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    have h1' : (2 : ℚ) * (univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h1
      push_cast [Nat.cast_sub hpos] at this; exact this
    have hall' : ((univ.filter fun α : F => α ≠ 0 ∧ IsSquare α).card : ℚ)
        + (univ.filter fun α : F => α ≠ 0 ∧ ¬ IsSquare α).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hall
      push_cast [Nat.cast_sub hpos] at this; exact this
    linear_combination (G 1 - G η0) * h1' + (2 * G η0) * hall'
  have hq3 : (3 : ℚ) ≤ Fintype.card F := by
    have h3 : 3 ≤ Fintype.card F := by
      have := FiniteField.odd_card_of_char_ne_two hF
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    exact_mod_cast h3
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by linarith
  have hGG : G 1 + G η0 = 1 - w := by
    apply mul_left_cancel₀ hq1
    have : 2 * (∑ β : F, Cray c e (algebraMap F L β * s)
        + ∑ τ ∈ univ.erase (0 : F), G τ) = (Fintype.card F : ℚ) - 1 := by rw [hsumC]; ring
    linear_combination this - hcol0 - hGsum
  -- the two values `χ₊, χ₋`
  obtain ⟨l1, hl1, ha1, hG1⟩ := hGchi 1 one_ne_zero
  obtain ⟨l2, hl2, ha2, hG2⟩ := hGchi η0 hη00
  have hsum2 : (if Submodule.span F (Set.range ![((l1, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0)
      + (if Submodule.span F (Set.range ![((l2, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
    linear_combination (-hG1 - hG2) / 2 + hGG
  -- every line `ℓ(l,l')` takes the value of the class of `η(a(l²))`
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  have hat : ∀ l : L, l ≠ 0 → a (l ^ 2) ≠ 0 := by
    intro l hl h0
    obtain ⟨κ, hκ⟩ := hkerS _ h0
    obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL κ
    have hr0 : r ≠ 0 := by
      rintro rfl; apply hl
      have : l ^ 2 = 0 := by rw [hκ, hr]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    apply he
    refine ⟨i * l / (r * l'), ?_⟩
    have h' : l ^ 2 = (r * r) * (-e * l' ^ 2) := by rw [hκ, hr, hsdef]
    have : (i * l / (r * l')) * (i * l / (r * l')) = (i * i) * l ^ 2 / (r * r * l' ^ 2) := by ring
    rw [this, ← hi, eq_div_iff (mul_ne_zero (mul_ne_zero hr0 hr0) (pow_ne_zero 2 hl'))]
    linear_combination h'
  have hall : ∀ l : L, l ≠ 0 →
      2 * G (a (l ^ 2)) + w
        = 2 * (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) := by
    intro l hl
    rw [← hstar l hl]
    congr 2
    set τ := a (l ^ 2)
    obtain ⟨κ, hκ⟩ := hkerS (l ^ 2 - algebraMap F L τ * z1) (by rw [map_sub, haτ]; ring)
    simp only [G]
    symm
    exact Fintype.sum_bijective (fun μ : F => μ + κ)
      ⟨fun x y h => by simpa using h, fun ν => ⟨ν - κ, by ring⟩⟩ _ _
      (fun μ => by
        congr 1
        have : l ^ 2 = algebraMap F L τ * z1 + algebraMap F L κ * s := by
          rw [← hκ]; ring
        rw [this, map_add]; ring)
  have hηval : ∀ l : L, l ≠ 0 → ηF (a (l ^ 2)) = 1 ∨ ηF (a (l ^ 2)) = -1 :=
    fun l hl => quadraticChar_dichotomy (hat l hl)
  have hGl : ∀ l : L, l ≠ 0 → G (a (l ^ 2)) = if ηF (a (l ^ 2)) = 1 then G 1 else G η0 := by
    intro l hl
    split_ifs with h
    · exact hGdep _ 1 (hat l hl) one_ne_zero (by rw [h, map_one])
    · exact hGdep _ η0 (hat l hl) hη00 (by
        rw [quadraticChar_neg_one_iff_not_isSquare.mpr hη0]
        rcases hηval l hl with h' | h'
        · exact absurd h' h
        · exact h')
  have hχ01 : ∀ W : Submodule F (L × L), (if W ∈ Lset then (1 : ℚ) else 0) = 0 ∨
      (if W ∈ Lset then (1 : ℚ) else 0) = 1 := by
    intro W; split_ifs <;> simp
  rcases hχ01 (Submodule.span F (Set.range ![((l1, 0) : L × L), (0, l')])) with h1 | h1
  · refine ⟨-1, Or.inr rfl, fun l hl => ?_⟩
    have hx' := hall l hl
    have hx1 := hall l1 hl1
    have hx2 := hall l2 hl2
    rw [hGl l hl] at hx'
    rw [ha1] at hx1
    rw [ha2] at hx2
    rcases hηval l hl with hη | hη
    · rw [if_pos hη] at hx'
      rw [hη]
      constructor
      · intro hW; rw [if_pos hW] at hx'; rw [h1] at hx1; linarith
      · intro h; norm_num at h
    · rw [if_neg (by rw [hη]; norm_num)] at hx'
      rw [hη]
      simp only [eq_self_iff_true, iff_true]
      by_contra hW
      rw [if_neg hW] at hx'
      have : (if Submodule.span F (Set.range ![((l2, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) = 1 := by
        linarith
      linarith
  · refine ⟨1, Or.inl rfl, fun l hl => ?_⟩
    have hx' := hall l hl
    have hx1 := hall l1 hl1
    have hx2 := hall l2 hl2
    rw [hGl l hl] at hx'
    rw [ha1] at hx1
    rw [ha2] at hx2
    rcases hηval l hl with hη | hη
    · rw [if_pos hη] at hx'
      rw [hη]
      simp only [eq_self_iff_true, iff_true]
      by_contra hW
      rw [if_neg hW] at hx'; rw [h1] at hx1; linarith
    · rw [if_neg (by rw [hη]; norm_num)] at hx'
      rw [hη]
      constructor
      · intro hW
        rw [if_pos hW] at hx'
        have : (if Submodule.span F (Set.range ![((l2, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℚ) else 0) = 0 := by
          linarith
        linarith
      · intro h; norm_num at h

end BD.FieldModel
