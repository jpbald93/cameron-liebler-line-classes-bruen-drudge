import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic character sums (preliminary (P5) of the paper)

`η = quadraticChar F` for a finite field `F` of odd characteristic.
* `sum_eta_affine`      : `∑ μ, η (α + μ β) = 0` for `β ≠ 0`;
* `sum_eta_mul_affine`  : `∑ μ, η μ * η (α + μ β) = - η β` for `α ≠ 0`;
* `sum_eta_sq_sub`      : `∑ y, η (y ^ 2 - D) = -1` for `D ≠ 0`;
* `sum_eta_binary`      : `∑ x y, η (a x² + b x y + c y²) = 0` when `b² - 4ac ≠ 0`;
* `sum_eta_binary_rank_one` : the value `η a * q * (q - 1)` when `b² = 4ac`, `a ≠ 0`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "η" => quadraticChar F

theorem sum_eta_affine (hF : ringChar F ≠ 2) (α β : F) (hβ : β ≠ 0) :
    ∑ μ : F, η (α + μ * β) = 0 := by
  have : ∑ μ : F, η (α + μ * β) = ∑ t : F, η t := by
    apply Fintype.sum_bijective (fun μ => α + μ * β)
    · constructor
      · intro a b h; simpa [hβ] using h
      · intro t; exact ⟨(t - α) / β, by field_simp; ring⟩
    · intro μ; rfl
  rw [this, quadraticChar_sum_zero hF]

theorem eta_inv (a : F) : η a⁻¹ = η a := by
  by_cases ha : a = 0
  · simp [ha]
  · have h1 : η a * η a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have h2 : η a * η a = 1 := by
      rw [← sq, quadraticChar_sq_one ha]
    have hne : η a ≠ 0 := by
      intro h; rw [h] at h2; simp at h2
    have := h1.trans h2.symm
    exact mul_left_cancel₀ hne this

theorem eta_mul_self_mul (t z : F) (ht : t ≠ 0) : η t * η (t * z) = η z := by
  rw [map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one ht, one_mul]

theorem eta_sq_mul (a b : F) (ha : a ≠ 0) : η (a ^ 2 * b) = η b := by
  rw [map_mul, quadraticChar_sq_one' ha, one_mul]

theorem sum_eta_mul_affine (hF : ringChar F ≠ 2) (α β : F) (hα : α ≠ 0) :
    ∑ μ : F, η μ * η (α + μ * β) = - η β := by
  -- the term `μ = 0` vanishes; for `μ ≠ 0` the summand is `η (α μ⁻¹ + β)`
  have key : ∀ μ : F, η μ * η (α + μ * β) = η (α * μ⁻¹ + β) - (if μ = 0 then η β else 0) := by
    intro μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp only [hμ, if_false, sub_zero]
      rw [← eta_inv μ, ← map_mul]
      congr 1; field_simp; try ring
  simp_rw [key, sum_sub_distrib]
  have h1 : ∑ μ : F, η (α * μ⁻¹ + β) = ∑ t : F, η (β + t * α) := by
    apply Fintype.sum_bijective (fun μ : F => μ⁻¹)
    · exact (Equiv.inv F).bijective
    · intro μ; ring_nf
  rw [h1, sum_eta_affine hF β α hα]
  simp

theorem sum_eta_sq_sub (hF : ringChar F ≠ 2) (D : F) (hD : D ≠ 0) :
    ∑ y : F, η (y ^ 2 - D) = -1 := by
  -- group the `y` by `t = y ^ 2`; the fibre over `t` has `η t + 1` elements
  have hfib : ∀ t : F, ((univ.filter fun y : F => y ^ 2 = t).card : ℤ) = η t + 1 := by
    intro t
    have := quadraticChar_card_sqrts hF t
    simpa [Set.toFinset_setOf] using this
  have h1 : ∑ y : F, η (y ^ 2 - D) = ∑ t : F, ((univ.filter fun y : F => y ^ 2 = t).card : ℤ) * η (t - D) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : F => y ^ 2) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro t _
    rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])]
    simp [sum_const]
  rw [h1]
  simp_rw [hfib, add_mul, one_mul, sum_add_distrib]
  have h2 : ∑ t : F, η (t - D) = 0 := by
    have := sum_eta_affine hF (-D) 1 one_ne_zero
    simpa [sub_eq_add_neg, add_comm] using this
  have h3 : ∑ t : F, η t * η (t - D) = -1 := by
    have := sum_eta_mul_affine hF (-D) 1 (neg_ne_zero.mpr hD)
    simpa [sub_eq_add_neg, add_comm, map_one] using this
  rw [h2, h3]; ring

/-- The sum of `η` over all `y` of `η (y ^ 2)`: `q - 1`. -/
theorem sum_eta_sq (y0 : F) : ∑ y : F, η (y ^ 2 * y0) = (Fintype.card F - 1) * η y0 := by
  have : ∀ y : F, η (y ^ 2 * y0) = (if y = 0 then 0 else η y0) := by
    intro y; by_cases hy : y = 0
    · simp [hy]
    · simp [hy, eta_sq_mul y y0 hy]
  simp_rw [this]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  congr 1
  have : (univ.filter fun y : F => ¬ y = 0) = univ.erase 0 := by ext; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]; ring

/-- Sum of `η (u ^ 2 - Δ y ^ 2)` over `F²`, for `Δ ≠ 0`. -/
theorem sum_eta_diag (hF : ringChar F ≠ 2) (Δ : F) (hΔ : Δ ≠ 0) :
    ∑ u : F, ∑ y : F, η (u ^ 2 - Δ * y ^ 2) = 0 := by
  rw [Finset.sum_comm]
  have : ∀ y : F, ∑ u : F, η (u ^ 2 - Δ * y ^ 2) = if y = 0 then (Fintype.card F - 1 : ℤ) else -1 := by
    intro y
    by_cases hy : y = 0
    · simp only [hy, if_true]
      have := sum_eta_sq (F := F) 1
      simpa using this
    · simp only [hy, if_false]
      exact sum_eta_sq_sub hF _ (mul_ne_zero hΔ (pow_ne_zero 2 hy))
  simp_rw [this]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h0 : (univ.filter fun y : F => y = 0) = {0} := by ext; simp
  have h1 : (univ.filter fun y : F => ¬ y = 0) = univ.erase 0 := by ext; simp
  rw [h0, h1, card_singleton, card_erase_of_mem (mem_univ _), card_univ]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]; ring

/-- Binary forms with nonzero discriminant: `∑_{x,y} η (a x² + b x y + c y²) = 0`. -/
theorem sum_eta_binary (hF : ringChar F ≠ 2) (a b c : F) (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ∑ x : F, ∑ y : F, η (a * x ^ 2 + b * x * y + c * y ^ 2) = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · -- `b x y` with `b ≠ 0`
      have hb : b ≠ 0 := by intro hb; apply hdisc; simp [ha, hb]
      apply sum_eq_zero; intro x _
      by_cases hx : x = 0
      · simp [hx, ha, hc]
      · have := sum_eta_affine hF 0 (b * x) (mul_ne_zero hb hx)
        rw [← this]; apply sum_congr rfl; intro y _; congr 1; simp [ha, hc]; ring
    · -- swap the roles of `x` and `y`
      rw [Finset.sum_comm]
      have hsw := fun (x y : F) => (show a * y ^ 2 + b * y * x + c * x ^ 2 = c * x ^ 2 + b * x * y + a * y ^ 2 by ring)
      simp_rw [hsw]
      -- now the leading coefficient `c` is nonzero: reuse the main case below
      have key : ∀ (a' b' c' : F), a' ≠ 0 → b' ^ 2 - 4 * a' * c' ≠ 0 →
          ∑ x : F, ∑ y : F, η (a' * x ^ 2 + b' * x * y + c' * y ^ 2) = 0 := by
        intro a' b' c' ha' hd'
        have h4a : (4 * a' : F) ≠ 0 := mul_ne_zero (by
          have : (4 : F) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2) ha'
        have hmul : ∀ x y : F, η (a' * x ^ 2 + b' * x * y + c' * y ^ 2)
            = η (4 * a') * η ((2 * a' * x + b' * y) ^ 2 - (b' ^ 2 - 4 * a' * c') * y ^ 2) := by
          intro x y
          have e : (2 * a' * x + b' * y) ^ 2 - (b' ^ 2 - 4 * a' * c') * y ^ 2
              = (4 * a') * (a' * x ^ 2 + b' * x * y + c' * y ^ 2) := by ring
          rw [e]; exact (eta_mul_self_mul _ _ h4a).symm
        simp_rw [hmul, ← mul_sum]
        rw [Finset.sum_comm]
        have hsh : ∀ y : F, ∑ x : F, η ((2 * a' * x + b' * y) ^ 2 - (b' ^ 2 - 4 * a' * c') * y ^ 2)
            = ∑ u : F, η (u ^ 2 - (b' ^ 2 - 4 * a' * c') * y ^ 2) := by
          intro y
          apply Fintype.sum_bijective (fun x => 2 * a' * x + b' * y)
          · constructor
            · intro x1 x2 h; have h2a : 2 * a' ≠ 0 := mul_ne_zero h2 ha'
              simpa [h2a] using h
            · intro u; refine ⟨(u - b' * y) / (2 * a'), ?_⟩
              have h2a : 2 * a' ≠ 0 := mul_ne_zero h2 ha'
              field_simp; ring
          · intro x; rfl
        simp_rw [hsh]
        rw [Finset.sum_comm, sum_eta_diag hF _ hd', mul_zero]
      exact key c b a hc (by intro h; apply hdisc; linear_combination h)
  · have h4a : (4 * a : F) ≠ 0 := mul_ne_zero (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2) ha
    have hmul : ∀ x y : F, η (a * x ^ 2 + b * x * y + c * y ^ 2)
        = η (4 * a) * η ((2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2) := by
      intro x y
      have e : (2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2
          = (4 * a) * (a * x ^ 2 + b * x * y + c * y ^ 2) := by ring
      rw [e]; exact (eta_mul_self_mul _ _ h4a).symm
    simp_rw [hmul, ← mul_sum]
    rw [Finset.sum_comm]
    have hsh : ∀ y : F, ∑ x : F, η ((2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2)
        = ∑ u : F, η (u ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2) := by
      intro y
      have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
      apply Fintype.sum_bijective (fun x => 2 * a * x + b * y)
      · constructor
        · intro x1 x2 h; simpa [h2a] using h
        · intro u; refine ⟨(u - b * y) / (2 * a), ?_⟩
          field_simp; ring
      · intro x; rfl
    simp_rw [hsh]
    rw [Finset.sum_comm, sum_eta_diag hF _ hdisc, mul_zero]

theorem four_ne_zero' (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

theorem eta_four_mul (hF : ringChar F ≠ 2) (a : F) : η (4 * a) = η a := by
  have : (4 : F) * a = 2 ^ 2 * a := by norm_num
  rw [this, eta_sq_mul _ _ (Ring.two_ne_zero hF)]

/-- One-variable quadratic polynomials: `∑ μ, η (A μ² + B μ + C) = - η A` if `A ≠ 0` and
`B² - 4AC ≠ 0` (used in Lemma 5.2 of the paper). -/
theorem sum_eta_quadratic (hF : ringChar F ≠ 2) (A B C : F) (hA : A ≠ 0)
    (hΔ : B ^ 2 - 4 * A * C ≠ 0) : ∑ μ : F, η (A * μ ^ 2 + B * μ + C) = - η A := by
  have h4A : (4 * A : F) ≠ 0 := mul_ne_zero (four_ne_zero' hF) hA
  have h2A : (2 * A : F) ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) hA
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hmul : ∀ μ : F, η (A * μ ^ 2 + B * μ + C) = η (4 * A) * η ((2 * A * μ + B) ^ 2 - (B ^ 2 - 4 * A * C)) := by
    intro μ
    have e : (2 * A * μ + B) ^ 2 - (B ^ 2 - 4 * A * C) = 4 * A * (A * μ ^ 2 + B * μ + C) := by ring
    rw [e]; exact (eta_mul_self_mul _ _ h4A).symm
  simp_rw [hmul, ← mul_sum]
  have hsh : ∑ μ : F, η ((2 * A * μ + B) ^ 2 - (B ^ 2 - 4 * A * C)) = ∑ u : F, η (u ^ 2 - (B ^ 2 - 4 * A * C)) := by
    apply Fintype.sum_bijective (fun μ => 2 * A * μ + B)
    · constructor
      · intro x1 x2 h; simpa [h2A] using h
      · intro u; refine ⟨(u - B) / (2 * A), ?_⟩; field_simp; ring
    · intro μ; rfl
  rw [hsh, sum_eta_sq_sub hF _ hΔ, eta_four_mul hF]; ring

/-- The number of square roots: `#{u | u ^ 2 = D} = η D + 1`. -/
theorem card_sqrt (hF : ringChar F ≠ 2) (D : F) :
    ((univ.filter fun u : F => u ^ 2 = D).card : ℤ) = η D + 1 := by
  have := quadraticChar_card_sqrts hF D
  simpa [Set.toFinset_setOf] using this

/-- Zeros of `u² - Δ y²` in `F²`. -/
theorem card_zeros_diag (hF : ringChar F ≠ 2) (Δ : F) :
    ((univ.filter fun p : F × F => p.1 ^ 2 = Δ * p.2 ^ 2).card : ℤ)
      = 1 + (Fintype.card F - 1) * (1 + η Δ) := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ y : F, ∑ u : F, (if u ^ 2 = Δ * y ^ 2 then (1 : ℤ) else 0) = η (y ^ 2 * Δ) + 1 := by
    intro y
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, card_sqrt hF, mul_comm]
  simp_rw [this, sum_add_distrib, sum_eta_sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- Counting through a bijection that matches the zero sets. -/
theorem card_filter_bij {P P' : F × F → Prop} [DecidablePred P] [DecidablePred P']
    (f : F × F → F × F) (hf : Function.Bijective f) (h : ∀ p, P p ↔ P' (f p)) :
    (univ.filter P).card = (univ.filter P').card := by
  rw [Finset.card_filter, Finset.card_filter]
  apply Fintype.sum_bijective f hf
  intro p; simp [h p]

/-- Zeros of a nonzero binary quadratic form: `1 + (q - 1)(1 + η (b² - 4ac))`. -/
theorem card_binary_zeros (hF : ringChar F ≠ 2) (a b c : F) (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ((univ.filter fun p : F × F => a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 = 0).card : ℤ)
      = 1 + (Fintype.card F - 1) * (1 + η (b ^ 2 - 4 * a * c)) := by
  -- the case `a ≠ 0`
  have main : ∀ a b c : F, a ≠ 0 →
      ((univ.filter fun p : F × F => a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 = 0).card : ℤ)
        = 1 + (Fintype.card F - 1) * (1 + η (b ^ 2 - 4 * a * c)) := by
    intro a b c ha
    have h4a : (4 * a : F) ≠ 0 := mul_ne_zero (four_ne_zero' hF) ha
    have h2a : (2 * a : F) ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) ha
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    rw [← card_zeros_diag hF]
    congr 1
    apply card_filter_bij (fun p => (2 * a * p.1 + b * p.2, p.2))
    · constructor
      · intro p1 p2 h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        ext
        · rw [h2] at h1; simpa [h2a] using h1
        · exact h2
      · intro p; refine ⟨((p.1 - b * p.2) / (2 * a), p.2), ?_⟩
        ext
        · simp only; field_simp; ring
        · rfl
    · intro p
      simp only
      constructor
      · intro h; linear_combination (4 * a) * h
      · intro h
        have : (4 * a) * (a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2) = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left h4a
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · have hb : b ≠ 0 := by
        rcases hnz with h | h | h
        · exact absurd ha h
        · exact h
        · exact absurd hc h
      -- substitute `y ↦ x + y`: the form becomes `b x² + b x y`
      have e := main b b 0 hb
      have hΔ : b ^ 2 - 4 * a * c = b ^ 2 - 4 * b * 0 := by simp [ha]
      rw [hΔ, ← e]
      congr 1
      apply card_filter_bij (fun p => (p.1, p.2 - p.1))
      · constructor
        · intro p1 p2 h; simp only [Prod.mk.injEq] at h; ext
          · exact h.1
          · have := h.2; rw [h.1] at this; simpa using this
        · intro p; exact ⟨(p.1, p.2 + p.1), by simp⟩
      · intro p; simp only [ha, hc]; constructor <;> intro h <;> linear_combination h
    · -- swap the coordinates
      have e := main c b a hc
      have hΔ : b ^ 2 - 4 * a * c = b ^ 2 - 4 * c * a := by ring
      rw [hΔ, ← e]
      congr 1
      apply card_filter_bij Prod.swap Prod.swap_bijective
      intro p; simp only [Prod.fst_swap, Prod.snd_swap]
      constructor <;> intro h <;> linear_combination h
  · exact main a b c ha

/-- On a tangent (`b² = 4ac`) the nonzero values of the binary form all have the same
quadratic character. -/
theorem eta_binary_tangent (hF : ringChar F ≠ 2) (a b c : F) (hΔ : b ^ 2 - 4 * a * c = 0)
    (x y : F) (hQ : a * x ^ 2 + b * x * y + c * y ^ 2 ≠ 0) :
    η (a * x ^ 2 + b * x * y + c * y ^ 2) = if a ≠ 0 then η a else η c := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have : b ^ 2 = 0 := by rw [ha] at hΔ; linear_combination hΔ
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp only [ha, hb, zero_mul, zero_add, ne_eq, not_true_eq_false, if_false] at hQ ⊢
    have hy : y ≠ 0 := by intro hy; apply hQ; simp [hy]
    rw [mul_comm, eta_sq_mul _ _ hy]
  · simp only [ne_eq, ha, not_false_eq_true, if_true]
    have h4a : (4 * a : F) ≠ 0 := mul_ne_zero (four_ne_zero' hF) ha
    have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) = (2 * a * x + b * y) ^ 2 := by
      linear_combination (-(y ^ 2)) * hΔ
    have hu : 2 * a * x + b * y ≠ 0 := by
      intro hu; apply hQ
      have : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) = 0 := by rw [e, hu]; ring
      exact (mul_eq_zero.mp this).resolve_left h4a
    rw [← eta_mul_self_mul (4 * a) _ h4a, e, quadraticChar_sq_one' hu, mul_one, eta_four_mul hF]

end BD
