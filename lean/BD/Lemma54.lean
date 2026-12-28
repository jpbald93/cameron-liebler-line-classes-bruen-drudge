import BD.Lemma52

/-!
# Lemma 5.4, first half: `O ≠ ∅`

If no direction had its two rays with equal `φ`, then by Lemma 5.1(i) `χ(s,t) + χ(η₀s,t) = 1 =
χ(s,t) + χ(s,η₀t)`, so by Lemma 5.2 every affine line of `L` not through `0` with direction `d` has
`C`-sum `(1 - w(d))/2`; hence `C⁻(y) = C(y) - C(η₀y)` sums to `0` on every line of `AG(2,q) = L`,
and Radon inversion (P4) gives `C⁻ = 0`.  Then `φ⟨1⟩ = φ⟨a₀⟩`, a contradiction (`O_nonempty`).
(The second half of Lemma 5.4, `|O| ≤ 1`, is not formalised.)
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

theorem chi_sum_one (W1 W2 : Submodule F (L × L))
    (h : (((if W1 ∈ Lset then 1 else 0 : ℤ)) : ZMod 2) + ((if W2 ∈ Lset then 1 else 0 : ℤ) : ZMod 2) = 1) :
    (if W1 ∈ Lset then (1 : ℚ) else 0) + (if W2 ∈ Lset then (1 : ℚ) else 0) = 1 := by
  split_ifs at h ⊢ <;> first | (norm_num; done) | exact absurd h (by decide)

theorem zmod2_ne_iff (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by
  revert a b; decide

include hF hL he hc hinv in
/-- Under `O = ∅`: the `C`-sum of every affine line `V + F Z` not through `0` is `(1 - w(Z))/2`. -/
theorem affine_sum_of_O_empty (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (P0 : ℙ F (L × L))
    (hOs : ∀ l : L, ∀ hl : l ≠ 0, (kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00])))
    (hOt : ∀ l' : L, ∀ hl' : l' ≠ 0, (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00])))
    (V Z : L) (hZ : Z ≠ 0) (hV : ∀ κ : F, V ≠ algebraMap F L κ * Z) :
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
      have := zmod2_ne_iff _ _ (hOs l hl0)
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
      have := zmod2_ne_iff _ _ (hOt l' hl'0)
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination this + ((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl0])) : ZMod 2)
        + (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)) * h2
    rw [hsum, hl'] at h52
    have hsl : l ^ 2 = V + algebraMap F L μ0 * Z := by rw [hl]; ring
    rw [hsl, hshift μ0] at h52
    exact h52

include hF hL he hc hinv in
/-- **Lemma 5.4, first half: `O ≠ ∅`.**  It is impossible that every direction of `P₀` and every
direction of `P₁` has its two rays with different values of `φ = D mod 2`. -/
theorem O_nonempty (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (P0 : ℙ F (L × L)) :
    ¬ ((∀ l : L, ∀ hl : l ≠ 0, (kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((a0 * l, 0) : L × L) (by simp [hl, ha00]))) ∧
      (∀ l' : L, ∀ hl' : l' ≠ 0, (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
          ≠ kD Lset P0 (Projectivization.mk F ((0, a0 * l') : L × L) (by simp [hl', ha00])))) := by
  rintro ⟨hOs, hOt⟩
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hη0L : algebraMap F L η0 ≠ 0 := by simpa using hη00
  let Cm : L → ℚ := fun y => Cray c e y - Cray c e (algebraMap F L η0 * y)
  -- the basis `1, e` of `L` over `F`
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
  -- `Cm` sums to `0` on every line of `AG(2,q)`
  have hline : ∀ v d : F × F, d ≠ 0 → ∑ t : F, Cm (T (v + t • d)) = 0 := by
    intro v d hd
    have hZ : T d ≠ 0 := by
      intro h; apply hd; apply hTinj; rw [h]; simp [T]
    simp_rw [hTlin]
    simp only [Cm, sum_sub_distrib]
    have hη0sum : ∑ t : F, Cray c e (algebraMap F L η0 * (T v + algebraMap F L t * T d))
        = ∑ t : F, Cray c e (algebraMap F L η0 * T v + algebraMap F L t * T d) := by
      exact Fintype.sum_bijective (fun t : F => η0 * t)
        ⟨fun x y h => by simpa [hη00] using h, fun t' => ⟨t' / η0, by field_simp⟩⟩ _ _
        (fun t => by congr 1; rw [map_mul]; ring)
    rw [hη0sum]
    by_cases hV : ∃ κ : F, T v = algebraMap F L κ * T d
    · obtain ⟨κ, hκ⟩ := hV
      have h1 : ∑ t : F, Cray c e (T v + algebraMap F L t * T d) = ∑ t : F, Cray c e (algebraMap F L t * T d) := by
        rw [hκ]
        exact Fintype.sum_bijective (fun t : F => κ + t)
          ⟨fun x y h => by simpa using h, fun t' => ⟨t' - κ, by ring⟩⟩ _ _
          (fun t => by congr 1; rw [map_add]; ring)
      have h2 : ∑ t : F, Cray c e (algebraMap F L η0 * T v + algebraMap F L t * T d)
          = ∑ t : F, Cray c e (algebraMap F L t * T d) := by
        rw [hκ]
        exact Fintype.sum_bijective (fun t : F => η0 * κ + t)
          ⟨fun x y h => by simpa using h, fun t' => ⟨t' - η0 * κ, by ring⟩⟩ _ _
          (fun t => by congr 1; rw [map_add, map_mul]; ring)
      rw [h1, h2, sub_self]
    · push_neg at hV
      have hV' : ∀ κ : F, algebraMap F L η0 * T v ≠ algebraMap F L κ * T d := by
        intro κ h; apply hV (κ / η0)
        rw [map_div₀]; field_simp; linear_combination h
      have e1 := affine_sum_of_O_empty c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0 hOs hOt (T v) (T d) hZ hV
      have e2 := affine_sum_of_O_empty c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 P0 hOs hOt
        (algebraMap F L η0 * T v) (T d) hZ hV'
      linear_combination (e1 - e2) / 2
  -- Radon inversion
  have hzero := radon_inversion (fun p => Cm (T p)) hline
  have h1 : Cm 1 = 0 := by
    have := hzero (1, 0); simpa [T] using this
  -- contradiction at `l = 1`
  apply hOs 1 one_ne_zero
  have hc1 : c (Projectivization.mk F ((1, 0) : L × L) (by simp))
      = c (Projectivization.mk F ((a0 * 1, 0) : L × L) (by simp [ha00])) := by
    rw [c_eq_Cray c hL e he Lset hc hinv, c_eq_Cray c hL e he Lset hc hinv]
    have n1 : nu e ((1, 0) : L × L) = 1 := by simp [nu]
    have n2 : nu e ((a0 * 1, 0) : L × L) = algebraMap F L η0 * 1 := by simp [nu, sq, ha0]
    rw [n1, n2]
    simp only [Cm] at h1; rw [mul_one] at h1 ⊢; linarith
  have k1 := kdiff hL Lset c hc P0 (Projectivization.mk F ((1, 0) : L × L) (by simp))
  have k2 := kdiff hL Lset c hc P0 (Projectivization.mk F ((a0 * 1, 0) : L × L) (by simp [ha00]))
  rw [hc1] at k1
  have : (kD Lset P0 (Projectivization.mk F ((1, 0) : L × L) (by simp)) : ℚ)
      = kD Lset P0 (Projectivization.mk F ((a0 * 1, 0) : L × L) (by simp [ha00])) := by linarith
  have hZ : kD Lset P0 (Projectivization.mk F ((1, 0) : L × L) (by simp))
      = kD Lset P0 (Projectivization.mk F ((a0 * 1, 0) : L × L) (by simp [ha00])) := by exact_mod_cast this
  rw [hZ]

theorem sign_lemma (x y ε1 ε2 : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h1 : ε1 = 1 ∨ ε1 = -1) (h2 : ε2 = 1 ∨ ε2 = -1) :
    x * y = ε1 * ε2 * (if (((if x = ε1 then 1 else 0 : ℤ)) : ZMod 2) + ((if y = ε2 then 1 else 0 : ℤ) : ZMod 2) = 0
      then 1 else -1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> decide

/-- `(P5)`-type count: `#{(x₁,x₂) ∈ F² : η(x₁x₂) = κ} = (q-1)²/2` for `κ = ±1`. -/
theorem card_eta_prod (hF : ringChar F ≠ 2) (κ : ℤ) (hκ : κ = 1 ∨ κ = -1) :
    2 * ((univ.filter fun p : F × F => ηF (p.1 * p.2) = κ).card : ℚ) = (Fintype.card F - 1) ^ 2 := by
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  -- `#{u : η u = κ} = (q-1)/2`
  have hone : 2 * ((univ.filter fun u : F => ηF u = κ).card : ℚ) = Fintype.card F - 1 := by
    have h1 := card_nonzero_squares hF
    have hsq : (univ.filter fun u : F => ηF u = 1) = univ.filter fun u : F => u ≠ 0 ∧ IsSquare u := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        have hu : u ≠ 0 := by rintro rfl; simp at h
        exact ⟨hu, (quadraticChar_one_iff_isSquare hu).mp h⟩
      · rintro ⟨hu, hs⟩; exact (quadraticChar_one_iff_isSquare hu).mpr hs
    have hns : (univ.filter fun u : F => ηF u = -1) = univ.filter fun u : F => u ≠ 0 ∧ ¬ IsSquare u := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        have hu : u ≠ 0 := by rintro rfl; simp at h
        exact ⟨hu, quadraticChar_neg_one_iff_not_isSquare.mp h⟩
      · rintro ⟨_, hs⟩; exact quadraticChar_neg_one_iff_not_isSquare.mpr hs
    have hall : (univ.filter fun u : F => u ≠ 0 ∧ IsSquare u).card
        + (univ.filter fun u : F => u ≠ 0 ∧ ¬ IsSquare u).card = Fintype.card F - 1 := by
      rw [← card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u h1 h2; simp only [mem_filter] at h1 h2; exact h2.2.2 h1.2.2)]
      have : (univ.filter fun u : F => u ≠ 0 ∧ IsSquare u) ∪ (univ.filter fun u : F => u ≠ 0 ∧ ¬ IsSquare u)
          = univ.erase 0 := by ext u; by_cases h : IsSquare u <;> simp [h]
      rw [this, card_erase_of_mem (mem_univ _), card_univ]
    have h1' : (2 : ℚ) * (univ.filter fun u : F => u ≠ 0 ∧ IsSquare u).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) h1; push_cast [Nat.cast_sub hpos] at this; exact this
    have hall' : ((univ.filter fun u : F => u ≠ 0 ∧ IsSquare u).card : ℚ)
        + (univ.filter fun u : F => u ≠ 0 ∧ ¬ IsSquare u).card = Fintype.card F - 1 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hall; push_cast [Nat.cast_sub hpos] at this; exact this
    rcases hκ with rfl | rfl
    · rw [hsq]; exact h1'
    · rw [hns]; linear_combination 2 * hall' - h1'
  rw [Finset.card_filter]; push_cast
  rw [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase univ (fun x1 : F => ∑ x2 : F, if ηF (x1 * x2) = κ then (1 : ℚ) else 0)
    (mem_univ 0)]
  have h0 : ∑ x2 : F, (if ηF ((0 : F) * x2) = κ then (1 : ℚ) else 0) = 0 := by
    apply sum_eq_zero; intro x2 _
    rw [zero_mul, quadraticChar_zero, if_neg]; rcases hκ with rfl | rfl <;> norm_num
  have hcol : ∀ x1 ∈ univ.erase (0 : F), ∑ x2 : F, (if ηF (x1 * x2) = κ then (1 : ℚ) else 0)
      = ((univ.filter fun u : F => ηF u = κ).card : ℚ) := by
    intro x1 hx1
    have hx10 : x1 ≠ 0 := ne_of_mem_erase hx1
    rw [Finset.card_filter]; push_cast
    exact Fintype.sum_bijective (fun x2 => x1 * x2)
      ⟨fun a b h => by simpa [hx10] using h, fun u => ⟨u / x1, by field_simp⟩⟩ _ _ (fun _ => rfl)
  rw [h0, zero_add, sum_congr rfl hcol, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul]
  push_cast [Nat.cast_sub hpos]
  linear_combination ((Fintype.card F : ℚ) - 1) * hone

include hF hL he hc hinv in
/-- **Lemma 5.4, second half, for `P₀`: at most one direction of `P₀` lies in `O`.**  Two distinct
directions `⟨l₁²⟩ ≠ ⟨l₂²⟩` of `P₀` in `O` (with forms `a_i`, `a_i(l_i²) = 0`) would make
`η(a₁(t) a₂(t))` constant on the `(q²-1)/2` non-squares `t` of `L` (Lemmas 5.1(i), 5.3), but a
product of two independent linear forms takes each sign only `(q-1)²/2` times ((P5)). -/
theorem O_P0_le_one (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l1 l2 : L) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hdir : ∀ κ : F, l2 ^ 2 ≠ algebraMap F L κ * l1 ^ 2)
    (hO1 : ((kD Lset P0 (Projectivization.mk F ((l1, 0) : L × L) (by simp [hl1])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((a0 * l1, 0) : L × L) (by simp [hl1, ha00]))))
    (hO2 : ((kD Lset P0 (Projectivization.mk F ((l2, 0) : L × L) (by simp [hl2])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((a0 * l2, 0) : L × L) (by simp [hl2, ha00]))))
    (a1 a2 : L →ₗ[F] F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha1s : a1 (l1 ^ 2) = 0) (ha2s : a2 (l2 ^ 2) = 0) :
    False := by
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  obtain ⟨ε1, hε1, H1⟩ := lemma53 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l1 hl1 hO1 a1 ha1 ha1s
  obtain ⟨ε2, hε2, H2⟩ := lemma53 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l2 hl2 hO2 a2 ha2 ha2s
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  -- kernels: `ker a_i = F l_i²`
  have hkerS : ∀ (a : L →ₗ[F] F) (s : L), a ≠ 0 → s ≠ 0 → a s = 0 → ∀ y : L, a y = 0 →
      ∃ κ : F, y = algebraMap F L κ * s := by
    intro a s ha hs has y hy
    obtain ⟨z0', -, -, hker⟩ := ker_one_dim hL a ha
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  -- `(a₁, a₂) : L → F²` is a bijection
  have hinj : Function.Injective (fun y : L => (a1 y, a2 y)) := by
    intro y y' h
    simp only [Prod.mk.injEq] at h
    have h1 : a1 (y - y') = 0 := by rw [map_sub, h.1, sub_self]
    have h2 : a2 (y - y') = 0 := by rw [map_sub, h.2, sub_self]
    obtain ⟨κ1, hκ1⟩ := hkerS a1 _ ha1 (pow_ne_zero 2 hl1) ha1s _ h1
    obtain ⟨κ2, hκ2⟩ := hkerS a2 _ ha2 (pow_ne_zero 2 hl2) ha2s _ h2
    by_contra hne
    have hd : y - y' ≠ 0 := sub_ne_zero.mpr hne
    have hκ20 : κ2 ≠ 0 := by rintro rfl; apply hd; rw [hκ2]; simp
    apply hdir (κ1 / κ2)
    have hκ2L : algebraMap F L κ2 ≠ 0 := by simpa using hκ20
    rw [map_div₀]; field_simp
    rw [← hκ1, hκ2]; ring
  have hbij : Function.Bijective (fun y : L => (a1 y, a2 y)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_prod, hL, sq]⟩
  -- non-squares `t` are `-e l'²` and `a_i(t) ≠ 0`
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
  have hme : quadraticChar L (-e) = -1 := by
    rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
  have hns : ∀ t : L, ¬ IsSquare t → ∃ l' : L, l' ≠ 0 ∧ -e * l' ^ 2 = t := by
    intro t hts
    have ht0 : t ≠ 0 := by rintro rfl; exact hts ⟨0, by ring⟩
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
  have hat : ∀ (a : L →ₗ[F] F) (s : L), a ≠ 0 → IsSquare s → s ≠ 0 → a s = 0 →
      ∀ t : L, ¬ IsSquare t → a t ≠ 0 := by
    intro a s ha hss hs0 has t hts h0
    obtain ⟨κ, hκ⟩ := hkerS a s ha hs0 has t h0
    obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL κ
    obtain ⟨w, hw⟩ := hss
    exact hts ⟨r * w, by rw [hκ, hr, hw]; ring⟩
  have hsq1 : IsSquare (l1 ^ 2) := ⟨l1, by ring⟩
  have hsq2 : IsSquare (l2 ^ 2) := ⟨l2, by ring⟩
  -- the constant `K = D⟨l₁⟩ + D⟨l₂⟩` mod 2
  set K : ZMod 2 := (kD Lset P0 (Projectivization.mk F ((l1, 0) : L × L) (by simp [hl1])) : ZMod 2)
    + kD Lset P0 (Projectivization.mk F ((l2, 0) : L × L) (by simp [hl2]))
  set κ : ℤ := ε1 * ε2 * (if K = 0 then 1 else -1)
  have hκ : κ = 1 ∨ κ = -1 := by
    simp only [κ]; rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> split_ifs <;> simp
  -- `η(a₁(t) a₂(t)) = κ` for every non-square `t`
  have hconst : ∀ t : L, ¬ IsSquare t → ηF (a1 t * a2 t) = κ := by
    intro t hts
    obtain ⟨l', hl'0, hl'⟩ := hns t hts
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l1 l' hl1 hl'0
    have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l2 l' hl2 hl'0
    have hsum : (((if Submodule.span F (Set.range ![((l1, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ)) : ZMod 2)
        + ((if Submodule.span F (Set.range ![((l2, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2) = K := by
      rw [i1, i2]; simp only [K]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination ((kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'0])) : ZMod 2)
        + (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)) * h2
    have e1 := H1 l' hl'0
    have e2 := H2 l' hl'0
    rw [hl'] at e1 e2
    have hη1 := quadraticChar_dichotomy (hat a1 _ ha1 hsq1 (pow_ne_zero 2 hl1) ha1s t hts)
    have hη2 := quadraticChar_dichotomy (hat a2 _ ha2 hsq2 (pow_ne_zero 2 hl2) ha2s t hts)
    rw [map_mul]
    have hA : (if Submodule.span F (Set.range ![((l1, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℤ) else 0)
        = if ηF (a1 t) = ε1 then 1 else 0 := if_congr e1 rfl rfl
    have hB : (if Submodule.span F (Set.range ![((l2, 0) : L × L), (0, l')]) ∈ Lset then (1 : ℤ) else 0)
        = if ηF (a2 t) = ε2 then 1 else 0 := if_congr e2 rfl rfl
    rw [hA, hB] at hsum
    simp only [κ]
    rw [← hsum]
    exact sign_lemma _ _ _ _ hη1 hη2 hε1 hε2
  -- count: all `(q² - 1)/2` non-squares map into `{p : η(p₁p₂) = κ}`
  have hcount := card_eta_prod hF κ hκ
  have hns_card := card_nonsquares_L hF hL
  have hle : (univ.filter fun t : L => ¬ IsSquare t).card
      ≤ (univ.filter fun p : F × F => ηF (p.1 * p.2) = κ).card := by
    apply Finset.card_le_card_of_injOn (fun y => (a1 y, a2 y))
    · intro t ht
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at ht ⊢
      exact hconst t ht
    · intro y _ y' _ h; exact hinj h
  have hle' : ((univ.filter fun t : L => ¬ IsSquare t).card : ℚ)
      ≤ (univ.filter fun p : F × F => ηF (p.1 * p.2) = κ).card := by exact_mod_cast hle
  have hns' : 2 * ((univ.filter fun t : L => ¬ IsSquare t).card : ℚ) = Fintype.card F ^ 2 - 1 := by
    exact_mod_cast hns_card
  have hq : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  nlinarith


include hF hL he hc hinv in
/-- **Lemma 5.4, second half, for `P₁`: at most one direction of `P₁` lies in `O`.** -/
theorem O_P1_le_one (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (ha00 : a0 ≠ 0) (hx : ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2)
    (P0 : ℙ F (L × L)) (l1 l2 : L) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hdir : ∀ κ : F, -e * l2 ^ 2 ≠ algebraMap F L κ * (-e * l1 ^ 2))
    (hO1 : ((kD Lset P0 (Projectivization.mk F ((0, l1) : L × L) (by simp [hl1])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l1) : L × L) (by simp [hl1, ha00]))))
    (hO2 : ((kD Lset P0 (Projectivization.mk F ((0, l2) : L × L) (by simp [hl2])) : ZMod 2)
          = kD Lset P0 (Projectivization.mk F ((0, a0 * l2) : L × L) (by simp [hl2, ha00]))))
    (a1 a2 : L →ₗ[F] F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha1s : a1 (-e * l1 ^ 2) = 0)
    (ha2s : a2 (-e * l2 ^ 2) = 0) :
    False := by
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  obtain ⟨ε1, hε1, H1⟩ := lemma53_P1 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l1 hl1 hO1 a1 ha1 ha1s
  obtain ⟨ε2, hε2, H2⟩ := lemma53_P1 c hF hL e he Lset hc hinv η0 hη0 a0 ha0 ha00 hx P0 l2 hl2 hO2 a2 ha2 ha2s
  obtain ⟨X, hX⟩ := x_int hL Lset c hc
  -- kernels: `ker a_i = F l_i²`
  have hkerS : ∀ (a : L →ₗ[F] F) (s : L), a ≠ 0 → s ≠ 0 → a s = 0 → ∀ y : L, a y = 0 →
      ∃ κ : F, y = algebraMap F L κ * s := by
    intro a s ha hs has y hy
    obtain ⟨z0', -, -, hker⟩ := ker_one_dim hL a ha
    obtain ⟨κ1, h1⟩ := hker y hy
    obtain ⟨κ2, h2⟩ := hker s has
    have hκ2 : κ2 ≠ 0 := by rintro rfl; apply hs; rw [h2, zero_smul]
    refine ⟨κ1 / κ2, ?_⟩
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_div₀]
    have : algebraMap F L κ2 ≠ 0 := by simpa using hκ2
    field_simp
  -- `(a₁, a₂) : L → F²` is a bijection
  have hinj : Function.Injective (fun y : L => (a1 y, a2 y)) := by
    intro y y' h
    simp only [Prod.mk.injEq] at h
    have h1 : a1 (y - y') = 0 := by rw [map_sub, h.1, sub_self]
    have h2 : a2 (y - y') = 0 := by rw [map_sub, h.2, sub_self]
    have hn1 : -e * l1 ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he0) (pow_ne_zero 2 hl1)
    have hn2 : -e * l2 ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he0) (pow_ne_zero 2 hl2)
    obtain ⟨κ1, hκ1⟩ := hkerS a1 _ ha1 hn1 ha1s _ h1
    obtain ⟨κ2, hκ2⟩ := hkerS a2 _ ha2 hn2 ha2s _ h2
    by_contra hne
    have hd : y - y' ≠ 0 := sub_ne_zero.mpr hne
    have hκ20 : κ2 ≠ 0 := by rintro rfl; apply hd; rw [hκ2]; simp
    apply hdir (κ1 / κ2)
    have hκ2L : algebraMap F L κ2 ≠ 0 := by simpa using hκ20
    have key : algebraMap F L κ2 * (-e * l2 ^ 2) = algebraMap F L κ1 * (-e * l1 ^ 2) := by
      rw [← hκ1, ← hκ2]
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hκ2L]
    linear_combination key
  have hbij : Function.Bijective (fun y : L => (a1 y, a2 y)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_prod, hL, sq]⟩
  -- non-squares `t` are `-e l'²` and `a_i(t) ≠ 0`
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
  have hme : quadraticChar L (-e) = -1 := by
    rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
  have hns : ∀ t : L, ¬ IsSquare t → ∃ l' : L, l' ≠ 0 ∧ -e * l' ^ 2 = t := by
    intro t hts
    have ht0 : t ≠ 0 := by rintro rfl; exact hts ⟨0, by ring⟩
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
  have hat : ∀ (a : L →ₗ[F] F) (t : L), a ≠ 0 → ¬ IsSquare t → a t = 0 →
      ∀ s : L, s ≠ 0 → IsSquare s → a s ≠ 0 := by
    intro a t ha hts hat0 s hs0 hss h0
    have ht0 : t ≠ 0 := by rintro rfl; exact hts ⟨0, by ring⟩
    obtain ⟨κ, hκ⟩ := hkerS a t ha ht0 hat0 s h0
    have hκ0 : κ ≠ 0 := by rintro rfl; apply hs0; rw [hκ]; simp
    obtain ⟨r, hr⟩ := algebraMap_isSquare hF hL κ
    have hr0 : r ≠ 0 := by rintro rfl; apply hκ0; simpa using hr
    obtain ⟨w, hw⟩ := hss
    apply hts
    refine ⟨w / r, ?_⟩
    rw [hκ, hr] at hw
    field_simp
    linear_combination hw
  have hnsq1 : ¬ IsSquare (-e * l1 ^ 2) := by
    intro h; obtain ⟨w, hw⟩ := h; apply he
    obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
    refine ⟨i * w / l1, ?_⟩
    have : (i * w / l1) * (i * w / l1) = (i * i) * (w * w) / l1 ^ 2 := by ring
    rw [this, ← hi, ← hw]; field_simp
  have hnsq2 : ¬ IsSquare (-e * l2 ^ 2) := by
    intro h; obtain ⟨w, hw⟩ := h; apply he
    obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
    refine ⟨i * w / l2, ?_⟩
    have : (i * w / l2) * (i * w / l2) = (i * i) * (w * w) / l2 ^ 2 := by ring
    rw [this, ← hi, ← hw]; field_simp
  -- the constant `K = D⟨l₁⟩ + D⟨l₂⟩` mod 2
  set K : ZMod 2 := (kD Lset P0 (Projectivization.mk F ((0, l1) : L × L) (by simp [hl1])) : ZMod 2)
    + kD Lset P0 (Projectivization.mk F ((0, l2) : L × L) (by simp [hl2]))
  set κ : ℤ := ε1 * ε2 * (if K = 0 then 1 else -1)
  have hκ : κ = 1 ∨ κ = -1 := by
    simp only [κ]; rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> split_ifs <;> simp
  -- `η(a₁(s) a₂(s)) = κ` for every non-zero square `s`
  have hconst : ∀ s : L, s ≠ 0 → IsSquare s → ηF (a1 s * a2 s) = κ := by
    intro s hs0 hss
    obtain ⟨l, hl⟩ := hss
    have hl0 : l ≠ 0 := by rintro rfl; apply hs0; rw [hl]; ring
    have hls : l ^ 2 = s := by rw [hl]; ring
    have i1 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l1 hl0 hl1
    have i2 := lemma51_i hL Lset c hc e he hinv hF P0 X hX l l2 hl0 hl2
    have hsum : (((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l1)]) ∈ Lset then 1 else 0 : ℤ)) : ZMod 2)
        + ((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l2)]) ∈ Lset then 1 else 0 : ℤ) : ZMod 2) = K := by
      rw [i1, i2]; simp only [K]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination ((kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl0])) : ZMod 2)
        + (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)) * h2
    have e1 := H1 l hl0
    have e2 := H2 l hl0
    rw [hls] at e1 e2
    have hη1 := quadraticChar_dichotomy (hat a1 _ ha1 hnsq1 ha1s s hs0 ⟨l, hl⟩)
    have hη2 := quadraticChar_dichotomy (hat a2 _ ha2 hnsq2 ha2s s hs0 ⟨l, hl⟩)
    rw [map_mul]
    have hA : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l1)]) ∈ Lset then (1 : ℤ) else 0)
        = if ηF (a1 s) = ε1 then 1 else 0 := if_congr e1 rfl rfl
    have hB : (if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l2)]) ∈ Lset then (1 : ℤ) else 0)
        = if ηF (a2 s) = ε2 then 1 else 0 := if_congr e2 rfl rfl
    rw [hA, hB] at hsum
    simp only [κ]
    rw [← hsum]
    exact sign_lemma _ _ _ _ hη1 hη2 hε1 hε2
  -- count: the `(q² - 1)/2` non-zero squares map into `{p : η(p₁p₂) = κ}`
  have hcount := card_eta_prod hF κ hκ
  have hsq_card := card_nonzero_squares (F := L) (ringChar_L_ne_two hF hL)
  have hle : (univ.filter fun s : L => s ≠ 0 ∧ IsSquare s).card
      ≤ (univ.filter fun p : F × F => ηF (p.1 * p.2) = κ).card := by
    apply Finset.card_le_card_of_injOn (fun y => (a1 y, a2 y))
    · intro s hs
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hs ⊢
      exact hconst s hs.1 hs.2
    · intro y _ y' _ h; exact hinj h
  have hle' : ((univ.filter fun s : L => s ≠ 0 ∧ IsSquare s).card : ℚ)
      ≤ (univ.filter fun p : F × F => ηF (p.1 * p.2) = κ).card := by exact_mod_cast hle
  have hpos : 1 ≤ Fintype.card L := Fintype.card_pos
  have hsq' : 2 * ((univ.filter fun s : L => s ≠ 0 ∧ IsSquare s).card : ℚ) = Fintype.card F ^ 2 - 1 := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hsq_card
    push_cast [Nat.cast_sub hpos] at this
    rw [hL] at this; push_cast at this; exact this
  have hq : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  nlinarith

end BD.FieldModel
