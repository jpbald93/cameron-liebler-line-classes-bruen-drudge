import BD.Lemma62
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Lemma 6.3: the sets of `𝒴` separate the functions on directions

Let `G : L → ℚ` be invariant under `F*` (a function of the direction) with
* `∑_{α ≠ 0} G(c α²) = 0` for all `c ≠ 0` (the sets `P₀`, `P₁`: lines `a`, `a'` and their images),
* `∑_{α ≠ 0} G(c (α² + α^{2q} z)) = 0` for all `c ≠ 0` and non-squares `z` (the sets `c · Y(1, z)`).

Then `G = 0` on `L*` (`lemma63`).  The proof is the character argument of Lemma 6.3: for every
complex character `ψ` the transform `ĝ(ψ) = ∑_y G(y) ψ⁻¹(y)` vanishes — trivially if `ψ` is
non-trivial on `F*`, by the first family if `ψ² = 1`, and by Lemma 6.2 otherwise — and characters
separate the points of `L*` (`sum_mulChar_eq_zero`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- `ℂ` has enough roots of unity. -/
instance BD.hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

local notation "qq" => Fintype.card F

noncomputable instance : Fintype (MulChar L ℂ) := Fintype.ofFinite _

/-- Characters separate the points: `∑_ψ ψ(a) = 0` for `a ≠ 0, 1`. -/
theorem sum_mulChar_eq_zero (a : L) (ha : a ≠ 1) : ∑ ψ : MulChar L ℂ, ψ a = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity L ℂ ha
  have h : χ a * ∑ ψ : MulChar L ℂ, ψ a = ∑ ψ : MulChar L ℂ, ψ a := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ (fun ψ => by simp [MulChar.coeToFun_mul])
  have : (1 - χ a) * ∑ ψ : MulChar L ℂ, ψ a = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hχ
  · exact h1

/-- The transform `ĝ(ψ) = ∑_y g(y) ψ⁻¹(y)`. -/
noncomputable def ghat (g : L → ℂ) (ψ : MulChar L ℂ) : ℂ := ∑ y : L, g y * ψ⁻¹ y

/-- **Inversion.**  `∑_ψ ψ(y) ĝ(ψ) = #X · g(y)` for `y ≠ 0`. -/
theorem inversion (g : L → ℂ) (y : L) (hy : y ≠ 0) :
    ∑ ψ : MulChar L ℂ, ψ y * ghat g ψ = (Fintype.card (MulChar L ℂ) : ℂ) * g y := by
  simp only [ghat, mul_sum]
  rw [sum_comm]
  have hx : ∀ x : L, ∑ ψ : MulChar L ℂ, ψ y * (g x * ψ⁻¹ x)
      = if x = y then (Fintype.card (MulChar L ℂ) : ℂ) * g y else 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; rw [if_neg (Ne.symm hy)]; simp [MulChar.map_zero]
    · have : ∀ ψ : MulChar L ℂ, ψ y * (g x * ψ⁻¹ x) = g x * ψ (y * x⁻¹) := by
        intro ψ; rw [MulChar.inv_apply', map_mul]; ring
      simp_rw [this, ← mul_sum]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl, mul_inv_cancel₀ hx0]
        simp [MulChar.map_one, mul_comm]
      · rw [if_neg hxy, sum_mulChar_eq_zero _ (by
          intro h; apply hxy; field_simp at h; exact h.symm), mul_zero]
  rw [sum_congr rfl (fun x _ => hx x), sum_ite_eq', if_pos (mem_univ _)]

/-- `ĝ(ψ) · ∑_{α ≠ 0} ψ(w α) = 0` when the `g`-sums over all multiples `c · w(α)` vanish. -/
theorem ghat_mul_sum (g : L → ℂ) (w : L → L) (hw : ∀ α, α ≠ 0 → w α ≠ 0)
    (horth : ∀ c : L, c ≠ 0 → ∑ α ∈ univ.filter (fun α : L => α ≠ 0), g (c * w α) = 0)
    (ψ : MulChar L ℂ) :
    ghat g ψ * ∑ α ∈ univ.filter (fun α : L => α ≠ 0), ψ (w α) = 0 := by
  have h0 : ∑ c : L, ψ⁻¹ c * ∑ α ∈ univ.filter (fun α : L => α ≠ 0), g (c * w α) = 0 := by
    refine sum_eq_zero fun c _ => ?_
    by_cases hc : c = 0
    · rw [hc, MulChar.map_zero, zero_mul]
    · rw [horth c hc, mul_zero]
  rw [← h0, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  have hwα : w α ≠ 0 := hw α (by simpa using hα)
  -- substitute `y = c · w(α)`
  have hsub : ∑ c : L, ψ⁻¹ c * g (c * w α) = ∑ y : L, ψ⁻¹ (y * (w α)⁻¹) * g y := by
    refine Fintype.sum_bijective (fun c => c * w α) ?_ _ _ (fun c => by
      simp only; rw [mul_inv_cancel_right₀ hwα])
    exact ⟨fun c d h => mul_right_cancel₀ hwα h, fun y => ⟨y * (w α)⁻¹, by
      simp only; rw [inv_mul_cancel_right₀ hwα]⟩⟩
  rw [hsub, ghat, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [MulChar.inv_apply', MulChar.inv_apply', mul_inv, inv_inv, map_mul]
  ring

variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)

include hF hL in
/-- **Lemma 6.3**, in the form used: a direction function with zero sums over the sets of `𝒴` and
their multiples vanishes on `L*` (assuming `Weil3`). -/
theorem lemma63 (hW3 : Weil3 L) (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (G : L → ℚ)
    (hG : ∀ f : F, f ≠ 0 → ∀ y : L, G (algebraMap F L f * y) = G y)
    (h0 : ∀ c : L, c ≠ 0 → ∑ α ∈ univ.filter (fun α : L => α ≠ 0), G (c * α ^ 2) = 0)
    (h1 : ∀ c : L, c ≠ 0 → ∀ z : L, ¬ IsSquare z →
      ∑ α ∈ univ.filter (fun α : L => α ≠ 0), G (c * (α ^ 2 + (α ^ qq) ^ 2 * z)) = 0)
    (y : L) (hy : y ≠ 0) : G y = 0 := by
  set g : L → ℂ := fun y => (G y : ℂ)
  have hall : ∀ ψ : MulChar L ℂ, ghat g ψ = 0 := by
    intro ψ
    by_cases hψF : ∀ f : F, f ≠ 0 → ψ (algebraMap F L f) = 1
    · by_cases hψ2 : ψ ^ 2 = 1
      · -- the sets `P₀`, `P₁`
        have h := ghat_mul_sum g (fun α => α ^ 2) (fun α hα => pow_ne_zero 2 hα)
          (fun c hc => by simp only [g]; exact_mod_cast h0 c hc) ψ
        have hs : ∑ α ∈ univ.filter (fun α : L => α ≠ 0), ψ (α ^ 2)
            = ((univ.filter (fun α : L => α ≠ 0)).card : ℂ) := by
          rw [card_eq_sum_ones, Nat.cast_sum]
          refine sum_congr rfl fun α hα => ?_
          have hα0 : α ≠ 0 := by simpa using hα
          rw [map_pow, ← MulChar.pow_apply' ψ two_ne_zero, hψ2,
            MulChar.one_apply (isUnit_iff_ne_zero.mpr hα0), Nat.cast_one]
        rw [hs] at h
        have hc : ((univ.filter (fun α : L => α ≠ 0)).card : ℂ) ≠ 0 := by
          rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ]
          have : 1 < Fintype.card L := Fintype.one_lt_card
          exact_mod_cast (show Fintype.card L - 1 ≠ 0 by omega)
        exact (mul_eq_zero.mp h).resolve_right hc
      · -- Lemma 6.2
        obtain ⟨z, hz, hS⟩ := lemma62 hF hL hW3 η0 hη0 a0 ha0 ψ hψF hψ2
        have hw : ∀ α : L, α ≠ 0 → α ^ 2 + (α ^ qq) ^ 2 * z ≠ 0 := by
          intro α hα h
          apply hz
          have hq : α ^ qq ≠ 0 := pow_ne_zero _ hα
          obtain ⟨r, hr⟩ := neg_one_isSquare hF hL
          refine ⟨r * (α / α ^ qq), ?_⟩
          have : z = -(α ^ 2 / (α ^ qq) ^ 2) := by field_simp; linear_combination h
          rw [this, show r * (α / α ^ qq) * (r * (α / α ^ qq)) = (r * r) * (α ^ 2 / (α ^ qq) ^ 2) by ring,
            ← hr]; ring
        have h := ghat_mul_sum g (fun α => α ^ 2 + (α ^ qq) ^ 2 * z) hw
          (fun c hc => by simp only [g]; exact_mod_cast h1 c hc z hz) ψ
        have hs : ∑ α ∈ univ.filter (fun α : L => α ≠ 0), ψ (α ^ 2 + (α ^ qq) ^ 2 * z)
            = Ssum (F := F) ψ z := by
          rw [Ssum, ← sum_filter_add_sum_filter_not univ (fun α : L => α ≠ 0)]
          have : ∑ α ∈ univ.filter (fun α : L => ¬ α ≠ 0), ψ (α ^ 2 + (α ^ qq) ^ 2 * z) = 0 := by
            refine sum_eq_zero fun α hα => ?_
            have : α = 0 := by simpa using hα
            subst this
            simp [zero_pow two_ne_zero, zero_pow Fintype.card_ne_zero, MulChar.map_zero]
          rw [this, add_zero]
        rw [hs] at h
        exact (mul_eq_zero.mp h).resolve_right hS
    · -- `ψ` is non-trivial on `F*`
      push_neg at hψF
      obtain ⟨f, hf, hψf⟩ := hψF
      have hfL : algebraMap F L f ≠ 0 := by simpa using hf
      have h : ghat g ψ = ψ⁻¹ (algebraMap F L f) * ghat g ψ := by
        simp only [ghat, mul_sum]
        refine (Fintype.sum_bijective (fun y => algebraMap F L f * y)
          ⟨fun a b h => mul_left_cancel₀ hfL h, fun y => ⟨(algebraMap F L f)⁻¹ * y, by
            simp only; rw [mul_inv_cancel_left₀ hfL]⟩⟩ _ _ (fun y => ?_)).symm
        simp only [g]; rw [hG f hf, map_mul]; ring
      have hinv : ψ⁻¹ (algebraMap F L f) ≠ 1 := by
        intro h1; apply hψf
        have := mulChar_mul_inv ψ _ hfL
        rw [h1, mul_one] at this; exact this
      have : (1 - ψ⁻¹ (algebraMap F L f)) * ghat g ψ = 0 := by
        rw [sub_mul, one_mul, ← h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hinv))
  have hinv := inversion g y hy
  simp only [hall, mul_zero, sum_const_zero] at hinv
  have hX : (Fintype.card (MulChar L ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have : g y = 0 := (mul_eq_zero.mp hinv.symm).resolve_left hX
  simpa [g] using this

end BD.FieldModel
