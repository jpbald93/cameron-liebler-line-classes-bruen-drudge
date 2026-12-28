import BD.BruenDrudge
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The field model of §4: `PG(3,q) = ℙ_F(K)`, `K = L(ω)`, `ω² = e`

`F ⊂ L` are finite fields with `|L| = q²`, `q` odd, and `e ∈ L` is a non-square.  The field
`K = 𝔽_{q⁴} = L ⊕ ω L` is modelled by `L × L`, with `l + ω l' ↦ (l, l')`; its norm to `L` is
`ν (l, l') = l² - e l'²` (equation (3) of the paper), and multiplication is `mulK`.
For an `F`-linear form `a : L → F` (`a ≠ 0`, the form `a_d` of a direction `d = ker a`) the
quadratic form `Φ_a = a ∘ ν` is `phiA a`; its zero set is the quadric `Q_d`.

* `nu_mulK` — `ν` is multiplicative;
* `algebraMap_isSquare` — elements of `F` are squares in `L`;
* `ker_one_dim` — `ker a` is one-dimensional over `F`;
* `phiA_noLine` — **`Q_d` contains no line** (it is an elliptic quadric);
* `bd_field_isCLClass` — the Bruen–Drudge sets of the quadrics `Q_d` and their complements
  are Cameron–Liebler line classes of `PG(3,q)`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- The norm `K → L`: `ν (l + ω l') = l² - e l'²` (equation (3)). -/
def nu (e : L) (x : L × L) : L := x.1 ^ 2 - e * x.2 ^ 2

/-- Multiplication in `K = L(ω)`, `ω² = e`. -/
def mulK (e : L) (b x : L × L) : L × L := (b.1 * x.1 + e * (b.2 * x.2), b.1 * x.2 + b.2 * x.1)

/-- `ν` is multiplicative (Brahmagupta's identity). -/
theorem nu_mulK (e : L) (b x : L × L) : nu e (mulK e b x) = nu e b * nu e x := by
  simp only [nu, mulK]; ring

theorem nu_eq_zero_iff (e : L) (he : ¬ IsSquare e) (x : L × L) : nu e x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases h2 : x.2 = 0
    · have h1 : x.1 ^ 2 = 0 := by simpa [nu, h2] using h
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      exact Prod.ext this h2
    · exfalso; apply he
      refine ⟨x.1 / x.2, ?_⟩
      have : x.1 ^ 2 = e * x.2 ^ 2 := by simp only [nu] at h; linear_combination h
      field_simp
      linear_combination -this
  · rintro rfl; simp [nu]

/-- The symmetric bilinear form `(x, y) ↦ a (x₁ y₁ - e x₂ y₂)`. -/
noncomputable def bilinA (e : L) (a : L →ₗ[F] F) : LinearMap.BilinMap F (L × L) F :=
  LinearMap.mk₂ F (fun x y => a (x.1 * y.1 - e * (x.2 * y.2)))
    (by intro x x' y; rw [← map_add]; simp only [Prod.fst_add, Prod.snd_add]; ring_nf)
    (by intro c x y; rw [← map_smul]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_sub, smul_mul_assoc, mul_smul_comm])
    (by intro x y y'; rw [← map_add]; simp only [Prod.fst_add, Prod.snd_add]; ring_nf)
    (by intro c x y; rw [← map_smul]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_sub, mul_smul_comm])

/-- The quadratic form `Φ_a = a ∘ ν` on `K = L × L` (an `F`-space of dimension 4). -/
noncomputable def phiA (e : L) (a : L →ₗ[F] F) : QuadraticForm F (L × L) :=
  (bilinA e a).toQuadraticMap

theorem phiA_apply (e : L) (a : L →ₗ[F] F) (x : L × L) : phiA e a x = a (nu e x) := by
  simp [phiA, bilinA, nu, sq, mul_assoc]

theorem card_L_eq (hL : Fintype.card L = Fintype.card F ^ 2) : Module.finrank F L = 2 := by
  have h := (Module.card_eq_pow_finrank (K := F) (V := L))
  rw [hL] at h
  exact (Nat.pow_right_injective Fintype.one_lt_card h).symm

/-- `ker a` is one-dimensional over `F`. -/
theorem ker_one_dim (hL : Fintype.card L = Fintype.card F ^ 2) (a : L →ₗ[F] F) (ha : a ≠ 0) :
    ∃ z0 : L, z0 ≠ 0 ∧ a z0 = 0 ∧ ∀ x : L, a x = 0 → ∃ c : F, x = c • z0 := by
  have h2 := card_L_eq hL
  have hrange : Module.finrank F (LinearMap.range a) = 1 := by
    have hle : Module.finrank F (LinearMap.range a) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range a); simpa using this
    have hpos : 0 < Module.finrank F (LinearMap.range a) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      by_contra hcon; push_neg at hcon
      apply ha; ext x
      have := hcon ⟨a x, LinearMap.mem_range_self a x⟩
      simpa using congrArg Subtype.val this
    omega
  have hker : Module.finrank F (LinearMap.ker a) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker a
    omega
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.mp hker
  refine ⟨v, fun h => hv (Subtype.ext h), v.2, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hall ⟨x, hx⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

theorem ringChar_L_ne_two (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) :
    ringChar L ≠ 2 := by
  intro h
  have h1 := (FiniteField.even_card_iff_char_two (F := L)).mp h
  have h2 := FiniteField.odd_card_of_char_ne_two hF
  rw [hL] at h1
  have : Fintype.card F ^ 2 % 2 = 1 := by rw [Nat.pow_mod, h2]
  omega

/-- Every element of `F` is a square in `L`. -/
theorem algebraMap_isSquare (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)
    (c : F) : IsSquare (algebraMap F L c) := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact ⟨0, by ring⟩
  have hc' : algebraMap F L c ≠ 0 := by simpa using hc
  rw [FiniteField.isSquare_iff (ringChar_L_ne_two hF hL) hc', hL]
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
  have hexp : Fintype.card F ^ 2 / 2 = (Fintype.card F - 1) * (k + 1) := by
    rw [hk]
    have : (2 * k + 1) ^ 2 = 2 * ((2 * k) * (k + 1)) + 1 := by ring
    rw [this, Nat.add_sub_cancel]
    omega
  rw [hexp, pow_mul, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, one_pow]

theorem nu_add_smul (e : L) (w1 w2 : L × L) (t : F) :
    nu e (w1 + t • w2) = nu e w1 + algebraMap F L t * (2 * (w1.1 * w2.1 - e * (w1.2 * w2.2)))
      + (algebraMap F L t) ^ 2 * nu e w2 := by
  simp only [nu, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [Algebra.smul_def]; ring

theorem nu_add (e : L) (w1 w2 : L × L) :
    nu e (w1 + w2) = nu e w1 + 2 * (w1.1 * w2.1 - e * (w1.2 * w2.2)) + nu e w2 := by
  simp only [nu, Prod.fst_add, Prod.snd_add]; ring

/-- **The quadric `Q_d` contains no line** (so it is an elliptic quadric of `PG(3,q)`). -/
theorem phiA_noLine (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) : NoLine (phiA e a) := by
  intro W hW
  by_contra hcon
  push_neg at hcon
  have hz : ∀ v ∈ W, a (nu e v) = 0 := fun v hv => by rw [← phiA_apply]; exact hcon v hv
  obtain ⟨z0, hz0, -, hker⟩ := ker_one_dim hL a ha
  have hF2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain b := Module.finBasisOfFinrankEq F W hW
  set w1 : L × L := (b 0 : L × L)
  set w2 : L × L := (b 1 : L × L)
  have hw1 : w1 ∈ W := (b 0).2
  have hw2 : w2 ∈ W := (b 1).2
  have hind : ∀ s t : F, s • w1 + t • w2 = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have hli := b.linearIndependent
    have hpair : LinearIndependent F ![b 0, b 1] := by
      convert hli using 1; funext i; fin_cases i <;> rfl
    rw [LinearIndependent.pair_iff] at hpair
    apply hpair
    apply Subtype.ext
    simpa using hst
  have hw2ne : w2 ≠ 0 := by
    intro h; have := hind 0 1 (by simp [h]); simp at this
  have hw1ne : w1 ≠ 0 := by
    intro h; have := hind 1 0 (by simp [h]); simp at this
  -- the three coefficients lie in `ker a = F z0`
  obtain ⟨α, hα⟩ := hker _ (hz w1 hw1)
  obtain ⟨β, hβ⟩ := hker _ (hz w2 hw2)
  have hT : a (2 * (w1.1 * w2.1 - e * (w1.2 * w2.2))) = 0 := by
    have h := hz (w1 + w2) (W.add_mem hw1 hw2)
    rw [nu_add, map_add, map_add, hz w1 hw1, hz w2 hw2] at h
    simpa using h
  obtain ⟨t, ht⟩ := hker _ hT
  have hn1 : nu e w1 ≠ 0 := fun h => hw1ne ((nu_eq_zero_iff e he w1).mp h)
  have hn2 : nu e w2 ≠ 0 := fun h => hw2ne ((nu_eq_zero_iff e he w2).mp h)
  have hβ0 : β ≠ 0 := by rintro rfl; apply hn2; rw [hβ, zero_smul]
  -- `u = w1 τ(w2)`: its `ω`-coordinate vanishes
  set u0 := w1.1 * w2.1 - e * (w1.2 * w2.2)
  set u1 := w1.2 * w2.1 - w1.1 * w2.2
  have hbr : u0 ^ 2 - e * u1 ^ 2 = nu e w1 * nu e w2 := by simp only [u0, u1, nu]; ring
  have hu1 : u1 = 0 := by
    by_contra hu1
    apply he
    have h2L : (2 : L) ≠ 0 := Ring.two_ne_zero (ringChar_L_ne_two hF hL)
    have h2u : 2 * u0 = algebraMap F L t * z0 := by rw [ht, Algebra.smul_def]
    have hu0 : u0 = algebraMap F L (t / 2) * z0 := by
      rw [map_div₀, map_ofNat]; field_simp; linear_combination h2u
    obtain ⟨s, hs⟩ := algebraMap_isSquare hF hL ((t / 2) ^ 2 - α * β)
    refine ⟨s * z0 / u1, ?_⟩
    have key : e * u1 ^ 2 = algebraMap F L ((t / 2) ^ 2 - α * β) * z0 ^ 2 := by
      have h1 : nu e w1 * nu e w2 = algebraMap F L (α * β) * z0 ^ 2 := by
        rw [hα, hβ, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
      rw [map_sub, map_pow]
      linear_combination -hbr - h1 + (by rw [hu0]; ring : u0 ^ 2 = (algebraMap F L (t / 2)) ^ 2 * z0 ^ 2)
    rw [hs] at key
    field_simp
    linear_combination key
  -- hence `w1 = r w2` for some `r ∈ L`
  obtain ⟨r, hr1, hr2⟩ : ∃ r : L, w1.1 = r * w2.1 ∧ w1.2 = r * w2.2 := by
    by_cases h21 : w2.1 = 0
    · have h22 : w2.2 ≠ 0 := by
        intro h22; exact hw2ne (Prod.ext h21 h22)
      have h11 : w1.1 = 0 := by
        have : w1.1 * w2.2 = 0 := by simp only [u1] at hu1; rw [h21] at hu1; linear_combination -hu1
        exact (mul_eq_zero.mp this).resolve_right h22
      exact ⟨w1.2 / w2.2, by rw [h11, h21, mul_zero], by field_simp⟩
    · refine ⟨w1.1 / w2.1, by field_simp, ?_⟩
      have : w1.2 * w2.1 = w1.1 * w2.2 := by simp only [u1] at hu1; linear_combination hu1
      field_simp; linear_combination this
  -- `(r + λ)² ∈ F` for all `λ ∈ F`
  have hsq : ∀ l : F, ∃ c : F, (r + algebraMap F L l) ^ 2 = algebraMap F L c := by
    intro l
    have h := hz (w1 + l • w2) (W.add_mem hw1 (W.smul_mem l hw2))
    have hnu : nu e (w1 + l • w2) = (r + algebraMap F L l) ^ 2 * nu e w2 := by
      simp only [nu, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, hr1, hr2]; ring
    rw [hnu] at h
    obtain ⟨c, hc⟩ := hker _ h
    refine ⟨c / β, ?_⟩
    rw [hβ, Algebra.smul_def, Algebra.smul_def] at hc
    have hb : algebraMap F L β ≠ 0 := by simpa using hβ0
    rw [map_div₀]
    field_simp
    have := mul_right_cancel₀ hz0 (show ((r + algebraMap F L l) ^ 2 * algebraMap F L β) * z0
      = algebraMap F L c * z0 by rw [← hc]; ring)
    linear_combination this
  obtain ⟨c0, hc0⟩ := hsq 0
  obtain ⟨c1, hc1⟩ := hsq 1
  have hrF : r = algebraMap F L ((c1 - c0 - 1) / 2) := by
    rw [map_div₀, map_sub, map_sub, map_one, map_ofNat]
    have h2L : (2 : L) ≠ 0 := by
      intro h; apply hF2
      have : algebraMap F L 2 = 0 := by rw [map_ofNat]; exact h
      exact (map_eq_zero_iff _ (algebraMap F L).injective).mp this
    field_simp
    rw [map_zero, add_zero] at hc0
    rw [map_one] at hc1
    linear_combination hc1 - hc0
  -- contradiction with independence
  have := hind 1 (-((c1 - c0 - 1) / 2)) (by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, one_smul, neg_smul, Prod.fst_neg]
      simp only [Algebra.smul_def]
      rw [hr1, hrF]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, one_smul, neg_smul, Prod.snd_neg]
      simp only [Algebra.smul_def]
      rw [hr2, hrF]; ring)
  exact one_ne_zero this.1

/-- The Bruen–Drudge sets of the quadrics `Q_d = {Φ_a = 0}` of the field model, and their
complements, are Cameron–Liebler line classes of `PG(3,q) = ℙ_F(K)`. -/
theorem bd_field_isCLClass (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsCLClass (bdSet (phiA e a) ε) ∧ IsCLClass (bdComplSet (phiA e a) ε) :=
  ⟨bd_isCLClass _ hF (phiA_noLine hF hL e he a ha) ε hε,
    bd_compl_isCLClass _ hF (phiA_noLine hF hL e he a ha) ε hε⟩

end BD.FieldModel
