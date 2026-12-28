import BD.Lines

/-!
# Lemma 6.1: the line sums of `w − w_*`

Let `L` be a `C₀`-invariant Cameron–Liebler class with weights `c`, and let `a`, `ε` be as in
Theorem 1.4(a) (`C(y) − C(η₀ y) = (ε/q) η(a(y))`).  Let `W` be a line mapped onto itself by an
`F`-linear `τ` with `ν(τ v) = η₀ ν(v)` and `τ² = η₀` (for the lines of Lemma 4.2, `tauE`).  Then
* `etaSum_zero_of_tau`: `∑_{P ∈ W} η(Φ_a(P)) = 0`, so `W` is not a tangent of `Q = {Φ_a = 0}`, and
  `|W ∩ Q| ∈ {0, 2}` (`card_singOn_of_tau`);
* `line_parity`: `χ_L(W) ≡ n_{P₀} − x + #{P ∈ W : η(Φ_a(P)) = ε} (mod 2)` — the parity argument of
  Lemma 6.1, using the integers `k_P` of (P2) and the pairing `P ↦ τP`;
* `lemma61`: with `c₃ = n_{P₀} − x + (q+1)/2 (mod 2)` and `w_*` as in the proof of Theorem 1.1,
  `∑_{v ∈ W ∖ 0} (w − w_*)(ν(v)) = 0` (`w = q · wfun`, `w_* = q · wstar`).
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

/-- `w/q`: `C(z) + C(η₀ z)`. -/
noncomputable def wfun (c : ℙ F (L × L) → ℚ) (e : L) (η0 : F) (y : L) : ℚ :=
  Cray c e y + Cray c e (algebraMap F L η0 * y)

/-- The candidate `w_*/q`: `[a(y) = 0]` if `c₃ = 0`, and `2/(q+1) − [a(y) = 0]` if `c₃ = 1`. -/
noncomputable def wstar (c3 : ZMod 2) (a : L →ₗ[F] F) (y : L) : ℚ :=
  if c3 = 0 then (if a y = 0 then 1 else 0)
  else 2 / ((Fintype.card F : ℚ) + 1) - (if a y = 0 then 1 else 0)

theorem sum_pmap_perm {M : Type*} [AddCommMonoid M] (W : Submodule F (L × L))
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτW : W.map (τ : (L × L) →ₗ[F] (L × L)) = W)
    (f : ℙ F (L × L) → M) :
    ∑ P ∈ ptsOn W, f (pmap τ P) = ∑ P ∈ ptsOn W, f P := by
  conv_rhs => rw [← hτW, ptsOn_map, sum_image (fun P _ R _ h => pmap_injective τ h)]

theorem eta_a_mk (e : L) (a : L →ₗ[F] F) (v : L × L) (hv : v ≠ 0) :
    ηF (phiA e a (Projectivization.mk F v hv).rep) = ηF (a (nu e v)) := by
  obtain ⟨μ, hμ⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← hμ, show (μ • v) = ((μ : F) • v) from rfl, eta_phi_unit_smul, phiA_apply]

theorem pmap_rep (τ : (L × L) ≃ₗ[F] (L × L)) (P : ℙ F (L × L)) :
    pmap τ P = Projectivization.mk F (τ P.rep) (by simpa using P.rep_nonzero) := by
  conv_lhs => rw [← Projectivization.mk_rep P]
  exact pmap_mk τ P.rep P.rep_nonzero

theorem eta_a_pmap (e : L) (a : L →ₗ[F] F) (η0 : F) (hη0 : ¬ IsSquare η0)
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v)
    (P : ℙ F (L × L)) :
    ηF (phiA e a (pmap τ P).rep) = - ηF (phiA e a P.rep) := by
  rw [pmap_rep, eta_a_mk, hτν, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hη0, phiA_apply]
  ring

theorem pmap_ne_self (e : L) (he : ¬ IsSquare e) (η0 : F) (hη0 : ¬ IsSquare η0)
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v)
    (P : ℙ F (L × L)) : pmap τ P ≠ P := by
  intro h
  obtain ⟨μ, hμ, hτ⟩ := (pmap_eq_iff τ P P).mp h
  have h1 := hτν P.rep
  rw [hτ, nu_smul] at h1
  have hν : nu e P.rep ≠ 0 := (nu_eq_zero_iff e he _).not.mpr P.rep_nonzero
  have h2 : algebraMap F L (μ ^ 2) = algebraMap F L η0 := mul_right_cancel₀ hν h1
  exact hη0 ⟨μ, by rw [← (algebraMap F L).injective h2]; ring⟩

theorem pmap_pmap (τ : (L × L) ≃ₗ[F] (L × L)) (η0 : F)
    (hττ : ∀ v, τ (τ v) = η0 • v) (P : ℙ F (L × L)) : pmap τ (pmap τ P) = P := by
  rw [pmap_rep τ P, pmap_mk]
  conv_rhs => rw [← Projectivization.mk_rep P]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨η0, (hττ P.rep).symm⟩

section line

variable (e : L) (he : ¬ IsSquare e) (η0 : F) (hη0 : ¬ IsSquare η0) (a : L →ₗ[F] F)
  (W : Submodule F (L × L)) (hW : Module.finrank F W = 2)
  (τ : (L × L) ≃ₗ[F] (L × L)) (hτW : W.map (τ : (L × L) →ₗ[F] (L × L)) = W)
  (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v)

include hη0 hτW hτν in
/-- `τ` reverses the sign of `η ∘ Φ_a`, so the character sum over `W` vanishes. -/
theorem etaSum_zero_of_tau : etaSum (phiA e a) W = 0 := by
  have h := sum_pmap_perm W τ hτW (fun P => ηF (phiA e a P.rep))
  simp only [eta_a_pmap e a η0 hη0 τ hτν, sum_neg_distrib] at h
  rw [etaSum]; linarith

include hη0 hτW hτν hW in
/-- `|W ∩ Q| ∈ {0, 2}`. -/
theorem card_singOn_of_tau (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)
    (he : ¬ IsSquare e) (ha : a ≠ 0) :
    (singOn (phiA e a) W).card = 0 ∨ (singOn (phiA e a) W).card = 2 := by
  have hns := phiA_noLine hF hL e he a ha W hW
  have h0 := etaSum_zero_of_tau e η0 hη0 a W τ hτW hτν
  rcases line_types (phiA e a) hF W hW hns with ⟨h2, -⟩ | ⟨h0', -⟩ | ⟨h1, θ, hθ, hθP⟩
  · exact Or.inr h2
  · exact Or.inl h0'
  · rw [etaSum_tangent (phiA e a) W hW θ h1 hθP] at h0
    have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rcases hθ with rfl | rfl <;> simp [hq] at h0

include hη0 hτW hτν hW in
/-- `2 · #{P ∈ W : η(Φ_a(P)) = ε} = q + 1 − |W ∩ Q|`. -/
theorem two_card_eps (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    2 * (((ptsOn W).filter fun P => ηF (phiA e a P.rep) = ε).card : ℤ)
      = Fintype.card F + 1 - (singOn (phiA e a) W).card := by
  have hpt : ∀ P ∈ ptsOn W, (2 * (if ηF (phiA e a P.rep) = ε then 1 else 0) : ℤ)
      = 1 - (if phiA e a P.rep = 0 then 1 else 0) + ε * ηF (phiA e a P.rep) := by
    intro P _
    by_cases h0 : phiA e a P.rep = 0
    · rcases hε with rfl | rfl <;> simp [h0]
    · rcases quadraticChar_dichotomy h0 with h | h <;> rcases hε with rfl | rfl <;> simp [h, h0]
  have hsum := sum_congr rfl hpt
  rw [← mul_sum, sum_boole, sum_add_distrib, sum_sub_distrib, sum_const, sum_boole,
    ← mul_sum] at hsum
  have h0 := etaSum_zero_of_tau e η0 hη0 a W τ hτW hτν
  rw [etaSum] at h0
  rw [h0, card_ptsOn_line W hW] at hsum
  rw [singOn]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_add, Nat.cast_one] at hsum
  linarith

end line

variable (c : ℙ F (L × L) → ℚ)
variable (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
  (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L)))
  (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
  (hinv : C0Invariant e Lset)

include hL he hc hinv in
/-- The weight of `τ P` is `C(η₀ ν)`. -/
theorem c_pmap_tau (η0 : F) (τ : (L × L) ≃ₗ[F] (L × L))
    (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v) (P : ℙ F (L × L)) :
    c (pmap τ P) = Cray c e (algebraMap F L η0 * nu e P.rep) := by
  rw [pmap_rep, c_eq_Cray c hL e he Lset hc hinv, hτν]

include hL he hc hinv in
theorem c_rep (P : ℙ F (L × L)) : c P = Cray c e (nu e P.rep) := by
  conv_lhs => rw [← Projectivization.mk_rep P]
  exact c_eq_Cray c hL e he Lset hc hinv _ _

theorem card_odd_cast (hF : ringChar F ≠ 2) : ((Fintype.card F : ℤ) : ZMod 2) = 1 := by
  have h := FiniteField.odd_card_of_char_ne_two hF
  have : (Fintype.card F : ℤ) = 2 * ((Fintype.card F / 2 : ℕ) : ℤ) + 1 := by
    have := Nat.div_add_mod (Fintype.card F) 2
    rw [h] at this; omega
  rw [this]; push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]; ring

include hF hL he hc hinv in
/-- **The parity step of Lemma 6.1.**  For a line `W` paired by `τ`:
`χ_L(W) ≡ n_{P₀} − x + #{P ∈ W : η(Φ_a(P)) = ε} (mod 2)`. -/
theorem line_parity (η0 : F) (hη0 : ¬ IsSquare η0) (a : L →ₗ[F] F) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (H5 : ∀ y : L, Cray c e y - Cray c e (algebraMap F L η0 * y)
      = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ))
    (W : Submodule F (L × L)) (hW : Module.finrank F W = 2)
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτW : W.map (τ : (L × L) →ₗ[F] (L × L)) = W)
    (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v) (hττ : ∀ v, τ (τ v) = η0 • v)
    (P0 : ℙ F (L × L)) (X : ℤ) (hX : ∑ P : ℙ F (L × L), c P = X) :
    (((if W ∈ Lset then 1 else 0 : ℤ)) : ZMod 2)
      = (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2)
        + ((((ptsOn W).filter fun P => ηF (phiA e a P.rep) = ε).card : ℤ) : ZMod 2) := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set χZ : ℤ := if W ∈ Lset then 1 else 0 with hχZ
  have hχ : ∑ P ∈ ptsOn W, c P = (χZ : ℚ) := by
    rw [hc W hW, hχZ]; split_ifs <;> simp
  -- `q χ = n_{P₀} − x + ∑ D(P)`
  have hw := weight_formula (finrank_K hL) Lset c hc P0
  have hc0 : ((Fintype.card F : ℚ) + 1) * (Fintype.card F * c P0) = (nP Lset P0 : ℚ) - X := by
    simp only [nP]; rw [hw, hX]; ring
  have hq : (Fintype.card F : ℚ) * χZ = ((nP Lset P0 : ℚ) - X) + ∑ P ∈ ptsOn W, (kD Lset P0 P : ℚ) := by
    rw [← hχ, mul_sum, sum_congr rfl (fun P _ => kdiff hL Lset c hc P0 P), sum_add_distrib, sum_const,
      card_ptsOn_line W hW, nsmul_eq_mul, ← hc0]
    push_cast; ring
  have hZ : (Fintype.card F : ℤ) * χZ = ((nP Lset P0 : ℤ) - X) + ∑ P ∈ ptsOn W, kD Lset P0 P := by
    have : (((Fintype.card F : ℤ) * χZ : ℤ) : ℚ)
        = ((((nP Lset P0 : ℤ) - X) + ∑ P ∈ ptsOn W, kD Lset P0 P : ℤ) : ℚ) := by
      push_cast; rw [hq]
    exact_mod_cast this
  -- `D(P) − D(τP) = ε η(Φ_a(P))`
  have hkτ : ∀ P : ℙ F (L × L), kD Lset P0 P - kD Lset P0 (pmap τ P) = ε * ηF (phiA e a P.rep) := by
    intro P
    have k1 := kdiff hL Lset c hc P0 P
    have k2 := kdiff hL Lset c hc P0 (pmap τ P)
    rw [c_rep c hL e he Lset hc hinv P] at k1
    rw [c_pmap_tau c hL e he Lset hc hinv η0 τ hτν P] at k2
    have h5 := H5 (nu e P.rep)
    have : ((kD Lset P0 P - kD Lset P0 (pmap τ P) : ℤ) : ℚ) = ((ε * ηF (phiA e a P.rep) : ℤ) : ℚ) := by
      push_cast
      rw [phiA_apply]
      have : (kD Lset P0 P : ℚ) - kD Lset P0 (pmap τ P)
          = Fintype.card F * (Cray c e (nu e P.rep) - Cray c e (algebraMap F L η0 * nu e P.rep)) := by
        linarith
      rw [this, h5]; field_simp
    exact_mod_cast this
  -- `m(P) = D(P) − [η(Φ_a P) = ε]` is `τ`-invariant
  let m : ℙ F (L × L) → ℤ := fun P => kD Lset P0 P - if ηF (phiA e a P.rep) = ε then 1 else 0
  have hm : ∀ P, m (pmap τ P) = m P := by
    intro P
    simp only [m]
    have h1 := hkτ P
    rw [eta_a_pmap e a η0 hη0 τ hτν P]
    have ht : ηF (phiA e a P.rep) = 0 ∨ ηF (phiA e a P.rep) = 1 ∨ ηF (phiA e a P.rep) = -1 := by
      by_cases h0 : phiA e a P.rep = 0
      · left; rw [h0, quadraticChar_zero]
      · rcases quadraticChar_dichotomy h0 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    rcases ht with h | h | h <;> rw [h] at h1 ⊢ <;> rcases hε with rfl | rfl <;> simp at h1 ⊢ <;> omega
  have hmsum : ∑ P ∈ ptsOn W, ((m P : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun P _ => pmap τ P) ?_ ?_ ?_ ?_
    · intro P _
      rw [hm P, ← Int.cast_add, ← two_mul, Int.cast_mul]
      rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
    · intro P _ _; exact pmap_ne_self e he η0 hη0 τ hτν P
    · intro P hP
      have h := mem_image_of_mem (pmap τ) hP
      rw [← ptsOn_map, hτW] at h; exact h
    · intro P _; exact pmap_pmap τ η0 hττ P
  have hsplit : ∑ P ∈ ptsOn W, kD Lset P0 P
      = ∑ P ∈ ptsOn W, m P + (((ptsOn W).filter fun P => ηF (phiA e a P.rep) = ε).card : ℤ) := by
    rw [← sum_boole, ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    simp only [m]; ring
  have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) hZ
  simp only [Int.cast_mul, card_odd_cast hF, one_mul, Int.cast_add, hsplit, Int.cast_sum] at h2
  rw [h2, hmsum, zero_add]

/-- `sum_ptsOn` with the decidability instances of this file. -/
theorem sum_ptsOn' (W : Submodule F (L × L)) (g : L × L → ℚ)
    (hg : ∀ (a : Fˣ) (v : L × L), g ((a : F) • v) = g v) :
    ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), g v
      = ((Fintype.card F : ℚ) - 1) * ∑ P ∈ ptsOn W, g P.rep := by
  convert sum_ptsOn (R := ℚ) W g hg using 2
  ext v; simp

include hL he hc hinv in
/-- `∑_{v ∈ W ∖ 0} (w/q)(ν(v)) = 2(q − 1) χ_L(W)`. -/
theorem sum_wfun_line (η0 : F) (W : Submodule F (L × L)) (hW : Module.finrank F W = 2)
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτW : W.map (τ : (L × L) →ₗ[F] (L × L)) = W)
    (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v) :
    ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), wfun c e η0 (nu e v)
      = 2 * ((Fintype.card F : ℚ) - 1) * (if W ∈ Lset then 1 else 0) := by
  have hpt : ∀ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W),
      wfun c e η0 (nu e v) = ptVal c v + ptVal c (τ v) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    have hτv : τ v ≠ 0 := by simpa using hv.1
    simp only [wfun, ptVal, hv.1, hτv, dif_neg, not_false_eq_true]
    rw [c_eq_Cray c hL e he Lset hc hinv, c_eq_Cray c hL e he Lset hc hinv, hτν]
  rw [sum_congr rfl hpt, sum_add_distrib]
  rw [sum_ptsOn' W (ptVal c) (fun a v => ptVal_smul c a a.ne_zero v)]
  rw [sum_ptsOn' W (fun v => ptVal c (τ v))
    (fun a v => by simp only [map_smul]; exact ptVal_smul c a a.ne_zero _)]
  have h1 : ∀ P : ℙ F (L × L), ptVal c P.rep = c P := by
    intro P; simp only [ptVal, P.rep_nonzero, dif_neg, not_false_eq_true, Projectivization.mk_rep]
  have h2 : ∀ P : ℙ F (L × L), ptVal c (τ P.rep) = c (pmap τ P) := by
    intro P
    have : τ P.rep ≠ 0 := by simpa using P.rep_nonzero
    simp only [ptVal, this, dif_neg, not_false_eq_true, pmap_rep]
  simp only [h1, h2]
  rw [sum_pmap_perm W τ hτW c, hc W hW]
  ring

/-- `∑_{v ∈ W ∖ 0} [Φ_a(v) = 0] = (q − 1) |W ∩ Q|`. -/
theorem sum_zero_line (e : L) (a : L →ₗ[F] F) (W : Submodule F (L × L)) :
    ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), (if a (nu e v) = 0 then (1 : ℚ) else 0)
      = ((Fintype.card F : ℚ) - 1) * (singOn (phiA e a) W).card := by
  have := sum_ptsOn' W (fun v => if phiA e a v = 0 then (1 : ℚ) else 0) (fun μ _ => by
    simp only [phi_unit_smul, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, μ.ne_zero, false_or])
  simp only [phiA_apply] at this
  rw [this, sum_boole, singOn]
  congr 2
  simp only [phiA_apply]

/-- `|W ∖ 0| = q² − 1`. -/
theorem card_line_nonzero (W : Submodule F (L × L)) (hW : Module.finrank F W = 2) :
    ∑ _v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), (1 : ℚ)
      = ((Fintype.card F : ℚ) - 1) * ((Fintype.card F : ℚ) + 1) := by
  rw [sum_ptsOn' W (fun _ => (1 : ℚ)) (fun _ _ => rfl), sum_const, card_ptsOn_line W hW,
    nsmul_eq_mul]
  push_cast; ring

/-- The constant `c₃ = n_{P₀} − x + (q+1)/2 (mod 2)` of Lemma 6.1. -/
noncomputable def c3const (Lset : Set (Submodule F (L × L))) (P0 : ℙ F (L × L)) (X : ℤ) : ZMod 2 :=
  (((nP Lset P0 : ℤ) - X + ((Fintype.card F + 1) / 2 : ℕ) : ℤ) : ZMod 2)

include hF hL he hc hinv in
/-- **Lemma 6.1, line form.**  For a line `W` paired by `τ`, `∑_{v ∈ W ∖ 0} (w − w_*)(ν(v)) = 0`. -/
theorem lemma61 (η0 : F) (hη0 : ¬ IsSquare η0) (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (H5 : ∀ y : L, Cray c e y - Cray c e (algebraMap F L η0 * y)
      = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ))
    (W : Submodule F (L × L)) (hW : Module.finrank F W = 2)
    (τ : (L × L) ≃ₗ[F] (L × L)) (hτW : W.map (τ : (L × L) →ₗ[F] (L × L)) = W)
    (hτν : ∀ v, nu e (τ v) = algebraMap F L η0 * nu e v) (hττ : ∀ v, τ (τ v) = η0 • v)
    (P0 : ℙ F (L × L)) (X : ℤ) (hX : ∑ P : ℙ F (L × L), c P = X) :
    ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W),
      (wfun c e η0 (nu e v) - wstar (c3const Lset P0 X) a (nu e v)) = 0 := by
  have hpar := line_parity c hF hL e he Lset hc hinv η0 hη0 a ε hε H5 W hW τ hτW hτν hττ P0 X hX
  have hcard := two_card_eps e η0 hη0 a W hW τ hτW hτν ε hε
  have hN0 := card_singOn_of_tau e η0 hη0 a W hW τ hτW hτν hF hL he ha
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hS0 := sum_zero_line e a W
  have hS1 := card_line_nonzero W hW
  set k : ℕ := (Fintype.card F + 1) / 2 with hk
  have hk2 : (Fintype.card F : ℤ) + 1 = 2 * k := by omega
  set N0 := (singOn (phiA e a) W).card
  set Ne := ((ptsOn W).filter fun P => ηF (phiA e a P.rep) = ε).card
  rw [sum_sub_distrib, sum_wfun_line c hL e he Lset hc hinv η0 W hW τ hτW hτν]
  have hq1 : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hc3 : c3const Lset P0 X = (((nP Lset P0 : ℤ) - X : ℤ) : ZMod 2) + ((k : ℤ) : ZMod 2) := by
    simp only [c3const]; rw [← hk]; push_cast; ring
  have hpar' : (((if W ∈ Lset then 1 else 0 : ℤ)) : ZMod 2)
      = c3const Lset P0 X + (if N0 = 0 then 0 else 1) := by
    rw [hpar, hc3]
    rcases hN0 with h0 | h2
    · have hNe : (Ne : ℤ) = k := by rw [h0] at hcard; push_cast at hcard; linarith
      rw [hNe, if_pos h0]; ring
    · have hNe : (Ne : ℤ) = k - 1 := by rw [h2] at hcard; push_cast at hcard; linarith
      have h2' : (2 : ZMod 2) = 0 := rfl
      rw [hNe, if_neg (by omega)]; push_cast; linear_combination (-1 : ZMod 2) * h2'
  have hWs : ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), wstar (c3const Lset P0 X) a (nu e v)
      = if c3const Lset P0 X = 0 then ((Fintype.card F : ℚ) - 1) * N0
        else 2 * ((Fintype.card F : ℚ) - 1) - ((Fintype.card F : ℚ) - 1) * N0 := by
    simp only [wstar]
    split_ifs with h
    · exact hS0
    · rw [sum_sub_distrib, hS0]
      have : ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), (2 / ((Fintype.card F : ℚ) + 1))
          = 2 / ((Fintype.card F : ℚ) + 1) * ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ W), (1 : ℚ) := by
        rw [mul_sum]; simp
      rw [this, hS1]; field_simp
  rw [hWs]
  rcases hN0 with h0 | h2
  · rw [if_pos h0] at hpar'
    rcases key (c3const Lset P0 X) with hc | hc <;> by_cases hWL : W ∈ Lset <;>
      simp only [hc, hWL, if_true, if_false, Int.cast_one, Int.cast_zero, eq_self_iff_true,
        one_ne_zero] at hpar' ⊢ <;>
      first
        | exact absurd hpar' (by decide)
        | (rw [h0]; push_cast; ring)
  · rw [if_neg (show N0 ≠ 0 by omega)] at hpar'
    rcases key (c3const Lset P0 X) with hc | hc <;> by_cases hWL : W ∈ Lset <;>
      simp only [hc, hWL, if_true, if_false, Int.cast_one, Int.cast_zero, eq_self_iff_true,
        one_ne_zero] at hpar' ⊢ <;>
      first
        | exact absurd hpar' (by decide)
        | (rw [h2]; push_cast; ring)

include hF hL he hc hinv in
/-- **Lemma 6.1, parameter form.**  For `b ∈ K*`, `l ≠ 0` and `l'`, with `s = ν(b) l²` and
`t = −e ν(b) l'²`: `∑_{α ≠ 0} (w − w_*)(s α² + t α^{2q}) = 0` (the line `b · m(l,l')`). -/
theorem ortho_alpha (η0 : F) (hη0 : ¬ IsSquare η0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (H5 : ∀ y : L, Cray c e y - Cray c e (algebraMap F L η0 * y)
      = (ε : ℚ) / Fintype.card F * (ηF (a y) : ℚ))
    (P0 : ℙ F (L × L)) (X : ℤ) (hX : ∑ P : ℙ F (L × L), c P = X)
    (b : L × L) (hb0 : nu e b ≠ 0) (l l' : L) (hl : l ≠ 0) :
    ∑ α ∈ univ.filter (fun α : L => α ≠ 0),
      (wfun c e η0 (nu e b * (l ^ 2 * α ^ 2 + (-e * l' ^ 2) * (α ^ Fintype.card F) ^ 2))
        - wstar (c3const Lset P0 X) a
            (nu e b * (l ^ 2 * α ^ 2 + (-e * l' ^ 2) * (α ^ Fintype.card F) ^ 2))) = 0 := by
  have hη00 : η0 ≠ 0 := by rintro rfl; exact hη0 ⟨0, by ring⟩
  have h := lemma61 c hF hL e he Lset hc hinv η0 hη0 a ha ε hε H5 (lineW e b hb0 l l')
    (finrank_lineW hL e b hb0 l l' hl) (tauE e b hb0 η0 hη00 a0 ha0)
    (tauE_map_lineW e b hb0 η0 hη00 a0 ha0 l l') (nu_tauE e b hb0 η0 hη00 a0 ha0)
    (tauE_tauE e b hb0 η0 hη00 a0 ha0) P0 X hX
  have h2 := sum_lineW (F := F) e b hb0 l l' hl
    (fun v => wfun c e η0 (nu e v) - wstar (c3const Lset P0 X) a (nu e v))
  simp only [nu_lineVec] at h2
  rw [← h2]
  convert h using 2

end BD.FieldModel
