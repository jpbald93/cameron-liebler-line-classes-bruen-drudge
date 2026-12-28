import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import BD.CharSums

/-!
# Points, lines and quadrics of a finite projective space

`V` is a finite-dimensional vector space over the finite field `F`; the points are `ℙ F V`, a line
is a 2-dimensional subspace `W`, and the point `P` lies on `W` when `P.rep ∈ W`.
For a quadratic form `Φ` on `V`:
* `sum_ptsOn` — sums over the points of a subspace versus sums over its nonzero vectors;
* `card_ptsOn_line` — a line has `q + 1` points;
* `line_types` — if `Φ` is not identically zero on a line, the line is a secant (two singular
  points, `η ∘ Φ` sums to `0`), an external line (no singular point, sum `0`) or a tangent (one
  singular point, `η ∘ Φ` constant on the other `q` points).  This is preliminary (P3).
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

local notation "η" => quadraticChar F

noncomputable instance instFintypeProj : Fintype (ℙ F V) := Fintype.ofFinite _

open Classical in
/-- The points of `ℙ F V` lying in the subspace `W`. -/
noncomputable def ptsOn (W : Submodule F V) : Finset (ℙ F V) := univ.filter fun P => P.rep ∈ W

theorem mem_ptsOn {W : Submodule F V} {P : ℙ F V} : P ∈ ptsOn W ↔ P.rep ∈ W := by
  classical
  simp [ptsOn]

theorem unit_smul_mem_iff {W : Submodule F V} (a : Fˣ) (v : V) : (a : F) • v ∈ W ↔ v ∈ W :=
  Submodule.smul_mem_iff W a.ne_zero

open Classical in
/-- Nonzero vectors versus points times units. -/
theorem sum_nonzero {M : Type*} [AddCommMonoid M] (g : V → M) :
    ∑ v ∈ univ.filter (fun v : V => v ≠ 0), g v = ∑ P : ℙ F V, ∑ a : Fˣ, g ((a : F) • P.rep) := by
  rw [← Finset.sum_product' (s := (univ : Finset (ℙ F V))) (t := (univ : Finset Fˣ))
    (f := fun P a => g ((a : F) • P.rep))]
  symm
  refine Finset.sum_bij (fun x _ => (x.2 : F) • x.1.rep) ?_ ?_ ?_ ?_
  · intro x _
    simp only [mem_filter, mem_univ, true_and, ne_eq, smul_eq_zero, not_or]
    exact ⟨x.2.ne_zero, x.1.rep_nonzero⟩
  · intro x _ y _ h
    simp only at h
    have hP : x.1 = y.1 := by
      have h1 : Projectivization.mk F ((x.2 : F) • x.1.rep) (smul_ne_zero x.2.ne_zero x.1.rep_nonzero)
          = x.1 := by
        rw [← Projectivization.mk_rep x.1]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨x.2, by simp [Units.smul_def]⟩
      have h2 : Projectivization.mk F ((y.2 : F) • y.1.rep) (smul_ne_zero y.2.ne_zero y.1.rep_nonzero)
          = y.1 := by
        rw [← Projectivization.mk_rep y.1]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨y.2, by simp [Units.smul_def]⟩
      rw [← h1, ← h2]; simp only [h]
    have ha : x.2 = y.2 := by
      rw [hP] at h
      have := smul_left_injective F y.1.rep_nonzero h
      exact Units.ext this
    exact Prod.ext hP ha
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    refine ⟨(Projectivization.mk F v hv, a⁻¹), mem_univ _, ?_⟩
    simp only
    rw [← ha, Units.smul_def, smul_smul]
    simp
  · intro x _; rfl

open Classical in
/-- Nonzero vectors of a subspace versus its points. -/
theorem sum_nonzero_sub {M : Type*} [AddCommMonoid M] (W : Submodule F V) (g : V → M) :
    ∑ v ∈ univ.filter (fun v : V => v ≠ 0 ∧ v ∈ W), g v
      = ∑ P ∈ ptsOn W, ∑ a : Fˣ, g ((a : F) • P.rep) := by
  have h := sum_nonzero (F := F) (fun v => if v ∈ W then g v else 0)
  rw [sum_filter] at h
  rw [sum_filter]
  simp_rw [ite_and]
  rw [h, ptsOn, sum_filter]
  apply sum_congr rfl
  intro P _
  by_cases hP : P.rep ∈ W
  · simp [hP, unit_smul_mem_iff]
  · simp [hP, unit_smul_mem_iff]

open Classical in
/-- Sums of a scale-invariant function over the nonzero vectors of `W` are `(q - 1)` times its
sum over the points of `W`. -/
theorem sum_ptsOn {R : Type*} [CommRing R] (W : Submodule F V) (g : V → R)
    (hg : ∀ (a : Fˣ) (v : V), g ((a : F) • v) = g v) :
    ∑ v ∈ univ.filter (fun v : V => v ≠ 0 ∧ v ∈ W), g v
      = ((Fintype.card F : R) - 1) * ∑ P ∈ ptsOn W, g P.rep := by
  rw [sum_nonzero_sub, mul_sum]
  apply sum_congr rfl
  intro P _
  simp_rw [hg, sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]; ring

/-! ### Coordinates on a line -/

open Classical in
/-- Sums over the vectors of a 2-dimensional subspace in coordinates. -/
theorem sum_line_coords {M : Type*} [AddCommMonoid M] (W : Submodule F V)
    (b : Module.Basis (Fin 2) F W) (g : V → M) :
    ∑ v ∈ univ.filter (fun v : V => v ∈ W), g v
      = ∑ x : F, ∑ y : F, g (x • (b 0 : V) + y • (b 1 : V)) := by
  rw [Finset.sum_subtype (univ.filter (· ∈ W)) (p := fun v => v ∈ W) (by simp) g]
  rw [← (b.equivFun.toEquiv.symm).sum_comp]
  rw [← (piFinTwoEquiv fun _ => F).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, piFinTwoEquiv]

open Classical in
theorem card_line_vectors (W : Submodule F V) (b : Module.Basis (Fin 2) F W) :
    ((univ.filter fun v : V => v ∈ W).card : ℤ) = (Fintype.card F : ℤ) ^ 2 := by
  have := sum_line_coords W b (fun _ => (1 : ℤ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [this]; ring

open Classical in
/-- The nonzero part of a sum over a subspace. -/
theorem sum_sub_nonzero {R : Type*} [AddCommGroup R] (W : Submodule F V) (g : V → R) :
    ∑ v ∈ univ.filter (fun v : V => v ≠ 0 ∧ v ∈ W), g v
      = ∑ v ∈ univ.filter (fun v : V => v ∈ W), g v - g 0 := by
  have hs : univ.filter (fun v : V => v ∈ W) = insert 0 (univ.filter (fun v : V => v ≠ 0 ∧ v ∈ W)) := by
    ext v; by_cases hv : v = 0 <;> simp [hv, W.zero_mem]
  rw [hs, sum_insert (by simp)]
  abel

open Classical in
/-- A line has `q + 1` points. -/
theorem card_ptsOn_line (W : Submodule F V) (hW : Module.finrank F W = 2) :
    (ptsOn W).card = Fintype.card F + 1 := by
  have b := Module.finBasisOfFinrankEq F W hW
  have h1 := sum_ptsOn (R := ℤ) W (fun _ => (1 : ℤ)) (fun _ _ => rfl)
  rw [sum_sub_nonzero] at h1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [card_line_vectors W b] at h1
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have : ((ptsOn W).card : ℤ) = Fintype.card F + 1 := by
    have h2 : ((Fintype.card F : ℤ) - 1) * ((ptsOn W).card) = ((Fintype.card F : ℤ) - 1) * (Fintype.card F + 1) := by
      rw [← h1]; ring
    exact mul_left_cancel₀ (by linarith) h2
  exact_mod_cast this

/-! ### A quadratic form restricted to a line -/

variable (Φ : QuadraticForm F V)

theorem phi_add (x y : V) : Φ (x + y) = Φ x + Φ y + QuadraticMap.polar Φ x y := by
  simp [QuadraticMap.polar]

theorem phi_comb (e0 e1 : V) (x y : F) :
    Φ (x • e0 + y • e1) = Φ e0 * x ^ 2 + QuadraticMap.polar Φ e0 e1 * x * y + Φ e1 * y ^ 2 := by
  rw [phi_add, QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

theorem phi_unit_smul (a : Fˣ) (v : V) : Φ ((a : F) • v) = (a : F) ^ 2 * Φ v := by
  rw [QuadraticMap.map_smul, smul_eq_mul, sq]

theorem eta_phi_unit_smul (a : Fˣ) (v : V) : η (Φ ((a : F) • v)) = η (Φ v) := by
  rw [phi_unit_smul, eta_sq_mul _ _ a.ne_zero]

open Classical in
/-- The singular points of `Φ` on a subspace. -/
noncomputable def singOn (W : Submodule F V) : Finset (ℙ F V) := (ptsOn W).filter fun P => Φ P.rep = 0

/-- The sum of `η ∘ Φ` over the points of a subspace. -/
noncomputable def etaSum (W : Submodule F V) : ℤ := ∑ P ∈ ptsOn W, η (Φ P.rep)

theorem coords_of_mem (W : Submodule F V) (b : Module.Basis (Fin 2) F W) (v : V) (hv : v ∈ W) :
    ∃ x y : F, v = x • (b 0 : V) + y • (b 1 : V) := by
  refine ⟨b.repr ⟨v, hv⟩ 0, b.repr ⟨v, hv⟩ 1, ?_⟩
  have := b.sum_repr ⟨v, hv⟩
  rw [Fin.sum_univ_two] at this
  have h2 := congrArg Subtype.val this
  simp only [Submodule.coe_add, Submodule.coe_smul] at h2
  exact h2.symm

open Classical in
/-- **Line types** (preliminary (P3)).  If `Φ` does not vanish identically on the line `W`, then
in coordinates `Φ = a x² + b x y + c y²`, the number of singular points is `1 + η (b² - 4ac)`; for
`b² ≠ 4ac` the sum of `η ∘ Φ` over the line is `0`, and for `b² = 4ac` the value of `η ∘ Φ` is the
same at all `q` non-singular points. -/
theorem line_types (hF : ringChar F ≠ 2) (W : Submodule F V) (hW : Module.finrank F W = 2)
    (hns : ∃ v ∈ W, Φ v ≠ 0) :
    ((singOn Φ W).card = 2 ∧ etaSum Φ W = 0) ∨ ((singOn Φ W).card = 0 ∧ etaSum Φ W = 0) ∨
      ((singOn Φ W).card = 1 ∧ ∃ θ : ℤ, (θ = 1 ∨ θ = -1) ∧
        ∀ P ∈ ptsOn W, Φ P.rep ≠ 0 → η (Φ P.rep) = θ) := by
  obtain b := Module.finBasisOfFinrankEq F W hW
  set e0 : V := (b 0 : V)
  set e1 : V := (b 1 : V)
  set a := Φ e0
  set bb := QuadraticMap.polar Φ e0 e1
  set c := Φ e1
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℤ) - 1) ≠ 0 := by linarith
  have hnz : a ≠ 0 ∨ bb ≠ 0 ∨ c ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨ha0, hb0, hc0⟩ := hcon
    obtain ⟨v, hv, hv0⟩ := hns
    obtain ⟨x, y, rfl⟩ := coords_of_mem W b v hv
    apply hv0
    rw [phi_comb]
    have e : Φ e0 * x ^ 2 + QuadraticMap.polar Φ e0 e1 * x * y + Φ e1 * y ^ 2
        = a * x ^ 2 + bb * x * y + c * y ^ 2 := rfl
    rw [e, ha0, hb0, hc0]; ring
  -- the number of singular points
  have hN : ((singOn Φ W).card : ℤ) = 1 + η (bb ^ 2 - 4 * a * c) := by
    have h1 := sum_ptsOn (R := ℤ) W (fun v => if Φ v = 0 then 1 else 0) (by
      intro u v; simp [phi_unit_smul, u.ne_zero])
    rw [sum_sub_nonzero, sum_line_coords W b] at h1
    simp only [map_zero, if_true] at h1
    have h2 : ∑ x : F, ∑ y : F, (if Φ (x • e0 + y • e1) = 0 then (1 : ℤ) else 0)
        = ((univ.filter fun p : F × F => a * p.1 ^ 2 + bb * p.1 * p.2 + c * p.2 ^ 2 = 0).card : ℤ) := by
      rw [Finset.card_filter, ← Fintype.sum_prod_type']
      push_cast
      apply sum_congr rfl; intro p _
      rw [phi_comb]
    rw [h2, card_binary_zeros hF a bb c hnz] at h1
    have h3 : ∑ P ∈ ptsOn W, (if Φ P.rep = 0 then (1 : ℤ) else 0) = (singOn Φ W).card := by
      rw [singOn, ← sum_filter]; simp
    rw [h3] at h1
    have : ((Fintype.card F : ℤ) - 1) * ((singOn Φ W).card) = ((Fintype.card F : ℤ) - 1) * (1 + η (bb ^ 2 - 4 * a * c)) := by
      rw [← h1]; ring
    exact mul_left_cancel₀ hq1 this
  -- the character sum
  have hS : ∀ Δne : bb ^ 2 - 4 * a * c ≠ 0, etaSum Φ W = 0 := by
    intro hΔ
    have h1 := sum_ptsOn (R := ℤ) W (fun v => η (Φ v)) (fun u v => eta_phi_unit_smul Φ u v)
    rw [sum_sub_nonzero, sum_line_coords W b] at h1
    simp only [QuadraticMap.map_zero, quadraticChar_zero, sub_zero] at h1
    simp_rw [phi_comb] at h1
    have h2 : ∑ x : F, ∑ y : F, η (Φ e0 * x ^ 2 + QuadraticMap.polar Φ e0 e1 * x * y + Φ e1 * y ^ 2) = 0 :=
      sum_eta_binary hF a bb c hΔ
    rw [h2] at h1
    have : ((Fintype.card F : ℤ) - 1) * etaSum Φ W = ((Fintype.card F : ℤ) - 1) * 0 := by
      rw [etaSum, ← h1]; ring
    exact mul_left_cancel₀ hq1 this
  by_cases hΔ : bb ^ 2 - 4 * a * c = 0
  · right; right
    refine ⟨by rw [hΔ, quadraticChar_zero] at hN; exact_mod_cast hN, if a ≠ 0 then η a else η c, ?_, ?_⟩
    · by_cases ha : a = 0
      · have hb : bb = 0 := by
          have : bb ^ 2 = 0 := by rw [ha] at hΔ; linear_combination hΔ
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        have hc : c ≠ 0 := by
          rcases hnz with h | h | h
          · exact absurd ha h
          · exact absurd hb h
          · exact h
        simp only [ha, ne_eq, not_true_eq_false, if_false]
        exact quadraticChar_dichotomy hc
      · simp only [ne_eq, ha, not_false_eq_true, if_true]
        exact quadraticChar_dichotomy ha
    · intro P hP hP0
      rw [mem_ptsOn] at hP
      obtain ⟨x, y, hxy⟩ := coords_of_mem W b P.rep hP
      rw [hxy, phi_comb] at hP0 ⊢
      exact eta_binary_tangent hF a bb c hΔ x y (by simpa [a, bb, c, mul_comm, mul_left_comm] using hP0)
        |>.trans (by rfl) |> fun h => by
          have e : Φ e0 * x ^ 2 + QuadraticMap.polar Φ e0 e1 * x * y + Φ e1 * y ^ 2
              = a * x ^ 2 + bb * x * y + c * y ^ 2 := rfl
          rw [e]; exact h
  · rcases quadraticChar_dichotomy hΔ with h | h
    · left; rw [h] at hN; exact ⟨by norm_num at hN; exact_mod_cast hN, hS hΔ⟩
    · right; left; rw [h] at hN
      refine ⟨?_, hS hΔ⟩
      have : ((singOn Φ W).card : ℤ) = 0 := by rw [hN]; ring
      exact_mod_cast this

end BD
