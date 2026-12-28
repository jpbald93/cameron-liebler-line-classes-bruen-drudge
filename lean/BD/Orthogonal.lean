import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Projectivization.Independence
import BD.Quadric

/-!
# The orthogonal group of a quadric without lines: reflections, orbits, transitivity

This is the "`O⁻(4,q)` machinery" used in preliminary (P3) of the paper, proved for every quadratic
form `Φ` over a finite field of odd characteristic, in any dimension.  For an elliptic quadric of
`PG(3,q)` (a quadric containing no line) it gives:

* `refl` — the reflection in an anisotropic vector, an isometry (`refl_isometry`);
* `exists_isometry_singular` — two singular vectors with non-zero polar value are exchanged by a
  reflection; `polar_ne_zero_of_noLine` — on a quadric with no line any two distinct singular points
  have non-zero polar value;
* `exists_isometry_of_eq` — the isometry group is transitive on the vectors of each non-zero value
  (the part of Witt's theorem needed here, proved with at most two reflections);
* `isometry_orbits` — **the isometry group has exactly three orbits on the points**: the points of
  the quadric, and the two classes of non-singular points according to `η (Φ P)`;
* `isometry_maps_lines` — isometries permute the lines and preserve their types, so that numbers
  such as "tangent lines of sign `ε` through `P`" are constant on the quadric (`tangentCount_const`).
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
variable (Φ : QuadraticForm F V)

local notation "η" => quadraticChar F

/-- `g` is an isometry of `Φ`. -/
def IsIsometry (g : V ≃ₗ[F] V) : Prop := ∀ v, Φ (g v) = Φ v

theorem isIsometry_refl : IsIsometry Φ (LinearEquiv.refl F V) := fun _ => rfl

theorem IsIsometry.trans {g h : V ≃ₗ[F] V} (hg : IsIsometry Φ g) (hh : IsIsometry Φ h) :
    IsIsometry Φ (g.trans h) := fun v => by simp [hh (g v), hg v]

theorem IsIsometry.symm {g : V ≃ₗ[F] V} (hg : IsIsometry Φ g) : IsIsometry Φ g.symm := fun v => by
  have := hg (g.symm v); simp at this; exact this.symm

theorem polar_self' (v : V) : QuadraticMap.polar Φ v v = 2 * Φ v := by
  rw [QuadraticMap.polar_self, two_smul, two_mul]

theorem phi_sub (x y : V) : Φ (x - y) = Φ x + Φ y - QuadraticMap.polar Φ x y := by
  have h := phi_add Φ (x - y) y
  simp only [sub_add_cancel] at h
  rw [QuadraticMap.polar_sub_left, polar_self'] at h
  linear_combination -h

/-- The reflection in an anisotropic vector `v`. -/
noncomputable def refl (v : V) (hv : Φ v ≠ 0) : V ≃ₗ[F] V :=
  Module.reflection (x := v) (f := (Φ v)⁻¹ • QuadraticMap.polarBilin Φ v) (by
    simp [polar_self', hv]; field_simp)

theorem refl_apply (v : V) (hv : Φ v ≠ 0) (y : V) :
    refl Φ v hv y = y - ((Φ v)⁻¹ * QuadraticMap.polar Φ v y) • v := by
  simp [refl, Module.reflection_apply]

theorem refl_isometry (v : V) (hv : Φ v ≠ 0) : IsIsometry Φ (refl Φ v hv) := by
  intro y
  rw [refl_apply, phi_sub, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm Φ y v]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem refl_self (v : V) (hv : Φ v ≠ 0) : refl Φ v hv v = -v := by
  simp [refl, Module.reflection_apply_self]

/-- Two singular vectors with non-zero polar value are exchanged by the reflection in their
difference. -/
theorem exists_isometry_singular (p r : V) (hp : Φ p = 0) (hr : Φ r = 0)
    (hpr : QuadraticMap.polar Φ p r ≠ 0) : ∃ g : V ≃ₗ[F] V, IsIsometry Φ g ∧ g p = r := by
  have hd : Φ (p - r) ≠ 0 := by rw [phi_sub, hp, hr]; simpa using hpr
  refine ⟨refl Φ (p - r) hd, refl_isometry Φ _ hd, ?_⟩
  rw [refl_apply]
  have h1 : QuadraticMap.polar Φ (p - r) p = - QuadraticMap.polar Φ p r := by
    rw [QuadraticMap.polar_sub_left, polar_self', hp, QuadraticMap.polar_comm Φ r p]; ring
  have h2 : Φ (p - r) = - QuadraticMap.polar Φ p r := by rw [phi_sub, hp, hr]; ring
  rw [h1, h2, inv_mul_cancel₀ (neg_ne_zero.mpr hpr), one_smul]
  abel

/-- **Transitivity on vectors of a given non-zero value** (odd characteristic). -/
theorem exists_isometry_of_eq (hF : ringChar F ≠ 2) (v w : V) (hvw : Φ v = Φ w) (hv : Φ v ≠ 0) :
    ∃ g : V ≃ₗ[F] V, IsIsometry Φ g ∧ g v = w := by
  have hw : Φ w ≠ 0 := hvw ▸ hv
  by_cases hd : Φ (v - w) = 0
  · -- use `v + w`, then the reflection in `w`
    have hs : Φ (v + w) ≠ 0 := by
      have h1 := phi_add Φ v w
      have h2 := phi_sub Φ v w
      have h4 : (4 : F) ≠ 0 := four_ne_zero' hF
      intro h0
      apply hv
      have : (4 : F) * Φ v = 0 := by linear_combination h0 + hd - h1 - h2 + 2 * hvw
      exact (mul_eq_zero.mp this).resolve_left h4
    refine ⟨(refl Φ (v + w) hs).trans (refl Φ w hw),
      (refl_isometry Φ _ hs).trans Φ (refl_isometry Φ _ hw), ?_⟩
    simp only [LinearEquiv.trans_apply]
    have h1 : QuadraticMap.polar Φ (v + w) v = Φ (v + w) := by
      rw [QuadraticMap.polar_add_left, polar_self', phi_add, QuadraticMap.polar_comm Φ w v, hvw]; ring
    have h2 : refl Φ (v + w) hs v = -w := by
      rw [refl_apply, h1, inv_mul_cancel₀ hs, one_smul]; abel
    rw [h2, map_neg, refl_self, neg_neg]
  · refine ⟨refl Φ (v - w) hd, refl_isometry Φ _ hd, ?_⟩
    have h1 : QuadraticMap.polar Φ (v - w) v = Φ (v - w) := by
      rw [QuadraticMap.polar_sub_left, polar_self', phi_sub, QuadraticMap.polar_comm Φ w v, hvw]; ring
    rw [refl_apply, h1, inv_mul_cancel₀ hd, one_smul]
    abel

/-- `Φ` vanishes on no line: every 2-dimensional subspace contains a vector with `Φ v ≠ 0`
(for a quadric of `PG(3,q)` this says that the quadric is elliptic). -/
def NoLine : Prop := ∀ W : Submodule F V, Module.finrank F W = 2 → ∃ v ∈ W, Φ v ≠ 0

/-- On a quadric with no line, distinct singular points are not orthogonal. -/
theorem polar_ne_zero_of_noLine (hΦ : NoLine Φ) (P R : ℙ F V) (hPR : P ≠ R)
    (hP : Φ P.rep = 0) (hR : Φ R.rep = 0) : QuadraticMap.polar Φ P.rep R.rep ≠ 0 := by
  intro h0
  have hind : LinearIndependent F ![P.rep, R.rep] := by
    have := (Projectivization.independent_pair_iff_ne P R).mpr hPR
    rw [Projectivization.independent_iff] at this
    convert this using 1
    ext i; fin_cases i <;> rfl
  set W := Submodule.span F (Set.range ![P.rep, R.rep])
  have hW : Module.finrank F W = 2 := by
    rw [finrank_span_eq_card hind]; simp
  obtain ⟨v, hv, hv0⟩ := hΦ W hW
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  apply hv0
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [phi_comb, hP, hR, h0]; ring

/-- The induced action of a linear automorphism on points. -/
noncomputable def pmap (g : V ≃ₗ[F] V) : ℙ F V → ℙ F V :=
  Projectivization.map (g : V →ₗ[F] V) g.injective

theorem pmap_eq_iff (g : V ≃ₗ[F] V) (P R : ℙ F V) :
    pmap g P = R ↔ ∃ μ : F, μ ≠ 0 ∧ g P.rep = μ • R.rep := by
  conv_lhs => rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep R]
  rw [pmap, Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, a.ne_zero, by simpa [Units.smul_def] using ha.symm⟩
  · rintro ⟨μ, hμ, h⟩; exact ⟨Units.mk0 μ hμ, by simp [Units.smul_def, h]⟩

/-- **Orbits of the isometry group on points.**  For a quadric with no line (e.g. an elliptic
quadric of `PG(3,q)`, `q` odd) two points are in the same orbit of the isometry group exactly when
both lie on the quadric, or both lie off it with the same value of `η ∘ Φ`. -/
theorem isometry_orbits (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (P R : ℙ F V) :
    (∃ g : V ≃ₗ[F] V, IsIsometry Φ g ∧ pmap g P = R) ↔
      ((Φ P.rep = 0 ∧ Φ R.rep = 0) ∨
        (Φ P.rep ≠ 0 ∧ Φ R.rep ≠ 0 ∧ η (Φ P.rep) = η (Φ R.rep))) := by
  constructor
  · rintro ⟨g, hg, hPR⟩
    obtain ⟨μ, hμ, h⟩ := (pmap_eq_iff g P R).mp hPR
    have hval : Φ P.rep = μ ^ 2 * Φ R.rep := by
      rw [← hg P.rep, h, QuadraticMap.map_smul, smul_eq_mul, sq]
    by_cases hR : Φ R.rep = 0
    · left; exact ⟨by rw [hval, hR, mul_zero], hR⟩
    · right
      refine ⟨by rw [hval]; exact mul_ne_zero (pow_ne_zero 2 hμ) hR, hR, ?_⟩
      rw [hval, eta_sq_mul _ _ hμ]
  · rintro (⟨hP, hR⟩ | ⟨hP, hR, hη⟩)
    · by_cases hPR : P = R
      · exact ⟨LinearEquiv.refl F V, isIsometry_refl Φ, by
          rw [pmap_eq_iff]; exact ⟨1, one_ne_zero, by simp [hPR]⟩⟩
      · obtain ⟨g, hg, hgp⟩ := exists_isometry_singular Φ P.rep R.rep hP hR
          (polar_ne_zero_of_noLine Φ hΦ P R hPR hP hR)
        exact ⟨g, hg, by rw [pmap_eq_iff]; exact ⟨1, one_ne_zero, by simp [hgp]⟩⟩
    · -- `Φ P / Φ R` is a non-zero square
      have hq : η (Φ P.rep / Φ R.rep) = 1 := by
        rw [div_eq_mul_inv, map_mul, eta_inv, hη]
        rcases quadraticChar_dichotomy hR with h | h <;> rw [h] <;> norm_num
      obtain ⟨μ, hμ⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero hP hR)).mp hq
      have hμ0 : μ ≠ 0 := by rintro rfl; rw [mul_zero] at hμ; exact div_ne_zero hP hR hμ
      have hval : Φ P.rep = Φ (μ • R.rep) := by
        rw [QuadraticMap.map_smul, smul_eq_mul, ← hμ]; field_simp
      obtain ⟨g, hg, hgv⟩ := exists_isometry_of_eq Φ hF P.rep (μ • R.rep) hval hP
      exact ⟨g, hg, by rw [pmap_eq_iff]; exact ⟨μ, hμ0, hgv⟩⟩

/-! ### Isometries permute lines and preserve their types -/

/-- Lines through `P`. -/
def IsLineThrough (P : ℙ F V) (W : Submodule F V) : Prop :=
  Module.finrank F W = 2 ∧ P.rep ∈ W

theorem mem_map_iff (g : V ≃ₗ[F] V) (W : Submodule F V) (v : V) :
    g v ∈ W.map (g : V →ₗ[F] V) ↔ v ∈ W := by
  constructor
  · rintro ⟨u, hu, huv⟩
    have : u = v := g.injective huv
    rwa [← this]
  · intro hv; exact ⟨v, hv, rfl⟩

theorem finrank_map_equiv (g : V ≃ₗ[F] V) (W : Submodule F V) :
    Module.finrank F (W.map (g : V →ₗ[F] V)) = Module.finrank F W :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ g.injective W)).symm

theorem map_symm_map (g : V ≃ₗ[F] V) (W : Submodule F V) :
    (W.map (g.symm : V →ₗ[F] V)).map (g : V →ₗ[F] V) = W := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
  · intro hv; exact ⟨g.symm v, ⟨v, hv, rfl⟩, by simp⟩

theorem map_map_symm' (g : V ≃ₗ[F] V) (W : Submodule F V) :
    (W.map (g : V →ₗ[F] V)).map (g.symm : V →ₗ[F] V) = W := by
  have := map_symm_map g.symm W
  simpa using this

/-- A tangent line of sign `ε` at the singular point `P`: a line through `P` meeting the
quadric only in `P`, on which `η ∘ Φ = ε` at every other point. -/
def IsTangentOfSign (ε : ℤ) (P : ℙ F V) (W : Submodule F V) : Prop :=
  IsLineThrough P W ∧ (∀ v ∈ W, Φ v = 0 → ∃ μ : F, v = μ • P.rep) ∧
    ∀ v ∈ W, Φ v ≠ 0 → η (Φ v) = ε

theorem isTangentOfSign_map (ε : ℤ) (g : V ≃ₗ[F] V) (hg : IsIsometry Φ g) (P : ℙ F V)
    (W : Submodule F V) (h : IsTangentOfSign Φ ε P W) :
    IsTangentOfSign Φ ε (pmap g P) (W.map (g : V →ₗ[F] V)) := by
  obtain ⟨⟨hW, hP⟩, hsing, hsign⟩ := h
  obtain ⟨μ, hμ, hgP⟩ := (pmap_eq_iff g P (pmap g P)).mp rfl
  refine ⟨⟨by rw [finrank_map_equiv]; exact hW, ?_⟩, ?_, ?_⟩
  · have : g P.rep ∈ W.map (g : V →ₗ[F] V) := (mem_map_iff g W _).mpr hP
    rw [hgP] at this
    exact (Submodule.smul_mem_iff _ hμ).mp this
  · rintro v ⟨u, hu, rfl⟩ hv0
    have : Φ u = 0 := by rw [← hg u]; exact hv0
    obtain ⟨ν, rfl⟩ := hsing u hu this
    refine ⟨ν * μ, ?_⟩
    simp only [LinearEquiv.coe_coe, map_smul, hgP, smul_smul]
  · rintro v ⟨u, hu, rfl⟩ hv0
    simp only [LinearEquiv.coe_coe, hg u] at hv0 ⊢
    exact hsign u hu hv0

/-- The number of tangent lines of sign `ε` through `P`. -/
noncomputable def tangentCount (ε : ℤ) (P : ℙ F V) : ℕ :=
  Set.ncard {W : Submodule F V | IsTangentOfSign Φ ε P W}

/-- Isometries preserve the number of tangent lines of each sign through a point. -/
theorem tangentCount_pmap (ε : ℤ) (g : V ≃ₗ[F] V) (hg : IsIsometry Φ g) (P : ℙ F V) :
    tangentCount Φ ε (pmap g P) = tangentCount Φ ε P := by
  have himg : {W : Submodule F V | IsTangentOfSign Φ ε (pmap g P) W}
      = (fun W => W.map (g : V →ₗ[F] V)) '' {W | IsTangentOfSign Φ ε P W} := by
    ext W
    constructor
    · intro hW
      refine ⟨W.map (g.symm : V →ₗ[F] V), ?_, ?_⟩
      · have h1 := isTangentOfSign_map Φ ε g.symm (hg.symm Φ) (pmap g P) W hW
        have h2 : pmap g.symm (pmap g P) = P := by
          rw [pmap_eq_iff]
          obtain ⟨μ, hμ, hgP⟩ := (pmap_eq_iff g P (pmap g P)).mp rfl
          refine ⟨μ⁻¹, inv_ne_zero hμ, ?_⟩
          have : g.symm (pmap g P).rep = μ⁻¹ • P.rep := by
            apply g.injective
            rw [LinearEquiv.apply_symm_apply, map_smul, hgP, smul_smul, inv_mul_cancel₀ hμ, one_smul]
          exact this
        rw [h2] at h1; exact h1
      · exact map_symm_map g W
    · rintro ⟨U, hU, rfl⟩
      exact isTangentOfSign_map Φ ε g hg P U hU
  rw [tangentCount, tangentCount, himg]
  apply Set.ncard_image_of_injective
  intro U1 U2 h
  have := congrArg (fun W => W.map (g.symm : V →ₗ[F] V)) h
  simp only at this
  rwa [map_map_symm', map_map_symm'] at this

/-- **The number of tangents of sign `ε` is the same at all points of a quadric with no line**
(this is how the transitivity of `O⁻(4,q)` on the quadric is used in (P3)). -/
theorem tangentCount_const (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (ε : ℤ) (P R : ℙ F V)
    (hP : Φ P.rep = 0) (hR : Φ R.rep = 0) : tangentCount Φ ε P = tangentCount Φ ε R := by
  obtain ⟨g, hg, hgPR⟩ := (isometry_orbits Φ hF hΦ P R).mpr (Or.inl ⟨hP, hR⟩)
  rw [← hgPR, tangentCount_pmap Φ ε g hg]

end BD
