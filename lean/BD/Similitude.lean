import BD.BruenDrudge

/-!
# Similitudes with a square multiplier preserve the Bruen–Drudge sets

If `g` is a linear automorphism with `Φ (g v) = μ² Φ v` (`μ ≠ 0`), then `g` permutes the points of
every line (`ptsOn_map`), the singular points (`singOn_map`) and the values of `η ∘ Φ`
(`eta_pmap`), so it maps `Sec(Q)`, `Ext(Q)`, `T^ε(Q)`, `BD^ε(Q)` and `Ext(Q) ∪ T^{-ε}(Q)` onto
themselves (`bdSet_map_iff`, `bdComplSet_map_iff`).  In the field model this is the stabiliser
statement for the group `C₀` (multiplication by elements whose norm is a non-zero square of `F`).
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

theorem pmap_injective (g : V ≃ₗ[F] V) : Function.Injective (pmap g) :=
  Projectivization.map_injective _ g.injective

theorem pmap_mk (g : V ≃ₗ[F] V) (v : V) (hv : v ≠ 0) :
    pmap g (Projectivization.mk F v hv) = Projectivization.mk F (g v) (by simpa using hv) := rfl

theorem rep_mem_iff_of_mk {W : Submodule F V} (v : V) (hv : v ≠ 0) :
    (Projectivization.mk F v hv).rep ∈ W ↔ v ∈ W := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← ha, Units.smul_def, unit_smul_mem_iff]

open Classical in
theorem ptsOn_map (g : V ≃ₗ[F] V) (W : Submodule F V) :
    ptsOn (W.map (g : V →ₗ[F] V)) = (ptsOn W).image (pmap g) := by
  ext P
  simp only [mem_image, mem_ptsOn]
  constructor
  · intro hP
    obtain ⟨u, hu, hgu⟩ := hP
    have hu0 : u ≠ 0 := by
      intro h; apply P.rep_nonzero; rw [← hgu, h, map_zero]
    refine ⟨Projectivization.mk F u hu0, (rep_mem_iff_of_mk u hu0).mpr hu, ?_⟩
    rw [pmap_mk]
    conv_rhs => rw [← Projectivization.mk_rep P]
    congr 1
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨μ, hμ, h⟩ := (pmap_eq_iff g R (pmap g R)).mp rfl
    have : g R.rep ∈ W.map (g : V →ₗ[F] V) := (mem_map_iff g W _).mpr hR
    rw [h] at this
    exact (Submodule.smul_mem_iff _ hμ).mp this

variable {Φ}

/-- `g` is a similitude of `Φ` with a non-zero square multiplier. -/
def IsSqSimilitude (g : V ≃ₗ[F] V) : Prop := ∃ μ : F, μ ≠ 0 ∧ ∀ v, Φ (g v) = μ ^ 2 * Φ v

theorem phi_pmap {g : V ≃ₗ[F] V} (hg : IsSqSimilitude (Φ := Φ) g) (R : ℙ F V) :
    (Φ (pmap g R).rep = 0 ↔ Φ R.rep = 0) ∧ η (Φ (pmap g R).rep) = η (Φ R.rep) := by
  obtain ⟨μ, hμ, hgΦ⟩ := hg
  obtain ⟨ν, hν, h⟩ := (pmap_eq_iff g R (pmap g R)).mp rfl
  have hval : ν ^ 2 * Φ (pmap g R).rep = μ ^ 2 * Φ R.rep := by
    rw [← hgΦ, h, QuadraticMap.map_smul, smul_eq_mul, sq]
  constructor
  · constructor
    · intro h0; rw [h0, mul_zero] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero 2 hμ)
    · intro h0; rw [h0, mul_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero 2 hν)
  · have := congrArg η hval
    rwa [eta_sq_mul _ _ hν, eta_sq_mul _ _ hμ] at this

open Classical in
theorem singOn_card_map {g : V ≃ₗ[F] V} (hg : IsSqSimilitude (Φ := Φ) g) (W : Submodule F V) :
    (singOn Φ (W.map (g : V →ₗ[F] V))).card = (singOn Φ W).card := by
  rw [singOn, singOn, ptsOn_map, filter_image, card_image_of_injective _ (pmap_injective g)]
  congr 1
  apply filter_congr
  intro R _
  exact (phi_pmap hg R).1

theorem finrank_map_eq (g : V ≃ₗ[F] V) (W : Submodule F V) :
    Module.finrank F (W.map (g : V →ₗ[F] V)) = Module.finrank F W := finrank_map_equiv g W

theorem tangent_cond_map {g : V ≃ₗ[F] V} (hg : IsSqSimilitude (Φ := Φ) g) (W : Submodule F V)
    (ε : ℤ) :
    (∀ P ∈ ptsOn (W.map (g : V →ₗ[F] V)), Φ P.rep ≠ 0 → η (Φ P.rep) = ε) ↔
      (∀ P ∈ ptsOn W, Φ P.rep ≠ 0 → η (Φ P.rep) = ε) := by
  classical
  rw [ptsOn_map]
  constructor
  · intro h R hR hR0
    have := h (pmap g R) (mem_image_of_mem _ hR) (fun h0 => hR0 ((phi_pmap hg R).1.mp h0))
    rwa [(phi_pmap hg R).2] at this
  · intro h P hP hP0
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hP
    rw [(phi_pmap hg R).2]
    exact h R hR (fun h0 => hP0 ((phi_pmap hg R).1.mpr h0))

/-- Similitudes with square multiplier preserve the Bruen–Drudge sets. -/
theorem bdSet_map_iff {g : V ≃ₗ[F] V} (hg : IsSqSimilitude (Φ := Φ) g) (ε : ℤ)
    (W : Submodule F V) : W.map (g : V →ₗ[F] V) ∈ bdSet Φ ε ↔ W ∈ bdSet Φ ε := by
  simp only [bdSet, secants, tangents, Set.mem_union, Set.mem_setOf_eq, finrank_map_eq,
    singOn_card_map hg, tangent_cond_map hg]

theorem bdComplSet_map_iff {g : V ≃ₗ[F] V} (hg : IsSqSimilitude (Φ := Φ) g) (ε : ℤ)
    (W : Submodule F V) : W.map (g : V →ₗ[F] V) ∈ bdComplSet Φ ε ↔ W ∈ bdComplSet Φ ε := by
  simp only [bdComplSet, externals, tangents, Set.mem_union, Set.mem_setOf_eq, finrank_map_eq,
    singOn_card_map hg, tangent_cond_map hg]

end BD
