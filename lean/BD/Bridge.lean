import BD.CharSums
import BD.Quadric
import BD.Orthogonal
import BD.BruenDrudge
import BD.Similitude
import BD.Weights
import BD.Residue
import BD.ResidueInt
import BD.FieldModel
import BD.C0
import BD.Count
import BD.Orbits
import BD.Theorem11
import BD.Equation4
import BD.Parity
import BD.Rays
import BD.NonVacuity
import BD.FourLines
import BD.Lemma52
import BD.Lemma54
import BD.Theorem14
import BD.Lines
import BD.Lemma61
import BD.Lemma62
import BD.Lemma63
import BD.Weil
import BD.Theorem11Proof

/-!
# Layer-10 definition bridges (PaperBruenDrudge)

Restatements of the local definitions under the prose names of the paper, aliases of the main
declarations, and bridges to the Mathlib notions they are meant to be: `IsCLClass` is the
row-space condition (P1) on the 2-dimensional subspaces, `IsIsometry` is a Mathlib linear
isometry preserving the `QuadraticForm` `Φ`, `phiA` is the `QuadraticForm` `a ∘ ν` of §4.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

section Bridges

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

open Classical in
/-- (P1): the defining property of a Cameron–Liebler class, unfolded. -/
lemma bridge_isCLClass_iff (L : Set (Submodule F V)) :
    IsCLClass L ↔ ∃ c : ℙ F V → ℚ, ∀ W : Submodule F V, Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0 := Iff.rfl

/-- A line is a 2-dimensional subspace. -/
lemma bridge_line_iff (W : Submodule F V) : Module.finrank F W = 2 ↔ Module.finrank F W = 2 := Iff.rfl

/-- `IsIsometry Φ g`: a linear equivalence preserving the quadratic form `Φ`. -/
lemma bridge_isIsometry_iff (Φ : QuadraticForm F V) (g : V ≃ₗ[F] V) :
    IsIsometry Φ g ↔ ∀ v, Φ (g v) = Φ v := Iff.rfl

/-- `IsSqSimilitude Φ g`: a similitude with square multiplier. -/
lemma bridge_isSqSimilitude_iff (Φ : QuadraticForm F V) (g : V ≃ₗ[F] V) :
    IsSqSimilitude (Φ := Φ) g ↔ ∃ μ : F, μ ≠ 0 ∧ ∀ v, Φ (g v) = μ ^ 2 * Φ v := Iff.rfl

/-- `ptsOn W` is the set of points represented in `W` (Mathlib's `Projectivization.mk`). -/
lemma bridge_mem_ptsOn_iff (W : Submodule F V) (P : ℙ F V) :
    P ∈ ptsOn W ↔ P.rep ∈ W := by simp [ptsOn]

/-- `singOn Φ W`: the points of `W` on the quadric `Φ = 0`. -/
lemma bridge_mem_singOn_iff (Φ : QuadraticForm F V) (W : Submodule F V) (P : ℙ F V) :
    P ∈ singOn Φ W ↔ P ∈ ptsOn W ∧ Φ P.rep = 0 := by simp [singOn]

/-- `bdSet Φ ε = Sec(Q) ∪ T^ε(Q)` (Section 1, (P3)). -/
lemma bridge_bdSet_eq (Φ : QuadraticForm F V) (ε : ℤ) :
    bdSet Φ ε = secants Φ ∪ tangents Φ ε := rfl

/-- `bdComplSet Φ ε = Ext(Q) ∪ T^{-ε}(Q)`. -/
lemma bridge_bdComplSet_eq (Φ : QuadraticForm F V) (ε : ℤ) :
    bdComplSet Φ ε = externals Φ ∪ tangents Φ (-ε) := rfl

/-- The Bruen–Drudge weights `c = ½·1_Q + ε/(2q)·η∘Φ`. -/
lemma bridge_bdWeight_eq (Φ : QuadraticForm F V) (ε : ℤ) (P : ℙ F V) :
    bdWeight Φ ε P = (if Φ P.rep = 0 then 1 / 2 else 0)
      + (ε : ℚ) / (2 * Fintype.card F) * (quadraticChar F (Φ P.rep) : ℚ) := rfl

end Bridges

end BD

namespace BD.FieldModel

open BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- §4: `nu e x = x₁² − e x₂²` is the norm `ν` of the field model `K = L(ω)`, `ω² = e`. -/
lemma bridge_nu_eq (e : L) (x : L × L) : nu e x = x.1 ^ 2 - e * x.2 ^ 2 := rfl

/-- §4: `phiA e a` is the quadratic form `Φ_a = a ∘ ν` on `K`. -/
lemma bridge_phiA_eq (e : L) (a : L →ₗ[F] F) (x : L × L) : phiA e a x = a (nu e x) :=
  phiA_apply e a x

/-- §4: `mulK e` is multiplication in `K = L × L` (with `ω² = e`). -/
lemma bridge_mulK_eq (e : L) (b x : L × L) :
    mulK e b x = (b.1 * x.1 + e * (b.2 * x.2), b.1 * x.2 + b.2 * x.1) := rfl

/-- `C0Invariant e Lset`: invariance of the line set under multiplication by `b` with
`ν(b) ∈ (F*)²` (the definition of §4). -/
lemma bridge_C0Invariant_iff (e : L) (Lset : Set (Submodule F (L × L))) :
    C0Invariant e Lset ↔ ∀ (b : L × L) (μ : F) (hμ : μ ≠ 0)
      (hb : nu e b = algebraMap F L (μ ^ 2)) (W : Submodule F (L × L)),
      W.map ((mulKEquiv e b (by rw [hb]; simpa using hμ) : (L × L) ≃ₗ[F] (L × L)) :
        (L × L) →ₗ[F] (L × L)) ∈ Lset ↔ W ∈ Lset := Iff.rfl

alias bridge_theorem11C0_of_weil := theorem11C0_of_weil
alias bridge_theorem11_only_if := theorem11_only_if
alias bridge_theorem12_C0 := theorem12_C0
alias bridge_theorem12_C0_half := theorem12_C0_half
alias bridge_theorem14 := theorem14
alias bridge_theorem14a := theorem14a
alias bridge_theorem14a_unique := theorem14a_unique
alias bridge_theorem14a_points := theorem14a_points
alias bridge_lemma51_i := lemma51_i
alias bridge_lemma51_ii := lemma51_ii
alias bridge_lemma51_iii := lemma51_iii
alias bridge_lemma52 := lemma52
alias bridge_lemma52_second := lemma52_second
alias bridge_lemma53 := lemma53
alias bridge_lemma53_P1 := lemma53_P1
alias bridge_O_nonempty := O_nonempty
alias bridge_O_P0_le_one := O_P0_le_one
alias bridge_O_P1_le_one := O_P1_le_one
alias bridge_lemma61 := lemma61
alias bridge_lemma62 := lemma62
alias bridge_lemma63 := lemma63
alias bridge_equation4 := equation4
alias bridge_equation4_symm := equation4_symm
alias bridge_equation5 := equation5
alias bridge_equation5_P1 := equation5_P1
alias bridge_bd_satisfies_theorem11 := bd_satisfies_theorem11
alias bridge_bd_classes_C0 := bd_classes_C0
alias bridge_phiA_noLine := phiA_noLine
alias bridge_card_quadric := card_quadric

end BD.FieldModel

namespace BD

alias bridge_bd_isCLClass := bd_isCLClass
alias bridge_bd_compl_isCLClass := bd_compl_isCLClass
alias bridge_radon_inversion := radon_inversion
alias bridge_isometry_orbits := isometry_orbits
alias bridge_weights_unique := weights_unique
alias bridge_weight_formula := weight_formula
alias bridge_penttila := penttila

end BD
