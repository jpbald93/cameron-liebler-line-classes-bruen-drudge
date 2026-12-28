import BD.Residue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The residue `ρ`: all `n_P` are congruent modulo `q + 1` (end of (P2))

Any two points of `PG(3,q)` lie in a common plane (`exists_plane`), so (P2) gives
`n_P ≡ n_{P'} (mod q + 1)` (`residue_congr`); hence `k_P = (n_P - ρ)/(q + 1)` is an integer.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

open Classical

/-- A 2-dimensional subspace of a 4-dimensional space lies in a 3-dimensional one. -/
theorem exists_plane_over (h4 : Module.finrank F V = 4) (W : Submodule F V)
    (hW : Module.finrank F W = 2) : ∃ π : Submodule F V, Module.finrank F π = 3 ∧ W ≤ π := by
  have hne : W ≠ ⊤ := by
    intro h; rw [h, finrank_top, h4] at hW; norm_num at hW
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W := by
    by_contra hcon; push_neg at hcon
    exact hne (eq_top_iff.mpr fun v _ => hcon v)
  have hv0 : v ≠ 0 := by rintro rfl; exact hv W.zero_mem
  refine ⟨W ⊔ F ∙ v, ?_, le_sup_left⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (F ∙ v)
  have hdisj : W ⊓ (F ∙ v) = ⊥ := disjoint_iff.mp ((Submodule.disjoint_span_singleton' hv0).mpr hv)
  rw [hdisj, finrank_bot, finrank_span_singleton hv0, hW] at h
  omega

/-- Any two points lie in a common plane. -/
theorem exists_plane (h4 : Module.finrank F V = 4) (P P' : ℙ F V) :
    ∃ π : Submodule F V, Module.finrank F π = 3 ∧ P ∈ ptsOn π ∧ P' ∈ ptsOn π := by
  by_cases h : P = P'
  · subst h
    obtain ⟨R, hR⟩ : ∃ R : ℙ F V, R ≠ P := by
      have hc := card_ptsOn_sub (⊤ : Submodule F V)
      rw [finrank_top, h4, ptsOn_top', card_univ] at hc
      have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
      have hN : (Fintype.card (ℙ F V) : ℤ) = Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
        have h2 : ((Fintype.card F : ℤ) - 1) * (Fintype.card (ℙ F V))
            = ((Fintype.card F : ℤ) - 1) * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) := by
          rw [hc]; ring
        exact mul_left_cancel₀ (by linarith) h2
      have h1 : 1 < Fintype.card (ℙ F V) := by
        have : (1 : ℤ) < Fintype.card (ℙ F V) := by rw [hN]; nlinarith
        exact_mod_cast this
      exact Fintype.exists_ne_of_one_lt_card h1 P
    obtain ⟨π, hπ, hle⟩ := exists_plane_over h4 (join P R) (join_finrank P R hR.symm)
    refine ⟨π, hπ, ?_, ?_⟩ <;>
    · have := left_mem_join P R
      rw [mem_ptsOn] at this ⊢; exact hle this
  · obtain ⟨π, hπ, hle⟩ := exists_plane_over h4 (join P P') (join_finrank P P' h)
    refine ⟨π, hπ, ?_, ?_⟩
    · have := left_mem_join P P'; rw [mem_ptsOn] at this ⊢; exact hle this
    · have := right_mem_join P P'; rw [mem_ptsOn] at this ⊢; exact hle this

/-- **All `n_P` are congruent modulo `q + 1`** (so `k_P = (n_P - ρ)/(q + 1) ∈ ℤ`, (P2)). -/
theorem residue_congr (h4 : Module.finrank F V = 4) (L : Set (Submodule F V)) (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (P P' : ℙ F V) :
    (((linesThroughIn ⊤ P).filter (· ∈ L)).card : ℤ) ≡ ((linesThroughIn ⊤ P').filter (· ∈ L)).card
      [ZMOD (Fintype.card F + 1)] := by
  obtain ⟨π, hπ, hP, hP'⟩ := exists_plane h4 P P'
  have e1 := penttila h4 L c hc π hπ P hP
  have e2 := penttila h4 L c hc π hπ P' hP'
  have : (((linesThroughIn ⊤ P).filter (· ∈ L)).card : ℚ) - ((linesThroughIn ⊤ P').filter (· ∈ L)).card
      = ((Fintype.card F : ℚ) + 1) * (((linesThroughIn π P).filter (· ∈ L)).card
          - ((linesThroughIn π P').filter (· ∈ L)).card) := by
    linear_combination e1 - e2
  rw [Int.modEq_iff_dvd]
  refine ⟨((linesThroughIn π P').filter (· ∈ L)).card - ((linesThroughIn π P).filter (· ∈ L)).card, ?_⟩
  have hQ : ((((linesThroughIn ⊤ P').filter (· ∈ L)).card : ℤ) - ((linesThroughIn ⊤ P).filter (· ∈ L)).card : ℚ)
      = (((Fintype.card F : ℤ) + 1) * ((((linesThroughIn π P').filter (· ∈ L)).card : ℤ)
          - ((linesThroughIn π P).filter (· ∈ L)).card) : ℤ) := by
    push_cast; linear_combination -this
  exact_mod_cast hQ

end BD
