import BD.BruenDrudge

/-!
# Uniqueness of the weights of a Cameron–Liebler class (preliminary (P1))

In a projective space `ℙ F V` with more than `q + 1` points (dimension at least 2), a rational
function on points whose sum over every line vanishes is zero (`weights_unique`).  Hence the
weight function `c` with `M^T c = χ_L` of a Cameron–Liebler line class is unique
(`clWeight_unique`), and it is constant on the point orbits of every linear automorphism that
stabilises the class (`clWeight_invariant`): the first step of the proof of Theorem 1.1.

The proof avoids enumerating the lines through a point: for fixed `Q` one sums the line sums of
the lines `QR` over all points `R ≠ Q`, using that `P ∈ QR ↔ R ∈ QP` for `P, R ≠ Q`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

/-- The line joining two points. -/
def join (Q R : ℙ F V) : Submodule F V := Submodule.span F {Q.rep, R.rep}

theorem join_finrank (Q R : ℙ F V) (h : Q ≠ R) : Module.finrank F (join Q R) = 2 := by
  have hind : LinearIndependent F ![Q.rep, R.rep] := by
    have := (Projectivization.independent_pair_iff_ne Q R).mpr h
    rw [Projectivization.independent_iff] at this
    convert this using 1
    funext i; fin_cases i <;> rfl
  have := finrank_span_eq_card hind
  rw [join, show ({Q.rep, R.rep} : Set V) = Set.range ![Q.rep, R.rep] by
    ext v; simp [Fin.exists_fin_two, eq_comm, or_comm]]
  simpa using this

theorem left_mem_join (Q R : ℙ F V) : Q ∈ ptsOn (join Q R) := by
  rw [mem_ptsOn]; exact Submodule.subset_span (by simp)

theorem eq_of_rep_eq_smul {P Q : ℙ F V} (α : F) (h : P.rep = α • Q.rep) : P = Q := by
  have hα : α ≠ 0 := by rintro rfl; simp at h; exact P.rep_nonzero h
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 α hα, by simp [h]⟩

/-- Exchange: for `P ≠ Q`, `P ∈ QR → R ∈ QP`. -/
theorem mem_join_swap {P Q R : ℙ F V} (hPQ : P ≠ Q) (h : P ∈ ptsOn (join Q R)) :
    R ∈ ptsOn (join Q P) := by
  rw [mem_ptsOn, join, Submodule.mem_span_pair] at h ⊢
  obtain ⟨α, β, hab⟩ := h
  have hβ : β ≠ 0 := by
    rintro rfl
    apply hPQ
    exact eq_of_rep_eq_smul α (by rw [← hab]; simp)
  refine ⟨-(β⁻¹ * α), β⁻¹, ?_⟩
  rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul, neg_smul]
  abel

open Classical in
/-- For `P ≠ Q`, exactly `q` points `R ≠ Q` have `P ∈ QR`. -/
theorem card_R (Q P : ℙ F V) (hPQ : P ≠ Q) :
    (univ.filter fun R : ℙ F V => R ≠ Q ∧ P ∈ ptsOn (join Q R)).card = Fintype.card F := by
  have : (univ.filter fun R : ℙ F V => R ≠ Q ∧ P ∈ ptsOn (join Q R)) = (ptsOn (join Q P)).erase Q := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hRQ, hP⟩; exact ⟨hRQ, mem_join_swap hPQ hP⟩
    · rintro ⟨hRQ, hR⟩; exact ⟨hRQ, mem_join_swap hRQ hR⟩
  rw [this, card_erase_of_mem (left_mem_join Q P), card_ptsOn_line _ (join_finrank Q P hPQ.symm)]
  simp

open Classical in
/-- **(P1), uniqueness.** In a projective space with more than `q + 1` points, a rational
function on points whose sum over every line is `0` vanishes. -/
theorem weights_unique (hN : Fintype.card F + 1 < Fintype.card (ℙ F V)) (d : ℙ F V → ℚ)
    (hd : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, d P = 0) : d = 0 := by
  have hN1 : 1 ≤ Fintype.card (ℙ F V) := by omega
  -- the key identity at a point `Q`
  have key : ∀ Q : ℙ F V, ((Fintype.card (ℙ F V) : ℚ) - 1 - Fintype.card F) * d Q
      + Fintype.card F * ∑ P : ℙ F V, d P = 0 := by
    intro Q
    have h0 : ∑ R ∈ univ.erase Q, ∑ P ∈ ptsOn (join Q R), d P = 0 :=
      sum_eq_zero fun R hR => hd _ (join_finrank Q R (ne_of_mem_erase hR).symm)
    have h1 : ∀ R ∈ univ.erase Q, ∑ P ∈ ptsOn (join Q R), d P
        = d Q + ∑ P ∈ univ.erase Q, (if P ∈ ptsOn (join Q R) then d P else 0) := by
      intro R _
      rw [← add_sum_erase _ _ (left_mem_join Q R), sum_ite, sum_const_zero, add_zero]
      congr 1
      apply sum_congr _ (fun _ _ => rfl)
      ext P; simp [and_comm]
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      sum_comm] at h0
    have h2 : ∀ P ∈ univ.erase Q, ∑ R ∈ univ.erase Q, (if P ∈ ptsOn (join Q R) then d P else 0)
        = Fintype.card F * d P := by
      intro P hP
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : ((univ.erase Q).filter fun R => P ∈ ptsOn (join Q R))
          = univ.filter fun R : ℙ F V => R ≠ Q ∧ P ∈ ptsOn (join Q R) := by
        ext R; simp [mem_erase]
      rw [this, card_R Q P (ne_of_mem_erase hP)]
    rw [sum_congr rfl h2, ← mul_sum] at h0
    have h3 : ∑ P : ℙ F V, d P = d Q + ∑ P ∈ univ.erase Q, d P :=
      (add_sum_erase _ _ (mem_univ Q)).symm
    rw [nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one] at h0
    linear_combination h0 + (Fintype.card F : ℚ) * h3
  -- summing over `Q` gives `∑ d = 0`
  have hD : ∑ P : ℙ F V, d P = 0 := by
    have := sum_eq_zero (s := univ) (fun Q _ => key Q)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
    have hpos : ((Fintype.card (ℙ F V) : ℚ) - 1) * (Fintype.card F + 1) ≠ 0 := by
      have h1 : (1 : ℚ) < Fintype.card (ℙ F V) := by exact_mod_cast (show 1 < Fintype.card (ℙ F V) by omega)
      have h2 : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
      exact mul_ne_zero (by linarith) (by linarith)
    have : (((Fintype.card (ℙ F V) : ℚ) - 1) * (Fintype.card F + 1)) * ∑ P : ℙ F V, d P = 0 := by
      linear_combination this
    exact (mul_eq_zero.mp this).resolve_left hpos
  funext Q
  have h := key Q
  rw [hD, mul_zero, add_zero] at h
  have hne : ((Fintype.card (ℙ F V) : ℚ) - 1 - Fintype.card F) ≠ 0 := by
    have : ((Fintype.card F : ℚ) + 1) < Fintype.card (ℙ F V) := by exact_mod_cast hN
    linarith
  exact (mul_eq_zero.mp h).resolve_left hne

open Classical in
/-- The weights of a Cameron–Liebler class are unique. -/
theorem clWeight_unique (hN : Fintype.card F + 1 < Fintype.card (ℙ F V)) (L : Set (Submodule F V))
    (c c' : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (hc' : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c' P = if W ∈ L then 1 else 0) :
    c = c' := by
  have := weights_unique hN (fun P => c P - c' P) (fun W hW => by
    rw [sum_sub_distrib, hc W hW, hc' W hW, sub_self])
  funext P
  have := congrFun this P
  simpa [sub_eq_zero] using this

open Classical in
/-- **The weights are constant on orbits of the stabiliser** ((P1)): if the linear automorphism
`g` maps the set of lines `L` onto itself, then `c ∘ g = c`. -/
theorem clWeight_invariant (hN : Fintype.card F + 1 < Fintype.card (ℙ F V)) (L : Set (Submodule F V))
    (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (g : V ≃ₗ[F] V) (hg : ∀ W : Submodule F V, W.map (g : V →ₗ[F] V) ∈ L ↔ W ∈ L) :
    ∀ P, c (pmap g P) = c P := by
  have h := clWeight_unique hN L (fun P => c (pmap g P)) c ?_ hc
  · exact fun P => congrFun h P
  · intro W hW
    rw [← hg W, ← hc _ (by rw [finrank_map_equiv]; exact hW)]
    rw [ptsOn_map' g W, sum_image (fun _ _ _ _ h => pmap_injective' g h)]
where
  ptsOn_map' (g : V ≃ₗ[F] V) (W : Submodule F V) :
      ptsOn (W.map (g : V →ₗ[F] V)) = (ptsOn W).image (pmap g) := by
    ext P
    simp only [mem_image, mem_ptsOn]
    constructor
    · intro hP
      obtain ⟨u, hu, hgu⟩ := hP
      have hu0 : u ≠ 0 := by
        intro h; apply P.rep_nonzero; rw [← hgu, h, map_zero]
      refine ⟨Projectivization.mk F u hu0, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F u hu0
        rw [← ha, Units.smul_def, unit_smul_mem_iff]; exact hu
      · rw [pmap, Projectivization.map_mk]
        conv_rhs => rw [← Projectivization.mk_rep P]
        congr 1
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨μ, hμ, h⟩ := (pmap_eq_iff g R (pmap g R)).mp rfl
      have : g R.rep ∈ W.map (g : V →ₗ[F] V) := (mem_map_iff g W _).mpr hR
      rw [h] at this
      exact (Submodule.smul_mem_iff _ hμ).mp this
  pmap_injective' (g : V ≃ₗ[F] V) : Function.Injective (pmap g) :=
    Projectivization.map_injective _ g.injective

end BD
