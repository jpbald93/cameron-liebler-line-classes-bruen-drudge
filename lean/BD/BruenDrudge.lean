import BD.Orthogonal

/-!
# Cameron–Liebler line classes and the Bruen–Drudge construction

* `IsCLClass L` — the characteristic vector of the set of lines `L` lies in the row space of the
  point–line incidence matrix: there is a rational function `c` on points with
  `∑_{P ∈ ℓ} c P = [ℓ ∈ L]` for every line `ℓ` (the definition used in (P1) of the paper).
* `isCLClass_compl` — the complement of a class is a class.
* `bd_isCLClass` — **Bruen–Drudge**: for a quadric `Φ` with no line (an elliptic quadric when
  `dim V = 4`), `q` odd and `ε = ±1`, the set `BD^ε = Sec(Q) ∪ T^ε(Q)` is a Cameron–Liebler line
  class, with the weights `c = ½ 1_Q + ε/(2q) η ∘ Φ` of (P3); `bd_compl_isCLClass` for the
  complements `Ext(Q) ∪ T^{-ε}(Q)`.
* `radon_identity`, `radon_inversion` — preliminary (P4) on `AG(2,q)`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

local notation "η" => quadraticChar F

open Classical in
/-- A **Cameron–Liebler line class**: `χ_L` is in the row space of the point–line incidence matrix
(lines are the 2-dimensional subspaces). -/
def IsCLClass (L : Set (Submodule F V)) : Prop :=
  ∃ c : ℙ F V → ℚ, ∀ W : Submodule F V, Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0

open Classical in
/-- The complement of a Cameron–Liebler line class is one. -/
theorem isCLClass_compl {L : Set (Submodule F V)} (h : IsCLClass L) : IsCLClass Lᶜ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun P => 1 / ((Fintype.card F : ℚ) + 1) - c P, fun W hW => ?_⟩
  rw [sum_sub_distrib, hc W hW, sum_const, card_ptsOn_line W hW, nsmul_eq_mul]
  have : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [mul_one_div_cancel this]
  by_cases hW' : W ∈ L <;> simp [hW']

variable (Φ : QuadraticForm F V)

/-- Secant lines: two points on the quadric. -/
def secants : Set (Submodule F V) := {W | Module.finrank F W = 2 ∧ (singOn Φ W).card = 2}

/-- External lines: no point on the quadric. -/
def externals : Set (Submodule F V) := {W | Module.finrank F W = 2 ∧ (singOn Φ W).card = 0}

/-- Tangent lines whose points off the quadric have `η ∘ Φ = ε`. -/
def tangents (ε : ℤ) : Set (Submodule F V) :=
  {W | Module.finrank F W = 2 ∧ (singOn Φ W).card = 1 ∧
    ∀ P ∈ ptsOn W, Φ P.rep ≠ 0 → η (Φ P.rep) = ε}

/-- The Bruen–Drudge set `BD^ε(Q) = Sec(Q) ∪ T^ε(Q)`. -/
def bdSet (ε : ℤ) : Set (Submodule F V) := secants Φ ∪ tangents Φ ε

/-- The complementary set `Ext(Q) ∪ T^{-ε}(Q)`. -/
def bdComplSet (ε : ℤ) : Set (Submodule F V) := externals Φ ∪ tangents Φ (-ε)

open Classical in
/-- The weights of (P3): `c = ½ 1_Q + ε/(2q) η ∘ Φ`. -/
noncomputable def bdWeight (ε : ℤ) (P : ℙ F V) : ℚ :=
  (if Φ P.rep = 0 then 1 / 2 else 0) + (ε : ℚ) / (2 * Fintype.card F) * (η (Φ P.rep) : ℚ)

open Classical in
theorem bdWeight_lineSum (ε : ℤ) (W : Submodule F V) :
    ∑ P ∈ ptsOn W, bdWeight Φ ε P
      = (singOn Φ W).card / 2 + (ε : ℚ) / (2 * Fintype.card F) * (etaSum Φ W : ℚ) := by
  simp only [bdWeight, sum_add_distrib, ← mul_sum, etaSum]
  push_cast
  congr 1
  rw [← sum_filter, sum_const, singOn, nsmul_eq_mul]; ring

open Classical in
/-- On a tangent line with sign `θ` the character sum is `θ q`. -/
theorem etaSum_tangent (W : Submodule F V) (hW : Module.finrank F W = 2) (θ : ℤ)
    (h1 : (singOn Φ W).card = 1) (hθ : ∀ P ∈ ptsOn W, Φ P.rep ≠ 0 → η (Φ P.rep) = θ) :
    etaSum Φ W = θ * Fintype.card F := by
  have : ∀ P ∈ ptsOn W, η (Φ P.rep) = if Φ P.rep = 0 then 0 else θ := by
    intro P hP
    by_cases h : Φ P.rep = 0
    · simp [h]
    · simp [h, hθ P hP h]
  rw [etaSum, sum_congr rfl this, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hc : ((ptsOn W).filter fun P => ¬ Φ P.rep = 0).card = Fintype.card F := by
    have := filter_card_add_filter_neg_card_eq_card (s := ptsOn W) (fun P => Φ P.rep = 0)
    rw [card_ptsOn_line W hW] at this
    have h1' : ((ptsOn W).filter fun P => Φ P.rep = 0).card = 1 := h1
    omega
  rw [hc]; ring

theorem exists_off_point (W : Submodule F V) (hW : Module.finrank F W = 2)
    (h1 : (singOn Φ W).card = 1) : ∃ P ∈ ptsOn W, Φ P.rep ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have : singOn Φ W = ptsOn W := by
    rw [singOn]; exact filter_true_of_mem hcon
  rw [this, card_ptsOn_line W hW] at h1
  have := Fintype.one_lt_card (α := F); omega

open Classical in
/-- The weights `c = ½ 1_Q + ε/(2q) η ∘ Φ` satisfy the line equations of `Sec(Q) ∪ T^ε(Q)`. -/
theorem bd_isCLClass_weights (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (W : Submodule F V) (hW : Module.finrank F W = 2) :
    ∑ P ∈ ptsOn W, bdWeight Φ ε P = if W ∈ bdSet Φ ε then 1 else 0 := by
  rw [bdWeight_lineSum]
  have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rcases line_types Φ hF W hW (hΦ W hW) with ⟨h2, hS⟩ | ⟨h0, hS⟩ | ⟨h1, θ, hθ, hθP⟩
  · have hmem : W ∈ bdSet Φ ε := Or.inl ⟨hW, h2⟩
    rw [if_pos hmem, h2, hS]; norm_num
  · have hmem : W ∉ bdSet Φ ε := by
      rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> rw [h0] at h <;> norm_num at h
    rw [if_neg hmem, h0, hS]; norm_num
  · rw [h1, etaSum_tangent Φ W hW θ h1 hθP]
    obtain ⟨P0, hP0, hP0'⟩ := exists_off_point Φ W hW h1
    by_cases hθε : θ = ε
    · have hmem : W ∈ bdSet Φ ε := Or.inr ⟨hW, h1, fun P hP hP' => (hθP P hP hP').trans hθε⟩
      rw [if_pos hmem, hθε]
      push_cast
      field_simp
      rcases hε with rfl | rfl <;> norm_num
    · have hmem : W ∉ bdSet Φ ε := by
        rintro (⟨_, h⟩ | ⟨_, _, h⟩)
        · rw [h1] at h; norm_num at h
        · exact hθε ((hθP P0 hP0 hP0').symm.trans (h P0 hP0 hP0'))
      rw [if_neg hmem]
      have : θ = -ε := by
        rcases hθ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp_all
      rw [this]; push_cast
      field_simp
      rcases hε with rfl | rfl <;> norm_num

/-- **Bruen–Drudge.**  For a quadric with no line (an elliptic quadric of `PG(3,q)`), `q` odd and
`ε = ±1`, the set `Sec(Q) ∪ T^ε(Q)` is a Cameron–Liebler line class. -/
theorem bd_isCLClass (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsCLClass (bdSet Φ ε) :=
  ⟨bdWeight Φ ε, bd_isCLClass_weights Φ hF hΦ ε hε⟩

/-- On lines, `Ext(Q) ∪ T^{-ε}(Q)` is the complement of `Sec(Q) ∪ T^ε(Q)`. -/
theorem bd_compl_iff (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (W : Submodule F V) (hW : Module.finrank F W = 2) :
    W ∈ bdComplSet Φ ε ↔ W ∉ bdSet Φ ε := by
  have key : W ∈ (bdSet Φ ε)ᶜ ↔ W ∈ bdComplSet Φ ε := by
    rcases line_types Φ hF W hW (hΦ W hW) with ⟨h2, hS⟩ | ⟨h0, hS⟩ | ⟨h1, θ, hθ, hθP⟩
    · have hA : W ∈ bdSet Φ ε := Or.inl ⟨hW, h2⟩
      have hB : W ∉ bdComplSet Φ ε := by
        rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> rw [h2] at h <;> norm_num at h
      exact ⟨fun h => absurd hA h, fun h => absurd h hB⟩
    · have hA : W ∉ bdSet Φ ε := by
        rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> rw [h0] at h <;> norm_num at h
      have hB : W ∈ bdComplSet Φ ε := Or.inl ⟨hW, h0⟩
      exact ⟨fun _ => hB, fun _ => hA⟩
    · obtain ⟨P0, hP0, hP0'⟩ := exists_off_point Φ W hW h1
      have hA : W ∈ bdSet Φ ε ↔ θ = ε := by
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩)
          · rw [h1] at h; norm_num at h
          · exact (hθP P0 hP0 hP0').symm.trans (h P0 hP0 hP0')
        · intro he; exact Or.inr ⟨hW, h1, fun P hP hP' => (hθP P hP hP').trans he⟩
      have hB : W ∈ bdComplSet Φ ε ↔ θ = -ε := by
        constructor
        · rintro (⟨_, h⟩ | ⟨_, _, h⟩)
          · rw [h1] at h; norm_num at h
          · exact (hθP P0 hP0 hP0').symm.trans (h P0 hP0 hP0')
        · intro he; exact Or.inr ⟨hW, h1, fun P hP hP' => (hθP P hP hP').trans he⟩
      rw [Set.mem_compl_iff, hA, hB]
      rcases hθ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  exact key.symm

open Classical in
/-- The complements `Ext(Q) ∪ T^{-ε}(Q)` of the Bruen–Drudge classes are classes too. -/
theorem bd_compl_isCLClass (hF : ringChar F ≠ 2) (hΦ : NoLine Φ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsCLClass (bdComplSet Φ ε) := by
  obtain ⟨c, hc⟩ := isCLClass_compl (bd_isCLClass Φ hF hΦ ε hε)
  refine ⟨c, fun W hW => ?_⟩
  rw [hc W hW]
  by_cases hm : W ∈ bdComplSet Φ ε
  · rw [if_pos (show W ∈ (bdSet Φ ε)ᶜ from (bd_compl_iff Φ hF hΦ ε hε W hW).mp hm), if_pos hm]
  · rw [if_neg (show W ∉ (bdSet Φ ε)ᶜ from fun h => hm ((bd_compl_iff Φ hF hΦ ε hε W hW).mpr h)),
      if_neg hm]

/-! ### Radon inversion on `AG(2,q)` (preliminary (P4)) -/

/-- `∑_{d} ∑_{t} f (v + t d) = q f v + ∑ f`, the sum over the `q + 1` lines through `v`
(directions `d ∈ ℙ F (F × F)`). -/
theorem radon_identity (f : F × F → ℚ) (v : F × F) :
    ∑ d : ℙ F (F × F), ∑ t : F, f (v + t • d.rep) = Fintype.card F * f v + ∑ w, f w := by
  classical
  have hsplit : ∀ d : ℙ F (F × F), ∑ t : F, f (v + t • d.rep) = f v + ∑ a : Fˣ, f (v + (a : F) • d.rep) := by
    intro d
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
    simp only [zero_smul, add_zero]
    congr 1
    apply Finset.sum_bij (fun t ht => Units.mk0 t (by simpa using ht))
    · intro t _; exact mem_univ _
    · intro t1 h1 t2 h2 h; simpa using congrArg Units.val h
    · intro a _; exact ⟨a, by simp [a.ne_zero], by ext; simp⟩
    · intro t _; rfl
  simp_rw [hsplit, sum_add_distrib]
  rw [← sum_nonzero (F := F) (fun u => f (v + u))]
  have hcard : (Fintype.card (ℙ F (F × F)) : ℚ) = Fintype.card F + 1 := by
    have := Projectivization.card_of_finrank_two F (F × F) (by simp)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have htot : ∑ w : F × F, f w = f v + ∑ u ∈ univ.filter (fun u : F × F => u ≠ 0), f (v + u) := by
    rw [← Fintype.sum_equiv (Equiv.addLeft v) (fun u => f (v + u)) f (fun u => rfl)]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F × F))]
    simp only [add_zero]
    congr 1
    apply sum_congr; ext u; simp
    intro _ _; rfl
  rw [htot, ← add_assoc]
  congr 1
  · ring
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u; simp

/-- **Radon inversion** (P4): a rational function on `AG(2,q)` whose sum over every line vanishes
is zero. -/
theorem radon_inversion (f : F × F → ℚ)
    (hf : ∀ v d : F × F, d ≠ 0 → ∑ t : F, f (v + t • d) = 0) : ∀ v, f v = 0 := by
  intro v
  have htot : ∑ w, f w = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply sum_eq_zero; intro y _
    have := hf (0, y) (1, 0) (by simp)
    rw [← this]
    apply sum_congr rfl; intro x _; simp
  have h := radon_identity f v
  rw [htot, add_zero] at h
  have h0 : ∑ d : ℙ F (F × F), ∑ t : F, f (v + t • d.rep) = 0 :=
    sum_eq_zero fun d _ => hf v d.rep d.rep_nonzero
  rw [h0] at h
  have hq : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left hq

end BD
