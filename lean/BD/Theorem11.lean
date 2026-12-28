import BD.Count
import BD.Orbits
import BD.Weights
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Theorem 1.1: the "if" part, (P6), and the statement of the "only if" part

* `gcd_sq_add_one_odd`, `gcd_sq_add_one_even`, `eq_half_of_dvd` — the arithmetic of Theorem 1.2.
* `card_points_PG3` — `PG(3,q)` has `q³ + q² + q + 1` points.
* `bd_satisfies_theorem11` — **the "if" part of Theorem 1.1**: for each direction `d = ker a` and
  sign `ε`, `BD^ε(Q_d)` and `Ext(Q_d) ∪ T^{-ε}(Q_d)` are Cameron–Liebler line classes, invariant
  under `C₀`, with `0 < x < q² + 1` (they contain a line and miss a line), and their weights sum
  to `(q² + 1)/2`.
* `WeilBoundSplit` — preliminary (P6) for polynomials that split, **as a hypothesis** (Mathlib
  has no Weil bound).
* `Theorem11C0` — the statement of the "only if" part of Theorem 1.1 in the field model; it is
  proved from (P6) in `BD/Theorem11Proof.lean` (`theorem11C0_of_weil`).
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

/-! ### Theorem 1.2: arithmetic -/

theorem gcd_sq_add_one_odd (q : ℕ) (hq : Odd q) : Nat.gcd (q ^ 2 + 1) (q + 1) = 2 := by
  obtain ⟨k, rfl⟩ := hq
  have h1 : (2 * k + 1) ^ 2 + 1 = (2 * k + 1 + 1) * (2 * k) + 2 := by ring
  rw [h1, Nat.gcd_comm, Nat.gcd_mul_left_add_right]
  have : 2 * k + 1 + 1 = (k + 1) * 2 := by ring
  rw [this, Nat.gcd_mul_left_left]

theorem gcd_sq_add_one_even (q : ℕ) (hq : Even q) : Nat.gcd (q ^ 2 + 1) (q + 1) = 1 := by
  obtain ⟨k, rfl⟩ := hq
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have h1 : (k + k) ^ 2 + 1 = (k + k + 1) * (k + k - 1) + 2 := by
    zify [show 1 ≤ k + k by omega]; ring
  rw [h1, Nat.gcd_comm, Nat.gcd_mul_left_add_right]
  have : Nat.Coprime (k + k + 1) 2 := by
    rw [Nat.coprime_two_right]; exact ⟨k, by ring⟩
  exact this

/-- For `q` odd, a multiple of `(q² + 1)/2` strictly between `0` and `q² + 1` is `(q² + 1)/2`. -/
theorem eq_half_of_dvd (q x : ℕ) (hq : Odd q) (h0 : 0 < x) (h1 : x < q ^ 2 + 1)
    (hd : (q ^ 2 + 1) / 2 ∣ x) : x = (q ^ 2 + 1) / 2 := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨m, rfl⟩ := hd
  have he : (2 * k + 1) ^ 2 + 1 = 2 * ((2 * k + 1) ^ 2 + 1) / 2 := by omega
  have hpos : 0 < ((2 * k + 1) ^ 2 + 1) / 2 := by
    have : 2 ≤ (2 * k + 1) ^ 2 + 1 := by nlinarith
    omega
  have hm : m = 1 := by
    rcases m with _ | _ | m
    · simp at h0
    · rfl
    · exfalso
      have : ((2 * k + 1) ^ 2 + 1) / 2 * 2 ≤ ((2 * k + 1) ^ 2 + 1) / 2 * (m + 1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : ((2 * k + 1) ^ 2 + 1) / 2 * 2 = (2 * k + 1) ^ 2 + 1 := by
        have : ((2 * k + 1) ^ 2 + 1) % 2 = 0 := by
          have : (2 * k + 1) ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by ring
          omega
        omega
      omega
  rw [hm, mul_one]

/-- `PG(3,q)` has `q³ + q² + q + 1` points. -/
theorem card_points_PG3 {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] (h4 : Module.finrank F V = 4) :
    Fintype.card (ℙ F V) = 1 + Fintype.card F + Fintype.card F ^ 2 + Fintype.card F ^ 3 := by
  have := Projectivization.card_of_finrank F V h4
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  rw [this]; simp [Finset.sum_range_succ]

namespace FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

theorem finrank_K (hL : Fintype.card L = Fintype.card F ^ 2) : Module.finrank F (L × L) = 4 := by
  rw [Module.finrank_prod, card_L_eq hL]

theorem many_points (hL : Fintype.card L = Fintype.card F ^ 2) :
    Fintype.card F + 1 < Fintype.card (ℙ F (L × L)) := by
  rw [card_points_PG3 (finrank_K hL)]
  have : 2 ≤ Fintype.card F := Fintype.one_lt_card
  nlinarith

/-- A quadric `Q_d` has a point. -/
theorem quadric_nonempty (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) : ∃ P : ℙ F (L × L), phiA e a P.rep = 0 := by
  classical
  have h := card_quadric hF hL e he a ha
  by_contra hcon
  push_neg at hcon
  have : (univ.filter fun P : ℙ F (L × L) => phiA e a P.rep = 0) = ∅ :=
    filter_false_of_mem fun P _ => hcon P
  rw [this, card_empty] at h
  have : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 := by positivity
  push_cast at h; linarith

open Classical in
/-- If a family of weights `c` satisfies the line equations of `L`, then `L` contains a line unless
`c = 0`, and misses a line unless `c ≡ 1/(q+1)`. -/
theorem nonempty_proper_of_weights (hL : Fintype.card L = Fintype.card F ^ 2)
    (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (P0 : ℙ F (L × L)) (h0 : c P0 ≠ 0) (h1 : c P0 ≠ 1 / ((Fintype.card F : ℚ) + 1)) :
    (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ Lset) ∧ (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) := by
  constructor
  · by_contra hcon
    push_neg at hcon
    have := weights_unique (many_points hL) c (fun W hW => by
      rw [hc W hW, if_neg (hcon W hW)])
    exact h0 (congrFun this P0)
  · by_contra hcon
    push_neg at hcon
    have := weights_unique (many_points hL) (fun P => c P - 1 / ((Fintype.card F : ℚ) + 1))
      (fun W hW => by
        rw [sum_sub_distrib, hc W hW, if_pos (hcon W hW), sum_const, card_ptsOn_line W hW,
          nsmul_eq_mul]
        push_cast
        field_simp
        ring)
    have := congrFun this P0
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact h1 this

/-- **The "if" part of Theorem 1.1.**  For every non-zero `a : L → F` (a direction `d = ker a`) and
`ε = ±1`, the sets `BD^ε(Q_d)` and `Ext(Q_d) ∪ T^{-ε}(Q_d)` are Cameron–Liebler line classes of
`PG(3,q)` that are invariant under `C₀`, contain a line and miss a line (`0 < x < q² + 1`), and
the weights of `BD^ε(Q_d)` sum to `(q² + 1)/2`. -/
theorem bd_satisfies_theorem11 (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)
    (e : L) (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsCLClass (bdSet (phiA e a) ε) ∧ IsCLClass (bdComplSet (phiA e a) ε) ∧
    ((∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ bdSet (phiA e a) ε) ∧
      (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ bdSet (phiA e a) ε)) ∧
    ((∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ bdComplSet (phiA e a) ε) ∧
      (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ bdComplSet (phiA e a) ε)) ∧
    ∑ P : ℙ F (L × L), bdWeight (phiA e a) ε P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 := by
  classical
  obtain ⟨h1, h2, -⟩ := bd_classes_C0 hF hL e he a ha ε hε
  obtain ⟨P0, hP0⟩ := quadric_nonempty hF hL e he a ha
  have hq : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq3 : (3 : ℚ) ≤ Fintype.card F := by
    have h3 : 3 ≤ Fintype.card F := by
      have := FiniteField.odd_card_of_char_ne_two hF
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega
    exact_mod_cast h3
  have hcP0 : bdWeight (phiA e a) ε P0 = 1 / 2 := by
    simp [bdWeight, hP0]
  refine ⟨h1, h2, ?_, ?_, bdWeight_total hF hL e he a ha ε⟩
  · refine nonempty_proper_of_weights hL _ (bdWeight (phiA e a) ε) ?_ P0 ?_ ?_
    · intro W hW
      exact (bd_isCLClass_weights (phiA e a) hF (phiA_noLine hF hL e he a ha) ε hε W hW)
    · rw [hcP0]; norm_num
    · rw [hcP0]; intro h
      have : (Fintype.card F : ℚ) + 1 = 2 := by field_simp at h; linarith
      linarith
  · obtain ⟨c, hc⟩ := isCLClass_compl (bd_isCLClass (phiA e a) hF (phiA_noLine hF hL e he a ha) ε hε)
    have hcomp : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
        ∑ P ∈ ptsOn W, (1 / ((Fintype.card F : ℚ) + 1) - bdWeight (phiA e a) ε P)
          = if W ∈ bdComplSet (phiA e a) ε then 1 else 0 := by
      intro W hW
      rw [sum_sub_distrib, bd_isCLClass_weights (phiA e a) hF (phiA_noLine hF hL e he a ha) ε hε W hW,
        sum_const, card_ptsOn_line W hW, nsmul_eq_mul]
      rw [bd_compl_iff (phiA e a) hF (phiA_noLine hF hL e he a ha) ε hε W hW]
      push_cast
      have hq1 : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
      by_cases hm : W ∈ bdSet (phiA e a) ε
      · simp [hm]; field_simp; ring
      · simp [hm]; field_simp
    refine nonempty_proper_of_weights hL _ _ hcomp P0 ?_ ?_
    · rw [hcP0]; intro h
      have : (Fintype.card F : ℚ) + 1 = 2 := by field_simp at h; linarith
      linarith
    · rw [hcP0]; intro h; linarith

/-! ### What is not proved: Weil's bound and the "only if" part -/

/-- Preliminary (P6), Weil's bound, for polynomials that split over `K` — **a hypothesis**, not
proved here (Mathlib has no Weil bound).  [Lidl–Niederreiter, Theorem 5.41] -/
def WeilBoundSplit (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (θ : MulChar K ℂ) (m : ℕ), 1 < m → orderOf θ = m →
    ∀ f : Polynomial K, f ≠ 0 → f.Splits (RingHom.id K) →
      (¬ ∃ (c : K) (g : Polynomial K), f = Polynomial.C c * g ^ m) →
        ‖∑ z : K, θ (f.eval z)‖ ≤ ((f.roots.toFinset.card : ℝ) - 1) * Real.sqrt (Fintype.card K)

/-- **Theorem 1.1, "only if" part, in the field model (the statement).**  A Cameron–Liebler
line class of `PG(3,q)`, `q` odd, which is invariant under `C₀` and contains a line and misses a
line, is `BD^ε(Q_d)` or `Ext(Q_d) ∪ T^{-ε}(Q_d)` for some direction `d = ker a` and sign `ε`.
The paper proves this in §§4–6 using (P6) for `L`; the proof is `theorem11C0_of_weil`
(`BD/Theorem11Proof.lean`), from `WeilBoundSplit L`. -/
def Theorem11C0 (F L : Type*) [Field F] [Fintype F] [DecidableEq F] [Field L] [Fintype L]
    [DecidableEq L] [Algebra F L] : Prop :=
  ∀ e : L, ¬ IsSquare e → ∀ Lset : Set (Submodule F (L × L)), IsCLClass Lset →
    (∀ (b : L × L) (μ : F) (hμ : μ ≠ 0) (hb : nu e b = algebraMap F L (μ ^ 2)) (W : Submodule F (L × L)),
      W.map ((mulKEquiv e b (by rw [hb]; simpa using hμ) : (L × L) ≃ₗ[F] (L × L)) :
        (L × L) →ₗ[F] (L × L)) ∈ Lset ↔ W ∈ Lset) →
    (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ Lset) → (∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) →
    ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((∀ W : Submodule F (L × L), Module.finrank F W = 2 → (W ∈ Lset ↔ W ∈ bdSet (phiA e a) ε)) ∨
        (∀ W : Submodule F (L × L), Module.finrank F W = 2 →
          (W ∈ Lset ↔ W ∈ bdComplSet (phiA e a) ε)))

end FieldModel

end BD
