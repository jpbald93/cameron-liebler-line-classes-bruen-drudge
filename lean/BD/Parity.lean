import BD.Equation4
import BD.ResidueInt

/-!
# The integers `k_P` and Lemma 5.1(i): the parity of the line equations

For a `C₀`-invariant Cameron–Liebler class `L` of `PG(3,q)` (field model) with weights `c`:
* `x_int` — the parameter `x = ∑ c` is an integer;
* `kdiff` — `D(P) = (n_P - n_{P₀})/(q + 1)` is an integer with `q c(P) = q c(P₀) + D(P)`, i.e.
  `D(P) = k_P - k_{P₀}` for the integers `k_P` of (P2);
* `lemma51_i` — **Lemma 5.1(i), point form**: for `l, l' ≠ 0`,
  `χ_L(ℓ(l,l')) ≡ D⟨l⟩ + D⟨ω l'⟩ + c₀ (mod 2)` with a constant `c₀` (here `c₀ = n_{P₀} - x`):
  the other points of `ℓ(l,l')` come in pairs `±λ` on the same ray.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

open Classical

/-- `n_P`: the number of lines of `L` through `P`. -/
noncomputable def nP (Lset : Set (Submodule F (L × L))) (P : ℙ F (L × L)) : ℕ :=
  ((linesThroughIn ⊤ P).filter (· ∈ Lset)).card

variable (hL : Fintype.card L = Fintype.card F ^ 2) (Lset : Set (Submodule F (L × L)))
  (c : ℙ F (L × L) → ℚ)
  (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
    ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)

include hL hc in
/-- The parameter `x = ∑ c` is an integer. -/
theorem x_int : ∃ X : ℤ, ∑ P : ℙ F (L × L), c P = X := by
  obtain ⟨P0⟩ : Nonempty (ℙ F (L × L)) := by
    have := many_points (F := F) hL
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨π, hπ, hP0, -⟩ := exists_plane (finrank_K hL) P0 P0
  have h := penttila (finrank_K hL) Lset c hc π hπ P0 hP0
  refine ⟨(nP Lset P0 : ℤ) + ((linesIn π).filter (· ∈ Lset)).card
    - ((Fintype.card F : ℤ) + 1) * ((linesThroughIn π P0).filter (· ∈ Lset)).card, ?_⟩
  push_cast [nP]
  linear_combination -h

/-- `D(P) = (n_P - n_{P₀})/(q + 1)`. -/
noncomputable def kD (P0 P : ℙ F (L × L)) : ℤ :=
  ((nP Lset P : ℤ) - nP Lset P0) / ((Fintype.card F : ℤ) + 1)

include hL hc in
theorem kD_spec (P0 P : ℙ F (L × L)) :
    ((Fintype.card F : ℤ) + 1) * kD Lset P0 P = (nP Lset P : ℤ) - nP Lset P0 := by
  have h := residue_congr (finrank_K hL) Lset c hc P0 P
  exact Int.mul_ediv_cancel' (Int.ModEq.dvd h)

include hL hc in
/-- `q c(P) = q c(P₀) + D(P)`: the `D(P)` are the integers `k_P - k_{P₀}` of (P2). -/
theorem kdiff (P0 P : ℙ F (L × L)) :
    (Fintype.card F : ℚ) * c P = Fintype.card F * c P0 + kD Lset P0 P := by
  have h1 := weight_formula (finrank_K hL) Lset c hc P
  have h0 := weight_formula (finrank_K hL) Lset c hc P0
  have hs := kD_spec hL Lset c hc P0 P
  have hq1 : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
  have hs' : ((Fintype.card F : ℚ) + 1) * (kD Lset P0 P : ℚ) = (nP Lset P : ℚ) - nP Lset P0 := by
    exact_mod_cast hs
  apply mul_left_cancel₀ hq1
  simp only [nP] at hs'
  linear_combination -h1 + h0 - hs'

include hL hc in
/-- **Lemma 5.1(i), point form.**  For `l, l' ≠ 0` the line `ℓ(l,l') = ⟨l⟩⟨ω l'⟩` satisfies
`χ_L(ℓ) ≡ D⟨l⟩ + D⟨ω l'⟩ + (n_{P₀} - x) (mod 2)`. -/
theorem lemma51_i (e : L) (he : ¬ IsSquare e) (hinv : C0Invariant e Lset)
    (hF : ringChar F ≠ 2) (P0 : ℙ F (L × L)) (X : ℤ) (hX : ∑ P : ℙ F (L × L), c P = X)
    (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (((if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 : ℤ)) :
        ZMod 2)
      = (kD Lset P0 (Projectivization.mk F ((l, 0) : L × L) (by simp [hl])) : ZMod 2)
        + (kD Lset P0 (Projectivization.mk F ((0, l') : L × L) (by simp [hl'])) : ZMod 2)
        + ((nP Lset P0 : ℤ) - X : ℤ) := by
  -- the integer version of `D` on vectors
  let Dv : L × L → ℤ := fun v => if h : v = 0 then 0 else kD Lset P0 (Projectivization.mk F v h)
  have hDv : ∀ v : L × L, v ≠ 0 → (Fintype.card F : ℚ) * ptVal c v
      = Fintype.card F * c P0 + Dv v := by
    intro v hv
    simp only [ptVal, Dv, hv, dif_neg, not_false_eq_true]
    exact kdiff hL Lset c hc P0 _
  set chi : ℤ := if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0
  have hchi : ((chi : ℤ) : ℚ)
      = if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 := by
    simp only [chi]; split_ifs <;> simp
  have h4 := equation4 Lset c hc l l' hl hl'
  rw [← hchi] at h4
  have hl0 : ((l, 0) : L × L) ≠ 0 := by simp [hl]
  have hl0' : ((0, l') : L × L) ≠ 0 := by simp [hl']
  have hlam : ∀ lam : F, ((l, algebraMap F L lam * l') : L × L) ≠ 0 := by
    intro lam h; exact hl (congrArg Prod.fst h)
  have hsum : (Fintype.card F : ℚ) * ∑ lam ∈ univ.erase (0 : F), ptVal c (l, algebraMap F L lam * l')
      = ((Fintype.card F : ℚ) - 1) * (Fintype.card F * c P0)
        + ∑ lam ∈ univ.erase (0 : F), (Dv (l, algebraMap F L lam * l') : ℚ) := by
    rw [mul_sum, sum_congr rfl (fun lam _ => hDv _ (hlam lam)), sum_add_distrib, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub this, Nat.cast_one]
  have hq : (Fintype.card F : ℚ) * chi
      = ((Fintype.card F : ℚ) + 1) * (Fintype.card F * c P0) + Dv (l, 0) + Dv (0, l')
        + ∑ lam ∈ univ.erase (0 : F), (Dv (l, algebraMap F L lam * l') : ℚ) := by
    rw [← h4, mul_add, mul_add, hsum, hDv _ hl0, hDv _ hl0']; ring
  -- `(q + 1) q c(P₀) = n_{P₀} - x`
  have hw := weight_formula (finrank_K hL) Lset c hc P0
  have hc0 : ((Fintype.card F : ℚ) + 1) * (Fintype.card F * c P0) = (nP Lset P0 : ℚ) - X := by
    simp only [nP]; rw [hw, hX]; ring
  rw [hc0] at hq
  -- pass to `ℤ`
  have hZ : (Fintype.card F : ℤ) * chi
      = ((nP Lset P0 : ℤ) - X) + Dv (l, 0) + Dv (0, l')
        + ∑ lam ∈ univ.erase (0 : F), Dv (l, algebraMap F L lam * l') := by
    have : (((Fintype.card F : ℤ) * chi : ℤ) : ℚ) = ((((nP Lset P0 : ℤ) - X) + Dv (l, 0) + Dv (0, l')
        + ∑ lam ∈ univ.erase (0 : F), Dv (l, algebraMap F L lam * l') : ℤ) : ℚ) := by
      push_cast; rw [hq]
    exact_mod_cast this
  -- the pairs `±λ` cancel modulo 2
  have hpair : ((∑ lam ∈ univ.erase (0 : F), Dv (l, algebraMap F L lam * l') : ℤ) : ZMod 2) = 0 := by
    push_cast
    refine Finset.sum_involution (fun lam _ => -lam) ?_ ?_ ?_ ?_
    · intro lam _
      have heq : Dv (l, algebraMap F L lam * l') = Dv (l, algebraMap F L (-lam) * l') := by
        simp only [Dv, hlam, dif_neg, not_false_eq_true]
        have hsym := equation4_symm hL e he Lset c hc hinv l l' hl lam
        simp only [ptVal, hlam, dif_neg, not_false_eq_true] at hsym
        have k1 := kdiff hL Lset c hc P0 (Projectivization.mk F _ (hlam lam))
        have k2 := kdiff hL Lset c hc P0 (Projectivization.mk F _ (hlam (-lam)))
        rw [hsym] at k1
        have : (kD Lset P0 (Projectivization.mk F _ (hlam lam)) : ℚ)
            = kD Lset P0 (Projectivization.mk F _ (hlam (-lam))) := by linarith
        exact_mod_cast this
      rw [heq, ← two_mul]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_mul]
    · intro lam hm _ h
      have h0 : lam ≠ 0 := ne_of_mem_erase hm
      have : (2 : F) * lam = 0 := by linear_combination -h
      exact h0 ((mul_eq_zero.mp this).resolve_left (Ring.two_ne_zero hF))
    · intro lam hm
      exact mem_erase.mpr ⟨neg_ne_zero.mpr (ne_of_mem_erase hm), mem_univ _⟩
    · intro lam _; exact neg_neg lam
  have hq2 : ((Fintype.card F : ℤ) : ZMod 2) = 1 := by
    have h := FiniteField.odd_card_of_char_ne_two hF
    have : (Fintype.card F : ℤ) = 2 * ((Fintype.card F : ℤ) / 2) + 1 := by omega
    rw [this]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have := congrArg (fun z : ℤ => (z : ZMod 2)) hZ
  simp only [Int.cast_mul, hq2, one_mul, Int.cast_add] at this
  rw [hpair, add_zero] at this
  rw [this]
  simp only [Dv, hl0, hl0', dif_neg, not_false_eq_true]
  push_cast; ring

end BD.FieldModel
