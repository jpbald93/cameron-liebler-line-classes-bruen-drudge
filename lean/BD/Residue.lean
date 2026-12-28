import BD.Weights

/-!
# Lines through a point, the weight formula of (P1) and Penttila's relation (P2)

For a subspace `π` (a plane, or the whole space) and a point `P ∈ π`, the lines of `π` through `P`
are the joins `PR`, `R ∈ π \ {P}`, each obtained from `q` points `R` (`sum_join_eq`).  For a
Cameron–Liebler line class `L` with weights `c` and `x = ∑ c`:
* `count_lines_through` — `q · #{ℓ ∈ L : P ∈ ℓ ⊂ π} = (|π| - 1 - q) c(P) + q ∑_{Q ∈ π} c(Q)`;
* `weight_formula` — in `PG(3,q)`: `n_P = (q² + q) c(P) + x`, i.e. `c(P) = (n_P - x)/(q² + q)`
  where `n_P` is the number of lines of `L` through `P` (preliminary (P1));
* `lines_in_plane` — for a plane `π`: `m_π = (q + 1) ∑_{Q ∈ π} c(Q)`;
* `penttila` — **(P2)**: for an incident point–plane pair `(P, π)` of `PG(3,q)`,
  `n_P + m_π = x + (q + 1) · #{ℓ ∈ L : P ∈ ℓ ⊂ π}`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

open Classical

/-- `(q - 1) |π| = q^{dim π} - 1`. -/
theorem card_ptsOn_sub (W : Submodule F V) :
    ((Fintype.card F : ℤ) - 1) * (ptsOn W).card = (Fintype.card F : ℤ) ^ Module.finrank F W - 1 := by
  have h1 := sum_ptsOn (R := ℤ) W (fun _ => (1 : ℤ)) (fun _ _ => rfl)
  rw [sum_sub_nonzero] at h1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  have hW : (univ.filter fun v : V => v ∈ W).card = Fintype.card F ^ Module.finrank F W := by
    rw [← Module.card_eq_pow_finrank (K := F) (V := W)]
    rw [Fintype.card_subtype]
  rw [hW] at h1; push_cast at h1; linarith

theorem card_ptsOn_plane (W : Submodule F V) (hW : Module.finrank F W = 3) :
    (ptsOn W).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have h := card_ptsOn_sub W
  rw [hW] at h
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have : ((ptsOn W).card : ℤ) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have h2 : ((Fintype.card F : ℤ) - 1) * ((ptsOn W).card)
        = ((Fintype.card F : ℤ) - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by rw [h]; ring
    exact mul_left_cancel₀ (by linarith) h2
  exact_mod_cast this

theorem right_mem_join (Q R : ℙ F V) : R ∈ ptsOn (join Q R) := by
  rw [mem_ptsOn]; exact Submodule.subset_span (by simp)

theorem join_le {π : Submodule F V} {P R : ℙ F V} (hP : P ∈ ptsOn π) (hR : R ∈ ptsOn π) :
    join P R ≤ π := by
  rw [mem_ptsOn] at hP hR
  rw [join, Submodule.span_le]
  intro v hv
  rcases hv with rfl | rfl
  · exact hP
  · exact hR

theorem join_eq {W : Submodule F V} (hW : Module.finrank F W = 2) {P R : ℙ F V} (hPR : P ≠ R)
    (hP : P ∈ ptsOn W) (hR : R ∈ ptsOn W) : join P R = W :=
  Submodule.eq_of_le_of_finrank_eq (join_le hP hR) (by rw [join_finrank P R hPR, hW])

/-- The lines of `π` through `P`. -/
noncomputable def linesThroughIn (π : Submodule F V) (P : ℙ F V) : Finset (Submodule F V) :=
  ((ptsOn π).erase P).image (join P)

theorem exists_other_point (W : Submodule F V) (hW : Module.finrank F W = 2) (P : ℙ F V) :
    ∃ R ∈ ptsOn W, R ≠ P := by
  by_contra hcon
  push_neg at hcon
  have : ptsOn W ⊆ {P} := fun R hR => mem_singleton.mpr (hcon R hR)
  have h := card_le_card this
  rw [card_ptsOn_line W hW, card_singleton] at h
  have := Fintype.card_pos (α := F); omega

theorem mem_linesThroughIn {π : Submodule F V} {P : ℙ F V} (hP : P ∈ ptsOn π) (W : Submodule F V) :
    W ∈ linesThroughIn π P ↔ Module.finrank F W = 2 ∧ P ∈ ptsOn W ∧ W ≤ π := by
  constructor
  · intro h
    obtain ⟨R, hR, rfl⟩ := mem_image.mp h
    exact ⟨join_finrank P R (ne_of_mem_erase hR).symm, left_mem_join P R,
      join_le hP (mem_of_mem_erase hR)⟩
  · rintro ⟨hW, hPW, hWπ⟩
    obtain ⟨R, hR, hRP⟩ := exists_other_point W hW P
    refine mem_image.mpr ⟨R, mem_erase.mpr ⟨hRP, ?_⟩, join_eq hW hRP.symm hPW hR⟩
    rw [mem_ptsOn] at hR ⊢; exact hWπ hR

/-- Each line of `π` through `P` is `PR` for exactly `q` points `R ∈ π \ {P}`. -/
theorem sum_join_eq {M : Type*} [AddCommMonoid M] {π : Submodule F V} {P : ℙ F V}
    (hP : P ∈ ptsOn π) (f : Submodule F V → M) :
    ∑ R ∈ (ptsOn π).erase P, f (join P R) = Fintype.card F • ∑ W ∈ linesThroughIn π P, f W := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := join P) (t := linesThroughIn π P)
    (fun R hR => mem_image_of_mem _ hR)]
  rw [smul_sum]
  apply sum_congr rfl
  intro W hW
  obtain ⟨hW2, hPW, hWπ⟩ := (mem_linesThroughIn hP W).mp hW
  have hfib : ((ptsOn π).erase P).filter (fun R => join P R = W) = (ptsOn W).erase P := by
    ext R
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hRP, _⟩, hj⟩; exact ⟨hRP, hj ▸ right_mem_join P R⟩
    · rintro ⟨hRP, hRW⟩
      refine ⟨⟨hRP, ?_⟩, join_eq hW2 hRP.symm hPW hRW⟩
      rw [mem_ptsOn] at hRW ⊢; exact hWπ hRW
  rw [sum_congr rfl (fun R hR => by rw [(mem_filter.mp hR).2]), sum_const, hfib,
    card_erase_of_mem hPW, card_ptsOn_line W hW2]
  simp

/-- For `P ≠ Q` in `π`, exactly `q` points `R ∈ π \ {P}` have `Q ∈ PR`. -/
theorem card_R_in {π : Submodule F V} {P Q : ℙ F V} (hP : P ∈ ptsOn π) (hQ : Q ∈ ptsOn π)
    (hQP : Q ≠ P) : (((ptsOn π).erase P).filter fun R => Q ∈ ptsOn (join P R)).card
      = Fintype.card F := by
  have : (((ptsOn π).erase P).filter fun R => Q ∈ ptsOn (join P R)) = (ptsOn (join P Q)).erase P := by
    ext R
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hRP, _⟩, hQR⟩; exact ⟨hRP, mem_join_swap hQP hQR⟩
    · rintro ⟨hRP, hR⟩
      refine ⟨⟨hRP, ?_⟩, mem_join_swap hRP hR⟩
      have := join_le hP hQ
      rw [mem_ptsOn] at hR ⊢; exact this hR
  rw [this, card_erase_of_mem (left_mem_join P Q), card_ptsOn_line _ (join_finrank P Q hQP.symm)]
  simp

/-- `q · #{ℓ ∈ L : P ∈ ℓ ⊂ π} = (|π| - 1 - q) c(P) + q ∑_{Q ∈ π} c(Q)`. -/
theorem count_lines_through (L : Set (Submodule F V)) (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (π : Submodule F V) (P : ℙ F V) (hP : P ∈ ptsOn π) :
    (Fintype.card F : ℚ) * ((linesThroughIn π P).filter (· ∈ L)).card
      = (((ptsOn π).card : ℚ) - 1 - Fintype.card F) * c P
        + Fintype.card F * ∑ Q ∈ ptsOn π, c Q := by
  have h1 : (((linesThroughIn π P).filter (· ∈ L)).card : ℚ)
      = ∑ W ∈ linesThroughIn π P, ∑ Q ∈ ptsOn W, c Q := by
    rw [card_filter]; push_cast
    apply sum_congr rfl; intro W hW
    rw [hc W ((mem_linesThroughIn hP W).mp hW).1]
  rw [h1, ← nsmul_eq_mul, ← sum_join_eq hP (fun W => ∑ Q ∈ ptsOn W, c Q)]
  -- expand each `PR`
  have h2 : ∀ R ∈ (ptsOn π).erase P, ∑ Q ∈ ptsOn (join P R), c Q
      = c P + ∑ Q ∈ (ptsOn π).erase P, (if Q ∈ ptsOn (join P R) then c Q else 0) := by
    intro R hR
    rw [← add_sum_erase _ _ (left_mem_join P R), sum_ite, sum_const_zero, add_zero]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext Q
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hQP, hQ⟩
      refine ⟨⟨hQP, ?_⟩, hQ⟩
      have := join_le hP (mem_of_mem_erase hR)
      rw [mem_ptsOn] at hQ ⊢; exact this hQ
    · rintro ⟨⟨hQP, _⟩, hQ⟩; exact ⟨hQP, hQ⟩
  rw [sum_congr rfl h2, sum_add_distrib, sum_const, card_erase_of_mem hP, sum_comm]
  have h3 : ∀ Q ∈ (ptsOn π).erase P, ∑ R ∈ (ptsOn π).erase P, (if Q ∈ ptsOn (join P R) then c Q else 0)
      = Fintype.card F * c Q := by
    intro Q hQ
    rw [← sum_filter, sum_const, card_R_in hP (mem_of_mem_erase hQ) (ne_of_mem_erase hQ),
      nsmul_eq_mul]
  rw [sum_congr rfl h3, ← mul_sum]
  have h4 : ∑ Q ∈ ptsOn π, c Q = c P + ∑ Q ∈ (ptsOn π).erase P, c Q :=
    (add_sum_erase _ _ hP).symm
  have hpos : 1 ≤ (ptsOn π).card := card_pos.mpr ⟨P, hP⟩
  rw [nsmul_eq_mul, Nat.cast_sub hpos]
  push_cast
  linear_combination -(Fintype.card F : ℚ) * h4

theorem ptsOn_top' : ptsOn (⊤ : Submodule F V) = univ := by
  ext P; simp [mem_ptsOn]

/-- **(P1), the weight formula.**  In `PG(3,q)`, the number `n_P` of lines of `L` through `P` is
`(q² + q) c(P) + x`, where `x = ∑_P c(P)`. -/
theorem weight_formula (h4 : Module.finrank F V = 4) (L : Set (Submodule F V)) (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (P : ℙ F V) :
    (((linesThroughIn ⊤ P).filter (· ∈ L)).card : ℚ)
      = ((Fintype.card F : ℚ) ^ 2 + Fintype.card F) * c P + ∑ Q : ℙ F V, c Q := by
  have hP : P ∈ ptsOn (⊤ : Submodule F V) := by simp [mem_ptsOn]
  have h := count_lines_through L c hc ⊤ P hP
  have hN := card_ptsOn_sub (⊤ : Submodule F V)
  rw [finrank_top, h4] at hN
  rw [ptsOn_top'] at h hN
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hN' : ((univ : Finset (ℙ F V)).card : ℚ)
      = (Fintype.card F : ℚ) ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have : ((univ : Finset (ℙ F V)).card : ℤ)
        = (Fintype.card F : ℤ) ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
      have h2 : ((Fintype.card F : ℤ) - 1) * ((univ : Finset (ℙ F V)).card)
          = ((Fintype.card F : ℤ) - 1) * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) := by
        rw [hN]; ring
      exact mul_left_cancel₀ (by linarith) h2
    exact_mod_cast this
  rw [hN'] at h
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq0
  rw [h]; ring

/-- The lines contained in `π`. -/
noncomputable def linesIn (π : Submodule F V) : Finset (Submodule F V) :=
  (ptsOn π).biUnion (linesThroughIn π)

theorem linesThroughIn_eq_filter {π : Submodule F V} {Q : ℙ F V} (hQ : Q ∈ ptsOn π) :
    linesThroughIn π Q = (linesIn π).filter (fun W => Q ∈ ptsOn W) := by
  ext W
  simp only [mem_filter, linesIn, mem_biUnion]
  constructor
  · intro h; exact ⟨⟨Q, hQ, h⟩, ((mem_linesThroughIn hQ W).mp h).2.1⟩
  · rintro ⟨⟨Q', hQ', hW⟩, hQW⟩
    obtain ⟨hW2, -, hWπ⟩ := (mem_linesThroughIn hQ' W).mp hW
    exact (mem_linesThroughIn hQ W).mpr ⟨hW2, hQW, hWπ⟩

/-- **Lines of `L` in a plane**: `m_π = (q + 1) ∑_{Q ∈ π} c(Q)`. -/
theorem lines_in_plane (L : Set (Submodule F V)) (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (π : Submodule F V) (hπ : Module.finrank F π = 3) :
    (((linesIn π).filter (· ∈ L)).card : ℚ) = ((Fintype.card F : ℚ) + 1) * ∑ Q ∈ ptsOn π, c Q := by
  set q : ℚ := (Fintype.card F : ℚ)
  set S := ∑ Q ∈ ptsOn π, c Q
  have hq0 : q ≠ 0 := by simp [q, Fintype.card_ne_zero]
  have hcard : ((ptsOn π).card : ℚ) = q ^ 2 + q + 1 := by
    rw [card_ptsOn_plane π hπ]; push_cast; ring
  -- `t_Q = q c(Q) + S` for every `Q ∈ π`
  have ht : ∀ Q ∈ ptsOn π, (((linesThroughIn π Q).filter (· ∈ L)).card : ℚ) = q * c Q + S := by
    intro Q hQ
    have h := count_lines_through L c hc π Q hQ
    rw [hcard] at h
    apply mul_left_cancel₀ hq0
    rw [h]; ring
  -- double counting incidences `(Q, ℓ)`, `Q ∈ ℓ ⊂ π`, `ℓ ∈ L`
  have hdc : ∑ Q ∈ ptsOn π, (((linesThroughIn π Q).filter (· ∈ L)).card : ℚ)
      = (q + 1) * ((linesIn π).filter (· ∈ L)).card := by
    have e1 : ∀ Q ∈ ptsOn π, (((linesThroughIn π Q).filter (· ∈ L)).card : ℚ)
        = ∑ W ∈ (linesIn π).filter (· ∈ L), (if Q ∈ ptsOn W then 1 else 0) := by
      intro Q hQ
      rw [linesThroughIn_eq_filter hQ, filter_filter, sum_boole]
      congr 2; ext W; simp only [mem_filter]; tauto
    rw [sum_congr rfl e1, sum_comm]
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    apply sum_congr rfl; intro W hW
    have hWπ : W ∈ linesIn π := (mem_filter.mp hW).1
    obtain ⟨Q', hQ', hW'⟩ := mem_biUnion.mp hWπ
    obtain ⟨hW2, -, hWle⟩ := (mem_linesThroughIn hQ' W).mp hW'
    rw [sum_boole]
    have : (ptsOn π).filter (fun Q => Q ∈ ptsOn W) = ptsOn W := by
      ext Q; simp only [mem_filter]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩; rw [mem_ptsOn] at h ⊢; exact hWle h
    rw [this, card_ptsOn_line W hW2]; push_cast; ring
  rw [sum_congr rfl ht, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard] at hdc
  have hq1 : q + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hq1
  linear_combination -hdc

/-- **Penttila's relation (P2).**  For a point `P` of a plane `π` of `PG(3,q)`:
`n_P + m_π = x + (q + 1) · #{ℓ ∈ L : P ∈ ℓ ⊂ π}`. -/
theorem penttila (h4 : Module.finrank F V = 4) (L : Set (Submodule F V)) (c : ℙ F V → ℚ)
    (hc : ∀ W : Submodule F V, Module.finrank F W = 2 → ∑ P ∈ ptsOn W, c P = if W ∈ L then 1 else 0)
    (π : Submodule F V) (hπ : Module.finrank F π = 3) (P : ℙ F V) (hP : P ∈ ptsOn π) :
    (((linesThroughIn ⊤ P).filter (· ∈ L)).card : ℚ) + ((linesIn π).filter (· ∈ L)).card
      = ∑ Q : ℙ F V, c Q
        + ((Fintype.card F : ℚ) + 1) * ((linesThroughIn π P).filter (· ∈ L)).card := by
  rw [weight_formula h4 L c hc P, lines_in_plane L c hc π hπ]
  have h := count_lines_through L c hc π P hP
  rw [card_ptsOn_plane π hπ] at h
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (((linesThroughIn π P).filter (· ∈ L)).card : ℚ)
      = Fintype.card F * c P + ∑ Q ∈ ptsOn π, c Q := by
    apply mul_left_cancel₀ hq0
    rw [h]; push_cast; ring
  rw [ht]; ring

end BD
