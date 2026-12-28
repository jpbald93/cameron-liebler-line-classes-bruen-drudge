import BD.Parity

/-!
# Theorem 1.2 for `C₀`: a `C₀`-invariant class has `x ∈ {0, (q²+1)/2, q²+1}`

Rays (`SameRay`): `⟨v⟩ ~ ⟨w⟩` iff `ν(w) = μ² ν(v)` with `μ ∈ F*`.
* `card_nonzero_squares` — `F` has `(q - 1)/2` non-zero squares;
* `card_ray` — every ray has `(q² + 1)/2` points;
* `exists_unique_axis_point` — every point is on the ray of exactly one point of the two spread
  lines `a = PG(L)` and `a' = PG(ωL)` (the `2(q+1)` rays, `q+1` through each of `a`, `a'`);
* `x_eq_half_mul` — for a `C₀`-invariant class with weights `c`:
  `x = (q² + 1)/2 · (χ(a) + χ(a'))`;
* `theorem12_C0` — **Theorem 1.2 for `C₀`**: `x = 0`, `x = (q² + 1)/2` or `x = q² + 1`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

local notation "ηF" => quadraticChar F

open Classical

variable (F) in
/-- The same ray: `ν(w) = μ² ν(v)`, `μ ∈ F*`. -/
def SameRay (e : L) (v w : L × L) : Prop :=
  ∃ μ : F, μ ≠ 0 ∧ nu e w = algebraMap F L (μ ^ 2) * nu e v

/-- `F` has `(q - 1)/2` non-zero squares (`q` odd). -/
theorem card_nonzero_squares (hF : ringChar F ≠ 2) :
    2 * (univ.filter fun s : F => s ≠ 0 ∧ IsSquare s).card = Fintype.card F - 1 := by
  have hcount : ∑ s ∈ univ.filter (fun s : F => s ≠ 0), ((univ.filter fun μ : F => μ ^ 2 = s).card : ℤ)
      = Fintype.card F - 1 := by
    rw [← Nat.cast_sum, ← card_biUnion]
    · have : (univ.filter (fun s : F => s ≠ 0)).biUnion (fun s => univ.filter fun μ : F => μ ^ 2 = s)
          = univ.filter (fun μ : F => μ ≠ 0) := by
        ext μ; simp
      rw [this]
      have : (univ.filter fun μ : F => μ ≠ 0) = univ.erase 0 := by ext; simp
      rw [this, card_erase_of_mem (mem_univ _), card_univ]
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [Nat.cast_sub this]; ring
    · intro s _ t _ hst
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro μ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hst (h1.symm.trans h2)
  have hterm : ∀ s ∈ univ.filter (fun s : F => s ≠ 0),
      ((univ.filter fun μ : F => μ ^ 2 = s).card : ℤ) = if IsSquare s then 2 else 0 := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_filter.mp hs).2
    rw [card_sqrt hF]
    by_cases hsq : IsSquare s
    · rw [if_pos hsq, (quadraticChar_one_iff_isSquare hs0).mpr hsq]; norm_num
    · rw [if_neg hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, filter_filter] at hcount
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [this]
  linear_combination hcount

/-- Every ray has `(q² + 1)/2` points: `2 · #{P ~ ⟨v⟩} = q² + 1`. -/
theorem card_ray (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (v : L × L) (hv : v ≠ 0) :
    2 * (univ.filter fun P : ℙ F (L × L) => SameRay F e v P.rep).card = Fintype.card F ^ 2 + 1 := by
  have hL2 := ringChar_L_ne_two hF hL
  have hnv : nu e v ≠ 0 := fun h => hv ((nu_eq_zero_iff e he v).mp h)
  set Sq := univ.filter fun s : F => s ≠ 0 ∧ IsSquare s
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  -- count vectors
  have h1 := sum_ptsOn (R := ℤ) (⊤ : Submodule F (L × L))
    (fun w => if SameRay F e v w then 1 else 0) (by
      intro a w
      simp only [SameRay, nu_smul]
      congr 1
      apply propext
      constructor
      · rintro ⟨μ, hμ, h⟩
        refine ⟨μ * (a : F)⁻¹, mul_ne_zero hμ (inv_ne_zero a.ne_zero), ?_⟩
        have ha : algebraMap F L (a : F) ≠ 0 := by simp
        rw [map_pow, map_mul, map_inv₀]
        rw [map_pow, map_pow] at h
        field_simp
        linear_combination h
      · rintro ⟨μ, hμ, h⟩
        refine ⟨μ * a, mul_ne_zero hμ a.ne_zero, ?_⟩
        rw [h]; simp only [map_pow, map_mul]; ring)
  rw [sum_sub_nonzero, ptsOn_top] at h1
  simp only [Submodule.mem_top, filter_true] at h1
  have h0 : ¬ SameRay F e v 0 := by
    rintro ⟨μ, hμ, h⟩
    simp [nu] at h
    rcases h with h | h
    · exact hμ h
    · exact hnv h
  rw [if_neg h0, sub_zero] at h1
  -- `#{w : w ~ v} = |Sq| (q² + 1)`
  have h2 : ∑ w : L × L, (if SameRay F e v w then (1 : ℤ) else 0)
      = ∑ s ∈ Sq, ((univ.filter fun w : L × L => nu e w = algebraMap F L s * nu e v).card : ℤ) := by
    have : ∀ w : L × L, (if SameRay F e v w then (1 : ℤ) else 0)
        = ∑ s ∈ Sq, (if nu e w = algebraMap F L s * nu e v then 1 else 0) := by
      intro w
      by_cases hw : SameRay F e v w
      · obtain ⟨μ, hμ, h⟩ := hw
        rw [if_pos ⟨μ, hμ, h⟩, Finset.sum_eq_single (μ ^ 2)]
        · rw [if_pos (by rw [h])]
        · intro s _ hs
          rw [if_neg]; intro h'
          apply hs
          have := h.symm.trans h'
          have := mul_right_cancel₀ hnv this
          exact ((algebraMap F L).injective this).symm
        · intro hn; exfalso; apply hn
          simp only [Sq, mem_filter, mem_univ, true_and]
          exact ⟨pow_ne_zero 2 hμ, ⟨μ, by ring⟩⟩
      · rw [if_neg hw]
        symm; apply sum_eq_zero; intro s hs
        rw [if_neg]; intro h'
        simp only [Sq, mem_filter, mem_univ, true_and] at hs
        obtain ⟨μ, rfl⟩ := hs.2
        exact hw ⟨μ, by rintro rfl; exact hs.1 (by ring), by rw [h']; ring_nf⟩
    rw [sum_congr rfl (fun w _ => this w), sum_comm]
    apply sum_congr rfl; intro s _
    rw [sum_boole]
  have h3 : ∀ s ∈ Sq, ((univ.filter fun w : L × L => nu e w = algebraMap F L s * nu e v).card : ℤ)
      = Fintype.card F ^ 2 + 1 := by
    intro s hs
    have hs0 : algebraMap F L s * nu e v ≠ 0 := by
      simp only [Sq, mem_filter, mem_univ, true_and] at hs
      exact mul_ne_zero (by simpa using hs.1) hnv
    rw [card_nu_fiber hL2 e he _ hs0, hL]; push_cast; ring
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul] at h2
  rw [h2] at h1
  have hsq := card_nonzero_squares hF
  have hsq' : 2 * (Sq.card : ℤ) = Fintype.card F - 1 := by
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    have := congrArg (fun n : ℕ => (n : ℤ)) hsq
    push_cast [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F)] at this
    exact this
  have : ((Fintype.card F : ℤ) - 1) * (2 * ((univ.filter fun P : ℙ F (L × L) => SameRay F e v P.rep).card))
      = ((Fintype.card F : ℤ) - 1) * (Fintype.card F ^ 2 + 1) := by
    rw [Finset.card_filter]; push_cast
    linear_combination (2 : ℤ) * h1.symm + (((Fintype.card F : ℤ) ^ 2 + 1)) * hsq'
  have := mul_left_cancel₀ (by linarith) this
  exact_mod_cast this

/-- The spread line `a = PG(L) = {(l, 0)}`. -/
def aLine : Submodule F (L × L) := LinearMap.range (LinearMap.inl F L L)
/-- The spread line `a' = PG(ωL) = {(0, l')}`. -/
def a'Line : Submodule F (L × L) := LinearMap.range (LinearMap.inr F L L)

theorem mem_aLine (v : L × L) : v ∈ (aLine : Submodule F (L × L)) ↔ v.2 = 0 := by
  constructor
  · rintro ⟨l, rfl⟩; rfl
  · intro h; exact ⟨v.1, by ext <;> simp [h]⟩

theorem mem_a'Line (v : L × L) : v ∈ (a'Line : Submodule F (L × L)) ↔ v.1 = 0 := by
  constructor
  · rintro ⟨l, rfl⟩; rfl
  · intro h; exact ⟨v.2, by ext <;> simp [h]⟩

theorem finrank_aLine (hL : Fintype.card L = Fintype.card F ^ 2) :
    Module.finrank F (aLine : Submodule F (L × L)) = 2 := by
  rw [aLine, LinearMap.finrank_range_of_inj LinearMap.inl_injective, card_L_eq hL]

theorem finrank_a'Line (hL : Fintype.card L = Fintype.card F ^ 2) :
    Module.finrank F (a'Line : Submodule F (L × L)) = 2 := by
  rw [a'Line, LinearMap.finrank_range_of_inj LinearMap.inr_injective, card_L_eq hL]

theorem neg_one_isSquare (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) :
    IsSquare (-1 : L) := by
  have := algebraMap_isSquare hF hL (-1)
  simpa using this

theorem rep_smul (v : L × L) (hv : v ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ (Projectivization.mk F v hv).rep = a • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

/-- Two points of `a ∪ a'` on the same ray are equal. -/
theorem axis_unique (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (R R' : ℙ F (L × L))
    (hR : R ∈ ptsOn (aLine : Submodule F (L × L)) ∪ ptsOn a'Line)
    (hR' : R' ∈ ptsOn (aLine : Submodule F (L × L)) ∪ ptsOn a'Line)
    (h : SameRay F e R.rep R'.rep) : R = R' := by
  obtain ⟨μ, hμ, hν⟩ := h
  have hμL : algebraMap F L μ ≠ 0 := by simpa using hμ
  obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
  rw [mem_union, mem_ptsOn, mem_ptsOn, mem_aLine, mem_a'Line] at hR hR'
  have hRne := R.rep_nonzero
  have hR'ne := R'.rep_nonzero
  -- reduce to: `R'.rep = ± μ R.rep`
  suffices hpm : R'.rep = μ • R.rep ∨ R'.rep = (-μ) • R.rep by
    have key : ∀ t : F, t ≠ 0 → R'.rep = t • R.rep → R = R' := by
      intro t ht h
      symm; exact eq_of_rep_eq_smul t h
    rcases hpm with h | h
    · exact key μ hμ h
    · exact key (-μ) (neg_ne_zero.mpr hμ) h
  rcases hR with h1 | h1 <;> rcases hR' with h2 | h2
  · -- both on `a`
    have : (R'.rep.1 - algebraMap F L μ * R.rep.1) * (R'.rep.1 + algebraMap F L μ * R.rep.1) = 0 := by
      simp only [nu, h1, h2, map_pow] at hν; linear_combination hν
    rcases mul_eq_zero.mp this with h3 | h3
    · left; ext
      · simp only [Prod.smul_fst]; simp only [Algebra.smul_def]; linear_combination h3
      · simp [h1, h2]
    · right; ext
      · simp only [Prod.smul_fst]; simp only [Algebra.smul_def, map_neg]; linear_combination h3
      · simp [h1, h2]
  · -- `R ∈ a`, `R' ∈ a'`: `e` would be a square
    exfalso; apply he
    have h1' : R.rep.1 ≠ 0 := fun h => hRne (Prod.ext h h1)
    have h2' : R'.rep.2 ≠ 0 := fun h => hR'ne (Prod.ext h2 h)
    simp only [nu, h1, h2, map_pow] at hν
    refine ⟨i * algebraMap F L μ * R.rep.1 / R'.rep.2, ?_⟩
    field_simp
    linear_combination (-1 : L) * hν + (algebraMap F L μ) ^ 2 * R.rep.1 ^ 2 * hi
  · exfalso; apply he
    have h1' : R.rep.2 ≠ 0 := fun h => hRne (Prod.ext h1 h)
    have h2' : R'.rep.1 ≠ 0 := fun h => hR'ne (Prod.ext h h2)
    simp only [nu, h1, h2, map_pow] at hν
    refine ⟨i * R'.rep.1 / (algebraMap F L μ * R.rep.2), ?_⟩
    field_simp
    linear_combination hν + R'.rep.1 ^ 2 * hi
  · -- both on `a'`
    have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
    have : e * ((R'.rep.2 - algebraMap F L μ * R.rep.2) * (R'.rep.2 + algebraMap F L μ * R.rep.2)) = 0 := by
      simp only [nu, h1, h2, map_pow] at hν; linear_combination -hν
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left he0) with h3 | h3
    · left; ext
      · simp [h1, h2]
      · simp only [Prod.smul_snd]; simp only [Algebra.smul_def]; linear_combination h3
    · right; ext
      · simp [h1, h2]
      · simp only [Prod.smul_snd]; simp only [Algebra.smul_def, map_neg]; linear_combination h3

/-- Every point lies on the ray of some point of `a ∪ a'`. -/
theorem axis_exists (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (P : ℙ F (L × L)) :
    ∃ R ∈ ptsOn (aLine : Submodule F (L × L)) ∪ ptsOn a'Line, SameRay F e R.rep P.rep := by
  have hL2 := ringChar_L_ne_two hF hL
  have hP := P.rep_nonzero
  have hy : nu e P.rep ≠ 0 := fun h => hP ((nu_eq_zero_iff e he _).mp h)
  by_cases hsq : IsSquare (nu e P.rep)
  · obtain ⟨l0, hl0⟩ := hsq
    have hl0ne : l0 ≠ 0 := by rintro rfl; apply hy; rw [hl0]; ring
    have hv : ((l0, 0) : L × L) ≠ 0 := by simp [hl0ne]
    refine ⟨Projectivization.mk F _ hv, mem_union_left _ ?_, ?_⟩
    · obtain ⟨a, ha, h⟩ := rep_smul (F := F) _ hv
      rw [mem_ptsOn, h, mem_aLine]; simp
    · obtain ⟨a, ha, h⟩ := rep_smul (F := F) _ hv
      rw [h]
      refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
      have haL : algebraMap F L a ≠ 0 := by simpa using ha
      rw [nu_smul, hl0]
      simp only [nu, map_pow, map_inv₀]
      field_simp; ring
  · -- `ν(P) = -e l1²`
    have hηe : quadraticChar L e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
    have hηy : quadraticChar L (nu e P.rep) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    obtain ⟨i, hi⟩ := neg_one_isSquare hF hL
    have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
    have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
    have hme : quadraticChar L (-e) = -1 := by
      rw [show -e = i ^ 2 * e by rw [sq, ← hi]; ring, map_mul, quadraticChar_sq_one' hi0, one_mul, hηe]
    have hq : IsSquare (nu e P.rep / (-e)) := by
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero hy (neg_ne_zero.mpr he0))]
      rw [div_eq_mul_inv, map_mul, BD.eta_inv, hme, hηy]; norm_num
    obtain ⟨l1, hl1⟩ := hq
    have hl1ne : l1 ≠ 0 := by
      rintro rfl; apply hy
      have := hl1; rw [mul_zero, div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h (neg_ne_zero.mpr he0)
    have hv : ((0, l1) : L × L) ≠ 0 := by simp [hl1ne]
    refine ⟨Projectivization.mk F _ hv, mem_union_right _ ?_, ?_⟩
    · obtain ⟨a, ha, h⟩ := rep_smul (F := F) _ hv
      rw [mem_ptsOn, h, mem_a'Line]; simp
    · obtain ⟨a, ha, h⟩ := rep_smul (F := F) _ hv
      rw [h]
      refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
      have haL : algebraMap F L a ≠ 0 := by simpa using ha
      have hP' : nu e P.rep = -e * l1 ^ 2 := by
        field_simp at hl1; linear_combination -hl1
      rw [nu_smul, hP']
      simp only [nu, map_pow, map_inv₀]
      field_simp; ring

theorem sameRay_trans_symm (e : L) (v w u : L × L) (h1 : SameRay F e v u) (h2 : SameRay F e w u) :
    SameRay F e v w := by
  obtain ⟨μ, hμ, h1⟩ := h1
  obtain ⟨μ', hμ', h2⟩ := h2
  refine ⟨μ * μ'⁻¹, mul_ne_zero hμ (inv_ne_zero hμ'), ?_⟩
  have hμL : algebraMap F L μ' ≠ 0 := by simpa using hμ'
  rw [map_pow, map_mul, map_inv₀]
  rw [map_pow] at h1 h2
  field_simp
  linear_combination h1 - h2

theorem axis_disjoint : Disjoint (ptsOn (aLine : Submodule F (L × L))) (ptsOn a'Line) := by
  rw [Finset.disjoint_left]
  intro P h1 h2
  rw [mem_ptsOn, mem_aLine] at h1
  rw [mem_ptsOn, mem_a'Line] at h2
  exact P.rep_nonzero (Prod.ext h2 h1)

/-- **For a `C₀`-invariant class: `2x = (q² + 1)(χ(a) + χ(a'))`.** -/
theorem x_eq_half_mul (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hinv : C0Invariant e Lset) :
    2 * ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) *
      ((if (aLine : Submodule F (L × L)) ∈ Lset then 1 else 0) + (if a'Line ∈ Lset then 1 else 0)) := by
  set A := ptsOn (aLine : Submodule F (L × L)) ∪ ptsOn a'Line
  have hsplit : ∀ P : ℙ F (L × L), c P = ∑ R ∈ A, (if SameRay F e R.rep P.rep then c R else 0) := by
    intro P
    obtain ⟨R0, hR0, hray⟩ := axis_exists hF hL e he P
    rw [Finset.sum_eq_single R0]
    · rw [if_pos hray]
      have := weight_const_on_rays hL e he Lset c hc hinv R0.rep P.rep R0.rep_nonzero P.rep_nonzero hray
      rw [Projectivization.mk_rep, Projectivization.mk_rep] at this
      exact this.symm
    · intro R hR hne
      rw [if_neg]; intro h
      exact hne (axis_unique hF hL e he R R0 hR hR0 (sameRay_trans_symm e _ _ _ h hray))
    · intro h; exact absurd hR0 h
  rw [sum_congr rfl (fun P _ => hsplit P), sum_comm]
  have hR : ∀ R ∈ A, ∑ P : ℙ F (L × L), (if SameRay F e R.rep P.rep then c R else 0)
      = c R * (univ.filter fun P : ℙ F (L × L) => SameRay F e R.rep P.rep).card := by
    intro R _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hR, mul_sum]
  have hR2 : ∀ R ∈ A, 2 * (c R * ((univ.filter fun P : ℙ F (L × L) => SameRay F e R.rep P.rep).card : ℚ))
      = ((Fintype.card F : ℚ) ^ 2 + 1) * c R := by
    intro R _
    have := card_ray hF hL e he R.rep R.rep_nonzero
    have h' : (2 : ℚ) * ((univ.filter fun P : ℙ F (L × L) => SameRay F e R.rep P.rep).card : ℚ)
        = (Fintype.card F : ℚ) ^ 2 + 1 := by exact_mod_cast this
    linear_combination c R * h'
  rw [sum_congr rfl hR2, ← mul_sum, sum_union axis_disjoint,
    hc _ (finrank_aLine hL), hc _ (finrank_a'Line hL)]

/-- **Theorem 1.2 for `C₀`.**  A `C₀`-invariant Cameron–Liebler class has `x = 0`, `(q² + 1)/2`
or `q² + 1`. -/
theorem theorem12_C0 (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hinv : C0Invariant e Lset) :
    ∑ P : ℙ F (L × L), c P = 0 ∨ ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 ∨
      ∑ P : ℙ F (L × L), c P = (Fintype.card F : ℚ) ^ 2 + 1 := by
  have h := x_eq_half_mul hF hL e he Lset c hc hinv
  by_cases ha : (aLine : Submodule F (L × L)) ∈ Lset <;> by_cases ha' : (a'Line : Submodule F (L × L)) ∈ Lset <;>
    simp only [ha, ha', if_true, if_false] at h
  · right; right; linarith
  · right; left; linarith
  · right; left; linarith
  · left; linarith

/-- `∑_P n_P = (q² + q + N) x` with `N = |PG(3,q)|`. -/
theorem sum_nP (hL : Fintype.card L = Fintype.card F ^ 2) (Lset : Set (Submodule F (L × L)))
    (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0) :
    ∑ P : ℙ F (L × L), (nP Lset P : ℚ)
      = ((Fintype.card F : ℚ) ^ 2 + Fintype.card F + Fintype.card (ℙ F (L × L))) * ∑ P, c P := by
  simp only [nP]
  rw [sum_congr rfl (fun P _ => weight_formula (finrank_K hL) Lset c hc P), sum_add_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- If `x = 0` the class has no line. -/
theorem no_line_of_x_zero (hL : Fintype.card L = Fintype.card F ^ 2) (Lset : Set (Submodule F (L × L)))
    (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hx : ∑ P : ℙ F (L × L), c P = 0) (W : Submodule F (L × L)) (hW : Module.finrank F W = 2) :
    W ∉ Lset := by
  intro hWL
  have hs := sum_nP hL Lset c hc
  rw [hx, mul_zero] at hs
  have hs' : ∑ P : ℙ F (L × L), nP Lset P = 0 := by exact_mod_cast hs
  obtain ⟨P, hP⟩ : ∃ P, P ∈ ptsOn W := by
    have := card_ptsOn_line W hW
    exact Finset.card_pos.mp (by omega)
  have h0 := (Finset.sum_eq_zero_iff.mp hs') P (mem_univ _)
  rw [nP, Finset.card_eq_zero] at h0
  have : W ∈ (linesThroughIn ⊤ P).filter (· ∈ Lset) := by
    rw [mem_filter, mem_linesThroughIn (by simp [mem_ptsOn])]
    exact ⟨⟨hW, hP, le_top⟩, hWL⟩
  rw [h0] at this; exact absurd this (Finset.notMem_empty _)

/-- **Theorem 1.2 for `C₀`, final form.**  A `C₀`-invariant Cameron–Liebler class that contains a
line and misses a line (`0 < x < q² + 1`) has parameter `x = (q² + 1)/2`. -/
theorem theorem12_C0_half (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hinv : C0Invariant e Lset)
    (hin : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∈ Lset)
    (hout : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) :
    ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 := by
  rcases theorem12_C0 hF hL e he Lset c hc hinv with h | h | h
  · obtain ⟨W, hW, hWL⟩ := hin
    exact absurd hWL (no_line_of_x_zero hL Lset c hc h W hW)
  · exact h
  · -- the complement has `x = 0`
    exfalso
    obtain ⟨W, hW, hWL⟩ := hout
    set c' : ℙ F (L × L) → ℚ := fun P => 1 / ((Fintype.card F : ℚ) + 1) - c P
    have hc' : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
        ∑ P ∈ ptsOn W, c' P = if W ∈ Lsetᶜ then 1 else 0 := by
      intro W hW
      simp only [c']
      rw [sum_sub_distrib, hc W hW, sum_const, card_ptsOn_line W hW, nsmul_eq_mul]
      have hq1 : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
      by_cases hm : W ∈ Lset
      · simp [hm]; field_simp; ring
      · simp [hm]; field_simp
    have hx' : ∑ P : ℙ F (L × L), c' P = 0 := by
      simp only [c']
      rw [sum_sub_distrib, h, sum_const, card_univ, nsmul_eq_mul,
        card_points_PG3 (finrank_K hL)]
      have hq1 : ((Fintype.card F : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    exact no_line_of_x_zero hL Lsetᶜ c' (fun W hW => (hc' W hW).trans (by congr)) hx' W hW hWL

end BD.FieldModel
