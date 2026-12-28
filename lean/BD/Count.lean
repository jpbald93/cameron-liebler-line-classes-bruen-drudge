import BD.C0

/-!
# The quadrics `Q_d` have `q² + 1` points and the Bruen–Drudge weights sum to `(q² + 1)/2`

In the field model, for `y ≠ 0` the norm equation `ν(x) = y` has `q² + 1` solutions
(`card_nu_fiber`), and `a : L → F` has fibres of size `q` (`sum_eta_a`).  Hence
* `card_quadric` — `|Q_d| = q² + 1`;
* `sum_eta_phiA` — `∑_P η(Φ_a(P)) = 0`;
* `bdWeight_total` — the weights `c = ½ 1_Q + ε/(2q) η ∘ Φ` of `BD^ε(Q_d)` sum to `(q² + 1)/2`,
  which by (P1) is the parameter of the class.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

local notation "ηF" => quadraticChar F
local notation "ηL" => quadraticChar L

/-- For `y ≠ 0` the norm equation `l² - e l'² = y` has `|L| + 1 = q² + 1` solutions. -/
theorem card_nu_fiber (hL2 : ringChar L ≠ 2) (e : L) (he : ¬ IsSquare e) (y : L) (hy : y ≠ 0) :
    ((univ.filter fun x : L × L => nu e x = y).card : ℤ) = Fintype.card L + 1 := by
  have he0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  have hηe : ηL e = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr he
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hfib : ∀ l' : L, ∑ l : L, (if nu e (l, l') = y then (1 : ℤ) else 0) = ηL (e * l' ^ 2 + y) + 1 := by
    intro l'
    have : ∀ l : L, (nu e (l, l') = y) ↔ l ^ 2 = e * l' ^ 2 + y := by
      intro l; simp only [nu]; constructor <;> intro h <;> linear_combination h
    simp_rw [this]
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one, card_sqrt hL2]
  simp_rw [hfib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hs : ∑ l' : L, ηL (e * l' ^ 2 + y) = 1 := by
    have h1 : ∀ l' : L, ηL (e * l' ^ 2 + y) = ηL e * ηL (l' ^ 2 - (-(y / e))) := by
      intro l'; rw [← map_mul]; congr 1; field_simp; ring
    simp_rw [h1, ← mul_sum]
    rw [sum_eta_sq_sub hL2 _ (neg_ne_zero.mpr (div_ne_zero hy he0)), hηe]; ring
  rw [hs]; ring

/-- A basis adapted to `ker a`: every `y ∈ L` is uniquely `c z0 + t z1` with `a y = t`. -/
theorem param_L (hL : Fintype.card L = Fintype.card F ^ 2) (a : L →ₗ[F] F) (ha : a ≠ 0) :
    ∃ z0 z1 : L, Function.Bijective (fun p : F × F => p.1 • z0 + p.2 • z1) ∧
      ∀ p : F × F, a (p.1 • z0 + p.2 • z1) = p.2 := by
  obtain ⟨z0, hz0, haz0, -⟩ := ker_one_dim hL a ha
  have : ∃ z1 : L, a z1 = 1 := by
    by_contra hcon; push_neg at hcon
    apply ha; ext y
    by_contra hy
    have hy' : a y ≠ 0 := by simpa using hy
    apply hcon ((a y)⁻¹ • y)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy']
  obtain ⟨z1, hz1⟩ := this
  have hval : ∀ p : F × F, a (p.1 • z0 + p.2 • z1) = p.2 := by
    intro p; simp [map_add, map_smul, haz0, hz1]
  refine ⟨z0, z1, ?_, hval⟩
  have hinj : Function.Injective (fun p : F × F => p.1 • z0 + p.2 • z1) := by
    intro p p' h
    have h2 : p.2 = p'.2 := by rw [← hval p, ← hval p']; exact congrArg a h
    have h1 : (p.1 - p'.1) • z0 = 0 := by
      simp only at h; rw [h2] at h; rw [sub_smul]; exact sub_eq_zero.mpr (add_right_cancel h)
    have : p.1 - p'.1 = 0 := (smul_eq_zero.mp h1).resolve_right hz0
    exact Prod.ext (sub_eq_zero.mp this) h2
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by rw [Fintype.card_prod, hL, sq]⟩

theorem sum_eta_a (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (a : L →ₗ[F] F)
    (ha : a ≠ 0) : ∑ y : L, ηF (a y) = 0 := by
  obtain ⟨z0, z1, hbij, hval⟩ := param_L hL a ha
  rw [← Fintype.sum_bijective _ hbij (fun p => ηF (a (p.1 • z0 + p.2 • z1))) _ (fun _ => rfl)]
  simp_rw [hval]
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun _ _ => quadraticChar_sum_zero hF

theorem card_ker_nonzero (hL : Fintype.card L = Fintype.card F ^ 2) (a : L →ₗ[F] F) (ha : a ≠ 0) :
    ((univ.filter fun y : L => y ≠ 0 ∧ a y = 0).card : ℤ) = Fintype.card F - 1 := by
  obtain ⟨z0, z1, hbij, hval⟩ := param_L hL a ha
  rw [Finset.card_filter]; push_cast
  rw [← Fintype.sum_bijective _ hbij
    (fun p => if (p.1 • z0 + p.2 • z1 ≠ 0 ∧ a (p.1 • z0 + p.2 • z1) = 0) then (1 : ℤ) else 0) _
    (fun _ => rfl)]
  simp_rw [hval]
  rw [Fintype.sum_prod_type]
  have hz : ∀ c : F, (c • z0 + (0 : F) • z1 ≠ 0) ↔ c ≠ 0 := by
    intro c
    have := hbij.1 (a₁ := (c, 0)) (a₂ := (0, 0))
    constructor
    · intro h hc; apply h; simp [hc]
    · intro hc h; exact hc (congrArg Prod.fst (this (by simpa using h)))
  have : ∀ c : F, ∑ t : F, (if (c • z0 + t • z1 ≠ 0 ∧ t = 0) then (1 : ℤ) else 0)
      = if c ≠ 0 then 1 else 0 := by
    intro c
    rw [Finset.sum_eq_single (0 : F)]
    · simp only [and_true]; rw [if_congr (hz c) rfl rfl]
    · intro t _ ht; simp [ht]
    · simp
  simp_rw [this]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun c : F => c ≠ 0) = univ.erase 0 := by ext; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]; ring

/-- Summing a function of `ν` over `K`. -/
theorem sum_comp_nu {R : Type*} [AddCommMonoid R] (e : L) (f : L → R) :
    ∑ x : L × L, f (nu e x) = ∑ y : L, (univ.filter fun x : L × L => nu e x = y).card • f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := nu e) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const]

open Classical in
theorem ptsOn_top : ptsOn (⊤ : Submodule F (L × L)) = univ := by
  ext P; simp [mem_ptsOn]

open Classical in
/-- **`|Q_d| = q² + 1`.** -/
theorem card_quadric (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) :
    ((univ.filter fun P : ℙ F (L × L) => phiA e a P.rep = 0).card : ℤ)
      = Fintype.card F ^ 2 + 1 := by
  simp_rw [phiA_apply]
  have hL2 := ringChar_L_ne_two hF hL
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h1 := sum_ptsOn (R := ℤ) (⊤ : Submodule F (L × L))
    (fun v => if phiA e a v = 0 then 1 else 0) (by
      intro u v; simp only; rw [phi_unit_smul]; simp [u.ne_zero])
  rw [sum_sub_nonzero, ptsOn_top] at h1
  simp only [Submodule.mem_top, filter_true, map_zero, if_true] at h1
  simp_rw [phiA_apply] at h1
  rw [sum_comp_nu e (fun y => if a y = 0 then (1 : ℤ) else 0)] at h1
  -- split off `y = 0`
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : L))] at h1
  have h0 : (univ.filter fun x : L × L => nu e x = 0).card = 1 := by
    rw [card_eq_one]; refine ⟨0, ?_⟩; ext x; simp [nu_eq_zero_iff e he]
  have hrest : ∑ y ∈ univ.erase (0 : L), (univ.filter fun x : L × L => nu e x = y).card •
      (if a y = 0 then (1 : ℤ) else 0)
      = ∑ y ∈ univ.erase (0 : L), ((Fintype.card L : ℤ) + 1) * (if a y = 0 then 1 else 0) := by
    apply sum_congr rfl; intro y hy
    rw [nsmul_eq_mul, card_nu_fiber hL2 e he y (ne_of_mem_erase hy)]
  rw [hrest, ← mul_sum, h0] at h1
  have hk : ∑ y ∈ univ.erase (0 : L), (if a y = 0 then (1 : ℤ) else 0) = Fintype.card F - 1 := by
    have hset : (univ.erase (0 : L)).filter (fun y => a y = 0)
        = univ.filter (fun y : L => y ≠ 0 ∧ a y = 0) := by ext y; simp [Finset.mem_erase]
    rw [Finset.sum_boole, hset, card_ker_nonzero hL a ha]
  rw [hk, hL] at h1
  simp only [map_zero, if_true, one_smul] at h1
  have : ((Fintype.card F : ℤ) - 1) * ((univ.filter fun P : ℙ F (L × L) => a (nu e P.rep) = 0).card)
      = ((Fintype.card F : ℤ) - 1) * (Fintype.card F ^ 2 + 1) := by
    rw [Finset.card_filter]; push_cast; rw [← h1]; push_cast; ring
  exact mul_left_cancel₀ (by linarith) this

/-- **`∑_P η(Φ_a(P)) = 0`.** -/
theorem sum_eta_phiA (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) :
    ∑ P : ℙ F (L × L), ηF (phiA e a P.rep) = 0 := by
  classical
  simp_rw [phiA_apply]
  have hL2 := ringChar_L_ne_two hF hL
  have hq : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h1 := sum_ptsOn (R := ℤ) (⊤ : Submodule F (L × L)) (fun v => ηF (phiA e a v))
    (fun u v => eta_phi_unit_smul _ u v)
  rw [sum_sub_nonzero, ptsOn_top] at h1
  simp only [Submodule.mem_top, filter_true, QuadraticMap.map_zero, quadraticChar_zero,
    sub_zero] at h1
  simp_rw [phiA_apply] at h1
  rw [sum_comp_nu e (fun y => ηF (a y))] at h1
  have hall : ∑ y : L, (univ.filter fun x : L × L => nu e x = y).card • ηF (a y)
      = ((Fintype.card L : ℤ) + 1) * ∑ y : L, ηF (a y) := by
    rw [mul_sum]; apply sum_congr rfl; intro y _
    by_cases hy : y = 0
    · simp [hy]
    · rw [nsmul_eq_mul, card_nu_fiber hL2 e he y hy]
  rw [hall, sum_eta_a hF hL a ha, mul_zero] at h1
  have : ((Fintype.card F : ℤ) - 1) * ∑ P : ℙ F (L × L), ηF (a (nu e P.rep))
      = ((Fintype.card F : ℤ) - 1) * 0 := by rw [← h1]; ring
  exact mul_left_cancel₀ (by linarith) this

/-- **The weights of `BD^ε(Q_d)` sum to `(q² + 1)/2`** (the parameter, by (P1)). -/
theorem bdWeight_total (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) :
    ∑ P : ℙ F (L × L), bdWeight (phiA e a) ε P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 := by
  classical
  have hQ := card_quadric hF hL e he a ha
  have hS := sum_eta_phiA hF hL e he a ha
  simp only [bdWeight, sum_add_distrib, ← mul_sum]
  have hS' : ∑ P : ℙ F (L × L), (ηF (phiA e a P.rep) : ℚ) = 0 := by exact_mod_cast hS
  rw [hS', mul_zero, add_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  have hQ' : (((univ.filter fun P : ℙ F (L × L) => phiA e a P.rep = 0).card : ℤ) : ℚ)
      = ((Fintype.card F ^ 2 + 1 : ℤ) : ℚ) := by rw [hQ]
  push_cast at hQ'
  rw [hQ']; ring

end BD.FieldModel
