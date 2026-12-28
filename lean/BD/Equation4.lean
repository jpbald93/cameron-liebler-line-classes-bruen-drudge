import BD.Theorem11

/-!
# Equation (4): the line equations of a `C₀`-invariant class on the transversals `ℓ(s,t)`

Let `L` be a Cameron–Liebler line class of `PG(3,q)` (field model) that is invariant under `C₀`,
with weights `c`.
* `weight_const_on_rays` — by (P1) (`clWeight_invariant`) and `C0_orbit_iff`, `c` is constant on
  rays: `c⟨v⟩ = c⟨w⟩` whenever `ν(w) = μ² ν(v)`, `μ ∈ F*`;
* `nu_transversal` — the point `⟨l + λ ω l'⟩` of `ℓ(s,t)` lies on the ray of `s + λ² t`,
  `s = l²`, `t = -e l'²` (Lemma 4.1);
* `equation4` — **equation (4), point form**: for `l, l' ≠ 0` and the line
  `ℓ = ⟨l⟩⟨ω l'⟩` joining a point of `a = PG(L)` to a point of `a' = PG(ωL)`,
  `c⟨l⟩ + c⟨ωl'⟩ + ∑_{λ ∈ F*} c⟨l + λ ω l'⟩ = χ_L(ℓ)`, where the summands for `±λ` are equal and
  depend only on the ray `[s + λ² t]`.  With `u = q c` this is `u(s) + u(t) + 2 ∑_{μ ∈ (F*)²}
  u(s + μ t) = q χ(s,t)`.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

open Classical

/-- `C₀`-invariance of a set of lines. -/
def C0Invariant (e : L) (Lset : Set (Submodule F (L × L))) : Prop :=
  ∀ (b : L × L) (μ : F) (hμ : μ ≠ 0) (hb : nu e b = algebraMap F L (μ ^ 2)) (W : Submodule F (L × L)),
    W.map ((mulKEquiv e b (by rw [hb]; simpa using hμ) : (L × L) ≃ₗ[F] (L × L)) :
      (L × L) →ₗ[F] (L × L)) ∈ Lset ↔ W ∈ Lset

/-- **The weights of a `C₀`-invariant class are constant on rays.** -/
theorem weight_const_on_rays (hL : Fintype.card L = Fintype.card F ^ 2) (e : L) (he : ¬ IsSquare e)
    (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hinv : C0Invariant e Lset) (v w : L × L) (hv : v ≠ 0) (hw : w ≠ 0)
    (hray : ∃ μ : F, μ ≠ 0 ∧ nu e w = algebraMap F L (μ ^ 2) * nu e v) :
    c (Projectivization.mk F v hv) = c (Projectivization.mk F w hw) := by
  obtain ⟨b, hb0, ⟨s, ⟨μ, hμ, rfl⟩, hbs⟩, hmap⟩ := (C0_orbit_iff e he v w hv hw).mpr hray
  have := clWeight_invariant (many_points hL) Lset c hc (mulKEquiv e b hb0)
    (fun W => hinv b μ hμ hbs W) (Projectivization.mk F v hv)
  rw [hmap] at this
  exact this.symm

/-- Lemma 4.1: `ν(l + λ ω l') = s + λ² t` with `s = l²`, `t = -e l'²`. -/
theorem nu_transversal (e l l' : L) (lam : F) :
    nu e (l, algebraMap F L lam * l') = l ^ 2 + algebraMap F L (lam ^ 2) * (-e * l' ^ 2) := by
  simp only [nu, map_pow]; ring

/-- The projective point of a vector, `0` sent to a junk value through `g`. -/
noncomputable def ptVal (c : ℙ F (L × L) → ℚ) (v : L × L) : ℚ :=
  if h : v = 0 then 0 else c (Projectivization.mk F v h)

theorem ptVal_smul (c : ℙ F (L × L) → ℚ) (x : F) (hx : x ≠ 0) (v : L × L) :
    ptVal c (x • v) = ptVal c v := by
  by_cases hv : v = 0
  · simp [ptVal, hv]
  · have hxv : x • v ≠ 0 := smul_ne_zero hx hv
    simp only [ptVal, hv, hxv, dif_neg, not_false_eq_true]
    congr 1
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 x hx, rfl⟩

/-- **Equation (4), point form.** -/
theorem equation4 (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (l l' : L) (hl : l ≠ 0) (hl' : l' ≠ 0) :
    ptVal c (l, 0) + ptVal c (0, l') + ∑ lam ∈ univ.erase (0 : F), ptVal c (l, algebraMap F L lam * l')
      = if Submodule.span F (Set.range ![((l, 0) : L × L), (0, l')]) ∈ Lset then 1 else 0 := by
  set v0 : L × L := (l, 0)
  set v1 : L × L := (0, l')
  have hli : LinearIndependent F ![v0, v1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg Prod.fst hst
    have h2 := congrArg Prod.snd hst
    simp only [v0, v1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
      add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact ⟨(smul_eq_zero.mp h1).resolve_right hl, (smul_eq_zero.mp h2).resolve_right hl'⟩
  set W := Submodule.span F (Set.range ![v0, v1])
  have hW : Module.finrank F W = 2 := by rw [finrank_span_eq_card hli]; simp
  set b := Module.Basis.span hli
  have hb0 : (b 0 : L × L) = v0 := Module.Basis.span_apply hli 0
  have hb1 : (b 1 : L × L) = v1 := Module.Basis.span_apply hli 1
  rw [← hc W hW]
  have hq : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by linarith
  apply mul_left_cancel₀ hq1
  -- `(q - 1) ∑_{P ∈ ℓ} c P = ∑_{v ∈ ℓ, v ≠ 0} c⟨v⟩` in coordinates
  have h1 := sum_ptsOn (R := ℚ) W (ptVal c) (fun a v => ptVal_smul c a a.ne_zero v)
  have hrep : ∀ P : ℙ F (L × L), ptVal c P.rep = c P := by
    intro P; simp [ptVal, P.rep_nonzero, Projectivization.mk_rep]
  simp_rw [hrep] at h1
  have h0 : ptVal c (0 : L × L) = 0 := by simp [ptVal]
  rw [← h1, sum_sub_nonzero, sum_line_coords W b, h0, sub_zero, hb0, hb1]
  rw [← Finset.add_sum_erase (s := univ) (f := fun x : F => ∑ y : F, ptVal c (x • v0 + y • v1))
    (mem_univ (0 : F))]
  simp only [zero_smul, zero_add]
  -- the `x = 0` column
  have hcol0 : ∑ y : F, ptVal c (y • v1) = ((Fintype.card F : ℚ) - 1) * ptVal c v1 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
    simp only [zero_smul]
    have : ∀ y ∈ univ.erase (0 : F), ptVal c (y • v1) = ptVal c v1 :=
      fun y hy => ptVal_smul c y (ne_of_mem_erase hy) v1
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have h0 : ptVal c (0 : L × L) = 0 := by simp [ptVal]
    rw [h0]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [Nat.cast_sub this]; ring
  -- the columns `x ≠ 0`
  have hcol : ∀ x ∈ univ.erase (0 : F), ∑ y : F, ptVal c (x • v0 + y • v1)
      = ptVal c v0 + ∑ lam ∈ univ.erase (0 : F), ptVal c (l, algebraMap F L lam * l') := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_mem_erase hx
    have : ∀ y : F, ptVal c (x • v0 + y • v1) = ptVal c (l, algebraMap F L (y / x) * l') := by
      intro y
      have e : x • v0 + y • v1 = x • ((l, algebraMap F L (y / x) * l') : L × L) := by
        ext
        · simp [v0, v1, Algebra.smul_def]
        · simp only [v0, v1, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
          simp only [Algebra.smul_def, map_div₀]
          have : algebraMap F L x ≠ 0 := by simpa using hx0
          field_simp
      rw [e, ptVal_smul c x hx0]
    simp_rw [this]
    rw [Fintype.sum_bijective (fun y : F => y / x)
      ⟨fun y1 y2 h => by simpa [hx0] using h, fun lam => ⟨lam * x, by field_simp⟩⟩
      (fun y => ptVal c (l, algebraMap F L (y / x) * l')) (fun lam => ptVal c (l, algebraMap F L lam * l'))
      (fun _ => rfl)]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
    simp [v0]
  rw [sum_congr rfl hcol, hcol0, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
  have : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]
  simp only [v0, v1]
  ring

/-- In equation (4) the summands for `λ` and `-λ` are equal (same ray `[s + λ² t]`), and in general
`c⟨l + λ ω l'⟩` depends only on the ray of `s + λ² t`. -/
theorem equation4_symm (hL : Fintype.card L = Fintype.card F ^ 2) (e : L) (he : ¬ IsSquare e)
    (Lset : Set (Submodule F (L × L))) (c : ℙ F (L × L) → ℚ)
    (hc : ∀ W : Submodule F (L × L), Module.finrank F W = 2 →
      ∑ P ∈ ptsOn W, c P = if W ∈ Lset then 1 else 0)
    (hinv : C0Invariant e Lset) (l l' : L) (hl : l ≠ 0) (lam : F) :
    ptVal c (l, algebraMap F L lam * l') = ptVal c (l, algebraMap F L (-lam) * l') := by
  have h1 : ((l, algebraMap F L lam * l') : L × L) ≠ 0 := by
    intro h; exact hl (congrArg Prod.fst h)
  have h2 : ((l, algebraMap F L (-lam) * l') : L × L) ≠ 0 := by
    intro h; exact hl (congrArg Prod.fst h)
  simp only [ptVal, h1, h2, dif_neg, not_false_eq_true]
  apply weight_const_on_rays hL e he Lset c hc hinv
  exact ⟨1, one_ne_zero, by rw [nu_transversal, nu_transversal]; simp⟩

end BD.FieldModel
