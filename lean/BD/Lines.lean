import BD.Theorem14

/-!
# The lines `b · m(l, l')` of Lemma 4.2 and the pairing `α ↦ a₀ α`

For `l ≠ 0`, `l'` and `b ∈ K*` the line `lineW = b · m(l,l')` is the image of
`α ↦ b · (α l, α^q l')` (`m0`); by (3) its vector with parameter `α` has
`ν = ν(b) (l² α² − e l'² α^{2q})` (`nu_lineVec`).  The map `τ = b ∘ diag(a₀, a₀^q) ∘ b⁻¹` (`tauE`)
is an `F`-linear automorphism of `K` with `ν(τ v) = η₀ ν(v)`, `τ² = η₀`, and it maps the line onto
itself (`tauE_map_lineW`): it is the pairing of Lemma 4.2(ii).
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- The Frobenius `α ↦ α^q` of `L/F`, as an `F`-linear map. -/
noncomputable def frobL : L →ₗ[F] L := (FiniteField.frobeniusAlgHom F L).toLinearMap

theorem frobL_apply (α : L) : frobL (F := F) α = α ^ Fintype.card F := rfl

theorem pow_q_pow_q (hL : Fintype.card L = Fintype.card F ^ 2) (α : L) :
    (α ^ Fintype.card F) ^ Fintype.card F = α := by
  rw [← pow_mul, ← sq, ← hL, FiniteField.pow_card]

theorem algebraMap_pow_q (f : F) : (algebraMap F L f) ^ Fintype.card F = algebraMap F L f := by
  rw [← map_pow, FiniteField.pow_card]

theorem a0q_sq (η0 : F) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0) :
    (a0 ^ Fintype.card F) ^ 2 = algebraMap F L η0 := by
  rw [← pow_mul, mul_comm, pow_mul, sq, ha0, algebraMap_pow_q]

/-- `α ↦ (α l, α^q l')`. -/
noncomputable def m0 (l l' : L) : L →ₗ[F] L × L :=
  (LinearMap.mulRight F l).prod ((LinearMap.mulRight F l').comp frobL)

theorem m0_apply (l l' α : L) : m0 (F := F) l l' α = (α * l, α ^ Fintype.card F * l') := rfl

theorem m0_injective (l l' : L) (hl : l ≠ 0) : Function.Injective (m0 (F := F) l l') := by
  intro α β h
  have := congrArg Prod.fst h
  simp only [m0_apply] at this
  exact mul_right_cancel₀ hl this

/-- The line `b · m(l,l')`. -/
noncomputable def lineW (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (l l' : L) : Submodule F (L × L) :=
  (LinearMap.range (m0 (F := F) l l')).map ((mulKEquiv e b hb0 : (L × L) ≃ₗ[F] (L × L)) :
    (L × L) →ₗ[F] (L × L))

/-- The vector of `lineW` with parameter `α`. -/
noncomputable def lineVec (e : L) (b : L × L) (l l' α : L) : L × L :=
  mulK e b ((α * l, α ^ Fintype.card F * l') : L × L)

theorem mem_lineW (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (l l' : L) (v : L × L) :
    v ∈ lineW (F := F) e b hb0 l l' ↔ ∃ α : L, lineVec (F := F) e b l l' α = v := by
  simp only [lineW, Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, mulKEquiv_apply,
    lineVec]
  constructor
  · rintro ⟨w, ⟨α, rfl⟩, rfl⟩; exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩; exact ⟨_, ⟨α, rfl⟩, rfl⟩

theorem lineVec_injective (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (l l' : L) (hl : l ≠ 0) :
    Function.Injective (lineVec (F := F) e b l l') := by
  intro α β h
  have h' : mulKEquiv (F := F) e b hb0 (m0 (F := F) l l' α) = mulKEquiv (F := F) e b hb0 (m0 (F := F) l l' β) := h
  exact m0_injective l l' hl ((mulKEquiv e b hb0).injective h')

theorem lineVec_eq_zero_iff (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (l l' : L)
    (hl : l ≠ 0) (α : L) : lineVec (F := F) e b l l' α = 0 ↔ α = 0 := by
  constructor
  · intro h
    apply lineVec_injective (F := F) e b hb0 l l' hl
    rw [h]; simp [lineVec, mulK, zero_pow Fintype.card_ne_zero]; rfl
  · rintro rfl; simp [lineVec, mulK, zero_pow Fintype.card_ne_zero]

theorem nu_lineVec (e : L) (b : L × L) (l l' α : L) :
    nu e (lineVec (F := F) e b l l' α)
      = nu e b * (l ^ 2 * α ^ 2 + (-e * l' ^ 2) * (α ^ Fintype.card F) ^ 2) := by
  rw [lineVec, nu_mulK]; simp only [nu]; ring

theorem finrank_lineW (hL : Fintype.card L = Fintype.card F ^ 2) (e : L) (b : L × L)
    (hb0 : nu e b ≠ 0) (l l' : L) (hl : l ≠ 0) :
    Module.finrank F (lineW (F := F) e b hb0 l l') = 2 := by
  rw [lineW, finrank_map_eq, LinearMap.finrank_range_of_inj (m0_injective l l' hl), card_L_eq hL]

/-- `diag(a₀, a₀^q)`. -/
noncomputable def Dlin (a0 : L) : (L × L) →ₗ[F] (L × L) :=
  (LinearMap.mulLeft F a0).prodMap (LinearMap.mulLeft F (a0 ^ Fintype.card F))

theorem Dlin_apply (a0 : L) (v : L × L) :
    Dlin (F := F) a0 v = (a0 * v.1, a0 ^ Fintype.card F * v.2) := rfl

/-- `τ = b ∘ diag(a₀, a₀^q) ∘ b⁻¹` as a linear map. -/
noncomputable def tauLin (e : L) (b : L × L) (a0 : L) : (L × L) →ₗ[F] (L × L) :=
  (mulKLin e b).comp ((Dlin a0).comp (mulKLin e (invK e b)))

theorem tauLin_apply (e : L) (b : L × L) (a0 : L) (v : L × L) :
    tauLin (F := F) e b a0 v = mulK e b (Dlin (F := F) a0 (mulK e (invK e b) v)) := rfl

theorem Dlin_Dlin (η0 : F) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0) (v : L × L) :
    Dlin (F := F) a0 (Dlin (F := F) a0 v) = η0 • v := by
  have h2 := a0q_sq η0 a0 ha0
  simp only [Dlin_apply]
  ext
  · simp only [Prod.smul_fst]; rw [Algebra.smul_def, ← ha0]; ring
  · simp only [Prod.smul_snd]; rw [Algebra.smul_def, ← h2]; ring

theorem mulK_smul (e : L) (b : L × L) (f : F) (v : L × L) :
    mulK e b (f • v) = f • mulK e b v := (mulKLin (F := F) e b).map_smul f v

theorem tauLin_tauLin (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (v : L × L) :
    tauLin (F := F) e b a0 (tauLin (F := F) e b a0 v) = η0 • v := by
  simp only [tauLin_apply]
  rw [invK_mulK e b _ hb0, Dlin_Dlin η0 a0 ha0, mulK_smul, mulK_invK e b v hb0]

/-- `τ` as a linear automorphism (`τ⁻¹ = η₀⁻¹ τ`). -/
noncomputable def tauE (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) : (L × L) ≃ₗ[F] (L × L) :=
  LinearEquiv.ofLinear (tauLin e b a0) (η0⁻¹ • tauLin e b a0)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul,
        tauLin_tauLin e b hb0 η0 a0 ha0, smul_smul, inv_mul_cancel₀ hη00, one_smul, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply,
        tauLin_tauLin e b hb0 η0 a0 ha0, smul_smul, inv_mul_cancel₀ hη00, one_smul, LinearMap.id_apply])

theorem tauE_apply (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (v : L × L) :
    tauE e b hb0 η0 hη00 a0 ha0 v = tauLin (F := F) e b a0 v := rfl

theorem tauE_tauE (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (v : L × L) :
    tauE e b hb0 η0 hη00 a0 ha0 (tauE e b hb0 η0 hη00 a0 ha0 v) = η0 • v :=
  tauLin_tauLin e b hb0 η0 a0 ha0 v

theorem nu_tauE (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (v : L × L) :
    nu e (tauE e b hb0 η0 hη00 a0 ha0 v) = algebraMap F L η0 * nu e v := by
  have h2 := a0q_sq η0 a0 ha0
  rw [tauE_apply, tauLin_apply, nu_mulK]
  have hD : ∀ w : L × L, nu e (Dlin (F := F) a0 w) = algebraMap F L η0 * nu e w := by
    intro w
    have h3 : (a0 ^ Fintype.card F) ^ 2 = a0 * a0 := h2.trans ha0.symm
    simp only [Dlin_apply, nu]; rw [← ha0]; linear_combination (-e * w.2 ^ 2) * h3
  rw [hD, nu_mulK, nu_invK e b hb0]
  field_simp

theorem tauE_lineVec (e : L) (b : L × L) (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L)
    (ha0 : a0 * a0 = algebraMap F L η0) (l l' α : L) :
    tauE e b hb0 η0 hη00 a0 ha0 (lineVec (F := F) e b l l' α) = lineVec (F := F) e b l l' (a0 * α) := by
  rw [tauE_apply, tauLin_apply, lineVec, invK_mulK e b _ hb0, Dlin_apply, lineVec]
  congr 1; ext <;> simp only [mul_pow] <;> ring

theorem tauE_map_lineW (e : L) (b : L × L)
    (hb0 : nu e b ≠ 0) (η0 : F) (hη00 : η0 ≠ 0) (a0 : L) (ha0 : a0 * a0 = algebraMap F L η0)
    (l l' : L) :
    (lineW (F := F) e b hb0 l l').map
      ((tauE e b hb0 η0 hη00 a0 ha0 : (L × L) ≃ₗ[F] (L × L)) : (L × L) →ₗ[F] (L × L))
      = lineW e b hb0 l l' := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨w, hw, rfl⟩
    obtain ⟨α, rfl⟩ := (mem_lineW e b hb0 l l' w).mp hw
    rw [mem_lineW]
    exact ⟨a0 * α, (tauE_lineVec e b hb0 η0 hη00 a0 ha0 l l' α).symm⟩
  · rw [finrank_map_eq]

open Classical in
/-- Sums over the non-zero vectors of `lineW` are sums over the parameters `α ≠ 0`. -/
theorem sum_lineW {M : Type*} [AddCommMonoid M] (e : L) (b : L × L)
    (hb0 : nu e b ≠ 0) (l l' : L) (hl : l ≠ 0) (g : L × L → M) :
    ∑ v ∈ univ.filter (fun v : L × L => v ≠ 0 ∧ v ∈ lineW (F := F) e b hb0 l l'), g v
      = ∑ α ∈ univ.filter (fun α : L => α ≠ 0), g (lineVec (F := F) e b l l' α) := by
  symm
  refine Finset.sum_nbij (lineVec (F := F) e b l l') ?_ ?_ ?_ ?_
  · intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα ⊢
    exact ⟨(lineVec_eq_zero_iff e b hb0 l l' hl α).not.mpr hα, (mem_lineW e b hb0 l l' _).mpr ⟨α, rfl⟩⟩
  · intro α _ β _ h; exact lineVec_injective e b hb0 l l' hl h
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv
    obtain ⟨α, rfl⟩ := (mem_lineW e b hb0 l l' v).mp hv.2
    refine ⟨α, ?_, rfl⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rintro rfl; exact hv.1 ((lineVec_eq_zero_iff e b hb0 l l' hl 0).mpr rfl)
  · intro α _; rfl

end BD.FieldModel
