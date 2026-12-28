import BD.FieldModel
import BD.Similitude

/-!
# The group `C₀` stabilises the Bruen–Drudge classes of the field model

`C` is the image in `PGL(4,q)` of the multiplications `x ↦ b x` of `K` with `ν(b) ∈ F*`, and
`C₀` that of those with `ν(b) ∈ (F*)²` (§4).  Multiplication by `b` is `F`-linear
(`mulKEquiv`) and multiplies `Φ_a = a ∘ ν` by `ν(b)` (`phiA_mulK`), so for `ν(b) = μ²` it is a
similitude with square multiplier; hence (`bd_classes_C0`) **the `4(q+1)` sets `BD^±(Q_d)`,
`Ext(Q_d) ∪ T^∓(Q_d)` are `C₀`-invariant Cameron–Liebler line classes** — the classes that
Theorem 1.1 asserts are the only ones.
-/

open Finset
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BD.FieldModel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- Multiplication by `b` as an `F`-linear map of `K = L × L`. -/
def mulKLin (e : L) (b : L × L) : (L × L) →ₗ[F] (L × L) where
  toFun := mulK e b
  map_add' x y := by ext <;> simp only [mulK, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp only [mulK, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;>
      simp only [Algebra.smul_def] <;> ring

/-- The inverse of `b`: `b̄ / ν(b)`. -/
noncomputable def invK (e : L) (b : L × L) : L × L := (b.1 / nu e b, -b.2 / nu e b)

theorem mulK_invK (e : L) (b x : L × L) (hb : nu e b ≠ 0) : mulK e b (mulK e (invK e b) x) = x := by
  have hb' : b.1 ^ 2 - e * b.2 ^ 2 ≠ 0 := hb
  ext <;> simp only [mulK, invK, nu] <;> field_simp <;> ring

theorem invK_mulK (e : L) (b x : L × L) (hb : nu e b ≠ 0) : mulK e (invK e b) (mulK e b x) = x := by
  have hb' : b.1 ^ 2 - e * b.2 ^ 2 ≠ 0 := hb
  ext <;> simp only [mulK, invK, nu] <;> field_simp <;> ring

/-- Multiplication by `b`, `ν(b) ≠ 0`, as a linear automorphism of `K` over `F`. -/
noncomputable def mulKEquiv (e : L) (b : L × L) (hb : nu e b ≠ 0) : (L × L) ≃ₗ[F] (L × L) :=
  LinearEquiv.ofLinear (mulKLin e b) (mulKLin e (invK e b))
    (LinearMap.ext fun x => mulK_invK e b x hb) (LinearMap.ext fun x => invK_mulK e b x hb)

theorem mulKEquiv_apply (e : L) (b : L × L) (hb : nu e b ≠ 0) (x : L × L) :
    mulKEquiv (F := F) e b hb x = mulK e b x := rfl

theorem phiA_mulK (e : L) (a : L →ₗ[F] F) (b x : L × L) (μ : F)
    (hb : nu e b = algebraMap F L (μ ^ 2)) : phiA e a (mulK e b x) = μ ^ 2 * phiA e a x := by
  rw [phiA_apply, phiA_apply, nu_mulK, hb, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Elements of `C₀` are similitudes of every `Φ_a` with square multiplier. -/
theorem isSqSimilitude_mulK (e : L) (a : L →ₗ[F] F) (b : L × L) (μ : F) (hμ : μ ≠ 0)
    (hb : nu e b = algebraMap F L (μ ^ 2)) (hb0 : nu e b ≠ 0) :
    IsSqSimilitude (Φ := phiA e a) (mulKEquiv e b hb0) :=
  ⟨μ, hμ, fun x => by rw [mulKEquiv_apply, phiA_mulK e a b x μ hb]⟩

/-- **The Bruen–Drudge classes and their complements are `C₀`-invariant Cameron–Liebler line
classes**: for every non-zero `F`-linear form `a` on `L` (a direction `d = ker a`) and `ε = ±1`,
the sets `BD^ε(Q_d)` and `Ext(Q_d) ∪ T^{-ε}(Q_d)` are Cameron–Liebler line classes of `PG(3,q)`,
and multiplication by any `b ∈ K` with `ν(b) = μ²`, `μ ∈ F*`, maps each of them onto itself. -/
theorem bd_classes_C0 (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2) (e : L)
    (he : ¬ IsSquare e) (a : L →ₗ[F] F) (ha : a ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsCLClass (bdSet (phiA e a) ε) ∧ IsCLClass (bdComplSet (phiA e a) ε) ∧
      ∀ (b : L × L) (μ : F) (hμ : μ ≠ 0) (hb : nu e b = algebraMap F L (μ ^ 2)),
        ∀ W : Submodule F (L × L),
          (W.map ((mulKEquiv e b (by rw [hb]; simpa using hμ) : (L × L) ≃ₗ[F] (L × L)) :
              (L × L) →ₗ[F] (L × L)) ∈ bdSet (phiA e a) ε ↔ W ∈ bdSet (phiA e a) ε) ∧
          (W.map ((mulKEquiv e b (by rw [hb]; simpa using hμ) : (L × L) ≃ₗ[F] (L × L)) :
              (L × L) →ₗ[F] (L × L)) ∈ bdComplSet (phiA e a) ε ↔ W ∈ bdComplSet (phiA e a) ε) := by
  refine ⟨(bd_field_isCLClass hF hL e he a ha ε hε).1, (bd_field_isCLClass hF hL e he a ha ε hε).2,
    fun b μ hμ hb W => ⟨?_, ?_⟩⟩
  · exact bdSet_map_iff (isSqSimilitude_mulK e a b μ hμ hb _) ε W
  · exact bdComplSet_map_iff (isSqSimilitude_mulK e a b μ hμ hb _) ε W

end BD.FieldModel
