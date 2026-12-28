```lean
import Mathlib

open scoped Classical

noncomputable section

/-- `c` is the weight function of the line set `𝓛` (points = `Projectivization F K`,
lines = 2-dimensional `F`-subspaces of `K`). -/
def BlindIsWeight (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F]
    (c : Projectivization F K → ℚ) (𝓛 : Set (Submodule F K)) : Prop :=
  ∀ ℓ : Submodule F K, Module.finrank F ℓ = 2 →
    (∑ᶠ P : Projectivization F K, (if P.submodule ≤ ℓ then c P else 0))
      = if ℓ ∈ 𝓛 then 1 else 0

/-- Cameron–Liebler line class with parameter `x`. -/
def BlindIsCL (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F]
    (𝓛 : Set (Submodule F K)) (x : ℕ) : Prop :=
  (∀ ℓ ∈ 𝓛, Module.finrank F ℓ = 2) ∧
  (∃ c : Projectivization F K → ℚ, BlindIsWeight F L K c 𝓛) ∧
  Set.ncard 𝓛 = x * (Fintype.card F ^ 2 + Fintype.card F + 1)

/-- Image of a line set under multiplication by `b`. -/
def BlindMove (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F]
    (b : K) (𝓛 : Set (Submodule F K)) : Set (Submodule F K) :=
  (fun ℓ => Submodule.map (LinearMap.mulLeft F b) ℓ) '' 𝓛

/-- `b` induces an element of `C₀`: `ν(b)` is a non-zero square of `F`. -/
def BlindC0 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (b : K) : Prop :=
  ∃ f : F, f ≠ 0 ∧ Algebra.norm L b = algebraMap F L (f ^ 2)

/-- `𝓛` is stabilised by `C₀`. -/
def BlindStab (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) : Prop :=
  ∀ b : K, BlindC0 F L K b → BlindMove F L K b 𝓛 = 𝓛

/-- The form `Φ = a ∘ ν`. -/
def BlindPhi (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) (v : K) : F :=
  a (Algebra.norm L v)

/-- The quadric `Q_d`, where `d` is the kernel of the non-zero form `a`. -/
def BlindQuadric (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) : Set (Projectivization F K) :=
  {P | BlindPhi F L K a P.rep = 0}

def BlindQCount (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) (ℓ : Submodule F K) : ℕ :=
  Set.ncard {P : Projectivization F K | P.submodule ≤ ℓ ∧ P ∈ BlindQuadric F L K a}

def BlindSec (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ BlindQCount F L K a ℓ = 2}

def BlindTan (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ BlindQCount F L K a ℓ = 1}

def BlindExt (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ BlindQCount F L K a ℓ = 0}

/-- `T^ε(Q)`: tangent lines whose points off `Q` have `η(Φ) = ε`. -/
def BlindT (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (a : L →ₗ[F] F) (ε : ℤ) : Set (Submodule F K) :=
  {ℓ | ℓ ∈ BlindTan F L K a ∧
    ∀ P : Projectivization F K, P.submodule ≤ ℓ → P ∉ BlindQuadric F L K a →
      quadraticChar F (BlindPhi F L K a P.rep) = ε}

/-- `𝓛` is one of `BD^±(Q)`, `Ext(Q) ∪ T^±(Q)` with `Q ∈ 𝒬`. -/
def BlindIsBDType (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) : Prop :=
  ∃ (a : L →ₗ[F] F) (ε : ℤ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
    (𝓛 = BlindSec F L K a ∪ BlindT F L K a ε ∨ 𝓛 = BlindExt F L K a ∪ BlindT F L K a ε)

/-- Conclusions (a) and (b) of Theorem 1.4 for the form `a` and sign `ε`. -/
def BlindSpecial (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) (c : Projectivization F K → ℚ)
    (a0 : L) (a : L →ₗ[F] F) (ε : ℤ) : Prop :=
  (∀ (v : K) (hv : v ≠ 0) (hv' : algebraMap L K a0 * v ≠ 0),
      c (Projectivization.mk F v hv) - c (Projectivization.mk F (algebraMap L K a0 * v) hv')
        = (ε : ℚ) / (Fintype.card F : ℚ)
            * ((quadraticChar F (BlindPhi F L K a v) : ℤ) : ℚ)) ∧
  symmDiff 𝓛 (BlindMove F L K (algebraMap L K a0) 𝓛) = BlindTan F L K a ∧
  𝓛 ∩ BlindTan F L K a = BlindT F L K a ε ∧
  BlindMove F L K (algebraMap L K a0) 𝓛 ∩ BlindTan F L K a = BlindT F L K a (-ε)

/-- `z'` lies on the ray `[z]`. -/
def BlindSameRay (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (z z' : L) : Prop :=
  ∃ f : F, f ≠ 0 ∧ z' = algebraMap F L (f ^ 2) * z

/-- `z'` lies on the direction `⟨z⟩`. -/
def BlindSameDir (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (z z' : L) : Prop :=
  ∃ f : F, f ≠ 0 ∧ z' = algebraMap F L f * z

/-- Number of points of `ℓ` on the ray `[z]`. -/
def BlindRayCount (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ℓ : Submodule F K) (z : L) : ℕ :=
  Set.ncard {P : Projectivization F K |
    P.submodule ≤ ℓ ∧ BlindSameRay F L K z (Algebra.norm L P.rep)}

/-- Number of points of `ℓ` on the direction `⟨z⟩`. -/
def BlindDirCount (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ℓ : Submodule F K) (z : L) : ℕ :=
  Set.ncard {P : Projectivization F K |
    P.submodule ≤ ℓ ∧ BlindSameDir F L K z (Algebra.norm L P.rep)}

/-- The line through `⟨l⟩ ∈ a` and `⟨ω l'⟩ ∈ a'`, i.e. `ℓ(l², -e l'²)`. -/
def BlindLine (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ω : K) (l l' : L) : Submodule F K :=
  Submodule.span F {algebraMap L K l, ω * algebraMap L K l'}

/-- The spread line `a = PG(L)`. -/
def BlindLineA (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] : Submodule F K :=
  Submodule.span F (Set.range (algebraMap L K))

/-- The spread line `a' = PG(ωL)`. -/
def BlindLineA' (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ω : K) : Submodule F K :=
  Submodule.span F (Set.range (fun l : L => ω * algebraMap L K l))

/-- The vector `α l + α^q ω l'`. -/
def BlindMVec (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ω : K) (l l' α : L) : K :=
  algebraMap L K α * algebraMap L K l
    + algebraMap L K (α ^ Fintype.card F) * ω * algebraMap L K l'

/-- The field model of Section 4. -/
def BlindModel (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (ω : K) (e : L) (η0 : F) (a0 : L) : Prop :=
  Fintype.card F % 2 = 1 ∧ Module.finrank F L = 2 ∧ Module.finrank L K = 2 ∧
  ω ^ (Fintype.card F ^ 2 - 1) = -1 ∧ algebraMap L K e = ω ^ 2 ∧
  ¬ IsSquare η0 ∧ a0 ^ 2 = algebraMap F L η0

/-- `c(P) = u(r)/q` for `P` on the ray `r`. -/
def BlindRayWeight (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (c : Projectivization F K → ℚ) (u : L → ℚ) : Prop :=
  ∀ (v : K) (hv : v ≠ 0),
    (Fintype.card F : ℚ) * c (Projectivization.mk F v hv) = u (Algebra.norm L v)

/-- `n_P = ρ + (q+1) k_P`, with `k` regarded as a function on rays. -/
def BlindResidue (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) (ρ : ℤ) (k : L → ℤ) : Prop :=
  ∀ (v : K) (hv : v ≠ 0),
    (Set.ncard {ℓ : Submodule F K | ℓ ∈ 𝓛 ∧ (Projectivization.mk F v hv).submodule ≤ ℓ} : ℤ)
      = ρ + ((Fintype.card F : ℤ) + 1) * k (Algebra.norm L v)

/-- Standing assumptions of Sections 5 and 6. -/
def BlindCtx (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) (x : ℕ)
    (c : Projectivization F K → ℚ) (u : L → ℚ) (ρ : ℤ) (k : L → ℤ) : Prop :=
  BlindIsCL F L K 𝓛 x ∧ 0 < x ∧ x < Fintype.card F ^ 2 + 1 ∧ BlindStab F L K 𝓛 ∧
  BlindIsWeight F L K c 𝓛 ∧ BlindRayWeight F L K c u ∧ BlindResidue F L K 𝓛 ρ k

/-- `χ(s,t)` for `s = l²`, `t = -e l'²`. -/
def BlindChi (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (𝓛 : Set (Submodule F K)) (ω : K) (l l' : L) : ℤ :=
  if BlindLine F L K ω l l' ∈ 𝓛 then 1 else 0

/-- The direction `⟨z⟩` belongs to `O`. -/
def BlindInO (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [Fintype F] (η0 : F) (k : L → ℤ) (z : L) : Prop :=
  Int.ModEq 2 (k z) (k (algebraMap F L η0 * z))

def BlindP0 (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] :
    Set (Projectivization F L) :=
  {d | ∃ (z : L) (hz : z ≠ 0), IsSquare z ∧ d = Projectivization.mk F z hz}

def BlindP1 (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] :
    Set (Projectivization F L) :=
  {d | ∃ (z : L) (hz : z ≠ 0), ¬ IsSquare z ∧ d = Projectivization.mk F z hz}

def BlindY (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] (s t : L) :
    Set (Projectivization F L) :=
  {d | ∃ γ : L, γ ^ (Fintype.card F + 1) = 1 ∧
    ∃ h : γ⁻¹ * s + γ * t ≠ 0, d = Projectivization.mk F (γ⁻¹ * s + γ * t) h}

/-- The family `𝒴`. -/
def BlindFamily (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] :
    Set (Set (Projectivization F L)) :=
  {Y | Y = BlindP0 F L ∨ Y = BlindP1 F L ∨
    ∃ s t : L, s ≠ 0 ∧ t ≠ 0 ∧ ¬ IsSquare (s / t) ∧ Y = BlindY F L s t}

/-- `𝒮(z) = ∑_{γ ∈ U} ψ(γ⁻¹ + γ z)`. -/
def BlindS (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
    (ψ : MulChar L ℂ) (z : L) : ℂ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : L => γ ^ (Fintype.card F + 1) = 1), ψ (γ⁻¹ + γ * z)

-- blind_1: Theorem 1.1 (for C0)
theorem blind_1 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2)
    (hLK : Module.finrank L K = 2) :
    (∀ 𝓛 : Set (Submodule F K),
      (∃ x : ℕ, 0 < x ∧ x < Fintype.card F ^ 2 + 1 ∧ BlindIsCL F L K 𝓛 x ∧
        BlindStab F L K 𝓛) ↔ BlindIsBDType F L K 𝓛) ∧
    Set.ncard {𝓛 : Set (Submodule F K) | BlindIsBDType F L K 𝓛}
      = 4 * (Fintype.card F + 1) := by sorry

-- blind_2: Theorem 1.2 (consequence for C0)
theorem blind_2 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2)
    (hLK : Module.finrank L K = 2)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (hCL : BlindIsCL F L K 𝓛 x)
    (hx0 : 0 < x) (hx1 : x < Fintype.card F ^ 2 + 1) (hst : BlindStab F L K 𝓛) :
    2 * x = Fintype.card F ^ 2 + 1 := by sorry

-- blind_3: Theorem 1.4
theorem blind_3 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2)
    (hLK : Module.finrank L K = 2)
    (η0 : F) (a0 : L) (hη0 : ¬ IsSquare η0) (ha0 : a0 ^ 2 = algebraMap F L η0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (hCL : BlindIsCL F L K 𝓛 x)
    (hx0 : 0 < x) (hx1 : x < Fintype.card F ^ 2 + 1) (hst : BlindStab F L K 𝓛)
    (c : Projectivization F K → ℚ) (hc : BlindIsWeight F L K c 𝓛) :
    ∃ (a : L →ₗ[F] F) (ε : ℤ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      BlindSpecial F L K 𝓛 c a0 a ε ∧
      ∀ (a' : L →ₗ[F] F) (ε' : ℤ), a' ≠ 0 → (ε' = 1 ∨ ε' = -1) →
        BlindSpecial F L K 𝓛 c a0 a' ε' →
        BlindQuadric F L K a' = BlindQuadric F L K a := by sorry

-- blind_4: Lemma 4.1
theorem blind_4 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2)
    (hLK : Module.finrank L K = 2)
    (ω : K) (e : L) (hω : ω ^ (Fintype.card F ^ 2 - 1) = -1)
    (he : algebraMap L K e = ω ^ 2) :
    (∀ l l' : L, l ≠ 0 → l' ≠ 0 →
      BlindRayCount F L K (BlindLine F L K ω l l') (l ^ 2) = 1 ∧
      BlindRayCount F L K (BlindLine F L K ω l l') (-e * l' ^ 2) = 1 ∧
      ∀ μ : F, μ ≠ 0 → IsSquare μ →
        BlindRayCount F L K (BlindLine F L K ω l l')
          (l ^ 2 + algebraMap F L μ * (-e * l' ^ 2)) = 2) ∧
    (∀ s t : L, s ≠ 0 → t ≠ 0 → IsSquare s → ¬ IsSquare t →
      ∃ l l' : L, l ≠ 0 ∧ l' ≠ 0 ∧ BlindSameRay F L K s (l ^ 2) ∧
        BlindSameRay F L K t (-e * l' ^ 2)) ∧
    (∀ a : L →ₗ[F] F, a ≠ 0 → (∃ z : L, z ≠ 0 ∧ IsSquare z ∧ a z = 0) →
      Set.ncard {P : Projectivization F K |
          P.submodule ≤ BlindLineA F L K ∧ P ∈ BlindQuadric F L K a} = 2 ∧
      ∀ m : Submodule F K,
        (∃ l l' : L, l ≠ 0 ∧ l' ≠ 0 ∧ a (l ^ 2) = 0 ∧ m = BlindLine F L K ω l l') ↔
        (m ∈ BlindTan F L K a ∧
          ∃ l : L, l ≠ 0 ∧ a (l ^ 2) = 0 ∧ algebraMap L K l ∈ m)) ∧
    (∀ a : L →ₗ[F] F, a ≠ 0 → (∃ z : L, z ≠ 0 ∧ ¬ IsSquare z ∧ a z = 0) →
      Set.ncard {P : Projectivization F K |
          P.submodule ≤ BlindLineA' F L K ω ∧ P ∈ BlindQuadric F L K a} = 2 ∧
      ∀ m : Submodule F K,
        (∃ l l' : L, l ≠ 0 ∧ l' ≠ 0 ∧ a (-e * l' ^ 2) = 0 ∧
          m = BlindLine F L K ω l l') ↔
        (m ∈ BlindTan F L K a ∧
          ∃ l' : L, l' ≠ 0 ∧ a (-e * l' ^ 2) = 0 ∧ ω * algebraMap L K l' ∈ m)) := by sorry

-- blind_5: Lemma 4.2
theorem blind_5 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0) :
    (∀ l l' : L, l ≠ 0 → l' ≠ 0 →
      (∃ m : Submodule F K, Module.finrank F m = 2 ∧
        ∀ v : K, v ∈ m ↔ ∃ α : L, v = BlindMVec F L K ω l l' α) ∧
      (∀ α : L, α ≠ 0 →
        BlindSameRay F L K
          (α ^ 2 * l ^ 2 + α ^ (2 * Fintype.card F) * (-e * l' ^ 2))
          (Algebra.norm L (BlindMVec F L K ω l l' α)) ∧
        BlindSameDir F L K
          ((α ^ (Fintype.card F - 1))⁻¹ * l ^ 2
            + α ^ (Fintype.card F - 1) * (-e * l' ^ 2))
          (Algebra.norm L (BlindMVec F L K ω l l' α))) ∧
      (∀ α : L, α ≠ 0 →
        BlindSameDir F L K (Algebra.norm L (BlindMVec F L K ω l l' α))
          (Algebra.norm L (BlindMVec F L K ω l l' (a0 * α))) ∧
        ¬ BlindSameRay F L K (Algebra.norm L (BlindMVec F L K ω l l' α))
          (Algebra.norm L (BlindMVec F L K ω l l' (a0 * α)))) ∧
      (∀ m : Submodule F K, (∀ v : K, v ∈ m ↔ ∃ α : L, v = BlindMVec F L K ω l l' α) →
        ∀ z : L, z ≠ 0 → BlindDirCount F L K m z ≤ 2)) ∧
    (∀ s t : L, s ≠ 0 → t ≠ 0 → ¬ IsSquare (s / t) →
      ∃ m : Submodule F K, Module.finrank F m = 2 ∧
        (∀ P : Projectivization F K, P.submodule ≤ m →
          ∃ γ : L, γ ^ (Fintype.card F + 1) = 1 ∧
            BlindSameDir F L K (γ⁻¹ * s + γ * t) (Algebra.norm L P.rep)) ∧
        ∀ γ : L, γ ^ (Fintype.card F + 1) = 1 →
          BlindRayCount F L K m (γ⁻¹ * s + γ * t) = 1 ∧
          BlindRayCount F L K m (algebraMap F L η0 * (γ⁻¹ * s + γ * t)) = 1) := by sorry

-- blind_6: Lemma 5.1
theorem blind_6 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (c : Projectivization F K → ℚ) (u : L → ℚ)
    (ρ : ℤ) (k : L → ℤ) (hC : BlindCtx F L K 𝓛 x c u ρ k) :
    (∃ c0 : ℤ, ∀ l l' : L, l ≠ 0 → l' ≠ 0 →
      Int.ModEq 2 (BlindChi F L K 𝓛 ω l l') (k (l ^ 2) + k (-e * l' ^ 2) + c0)) ∧
    (∀ l l' : L, l ≠ 0 → l' ≠ 0 →
      BlindChi F L K 𝓛 ω l l' + BlindChi F L K 𝓛 ω l (a0 * l')
        + BlindChi F L K 𝓛 ω (a0 * l) l' + BlindChi F L K 𝓛 ω (a0 * l) (a0 * l') = 2) ∧
    ((∀ z : L, z ≠ 0 → BlindInO F L K η0 k z → IsSquare z) ∨
     (∀ z : L, z ≠ 0 → BlindInO F L K η0 k z → ¬ IsSquare z)) := by sorry

-- blind_7: Lemma 5.2
theorem blind_7 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F] [Fintype L]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (c : Projectivization F K → ℚ) (u : L → ℚ)
    (ρ : ℤ) (k : L → ℤ) (hC : BlindCtx F L K 𝓛 x c u ρ k) :
    (∀ l l' : L, l ≠ 0 → l' ≠ 0 →
      2 * (∑ μ : F, u (-e * l' ^ 2 + algebraMap F L μ * l ^ 2))
          + (u (l ^ 2) + u (algebraMap F L η0 * l ^ 2))
        = (Fintype.card F : ℚ)
            * (((BlindChi F L K 𝓛 ω l l' : ℤ) : ℚ)
                + ((BlindChi F L K 𝓛 ω (a0 * l) l' : ℤ) : ℚ)) ∧
      2 * (∑ μ : F, u (l ^ 2 + algebraMap F L μ * (-e * l' ^ 2)))
          + (u (-e * l' ^ 2) + u (algebraMap F L η0 * (-e * l' ^ 2)))
        = (Fintype.card F : ℚ)
            * (((BlindChi F L K 𝓛 ω l l' : ℤ) : ℚ)
                + ((BlindChi F L K 𝓛 ω l (a0 * l') : ℤ) : ℚ))) ∧
    (∀ (a : L →ₗ[F] F) (p p' : L), a ≠ 0 → a p ≠ 0 → a p' ≠ 0 →
      quadraticChar F (a p) = quadraticChar F (a p') →
      (∑ z : L, (if a z = a p then u z else 0))
        = ∑ z : L, (if a z = a p' then u z else 0)) ∧
    (∀ (a : L →ₗ[F] F) (p : L), a ≠ 0 → a p ≠ 0 →
      (∃ z : L, a z = a p ∧ IsSquare z) ∧ (∃ z : L, a z = a p ∧ ¬ IsSquare z)) := by sorry

-- blind_8: Lemma 5.3
theorem blind_8 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (c : Projectivization F K → ℚ) (u : L → ℚ)
    (ρ : ℤ) (k : L → ℤ) (hC : BlindCtx F L K 𝓛 x c u ρ k) :
    (∀ (a : L →ₗ[F] F) (l : L), a ≠ 0 → l ≠ 0 → a (l ^ 2) = 0 →
      BlindInO F L K η0 k (l ^ 2) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ l' : L, l' ≠ 0 →
        (BlindLine F L K ω l l' ∈ 𝓛 ↔ quadraticChar F (a (-e * l' ^ 2)) = ε)) ∧
    (∀ (a : L →ₗ[F] F) (l' : L), a ≠ 0 → l' ≠ 0 → a (-e * l' ^ 2) = 0 →
      BlindInO F L K η0 k (-e * l' ^ 2) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ l : L, l ≠ 0 →
        (BlindLine F L K ω l l' ∈ 𝓛 ↔ quadraticChar F (a (l ^ 2)) = ε)) := by sorry

-- blind_9: Lemma 5.4
theorem blind_9 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (c : Projectivization F K → ℚ) (u : L → ℚ)
    (ρ : ℤ) (k : L → ℤ) (hC : BlindCtx F L K 𝓛 x c u ρ k) :
    ∃ z : L, z ≠ 0 ∧ BlindInO F L K η0 k z ∧
      ∀ z' : L, z' ≠ 0 → BlindInO F L K η0 k z' → BlindSameDir F L K z z' := by sorry

-- blind_10: Lemma 6.1
theorem blind_10 (F L K : Type*) [Field F] [Field L] [Field K] [Algebra F L] [Algebra L K]
    [Algebra F K] [IsScalarTower F L K] [Fintype F]
    (ω : K) (e : L) (η0 : F) (a0 : L) (hM : BlindModel F L K ω e η0 a0)
    (𝓛 : Set (Submodule F K)) (x : ℕ) (c : Projectivization F K → ℚ) (u : L → ℚ)
    (ρ : ℤ) (k : L → ℤ) (hC : BlindCtx F L K 𝓛 x c u ρ k)
    (o : Projectivization F L)
    (ho : ∀ (z : L) (hz : z ≠ 0), BlindInO F L K η0 k z ↔ Projectivization.mk F z hz = o)
    (w : Projectivization F L → ℚ)
    (hw : ∀ (z : L) (hz : z ≠ 0),
      w (Projectivization.mk F z hz) = u z + u (algebraMap F L η0 * z)) :
    ∃ c3 : ℕ, (c3 = 0 ∨ c3 = 1) ∧ ∀ Y ∈ BlindFamily F L,
      (c3 = 0 → (∑ᶠ d ∈ Y, w d) = if o ∈ Y then (Fintype.card F : ℚ) else 0) ∧
      (c3 = 1 → (∑ᶠ d ∈ Y, w d) = if o ∉ Y then (Fintype.card F : ℚ) else 0) := by sorry

-- blind_11: Lemma 6.2
theorem blind_11 (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2)
    (ψ : MulChar L ℂ) (h1 : ∀ f : F, f ≠ 0 → ψ (algebraMap F L f) = 1)
    (h2 : ψ ≠ 1) (h3 : ψ ≠ (quadraticChar L).ringHomComp (Int.castRingHom ℂ)) :
    ((Fintype.card F : ℝ) + 1) ^ 2
        ≤ ∑ z ∈ Finset.univ.filter (fun z : L => ¬ IsSquare z), ‖BlindS F L ψ z‖ ^ 2 ∧
    ∃ z : L, ¬ IsSquare z ∧ BlindS F L ψ z ≠ 0 := by sorry

-- blind_12: Lemma 6.3
theorem blind_12 (F L : Type*) [Field F] [Field L] [Algebra F L] [Fintype F]
    (hq : Fintype.card F % 2 = 1) (hFL : Module.finrank F L = 2) :
    Submodule.span ℂ {f : Projectivization F L → ℂ |
      ∃ Y ∈ BlindFamily F L, f = Set.indicator Y (fun _ => (1 : ℂ))} = ⊤ := by sorry

end
```