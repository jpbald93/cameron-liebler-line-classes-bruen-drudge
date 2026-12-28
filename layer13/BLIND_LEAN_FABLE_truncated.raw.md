```lean
import Mathlib

open Classical
open scoped BigOperators

noncomputable section

variable (F L K : Type*) [Field F] [Field L] [Field K] [Fintype F] [Fintype L]
  [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K]

/-- The field model: `F ⊂ L ⊂ K` with `|F| = q` odd, `[L:F] = 2`, `[K:L] = 2`.
The norm `ν` is `Algebra.norm L : K → L`; points of PG(3,q) are `Projectivization F K`,
lines are the `F`-subspaces of `K` of dimension 2; directions are `Projectivization F L`. -/
def BlindModel : Prop :=
  Odd (Fintype.card F) ∧ Module.finrank F L = 2 ∧ Module.finrank L K = 2

/-- A function on points, lifted to vectors (value 0 at the zero vector). -/
def BlindLift (c : Projectivization F K → ℚ) (v : K) : ℚ :=
  if h : v = 0 then 0 else c (Projectivization.mk F v h)

/-- `c` is the weight function of the line set `𝓛` (i.e. `Mᵀ c = χ_𝓛`). -/
def BlindIsWeight (𝓛 : Set (Submodule F K)) (c : Projectivization F K → ℚ) : Prop :=
  ∀ ℓ : Submodule F K, Module.finrank F ℓ = 2 →
    (∑ᶠ (P : Projectivization F K) (_ : P.submodule ≤ ℓ), c P) = if ℓ ∈ 𝓛 then 1 else 0

/-- Cameron–Liebler line class with parameter `x`. -/
def BlindIsCL (𝓛 : Set (Submodule F K)) (x : ℕ) : Prop :=
  (∀ ℓ ∈ 𝓛, Module.finrank F ℓ = 2) ∧
  (∃ c : Projectivization F K → ℚ, BlindIsWeight F K 𝓛 c) ∧
  𝓛.ncard = x * (Fintype.card F ^ 2 + Fintype.card F + 1)

/-- `𝓛` is stabilised by `C₀`, the image of `{b ∈ K* : ν(b) ∈ (F*)²}`. -/
def BlindStab (𝓛 : Set (Submodule F K)) : Prop :=
  ∀ b : K, (∃ μ : F, μ ≠ 0 ∧ Algebra.norm L b = algebraMap F L (μ ^ 2)) →
    ∀ ℓ : Submodule F K, (Submodule.map (LinearMap.mulLeft F b) ℓ ∈ 𝓛 ↔ ℓ ∈ 𝓛)

/-- The image `𝓛^σ`, `σ` induced by multiplication with `a0`. -/
def BlindSigma (a0 : L) (𝓛 : Set (Submodule F K)) : Set (Submodule F K) :=
  (fun ℓ : Submodule F K => Submodule.map (LinearMap.mulLeft F (algebraMap L K a0)) ℓ) '' 𝓛

/-- The quadratic form `Φ = a ∘ ν` on `K`. -/
def BlindPhi (a : L →ₗ[F] F) (v : K) : F := a (Algebra.norm L v)

/-- Points of the line `ℓ` on the quadric of `a` (zeros of `Φ`). -/
def BlindQPts (a : L →ₗ[F] F) (ℓ : Submodule F K) : Set (Projectivization F K) :=
  {P | P.submodule ≤ ℓ ∧ BlindPhi F L K a P.rep = 0}

def BlindSec (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ (BlindQPts F L K a ℓ).ncard = 2}

def BlindTan (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ (BlindQPts F L K a ℓ).ncard = 1}

def BlindExt (a : L →ₗ[F] F) : Set (Submodule F K) :=
  {ℓ | Module.finrank F ℓ = 2 ∧ BlindQPts F L K a ℓ = ∅}

/-- `T^ε(Q)`: tangent lines whose points off `Q` have `η(Φ) = ε`. -/
def BlindT (a : L →ₗ[F] F) (ε : ℤ) : Set (Submodule F K) :=
  {ℓ | ℓ ∈ BlindTan F L K a ∧ ∀ P : Projectivization F K, P.submodule ≤ ℓ →
    BlindPhi F L K a P.rep ≠ 0 → quadraticChar F (BlindPhi F L K a P.rep) = ε}

/-- `𝓛` is one of `BD^±(Q)`, `Ext(Q) ∪ T^±(Q)`, `Q ∈ 𝒬`. -/
def BlindBD (𝓛 : Set (Submodule F K)) : Prop :=
  ∃ a : L →ₗ[F] F, a ≠ 0 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (𝓛 = BlindSec F L K a ∪ BlindT F L K a ε ∨ 𝓛 = BlindExt F L K a ∪ BlindT F L K a ε)

/-- The point `⟨v⟩` lies on the ray `[z]`. -/
def BlindOnRay (v : K) (z : L) : Prop :=
  v ≠ 0 ∧ ∃ μ : F, μ ≠ 0 ∧ Algebra.norm L v = (μ ^ 2) • z

/-- The point `⟨v⟩` lies on the direction `⟨z⟩`. -/
def BlindOnDir (v : K) (z : L) : Prop :=
  v ≠ 0 ∧ ∃ μ : F, μ ≠ 0 ∧ Algebra.norm L v = μ • z

def BlindRayPts (ℓ : Submodule F K) (z : L) : Set (Projectivization F K) :=
  {P | P.submodule ≤ ℓ ∧ BlindOnRay F L K P.rep z}

def BlindDirPts (ℓ : Submodule F K) (z : L) : Set (Projectivization F K) :=
  {P | P.submodule ≤ ℓ ∧ BlindOnDir F L K P.rep z}

/-- The line `ℓ(s,t)` through `⟨l⟩` and `⟨ω l'⟩` (`s = l²`, `t = -e l'²`). -/
def BlindLine (ω : K) (l l' : L) : Submodule F K :=
  Submodule.span F {algebraMap L K l, ω * algebraMap L K l'}

/-- The vector `α l + α^q ω l'`. -/
def BlindMPt (ω : K) (l l' α : L) : K :=
  algebraMap L K (α * l) + algebraMap L K (α ^ Fintype.card F * l') * ω

/-- `m(l,l')`. -/
def BlindM (ω : K) (l l' : L) : Submodule F K :=
  Submodule.span F (Set.range (BlindMPt F L K ω l l'))

/-- `Y(s,t)`, a set of directions. -/
def BlindY (s t : L) : Set (Projectivization F L) :=
  {d | ∃ γ : L, γ ^ (Fintype.card F + 1) = 1 ∧
    ∃ h : γ⁻¹ * s + γ * t ≠ 0, d = Projectivization.mk F (γ⁻¹ * s + γ * t) h}

def BlindP0 : Set (Projectivization F L) := {d | IsSquare d.rep}

def BlindP1 : Set (Projectivization F L) := {d | ¬ IsSquare d.rep}

/-- The family `𝒴`. -/
def BlindYFam : Set (Set (Projectivization F L)) :=
  {Y | Y = BlindP0 F L ∨ Y = BlindP1 F L ∨
    ∃ s t : L, s ≠ 0 ∧ t ≠ 0 ∧ ¬ IsSquare (s / t) ∧ Y = BlindY F L s t}

/-- `u(z) = q · c(P)` for a point `P = ⟨v⟩` with `ν(v) = z`. -/
def BlindU (c : Projectivization F K → ℚ) (z : L) : ℚ :=
  if h : ∃ v : K, Algebra.norm L v = z then
    (Fintype.card F : ℚ) * BlindLift F K c (Classical.choose h) else 0

/-- `w(z) = u⁺(z) = u(z) + u(η0 z)`. -/
def BlindW (c : Projectivization F K → ℚ) (η0 : F) (z : L) : ℚ :=
  BlindU F L K c z + BlindU F L K c (η0 • z)

/-- `n_P`: number of lines of `𝓛` through `⟨v⟩`. -/
def BlindN (𝓛 : Set (Submodule F K)) (v : K) : ℕ :=
  {ℓ : Submodule F K | ℓ ∈ 𝓛 ∧ v ∈ ℓ}.ncard

/-- `ρ`: the common residue of the `n_P` modulo `q+1`. -/
def BlindRho (𝓛 : Set (Submodule F K)) : ℕ :=
  BlindN F K 𝓛 1 % (Fintype.card F + 1)

/-- `k(z) = (n_P - ρ)/(q+1)` for `P = ⟨v⟩` with `ν(v) = z`. -/
def BlindK (𝓛 : Set (Submodule F K)) (z : L) : ℤ :=
  if h : ∃ v : K, Algebra.norm L v = z then
    ((BlindN F K 𝓛 (Classical.choose h) : ℤ) - (BlindRho F K 𝓛 : ℤ)) /
      ((Fintype.card F : ℤ) + 1) else 0

/-- `φ = k mod 2`. -/
def BlindParity (𝓛 : Set (Submodule F K)) (z : L) : ℤ := BlindK F L K 𝓛 z % 2

/-- `O`: directions whose two rays have the same value of `φ`. -/
def BlindO (𝓛 : Set (Submodule F K)) (η0 : F) : Set (Projectivization F L) :=
  {d | BlindParity F L K 𝓛 d.rep = BlindParity F L K 𝓛 (η0 • d.rep)}

/-- `χ(s,t) = χ_𝓛(ℓ(s,t))` with `s = l²`, `t = -e l'²`. -/
def BlindChi (𝓛 : Set (Submodule F K)) (ω : K) (l l' : L) : ℤ :=
  if BlindLine F L K ω l l' ∈ 𝓛 then 1 else 0

/-- Properties (a), (b) of Theorem 1.4 for the form `a` and sign `ε`. -/
def BlindSpecial (a0 : L) (𝓛 : Set (Submodule F K)) (c : Projectivization F K → ℚ)
    (a : L →ₗ[F] F) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ v : K, v ≠ 0 → BlindLift F K c v - BlindLift F K c (a0 • v) =
    (ε : ℚ) / (Fintype.card F : ℚ) * ((quadraticChar F (BlindPhi F L K a v) : ℤ) : ℚ)) ∧
  (𝓛 \ BlindSigma F L K a0 𝓛) ∪ (BlindSigma F L K a0 𝓛 \ 𝓛) = BlindTan F L K a ∧
  𝓛 ∩ BlindTan F L K a = BlindT F L K a ε ∧
  BlindSigma F L K a0 𝓛 ∩ BlindTan F L K a = BlindT F L K a (-ε)

/-- `𝒮(z) = ∑_{γ ∈ U} ψ(γ⁻¹ + γ z)`. -/
def BlindS (ψ : MulChar L ℂ) (z : L) : ℂ :=
  ∑ γ