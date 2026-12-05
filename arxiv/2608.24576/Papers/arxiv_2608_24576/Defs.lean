module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous Landau-Lifshitz-Gilbert Micromagnetic Model Definitions

Core definitions and equivalence identities for the continuous Landau-Lifshitz-Gilbert (LLG)
equation, homogeneous Neumann boundary
condition, Gibbs free energy functional, stray
field, and unit-sphere PDE formulation equivalence using Mathlib's canonical
`InnerProductSpace.laplacian` (`Δ`) (`arXiv:2608.24576v1`, §2.1).
-/

public section
namespace Papers.arxiv_2608_24576
open Laplacian
open scoped Matrix Topology

/-! ### Three-Dimensional Euclidean Cross Product -/

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` induced by `⨯₃`. -/
noncomputable def vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)
theorem vec3Cross_def : vec3Cross = fun u v ↦ WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl
@[simp, grind =] theorem ofLp_vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) :
    (vec3Cross u v).ofLp = u.ofLp ⨯₃ v.ofLp := by rfl
theorem vec3Cross_eq_toLp (u v : EuclideanSpace ℝ (Fin 3)) : vec3Cross u v =
    WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by rfl
@[simp] theorem vec3Cross_self (u : EuclideanSpace ℝ (Fin 3)) : vec3Cross u u = 0 := by
  apply WithLp.ofLp_injective; simp
@[simp] theorem vec3Cross_zero_left (v : EuclideanSpace ℝ (Fin 3)) : vec3Cross 0 v = 0 := by
  apply WithLp.ofLp_injective; simp
@[simp] theorem vec3Cross_zero_right (u : EuclideanSpace ℝ (Fin 3)) : vec3Cross u 0 = 0 := by
  apply WithLp.ofLp_injective; simp
theorem vec3Cross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : vec3Cross u v = -vec3Cross v u := by
  apply WithLp.ofLp_injective; change u.ofLp ⨯₃ v.ofLp = -(v.ofLp ⨯₃ u.ofLp); rw [cross_anticomm]
theorem vec3Cross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (u₁ + u₂) v = vec3Cross u₁ v + vec3Cross u₂ v := by apply WithLp.ofLp_injective; simp
theorem vec3Cross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (v₁ + v₂) = vec3Cross u v₁ + vec3Cross u v₂ := by apply WithLp.ofLp_injective; simp
theorem vec3Cross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (c • u) v = c • vec3Cross u v := by apply WithLp.ofLp_injective; simp
theorem vec3Cross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (c • v) = c • vec3Cross u v := by apply WithLp.ofLp_injective; simp
private lemma inner_euclidean3_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
@[simp] theorem inner_self_vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (vec3Cross u v) = 0 := by
  rw [inner_euclidean3_eq_dotProduct, ofLp_vec3Cross, dot_self_cross]
@[simp] theorem inner_vec3Cross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (vec3Cross u v) = 0 := by
  rw [inner_euclidean3_eq_dotProduct, ofLp_vec3Cross, dot_cross_self]
/-- **Vector triple product identity**: `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem vec3Cross_vec3Cross (u v w : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (vec3Cross v w) = inner ℝ u w • v - inner ℝ u v • w := by
  apply WithLp.ofLp_injective; rw [ofLp_vec3Cross, ofLp_vec3Cross, cross_cross_eq_smul_sub_smul',
    inner_euclidean3_eq_dotProduct, inner_euclidean3_eq_dotProduct, dotProduct_comm v.ofLp]; rfl

/-! ### Effective Field, Boundary Condition & Gibbs Free Energy -/

/-- Uniaxial hard-axis anisotropy field `-q • (m 1 • e₂ + m 2 • e₃)`. -/
noncomputable def uniaxialAnisotropyVec (q : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -q • (m 1 • EuclideanSpace.single 1 (1 : ℝ) + m 2 • EuclideanSpace.single 2 (1 : ℝ))
theorem uniaxialAnisotropyVec_def : uniaxialAnisotropyVec = fun (q : ℝ) m ↦
    -q • (m 1 • EuclideanSpace.single 1 (1 : ℝ) + m 2 • EuclideanSpace.single 2 (1 : ℝ)) := by rfl
@[simp, grind =] theorem uniaxialAnisotropyVec_apply (q : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    uniaxialAnisotropyVec q m =
      -q • (m 1 • EuclideanSpace.single 1 (1 : ℝ) + m 2 • EuclideanSpace.single 2 (1 : ℝ)) := by rfl
theorem inner_self_uniaxialAnisotropyVec (q : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ m (uniaxialAnisotropyVec q m) = -q * ((m 1) ^ 2 + (m 2) ^ 2) := by
  rw [uniaxialAnisotropyVec_apply, neg_smul, inner_neg_right, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]; simp only [conj_trivial]; ring
/-- Magnetostatic stray field generated over `Ω ⊆ ℝ³` by the dipolar Newtonian kernel. -/
noncomputable def strayField (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (1 / (4 * Real.pi)) •
      gradient (fun z ↦ ∫ y in Ω, inner ℝ (gradient (fun w ↦ (‖w - y‖)⁻¹) z) (m y)) x
theorem strayField_def (Ω m) : strayField Ω m = fun x ↦ (1 / (4 * Real.pi)) •
    gradient (fun z ↦ ∫ y in Ω, inner ℝ (gradient (fun w ↦ (‖w - y‖)⁻¹) z) (m y)) x := by rfl
@[simp, grind =] theorem strayField_apply (Ω m x) : strayField Ω m x = (1 / (4 * Real.pi)) •
    gradient (fun z ↦ ∫ y in Ω, inner ℝ (gradient (fun w ↦ (‖w - y‖)⁻¹) z) (m y)) x := by rfl
/-- Composite source term aggregating uniaxial anisotropy, stray field, and external field. -/
noncomputable def compositeSource (q : ℝ) (hs he m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := uniaxialAnisotropyVec q m + hs + he
theorem compositeSource_def :
    compositeSource = fun q hs he m ↦ uniaxialAnisotropyVec q m + hs + he := by rfl
@[simp, grind =] theorem compositeSource_apply (q : ℝ) (hs he m : EuclideanSpace ℝ (Fin 3)) :
    compositeSource q hs he m = uniaxialAnisotropyVec q m + hs + he := by rfl
/-- Nondimensional exchange parameter `ε = C_ex / (μ₀ M_s² L²)`. -/
noncomputable def nondimExchangeParam (Cex mu0 Ms L : ℝ) : ℝ := Cex / (mu0 * Ms ^ 2 * L ^ 2)
theorem nondimExchangeParam_def :
    nondimExchangeParam = fun Cex mu0 Ms L : ℝ ↦ Cex / (mu0 * Ms ^ 2 * L ^ 2) := by rfl
@[simp, grind =] theorem nondimExchangeParam_apply (Cex mu0 Ms L : ℝ) :
    nondimExchangeParam Cex mu0 Ms L = Cex / (mu0 * Ms ^ 2 * L ^ 2) := by rfl
/-- Nondimensional uniaxial anisotropy parameter `q = K_u / (μ₀ M_s²)`. -/
noncomputable def nondimAnisotropyParam (Ku mu0 Ms : ℝ) : ℝ := Ku / (mu0 * Ms ^ 2)
theorem nondimAnisotropyParam_def :
    nondimAnisotropyParam = fun Ku mu0 Ms : ℝ ↦ Ku / (mu0 * Ms ^ 2) := by rfl
@[simp, grind =] theorem nondimAnisotropyParam_apply (Ku mu0 Ms : ℝ) :
    nondimAnisotropyParam Ku mu0 Ms = Ku / (mu0 * Ms ^ 2) := by rfl
/-- Nondimensional effective magnetic field `ε • lapM + f`. -/
noncomputable def effectiveFieldVec (ε : ℝ) (lapM f : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := ε • lapM + f
theorem effectiveFieldVec_def : effectiveFieldVec = fun ε lapM f ↦ ε • lapM + f := by rfl
@[simp, grind =] theorem effectiveFieldVec_apply (ε : ℝ) (lapM f : EuclideanSpace ℝ (Fin 3)) :
    effectiveFieldVec ε lapM f = ε • lapM + f := by rfl
/-- Full nondimensional effective magnetic field `h_eff(x) = ε Δm(x) + f(x)` over `Ω ⊆ ℝ³`. -/
noncomputable def effectiveField (ε q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (he m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  effectiveFieldVec ε (Δ m x) (compositeSource q (strayField Ω m x) (he x) (m x))
theorem effectiveField_def : effectiveField = fun ε q Ω he
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x ↦
    effectiveFieldVec ε (Δ m x) (compositeSource q (strayField Ω m x) (he x) (m x)) := by rfl
@[simp, grind =] theorem effectiveField_apply (ε q Ω he)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x) :
    effectiveField ε q Ω he m x =
      effectiveFieldVec ε (Δ m x) (compositeSource q (strayField Ω m x) (he x) (m x)) := by rfl
/-- Squared Frobenius norm `|∇m(x)|² = ∑_r ‖∂_{x_r} m(x)‖²` of the spatial Jacobian. -/
noncomputable def spatialGradNormSq {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin d, ‖fderiv ℝ m x (EuclideanSpace.single r 1)‖ ^ 2
theorem spatialGradNormSq_def {d : ℕ} (m) : spatialGradNormSq (d := d) m =
    fun x ↦ ∑ r : Fin d, ‖fderiv ℝ m x (EuclideanSpace.single r 1)‖ ^ 2 := by rfl
@[simp, grind =] theorem spatialGradNormSq_apply {d : ℕ} (m x) : spatialGradNormSq (d := d) m x =
    ∑ r : Fin d, ‖fderiv ℝ m x (EuclideanSpace.single r 1)‖ ^ 2 := by rfl
theorem spatialGradNormSq_nonneg {d : ℕ} (m x) :
    0 ≤ spatialGradNormSq (d := d) m x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Homogeneous Neumann boundary condition `(∂m / ∂ν)|_{∂Ω} = 0` on `frontier Ω`. -/
def IsHomogeneousNeumannBC {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ frontier Ω, fderiv ℝ m x (ν x) = 0
theorem isHomogeneousNeumannBC_def {d : ℕ} (Ω ν m) :
    IsHomogeneousNeumannBC (d := d) Ω ν m = ∀ x ∈ frontier Ω, fderiv ℝ m x (ν x) = 0 := by rfl
@[simp, grind =] theorem isHomogeneousNeumannBC_iff {d : ℕ} {Ω ν m} :
    IsHomogeneousNeumannBC (d := d) Ω ν m ↔ ∀ x ∈ frontier Ω, fderiv ℝ m x (ν x) = 0 := by rfl
/-- Nondimensional Gibbs free energy integrand. -/
noncomputable def gibbsEnergyDensity {d : ℕ} (ε q : ℝ)
    (hs he m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ε * spatialGradNormSq m x +
  q * ((m x 1) ^ 2 + (m x 2) ^ 2) - 2 * inner ℝ (he x) (m x) - inner ℝ (hs x) (m x)
theorem gibbsEnergyDensity_def {d : ℕ} (ε q hs he m) : gibbsEnergyDensity (d := d) ε q hs he m =
    fun x ↦ ε * spatialGradNormSq m x + q * ((m x 1) ^ 2 + (m x 2) ^ 2) -
      2 * inner ℝ (he x) (m x) - inner ℝ (hs x) (m x) := by rfl
@[simp, grind =] theorem gibbsEnergyDensity_apply {d : ℕ} (ε q hs he m x) :
    gibbsEnergyDensity (d := d) ε q hs he m x = ε * spatialGradNormSq m x +
      q * ((m x 1) ^ 2 + (m x 2) ^ 2) - 2 * inner ℝ (he x) (m x) - inner ℝ (hs x) (m x) := by rfl
/-- Total micromagnetic Gibbs free energy functional over `Ω ⊆ ℝ^d`. -/
noncomputable def gibbsFreeEnergy {d : ℕ} (μ₀ Ms ε q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hs he m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (μ₀ * Ms ^ 2 / 2) * ∫ x in Ω, gibbsEnergyDensity ε q hs he m x
theorem gibbsFreeEnergy_def {d : ℕ} (μ₀ Ms ε q Ω hs he m) :
    gibbsFreeEnergy (d := d) μ₀ Ms ε q Ω hs he m =
      (μ₀ * Ms ^ 2 / 2) * ∫ x in Ω, gibbsEnergyDensity ε q hs he m x := by rfl

/-! ### Continuous LLG Formulations & Unit-Sphere Equivalence -/

/-- Pointwise algebraic right-hand side of the double-cross-product LLG equation. -/
noncomputable def llgDoubleCrossVec (α ε : ℝ) (m lapM f : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -vec3Cross m (ε • lapM + f) - α • vec3Cross m (vec3Cross m (ε • lapM + f))
theorem llgDoubleCrossVec_def : llgDoubleCrossVec = fun α ε m lapM f ↦
    -vec3Cross m (ε • lapM + f) - α • vec3Cross m (vec3Cross m (ε • lapM + f)) := by rfl
@[grind =] theorem llgDoubleCrossVec_apply (α ε m lapM f) : llgDoubleCrossVec α ε m lapM f =
    -vec3Cross m (ε • lapM + f) - α • vec3Cross m (vec3Cross m (ε • lapM + f)) := by rfl
/-- Effective-field form of the LLG right-hand side `-m × h_eff - α m × (m × h_eff)`. -/
noncomputable def llgEffectiveFieldRHS (α : ℝ) (m hEff : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := -vec3Cross m hEff - α • vec3Cross m (vec3Cross m hEff)
theorem llgEffectiveFieldRHS_def : llgEffectiveFieldRHS =
    fun α m hEff ↦ -vec3Cross m hEff - α • vec3Cross m (vec3Cross m hEff) := by rfl
@[simp, grind =] theorem llgEffectiveFieldRHS_apply (α : ℝ) (m hEff : EuclideanSpace ℝ (Fin 3)) :
    llgEffectiveFieldRHS α m hEff = -vec3Cross m hEff - α • vec3Cross m (vec3Cross m hEff) := by rfl
theorem llgEffectiveFieldRHS_effectiveFieldVec (α ε : ℝ) (m lapM f : EuclideanSpace ℝ (Fin 3)) :
    llgEffectiveFieldRHS α m (effectiveFieldVec ε lapM f) = llgDoubleCrossVec α ε m lapM f := by rfl
/-- Pointwise algebraic right-hand side of the expanded LLG equation. -/
noncomputable def llgExpandedVec (α ε gradSq : ℝ) (m lapM f : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  α • (ε • lapM + f) + (α * (ε * gradSq - inner ℝ m f)) • m - vec3Cross m (ε • lapM + f)
theorem llgExpandedVec_def : llgExpandedVec = fun α ε gradSq m lapM f ↦ α • (ε • lapM + f) +
    (α * (ε * gradSq - inner ℝ m f)) • m - vec3Cross m (ε • lapM + f) := by rfl
@[simp, grind =] theorem llgExpandedVec_apply (α ε gradSq m lapM f) :
    llgExpandedVec α ε gradSq m lapM f = α • (ε • lapM + f) +
      (α * (ε * gradSq - inner ℝ m f)) • m - vec3Cross m (ε • lapM + f) := by rfl
/-- Field-level double-cross-product LLG right-hand side evaluated at `x ∈ ℝ^d`. -/
noncomputable def llgDoubleCrossRHS {d : ℕ} (α ε : ℝ)
    (f m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 3) := llgDoubleCrossVec α ε (m x) (Δ m x) (f x)
theorem llgDoubleCrossRHS_def {d : ℕ} (α ε f)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    llgDoubleCrossRHS (d := d) α ε f m = fun x ↦ llgDoubleCrossVec α ε (m x) (Δ m x) (f x) := by rfl
@[simp, grind =] theorem llgDoubleCrossRHS_apply {d : ℕ} (α ε f)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x) :
    llgDoubleCrossRHS (d := d) α ε f m x = llgDoubleCrossVec α ε (m x) (Δ m x) (f x) := by rfl
/-- Field-level expanded LLG right-hand side evaluated at `x ∈ ℝ^d`. -/
noncomputable def llgExpandedRHS {d : ℕ} (α ε : ℝ)
    (f m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 3) :=
  llgExpandedVec α ε (spatialGradNormSq m x) (m x) (Δ m x) (f x)
theorem llgExpandedRHS_def {d : ℕ} (α ε f)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    llgExpandedRHS (d := d) α ε f m =
      fun x ↦ llgExpandedVec α ε (spatialGradNormSq m x) (m x) (Δ m x) (f x) := by rfl
@[simp, grind =] theorem llgExpandedRHS_apply {d : ℕ} (α ε f)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (x) :
    llgExpandedRHS (d := d) α ε f m x =
      llgExpandedVec α ε (spatialGradNormSq m x) (m x) (Δ m x) (f x) := by rfl
@[simp] theorem inner_self_llgDoubleCrossVec (α ε : ℝ) (m lapM f : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ m (llgDoubleCrossVec α ε m lapM f) = 0 := by
  rw [llgDoubleCrossVec_apply, inner_sub_right, inner_neg_right, inner_smul_right,
    inner_self_vec3Cross, inner_self_vec3Cross]; ring
/-- Pointwise conservation of `‖m(t, x)‖²` along trajectories of the LLG equation. -/
theorem hasDerivAt_norm_sq_along_llgDoubleCross {d : ℕ} {α ε t : ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    {lapM f : EuclideanSpace ℝ (Fin 3)}
    (ht : HasDerivAt (fun s ↦ m s x) (llgDoubleCrossVec α ε (m t x) lapM f) t) :
    HasDerivAt (fun s ↦ ‖m s x‖ ^ 2) 0 t := by
  have h := ht.norm_sq; rwa [inner_self_llgDoubleCrossVec, mul_zero] at h
/-- **Pointwise algebraic equivalence of the two LLG formulations** under unit norm. -/
theorem llgDoubleCrossVec_eq_llgExpandedVec {α ε gradSq : ℝ}
    {m lapM f : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1) (hlap : inner ℝ m lapM = -gradSq) :
    llgDoubleCrossVec α ε m lapM f = llgExpandedVec α ε gradSq m lapM f := by
  have hmm : inner ℝ m m = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  rw [llgDoubleCrossVec_apply, llgExpandedVec_apply, vec3Cross_vec3Cross, inner_add_right,
    inner_smul_right, hlap, hmm]; ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- **Unit-sphere Laplacian identity** under local unit norm: `⟪m(x), Δm(x)⟫ = -|∇m(x)|²`. -/
theorem inner_laplacian_eq_neg_spatialGradNormSq_eventually {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hunit : ∀ᶠ y in 𝓝 x, ‖m y‖ = 1) :
    inner ℝ (m x) (Δ m x) = -spatialGradNormSq m x := by
  have hsq : (fun y ↦ ‖m y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun y hy ↦ by simp [hy]
  have hf1 : fderiv ℝ (fun y ↦ ‖m y‖ ^ 2) =ᶠ[𝓝 x] 0 :=
    (eventually_eventually_nhds.mpr hsq).mono fun y hy ↦ by
      rw [Filter.EventuallyEq.fderiv_eq hy]; simp
  have hlap0 : Δ (fun y ↦ ‖m y‖ ^ 2) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp
  have hln := hm.laplacian_norm_sq (EuclideanSpace.basisFun (Fin d) ℝ)
  simp_rw [EuclideanSpace.basisFun_apply] at hln
  rw [hlap0, ← spatialGradNormSq_apply] at hln; linarith
/-- **Unit-sphere Laplacian identity**: `⟪m(x), Δm(x)⟫ = -|∇m(x)|²`. -/
theorem inner_laplacian_eq_neg_spatialGradNormSq {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hunit : ∀ y, ‖m y‖ = 1) :
    inner ℝ (m x) (Δ m x) = -spatialGradNormSq m x :=
  inner_laplacian_eq_neg_spatialGradNormSq_eventually hm (Filter.Eventually.of_forall hunit)
/-- **Equivalence of the continuous LLG formulations** under `∀ y, ‖m y‖ = 1` and
`ContDiffAt ℝ 2`. -/
theorem llg_formulation_equivalence {d : ℕ} (α ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hunit : ∀ y, ‖m y‖ = 1) :
    llgDoubleCrossRHS α ε f m x = llgExpandedRHS α ε f m x :=
  llgDoubleCrossVec_eq_llgExpandedVec (hunit x)
    (inner_laplacian_eq_neg_spatialGradNormSq hm hunit)
theorem llg_formulation_equivalence_of_contDiff {d : ℕ} (α ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 m) (hunit : ∀ y, ‖m y‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    llgDoubleCrossRHS α ε f m x = llgExpandedRHS α ε f m x :=
  llg_formulation_equivalence α ε f hm.contDiffAt hunit
/-- **Domain-restricted equivalence of the continuous LLG formulations** on an open set `Ω`. -/
theorem llg_formulation_equivalence_on_domain {d : ℕ} (α ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hm : ContDiffAt ℝ 2 m x) (hunit : ∀ y ∈ Ω, ‖m y‖ = 1) :
    llgDoubleCrossRHS α ε f m x = llgExpandedRHS α ε f m x :=
  llgDoubleCrossVec_eq_llgExpandedVec (hunit x hx)
    (inner_laplacian_eq_neg_spatialGradNormSq_eventually hm
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) hunit))
/-- **Time-derivative PDE equivalence** between the two LLG formulations on the unit sphere. -/
theorem llg_pde_equivalence {d : ℕ} (α ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hm : ContDiffAt ℝ 2 (m t) x) (hunit : ∀ y, ‖m t y‖ = 1) :
    HasDerivAt (fun s ↦ m s x) (llgDoubleCrossRHS α ε (f t) (m t) x) t ↔
      HasDerivAt (fun s ↦ m s x) (llgExpandedRHS α ε (f t) (m t) x) t := by
  rw [llg_formulation_equivalence α ε (f t) hm hunit]
/-- **Equivalence of the physical effective-field LLG equation and the
expanded LLG formulation** on `Ω ⊆ ℝ³` under `ContDiff ℝ 2 m` and
`∀ y, ‖m y‖ = 1`. -/
theorem llg_c1_large_eq_eq_model (α ε q : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (he : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 2 m) (hunit : ∀ y, ‖m y‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    llgEffectiveFieldRHS α (m x) (effectiveField ε q Ω he m x) =
      llgExpandedRHS α ε (fun y ↦ compositeSource q (strayField Ω m y) (he y) (m y)) m x := by
  rw [effectiveField_apply, llgEffectiveFieldRHS_effectiveFieldVec]
  exact llg_formulation_equivalence_of_contDiff α ε
    (fun y ↦ compositeSource q (strayField Ω m y) (he y) (m y)) hm hunit x

end Papers.arxiv_2608_24576
