module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2609_00668.LevelSetGeometry

/-!
# Positive Diagonal Dilations and Pair-Coefficient Identities

This module develops the calculus and level-set identities for positive diagonal dilation families
`D_t = \mathrm{diag}(t^{g_1}, \ldots, t^{g_n})` acting on `EuclideanSpace ℝ (Fin n)` and its
embedded hypersurfaces, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.IsPosWeights`, `Papers.arxiv_2609_00668.IsUniformWeights`,
  `Papers.arxiv_2609_00668.IsNonuniformWeights`, `Papers.arxiv_2609_00668.diagDilation`,
  `Papers.arxiv_2609_00668.diagDilationEquiv`: positive diagonal dilation families, group
  properties, and preservation of embedded hypersurfaces and isotropic minimality.
- `Papers.arxiv_2609_00668.transportedDefiningFun`,
  `Papers.arxiv_2609_00668.IsRegularDefiningFunction.transported`,
  `Papers.arxiv_2609_00668.coordPartial_transportedDefiningFun`,
  `Papers.arxiv_2609_00668.coordHessian_transportedDefiningFun`: transported defining functions
  `F_t(y) = F(D_t^{-1} y)` and coordinate first- and second-derivative transformation laws.
- `Papers.arxiv_2609_00668.pairCoeff`, `Papers.arxiv_2609_00668.levelSetMinOp_eq_sum_pairCoeff`,
  `Papers.arxiv_2609_00668.prop_dilationidentity`: pair coefficients `C_{ij}[F]` and the
  diagonal-dilation identity decomposing `\mathcal{M}[F_t](D_t x)` over unordered pairs `i < j`.
- `Papers.arxiv_2609_00668.pairVec`,
  `Papers.arxiv_2609_00668.pairCoeff_eq_hessianBilin_pairVec`,
  `Papers.arxiv_2609_00668.pairCoeff_eq_norm_gradient_mul_secondFundamentalFormScalar`,
  `Papers.arxiv_2609_00668.sum_pairVec_inner_mul_inner`,
  `Papers.arxiv_2609_00668.levelSetMinOp_eq_sum_hessianBilin_pairVec`: tangent pair vectors
  `V_{ij} = F_j e_i - F_i e_j`, second-fundamental-form identity, and trace identity.
- `Papers.arxiv_2609_00668.levelSetMinOp_mul_of_eq_zero`,
  `Papers.arxiv_2609_00668.pairCoeff_mul_of_eq_zero`,
  `Papers.arxiv_2609_00668.pairCoeff_eq_zero_iff_of_isRegularDefiningFunction`: gauge covariance
  under nonzero rescaling of regular defining functions.
- `Papers.arxiv_2609_00668.IsPairSumNonresonant`,
  `Papers.arxiv_2609_00668.IsPairSumNonresonant.injective`,
  `Papers.arxiv_2609_00668.isPairSumNonresonant_fin3_iff`: pair-sum nonresonance of weights and
  its equivalence with pairwise distinctness in dimension three.

## Source correspondence

- `\label{def:dilation}`, `\label{eq:dilation}`: `IsPosWeights`, `IsUniformWeights`,
  `IsNonuniformWeights`, `diagDilation`, `diagDilationEquiv`.
- `\label{rem:isotropic}`: `IsEuclideanMinimal.image_smul`,
  `IsEuclideanMinimal.image_diagDilation_of_isUniformWeights`.
- `\label{eq:firsttrans}`, `\label{eq:secondtrans}`: `transportedDefiningFun`,
  `coordPartial_transportedDefiningFun`, `coordHessian_transportedDefiningFun`.
- `\label{eq:Cij}`, `\label{eq:dilationidentity}`: `pairCoeff`,
  `levelSetMinOp_eq_sum_pairCoeff`, `prop_dilationidentity`.
- `\label{lem:pairvectors}`,
  `\label{eq:minop-pairs}`: `pairVec`, `pairVec_mem_hypersurfaceTangentSpace`,
  `pairCoeff_eq_hessianBilin_pairVec`, `pairCoeff_eq_norm_gradient_mul_secondFundamentalFormScalar`,
  `sum_pairVec_inner_mul_inner`, `levelSetMinOp_eq_sum_hessianBilin_pairVec`.
- `\label{eq:gauge}`: `levelSetMinOp_mul_of_eq_zero`, `pairCoeff_mul_of_eq_zero`,
  `pairCoeff_eq_zero_iff_of_isRegularDefiningFunction`.
- `\label{def:nonresonance}`, `\label{prop:3weights}`:
  `IsPairSumNonresonant`, `IsPairSumNonresonant.injective`, `isPairSumNonresonant_fin3_iff`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Positive diagonal dilation families and uniform scaling invariance -/

section DiagonalDilationFamily

/-- A weight tuple `g : Fin n → ℝ` has positive weights if `0 < g i` for every `i`. -/
def IsPosWeights {n : ℕ} (g : Fin n → ℝ) : Prop :=
  ∀ i, 0 < g i

theorem isPosWeights_def {n : ℕ} (g : Fin n → ℝ) :
    IsPosWeights g ↔ ∀ i, 0 < g i := by rfl

@[simp, grind =]
theorem isPosWeights_iff {n : ℕ} {g : Fin n → ℝ} :
    IsPosWeights g ↔ ∀ i, 0 < g i := by rfl

/-- A weight tuple `g : Fin n → ℝ` is uniform if all weights are equal. -/
def IsUniformWeights {n : ℕ} (g : Fin n → ℝ) : Prop :=
  ∀ i j, g i = g j

theorem isUniformWeights_def {n : ℕ} (g : Fin n → ℝ) :
    IsUniformWeights g ↔ ∀ i j, g i = g j := by rfl

@[simp, grind =]
theorem isUniformWeights_iff {n : ℕ} {g : Fin n → ℝ} :
    IsUniformWeights g ↔ ∀ i j, g i = g j := by rfl

/-- Uniformity of `g : Fin n → ℝ` is equivalent to the existence of a common constant weight. -/
theorem isUniformWeights_iff_exists_const {n : ℕ} {g : Fin n → ℝ} :
    IsUniformWeights g ↔ ∃ c : ℝ, ∀ i, g i = c := by
  constructor
  · intro hg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · exact ⟨g ⟨0, hn⟩, fun i ↦ hg i ⟨0, hn⟩⟩
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j]

/-- A weight tuple `g : Fin n → ℝ` is nonuniform if it is not uniform. -/
def IsNonuniformWeights {n : ℕ} (g : Fin n → ℝ) : Prop :=
  ¬ IsUniformWeights g

theorem isNonuniformWeights_def {n : ℕ} (g : Fin n → ℝ) :
    IsNonuniformWeights g ↔ ¬ IsUniformWeights g := by rfl

@[simp, grind =]
theorem isNonuniformWeights_iff {n : ℕ} {g : Fin n → ℝ} :
    IsNonuniformWeights g ↔ ¬ IsUniformWeights g := by rfl

/-- Nonuniformity of `g : Fin n → ℝ` is equivalent to the existence of two distinct weights. -/
theorem isNonuniformWeights_iff_exists_ne {n : ℕ} {g : Fin n → ℝ} :
    IsNonuniformWeights g ↔ ∃ i j, g i ≠ g j := by
  rw [isNonuniformWeights_def, isUniformWeights_def]; push Not; rfl

/-- The diagonal dilation `D_t = \mathrm{diag}(t^{g_1}, \ldots, t^{g_n})` on
`EuclideanSpace ℝ (Fin n)`. -/
def diagDilation {n : ℕ} (g : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ t ^ g i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring }

@[simp, grind =]
theorem diagDilation_apply {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagDilation g t x i = t ^ g i * x i := by
  simp [diagDilation]

/-- `diagDilation g t` sends the `i`-th standard basis vector `e_i` to `(t ^ g i) • e_i`. -/
@[simp, grind =]
theorem diagDilation_single {n : ℕ} (g : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    diagDilation g t (EuclideanSpace.single i 1) =
      (t ^ g i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [diagDilation_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.smul_apply,
    smul_eq_mul]
  split_ifs with h <;> simp [h]

/-- `diagDilation g t` is symmetric with respect to the Euclidean inner product. -/
theorem inner_diagDilation_left {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪diagDilation g t u, v⟫ = ⟪u, diagDilation g t v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    diagDilation_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- At `t = 1`, `diagDilation g 1` is the identity operator. -/
@[simp, grind =]
theorem diagDilation_one {n : ℕ} (g : Fin n → ℝ) :
    diagDilation g 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i; simp

/-- Multiplicativity of `diagDilation g t` on `(0, ∞)`. -/
theorem diagDilation_mul_apply {n : ℕ} (g : Fin n → ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : EuclideanSpace ℝ (Fin n)) :
    diagDilation g t₁ (diagDilation g t₂ x) = diagDilation g (t₁ * t₂) x := by
  ext i
  simp only [diagDilation_apply, Real.mul_rpow ht₁.le ht₂.le]
  ring

/-- Composition law `D_{t₁} ∘ D_{t₂} = D_{t₁ * t₂}` for `0 < t₁, t₂`. -/
theorem diagDilation_comp {n : ℕ} (g : Fin n → ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (diagDilation g t₁).comp (diagDilation g t₂) = diagDilation g (t₁ * t₂) := by
  ext x i
  exact congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ (z : Fin n → ℝ))
    (diagDilation_mul_apply g ht₁ ht₂ x)) i

/-- Left-inverse property `D_{t⁻¹} (D_t x) = x` for `0 < t`. -/
@[simp, grind =]
theorem diagDilation_inv_apply {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    diagDilation g t⁻¹ (diagDilation g t x) = x := by
  ext i
  have hne : t ^ g i ≠ 0 := (Real.rpow_pos_of_pos ht (g i)).ne'
  simp [Real.inv_rpow ht.le, inv_mul_cancel_left₀ hne]

/-- Right-inverse property `D_t (D_{t⁻¹} x) = x` for `0 < t`. -/
@[simp, grind =]
theorem diagDilation_apply_inv {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    diagDilation g t (diagDilation g t⁻¹ x) = x := by
  ext i
  have hne : t ^ g i ≠ 0 := (Real.rpow_pos_of_pos ht (g i)).ne'
  simp [Real.inv_rpow ht.le, mul_inv_cancel_left₀ hne]

/-- When all weights equal `c`, `diagDilation g t` acts as scalar multiplication by `t ^ c`. -/
theorem diagDilation_smul_eq {n : ℕ} (g : Fin n → ℝ) {c : ℝ} (hg : ∀ i, g i = c)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagDilation g t x = (t ^ c) • x := by
  ext i; simp [hg i]

/-- For `0 < t`, `diagDilation g t` promoted to a continuous linear equivalence with inverse
`diagDilation g t⁻¹`. -/
def diagDilationEquiv {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse
    (diagDilation g t) (diagDilation g t⁻¹)
    (diagDilation_inv_apply g ht) (diagDilation_apply_inv g ht)

@[simp, grind =]
theorem diagDilationEquiv_apply {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    diagDilationEquiv g ht x = diagDilation g t x := by
  simp [diagDilationEquiv]

@[simp, grind =]
theorem diagDilationEquiv_symm_apply {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    (diagDilationEquiv g ht).symm x = diagDilation g t⁻¹ x := by
  simp [diagDilationEquiv]

theorem diagDilationEquiv_toContinuousLinearMap {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (diagDilationEquiv g ht : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      diagDilation g t := by
  ext x i; simp

theorem diagDilationEquiv_symm_toContinuousLinearMap {n : ℕ} (g : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ((diagDilationEquiv g ht).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      diagDilation g t⁻¹ := by
  ext x i; simp

/-- The image of a `C^r` embedded hypersurface under `diagDilation g t` (`0 < t`) is a `C^r`
embedded hypersurface. -/
theorem IsEmbeddedHypersurface.image_diagDilation {r : ℕ∞ω} {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedHypersurface r S)
    (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    IsEmbeddedHypersurface r (diagDilation g t '' S) :=
  hS.image_continuousLinearEquiv (diagDilationEquiv g ht)

/-- Positive diagonal dilations preserve `IsEmbeddedC2Hypersurface`. -/
theorem IsEmbeddedC2Hypersurface.image_diagDilation {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S)
    (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    IsEmbeddedC2Hypersurface (diagDilation g t '' S) :=
  hS.image_continuousLinearEquiv (diagDilationEquiv g ht)

/-- Positive diagonal dilations preserve `IsEmbeddedAnalyticHypersurface`. -/
theorem IsEmbeddedAnalyticHypersurface.image_diagDilation {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedAnalyticHypersurface S)
    (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    IsEmbeddedAnalyticHypersurface (diagDilation g t '' S) :=
  hS.image_continuousLinearEquiv (diagDilationEquiv g ht)

private def smulContinuousLinearEquiv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (fun x ↦ by simp [smul_smul, hc])
    (fun x ↦ by simp [smul_smul, hc])

private theorem isRegularDefiningFunction_image_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) :
    IsRegularDefiningFunction ((fun x ↦ c • x) '' S) ((fun x ↦ c • x) '' U)
      (fun y ↦ F (c⁻¹ • y)) := by
  let L := smulContinuousLinearEquiv (n := n) hc
  have hLU : ((fun x ↦ c • x) '' U) = L '' U := rfl
  rw [isRegularDefiningFunction_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLU]; exact L.toHomeomorph.isOpenMap U hF.isOpen
  · exact hF.contDiffOn.comp (L.symm.contDiff.contDiffOn) fun y ⟨x, hxU, hy⟩ ↦ by
      rw [← hy]; change c⁻¹ • (c • x) ∈ U; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · ext y
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
      have hxx' : x = x' := (L.injective hx').symm
      subst hxx'
      refine ⟨⟨x, hx'U, rfl⟩, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hF.eq_zero_of_mem ⟨hxS, hx'U⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hF0⟩
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hF0
      exact ⟨⟨x, (hF.mem_iff_eq_zero hxU).2 hF0, rfl⟩, ⟨x, hxU, rfl⟩⟩
  · rintro _ ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
    have hxx' : x = x' := (L.injective hx').symm
    subst hxx'
    have hgrad : gradient (fun y ↦ F (c⁻¹ • y)) (c • x) = c⁻¹ • gradient F x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
      have hcomp : fderiv ℝ (fun y ↦ F (c⁻¹ • y)) (c • x) =
          (fderiv ℝ F x).comp (L.symm : _ →L[ℝ] _) := by
        have hx' : L.symm (c • x) = x := by change c⁻¹ • (c • x) = x; simp [smul_smul, hc]
        have hF_diff : DifferentiableAt ℝ F (L.symm (c • x)) := by
          rw [hx']; exact hF.differentiableAt hx'U
        have h1 := fderiv_comp (c • x) hF_diff L.symm.differentiableAt
        rw [hx', L.symm.fderiv] at h1
        exact h1
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have hLv : (L.symm : _ →L[ℝ] _) v = c⁻¹ • v := rfl
      rw [hLv, map_smul, smul_eq_mul]
    rw [hgrad]
    exact smul_ne_zero (inv_ne_zero hc) (hF.gradient_ne_zero ⟨hxS, hx'U⟩)

private theorem levelSetMinOp_smul_comp {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    levelSetMinOp (fun y ↦ F (c⁻¹ • y)) (c • x) = (c⁻¹) ^ 4 * levelSetMinOp F x := by
  let L := smulContinuousLinearEquiv (n := n) hc
  let compR := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).flip (L.symm : _ →L[ℝ] _)
  have hx0 : L.symm (c • x) = x := by change c⁻¹ • (c • x) = x; simp [smul_smul, hc]
  have hf_eq : fderiv ℝ (fun y ↦ F (c⁻¹ • y)) = fun z ↦ compR (fderiv ℝ F (L.symm z)) := by
    ext z w
    change fderiv ℝ (F ∘ L.symm) z w = (fderiv ℝ F (L.symm z)).comp (L.symm : _ →L[ℝ] _) w
    by_cases hFz : DifferentiableAt ℝ F (L.symm z)
    · rw [fderiv_comp z hFz L.symm.differentiableAt, L.symm.fderiv]
    · have hnot : ¬ DifferentiableAt ℝ (F ∘ L.symm) z := by
        intro hd
        have heq : (F ∘ L.symm) ∘ L = F := by
          ext y; simp [L, smulContinuousLinearEquiv, smul_smul, hc]
        have hd' : DifferentiableAt ℝ (F ∘ L.symm) (L (L.symm z)) := by
          rwa [L.apply_symm_apply]
        have hcomp2 : DifferentiableAt ℝ ((F ∘ L.symm) ∘ L) (L.symm z) :=
          hd'.comp (L.symm z) L.differentiableAt
        rw [heq] at hcomp2
        exact hFz hcomp2
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hFz,
        ContinuousLinearMap.zero_comp]
  have hgrad : gradient (fun y ↦ F (c⁻¹ • y)) (c • x) = c⁻¹ • gradient F x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hf_eq]
    change (fderiv ℝ F (L.symm (c • x))) (L.symm v) = c⁻¹ * fderiv ℝ F x v
    rw [hx0]
    have hLv : L.symm v = c⁻¹ • v := rfl
    rw [hLv, map_smul, smul_eq_mul]
  have hhess : ∀ u v, hessianBilin (fun y ↦ F (c⁻¹ • y)) (c • x) u v =
      (c⁻¹) ^ 2 * hessianBilin F x u v := by
    intro u v
    rw [hessianBilin_def, hf_eq]
    have hdF : DifferentiableAt ℝ (fderiv ℝ F) (L.symm (c • x)) := by
      rw [hx0]; exact (hF.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
    have hcomp2 : fderiv ℝ (fun z ↦ compR (fderiv ℝ F (L.symm z))) (c • x) =
        compR.comp ((fderiv ℝ (fderiv ℝ F) (L.symm (c • x))).comp (L.symm : _ →L[ℝ] _)) := by
      have h2 := fderiv_comp (c • x) (compR.differentiableAt.comp _ hdF) L.symm.differentiableAt
      rw [fderiv_comp (L.symm (c • x)) compR.differentiableAt hdF,
        compR.fderiv, L.symm.fderiv] at h2
      exact h2
    rw [hcomp2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx0]
    simp only [compR, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply]
    have hLu : (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u =
        c⁻¹ • u := rfl
    have hLv : (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v =
        c⁻¹ • v := rfl
    rw [hLu, hLv, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, ← hessianBilin_def]
    ring
  have hlap : laplacian (fun y ↦ F (c⁻¹ • y)) (c • x) = (c⁻¹) ^ 2 * laplacian F x := by
    simp only [laplacian_def, coordHessian_def, hhess, ← Finset.mul_sum]
  rw [levelSetMinOp_def, levelSetMinOp_def, hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hlap, hhess, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Uniform scaling invariance of Euclidean minimality**: any nonzero scalar dilation of a
Euclidean minimal hypersurface is again Euclidean minimal. -/
theorem IsEuclideanMinimal.image_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEuclideanMinimal S) :
    IsEuclideanMinimal ((fun x ↦ c • x) '' S) := by
  obtain ⟨hn, hS_emb, hS_min⟩ := isEuclideanMinimal_iff.1 hS
  let L := smulContinuousLinearEquiv (n := n) hc
  have hS_emb' : IsEmbeddedC2Hypersurface ((fun x ↦ c • x) '' S) :=
    hS_emb.image_continuousLinearEquiv L
  rw [isEuclideanMinimal_iff]
  refine ⟨hn, hS_emb', ?_⟩
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨U, F, hxU, hF⟩ :=
    (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS_emb x hxS
  have hF' := isRegularDefiningFunction_image_smul hc hF
  have hx' : c • x ∈ ((fun z ↦ c • z) '' S) ∩ ((fun z ↦ c • z) '' U) :=
    ⟨⟨x, hxS, rfl⟩, ⟨x, hxU, rfl⟩⟩
  rw [meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF' hx',
    levelSetMinOp_smul_comp hc (hF.contDiffAt hxU)]
  have hM0 : levelSetMinOp F x = 0 :=
    (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn hF ⟨hxS, hxU⟩).1 (hS_min x hxS)
  rw [hM0, mul_zero]

/-- Isotropic diagonal dilations (`IsUniformWeights g`, `0 < t`) preserve Euclidean minimality. -/
theorem IsEuclideanMinimal.image_diagDilation_of_isUniformWeights {n : ℕ} {g : Fin n → ℝ}
    (hg : IsUniformWeights g) {t : ℝ} (ht : 0 < t)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEuclideanMinimal S) :
    IsEuclideanMinimal (diagDilation g t '' S) := by
  obtain ⟨c, hc⟩ := isUniformWeights_iff_exists_const.1 hg
  have himg : diagDilation g t '' S = (fun x ↦ (t ^ c) • x) '' S := by
    ext y; simp [diagDilation_smul_eq g hc t]
  rw [himg]
  exact hS.image_smul (Real.rpow_pos_of_pos ht c).ne'

end DiagonalDilationFamily

/-! ### 2. Transported defining functions and coordinate derivative transformations -/

section TransportedDefiningFunction

/-- The transported defining function `F_t(y) = F(D_t^{-1} y)` on the dilated domain `D_t U`. -/
def transportedDefiningFun {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F (diagDilation g t⁻¹ y)

theorem transportedDefiningFun_def {n : ℕ} (g : Fin n → ℝ) (t : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    transportedDefiningFun g t F y = F (diagDilation g t⁻¹ y) := by rfl

/-- Evaluating `F_t` at `D_t x` recovers `F(x)` for `0 < t`. -/
@[simp, grind =]
theorem transportedDefiningFun_diagDilation {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    transportedDefiningFun g t F (diagDilation g t x) = F x := by
  rw [transportedDefiningFun_def, diagDilation_inv_apply g ht]

/-- `C^m` smoothness of `F` at `x` transfers to `transportedDefiningFun g t F` at `D_t x`. -/
theorem contDiffAt_transportedDefiningFun {m : WithTop ℕ∞} {n : ℕ} (g : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ m F x) :
    ContDiffAt ℝ m (transportedDefiningFun g t F) (diagDilation g t x) := by
  have hF' : ContDiffAt ℝ m F (diagDilation g t⁻¹ (diagDilation g t x)) := by
    rwa [diagDilation_inv_apply g ht]
  exact hF'.comp (diagDilation g t x) (diagDilation g t⁻¹).contDiff.contDiffAt

/-- Total derivative of `transportedDefiningFun g t F` at `D_t x`: `DF_t(D_t x) = DF(x) ∘ D_t⁻¹`. -/
theorem fderiv_transportedDefiningFun_diagDilation {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (transportedDefiningFun g t F) (diagDilation g t x) =
      (fderiv ℝ F x).comp (diagDilation g t⁻¹) := by
  have hF' : DifferentiableAt ℝ F (diagDilation g t⁻¹ (diagDilation g t x)) := by
    rwa [diagDilation_inv_apply g ht]
  have h1 := fderiv_comp (diagDilation g t x) hF' (diagDilation g t⁻¹).differentiableAt
  rw [diagDilation_inv_apply g ht, (diagDilation g t⁻¹).fderiv] at h1
  exact h1

/-- Gradient transformation law `\nabla F_t(D_t x) = D_t^{-1} \nabla F(x)` for `0 < t`. -/
theorem gradient_transportedDefiningFun_diagDilation {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    gradient (transportedDefiningFun g t F) (diagDilation g t x) =
      diagDilation g t⁻¹ (gradient F x) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_transportedDefiningFun_diagDilation g ht hF,
    ContinuousLinearMap.comp_apply, ← inner_gradient_left, inner_diagDilation_left]

/-- Transport of a regular defining function `F` for `S` on `U` to `F_t` for `D_t S` on `D_t U`. -/
theorem IsRegularDefiningFunction.transported {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) :
    IsRegularDefiningFunction (diagDilation g t '' S) (diagDilation g t '' U)
      (transportedDefiningFun g t F) := by
  let L := diagDilationEquiv g ht
  rw [isRegularDefiningFunction_iff]
  refine ⟨L.toHomeomorph.isOpenMap U hF.isOpen, ?_, ?_, ?_⟩
  · exact hF.contDiffOn.comp (diagDilation g t⁻¹).contDiff.contDiffOn fun y ⟨x, hxU, hy⟩ ↦ by
      rw [← hy, diagDilation_inv_apply g ht]; exact hxU
  · ext y
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
      have hxx' : x = x' := (L.injective hx').symm
      subst hxx'
      exact ⟨⟨x, hx'U, rfl⟩, by
        rw [transportedDefiningFun_diagDilation g ht]; exact hF.eq_zero_of_mem ⟨hxS, hx'U⟩⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hFt0⟩
      rw [transportedDefiningFun_diagDilation g ht] at hFt0
      exact ⟨⟨x, (hF.mem_iff_eq_zero hxU).2 hFt0, rfl⟩, ⟨x, hxU, rfl⟩⟩
  · rintro _ ⟨⟨x, hxS, rfl⟩, ⟨x', hx'U, hx'⟩⟩
    have hxx' : x = x' := (L.injective hx').symm
    subst hxx'
    rw [gradient_transportedDefiningFun_diagDilation g ht (hF.differentiableAt hx'U)]
    exact L.symm.injective.ne_iff' (map_zero _) |>.2 (hF.gradient_ne_zero ⟨hxS, hx'U⟩)

/-- **First-derivative transformation law**:
`(F_t)_i(D_t x) = t^{-g_i} F_i(x)` for `0 < t`. -/
theorem coordPartial_transportedDefiningFun {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (i : Fin n) :
    coordPartial (transportedDefiningFun g t F) i (diagDilation g t x) =
      t ^ (-g i) * coordPartial F i x := by
  rw [coordPartial_def, fderiv_transportedDefiningFun_diagDilation g ht hF,
    ContinuousLinearMap.comp_apply, diagDilation_single, map_smul, smul_eq_mul,
    ← coordPartial_def, Real.inv_rpow ht.le, Real.rpow_neg ht.le]

/-- Hessian bilinear transformation law under `D_t` (`0 < t`):
`D^2 F_t(D_t x)(u, v) = D^2 F(x)(D_t⁻¹ u, D_t⁻¹ v)`. -/
theorem hessianBilin_transportedDefiningFun_diagDilation {n : ℕ} (g : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin (transportedDefiningFun g t F) (diagDilation g t x) u v =
      hessianBilin F x (diagDilation g t⁻¹ u) (diagDilation g t⁻¹ v) := by
  let Dinv := diagDilation g t⁻¹
  let compR := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).flip Dinv
  have hf_eq : fderiv ℝ (transportedDefiningFun g t F) =
      fun z ↦ compR (fderiv ℝ F (Dinv z)) := by
    ext z w
    change fderiv ℝ (F ∘ Dinv) z w = (fderiv ℝ F (Dinv z)).comp Dinv w
    by_cases hFz : DifferentiableAt ℝ F (Dinv z)
    · rw [fderiv_comp z hFz Dinv.differentiableAt, Dinv.fderiv]
    · have hnot : ¬ DifferentiableAt ℝ (F ∘ Dinv) z := by
        intro hd
        have heq : (F ∘ Dinv) ∘ diagDilation g t = F := by
          ext y; exact transportedDefiningFun_diagDilation g ht F y
        have hd' : DifferentiableAt ℝ (F ∘ Dinv) (diagDilation g t (Dinv z)) := by
          rwa [diagDilation_apply_inv g ht]
        have hcomp : DifferentiableAt ℝ ((F ∘ Dinv) ∘ diagDilation g t) (Dinv z) :=
          hd'.comp (Dinv z) (diagDilation g t).differentiableAt
        rw [heq] at hcomp
        exact hFz hcomp
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hFz,
        ContinuousLinearMap.zero_comp]
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (Dinv (diagDilation g t x)) := by
    rw [diagDilation_inv_apply g ht]
    exact (hF.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hcomp2 : fderiv ℝ (fun z ↦ compR (fderiv ℝ F (Dinv z))) (diagDilation g t x) =
      compR.comp ((fderiv ℝ (fderiv ℝ F) (Dinv (diagDilation g t x))).comp Dinv) := by
    have h2 := fderiv_comp (diagDilation g t x) (compR.differentiableAt.comp _ hdF)
      Dinv.differentiableAt
    rw [fderiv_comp (Dinv (diagDilation g t x)) compR.differentiableAt hdF,
      compR.fderiv, Dinv.fderiv] at h2
    exact h2
  rw [hessianBilin_def, hf_eq, hcomp2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, diagDilation_inv_apply g ht]
  simp only [compR, Dinv, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hessianBilin_def]

/-- **Second-derivative transformation law**:
`(F_t)_{ij}(D_t x) = t^{-(g_i + g_j)} F_{ij}(x)` for `0 < t`. -/
theorem coordHessian_transportedDefiningFun {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    coordHessian (transportedDefiningFun g t F) i j (diagDilation g t x) =
      t ^ (-(g i + g j)) * coordHessian F i j x := by
  rw [coordHessian_def, hessianBilin_transportedDefiningFun_diagDilation g ht hF,
    diagDilation_single, diagDilation_single, map_smul, smul_eq_mul, map_smul, smul_apply,
    smul_eq_mul, ← coordHessian_def, Real.inv_rpow ht.le, Real.inv_rpow ht.le,
    Real.rpow_neg ht.le, Real.rpow_add ht, mul_inv]
  ring

end TransportedDefiningFunction

/-! ### 3. Pair coefficients and the diagonal-dilation identity -/

section PairCoefficients

/-- The `(i, j)` pair coefficient `C_{ij}[F](x) = F_j^2 F_{ii} + F_i^2 F_{jj} - 2 F_i F_j F_{ij}`
of `F : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def pairCoeff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  coordPartial F j x ^ 2 * coordHessian F i i x +
    coordPartial F i x ^ 2 * coordHessian F j j x -
    2 * coordPartial F i x * coordPartial F j x * coordHessian F i j x

theorem pairCoeff_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pairCoeff F i j x =
      coordPartial F j x ^ 2 * coordHessian F i i x +
        coordPartial F i x ^ 2 * coordHessian F j j x -
        2 * coordPartial F i x * coordPartial F j x * coordHessian F i j x := by rfl

/-- Diagonal pair coefficients vanish identically: `C_{ii}[F](x) = 0`. -/
@[simp, grind =]
theorem pairCoeff_self {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pairCoeff F i i x = 0 := by
  rw [pairCoeff_def]; ring

/-- Symmetry `C_{ji}[F](x) = C_{ij}[F](x)` at a `C^2` point. -/
theorem pairCoeff_symm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    pairCoeff F j i x = pairCoeff F i j x := by
  rw [pairCoeff_def, pairCoeff_def, coordHessian_comm hF j i]; ring

/-- Germ congruence for `pairCoeff`. -/
theorem pairCoeff_congr_nhds {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : F₁ =ᶠ[𝓝 x] F₂) (i j : Fin n) :
    pairCoeff F₁ i j x = pairCoeff F₂ i j x := by
  rw [pairCoeff_def, pairCoeff_def, coordPartial_congr_nhds h i, coordPartial_congr_nhds h j,
    coordHessian_congr_nhds h i i, coordHessian_congr_nhds h j j, coordHessian_congr_nhds h i j]

private theorem sum_fin_split_Ioi {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, a j) = a i + (∑ j ∈ Finset.Ioi i, a j) + ∑ j ∈ Finset.Iio i, a j := by
  have h1 : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
      Finset.mem_Iio, true_iff]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact Or.inr (Or.inr hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hgt)
  have h2 : i ∉ Finset.Ioi i ∪ Finset.Iio i := by simp
  have h3 : Disjoint (Finset.Ioi i) (Finset.Iio i) := Finset.disjoint_left.2 fun _ hgt hlt ↦
    lt_asymm (Finset.mem_Ioi.1 hgt) (Finset.mem_Iio.1 hlt)
  rw [h1, Finset.sum_insert h2, Finset.sum_union h3]
  ring

private theorem sum_Iio_swap {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j i := by
  have h1 : ∀ i : Fin n, (∑ j ∈ Finset.Iio i, f i j) = ∑ j : Fin n, if j < i then f i j else 0 := by
    intro i
    have hset : Finset.Iio i = Finset.univ.filter (fun j : Fin n ↦ j < i) := by ext j; simp
    rw [hset, Finset.sum_filter]
  have h2 : ∀ i : Fin n, (∑ j ∈ Finset.Ioi i, f j i) = ∑ j : Fin n, if i < j then f j i else 0 := by
    intro i
    have hset : Finset.Ioi i = Finset.univ.filter (fun j : Fin n ↦ i < j) := by ext j; simp
    rw [hset, Finset.sum_filter]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]

/-- Decomposition of a full double sum over `Fin n × Fin n` into diagonal plus upper triangle. -/
theorem sum_univ_pair_eq_diag_add_Ioi {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
  have hrow : ∀ i : Fin n, (∑ j : Fin n, f i j) =
      f i i + (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.Iio i, f i j :=
    fun i ↦ sum_fin_split_Ioi (f i) i
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [sum_Iio_swap f]
  ring

/-- Canonical finite set of ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
def pairIndexSet (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2

@[simp, grind =]
theorem mem_pairIndexSet {n : ℕ} {p : Fin n × Fin n} :
    p ∈ pairIndexSet n ↔ p.1 < p.2 := by
  simp [pairIndexSet]

/-- Reindexing between `pairIndexSet n` and nested `∑ i, ∑ j ∈ Finset.Ioi i`. -/
theorem sum_pairIndexSet {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ pairIndexSet n, f p.1 p.2) = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [pairIndexSet, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : Finset.Ioi i = Finset.univ.filter (fun j : Fin n ↦ i < j) := by ext j; simp
  rw [hset, Finset.sum_filter]

/-- The cardinality of `pairIndexSet n` is `Nat.choose n 2`. -/
theorem card_pairIndexSet (n : ℕ) : (pairIndexSet n).card = Nat.choose n 2 := by
  have hcard : (pairIndexSet n).card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      rw [mem_pairIndexSet] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_pairIndexSet] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      have h4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨_, hscard⟩ := hs
      rw [Finset.card_eq_two] at hscard
      obtain ⟨a, b, hab, rfl⟩ := hscard
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), mem_pairIndexSet.2 hlt, rfl⟩
      · exact absurd rfl hab
      · exact ⟨(b, a), mem_pairIndexSet.2 hgt, Finset.pair_comm b a⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Decomposition of `levelSetMinOp F x` into the sum of pair coefficients `C_{ij}[F](x)` over
all unordered pairs `i < j`. -/
theorem levelSetMinOp_eq_sum_pairCoeff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) :
    levelSetMinOp F x = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, pairCoeff F i j x := by
  rw [levelSetMinOp_def, norm_sq_gradient_eq_sum_sq_coordPartial, laplacian_def,
    hessianBilin_apply_eq_sum_coordHessian, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coordPartial_eq_gradient_apply]
  rw [← Finset.sum_sub_distrib]
  have hrow : ∀ i : Fin n,
      ((∑ j : Fin n, (gradient F x).ofLp i ^ 2 * coordHessian F j j x) -
        ∑ j : Fin n, (gradient F x).ofLp i * (gradient F x).ofLp j * coordHessian F i j x) =
      ∑ j : Fin n, ((gradient F x).ofLp i ^ 2 * coordHessian F j j x -
        (gradient F x).ofLp i * (gradient F x).ofLp j * coordHessian F i j x) := by
    intro i
    rw [← Finset.sum_sub_distrib]
  simp_rw [hrow]
  rw [sum_univ_pair_eq_diag_add_Ioi]
  have hdiag : (∑ i : Fin n, ((gradient F x).ofLp i ^ 2 * coordHessian F i i x -
      (gradient F x).ofLp i * (gradient F x).ofLp i * coordHessian F i i x)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by ring
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairCoeff_def, coordPartial_eq_gradient_apply, coordPartial_eq_gradient_apply,
    coordHessian_comm hF i j]
  ring

/-- Scaling law for `pairCoeff` under positive diagonal dilations (`0 < t`):
`C_{ij}[F_t](D_t x) = t^{-2(g_i + g_j)} C_{ij}[F](x)`. -/
theorem pairCoeff_transportedDefiningFun_diagDilation {n : ℕ} (g : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    pairCoeff (transportedDefiningFun g t F) i j (diagDilation g t x) =
      t ^ (-2 * (g i + g j)) * pairCoeff F i j x := by
  have hF_diff : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  rw [pairCoeff_def,
    coordPartial_transportedDefiningFun g ht hF_diff i,
    coordPartial_transportedDefiningFun g ht hF_diff j,
    coordHessian_transportedDefiningFun g ht hF i i,
    coordHessian_transportedDefiningFun g ht hF j j,
    coordHessian_transportedDefiningFun g ht hF i j,
    pairCoeff_def]
  have hp1 : (t ^ (-g j)) ^ 2 * t ^ (-(g i + g i)) = t ^ (-2 * (g i + g j)) := by
    rw [← Real.rpow_natCast (t ^ (-g j)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  have hp2 : (t ^ (-g i)) ^ 2 * t ^ (-(g j + g j)) = t ^ (-2 * (g i + g j)) := by
    rw [← Real.rpow_natCast (t ^ (-g i)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  have hp3 : t ^ (-g i) * t ^ (-g j) * t ^ (-(g i + g j)) = t ^ (-2 * (g i + g j)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  calc
    (t ^ (-g j) * coordPartial F j x) ^ 2 * (t ^ (-(g i + g i)) * coordHessian F i i x) +
        (t ^ (-g i) * coordPartial F i x) ^ 2 * (t ^ (-(g j + g j)) * coordHessian F j j x) -
        2 * (t ^ (-g i) * coordPartial F i x) * (t ^ (-g j) * coordPartial F j x) *
          (t ^ (-(g i + g j)) * coordHessian F i j x)
      = ((t ^ (-g j)) ^ 2 * t ^ (-(g i + g i))) *
          (coordPartial F j x ^ 2 * coordHessian F i i x) +
        ((t ^ (-g i)) ^ 2 * t ^ (-(g j + g j))) *
          (coordPartial F i x ^ 2 * coordHessian F j j x) -
        (t ^ (-g i) * t ^ (-g j) * t ^ (-(g i + g j))) *
          (2 * coordPartial F i x * coordPartial F j x * coordHessian F i j x) := by ring
    _ = t ^ (-2 * (g i + g j)) *
          (coordPartial F j x ^ 2 * coordHessian F i i x +
            coordPartial F i x ^ 2 * coordHessian F j j x -
            2 * coordPartial F i x * coordPartial F j x * coordHessian F i j x) := by
          rw [hp1, hp2, hp3]; ring

/-- **Diagonal-dilation identity**:
`\mathcal{M}[F_t](D_t x) = \sum_{i < j} t^{-2(g_i + g_j)} C_{ij}[F](x)`. -/
theorem prop_dilationidentity {n : ℕ} (g : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) :
    levelSetMinOp (transportedDefiningFun g t F) (diagDilation g t x) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, t ^ (-2 * (g i + g j)) * pairCoeff F i j x := by
  rw [levelSetMinOp_eq_sum_pairCoeff (contDiffAt_transportedDefiningFun g ht hF)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairCoeff_transportedDefiningFun_diagDilation g ht hF i j

end PairCoefficients

/-! ### 4. Pair tangent vectors and second-fundamental-form identities -/

section PairVectors

/-- The pair tangent vector `V_{ij}(x) = F_j(x) e_i - F_i(x) e_j` of `F` at `x`. -/
def pairVec {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  coordPartial F j x • EuclideanSpace.single i 1 -
    coordPartial F i x • EuclideanSpace.single j 1

theorem pairVec_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pairVec F i j x =
      coordPartial F j x • EuclideanSpace.single i 1 -
        coordPartial F i x • EuclideanSpace.single j 1 := by rfl

@[simp, grind =]
theorem pairVec_self {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pairVec F i i x = 0 := by
  rw [pairVec_def, sub_self]

/-- Antisymmetry `V_{ji}(x) = -V_{ij}(x)`. -/
theorem pairVec_swap {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pairVec F j i x = -pairVec F i j x := by
  rw [pairVec_def, pairVec_def, neg_sub]

/-- Three-index linear relation `F_m V_{ij} = F_i V_{mj} - F_j V_{mi}` among pair vectors. -/
theorem pairVec_linear_relation {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (m i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial F m x • pairVec F i j x =
      coordPartial F i x • pairVec F m j x - coordPartial F j x • pairVec F m i x := by
  ext k
  simp only [pairVec_def, EuclideanSpace.single, PiLp.single_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Every pair vector `V_{ij}(x)` is orthogonal to `gradient F x`. -/
theorem inner_pairVec_gradient {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪pairVec F i j x, gradient F x⟫ = 0 := by
  rw [pairVec_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    ← coordPartial_eq_gradient_apply, ← coordPartial_eq_gradient_apply]
  ring

@[simp, grind =]
theorem fderiv_pairVec_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ F x (pairVec F i j x) = 0 := by
  rw [← inner_gradient_left, real_inner_comm, inner_pairVec_gradient]

/-- Along `S ∩ U`, every pair vector `V_{ij}(x)` lies in `hypersurfaceTangentSpace S x`. -/
theorem pairVec_mem_hypersurfaceTangentSpace {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (i j : Fin n) :
    pairVec F i j x ∈ hypersurfaceTangentSpace S x := by
  rw [hypersurfaceTangentSpace_eq_orthogonal_gradient hF hx,
    Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  exact inner_pairVec_gradient F i j x

/-- **Pair-vector Hessian identity** (`\label{eq:CijII}`, first equality):
`C_{ij}[F](x) = \mathrm{Hess}\,F(x)(V_{ij}(x), V_{ij}(x))` at a `C^2` point. -/
theorem pairCoeff_eq_hessianBilin_pairVec {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (i j : Fin n) :
    pairCoeff F i j x = hessianBilin F x (pairVec F i j x) (pairVec F i j x) := by
  simp only [pairVec_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    ← coordHessian_def, coordHessian_comm hF j i, pairCoeff_def]
  ring

/-- **Pair-vector second-fundamental-form identity** (`\label{eq:CijII}`, second equality):
along `S ∩ U`, `C_{ij}[F](x) = |\nabla F(x)| \, II_{\nu}(V_{ij}(x), V_{ij}(x))` with
`\nu = -|\nabla F(x)|^{-1} \nabla F(x)`. -/
theorem pairCoeff_eq_norm_gradient_mul_secondFundamentalFormScalar {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (i j : Fin n) :
    pairCoeff F i j x =
      ‖gradient F x‖ *
        secondFundamentalFormScalar S x (-(‖gradient F x‖⁻¹ • gradient F x))
          ⟨pairVec F i j x, pairVec_mem_hypersurfaceTangentSpace hF hx i j⟩
          ⟨pairVec F i j x, pairVec_mem_hypersurfaceTangentSpace hF hx i j⟩ := by
  have hnorm : ‖gradient F x‖ ≠ 0 := norm_ne_zero_iff.mpr (hF.gradient_ne_zero hx)
  rw [secondFundamentalFormScalar_neg_unitNormal_eq hF hx, mul_div_cancel₀ _ hnorm,
    pairCoeff_eq_hessianBilin_pairVec (hF.contDiffAt hx.2) i j]

/-- **Pair-vector projection trace identity**:
`\sum_{i < j} \langle V_{ij}, u \rangle \langle V_{ij}, v \rangle` equals
`|\nabla F|^2 \langle u, v \rangle - \langle \nabla F, u \rangle \langle \nabla F, v \rangle`. -/
theorem sum_pairVec_inner_mul_inner {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ⟪pairVec F i j x, u⟫ * ⟪pairVec F i j x, v⟫) =
      ‖gradient F x‖ ^ 2 * ⟪u, v⟫ - ⟪gradient F x, u⟫ * ⟪gradient F x, v⟫ := by
  let T : Fin n → Fin n → ℝ := fun i j ↦
    (coordPartial F j x * u i - coordPartial F i x * u j) *
      (coordPartial F j x * v i - coordPartial F i x * v j)
  have hT_eq : ∀ i j, ⟪pairVec F i j x, u⟫ * ⟪pairVec F i j x, v⟫ = T i j := by
    intro i j
    simp only [T, pairVec_def, inner_sub_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  simp_rw [hT_eq]
  have hfull : (∑ i : Fin n, ∑ j : Fin n, T i j) =
      2 * (‖gradient F x‖ ^ 2 * ⟪u, v⟫ - ⟪gradient F x, u⟫ * ⟪gradient F x, v⟫) := by
    have hexp : ∀ i j, T i j =
        coordPartial F j x ^ 2 * (u i * v i) + coordPartial F i x ^ 2 * (u j * v j) -
          (coordPartial F i x * u i) * (coordPartial F j x * v j) -
          (coordPartial F j x * u j) * (coordPartial F i x * v i) :=
      fun _ _ ↦ by dsimp only [T]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, coordPartial F j x ^ 2 * (u i * v i)) =
        ‖gradient F x‖ ^ 2 * ⟪u, v⟫ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, norm_sq_gradient_eq_sum_sq_coordPartial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, coordPartial F i x ^ 2 * (u j * v j)) =
        ‖gradient F x‖ ^ 2 * ⟪u, v⟫ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, norm_sq_gradient_eq_sum_sq_coordPartial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, (coordPartial F i x * u i) * (coordPartial F j x * v j)) =
        ⟪gradient F x, u⟫ * ⟪gradient F x, v⟫ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, coordPartial_eq_gradient_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hs4 : (∑ i : Fin n, ∑ j : Fin n, (coordPartial F j x * u j) * (coordPartial F i x * v i)) =
        ⟪gradient F x, u⟫ * ⟪gradient F x, v⟫ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, coordPartial_eq_gradient_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hs1, hs2, hs3, hs4]; ring
  rw [sum_univ_pair_eq_diag_add_Ioi] at hfull
  have hdiag : (∑ i : Fin n, T i i) = 0 := Finset.sum_eq_zero fun _ _ ↦ by dsimp only [T]; ring
  have hsymm : ∀ i j, T i j + T j i = 2 * T i j := fun _ _ ↦ by dsimp only [T]; ring
  simp_rw [hsymm, ← Finset.mul_sum] at hfull
  rw [hdiag, zero_add] at hfull
  linarith

/-- **Pair-vector expansion of the level-set minimality operator**:
`\mathcal{M}[F](x) = \sum_{i < j} \mathrm{Hess}\,F(x)(V_{ij}(x), V_{ij}(x))`. -/
theorem levelSetMinOp_eq_sum_hessianBilin_pairVec {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) :
    levelSetMinOp F x =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        hessianBilin F x (pairVec F i j x) (pairVec F i j x) := by
  rw [levelSetMinOp_eq_sum_pairCoeff hF]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairCoeff_eq_hessianBilin_pairVec hF i j

end PairVectors

/-! ### 5. Gauge covariance of pair coefficients and the minimality operator -/

section GaugeCovariance

/-- **Gauge covariance of pair coefficients** (`\label{eq:gauge}`, second identity):
when `F(x) = 0`, `C_{ij}[\psi F](x) = \psi(x)^3 C_{ij}[F](x)`. -/
theorem pairCoeff_mul_of_eq_zero {n : ℕ} {ψ F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x) (hF : ContDiffAt ℝ 2 F x)
    (hFx : F x = 0) (i j : Fin n) :
    pairCoeff (fun z ↦ ψ z * F z) i j x = ψ x ^ 3 * pairCoeff F i j x := by
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hF_diff : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hp : ∀ k, coordPartial (fun z ↦ ψ z * F z) k x = ψ x * coordPartial F k x := by
    intro k
    rw [coordPartial_mul hψ_diff hF_diff k, hFx, zero_mul, add_zero]
  have hh : ∀ a b, coordHessian (fun z ↦ ψ z * F z) a b x =
      ψ x * coordHessian F a b x + coordPartial ψ a x * coordPartial F b x +
        coordPartial F a x * coordPartial ψ b x := by
    intro a b
    rw [coordHessian_def, hessianBilin_mul_apply hψ hF, hFx, zero_mul, add_zero,
      ← coordHessian_def, ← coordPartial_def, ← coordPartial_def, ← coordPartial_def,
      ← coordPartial_def]
  rw [pairCoeff_def, hp i, hp j, hh i i, hh j j, hh i j, pairCoeff_def]
  ring

/-- **Gauge covariance of the level-set minimality operator** (`\label{eq:gauge}`, first identity):
when `F(x) = 0`, `\mathcal{M}[\psi F](x) = \psi(x)^3 \mathcal{M}[F](x)`. -/
theorem levelSetMinOp_mul_of_eq_zero {n : ℕ} {ψ F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x) (hF : ContDiffAt ℝ 2 F x)
    (hFx : F x = 0) :
    levelSetMinOp (fun z ↦ ψ z * F z) x = ψ x ^ 3 * levelSetMinOp F x := by
  rw [levelSetMinOp_eq_sum_pairCoeff (hψ.mul hF), levelSetMinOp_eq_sum_pairCoeff hF,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairCoeff_mul_of_eq_zero hψ hF hFx i j

private theorem pairCoeff_eq_zero_iff_secondFundamentalFormVec_eq_zero {n : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U)
    (i j : Fin n) :
    pairCoeff F i j x = 0 ↔
      secondFundamentalFormVec S x
        ⟨pairVec F i j x, pairVec_mem_hypersurfaceTangentSpace hF hx i j⟩
        ⟨pairVec F i j x, pairVec_mem_hypersurfaceTangentSpace hF hx i j⟩ = 0 := by
  have hg : gradient F x ≠ 0 := hF.gradient_ne_zero hx
  have hnorm2 : ‖gradient F x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [secondFundamentalFormVec_eq_of_isRegularDefiningFunction hF hx,
    ← pairCoeff_eq_hessianBilin_pairVec (hF.contDiffAt hx.2) i j, smul_eq_zero]
  simp [hnorm2, hg]

/-- **Defining-function independence of `C_{ij}[F](x) = 0`**: for any two regular defining
functions `F₁, F₂` of `S` near `x`, `C_{ij}[F₁](x) = 0 ↔ C_{ij}[F₂](x) = 0`. -/
theorem pairCoeff_eq_zero_iff_of_isRegularDefiningFunction {n : ℕ}
    {S U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₁ : IsRegularDefiningFunction S U₁ F₁) (hF₂ : IsRegularDefiningFunction S U₂ F₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ (U₁ ∩ U₂)) (i j : Fin n) :
    pairCoeff F₁ i j x = 0 ↔ pairCoeff F₂ i j x = 0 := by
  have hx₁ : x ∈ S ∩ U₁ := ⟨hx.1, hx.2.1⟩
  have hx₂ : x ∈ S ∩ U₂ := ⟨hx.1, hx.2.2⟩
  have hgrad₂_mem : gradient F₂ x ∈ ℝ ∙ gradient F₁ x := by
    rw [← orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF₁ hx₁,
      orthogonal_hypersurfaceTangentSpace_eq_span_gradient hF₂ hx₂]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hgrad₂_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hF₂.gradient_ne_zero hx₂ hc.symm
  have hV_eq : pairVec F₂ i j x = c • pairVec F₁ i j x := by
    ext k
    simp only [pairVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      coordPartial_eq_gradient_apply, ← hc]
    ring
  let v₁ : hypersurfaceTangentSpace S x :=
    ⟨pairVec F₁ i j x, pairVec_mem_hypersurfaceTangentSpace hF₁ hx₁ i j⟩
  let v₂ : hypersurfaceTangentSpace S x :=
    ⟨pairVec F₂ i j x, pairVec_mem_hypersurfaceTangentSpace hF₂ hx₂ i j⟩
  have hv_sub : v₂ = c • v₁ := Subtype.ext hV_eq
  rw [pairCoeff_eq_zero_iff_secondFundamentalFormVec_eq_zero hF₁ hx₁ i j,
    pairCoeff_eq_zero_iff_secondFundamentalFormVec_eq_zero hF₂ hx₂ i j]
  change secondFundamentalFormVec S x v₁ v₁ = 0 ↔ secondFundamentalFormVec S x v₂ v₂ = 0
  rw [hv_sub, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_zero]
  simp [hc_ne]

end GaugeCovariance

/-! ### 6. Pair-sum nonresonance -/

section PairSumNonresonance

/-- A weight tuple `g : Fin n → ℝ` is **pair-sum nonresonant** if `g_i + g_j = g_k + g_ℓ` for
ordered pairs `i < j` and `k < ℓ` implies `(i, j) = (k, ℓ)`. -/
def IsPairSumNonresonant {n : ℕ} (g : Fin n → ℝ) : Prop :=
  ∀ ⦃i₁ j₁ i₂ j₂ : Fin n⦄, i₁ < j₁ → i₂ < j₂ →
    g i₁ + g j₁ = g i₂ + g j₂ → i₁ = i₂ ∧ j₁ = j₂

theorem isPairSumNonresonant_def {n : ℕ} (g : Fin n → ℝ) :
    IsPairSumNonresonant g ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin n⦄, i₁ < j₁ → i₂ < j₂ →
        g i₁ + g j₁ = g i₂ + g j₂ → i₁ = i₂ ∧ j₁ = j₂ := by rfl

@[simp, grind =]
theorem isPairSumNonresonant_iff {n : ℕ} {g : Fin n → ℝ} :
    IsPairSumNonresonant g ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin n⦄, i₁ < j₁ → i₂ < j₂ →
        g i₁ + g j₁ = g i₂ + g j₂ → i₁ = i₂ ∧ j₁ = j₂ := by rfl

/-- Unordered-pair formulation of `IsPairSumNonresonant`. -/
theorem isPairSumNonresonant_iff_ne {n : ℕ} {g : Fin n → ℝ} :
    IsPairSumNonresonant g ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin n⦄, i₁ ≠ j₁ → i₂ ≠ j₂ → g i₁ + g j₁ = g i₂ + g j₂ →
        (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  constructor
  · intro hg i₁ j₁ i₂ j₂ hne₁ hne₂ hsum
    rcases lt_trichotomy i₁ j₁ with h1 | rfl | h1
    · rcases lt_trichotomy i₂ j₂ with h2 | rfl | h2
      · exact Or.inl (hg h1 h2 hsum)
      · exact absurd rfl hne₂
      · obtain ⟨rfl, rfl⟩ := hg h1 h2 (hsum.trans (add_comm _ _))
        exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne₁
    · rcases lt_trichotomy i₂ j₂ with h2 | rfl | h2
      · obtain ⟨rfl, rfl⟩ := hg h1 h2 ((add_comm _ _).trans hsum)
        exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne₂
      · obtain ⟨rfl, rfl⟩ := hg h1 h2 ((add_comm _ _).trans (hsum.trans (add_comm _ _)))
        exact Or.inl ⟨rfl, rfl⟩
  · intro hg i₁ j₁ i₂ j₂ h1 h2 hsum
    rcases hg h1.ne h2.ne hsum with h | ⟨rfl, rfl⟩
    · exact h
    · omega

/-- Under pair-sum nonresonance, the pair-sum function `p ↦ g p.1 + g p.2` is injective on
`pairIndexSet n`. -/
theorem IsPairSumNonresonant.injOn_pairIndexSet {n : ℕ} {g : Fin n → ℝ}
    (hg : IsPairSumNonresonant g) :
    Set.InjOn (fun p : Fin n × Fin n ↦ g p.1 + g p.2) (pairIndexSet n) := by
  intro p₁ hp₁ p₂ hp₂ hsum
  rw [Finset.mem_coe, mem_pairIndexSet] at hp₁ hp₂
  obtain ⟨h1, h2⟩ := hg hp₁ hp₂ hsum
  exact Prod.ext h1 h2

/-- Under pair-sum nonresonance, the exponent function `p ↦ 2 * (g p.1 + g p.2)` is injective on
`pairIndexSet n`. -/
theorem IsPairSumNonresonant.injOn_two_mul_pairIndexSet {n : ℕ} {g : Fin n → ℝ}
    (hg : IsPairSumNonresonant g) :
    Set.InjOn (fun p : Fin n × Fin n ↦ 2 * (g p.1 + g p.2)) (pairIndexSet n) := by
  intro p₁ hp₁ p₂ hp₂ hsum
  exact hg.injOn_pairIndexSet hp₁ hp₂ (by linarith)

/-- For `3 ≤ n`, pair-sum nonresonance implies that all weights `g i` are pairwise distinct. -/
theorem IsPairSumNonresonant.injective {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg : IsPairSumNonresonant g) : Function.Injective g := by
  intro a b hab
  by_contra hne
  have hne' : a ≠ b := hne
  have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
    have h1 : (Finset.univ.erase a).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have h2 : ((Finset.univ.erase a).erase b).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne'.symm, Finset.mem_univ b⟩), h1]
      omega
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hcard
  rw [Finset.mem_erase, Finset.mem_erase] at hc
  obtain ⟨hcb, hca, _⟩ := hc
  have hsum : g a + g c = g b + g c := by rw [hab]
  rcases (isPairSumNonresonant_iff_ne.1 hg) hca.symm hcb.symm hsum with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hne' rfl
  · exact hca rfl

/-- **Three-weight equivalence**: for `n = 3`, pair-sum nonresonance is
equivalent to pairwise distinctness of the weights. -/
theorem isPairSumNonresonant_fin3_iff (g : Fin 3 → ℝ) :
    IsPairSumNonresonant g ↔ Function.Injective g := by
  refine ⟨IsPairSumNonresonant.injective (by norm_num), fun hinj i₁ j₁ i₂ j₂ h1 h2 hsum ↦ ?_⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h1 h2 hsum ⊢
  all_goals first
    | omega
    | { simp; done }
    | { have h : g 1 = g 2 := by linarith
        exact absurd (hinj h) (by decide) }
    | { have h : g 0 = g 2 := by linarith
        exact absurd (hinj h) (by decide) }
    | { have h : g 0 = g 1 := by linarith
        exact absurd (hinj h) (by decide) }

end PairSumNonresonance

end Papers.arxiv_2609_00668
end
