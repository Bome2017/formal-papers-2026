module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary
public import Papers.arxiv_2609_06348.OrthogonalGrassmannian
public import Papers.arxiv_2609_06348.PositiveImage

import Mathlib.Data.Matrix.Basis
import Papers.arxiv_2609_06348.BoundaryCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fixed Null Kernel Subspace and Global Incidence via the Hopf Boundary Lemma

Section 5 (`\section{From one boundary point to a fixed subspace}`) of Yun Gao, *A High-Rank Gap
Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

1. **Left kernel subspace `N_{Z₀}` and fixed null space `K`**:
   from the boundary multiplier `M₀ = ℳ_{Z₀}` and `W₀ = F Z₀ ∈ Matrix.shilovBoundary r' s'`,
   define `leftKernel M₀ = {v | v ᵥ* M₀ 1 = 0}` and its row-graph lift
   `fixedNullSubspace M₀ W₀ = Submodule.map (graphVec W₀) (leftKernel M₀)`. When `M₀` admits the
   rank-`g` congruence factorization `M₀ T = ∑ μ, A μ * T * (A μ)ᴴ`, every `v ∈ leftKernel M₀`
   annihilates `M₀ T` for all `T` (`\eqref{eq:annihilate-normal}`), `fixedNullSubspace M₀ W₀` is
   null, and `finrank ℂ (fixedNullSubspace M₀ W₀) = r' - (M₀ 1).rank ≥ r' - g * r`.
2. **Radial normal derivative and fixed incidence**: along the
   Potapov–Hua analytic disc `γ = shilovAnalyticDisc r s Z Z₀` connecting a point
   `Z ∈ Matrix.typeIDomain r s` to `Z₀ ∈ Matrix.shilovBoundary r s`, the radial quotient
   `((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ)` converges as `t → 1⁻` to `ℳ_{Z₀}(D_γ)`
   (`\eqref{eq:target-normal-derivative}`). Applying the scalar unit-disc Hopf boundary lemma to the
   nonnegative superharmonic deficit `u_v(ζ) = ‖v‖² - ‖v F(γ(ζ))‖²` forces `v F(Z) = v F(Z₀)` on
   `Matrix.typeIDomain r s`, hence throughout the connected neighborhood `U` by the holomorphic
   identity principle, proving `fixedNullSubspace M₀ (F Z₀) ≤ rowGraphSubspace (F Z)` for all
   `Z ∈ U` (`\eqref{eq:fixed-incidence}`).

## Main declarations

* `Papers.arxiv_2609_06348.leftKernel`: left kernel `{v | v ᵥ* M₀ 1 = 0}` of `M₀(I_r)`.
* `Papers.arxiv_2609_06348.fixedNullSubspace`: lifted null subspace `K` in `Fin r' ⊕ Fin s' → ℂ`.
* `Papers.arxiv_2609_06348.annihilate_of_mem_leftKernel`: `v ᵥ* M₀ T = 0` for every matrix `T`
  (`\eqref{eq:annihilate-normal}`).
* `Papers.arxiv_2609_06348.null_kernel_subspace`: Lemma 5.1: nullity,
  dimension equality, and lower bound `r' - g * r ≤ finrank ℂ K`.
* `Papers.arxiv_2609_06348.tendsto_one_sub_image_shilovAnalyticDisc_div`: radial boundary defect
  derivative limit `\eqref{eq:target-normal-derivative}`.
* `fixedNullSubspace_le_rowGraphSubspace`: Proposition 5.2: `K ≤ rowGraphSubspace (F Z)` for all
  `Z ∈ U`.

## Source correspondence

* Section 5, Lemma and `\eqref{eq:annihilate-normal}`:
  `leftKernel`, `fixedNullSubspace`, `annihilate_of_mem_leftKernel`, `null_kernel_subspace`.
* Section 5, Proposition, `\eqref{eq:target-normal-derivative}`,
  and `\eqref{eq:fixed-incidence}`: `tendsto_one_sub_image_shilovAnalyticDisc_div`,
  `fixedNullSubspace_le_rowGraphSubspace`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_06348

section NullKernel

/-- Left kernel `N_{Z₀} = {v ∈ Fin r' → ℂ | v ᵥ* M₀ 1 = 0}` of `M₀(I_r)`. -/
def leftKernel {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :
    Submodule ℂ (Fin r' → ℂ) where
  carrier := {v | v ᵥ* M₀ 1 = 0}
  zero_mem' := Matrix.zero_vecMul _
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.add_vecMul, ha, hb, add_zero]
  smul_mem' c _ hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [Matrix.smul_vecMul, hv, smul_zero]

/-- Definitional unfolding of `leftKernel`. -/
theorem leftKernel_def {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :
    (leftKernel M₀ : Set (Fin r' → ℂ)) = {v | v ᵥ* M₀ 1 = 0} := by
  rfl

@[simp, grind =]
theorem mem_leftKernel_iff {r r' : ℕ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ} {v : Fin r' → ℂ} :
    v ∈ leftKernel M₀ ↔ v ᵥ* M₀ 1 = 0 := by
  rfl

/-- `leftKernel M₀` equals `LinearMap.ker (M₀ 1).vecMulLinear`. -/
theorem leftKernel_eq_ker_vecMulLinear {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :
    leftKernel M₀ = LinearMap.ker (M₀ 1).vecMulLinear := by
  ext v
  simp [LinearMap.mem_ker]

/-- Fixed null subspace `K = span {[v, v W₀] : v ∈ N_{Z₀}}` inside `Fin r' ⊕ Fin s' → ℂ`. -/
def fixedNullSubspace {r r' s' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)
    (W₀ : Matrix (Fin r') (Fin s') ℂ) :
    Submodule ℂ (Fin r' ⊕ Fin s' → ℂ) :=
  Submodule.map (graphVec W₀) (leftKernel M₀)

/-- Definitional unfolding of `fixedNullSubspace`. -/
theorem fixedNullSubspace_def {r r' s' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)
    (W₀ : Matrix (Fin r') (Fin s') ℂ) :
    fixedNullSubspace M₀ W₀ = Submodule.map (graphVec W₀) (leftKernel M₀) := by
  rfl

@[simp, grind =]
theorem mem_fixedNullSubspace_iff {r r' s' : ℕ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    {W₀ : Matrix (Fin r') (Fin s') ℂ} {ξ : Fin r' ⊕ Fin s' → ℂ} :
    ξ ∈ fixedNullSubspace M₀ W₀ ↔ ∃ v ∈ leftKernel M₀, graphVec W₀ v = ξ := by
  rfl

private lemma dotProduct_star_self_re_eq_zero_iff {n : ℕ} (w : Fin n → ℂ) :
    (w ⬝ᵥ star w).re = 0 ↔ w = 0 := by
  constructor
  · intro hw
    have hre : ∑ i : Fin n, Complex.normSq (w i) = 0 := by
      simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
        Complex.ofReal_re] using hw
    have hsq : ∀ i : Fin n, Complex.normSq (w i) = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (w j))).mp hre i
        (Finset.mem_univ i)
    ext i
    exact Complex.normSq_eq_zero.mp (hsq i)
  · intro hw
    simp [hw]

private lemma dotProduct_star_self_re_nonneg {n : ℕ} (w : Fin n → ℂ) :
    0 ≤ (w ⬝ᵥ star w).re := by
  simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re] using Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (w i)

/-- **Full-matrix annihilation.** When `M₀` admits a congruence factorization
`M₀ T = ∑ μ, A μ * T * (A μ)ᴴ`, every `v ∈ leftKernel M₀` satisfies `v ᵥ* M₀ T = 0` for all
`T : Matrix (Fin r) (Fin r) ℂ`. -/
theorem annihilate_of_mem_leftKernel {r r' g : ℕ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    {A : Fin g → Matrix (Fin r') (Fin r) ℂ}
    (hFac : ∀ T : Matrix (Fin r) (Fin r) ℂ, M₀ T = ∑ μ : Fin g, A μ * T * (A μ)ᴴ)
    {v : Fin r' → ℂ} (hv : v ∈ leftKernel M₀) (T : Matrix (Fin r) (Fin r) ℂ) :
    v ᵥ* M₀ T = 0 := by
  have hv1 : v ᵥ* M₀ 1 = 0 := hv
  have hsum_dot : (∑ μ : Fin g, (v ᵥ* A μ) ⬝ᵥ star (v ᵥ* A μ)).re = 0 := by
    have h0 : ((v ᵥ* M₀ 1) ⬝ᵥ star v).re = 0 := by rw [hv1, zero_dotProduct, Complex.zero_re]
    have heq : (v ᵥ* M₀ 1) ⬝ᵥ star v = ∑ μ : Fin g, (v ᵥ* A μ) ⬝ᵥ star (v ᵥ* A μ) := by
      rw [hFac 1, Matrix.vecMul_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Matrix.mul_one, star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rwa [heq] at h0
  have hsum_re : ∑ μ : Fin g, ((v ᵥ* A μ) ⬝ᵥ star (v ᵥ* A μ)).re = 0 := by
    simpa [Complex.re_sum] using hsum_dot
  have hvA : ∀ μ : Fin g, v ᵥ* A μ = 0 := fun μ ↦ by
    have hμ : ((v ᵥ* A μ) ⬝ᵥ star (v ᵥ* A μ)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ dotProduct_star_self_re_nonneg _).mp hsum_re μ
        (Finset.mem_univ μ)
    exact (dotProduct_star_self_re_eq_zero_iff _).mp hμ
  rw [hFac T, Matrix.vecMul_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvA μ,
    Matrix.zero_vecMul, Matrix.zero_vecMul]

private lemma rank_sum_le_sum_rank {ι m n : Type*} [Fintype n] (s : Finset ι)
    (B : ι → Matrix m n ℂ) :
    (∑ μ ∈ s, B μ).rank ≤ ∑ μ ∈ s, (B μ).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Fixed null kernel subspace.** Suppose `W₀ ∈ Matrix.shilovBoundary r' s'` and
`M₀ T = ∑ μ : Fin g, A μ * T * (A μ)ᴴ`. Then:
1. `fixedNullSubspace M₀ W₀` is a null subspace;
2. `Module.finrank ℂ (fixedNullSubspace M₀ W₀) = Module.finrank ℂ (leftKernel M₀)` and
   `Module.finrank ℂ (leftKernel M₀) = r' - (M₀ 1).rank`;
3. `r' - g * r ≤ Module.finrank ℂ (fixedNullSubspace M₀ W₀)`;
4. every `v ∈ leftKernel M₀` satisfies `v ᵥ* M₀ T = 0` for all `T`. -/
theorem null_kernel_subspace {r r' s' g : ℕ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    {W₀ : Matrix (Fin r') (Fin s') ℂ} (hW₀ : W₀ ∈ shilovBoundary r' s')
    {A : Fin g → Matrix (Fin r') (Fin r) ℂ}
    (hFac : ∀ T : Matrix (Fin r) (Fin r) ℂ, M₀ T = ∑ μ : Fin g, A μ * T * (A μ)ᴴ) :
    IsNullSubspace (fixedNullSubspace M₀ W₀) ∧
      Module.finrank ℂ (fixedNullSubspace M₀ W₀) = Module.finrank ℂ (leftKernel M₀) ∧
      Module.finrank ℂ (leftKernel M₀) = r' - (M₀ 1).rank ∧
      r' - g * r ≤ Module.finrank ℂ (fixedNullSubspace M₀ W₀) ∧
      (∀ v ∈ leftKernel M₀, ∀ T : Matrix (Fin r) (Fin r) ℂ, v ᵥ* M₀ T = 0) := by
  have hK_le : fixedNullSubspace M₀ W₀ ≤ rowGraphSubspace W₀ := by
    rintro ξ ⟨v, _, rfl⟩
    exact graphVec_mem_rowGraphSubspace W₀ v
  have hK_null : IsNullSubspace (fixedNullSubspace M₀ W₀) := by
    have hW_null : IsNullSubspace (rowGraphSubspace W₀) :=
      isNullSubspace_rowGraphSubspace_iff.mpr hW₀
    rw [isNullSubspace_def] at hW_null ⊢
    exact fun ξ hξ η hη ↦ hW_null ξ (hK_le hξ) η (hK_le hη)
  have hfin_eq : Module.finrank ℂ (fixedNullSubspace M₀ W₀) = Module.finrank ℂ (leftKernel M₀) := by
    have hinj : Function.Injective (graphVec W₀) := injective_graphVec W₀
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (graphVec W₀) hinj (leftKernel M₀)).symm
  have hrank_add : (M₀ 1).rank + Module.finrank ℂ (leftKernel M₀) = r' := by
    have hlin : (M₀ 1).vecMulLinear = (M₀ 1)ᵀ.mulVecLin :=
      LinearMap.ext fun u ↦ (Matrix.mulVec_transpose (M₀ 1) u).symm
    have hrk := LinearMap.finrank_range_add_finrank_ker (M₀ 1).vecMulLinear
    rw [← leftKernel_eq_ker_vecMulLinear, Module.finrank_pi, Fintype.card_fin] at hrk
    have hrng : Module.finrank ℂ (LinearMap.range (M₀ 1).vecMulLinear) = (M₀ 1).rank := by
      rw [hlin, ← Matrix.rank, Matrix.rank_transpose]
    rwa [hrng] at hrk
  have hdim_N : Module.finrank ℂ (leftKernel M₀) = r' - (M₀ 1).rank := by omega
  have hrank_le : (M₀ 1).rank ≤ g * r := by
    calc (M₀ 1).rank
        = (∑ μ : Fin g, A μ * (A μ)ᴴ).rank := by
          rw [hFac 1]; simp only [Matrix.mul_one]
      _ ≤ ∑ μ : Fin g, (A μ * (A μ)ᴴ).rank := rank_sum_le_sum_rank Finset.univ _
      _ = ∑ μ : Fin g, (A μ).rank := by
          simp_rw [Matrix.rank_self_mul_conjTranspose]
      _ ≤ ∑ _ : Fin g, r := Finset.sum_le_sum fun μ _ ↦ by
          simpa using (A μ).rank_le_card_width
      _ = g * r := by simp
  refine ⟨hK_null, hfin_eq, hdim_N, ?_, fun v hv T ↦ annihilate_of_mem_leftKernel hFac hv T⟩
  omega

end NullKernel

section FixedIncidence

private noncomputable def vecMulToEuclideanCLM {r' s' : ℕ} (v : Fin r' → ℂ) :
    Matrix (Fin r') (Fin s') ℂ →L[ℂ] EuclideanSpace ℂ (Fin s') :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (v ᵥ* M)
      map_add' := fun M₁ M₂ ↦ by ext j; simp [Matrix.vecMul_add]
      map_smul' := fun c M ↦ by ext j; simp [Matrix.vecMul_smul] }

private lemma norm_sq_vecMul_deficit {r' s' : ℕ} (v : Fin r' → ℂ)
    (M : Matrix (Fin r') (Fin s') ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (v ᵥ* M)‖ ^ 2 =
      ((v ᵥ* (1 - M * Mᴴ)) ⬝ᵥ star v).re := by
  have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = (v ⬝ᵥ star v).re := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]
  have hvM_sq : ‖WithLp.toLp 2 (v ᵥ* M)‖ ^ 2 = ((v ᵥ* M) ⬝ᵥ star (v ᵥ* M)).re := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]
  have hprod : (v ᵥ* (1 - M * Mᴴ)) ⬝ᵥ star v = v ⬝ᵥ star v - (v ᵥ* M) ⬝ᵥ star (v ᵥ* M) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_dotProduct, ← Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, ← star_vecMul]
  rw [hv_sq, hvM_sq, hprod, Complex.sub_re]

private lemma linearMap_real_smul {m n p q : ℕ}
    (T : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ) (c : ℝ)
    (x : Matrix (Fin m) (Fin n) ℂ) :
    T (c • x) = c • T x := by
  have hc : c • x = (c : ℂ) • x := by ext i j; simp [Complex.real_smul]
  rw [hc, map_smul]
  ext i j
  simp [Complex.real_smul]

/-- **Target radial normal derivative.** Along the Potapov–Hua analytic disc
`γ = shilovAnalyticDisc r s Z Z₀` (`Z ∈ Matrix.typeIDomain r s`,
`Z₀ ∈ Matrix.shilovBoundary r s`), the radial target defect quotient
`((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ)` converges as `t → 1⁻` to
`ℳ_diag Z₀ (shilovDiscDefect r s Z Z₀)`. -/
theorem tendsto_one_sub_image_shilovAnalyticDisc_div {r s r' s' : ℕ}
    {U U₀ : Set (Matrix (Fin r) (Fin s) ℂ)} (hU_open : IsOpen U) (hU₀_open : IsOpen U₀)
    (hU_cl : closure (typeIDomain r s) ⊆ U)
    {Z Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ typeIDomain r s)
    (hZ₀ : Z₀ ∈ shilovBoundary r s) (hZ₀U₀ : Z₀ ∈ U₀)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    {ℳ_diag : Matrix (Fin r) (Fin s) ℂ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)}
    (hℳ_eq : ∀ W ∈ U₀, ℳ_diag W (1 - W * Wᴴ) = 1 - F W * (F W)ᴴ)
    (hℳ_cont : ∀ K : Matrix (Fin r) (Fin r) ℂ, ContinuousOn (fun W ↦ ℳ_diag W K) U₀) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((1 - t)⁻¹ : ℝ) •
          (1 - F (shilovAnalyticDisc r s Z Z₀ t) * (F (shilovAnalyticDisc r s Z Z₀ t))ᴴ))
      (𝓝[<] 1) (𝓝 (ℳ_diag Z₀ (shilovDiscDefect r s Z Z₀))) := by
  let γ := shilovAnalyticDisc r s Z Z₀
  let D_γ := shilovDiscDefect r s Z Z₀
  obtain ⟨W, hW_open, hW_sub, hγ_diff, -⟩ :=
    exists_open_superset_closedBall_shilovAnalyticDisc hZ hZ₀ hU_open hU_cl
  have h1_W : (1 : ℂ) ∈ W := hW_sub (by simp)
  have hγ_cont1 : ContinuousAt γ 1 := hγ_diff.continuousOn.continuousAt (hW_open.mem_nhds h1_W)
  have hγ_real_tend : Tendsto (fun t : ℝ ↦ γ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 Z₀) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rw [← shilovAnalyticDisc_one hZ hZ₀]
    exact hγ_cont1.tendsto.comp h1
  let K : ℝ → Matrix (Fin r) (Fin r) ℂ := fun t ↦ ((1 - t)⁻¹ : ℝ) • (1 - γ t * (γ t)ᴴ)
  have hK_tend : Tendsto K (𝓝[<] (1 : ℝ)) (𝓝 D_γ) :=
    tendsto_one_sub_shilovAnalyticDisc_div hZ hZ₀
  have hM_sum_eq : ∀ (t : ℝ),
      ℳ_diag (γ t) (K t) =
        ∑ i : Fin r, ∑ j : Fin r, K t i j • ℳ_diag (γ t) (Matrix.single i j 1) := by
    intro t
    have hK_sum : K t = ∑ i : Fin r, ∑ j : Fin r, K t i j • Matrix.single i j (1 : ℂ) := by
      conv_lhs => rw [matrix_eq_sum_single (K t)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hK_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have hM_tend : Tendsto (fun t : ℝ ↦ ℳ_diag (γ t) (K t)) (𝓝[<] (1 : ℝ)) (𝓝 (ℳ_diag Z₀ D_γ)) := by
    have hD_sum : ℳ_diag Z₀ D_γ =
        ∑ i : Fin r, ∑ j : Fin r, D_γ i j • ℳ_diag Z₀ (Matrix.single i j 1) := by
      have hD : D_γ = ∑ i : Fin r, ∑ j : Fin r, D_γ i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [matrix_eq_sum_single D_γ]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [hD, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    simp_rw [hM_sum_eq]
    rw [hD_sum]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hcont_ij : Continuous (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) :=
      (continuous_apply j : Continuous fun row : Fin r → ℂ ↦ row j).comp (continuous_apply i)
    have hcoeff : Tendsto (fun t : ℝ ↦ K t i j) (𝓝[<] (1 : ℝ)) (𝓝 (D_γ i j)) :=
      hcont_ij.continuousAt.tendsto.comp hK_tend
    have hunit : Tendsto (fun t : ℝ ↦ ℳ_diag (γ t) (Matrix.single i j 1)) (𝓝[<] (1 : ℝ))
        (𝓝 (ℳ_diag Z₀ (Matrix.single i j 1))) :=
      ((hℳ_cont (Matrix.single i j 1)).continuousAt (hU₀_open.mem_nhds hZ₀U₀)).tendsto.comp
        hγ_real_tend
    exact hcoeff.smul hunit
  refine hM_tend.congr' ?_
  have hev_U₀ : ∀ᶠ t : ℝ in 𝓝[<] 1, γ t ∈ U₀ := hγ_real_tend (hU₀_open.mem_nhds hZ₀U₀)
  filter_upwards [hev_U₀] with t htU₀
  change ℳ_diag (γ t) (((1 - t)⁻¹ : ℝ) • (1 - γ t * (γ t)ᴴ)) =
    ((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ)
  rw [linearMap_real_smul, hℳ_eq (γ t) htU₀]

/-- **Fixed incidence on `U`.** Suppose `Z₀ ∈ Matrix.shilovBoundary r s`, `U` is a connected
open neighborhood of `closure (Matrix.typeIDomain r s)`, `F` is holomorphic on `U` mapping
`Matrix.shilovBoundary r s` into `Matrix.shilovBoundary r' s'`, `ℳ_diag` factors
`1 - F W * (F W)ᴴ` on an open neighborhood `U₀` of `Z₀` with continuous diagonal trace, and
`ℳ_diag Z₀` admits a congruence factorization `∑ μ, A μ * T * (A μ)ᴴ`. Then
`fixedNullSubspace (ℳ_diag Z₀) (F Z₀)` is contained in `rowGraphSubspace (F Z)` for every
`Z ∈ U`. -/
theorem fixedNullSubspace_le_rowGraphSubspace {r s r' s' g : ℕ}
    {U U₀ : Set (Matrix (Fin r) (Fin s) ℂ)}
    (hU_open : IsOpen U) (hU_preconn : IsPreconnected U)
    (hU_cl : closure (typeIDomain r s) ⊆ U)
    (hU₀_open : IsOpen U₀)
    {Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ₀ : Z₀ ∈ shilovBoundary r s) (hZ₀U₀ : Z₀ ∈ U₀)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s'))
    {ℳ_diag : Matrix (Fin r) (Fin s) ℂ →
      (Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)}
    (hℳ_eq : ∀ W ∈ U₀, ℳ_diag W (1 - W * Wᴴ) = 1 - F W * (F W)ᴴ)
    (hℳ_cont : ∀ K : Matrix (Fin r) (Fin r) ℂ, ContinuousOn (fun W ↦ ℳ_diag W K) U₀)
    {A : Fin g → Matrix (Fin r') (Fin r) ℂ}
    (hFac : ∀ T : Matrix (Fin r) (Fin r) ℂ, ℳ_diag Z₀ T = ∑ μ : Fin g, A μ * T * (A μ)ᴴ)
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ U) :
    fixedNullSubspace (ℳ_diag Z₀) (F Z₀) ≤ rowGraphSubspace (F Z) := by
  have hrs : r ≤ s := nonempty_shilovBoundary_iff.mp ⟨Z₀, hZ₀⟩
  have hAnn : ∀ v ∈ leftKernel (ℳ_diag Z₀), ∀ T : Matrix (Fin r) (Fin r) ℂ,
      v ᵥ* ℳ_diag Z₀ T = 0 :=
    fun v hv T ↦ annihilate_of_mem_leftKernel hFac hv T
  have hconst_dom : ∀ v ∈ leftKernel (ℳ_diag Z₀),
      ∀ Z_int ∈ typeIDomain r s, v ᵥ* F Z_int = v ᵥ* F Z₀ := by
    intro v hv Z_int hZ_int
    let γ := shilovAnalyticDisc r s Z_int Z₀
    obtain ⟨W, hW_open, hW_sub, hγ_diff, hγ_maps⟩ :=
      exists_open_superset_closedBall_shilovAnalyticDisc hZ_int hZ₀ hU_open hU_cl
    let h : ℂ → EuclideanSpace ℂ (Fin s') := fun ζ ↦ vecMulToEuclideanCLM v (F (γ ζ))
    have hh_diff : DifferentiableOn ℂ h W :=
      (vecMulToEuclideanCLM v).differentiable.comp_differentiableOn (hF.comp hγ_diff hγ_maps)
    let C : ℝ := ‖WithLp.toLp 2 v‖ ^ 2
    have hh_le : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖h ζ‖ ^ 2 ≤ C := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hγζ : γ ζ ∈ typeIDomain r s := shilovAnalyticDisc_mem_typeIDomain hZ_int hZ₀ hζ_norm
      have hpsd : (1 - F (γ ζ) * (F (γ ζ))ᴴ).PosSemidef :=
        posSemidef_one_sub_mul_conjTranspose_of_mapsTo_shilovBoundary hrs hU_cl hF hS hγζ
      have hre : 0 ≤ ((v ᵥ* (1 - F (γ ζ) * (F (γ ζ))ᴴ)) ⬝ᵥ star v).re := by
        have hnonneg := hpsd.re_dotProduct_nonneg (star v)
        simpa [Matrix.dotProduct_mulVec] using hnonneg
      have hsub := norm_sq_vecMul_deficit v (F (γ ζ))
      change C - ‖h ζ‖ ^ 2 = ((v ᵥ* (1 - F (γ ζ) * (F (γ ζ))ᴴ)) ⬝ᵥ star v).re at hsub
      linarith
    have hh_one : ‖h 1‖ ^ 2 = C := by
      have hFZ₀ : F Z₀ ∈ shilovBoundary r' s' := hS hZ₀
      have h10 : 1 - F (γ 1) * (F (γ 1))ᴴ = 0 := by
        rw [show γ 1 = Z₀ from shilovAnalyticDisc_one hZ_int hZ₀,
          mem_shilovBoundary_iff.mp hFZ₀, sub_self]
      have hsub := norm_sq_vecMul_deficit v (F (γ 1))
      rw [h10, Matrix.vecMul_zero, zero_dotProduct, Complex.zero_re] at hsub
      change C - ‖h 1‖ ^ 2 = 0 at hsub
      linarith
    have hh_lim : Filter.Tendsto (fun t : ℝ ↦ (C - ‖h t‖ ^ 2) / (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      let φ : Matrix (Fin r') (Fin r') ℂ → ℝ := fun M ↦ ((v ᵥ* M) ⬝ᵥ star v).re
      have hφ_cont : Continuous φ := by
        let L : Matrix (Fin r') (Fin r') ℂ →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun M ↦ (v ᵥ* M) ⬝ᵥ star v
              map_add' := fun M₁ M₂ ↦ by rw [Matrix.vecMul_add, add_dotProduct]
              map_smul' := fun c M ↦ by
                rw [Matrix.vecMul_smul, smul_dotProduct, RingHom.id_apply, smul_eq_mul] }
        exact Complex.continuous_re.comp L.continuous
      have htend_mat :=
        tendsto_one_sub_image_shilovAnalyticDisc_div hU_open hU₀_open hU_cl hZ_int hZ₀ hZ₀U₀
          hℳ_eq hℳ_cont
      have htarget0 : φ (ℳ_diag Z₀ (shilovDiscDefect r s Z_int Z₀)) = 0 := by
        simp only [φ, hAnn v hv (shilovDiscDefect r s Z_int Z₀), zero_dotProduct, Complex.zero_re]
      have hφ_lim : Tendsto
          (fun t : ℝ ↦ φ (((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ)))
          (𝓝[<] 1) (𝓝 0) :=
        htarget0 ▸ hφ_cont.continuousAt.tendsto.comp htend_mat
      refine hφ_lim.congr fun t ↦ ?_
      change ((v ᵥ* (((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ))) ⬝ᵥ star v).re =
        (C - ‖h t‖ ^ 2) / (1 - t)
      have hsm : v ᵥ* (((1 - t)⁻¹ : ℝ) • (1 - F (γ t) * (F (γ t))ᴴ)) =
          ((1 - t)⁻¹ : ℝ) • (v ᵥ* (1 - F (γ t) * (F (γ t))ᴴ)) := by
        ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Complex.real_smul,
          Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hnorm_h : ‖h (t : ℂ)‖ = ‖WithLp.toLp 2 (v ᵥ* F (γ (t : ℂ)))‖ := rfl
      rw [hsm, smul_dotProduct, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← norm_sq_vecMul_deficit v (F (γ t)), hnorm_h]
      change ((1 - t)⁻¹ * (‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (v ᵥ* F (γ (t : ℂ)))‖ ^ 2)) =
        (C - ‖WithLp.toLp 2 (v ᵥ* F (γ (t : ℂ)))‖ ^ 2) / (1 - t)
      dsimp only [C]
      ring
    have heq_const :=
      (eq_on_closedBall_of_tendsto_norm_sq_deficit_zero hW_open hW_sub hh_diff hh_le hh_one
        hh_lim).2 0 (by simp)
    have h01 : h 0 = h 1 := heq_const
    rw [show h 0 = WithLp.toLp 2 (v ᵥ* F Z_int) by
      simp [h, γ, vecMulToEuclideanCLM, shilovAnalyticDisc_zero hZ_int],
      show h 1 = WithLp.toLp 2 (v ᵥ* F Z₀) by
      simp [h, γ, vecMulToEuclideanCLM, shilovAnalyticDisc_one hZ_int hZ₀]] at h01
    exact congrArg WithLp.ofLp h01
  have hconst_U : ∀ v ∈ leftKernel (ℳ_diag Z₀), ∀ W ∈ U, v ᵥ* F W = v ᵥ* F Z₀ := by
    intro v hv W hW
    let g_fn : Matrix (Fin r) (Fin s) ℂ → (Fin s' → ℂ) := fun X ↦ v ᵥ* F X - v ᵥ* F Z₀
    let L_vec : Matrix (Fin r') (Fin s') ℂ →L[ℂ] (Fin s' → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ v ᵥ* M
          map_add' := fun M₁ M₂ ↦ Matrix.vecMul_add M₁ M₂ v
          map_smul' := fun c M ↦ Matrix.vecMul_smul v c M }
    have hg_diff : DifferentiableOn ℂ g_fn U :=
      (L_vec.differentiable.comp_differentiableOn hF).sub_const (v ᵥ* F Z₀)
    have hg_an : AnalyticOnNhd ℂ g_fn U := hg_diff.analyticOnNhd_of_finiteDimensional hU_open
    have h0_mem : (0 : Matrix (Fin r) (Fin s) ℂ) ∈ U :=
      hU_cl (subset_closure (zero_mem_typeIDomain r s))
    have hg_ev0 : g_fn =ᶠ[𝓝 (0 : Matrix (Fin r) (Fin s) ℂ)] 0 := by
      have hopen_dom : typeIDomain r s ∈ 𝓝 (0 : Matrix (Fin r) (Fin s) ℂ) :=
        (isOpen_typeIDomain r s).mem_nhds (zero_mem_typeIDomain r s)
      filter_upwards [hopen_dom] with X hX
      exact sub_eq_zero.mpr (hconst_dom v hv X hX)
    exact sub_eq_zero.mp
      (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn h0_mem hg_ev0 hW)
  rintro ξ ⟨v, hv, rfl⟩
  rw [mem_rowGraphSubspace_iff]
  simp only [graphVec_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact hconst_U v hv Z hZ

end FixedIncidence

end Papers.arxiv_2609_06348
