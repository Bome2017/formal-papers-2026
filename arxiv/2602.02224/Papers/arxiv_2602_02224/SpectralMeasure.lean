module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgi Ivanov, Narmeen Oozeer, Shivam
   Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah, "Spectral Superposition: A Theory of
   Feature Geometry", arXiv:2602.02224 (v1), https://arxiv.org/abs/2602.02224. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2602_02224.SpectralBridge

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Per-Feature Spectral Measures, Moments, Cyclic Subspaces, and Unitary Isometries

Formalizes per-feature spectral probability measures $\mu_i$, operator-power and pseudoinverse
moments, the Rayleigh first-moment representation and dynamic Rayleigh law, cyclic subspaces
$\mathcal{K}_x$, fractional-power membership, the pseudoinverse Cauchy--Schwarz inequality with
equality characterizations, finite atomic $L^2(\mu)$ coordinate equivalences, general $L^2(\mu)$
Cauchy--Schwarz, and the cyclic unitary isomorphism $L^2(\mu_x) \simeq \mathcal{K}_x$ from
`arXiv:2602.02224v1`.

## Main declarations

* `Papers.arxiv_2602_02224.featureSpectralMeasure`,
  `Papers.arxiv_2602_02224.sum_spectralWeight_eq_one`,
  `Papers.arxiv_2602_02224.isProbabilityMeasure_featureSpectralMeasure`,
  `Papers.arxiv_2602_02224.featureSpectralMeasure_apply`,
  `Papers.arxiv_2602_02224.spectralWeight_eq_gram_proj_diag`: spectral measure and weights.
* `Papers.arxiv_2602_02224.integral_pow_featureSpectralMeasure`,
  `Papers.arxiv_2602_02224.integral_inv_featureSpectralMeasure`,
  `Papers.arxiv_2602_02224.rayleighQuotient_eq_integral`,
  `Papers.arxiv_2602_02224.featureDim_eq_norm_sq_div_integral`,
  `Papers.arxiv_2602_02224.hasDerivAt_dynamic_rayleigh`: moments and dynamic Rayleigh law.
* `Papers.arxiv_2602_02224.cyclicSubspace`,
  `Papers.arxiv_2602_02224.cyclicSubspace_eq_span_spectralProj`,
  `Papers.arxiv_2602_02224.exists_cyclicSubspace_eq_span_lt`,
  `Papers.arxiv_2602_02224.posSemidefRpow_half_mem_cyclicSubspace`,
  `Papers.arxiv_2602_02224.posSemidefRpow_neg_half_mem_cyclicSubspace`,
  `Papers.arxiv_2602_02224.sq_inner_hermitianRangeProj_le`,
  `Papers.arxiv_2602_02224.sq_inner_hermitianRangeProj_eq_iff_not_linearIndependent`,
  `Papers.arxiv_2602_02224.sq_inner_hermitianRangeProj_eq_iff`,
  `Papers.arxiv_2602_02224.sq_inner_self_eq_iff`: cyclic subspaces and Cauchy--Schwarz.
* `Papers.arxiv_2602_02224.atomicMeasure`, `Papers.arxiv_2602_02224.atomicL2Equiv`,
  `Papers.arxiv_2602_02224.sq_abs_inner_Lp_le`,
  `Papers.arxiv_2602_02224.sq_abs_inner_Lp_eq_iff`,
  `Papers.arxiv_2602_02224.sq_abs_inner_Lp_eq_iff_ae_eq`,
  `Papers.arxiv_2602_02224.vectorSpectralMeasure`, `Papers.arxiv_2602_02224.cyclicIsometry`:
  atomic $L^2(\mu)$, $L^2(\mu)$ Cauchy--Schwarz, and cyclic unitary isomorphism.

## Source correspondence

From `arXiv:2602.02224v1`: Section 3 (`paper_components/3_generalizable_tools.tex`, lines 22–38)
and Appendix B.8–B.12 (`\label{lemma:spectral_measure_probability_distribution}`, Rayleigh
moment corollary, dynamic Rayleigh law,
`paper_components/7_appendix.tex`, lines 388–690).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2602_02224

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin]

private lemma inner_spectralProj_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {μ ν : ℝ} (h : μ ≠ ν) (x y : EuclideanSpace ℝ ι) :
    ⟪(spectralProj A μ).toEuclideanLin x, (spectralProj A ν).toEuclideanLin y⟫_ℝ = 0 := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_spectralProj A μ),
    ← toEuclideanLin_mul_apply, spectralProj_mul_of_ne A h, map_zero, LinearMap.zero_apply,
    inner_zero_right]

private lemma sq_inner_eq_mul_sq_norm_iff_collinear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ⟪a, b⟫_ℝ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 ↔ b = 0 ∨ ∃ c : ℝ, a = c • b := by
  rw [← sq_abs, ← mul_pow, sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    real_inner_comm, ← Real.norm_eq_abs ⟪b, a⟫_ℝ, mul_comm ‖a‖ ‖b‖]
  exact (norm_inner_eq_norm_tfae ℝ b a).out 1 3

/-! ### Finite Atomic $L^2(\mu)$ Spaces and $L^2(\mu)$ Cauchy--Schwarz -/

section AtomicL2
variable {ι : Type*}

/-- Finite atomic measure $\mu = \sum_{k \in s} p_k \delta_{\lambda_k}$ on $\mathbb{R}$. -/
def atomicMeasure (s : Finset ι) (p lam : ι → ℝ) : Measure ℝ :=
  ∑ k ∈ s, ENNReal.ofReal (p k) • Measure.dirac (lam k)
lemma atomicMeasure_def (s : Finset ι) (p lam : ι → ℝ) :
    atomicMeasure s p lam = ∑ k ∈ s, ENNReal.ofReal (p k) • Measure.dirac (lam k) := rfl

private lemma integrable_atomicMeasure (s : Finset ι) (p lam : ι → ℝ) (g : ℝ → ℝ) :
    Integrable g (atomicMeasure s p lam) :=
  integrable_finsetSum_measure.mpr fun k _ ↦
    ((integrable_const (g (lam k))).congr (ae_eq_dirac g).symm).smul_measure ENNReal.ofReal_ne_top

/-- Probability-measure instance for `atomicMeasure` with nonnegative unit-sum weights. -/
theorem isProbabilityMeasure_atomicMeasure {s : Finset ι} {p : ι → ℝ} (hp : ∀ k ∈ s, 0 ≤ p k)
    (hsum : ∑ k ∈ s, p k = 1) (lam : ι → ℝ) : IsProbabilityMeasure (atomicMeasure s p lam) := by
  refine ⟨?_⟩
  simp only [atomicMeasure_def, sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hp, hsum, ENNReal.ofReal_one]

/-- Integration against `atomicMeasure s p lam` for nonnegative weights $p_k \ge 0$. -/
theorem integral_atomicMeasure {s : Finset ι} {p : ι → ℝ} (hp : ∀ k ∈ s, 0 ≤ p k)
    (lam : ι → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(atomicMeasure s p lam) = ∑ k ∈ s, p k * g (lam k) := by
  rw [atomicMeasure_def, integral_finsetSum_measure fun k _ ↦
    ((integrable_const (g (lam k))).congr (ae_eq_dirac g).symm).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp k hk), smul_eq_mul]

/-- Almost-everywhere equality for `atomicMeasure` with positive weights reduces to atoms. -/
theorem ae_eq_atomicMeasure_iff {α : Type*} {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ k ∈ s, 0 < p k) (lam : ι → ℝ) {f g : ℝ → α} :
    f =ᵐ[atomicMeasure s p lam] g ↔ ∀ k ∈ s, f (lam k) = g (lam k) := by
  rw [Filter.EventuallyEq, ae_iff, atomicMeasure_def, sum_apply, Finset.sum_eq_zero_iff]
  refine forall₂_congr fun k hk ↦ ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr (hp k hk)).ne', Set.indicator_apply_eq_zero,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ Classical.not_not.mp fun hne ↦ one_ne_zero (h hne), fun h hne ↦ absurd h hne⟩

/-- Every real function belongs to $L^2(\mathrm{atomicMeasure}\,s\,p\,\lambda)$. -/
theorem memLp_two_atomicMeasure (s : Finset ι) (p lam : ι → ℝ) (f : ℝ → ℝ) :
    MemLp f 2 (atomicMeasure s p lam) := by
  rw [memLp_two_iff_integrable_sq (integrable_atomicMeasure s p lam f).aestronglyMeasurable]
  exact integrable_atomicMeasure s p lam (fun x ↦ f x ^ 2)

private lemma atomicIndicatorSum_apply_node {s : Finset ι} {lam : ι → ℝ} (hinj : Set.InjOn lam s)
    (v : s → ℝ) (k₀ : s) :
    (∑ k ∈ s.attach, Set.indicator {lam k.1} (fun _ ↦ v k) (lam k₀.1)) = v k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [show lam k₀.1 ≠ lam k.1 from
      fun heq ↦ hk (Subtype.ext (hinj k₀.2 k.2 heq).symm)]
  · intro h; exact absurd (Finset.mem_attach s k₀) h

/-- Linear equivalence $L^2(\mathrm{atomicMeasure}\,s\,p\,\lambda) \simeq \mathbb{R}^s$ evaluating
at distinct atoms $(\lambda_k)_{k \in s}$. -/
def atomicL2Equiv {s : Finset ι} {p lam : ι → ℝ} (hp : ∀ k ∈ s, 0 < p k)
    (hinj : Set.InjOn lam s) : Lp ℝ 2 (atomicMeasure s p lam) ≃ₗ[ℝ] (s → ℝ) where
  toFun u k := (u : ℝ → ℝ) (lam k.1)
  map_add' u v := by ext k; exact (ae_eq_atomicMeasure_iff hp lam).mp (Lp.coeFn_add u v) k.1 k.2
  map_smul' c u := by ext k; exact (ae_eq_atomicMeasure_iff hp lam).mp (Lp.coeFn_smul c u) k.1 k.2
  invFun v := (memLp_two_atomicMeasure s p lam
    (fun x ↦ ∑ k ∈ s.attach, Set.indicator {lam k.1} (fun _ ↦ v k) x)).toLp _
  left_inv u := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans ((ae_eq_atomicMeasure_iff hp lam).mpr fun k hk ↦ ?_)
    exact atomicIndicatorSum_apply_node hinj (fun j ↦ (u : ℝ → ℝ) (lam j.1)) ⟨k, hk⟩
  right_inv v := by
    ext k; dsimp only
    have hae := (ae_eq_atomicMeasure_iff hp lam).mp (MemLp.coeFn_toLp (memLp_two_atomicMeasure s p
      lam (fun x ↦ ∑ j ∈ s.attach, Set.indicator {lam j.1} (fun _ ↦ v j) x)))
    rw [hae k.1 k.2, atomicIndicatorSum_apply_node hinj v k]

@[simp, grind =]
theorem atomicL2Equiv_apply {s : Finset ι} {p lam : ι → ℝ} (hp : ∀ k ∈ s, 0 < p k)
    (hinj : Set.InjOn lam s) (u : Lp ℝ 2 (atomicMeasure s p lam)) (k : s) :
    atomicL2Equiv hp hinj u k = (u : ℝ → ℝ) (lam k.1) := rfl

theorem atomicL2Equiv_toLp {s : Finset ι} {p lam : ι → ℝ} (hp : ∀ k ∈ s, 0 < p k)
    (hinj : Set.InjOn lam s) (f : ℝ → ℝ) (hf : MemLp f 2 (atomicMeasure s p lam)) (k : s) :
    atomicL2Equiv hp hinj (hf.toLp f) k = f (lam k.1) :=
  (ae_eq_atomicMeasure_iff hp lam).mp (MemLp.coeFn_toLp hf) k.1 k.2

/-- Weighted inner-product formula under `atomicL2Equiv`. -/
theorem inner_Lp_atomicMeasure_eq {s : Finset ι} {p lam : ι → ℝ} (hp : ∀ k ∈ s, 0 < p k)
    (hinj : Set.InjOn lam s) (u v : Lp ℝ 2 (atomicMeasure s p lam)) :
    ⟪u, v⟫_ℝ = ∑ k : s, p k.1 * atomicL2Equiv hp hinj u k * atomicL2Equiv hp hinj v k := by
  rw [L2.inner_def, integral_atomicMeasure (fun k hk ↦ (hp k hk).le) lam, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, atomicL2Equiv_apply]; ring

/-- Weighted squared-norm formula under `atomicL2Equiv`. -/
theorem norm_sq_Lp_atomicMeasure_eq {s : Finset ι} {p lam : ι → ℝ} (hp : ∀ k ∈ s, 0 < p k)
    (hinj : Set.InjOn lam s) (u : Lp ℝ 2 (atomicMeasure s p lam)) :
    ‖u‖ ^ 2 = ∑ k : s, p k.1 * (atomicL2Equiv hp hinj u k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_atomicMeasure_eq hp hinj u u]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Finite-dimensionality of $L^2(\mathrm{atomicMeasure}\,s\,p\,\lambda)$. -/
theorem finiteDimensional_Lp_atomicMeasure {s : Finset ι} {p lam : ι → ℝ}
    (hp : ∀ k ∈ s, 0 < p k) (hinj : Set.InjOn lam s) :
    FiniteDimensional ℝ (Lp ℝ 2 (atomicMeasure s p lam)) :=
  Module.Finite.equiv (atomicL2Equiv hp hinj).symm

end AtomicL2

section CauchySchwarzL2
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Cauchy--Schwarz inequality $|\langle u, v \rangle_{L^2(\mu)}|^2 \le \|u\|_2^2 \|v\|_2^2$. -/
theorem sq_abs_inner_Lp_le (u v : Lp ℝ 2 μ) : |⟪u, v⟫_ℝ| ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2

/-- Equality in $L^2(\mu)$ Cauchy--Schwarz for $\|v\|_2 > 0$ holds iff $u = c v$. -/
theorem sq_abs_inner_Lp_eq_iff {u v : Lp ℝ 2 μ} (hv : 0 < ‖v‖) :
    |⟪u, v⟫_ℝ| ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 ↔ ∃ c : ℝ, u = c • v := by
  rw [sq_abs, sq_inner_eq_mul_sq_norm_iff_collinear, or_iff_right (norm_pos_iff.mp hv)]

/-- Almost-everywhere formulation of $L^2(\mu)$ Cauchy--Schwarz equality when $\|v\|_2 > 0$. -/
theorem sq_abs_inner_Lp_eq_iff_ae_eq {u v : Lp ℝ 2 μ} (hv : 0 < ‖v‖) :
    |⟪u, v⟫_ℝ| ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 ↔ ∃ c : ℝ, (u : X → ℝ) =ᵐ[μ] c • (v : X → ℝ) := by
  rw [sq_abs_inner_Lp_eq_iff hv]
  exact exists_congr fun c ↦ by
    rw [Lp.ext_iff]; exact ⟨fun h ↦ h.trans (Lp.coeFn_smul c v),
      fun h ↦ h.trans (Lp.coeFn_smul c v).symm⟩

end CauchySchwarzL2

/-! ### Vector and Per-Feature Spectral Measures and Moments -/

section VectorSpectralCore
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Positive-spectrum spectral weight $p_\mu = \|E_\mu x\|^2 / \|x\|^2$ of $x$ under $F$. -/
def vectorSpectralWeight (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) (μ : ℝ) : ℝ :=
  ‖(spectralProj F μ).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2
lemma vectorSpectralWeight_def (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) (μ : ℝ) :
    vectorSpectralWeight F x μ = ‖(spectralProj F μ).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2 := rfl

/-- Positive-spectrum spectral measure $\mu_x = \sum_{\mu \in \mathcal{E}_+} p_\mu \delta_\mu$. -/
def vectorSpectralMeasure (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) : Measure ℝ :=
  ∑ μ ∈ posEigenvalueFinset F, ENNReal.ofReal (vectorSpectralWeight F x μ) • Measure.dirac μ
lemma vectorSpectralMeasure_def (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    vectorSpectralMeasure F x =
      ∑ μ ∈ posEigenvalueFinset F, ENNReal.ofReal (vectorSpectralWeight F x μ) • Measure.dirac μ :=
  rfl

/-- Nonnegativity of `vectorSpectralWeight F x μ`. -/
theorem vectorSpectralWeight_nonneg (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) (μ : ℝ) :
    0 ≤ vectorSpectralWeight F x μ := by
  rw [vectorSpectralWeight_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Normalization $\sum_{\mu \in \mathcal{E}_+(F)} p_\mu = 1$ for nonzero $x \in \mathrm{Im}(F)$. -/
theorem sum_vectorSpectralWeight_eq_one {F : Matrix m m ℝ} (hF : F.PosSemidef)
    {x : EuclideanSpace ℝ m} (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0) :
    ∑ μ ∈ posEigenvalueFinset F, vectorSpectralWeight F x μ = 1 := by
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  have hfix := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hF.isHermitian x).mpr
    hx_range
  have hsum : ∑ μ ∈ posEigenvalueFinset F, ‖(spectralProj F μ).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [← inner_spectralProj_self]
    rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum,
      ← hermitianRangeProj_eq_sum_posEigenvalueFinset hF, hfix, real_inner_self_eq_norm_sq]
  simp_rw [vectorSpectralWeight_def, ← Finset.sum_div, hsum]; exact div_self hnx

/-- For nonzero $x \in \mathrm{Im}(F)$, `vectorSpectralMeasure F x` is a probability measure. -/
theorem isProbabilityMeasure_vectorSpectralMeasure {F : Matrix m m ℝ} (hF : F.PosSemidef)
    {x : EuclideanSpace ℝ m} (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0) :
    IsProbabilityMeasure (vectorSpectralMeasure F x) :=
  isProbabilityMeasure_atomicMeasure (fun μ _ ↦ vectorSpectralWeight_nonneg F x μ)
    (sum_vectorSpectralWeight_eq_one hF hx_range hx_ne) id

/-- Integration of any $g : \mathbb{R} \to \mathbb{R}$ against `vectorSpectralMeasure`. -/
theorem integral_vectorSpectralMeasure (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) (g : ℝ → ℝ) :
    ∫ lam, g lam ∂(vectorSpectralMeasure F x) =
      ∑ μ ∈ posEigenvalueFinset F, vectorSpectralWeight F x μ * g μ :=
  integral_atomicMeasure (fun μ _ ↦ vectorSpectralWeight_nonneg F x μ) id g

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ belongs to $L^2(\mu_x)$. -/
theorem memLp_two_vectorSpectralMeasure (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) (f : ℝ → ℝ) :
    MemLp f 2 (vectorSpectralMeasure F x) :=
  memLp_two_atomicMeasure (posEigenvalueFinset F) (vectorSpectralWeight F x) id f

/-- Positive-spectrum quadratic-form identity for `vectorSpectralMeasure`. -/
theorem inner_sum_posEigenvalueFinset_spectralProj_div_norm_sq (F : Matrix m m ℝ)
    {x : EuclideanSpace ℝ m} (hx_ne : x ≠ 0) (h : ℝ → ℝ) :
    ⟪x, (∑ μ ∈ posEigenvalueFinset F, h μ • spectralProj F μ).toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2 =
      ∫ lam, h lam ∂(vectorSpectralMeasure F x) := by
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
  rw [integral_vectorSpectralMeasure, div_eq_iff hnx, Finset.sum_mul, map_sum, LinearMap.sum_apply,
    inner_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_spectralProj_self,
    vectorSpectralWeight_def]; field_simp

end VectorSpectralCore

section FrameColRange

/-- Every column vector $W_i$ belongs to $\mathrm{Im}(W)$. -/
theorem frameCol_mem_range {m n : Type*} [Fintype n] [DecidableEq n] (W : Matrix m n ℝ) (i : n) :
    Matrix.frameCol W i ∈ LinearMap.range W.toEuclideanLin :=
  ⟨EuclideanSpace.single i 1, by
    ext a; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]⟩

/-- Every column vector $W_i$ belongs to $\mathrm{Im}(W W^\top)$. -/
theorem frameCol_mem_range_frameMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (W : Matrix m n ℝ) (i : n) :
    Matrix.frameCol W i ∈ LinearMap.range (frameMatrix W).toEuclideanLin := by
  classical rw [range_frameMatrix_eq_range]; exact frameCol_mem_range W i

end FrameColRange

section FeatureSpectralMeasure
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Per-feature spectral measure $\mu_i = \sum_{\mu \in \mathcal{E}_+} p_{i, \mu} \delta_\mu$. -/
def featureSpectralMeasure (W : Matrix m n ℝ) (i : n) : Measure ℝ :=
  ∑ μ ∈ posEigenvalueFinset (gramMatrix W),
    ENNReal.ofReal (spectralWeight W i μ) • Measure.dirac μ
lemma featureSpectralMeasure_def (W : Matrix m n ℝ) (i : n) :
    featureSpectralMeasure W i =
      ∑ μ ∈ posEigenvalueFinset (gramMatrix W),
        ENNReal.ofReal (spectralWeight W i μ) • Measure.dirac μ := rfl

/-- Identification `vectorSpectralMeasure (frameMatrix W) W_i = featureSpectralMeasure W i`. -/
theorem vectorSpectralMeasure_frameMatrix_frameCol (W : Matrix m n ℝ) (i : n) :
    vectorSpectralMeasure (frameMatrix W) (Matrix.frameCol W i) = featureSpectralMeasure W i := by
  rw [vectorSpectralMeasure_def, featureSpectralMeasure_def, posEigenvalueFinset_frameMatrix_eq]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [vectorSpectralWeight_def, spectralWeight_def,
    inducedFrameProj_eq_spectralProj_frameMatrix W (mem_posEigenvalueFinset_iff.mp hμ).2]

/-- Nonnegativity $p_{i, \mu} \ge 0$ of every per-feature spectral weight. -/
theorem spectralWeight_nonneg (W : Matrix m n ℝ) (i : n) (μ : ℝ) : 0 ≤ spectralWeight W i μ := by
  rw [spectralWeight_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Normalization $\sum_{\mu \in \mathcal{E}_+} p_{i, \mu} = 1$ for $W_i \neq 0$. -/
theorem sum_spectralWeight_eq_one {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    ∑ μ ∈ posEigenvalueFinset (gramMatrix W), spectralWeight W i μ = 1 := by
  rw [← posEigenvalueFinset_frameMatrix_eq]
  refine (Finset.sum_congr rfl fun μ hμ ↦ ?_).trans (sum_vectorSpectralWeight_eq_one
    (posSemidef_frameMatrix W) (frameCol_mem_range_frameMatrix W i) hW)
  rw [spectralWeight_def, vectorSpectralWeight_def,
    inducedFrameProj_eq_spectralProj_frameMatrix W (mem_posEigenvalueFinset_iff.mp hμ).2]

/-- For $W_i \neq 0$, `featureSpectralMeasure W i` is a probability measure. -/
theorem isProbabilityMeasure_featureSpectralMeasure {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) : IsProbabilityMeasure (featureSpectralMeasure W i) := by
  rw [← vectorSpectralMeasure_frameMatrix_frameCol]
  exact isProbabilityMeasure_vectorSpectralMeasure (posSemidef_frameMatrix W)
    (frameCol_mem_range_frameMatrix W i) hW

/-- `ℝ≥0∞`-valued evaluation of `featureSpectralMeasure` on a measurable set `B`. -/
theorem featureSpectralMeasure_apply_ennreal (W : Matrix m n ℝ) (i : n) {B : Set ℝ}
    [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    featureSpectralMeasure W i B = ENNReal.ofReal
      (∑ μ ∈ (posEigenvalueFinset (gramMatrix W)).filter (· ∈ B), spectralWeight W i μ) := by
  rw [featureSpectralMeasure_def, sum_apply,
    ENNReal.ofReal_sum_of_nonneg (fun μ _ ↦ spectralWeight_nonneg W i μ), Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' μ hB, smul_eq_mul]
  by_cases hμ : μ ∈ B <;> simp [hμ]

/-- Real-valued evaluation `(featureSpectralMeasure W i).real B` on a measurable set `B`. -/
theorem featureSpectralMeasure_apply (W : Matrix m n ℝ) (i : n) {B : Set ℝ}
    [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    (featureSpectralMeasure W i).real B =
      ∑ μ ∈ (posEigenvalueFinset (gramMatrix W)).filter (· ∈ B), spectralWeight W i μ := by
  rw [measureReal_def, featureSpectralMeasure_apply_ennreal W i hB,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun μ _ ↦ spectralWeight_nonneg W i μ)]

/-- Gram-projector diagonal formula $p_{i, \mu} = \mu (E_\mu)_{ii} / \|W_i\|^2$ for $\mu > 0$. -/
theorem spectralWeight_eq_gram_proj_diag (W : Matrix m n ℝ) (i : n) {μ : ℝ} (hμ : 0 < μ) :
    spectralWeight W i μ = μ * spectralProj (gramMatrix W) μ i i / ‖Matrix.frameCol W i‖ ^ 2 := by
  rw [spectralWeight_def]; congr 1
  rw [inducedFrameProj_eq_spectralProj_frameMatrix W hμ, ← inner_spectralProj_self,
    ← inducedFrameProj_eq_spectralProj_frameMatrix W hμ]
  set e : EuclideanSpace ℝ n := EuclideanSpace.single i 1
  have hcol : Matrix.frameCol W i = W.toEuclideanLin e := by
    ext a; simp [e, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hadj : ⟪W.toEuclideanLin e, (inducedFrameProj W μ).toEuclideanLin (W.toEuclideanLin e)⟫_ℝ =
      ⟪e, (Wᵀ * inducedFrameProj W μ * W).toEuclideanLin e⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]; simp [Matrix.toEuclideanLin, Matrix.mul_assoc]
  have hprod : Wᵀ * inducedFrameProj W μ * W = μ • spectralProj (gramMatrix W) μ := by
    rw [inducedFrameProj_def, Matrix.mul_smul, Matrix.smul_mul]
    have hassoc : Wᵀ * (W * spectralProj (gramMatrix W) μ * Wᵀ) * W =
        gramMatrix W * spectralProj (gramMatrix W) μ * gramMatrix W := by
      simp only [gramMatrix_def, Matrix.mul_assoc]
    rw [hassoc, mul_spectralProj (isHermitian_gramMatrix W) μ, Matrix.smul_mul,
      spectralProj_mul (isHermitian_gramMatrix W) μ, smul_smul, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_mul]
  rw [hcol, hadj, hprod, map_smul, LinearMap.smul_apply, inner_smul_right]; congr 1
  simp [e, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.inner_apply, Pi.single_apply]

/-- Integration of any $g : \mathbb{R} \to \mathbb{R}$ against `featureSpectralMeasure`. -/
theorem integral_featureSpectralMeasure (W : Matrix m n ℝ) (i : n) (g : ℝ → ℝ) :
    ∫ x, g x ∂(featureSpectralMeasure W i) =
      ∑ μ ∈ posEigenvalueFinset (gramMatrix W), spectralWeight W i μ * g μ :=
  integral_atomicMeasure (fun μ _ ↦ spectralWeight_nonneg W i μ) id g

/-- Moment identity $\int \lambda^r \, d\mu_i = (W_i^\top F^r W_i) / \|W_i\|^2$ for $r \ge 1$. -/
theorem integral_pow_featureSpectralMeasure {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) {r : ℕ} (hr : 1 ≤ r) :
    ∫ x, x ^ r ∂(featureSpectralMeasure W i) =
      ⟪Matrix.frameCol W i, (frameMatrix W ^ r).toEuclideanLin (Matrix.frameCol W i)⟫_ℝ /
        ‖Matrix.frameCol W i‖ ^ 2 := by
  rw [← vectorSpectralMeasure_frameMatrix_frameCol,
    ← inner_sum_posEigenvalueFinset_spectralProj_div_norm_sq (frameMatrix W) hW,
    ← pow_eq_sum_posEigenvalueFinset_smul_spectralProj (posSemidef_frameMatrix W) hr]

/-- Pseudoinverse moment $\int \lambda^{-1} \, d\mu_i = (W_i^\top F^+ W_i) / \|W_i\|^2$. -/
theorem integral_inv_featureSpectralMeasure {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) :
    ∫ x, x⁻¹ ∂(featureSpectralMeasure W i) =
      ⟪Matrix.frameCol W i,
        (frameMatrix W).hermitianPseudoInverse.toEuclideanLin (Matrix.frameCol W i)⟫_ℝ /
        ‖Matrix.frameCol W i‖ ^ 2 := by
  rw [← vectorSpectralMeasure_frameMatrix_frameCol,
    ← inner_sum_posEigenvalueFinset_spectralProj_div_norm_sq (frameMatrix W) hW,
    ← hermitianPseudoInverse_eq_sum_posEigenvalueFinset (posSemidef_frameMatrix W)]

/-- First-moment representation $\kappa_i = \int \lambda \, d\mu_i(\lambda)$ for $W_i \neq 0$. -/
theorem rayleighQuotient_eq_integral {W : Matrix m n ℝ} {i : n} (hW : Matrix.frameCol W i ≠ 0) :
    rayleighQuotient W i = ∫ x, x ∂(featureSpectralMeasure W i) := by
  simpa [pow_one, rayleighQuotient_def] using (integral_pow_featureSpectralMeasure hW le_rfl).symm

/-- Spectral-expectation formula $D_i = \|W_i\|^2 / \int \lambda \, d\mu_i$ for $W_i \neq 0$. -/
theorem featureDim_eq_norm_sq_div_integral {W : Matrix m n ℝ} {i : n}
    (hW : Matrix.frameCol W i ≠ 0) :
    featureDim W i = ‖Matrix.frameCol W i‖ ^ 2 / ∫ x, x ∂(featureSpectralMeasure W i) := by
  rw [featureDim_eq_norm_sq_div_rayleighQuotient hW, rayleighQuotient_eq_integral hW,
    inv_mul_eq_div]

end FeatureSpectralMeasure

section DynamicRayleigh

/-- Dynamic Rayleigh law decomposing $\frac{d}{dt} \sum_{k \in s} \lambda_k(t) p_k(t)$. -/
theorem hasDerivAt_dynamic_rayleigh {ι : Type*} (s : Finset ι) (lam p : ι → ℝ → ℝ)
    (dlam dp : ι → ℝ) (t : ℝ) (hlam : ∀ k ∈ s, HasDerivAt (lam k) (dlam k) t)
    (hp : ∀ k ∈ s, HasDerivAt (p k) (dp k) t) :
    HasDerivAt (fun τ ↦ ∑ k ∈ s, lam k τ * p k τ)
      (∑ k ∈ s, dlam k * p k t + ∑ k ∈ s, lam k t * dp k) t := by
  rw [← Finset.sum_add_distrib]; exact HasDerivAt.fun_sum fun k hk ↦ (hlam k hk).fun_mul (hp k hk)

end DynamicRayleigh

/-! ### Cyclic Subspaces, Fractional Powers, and Pseudoinverse Cauchy--Schwarz -/

section CyclicSubspace
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Cyclic subspace $\mathcal{K}_x = \mathrm{span}\{F^t x : t \in \mathbb{N}\}$. -/
def cyclicSubspace (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ (Set.range fun t : ℕ ↦ (F ^ t).toEuclideanLin x)
lemma cyclicSubspace_def (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    cyclicSubspace F x = Submodule.span ℝ (Set.range fun t : ℕ ↦ (F ^ t).toEuclideanLin x) := rfl

private lemma pow_eq_sum_eigenvalueFinset_smul_spectralProj {F : Matrix m m ℝ}
    (hF : F.IsHermitian) (t : ℕ) :
    F ^ t = ∑ μ ∈ eigenvalueFinset F, μ ^ t • spectralProj F μ := by
  induction t with
  | zero => simp [← sum_spectralProj hF]
  | succ t ih =>
    rw [pow_succ', ih, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [Matrix.mul_smul, mul_spectralProj hF μ, smul_smul, ← pow_succ]

private lemma aeval_toEuclideanLin_eq_sum_spectralProj {F : Matrix m m ℝ} (hF : F.IsHermitian)
    (q : Polynomial ℝ) (x : EuclideanSpace ℝ m) :
    (Polynomial.aeval F q).toEuclideanLin x =
      ∑ μ ∈ eigenvalueFinset F, q.eval μ • (spectralProj F μ).toEuclideanLin x := by
  conv_lhs => rw [q.as_sum_range]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  have hterm : ∀ t ∈ Finset.range (q.natDegree + 1),
      (Polynomial.aeval F (Polynomial.monomial t (q.coeff t))).toEuclideanLin x =
        ∑ μ ∈ eigenvalueFinset F,
          (q.coeff t * μ ^ t) • (spectralProj F μ).toEuclideanLin x := fun t _ ↦ by
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      pow_eq_sum_eigenvalueFinset_smul_spectralProj hF t, Finset.smul_sum, map_sum,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [smul_smul, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

private lemma cyclicSubspace_le_span_spectralProj {F : Matrix m m ℝ} (hF : F.IsHermitian)
    (x : EuclideanSpace ℝ m) :
    cyclicSubspace F x ≤ Submodule.span ℝ {y | ∃ μ ∈ eigenvalueFinset F,
      (spectralProj F μ).toEuclideanLin x ≠ 0 ∧ y = (spectralProj F μ).toEuclideanLin x} := by
  rw [cyclicSubspace_def, Submodule.span_le]; rintro _ ⟨t, rfl⟩; dsimp only
  rw [pow_eq_sum_eigenvalueFinset_smul_spectralProj hF t, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  by_cases h0 : (spectralProj F μ).toEuclideanLin x = 0
  · rw [h0, smul_zero]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, h0, rfl⟩)

private lemma span_spectralProj_le_span_lt {F : Matrix m m ℝ} (hF : F.IsHermitian)
    (x : EuclideanSpace ℝ m) :
    let S := (eigenvalueFinset F).filter fun μ ↦ (spectralProj F μ).toEuclideanLin x ≠ 0
    Submodule.span ℝ {y | ∃ μ ∈ eigenvalueFinset F,
      (spectralProj F μ).toEuclideanLin x ≠ 0 ∧ y = (spectralProj F μ).toEuclideanLin x} ≤
      Submodule.span ℝ ((fun t : ℕ ↦ (F ^ t).toEuclideanLin x) '' {t | t < S.card}) := by
  intro S; rw [Submodule.span_le]; rintro _ ⟨μ, hμ_eig, hμ_ne, rfl⟩
  have hμS : μ ∈ S := Finset.mem_filter.mpr ⟨hμ_eig, hμ_ne⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨μ, hμS⟩
  let q : Polynomial ℝ := Lagrange.basis S id μ
  have hdeg : q.natDegree + 1 ≤ S.card := by
    rw [Lagrange.natDegree_basis Function.injective_id.injOn hμS]; omega
  have hqx : (Polynomial.aeval F q).toEuclideanLin x = (spectralProj F μ).toEuclideanLin x := by
    rw [aeval_toEuclideanLin_eq_sum_spectralProj hF q x]
    have hsplit : ∑ ν ∈ eigenvalueFinset F, q.eval ν • (spectralProj F ν).toEuclideanLin x =
        ∑ ν ∈ S, q.eval ν • (spectralProj F ν).toEuclideanLin x := by
      symm; exact Finset.sum_filter_of_ne fun ν _ hne hzero ↦ hne (by simp [hzero])
    rw [hsplit, Finset.sum_eq_single μ]
    · rw [show q.eval μ = 1 from Lagrange.eval_basis_self Function.injective_id.injOn hμS, one_smul]
    · intro ν hνS hνμ
      rw [show q.eval ν = 0 from Lagrange.eval_basis_of_ne (v := id) hνμ.symm hνS, zero_smul]
    · intro h; exact absurd hμS h
  rw [← hqx, q.as_sum_range' S.card hdeg, map_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun t ht ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
    LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, Finset.mem_range.mp ht, rfl⟩)

/-- Spectral-projection span $\mathcal{K}_x = \mathrm{span}\{E_\mu x : E_\mu x \neq 0\}$. -/
theorem cyclicSubspace_eq_span_spectralProj {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    cyclicSubspace F x = Submodule.span ℝ {y | ∃ μ ∈ eigenvalueFinset F,
      (spectralProj F μ).toEuclideanLin x ≠ 0 ∧ y = (spectralProj F μ).toEuclideanLin x} := by
  refine le_antisymm (cyclicSubspace_le_span_spectralProj hF.isHermitian x)
    ((span_spectralProj_le_span_lt hF.isHermitian x).trans ?_)
  rw [cyclicSubspace_def]; exact Submodule.span_mono (Set.image_subset_range _ _)

/-- Dimension bound $\dim \mathcal{K}_x \le m$ for the cyclic subspace. -/
theorem finrank_cyclicSubspace_le (F : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    Module.finrank ℝ (cyclicSubspace F x) ≤ Fintype.card m := by
  simpa [finrank_euclideanSpace] using Submodule.finrank_le (cyclicSubspace F x)

/-- Krylov stabilization: $\exists r \le m,\, \mathcal{K}_x = \mathrm{span}_{t < r} F^t x$. -/
theorem exists_cyclicSubspace_eq_span_lt {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    ∃ r ≤ Fintype.card m, cyclicSubspace F x =
      Submodule.span ℝ ((fun t : ℕ ↦ (F ^ t).toEuclideanLin x) '' {t | t < r}) := by
  let S := (eigenvalueFinset F).filter fun μ ↦ (spectralProj F μ).toEuclideanLin x ≠ 0
  have hli : LinearIndependent ℝ (fun μ : S ↦ (spectralProj F μ.1).toEuclideanLin x) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun μ ↦ (Finset.mem_filter.mp μ.2).2)
      fun μ ν hne ↦ inner_spectralProj_of_ne F (Subtype.coe_ne_coe.mpr hne) x x
  have hcard : S.card ≤ Fintype.card m := by
    simpa [Fintype.card_coe, finrank_euclideanSpace] using hli.fintype_card_le_finrank
  refine ⟨S.card, hcard, le_antisymm ((cyclicSubspace_le_span_spectralProj hF.isHermitian x).trans
    (span_spectralProj_le_span_lt hF.isHermitian x)) ?_⟩
  rw [cyclicSubspace_def]; exact Submodule.span_mono (Set.image_subset_range _ _)

/-- Fractional power membership $F^s x \in \mathcal{K}_x$ for positive semidefinite $F$. -/
theorem posSemidefRpow_mem_cyclicSubspace {F : Matrix m m ℝ} (hF : F.PosSemidef) (s : ℝ)
    (x : EuclideanSpace ℝ m) :
    (Matrix.posSemidefRpow s F).toEuclideanLin x ∈ cyclicSubspace F x := by
  rw [cyclicSubspace_eq_span_spectralProj hF x, Matrix.posSemidefRpow_def,
    cfc_eq_sum_posEigenvalueFinset_smul_spectralProj hF _ (by simp), map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  by_cases h0 : (spectralProj F μ).toEuclideanLin x = 0
  · rw [h0, smul_zero]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, Finset.mem_of_mem_filter μ hμ, h0, rfl⟩)

/-- Inclusion $F^{1/2} x \in \mathcal{K}_x$ for positive semidefinite $F$. -/
theorem posSemidefRpow_half_mem_cyclicSubspace {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    (Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin x ∈ cyclicSubspace F x :=
  posSemidefRpow_mem_cyclicSubspace hF (1 / 2) x

/-- Inclusion $F^{+/2} x \in \mathcal{K}_x$ for positive semidefinite $F$. -/
theorem posSemidefRpow_neg_half_mem_cyclicSubspace {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    (Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin x ∈ cyclicSubspace F x :=
  posSemidefRpow_mem_cyclicSubspace hF (-1 / 2) x

private lemma posSemidefRpow_zero_eq_hermitianRangeProj {F : Matrix m m ℝ} (hF : F.IsHermitian) :
    Matrix.posSemidefRpow 0 F = F.hermitianRangeProj := by
  rw [Matrix.posSemidefRpow_zero, Matrix.hermitianRangeProj_eq_cfc_indicator hF]

private lemma posSemidefRpow_neg_one_eq_hermitianPseudoInverse (F : Matrix m m ℝ) :
    Matrix.posSemidefRpow (-1) F = F.hermitianPseudoInverse := by
  rw [Matrix.posSemidefRpow_def, Matrix.hermitianPseudoInverse_def]
  exact cfc_congr fun μ _ ↦ by by_cases hμ : μ = 0 <;> simp [hμ, Real.rpow_neg_one]

private lemma inner_posSemidefRpow {F : Matrix m m ℝ} (hF : F.PosSemidef) (s t : ℝ)
    (x : EuclideanSpace ℝ m) :
    ⟪(Matrix.posSemidefRpow s F).toEuclideanLin x, (Matrix.posSemidefRpow t F).toEuclideanLin x⟫_ℝ =
      ⟪x, (Matrix.posSemidefRpow (s + t) F).toEuclideanLin x⟫_ℝ := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_posSemidefRpow s F),
    ← toEuclideanLin_mul_apply, Matrix.posSemidefRpow_mul_posSemidefRpow hF]

private lemma rpow_half_identities {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    ⟪(Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin x,
      (Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin x⟫_ℝ =
        ⟪x, F.hermitianRangeProj.toEuclideanLin x⟫_ℝ ∧
    ‖(Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin x‖ ^ 2 = ⟪x, F.toEuclideanLin x⟫_ℝ ∧
    ‖(Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin x‖ ^ 2 =
      ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ :=
  ⟨by rw [inner_posSemidefRpow hF, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring,
        posSemidefRpow_zero_eq_hermitianRangeProj hF.isHermitian],
   by rw [← real_inner_self_eq_norm_sq, inner_posSemidefRpow hF,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Matrix.posSemidefRpow_one hF.isHermitian],
   by rw [← real_inner_self_eq_norm_sq, inner_posSemidefRpow hF,
        show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring, posSemidefRpow_neg_one_eq_hermitianPseudoInverse]⟩

/-- Cauchy--Schwarz $(x^\top P_{\mathrm{Im}(F)} x)^2 \le (x^\top F x)(x^\top F^+ x)$. -/
theorem sq_inner_hermitianRangeProj_le {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    ⟪x, F.hermitianRangeProj.toEuclideanLin x⟫_ℝ ^ 2 ≤
      ⟪x, F.toEuclideanLin x⟫_ℝ * ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ := by
  obtain ⟨h1, h2, h3⟩ := rpow_half_identities hF x
  rw [← h1, ← h2, ← h3, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Specialization $(x^\top x)^2 \le (x^\top F x)(x^\top F^+ x)$ for $x \in \mathrm{Im}(F)$. -/
theorem sq_inner_self_le {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx : x ∈ LinearMap.range F.toEuclideanLin) :
    ⟪x, x⟫_ℝ ^ 2 ≤
      ⟪x, F.toEuclideanLin x⟫_ℝ * ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ := by
  have hfix := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hF.isHermitian x).mpr hx
  simpa [hfix] using sq_inner_hermitianRangeProj_le hF x

private lemma sq_inner_eq_mul_sq_norm_iff_not_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ⟪a, b⟫_ℝ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 ↔ ¬LinearIndependent ℝ ![a, b] := by
  rw [sq_inner_eq_mul_sq_norm_iff_collinear]
  refine ⟨?_, fun hdep ↦ ?_⟩
  · rintro (rfl | ⟨c, rfl⟩) hli
    · exact hli.ne_zero 1 rfl
    · have hrel : ∑ i : Fin 2, (![1, -c] : Fin 2 → ℝ) i • (![c • b, b] : Fin 2 → E) i = 0 := by
        simp [Fin.sum_univ_two, neg_smul, one_smul]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, -c] hrel 0)
  · rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨g, hg0, i, hgi⟩ := hdep
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg0
    by_cases hg_zero : g 0 = 0
    · left
      have hg1 : g 1 ≠ 0 := by fin_cases i <;> [exact absurd hg_zero hgi; exact hgi]
      rw [hg_zero, zero_smul, zero_add] at hg0; exact (smul_eq_zero.mp hg0).resolve_left hg1
    · exact Or.inr ⟨-(g 0)⁻¹ * g 1, by
        simpa [smul_smul, inv_mul_cancel₀ hg_zero, neg_mul] using
          congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg0)⟩

/-- Equality in pseudoinverse Cauchy--Schwarz iff $F^{1/2} x$ and $F^{+/2} x$ are collinear. -/
theorem sq_inner_hermitianRangeProj_eq_iff_not_linearIndependent {F : Matrix m m ℝ}
    (hF : F.PosSemidef) (x : EuclideanSpace ℝ m) :
    ⟪x, F.hermitianRangeProj.toEuclideanLin x⟫_ℝ ^ 2 =
      ⟪x, F.toEuclideanLin x⟫_ℝ * ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ ↔
      ¬LinearIndependent ℝ ![(Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin x,
        (Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin x] := by
  obtain ⟨h1, h2, h3⟩ := rpow_half_identities hF x
  rw [← h1, ← h2, ← h3]; exact sq_inner_eq_mul_sq_norm_iff_not_linearIndependent _ _

/-- Equality in pseudoinverse Cauchy--Schwarz holds iff $F x = c P_{\mathrm{Im}(F)} x$. -/
theorem sq_inner_hermitianRangeProj_eq_iff {F : Matrix m m ℝ} (hF : F.PosSemidef)
    (x : EuclideanSpace ℝ m) :
    ⟪x, F.hermitianRangeProj.toEuclideanLin x⟫_ℝ ^ 2 =
      ⟪x, F.toEuclideanLin x⟫_ℝ * ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ ↔
      ∃ c : ℝ, F.toEuclideanLin x = c • F.hermitianRangeProj.toEuclideanLin x := by
  obtain ⟨h1, h2, h3⟩ := rpow_half_identities hF x
  rw [← h1, ← h2, ← h3, sq_inner_eq_mul_sq_norm_iff_collinear]
  refine ⟨?_, ?_⟩
  · rintro (hb | ⟨c, hab⟩)
    · refine ⟨0, ?_⟩; rw [zero_smul]
      have hmv : Matrix.posSemidefRpow (-1 / 2) F *ᵥ x.ofLp = 0 := by
        simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp hb
      exact PiLp.ext fun i ↦ congrFun
        ((Matrix.posSemidefRpow_mulVec_eq_zero_iff hF (-1 / 2) _).mp hmv) i
    · refine ⟨c, ?_⟩
      have hmul := congrArg (Matrix.posSemidefRpow (1 / 2) F).toEuclideanLin hab
      rwa [map_smul, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        Matrix.posSemidefRpow_mul_posSemidefRpow hF, Matrix.posSemidefRpow_mul_posSemidefRpow hF,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring,
        Matrix.posSemidefRpow_one hF.isHermitian,
        posSemidefRpow_zero_eq_hermitianRangeProj hF.isHermitian] at hmul
  · rintro ⟨c, hc⟩; right; refine ⟨c, ?_⟩
    have hmul := congrArg (Matrix.posSemidefRpow (-1 / 2) F).toEuclideanLin hc
    rw [map_smul, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply] at hmul
    have h1F : Matrix.posSemidefRpow (-1 / 2) F * F = Matrix.posSemidefRpow (1 / 2) F := by
      conv_lhs => rhs; rw [← Matrix.posSemidefRpow_one hF.isHermitian]
      rw [Matrix.posSemidefRpow_mul_posSemidefRpow hF]
      exact congrArg (Matrix.posSemidefRpow · F) (by ring)
    have h0F : Matrix.posSemidefRpow (-1 / 2) F * F.hermitianRangeProj =
        Matrix.posSemidefRpow (-1 / 2) F := by
      rw [← posSemidefRpow_zero_eq_hermitianRangeProj hF.isHermitian,
        Matrix.posSemidefRpow_mul_posSemidefRpow hF, add_zero]
    rwa [h1F, h0F] at hmul

/-- For $x \in \mathrm{Im}(F)$, equality holds iff $F x = c x$ for some $c \in \mathbb{R}$. -/
theorem sq_inner_self_eq_iff {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx : x ∈ LinearMap.range F.toEuclideanLin) :
    ⟪x, x⟫_ℝ ^ 2 =
      ⟪x, F.toEuclideanLin x⟫_ℝ * ⟪x, F.hermitianPseudoInverse.toEuclideanLin x⟫_ℝ ↔
      ∃ c : ℝ, F.toEuclideanLin x = c • x := by
  have hfix := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hF.isHermitian x).mpr hx
  simpa [hfix] using sq_inner_hermitianRangeProj_eq_iff hF x

end CyclicSubspace

/-! ### The Cyclic Unitary Isometry $L^2(\mu_x) \simeq \mathcal{K}_x$ -/

section CyclicIsometry
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma spectralProj_zero_apply_of_mem_range {F : Matrix m m ℝ} (hF : F.IsHermitian)
    {x : EuclideanSpace ℝ m} (hx_range : x ∈ LinearMap.range F.toEuclideanLin) :
    (spectralProj F 0).toEuclideanLin x = 0 := by
  rcases hx_range with ⟨z, rfl⟩
  rw [← toEuclideanLin_mul_apply, spectralProj_mul hF 0, zero_smul, map_zero, LinearMap.zero_apply]

private lemma sum_spectralProj_congr_of_ae_eq {F : Matrix m m ℝ} {x : EuclideanSpace ℝ m}
    (hx_ne : x ≠ 0) {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[vectorSpectralMeasure F x] f₂) :
    ∑ μ ∈ posEigenvalueFinset F, f₁ μ • (spectralProj F μ).toEuclideanLin x =
      ∑ μ ∈ posEigenvalueFinset F, f₂ μ • (spectralProj F μ).toEuclideanLin x := by
  rw [Filter.EventuallyEq, ae_iff, vectorSpectralMeasure_def, sum_apply,
    Finset.sum_eq_zero_iff] at h
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  by_cases h0 : (spectralProj F μ).toEuclideanLin x = 0
  · simp [h0]
  · have hpos : 0 < vectorSpectralWeight F x μ := by
      rw [vectorSpectralWeight_def]
      exact div_pos (pow_pos (norm_pos_iff.mpr h0) 2) (pow_pos (norm_pos_iff.mpr hx_ne) 2)
    have hterm := h μ hμ
    rw [smul_apply, Measure.dirac_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr hpos).ne', Set.indicator_apply_eq_zero,
      Set.mem_ofPred_eq] at hterm
    rw [Classical.not_not.mp fun hne ↦ one_ne_zero (hterm hne)]

/-- Cyclic unitary isomorphism $U_x : L^2(\mu_x) \simeq \mathcal{K}_x$ on $\mathrm{Im}(F)$. -/
def cyclicIsometry {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0) :
    Lp ℝ 2 (vectorSpectralMeasure F x) ≃ₗᵢ[ℝ] cyclicSubspace F x :=
  let U : Lp ℝ 2 (vectorSpectralMeasure F x) →ₗᵢ[ℝ] cyclicSubspace F x :=
    { toFun := fun f ↦ ⟨‖x‖⁻¹ • ∑ μ ∈ posEigenvalueFinset F,
        (f : ℝ → ℝ) μ • (spectralProj F μ).toEuclideanLin x, by
          rw [cyclicSubspace_eq_span_spectralProj hF x]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ hμ ↦ ?_)
          by_cases h0 : (spectralProj F μ).toEuclideanLin x = 0
          · rw [h0, smul_zero]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _
              (Submodule.subset_span ⟨μ, Finset.mem_of_mem_filter μ hμ, h0, rfl⟩)⟩
      map_add' := fun f g ↦ by
        ext1; simp only [Submodule.coe_add]
        rw [sum_spectralProj_congr_of_ae_eq hx_ne (Lp.coeFn_add f g)]
        simp [add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c f ↦ by
        ext1; simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
        rw [sum_spectralProj_congr_of_ae_eq hx_ne (Lp.coeFn_smul c f)]
        simp only [Pi.smul_apply, smul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by rw [smul_eq_mul, mul_left_comm]
      norm_map' := fun f ↦ by
        have hnx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
        change ‖‖x‖⁻¹ • ∑ μ ∈ posEigenvalueFinset F,
          (f : ℝ → ℝ) μ • (spectralProj F μ).toEuclideanLin x‖ = ‖f‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq f, L2.inner_def, integral_vectorSpectralMeasure,
          inner_smul_left, inner_smul_right, conj_trivial, sum_inner, ← mul_assoc]
        have hdiag : ∑ μ ∈ posEigenvalueFinset F,
            ⟪(f : ℝ → ℝ) μ • (spectralProj F μ).toEuclideanLin x,
              ∑ ν ∈ posEigenvalueFinset F, (f : ℝ → ℝ) ν • (spectralProj F ν).toEuclideanLin x⟫_ℝ =
            ∑ μ ∈ posEigenvalueFinset F,
              ((f : ℝ → ℝ) μ) ^ 2 * ‖(spectralProj F μ).toEuclideanLin x‖ ^ 2 :=
          Finset.sum_congr rfl fun μ hμ ↦ by
            rw [inner_sum, Finset.sum_eq_single μ]
            · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]; ring
            · intro ν _ hνμ
              rw [inner_smul_left, inner_smul_right, inner_spectralProj_of_ne F hνμ.symm, mul_zero,
                mul_zero]
            · intro h; exact absurd hμ h
        rw [hdiag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, vectorSpectralWeight_def]; field_simp }
  LinearIsometryEquiv.ofSurjective U <| fun y ↦ by
    have hy : y.1 ∈ Submodule.span ℝ {v | ∃ μ ∈ eigenvalueFinset F,
        (spectralProj F μ).toEuclideanLin x ≠ 0 ∧ v = (spectralProj F μ).toEuclideanLin x} := by
      rw [← cyclicSubspace_eq_span_spectralProj hF x]; exact y.2
    suffices ∃ f, (U f : EuclideanSpace ℝ m) = y.1 from let ⟨f, hf⟩ := this; ⟨f, Subtype.ext hf⟩
    refine Submodule.span_induction ?_ ⟨0, by rw [map_zero, Submodule.coe_zero]⟩
      (fun u v _ _ ⟨fu, hfu⟩ ⟨fv, hfv⟩ ↦ ⟨fu + fv, by rw [map_add, Submodule.coe_add, hfu, hfv]⟩)
      (fun c u _ ⟨fu, hfu⟩ ↦ ⟨c • fu, by rw [map_smul, Submodule.coe_smul_of_tower, hfu]⟩) hy
    rintro _ ⟨μ₀, hμ₀_eig, hμ₀_ne, rfl⟩
    have hμ₀_pos : μ₀ ∈ posEigenvalueFinset F :=
      mem_posEigenvalueFinset_iff.mpr ⟨mem_eigenvalueFinset_iff.mp hμ₀_eig,
        lt_of_le_of_ne (eigenvalueFinset_nonneg_of_posSemidef hF hμ₀_eig) fun h0 ↦
          hμ₀_ne (h0 ▸ spectralProj_zero_apply_of_mem_range hF.isHermitian hx_range)⟩
    let f₀ : ℝ → ℝ := Set.indicator {μ₀} fun _ ↦ ‖x‖
    refine ⟨(memLp_two_vectorSpectralMeasure F x f₀).toLp f₀, ?_⟩
    change ‖x‖⁻¹ • ∑ μ ∈ posEigenvalueFinset F, _ = (spectralProj F μ₀).toEuclideanLin x
    rw [sum_spectralProj_congr_of_ae_eq hx_ne
      (MemLp.coeFn_toLp (memLp_two_vectorSpectralMeasure F x f₀)), Finset.sum_eq_single μ₀]
    · simp [f₀, inv_smul_smul₀ (norm_ne_zero_iff.mpr hx_ne)]
    · intro μ _ hμ; simp [f₀, hμ]
    · intro h; exact absurd hμ₀_pos h

@[simp]
theorem coe_cyclicIsometry_apply {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0)
    (f : Lp ℝ 2 (vectorSpectralMeasure F x)) :
    (cyclicIsometry hF hx_range hx_ne f : EuclideanSpace ℝ m) =
      ‖x‖⁻¹ • ∑ μ ∈ posEigenvalueFinset F,
        (f : ℝ → ℝ) μ • (spectralProj F μ).toEuclideanLin x := rfl

theorem coe_cyclicIsometry_toLp {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0) (f : ℝ → ℝ)
    (hf : MemLp f 2 (vectorSpectralMeasure F x)) :
    (cyclicIsometry hF hx_range hx_ne (hf.toLp f) : EuclideanSpace ℝ m) =
      ‖x‖⁻¹ • ∑ μ ∈ posEigenvalueFinset F, f μ • (spectralProj F μ).toEuclideanLin x := by
  rw [coe_cyclicIsometry_apply, sum_spectralProj_congr_of_ae_eq hx_ne (MemLp.coeFn_toLp hf)]

/-- Inner-product preservation $\langle U_x f, U_x g \rangle = \int f g \, d\mu_x$. -/
theorem inner_cyclicIsometry {F : Matrix m m ℝ} (hF : F.PosSemidef) {x : EuclideanSpace ℝ m}
    (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0)
    (f g : Lp ℝ 2 (vectorSpectralMeasure F x)) :
    ⟪(cyclicIsometry hF hx_range hx_ne f : EuclideanSpace ℝ m),
      (cyclicIsometry hF hx_range hx_ne g : EuclideanSpace ℝ m)⟫_ℝ =
      ∫ lam, f lam * g lam ∂(vectorSpectralMeasure F x) := by
  change ⟪cyclicIsometry hF hx_range hx_ne f, cyclicIsometry hF hx_range hx_ne g⟫_ℝ = _
  rw [(cyclicIsometry hF hx_range hx_ne).inner_map_map, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- Quadratic-form identity $(x^\top h(F) x) / \|x\|^2 = \int h(\lambda) \, d\mu_x(\lambda)$. -/
theorem inner_cfc_div_norm_sq_eq_integral {F : Matrix m m ℝ} (hF : F.PosSemidef)
    {x : EuclideanSpace ℝ m} (hx_range : x ∈ LinearMap.range F.toEuclideanLin) (hx_ne : x ≠ 0)
    (h : ℝ → ℝ) :
    ⟪x, (cfc h F).toEuclideanLin x⟫_ℝ / ‖x‖ ^ 2 = ∫ lam, h lam ∂(vectorSpectralMeasure F x) := by
  rw [← inner_sum_posEigenvalueFinset_spectralProj_div_norm_sq F hx_ne h]; congr 2
  rw [cfc_eq_sum_eigenvalueFinset_smul_spectralProj hF.isHermitian h, map_sum, LinearMap.sum_apply,
    map_sum, LinearMap.sum_apply, posEigenvalueFinset_def]
  exact (Finset.sum_filter_of_ne fun μ hμ hne ↦ lt_of_le_of_ne
    (eigenvalueFinset_nonneg_of_posSemidef hF hμ) fun h0 ↦ hne <| by
      rw [← h0, map_smul, LinearMap.smul_apply,
        spectralProj_zero_apply_of_mem_range hF.isHermitian hx_range, smul_zero]).symm

end CyclicIsometry

end Papers.arxiv_2602_02224
