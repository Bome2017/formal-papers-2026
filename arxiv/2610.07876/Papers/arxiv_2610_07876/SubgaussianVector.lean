module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antoine Song and Michel Talagrand,
"A very short proof of the subgaussian convex-order comparison theorem", arXiv:2610.07876 (v1),
https://arxiv.org/abs/2610.07876. Original paper copyright (c) 2026 Antoine Song and Michel
Talagrand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Subgaussian Random Vectors, Tensor-Power Copies, and Convex Integrability

Foundational theory of centered subgaussian random vectors, independent identically distributed
Euclidean tensor-power assemblies, and affine minorants of convex functions on finite-dimensional
real inner product spaces, formalized under standard Lean axioms for Song and Talagrand's short
proof of the subgaussian convex-order comparison theorem (`arXiv:2610.07876v1`).

## Main declarations

- **Directional MGF and Gaussian characterizations**:
  - `Papers.arxiv_2610_07876.isSubgaussianVec_one_iff_exp_inner_le`: unit-proxy subgaussianity is
    equivalent to $\mathbb{E}[\exp\langle a, X\rangle] \le \exp(\|a\|^2 / 2)$ for all $a \in E$.
  - `Papers.arxiv_2610_07876.HasLaw.hasSubgaussianMGF_inner_stdGaussian`,
    `Papers.arxiv_2610_07876.HasLaw.isSubgaussianVec_stdGaussian`,
    `Papers.arxiv_2610_07876.HasLaw.integrable_exp_inner_stdGaussian`,
    `Papers.arxiv_2610_07876.HasLaw.integral_exp_inner_stdGaussian`: directional subgaussianity
    and exact exponential moments $\mathbb{E}[\exp\langle a, G\rangle] = \exp(\|a\|^2 / 2)$ for
    any random vector $G$ with standard Gaussian law `stdGaussian E`.
  - `Papers.arxiv_2610_07876.isSubgaussianVec_one_iff_le_stdGaussian`: equivalence between
    `IsSubgaussianVec X 1 μ` and domination of directional exponential moments by a standard
    Gaussian vector $G$.
  - `Papers.arxiv_2610_07876.isSubgaussianVec_one_iff_hasSubgaussianVectorMGF`: equivalence between
    `IsSubgaussianVec X 1 μ` and `HasSubgaussianVectorMGF X 0 1 μ` on `EuclideanSpace ℝ n`.
- **Measurability, moments, and centering in finite dimensions**:
  - `Papers.arxiv_2610_07876.IsSubgaussianVec.aemeasurable_of_finiteDimensional`,
    `Papers.arxiv_2610_07876.IsSubgaussianVec.memLp_two_of_finiteDimensional`,
    `Papers.arxiv_2610_07876.IsSubgaussianVec.integrable_of_finiteDimensional`,
    `Papers.arxiv_2610_07876.IsSubgaussianVec.integral_eq_zero_of_finiteDimensional`: automatic
    almost-everywhere measurability, square-integrability, Bochner integrability, and zero mean
    $\mathbb{E}[X] = 0$ on finite-dimensional real inner product spaces.
- **i.i.d. tensor-power product assembly on Euclidean spaces**:
  - `Papers.arxiv_2610_07876.iidEuclideanVec`, `Papers.arxiv_2610_07876.iidEuclideanSlice`,
    `Papers.arxiv_2610_07876.euclideanProdEquiv`: block assembly $\bar X = (X_1, \ldots, X_M)$ on
    `EuclideanSpace ℝ (Fin M × Fin N)`, continuous linear coordinate-block slices, orthogonal
    inner-product and norm decompositions (`Papers.arxiv_2610_07876.inner_eq_sum_iidEuclideanSlice`,
    `Papers.arxiv_2610_07876.norm_sq_eq_sum_iidEuclideanSlice`), and isometric identification with
    `EuclideanSpace ℝ (Fin (M * N))`.
  - `Papers.arxiv_2610_07876.IsSubgaussianVec.iidEuclideanVec`: $M$ i.i.d. copies of a
    $1$-subgaussian random vector in $\mathbb{R}^N$ form a $1$-subgaussian vector in
    $\mathbb{R}^{M \times N}$.
  - `Papers.arxiv_2610_07876.HasLaw.iidEuclideanVec_stdGaussian`: $M$ i.i.d. copies of a standard
    Gaussian vector in $\mathbb{R}^N$ have the standard Gaussian law in $\mathbb{R}^{M \times N}$.
- **Convex affine minorants and expectation finiteness**:
  - `Papers.arxiv_2610_07876.exists_affine_minorant_of_convexOn`: every globally convex real-valued
    function $\varphi : E \to \mathbb{R}$ on a finite-dimensional real inner product space admits a
    global affine minorant $x \mapsto c + \langle a, x\rangle$.
  - `Papers.arxiv_2610_07876.integrable_negPart_comp_of_convexOn`,
    `Papers.arxiv_2610_07876.integrable_comp_iff_lintegral_ofReal_lt_top_of_convexOn`: for any
    integrable random vector $Y$ on a finite measure space and convex $\varphi : E \to \mathbb{R}$,
    the negative part $\max(-\varphi(Y), 0)$ is integrable and Bochner integrability of
    $\varphi \circ Y$ is equivalent to $\int^- \mathrm{ofReal}(\varphi(Y)) < \infty$.

## Source correspondence

Corresponds to `subgaussian_comparison.tex`:
- Subgaussian vector definition, standard Gaussian MGF identity, and centering (`lines 115–118`):
  `isSubgaussianVec_one_iff_exp_inner_le`, `HasLaw.integral_exp_inner_stdGaussian`,
  `isSubgaussianVec_one_iff_le_stdGaussian`,
  `IsSubgaussianVec.integral_eq_zero_of_finiteDimensional`.
- Expectation finiteness $\mathbb{E}[\varphi(G)] < \infty$ in Theorem 0.1 (`line 122`):
  `exists_affine_minorant_of_convexOn`, `integrable_negPart_comp_of_convexOn`,
  `integrable_comp_iff_lintegral_ofReal_lt_top_of_convexOn`.
- Tensor-power i.i.d. copies $\bar X = (X_1, \ldots, X_M)$ and $\bar G = (G_1, \ldots, G_M)$
  (`lines 155–158`): `iidEuclideanVec`, `iidEuclideanSlice`, `euclideanProdEquiv`,
  `IsSubgaussianVec.iidEuclideanVec`, `HasLaw.iidEuclideanVec_stdGaussian`.
-/

open MeasureTheory Real Set Complex ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_07876

public section

/-! ### 1. Directional MGF and Gaussian Characterizations -/

section InnerProductMGF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}

/-- Unit-proxy subgaussianity of a random vector $X : \Omega \to E$ is equivalent to integrability
of $\exp\langle a, X\rangle$ together with the directional exponential-moment bound
$\int \exp\langle a, X(\omega)\rangle\,d\mu(\omega) \le \exp(\|a\|^2 / 2)$ for every $a \in E$. -/
theorem isSubgaussianVec_one_iff_exp_inner_le :
    IsSubgaussianVec X 1 μ ↔
      ∀ a : E, Integrable (fun ω ↦ Real.exp ⟪a, X ω⟫) μ ∧
        ∫ ω, Real.exp ⟪a, X ω⟫ ∂μ ≤ Real.exp (‖a‖ ^ 2 / 2) := by
  rw [isSubgaussianVec_iff]
  refine ⟨fun h a ↦ ?_, fun h u ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have ha := h a
    refine ⟨by simpa only [one_mul] using ha.integrable_exp_mul 1, ?_⟩
    have hm := ha.mgf_le 1
    rw [mgf] at hm
    simpa only [one_mul, mul_one, NNReal.coe_pow, coe_nnNorm, one_pow] using hm
  · simpa only [real_inner_smul_left] using (h (t • u)).1
  · have ht := (h (t • u)).2
    rw [mgf]
    simpa only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_one,
      NNReal.coe_pow, coe_nnNorm, mul_comm (t ^ 2) (‖u‖ ^ 2)] using ht

end InnerProductMGF

section StdGaussianLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}
  {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {G : Ω' → E}

/-- If $G : \Omega' \to E$ has law `stdGaussian E` under $\nu$, then for every $a \in E$ the linear
observable $\omega' \mapsto \langle a, G(\omega')\rangle$ has a subgaussian MGF with variance proxy
$\|a\|_+^2$. -/
theorem HasLaw.hasSubgaussianMGF_inner_stdGaussian (hG : HasLaw G (stdGaussian E) ν) (a : E) :
    HasSubgaussianMGF (fun ω' ↦ ⟪a, G ω'⟫) (‖a‖₊ ^ 2) ν :=
  HasSubgaussianMGF.of_map hG.aemeasurable
    (hG.map_eq.symm ▸ ProbabilityTheory.hasSubgaussianMGF_inner_stdGaussian a)

/-- Any random vector $G : \Omega' \to E$ with standard Gaussian law `stdGaussian E` is
$1$-subgaussian. -/
theorem HasLaw.isSubgaussianVec_stdGaussian (hG : HasLaw G (stdGaussian E) ν) :
    IsSubgaussianVec G 1 ν :=
  isSubgaussianVec_iff.mpr fun a ↦ by
    simpa only [mul_one] using HasLaw.hasSubgaussianMGF_inner_stdGaussian hG a

/-- If $G : \Omega' \to E$ has law `stdGaussian E` under $\nu$, then $\exp\langle a, G\rangle$ is
$\nu$-integrable for every direction $a \in E$. -/
theorem HasLaw.integrable_exp_inner_stdGaussian (hG : HasLaw G (stdGaussian E) ν) (a : E) :
    Integrable (fun ω' ↦ Real.exp ⟪a, G ω'⟫) ν := by
  simpa only [one_mul] using
    (HasLaw.hasSubgaussianMGF_inner_stdGaussian hG a).integrable_exp_mul 1

/-- Exact directional exponential moment of a standard Gaussian vector: if $G : \Omega' \to E$ has
law `stdGaussian E` under $\nu$, then
$\int \exp\langle a, G(\omega')\rangle\,d\nu(\omega') = \exp(\|a\|^2 / 2)$ for every $a \in E$. -/
theorem HasLaw.integral_exp_inner_stdGaussian (hG : HasLaw G (stdGaussian E) ν) (a : E) :
    ∫ ω', Real.exp ⟪a, G ω'⟫ ∂ν = Real.exp (‖a‖ ^ 2 / 2) := by
  let L : StrongDual ℝ E := innerSL ℝ a
  have hmgf := IsGaussian.mgf_dual (μ := stdGaussian E) L 1 L.continuous.aemeasurable
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hmgf
  have hstd : ∫ x : E, Real.exp ⟪a, x⟫ ∂stdGaussian E = Real.exp (‖a‖ ^ 2 / 2) := by
    rw [mgf] at hmgf
    simp only [one_mul, L, innerSL_apply_apply ℝ] at hmgf
    exact hmgf.trans (by congr 1; ring)
  have hmeas : AEStronglyMeasurable (fun x : E ↦ Real.exp ⟪a, x⟫) (ν.map G) :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  calc ∫ ω', Real.exp ⟪a, G ω'⟫ ∂ν
      = ∫ x : E, Real.exp ⟪a, x⟫ ∂ν.map G := (integral_map hG.aemeasurable hmeas).symm
    _ = ∫ x : E, Real.exp ⟪a, x⟫ ∂stdGaussian E := by rw [hG.map_eq]
    _ = Real.exp (‖a‖ ^ 2 / 2) := hstd

/-- Characterization of unit-proxy subgaussian random vectors by directional MGF domination against
any standard Gaussian random vector $G : \Omega' \to E$. -/
theorem isSubgaussianVec_one_iff_le_stdGaussian (hG : HasLaw G (stdGaussian E) ν) :
    IsSubgaussianVec X 1 μ ↔
      ∀ a : E, Integrable (fun ω ↦ Real.exp ⟪a, X ω⟫) μ ∧
        ∫ ω, Real.exp ⟪a, X ω⟫ ∂μ ≤ ∫ ω', Real.exp ⟪a, G ω'⟫ ∂ν := by
  simp_rw [isSubgaussianVec_one_iff_exp_inner_le, HasLaw.integral_exp_inner_stdGaussian hG]

end StdGaussianLaw

section EuclideanBridge

variable {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → EuclideanSpace ℝ n}

/-- A random vector `X : Ω → EuclideanSpace ℝ n` has subgaussian vector MGF with center `μ₀`
and variance proxy `σ` if `0 ≤ σ` and for every direction `a`, `exp ⟪a, X - μ₀⟫` is integrable
with integral at most `exp (σ ^ 2 * ‖a‖ ^ 2 / 2)`. -/
def HasSubgaussianVectorMGF (X : Ω → EuclideanSpace ℝ n) (μ₀ : EuclideanSpace ℝ n)
    (σ : ℝ) (μ : Measure Ω) : Prop :=
  0 ≤ σ ∧ ∀ a : EuclideanSpace ℝ n,
    Integrable (fun ω ↦ Real.exp ⟪a, X ω - μ₀⟫) μ ∧
      ∫ ω, Real.exp ⟪a, X ω - μ₀⟫ ∂μ ≤ Real.exp (σ ^ 2 * ‖a‖ ^ 2 / 2)

private lemma hasSubgaussianVectorMGF_iff {μ₀ : EuclideanSpace ℝ n} {σ : ℝ} :
    HasSubgaussianVectorMGF X μ₀ σ μ ↔
      0 ≤ σ ∧ ∀ a : EuclideanSpace ℝ n,
        Integrable (fun ω ↦ Real.exp ⟪a, X ω - μ₀⟫) μ ∧
          ∫ ω, Real.exp ⟪a, X ω - μ₀⟫ ∂μ ≤ Real.exp (σ ^ 2 * ‖a‖ ^ 2 / 2) :=
  Iff.rfl

/-- Equivalence between `IsSubgaussianVec X 1 μ` and `HasSubgaussianVectorMGF X 0 1 μ` on
`EuclideanSpace ℝ n`. -/
theorem isSubgaussianVec_one_iff_hasSubgaussianVectorMGF :
    IsSubgaussianVec X 1 μ ↔ HasSubgaussianVectorMGF X 0 1 μ := by
  rw [isSubgaussianVec_one_iff_exp_inner_le, hasSubgaussianVectorMGF_iff]
  simp only [zero_le_one, true_and, sub_zero, one_pow, one_mul]

end EuclideanBridge

/-! ### 2. Measurability, Moments, and Centering in Finite Dimensions -/

section FiniteDimensionalMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E} {c : ℝ≥0}

/-- Every subgaussian random vector in a finite-dimensional Borel real inner product space is
almost-everywhere measurable. -/
theorem IsSubgaussianVec.aemeasurable_of_finiteDimensional (hX : IsSubgaussianVec X c μ) :
    AEMeasurable X μ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : AEMeasurable (fun ω ↦ ∑ i, ⟪b i, X ω⟫ • b i) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((continuous_id.smul continuous_const).measurable.comp_aemeasurable
        (hX.hasSubgaussianMGF_inner (b i)).aemeasurable)
  exact hsum.congr (.of_forall fun ω ↦ b.sum_repr' (X ω))

end FiniteDimensionalMeasurability

section FiniteDimensionalMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E} {c : ℝ≥0}

/-- Every subgaussian random vector in a finite-dimensional real inner product space belongs to
$L^2(\mu)$. -/
theorem IsSubgaussianVec.memLp_two_of_finiteDimensional (hX : IsSubgaussianVec X c μ) :
    MemLp X 2 μ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : MemLp (fun ω ↦ ∑ i, ⟪b i, X ω⟫ • b i) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ by
      have hm : MemLp (fun ω ↦ ⟪b i, X ω⟫) 2 μ := by
        simpa using (hX.hasSubgaussianMGF_inner (b i)).memLp 2
      exact ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)).comp_memLp' hm).ae_eq
        (.of_forall fun ω ↦ by simp)
  exact hsum.ae_eq (.of_forall fun ω ↦ b.sum_repr' (X ω))

/-- Every subgaussian random vector in a finite-dimensional real inner product space is Bochner
integrable. -/
theorem IsSubgaussianVec.integrable_of_finiteDimensional (hX : IsSubgaussianVec X c μ) :
    Integrable X μ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : Integrable (fun ω ↦ ∑ i, ⟪b i, X ω⟫ • b i) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (hX.hasSubgaussianMGF_inner (b i)).integrable.smul_const (b i)
  exact hsum.congr (.of_forall fun ω ↦ b.sum_repr' (X ω))

/-- On a probability space, every subgaussian random vector in a finite-dimensional real inner
product space has expectation zero. -/
theorem IsSubgaussianVec.integral_eq_zero_of_finiteDimensional [IsProbabilityMeasure μ]
    (hX : IsSubgaussianVec X c μ) :
    ∫ ω, X ω ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hrepr : ∀ ω, X ω = ∑ i, ⟪b i, X ω⟫ • b i := fun ω ↦ (b.sum_repr' (X ω)).symm
  calc ∫ ω, X ω ∂μ
      = ∫ ω, (∑ i, ⟪b i, X ω⟫ • b i) ∂μ := integral_congr_ae (.of_forall hrepr)
    _ = ∑ i, ∫ ω, ⟪b i, X ω⟫ • b i ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦
          (hX.hasSubgaussianMGF_inner (b i)).integrable.smul_const (b i)
    _ = ∑ i, (∫ ω, ⟪b i, X ω⟫ ∂μ) • b i := by
        refine Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (b i)
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [(hX.hasSubgaussianMGF_inner (b i)).integral_eq_zero, zero_smul]

end FiniteDimensionalMoments

/-! ### 3. i.i.d. Tensor-Power Product Assembly -/

section TensorPowerEuclidean

/-- Tensor-power block assembly taking a random vector $X : \Omega \to \mathbb{R}^N$ to the product
map $\bar X : (\mathrm{Fin}\,M \to \Omega) \to \mathbb{R}^{M \times N}$ with coordinates
$\bar X(\omega)_{(i, j)} = X(\omega_i)_j$. -/
noncomputable def iidEuclideanVec {Ω : Type*} (M : ℕ) {N : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin N)) :
    (Fin M → Ω) → EuclideanSpace ℝ (Fin M × Fin N) :=
  fun ω ↦ WithLp.toLp 2 (fun p : Fin M × Fin N ↦ (X (ω p.1)).ofLp p.2)

/-- Definitional unfolding of `iidEuclideanVec`. -/
theorem iidEuclideanVec_def {Ω : Type*} (M : ℕ) {N : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin N)) (ω : Fin M → Ω) :
    iidEuclideanVec M X ω =
      WithLp.toLp 2 (fun p : Fin M × Fin N ↦ (X (ω p.1)).ofLp p.2) := by
  rfl

@[simp, grind =]
theorem iidEuclideanVec_ofLp {Ω : Type*} (M : ℕ) {N : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin N)) (ω : Fin M → Ω) (p : Fin M × Fin N) :
    (iidEuclideanVec M X ω).ofLp p = (X (ω p.1)).ofLp p.2 := by
  rfl

/-- Continuous linear map extracting the $i$-th block
$x \mapsto (x_{(i, j)})_{j \in \mathrm{Fin}\,N}$ from `EuclideanSpace ℝ (Fin M × Fin N)` into
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def iidEuclideanSlice {M N : ℕ} (i : Fin M) :
    EuclideanSpace ℝ (Fin M × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (fun j : Fin N ↦ x.ofLp (i, j))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Definitional unfolding of `iidEuclideanSlice`. -/
theorem iidEuclideanSlice_def {M N : ℕ} (i : Fin M)
    (x : EuclideanSpace ℝ (Fin M × Fin N)) :
    iidEuclideanSlice i x = WithLp.toLp 2 (fun j : Fin N ↦ x.ofLp (i, j)) := by
  rfl

@[simp, grind =]
theorem iidEuclideanSlice_ofLp {M N : ℕ} (i : Fin M)
    (x : EuclideanSpace ℝ (Fin M × Fin N)) (j : Fin N) :
    (iidEuclideanSlice i x).ofLp j = x.ofLp (i, j) := by
  rfl

@[simp, grind =]
theorem iidEuclideanSlice_iidEuclideanVec {Ω : Type*} {M N : ℕ} (i : Fin M)
    (X : Ω → EuclideanSpace ℝ (Fin N)) (ω : Fin M → Ω) :
    iidEuclideanSlice i (iidEuclideanVec M X ω) = X (ω i) := by
  ext j
  simp

/-- Block decomposition of the inner product on `EuclideanSpace ℝ (Fin M × Fin N)` across its $M$
slices `iidEuclideanSlice i`. -/
theorem inner_eq_sum_iidEuclideanSlice {M N : ℕ}
    (x y : EuclideanSpace ℝ (Fin M × Fin N)) :
    ⟪x, y⟫ = ∑ i : Fin M, ⟪iidEuclideanSlice i x, iidEuclideanSlice i y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, iidEuclideanSlice_ofLp]
  exact Fintype.sum_prod_type _

/-- Block decomposition of the squared Euclidean norm on `EuclideanSpace ℝ (Fin M × Fin N)` across
its $M$ slices `iidEuclideanSlice i`. -/
theorem norm_sq_eq_sum_iidEuclideanSlice {M N : ℕ}
    (x : EuclideanSpace ℝ (Fin M × Fin N)) :
    ‖x‖ ^ 2 = ∑ i : Fin M, ‖iidEuclideanSlice i x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum_iidEuclideanSlice x x

/-- Linear isometric equivalence identifying `EuclideanSpace ℝ (Fin M × Fin N)` with
`EuclideanSpace ℝ (Fin (M * N))` via `finProdFinEquiv`. -/
noncomputable def euclideanProdEquiv (M N : ℕ) :
    EuclideanSpace ℝ (Fin M × Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (M * N)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv

/-- Definitional unfolding of `euclideanProdEquiv`. -/
theorem euclideanProdEquiv_def (M N : ℕ) :
    euclideanProdEquiv M N = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv := by
  rfl

@[simp, grind =]
theorem euclideanProdEquiv_ofLp (M N : ℕ)
    (x : EuclideanSpace ℝ (Fin M × Fin N)) (k : Fin (M * N)) :
    (euclideanProdEquiv M N x).ofLp k = x.ofLp (finProdFinEquiv.symm k) := by
  rfl

@[simp, grind =]
theorem euclideanProdEquiv_symm_ofLp (M N : ℕ)
    (y : EuclideanSpace ℝ (Fin (M * N))) (p : Fin M × Fin N) :
    ((euclideanProdEquiv M N).symm y).ofLp p = y.ofLp (finProdFinEquiv p) := by
  simp [euclideanProdEquiv]

/-- Assembling $M$ independent identically distributed copies of a $1$-subgaussian random vector
$X : \Omega \to \mathbb{R}^N$ on the product probability space $\mu^{\otimes M}$ yields a
$1$-subgaussian random vector in `EuclideanSpace ℝ (Fin M × Fin N)`. -/
theorem IsSubgaussianVec.iidEuclideanVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {X : Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsSubgaussianVec X 1 μ) (M : ℕ) :
    IsSubgaussianVec (iidEuclideanVec M X) 1 (Measure.pi fun _ : Fin M ↦ μ) := by
  rw [isSubgaussianVec_one_iff_exp_inner_le]
  intro a
  have hslice := fun i : Fin M ↦
    (isSubgaussianVec_one_iff_exp_inner_le.mp hX) (iidEuclideanSlice i a)
  let f : Fin M → Ω → ℝ := fun i z ↦ Real.exp ⟪iidEuclideanSlice i a, X z⟫
  have hpt : ∀ ω : Fin M → Ω,
      Real.exp ⟪a, _root_.Papers.arxiv_2610_07876.iidEuclideanVec M X ω⟫ =
        ∏ i : Fin M, f i (ω i) := fun ω ↦ by
    rw [inner_eq_sum_iidEuclideanSlice]
    simp only [iidEuclideanSlice_iidEuclideanVec, Real.exp_sum, f]
  have hint : Integrable (fun ω : Fin M → Ω ↦ ∏ i : Fin M, f i (ω i))
      (Measure.pi fun _ : Fin M ↦ μ) :=
    Integrable.fintype_prod fun i ↦ (hslice i).1
  refine ⟨hint.congr (.of_forall fun ω ↦ (hpt ω).symm), ?_⟩
  calc ∫ ω, Real.exp ⟪a, _root_.Papers.arxiv_2610_07876.iidEuclideanVec M X ω⟫
          ∂Measure.pi (fun _ : Fin M ↦ μ)
      = ∫ ω, (∏ i : Fin M, f i (ω i)) ∂Measure.pi (fun _ : Fin M ↦ μ) :=
        integral_congr_ae (.of_forall hpt)
    _ = ∏ i : Fin M, ∫ z, f i z ∂μ := integral_fintype_prod_eq_prod _
    _ ≤ ∏ i : Fin M, Real.exp (‖iidEuclideanSlice i a‖ ^ 2 / 2) := by
        gcongr with i
        exact (hslice i).2
    _ = Real.exp (‖a‖ ^ 2 / 2) := by
        rw [← Real.exp_sum, ← Finset.sum_div, norm_sq_eq_sum_iidEuclideanSlice]

/-- Assembling $M$ independent identically distributed copies of a standard Gaussian vector
$G : \Omega' \to \mathbb{R}^N$ on the product probability space $\nu^{\otimes M}$ produces a random
vector with the standard Gaussian law `stdGaussian (EuclideanSpace ℝ (Fin M × Fin N))`. -/
theorem HasLaw.iidEuclideanVec_stdGaussian {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {N : ℕ} {G : Ω' → EuclideanSpace ℝ (Fin N)}
    (hG : HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν) (M : ℕ) :
    HasLaw (iidEuclideanVec M G)
      (stdGaussian (EuclideanSpace ℝ (Fin M × Fin N))) (Measure.pi fun _ : Fin M ↦ ν) := by
  let μpi : Measure (Fin M → Ω') := Measure.pi fun _ : Fin M ↦ ν
  have hmeas : AEMeasurable (iidEuclideanVec M G) μpi :=
    IsSubgaussianVec.aemeasurable_of_finiteDimensional
      (IsSubgaussianVec.iidEuclideanVec (HasLaw.isSubgaussianVec_stdGaussian hG) M)
  refine ⟨hmeas, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  rw [charFun_stdGaussian, charFun_apply, integral_map hmeas (by fun_prop)]
  let g : Fin M → Ω' → ℂ := fun i z ↦
    Complex.exp ((⟪G z, iidEuclideanSlice i t⟫ : ℂ) * Complex.I)
  have hpt : ∀ ω : Fin M → Ω',
      Complex.exp ((⟪iidEuclideanVec M G ω, t⟫ : ℂ) * Complex.I) =
        ∏ i : Fin M, g i (ω i) := fun ω ↦ by
    rw [inner_eq_sum_iidEuclideanSlice]
    simp only [iidEuclideanSlice_iidEuclideanVec, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, g]
  have hterm : ∀ i : Fin M,
      ∫ z, g i z ∂ν = Complex.exp (- (‖iidEuclideanSlice i t‖ : ℂ) ^ 2 / 2) := fun i ↦ by
    have hmap : ∫ z, g i z ∂ν =
        charFun (stdGaussian (EuclideanSpace ℝ (Fin N))) (iidEuclideanSlice i t) := by
      rw [charFun_apply, ← hG.map_eq, integral_map hG.aemeasurable (by fun_prop)]
    exact hmap.trans (charFun_stdGaussian (iidEuclideanSlice i t))
  calc ∫ ω, Complex.exp ((⟪iidEuclideanVec M G ω, t⟫ : ℂ) * Complex.I) ∂μpi
      = ∫ ω, (∏ i : Fin M, g i (ω i)) ∂μpi := integral_congr_ae (.of_forall hpt)
    _ = ∏ i : Fin M, ∫ z, g i z ∂ν := integral_fintype_prod_eq_prod _
    _ = ∏ i : Fin M, Complex.exp (- (‖iidEuclideanSlice i t‖ : ℂ) ^ 2 / 2) := by
        simp_rw [hterm]
    _ = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
        rw [← Complex.exp_sum]
        congr 1
        simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_pow,
          ← Complex.ofReal_sum, norm_sq_eq_sum_iidEuclideanSlice]

end TensorPowerEuclidean

/-! ### 4. Convex Affine Minorants and Expectation Finiteness Equivalence -/

section ConvexIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every globally convex real-valued function $\varphi : E \to \mathbb{R}$ on a finite-dimensional
real inner product space admits a global affine minorant $x \mapsto c + \langle a, x\rangle$. -/
theorem exists_affine_minorant_of_convexOn {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ (c : ℝ) (a : E), ∀ x : E, c + ⟪a, x⟫ ≤ φ x := by
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hlsc : LowerSemicontinuousOn φ Set.univ :=
    hcont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ
  obtain ⟨l, c, hlc, -⟩ :=
    ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (s := Set.univ) (x := (0 : E)) (a := φ 0 - 1)
      (Set.mem_univ 0) (by linarith) isClosed_univ hlsc hφ
  refine ⟨c, (InnerProductSpace.toDual ℝ E).symm l, fun x ↦ ?_⟩
  have hx := hlc ⟨x, Set.mem_univ x⟩
  simp only [Pi.add_apply, Function.comp_apply, RCLike.re_to_real, Set.domRestrict_apply,
    Function.const_apply] at hx
  rwa [InnerProductSpace.toDual_symm_apply, add_comm]

/-- For any Bochner integrable random vector $Y : \Omega \to E$ on a finite measure space and any
globally convex function $\varphi : E \to \mathbb{R}$ on a finite-dimensional real inner product
space, the negative part $\omega \mapsto \max(-\varphi(Y(\omega)), 0)$ is integrable. -/
theorem integrable_negPart_comp_of_convexOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → E} (hY : Integrable Y μ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Integrable (fun ω ↦ max (-φ (Y ω)) 0) μ := by
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨c, a, hmin⟩ := exists_affine_minorant_of_convexOn hφ
  have hmaj : Integrable (fun ω ↦ |c| + ‖a‖ * ‖Y ω‖) μ :=
    (integrable_const |c|).add (hY.norm.const_mul ‖a‖)
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (-φ (Y ω)) 0) μ :=
    ((continuous_neg.comp hcont).max continuous_const).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine hmaj.mono' hmeas (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ max (-φ (Y ω)) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg hnn]
  refine max_le ?_ (add_nonneg (abs_nonneg c) (mul_nonneg (norm_nonneg a) (norm_nonneg (Y ω))))
  have h1 := hmin (Y ω)
  have h2 : -c ≤ |c| := neg_le_abs c
  have h3 : -⟪a, Y ω⟫ ≤ ‖a‖ * ‖Y ω‖ := by
    calc -⟪a, Y ω⟫ ≤ |⟪a, Y ω⟫| := neg_le_abs _
      _ ≤ ‖a‖ * ‖Y ω‖ := abs_real_inner_le_norm a (Y ω)
  linarith

/-- For any Bochner integrable random vector $Y : \Omega \to E$ on a finite measure space and any
globally convex function $\varphi : E \to \mathbb{R}$ on a finite-dimensional real inner product
space, Bochner integrability of $\varphi \circ Y$ is equivalent to finiteness of the upper Lebesgue
integral $\int^- \mathrm{ofReal}(\varphi(Y))\,d\mu < \infty$. -/
theorem integrable_comp_iff_lintegral_ofReal_lt_top_of_convexOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → E} (hY : Integrable Y μ)
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Integrable (fun ω ↦ φ (Y ω)) μ ↔ ∫⁻ ω, ENNReal.ofReal (φ (Y ω)) ∂μ < ⊤ := by
  refine ⟨fun h ↦ (lintegral_ofReal_le_lintegral_eNorm _).trans_lt h.2, fun hfin ↦ ?_⟩
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hpos_meas : AEStronglyMeasurable (fun ω ↦ max (φ (Y ω)) 0) μ :=
    (hcont.max continuous_const).comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hofReal : ∀ ω, ENNReal.ofReal (max (φ (Y ω)) 0) = ENNReal.ofReal (φ (Y ω)) := fun ω ↦ by
    rcases le_total 0 (φ (Y ω)) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h0]
  have hpos : Integrable (fun ω ↦ max (φ (Y ω)) 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable hpos_meas
      (.of_forall fun _ ↦ le_max_right _ _)).mp ?_
    simp_rw [hofReal]
    exact hfin.ne
  have hneg : Integrable (fun ω ↦ max (-φ (Y ω)) 0) μ :=
    integrable_negPart_comp_of_convexOn hY hφ
  refine (hpos.sub hneg).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply]
  rcases le_total 0 (φ (Y ω)) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]

end ConvexIntegrability

end

end Papers.arxiv_2610_07876
