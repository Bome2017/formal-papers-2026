module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.MultidimBoxKernel
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.RiemannLiouville1D

/-!
# Complexification Machinery for $L^p(\mu, \mathbb{C})$ and $C(X, \mathbb{C})$

General complex/real splitting, complexification, and real-restriction operators on
$L^p(\mu, \mathbb{C})$ ($1 \le p \le \infty$) and $C(X, \mathbb{C})$ ($X$ compact), supporting the
Remark 3.3 complex-valued bounded-domain characterizations of *Characterizations of fractional
operators via integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet,
proved under standard Lean axioms.
-/

namespace Papers.arxiv_2604_00714

open MeasureTheory Set Filter Topology

public section

open scoped ENNReal Topology

/-! ### 1. Complexification and Real/Imaginary Splitting on $L^p(\mu, \mathbb{C})$ -/

/-- Continuous $\mathbb{R}$-linear real-part projection
$L^p(\mu, \mathbb{C}) \to L^p(\mu, \mathbb{R})$. -/
noncomputable def lpComplexRe {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p μ →L[ℝ] Lp ℝ p μ :=
  Complex.reCLM.compLpL p μ

/-- Definitional unfolding of `lpComplexRe`. -/
theorem lpComplexRe_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lpComplexRe μ p = Complex.reCLM.compLpL p μ := by rfl

/-- Almost-everywhere evaluation of `lpComplexRe`. -/
theorem coeFn_lpComplexRe {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) : (lpComplexRe μ p f : X → ℝ) =ᵐ[μ] fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLpL f

/-- Continuous $\mathbb{R}$-linear imaginary-part projection
$L^p(\mu, \mathbb{C}) \to L^p(\mu, \mathbb{R})$. -/
noncomputable def lpComplexIm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p μ →L[ℝ] Lp ℝ p μ :=
  Complex.imCLM.compLpL p μ

/-- Definitional unfolding of `lpComplexIm`. -/
theorem lpComplexIm_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lpComplexIm μ p = Complex.imCLM.compLpL p μ := by rfl

/-- Almost-everywhere evaluation of `lpComplexIm`. -/
theorem coeFn_lpComplexIm {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) : (lpComplexIm μ p f : X → ℝ) =ᵐ[μ] fun x ↦ (f x).im :=
  Complex.imCLM.coeFn_compLpL f

/-- Continuous $\mathbb{R}$-linear embedding $L^p(\mu, \mathbb{R}) \to L^p(\mu, \mathbb{C})$. -/
noncomputable def lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℂ p μ :=
  Complex.ofRealCLM.compLpL p μ

/-- Definitional unfolding of `lpRealToComplex`. -/
theorem lpRealToComplex_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lpRealToComplex μ p = Complex.ofRealCLM.compLpL p μ := by rfl

/-- Almost-everywhere evaluation of `lpRealToComplex`. -/
theorem coeFn_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    (lpRealToComplex μ p g : X → ℂ) =ᵐ[μ] fun x ↦ ((g x : ℝ) : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL g

/-- `lpComplexRe` is left inverse to `lpRealToComplex`. -/
@[simp, grind =] theorem lpComplexRe_lpRealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    lpComplexRe μ p (lpRealToComplex μ p g) = g := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_lpComplexRe μ p (lpRealToComplex μ p g),
    coeFn_lpRealToComplex μ p g] with x hx1 hx2
  rw [hx1, hx2, Complex.ofReal_re]

/-- `lpComplexIm` vanishes on `lpRealToComplex`. -/
@[simp, grind =] theorem lpComplexIm_lpRealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    lpComplexIm μ p (lpRealToComplex μ p g) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_lpComplexIm μ p (lpRealToComplex μ p g), coeFn_lpRealToComplex μ p g,
    Lp.coeFn_zero ℝ p μ] with x hx1 hx2 hx0
  rw [hx1, hx2, Complex.ofReal_im, hx0, Pi.zero_apply]

/-- `lpComplexRe` vanishes on $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem lpComplexRe_I_smul_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    lpComplexRe μ p (Complex.I • lpRealToComplex μ p g) = 0 := by
  rw [Lp.ext_iff]
  let w := lpRealToComplex μ p g
  filter_upwards [coeFn_lpComplexRe μ p (Complex.I • w), Lp.coeFn_smul Complex.I w,
    coeFn_lpRealToComplex μ p g, Lp.coeFn_zero ℝ p μ] with x h1 h2 h3 h0
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, show (w : X → ℂ) x = _ from h3, h0, Pi.zero_apply]
  simp

/-- `lpComplexIm` recovers $g$ from $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem lpComplexIm_I_smul_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) :
    lpComplexIm μ p (Complex.I • lpRealToComplex μ p g) = g := by
  rw [Lp.ext_iff]
  let w := lpRealToComplex μ p g
  filter_upwards [coeFn_lpComplexIm μ p (Complex.I • w), Lp.coeFn_smul Complex.I w,
    coeFn_lpRealToComplex μ p g] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, show (w : X → ℂ) x = _ from h3]; simp

/-- `lpRealToComplex` is injective. -/
theorem lpRealToComplex_injective {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (lpRealToComplex μ p) :=
  fun _ _ h ↦ by simpa using congrArg (lpComplexRe μ p) h

/-- Decomposition $f = \iota(\mathrm{Re}\,f) + \mathrm{i}\iota(\mathrm{Im}\,f)$ in
$L^p(\mu, \mathbb{C})$. -/
theorem lpRealToComplex_re_add_I_smul_im {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    lpRealToComplex μ p (lpComplexRe μ p f) +
      Complex.I • lpRealToComplex μ p (lpComplexIm μ p f) = f := by
  rw [Lp.ext_iff]
  let u := lpRealToComplex μ p (lpComplexRe μ p f)
  let v := lpRealToComplex μ p (lpComplexIm μ p f)
  filter_upwards [Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v,
    coeFn_lpRealToComplex μ p (lpComplexRe μ p f), coeFn_lpComplexRe μ p f,
    coeFn_lpRealToComplex μ p (lpComplexIm μ p f), coeFn_lpComplexIm μ p f]
    with x hadd hsmul hre1 hre2 him1 him2
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    show (u : X → ℂ) x = _ from hre1, show (v : X → ℂ) x = _ from him1,
    hre2, him2, mul_comm Complex.I, Complex.re_add_im]

/-- Norm bound $\|\mathrm{Re}\,f\|_{L^p} \le \|f\|_{L^p}$. -/
theorem norm_lpComplexRe_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) : ‖lpComplexRe μ p f‖ ≤ ‖f‖ := by
  have h1 : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  calc ‖lpComplexRe μ p f‖ ≤ ‖Complex.reCLM‖ * ‖f‖ := Complex.reCLM.norm_compLp_le f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Norm bound $\|\mathrm{Im}\,f\|_{L^p} \le \|f\|_{L^p}$. -/
theorem norm_lpComplexIm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) : ‖lpComplexIm μ p f‖ ≤ ‖f‖ := by
  have h1 : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z
  calc ‖lpComplexIm μ p f‖ ≤ ‖Complex.imCLM‖ * ‖f‖ := Complex.imCLM.norm_compLp_le f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Norm isometry $\|\iota(g)\|_{L^p(\mu, \mathbb{C})} = \|g\|_{L^p(\mu, \mathbb{R})}$. -/
@[simp] theorem norm_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) : ‖lpRealToComplex μ p g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
    calc ‖lpRealToComplex μ p g‖ ≤ ‖Complex.ofRealCLM‖ * ‖g‖ :=
          Complex.ofRealCLM.norm_compLp_le g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  · calc ‖g‖ = ‖lpComplexRe μ p (lpRealToComplex μ p g)‖ := by rw [lpComplexRe_lpRealToComplex]
      _ ≤ ‖lpRealToComplex μ p g‖ := norm_lpComplexRe_le μ p _

/-- Predicate asserting that $f \in L^p(\mu, \mathbb{C})$ is almost everywhere real-valued. -/
def IsLpComplexReal {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : Prop := ∀ᵐ x ∂μ, (f x).im = 0

/-- Definitional equivalence for `IsLpComplexReal`. -/
@[simp, grind =] theorem isLpComplexReal_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (f : Lp ℂ p μ) : IsLpComplexReal f ↔ ∀ᵐ x ∂μ, (f x).im = 0 := by rfl

/-- Real-valued functions embedded via `lpRealToComplex` satisfy `IsLpComplexReal`. -/
theorem isLpComplexReal_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℝ p μ) : IsLpComplexReal (lpRealToComplex μ p g) := by
  filter_upwards [coeFn_lpRealToComplex μ p g] with x hx
  rw [hx, Complex.ofReal_im]

/-- Every element satisfying `IsLpComplexReal` equals `lpRealToComplex μ p (lpComplexRe μ p f)`. -/
theorem eq_lpRealToComplex_re_of_isLpComplexReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : Lp ℂ p μ} (hf : IsLpComplexReal f) :
    f = lpRealToComplex μ p (lpComplexRe μ p f) := by
  have him : lpComplexIm μ p f = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_lpComplexIm μ p f, hf, Lp.coeFn_zero ℝ p μ] with x h1 h2 h0
    rw [h1, h2, h0, Pi.zero_apply]
  calc f = lpRealToComplex μ p (lpComplexRe μ p f) +
          Complex.I • lpRealToComplex μ p (lpComplexIm μ p f) :=
        (lpRealToComplex_re_add_I_smul_im μ p f).symm
    _ = lpRealToComplex μ p (lpComplexRe μ p f) := by simp [him]

/-- Canonical $\mathbb{C}$-linear complexification of an $\mathbb{R}$-linear bounded operator on
$L^p(\mu, \mathbb{R})$ to $L^p(\mu, \mathbb{C})$. -/
noncomputable def complexifyLpCLM {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (R : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        lpRealToComplex μ p (R (lpComplexRe μ p f)) +
          Complex.I • lpRealToComplex μ p (R (lpComplexIm μ p f))
      map_add' := fun f g ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        have hre : lpComplexRe μ p (c • f) = c.re • lpComplexRe μ p f -
            c.im • lpComplexIm μ p f := by
          rw [Lp.ext_iff]
          filter_upwards [coeFn_lpComplexRe μ p (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_sub (c.re • lpComplexRe μ p f) (c.im • lpComplexIm μ p f),
            Lp.coeFn_smul c.re (lpComplexRe μ p f), Lp.coeFn_smul c.im (lpComplexIm μ p f),
            coeFn_lpComplexRe μ p f, coeFn_lpComplexIm μ p f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, h3, Pi.sub_apply,
            h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]
        have him : lpComplexIm μ p (c • f) = c.im • lpComplexRe μ p f +
            c.re • lpComplexIm μ p f := by
          rw [Lp.ext_iff]
          filter_upwards [coeFn_lpComplexIm μ p (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_add (c.im • lpComplexRe μ p f) (c.re • lpComplexIm μ p f),
            Lp.coeFn_smul c.im (lpComplexRe μ p f), Lp.coeFn_smul c.re (lpComplexIm μ p f),
            coeFn_lpComplexRe μ p f, coeFn_lpComplexIm μ p f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h3, Pi.add_apply,
            h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7, add_comm]
        let u := lpRealToComplex μ p (R (lpComplexRe μ p f))
        let v := lpRealToComplex μ p (R (lpComplexIm μ p f))
        have hr : ∀ (r : ℝ) (w : Lp ℂ p μ), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]; abel }
    (2 * ‖R‖)
    (fun f ↦ by
      have hu : ‖lpRealToComplex μ p (R (lpComplexRe μ p f))‖ ≤ ‖R‖ * ‖f‖ := by
        rw [norm_lpRealToComplex]
        exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_lpComplexRe_le μ p f)
          (norm_nonneg R))
      have hv : ‖Complex.I • lpRealToComplex μ p (R (lpComplexIm μ p f))‖ ≤ ‖R‖ * ‖f‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, norm_lpRealToComplex]
        exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_lpComplexIm_le μ p f)
          (norm_nonneg R))
      calc ‖lpRealToComplex μ p (R (lpComplexRe μ p f)) +
              Complex.I • lpRealToComplex μ p (R (lpComplexIm μ p f))‖
          ≤ ‖lpRealToComplex μ p (R (lpComplexRe μ p f))‖ +
              ‖Complex.I • lpRealToComplex μ p (R (lpComplexIm μ p f))‖ := norm_add_le _ _
        _ ≤ ‖R‖ * ‖f‖ + ‖R‖ * ‖f‖ := add_le_add hu hv
        _ = 2 * ‖R‖ * ‖f‖ := by ring)

/-- Pointwise evaluation formula for `complexifyLpCLM`. -/
@[simp, grind =] theorem complexifyLpCLM_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (f : Lp ℂ p μ) :
    complexifyLpCLM μ p R f =
      lpRealToComplex μ p (R (lpComplexRe μ p f)) +
        Complex.I • lpRealToComplex μ p (R (lpComplexIm μ p f)) := by rfl

/-- `complexifyLpCLM` intertwines `lpRealToComplex`. -/
theorem complexifyLpCLM_lpRealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (g : Lp ℝ p μ) :
    complexifyLpCLM μ p R (lpRealToComplex μ p g) = lpRealToComplex μ p (R g) := by
  simp [complexifyLpCLM_apply]

/-- `complexifyLpCLM` is injective. -/
theorem complexifyLpCLM_injective {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Function.Injective (complexifyLpCLM μ p) := by
  intro R₁ R₂ h
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have hg := congrArg (fun T ↦ lpComplexRe μ p (T (lpRealToComplex μ p g))) h
  simpa using hg

/-- `complexifyLpCLM` is continuous with respect to operator norms. -/
theorem continuous_complexifyLpCLM {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Continuous (complexifyLpCLM μ p) := by
  rw [Metric.continuous_iff]
  intro R ε hε
  refine ⟨ε / 3, by positivity, fun S hRS ↦ ?_⟩
  rw [dist_eq_norm] at hRS ⊢
  have hsub : complexifyLpCLM μ p S - complexifyLpCLM μ p R = complexifyLpCLM μ p (S - R) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp [complexifyLpCLM_apply, smul_sub]
    abel
  rw [hsub]
  have hnorm : ‖complexifyLpCLM μ p (S - R)‖ ≤ 2 * ‖S - R‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  linarith

/-- Real restriction $\mathrm{Re} \circ J \circ \iota$ on $L^p(\mu, \mathbb{R})$ of a
$\mathbb{C}$-linear operator $J : L^p(\mu, \mathbb{C}) \to L^p(\mu, \mathbb{C})$. -/
noncomputable def lpRealRestriction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (lpComplexRe μ p).comp ((J.restrictScalars ℝ).comp (lpRealToComplex μ p))

/-- Application formula for `lpRealRestriction`. -/
@[simp, grind =] theorem lpRealRestriction_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) (g : Lp ℝ p μ) :
    lpRealRestriction μ p J g = lpComplexRe μ p (J (lpRealToComplex μ p g)) := by rfl

/-- If $J : L^p(\mu, \mathbb{C}) \to L^p(\mu, \mathbb{C})$ maps real-valued functions to real-valued
functions, then $J$ equals the complexification of `lpRealRestriction μ p J`. -/
theorem eq_complexify_of_preserves_real_lp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Lp ℂ p μ →L[ℂ] Lp ℂ p μ)
    (hreal : ∀ g : Lp ℝ p μ, IsLpComplexReal (J (lpRealToComplex μ p g))) :
    J = complexifyLpCLM μ p (lpRealRestriction μ p J) := by
  ext f
  have hintertwine : ∀ g : Lp ℝ p μ,
      J (lpRealToComplex μ p g) = lpRealToComplex μ p (lpRealRestriction μ p J g) :=
    fun g ↦ eq_lpRealToComplex_re_of_isLpComplexReal μ p (hreal g)
  conv_lhs => rw [← lpRealToComplex_re_add_I_smul_im μ p f]
  rw [map_add, map_smul, hintertwine, hintertwine, complexifyLpCLM_apply]

/-- Composition compatibility for `lpRealRestriction` under real-preservation. -/
theorem lpRealRestriction_comp_of_preserves_real_lp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {J₁ J₂ : Lp ℂ p μ →L[ℂ] Lp ℂ p μ}
    (h₂ : ∀ g : Lp ℝ p μ, IsLpComplexReal (J₂ (lpRealToComplex μ p g))) :
    lpRealRestriction μ p (J₁.comp J₂) =
      (lpRealRestriction μ p J₁).comp (lpRealRestriction μ p J₂) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  simp only [lpRealRestriction_apply, ContinuousLinearMap.comp_apply]
  rw [eq_lpRealToComplex_re_of_isLpComplexReal μ p (h₂ g), lpComplexRe_lpRealToComplex]

/-- For $p = 1$ on $(a, T)$, `complexifyLpCLM` on `unitalRLOp1D` recovers `complexRLOp1D`. -/
theorem complexifyLpCLM_unitalRLOp1D {a T : ℝ} (haT : a < T) (α : ℝ) :
    complexifyLpCLM (volume.restrict (Ioo a T)) 1 (unitalRLOp1D a T haT α) =
      complexRLOp1D a T haT α := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [complexifyLpCLM_apply, complexRLOp1D_apply, lpRealToComplex_def, l1RealToComplex_def,
    lpComplexRe_def, l1ComplexRe_def, lpComplexIm_def, l1ComplexIm_def]

/-! ### 2. Complexification on $C(X, \mathbb{C})$ and `contToLpComplex` -/

/-- Continuous $\mathbb{R}$-linear real-part projection $C(X, \mathbb{C}) \to C(X, \mathbb{R})$. -/
noncomputable def contComplexRe (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, ℂ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
        simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f x)).trans (f.norm_coe_le_norm x))

/-- Pointwise evaluation of `contComplexRe`. -/
@[simp, grind =] theorem contComplexRe_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) (x : X) : contComplexRe X f x = (f x).re := by rfl

/-- Continuous $\mathbb{R}$-linear imaginary-part projection
$C(X, \mathbb{C}) \to C(X, \mathbb{R})$. -/
noncomputable def contComplexIm (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, ℂ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
        simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (f x)).trans (f.norm_coe_le_norm x))

/-- Pointwise evaluation of `contComplexIm`. -/
@[simp, grind =] theorem contComplexIm_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) (x : X) : contComplexIm X f x = (f x).im := by rfl

/-- Continuous $\mathbb{R}$-linear embedding $C(X, \mathbb{R}) \to C(X, \mathbb{C})$. -/
noncomputable def contRealToComplex (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, ℝ) →L[ℝ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun g ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ by
        simpa [Complex.norm_real] using g.norm_coe_le_norm x)

/-- Pointwise evaluation of `contRealToComplex`. -/
@[simp, grind =] theorem contRealToComplex_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (g : C(X, ℝ)) (x : X) : contRealToComplex X g x = (g x : ℂ) := by rfl

/-- `contComplexRe` is left inverse to `contRealToComplex`. -/
@[simp] theorem contComplexRe_contRealToComplex (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (g : C(X, ℝ)) : contComplexRe X (contRealToComplex X g) = g := by ext; simp

/-- `contComplexIm` vanishes on `contRealToComplex`. -/
@[simp] theorem contComplexIm_contRealToComplex (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (g : C(X, ℝ)) : contComplexIm X (contRealToComplex X g) = 0 := by ext; simp

/-- `contComplexRe` vanishes on $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem contComplexRe_I_smul_contRealToComplex (X : Type*) [TopologicalSpace X]
    [CompactSpace X] (g : C(X, ℝ)) :
    contComplexRe X (Complex.I • contRealToComplex X g) = 0 := by ext; simp

/-- `contComplexIm` recovers $g$ from $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem contComplexIm_I_smul_contRealToComplex (X : Type*) [TopologicalSpace X]
    [CompactSpace X] (g : C(X, ℝ)) :
    contComplexIm X (Complex.I • contRealToComplex X g) = g := by ext; simp

/-- `contRealToComplex` maps `1` to `1`. -/
@[simp] theorem contRealToComplex_one (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    contRealToComplex X 1 = 1 := by ext; simp

/-- Decomposition $f = \iota(\mathrm{Re}\,f) + \mathrm{i}\iota(\mathrm{Im}\,f)$ in
$C(X, \mathbb{C})$. -/
theorem contRealToComplex_re_add_I_smul_im (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) :
    contRealToComplex X (contComplexRe X f) +
      Complex.I • contRealToComplex X (contComplexIm X f) = f := by
  ext x; simp [mul_comm Complex.I, Complex.re_add_im]

/-- Predicate asserting that $f \in C(X, \mathbb{C})$ is pointwise real-valued. -/
def IsContComplexReal {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) : Prop :=
  ∀ x : X, (f x).im = 0

/-- Definitional equivalence for `IsContComplexReal`. -/
@[simp, grind =] theorem isContComplexReal_iff {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) :
    IsContComplexReal f ↔ ∀ x : X, (f x).im = 0 := by rfl

/-- Complexification of an $\mathbb{R}$-linear bounded operator on $C(X, \mathbb{R})$ to
$C(X, \mathbb{C})$. -/
noncomputable def complexifyContCLM (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (R : C(X, ℝ) →L[ℝ] C(X, ℝ)) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        contRealToComplex X (R (contComplexRe X f)) +
          Complex.I • contRealToComplex X (R (contComplexIm X f))
      map_add' := fun f g ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        have hre : contComplexRe X (c • f) = c.re • contComplexRe X f -
            c.im • contComplexIm X f := by ext x; simp [Complex.mul_re]
        have him : contComplexIm X (c • f) = c.im • contComplexRe X f +
            c.re • contComplexIm X f := by ext x; simp [Complex.mul_im, add_comm]
        let u := contRealToComplex X (R (contComplexRe X f))
        let v := contRealToComplex X (R (contComplexIm X f))
        have hr : ∀ (r : ℝ) (w : C(X, ℂ)), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]; abel }
    (2 * ‖R‖)
    (fun f ↦ by
      have hre : ‖contComplexRe X f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le (contComplexRe X f) (norm_nonneg f)).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f x)).trans (f.norm_coe_le_norm x)
      have him : ‖contComplexIm X f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le (contComplexIm X f) (norm_nonneg f)).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (f x)).trans (f.norm_coe_le_norm x)
      have h_iota : ∀ g : C(X, ℝ), ‖contRealToComplex X g‖ ≤ ‖g‖ := fun g ↦
        (ContinuousMap.norm_le (contRealToComplex X g) (norm_nonneg g)).mpr fun x ↦ by
          simpa [Complex.norm_real] using g.norm_coe_le_norm x
      have hu : ‖contRealToComplex X (R (contComplexRe X f))‖ ≤ ‖R‖ * ‖f‖ :=
        (h_iota _).trans ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hre (norm_nonneg R)))
      have hv : ‖Complex.I • contRealToComplex X (R (contComplexIm X f))‖ ≤ ‖R‖ * ‖f‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (h_iota _).trans
          ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left him (norm_nonneg R)))
      calc ‖contRealToComplex X (R (contComplexRe X f)) +
              Complex.I • contRealToComplex X (R (contComplexIm X f))‖
          ≤ ‖contRealToComplex X (R (contComplexRe X f))‖ +
              ‖Complex.I • contRealToComplex X (R (contComplexIm X f))‖ := norm_add_le _ _
        _ ≤ ‖R‖ * ‖f‖ + ‖R‖ * ‖f‖ := add_le_add hu hv
        _ = 2 * ‖R‖ * ‖f‖ := by ring)

/-- Application formula for `complexifyContCLM`. -/
@[simp, grind =] theorem complexifyContCLM_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (R : C(X, ℝ) →L[ℝ] C(X, ℝ)) (f : C(X, ℂ)) :
    complexifyContCLM X R f =
      contRealToComplex X (R (contComplexRe X f)) +
        Complex.I • contRealToComplex X (R (contComplexIm X f)) := by rfl

/-- `complexifyContCLM` is injective. -/
theorem complexifyContCLM_injective (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    Function.Injective (complexifyContCLM X) := by
  intro R₁ R₂ h
  ext g x
  have hg := congrArg (fun T ↦ contComplexRe X (T (contRealToComplex X g)) x) h
  simpa [complexifyContCLM_apply] using hg

/-- `complexifyContCLM` is continuous with respect to operator norms. -/
theorem continuous_complexifyContCLM (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    Continuous (complexifyContCLM X) := by
  rw [Metric.continuous_iff]
  intro R ε hε
  refine ⟨ε / 3, by positivity, fun S hRS ↦ ?_⟩
  rw [dist_eq_norm] at hRS ⊢
  have hsub : complexifyContCLM X S - complexifyContCLM X R = complexifyContCLM X (S - R) := by
    ext f x; simp [complexifyContCLM_apply, sub_eq_add_neg]; ring
  rw [hsub]
  have hnorm : ‖complexifyContCLM X (S - R)‖ ≤ 2 * ‖S - R‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  linarith

/-- Real restriction $\mathrm{Re} \circ J \circ \iota : C(X, \mathbb{R}) \to C(X, \mathbb{R})$ of a
$\mathbb{C}$-linear operator $J : C(X, \mathbb{C}) \to C(X, \mathbb{C})$. -/
noncomputable def contRealRestriction (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (J : C(X, ℂ) →L[ℂ] C(X, ℂ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  (contComplexRe X).comp ((J.restrictScalars ℝ).comp (contRealToComplex X))

/-- Application formula for `contRealRestriction`. -/
@[simp, grind =] theorem contRealRestriction_apply (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (J : C(X, ℂ) →L[ℂ] C(X, ℂ)) (g : C(X, ℝ)) :
    contRealRestriction X J g = contComplexRe X (J (contRealToComplex X g)) := by rfl

/-- Real-preserving $\mathbb{C}$-linear operators on $C(X, \mathbb{C})$ equal the
complexification of their real restrictions. -/
theorem eq_complexify_of_preserves_real_cont (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (J : C(X, ℂ) →L[ℂ] C(X, ℂ))
    (hreal : ∀ g : C(X, ℝ), IsContComplexReal (J (contRealToComplex X g))) :
    J = complexifyContCLM X (contRealRestriction X J) := by
  ext f
  have hintertwine : ∀ g : C(X, ℝ),
      J (contRealToComplex X g) = contRealToComplex X (contRealRestriction X J g) := by
    intro g; ext x; exact Complex.ext rfl (hreal g x)
  conv_lhs => rw [← contRealToComplex_re_add_I_smul_im X f]
  rw [map_add, map_smul, hintertwine, hintertwine, complexifyContCLM_apply]

/-- Composition compatibility for `contRealRestriction` under real-preservation. -/
theorem contRealRestriction_comp_of_preserves_real_cont (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {J₁ J₂ : C(X, ℂ) →L[ℂ] C(X, ℂ)}
    (h₂ : ∀ g : C(X, ℝ), IsContComplexReal (J₂ (contRealToComplex X g))) :
    contRealRestriction X (J₁.comp J₂) =
      (contRealRestriction X J₁).comp (contRealRestriction X J₂) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have hg : J₂ (contRealToComplex X g) = contRealToComplex X (contRealRestriction X J₂ g) := by
    ext y; exact Complex.ext rfl (h₂ g y)
  change contComplexRe X (J₁ (J₂ (contRealToComplex X g))) =
    contComplexRe X (J₁ (contRealToComplex X (contRealRestriction X J₂ g)))
  rw [hg]

/-- Canonical $\mathbb{C}$-linear embedding of $C([a, T], \mathbb{C})$ into
$L^p(\mathrm{openBox}\,a\,T, \mathbb{C})$. -/
noncomputable def contToLpComplex {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(closedBox a T, ℂ) →L[ℂ] Lp ℂ p (volume.restrict (openBox a T)) :=
  let μ := volume.restrict (openBox a T)
  LinearMap.mkContinuous
    { toFun := fun f ↦
        lpRealToComplex μ p (contToLp haT p (contComplexRe (closedBox a T) f)) +
          Complex.I • lpRealToComplex μ p (contToLp haT p (contComplexIm (closedBox a T) f))
      map_add' := fun f g ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        have hre : contComplexRe (closedBox a T) (c • f) =
            c.re • contComplexRe (closedBox a T) f - c.im • contComplexIm (closedBox a T) f := by
          ext x; simp [Complex.mul_re]
        have him : contComplexIm (closedBox a T) (c • f) =
            c.im • contComplexRe (closedBox a T) f + c.re • contComplexIm (closedBox a T) f := by
          ext x; simp [Complex.mul_im, add_comm]
        let u := lpRealToComplex μ p (contToLp haT p (contComplexRe (closedBox a T) f))
        let v := lpRealToComplex μ p (contToLp haT p (contComplexIm (closedBox a T) f))
        have hr : ∀ (r : ℝ) (w : Lp ℂ p μ), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]; abel }
    (2 * ‖contToLp haT p‖)
    (fun f ↦ by
      have hre : ‖contComplexRe (closedBox a T) f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le (contComplexRe (closedBox a T) f) (norm_nonneg f)).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f x)).trans (f.norm_coe_le_norm x)
      have him : ‖contComplexIm (closedBox a T) f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le (contComplexIm (closedBox a T) f) (norm_nonneg f)).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (f x)).trans (f.norm_coe_le_norm x)
      have hu : ‖lpRealToComplex μ p (contToLp haT p (contComplexRe (closedBox a T) f))‖ ≤
          ‖contToLp haT p‖ * ‖f‖ := by
        rw [norm_lpRealToComplex]
        exact ((contToLp haT p).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hre (norm_nonneg _))
      have hv : ‖Complex.I • lpRealToComplex μ p
            (contToLp haT p (contComplexIm (closedBox a T) f))‖ ≤
          ‖contToLp haT p‖ * ‖f‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, norm_lpRealToComplex]
        exact ((contToLp haT p).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left him (norm_nonneg _))
      calc ‖lpRealToComplex μ p (contToLp haT p (contComplexRe (closedBox a T) f)) +
              Complex.I • lpRealToComplex μ p (contToLp haT p (contComplexIm (closedBox a T) f))‖
          ≤ ‖lpRealToComplex μ p (contToLp haT p (contComplexRe (closedBox a T) f))‖ +
              ‖Complex.I • lpRealToComplex μ p
                (contToLp haT p (contComplexIm (closedBox a T) f))‖ :=
            norm_add_le _ _
        _ ≤ ‖contToLp haT p‖ * ‖f‖ + ‖contToLp haT p‖ * ‖f‖ := add_le_add hu hv
        _ = 2 * ‖contToLp haT p‖ * ‖f‖ := by ring)

/-- Evaluation formula for `contToLpComplex`. -/
@[simp, grind =] theorem contToLpComplex_apply {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(closedBox a T, ℂ)) :
    contToLpComplex haT p f =
      lpRealToComplex (volume.restrict (openBox a T)) p
          (contToLp haT p (contComplexRe (closedBox a T) f)) +
        Complex.I • lpRealToComplex (volume.restrict (openBox a T)) p
          (contToLp haT p (contComplexIm (closedBox a T) f)) := by rfl

/-- `contToLpComplex` intertwines `contRealToComplex` and `lpRealToComplex`. -/
theorem contToLpComplex_contRealToComplex {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(closedBox a T, ℝ)) :
    contToLpComplex haT p (contRealToComplex (closedBox a T) g) =
      lpRealToComplex (volume.restrict (openBox a T)) p (contToLp haT p g) := by
  simp [contToLpComplex_apply]

/-- `contToLpComplex` maps `1` to `lpRealToComplex _ p (contToLp haT p 1)`. -/
theorem contToLpComplex_one {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    contToLpComplex haT p 1 =
      lpRealToComplex (volume.restrict (openBox a T)) p (contToLp haT p 1) := by
  simpa using contToLpComplex_contRealToComplex haT p 1

end

end Papers.arxiv_2604_00714
