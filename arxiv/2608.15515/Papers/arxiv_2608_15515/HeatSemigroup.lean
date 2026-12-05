module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Hypercontractivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boolean Heat Semigroup, Biased Level-1 Inequality, and Time-Smoothed Band Profile

Foundational analytic and probabilistic infrastructure on the $n$-dimensional Boolean hypercube
$\{0, 1\}^n \cong \{-1, +1\}^n$ for weak-type convolution bounds:

1. **Hypercube convolution and weak-type functional**: bitwise XOR translation `xorCube`, uniform
   probability measure `cubeUniformMeasure`, biased product weights `biasedCoinWeight` and
   measures `biasedCoinMeasure`, convolution operator `convOp`, and weak-type $L^1$ functional
   `convWeakType`.
2. **Boolean heat semigroup and size-biased logarithmic band mass**: continuous-time Markov
   semigroup `heatFlow` ($P_t = T_{e^{-t}}$), generator derivative $-\mathcal{L} P_t f$,
   size-biased density measure `heatDensityMeasure`, and logarithmic band mass `logBandMass`.
3. **Bias parameters**: $\kappa_a = (1 + a)/(1 - a)$ (`kappa`), logarithmic mean ratio
   $\Lambda_a = \kappa_a \log \kappa_a / (\kappa_a - 1)$ (`lambdaConst`), and constant
   $K_a = \kappa_a^{3/2} \sqrt{\Lambda_a}$ (`constK`).
4. **Multilinear extension and biased level-1 inequality**: multilinear Walsh extension
   `multilinearExt`, coordinate partial derivatives `multilinearDeriv`, and the biased level-1
   Parseval inequality $\sum_i (1 - z_i^2) (\partial_i \varphi(z))^2 \le \varphi(z) - \varphi(z)^2
   \le 1 / 4$ on $[-1, 1]^n$.
5. **Time-smoothed anti-concentration profile**: hypercontractive integral bound
   $\int_0^\infty \mathfrak{A}_t((\ell, \ell + 1]) \, \mathrm{d}t \le 32 e / \ell$ for $\ell > 2$.

## Main declarations

- `Papers.arxiv_2608_15515.xorCube`, `Papers.arxiv_2608_15515.xorCubeEquivLeft`,
  `Papers.arxiv_2608_15515.cubeUniformMeasure`, `Papers.arxiv_2608_15515.biasedCoinWeight`,
  `Papers.arxiv_2608_15515.biasedCoinMeasure`, `Papers.arxiv_2608_15515.convOp`,
  `Papers.arxiv_2608_15515.convWeakType`, `Papers.arxiv_2608_15515.convWeakType_le_of_forall`.
- `Papers.arxiv_2608_15515.heatFlow`, `Papers.arxiv_2608_15515.hasDerivAt_heatFlow`,
  `Papers.arxiv_2608_15515.heatDensityMeasure`, `Papers.arxiv_2608_15515.logBandMass`,
  `Papers.arxiv_2608_15515.logBandMass_eq_heatDensityMeasure`,
  `Papers.arxiv_2608_15515.measurable_logBandMass`.
- `Papers.arxiv_2608_15515.kappa`, `Papers.arxiv_2608_15515.lambdaConst`,
  `Papers.arxiv_2608_15515.constK`.
- `Papers.arxiv_2608_15515.multilinearExt`, `Papers.arxiv_2608_15515.multilinearDeriv`,
  `Papers.arxiv_2608_15515.biased_level_one_ineq`,
  `Papers.arxiv_2608_15515.biased_level_one_ineq_le_quarter`.
- `Papers.arxiv_2608_15515.timeSmoothed_logBandMass_integral_le`.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 1, 2.1, 3, and 4.1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign

private lemma sum_boolCube_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, g x) =
      @Finset.sum (Fin n → Bool) ℝ _
        (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
  congr 1
  exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

private lemma cubeExpect_eq_sum_div {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect f = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin, sum_boolCube_eq]

/-! ### 1. Hypercube Convolution and Weak-Type Functional -/

section Convolution

/-- Coordinatewise exclusive-or translation on the $n$-dimensional Boolean hypercube
$\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def xorCube {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i ↦ xor (x i) (y i)

/-- Definitional unfolding of `xorCube`. -/
lemma xorCube_def {n : ℕ} (x y : Fin n → Bool) :
    xorCube x y = fun i ↦ xor (x i) (y i) := rfl

/-- Coordinatewise evaluation of `xorCube`. -/
@[simp, grind =]
lemma xorCube_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    xorCube x y i = xor (x i) (y i) := rfl

/-- Commutativity of `xorCube`. -/
lemma xorCube_comm {n : ℕ} (x y : Fin n → Bool) : xorCube x y = xorCube y x := by
  ext i; simp only [xorCube_apply]; cases x i <;> cases y i <;> rfl

/-- Associativity of `xorCube`. -/
lemma xorCube_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorCube (xorCube x y) z = xorCube x (xorCube y z) := by
  ext i; simp only [xorCube_apply]; cases x i <;> cases y i <;> cases z i <;> rfl

/-- Self-cancellation of `xorCube` to the all-`false` vector. -/
@[simp]
lemma xorCube_self {n : ℕ} (x : Fin n → Bool) : xorCube x x = fun _ ↦ false := by
  ext i; simp only [xorCube_apply]; cases x i <;> rfl

/-- Right identity of `xorCube` with the all-`false` vector. -/
@[simp]
lemma xorCube_false {n : ℕ} (x : Fin n → Bool) : xorCube x (fun _ ↦ false) = x := by
  ext i; simp only [xorCube_apply]; cases x i <;> rfl

/-- Left identity of `xorCube` with the all-`false` vector. -/
@[simp]
lemma false_xorCube {n : ℕ} (x : Fin n → Bool) : xorCube (fun _ ↦ false) x = x := by
  rw [xorCube_comm, xorCube_false]

/-- Left cancellation `xorCube x (xorCube x y) = y`. -/
@[simp]
lemma xorCube_cancel_left {n : ℕ} (x y : Fin n → Bool) : xorCube x (xorCube x y) = y := by
  rw [← xorCube_assoc, xorCube_self, false_xorCube]

/-- Right cancellation `xorCube (xorCube x y) y = x`. -/
@[simp]
lemma xorCube_cancel_right {n : ℕ} (x y : Fin n → Bool) : xorCube (xorCube x y) y = x := by
  rw [xorCube_assoc, xorCube_self, xorCube_false]

/-- Multiplicativity of the $\pm 1$ sign character `CommunicationComplexity.boolSign` under
`xorCube`. -/
lemma boolSign_xorCube {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    σ (xorCube x y i) = σ (x i) * σ (y i) := by
  cases hx : x i <;> cases hy : y i <;> simp [xorCube_apply, hx, hy]

/-- Left translation by `x` via `xorCube` as a self-inverse bijection on `Fin n → Bool`. -/
def xorCubeEquivLeft {n : ℕ} (x : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := xorCube x
  invFun := xorCube x
  left_inv := xorCube_cancel_left x
  right_inv := xorCube_cancel_left x

/-- Definitional unfolding of `xorCubeEquivLeft`. -/
lemma xorCubeEquivLeft_def {n : ℕ} (x : Fin n → Bool) :
    (xorCubeEquivLeft x : (Fin n → Bool) ≃ (Fin n → Bool)) =
      ⟨xorCube x, xorCube x, xorCube_cancel_left x, xorCube_cancel_left x⟩ := rfl

/-- Forward application of `xorCubeEquivLeft`. -/
@[simp, grind =]
lemma xorCubeEquivLeft_apply {n : ℕ} (x y : Fin n → Bool) :
    xorCubeEquivLeft x y = xorCube x y := rfl

/-- Inverse application of `xorCubeEquivLeft`. -/
@[simp, grind =]
lemma xorCubeEquivLeft_symm_apply {n : ℕ} (x y : Fin n → Bool) :
    (xorCubeEquivLeft x).symm y = xorCube x y := rfl

/-- Uniform probability measure $\lambda$ on `Fin n → Bool`, assigning mass $2^{-n}$ to each
point. -/
def cubeUniformMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.count

/-- Definitional unfolding of `cubeUniformMeasure`. -/
lemma cubeUniformMeasure_def (n : ℕ) :
    cubeUniformMeasure n = ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.count := rfl

/-- `cubeUniformMeasure n` is a probability measure on `Fin n → Bool`. -/
instance instIsProbabilityMeasureCubeUniform (n : ℕ) :
    IsProbabilityMeasure (cubeUniformMeasure n) where
  measure_univ := by
    rw [cubeUniformMeasure_def, smul_apply, smul_eq_mul, ← Finset.coe_univ,
      Measure.count_apply_finset]
    simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- Real measure of any subset $s \subseteq \mathrm{Fin}\,n \to \mathrm{Bool}$ under
`cubeUniformMeasure n` equals $|s| / 2^n$. -/
lemma cubeUniformMeasure_real_eq (n : ℕ) (s : Set (Fin n → Bool)) :
    (cubeUniformMeasure n).real s = (s.ncard : ℝ) / (2 : ℝ) ^ n := by
  have hs : s.Finite := Set.toFinite s
  have hcard : s.ncard = hs.toFinset.card := by
    simpa only [Set.Finite.coe_toFinset] using Set.ncard_coe_finset hs.toFinset
  rw [measureReal_def, cubeUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply_finite s hs, hcard, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, inv_pow, inv_mul_eq_div]

/-- Real measure of a singleton `{x}` under `cubeUniformMeasure n` equals $1 / 2^n$. -/
lemma cubeUniformMeasure_real_singleton (n : ℕ) (x : Fin n → Bool) :
    (cubeUniformMeasure n).real {x} = 1 / (2 : ℝ) ^ n := by
  rw [cubeUniformMeasure_real_eq, Set.ncard_singleton, Nat.cast_one]

/-- Real measure of a subset $s \subseteq \mathrm{Fin}\,n \to \mathrm{Bool}$ expressed via
`BooleanFunction.cubeExpect` of its indicator. -/
lemma cubeUniformMeasure_real_eq_cubeExpect (n : ℕ) (s : Set (Fin n → Bool))
    [DecidablePred (· ∈ s)] :
    (cubeUniformMeasure n).real s =
      BooleanFunction.cubeExpect (fun x ↦ if x ∈ s then (1 : ℝ) else 0) := by
  rw [cubeUniformMeasure_real_eq, cubeExpect_eq_sum_div]
  congr 1
  have hfin : s.Finite := Set.toFinite s
  have hcard : s.ncard = hfin.toFinset.card := by
    simpa only [Set.Finite.coe_toFinset] using Set.ncard_coe_finset hfin.toFinset
  rw [hcard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun x _ ↦ x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Set.Finite.mem_toFinset hfin).mp hx⟩)
    (fun _ _ _ _ h ↦ h)
    (fun x hx ↦ ⟨x, (Set.Finite.mem_toFinset hfin).mpr (Finset.mem_filter.mp hx).2, rfl⟩)

/-- Bochner integration against `cubeUniformMeasure n` coincides with
`BooleanFunction.cubeExpect`. -/
theorem integral_cubeUniformMeasure_eq_cubeExpect (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∫ x, f x ∂(cubeUniformMeasure n) = BooleanFunction.cubeExpect f := by
  rw [integral_fintype Integrable.of_finite, cubeExpect_eq_sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, cubeUniformMeasure_real_singleton, one_div_mul_eq_div]

/-- Product weight of the $a$-biased coin distribution on `Fin n → Bool`:
$w_a(y) = \prod_{i=1}^n \frac{1 + a\,\sigma(y_i)}{2}$. -/
def biasedCoinWeight (n : ℕ) (a : ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + a * σ (y i)) / 2

/-- Definitional unfolding of `biasedCoinWeight`. -/
lemma biasedCoinWeight_def (n : ℕ) (a : ℝ) (y : Fin n → Bool) :
    biasedCoinWeight n a y = ∏ i : Fin n, (1 + a * σ (y i)) / 2 := rfl

/-- Evaluation identity for `biasedCoinWeight`. -/
lemma biasedCoinWeight_apply (n : ℕ) (a : ℝ) (y : Fin n → Bool) :
    biasedCoinWeight n a y = ∏ i : Fin n, (1 + a * σ (y i)) / 2 := rfl

/-- Nonnegativity of `biasedCoinWeight` whenever $|a| \le 1$. -/
lemma biasedCoinWeight_nonneg {n : ℕ} {a : ℝ} (ha : |a| ≤ 1) (y : Fin n → Bool) :
    0 ≤ biasedCoinWeight n a y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rcases boolSign_eq_one_or_neg_one (y i) with hy | hy <;> rw [hy] <;> linarith

/-- Strict positivity of `biasedCoinWeight` whenever $|a| < 1$. -/
lemma biasedCoinWeight_pos {n : ℕ} {a : ℝ} (ha : |a| < 1) (y : Fin n → Bool) :
    0 < biasedCoinWeight n a y := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp ha
  refine Finset.prod_pos fun i _ ↦ ?_
  rcases boolSign_eq_one_or_neg_one (y i) with hy | hy <;> rw [hy] <;> linarith

/-- Relation between `biasedCoinWeight` under `xorCube` and `BooleanFunction.noiseKernel`:
$w_a(x \oplus y) = K_a(x, y)$. -/
lemma biasedCoinWeight_xorCube_eq_noiseKernel (n : ℕ) (a : ℝ) (x y : Fin n → Bool) :
    biasedCoinWeight n a (xorCube x y) = BooleanFunction.noiseKernel a x y := by
  rw [biasedCoinWeight_def, BooleanFunction.noiseKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [boolSign_xorCube]; ring

/-- Normalization of `biasedCoinWeight`:
$\sum_{y \in \{0, 1\}^n} w_a(y) = 1$ for all $a \in \mathbb{R}$. -/
@[simp]
lemma sum_biasedCoinWeight (n : ℕ) (a : ℝ) :
    (∑ y : Fin n → Bool, biasedCoinWeight n a y) = 1 := by
  have hkernel : ∀ y : Fin n → Bool,
      biasedCoinWeight n a y = BooleanFunction.noiseKernel a (fun _ ↦ false) y := fun y ↦ by
    simpa only [false_xorCube] using biasedCoinWeight_xorCube_eq_noiseKernel n a (fun _ ↦ false) y
  simp_rw [hkernel, sum_boolCube_eq]
  exact BooleanFunction.sum_noiseKernel_right a (fun _ ↦ false)

/-- The $a$-biased product measure $\mu_a = \bigl(\frac{1+a}{2}\delta_{\mathrm{false}} +
\frac{1-a}{2}\delta_{\mathrm{true}}\bigr)^{\otimes n}$ on `Fin n → Bool`. -/
def biasedCoinMeasure (n : ℕ) (a : ℝ) : Measure (Fin n → Bool) :=
  Measure.sum (fun y ↦ ENNReal.ofReal (biasedCoinWeight n a y) • Measure.dirac y)

/-- Definitional unfolding of `biasedCoinMeasure`. -/
lemma biasedCoinMeasure_def (n : ℕ) (a : ℝ) :
    biasedCoinMeasure n a =
      Measure.sum (fun y ↦ ENNReal.ofReal (biasedCoinWeight n a y) • Measure.dirac y) := rfl

/-- Real mass of a singleton `{y}` under `biasedCoinMeasure n a` for $|a| \le 1$. -/
lemma biasedCoinMeasure_real_singleton {n : ℕ} {a : ℝ} (ha : |a| ≤ 1) (y : Fin n → Bool) :
    (biasedCoinMeasure n a).real {y} = biasedCoinWeight n a y := by
  rw [measureReal_def, biasedCoinMeasure_def, Measure.sum_apply _ (measurableSet_singleton y)]
  have hterm : ∀ z : Fin n → Bool,
      (ENNReal.ofReal (biasedCoinWeight n a z) • Measure.dirac z) {y} =
        if z = y then ENNReal.ofReal (biasedCoinWeight n a y) else 0 := fun z ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' z (measurableSet_singleton y)]
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]
  simp_rw [hterm, tsum_ite_eq, ENNReal.toReal_ofReal (biasedCoinWeight_nonneg ha y)]

/-- `biasedCoinMeasure n a` is a probability measure whenever $|a| \le 1$. -/
lemma isProbabilityMeasure_biasedCoinMeasure {n : ℕ} {a : ℝ} (ha : |a| ≤ 1) :
    IsProbabilityMeasure (biasedCoinMeasure n a) where
  measure_univ := by
    rw [biasedCoinMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ biasedCoinWeight_nonneg ha y),
      sum_biasedCoinWeight, ENNReal.ofReal_one]

/-- Convolution operator $(T_\mu f)(x) = \sum_y \mu(\{y\})\,f(x \oplus y)$ on `Fin n → Bool`. -/
def convOp {n : ℕ} (μ : Measure (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, μ.real {y} * f (xorCube x y)

/-- Definitional unfolding of `convOp`. -/
lemma convOp_def {n : ℕ} (μ : Measure (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    convOp μ f x = ∑ y : Fin n → Bool, μ.real {y} * f (xorCube x y) := rfl

/-- Evaluation identity for `convOp`. -/
lemma convOp_apply {n : ℕ} (μ : Measure (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    convOp μ f x = ∑ y : Fin n → Bool, μ.real {y} * f (xorCube x y) := rfl

/-- Integral representation $(T_\mu f)(x) = \int f(x \oplus y) \, \mathrm{d}\mu(y)$ for any finite
measure $\mu$. -/
theorem convOp_eq_integral {n : ℕ} (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    convOp μ f x = ∫ y, f (xorCube x y) ∂μ := by
  rw [convOp_def, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Identification of biased-coin convolution with the Beckner–Ornstein–Uhlenbeck noise operator:
$T_{\mu_a} f = T_a f$ for $|a| \le 1$. -/
theorem convOp_biasedCoinMeasure_eq_noiseOp {n : ℕ} {a : ℝ} (ha : |a| ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    convOp (biasedCoinMeasure n a) f = BooleanFunction.noiseOp a f := by
  ext x
  rw [convOp_def, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq]
  simp_rw [biasedCoinMeasure_real_singleton ha]
  refine (xorCubeEquivLeft x).sum_comp _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [xorCubeEquivLeft_apply, xorCube_cancel_left, biasedCoinWeight_xorCube_eq_noiseKernel]

/-- Affine invariance of probability convolution under $(f + \varepsilon)/(1 + \varepsilon)$. -/
theorem convOp_affine_rescaled {n : ℕ} (μ : Measure (Fin n → Bool))
    (hμ : μ Set.univ = 1) {ε : ℝ} (hε : 0 < 1 + ε)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    convOp μ (fun y ↦ (f y + ε) / (1 + ε)) x = (convOp μ f x + ε) / (1 + ε) := by
  rw [eq_div_iff hε.ne', convOp_def, Finset.sum_mul]
  have hsum1 : (∑ y : Fin n → Bool, μ.real {y}) = 1 := by
    have hprob : IsProbabilityMeasure μ := ⟨hμ⟩
    have hint : ∫ _ : Fin n → Bool, (1 : ℝ) ∂μ = ∑ y : Fin n → Bool, μ.real {y} := by
      simpa only [smul_eq_mul, mul_one] using
        integral_fintype (μ := μ) (f := fun _ : Fin n → Bool ↦ (1 : ℝ)) Integrable.of_finite
    rw [← hint, integral_const, smul_eq_mul, mul_one, measureReal_def, hμ, ENNReal.toReal_one]
  calc ∑ y : Fin n → Bool, μ.real {y} * ((f (xorCube x y) + ε) / (1 + ε)) * (1 + ε)
      = ∑ y : Fin n → Bool, (μ.real {y} * f (xorCube x y) + ε * μ.real {y}) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_assoc, div_mul_cancel₀ _ hε.ne']; ring
    _ = convOp μ f x + ε * ∑ y : Fin n → Bool, μ.real {y} := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, convOp_def]
    _ = convOp μ f x + ε := by rw [hsum1, mul_one]

/-- Weak-type $L^1$ functional
$\psi_\mu(u) := \sup \{ u\,\lambda(\{T_\mu f \ge u\}) : f \ge 0,\ \|f\|_1 = 1 \}$. -/
def convWeakType {n : ℕ} (μ : Measure (Fin n → Bool)) (u : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : (Fin n → Bool) → ℝ,
    (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
      r = u * (cubeUniformMeasure n).real {x | u ≤ convOp μ f x} }

/-- Definitional unfolding of `convWeakType`. -/
lemma convWeakType_def {n : ℕ} (μ : Measure (Fin n → Bool)) (u : ℝ) :
    convWeakType μ u =
      sSup { r : ℝ | ∃ f : (Fin n → Bool) → ℝ,
        (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
          r = u * (cubeUniformMeasure n).real {x | u ≤ convOp μ f x} } := rfl

/-- Nonemptiness of the feasible set defining `convWeakType`, witnessed by $f \equiv 1$. -/
lemma convWeakType_set_nonempty {n : ℕ} (μ : Measure (Fin n → Bool)) (u : ℝ) :
    { r : ℝ | ∃ f : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
        r = u * (cubeUniformMeasure n).real {x | u ≤ convOp μ f x} }.Nonempty := by
  refine ⟨u * (cubeUniformMeasure n).real {x | u ≤ convOp μ (fun _ ↦ 1) x},
    fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, rfl⟩
  simp only [abs_one, BooleanFunction.cubeExpect_const]

/-- Nonnegativity of `convWeakType μ u` when $0 \le u$. -/
lemma convWeakType_nonneg {n : ℕ} (μ : Measure (Fin n → Bool)) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ convWeakType μ u := by
  rw [convWeakType_def]
  obtain ⟨_, f₀, hf₀_nn, hf₀_norm, rfl⟩ := convWeakType_set_nonempty μ u
  have hbdd : BddAbove { r : ℝ | ∃ f : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ f x) ∧ BooleanFunction.cubeExpect (fun x ↦ |f x|) = 1 ∧
        r = u * (cubeUniformMeasure n).real {x | u ≤ convOp μ f x} } :=
    ⟨u, by rintro r ⟨f, _, _, rfl⟩; exact mul_le_of_le_one_right hu measureReal_le_one⟩
  exact (mul_nonneg hu measureReal_nonneg).trans (le_csSup hbdd ⟨f₀, hf₀_nn, hf₀_norm, rfl⟩)

/-- Upper-bound introduction principle for `convWeakType`. -/
theorem convWeakType_le_of_forall {n : ℕ} (μ : Measure (Fin n → Bool)) (u B : ℝ)
    (hB : 0 ≤ B)
    (h : ∀ f : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ f x) → BooleanFunction.cubeExpect f = 1 →
      u * (cubeUniformMeasure n).real {x | u ≤ convOp μ f x} ≤ B) :
    convWeakType μ u ≤ B := by
  rw [convWeakType_def]
  refine Real.sSup_le ?_ hB
  rintro r ⟨f, hf_nn, hf_norm, rfl⟩
  have hf_abs : BooleanFunction.cubeExpect f = 1 := by
    simpa only [show (fun x ↦ |f x|) = f from funext fun x ↦ abs_of_nonneg (hf_nn x)] using hf_norm
  exact h f hf_nn hf_abs

end Convolution

/-! ### 2. Boolean Heat Semigroup and Size-Biased Logarithmic Band Mass -/

section HeatSemigroup

/-- Continuous-time Boolean heat semigroup $P_t f := T_{e^{-t}} f$. -/
def heatFlow {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  BooleanFunction.noiseOp (Real.exp (-t)) f

/-- Definitional unfolding of `heatFlow`. -/
lemma heatFlow_def {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) :
    heatFlow t f = BooleanFunction.noiseOp (Real.exp (-t)) f := rfl

/-- Pointwise evaluation identity for `heatFlow`. -/
lemma heatFlow_apply {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    heatFlow t f x = BooleanFunction.noiseOp (Real.exp (-t)) f x := rfl

/-- Identity property of `heatFlow` at $t = 0$: $P_0 f = f$. -/
@[simp]
lemma heatFlow_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) : heatFlow 0 f = f := by
  rw [heatFlow_def, neg_zero, Real.exp_zero, BooleanFunction.noiseOp_one]

/-- Semigroup composition property $P_{t + s} f = P_t(P_s f)$. -/
lemma heatFlow_add {n : ℕ} (t s : ℝ) (f : (Fin n → Bool) → ℝ) :
    heatFlow (t + s) f = heatFlow t (heatFlow s f) := by
  rw [heatFlow_def, heatFlow_def, heatFlow_def, BooleanFunction.noiseOp_exp_neg_add]

/-- Nonnegativity preservation along `heatFlow` for $t \ge 0$. -/
lemma heatFlow_nonneg {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x : Fin n → Bool) :
    0 ≤ heatFlow t f x := by
  have hρ : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos (-t))]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact BooleanFunction.noiseOp_nonneg hρ hf x

/-- Strict positivity preservation along `heatFlow` for $t \ge 0$ when $f > 0$ everywhere. -/
lemma heatFlow_pos {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 < f x) (ht : 0 ≤ t) (x : Fin n → Bool) :
    0 < heatFlow t f x := by
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq]
  have hρ : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos (-t))]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  refine Finset.sum_pos'
    (fun y _ ↦ mul_nonneg (BooleanFunction.noiseKernel_nonneg hρ x y) (hf y).le)
    ⟨x, Finset.mem_univ x, mul_pos ?_ (hf x)⟩
  rw [BooleanFunction.noiseKernel_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [mul_assoc, boolSign_mul_self, mul_one]
  linarith [Real.exp_pos (-t)]

/-- Strict positivity of `heatFlow t f` at strictly positive times $t > 0$ for any nonnegative
density $f$ with $\mathbb{E}[f] = 1$. -/
lemma heatFlow_pos_of_pos_time {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) (ht : 0 < t)
    (x : Fin n → Bool) :
    0 < heatFlow t f x := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin n → Bool, 0 < f y₀ := by
    by_contra! hall
    have hzero : f = fun _ ↦ 0 := funext fun y ↦ le_antisymm (hall y) (hf y)
    rw [hzero, BooleanFunction.cubeExpect_const] at hf1
    exact zero_ne_one hf1
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hρ : |Real.exp (-t)| ≤ 1 := abs_le.mpr ⟨by linarith, hexp_lt.le⟩
  refine Finset.sum_pos'
    (fun y _ ↦ mul_nonneg (BooleanFunction.noiseKernel_nonneg hρ x y) (hf y))
    ⟨y₀, Finset.mem_univ y₀, mul_pos ?_ hy₀⟩
  rw [BooleanFunction.noiseKernel_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  rcases boolSign_eq_one_or_neg_one (x i) with hx | hx <;>
    rcases boolSign_eq_one_or_neg_one (y₀ i) with hy | hy <;>
    rw [hx, hy] <;> linarith

/-- Conservation of uniform expectation under `heatFlow`: $\mathbb{E}[P_t f] = \mathbb{E}[f]$. -/
@[simp]
lemma cubeExpect_heatFlow {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect (heatFlow t f) = BooleanFunction.cubeExpect f := by
  rw [heatFlow_def, BooleanFunction.cubeExpect_noiseOp]

/-- Semigroup–convolution bridge at time $t_a = -\log a$: $P_{-\log a} f = T_{\mu_a} f$ for
$0 < a < 1$. -/
theorem heatFlow_neg_log_eq_convOp {n : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : (Fin n → Bool) → ℝ) :
    heatFlow (-Real.log a) f = convOp (biasedCoinMeasure n a) f := by
  rw [heatFlow_def, neg_neg, Real.exp_log ha0,
    convOp_biasedCoinMeasure_eq_noiseOp (abs_le.mpr ⟨by linarith, ha1.le⟩)]

/-- Heat equation on the Boolean hypercube:
$\frac{\mathrm{d}}{\mathrm{d}t} P_t f(x) = -\mathcal{L}(P_t f)(x)$. -/
theorem hasDerivAt_heatFlow {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    HasDerivAt (fun s ↦ heatFlow s f x) (-BooleanFunction.cubeLaplacian (heatFlow t f) x) t := by
  have h0 : HasDerivAt
      (fun h ↦ BooleanFunction.noiseOp (Real.exp (-h)) (heatFlow t f) x)
      (-BooleanFunction.cubeLaplacian (heatFlow t f) x) (t - t) := by
    simpa only [sub_self] using BooleanFunction.hasDerivAt_noiseOp_exp_neg_zero (heatFlow t f) x
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp t (h := fun s : ℝ ↦ s - t) h0 hshift
  have heq : ((fun h ↦ BooleanFunction.noiseOp (Real.exp (-h)) (heatFlow t f) x) ∘
      fun s ↦ s - t) = fun s ↦ heatFlow s f x := funext fun s ↦ by
    simp only [Function.comp_def]
    rw [← heatFlow_apply, ← heatFlow_add, sub_add_cancel]
  rwa [heq, mul_one] at hcomp

/-- Size-biased probability measure $\mathrm{d}\nu_t = f_t \, \mathrm{d}\lambda$ along the heat
flow $f_t = P_t f$. -/
def heatDensityMeasure {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) : Measure (Fin n → Bool) :=
  (cubeUniformMeasure n).withDensity (fun x ↦ ENNReal.ofReal (heatFlow t f x))

/-- Definitional unfolding of `heatDensityMeasure`. -/
lemma heatDensityMeasure_def {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) :
    heatDensityMeasure t f =
      (cubeUniformMeasure n).withDensity (fun x ↦ ENNReal.ofReal (heatFlow t f x)) := rfl

/-- Real mass of a subset $s \subseteq \mathrm{Fin}\,n \to \mathrm{Bool}$ under
`heatDensityMeasure t f`. -/
lemma heatDensityMeasure_real_eq {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (s : Set (Fin n → Bool)) [DecidablePred (· ∈ s)] :
    (heatDensityMeasure t f).real s =
      BooleanFunction.cubeExpect (fun x ↦ if x ∈ s then heatFlow t f x else 0) := by
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  rw [measureReal_def, heatDensityMeasure_def, withDensity_apply _ hs, cubeUniformMeasure_def,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hcount : ∫⁻ x in s, ENNReal.ofReal (heatFlow t f x) ∂Measure.count =
      ENNReal.ofReal (∑ x : Fin n → Bool, if x ∈ s then heatFlow t f x else 0) := by
    rw [← lintegral_indicator hs, lintegral_count, tsum_fintype]
    have hterm : ∀ x : Fin n → Bool,
        s.indicator (fun y ↦ ENNReal.ofReal (heatFlow t f y)) x =
          ENNReal.ofReal (if x ∈ s then heatFlow t f x else 0) := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [hterm]
    refine (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ?_).symm
    by_cases hx : x ∈ s <;> simp [hx, heatFlow_nonneg hf ht x]
  rw [hcount, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ by
      by_cases hx : x ∈ s <;> simp [hx, heatFlow_nonneg hf ht x]),
    inv_pow, inv_mul_eq_div, cubeExpect_eq_sum_div]

/-- Real mass of a singleton `{x}` under `heatDensityMeasure t f` for $f \ge 0$ and $t \ge 0$. -/
lemma heatDensityMeasure_real_singleton {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (x : Fin n → Bool) :
    (heatDensityMeasure t f).real {x} = heatFlow t f x / (2 : ℝ) ^ n := by
  classical
  rw [heatDensityMeasure_real_eq hf ht {x}, cubeExpect_eq_sum_div]
  simp

/-- `heatDensityMeasure t f` is a probability measure whenever $f \ge 0$, $\mathbb{E}[f] = 1$, and
$t \ge 0$. -/
lemma isProbabilityMeasure_heatDensityMeasure {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) (ht : 0 ≤ t) :
    IsProbabilityMeasure (heatDensityMeasure t f) where
  measure_univ := by
    have hreal : (heatDensityMeasure t f).real Set.univ = 1 := by
      classical
      rw [heatDensityMeasure_real_eq hf ht Set.univ]
      simpa only [Set.mem_univ, ↓reduceIte, cubeExpect_heatFlow] using hf1
    rw [measureReal_def] at hreal
    have hne : (heatDensityMeasure t f) Set.univ ≠ ⊤ := by
      rw [heatDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        cubeUniformMeasure_def, lintegral_smul_measure, smul_eq_mul, lintegral_fintype]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
        (ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
    exact (ENNReal.toReal_eq_one_iff _).mp hreal

/-- Size-biased logarithmic band mass $\mathfrak{A}_t(I) := \nu_t(\{\log f_t \in I\}) =
\mathbb{E}[f_t \mathbf{1}_{\{\log f_t \in I\}}]$. -/
def logBandMass {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) (I : Set ℝ) : ℝ := by
  classical
  exact BooleanFunction.cubeExpect
    (fun x ↦ if Real.log (heatFlow t f x) ∈ I then heatFlow t f x else 0)

/-- Definitional unfolding of `logBandMass`. -/
lemma logBandMass_def {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) (I : Set ℝ) :
    logBandMass t f I =
      @BooleanFunction.cubeExpect (Fin n) _
        (fun x ↦ @ite ℝ (Real.log (heatFlow t f x) ∈ I) (Classical.propDecidable _)
          (heatFlow t f x) 0) := rfl

/-- Evaluation identity for `logBandMass` with any decidable membership predicate on `I`. -/
lemma logBandMass_apply {n : ℕ} (t : ℝ) (f : (Fin n → Bool) → ℝ) (I : Set ℝ)
    [DecidablePred (· ∈ I)] :
    logBandMass t f I =
      BooleanFunction.cubeExpect
        (fun x ↦ if Real.log (heatFlow t f x) ∈ I then heatFlow t f x else 0) := by
  rw [logBandMass_def]; congr 1; ext x; split_ifs <;> rfl

/-- Nonnegativity of `logBandMass t f I` for $f \ge 0$ and $t \ge 0$. -/
lemma logBandMass_nonneg {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (I : Set ℝ) :
    0 ≤ logBandMass t f I := by
  classical
  rw [logBandMass_apply]
  refine BooleanFunction.cubeExpect_nonneg fun x ↦ ?_
  split_ifs
  · exact heatFlow_nonneg hf ht x
  · exact le_rfl

/-- Total mass bound $\mathfrak{A}_t(I) \le 1$ for $f \ge 0$, $\mathbb{E}[f] = 1$, and $t \ge 0$. -/
lemma logBandMass_le_one {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) (ht : 0 ≤ t) (I : Set ℝ) :
    logBandMass t f I ≤ 1 := by
  classical
  rw [logBandMass_apply]
  calc BooleanFunction.cubeExpect
        (fun x ↦ if Real.log (heatFlow t f x) ∈ I then heatFlow t f x else 0)
      ≤ BooleanFunction.cubeExpect (heatFlow t f) :=
          BooleanFunction.cubeExpect_mono fun x ↦ by
            split_ifs <;> [exact le_rfl; exact heatFlow_nonneg hf ht x]
    _ = 1 := by rw [cubeExpect_heatFlow, hf1]

/-- Identification of `logBandMass t f I` with the `heatDensityMeasure t f` probability of
$\{x \mid \log(P_t f(x)) \in I\}$. -/
theorem logBandMass_eq_heatDensityMeasure {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (I : Set ℝ) :
    logBandMass t f I = (heatDensityMeasure t f).real {x | Real.log (heatFlow t f x) ∈ I} := by
  classical
  rw [logBandMass_apply, heatDensityMeasure_real_eq hf ht]; rfl

/-- Measurability of $t \mapsto \mathfrak{A}_t(I)$ for any measurable set
$I \subseteq \mathbb{R}$. -/
lemma measurable_logBandMass {n : ℕ} (f : (Fin n → Bool) → ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    Measurable (fun t ↦ logBandMass t f I) := by
  classical
  have hfun : (fun t ↦ logBandMass t f I) =
      fun t ↦ (∑ x : Fin n → Bool,
        if Real.log (heatFlow t f x) ∈ I then heatFlow t f x else 0) / (2 : ℝ) ^ n := by
    ext t; rw [logBandMass_apply, cubeExpect_eq_sum_div]
  rw [hfun]
  refine Measurable.div_const (Finset.measurable_sum Finset.univ fun x _ ↦ ?_) _
  have hmeas : Measurable (fun t ↦ heatFlow t f x) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_heatFlow f x t).continuousAt).measurable
  exact Measurable.ite (hI.preimage (Real.measurable_log.comp hmeas)) hmeas measurable_const

end HeatSemigroup

/-! ### 3. Bias Parameters `kappa`, `lambdaConst`, and `constK` -/

section Constants

/-- Bias ratio $\kappa_a := (1 + a) / (1 - a)$ for $a \in (0, 1)$. -/
def kappa (a : ℝ) : ℝ := (1 + a) / (1 - a)

/-- Definitional unfolding of `kappa`. -/
lemma kappa_def (a : ℝ) : kappa a = (1 + a) / (1 - a) := rfl

/-- Logarithmic mean ratio $\Lambda_a := \kappa_a \log \kappa_a / (\kappa_a - 1)$. -/
def lambdaConst (a : ℝ) : ℝ := kappa a * Real.log (kappa a) / (kappa a - 1)

/-- Definitional unfolding of `lambdaConst`. -/
lemma lambdaConst_def (a : ℝ) :
    lambdaConst a = kappa a * Real.log (kappa a) / (kappa a - 1) := rfl

/-- Main bias constant $K_a := \kappa_a^{3/2} \sqrt{\Lambda_a}$. -/
def constK (a : ℝ) : ℝ := kappa a ^ (3 / 2 : ℝ) * Real.sqrt (lambdaConst a)

/-- Definitional unfolding of `constK`. -/
lemma constK_def (a : ℝ) :
    constK a = kappa a ^ (3 / 2 : ℝ) * Real.sqrt (lambdaConst a) := rfl

/-- Strict inequality $1 < \kappa_a$ for $a \in (0, 1)$. -/
lemma one_lt_kappa {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 1 < kappa a := by
  rw [kappa_def, one_lt_div (sub_pos.mpr ha1)]; linarith

/-- Lower bound $1 \le \Lambda_a$ for $a \in (0, 1)$. -/
lemma one_le_lambdaConst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 1 ≤ lambdaConst a := by
  have hκ1 : 1 < kappa a := one_lt_kappa ha0 ha1
  have hκ0 : 0 < kappa a := zero_lt_one.trans hκ1
  have hmul : kappa a - 1 ≤ kappa a * Real.log (kappa a) := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hκ0) hκ0.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hκ0.ne'] at h
  rw [lambdaConst_def]
  exact (one_le_div (sub_pos.mpr hκ1)).mpr hmul

/-- Upper bound $\Lambda_a \le \kappa_a$ for $a \in (0, 1)$. -/
lemma lambdaConst_le_kappa {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : lambdaConst a ≤ kappa a := by
  have hκ1 : 1 < kappa a := one_lt_kappa ha0 ha1
  have hκ0 : 0 < kappa a := zero_lt_one.trans hκ1
  rw [lambdaConst_def, div_le_iff₀ (sub_pos.mpr hκ1)]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hκ0) hκ0.le

/-- Strict lower bound $1 < K_a$ for $a \in (0, 1)$. -/
lemma one_lt_constK {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 1 < constK a := by
  have hκ1 : 1 < kappa a := one_lt_kappa ha0 ha1
  have hpow : 1 < kappa a ^ (3 / 2 : ℝ) := Real.one_lt_rpow hκ1 (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt (lambdaConst a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_lambdaConst ha0 ha1)
  rw [constK_def]; nlinarith

/-- Equivalent algebraic expression $K_a = \kappa_a^2 \sqrt{\log \kappa_a / (\kappa_a - 1)}$ for
$a \in (0, 1)$. -/
theorem constK_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    constK a = kappa a ^ 2 * Real.sqrt (Real.log (kappa a) / (kappa a - 1)) := by
  have hκ0 : 0 < kappa a := zero_lt_one.trans (one_lt_kappa ha0 ha1)
  rw [constK_def, lambdaConst_def, mul_div_assoc, Real.sqrt_mul hκ0.le, Real.sqrt_eq_rpow,
    ← mul_assoc, ← Real.rpow_add hκ0, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]

/-- Squared identity $K_a^2 = \kappa_a^3 \Lambda_a$ for $a \in (0, 1)$. -/
theorem constK_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    constK a ^ 2 = kappa a ^ 3 * lambdaConst a := by
  have hκ0 : 0 < kappa a := zero_lt_one.trans (one_lt_kappa ha0 ha1)
  have hΛ : 0 ≤ lambdaConst a := zero_le_one.trans (one_le_lambdaConst ha0 ha1)
  rw [constK_def, mul_pow, Real.sq_sqrt hΛ, ← Real.rpow_two, ← Real.rpow_mul hκ0.le,
    show (3 / 2 : ℝ) * 2 = 3 by norm_num, Real.rpow_ofNat]

end Constants

/-! ### 4. Multilinear Extension and Biased Level-1 Inequality -/

section MultilinearAndLevelOne

/-- Multilinear Walsh–Fourier extension of $\varphi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ to $\mathbb{R}^n$:
$\varphi(z) := \sum_{S \subseteq [n]} \widehat{\varphi}(S) \prod_{i \in S} z_i$. -/
def multilinearExt {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S * ∏ i ∈ S, z i

/-- Definitional unfolding of `multilinearExt`. -/
lemma multilinearExt_def {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) :
    multilinearExt φ z =
      ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S * ∏ i ∈ S, z i := rfl

/-- Coordinate partial derivative $\partial_i \varphi(z)$ of the multilinear extension:
$\partial_i \varphi(z) :=
\sum_{S \ni i} \widehat{\varphi}(S) \prod_{j \in S \setminus \{i\}} z_j$. -/
def multilinearDeriv {n : ℕ} (i : Fin n) (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
    BooleanFunction.fourierCoeff φ S * ∏ j ∈ S.erase i, z j

/-- Definitional unfolding of `multilinearDeriv`. -/
lemma multilinearDeriv_def {n : ℕ} (i : Fin n) (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) :
    multilinearDeriv i φ z =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
        BooleanFunction.fourierCoeff φ S * ∏ j ∈ S.erase i, z j := rfl

/-- `multilinearDeriv i φ z` is independent of the $i$-th coordinate of $z$. -/
@[simp]
lemma multilinearDeriv_update_self {n : ℕ} (i : Fin n) (φ : (Fin n → Bool) → ℝ)
    (z : Fin n → ℝ) (w : ℝ) :
    multilinearDeriv i φ (Function.update z i w) = multilinearDeriv i φ z := by
  rw [multilinearDeriv_def, multilinearDeriv_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) w z

/-- Agreement of the multilinear extension `multilinearExt` with $\varphi$ on the hypercube
vertices $z_i = \sigma(x_i) \in \{\pm 1\}$. -/
theorem multilinearExt_eq_walsh {n : ℕ} (φ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    multilinearExt φ (fun i ↦ σ (x i)) = φ x := by
  rw [multilinearExt_def, BooleanFunction.fourier_inversion φ x]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [BooleanFunction.walshChar_def]

/-- Linear dependence of `multilinearExt` on a single coordinate $z_i \mapsto w$. -/
lemma multilinearExt_update {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (w : ℝ) :
    multilinearExt φ (Function.update z i w) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S),
        BooleanFunction.fourierCoeff φ S * ∏ j ∈ S, z j) +
      w * multilinearDeriv i φ z := by
  rw [multilinearExt_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) ↦ i ∈ S),
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hj (Finset.mem_filter.mp hS).2) w z
  · rw [multilinearDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hprod : (∏ j ∈ S, Function.update z i w j) = w * ∏ j ∈ S.erase i, z j := by
      rw [← Finset.mul_prod_erase S _ (Finset.mem_filter.mp hS).2, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) w z
    rw [hprod]; ring

/-- Coordinate negation difference identity for `multilinearExt`:
$\varphi(\mathrm{update}\,z\,i\,(-z_i)) - \varphi(z) = -2 z_i\,\partial_i \varphi(z)$. -/
theorem multilinearExt_flip_coord {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) (i : Fin n) :
    multilinearExt φ (Function.update z i (-z i)) - multilinearExt φ z =
      -2 * z i * multilinearDeriv i φ z := by
  have h1 := multilinearExt_update φ z i (-z i)
  have h2 := multilinearExt_update φ z i (z i)
  rw [Function.update_eq_self] at h2
  linarith

/-- Symmetric coordinate increment identity for `multilinearExt`:
$\varphi(\mathrm{update}\,z\,i\,(a - b)) - \varphi(\mathrm{update}\,z\,i\,(a + b)) =
-2 b\,\partial_i \varphi(z)$. -/
theorem multilinearExt_neg_coord_diff {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) :
    multilinearExt φ (Function.update z i (a - b)) -
      multilinearExt φ (Function.update z i (a + b)) =
      -2 * b * multilinearDeriv i φ z := by
  have h1 := multilinearExt_update φ z i (a - b)
  have h2 := multilinearExt_update φ z i (a + b)
  linarith

/-- Derivative of `multilinearExt` along coordinate $i$:
$\frac{\mathrm{d}}{\mathrm{d}w} \varphi(\mathrm{update}\,z\,i\,w) = \partial_i \varphi(z)$. -/
theorem hasDerivAt_multilinearExt {n : ℕ} (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (w : ℝ) :
    HasDerivAt (fun t ↦ multilinearExt φ (Function.update z i t))
      (multilinearDeriv i φ z) w := by
  have hfun : (fun t ↦ multilinearExt φ (Function.update z i t)) =
      fun t ↦ (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∉ S),
        BooleanFunction.fourierCoeff φ S * ∏ j ∈ S, z j) + t * multilinearDeriv i φ z :=
    funext fun t ↦ multilinearExt_update φ z i t
  rw [hfun]
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id w).mul_const (multilinearDeriv i φ z)).const_add _

section BiasedOrthogonalAux

private def piSuccEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by rcases p with ⟨b, y⟩; ext <;> rfl

private lemma sum_boolCube_prod :
    ∀ (n : ℕ) (g : Fin n → Bool → ℝ),
      (∑ x : Fin n → Bool, ∏ i : Fin n, g i (x i)) =
        ∏ i : Fin n, (g i false + g i true)
  | 0, g => by rw [Fintype.sum_unique, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | n + 1, g => by
    rw [← (piSuccEquiv n).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (y : Fin n → Bool),
        (∏ i : Fin (n + 1), g i ((piSuccEquiv n).symm (b, y) i)) =
          g 0 b * ∏ i : Fin n, g i.succ (y i) := fun b y ↦ by rw [Fin.prod_univ_succ]; rfl
    simp_rw [hsplit, ← Finset.mul_sum, sum_boolCube_prod n (fun i ↦ g i.succ)]
    rw [← Finset.sum_mul, Fintype.sum_bool, add_comm (g 0 true),
      ← Fin.prod_univ_succ (fun i ↦ g i false + g i true)]

private def prodWeight {n : ℕ} (z : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + z i * σ (x i)) / 2

private lemma prodWeight_nonneg {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (x : Fin n → Bool) :
    0 ≤ prodWeight z x := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hz i
  rcases boolSign_eq_one_or_neg_one (x i) with hx | hx <;> rw [hx] <;> linarith

private lemma sum_prodWeight_mul_walshChar {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, prodWeight z x * BooleanFunction.walshChar S x) = ∏ i ∈ S, z i := by
  have hprod : ∀ x : Fin n → Bool,
      prodWeight z x * BooleanFunction.walshChar S x =
        ∏ i : Fin n, ((1 + z i * σ (x i)) / 2 * if i ∈ S then σ (x i) else 1) := fun x ↦ by
    rw [prodWeight, BooleanFunction.walshChar_def, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun x _ ↦ hprod x),
    sum_boolCube_prod n (fun i b ↦ (1 + z i * σ b) / 2 * if i ∈ S then σ b else 1)]
  have hfac : ∀ i : Fin n,
      ((1 + z i * σ false) / 2 * (if i ∈ S then σ false else 1) +
        (1 + z i * σ true) / 2 * (if i ∈ S then σ true else 1)) =
        if i ∈ S then z i else 1 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]

private lemma multilinearExt_eq_sum_prodWeight {n : ℕ}
    (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) :
    (∑ x : Fin n → Bool, prodWeight z x * φ x) = multilinearExt φ z := by
  have hexp : ∀ x : Fin n → Bool,
      prodWeight z x * φ x =
        ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S *
          (prodWeight z x * BooleanFunction.walshChar S x) := fun x ↦ by
    rw [BooleanFunction.fourier_inversion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, multilinearExt_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, sum_prodWeight_mul_walshChar]

private def centeredChar {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, (σ (x i) - z i)

private lemma sum_prodWeight_mul_centeredChar {n : ℕ} (z : Fin n → ℝ)
    (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, prodWeight z x * centeredChar z S x * centeredChar z T x) =
      if S = T then ∏ i ∈ S, (1 - z i ^ 2) else 0 := by
  have hprod : ∀ x : Fin n → Bool,
      prodWeight z x * centeredChar z S x * centeredChar z T x =
        ∏ i : Fin n, ((1 + z i * σ (x i)) / 2 *
          (if i ∈ S then σ (x i) - z i else 1) *
          (if i ∈ T then σ (x i) - z i else 1)) := fun x ↦ by
    rw [prodWeight, centeredChar, centeredChar, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun x _ ↦ hprod x),
    sum_boolCube_prod n (fun i b ↦
      ((1 + z i * σ b) / 2 * (if i ∈ S then σ b - z i else 1) *
        (if i ∈ T then σ b - z i else 1)))]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hfac : ∀ i : Fin n,
        ((1 + z i * σ false) / 2 * (if i ∈ S then σ false - z i else 1) *
          (if i ∈ S then σ false - z i else 1) +
          (1 + z i * σ true) / 2 * (if i ∈ S then σ true - z i else 1) *
          (if i ∈ S then σ true - z i else 1)) =
          if i ∈ S then 1 - z i ^ 2 else 1 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi] <;> ring
    simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]
  · simp only [hST, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∉ S ∧ i₀ ∈ T) := by
      by_contra! hall
      exact hST (Finset.ext fun i ↦ ⟨(hall i).1, fun hi ↦ by_contra fun hni ↦ (hall i).2 hni hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> simp [hS, hT] <;> ring

private lemma walshChar_eq_sum_centeredChar {n : ℕ} (U : Finset (Fin n))
    (z : Fin n → ℝ) (x : Fin n → Bool) :
    BooleanFunction.walshChar U x =
      ∑ S ∈ U.powerset, centeredChar z S x * ∏ j ∈ U \ S, z j := by
  rw [BooleanFunction.walshChar_def,
    show (∏ i ∈ U, σ (x i)) = ∏ i ∈ U, ((σ (x i) - z i) + z i) from
      Finset.prod_congr rfl fun i _ ↦ by ring,
    Finset.prod_add]
  rfl

private lemma fun_eq_sum_centeredChar {n : ℕ}
    (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) (x : Fin n → Bool) :
    φ x = ∑ S : Finset (Fin n),
      (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ S ⊆ U),
        BooleanFunction.fourierCoeff φ U * ∏ j ∈ U \ S, z j) *
      centeredChar z S x := by
  rw [BooleanFunction.fourier_inversion φ x]
  simp_rw [walshChar_eq_sum_centeredChar _ z x, Finset.mul_sum]
  have hite : ∀ U : Finset (Fin n),
      (∑ S ∈ U.powerset,
        BooleanFunction.fourierCoeff φ U * (centeredChar z S x * ∏ j ∈ U \ S, z j)) =
      ∑ S : Finset (Fin n),
        if S ⊆ U then
          BooleanFunction.fourierCoeff φ U * (centeredChar z S x * ∏ j ∈ U \ S, z j)
        else 0 := fun U ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hite]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ ↦ by ring

end BiasedOrthogonalAux

/-- For any $\{0, 1\}$-valued function $\varphi : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ and any $z \in [-1, 1]^n$, the multilinear extension satisfies
$\varphi(z) \in [0, 1]$. -/
theorem multilinearExt_mem_Icc_of_zero_one {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, φ x = 0 ∨ φ x = 1) {z : Fin n → ℝ} (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) :
    multilinearExt φ z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← multilinearExt_eq_sum_prodWeight φ z]
  have hw1 : (∑ x : Fin n → Bool, prodWeight z x) = 1 := by
    simpa only [mul_one, multilinearExt_eq_walsh] using
      (multilinearExt_eq_sum_prodWeight (fun _ : Fin n → Bool ↦ (1 : ℝ)) z).trans
        (by rw [multilinearExt_def, Finset.sum_eq_single ∅]
            · simp
            · intro S _ hS
              simp [BooleanFunction.fourierCoeff_const, Finset.nonempty_iff_ne_empty.mpr hS]
            · intro h; exact absurd (Finset.mem_univ ∅) h)
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (prodWeight_nonneg hz x) ?_, ?_⟩
  · rcases hφ x with h0 | h1 <;> [simp [h0]; simp [h1]]
  · calc ∑ x : Fin n → Bool, prodWeight z x * φ x
        ≤ ∑ x : Fin n → Bool, prodWeight z x * 1 := by
          refine Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hz x)
          rcases hφ x with h0 | h1 <;> [simp [h0]; simp [h1]]
      _ = 1 := by simpa only [mul_one] using hw1

/-- **Biased level-1 inequality**: for any $\{0, 1\}$-valued function $\varphi$ on
$\mathrm{Fin}\,n \to \mathrm{Bool}$ and any $z \in [-1, 1]^n$,
$\sum_{i=1}^n (1 - z_i^2)\,(\partial_i \varphi(z))^2 \le \varphi(z) - \varphi(z)^2$. -/
theorem biased_level_one_ineq {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, φ x = 0 ∨ φ x = 1) {z : Fin n → ℝ} (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin n, (1 - z i ^ 2) * multilinearDeriv i φ z ^ 2 ≤
      multilinearExt φ z - multilinearExt φ z ^ 2 := by
  let c : Finset (Fin n) → ℝ := fun S ↦
    ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ S ⊆ U),
      BooleanFunction.fourierCoeff φ U * ∏ j ∈ U \ S, z j
  have hc_empty : c ∅ = multilinearExt φ z := by
    dsimp [c]; rw [multilinearExt_def]; simp
  have hc_singleton : ∀ i : Fin n, c {i} = multilinearDeriv i φ z := fun i ↦ by
    dsimp [c]; rw [multilinearDeriv_def]
    simp only [Finset.singleton_subset_iff, Finset.sdiff_singleton_eq_erase]
  have hsq_eq : (∑ x : Fin n → Bool, prodWeight z x * φ x ^ 2) = multilinearExt φ z := by
    rw [← multilinearExt_eq_sum_prodWeight φ z]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases hφ x with h0 | h1 <;> [simp [h0]; simp [h1]]
  have horth : (∑ x : Fin n → Bool, prodWeight z x * φ x ^ 2) =
      ∑ S : Finset (Fin n), c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2) := by
    have hexp : ∀ x : Fin n → Bool,
        prodWeight z x * φ x ^ 2 =
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            (c S * c T) * (prodWeight z x * centeredChar z S x * centeredChar z T x) := fun x ↦ by
      have hx := fun_eq_sum_centeredChar φ z x
      change φ x = ∑ S : Finset (Fin n), c S * centeredChar z S x at hx
      rw [hx, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    have hterm : ∀ T : Finset (Fin n),
        (∑ x : Fin n → Bool,
          (c S * c T) * (prodWeight z x * centeredChar z S x * centeredChar z T x)) =
          if S = T then c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2) else 0 := fun T ↦ by
      rw [← Finset.mul_sum, sum_prodWeight_mul_centeredChar]
      by_cases hST : S = T
      · subst hST; simp [sq]
      · simp [hST]
    simp [hterm]
  have hterm_nn : ∀ S : Finset (Fin n), 0 ≤ c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2) := fun S ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ by
      obtain ⟨hlo, hhi⟩ := hz i; nlinarith)
  let K : Finset (Finset (Fin n)) :=
    insert ∅ (Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))))
  have hsub : ∑ S ∈ K, c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2) ≤
      ∑ S : Finset (Fin n), c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun S _ _ ↦ hterm_nn S
  have hK_eval : (∑ S ∈ K, c S ^ 2 * ∏ i ∈ S, (1 - z i ^ 2)) =
      multilinearExt φ z ^ 2 + ∑ i : Fin n, (1 - z i ^ 2) * multilinearDeriv i φ z ^ 2 := by
    have hnot : (∅ : Finset (Fin n)) ∉
        Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; exact Finset.singleton_ne_empty i hi
    dsimp [K]
    rw [Finset.sum_insert hnot, Finset.sum_image (fun i _ j _ hij ↦
      Finset.singleton_injective hij), hc_empty, Finset.prod_empty, mul_one]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc_singleton, Finset.prod_singleton, mul_comm]
  linarith

/-- Uniform $1/4$ bound from the biased level-1 inequality:
$\sum_{i=1}^n (1 - z_i^2)\,(\partial_i \varphi(z))^2 \le \frac{1}{4}$ for $\{0, 1\}$-valued
$\varphi$ and $z \in [-1, 1]^n$. -/
theorem biased_level_one_ineq_le_quarter {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, φ x = 0 ∨ φ x = 1) {z : Fin n → ℝ} (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin n, (1 - z i ^ 2) * multilinearDeriv i φ z ^ 2 ≤ 1 / 4 := by
  have h := biased_level_one_ineq hφ hz
  have hquad : multilinearExt φ z - multilinearExt φ z ^ 2 ≤ 1 / 4 := by
    linarith [sq_nonneg (multilinearExt φ z - 1 / 2)]
  exact h.trans hquad

end MultilinearAndLevelOne

/-! ### 5. Time-Smoothed Anti-Concentration Profile -/

section TimeSmoothedProfile

private lemma sq_sub_le_sub_mul_sub {ψ : ℝ → ℝ}
    (hmono : Monotone ψ) (hlip : ∀ a b, a ≤ b → ψ b - ψ a ≤ b - a) (a b : ℝ) :
    (ψ a - ψ b) ^ 2 ≤ (ψ a - ψ b) * (a - b) := by
  rcases le_total a b with hab | hba
  · have h1 : 0 ≤ ψ b - ψ a := sub_nonneg.mpr (hmono hab)
    have h2 : ψ b - ψ a ≤ b - a := hlip a b hab
    nlinarith
  · have h1 : 0 ≤ ψ a - ψ b := sub_nonneg.mpr (hmono hba)
    have h2 : ψ a - ψ b ≤ a - b := hlip b a hba
    nlinarith

private lemma totalInf_comp_le_cubeInner_cubeLaplacian {n : ℕ} {ψ : ℝ → ℝ}
    (hmono : Monotone ψ) (hlip : ∀ a b, a ≤ b → ψ b - ψ a ≤ b - a)
    (u : (Fin n → Bool) → ℝ) :
    BooleanFunction.totalInf (fun x ↦ ψ (u x)) ≤
      BooleanFunction.cubeInner (fun x ↦ ψ (u x)) (BooleanFunction.cubeLaplacian u) := by
  rw [BooleanFunction.totalInf_def]
  have hinner : BooleanFunction.cubeInner (fun x ↦ ψ (u x)) (BooleanFunction.cubeLaplacian u) =
      ∑ i : Fin n, BooleanFunction.cubeExpect
        (fun x ↦ ψ (u x) * (u x - BooleanFunction.coordExpect i u x)) := by
    rw [BooleanFunction.cubeInner_def]
    simp_rw [BooleanFunction.cubeLaplacian_eq_sum_sub_coordExpect, Finset.mul_sum]
    exact BooleanFunction.cubeExpect_sum Finset.univ _
  rw [hinner]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [BooleanFunction.coordInf_def]
  have hflip := BooleanFunction.cubeExpect_flipCoord i
    (fun x ↦ ψ (u x) * (u x - BooleanFunction.coordExpect i u x))
  have hcoord : ∀ x : Fin n → Bool,
      ψ (u x) * (u x - BooleanFunction.coordExpect i u x) +
        ψ (u (BooleanFunction.flipCoord i x)) *
          (u (BooleanFunction.flipCoord i x) -
            BooleanFunction.coordExpect i u (BooleanFunction.flipCoord i x)) =
        (ψ (u x) - ψ (u (BooleanFunction.flipCoord i x))) *
          (u x - u (BooleanFunction.flipCoord i x)) / 2 := fun x ↦ by
    rw [BooleanFunction.coordExpect_eq_add_flipCoord,
      BooleanFunction.coordExpect_eq_add_flipCoord, BooleanFunction.flipCoord_flipCoord]
    ring
  have havg : BooleanFunction.cubeExpect
      (fun x ↦ ψ (u x) * (u x - BooleanFunction.coordExpect i u x)) =
      BooleanFunction.cubeExpect
        (fun x ↦ (ψ (u x) - ψ (u (BooleanFunction.flipCoord i x))) *
          (u x - u (BooleanFunction.flipCoord i x)) / 4) := by
    calc BooleanFunction.cubeExpect (fun x ↦ ψ (u x) * (u x - BooleanFunction.coordExpect i u x))
        = (BooleanFunction.cubeExpect
            (fun x ↦ ψ (u x) * (u x - BooleanFunction.coordExpect i u x)) +
            BooleanFunction.cubeExpect (fun x ↦ ψ (u (BooleanFunction.flipCoord i x)) *
              (u (BooleanFunction.flipCoord i x) -
                BooleanFunction.coordExpect i u (BooleanFunction.flipCoord i x)))) / 2 := by
          rw [hflip]; ring
      _ = BooleanFunction.cubeExpect (fun x ↦ (ψ (u x) - ψ (u (BooleanFunction.flipCoord i x))) *
            (u x - u (BooleanFunction.flipCoord i x)) / 2) / 2 := by
          rw [← BooleanFunction.cubeExpect_add]; simp_rw [hcoord]
      _ = BooleanFunction.cubeExpect (fun x ↦ (ψ (u x) - ψ (u (BooleanFunction.flipCoord i x))) *
            (u x - u (BooleanFunction.flipCoord i x)) / 4) := by
          rw [div_eq_mul_inv, mul_comm, ← BooleanFunction.cubeExpect_smul]
          congr 1; ext x; ring
  rw [havg]
  refine BooleanFunction.cubeExpect_mono fun x ↦ ?_
  rw [BooleanFunction.coordDiff_eq_boolSign_mul_sub_flipCoord, mul_div_assoc, mul_pow,
    boolSign_sq, one_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact div_le_div_of_nonneg_right
    (sq_sub_le_sub_mul_sub hmono hlip (u x) (u (BooleanFunction.flipCoord i x))) (by norm_num)

private lemma totalInf_hypercontractive_bound {n : ℕ} {ℓ : ℝ} (hℓ : 2 < ℓ)
    {u h : (Fin n → Bool) → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hu1 : BooleanFunction.cubeExpect u = 1)
    (hh_nn : ∀ x, 0 ≤ h x)
    (hsupp : ∀ x, h x ≠ 0 → (1 / 2 : ℝ) * Real.exp ℓ < u x) :
    BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) ≤
      (8 / ℓ) * BooleanFunction.totalInf h := by
  have hℓ0 : 0 < ℓ := by linarith
  let s : ℝ := 1 / ℓ
  have hs0 : 0 < s := one_div_pos.mpr hℓ0
  let p : ℝ := 1 + Real.exp (-2 * s)
  have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos (-2 * s)
  have hexp_le : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hspec : BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) -
      BooleanFunction.cubeLpNorm 2 (BooleanFunction.noiseOp (Real.exp (-s)) h) ^ 2 ≤
      2 * s * BooleanFunction.totalInf h := by
    rw [BooleanFunction.parseval, BooleanFunction.cubeLpNorm_two_noiseOp_sq,
      BooleanFunction.noiseStab_eq_sum_fourierCoeff_sq,
      BooleanFunction.totalInf_eq_sum_card_mul_fourierCoeff_sq,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    have hexp_eq : (Real.exp (-s) ^ 2) ^ S.card = Real.exp (-2 * s * (S.card : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1sub : 1 - Real.exp (-2 * s * (S.card : ℝ)) ≤ 2 * s * (S.card : ℝ) := by
      linarith [Real.add_one_le_exp (-2 * s * (S.card : ℝ))]
    rw [hexp_eq, show BooleanFunction.fourierCoeff h S ^ 2 -
        Real.exp (-2 * s * (S.card : ℝ)) * BooleanFunction.fourierCoeff h S ^ 2 =
        (1 - Real.exp (-2 * s * (S.card : ℝ))) * BooleanFunction.fourierCoeff h S ^ 2 by ring]
    calc (1 - Real.exp (-2 * s * (S.card : ℝ))) * BooleanFunction.fourierCoeff h S ^ 2
        ≤ (2 * s * (S.card : ℝ)) * BooleanFunction.fourierCoeff h S ^ 2 :=
          mul_le_mul_of_nonneg_right h1sub (sq_nonneg _)
      _ = 2 * s * ((S.card : ℝ) * BooleanFunction.fourierCoeff h S ^ 2) := by ring
  have hbb : BooleanFunction.cubeLpNorm 2 (BooleanFunction.noiseOp (Real.exp (-s)) h) ^ 2 ≤
      BooleanFunction.cubeLpNorm p h ^ 2 := by
    refine pow_le_pow_left₀ (BooleanFunction.cubeLpNorm_nonneg 2 _)
      (BooleanFunction.cubeLpNorm_noiseOp_bonami_beckner hp1 hp2 le_rfl ?_ h) 2
    rw [abs_of_pos (Real.exp_pos (-s)), show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    dsimp [p]
    rw [add_sub_cancel_left, show (-2 : ℝ) * s = (-s) * 2 by ring, Real.exp_mul,
      Real.rpow_two, Real.sqrt_sq (Real.exp_pos (-s)).le]
  have hholder : BooleanFunction.cubeLpNorm p h ^ 2 ≤
      (3 / 4 : ℝ) * BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) := by
    by_cases hp_eq : p = 2
    · exfalso; dsimp [p] at hp_eq
      have : Real.exp (-2 * s) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at this; linarith
    have hp_lt2 : p < 2 := lt_of_le_of_ne hp2 hp_eq
    have h2p_pos : 0 < 2 - p := sub_pos.mpr hp_lt2
    let q₁ : ℝ := 2 / p
    let q₂ : ℝ := 2 / (2 - p)
    have hq₁ : 1 < q₁ := (one_lt_div hp0).mpr hp_lt2
    have hq₂ : 1 < q₂ := (one_lt_div h2p_pos).mpr (by linarith)
    have hconj : 1 / q₁ + 1 / q₂ = 1 := by
      dsimp [q₁, q₂]; field_simp [hp0.ne', h2p_pos.ne']; ring
    let F : (Fin n → Bool) → ℝ := fun x ↦ h x ^ p
    let G : (Fin n → Bool) → ℝ := fun x ↦ if h x = 0 then 0 else 1
    have hinner : BooleanFunction.cubeInner F G = BooleanFunction.cubeExpect (fun x ↦ h x ^ p) := by
      rw [BooleanFunction.cubeInner_def]
      refine congr_arg BooleanFunction.cubeExpect (funext fun x ↦ ?_)
      dsimp [F, G]; by_cases hx : h x = 0 <;> simp [hx, Real.zero_rpow hp0.ne']
    have hF_norm : BooleanFunction.cubeLpNorm q₁ F =
        BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) ^ (p / 2) := by
      rw [BooleanFunction.cubeLpNorm_def,
        show (fun x : Fin n → Bool ↦ |F x| ^ q₁) = fun x ↦ h x ^ 2 from funext fun x ↦ by
          dsimp [F, q₁]
          rw [abs_of_nonneg (Real.rpow_nonneg (hh_nn x) p), ← Real.rpow_mul (hh_nn x),
            mul_div_cancel₀ 2 hp0.ne', Real.rpow_two],
        show (1 : ℝ) / q₁ = p / 2 by dsimp [q₁]; field_simp [hp0.ne']]
    have hG_norm : BooleanFunction.cubeLpNorm q₂ G =
        BooleanFunction.cubeExpect G ^ ((2 - p) / 2) := by
      rw [BooleanFunction.cubeLpNorm_def,
        show (fun x : Fin n → Bool ↦ |G x| ^ q₂) = G from funext fun x ↦ by
          dsimp [G]
          by_cases hx : h x = 0
          · simp only [hx, ↓reduceIte, abs_zero]
            exact Real.zero_rpow (div_pos zero_lt_two h2p_pos).ne'
          · simp [hx],
        show (1 : ℝ) / q₂ = (2 - p) / 2 by dsimp [q₂]; field_simp [h2p_pos.ne']]
    have hhold_raw := BooleanFunction.abs_cubeInner_le_cubeLpNorm_mul hq₁ hq₂ hconj F G
    have hhp_nn : 0 ≤ BooleanFunction.cubeExpect (fun x ↦ h x ^ p) :=
      BooleanFunction.cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (hh_nn x) p
    rw [hinner, abs_of_nonneg hhp_nn, hF_norm, hG_norm] at hhold_raw
    have hp_norm_eq : BooleanFunction.cubeLpNorm p h ^ 2 =
        BooleanFunction.cubeExpect (fun x ↦ h x ^ p) ^ (2 / p) := by
      rw [BooleanFunction.cubeLpNorm_def,
        show (fun x : Fin n → Bool ↦ |h x| ^ p) = fun x ↦ h x ^ p from
          funext fun x ↦ by rw [abs_of_nonneg (hh_nn x)],
        ← Real.rpow_two, ← Real.rpow_mul hhp_nn, one_div_mul_eq_div]
    have hE2_nn : 0 ≤ BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) :=
      BooleanFunction.cubeExpect_nonneg fun x ↦ sq_nonneg (h x)
    have hEG_nn : 0 ≤ BooleanFunction.cubeExpect G :=
      BooleanFunction.cubeExpect_nonneg fun x ↦ by dsimp [G]; split_ifs <;> norm_num
    have hpow_le : BooleanFunction.cubeExpect (fun x ↦ h x ^ p) ^ (2 / p) ≤
        BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) *
          BooleanFunction.cubeExpect G ^ ((2 - p) / p) := by
      have h2p0 : 0 ≤ 2 / p := div_nonneg zero_le_two hp0.le
      refine (Real.rpow_le_rpow hhp_nn hhold_raw h2p0).trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hE2_nn _) (Real.rpow_nonneg hEG_nn _),
        ← Real.rpow_mul hE2_nn, ← Real.rpow_mul hEG_nn,
        show (p / 2) * (2 / p) = 1 by field_simp [hp0.ne'],
        show ((2 - p) / 2) * (2 / p) = (2 - p) / p by field_simp [hp0.ne'], Real.rpow_one]
    have hmarkov : BooleanFunction.cubeExpect G ≤ 2 * Real.exp (-ℓ) := by
      have hpt : ∀ x : Fin n → Bool, G x ≤ (2 * Real.exp (-ℓ)) * u x := fun x ↦ by
        dsimp [G]
        by_cases hx : h x = 0
        · simp only [hx, ↓reduceIte]; exact mul_nonneg (by positivity) (hu_nn x)
        · simp only [hx, ↓reduceIte]
          have hexp_eq : (2 * Real.exp (-ℓ)) * ((1 / 2 : ℝ) * Real.exp ℓ) = 1 := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos ℓ).ne']
          exact hexp_eq.symm.trans_le (mul_le_mul_of_nonneg_left (hsupp x hx).le (by positivity))
      exact (BooleanFunction.cubeExpect_mono hpt).trans_eq
        (by rw [BooleanFunction.cubeExpect_smul, hu1, mul_one])
    have hconst : BooleanFunction.cubeExpect G ^ ((2 - p) / p) ≤ 3 / 4 := by
      have hexp_base : 2 * Real.exp (-ℓ) ≤ Real.exp (-ℓ / 2) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        calc 2 * Real.exp (-ℓ)
            ≤ Real.exp 1 * Real.exp (-ℓ) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
          _ = Real.exp (1 - ℓ) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-ℓ / 2) := Real.exp_le_exp.mpr (by linarith)
      have hexp_pow : 1 / (ℓ + 1) ≤ (2 - p) / p := by
        have hadd : 1 + 2 * s ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
        have hinv : Real.exp (-2 * s) ≤ (1 + 2 * s)⁻¹ := by
          rw [show (-2 : ℝ) * s = -(2 * s) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) hadd
        have h12s : 0 < 1 + 2 * s := by positivity
        have hnum_eq : 1 - (1 + 2 * s)⁻¹ = (2 * s) / (1 + 2 * s) := by field_simp [h12s.ne']; ring
        have hden_eq : 1 + (1 + 2 * s)⁻¹ = (2 + 2 * s) / (1 + 2 * s) := by
          field_simp [h12s.ne']; ring
        have hdiv_ge := div_le_div₀ (by positivity)
          (show (2 * s) / (1 + 2 * s) ≤ 2 - p by dsimp [p]; linarith) hp0
          (show p ≤ (2 + 2 * s) / (1 + 2 * s) by dsimp [p]; linarith)
        have hsimp : ((2 * s) / (1 + 2 * s)) / ((2 + 2 * s) / (1 + 2 * s)) = 1 / (ℓ + 1) := by
          dsimp [s]; field_simp [hℓ0.ne']
        linarith
      calc BooleanFunction.cubeExpect G ^ ((2 - p) / p)
          ≤ (2 * Real.exp (-ℓ)) ^ ((2 - p) / p) :=
            Real.rpow_le_rpow hEG_nn hmarkov (div_nonneg h2p_pos.le hp0.le)
        _ ≤ Real.exp (-ℓ / 2) ^ ((2 - p) / p) :=
            Real.rpow_le_rpow (by positivity) hexp_base (div_nonneg h2p_pos.le hp0.le)
        _ ≤ Real.exp (-ℓ / 2) ^ (1 / (ℓ + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _)
              (Real.exp_le_one_iff.mpr (by linarith)) hexp_pow
        _ = Real.exp ((-ℓ / 2) * (1 / (ℓ + 1))) := by rw [← Real.exp_mul]
        _ ≤ Real.exp (-1 / 3) := by
            refine Real.exp_le_exp.mpr ?_
            rw [show (-ℓ / 2) * (1 / (ℓ + 1)) = (-ℓ) / (2 * (ℓ + 1)) by
                  field_simp [hℓ0.ne', (show ℓ + 1 ≠ 0 by linarith)],
              div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ ≤ 3 / 4 := by
            have hadd := Real.add_one_le_exp (1 / 3 : ℝ)
            rw [show (-1 : ℝ) / 3 = -(1 / 3) by ring, Real.exp_neg]
            calc (Real.exp (1 / 3))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
              _ = 3 / 4 := by norm_num
    rw [hp_norm_eq, mul_comm (3 / 4 : ℝ)]
    exact hpow_le.trans (mul_le_mul_of_nonneg_left hconst hE2_nn)
  have hcomb : (1 / 4 : ℝ) * BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) ≤
      (2 / ℓ) * BooleanFunction.totalInf h := by
    have h2s : 2 * s * BooleanFunction.totalInf h = (2 / ℓ) * BooleanFunction.totalInf h := by
      dsimp [s]; ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 4)
  calc BooleanFunction.cubeExpect (fun x ↦ h x ^ 2)
      = 4 * ((1 / 4 : ℝ) * BooleanFunction.cubeExpect (fun x ↦ h x ^ 2)) := by ring
    _ ≤ 4 * ((2 / ℓ) * BooleanFunction.totalInf h) := h4
    _ = (8 / ℓ) * BooleanFunction.totalInf h := by ring

end TimeSmoothedProfile

/-- **Time-smoothed anti-concentration profile** along the Boolean heat flow: for any
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ with $f \ge 0$ and $\mathbb{E}[f] = 1$,
and any $\ell > 2$,
$\int_0^\infty \mathfrak{A}_t((\ell, \ell + 1]) \, \mathrm{d}t \le \frac{32 e}{\ell}$. -/
theorem timeSmoothed_logBandMass_integral_le {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : BooleanFunction.cubeExpect f = 1) {ℓ : ℝ} (hℓ : 2 < ℓ) :
    ∫ t in Set.Ioi (0 : ℝ), logBandMass t f (Set.Ioc ℓ (ℓ + 1)) ≤ 32 * Real.exp 1 / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  let L : ℝ := (1 / 2 : ℝ) * Real.exp ℓ
  let U : ℝ := Real.exp (ℓ + 1)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hL_lt_exp : L < Real.exp ℓ := by dsimp [L]; linarith [Real.exp_pos ℓ]
  have hLU : L < U := hL_lt_exp.trans (Real.exp_lt_exp.mpr (by linarith))
  let ψ : ℝ → ℝ := fun v ↦ min (max (v - L) 0) (U - L)
  have hψ_cont : Continuous ψ :=
    ((continuous_id.sub continuous_const).max continuous_const).min continuous_const
  have hψ_nonneg : ∀ v, 0 ≤ ψ v := fun v ↦ le_min (le_max_right _ _) (sub_nonneg.mpr hLU.le)
  have hψ_mono : Monotone ψ :=
    fun a b hab ↦ min_le_min_right _ (max_le_max_right _ (sub_le_sub_right hab L))
  have hψ_lip : ∀ a b, a ≤ b → ψ b - ψ a ≤ b - a := fun a b hab ↦ by
    dsimp [ψ]
    have hmax : max (b - L) 0 ≤ max (a - L) 0 + (b - a) :=
      max_le (by linarith [le_max_left (a - L) 0]) (by linarith [le_max_right (a - L) 0])
    have hmin : min (max (b - L) 0) (U - L) ≤ min (max (a - L) 0) (U - L) + (b - a) := by
      rcases le_total (max (a - L) 0) (U - L) with ha | ha
      · rw [min_eq_left ha]; exact (min_le_left _ _).trans hmax
      · rw [min_eq_right ha]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right (sub_nonneg.mpr hab))
    linarith
  let Φ : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, ψ v
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (ψ u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 u)
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hψ_cont.continuousAt
  have hΦ_le : ∀ u, 0 ≤ u → Φ u ≤ (U - L) * u := fun u hu ↦ by
    dsimp [Φ]
    refine (intervalIntegral.integral_mono_on hu (hψ_cont.intervalIntegrable 0 u)
      intervalIntegrable_const fun v _ ↦ min_le_right _ _).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hΦ_eq_zero : ∀ u, 0 ≤ u → u ≤ L → Φ u = 0 := fun u hu huL ↦ by
    dsimp [Φ]; rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
    dsimp [ψ]
    rw [max_eq_right (sub_nonpos.mpr (hv.2.trans huL)), min_eq_left (sub_nonneg.mpr hLU.le)]
  let g : ℝ → ℝ := fun t ↦ BooleanFunction.cubeExpect (fun x ↦ Φ (heatFlow t f x))
  let g' : ℝ → ℝ := fun t ↦
    -BooleanFunction.cubeInner (fun x ↦ ψ (heatFlow t f x))
      (BooleanFunction.cubeLaplacian (heatFlow t f))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hsum_deriv : HasDerivAt
        (fun s ↦ (∑ x : Fin n → Bool, Φ (heatFlow s f x)) / (2 : ℝ) ^ n)
        ((∑ x : Fin n → Bool,
          ψ (heatFlow t f x) * (-BooleanFunction.cubeLaplacian (heatFlow t f) x)) /
          (2 : ℝ) ^ n) t :=
      (HasDerivAt.fun_sum fun x _ ↦
        (hΦ_deriv (heatFlow t f x)).comp t (hasDerivAt_heatFlow f x t)).div_const ((2 : ℝ) ^ n)
    have hg_eq : g = fun s ↦ (∑ x : Fin n → Bool, Φ (heatFlow s f x)) / (2 : ℝ) ^ n :=
      funext fun s ↦ cubeExpect_eq_sum_div _
    have hg'_eq : g' t = (∑ x : Fin n → Bool,
        ψ (heatFlow t f x) * (-BooleanFunction.cubeLaplacian (heatFlow t f) x)) /
        (2 : ℝ) ^ n := by
      dsimp [g']
      rw [BooleanFunction.cubeInner_def, cubeExpect_eq_sum_div, ← neg_div, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rwa [← hg_eq, ← hg'_eq] at hsum_deriv
  have hg'_nonpos : ∀ t : ℝ, g' t ≤ 0 := fun t ↦ by
    dsimp [g']
    linarith [totalInf_comp_le_cubeInner_cubeLaplacian hψ_mono hψ_lip (heatFlow t f),
      BooleanFunction.totalInf_nonneg (fun x ↦ ψ (heatFlow t f x))]
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h1_lt_L : 1 < L := by
      dsimp [L]
      have h3e : (3 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      linarith [Real.exp_lt_exp.mpr hℓ]
    have hx_tendsto : ∀ x : Fin n → Bool, Tendsto (fun t ↦ heatFlow t f x) atTop (𝓝 1) := by
      intro x
      have hcont_op : Continuous (fun ρ : ℝ ↦ BooleanFunction.noiseOp ρ f x) := by
        simp_rw [BooleanFunction.noiseOp_def]
        induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert S s hS ih =>
          simp_rw [Finset.sum_insert hS]
          exact (((continuous_pow S.card).mul continuous_const).mul continuous_const).add ih
      have hlim := (hcont_op.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      rw [BooleanFunction.noiseOp_zero_param, hf1] at hlim
      change Tendsto (fun t ↦ BooleanFunction.noiseOp (Real.exp (-t)) f x) atTop (𝓝 1)
      exact hlim
    have hev_all : ∀ᶠ t in atTop, ∀ x : Fin n → Bool, 0 ≤ heatFlow t f x ∧ heatFlow t f x ≤ L :=
      eventually_all.mpr fun x ↦ (hx_tendsto x).eventually (Icc_mem_nhds zero_lt_one h1_lt_L)
    have hev_zero : ∀ᶠ t in atTop, g t = 0 := by
      filter_upwards [hev_all] with t ht
      dsimp [g]
      rw [show (fun x : Fin n → Bool ↦ Φ (heatFlow t f x)) = fun _ ↦ 0 from
        funext fun x ↦ hΦ_eq_zero _ (ht x).1 (ht x).2, BooleanFunction.cubeExpect_const]
    exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
  have hg'_int : IntegrableOn g' (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun t _ ↦ hg_deriv t) (fun t _ ↦ hg'_nonpos t) hg_tendsto
  have hg'_eval : ∫ t in Set.Ioi (0 : ℝ), g' t = 0 - g 0 :=
    integral_Ioi_of_hasDerivAt_of_nonpos' (fun t _ ↦ hg_deriv t) (fun t _ ↦ hg'_nonpos t) hg_tendsto
  let C : ℝ := 32 / (ℓ * Real.exp ℓ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hpt_bound : ∀ t ∈ Set.Ioi (0 : ℝ),
      logBandMass t f (Set.Ioc ℓ (ℓ + 1)) ≤ C * (-g' t) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    let u : (Fin n → Bool) → ℝ := heatFlow t f
    let h : (Fin n → Bool) → ℝ := fun x ↦ ψ (u x)
    have hu_pos : ∀ x, 0 < u x := fun x ↦ heatFlow_pos_of_pos_time hf hf1 ht x
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ (hu_pos x).le
    have hu1 : BooleanFunction.cubeExpect u = 1 := by dsimp [u]; rw [cubeExpect_heatFlow, hf1]
    have hsupp : ∀ x, h x ≠ 0 → L < u x := by
      intro x hx; by_contra! hle; dsimp [h, ψ] at hx
      rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left (sub_nonneg.mpr hLU.le)] at hx
      exact hx rfl
    have hband_le_sq : logBandMass t f (Set.Ioc ℓ (ℓ + 1)) ≤
        (4 / Real.exp ℓ) * BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) := by
      rw [logBandMass_apply, ← BooleanFunction.cubeExpect_smul]
      refine BooleanFunction.cubeExpect_mono fun x ↦ ?_
      split_ifs with hx
      · rw [Set.mem_Ioc, Real.lt_log_iff_exp_lt (hu_pos x),
          Real.log_le_iff_le_exp (hu_pos x)] at hx
        have hx_eq : h x = u x - L := by
          dsimp [h, ψ]
          rw [max_eq_left (sub_nonneg.mpr (hL_lt_exp.le.trans hx.1.le)),
            min_eq_left (sub_le_sub_right hx.2 L)]
        have h1 : (1 / 2 : ℝ) * Real.exp ℓ ≤ h x := by dsimp [L] at hx_eq ⊢; linarith
        have h2 : (1 / 2 : ℝ) * u x ≤ h x := by dsimp [L] at hx_eq ⊢; linarith
        have hsq : ((1 / 2 : ℝ) * Real.exp ℓ) * ((1 / 2 : ℝ) * u x) ≤ h x ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (mul_nonneg (by norm_num) (hu_nn x)) (hψ_nonneg (u x))
        calc u x = (4 / Real.exp ℓ) * (((1 / 2 : ℝ) * Real.exp ℓ) * ((1 / 2 : ℝ) * u x)) := by
              field_simp [(Real.exp_pos ℓ).ne']; ring
          _ ≤ (4 / Real.exp ℓ) * h x ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) (Real.exp_pos ℓ).le)
      · exact mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos ℓ).le) (sq_nonneg (h x))
    have hhyper := totalInf_hypercontractive_bound hℓ hu_nn hu1
      (fun x ↦ hψ_nonneg (u x)) hsupp
    have hdir := totalInf_comp_le_cubeInner_cubeLaplacian hψ_mono hψ_lip u
    have hneg_g' : BooleanFunction.cubeInner h (BooleanFunction.cubeLaplacian u) = -g' t := by
      dsimp [g', h, u]; ring
    calc logBandMass t f (Set.Ioc ℓ (ℓ + 1))
        ≤ (4 / Real.exp ℓ) * BooleanFunction.cubeExpect (fun x ↦ h x ^ 2) := hband_le_sq
      _ ≤ (4 / Real.exp ℓ) * ((8 / ℓ) * BooleanFunction.totalInf h) :=
          mul_le_mul_of_nonneg_left hhyper (by positivity)
      _ ≤ (4 / Real.exp ℓ) * ((8 / ℓ) * (-g' t)) := by
          rw [← hneg_g']
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdir (by positivity)) (by positivity)
      _ = C * (-g' t) := by dsimp [C]; ring
  have hint_mono : ∫ t in Set.Ioi (0 : ℝ), logBandMass t f (Set.Ioc ℓ (ℓ + 1)) ≤
      ∫ t in Set.Ioi (0 : ℝ), C * (-g' t) := by
    refine integral_mono_of_nonneg ?_ (hg'_int.neg.const_mul C) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact logBandMass_nonneg hf (le_of_lt ht) (Set.Ioc ℓ (ℓ + 1))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt_bound t ht
  have hg0_le : g 0 ≤ U := by
    dsimp [g]
    calc BooleanFunction.cubeExpect (fun x ↦ Φ (heatFlow 0 f x))
        = BooleanFunction.cubeExpect (fun x ↦ Φ (f x)) := by simp only [heatFlow_zero]
      _ ≤ BooleanFunction.cubeExpect (fun x ↦ (U - L) * f x) :=
          BooleanFunction.cubeExpect_mono fun x ↦ hΦ_le (f x) (hf x)
      _ = U - L := by rw [BooleanFunction.cubeExpect_smul, hf1, mul_one]
      _ ≤ U := sub_le_self U hL_pos.le
  calc ∫ t in Set.Ioi (0 : ℝ), logBandMass t f (Set.Ioc ℓ (ℓ + 1))
      ≤ ∫ t in Set.Ioi (0 : ℝ), C * (-g' t) := hint_mono
    _ = C * g 0 := by rw [integral_const_mul, integral_neg, hg'_eval]; ring
    _ ≤ C * U := mul_le_mul_of_nonneg_left hg0_le hC_pos.le
    _ = 32 * Real.exp 1 / ℓ := by
        dsimp [C, U]; rw [Real.exp_add]; field_simp [hℓ0.ne', (Real.exp_pos ℓ).ne']

end Papers.arxiv_2608_15515
