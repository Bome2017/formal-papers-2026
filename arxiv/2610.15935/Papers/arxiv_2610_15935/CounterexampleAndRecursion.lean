module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Lodi, "A clarification of
   Fermi's formula for the maximum of partial sums", arXiv:2610.15935,
   https://arxiv.org/abs/2610.15935. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.15935/README.md.
-/

public import Papers.arxiv_2610_15935.Basic
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Smooth
import PaperLib.Probability.Density.Convolution
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Smooth-Density Jump-Plus-Noise Counterexample and Discrete Absorption Recursion

This file formalizes the smooth-density jump-plus-noise counterexample and the exact discrete
absorption recursion from Alessandro Lodi's note *A clarification of Fermi's formula for the
maximum of partial sums* (`arXiv:2610.15935`), proved under standard Lean axioms.

For each horizon $n \ge 1$, we construct the canonical probability space carrying independent
discrete jump variables $J_{n,k} \in \{-1, 0, 1\}$ with $P(J_{n,k} = \pm 1) = 1 / (2n)$ and
$P(J_{n,k} = 0) = 1 - 1 / n$, together with independent standard Gaussian variables $Z_{n,k}$, and
set $Y_{n,k} = J_{n,k} + Z_{n,k} / n$. Each increment has a $C^\infty$ Gaussian-mixture density,
mean zero, and variance $\sigma_{n,k}^2 = 1 / n + 1 / n^2$, so $V_n = 1 + 1 / n$,
$(\max_k \sigma_{n,k}^2) / V_n = 1 / n \to 0$, and $(1 / 4) / \max_k \sigma_{n,k} \to \infty$, while
the jump-free event of probability $(1 - 1 / n)^n \to e^{-1}$ and Kolmogorov's maximal inequality
yield $\liminf_{n \to \infty} P(M_n \le 1 / 4) \ge e^{-1} > 2\Phi(1 / 4) - 1$ and failure of the
Lindeberg condition. We then formalize the exact discrete recursion
$q_k(x) = \mathbf{1}_{\{x \le a\}} \int_{-\infty}^a q_{k-1}(y) f_k(x - y)\,dy$, prove
$P(M_n \le a) = \int_{-\infty}^a q_n(x)\,dx$, and show that for standard Gaussian increments at any
finite step $n \ge 1$ and $a \in \mathbb{R}$, $\lim_{x \uparrow a} q_n(x) = q_n(a) > 0$.

## Main declarations

* `Papers.«arxiv-2610.15935».jumpLaw`, `Papers.«arxiv-2610.15935».counterexampleMeasure`,
  `Papers.«arxiv-2610.15935».counterexampleIncrement`,
  `Papers.«arxiv-2610.15935».counterexampleDensity`: jump-plus-noise space, increments, $C^\infty$
  density, and variances (`variance_counterexampleIncrement`,
  `totalVariance_counterexampleIncrement`, `tendsto_quarter_div_max_stddev_counterexample`).
* `Papers.«arxiv-2610.15935».probReal_forall_jumpCoord_eq_zero`,
  `Papers.«arxiv-2610.15935».exp_neg_one_le_liminf_counterexample`,
  `Papers.«arxiv-2610.15935».not_tendsto_counterexample_brownian_limit`,
  `Papers.«arxiv-2610.15935».one_div_thirty_two_le_lindebergRatio_counterexample`,
  `Papers.«arxiv-2610.15935».not_tendsto_counterexample_lindeberg_half`,
  `Papers.«arxiv-2610.15935».not_forall_tendsto_lindebergRatio_counterexample`: failure of the
  Brownian survival limit and of the Lindeberg condition on `lindebergRatio`.
* `Papers.«arxiv-2610.15935».discreteAbsorbedDensity`,
  `Papers.«arxiv-2610.15935».map_restrict_maxPartialSum_le_eq_withDensity`,
  `Papers.«arxiv-2610.15935».discreteSurvivalProb_eq_integral_discreteAbsorbedDensity`,
  `Papers.«arxiv-2610.15935».discreteSurvivalProb_eq_integral_Iio_discreteAbsorbedDensity`,
  `Papers.«arxiv-2610.15935».exists_pos_tendsto_nhdsLT_discreteAbsorbedDensity_gaussian`: exact
  discrete absorption recursion, survival integrals, and positive finite-step boundary limit.

## Source correspondence

* Jump-plus-noise construction and `\label{eq:examplevar}`: `jumpLaw`, `counterexampleMeasure`,
  `counterexampleIncrement`, `counterexampleDensity`, `contDiff_counterexampleDensity`,
  `hasLaw_counterexampleIncrement`, `hasPDF_counterexampleIncrement`,
  `variance_counterexampleIncrement`, `totalVariance_counterexampleIncrement`,
  `max_variance_div_totalVariance_counterexample`, `tendsto_quarter_div_max_stddev_counterexample`.
* `\label{eq:counterexample}` and Lindeberg failure: `probReal_forall_jumpCoord_eq_zero`,
  `probReal_max_abs_scaled_noise_gt_le`, `exp_neg_one_le_liminf_counterexample`,
  `two_mul_cdf_quarter_sub_one_lt_exp_neg_one`, `not_tendsto_counterexample_brownian_limit`,
  `one_div_thirty_two_le_lindebergRatio_counterexample`,
  `not_tendsto_counterexample_lindeberg_half`,
  `not_forall_tendsto_lindebergRatio_counterexample`.
* `\label{eq:recursion}` and finite-step boundary limit: `discreteAbsorbedDensity`,
  `discreteAbsorbedDensity_one_eq_dirac_integral`, `map_restrict_maxPartialSum_le_eq_withDensity`,
  `discreteSurvivalProb_eq_integral_discreteAbsorbedDensity`,
  `discreteSurvivalProb_eq_integral_Iio_discreteAbsorbedDensity`,
  `continuousOn_discreteAbsorbedDensity_gaussian`,
  `discreteAbsorbedDensity_gaussian_at_threshold_pos`,
  `exists_pos_tendsto_nhdsLT_discreteAbsorbedDensity_gaussian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2610_15935

/-! ### Smooth-density jump-plus-noise counterexample -/

/-- Three-point distribution of $J_{n,k}$: $\delta_0$ at $n = 0$, and masses $1 / (2n)$, $1 / (2n)$,
$1 - 1 / n$ at $1$, $-1$, $0$ for $n \ge 1$. -/
noncomputable def jumpLaw (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0
  else
    ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac 1 +
      ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-1) +
      ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac 0

/-- Unfolding formula for `jumpLaw`. -/
theorem jumpLaw_def (n : ℕ) :
    jumpLaw n =
      if n = 0 then Measure.dirac 0
      else
        ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac 1 +
          ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-1) +
          ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac 0 := rfl

/-- At $n = 0$, `jumpLaw 0` is the Dirac point mass at $0$. -/
@[simp, grind =]
theorem jumpLaw_zero : jumpLaw 0 = Measure.dirac 0 := by simp [jumpLaw]

/-- For $n \ge 1$, `jumpLaw n` expands as the weighted sum of Dirac masses at $1$, $-1$, and $0$. -/
theorem jumpLaw_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    jumpLaw n =
      ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac 1 +
        ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-1) +
        ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac 0 := by
  rw [jumpLaw_def, ite_eq_right (by omega)]

/-- For every $n$, `jumpLaw n` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureJumpLaw (n : ℕ) : IsProbabilityMeasure (jumpLaw n) where
  measure_univ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [jumpLaw]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hw1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
      have hw0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity))
      rw [jumpLaw_of_one_le hn1]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hw1 hw1, ← ENNReal.ofReal_add (add_nonneg hw1 hw1) hw0]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hsum : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) + (1 - 1 / (n : ℝ)) = 1 := by
        field_simp [hn_ne]; ring
      rw [hsum, ENNReal.ofReal_one]

/-- Real integral of any function against `jumpLaw n` for $n \ge 1$. -/
theorem integral_jumpLaw {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ x, g x ∂jumpLaw n =
      (1 / (2 * (n : ℝ))) * g 1 + (1 / (2 * (n : ℝ))) * g (-1) + (1 - 1 / (n : ℝ)) * g 0 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hw1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hw0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity))
  have hd : ∀ a : ℝ, ∀ c : ℝ≥0∞, c ≠ ⊤ → Integrable g (c • Measure.dirac a) :=
    fun a c hc ↦ integrable_dirac (f := g) (a := a) (by simp) |>.smul_measure hc
  rw [jumpLaw_of_one_le hn, integral_add_measure
    ((hd 1 _ ENNReal.ofReal_ne_top).add_measure (hd (-1) _ ENNReal.ofReal_ne_top))
    (hd 0 _ ENNReal.ofReal_ne_top),
    integral_add_measure (hd 1 _ ENNReal.ofReal_ne_top) (hd (-1) _ ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw0]

/-- Sample space $(\mathbb{N} \to \mathbb{R}) \times (\mathbb{N} \to \mathbb{R})$ for jumps and
Gaussian noise. -/
abbrev CounterexampleSpace : Type := (ℕ → ℝ) × (ℕ → ℝ)

/-- Product probability measure on `CounterexampleSpace` making the jump coordinates i.i.d. with
law `jumpLaw n`, the Gaussian coordinates i.i.d. $\mathcal{N}(0, 1)$, and the two independent. -/
noncomputable def counterexampleMeasure (n : ℕ) : Measure CounterexampleSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ jumpLaw n).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)

/-- Unfolding formula for `counterexampleMeasure`. -/
theorem counterexampleMeasure_def (n : ℕ) :
    counterexampleMeasure n = (Measure.infinitePi fun _ : ℕ ↦ jumpLaw n).prod
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := rfl

/-- For every $n$, `counterexampleMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureCounterexampleMeasure (n : ℕ) :
    IsProbabilityMeasure (counterexampleMeasure n) := by
  rw [counterexampleMeasure_def]; infer_instance

/-- The $k$-th discrete jump coordinate $J_{n,k}(\omega) = \omega_1(k)$. -/
def jumpCoord (k : ℕ) (ω : CounterexampleSpace) : ℝ := ω.1 k

/-- Unfolding formula for `jumpCoord`. -/
@[simp, grind =]
theorem jumpCoord_apply (k : ℕ) (ω : CounterexampleSpace) : jumpCoord k ω = ω.1 k := rfl

/-- The $k$-th Gaussian noise coordinate $Z_{n,k}(\omega) = \omega_2(k)$. -/
def noiseCoord (k : ℕ) (ω : CounterexampleSpace) : ℝ := ω.2 k

/-- Unfolding formula for `noiseCoord`. -/
@[simp, grind =]
theorem noiseCoord_apply (k : ℕ) (ω : CounterexampleSpace) : noiseCoord k ω = ω.2 k := rfl

/-- Jump-plus-noise increment $Y_{n,k}(\omega) = J_{n,k}(\omega) + Z_{n,k}(\omega) / n$. -/
noncomputable def counterexampleIncrement (n k : ℕ) (ω : CounterexampleSpace) : ℝ :=
  jumpCoord k ω + noiseCoord k ω / (n : ℝ)

/-- Unfolding formula for `counterexampleIncrement`. -/
theorem counterexampleIncrement_def (n k : ℕ) (ω : CounterexampleSpace) :
    counterexampleIncrement n k ω = jumpCoord k ω + noiseCoord k ω / (n : ℝ) := rfl

/-- Simp evaluation formula for `counterexampleIncrement` at a sample point. -/
@[simp, grind =]
theorem counterexampleIncrement_apply (n k : ℕ) (ω : CounterexampleSpace) :
    counterexampleIncrement n k ω = ω.1 k + ω.2 k / (n : ℝ) := rfl

/-- Measurability of `jumpCoord k`. -/
@[fun_prop]
theorem measurable_jumpCoord (k : ℕ) : Measurable (jumpCoord k) :=
  (measurable_pi_apply k).comp measurable_fst

/-- Measurability of `noiseCoord k`. -/
@[fun_prop]
theorem measurable_noiseCoord (k : ℕ) : Measurable (noiseCoord k) :=
  (measurable_pi_apply k).comp measurable_snd

/-- Measurability of `counterexampleIncrement n k`. -/
@[fun_prop]
theorem measurable_counterexampleIncrement (n k : ℕ) : Measurable (counterexampleIncrement n k) :=
  (measurable_jumpCoord k).add ((measurable_noiseCoord k).div_const (n : ℝ))

/-! #### Marginal laws, independence, smooth mixture density, and mean zero -/

/-- The two factors of `CounterexampleSpace` are independent under `counterexampleMeasure n`. -/
theorem indepFun_fst_snd_counterexampleMeasure (n : ℕ) :
    IndepFun Prod.fst Prod.snd (counterexampleMeasure n) :=
  indepFun_prod measurable_id measurable_id

/-- Under `counterexampleMeasure n`, `jumpCoord k` has law `jumpLaw n`. -/
theorem hasLaw_jumpCoord (n k : ℕ) :
    HasLaw (jumpCoord k) (jumpLaw n) (counterexampleMeasure n) :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ jumpLaw n) k).comp measurePreserving_fst).hasLaw

/-- Under `counterexampleMeasure n`, `noiseCoord k` has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_noiseCoord (n k : ℕ) :
    HasLaw (noiseCoord k) (gaussianReal 0 1) (counterexampleMeasure n) :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).comp
    measurePreserving_snd).hasLaw

/-- The jump coordinates $(J_{n,k})_{k \in \mathbb{N}}$ are mutually independent. -/
theorem iIndepFun_jumpCoord (n : ℕ) : iIndepFun jumpCoord (counterexampleMeasure n) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_jumpCoord]
  simp_rw [fun k ↦ (hasLaw_jumpCoord n k).map_eq]
  rw [show (fun ω : CounterexampleSpace ↦ fun k ↦ jumpCoord k ω) = Prod.fst from rfl,
    counterexampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- The Gaussian noise coordinates $(Z_{n,k})_{k \in \mathbb{N}}$ are mutually independent. -/
theorem iIndepFun_noiseCoord (n : ℕ) : iIndepFun noiseCoord (counterexampleMeasure n) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_noiseCoord]
  simp_rw [fun k ↦ (hasLaw_noiseCoord n k).map_eq]
  rw [show (fun ω : CounterexampleSpace ↦ fun k ↦ noiseCoord k ω) = Prod.snd from rfl,
    counterexampleMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- For fixed $k$, `jumpCoord k` and `noiseCoord k` are independent. -/
theorem indepFun_jumpCoord_noiseCoord (n k : ℕ) :
    IndepFun (jumpCoord k) (noiseCoord k) (counterexampleMeasure n) :=
  (indepFun_fst_snd_counterexampleMeasure n).comp (measurable_pi_apply k) (measurable_pi_apply k)

/-- Mutual independence of the paired sequence $k \mapsto (J_{n,k}, Z_{n,k})$. -/
theorem iIndepFun_jumpCoord_prod_noiseCoord (n : ℕ) :
    iIndepFun (fun k ω ↦ (jumpCoord k ω, noiseCoord k ω)) (counterexampleMeasure n) := by
  let μ : Bool → ℕ → Measure ℝ := fun b _ ↦ if b then jumpLaw n else gaussianReal 0 1
  have hprob : ∀ b k, IsProbabilityMeasure (μ b k) := fun b _ ↦ by
    cases b <;> dsimp [μ] <;> infer_instance
  let P_pi : Measure (Bool → ℕ → ℝ) := Measure.infinitePi (fun b ↦ Measure.infinitePi (μ b))
  let φ : (Bool → ℕ → ℝ) → CounterexampleSpace := fun f ↦ (f true, f false)
  have hφ_meas : Measurable φ := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  have hmap_φ : P_pi.map φ = counterexampleMeasure n := by
    rw [show P_pi = Measure.pi (fun b ↦ Measure.infinitePi (μ b)) from
      Measure.infinitePi_eq_pi _, counterexampleMeasure_def]
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hφ_meas (hA.prod hB)]
    have hpre : φ ⁻¹' (A ×ˢ B) = Set.univ.pi (fun b : Bool ↦ if b then A else B) := by
      ext f
      simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
        Bool.forall_bool]
      exact and_comm
    rw [hpre, Measure.pi_pi, Fintype.prod_bool]; rfl
  let Z : Bool × ℕ → (Bool → ℕ → ℝ) → ℝ := fun p f ↦ f p.1 p.2
  have hZ_ind : iIndepFun Z P_pi := iIndepFun_uncurry_infinitePi' μ (fun _ _ ↦ measurable_id)
  have hZ_meas : ∀ p : Bool × ℕ, Measurable (Z p) :=
    fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  let B : ℕ → Set (Bool × ℕ) := fun k ↦ {p | p.2 = k}
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hpi hpj ↦ hij (hpi.symm.trans hpj)
  let g : ℕ → (Bool → ℕ → ℝ) → ℝ × ℝ := fun k f ↦ (f true k, f false k)
  have hg_block : ∀ k, Measurable[TauCeti.Probability.blockSigma Z (B k)] (g k) := fun k ↦ by
    have ht := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B k) (i := (true, k))
      rfl
    have hf := TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B k)
      (i := (false, k)) rfl
    exact ht.prodMk hf
  have hg_ind : iIndepFun g P_pi := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha]
      have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
        Set.disjoint_iUnion₂_right.2 fun i hi ↦ hB_disj (fun heq ↦ ha (heq ▸ hi))
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_ind hZ_meas hdisj
      have ha_meas := hg_block a (hs a (Finset.mem_insert_self a s))
      have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, B i)]
          (⋂ i ∈ s, g i ⁻¹' sets i) :=
        MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
            (hg_block i (hs i (Finset.mem_insert_of_mem hi)))
      rw [(Indep_iff _ _ _).1 hind _ _ ha_meas hs_meas,
        ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]
  rw [← hmap_φ, iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hs
  have hpre_i : ∀ i,
      φ ⁻¹' ((fun ω : CounterexampleSpace ↦ (jumpCoord i ω, noiseCoord i ω)) ⁻¹' sets i) =
        g i ⁻¹' sets i := fun _ ↦ rfl
  have hmeas_inter : MeasurableSet
      (⋂ i ∈ s, (fun ω : CounterexampleSpace ↦ (jumpCoord i ω, noiseCoord i ω)) ⁻¹' sets i) :=
    MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
      (hs i hi).preimage ((measurable_jumpCoord i).prodMk (measurable_noiseCoord i))
  rw [Measure.map_apply hφ_meas hmeas_inter, Set.preimage_iInter₂]
  simp_rw [hpre_i]
  rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg_ind) s hs]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply hφ_meas
    ((hs i hi).preimage ((measurable_jumpCoord i).prodMk (measurable_noiseCoord i))), hpre_i]

/-- Mutual independence of $(Y_{n,k})_{k \in \mathbb{N}}$ under `counterexampleMeasure n`. -/
theorem iIndepFun_counterexampleIncrement_nat (n : ℕ) :
    iIndepFun (counterexampleIncrement n) (counterexampleMeasure n) :=
  (iIndepFun_jumpCoord_prod_noiseCoord n).comp
    (g := fun _ (p : ℝ × ℝ) ↦ p.1 + p.2 / (n : ℝ)) (fun _ ↦ by fun_prop)

/-- Row-wise mutual independence of $Y_{n,1}, \dots, Y_{n,n}$ under `counterexampleMeasure n`. -/
theorem iIndepFun_counterexampleIncrement (n : ℕ) :
    iIndepFun (fun k : Finset.Icc 1 n ↦ counterexampleIncrement n k) (counterexampleMeasure n) :=
  (iIndepFun_counterexampleIncrement_nat n).precomp Subtype.val_injective

private lemma dirac_singleton_eq_zero_of_ne {a b : ℝ} (h : a ≠ b) :
    Measure.dirac a ({b} : Set ℝ) = 0 := by
  rw [Measure.dirac_apply' a (measurableSet_singleton b),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h)]

/-- Mass of $\{1\}$ under `jumpLaw n` for $n \ge 1$. -/
theorem jumpLaw_singleton_one {n : ℕ} (hn : 1 ≤ n) :
    jumpLaw n {1} = ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  rw [jumpLaw_of_one_le hn]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)),
    dirac_singleton_eq_zero_of_ne (by norm_num : (-1 : ℝ) ≠ 1),
    dirac_singleton_eq_zero_of_ne (by norm_num : (0 : ℝ) ≠ 1), smul_eq_mul, mul_one, mul_zero,
    add_zero]

/-- Mass of $\{-1\}$ under `jumpLaw n` for $n \ge 1$. -/
theorem jumpLaw_singleton_neg_one {n : ℕ} (hn : 1 ≤ n) :
    jumpLaw n {-1} = ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  rw [jumpLaw_of_one_le hn]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (-1 : ℝ)),
    dirac_singleton_eq_zero_of_ne (by norm_num : (1 : ℝ) ≠ -1),
    dirac_singleton_eq_zero_of_ne (by norm_num : (0 : ℝ) ≠ -1), smul_eq_mul, mul_one, mul_zero,
    zero_add, add_zero]

/-- Mass of $\{0\}$ under `jumpLaw n` for $n \ge 1$. -/
theorem jumpLaw_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    jumpLaw n {0} = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
  rw [jumpLaw_of_one_le hn]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)),
    dirac_singleton_eq_zero_of_ne (by norm_num : (1 : ℝ) ≠ 0),
    dirac_singleton_eq_zero_of_ne (by norm_num : (-1 : ℝ) ≠ 0), smul_eq_mul, mul_one, mul_zero,
    zero_add]

/-- For $n \ge 1$, $P(J_{n,k} = 1) = 1 / (2n)$. -/
theorem probReal_jumpCoord_eq_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (counterexampleMeasure n).real {ω | jumpCoord k ω = 1} = 1 / (2 * (n : ℝ)) := by
  rw [(hasLaw_jumpCoord n k).measureReal_eq (p := (· = (1 : ℝ))) (measurableSet_singleton 1),
    measureReal_def, show {x : ℝ | x = 1} = {1} from rfl, jumpLaw_singleton_one hn,
    ENNReal.toReal_ofReal (by positivity)]

/-- For $n \ge 1$, $P(J_{n,k} = -1) = 1 / (2n)$. -/
theorem probReal_jumpCoord_eq_neg_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (counterexampleMeasure n).real {ω | jumpCoord k ω = -1} = 1 / (2 * (n : ℝ)) := by
  rw [(hasLaw_jumpCoord n k).measureReal_eq (p := (· = (-1 : ℝ))) (measurableSet_singleton (-1)),
    measureReal_def, show {x : ℝ | x = -1} = {-1} from rfl, jumpLaw_singleton_neg_one hn,
    ENNReal.toReal_ofReal (by positivity)]

/-- For $n \ge 1$, $P(J_{n,k} = 0) = 1 - 1 / n$. -/
theorem probReal_jumpCoord_eq_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (counterexampleMeasure n).real {ω | jumpCoord k ω = 0} = 1 - 1 / (n : ℝ) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [(hasLaw_jumpCoord n k).measureReal_eq (p := (· = (0 : ℝ))) (measurableSet_singleton 0),
    measureReal_def, show {x : ℝ | x = 0} = {0} from rfl, jumpLaw_singleton_zero hn,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity)))]

/-- Three-component Gaussian-mixture density of $Y_{n,k} = J_{n,k} + Z_{n,k} / n$ for $n \ge 1$. -/
noncomputable def counterexampleDensity (n : ℕ) (y : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * gaussianPDFReal 1 ((1 / (n : ℝ) ^ 2).toNNReal) y +
    (1 / (2 * (n : ℝ))) * gaussianPDFReal (-1) ((1 / (n : ℝ) ^ 2).toNNReal) y +
    (1 - 1 / (n : ℝ)) * gaussianPDFReal 0 ((1 / (n : ℝ) ^ 2).toNNReal) y

/-- Unfolding formula for `counterexampleDensity`. -/
theorem counterexampleDensity_def (n : ℕ) (y : ℝ) :
    counterexampleDensity n y =
      (1 / (2 * (n : ℝ))) * gaussianPDFReal 1 ((1 / (n : ℝ) ^ 2).toNNReal) y +
        (1 / (2 * (n : ℝ))) * gaussianPDFReal (-1) ((1 / (n : ℝ) ^ 2).toNNReal) y +
        (1 - 1 / (n : ℝ)) * gaussianPDFReal 0 ((1 / (n : ℝ) ^ 2).toNNReal) y := rfl

/-- Smoothness ($C^\infty$) of `counterexampleDensity n`. -/
theorem contDiff_counterexampleDensity (n : ℕ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (counterexampleDensity n) := by
  unfold counterexampleDensity
  exact ((contDiff_const.mul (TauCeti.Probability.contDiff_gaussianPDFReal 1 _)).add
    (contDiff_const.mul (TauCeti.Probability.contDiff_gaussianPDFReal (-1) _))).add
    (contDiff_const.mul (TauCeti.Probability.contDiff_gaussianPDFReal 0 _))

/-- Nonnegativity of `counterexampleDensity n` for $n \ge 1$. -/
theorem counterexampleDensity_nonneg {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    0 ≤ counterexampleDensity n y := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hw1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hw0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity))
  exact add_nonneg (add_nonneg (mul_nonneg hw1 (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg hw1 (gaussianPDFReal_nonneg _ _ _)))
    (mul_nonneg hw0 (gaussianPDFReal_nonneg _ _ _))

/-- Measurability of `counterexampleDensity n`. -/
@[fun_prop]
theorem measurable_counterexampleDensity (n : ℕ) : Measurable (counterexampleDensity n) :=
  (contDiff_counterexampleDensity n).continuous.measurable

/-- For $n \ge 1$, $Y_{n,k}$ has law weighted by `counterexampleDensity n` against Lebesgue
measure. -/
theorem hasLaw_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    HasLaw (counterexampleIncrement n k)
      (volume.withDensity fun y ↦ ENNReal.ofReal (counterexampleDensity n y))
      (counterexampleMeasure n) := by
  refine ⟨(measurable_counterexampleIncrement n k).aemeasurable, ?_⟩
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hw1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hw0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity))
  set v : ℝ≥0 := (1 / (n : ℝ) ^ 2).toNNReal with hv_def
  have hv_pos : 0 < (1 / (n : ℝ) ^ 2 : ℝ) := by positivity
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hscaled_law : HasLaw (fun ω ↦ noiseCoord k ω / (n : ℝ)) (gaussianReal 0 v)
      (counterexampleMeasure n) := by
    have h := gaussianReal_div_const (hasLaw_noiseCoord n k) (n : ℝ)
    have hvar : (1 : ℝ≥0) / NNReal.mk ((n : ℝ) ^ 2) (sq_nonneg _) = v :=
      NNReal.eq (by rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, hv_def,
        Real.coe_toNNReal _ hv_pos.le])
    rwa [zero_div, hvar] at h
  have hind_scaled : IndepFun (fun ω ↦ noiseCoord k ω / (n : ℝ)) (jumpCoord k)
      (counterexampleMeasure n) :=
    ((indepFun_jumpCoord_noiseCoord n k).symm).comp (measurable_id.div_const (n : ℝ)) measurable_id
  rw [show counterexampleIncrement n k = (fun ω ↦ noiseCoord k ω / (n : ℝ)) + jumpCoord k by
      ext ω; simp [add_comm],
    hind_scaled.map_add_eq_map_conv_map₀
      ((measurable_noiseCoord k).div_const (n : ℝ)).aemeasurable
      (measurable_jumpCoord k).aemeasurable,
    hscaled_law.map_eq, (hasLaw_jumpCoord n k).map_eq, gaussianReal_of_var_ne_zero 0 hv_ne,
    ProbabilityTheory.conv_withDensity_measure_eq (measurable_gaussianPDF 0 v).aemeasurable _]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ∫⁻ x, gaussianPDF 0 v (y - x) ∂jumpLaw n = ENNReal.ofReal (counterexampleDensity n y)
  have hmeas_g : ∀ c : ℝ≥0∞, ∀ a : ℝ,
      ∫⁻ x, gaussianPDF 0 v (y - x) ∂(c • Measure.dirac a) = c * gaussianPDF 0 v (y - a) :=
    fun c a ↦ by rw [lintegral_smul_measure, lintegral_dirac' (f := fun x ↦ gaussianPDF 0 v (y - x))
      a ((measurable_gaussianPDF 0 v).comp (measurable_const.sub measurable_id)), smul_eq_mul]
  rw [jumpLaw_of_one_le hn, lintegral_add_measure, lintegral_add_measure, hmeas_g, hmeas_g, hmeas_g]
  have hnn_g := gaussianPDFReal_nonneg (v := v)
  simp only [gaussianPDF_def, show gaussianPDFReal 0 v (y - 1) = gaussianPDFReal 1 v y by
    simpa using gaussianPDFReal_sub (μ := 0) (v := v) y 1,
    show gaussianPDFReal 0 v (y - -1) = gaussianPDFReal (-1) v y by
      simpa using gaussianPDFReal_sub (μ := 0) (v := v) y (-1), sub_zero]
  rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw0,
    ← ENNReal.ofReal_add (mul_nonneg hw1 (hnn_g _ _)) (mul_nonneg hw1 (hnn_g _ _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hw1 (hnn_g _ _)) (mul_nonneg hw1 (hnn_g _ _)))
      (mul_nonneg hw0 (hnn_g _ _))]; rfl

/-- For $n \ge 1$, $Y_{n,k}$ admits a probability density function (`HasPDF`). -/
theorem hasPDF_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    HasPDF (counterexampleIncrement n k) (counterexampleMeasure n) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_counterexampleDensity n).ennreal_ofReal.aemeasurable
    (hasLaw_counterexampleIncrement hn k)

/-- Square-integrability of `jumpCoord k` for $n \ge 1$. -/
theorem memLp_jumpCoord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MemLp (jumpCoord k) 2 (counterexampleMeasure n) := by
  have hcompl : (counterexampleMeasure n) {ω | 1 < ‖jumpCoord k ω‖} = 0 := by
    have hmeas_set : MeasurableSet {x : ℝ | 1 < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [show {ω : CounterexampleSpace | 1 < ‖jumpCoord k ω‖} = jumpCoord k ⁻¹' {x : ℝ | 1 < ‖x‖}
      from rfl, ← Measure.map_apply (measurable_jumpCoord k) hmeas_set,
      (hasLaw_jumpCoord n k).map_eq, jumpLaw_of_one_le hn]
    simp [add_apply, smul_apply]
  refine MemLp.of_bound (measurable_jumpCoord k).aestronglyMeasurable 1 ?_
  filter_upwards [compl_mem_ae_iff.mpr (by simpa using hcompl)] with _ hω using not_lt.mp hω

/-- Square-integrability of `noiseCoord k`. -/
theorem memLp_noiseCoord (n k : ℕ) : MemLp (noiseCoord k) 2 (counterexampleMeasure n) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).comp
      measurePreserving_snd)

/-- Square-integrability of `ω ↦ noiseCoord k ω / n`. -/
theorem memLp_noiseCoord_div (n k : ℕ) :
    MemLp (fun ω ↦ noiseCoord k ω / (n : ℝ)) 2 (counterexampleMeasure n) := by
  simpa [div_eq_inv_mul] using (memLp_noiseCoord n k).const_mul (n : ℝ)⁻¹

/-- Square-integrability of `counterexampleIncrement n k` for $n \ge 1$. -/
theorem memLp_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MemLp (counterexampleIncrement n k) 2 (counterexampleMeasure n) :=
  (memLp_jumpCoord hn k).add (memLp_noiseCoord_div n k)

/-- Zero expectation of `jumpCoord k` for $n \ge 1$. -/
theorem integral_jumpCoord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ ω, jumpCoord k ω ∂counterexampleMeasure n = 0 := by
  have hmap := (integral_map (μ := counterexampleMeasure n) (measurable_jumpCoord k).aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable).symm
  rw [hmap, (hasLaw_jumpCoord n k).map_eq, integral_jumpLaw hn (fun x ↦ x)]; ring

/-- Zero expectation of `noiseCoord k`. -/
theorem integral_noiseCoord (n k : ℕ) : ∫ ω, noiseCoord k ω ∂counterexampleMeasure n = 0 := by
  simpa using (hasLaw_noiseCoord n k).integral_eq

/-- Zero expectation of `counterexampleIncrement n k` for $n \ge 1$: $\mathbb{E}[Y_{n,k}] = 0$. -/
theorem integral_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∫ ω, counterexampleIncrement n k ω ∂counterexampleMeasure n = 0 := by
  change ∫ ω, (jumpCoord k ω + noiseCoord k ω / (n : ℝ)) ∂counterexampleMeasure n = 0
  rw [integral_add ((memLp_jumpCoord hn k).integrable one_le_two)
    ((memLp_noiseCoord_div n k).integrable one_le_two),
    integral_div, integral_jumpCoord hn k, integral_noiseCoord n k]; simp

/-! #### Variance comparisons and threshold-to-standard-deviation asymptotics -/

/-- Variance $\mathrm{Var}(J_{n,k}) = 1 / n$ for $n \ge 1$. -/
theorem variance_jumpCoord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    variance (jumpCoord k) (counterexampleMeasure n) = 1 / (n : ℝ) := by
  rw [variance_of_integral_eq_zero (measurable_jumpCoord k).aemeasurable (integral_jumpCoord hn k)]
  have hmap := (integral_map (μ := counterexampleMeasure n) (measurable_jumpCoord k).aemeasurable
    (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable).symm
  rw [hmap, (hasLaw_jumpCoord n k).map_eq, integral_jumpLaw hn (fun x ↦ x ^ 2)]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]; ring

/-- Variance $\mathrm{Var}(Z_{n,k}) = 1$. -/
theorem variance_noiseCoord (n k : ℕ) : variance (noiseCoord k) (counterexampleMeasure n) = 1 := by
  have hmp : MeasurePreserving (noiseCoord k) (counterexampleMeasure n) (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).comp measurePreserving_snd
  have h := hmp.variance_fun_comp measurable_id.aemeasurable
  rwa [variance_id_gaussianReal, NNReal.coe_one] at h

/-- Individual increment variance $\sigma_{n,k}^2 = 1 / n + 1 / n^2$ for $n \ge 1$. -/
theorem variance_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    variance (counterexampleIncrement n k) (counterexampleMeasure n) =
      1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  have hind : IndepFun (jumpCoord k) (fun ω ↦ noiseCoord k ω / (n : ℝ))
      (counterexampleMeasure n) :=
    (indepFun_jumpCoord_noiseCoord n k).comp measurable_id (measurable_id.div_const (n : ℝ))
  have hscale : (fun ω ↦ noiseCoord k ω / (n : ℝ)) = (n : ℝ)⁻¹ • noiseCoord k := by
    ext ω; simp [div_eq_inv_mul]
  rw [show counterexampleIncrement n k = jumpCoord k + fun ω ↦ noiseCoord k ω / (n : ℝ) from rfl,
    hind.variance_add (memLp_jumpCoord hn k) (memLp_noiseCoord_div n k),
    variance_jumpCoord hn k, hscale, variance_smul, variance_noiseCoord n k]; ring

/-- Total accumulated variance $V_n = 1 + 1 / n$ for $n \ge 1$. -/
theorem totalVariance_counterexampleIncrement {n : ℕ} (hn : 1 ≤ n) :
    totalVariance (counterexampleMeasure n) (counterexampleIncrement n) n = 1 + 1 / (n : ℝ) := by
  rw [totalVariance_def]; simp_rw [variance_counterexampleIncrement hn]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

/-- Ratio $(\max_{1 \le k \le n} \sigma_{n,k}^2) / V_n = 1 / n$ for $n \ge 1$. -/
theorem max_variance_div_totalVariance_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
      fun k ↦ variance (counterexampleIncrement n k) (counterexampleMeasure n)) /
      totalVariance (counterexampleMeasure n) (counterexampleIncrement n) n = 1 / (n : ℝ) := by
  simp_rw [variance_counterexampleIncrement hn]
  rw [Finset.sup'_const, totalVariance_counterexampleIncrement hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_pos.ne', hden]

/-- The ratio $(\max_{1 \le k \le n} \sigma_{n,k}^2) / V_n$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_max_variance_div_totalVariance_counterexample :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          fun k ↦ variance (counterexampleIncrement n k) (counterexampleMeasure n)) /
          totalVariance (counterexampleMeasure n) (counterexampleIncrement n) n
      else 0) atTop (𝓝 0) := by
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [dite_eq_left hn, max_variance_div_totalVariance_counterexample hn]

/-- At $a = 1 / 4$, $(1 / 4) / \max_k \sigma_{n,k} \to +\infty$ as $n \to \infty$. -/
theorem tendsto_quarter_div_max_stddev_counterexample :
    Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) / √(1 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) atTop atTop := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) / 8 ≤ (1 / 4 : ℝ) / √(1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsum_le : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) := by
      have hsq : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
        (one_div_le_one_div (by positivity) hn_pos).mpr (by nlinarith)
      calc
        1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add le_rfl hsq
        _ = 2 / (n : ℝ) := by ring
        _ ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    have hsqrt_le : √(1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) ≤ 2 / √(n : ℝ) := by
      calc
        √(1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) ≤ √(4 / (n : ℝ)) := Real.sqrt_le_sqrt hsum_le
        _ = 2 / √(n : ℝ) := by
          rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
    have hdiv_ge := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsimp : (1 / 4 : ℝ) / (2 / √(n : ℝ)) = √(n : ℝ) / 8 := by field_simp [hsqrt_ne]; ring
    rwa [hsimp] at hdiv_ge
  exact tendsto_atTop_mono' atTop hbound (Tendsto.atTop_div_const (by norm_num)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-! #### Jump-free event, Kolmogorov maximal bound, and failure of the Brownian limit -/

/-- Jump-free probability $P(\forall k \in \{1, \dots, n\},\; J_{n,k} = 0) = (1 - 1 / n)^n$. -/
theorem probReal_forall_jumpCoord_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (counterexampleMeasure n).real {ω | ∀ k ∈ Finset.Icc 1 n, jumpCoord k ω = 0} =
      (1 - 1 / (n : ℝ)) ^ n := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hw0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_real (by positivity))
  have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_jumpCoord n)
    (Finset.Icc 1 n) (sets := fun _ ↦ ({0} : Set ℝ)) (fun _ _ ↦ measurableSet_singleton 0)
  have henn : (counterexampleMeasure n) {ω | ∀ k ∈ Finset.Icc 1 n, jumpCoord k ω = 0} =
      ENNReal.ofReal ((1 - 1 / (n : ℝ)) ^ n) := by
    rw [show {ω : CounterexampleSpace | ∀ k ∈ Finset.Icc 1 n, jumpCoord k ω = 0} =
      ⋂ k ∈ Finset.Icc 1 n, jumpCoord k ⁻¹' ({0} : Set ℝ) by ext ω; simp, hind]
    have hfac : ∀ k ∈ Finset.Icc 1 n, (counterexampleMeasure n) (jumpCoord k ⁻¹' ({0} : Set ℝ)) =
        ENNReal.ofReal (1 - 1 / (n : ℝ)) := fun k _ ↦ by
      rw [← Measure.map_apply (measurable_jumpCoord k) (measurableSet_singleton 0),
        (hasLaw_jumpCoord n k).map_eq, jumpLaw_singleton_zero hn]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ENNReal.ofReal_pow hw0]
  rw [measureReal_def, henn, ENNReal.toReal_ofReal (pow_nonneg hw0 n)]

/-- As $n \to \infty$, $P(\forall k \in \{1, \dots, n\},\; J_{n,k} = 0) \to e^{-1}$. -/
theorem tendsto_probReal_forall_jumpCoord_eq_zero :
    Tendsto (fun n : ℕ ↦
      (counterexampleMeasure n).real {ω | ∀ k ∈ Finset.Icc 1 n, jumpCoord k ω = 0})
      atTop (𝓝 (Real.exp (-1))) := by
  have hexp : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, neg_div, one_div] using Real.tendsto_one_add_div_pow_exp (-1)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (probReal_forall_jumpCoord_eq_zero hn).symm

/-- Kolmogorov maximal inequality bound for scaled Gaussian partial sums ($n \ge 1$, $a > 0$):
$P(\exists k \in \{1, \dots, n\},\; |\sum_{j=1}^k Z_{n,j} / n| > a) \le 1 / (n a^2)$. -/
theorem probReal_max_abs_scaled_noise_gt_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    (counterexampleMeasure n).real
      {ω | ∃ k ∈ Finset.Icc 1 n, a < |∑ j ∈ Finset.Icc 1 k, noiseCoord j ω / (n : ℝ)|} ≤
      1 / ((n : ℝ) * a ^ 2) := by
  let hclm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have he1_norm : ∀ x : ℝ, ‖hclm x‖ = |x| := fun x ↦ by
    rw [EuclideanSpace.norm_eq]; simp [hclm, Real.sqrt_sq_eq_abs]
  let X : ℕ → CounterexampleSpace → EuclideanSpace ℝ (Fin 1) :=
    fun i ω ↦ hclm (noiseCoord (i + 1) ω / (n : ℝ))
  have hX_ind : iIndepFun X (counterexampleMeasure n) :=
    ((iIndepFun_noiseCoord n).precomp (add_left_injective 1)).comp
      (g := fun _ x ↦ hclm (x / (n : ℝ)))
      (fun _ ↦ hclm.continuous.measurable.comp (measurable_id.div_const (n : ℝ)))
  have hX_Lp : ∀ i : ℕ, MemLp (X i) 2 (counterexampleMeasure n) :=
    fun i ↦ hclm.comp_memLp' (memLp_noiseCoord_div n (i + 1))
  have hX_mean : ∀ i : ℕ, ∫ ω, X i ω ∂counterexampleMeasure n = 0 := fun i ↦ by
    change ∫ ω, hclm (noiseCoord (i + 1) ω / (n : ℝ)) ∂counterexampleMeasure n = 0
    rw [hclm.integral_comp_comm ((memLp_noiseCoord_div n (i + 1)).integrable one_le_two),
      integral_div, integral_noiseCoord n (i + 1), zero_div, map_zero]
  have hX_sq : ∀ i : ℕ, ∫ ω, ‖X i ω‖ ^ 2 ∂counterexampleMeasure n = 1 / (n : ℝ) ^ 2 := fun i ↦ by
    have hvarZ := variance_of_integral_eq_zero (measurable_noiseCoord (i + 1)).aemeasurable
      (integral_noiseCoord n (i + 1))
    rw [variance_noiseCoord n (i + 1)] at hvarZ
    rw [show (fun ω ↦ ‖X i ω‖ ^ 2) = fun ω ↦ (1 / (n : ℝ) ^ 2) * (noiseCoord (i + 1) ω) ^ 2
      from funext fun ω ↦ by simp [X, he1_norm, sq_abs]; ring,
      integral_const_mul, ← hvarZ, mul_one]
  have hsub : {ω : CounterexampleSpace |
      ∃ k ∈ Finset.Icc 1 n, a < |∑ j ∈ Finset.Icc 1 k, noiseCoord j ω / (n : ℝ)|} ⊆
      {ω : CounterexampleSpace | ∃ k ≤ n, a ≤ ‖∑ i ∈ Finset.range k, X i ω‖} := by
    rintro ω ⟨k, hk, hgt⟩; refine ⟨k, (Finset.mem_Icc.mp hk).2, ?_⟩
    have hsum_eq : ∑ i ∈ Finset.range k, noiseCoord (i + 1) ω / (n : ℝ) =
        ∑ j ∈ Finset.Icc 1 k, noiseCoord j ω / (n : ℝ) :=
      Finset.sum_bij (fun i _ ↦ i + 1)
        (fun _ hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
    simpa only [X, ← map_sum, he1_norm, hsum_eq] using hgt.le
  have hkolm := ProbabilityTheory.measureReal_exists_le_norm_sum_range_le hX_ind hX_Lp hX_mean n ha
  simp_rw [hX_sq] at hkolm; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hkolm
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  exact (measureReal_mono hsub).trans (hkolm.trans_eq (by field_simp [hn_ne, ha.ne']))

private lemma tendsto_one_div_mul_sq_atTop (a : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * a ^ 2)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ 1 / ((n : ℝ) * a ^ 2)) = fun n : ℕ ↦ (1 / a ^ 2) * (1 / (n : ℝ))
    from funext fun _ ↦ by ring, ← mul_zero (1 / a ^ 2)]
  exact tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / a ^ 2)

/-- Lower bound $(1 - 1 / n)^n (1 - 1 / (n a^2)) \le P(M_n \le a)$ ($n \ge 1$, $a > 0$). -/
theorem mul_sub_le_discreteSurvivalProb_counterexample {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    (1 - 1 / (n : ℝ)) ^ n * (1 - 1 / ((n : ℝ) * a ^ 2)) ≤
      discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n a := by
  let AJ : Set (ℕ → ℝ) := {x | ∀ k ∈ Finset.Icc 1 n, x k = 0}
  let AZ : Set (ℕ → ℝ) := {y | ∀ k ∈ Finset.Icc 1 n, |∑ j ∈ Finset.Icc 1 k, y j / (n : ℝ)| ≤ a}
  have hAZ_meas : MeasurableSet AZ := by
    rw [show AZ = ⋂ k ∈ Finset.Icc 1 n,
      (fun y : ℕ → ℝ ↦ |∑ j ∈ Finset.Icc 1 k, y j / (n : ℝ)|) ⁻¹' Set.Iic a by ext y; simp [AZ]]
    exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_Iic.preimage
      (by fun_prop : Measurable fun y : ℕ → ℝ ↦ |∑ j ∈ Finset.Icc 1 k, y j / (n : ℝ)|)
  have hprod_sub : AJ ×ˢ AZ ⊆
      {ω : CounterexampleSpace | maxPartialSum (counterexampleIncrement n) n ω ≤ a} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; change maxPartialSum (counterexampleIncrement n) n (x, y) ≤ a
    rw [maxPartialSum_le_iff]; intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using ha.le
    · have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩
      have hsum_eq : partialSum (counterexampleIncrement n) k (x, y) =
          ∑ j ∈ Finset.Icc 1 k, y j / (n : ℝ) := by
        rw [partialSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hxj : x j = 0 :=
          hx j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hk⟩)
        simp [counterexampleIncrement, hxj]
      exact hsum_eq ▸ (le_abs_self _).trans (hy k hk_mem)
  have hprod_prob : (counterexampleMeasure n).real (AJ ×ˢ AZ) =
      (counterexampleMeasure n).real (Prod.fst ⁻¹' AJ) *
        (counterexampleMeasure n).real (Prod.snd ⁻¹' AZ) := by
    simp only [measureReal_def, counterexampleMeasure_def, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← Set.prod_univ, ← Set.univ_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      measure_univ, mul_one, one_mul]
  have hZ_compl : (Prod.snd ⁻¹' AZ)ᶜ = {ω : CounterexampleSpace |
      ∃ k ∈ Finset.Icc 1 n, a < |∑ j ∈ Finset.Icc 1 k, noiseCoord j ω / (n : ℝ)|} := by
    ext ω; simp [AZ, and_assoc]
  have hZ_ge : 1 - 1 / ((n : ℝ) * a ^ 2) ≤ (counterexampleMeasure n).real (Prod.snd ⁻¹' AZ) := by
    have hle := probReal_max_abs_scaled_noise_gt_le hn ha
    rw [← hZ_compl, probReal_compl_eq_one_sub (hAZ_meas.preimage measurable_snd)] at hle; linarith
  have hw0_pow : 0 ≤ (1 - 1 / (n : ℝ)) ^ n :=
    pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity))) n
  calc
    (1 - 1 / (n : ℝ)) ^ n * (1 - 1 / ((n : ℝ) * a ^ 2))
      ≤ (1 - 1 / (n : ℝ)) ^ n * (counterexampleMeasure n).real (Prod.snd ⁻¹' AZ) :=
        mul_le_mul_of_nonneg_left hZ_ge hw0_pow
    _ = (counterexampleMeasure n).real (AJ ×ˢ AZ) := by
        rw [← probReal_forall_jumpCoord_eq_zero hn]; exact hprod_prob.symm
    _ ≤ discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n a :=
        measureReal_mono hprod_sub

/-- Lower bound $\liminf_{n \to \infty} P(M_n \le a) \ge e^{-1}$ for every $a > 0$. -/
theorem exp_neg_one_le_liminf_counterexample_of_pos {a : ℝ} (ha : 0 < a) :
    Real.exp (-1) ≤ liminf (fun n : ℕ ↦
      discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n a) atTop := by
  let L : ℕ → ℝ := fun n ↦
    (counterexampleMeasure n).real {ω | ∀ k ∈ Finset.Icc 1 n, jumpCoord k ω = 0} *
      (1 - 1 / ((n : ℝ) * a ^ 2))
  have hL_tendsto : Tendsto L atTop (𝓝 (Real.exp (-1))) := by
    have hZ : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) * a ^ 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_mul_sq_atTop a)
    simpa [L, sub_zero, mul_one] using tendsto_probReal_forall_jumpCoord_eq_zero.mul hZ
  rw [← hL_tendsto.liminf_eq]
  refine liminf_le_liminf ?_ hL_tendsto.isBoundedUnder_ge (isCoboundedUnder_ge_of_le atTop fun n ↦
    discreteSurvivalProb_le_one (counterexampleMeasure n) (counterexampleIncrement n) n a)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [L, probReal_forall_jumpCoord_eq_zero hn] using
    mul_sub_le_discreteSurvivalProb_counterexample hn ha

/-- Specialization to $a = 1 / 4$: $\liminf_{n \to \infty} P(M_n \le 1 / 4) \ge e^{-1}$. -/
theorem exp_neg_one_le_liminf_counterexample :
    Real.exp (-1) ≤ liminf (fun n : ℕ ↦
      discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n (1 / 4))
      atTop :=
  exp_neg_one_le_liminf_counterexample_of_pos (by norm_num)

/-- Numerical separation $2\Phi(1 / 4) - 1 < e^{-1}$. -/
theorem two_mul_cdf_quarter_sub_one_lt_exp_neg_one :
    2 * cdf (gaussianReal 0 1) (1 / 4) - 1 < Real.exp (-1) := by
  have hid : 2 * cdf (gaussianReal 0 1) (1 / 4) - 1 = TauCeti.Real.erf ((1 / 4 : ℝ) / √2) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]; ring
  rw [hid, TauCeti.Real.erf_def]
  set b : ℝ := (1 / 4 : ℝ) / √2 with hb_def
  have hint_le : (∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2)) ≤ b := by
    calc
      (∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2)) ≤ ∫ _ in (0 : ℝ)..b, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by positivity)
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 b)
          intervalIntegrable_const fun t _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
      _ = b := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hprod_le : (2 / √Real.pi) * (∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2)) ≤
      1 / (2 * √(2 * Real.pi)) := by
    calc
      (2 / √Real.pi) * (∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2))
        ≤ (2 / √Real.pi) * b := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 / (2 * √(2 * Real.pi)) := by
        rw [hb_def, Real.sqrt_mul zero_le_two]
        have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hp, h2]; ring
  have hsqrt_gt : (2 : ℝ) < √(2 * Real.pi) := by
    calc
      (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have hquarter : 1 / (2 * √(2 * Real.pi)) < 1 / 4 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
  exact hprod_le.trans_lt (hquarter.trans (by linarith [Real.exp_neg_one_gt_d9]))

/-- Combined inequality $2\Phi(1 / 4) - 1 < e^{-1} \le \liminf_{n \to \infty} P(M_n \le 1 / 4)$. -/
theorem counterexample_liminf_gt_brownian_survival :
    2 * cdf (gaussianReal 0 1) (1 / 4) - 1 < Real.exp (-1) ∧
      Real.exp (-1) ≤ liminf (fun n : ℕ ↦
        discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n (1 / 4))
        atTop :=
  ⟨two_mul_cdf_quarter_sub_one_lt_exp_neg_one, exp_neg_one_le_liminf_counterexample⟩

/-- Failure of convergence to the Brownian survival value $2\Phi(1 / 4) - 1$. -/
theorem not_tendsto_counterexample_brownian_limit :
    ¬ Tendsto (fun n : ℕ ↦
        discreteSurvivalProb (counterexampleMeasure n) (counterexampleIncrement n) n (1 / 4))
      atTop (𝓝 (2 * cdf (gaussianReal 0 1) (1 / 4) - 1)) := fun hlim ↦ by
  linarith [hlim.liminf_eq, two_mul_cdf_quarter_sub_one_lt_exp_neg_one,
    exp_neg_one_le_liminf_counterexample]

/-- Explicit lower bound $L_n(1 / 2) \ge 1 / 32$ on `lindebergRatio` for all $n \ge 2$. -/
theorem one_div_thirty_two_le_lindebergRatio_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (1 / 32 : ℝ) ≤ lindebergRatio (counterexampleMeasure n) (counterexampleIncrement n) n (1 / 2) :=
  by
  have hn1 : 1 ≤ n := by omega
  have hn_real2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set V : ℝ := totalVariance (counterexampleMeasure n) (counterexampleIncrement n) n with hV_def
  have hV_eq : V = 1 + 1 / (n : ℝ) := totalVariance_counterexampleIncrement hn1
  have hV_le_two : V ≤ 2 := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) hn_pos.le]
  have hV_pos : 0 < V := by linarith [div_pos one_pos hn_pos]
  have hthresh_lt : (1 / 2 : ℝ) * √V < 1 := by
    have hsqrt_le : √V < 2 := by
      rw [← show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt hV_pos.le (by linarith)
    linarith
  have hterm_ge : ∀ k ∈ Finset.Icc 1 n, 1 / (4 * (n : ℝ)) ≤
      ∫ ω in {ω | (1 / 2 : ℝ) * √V < |counterexampleIncrement n k ω|},
        (counterexampleIncrement n k ω) ^ 2 ∂counterexampleMeasure n := fun k _ ↦ by
    let E_good : Set CounterexampleSpace := {ω | jumpCoord k ω = 1} ∩ {ω | 0 ≤ noiseCoord k ω}
    have hE_meas : MeasurableSet E_good :=
      ((measurableSet_singleton 1).preimage (measurable_jumpCoord k)).inter
        (measurableSet_Ici.preimage (measurable_noiseCoord k))
    have hE_prob : (counterexampleMeasure n).real E_good = 1 / (4 * (n : ℝ)) := by
      have hind_prob : (counterexampleMeasure n) E_good =
          (counterexampleMeasure n) {ω | jumpCoord k ω = 1} *
            (counterexampleMeasure n) {ω | 0 ≤ noiseCoord k ω} :=
        (indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_jumpCoord_noiseCoord n k))
          ({1} : Set ℝ) (Set.Ici 0) (measurableSet_singleton 1) measurableSet_Ici
      have hZ_half : (counterexampleMeasure n).real {ω | 0 ≤ noiseCoord k ω} = 1 / 2 := by
        have hnull : (counterexampleMeasure n) {ω | noiseCoord k ω = 0} = 0 := by
          rw [show {ω : CounterexampleSpace | noiseCoord k ω = 0} = noiseCoord k ⁻¹' {0} from rfl,
            ← Measure.map_apply (measurable_noiseCoord k) (measurableSet_singleton 0),
            (hasLaw_noiseCoord n k).map_eq]
          have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
          exact measure_singleton 0
        have hae_eq : ({ω : CounterexampleSpace | 0 ≤ noiseCoord k ω} : Set CounterexampleSpace)
            =ᵐ[counterexampleMeasure n] {ω | 0 < noiseCoord k ω} := by
          filter_upwards [compl_mem_ae_iff.mpr (by simpa using hnull)] with _ hω
          exact ⟨fun hle ↦ lt_of_le_of_ne hle (Ne.symm hω), le_of_lt⟩
        rw [measureReal_congr hae_eq,
          (hasLaw_noiseCoord n k).measureReal_eq (p := (0 < ·)) measurableSet_Ioi,
          show ({x : ℝ | 0 < x} : Set ℝ) = Set.Ioi 0 from rfl]
        simpa using TauCeti.Probability.measureReal_Ioi_gaussianReal 0 (v := 1) one_ne_zero 0
      rw [measureReal_def, hind_prob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        probReal_jumpCoord_eq_one hn1 k, hZ_half]; ring
    let T_set : Set CounterexampleSpace :=
      {ω | (1 / 2 : ℝ) * √V < |counterexampleIncrement n k ω|}
    have hT_meas : MeasurableSet T_set := measurableSet_Ioi.preimage
      (continuous_abs.measurable.comp (measurable_counterexampleIncrement n k))
    have hpt : ∀ ω : CounterexampleSpace, E_good.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        T_set.indicator (fun ω' ↦ (counterexampleIncrement n k ω') ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ E_good
      · have hval_ge : 1 ≤ counterexampleIncrement n k ω := by
          rw [counterexampleIncrement_def, hω.1]; linarith [div_nonneg hω.2 hn_pos.le]
        rw [Set.indicator_of_mem hω,
          Set.indicator_of_mem (hthresh_lt.trans_le (hval_ge.trans (le_abs_self _)))]; nlinarith
      · rw [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
    have hintT : Integrable (T_set.indicator fun ω' ↦ (counterexampleIncrement n k ω') ^ 2)
        (counterexampleMeasure n) := by
      refine Integrable.indicator ?_ hT_meas
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_counterexampleIncrement hn1 k).integrable_norm_pow (by norm_num)
    have hmono := integral_mono (integrable_const (1 : ℝ) |>.indicator hE_meas) hintT hpt
    rwa [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one, hE_prob,
      integral_indicator hT_meas] at hmono
  have hsum_ge : (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n,
      ∫ ω in {ω | (1 / 2 : ℝ) * √V < |counterexampleIncrement n k ω|},
        (counterexampleIncrement n k ω) ^ 2 ∂counterexampleMeasure n := by
    calc
      (1 / 4 : ℝ) = ∑ _ ∈ Finset.Icc 1 n, (1 / (4 * (n : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  rw [lindebergRatio_def, ← hV_def]
  have hinv_ge : (1 / 2 : ℝ) ≤ V⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hV_pos]; exact hV_le_two
  exact (by norm_num : (1 / 32 : ℝ) ≤ (1 / 2) * (1 / 4)).trans
    (mul_le_mul hinv_ge hsum_ge (by norm_num) (inv_nonneg.mpr hV_pos.le))

/-- Failure of the Lindeberg condition at $\varepsilon = 1 / 2$: $L_n(1 / 2) \not\to 0$. -/
theorem not_tendsto_counterexample_lindeberg_half :
    ¬ Filter.Tendsto (fun n : ℕ ↦
        lindebergRatio (counterexampleMeasure n) (counterexampleIncrement n) n (1 / 2))
      Filter.atTop (𝓝 0) := fun hlim ↦ by
  obtain ⟨n, hn2, hlt⟩ := (eventually_ge_atTop 2 |>.and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))).exists
  exact not_lt_of_ge (one_div_thirty_two_le_lindebergRatio_counterexample hn2) hlt

/-- Failure of the full Lindeberg condition $\forall \varepsilon > 0,\; L_n(\varepsilon) \to 0$
for the jump-plus-noise array. -/
theorem not_forall_tendsto_lindebergRatio_counterexample :
    ¬ ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n : ℕ ↦
        lindebergRatio (counterexampleMeasure n) (counterexampleIncrement n) n ε)
      Filter.atTop (𝓝 0) :=
  fun h ↦ not_tendsto_counterexample_lindeberg_half (h (1 / 2) (by norm_num))

/-! ### Exact discrete absorption recursion and finite-step positive boundary limit -/

private lemma ae_integrable_mul_sub_of_integrable_measurable {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ p (x - y) * q y) volume := by
  have hton : (∫⁻ x, ∫⁻ y, ‖p (x - y) * q y‖ₑ ∂volume ∂volume) < ⊤ := by
    have hmeas_prod : Measurable fun z : ℝ × ℝ ↦ ‖p (z.1 - z.2) * q z.2‖ₑ :=
      ((hp_meas.comp (measurable_fst.sub measurable_snd)).mul (hq_meas.comp measurable_snd)).eNorm
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ y : ℝ, (∫⁻ x, ‖p (x - y) * q y‖ₑ ∂volume) =
        (∫⁻ z, ‖p z‖ₑ ∂volume) * ‖q y‖ₑ := fun y ↦ by
      simp_rw [eNorm_mul]
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun x : ℝ ↦ ‖p (x - y)‖ₑ),
        lintegral_sub_right_eq_self (fun z ↦ ‖p z‖ₑ) y]
    simp_rw [hinner]; rw [lintegral_const_mul _ hq_meas.eNorm]
    exact ENNReal.mul_lt_top hp_int.2 hq_int.2
  have hmeas_out : Measurable fun x : ℝ ↦ ∫⁻ y, ‖p (x - y) * q y‖ₑ ∂volume :=
    ((hp_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hq_meas.comp measurable_snd)).eNorm.lintegral_prod_right
  filter_upwards [ae_lt_top hmeas_out hton.ne] with x hx
  exact ⟨((hp_meas.comp (measurable_const.sub measurable_id)).mul hq_meas).aestronglyMeasurable, hx⟩

/-- Exact discrete absorbed density sequence $(q_k)_{k \in \mathbb{N}}$ for increment densities
$f_k$ and barrier $a$: $q_0 = 0$, $q_1 = \mathbf{1}_{(-\infty, a]} f_1$, and
$q_{k+1}(x) = \mathbf{1}_{(-\infty, a]}(x) \int_{-\infty}^a q_k(y) f_{k+1}(x - y)\,dy$. -/
noncomputable def discreteAbsorbedDensity (f : ℕ → ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => (Set.Iic a).indicator (f 1)
  | k + 2 =>
      (Set.Iic a).indicator fun x ↦
        ∫ y in Set.Iic a, discreteAbsorbedDensity f a (k + 1) y * f (k + 2) (x - y)

/-- At index $0$, `discreteAbsorbedDensity` vanishes identically. -/
@[simp, grind =]
theorem discreteAbsorbedDensity_zero (f : ℕ → ℝ → ℝ) (a : ℝ) :
    discreteAbsorbedDensity f a 0 = 0 := rfl

/-- Initial step $q_1(x) = \mathbf{1}_{(-\infty, a]}(x) f_1(x)$ of `discreteAbsorbedDensity`. -/
@[simp, grind =]
theorem discreteAbsorbedDensity_one (f : ℕ → ℝ → ℝ) (a : ℝ) :
    discreteAbsorbedDensity f a 1 = (Set.Iic a).indicator (f 1) := rfl

/-- Evaluation of `discreteAbsorbedDensity` at step $1$. -/
theorem discreteAbsorbedDensity_one_apply (f : ℕ → ℝ → ℝ) (a x : ℝ) :
    discreteAbsorbedDensity f a 1 x = if x ≤ a then f 1 x else 0 := by
  simp [discreteAbsorbedDensity, Set.indicator_apply]

/-- Dirac-seed representation of step $1$ for $a \ge 0$:
$q_1(x) = \mathbf{1}_{(-\infty, a]}(x) \int_{(-\infty, a]} f_1(x - y)\,d\delta_0(y)$. -/
theorem discreteAbsorbedDensity_one_eq_dirac_integral (f : ℕ → ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (x : ℝ) :
    discreteAbsorbedDensity f a 1 x =
      (Set.Iic a).indicator (fun z ↦ ∫ y in Set.Iic a, f 1 (z - y) ∂Measure.dirac 0) x := by
  have hmem0 : (0 : ℝ) ∈ Set.Iic a := ha
  by_cases hx : x ≤ a
  · have hmem : x ∈ Set.Iic a := hx
    rw [discreteAbsorbedDensity_one, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      ← integral_indicator measurableSet_Iic, integral_dirac, Set.indicator_of_mem hmem0, sub_zero]
  · have hnot : x ∉ Set.Iic a := hx
    rw [discreteAbsorbedDensity_one, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]

/-- Recursion step for `discreteAbsorbedDensity` at $k \ge 1$. -/
theorem discreteAbsorbedDensity_succ_of_one_le (f : ℕ → ℝ → ℝ) (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    discreteAbsorbedDensity f a (k + 1) =
      (Set.Iic a).indicator fun x ↦
        ∫ y in Set.Iic a, discreteAbsorbedDensity f a k y * f (k + 1) (x - y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Pointwise recursion step for `discreteAbsorbedDensity` at $k \ge 1$. -/
theorem discreteAbsorbedDensity_succ_apply_of_one_le (f : ℕ → ℝ → ℝ) (a : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (x : ℝ) :
    discreteAbsorbedDensity f a (k + 1) x =
      if x ≤ a then ∫ y in Set.Iic a, discreteAbsorbedDensity f a k y * f (k + 1) (x - y)
      else 0 := by
  rw [discreteAbsorbedDensity_succ_of_one_le f a hk]; simp [Set.indicator_apply]

/-- Support vanishing of `discreteAbsorbedDensity` above $a$. -/
theorem discreteAbsorbedDensity_eq_zero_of_gt (f : ℕ → ℝ → ℝ) {a x : ℝ} (hx : a < x) (k : ℕ) :
    discreteAbsorbedDensity f a k x = 0 := by
  have hnot : x ∉ Set.Iic a := not_le.mpr hx
  match k with
  | 0 => rfl
  | 1 => exact Set.indicator_of_notMem hnot _
  | m + 2 => exact Set.indicator_of_notMem hnot _

/-- Equality of the $(-\infty, a]$ integral with the full-line integral. -/
theorem integral_Iic_discreteAbsorbedDensity_mul_eq (f : ℕ → ℝ → ℝ) (a : ℝ) (k : ℕ) (x : ℝ) :
    (∫ y in Set.Iic a, discreteAbsorbedDensity f a k y * f (k + 1) (x - y)) =
      ∫ y, discreteAbsorbedDensity f a k y * f (k + 1) (x - y) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [discreteAbsorbedDensity_eq_zero_of_gt f (not_le.mp hy) k, zero_mul]

/-- Nonnegativity of `discreteAbsorbedDensity` for nonnegative increment densities on
$\{1, \dots, k\}$. -/
theorem discreteAbsorbedDensity_nonneg {f : ℕ → ℝ → ℝ} (a : ℝ) :
    ∀ {k : ℕ}, (∀ i ∈ Finset.Icc 1 k, ∀ x, 0 ≤ f i x) →
      ∀ x, 0 ≤ discreteAbsorbedDensity f a k x
  | 0, _, _ => le_rfl
  | 1, hf_nn, x =>
      Set.indicator_nonneg (fun y _ ↦ hf_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) y) x
  | k + 2, hf_nn, x =>
      Set.indicator_nonneg (fun z _ ↦ integral_nonneg fun y ↦
        mul_nonneg
          (discreteAbsorbedDensity_nonneg a
            (fun i hi ↦ hf_nn i (Finset.Icc_subset_Icc_right (Nat.le_succ _) hi)) y)
          (hf_nn (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (z - y))) x

/-- Measurability and Lebesgue integrability of `discreteAbsorbedDensity f a k` from increment
densities on $\{1, \dots, k\}$. -/
theorem measurable_and_integrable_discreteAbsorbedDensity {f : ℕ → ℝ → ℝ} (a : ℝ) :
    ∀ {k : ℕ}, (∀ i ∈ Finset.Icc 1 k, Measurable (f i)) →
      (∀ i ∈ Finset.Icc 1 k, ∀ x, 0 ≤ f i x) →
      (∀ i ∈ Finset.Icc 1 k, Integrable (f i) volume) →
      Measurable (discreteAbsorbedDensity f a k) ∧
        Integrable (discreteAbsorbedDensity f a k) volume
  | 0, _, _, _ => ⟨measurable_const, integrable_zero _ _ _⟩
  | 1, hf_meas, _, hf_int =>
      have h1 : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
      ⟨(hf_meas 1 h1).indicator measurableSet_Iic, (hf_int 1 h1).indicator measurableSet_Iic⟩
  | k + 2, hf_meas, hf_nn, hf_int => by
      have hsub : ∀ {i : ℕ}, i ∈ Finset.Icc 1 (k + 1) → i ∈ Finset.Icc 1 (k + 2) :=
        fun hi ↦ Finset.Icc_subset_Icc_right (Nat.le_succ _) hi
      have hk2 : k + 2 ∈ Finset.Icc 1 (k + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      obtain ⟨hq_meas, hq_int⟩ := measurable_and_integrable_discreteAbsorbedDensity a
        (k := k + 1) (fun i hi ↦ hf_meas i (hsub hi)) (fun i hi ↦ hf_nn i (hsub hi))
        (fun i hi ↦ hf_int i (hsub hi))
      have hq_nn : ∀ y, 0 ≤ discreteAbsorbedDensity f a (k + 1) y :=
        discreteAbsorbedDensity_nonneg a (fun i hi ↦ hf_nn i (hsub hi))
      let g : ℝ → ℝ := fun x ↦
        ∫ y in Set.Iic a, discreteAbsorbedDensity f a (k + 1) y * f (k + 2) (x - y)
      have hg_eq : g = fun x ↦
          ∫ y, f (k + 2) (x - y) * discreteAbsorbedDensity f a (k + 1) y := by
        ext x
        change (∫ y in Set.Iic a, discreteAbsorbedDensity f a (k + 1) y * f ((k + 1) + 1) (x - y)) =
          ∫ y, f (k + 2) (x - y) * discreteAbsorbedDensity f a (k + 1) y
        rw [integral_Iic_discreteAbsorbedDensity_mul_eq]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
          f (k + 2) (p.1 - p.2) * discreteAbsorbedDensity f a (k + 1) p.2) :=
        ((hf_meas (k + 2) hk2).comp (measurable_fst.sub measurable_snd)).mul
          (hq_meas.comp measurable_snd)
      have hg_meas : Measurable g := by
        rw [hg_eq]; exact (hprod_meas.stronglyMeasurable.integral_prod_right).measurable
      have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (hq_nn y) (hf_nn (k + 2) hk2 (x - y))
      have hton : ∫⁻ x, ENNReal.ofReal (g x) ∂volume < ⊤ := by
        have hae_eq : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[volume] fun x ↦
            ∫⁻ y, ENNReal.ofReal (f (k + 2) (x - y) * discreteAbsorbedDensity f a (k + 1) y)
              ∂volume := by
          filter_upwards [ae_integrable_mul_sub_of_integrable_measurable
            (hf_meas (k + 2) hk2) hq_meas (hf_int (k + 2) hk2) hq_int] with x hx
          rw [congrFun hg_eq x, ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun y ↦
            mul_nonneg (hf_nn (k + 2) hk2 (x - y)) (hq_nn y))]
        rw [lintegral_congr_ae hae_eq,
          lintegral_lintegral_swap hprod_meas.ennreal_ofReal.aemeasurable]
        have hinner : ∀ y : ℝ,
            (∫⁻ x, ENNReal.ofReal (f (k + 2) (x - y) * discreteAbsorbedDensity f a (k + 1) y)
              ∂volume) =
              (∫⁻ z, ENNReal.ofReal (f (k + 2) z) ∂volume) *
                ENNReal.ofReal (discreteAbsorbedDensity f a (k + 1) y) := fun y ↦ by
          have hmul : ∀ x : ℝ,
              ENNReal.ofReal (f (k + 2) (x - y) * discreteAbsorbedDensity f a (k + 1) y) =
                ENNReal.ofReal (f (k + 2) (x - y)) *
                  ENNReal.ofReal (discreteAbsorbedDensity f a (k + 1) y) :=
            fun x ↦ ENNReal.ofReal_mul (hf_nn (k + 2) hk2 (x - y))
          simp_rw [hmul]
          have hmf : Measurable fun x : ℝ ↦ ENNReal.ofReal (f (k + 2) (x - y)) :=
            ((hf_meas (k + 2) hk2).comp (measurable_id.sub measurable_const)).ennreal_ofReal
          rw [lintegral_mul_const _ hmf,
            lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (f (k + 2) z)) y]
        simp_rw [hinner]; rw [lintegral_const_mul _ hq_meas.ennreal_ofReal]
        have h1 : (∫⁻ z, ENNReal.ofReal (f (k + 2) z) ∂volume) < ⊤ :=
          lt_of_le_of_lt (lintegral_mono fun z ↦ by
            rw [Real.eNorm_eq_ofReal (hf_nn (k + 2) hk2 z)]) (hf_int (k + 2) hk2).2
        have h2 : (∫⁻ y, ENNReal.ofReal (discreteAbsorbedDensity f a (k + 1) y) ∂volume) < ⊤ :=
          lt_of_le_of_lt (lintegral_mono fun y ↦ by rw [Real.eNorm_eq_ofReal (hq_nn y)]) hq_int.2
        exact ENNReal.mul_lt_top h1 h2
      have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable,
        by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal, hg_nn] using hton⟩
      exact ⟨hg_meas.indicator measurableSet_Iic, hg_int.indicator measurableSet_Iic⟩

/-- Measurability of `discreteAbsorbedDensity f a k`. -/
theorem measurable_discreteAbsorbedDensity {f : ℕ → ℝ → ℝ} {k : ℕ}
    (hf_meas : ∀ i ∈ Finset.Icc 1 k, Measurable (f i))
    (hf_nn : ∀ i ∈ Finset.Icc 1 k, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ Finset.Icc 1 k, Integrable (f i) volume) (a : ℝ) :
    Measurable (discreteAbsorbedDensity f a k) :=
  (measurable_and_integrable_discreteAbsorbedDensity a hf_meas hf_nn hf_int).1

/-- Lebesgue integrability of `discreteAbsorbedDensity f a k`. -/
theorem integrable_discreteAbsorbedDensity {f : ℕ → ℝ → ℝ} {k : ℕ}
    (hf_meas : ∀ i ∈ Finset.Icc 1 k, Measurable (f i))
    (hf_nn : ∀ i ∈ Finset.Icc 1 k, ∀ x, 0 ≤ f i x)
    (hf_int : ∀ i ∈ Finset.Icc 1 k, Integrable (f i) volume) (a : ℝ) :
    Integrable (discreteAbsorbedDensity f a k) volume :=
  (measurable_and_integrable_discreteAbsorbedDensity a hf_meas hf_nn hf_int).2

private lemma integrable_of_hasLaw_withDensity_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hlaw : HasLaw Y (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) P) :
    Integrable ρ volume := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).2 inferInstance
  exact TauCeti.Probability.integrable_of_eq_withDensity hlaw.map_eq hρ_meas.aemeasurable
    (ae_of_all _ hρ_nn)

/-- Exact measure-theoretic representation of the absorbed partial-sum distribution: for independent
increments $X_1, \dots, X_n$ with densities $f_1, \dots, f_n$ and barrier $a \ge 0$, the pushforward
law of $S_k$ under $P$ restricted to $\{M_k \le a\}$ is Lebesgue measure weighted by
`discreteAbsorbedDensity f a k` for every $1 \le k \le n$. -/
theorem map_restrict_maxPartialSum_le_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ} {n : ℕ}
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hind : iIndepFun (fun k : Finset.Icc 1 n ↦ X k) P)
    (hf_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (f k))
    (hf_nn : ∀ k ∈ Finset.Icc 1 n, ∀ x, 0 ≤ f k x)
    (hlaw : ∀ k ∈ Finset.Icc 1 n,
      HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f k x)) P)
    {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (P.restrict {ω | maxPartialSum X k ω ≤ a}).map (partialSum X k) =
      volume.withDensity fun x ↦ ENNReal.ofReal (discreteAbsorbedDensity f a k x) := by
  have hf_int : ∀ j ∈ Finset.Icc 1 n, Integrable (f j) volume := fun j hj ↦
    integrable_of_hasLaw_withDensity_ofReal (hf_meas j hj) (hf_nn j hj) (hlaw j hj)
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩
    have hset_eq : {ω : Ω | maxPartialSum X 1 ω ≤ a} = X 1 ⁻¹' Set.Iic a := by
      ext ω; rw [Set.mem_ofPred_eq, maxPartialSum_le_iff]
      refine ⟨fun h ↦ by simpa [partialSum_one] using h 1 le_rfl, fun hx j hj ↦ ?_⟩
      interval_cases j
      · simpa using ha
      · simpa [partialSum_one] using hx
    rw [hset_eq, show partialSum X 1 = X 1 from funext (partialSum_one X),
      ← Measure.restrict_map (hX_meas 1 h1_mem) measurableSet_Iic, (hlaw 1 h1_mem).map_eq,
      restrict_withDensity measurableSet_Iic, ← withDensity_indicator measurableSet_Iic]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ≤ a <;> simp [discreteAbsorbedDensity, hx]
  | succ k hk1 ih =>
    have hk_le_n : k ≤ n := Nat.le_of_succ_le hkn
    have hk1_mem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hkn⟩
    have hsub_k : ∀ {j : ℕ}, j ∈ Finset.Icc 1 k → j ∈ Finset.Icc 1 n :=
      fun hj ↦ Finset.Icc_subset_Icc_right hk_le_n hj
    have hsub_k1 : ∀ {j : ℕ}, j ∈ Finset.Icc 1 (k + 1) → j ∈ Finset.Icc 1 n :=
      fun hj ↦ Finset.Icc_subset_Icc_right hkn hj
    have hevent_split : {ω : Ω | maxPartialSum X (k + 1) ω ≤ a} =
        {ω : Ω | maxPartialSum X k ω ≤ a} ∩ partialSum X (k + 1) ⁻¹' Set.Iic a :=
      Set.ext fun _ ↦ maxPartialSum_succ_le_iff
    have hSk_meas : Measurable (partialSum X k) :=
      measurable_partialSum fun j hj ↦ hX_meas j (hsub_k hj)
    have hMk_f : Measurable (maxPartialSum X k) :=
      measurable_maxPartialSum fun j hj ↦ hX_meas j (hsub_k hj)
    have hS_succ_meas : Measurable (partialSum X (k + 1)) :=
      measurable_partialSum fun j hj ↦ hX_meas j (hsub_k1 hj)
    have hMk_meas : MeasurableSet {ω : Ω | maxPartialSum X k ω ≤ a} :=
      measurableSet_Iic.preimage hMk_f
    have hind_step :
        IndepFun (fun ω ↦ (maxPartialSum X k ω, partialSum X k ω)) (X (k + 1)) P := by
      let S_idx : Finset (Finset.Icc 1 n) := (Finset.Icc 1 n).attach.filter fun i ↦ i.1 ≤ k
      let i_next : Finset.Icc 1 n := ⟨k + 1, hk1_mem⟩
      have hind_tuple := hind.indepFun_finset S_idx {i_next}
        (Finset.disjoint_singleton_right.mpr (by simp [S_idx, i_next])) (fun i ↦ hX_meas i.1 i.2)
      let vals : ℕ → (Π i : S_idx, ℝ) → ℝ := fun j u ↦
        if hj : j ∈ Finset.Icc 1 n ∧ j ≤ k then
          u ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj.2⟩⟩
        else 0
      have hvals_meas : ∀ j, Measurable (vals j) := fun j ↦ by
        by_cases hj : j ∈ Finset.Icc 1 n ∧ j ≤ k
        · rw [show vals j = fun u ↦
              u ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj.2⟩⟩
            from funext fun _ ↦ dite_eq_left hj]; exact measurable_pi_apply _
        · rw [show vals j = fun _ ↦ 0 from funext fun _ ↦ dite_eq_right hj]; exact measurable_const
      let ψ₁ : (Π i : S_idx, ℝ) → ℝ :=
        Finset.sup' (Finset.Iic k) Finset.nonempty_Iic fun m u ↦ ∑ j ∈ Finset.Icc 1 m, vals j u
      let ψ₂ : (Π i : S_idx, ℝ) → ℝ := fun u ↦ ∑ j ∈ Finset.Icc 1 k, vals j u
      have hψ_meas : Measurable (fun u ↦ (ψ₁ u, ψ₂ u)) :=
        (Finset.measurable_sup' _ fun _ _ ↦ Finset.measurable_sum _ fun j _ ↦ hvals_meas j).prodMk
          (Finset.measurable_sum _ fun j _ ↦ hvals_meas j)
      have hcomp := hind_tuple.comp hψ_meas
        (measurable_pi_apply ⟨i_next, Finset.mem_singleton_self i_next⟩)
      have hlhs : ((fun u ↦ (ψ₁ u, ψ₂ u)) ∘ fun ω (i : S_idx) ↦ X i.1.1 ω) =
          fun ω ↦ (maxPartialSum X k ω, partialSum X k ω) := by
        ext ω
        · simp only [Function.comp_apply, ψ₁, Finset.sup'_apply, maxPartialSum_def]
          refine Finset.sup'_congr Finset.nonempty_Iic rfl fun m hm ↦ ?_
          rw [partialSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le_k : j ≤ k := (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Iic.mp hm)
          exact dite_eq_left ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hj_le_k.trans hk_le_n⟩,
            hj_le_k⟩
        · simp only [Function.comp_apply, ψ₂, partialSum_def]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le_k : j ≤ k := (Finset.mem_Icc.mp hj).2
          exact dite_eq_left ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hj_le_k.trans hk_le_n⟩,
            hj_le_k⟩
      rwa [hlhs] at hcomp
    have hconv_step :
        (P.restrict {ω : Ω | maxPartialSum X k ω ≤ a}).map (partialSum X (k + 1)) =
          ((P.restrict {ω : Ω | maxPartialSum X k ω ≤ a}).map (partialSum X k)) ∗
            (P.map (X (k + 1))) := by
      ext B hB
      rw [Measure.map_apply hS_succ_meas hB, Measure.restrict_apply (hB.preimage hS_succ_meas)]
      let H : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q ↦
        ({p : ℝ × ℝ | p.1 ≤ a}.indicator (fun _ ↦ 1) q.1) * B.indicator (fun _ ↦ 1) (q.1.2 + q.2)
      have hlhs_int : P (partialSum X (k + 1) ⁻¹' B ∩ {ω | maxPartialSum X k ω ≤ a}) =
          ∫⁻ ω, H ((maxPartialSum X k ω, partialSum X k ω), X (k + 1) ω) ∂P := by
        have hmeas_int := lintegral_indicator_const
          ((hB.preimage hS_succ_meas).inter hMk_meas) (1 : ℝ≥0∞) (μ := P)
        rw [one_mul] at hmeas_int; rw [← hmeas_int]; refine lintegral_congr fun ω ↦ ?_
        by_cases h1 : maxPartialSum X k ω ≤ a
        · by_cases h2 : partialSum X k ω + X (k + 1) ω ∈ B
          · have hm1 : ω ∈ partialSum X (k + 1) ⁻¹' B ∩ {ω | maxPartialSum X k ω ≤ a} :=
              ⟨by simpa [partialSum_succ] using h2, h1⟩
            have hm2 : (maxPartialSum X k ω, partialSum X k ω) ∈ {p : ℝ × ℝ | p.1 ≤ a} := h1
            simp [H, hm1, hm2, h2]
          · have hm1 : ω ∉ partialSum X (k + 1) ⁻¹' B ∩ {ω | maxPartialSum X k ω ≤ a} :=
              fun hm ↦ h2 (by simpa [partialSum_succ] using hm.1)
            simp [H, hm1, h2]
        · have hm1 : ω ∉ partialSum X (k + 1) ⁻¹' B ∩ {ω | maxPartialSum X k ω ≤ a} :=
            fun hm ↦ h1 hm.2
          have hm2 : (maxPartialSum X k ω, partialSum X k ω) ∉ {p : ℝ × ℝ | p.1 ≤ a} := h1
          simp [H, hm1, hm2]
      have hH_meas : Measurable H :=
        (measurable_const.indicator
          ((measurableSet_Iic.preimage measurable_fst).preimage measurable_fst)).mul
          (measurable_const.indicator
            (hB.preimage ((measurable_snd.comp measurable_fst).add measurable_snd)))
      have hjoint_eq := hind_step.map_prod_eq_prod_map_map
        (hMk_f.prodMk hSk_meas).aemeasurable (hX_meas (k + 1) hk1_mem).aemeasurable
      rw [hlhs_int, ← lintegral_map hH_meas ((hMk_f.prodMk hSk_meas).prodMk
        (hX_meas (k + 1) hk1_mem)), hjoint_eq, lintegral_prod_symm _ hH_meas.aemeasurable]
      have hinner_z : ∀ z : ℝ,
          (∫⁻ p, H (p, z) ∂P.map fun ω ↦ (maxPartialSum X k ω, partialSum X k ω)) =
            ∫⁻ y, B.indicator (fun _ ↦ 1) (y + z)
              ∂((P.restrict {ω | maxPartialSum X k ω ≤ a}).map (partialSum X k)) := fun z ↦ by
        rw [lintegral_map (f := fun p : ℝ × ℝ ↦ H (p, z))
          (hH_meas.comp (measurable_id.prodMk measurable_const)) (hMk_f.prodMk hSk_meas),
          lintegral_map (f := fun y : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y + z))
            (measurable_const.indicator (hB.preimage (measurable_id.add measurable_const)))
            hSk_meas, ← lintegral_indicator hMk_meas]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : maxPartialSum X k ω ≤ a
        · have hm1 : (maxPartialSum X k ω, partialSum X k ω) ∈ {p : ℝ × ℝ | p.1 ≤ a} := hω
          have hm2 : ω ∈ {ω | maxPartialSum X k ω ≤ a} := hω
          simp [H, hm1, hm2]
        · have hm1 : (maxPartialSum X k ω, partialSum X k ω) ∉ {p : ℝ × ℝ | p.1 ≤ a} := hω
          have hm2 : ω ∉ {ω | maxPartialSum X k ω ≤ a} := hω
          simp [H, hm1, hm2]
      simp_rw [hinner_z]; rw [Measure.conv, Measure.map_apply measurable_add hB]
      let μprod := ((P.restrict {ω | maxPartialSum X k ω ≤ a}).map (partialSum X k)).prod
        (P.map (X (k + 1)))
      have hprod_ind := lintegral_indicator_const (hB.preimage measurable_add) (1 : ℝ≥0∞)
        (μ := μprod)
      rw [one_mul] at hprod_ind
      rw [← hprod_ind, lintegral_prod_symm _
        (measurable_const.indicator (hB.preimage measurable_add)).aemeasurable]; rfl
    have hrestrict_step :
        (P.restrict {ω | maxPartialSum X (k + 1) ω ≤ a}).map (partialSum X (k + 1)) =
          (((P.restrict {ω | maxPartialSum X k ω ≤ a}).map (partialSum X (k + 1)))).restrict
            (Set.Iic a) := by
      rw [Measure.restrict_map hS_succ_meas measurableSet_Iic, Measure.restrict_restrict
        (measurableSet_Iic.preimage hS_succ_meas), Set.inter_comm, ← hevent_split]
    obtain ⟨hq_meas, hq_int⟩ := measurable_and_integrable_discreteAbsorbedDensity a
      (fun j hj ↦ hf_meas j (hsub_k hj)) (fun j hj ↦ hf_nn j (hsub_k hj))
      (fun j hj ↦ hf_int j (hsub_k hj))
    have hq_nn := discreteAbsorbedDensity_nonneg a (fun j hj ↦ hf_nn j (hsub_k hj))
    rw [hrestrict_step, hconv_step, ih hk_le_n, (hlaw (k + 1) hk1_mem).map_eq, Measure.conv_comm,
      ProbabilityTheory.conv_withDensity_measure_eq
        (hf_meas (k + 1) hk1_mem).ennreal_ofReal.aemeasurable _,
      restrict_withDensity measurableSet_Iic, ← withDensity_indicator measurableSet_Iic]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_integrable_mul_sub_of_integrable_measurable
      (hf_meas (k + 1) hk1_mem) hq_meas (hf_int (k + 1) hk1_mem) hq_int] with x hx_int
    by_cases hx : x ≤ a
    · have hmem : x ∈ Set.Iic a := hx
      rw [Set.indicator_of_mem hmem, discreteAbsorbedDensity_succ_apply_of_one_le f a hk1 x,
        ite_eq_left hx, integral_Iic_discreteAbsorbedDensity_mul_eq]
      change (∫⁻ y, ENNReal.ofReal (f (k + 1) (x - y))
          ∂volume.withDensity (fun y ↦ ENNReal.ofReal (discreteAbsorbedDensity f a k y))) =
        ENNReal.ofReal (∫ y, discreteAbsorbedDensity f a k y * f (k + 1) (x - y))
      have hmf_y : Measurable fun y : ℝ ↦ ENNReal.ofReal (f (k + 1) (x - y)) :=
        ((hf_meas (k + 1) hk1_mem).comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul volume hq_meas.ennreal_ofReal hmf_y]
      have hx_int' : Integrable (fun y ↦ discreteAbsorbedDensity f a k y * f (k + 1) (x - y))
          volume := by simpa [mul_comm] using hx_int
      change (∫⁻ y, ENNReal.ofReal (discreteAbsorbedDensity f a k y) *
          ENNReal.ofReal (f (k + 1) (x - y)) ∂volume) = _
      rw [lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hq_nn y)).symm,
        ← ofReal_integral_eq_lintegral_ofReal hx_int'
          (ae_of_all _ fun y ↦ mul_nonneg (hq_nn y) (hf_nn (k + 1) hk1_mem (x - y)))]
    · have hnot : x ∉ Set.Iic a := hx
      rw [Set.indicator_of_notMem hnot, discreteAbsorbedDensity_succ_apply_of_one_le f a hk1 x,
        ite_eq_right hx, ENNReal.ofReal_zero]

/-- Integral formula $P(M_n \le a) = \int_{(-\infty, a]} q_n(x)\,dx$ ($n \ge 1$, $a \ge 0$). -/
theorem discreteSurvivalProb_eq_integral_discreteAbsorbedDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hind : iIndepFun (fun k : Finset.Icc 1 n ↦ X k) P)
    (hf_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (f k))
    (hf_nn : ∀ k ∈ Finset.Icc 1 n, ∀ x, 0 ≤ f k x)
    (hlaw : ∀ k ∈ Finset.Icc 1 n,
      HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f k x)) P)
    {a : ℝ} (ha : 0 ≤ a) :
    discreteSurvivalProb P X n a = ∫ x in Set.Iic a, discreteAbsorbedDensity f a n x := by
  have hf_int : ∀ j ∈ Finset.Icc 1 n, Integrable (f j) volume := fun j hj ↦
    integrable_of_hasLaw_withDensity_ofReal (hf_meas j hj) (hf_nn j hj) (hlaw j hj)
  have hmap := map_restrict_maxPartialSum_le_eq_withDensity
    hX_meas hind hf_meas hf_nn hlaw ha hn le_rfl
  have huniv : ((P.restrict {ω | maxPartialSum X n ω ≤ a}).map (partialSum X n)) Set.univ =
      P {ω | maxPartialSum X n ω ≤ a} := by
    rw [Measure.map_apply (measurable_partialSum hX_meas) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
  have hq_nn := discreteAbsorbedDensity_nonneg a hf_nn
  have hrhs : (volume.withDensity fun x ↦ ENNReal.ofReal (discreteAbsorbedDensity f a n x))
      Set.univ = ENNReal.ofReal (∫ x in Set.Iic a, discreteAbsorbedDensity f a n x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_discreteAbsorbedDensity hf_meas hf_nn hf_int a) (ae_of_all _ hq_nn)]
    exact congrArg ENNReal.ofReal (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      discreteAbsorbedDensity_eq_zero_of_gt f (not_le.mp hx) n).symm
  rw [discreteSurvivalProb_def, measureReal_def, ← huniv, hmap, hrhs,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hq_nn x)]

/-- Open-endpoint integral formula $P(M_n \le a) = \int_{(-\infty, a)} q_n(x)\,dx$
($n \ge 1$, $a \ge 0$). -/
theorem discreteSurvivalProb_eq_integral_Iio_discreteAbsorbedDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℕ → ℝ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hind : iIndepFun (fun k : Finset.Icc 1 n ↦ X k) P)
    (hf_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (f k))
    (hf_nn : ∀ k ∈ Finset.Icc 1 n, ∀ x, 0 ≤ f k x)
    (hlaw : ∀ k ∈ Finset.Icc 1 n,
      HasLaw (X k) (volume.withDensity fun x ↦ ENNReal.ofReal (f k x)) P)
    {a : ℝ} (ha : 0 ≤ a) :
    discreteSurvivalProb P X n a = ∫ x in Set.Iio a, discreteAbsorbedDensity f a n x := by
  rw [discreteSurvivalProb_eq_integral_discreteAbsorbedDensity
    hn hX_meas hind hf_meas hf_nn hlaw ha, integral_Iic_eq_integral_Iio]

/-! #### Finite-step continuity and positive boundary value for standard Gaussian increments -/

/-- Standard Gaussian increment density family $k \mapsto \mathrm{gaussianPDFReal}\;0\;1$. -/
noncomputable def stdGaussianIncrementDensity : ℕ → ℝ → ℝ := fun _ ↦ gaussianPDFReal 0 1

/-- Unfolding formula for `stdGaussianIncrementDensity`. -/
@[simp, grind =]
theorem stdGaussianIncrementDensity_apply (k : ℕ) (x : ℝ) :
    stdGaussianIncrementDensity k x = gaussianPDFReal 0 1 x := rfl

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  have hsqrt_ge : (1 : ℝ) ≤ √(2 * Real.pi) := by
    simpa using Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)
  simpa using mul_le_mul (inv_le_one_of_one_le₀ hsqrt_ge) hexp (Real.exp_pos _).le zero_le_one

private lemma cont_phi : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (⊤ : WithTop ℕ∞))).continuous

private lemma stdGaussianAbsorbed_props (a : ℝ) (k : ℕ) :
    Measurable (discreteAbsorbedDensity stdGaussianIncrementDensity a k) ∧
      Integrable (discreteAbsorbedDensity stdGaussianIncrementDensity a k) volume ∧
      ∀ y, 0 ≤ discreteAbsorbedDensity stdGaussianIncrementDensity a k y :=
  ⟨(measurable_and_integrable_discreteAbsorbedDensity a (fun _ _ ↦ cont_phi.measurable)
      (fun _ _ ↦ gaussianPDFReal_nonneg 0 1) (fun _ _ ↦ integrable_gaussianPDFReal 0 1)).1,
    (measurable_and_integrable_discreteAbsorbedDensity a (fun _ _ ↦ cont_phi.measurable)
      (fun _ _ ↦ gaussianPDFReal_nonneg 0 1) (fun _ _ ↦ integrable_gaussianPDFReal 0 1)).2,
    discreteAbsorbedDensity_nonneg a fun _ _ ↦ gaussianPDFReal_nonneg 0 1⟩

/-- Continuity of `discreteAbsorbedDensity` on $(-\infty, a]$ for standard Gaussian increments. -/
theorem continuousOn_discreteAbsorbedDensity_gaussian (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (discreteAbsorbedDensity stdGaussianIncrementDensity a n) (Set.Iic a) := by
  rcases n with _ | _ | k
  · omega
  · exact cont_phi.continuousOn.congr fun x hx ↦ by
      simp [discreteAbsorbedDensity, Set.indicator_of_mem hx]
  · obtain ⟨hq_meas, hq_int, hq_nn⟩ := stdGaussianAbsorbed_props a (k + 1)
    have hg_cont : Continuous fun x ↦ ∫ y in Set.Iic a,
        discreteAbsorbedDensity stdGaussianIncrementDensity a (k + 1) y *
          gaussianPDFReal 0 1 (x - y) := by
      refine continuous_of_dominated
        (bound := discreteAbsorbedDensity stdGaussianIncrementDensity a (k + 1))
        (fun _ ↦ (hq_meas.mul (cont_phi.measurable.comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ ?_) hq_int.integrableOn
        (ae_of_all _ fun _ ↦ continuous_const.mul
          (cont_phi.comp (continuous_id.sub continuous_const)))
      rw [Real.norm_of_nonneg (mul_nonneg (hq_nn y) (gaussianPDFReal_nonneg 0 1 (x - y)))]
      exact mul_le_of_le_one_right (hq_nn y) (gaussianPDFReal_zero_one_le_one (x - y))
    refine hg_cont.continuousOn.congr fun x hx ↦ ?_
    rw [discreteAbsorbedDensity_succ_of_one_le _ a (Nat.succ_pos k), Set.indicator_of_mem hx]; rfl

/-- Strict positivity $q_n(x) > 0$ on $(-\infty, a]$ for standard Gaussian increments
($n \ge 1$). -/
theorem discreteAbsorbedDensity_gaussian_pos_on_Iic (a : ℝ) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x ≤ a →
      0 < discreteAbsorbedDensity stdGaussianIncrementDensity a n x := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
    intro x hx; have hmem : x ∈ Set.Iic a := hx
    rw [discreteAbsorbedDensity_one, Set.indicator_of_mem hmem, stdGaussianIncrementDensity_apply]
    exact gaussianPDFReal_pos 0 1 x one_ne_zero
  | succ k hk1 ih =>
    intro x hx; have hmem : x ∈ Set.Iic a := hx
    rw [discreteAbsorbedDensity_succ_of_one_le _ a hk1, Set.indicator_of_mem hmem]
    have hq_cont := continuousOn_discreteAbsorbedDensity_gaussian a hk1
    obtain ⟨hq_meas, hq_int, hq_nn⟩ := stdGaussianAbsorbed_props a k
    let h : ℝ → ℝ := fun y ↦
      discreteAbsorbedDensity stdGaussianIncrementDensity a k y * gaussianPDFReal 0 1 (x - y)
    have hh_int : IntegrableOn h (Set.Iic a) volume := by
      refine hq_int.integrableOn.mono' ((hq_meas.mul (cont_phi.measurable.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hq_nn y) (gaussianPDFReal_nonneg 0 1 (x - y)))]
      exact mul_le_of_le_one_right (hq_nn y) (gaussianPDFReal_zero_one_le_one (x - y))
    change 0 < ∫ y in Set.Iic a, h y
    rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun y ↦ mul_nonneg (hq_nn y) (gaussianPDFReal_nonneg 0 1 (x - y))) hh_int,
      Measure.restrict_apply' measurableSet_Iic]
    have hcont_Iio : ContinuousOn h (Set.Iio a) :=
      (hq_cont.mono Set.Iio_subset_Iic_self).mul
        (cont_phi.comp (continuous_const.sub continuous_id)).continuousOn
    have hy0_lt : a - 1 < a := by linarith
    exact ((hcont_Iio.isOpen_inter_preimage isOpen_Iio isOpen_compl_singleton).measure_pos volume
      ⟨a - 1, hy0_lt, (mul_pos (ih hy0_lt.le)
        (gaussianPDFReal_pos 0 1 (x - (a - 1)) one_ne_zero)).ne'⟩).trans_le
      (measure_mono fun _ hy ↦ ⟨hy.2, hy.1.le⟩)

/-- At every finite step $n \ge 1$, $q_n(a) > 0$ for standard Gaussian increments. -/
theorem discreteAbsorbedDensity_gaussian_at_threshold_pos (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < discreteAbsorbedDensity stdGaussianIncrementDensity a n a :=
  discreteAbsorbedDensity_gaussian_pos_on_Iic a hn le_rfl

/-- Left-hand boundary continuity $\lim_{x \uparrow a} q_n(x) = q_n(a)$ ($n \ge 1$). -/
theorem tendsto_nhdsLT_discreteAbsorbedDensity_gaussian (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (discreteAbsorbedDensity stdGaussianIncrementDensity a n) (𝓝[<] a)
      (𝓝 (discreteAbsorbedDensity stdGaussianIncrementDensity a n a)) :=
  (continuousOn_discreteAbsorbedDensity_gaussian a hn a le_rfl).mono_left
    (nhdsWithin_mono a Set.Iio_subset_Iic_self)

/-- For standard Gaussian increments at any finite step $n \ge 1$ and threshold $a \in \mathbb{R}$,
$\lim_{x \uparrow a} q_n(x)$ exists and is strictly positive, contrasting with $p(a, t) = 0$. -/
theorem exists_pos_tendsto_nhdsLT_discreteAbsorbedDensity_gaussian (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (discreteAbsorbedDensity stdGaussianIncrementDensity a n) (𝓝[<] a) (𝓝 c) :=
  ⟨discreteAbsorbedDensity stdGaussianIncrementDensity a n a,
    discreteAbsorbedDensity_gaussian_at_threshold_pos a hn,
    tendsto_nhdsLT_discreteAbsorbedDensity_gaussian a hn⟩

end Papers.arxiv_2610_15935
