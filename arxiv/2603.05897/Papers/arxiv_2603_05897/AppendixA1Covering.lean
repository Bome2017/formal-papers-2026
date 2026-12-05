module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.EuclideanBallCovering
public import PaperLib.Probability.EmpiricalProcess.EuclideanBallVC
public import PaperLib.Statistics.Nonparametric.NearestNeighborConcentration
public import Papers.arxiv_2603_05897.Defs

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.EmpiricalProcess.VCRelativeDeviation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A.1: VC Covering Numbers, Bernstein's Inequality, and Uniform Ball Deviation

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Appendix A.1 foundational statements (`main.tex:795-850`) from Petr Zamolodtchikov's preprint
*A Minimax Theory of Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`),
together with formal genuine-carrier refutations and sharp repairs for the printed discrepancies:

1. **Proposition `\label{prop.covering.number}` (`main.tex:795-808`)**: exact VC dimension $d + 1$
   of positive-radius closed Euclidean balls (`prop_covering_number_vcDim`), the
   $O(\varepsilon^{-2d})$ $L^1(Q)$ Haussler covering number bound (`prop_covering_number_l1`), and
   the refutation of the printed claim that the VC dimension equals $2d + 1$
   (`counterexample_vc_dim_two_d_plus_one`).
2. **Lemma [Bernstein's Inequality] (`\label{eq.Bernstein}`, `main.tex:810-817`)**: centered
   Bernstein inequality with denominator $2\sigma^2 + 2Ct/3$ (`bernstein_inequality_centered`),
   repaired uncentered Bernstein inequality with denominator $2\sigma^2 + 4Ct/3$ under
   $|X_i| \le C$ (`bernstein_inequality_uncentered`), and an explicit i.i.d. Bernoulli($1/40$)
   counterexample refuting the printed uncentered bound with $2Ct/3$
   (`counterexample_bernstein_uncentered`).
3. **Proposition `\label{prop.Bernstein.general}` (`main.tex:827-850`)**: uniform relative
   deviation lower and upper bounds over positive-radius Euclidean closed balls
   (`prop_Bernstein_general_lower`, `prop_Bernstein_general_upper`), plus quantile-ball
   specializations (`prop_Bernstein_general_quantile_lower`,
   `prop_Bernstein_general_quantile_upper`).

## Main declarations

* `Papers.«arxiv-2603.05897».prop_covering_number_vcDim`,
  `Papers.«arxiv-2603.05897».prop_covering_number_vcDim_le_two_mul_add_one`,
  `Papers.«arxiv-2603.05897».prop_covering_number_l1`,
  `Papers.«arxiv-2603.05897».counterexample_vc_dim_two_d_plus_one`
* `Papers.«arxiv-2603.05897».bernstein_inequality_centered`,
  `Papers.«arxiv-2603.05897».bernstein_inequality_uncentered`,
  `Papers.«arxiv-2603.05897».counterexample_bernstein_uncentered`
* `Papers.«arxiv-2603.05897».prop_Bernstein_general_lower`,
  `Papers.«arxiv-2603.05897».prop_Bernstein_general_upper`,
  `Papers.«arxiv-2603.05897».prop_Bernstein_general_quantile_lower`,
  `Papers.«arxiv-2603.05897».prop_Bernstein_general_quantile_upper`

## Source correspondence

From `main.tex` (`\label{app.prelim}`):
* `\label{prop.covering.number}` (`main.tex:795-808`)
* `\label{eq.Bernstein}` (`main.tex:810-817`)
* `\label{prop.Bernstein.general}` (`main.tex:827-850`)

## Source notes

* `\label{prop.covering.number}` (`main.tex:797`): claims the VC dimension of $\mathcal{B}$ on
  $\mathbb{R}^d$ is $2d + 1$; the exact VC dimension is $d + 1$
  (`hasVCDimLe_closedBallFamily_euclideanSpace_iff`), so no set of size $2d + 1$ is shattered
  when $d \ge 1$.
* `\label{eq.Bernstein}` (`main.tex:811`): assumes only $|X_i| \le C$ rather than
  $|X_i - \mu| \le C$, which gives $|X_i - \mu| \le 2C$ and requires $4Ct/3$ instead of $2Ct/3$
  in the denominator.
* `\label{prop.Bernstein.general}` (`main.tex:827-929`): the printed proof applies a fixed-net
  union bound to a sample-dependent empirical $L^1(\mathbb{P}_n)$ net (`main.tex:872-875`) and
  has a `< 2(1+\lambda)` typo at line 926; VC symmetrization (`VCRelativeDeviation`) gives the
  uniform relative deviation bounds under explicit VC-symmetrization sample-size hypotheses proved
  below.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_05897

/-! ### 1. VC Dimension and $L^1(Q)$ Covering Numbers of Euclidean Closed Balls -/

section CoveringNumber

/-- **Proposition `\label{prop.covering.number}` (`main.tex:795-808`), VC dimension**:
for every $d \ge 1$, the family `closedBallFamily (EuclideanSpace ℝ (Fin d))` of positive-radius
closed balls in $\mathbb{R}^d$ has exact Vapnik–Chervonenkis dimension $d + 1$: it satisfies
`HasVCDimLe _ (d + 1)` and fails `HasVCDimLe _ d`. -/
theorem prop_covering_number_vcDim {d : ℕ} (hd : 1 ≤ d) :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) (d + 1) ∧
      ¬ HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) d := by
  rw [hasVCDimLe_closedBallFamily_euclideanSpace_iff hd,
    hasVCDimLe_closedBallFamily_euclideanSpace_iff hd]
  omega

/-- Because the exact VC dimension of `closedBallFamily (EuclideanSpace ℝ (Fin d))` is $d + 1$,
it satisfies the weaker bound `HasVCDimLe _ (2 * d + 1)` used to derive the $O(\varepsilon^{-2d})$
covering number exponent. -/
theorem prop_covering_number_vcDim_le_two_mul_add_one {d : ℕ} (hd : 1 ≤ d) :
    HasVCDimLe (closedBallFamily (EuclideanSpace ℝ (Fin d))) (2 * d + 1) :=
  (prop_covering_number_vcDim hd).1.mono_dim (by omega)

/-- **Proposition `\label{prop.covering.number}` (`main.tex:795-808`), $L^1(Q)$ covering bound**:
for every $d \ge 1$, every Borel probability measure $Q$ on `EuclideanSpace ℝ (Fin d)`, and every
$\varepsilon \in (0, 1]$, there exists a finite $\varepsilon$-cover
$\mathcal{N} \subseteq \mathcal{B}_d$ in `l1RealDist Q` with
$|\mathcal{N}| \le e (2d + 1) (4e)^{2d + 1} \varepsilon^{-2d}$. -/
theorem prop_covering_number_l1 {d : ℕ} (hd : 1 ≤ d)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ 𝒩 : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒩 : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ closedBallFamily (EuclideanSpace ℝ (Fin d)) ∧
      (𝒩.card : ℝ) ≤
        Real.exp 1 * (2 * d + 1) * (4 * Real.exp 1) ^ (2 * d + 1) * (ε⁻¹) ^ (2 * d) ∧
      ∀ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), ∃ B' ∈ 𝒩, l1RealDist Q B B' ≤ ε :=
  exists_l1RealDist_cover_closedBallFamily_euclideanSpace_two_mul hd Q hε0 hε1

/-- **Refutation of the printed VC dimension claim (`main.tex:797`)**: the paper states that the
VC dimension of positive-radius closed Euclidean balls in $\mathbb{R}^d$ is $2d + 1$. In fact,
for every $d \ge 1$, since $d + 2 \le 2d + 1$ and the true VC dimension is $d + 1$, no
$(2d + 1)$-element subset $S \subseteq \mathbb{R}^d$ is shattered by `closedBallFamily`, and for
$d = 1$ the explicit $3$-point collinear set $\{0, e_0, 2 e_0\}$ is not shattered. -/
theorem counterexample_vc_dim_two_d_plus_one :
    (∀ (d : ℕ), 1 ≤ d → ∀ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = 2 * d + 1 →
      ¬ ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin d)))
        (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
     ({0, e₀, (2 : ℝ) • e₀} : Finset (EuclideanSpace ℝ (Fin 1))).card = 2 * 1 + 1 ∧
     ¬ ShattersSet (closedBallFamily (EuclideanSpace ℝ (Fin 1)))
       ({0, e₀, (2 : ℝ) • e₀} : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine ⟨fun d hd S hcard ↦ ?_, ?_⟩
  · exact (hasVCDimLe_iff_forall_card_gt.mp (prop_covering_number_vcDim hd).1) S (by omega)
  · intro e₀
    have hneq : ∀ a b : ℝ, a ≠ b → a • e₀ ≠ b • e₀ := fun a b hab h ↦
      hab (by simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)
    have h01 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e₀ := by simpa using hneq 0 1 (by norm_num)
    have h02 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ (2 : ℝ) • e₀ := by
      simpa using hneq 0 2 (by norm_num)
    have h12 : e₀ ≠ (2 : ℝ) • e₀ := by simpa using hneq 1 2 (by norm_num)
    have hcard : ({0, e₀, (2 : ℝ) • e₀} : Finset (EuclideanSpace ℝ (Fin 1))).card = 2 * 1 + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    exact ⟨hcard, by simpa [Finset.coe_insert, Finset.coe_singleton] using
      not_shattersSet_closedBallFamily_one_dim_triple⟩

end CoveringNumber

/-! ### 2. Bernstein's Inequality: Centered Form, Sharp Uncentered Repair, and Counterexample -/

section BernsteinInequality

/-- **Centered Bernstein's inequality** (`\label{eq.Bernstein}`, `main.tex:810-817`): for mutually
independent random variables $X_0, \dots, X_{n-1}$ ($n \ge 1$) with $|X_i - \mathbb{E}[X_i]| \le C$
a.e. ($C > 0$) and $\mathbb{E}[(X_i - \mathbb{E}[X_i])^2] \le \sigma^2$ ($\sigma > 0$), for
every $t \ge 0$,
$\mathbb{P}\{|\frac{1}{n}\sum_i X_i - \frac{1}{n}\sum_i \mathbb{E}[X_i]| \ge t\}
  \le 2 \exp(-n t^2 / (2\sigma^2 + 2 C t / 3))$. -/
theorem bernstein_inequality_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i : Fin n, AEMeasurable (X i) μ)
    {C σ t : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ C)
    (hvar : ∀ i : Fin n, ∫ ω, (X i ω - μ[X i]) ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - (n : ℝ)⁻¹ * (∑ i : Fin n, μ[X i])|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3)) := by
  have _hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let shift : Fin n → ℝ → ℝ := fun i x ↦ x - μ[X i]
  let Y : Fin n → Ω → ℝ := fun i ω ↦ shift i (X i ω)
  have hY_indep : iIndepFun Y μ := h_indep.comp shift fun _ ↦ measurable_id.sub_const _
  have hY_meas : ∀ i : Fin n, AEMeasurable (Y i) μ := fun i ↦ (hX i).sub_const _
  have hY_L2 : ∀ i : Fin n, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable C (by simpa [Y, shift] using hbound i)
  have hX_int : ∀ i : Fin n, Integrable (X i) μ := fun i ↦
    (((hY_L2 i).integrable one_le_two).add (integrable_const (μ[X i]))).congr
      (ae_of_all _ fun ω ↦ by simp [Y, shift])
  have hY_mean : ∀ i : Fin n, μ[Y i] = 0 := fun i ↦ by
    change ∫ ω, (X i ω - μ[X i]) ∂μ = 0
    rw [integral_sub (hX_int i) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hset :
      {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - (n : ℝ)⁻¹ * (∑ i : Fin n, μ[X i])|} =
        {ω | (n : ℝ) * t ≤ |∑ i : Fin n, Y i ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hdiff : (n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - (n : ℝ)⁻¹ * (∑ i : Fin n, μ[X i]) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
      simp only [Y, shift, Finset.sum_sub_distrib]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀ hn_pos,
      mul_comm t (n : ℝ)]
  rw [hset]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans (by simp)
  · set v : ℝ := ∑ i : Fin n, ∫ ω, Y i ω ^ 2 ∂μ
    have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    rcases hv_nn.eq_or_lt with hv0 | hv_pos
    · have hzero1 := hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i _ ↦ hY_L2 i) hv0.symm (mul_pos hn_pos ht_pos)
      have hneg_indep : iIndepFun (fun i ω ↦ -Y i ω) μ :=
        hY_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have hzero2 := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i _ ↦ (hY_L2 i).neg) (by simpa [neg_sq] using hv0.symm) (mul_pos hn_pos ht_pos)
      simp only [Finset.sum_neg_distrib] at hzero2
      have hsub_abs : {ω | (n : ℝ) * t ≤ |∑ i : Fin n, Y i ω|} ⊆
          {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ∪
            {ω | (n : ℝ) * t ≤ -∑ i : Fin n, Y i ω} := fun ω hω ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
        rcases le_or_gt 0 (∑ i : Fin n, Y i ω) with hs | hs
        · exact Or.inl (by rwa [abs_of_nonneg hs] at hω)
        · exact Or.inr (by rwa [abs_of_neg hs] at hω)
      have hle : μ.real {ω | (n : ℝ) * t ≤ |∑ i : Fin n, Y i ω|} ≤ 0 :=
        ((measureReal_mono hsub_abs (measure_ne_top _ _)).trans
          (measureReal_union_le _ _)).trans (by rw [hzero1, hzero2, add_zero])
      exact hle.trans (by positivity)
    · have hben := hY_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
        (fun i _ ↦ hY_meas i) (fun i _ ↦ hY_mean i) (fun i _ ↦ hbound i) hC hv_pos
        (mul_nonneg hn_pos.le ht)
      have hexp := exp_neg_bennettRate_le_exp_neg_bernstein hC hv_pos (mul_nonneg hn_pos.le ht)
      have hv_le : v ≤ (n : ℝ) * σ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hvar i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      have hden_pos : 0 < 2 * (v + C * ((n : ℝ) * t) / 3) := by positivity
      have hrate_le : -((n : ℝ) * t) ^ 2 / (2 * (v + C * ((n : ℝ) * t) / 3)) ≤
          -(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3) := by
        have hd1 : 2 * ((n : ℝ) * σ ^ 2 + C * ((n : ℝ) * t) / 3) ≠ 0 := by positivity
        have hd2 : 2 * σ ^ 2 + 2 * C * t / 3 ≠ 0 := by positivity
        rw [show -(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3) =
          -((n : ℝ) * t) ^ 2 / (2 * ((n : ℝ) * σ ^ 2 + C * ((n : ℝ) * t) / 3)) by
            field_simp [hn_pos.ne', hd1, hd2]]
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by gcongr)
      exact hben.trans ((mul_le_mul_of_nonneg_left hexp zero_le_two).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_le) zero_le_two))

/-- **Repaired uncentered Bernstein's inequality** (`\label{eq.Bernstein}`, `main.tex:810-817`):
when only $|X_i| \le C$ a.e. ($C > 0$) is assumed, centering gives $|X_i - \mathbb{E}[X_i]| \le 2C$
a.e., yielding denominator $2\sigma^2 + 4 C t / 3$ in place of $2\sigma^2 + 2 C t / 3$. -/
theorem bernstein_inequality_uncentered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i : Fin n, AEMeasurable (X i) μ)
    {C σ t : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂μ, |X i ω| ≤ C)
    (hvar : ∀ i : Fin n, ∫ ω, (X i ω - μ[X i]) ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - (n : ℝ)⁻¹ * (∑ i : Fin n, μ[X i])|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + 4 * C * t / 3)) := by
  have _hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hbound_c : ∀ i : Fin n, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ 2 * C := fun i ↦ by
    have hInt := (MemLp.of_bound (hX i).aestronglyMeasurable C
      (by simpa using hbound i)).integrable one_le_two
    have hmean_abs : |μ[X i]| ≤ C := by
      calc |∫ ω, X i ω ∂μ| ≤ ∫ ω, |X i ω| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (X i)
        _ ≤ ∫ _, C ∂μ := integral_mono_ae hInt.abs (integrable_const C) (hbound i)
        _ = C := by simp
    filter_upwards [hbound i] with ω hω
    calc |X i ω - μ[X i]| ≤ |X i ω| + |μ[X i]| := abs_sub _ _
      _ ≤ C + C := add_le_add hω hmean_abs
      _ = 2 * C := by ring
  simpa [show 2 * (2 * C) * t / 3 = 4 * C * t / 3 by ring] using
    bernstein_inequality_centered hn h_indep hX (by positivity : 0 < 2 * C) hσ ht hbound_c hvar

private lemma isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' true MeasurableSet.univ, Measure.dirac_apply' false MeasurableSet.univ]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]; norm_num

private lemma bernoulli_pmf_eval_integral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    let μ₀ : Measure Bool :=
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
    ∫ b, f b ∂μ₀ = p * f true + (1 - p) * f false := by
  intro μ₀
  have _hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_bernoulliBool hp0 hp1
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have htrue : μ₀.real {true} = p := by
    rw [measureReal_def]; simp [μ₀, Measure.dirac_apply', hp0]
  have hfalse : μ₀.real {false} = 1 - p := by
    rw [measureReal_def]; simp [μ₀, Measure.dirac_apply', sub_nonneg.mpr hp1]
  rw [htrue, hfalse, smul_eq_mul, smul_eq_mul]

private lemma bernoulli_pm_counterexample_prob (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk_gt : p < (k : ℝ) / (n : ℝ)) :
    let μ₀ : Measure Bool :=
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
    let μ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ μ₀
    let X : Fin n → (Fin n → Bool) → ℝ := fun i ω ↦ if ω i then (-1 : ℝ) else 1
    let m : ℝ := 1 - 2 * p
    let t : ℝ := 2 * ((k : ℝ) / (n : ℝ) - p)
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i : Fin n, Measurable (X i)) ∧
    (∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) ∧
    (∀ i : Fin n, ∀ ω : Fin n → Bool, |X i ω| ≤ 1) ∧ (∀ i : Fin n, μ[X i] = m) ∧
    (∀ i : Fin n, ∫ ω, (X i ω - m) ^ 2 ∂μ = 4 * p * (1 - p)) ∧
    (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) ≤
      μ.real {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - m|} := by
  intro μ₀ μ X m t
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_bernoulliBool hp0 hp1
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let g : Bool → ℝ := fun b ↦ if b then (-1 : ℝ) else 1
  have hg_meas : Measurable g := measurable_from_top
  have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦ hg_meas.comp (measurable_pi_apply i)
  have hX_indep : iIndepFun X μ := iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
  have hX_ident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ := fun i j ↦ by
    have hlaw : ∀ idx : Fin n, HasLaw (X idx) (μ₀.map g) μ := fun idx ↦
      ⟨(hX_meas idx).aemeasurable, by
        change μ.map (g ∘ Function.eval idx) = μ₀.map g
        rw [← Measure.map_map hg_meas (measurable_pi_apply idx),
          (measurePreserving_eval (fun _ : Fin n ↦ μ₀) idx).map_eq]⟩
    exact (hlaw i).identDistrib (hlaw j)
  have hX_bound : ∀ i : Fin n, ∀ ω : Fin n → Bool, |X i ω| ≤ 1 := fun i ω ↦ by
    dsimp [X]; cases ω i <;> norm_num
  have hX_mean : ∀ i : Fin n, μ[X i] = m := fun i ↦ by
    change ∫ ω : Fin n → Bool, g (ω i) ∂Measure.pi (fun _ : Fin n ↦ μ₀) = m
    rw [integral_comp_eval hg_meas.aestronglyMeasurable, bernoulli_pmf_eval_integral hp0 hp1 g]
    dsimp [g, m]; ring
  have hX_var : ∀ i : Fin n, ∫ ω, (X i ω - m) ^ 2 ∂μ = 4 * p * (1 - p) := fun i ↦ by
    let hfun : Bool → ℝ := fun b ↦ (g b - m) ^ 2
    change ∫ ω : Fin n → Bool, hfun (ω i) ∂Measure.pi (fun _ : Fin n ↦ μ₀) = 4 * p * (1 - p)
    rw [integral_comp_eval (measurable_from_top.aestronglyMeasurable),
      bernoulli_pmf_eval_integral hp0 hp1 hfun]
    dsimp [hfun, g, m]; ring
  let T : (Fin n → Bool) → Finset (Fin n) := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  let F : (Fin n → Bool) → Finset (Fin n) := fun ω ↦ Finset.univ.filter fun i ↦ ¬(ω i = true)
  let E : Finset (Fin n → Bool) := Finset.univ.filter fun ω ↦ (T ω).card = k
  have hF_card : ∀ ω ∈ E, (F ω).card = n - k := fun ω hω ↦ by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ ω i = true)
    have hT : (T ω).card = k := (Finset.mem_filter.mp hω).2
    change (T ω).card + (F ω).card = (Finset.univ : Finset (Fin n)).card at hsum
    rw [hT, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hE_sub : (E : Set (Fin n → Bool)) ⊆
      {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - m|} := by
    intro ω hω
    have hT_c : (T ω).card = k := (Finset.mem_filter.mp hω).2
    have hF_c := hF_card ω hω
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ ω i = true) (fun i ↦ X i ω)
    have hT_s : ∑ i ∈ T ω, X i ω = -(k : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℝ)) fun i hi ↦ by
        simp [X, (Finset.mem_filter.mp hi).2]]
      simp [Finset.sum_const, hT_c]
    have hF_s : ∑ i ∈ F ω, X i ω = ((n - k : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
        simp [X, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]]
      simp [Finset.sum_const, hF_c]
    have hsum_X : ∑ i : Fin n, X i ω = (n : ℝ) - 2 * (k : ℝ) := by
      change ∑ i ∈ T ω, X i ω + ∑ i ∈ F ω, X i ω = _ at hsplit
      have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
      linarith
    simp only [Set.mem_ofPred_eq]
    rw [hsum_X, show (n : ℝ)⁻¹ * ((n : ℝ) - 2 * (k : ℝ)) - m = -t by
      dsimp [m, t]; field_simp [hn_pos.ne']; ring,
      abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hk_gt.le))]
  have hE_card : E.card = Nat.choose n k := by
    have hbij : E.card = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun ω _ ↦ T ω)
        (fun ω hω ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩)
        (fun ω₁ _ ω₂ _ heq ↦ ?_) (fun s hs ↦ ?_)
      · funext i
        have hi : (ω₁ i = true) ↔ (ω₂ i = true) := by
          simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using
            congrArg (i ∈ ·) heq
        cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp_all
      · have hfilt : T (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [T]
        refine ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfilt⟩
        rw [hfilt]; exact (Finset.mem_powersetCard.mp hs).2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hμ_sing : ∀ ω ∈ E, μ {ω} = ENNReal.ofReal (p ^ k * (1 - p) ^ (n - k)) := fun ω hω ↦ by
    rw [Measure.pi_singleton]
    have hT_c : (T ω).card = k := (Finset.mem_filter.mp hω).2
    have hF_c := hF_card ω hω
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ ω i = true) (fun i ↦ μ₀ {ω i})
    have hμT : μ₀ {true} = ENNReal.ofReal p := by simp [μ₀, Measure.dirac_apply']
    have hμF : μ₀ {false} = ENNReal.ofReal (1 - p) := by simp [μ₀, Measure.dirac_apply']
    have hprodT : ∏ i ∈ T ω, μ₀ {ω i} = ENNReal.ofReal (p ^ k) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hμT],
        Finset.prod_const, hT_c, ← ENNReal.ofReal_pow hp0]
    have hprodF : ∏ i ∈ F ω, μ₀ {ω i} = ENNReal.ofReal ((1 - p) ^ (n - k)) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by
          rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2, hμF],
        Finset.prod_const, hF_c, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
    change (∏ i ∈ T ω, μ₀ {ω i}) * (∏ i ∈ F ω, μ₀ {ω i}) = _ at hsplit
    rw [← hsplit, hprodT, hprodF, ← ENNReal.ofReal_mul (pow_nonneg hp0 k)]
  have hE_prob : μ.real (E : Set (Fin n → Bool)) =
      (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
    rw [measureReal_def, ← MeasureTheory.sum_measure_singleton (s := E),
      Finset.sum_congr rfl hμ_sing, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hp0 k)
        (pow_nonneg (sub_nonneg.mpr hp1) (n - k))), hE_card]
  exact ⟨hμ_prob, hX_indep, hX_meas, hX_ident, hX_bound, hX_mean, hX_var,
    hE_prob ▸ measureReal_mono hE_sub (measure_ne_top μ _)⟩

private lemma choose_190_30_eq :
    Nat.choose 190 30 = 77405802643571600718957891460937931 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 190 30
  rw [Nat.descFactorial_eq_prod_range] at h
  have hprod : (∏ i ∈ Finset.range 30, (190 - i)) =
      Nat.factorial 30 * 77405802643571600718957891460937931 := by decide
  rw [hprod] at h; exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 30) h.symm

/-- **Formal counterexample to the printed uncentered Bernstein inequality**
(`\label{eq.Bernstein}`, `main.tex:811`): assuming only $|X_i| \le C = 1$ (without centering
$|X_i - \mu| \le C$), the bound $2 \exp(-n t^2 / (2\sigma^2 + 2 C t / 3))$ can be strictly
violated for i.i.d. variables. On $\Omega = \mathrm{Fin}\,190 \to \mathrm{Bool}$ with i.i.d.
$\mathrm{Bernoulli}(1/40)$ coordinates and $X_i(\omega) = (-1)^{\mathbf{1}[\omega_i =
\mathrm{true}]}$, we have $|X_i| \le 1$, $\mu = 19/20$, $\sigma^2 = 39/400$, and at
$t = 2(30/190 - 1/40) = 101/380$, the binomial point mass at $k = 30$ exceeds
$2 \exp(-190 t^2 / (2\sigma^2 + 2 t / 3))$. -/
theorem counterexample_bernstein_uncentered :
    ∃ (n : ℕ) (_ : 1 ≤ n) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : Fin n → Ω → ℝ) (C σ m t : ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i : Fin n, Measurable (X i)) ∧
      (∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) ∧ 0 < C ∧ 0 < σ ∧ 0 < t ∧
      (∀ i : Fin n, ∀ ω : Ω, |X i ω| ≤ C) ∧ (∀ i : Fin n, μ[X i] = m) ∧
      (∀ i : Fin n, ∫ ω, (X i ω - m) ^ 2 ∂μ = σ ^ 2) ∧
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3)) <
        μ.real {ω | t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - m|} := by
  let p : ℝ := 1 / 40; let C : ℝ := 1; let σ : ℝ := √(4 * p * (1 - p))
  let m : ℝ := 1 - 2 * p; let t : ℝ := 2 * ((30 : ℝ) / (190 : ℝ) - p)
  obtain ⟨hμ_prob, hX_indep, hX_meas, hX_ident, hX_bound, hX_mean, hX_var, h_prob⟩ :=
    bernoulli_pm_counterexample_prob 190 30 (by decide) (by decide) (p := p) (by norm_num [p])
      (by norm_num [p]) (by norm_num [p])
  have hσ_sq : σ ^ 2 = 4 * p * (1 - p) := Real.sq_sqrt (by norm_num [p])
  have h_num : 2 * Real.exp (-(190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3)) <
      (Nat.choose 190 30 : ℝ) * (p ^ 30 * (1 - p) ^ (190 - 30)) := by
    have hrate : (36 : ℝ) ≤ (190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3) := by
      rw [hσ_sq]; norm_num [p, C, t]
    have hexp_le : Real.exp (-(190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3)) ≤
        ((2.7182818283 : ℝ) ^ 36)⁻¹ := by
      have hexp36 : (2.7182818283 : ℝ) ^ 36 ≤ Real.exp 36 :=
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 36).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
      have hneg : -(190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3) ≤ -36 := by
        rw [show -(190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3) =
          -((190 : ℝ) * t ^ 2 / (2 * σ ^ 2 + 2 * C * t / 3)) by ring]; linarith
      exact (Real.exp_le_exp.mpr hneg).trans
        ((Real.exp_neg 36).symm ▸ inv_anti₀ (by positivity) hexp36)
    have hchoose : (Nat.choose 190 30 : ℝ) = (77405802643571600718957891460937931 : ℝ) := by
      exact_mod_cast choose_190_30_eq
    have hrat_lt : 2 * ((2.7182818283 : ℝ) ^ 36)⁻¹ <
        (Nat.choose 190 30 : ℝ) * (p ^ 30 * (1 - p) ^ (190 - 30)) := by
      rw [hchoose]; norm_num [p]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hrat_lt
  exact ⟨190, by decide, (Fin 190 → Bool), inferInstance, _, _, C, σ, m, t, hμ_prob,
    hX_indep, hX_meas, hX_ident, by norm_num [C], Real.sqrt_pos.mpr (by norm_num [p]),
    by norm_num [t, p], hX_bound, hX_mean, fun i ↦ (hX_var i).trans hσ_sq.symm,
    h_num.trans_le h_prob⟩

end BernsteinInequality

/-! ### 3. Uniform Relative Deviation over Euclidean Closed Balls
(`\label{prop.Bernstein.general}`) -/

section UniformBallDeviation

/-- **Proposition `\label{prop.Bernstein.general}` (i) (`main.tex:827-839`)**: uniform lower
relative deviation bound over all positive-radius closed Euclidean balls $\overline{B}(x, r)$ with
$P(\overline{B}(x, r)) \ge h$. For any Borel probability measure $P$ on $\mathbb{R}^d$, $n \ge 1$,
$h \in (0, 1]$, and $\lambda \in (0, 1)$ with $8 \log 2 \le n h \lambda^2$,
$P^{\otimes n}(\exists x, r > 0 : P(\overline{B}(x, r)) \ge h \text{ and }
\hat{P}_n(\overline{B}(x, r)) < \frac{1-\lambda}{2} h)
\le 2 (2n + 1)^{d+1} \exp(-n h \lambda^2 / 32)$.

Note that the Appendix A.1 proof in `main.tex:872-875` invokes a fixed-net union bound on a
sample-dependent empirical net; here the bound is proved via VC symmetrization
(`measureReal_exists_closedBall_empiricalCount_lt`). -/
theorem prop_Bernstein_general_lower {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hn : 1 ≤ n) {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hcond : 8 * Real.log 2 ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        ∃ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
          h ≤ P.real (Metric.closedBall x r) ∧
          ((Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r).card : ℝ) <
            (1 - lam) / 2 * (n : ℝ) * h} ≤
      2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-((n : ℝ) * h * lam ^ 2) / 32) := by
  classical
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_exists_closedBall_empiricalCount_lt P hn hh0 hh1 hlam0 hlam1 hcond)
  rintro X ⟨x, r, hr, hPB, hcnt⟩
  exact ⟨Metric.closedBall x r, closedBall_mem_closedBallFamily x hr, hPB, hcnt⟩

/-- **Proposition `\label{prop.Bernstein.general}` (ii) (`main.tex:827-849`)**: uniform upper
relative deviation bound over all positive-radius closed Euclidean balls $\overline{B}(x, r)$ with
$P(\overline{B}(x, r)) \le h$. For any Borel probability measure $P$ on $\mathbb{R}^d$, $n \ge 1$,
$h \in (0, 1]$, and $\lambda > 0$ with $\lambda \ge 1$ or
$(\log 2)(2 + 2\lambda/3) \le n h \lambda^2$,
$P^{\otimes n}(\exists x, r > 0 : P(\overline{B}(x, r)) \le h \text{ and }
\hat{P}_n(\overline{B}(x, r)) \ge 2(1+\lambda) h)
\le 2 (2n + 1)^{d+1} \exp(-(1 + \lambda) n h / 6)$.

This replaces the flawed data-dependent covering argument (`main.tex:872-875`) and corrects the
`< 2(1+\lambda)` typo in the bad-event probability at `main.tex:926`. -/
theorem prop_Bernstein_general_upper {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hn : 1 ≤ n) {h lam : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hlam0 : 0 < lam)
    (hcond : 1 ≤ lam ∨ Real.log 2 * (2 + 2 * lam / 3) ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        ∃ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
          P.real (Metric.closedBall x r) ≤ h ∧
          2 * (1 + lam) * (n : ℝ) * h ≤
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r).card : ℝ)} ≤
      2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-((1 + lam) * (n : ℝ) * h) / 6) := by
  classical
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_exists_closedBall_empiricalCount_ge P hn hh0 hh1 hlam0 hcond)
  rintro X ⟨x, r, hr, hPB, hcnt⟩
  exact ⟨Metric.closedBall x r, closedBall_mem_closedBallFamily x hr, hPB, hcnt⟩

private lemma two_mul_poly_mul_exp_le_delta {d n : ℕ} {δ u : ℝ} (hδ : 0 < δ)
    (hlog : Real.log (2 * (2 * (n : ℝ) + 1) ^ (d + 1) / δ) ≤ u) :
    2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp (-u) ≤ δ := by
  have hpref : 0 < 2 * (2 * (n : ℝ) + 1) ^ (d + 1) := by positivity
  have hexp : Real.exp (-u) ≤ δ / (2 * (2 * (n : ℝ) + 1) ^ (d + 1)) := by
    rw [(Real.exp_log (by positivity : 0 < δ / (2 * (2 * (n : ℝ) + 1) ^ (d + 1)))).symm]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_div hδ.ne' hpref.ne', show Real.log δ - Real.log (2 * (2 * (n : ℝ) + 1) ^ (d +
      1)) =
      -Real.log (2 * (2 * (n : ℝ) + 1) ^ (d + 1) / δ) by rw [Real.log_div hpref.ne' hδ.ne']; ring]
    linarith
  exact (mul_le_mul_of_nonneg_left hexp hpref.le).trans_eq (by field_simp [hpref.ne'])

/-- Quantile-ball specialization of `prop_Bernstein_general_lower` (`main.tex:838`) at
$r_x = (\zeta_h^P(x)).\mathrm{toReal}$. -/
theorem prop_Bernstein_general_quantile_lower {d n : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : 1 ≤ n) {h lam δ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ : 0 < δ) (hcond : 8 * Real.log 2 ≤ (n : ℝ) * h * lam ^ 2)
    (hlog : 32 * Real.log (2 * (2 * (n : ℝ) + 1) ^ (d + 1) / δ) ≤ (n : ℝ) * h * lam ^ 2) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        ((Finset.univ.filter fun i : Fin n ↦
          X i ∈ Metric.closedBall x (quantileBallRadius P h x).toReal).card : ℝ) /
          ((n : ℝ) * h) < (1 - lam) / 2} ≤ δ := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((prop_Bernstein_general_lower P hn hh0 hh1.le hlam0 hlam1 hcond).trans ?_)
  · rintro X ⟨x, hlt⟩
    have hr_pos : 0 < (quantileBallRadius P h x).toReal :=
      ENNReal.toReal_pos (quantileBallRadius_pos_of_absCont hd P hP hh0 x).ne'
        (quantileBallRadius_lt_top_of_lt_one P hh1 x).ne
    exact ⟨x, (quantileBallRadius P h x).toReal, hr_pos,
      (measureReal_closedBall_quantileBallRadius_eq hd P hP hh0 hh1 x).ge,
      by linarith [(div_lt_iff₀ (mul_pos hn_pos hh0)).mp hlt]⟩
  · rw [show -((n : ℝ) * h * lam ^ 2) / 32 = -(((n : ℝ) * h * lam ^ 2) / 32) by ring]
    exact two_mul_poly_mul_exp_le_delta hδ (by linarith)

/-- Quantile-ball specialization of `prop_Bernstein_general_upper` (`main.tex:847`) at
$r_x = (\zeta_h^P(x)).\mathrm{toReal}$. -/
theorem prop_Bernstein_general_quantile_upper {d n : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : 1 ≤ n) {h lam δ : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hlam0 : 0 < lam) (hδ : 0 < δ)
    (hcond : 1 ≤ lam ∨ Real.log 2 * (2 + 2 * lam / 3) ≤ (n : ℝ) * h * lam ^ 2)
    (hlog : 6 * Real.log (2 * (2 * (n : ℝ) + 1) ^ (d + 1) / δ) ≤ (1 + lam) * (n : ℝ) * h) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        2 * (1 + lam) ≤ ((Finset.univ.filter fun i : Fin n ↦
          X i ∈ Metric.closedBall x (quantileBallRadius P h x).toReal).card : ℝ) /
          ((n : ℝ) * h)} ≤ δ := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((prop_Bernstein_general_upper P hn hh0 hh1.le hlam0 hcond).trans ?_)
  · rintro X ⟨x, hge⟩
    have hr_pos : 0 < (quantileBallRadius P h x).toReal :=
      ENNReal.toReal_pos (quantileBallRadius_pos_of_absCont hd P hP hh0 x).ne'
        (quantileBallRadius_lt_top_of_lt_one P hh1 x).ne
    exact ⟨x, (quantileBallRadius P h x).toReal, hr_pos,
      (measureReal_closedBall_quantileBallRadius_eq hd P hP hh0 hh1 x).le,
      by linarith [(le_div_iff₀ (mul_pos hn_pos hh0)).mp hge]⟩
  · rw [show -((1 + lam) * (n : ℝ) * h) / 6 = -(((1 + lam) * (n : ℝ) * h) / 6) by ring]
    exact two_mul_poly_mul_exp_le_delta hδ (by linarith)

end UniformBallDeviation

end Papers.arxiv_2603_05897
