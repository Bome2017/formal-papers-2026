module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nyanga Honda Masasila and István Fazekas,
"Strong law of large numbers for φ-sub-Gaussian random variables under sub-linear expectation
spaces", arXiv:2602.18175 (v1), https://arxiv.org/abs/2602.18175v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2602_18175/README.md.
-/

public import PaperLib.Analysis.FunctionSpace.QuadraticNFunction
public import PaperLib.Probability.SublinearExpectation.Extended

import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussian and $\varphi$-Sub-Gaussian Random Variables under Sublinear Expectations

This module formalizes Sections 2 and 3 of Nyanga Honda Masasila and István Fazekas,
*Strong law of large numbers for $\varphi$-sub-Gaussian random variables under sub-linear
expectation spaces* (`arXiv:2602.18175v1`), developing quasi-sure invariance and mean uncertainty
for extended sublinear expectations, the zero-mean necessity of classical sub-Gaussian moment
generating function bounds, two-sided $\varphi$-sub-Gaussian random variables under sublinear
expectations, exponential Chernoff--Legendre--Fenchel tail bounds, and the infimal
$\varphi$-sub-Gaussian scale parameter $\tau_\varphi(\xi)$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2602_18175`.

* **Quasi-sure invariance and mean uncertainty**:
  * `Papers.arxiv_2602_18175.apply_eq_zero_of_isQuasiSure_eq_zero`,
    `Papers.arxiv_2602_18175.congr_nonneg_of_isQuasiSure`,
    `Papers.arxiv_2602_18175.credalExtendedUpperExpectation_congr_of_isQuasiSure`: quasi-sure
    invariance of extended sublinear expectations on nonnegative observables and on
    `credalExtendedDom`.
  * `Papers.arxiv_2602_18175.HasMeanUncertainty`,
    `Papers.arxiv_2602_18175.hasMeanUncertainty_iff_lt_of_real`,
    `Papers.arxiv_2602_18175.not_hasMeanUncertainty_const`,
    `Papers.arxiv_2602_18175.printed_meanUncertainty_cond_const_ne_zero`: mean uncertainty gap
    between lower and upper expectations and constant benchmarks.
* **Classical sub-Gaussian zero-mean necessity**:
  * `Papers.arxiv_2602_18175.integral_eq_zero_of_classical_subGaussian`: any real random variable
    on a probability space whose moment generating function is bounded by
    $\exp(a^2 \lambda^2 / 2)$ for all $\lambda \in \mathbb{R}$ is integrable with expectation zero.
* **Two-sided $\varphi$-sub-Gaussian random variables and Gaussian benchmark**:
  * `Papers.arxiv_2602_18175.IsPhiSubGaussianParam`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianWith`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussian`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.mono_scale`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.neg`,
    `Papers.arxiv_2602_18175.isPhiSubGaussianParam_quadPowerNFunction_two_iff`: parameterized and
    existential $\varphi$-sub-Gaussian predicates and specialization at $\varphi_2(x) = x^2/2$.
* **Chernoff--Legendre--Fenchel exponential tail bounds**:
  * `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_sub_gt_le`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_sub_lt_neg_le`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_sub_lt_le`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le`,
  `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction`:
    one-sided and two-sided upper-capacity exponential tail bounds via `realConvexConjugate`.
* **Infimal $\varphi$-sub-Gaussian scale $\tau_\varphi(\xi)$**:
  * `Papers.arxiv_2602_18175.subGaussianTauSet`, `Papers.arxiv_2602_18175.subGaussianTau`,
    `Papers.arxiv_2602_18175.bddBelow_subGaussianTauSet`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.nonempty_subGaussianTauSet`,
    `Papers.arxiv_2602_18175.subGaussianTau_nonneg`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianParam.subGaussianTau_le`,
    `Papers.arxiv_2602_18175.isClosed_subGaussianTauSet`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.mem_subGaussianTauSet_subGaussianTau`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.isPhiSubGaussianParam_of_subGaussianTau_le`,
    `Papers.arxiv_2602_18175.IsPhiSubGaussianWith.upperProb_union_tail_le_subGaussianTau`,
    `IsPhiSubGaussianWith.upperProb_union_tail_eq_zero_of_subGaussianTau_eq_zero` (in
    `Papers.arxiv_2602_18175`): attainment, monotonicity, and optimal tail bounds for
    $\tau_\varphi(\xi)$.

## Source correspondence

Reference: `openwork.tex`, Sections 2–3.

* Section 2 quasi-sure invariance (`openwork.tex:206–208`):
  `apply_eq_zero_of_isQuasiSure_eq_zero`,
  `congr_nonneg_of_isQuasiSure`,
  `credalExtendedUpperExpectation_congr_of_isQuasiSure`.
* Section 2 supermean, submean, and mean uncertainty (`openwork.tex:228–232`):
  `HasMeanUncertainty`, `hasMeanUncertainty_def`, `hasMeanUncertainty_iff`,
  `hasMeanUncertainty_iff_lt_of_real`,
  `not_hasMeanUncertainty_const`,
  `printed_meanUncertainty_cond_const_ne_zero`,
  `hasMeanUncertainty_boolDiracCredal_indicator`.
* Section 3 classical sub-Gaussian zero-mean property (`\label{eq:classical_subgaussian}`,
  `openwork.tex:241–256`):
  `integral_eq_zero_of_classical_subGaussian`.
* Section 3 $\varphi$-sub-Gaussian random variables (`\label{upGauss}`,
  `openwork.tex:294–306`, and `\label{upGa}`, `openwork.tex:496–498`):
  `IsPhiSubGaussianParam`, `IsPhiSubGaussianWith`, `IsPhiSubGaussian`,
  `IsPhiSubGaussianParam.mono_scale`, `IsPhiSubGaussianParam.neg`,
  `isPhiSubGaussianParam_quadPowerNFunction_two_iff`,
  `isPhiSubGaussianParam_boolDiracCredal_indicator`.
* Section 3 exponential tail inequality (`\label{mainLemma}`, `openwork.tex:325–366`):
  `IsPhiSubGaussianParam.upperProb_sub_gt_le`,
  `IsPhiSubGaussianParam.upperProb_sub_lt_neg_le`,
  `IsPhiSubGaussianParam.upperProb_sub_lt_le`,
  `IsPhiSubGaussianParam.upperProb_union_tail_le`,
  `IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction`.
* Section 3 optimal scale parameter $\tau_\varphi(\xi)$ (`\label{tau}`, `openwork.tex:369–381`, and
  `\label{V}`, `openwork.tex:421–424`):
  `subGaussianTauSet`, `subGaussianTau`, `bddBelow_subGaussianTauSet`,
  `IsPhiSubGaussianWith.nonempty_subGaussianTauSet`, `subGaussianTau_nonneg`,
  `IsPhiSubGaussianParam.subGaussianTau_le`, `isClosed_subGaussianTauSet`,
  `IsPhiSubGaussianWith.mem_subGaussianTauSet_subGaussianTau`,
  `IsPhiSubGaussianWith.isPhiSubGaussianParam_of_subGaussianTau_le`,
  `IsPhiSubGaussianWith.upperProb_union_tail_le_subGaussianTau`,
  `IsPhiSubGaussianWith.upperProb_union_tail_eq_zero_of_subGaussianTau_eq_zero`.

## Formalization notes

* **Degenerate scale $\tau_\varphi(\xi) = 0$ in `\label{V}` (`openwork.tex:369–381, 421–424`)**:
  the infimum $\tau_\varphi(\xi)$ over $a \ge 0$ vanishes whenever
  $\underline{m} \le \xi \le \overline{m}$ quasi-surely, where $\varepsilon / \tau_\varphi(\xi)$
  would divide by zero. `IsPhiSubGaussianWith.upperProb_union_tail_le_subGaussianTau` guards
  $0 < \tau_\varphi(\xi)$, while
  `IsPhiSubGaussianWith.upperProb_union_tail_eq_zero_of_subGaussianTau_eq_zero` proves that the
  two-sided tail capacity vanishes identically when $\tau_\varphi(\xi) = 0$.

## Formalization Notes

* **Mean uncertainty sign notation (`openwork.tex:230`)**: after defining the submean
  $\mathcal{E}(X) = -\hat{\mathbb{E}}(-X)$ and noting $\mathcal{E}(X) \le \hat{\mathbb{E}}(X)$, line
  230 writes $\mathcal{E}(X) \ne -\hat{\mathbb{E}}(X)$ for mean uncertainty. Because $\mathcal{E}$
  already incorporates the outer minus sign, $-\hat{\mathbb{E}}(X)$ duplicates negation and fails on
  every nonzero constant $c \ne 0$
  (`printed_meanUncertainty_cond_const_ne_zero`).
  `HasMeanUncertainty` formalizes the intended conjugate gap
  $\mathcal{E}(X) \ne \hat{\mathbb{E}}(X)$.
* **Lower-tail location parameter typo (`openwork.tex:363`, eq. (3.8))**: line 356 bounds
  $\hat{\mathbb{V}}(\xi - \underline{m} < \varepsilon)$ for $\varepsilon < 0$, whereas line 363
  writes $\hat{\mathbb{V}}(\xi - \overline{m} < \varepsilon) \le e^{-\varphi^*(\varepsilon/a)}$
  before combining with the upper tail to deduce `\label{mainLemma}` with $\underline{m}$.
  `IsPhiSubGaussianParam.upperProb_sub_lt_neg_le` and `IsPhiSubGaussianParam.upperProb_sub_lt_le`
  state the lower-tail inequality with the lower location parameter `mLower`.
-/

public section

namespace Papers.arxiv_2602_18175

open MeasureTheory PaperLib.Analysis.FunctionSpace ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Quasi-sure invariance and mean uncertainty -/

section QuasiSureAndMeanUncertainty

private lemma tendsto_coe_nat_ereal_atTop :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)) Filter.atTop (𝓝 (⊤ : EReal)) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro r
  obtain ⟨N, hN⟩ := exists_nat_gt r
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact EReal.coe_lt_coe_iff.mpr (hN.trans_le (Nat.cast_le.mpr hn))

/-- If a nonnegative measurable observable `X : Ω → EReal` vanishes `V`-quasi-surely, where `V` is
indicator-compatible with an extended sublinear expectation `Eh`, then `Eh X = 0`. -/
theorem apply_eq_zero_of_isQuasiSure_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {X : Ω → EReal} (hXm : Measurable X) (hX0 : 0 ≤ X)
    (hq : IsQuasiSure V {ω | X ω = 0}) :
    Eh X = 0 := by
  set N : Set Ω := {ω | X ω = 0}ᶜ
  have hZset : MeasurableSet {ω | X ω = 0} := measurableSet_eq_fun hXm measurable_const
  have hN : MeasurableSet N := hZset.compl
  have hVN : V N = 0 := isQuasiSure_iff.mp hq
  have hEhN : Eh (N.indicator (1 : Ω → EReal)) = 0 := by
    rw [← hVE hN, hVN, EReal.coe_zero]
  let W : ℕ → Ω → EReal :=
    fun n ω ↦ min (X ω) (((n : ℝ) : EReal) * N.indicator (1 : Ω → EReal) ω)
  have hW0 : ∀ n, 0 ≤ W n := fun n ω ↦
    le_min (hX0 ω) (mul_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have hWm : ∀ n, Measurable (W n) := fun n ↦
    hXm.min (measurable_const.mul (measurable_const.indicator hN))
  have hWmem : ∀ n, W n ∈ 𝓗 := fun n ↦ hEh.nonneg_mem (hWm n) (hW0 n)
  have hXmem : X ∈ 𝓗 := hEh.nonneg_mem hXm hX0
  have hEhW : ∀ n, Eh (W n) = 0 := fun n ↦ by
    apply le_antisymm _ (hEh.nonneg_of_nonneg (hWmem n) (hW0 n))
    have hle : W n ≤ fun ω ↦ ((n : ℝ) : EReal) * N.indicator (1 : Ω → EReal) ω :=
      fun _ ↦ min_le_right _ _
    calc Eh (W n)
        ≤ Eh (fun ω ↦ ((n : ℝ) : EReal) * N.indicator (1 : Ω → EReal) ω) :=
          hEh.mono (hWmem n)
            (hEh.smul_mem_of_nonneg (Nat.cast_nonneg n) (hEh.indicator_one_mem hN)) hle
      _ = ((n : ℝ) : EReal) * Eh (N.indicator (1 : Ω → EReal)) :=
          hEh.map_smul_of_nonneg (Nat.cast_nonneg n) (hEh.indicator_one_mem hN)
      _ = 0 := by rw [hEhN, mul_zero]
  have hWmono : Monotone W := fun m k hmk ω ↦
    min_le_min_left (X ω) (mul_le_mul_of_nonneg_right
      (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hmk))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have hWtend : ∀ ω, Filter.Tendsto (fun n ↦ W n ω) Filter.atTop (𝓝 (X ω)) := fun ω ↦ by
    by_cases hω : X ω = 0
    · have hnotN : ω ∉ N := fun h ↦ h hω
      have heq : (fun n ↦ W n ω) = fun _ ↦ (0 : EReal) := by
        ext n
        simp [W, hω, Set.indicator_of_notMem hnotN]
      rw [heq, hω]
      exact tendsto_const_nhds
    · have hmemN : ω ∈ N := hω
      have heq : (fun n : ℕ ↦ W n ω) = fun n : ℕ ↦ min (X ω) ((n : ℝ) : EReal) := by
        ext n
        simp [W, Set.indicator_of_mem hmemN]
      rw [heq]
      have hcont : Continuous (fun z : EReal ↦ min (X ω) z) :=
        continuous_const.min continuous_id
      have ht := (hcont.tendsto (⊤ : EReal)).comp tendsto_coe_nat_ereal_atTop
      rwa [min_eq_left le_top] at ht
  have ht := hEh.tendsto_of_monotone hWmem hXmem (hW0 0) hWmono hWtend
  simp_rw [hEhW] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma le_of_isQuasiSure_eq_of_ne_bot
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {X Y : Ω → EReal} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) (hXm : Measurable X) (hYm : Measurable Y)
    (hYb : ∀ ω, Y ω ≠ ⊥)
    (hYZ : Y + {ω | X ω = Y ω}ᶜ.indicator (fun _ : Ω ↦ (⊤ : EReal)) ∈ 𝓗)
    (hq : IsQuasiSure V {ω | X ω = Y ω}) :
    Eh X ≤ Eh Y := by
  set N : Set Ω := {ω | X ω = Y ω}ᶜ
  set Z : Ω → EReal := N.indicator (fun _ : Ω ↦ (⊤ : EReal))
  have hN : MeasurableSet N := (measurableSet_eq_fun hXm hYm).compl
  have hZm : Measurable Z := measurable_const.indicator hN
  have hZ0 : 0 ≤ Z := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ le_top) ω
  have hZmem : Z ∈ 𝓗 := hEh.nonneg_mem hZm hZ0
  have hZset : {ω | Z ω = 0} = {ω | X ω = Y ω} := by
    ext ω
    by_cases hω : X ω = Y ω <;> simp [Z, N, hω]
  have hEhZ : Eh Z = 0 :=
    apply_eq_zero_of_isQuasiSure_eq_zero hEh hVE hZm hZ0 (hZset.symm ▸ hq)
  have hle : X ≤ Y + Z := fun ω ↦ by
    by_cases hω : X ω = Y ω
    · simp [Z, N, hω]
    · have hmemN : ω ∈ N := hω
      simp only [Pi.add_apply, Z, Set.indicator_of_mem hmemN]
      rw [add_comm, EReal.top_add_of_ne_bot (hYb ω)]
      exact le_top
  calc Eh X
      ≤ Eh (Y + Z) := hEh.mono hX hYZ hle
    _ ≤ Eh Y + Eh Z := hEh.map_add_le hY hZmem hYZ
        (by rw [hEhZ]; exact fun h ↦ EReal.zero_ne_bot h.2)
        (by rw [hEhZ]; exact fun h ↦ EReal.zero_ne_top h.2)
    _ = Eh Y := by rw [hEhZ, add_zero]

/-- **Quasi-sure invariance for nonnegative observables**: if `X, Y : Ω → EReal` are nonnegative,
measurable, and `V`-quasi-surely equal, where `V` is indicator-compatible with `Eh`, then
`Eh X = Eh Y`. -/
theorem congr_nonneg_of_isQuasiSure
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {X Y : Ω → EReal} (hXm : Measurable X) (hYm : Measurable Y)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hq : IsQuasiSure V {ω | X ω = Y ω}) :
    Eh X = Eh Y := by
  have hX : X ∈ 𝓗 := hEh.nonneg_mem hXm hX0
  have hY : Y ∈ 𝓗 := hEh.nonneg_mem hYm hY0
  have hXb : ∀ ω, X ω ≠ ⊥ := fun ω ↦ ((EReal.bot_lt_coe 0).trans_le (hX0 ω)).ne'
  have hYb : ∀ ω, Y ω ≠ ⊥ := fun ω ↦ ((EReal.bot_lt_coe 0).trans_le (hY0 ω)).ne'
  have hNXY : MeasurableSet {ω | X ω = Y ω}ᶜ := (measurableSet_eq_fun hXm hYm).compl
  have hNYX : MeasurableSet {ω | Y ω = X ω}ᶜ := (measurableSet_eq_fun hYm hXm).compl
  have hYZ : Y + {ω | X ω = Y ω}ᶜ.indicator (fun _ : Ω ↦ (⊤ : EReal)) ∈ 𝓗 :=
    hEh.nonneg_mem (hYm.add (measurable_const.indicator hNXY))
      fun ω ↦ add_nonneg (hY0 ω) (Set.indicator_nonneg (fun _ _ ↦ le_top) ω)
  have hXZ : X + {ω | Y ω = X ω}ᶜ.indicator (fun _ : Ω ↦ (⊤ : EReal)) ∈ 𝓗 :=
    hEh.nonneg_mem (hXm.add (measurable_const.indicator hNYX))
      fun ω ↦ add_nonneg (hX0 ω) (Set.indicator_nonneg (fun _ _ ↦ le_top) ω)
  have hq_symm : IsQuasiSure V {ω | Y ω = X ω} := by
    have heq : {ω | Y ω = X ω} = {ω | X ω = Y ω} := Set.ext fun _ ↦ eq_comm
    rwa [heq]
  exact le_antisymm
    (le_of_isQuasiSure_eq_of_ne_bot hEh hVE hX hY hXm hYm hYb hYZ hq)
    (le_of_isQuasiSure_eq_of_ne_bot hEh hVE hY hX hYm hXm hXb hXZ hq_symm)

/-- **Quasi-sure invariance of `credalExtendedUpperExpectation`**: for any nonempty probability
credal set `𝓟` and `X, Y ∈ credalExtendedDom 𝓟` agreeing `upperProb 𝓟`-quasi-surely,
`credalExtendedUpperExpectation 𝓟 X = credalExtendedUpperExpectation 𝓟 Y`. -/
theorem credalExtendedUpperExpectation_congr_of_isQuasiSure
    {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}
    (hne : 𝓟.Nonempty) (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q)
    {X Y : Ω → EReal} (hX : X ∈ credalExtendedDom 𝓟) (hY : Y ∈ credalExtendedDom 𝓟)
    (hq : IsQuasiSure (upperProb 𝓟) {ω | X ω = Y ω}) :
    credalExtendedUpperExpectation 𝓟 X = credalExtendedUpperExpectation 𝓟 Y := by
  have hEh := isExtendedSublinearExpectation_credalExtendedUpperExpectation hne hprob
  have hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A →
      (upperProb 𝓟 A : EReal) =
        credalExtendedUpperExpectation 𝓟 (A.indicator (1 : Ω → EReal)) :=
    fun _ hA ↦ (credalExtendedUpperExpectation_indicator_one hne hprob hA).symm
  rcases mem_credalExtendedDom_iff.mp hX with ⟨hXm, hXb, -⟩
  rcases mem_credalExtendedDom_iff.mp hY with ⟨hYm, hYb, -⟩
  have hZXY : {ω | X ω = Y ω}ᶜ.indicator (fun _ : Ω ↦ (⊤ : EReal)) ∈ credalExtendedDom 𝓟 :=
    hEh.nonneg_mem (measurable_const.indicator (measurableSet_eq_fun hXm hYm).compl)
      fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ le_top) ω
  have hZYX : {ω | Y ω = X ω}ᶜ.indicator (fun _ : Ω ↦ (⊤ : EReal)) ∈ credalExtendedDom 𝓟 :=
    hEh.nonneg_mem (measurable_const.indicator (measurableSet_eq_fun hYm hXm).compl)
      fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ le_top) ω
  have hq_symm : IsQuasiSure (upperProb 𝓟) {ω | Y ω = X ω} := by
    have heq : {ω | Y ω = X ω} = {ω | X ω = Y ω} := Set.ext fun _ ↦ eq_comm
    rwa [heq]
  exact le_antisymm
    (le_of_isQuasiSure_eq_of_ne_bot hEh hVE hX hY hXm hYm hYb
      (add_mem_credalExtendedDom hY hZXY) hq)
    (le_of_isQuasiSure_eq_of_ne_bot hEh hVE hY hX hYm hXm hXb
      (add_mem_credalExtendedDom hX hZYX) hq_symm)

/-- An extended observable `X : Ω → EReal` has **mean uncertainty** under `Eh` if its conjugate
lower expectation `extendedLowerExpectation Eh X` differs from its upper expectation `Eh X`. -/
def HasMeanUncertainty {Ω : Type*} (Eh : (Ω → EReal) → EReal) (X : Ω → EReal) : Prop :=
  extendedLowerExpectation Eh X ≠ Eh X

/-- Definitional unfolding of `HasMeanUncertainty`. -/
theorem hasMeanUncertainty_def {Ω : Type*} (Eh : (Ω → EReal) → EReal) (X : Ω → EReal) :
    HasMeanUncertainty Eh X = (extendedLowerExpectation Eh X ≠ Eh X) := by rfl

@[simp, grind =]
theorem hasMeanUncertainty_iff {Ω : Type*} {Eh : (Ω → EReal) → EReal} {X : Ω → EReal} :
    HasMeanUncertainty Eh X ↔ extendedLowerExpectation Eh X ≠ Eh X := by rfl

/-- For a real observable `ξ : Ω → ℝ` with both `ξ` and `-ξ` in `𝓗`, mean uncertainty is
equivalent to the strict inequality `extendedLowerExpectation Eh ξ < Eh ξ`. -/
theorem hasMeanUncertainty_iff_lt_of_real
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {ξ : Ω → ℝ}
    (hξ : (fun ω ↦ (ξ ω : EReal)) ∈ 𝓗) (hneg : (fun ω ↦ (-ξ ω : EReal)) ∈ 𝓗) :
    HasMeanUncertainty Eh (fun ω ↦ (ξ ω : EReal)) ↔
      extendedLowerExpectation Eh (fun ω ↦ (ξ ω : EReal)) < Eh (fun ω ↦ (ξ ω : EReal)) := by
  rw [hasMeanUncertainty_iff]
  have hle := hEh.extendedLowerExpectation_le_of_real hξ hneg
  exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, ne_of_lt⟩

/-- Real constant observables have zero mean uncertainty under any extended sublinear
expectation. -/
theorem not_hasMeanUncertainty_const
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) (c : ℝ) :
    ¬ HasMeanUncertainty Eh (fun _ : Ω ↦ (c : EReal)) := by
  rw [hasMeanUncertainty_iff, not_ne_iff, extendedLowerExpectation_apply]
  have hneg : -(fun _ : Ω ↦ (c : EReal)) = fun _ : Ω ↦ ((-c : ℝ) : EReal) := by
    ext _; simp
  rw [hneg, hEh.map_const (-c), hEh.map_const c, ← EReal.coe_neg, neg_neg]

/-- Nonzero real constants satisfy `extendedLowerExpectation Eh c ≠ -Eh c`, witnessing that the
extra minus sign in `ℰ(X) ≠ -Ê(X)` would classify every nonzero constant as uncertain. -/
theorem printed_meanUncertainty_cond_const_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {c : ℝ} (hc : c ≠ 0) :
    extendedLowerExpectation Eh (fun _ : Ω ↦ (c : EReal)) ≠ -Eh (fun _ : Ω ↦ (c : EReal)) := by
  rw [extendedLowerExpectation_apply]
  have hneg : -(fun _ : Ω ↦ (c : EReal)) = fun _ : Ω ↦ ((-c : ℝ) : EReal) := by
    ext _; simp
  rw [hneg, hEh.map_const (-c), hEh.map_const c, ← EReal.coe_neg, neg_neg, ← EReal.coe_neg]
  intro heq
  have hreal : c = -c := EReal.coe_eq_coe_iff.mp heq
  exact hc (by linarith)

/-- Concrete Knightian separation check: the `{true}`-indicator on `Bool` has mean uncertainty
under `credalExtendedUpperExpectation boolDiracCredal`. -/
theorem hasMeanUncertainty_boolDiracCredal_indicator :
    HasMeanUncertainty (credalExtendedUpperExpectation boolDiracCredal)
      (({true} : Set Bool).indicator (1 : Bool → EReal)) :=
  hasMeanUncertainty_iff.mpr extendedLowerExpectation_lt_credal_boolDiracCredal.ne

end QuasiSureAndMeanUncertainty

/-! ### 2. Classical sub-Gaussian zero-mean necessity -/

section ClassicalSubGaussian

/-- If `X : Ω → ℝ` on a probability space `(Ω, P)` has integrable exponential moments bounded by
`exp (a ^ 2 * lam ^ 2 / 2)` for all `lam : ℝ` (`0 ≤ a`), then `X` is `P`-integrable and has mean
zero `∫ ω, X ω ∂P = 0`. -/
theorem integral_eq_zero_of_classical_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) P)
    (hmgf : ∀ lam : ℝ, (∫ ω, Real.exp (lam * X ω) ∂P) ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)) :
    Integrable X P ∧ ∫ ω, X ω ∂P = 0 := by
  let a₀ : ℝ≥0 := ⟨a, ha⟩
  have hSG : HasSubgaussianMGF X (a₀ ^ 2) P :=
    ⟨hint, fun lam ↦ by rw [mgf, NNReal.coe_pow]; exact hmgf lam⟩
  have hXint : Integrable X P := hSG.integrable
  refine ⟨hXint, ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (a ^ 2 * t ^ 2 / 2)) 0 0 := by
    have hd_inner : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t ^ 2 / 2) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (a ^ 2)).div_const 2)
    simpa using hd_inner.exp
  have htend : Filter.Tendsto (fun lam : ℝ ↦ (Real.exp (a ^ 2 * lam ^ 2 / 2) - 1) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne')
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    simp [slope_def_field]
  have h_upper : ∀ {Y : Ω → ℝ}, Integrable Y P →
      (∀ lam : ℝ, 0 < lam → Integrable (fun ω ↦ Real.exp (lam * Y ω)) P) →
      (∀ lam : ℝ, 0 < lam →
        (∫ ω, Real.exp (lam * Y ω) ∂P) ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)) →
      (∫ ω, Y ω ∂P) ≤ 0 := by
    intro Y hY hYint hYbnd
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hlin : ∫ ω, (1 + lam * Y ω) ∂P = 1 + lam * ∫ ω, Y ω ∂P := by
      rw [integral_add (integrable_const 1) (hY.const_mul lam), integral_const, integral_const_mul]
      simp [probReal_univ]
    have hmono : ∫ ω, (1 + lam * Y ω) ∂P ≤ ∫ ω, Real.exp (lam * Y ω) ∂P :=
      integral_mono ((integrable_const 1).add (hY.const_mul lam)) (hYint lam hlam)
        fun ω ↦ by linarith [Real.add_one_le_exp (lam * Y ω)]
    have hle := hmono.trans (hYbnd lam hlam)
    rw [hlin] at hle
    exact (le_div_iff₀' hlam).mpr (by linarith)
  have hle0 : (∫ ω, X ω ∂P) ≤ 0 :=
    h_upper hXint (fun lam _ ↦ hint lam) (fun lam _ ↦ hmgf lam)
  have hneg_le0 : (∫ ω, -X ω ∂P) ≤ 0 := by
    refine h_upper hXint.neg (fun lam _ ↦ ?_) (fun lam _ ↦ ?_)
    · have heq : (fun ω ↦ Real.exp (lam * -X ω)) = fun ω ↦ Real.exp ((-lam) * X ω) := by
        ext ω; ring_nf
      rw [heq]; exact hint (-lam)
    · have heq : (fun ω ↦ Real.exp (lam * -X ω)) = fun ω ↦ Real.exp ((-lam) * X ω) := by
        ext ω; ring_nf
      rw [heq]
      simpa using hmgf (-lam)
  rw [integral_neg] at hneg_le0
  linarith

end ClassicalSubGaussian

/-! ### 3. Two-sided $\varphi$-sub-Gaussian random variables -/

section PhiSubGaussianDefs

/-- A real random variable `ξ : Ω → ℝ` is **$\varphi$-sub-Gaussian with parameters
`(a, mLower, mUpper)`** under an extended expectation `Eh` if `ξ` is measurable, `0 < a`,
`Eh (exp (lam * (ξ - mUpper))) ≤ exp (φ (a * lam))` for all `lam > 0`, and
`Eh (exp (lam * (ξ - mLower))) ≤ exp (φ (a * lam))` for all `lam < 0`. -/
def IsPhiSubGaussianParam {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (a mLower mUpper : ℝ) (ξ : Ω → ℝ) : Prop :=
  Measurable ξ ∧ 0 < a ∧
    (∀ lam : ℝ, 0 < lam →
      Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
        (Real.exp (φ (a * lam)) : EReal)) ∧
    (∀ lam : ℝ, lam < 0 →
      Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
        (Real.exp (φ (a * lam)) : EReal))

/-- Definitional unfolding of `IsPhiSubGaussianParam`. -/
theorem isPhiSubGaussianParam_def {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (a mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    IsPhiSubGaussianParam φ Eh a mLower mUpper ξ =
      (Measurable ξ ∧ 0 < a ∧
        (∀ lam : ℝ, 0 < lam →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) ∧
        (∀ lam : ℝ, lam < 0 →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal))) := by rfl

@[simp, grind =]
theorem isPhiSubGaussianParam_iff {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ} :
    IsPhiSubGaussianParam φ Eh a mLower mUpper ξ ↔
      Measurable ξ ∧ 0 < a ∧
        (∀ lam : ℝ, 0 < lam →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) ∧
        (∀ lam : ℝ, lam < 0 →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) := by rfl

/-- Measurability projection of `IsPhiSubGaussianParam`. -/
theorem IsPhiSubGaussianParam.measurable {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) : Measurable ξ :=
  (isPhiSubGaussianParam_iff.mp h).1

/-- Positivity `0 < a` of the scale parameter in `IsPhiSubGaussianParam`. -/
theorem IsPhiSubGaussianParam.pos {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) : 0 < a :=
  (isPhiSubGaussianParam_iff.mp h).2.1

/-- Positive-ray exponential moment bound (`lam > 0`) of `IsPhiSubGaussianParam`. -/
theorem IsPhiSubGaussianParam.upper_bound {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) {lam : ℝ} (hlam : 0 < lam) :
    Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
      (Real.exp (φ (a * lam)) : EReal) :=
  (isPhiSubGaussianParam_iff.mp h).2.2.1 lam hlam

/-- Negative-ray exponential moment bound (`lam < 0`) of `IsPhiSubGaussianParam`. -/
theorem IsPhiSubGaussianParam.lower_bound {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) {lam : ℝ} (hlam : lam < 0) :
    Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
      (Real.exp (φ (a * lam)) : EReal) :=
  (isPhiSubGaussianParam_iff.mp h).2.2.2 lam hlam

/-- Upward scale monotonicity: if `φ` is an Orlicz $N$-function, `ξ` is $\varphi$-sub-Gaussian with
scale `a`, and `a ≤ b`, then `ξ` is $\varphi$-sub-Gaussian with scale `b`. -/
theorem IsPhiSubGaussianParam.mono_scale {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a b mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsNFunction φ) (hab : a ≤ b) :
    IsPhiSubGaussianParam φ Eh b mLower mUpper ξ := by
  have hb : 0 < b := hξ.pos.trans_le hab
  have hscale : ∀ lam : ℝ,
      (Real.exp (φ (a * lam)) : EReal) ≤ (Real.exp (φ (b * lam)) : EReal) := fun lam ↦ by
    rw [EReal.coe_le_coe_iff, Real.exp_le_exp]
    apply hφ.mono_abs
    rw [abs_mul, abs_mul, abs_of_pos hξ.pos, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right hab (abs_nonneg lam)
  exact isPhiSubGaussianParam_iff.mpr ⟨hξ.measurable, hb,
    fun lam hlam ↦ (hξ.upper_bound hlam).trans (hscale lam),
    fun lam hlam ↦ (hξ.lower_bound hlam).trans (hscale lam)⟩

/-- Sign reflection: for an even function `φ`, if `ξ` is $\varphi$-sub-Gaussian with parameters
`(a, mLower, mUpper)`, then `-ξ` is $\varphi$-sub-Gaussian with parameters `(a, -mUpper, -mLower)`.
-/
theorem IsPhiSubGaussianParam.neg {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : Function.Even φ) :
    IsPhiSubGaussianParam φ Eh a (-mUpper) (-mLower) (fun ω ↦ -ξ ω) := by
  refine isPhiSubGaussianParam_iff.mpr ⟨hξ.measurable.neg, hξ.pos, ?_, ?_⟩
  · intro lam hlam
    have hfun : (fun ω ↦ (Real.exp (lam * (-ξ ω - -mLower)) : EReal)) =
        fun ω ↦ (Real.exp ((-lam) * (ξ ω - mLower)) : EReal) := by
      ext ω; congr 2; ring
    have harg : φ (a * (-lam)) = φ (a * lam) := by
      rw [mul_neg, hφ (a * lam)]
    rw [hfun, ← harg]
    exact hξ.lower_bound (neg_lt_zero.mpr hlam)
  · intro lam hlam
    have hfun : (fun ω ↦ (Real.exp (lam * (-ξ ω - -mUpper)) : EReal)) =
        fun ω ↦ (Real.exp ((-lam) * (ξ ω - mUpper)) : EReal) := by
      ext ω; congr 2; ring
    have harg : φ (a * (-lam)) = φ (a * lam) := by
      rw [mul_neg, hφ (a * lam)]
    rw [hfun, ← harg]
    exact hξ.upper_bound (neg_pos.mpr hlam)

/-- A real random variable `ξ : Ω → ℝ` is **$\varphi$-sub-Gaussian with location parameters
`(mLower, mUpper)`** under `Eh` if `IsPhiSubGaussianParam φ Eh a mLower mUpper ξ` holds for some
scale `a > 0`. -/
def IsPhiSubGaussianWith {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (mLower mUpper : ℝ) (ξ : Ω → ℝ) : Prop :=
  ∃ a : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ

/-- Definitional unfolding of `IsPhiSubGaussianWith`. -/
theorem isPhiSubGaussianWith_def {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    IsPhiSubGaussianWith φ Eh mLower mUpper ξ =
      (∃ a : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) := by rfl

@[simp, grind =]
theorem isPhiSubGaussianWith_iff {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {mLower mUpper : ℝ} {ξ : Ω → ℝ} :
    IsPhiSubGaussianWith φ Eh mLower mUpper ξ ↔
      ∃ a : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ := by rfl

/-- Measurability projection of `IsPhiSubGaussianWith`. -/
theorem IsPhiSubGaussianWith.measurable {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) : Measurable ξ := by
  rcases isPhiSubGaussianWith_iff.mp h with ⟨_, ha⟩
  exact ha.measurable

/-- Existential projection from `IsPhiSubGaussianParam` to `IsPhiSubGaussianWith`. -/
theorem IsPhiSubGaussianParam.isPhiSubGaussianWith {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) :
    IsPhiSubGaussianWith φ Eh mLower mUpper ξ :=
  isPhiSubGaussianWith_iff.mpr ⟨a, h⟩

/-- A real random variable `ξ : Ω → ℝ` is **$\varphi$-sub-Gaussian** under `Eh` if
`IsPhiSubGaussianParam φ Eh a mLower mUpper ξ` holds for some `a > 0` and `mLower, mUpper : ℝ`. -/
def IsPhiSubGaussian {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (ξ : Ω → ℝ) : Prop :=
  ∃ a mLower mUpper : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ

/-- Definitional unfolding of `IsPhiSubGaussian`. -/
theorem isPhiSubGaussian_def {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ)
    (Eh : (Ω → EReal) → EReal) (ξ : Ω → ℝ) :
    IsPhiSubGaussian φ Eh ξ =
      (∃ a mLower mUpper : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) := by rfl

@[simp, grind =]
theorem isPhiSubGaussian_iff {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {ξ : Ω → ℝ} :
    IsPhiSubGaussian φ Eh ξ ↔
      ∃ a mLower mUpper : ℝ, IsPhiSubGaussianParam φ Eh a mLower mUpper ξ := by rfl

/-- Measurability projection of `IsPhiSubGaussian`. -/
theorem IsPhiSubGaussian.measurable {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussian φ Eh ξ) : Measurable ξ := by
  rcases isPhiSubGaussian_iff.mp h with ⟨_, _, _, ha⟩
  exact ha.measurable

/-- Existential projection from `IsPhiSubGaussianWith` to `IsPhiSubGaussian`. -/
theorem IsPhiSubGaussianWith.isPhiSubGaussian {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ}
    {Eh : (Ω → EReal) → EReal} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (h : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) :
    IsPhiSubGaussian φ Eh ξ := by
  rcases isPhiSubGaussianWith_iff.mp h with ⟨a, ha⟩
  exact isPhiSubGaussian_iff.mpr ⟨a, mLower, mUpper, ha⟩

/-- Gaussian specialization at `p = 2`: `IsPhiSubGaussianParam (quadPowerNFunction 2)` is
equivalent to two-sided exponential moment control by `exp (σ ^ 2 * lam ^ 2 / 2)`. -/
theorem isPhiSubGaussianParam_quadPowerNFunction_two_iff {Ω : Type*} [MeasurableSpace Ω]
    {Eh : (Ω → EReal) → EReal} {σ mLower mUpper : ℝ} {ξ : Ω → ℝ} :
    IsPhiSubGaussianParam (quadPowerNFunction 2) Eh σ mLower mUpper ξ ↔
      Measurable ξ ∧ 0 < σ ∧
        (∀ lam : ℝ, 0 < lam →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (σ ^ 2 * lam ^ 2 / 2) : EReal)) ∧
        (∀ lam : ℝ, lam < 0 →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (σ ^ 2 * lam ^ 2 / 2) : EReal)) := by
  rw [isPhiSubGaussianParam_iff]
  simp_rw [quadPowerNFunction_two, mul_pow]

/-- Concrete Knightian separation witness: the `{true}`-indicator on `Bool` is
`(quadPowerNFunction 2)`-sub-Gaussian with strict location gap `mLower = 0 < 1 = mUpper` under
`credalExtendedUpperExpectation boolDiracCredal`. -/
theorem isPhiSubGaussianParam_boolDiracCredal_indicator :
    IsPhiSubGaussianParam (quadPowerNFunction 2)
      (credalExtendedUpperExpectation boolDiracCredal) 1 0 1
      (({true} : Set Bool).indicator (1 : Bool → ℝ)) := by
  have hEh := isExtendedSublinearExpectation_boolDiracCredal
  refine isPhiSubGaussianParam_iff.mpr ⟨measurable_of_finite _, zero_lt_one, ?_, ?_⟩
  · intro lam hlam
    have hle1 : (fun ω : Bool ↦
        (Real.exp (lam * (({true} : Set Bool).indicator (1 : Bool → ℝ) ω - 1)) : EReal)) ≤
        (1 : Bool → EReal) := fun b ↦ by
      rw [Pi.one_apply, ← EReal.coe_one, EReal.coe_le_coe_iff]
      apply Real.exp_le_one_iff.mpr
      cases b <;> simp [hlam.le]
    calc credalExtendedUpperExpectation boolDiracCredal _
        ≤ credalExtendedUpperExpectation boolDiracCredal 1 :=
          hEh.mono (hEh.nonneg_mem (measurable_of_finite _)
            fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_nonneg _)) hEh.one_mem hle1
      _ = 1 := hEh.map_one
      _ ≤ (Real.exp (quadPowerNFunction 2 (1 * lam)) : EReal) := by
          rw [← EReal.coe_one, EReal.coe_le_coe_iff, Real.one_le_exp_iff, quadPowerNFunction_two]
          positivity
  · intro lam hlam
    have hle1 : (fun ω : Bool ↦
        (Real.exp (lam * (({true} : Set Bool).indicator (1 : Bool → ℝ) ω - 0)) : EReal)) ≤
        (1 : Bool → EReal) := fun b ↦ by
      rw [Pi.one_apply, ← EReal.coe_one, EReal.coe_le_coe_iff]
      apply Real.exp_le_one_iff.mpr
      cases b <;> simp [hlam.le]
    calc credalExtendedUpperExpectation boolDiracCredal _
        ≤ credalExtendedUpperExpectation boolDiracCredal 1 :=
          hEh.mono (hEh.nonneg_mem (measurable_of_finite _)
            fun _ ↦ EReal.coe_nonneg.mpr (Real.exp_nonneg _)) hEh.one_mem hle1
      _ = 1 := hEh.map_one
      _ ≤ (Real.exp (quadPowerNFunction 2 (1 * lam)) : EReal) := by
          rw [← EReal.coe_one, EReal.coe_le_coe_iff, Real.one_le_exp_iff, quadPowerNFunction_two]
          positivity

end PhiSubGaussianDefs

/-! ### 4. Exponential Chernoff--Legendre--Fenchel tail bounds -/

section TailBounds

/-- **Upper exponential tail bound**: for an Orlicz $N$-function `φ` and a $\varphi$-sub-Gaussian
random variable `ξ` with parameters `(a, mLower, mUpper)`, for every `0 < ε`,
`V {ω | ε < ξ ω - mUpper} ≤ exp (-realConvexConjugate φ (ε / a))`. -/
theorem IsPhiSubGaussianParam.upperProb_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ}
    {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ε : ℝ} (hε : 0 < ε) :
    V {ω | ε < ξ ω - mUpper} ≤ Real.exp (-realConvexConjugate φ (ε / a)) := by
  have hV : IsSubadditiveProb V := hEh.isSubadditiveProb_of_indicator_eq hVE
  have hmeas : MeasurableSet {ω | ε < ξ ω - mUpper} :=
    (hξ.measurable.sub measurable_const) measurableSet_Ioi
  have hp_nn : 0 ≤ V {ω | ε < ξ ω - mUpper} := hV.nonneg hmeas
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]
    exact (Real.exp_pos _).le
  · set p := V {ω | ε < ξ ω - mUpper}
    have hbound : ∀ lam : ℝ, 0 < lam → lam * ε - φ (a * lam) ≤ -Real.log p := fun lam hlam ↦ by
      have hch : p ≤ Real.exp (-lam * ε) * Real.exp (φ (a * lam)) :=
        hEh.upperProb_sub_gt_le_exp_mul hVE hξ.measurable hlam (hξ.upper_bound hlam)
      rw [← Real.exp_add] at hch
      have hlog := (Real.log_le_log hp_pos hch).trans_eq (Real.log_exp _)
      linarith
    have hconj : realConvexConjugate φ (ε / a) ≤ -Real.log p :=
      (hφ.realConvexConjugate_div_le_iff_forall_pos hξ.pos hε (-Real.log p)).mpr hbound
    rw [← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-- **Lower exponential tail bound for negative thresholds**: for an Orlicz $N$-function `φ` and a
$\varphi$-sub-Gaussian random variable `ξ` with parameters `(a, mLower, mUpper)`, for every `ε < 0`,
`V {ω | ξ ω - mLower < ε} ≤ exp (-realConvexConjugate φ (ε / a))`. -/
theorem IsPhiSubGaussianParam.upperProb_sub_lt_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ}
    {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ε : ℝ} (hε : ε < 0) :
    V {ω | ξ ω - mLower < ε} ≤ Real.exp (-realConvexConjugate φ (ε / a)) := by
  have hset : {ω | ξ ω - mLower < ε} = {ω | -ε < -ξ ω - -mLower} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hneg := (hξ.neg hφ.even).upperProb_sub_gt_le hφ hEh hVE (neg_pos.mpr hε)
  have hdiv : (-ε) / a = -(ε / a) := neg_div a ε
  rw [hset]
  rwa [hdiv, realConvexConjugate_neg hφ.even (ε / a)] at hneg

/-- **Lower exponential tail bound for positive deviations**: for an Orlicz $N$-function `φ` and a
$\varphi$-sub-Gaussian random variable `ξ` with parameters `(a, mLower, mUpper)`, for every `0 < ε`,
`V {ω | ξ ω - mLower < -ε} ≤ exp (-realConvexConjugate φ (ε / a))`. -/
theorem IsPhiSubGaussianParam.upperProb_sub_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ}
    {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ε : ℝ} (hε : 0 < ε) :
    V {ω | ξ ω - mLower < -ε} ≤ Real.exp (-realConvexConjugate φ (ε / a)) := by
  have h := hξ.upperProb_sub_lt_neg_le hφ hEh hVE (neg_lt_zero.mpr hε)
  have hdiv : (-ε) / a = -(ε / a) := neg_div a ε
  rwa [hdiv, realConvexConjugate_neg hφ.even (ε / a)] at h

/-- **Two-sided $\varphi$-sub-Gaussian exponential tail inequality** for any Orlicz $N$-function
`φ`: for every `0 < ε`,
`V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) ≤ 2 * exp (-realConvexConjugate φ (ε / a))`.
-/
theorem IsPhiSubGaussianParam.upperProb_union_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ}
    {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ε : ℝ} (hε : 0 < ε) :
    V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) ≤
      2 * Real.exp (-realConvexConjugate φ (ε / a)) := by
  have hV : IsSubadditiveProb V := hEh.isSubadditiveProb_of_indicator_eq hVE
  have hA : MeasurableSet {ω | ε < ξ ω - mUpper} :=
    (hξ.measurable.sub measurable_const) measurableSet_Ioi
  have hB : MeasurableSet {ω | ξ ω - mLower < -ε} :=
    (hξ.measurable.sub measurable_const) measurableSet_Iio
  calc V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε})
      ≤ V {ω | ε < ξ ω - mUpper} + V {ω | ξ ω - mLower < -ε} := hV.union_le hA hB
    _ ≤ Real.exp (-realConvexConjugate φ (ε / a)) +
          Real.exp (-realConvexConjugate φ (ε / a)) :=
        add_le_add (hξ.upperProb_sub_gt_le hφ hEh hVE hε)
          (hξ.upperProb_sub_lt_le hφ hEh hVE hε)
    _ = 2 * Real.exp (-realConvexConjugate φ (ε / a)) := (two_mul _).symm

/-- **Two-sided $\varphi$-sub-Gaussian exponential tail inequality** specialized to a quadratic
$N$-function `φ`. -/
theorem IsPhiSubGaussianParam.upperProb_union_tail_le_of_isQuadraticNFunction
    {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ}
    {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) (hφ : IsQuadraticNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {ε : ℝ} (hε : 0 < ε) :
    V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) ≤
      2 * Real.exp (-realConvexConjugate φ (ε / a)) :=
  hξ.upperProb_union_tail_le hφ.isNFunction hEh hVE hε

end TailBounds

/-! ### 5. Infimal $\varphi$-sub-Gaussian scale parameter $\tau_\varphi(\xi)$ -/

section SubGaussianTau

/-- Admissible nonnegative scale set `{a ≥ 0 | ...}` for the $\varphi$-sub-Gaussian scale functional
`subGaussianTau` of `ξ` with location parameters `(mLower, mUpper)`. -/
def subGaussianTauSet {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) : Set ℝ :=
  {a : ℝ | 0 ≤ a ∧
    (∀ lam : ℝ, 0 < lam →
      Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
        (Real.exp (φ (a * lam)) : EReal)) ∧
    (∀ lam : ℝ, lam < 0 →
      Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
        (Real.exp (φ (a * lam)) : EReal))}

/-- Definitional unfolding of `subGaussianTauSet`. -/
theorem subGaussianTauSet_def {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    subGaussianTauSet φ Eh mLower mUpper ξ =
      {a : ℝ | 0 ≤ a ∧
        (∀ lam : ℝ, 0 < lam →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) ∧
        (∀ lam : ℝ, lam < 0 →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal))} := by rfl

@[simp, grind =]
theorem mem_subGaussianTauSet_iff {Ω : Type*} {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal}
    {mLower mUpper : ℝ} {ξ : Ω → ℝ} {a : ℝ} :
    a ∈ subGaussianTauSet φ Eh mLower mUpper ξ ↔
      0 ≤ a ∧
        (∀ lam : ℝ, 0 < lam →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) ∧
        (∀ lam : ℝ, lam < 0 →
          Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)) := by rfl

/-- Infimal $\varphi$-sub-Gaussian scale functional `τ_φ(ξ) := sInf (subGaussianTauSet ...)` for
fixed location parameters `(mLower, mUpper)`. -/
noncomputable def subGaussianTau {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) : ℝ :=
  sInf (subGaussianTauSet φ Eh mLower mUpper ξ)

/-- Function-level unfolding of `subGaussianTau`. -/
theorem subGaussianTau_def {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) :
    subGaussianTau (Ω := Ω) φ Eh mLower mUpper =
      fun ξ ↦ sInf (subGaussianTauSet φ Eh mLower mUpper ξ) := by rfl

@[simp, grind =]
theorem subGaussianTau_apply {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    subGaussianTau φ Eh mLower mUpper ξ = sInf (subGaussianTauSet φ Eh mLower mUpper ξ) := by rfl

/-- `subGaussianTauSet` is bounded below by `0`. -/
theorem bddBelow_subGaussianTauSet {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    BddBelow (subGaussianTauSet φ Eh mLower mUpper ξ) :=
  ⟨0, fun _ ha ↦ (mem_subGaussianTauSet_iff.mp ha).1⟩

/-- Every positive $\varphi$-sub-Gaussian scale `a` belongs to `subGaussianTauSet`. -/
theorem IsPhiSubGaussianParam.mem_subGaussianTauSet {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) :
    a ∈ subGaussianTauSet φ Eh mLower mUpper ξ :=
  mem_subGaussianTauSet_iff.mpr ⟨hξ.pos.le, fun _ h ↦ hξ.upper_bound h, fun _ h ↦ hξ.lower_bound h⟩

/-- If `ξ` is $\varphi$-sub-Gaussian with location parameters `(mLower, mUpper)`, then
`subGaussianTauSet φ Eh mLower mUpper ξ` is nonempty. -/
theorem IsPhiSubGaussianWith.nonempty_subGaussianTauSet {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) :
    (subGaussianTauSet φ Eh mLower mUpper ξ).Nonempty := by
  rcases isPhiSubGaussianWith_iff.mp hξ with ⟨a, ha⟩
  exact ⟨a, ha.mem_subGaussianTauSet⟩

/-- Nonnegativity `0 ≤ subGaussianTau φ Eh mLower mUpper ξ`. -/
theorem subGaussianTau_nonneg {Ω : Type*} (φ : ℝ → ℝ) (Eh : (Ω → EReal) → EReal)
    (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    0 ≤ subGaussianTau φ Eh mLower mUpper ξ := by
  rw [subGaussianTau_apply]
  exact Real.sInf_nonneg fun _ ha ↦ (mem_subGaussianTauSet_iff.mp ha).1

/-- Any admissible scale `a` in `IsPhiSubGaussianParam φ Eh a mLower mUpper ξ` dominates
`subGaussianTau φ Eh mLower mUpper ξ`. -/
theorem IsPhiSubGaussianParam.subGaussianTau_le {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal} {a mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianParam φ Eh a mLower mUpper ξ) :
    subGaussianTau φ Eh mLower mUpper ξ ≤ a := by
  rw [subGaussianTau_apply]
  exact csInf_le (bddBelow_subGaussianTauSet φ Eh mLower mUpper ξ) hξ.mem_subGaussianTauSet

/-- For continuous `φ : ℝ → ℝ`, `subGaussianTauSet φ Eh mLower mUpper ξ` is a closed subset of `ℝ`.
-/
theorem isClosed_subGaussianTauSet {Ω : Type*} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (Eh : (Ω → EReal) → EReal) (mLower mUpper : ℝ) (ξ : Ω → ℝ) :
    IsClosed (subGaussianTauSet φ Eh mLower mUpper ξ) := by
  have hset : subGaussianTauSet φ Eh mLower mUpper ξ =
      Set.Ici 0 ∩
        (⋂ (lam : ℝ) (_ : 0 < lam),
          {a : ℝ | Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mUpper)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)}) ∩
        (⋂ (lam : ℝ) (_ : lam < 0),
          {a : ℝ | Eh (fun ω ↦ (Real.exp (lam * (ξ ω - mLower)) : EReal)) ≤
            (Real.exp (φ (a * lam)) : EReal)}) := by
    ext a
    simp [mem_subGaussianTauSet_iff, and_assoc]
  rw [hset]
  have hrhs_cont : ∀ lam : ℝ, Continuous (fun a : ℝ ↦ (Real.exp (φ (a * lam)) : EReal)) :=
    fun lam ↦ continuous_coe_real_ereal.comp
      (Real.continuous_exp.comp (hφ.comp (continuous_id.mul continuous_const)))
  refine (isClosed_Ici.inter ?_).inter ?_
  · exact isClosed_iInter fun lam ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (hrhs_cont lam)
  · exact isClosed_iInter fun lam ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (hrhs_cont lam)

/-- **Infimum attainment for `subGaussianTau`**: when `φ` is continuous and `ξ` satisfies
`IsPhiSubGaussianWith φ Eh mLower mUpper ξ`, the infimum `subGaussianTau φ Eh mLower mUpper ξ`
belongs to `subGaussianTauSet φ Eh mLower mUpper ξ`. -/
theorem IsPhiSubGaussianWith.mem_subGaussianTauSet_subGaussianTau {Ω : Type*} [MeasurableSpace Ω]
    {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) (hφ : Continuous φ) :
    subGaussianTau φ Eh mLower mUpper ξ ∈ subGaussianTauSet φ Eh mLower mUpper ξ := by
  rw [subGaussianTau_apply]
  exact (isClosed_subGaussianTauSet hφ Eh mLower mUpper ξ).csInf_mem
    hξ.nonempty_subGaussianTauSet (bddBelow_subGaussianTauSet φ Eh mLower mUpper ξ)

/-- Any positive scale `b > 0` with `subGaussianTau φ Eh mLower mUpper ξ ≤ b` yields
`IsPhiSubGaussianParam φ Eh b mLower mUpper ξ` whenever `φ` is an Orlicz $N$-function. -/
theorem IsPhiSubGaussianWith.isPhiSubGaussianParam_of_subGaussianTau_le
    {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ} {Eh : (Ω → EReal) → EReal}
    {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) (hφ : IsNFunction φ)
    {b : ℝ} (hb : 0 < b) (hle : subGaussianTau φ Eh mLower mUpper ξ ≤ b) :
    IsPhiSubGaussianParam φ Eh b mLower mUpper ξ := by
  set τ := subGaussianTau φ Eh mLower mUpper ξ
  obtain ⟨hτ0, hup, hlow⟩ :=
    mem_subGaussianTauSet_iff.mp (hξ.mem_subGaussianTauSet_subGaussianTau hφ.continuous)
  have hscale : ∀ lam : ℝ,
      (Real.exp (φ (τ * lam)) : EReal) ≤ (Real.exp (φ (b * lam)) : EReal) := fun lam ↦ by
    rw [EReal.coe_le_coe_iff, Real.exp_le_exp]
    apply hφ.mono_abs
    rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg lam)
  exact isPhiSubGaussianParam_iff.mpr ⟨hξ.measurable, hb,
    fun lam hlam ↦ (hup lam hlam).trans (hscale lam),
    fun lam hlam ↦ (hlow lam hlam).trans (hscale lam)⟩

/-- **Optimal two-sided exponential tail bound at `subGaussianTau`**: if `φ` is an Orlicz
$N$-function, `ξ` satisfies `IsPhiSubGaussianWith φ Eh mLower mUpper ξ`,
`0 < subGaussianTau φ Eh mLower mUpper ξ`, and `0 < ε`, then
`V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) ≤
  2 * exp (-realConvexConjugate φ (ε / subGaussianTau φ Eh mLower mUpper ξ))`. -/
theorem IsPhiSubGaussianWith.upperProb_union_tail_le_subGaussianTau
    {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    (htau : 0 < subGaussianTau φ Eh mLower mUpper ξ) {ε : ℝ} (hε : 0 < ε) :
    V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) ≤
      2 * Real.exp (-realConvexConjugate φ (ε / subGaussianTau φ Eh mLower mUpper ξ)) :=
  (hξ.isPhiSubGaussianParam_of_subGaussianTau_le hφ htau le_rfl).upperProb_union_tail_le
    hφ hEh hVE hε

/-- **Degenerate scale vanishing tail theorem**: if `subGaussianTau φ Eh mLower mUpper ξ = 0` for an
Orlicz $N$-function `φ` and `0 < ε`, then
`V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) = 0`. -/
theorem IsPhiSubGaussianWith.upperProb_union_tail_eq_zero_of_subGaussianTau_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {φ : ℝ → ℝ} {𝓗 : Set (Ω → EReal)}
    {Eh : (Ω → EReal) → EReal} {V : Set Ω → ℝ} {mLower mUpper : ℝ} {ξ : Ω → ℝ}
    (hξ : IsPhiSubGaussianWith φ Eh mLower mUpper ξ) (hφ : IsNFunction φ)
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh)
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    (htau : subGaussianTau φ Eh mLower mUpper ξ = 0) {ε : ℝ} (hε : 0 < ε) :
    V ({ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}) = 0 := by
  set E : Set Ω := {ω | ε < ξ ω - mUpper} ∪ {ω | ξ ω - mLower < -ε}
  have hV : IsSubadditiveProb V := hEh.isSubadditiveProb_of_indicator_eq hVE
  have hEm : MeasurableSet E :=
    ((hξ.measurable.sub measurable_const) measurableSet_Ioi).union
      ((hξ.measurable.sub measurable_const) measurableSet_Iio)
  apply le_antisymm _ (hV.nonneg hEm)
  set ψ := realConvexConjugate φ
  have hψ : IsNFunction ψ := hφ.realConvexConjugate
  have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hψ.tendsto_div_atTop
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_le_self (hψ.nonneg y) hy
  have harg_top : Filter.Tendsto (fun n : ℕ ↦ ε * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hε
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-ψ (ε * ((n : ℝ) + 1))))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hψ_top.comp harg_top))
  refine ge_of_tendsto htend0 (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
  set b : ℝ := ((n : ℝ) + 1)⁻¹
  have hb : 0 < b := by positivity
  have hle : subGaussianTau φ Eh mLower mUpper ξ ≤ b := by rw [htau]; exact hb.le
  have htail := (hξ.isPhiSubGaussianParam_of_subGaussianTau_le hφ hb hle).upperProb_union_tail_le
    hφ hEh hVE hε
  have hdiv : ε / b = ε * ((n : ℝ) + 1) := div_inv_eq_mul ε ((n : ℝ) + 1)
  rwa [hdiv] at htail

end SubGaussianTau

end Papers.arxiv_2602_18175
