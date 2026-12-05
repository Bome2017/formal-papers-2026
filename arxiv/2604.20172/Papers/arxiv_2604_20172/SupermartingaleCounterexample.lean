module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2604_20172.BestOfBothWorlds
public import Papers.arxiv_2604_20172.OrabonaJunRegret
public import Papers.arxiv_2604_20172.RobbinsRegret

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Supermartingale vs. Martingale Counterexamples and Joint Non-Vacuity

Formalizes Appendix E (`\label{app:supermartingale}`, lines
831–885 of `Bounded_CR_Appendix.tex`) of `arXiv:2604.20172v3` together with a comprehensive joint
non-vacuity witness across all main mixtures and bounds in the paper.

## Main declarations

* Two-point mixture and `\label{eq:supermg-condition}` equivalence:
  `twoPointWealth`, `twoPointWealth_def`, `twoPointWealth_zero`, `skewCoeff`, `skewCoeff_def`,
  `skewCoeff_zero`, `twoPointWealth_succ`, `coordFiltration`, `coordFiltration_zero`,
  `coordFiltration_succ`, `twoPoint_supermartingale_step_iff`, `twoPoint_martingale_step_iff`,
  `twoPoint_isTestMartingale_of_condExp_eq`.
* Continuous-mixture skew coefficient and one-step recursion:
  `continuousSkewCoeff`, `continuousSkewCoeff_def`, `continuousSkewCoeff_zero`,
  `mixtureWealth_succ`.
* Adaptive `{0, 1}^ℕ` counterexample laws via `Kernel.trajMeasure`:
  `prefixExt`, `prefixExt_def`, `skewStepKernelOf`, `skewStepKernelOf_def`,
  `instIsMarkovKernelSkewStepKernelOf`, `skewLawOf`, `skewLawOf_def`,
  `instIsProbabilityMeasureSkewLawOf`, `measurable_skewCoeff_prefixExt`, `skewStepKernel`,
  `instIsMarkovKernelSkewStepKernel`, `counterexampleLaw`,
  `instIsProbabilityMeasureCounterexampleLaw`, `ae_mem_zero_one_counterexampleLaw`,
  `condExp_coord_counterexampleLaw`, `counterexampleLaw_not_condExp_const`,
  `measurable_continuousSkewCoeff_prefixExt`, `continuousCounterexampleLaw`,
  `continuousCounterexampleLaw_def`, `instIsProbabilityMeasureContinuousCounterexampleLaw`,
  `ae_mem_zero_one_continuousCounterexampleLaw`, `condExp_coord_continuousCounterexampleLaw`,
  `continuousCounterexampleLaw_not_condExp_const`.
* NSM vs. NM separations and joint witness:
  `twoPoint_isTestSupermartingale_counterexampleLaw`, `twoPoint_not_martingale_counterexampleLaw`,
  `exists_counterexampleLaw_testSupermartingale_not_martingale`,
  `mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw`,
  `mixtureWealth_not_martingale_continuousCounterexampleLaw`,
  `exists_continuous_mixtures_testSupermartingale_not_martingale`,
  `exists_nontrivial_joint_domain_example`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix E, lines 831–852:
  `twoPoint_supermartingale_step_iff`, `twoPoint_martingale_step_iff`,
  `twoPoint_isTestMartingale_of_condExp_eq`.
* Appendix E, lines 855–883 (`m₀ + δ · sign(A_{n-1})` with `sign(0) = 0`):
  `counterexampleLaw`, `condExp_coord_counterexampleLaw`, `counterexampleLaw_not_condExp_const`,
  `twoPoint_isTestSupermartingale_counterexampleLaw`, `twoPoint_not_martingale_counterexampleLaw`,
  `exists_counterexampleLaw_testSupermartingale_not_martingale`.
* Appendix E, line 884 (continuous mixtures): `continuousSkewCoeff`, `mixtureWealth_succ`,
  `continuousCounterexampleLaw`, `condExp_coord_continuousCounterexampleLaw`,
  `continuousCounterexampleLaw_not_condExp_const`,
  `mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw`,
  `mixtureWealth_not_martingale_continuousCounterexampleLaw`, and
  `exists_continuous_mixtures_testSupermartingale_not_martingale` covering `uniformMixtureWealth`,
  `robbinsMixtureWealth`, `bobWealth`, and `ojMixtureWealth`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology Papers.arxiv_2604_20172

/-! ### Two-point wealth, `eq:supermg-condition` equivalence, and continuous skew coefficient -/

/-- Two-point mixture wealth `W_n = π₀ W_n(λ₁) + (1 - π₀) W_n(λ₂)` (`app:supermartingale`). -/
@[expose]
noncomputable def twoPointWealth (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  pi₀ * singleBetWealth X m₀ lam₁ n + (1 - pi₀) * singleBetWealth X m₀ lam₂ n

/-- Definitional unfolding of `twoPointWealth`. -/
theorem twoPointWealth_def (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    twoPointWealth pi₀ lam₁ lam₂ m₀ X n =
      pi₀ * singleBetWealth X m₀ lam₁ n + (1 - pi₀) * singleBetWealth X m₀ lam₂ n := by rfl

/-- Initial value `twoPointWealth pi₀ lam₁ lam₂ m₀ X 0 = 1`. -/
@[simp] theorem twoPointWealth_zero (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) :
    twoPointWealth pi₀ lam₁ lam₂ m₀ X 0 = 1 := by simp [twoPointWealth_def]

/-- Predictable skew coefficient `A_n = π₀ W_n(λ₁) λ₁ + (1 - π₀) W_n(λ₂) λ₂`. -/
@[expose]
noncomputable def skewCoeff (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  pi₀ * singleBetWealth X m₀ lam₁ n * lam₁ + (1 - pi₀) * singleBetWealth X m₀ lam₂ n * lam₂

/-- Definitional unfolding of `skewCoeff`. -/
theorem skewCoeff_def (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    skewCoeff pi₀ lam₁ lam₂ m₀ X n = pi₀ * singleBetWealth X m₀ lam₁ n * lam₁ +
      (1 - pi₀) * singleBetWealth X m₀ lam₂ n * lam₂ := by rfl

/-- Initial skew coefficient `skewCoeff pi₀ lam₁ lam₂ m₀ X 0 = π₀ λ₁ + (1 - π₀) λ₂`. -/
@[simp] theorem skewCoeff_zero (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) :
    skewCoeff pi₀ lam₁ lam₂ m₀ X 0 = pi₀ * lam₁ + (1 - pi₀) * lam₂ := by simp [skewCoeff_def]

/-- One-step drift identity `W_{n+1} = W_n - A_n (X_n - m₀)`. -/
theorem twoPointWealth_succ (pi₀ lam₁ lam₂ m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    twoPointWealth pi₀ lam₁ lam₂ m₀ X (n + 1) =
      twoPointWealth pi₀ lam₁ lam₂ m₀ X n - skewCoeff pi₀ lam₁ lam₂ m₀ X n * (X n - m₀) := by
  simp only [twoPointWealth_def, skewCoeff_def, singleBetWealth_succ]; ring

/-- Pre-observation filtration on `ℕ → ℝ`: `0 ↦ ⊥`, `n + 1 ↦ Filtration.piLE n`. -/
@[expose]
noncomputable def coordFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq | 0 => ⊥ | n + 1 => Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Filtration.piLE.mono (Nat.succ_le_succ_iff.mp hij)
  le' i := by cases i with | zero => exact bot_le | succ i => exact Filtration.piLE.le i

/-- At index `0`, `coordFiltration 0 = ⊥`. -/
theorem coordFiltration_zero : coordFiltration 0 = ⊥ := by rfl

/-- At successor index `n + 1`, `coordFiltration (n + 1) = Filtration.piLE n`. -/
theorem coordFiltration_succ (n : ℕ) :
    coordFiltration (n + 1) = Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n := by rfl

private lemma sm_coord (n : ℕ) :
    StronglyMeasurable[coordFiltration (n + 1)] (fun ω : ℕ → ℝ ↦ ω n) := by
  rw [coordFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
  let f : (ℕ → ℝ) → (Π _ : Finset.Iic n, ℝ) := Preorder.frestrictLe n
  have hf : Measurable[MeasurableSpace.pi.comap f] f := measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_pi_apply ⟨n, mem_Iic.mpr le_rfl⟩).comp hf).stronglyMeasurable

private lemma adapted_sbw (m₀ lam : ℝ) :
    StronglyAdapted coordFiltration (fun n (ω : ℕ → ℝ) ↦ singleBetWealth ω m₀ lam n) := by
  rw [show (fun n (ω : ℕ → ℝ) ↦ singleBetWealth ω m₀ lam n) =
    bettingWealthProcess (fun i (ω : ℕ → ℝ) ↦ ω i) (fun _ _ ↦ -lam) m₀ from by
    ext n ω; simp only [singleBetWealth_def, bettingWealthProcess_eq_prod]
    exact prod_congr rfl fun i _ ↦ by ring]
  exact stronglyAdapted_bettingWealthProcess sm_coord fun _ ↦ stronglyMeasurable_const

private lemma twoPoint_condExp_succ_eq {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {pi₀ lam₁ lam₂ m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hX_range : ∀ k, ∀ᵐ ω ∂P, ω k ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) P ∧
      P[fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω (n + 1) | coordFiltration n] =ᵐ[P]
        fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n -
          skewCoeff pi₀ lam₁ lam₂ m₀ ω n * P[fun ω' ↦ ω' n - m₀ | coordFiltration n] ω := by
  have hae_all : ∀ᵐ ω ∂P, ∀ i, ω i ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hbl := betaLow_pos hm0 hm1
  have hB_nn : 0 ≤ (1 + 1 / betaLow m₀) ^ n := pow_nonneg (by positivity) n
  have hsb_bdd : ∀ lam ∈ betInterval m₀, ∀ᵐ ω ∂P,
      0 ≤ singleBetWealth ω m₀ lam n ∧ singleBetWealth ω m₀ lam n ≤ (1 + 1 / betaLow m₀) ^ n :=
    fun lam hlam ↦ hae_all.mono fun ω hω ↦ ⟨singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hω i) hlam,
      (singleBetWealth_le_optimalWealth hlam).trans
        (optimalWealth_le_pow hm0 hm1 (fun i _ ↦ hω i))⟩
  have hadp :
      StronglyAdapted coordFiltration (fun k ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω k) :=
    fun k ↦ (((adapted_sbw m₀ lam₁ k).const_mul pi₀).add
      ((adapted_sbw m₀ lam₂ k).const_mul (1 - pi₀)))
  have hint_W : Integrable (fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) P :=
    Integrable.of_bound ((hadp n).mono (coordFiltration.le n)).aestronglyMeasurable
      ((1 + 1 / betaLow m₀) ^ n) (by
        filter_upwards [hsb_bdd lam₁ hlam₁, hsb_bdd lam₂ hlam₂] with ω ⟨h10, h1u⟩ ⟨h20, h2u⟩
        rw [twoPointWealth_def, norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg hpi0 h10)
          (mul_nonneg (sub_nonneg.mpr hpi1) h20))]; nlinarith)
  refine ⟨hint_W, ?_⟩
  let A : (ℕ → ℝ) → ℝ := fun ω ↦ skewCoeff pi₀ lam₁ lam₂ m₀ ω n
  let Y : (ℕ → ℝ) → ℝ := fun ω ↦ ω n - m₀
  have hA_m : StronglyMeasurable[coordFiltration n] A :=
    (((adapted_sbw m₀ lam₁ n).const_mul pi₀).mul_const lam₁).add
      (((adapted_sbw m₀ lam₂ n).const_mul (1 - pi₀)).mul_const lam₂)
  have hY_int : Integrable Y P :=
    (Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable (hX_range n)).sub
      (integrable_const m₀)
  have hAY_int : Integrable (A * Y) P := Integrable.of_bound
    (((hA_m.mono (coordFiltration.le n)).aestronglyMeasurable).mul hY_int.aestronglyMeasurable)
    ((|lam₁| + |lam₂|) * (1 + 1 / betaLow m₀) ^ n) (by
      filter_upwards [hsb_bdd lam₁ hlam₁, hsb_bdd lam₂ hlam₂, hae_all] with
        ω ⟨h10, h1u⟩ ⟨h20, h2u⟩ hω
      have hY_abs : |Y ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hω n).1], by linarith [(hω n).2]⟩
      have hA_abs : |A ω| ≤ (|lam₁| + |lam₂|) * (1 + 1 / betaLow m₀) ^ n := by
        have ht1 := mul_le_mul_of_nonneg_right (by nlinarith :
          pi₀ * singleBetWealth ω m₀ lam₁ n ≤ (1 + 1 / betaLow m₀) ^ n) (abs_nonneg lam₁)
        have ht2 := mul_le_mul_of_nonneg_right (by nlinarith :
          (1 - pi₀) * singleBetWealth ω m₀ lam₂ n ≤ (1 + 1 / betaLow m₀) ^ n) (abs_nonneg lam₂)
        calc |A ω| ≤ |pi₀ * singleBetWealth ω m₀ lam₁ n * lam₁| +
              |(1 - pi₀) * singleBetWealth ω m₀ lam₂ n * lam₂| := abs_add_le _ _
          _ = pi₀ * singleBetWealth ω m₀ lam₁ n * |lam₁| +
              (1 - pi₀) * singleBetWealth ω m₀ lam₂ n * |lam₂| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpi0, abs_of_nonneg h10,
                abs_of_nonneg (sub_nonneg.mpr hpi1), abs_of_nonneg h20]
          _ ≤ (|lam₁| + |lam₂|) * (1 + 1 / betaLow m₀) ^ n := by linarith
      rw [Pi.mul_apply, norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hY_abs).trans hA_abs)
  rw [show (fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω (n + 1)) =
      (fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) - A * Y from
    funext fun ω ↦ twoPointWealth_succ pi₀ lam₁ lam₂ m₀ ω n]
  refine (condExp_sub hint_W hAY_int _).trans ?_
  have hW_id : P[fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n | coordFiltration n] =
      fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n :=
    condExp_of_stronglyMeasurable (coordFiltration.le n) (hadp n) hint_W
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hA_m hAY_int hY_int] with ω hp
  rw [hW_id, Pi.sub_apply, hp, Pi.mul_apply]

/-- General Appendix E supermartingale-step equivalence:
under any `[0, 1]`-valued probability law `P`, `E_P[W_{n+1} | ℱ_n] ≤ W_n` a.s. holds iff
`0 ≤ A_n · E_P[X_n - m₀ | ℱ_n]` a.s. -/
theorem twoPoint_supermartingale_step_iff {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {pi₀ lam₁ lam₂ m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hX_range : ∀ k, ∀ᵐ ω ∂P, ω k ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (P[fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω (n + 1) | coordFiltration n] ≤ᵐ[P]
        fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) ↔
      ∀ᵐ ω ∂P, 0 ≤ skewCoeff pi₀ lam₁ lam₂ m₀ ω n *
        P[fun ω' ↦ ω' n - m₀ | coordFiltration n] ω := by
  have hce := (twoPoint_condExp_succ_eq hm0 hm1 hpi0 hpi1 hlam₁ hlam₂ hX_range n).2
  constructor <;> intro h <;> filter_upwards [hce, h] with ω h1 h2 <;> linarith

/-- General Appendix E martingale-step equivalence:
under any `[0, 1]`-valued probability law `P`, `E_P[W_{n+1} | ℱ_n] = W_n` a.s. holds iff
`A_n · E_P[X_n - m₀ | ℱ_n] = 0` a.s. -/
theorem twoPoint_martingale_step_iff {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {pi₀ lam₁ lam₂ m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hX_range : ∀ k, ∀ᵐ ω ∂P, ω k ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (P[fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω (n + 1) | coordFiltration n] =ᵐ[P]
        fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) ↔
      ∀ᵐ ω ∂P, skewCoeff pi₀ lam₁ lam₂ m₀ ω n *
        P[fun ω' ↦ ω' n - m₀ | coordFiltration n] ω = 0 := by
  have hce := (twoPoint_condExp_succ_eq hm0 hm1 hpi0 hpi1 hlam₁ hlam₂ hX_range n).2
  constructor <;> intro h <;> filter_upwards [hce, h] with ω h1 h2 <;> linarith

/-- Under any conditional mean-`m₀` law on `[0, 1]^ℕ`, `twoPointWealth` is a test martingale. -/
theorem twoPoint_isTestMartingale_of_condExp_eq {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {pi₀ lam₁ lam₂ m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) coordFiltration P := by
  have hX_int : ∀ n, Integrable (fun ω : ℕ → ℝ ↦ ω n) P := fun n ↦
    Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable (hX_range n)
  have htm : ∀ lam ∈ betInterval m₀,
      IsTestMartingale (fun n (ω : ℕ → ℝ) ↦ singleBetWealth ω m₀ lam n) coordFiltration P :=
    fun lam hlam ↦ by
      rw [show (fun n (ω : ℕ → ℝ) ↦ singleBetWealth ω m₀ lam n) =
        bettingWealthProcess (fun i ω ↦ ω i) (fun _ _ ↦ -lam) m₀ from by
        ext n ω; simp only [singleBetWealth_def, bettingWealthProcess_eq_prod]
        exact prod_congr rfl fun i _ ↦ by ring]
      refine isTestMartingale_bettingWealthProcess sm_coord hX_int
        (fun _ ↦ stronglyMeasurable_const) (fun n ↦ ?_) hcond
      filter_upwards [hX_range n] with ω hω
      simpa only [Pi.zero_apply, neg_mul, sub_eq_add_neg] using
        one_sub_mul_nonneg hm0 hm1 hlam hω
  have h1 := htm lam₁ hlam₁; have h2 := htm lam₂ hlam₂
  refine ⟨(h1.martingale.smul pi₀).add (h2.martingale.smul (1 - pi₀)), fun n ↦ ?_, by simp⟩
  filter_upwards [h1.ae_nonneg n, h2.ae_nonneg n] with ω ha hb
  exact add_nonneg (mul_nonneg hpi0 ha) (mul_nonneg (sub_nonneg.mpr hpi1) hb)

/-- Predictable skew coefficient `A_n = ∫_{I_{m₀}} W_n(λ) λ π(λ) dλ` for a continuous
mixture density `π`. -/
@[expose]
noncomputable def continuousSkewCoeff (pi : ℝ → ℝ) (m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n * lam * pi lam

/-- Definitional unfolding of `continuousSkewCoeff`. -/
theorem continuousSkewCoeff_def (pi : ℝ → ℝ) (m₀ : ℝ) (X : ℕ → ℝ) (n : ℕ) :
    continuousSkewCoeff pi m₀ X n =
      ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n * lam * pi lam := by rfl

/-- Initial continuous skew coefficient `A_0 = ∫_{I_{m₀}} λ π(λ) dλ`. -/
@[simp] theorem continuousSkewCoeff_zero (pi : ℝ → ℝ) (m₀ : ℝ) (X : ℕ → ℝ) :
    continuousSkewCoeff pi m₀ X 0 = ∫ lam in betInterval m₀, lam * pi lam := by
  simp [continuousSkewCoeff_def]

/-- One-step drift identity `W_{n+1} = W_n - A_n (X_n - m₀)` for continuous mixtures. -/
theorem mixtureWealth_succ {pi : ℝ → ℝ} {m₀ : ℝ} (hpi_int : IntegrableOn pi (betInterval m₀))
    (X : ℕ → ℝ) (n : ℕ) :
    mixtureWealth pi X m₀ (n + 1) =
      mixtureWealth pi X m₀ n - continuousSkewCoeff pi m₀ X n * (X n - m₀) := by
  have h1 : IntegrableOn (fun lam ↦ singleBetWealth X m₀ lam n * pi lam) (betInterval m₀) :=
    hpi_int.continuousOn_mul (continuous_singleBetWealth X m₀ n).continuousOn
      (isCompact_betInterval m₀)
  have h2 : IntegrableOn (fun lam ↦ singleBetWealth X m₀ lam n * lam * pi lam)
      (betInterval m₀) :=
    hpi_int.continuousOn_mul ((continuous_singleBetWealth X m₀ n).mul continuous_id).continuousOn
      (isCompact_betInterval m₀)
  have hpt : (fun lam ↦ singleBetWealth X m₀ lam (n + 1) * pi lam) =
      fun lam ↦ singleBetWealth X m₀ lam n * pi lam -
        singleBetWealth X m₀ lam n * lam * pi lam * (X n - m₀) := by
    ext lam; rw [singleBetWealth_succ]; ring
  rw [mixtureWealth_def, mixtureWealth_def, continuousSkewCoeff_def, hpt,
    integral_sub h1 (h2.mul_const (X n - m₀)), integral_mul_const]

/-! ### Shared adaptive Bernoulli law `skewLawOf` on `{0, 1}^ℕ` and specializations -/

/-- Prefix extension of a finite trajectory `Π _ : Finset.Iic n, ℝ` to `ℕ → ℝ` (padded by `0`). -/
@[expose]
def prefixExt (n : ℕ) (u : Π _ : Finset.Iic n, ℝ) (i : ℕ) : ℝ :=
  if h : i ≤ n then u ⟨i, mem_Iic.mpr h⟩ else 0

/-- Definitional unfolding of `prefixExt`. -/
theorem prefixExt_def (n : ℕ) (u : Π _ : Finset.Iic n, ℝ) (i : ℕ) :
    prefixExt n u i = if h : i ≤ n then u ⟨i, mem_Iic.mpr h⟩ else 0 := by rfl

private lemma mem_unitInterval_add_mul_sign {m₀ δ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (a : ℝ) : m₀ + δ * Real.sign a ∈ Icc (0 : ℝ) 1 := by
  have h1 : δ < m₀ := hδ.2.trans_le (min_le_left m₀ (1 - m₀))
  have h2 : δ < 1 - m₀ := hδ.2.trans_le (min_le_right m₀ (1 - m₀))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha]; exact ⟨by linarith, by linarith [hδ.1]⟩
  · rw [Real.sign_zero, mul_zero, add_zero]; exact ⟨hm0.le, hm1.le⟩
  · rw [Real.sign_of_pos ha]; exact ⟨by linarith [hδ.1], by linarith⟩

/-- Generic transition kernel selecting `Ber(1, 0, m₀ + δ * Real.sign A)` at each step. -/
@[expose]
noncomputable def skewStepKernelOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (k : ℕ) : Kernel (Π _ : Finset.Iic k, ℝ) ℝ where
  toFun u := bernoulliMeasure 1 0
    ⟨m₀ + δ * Real.sign (A (prefixExt k u) (k + 1)),
      by exact mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩
  measurable' := by
    let pMinus : unitInterval := ⟨m₀ - δ, ⟨by linarith [hδ.2.le.trans (min_le_left m₀ (1 - m₀))],
      by linarith [hδ.1]⟩⟩
    let pPlus : unitInterval := ⟨m₀ + δ, ⟨by linarith [hδ.1],
      by linarith [hδ.2.le.trans (min_le_right m₀ (1 - m₀))]⟩⟩
    let pZero : unitInterval := ⟨m₀, ⟨hm0.le, hm1.le⟩⟩
    have heq : (fun u : Π _ : Finset.Iic k, ℝ ↦ bernoulliMeasure (1 : ℝ) (0 : ℝ)
        ⟨m₀ + δ * Real.sign (A (prefixExt k u) (k + 1)),
          by exact mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩) =
        fun u ↦ if A (prefixExt k u) (k + 1) < 0 then bernoulliMeasure 1 0 pMinus
          else if 0 < A (prefixExt k u) (k + 1) then bernoulliMeasure 1 0 pPlus
          else bernoulliMeasure 1 0 pZero := by
      refine funext fun u ↦ ?_
      rcases lt_trichotomy (A (prefixExt k u) (k + 1)) 0 with ha | ha | ha
      · simp only [ha, ↓reduceIte]; congr 1; apply Subtype.ext; dsimp only
        rw [Real.sign_of_neg ha]; ring
      · simp only [ha, lt_self_iff_false, ↓reduceIte]
        congr 1; apply Subtype.ext; dsimp only; rw [Real.sign_zero]; ring
      · simp only [not_lt.mpr ha.le, ↓reduceIte, ha]
        congr 1; apply Subtype.ext; dsimp only; rw [Real.sign_of_pos ha]; ring
    rw [heq]
    exact Measurable.ite (measurableSet_lt (hA_meas k) measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const (hA_meas k)) measurable_const
        measurable_const)

/-- Definitional unfolding of `skewStepKernelOf`. -/
theorem skewStepKernelOf_def (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (k : ℕ) (u : Π _ : Finset.Iic k, ℝ) :
    skewStepKernelOf A m₀ δ hm0 hm1 hδ hA_meas k u =
      bernoulliMeasure 1 0 ⟨m₀ + δ * Real.sign (A (prefixExt k u) (k + 1)),
        by exact mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩ := by rfl

/-- `skewStepKernelOf` is a Markov kernel at every step `k`. -/
scoped instance instIsMarkovKernelSkewStepKernelOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (k : ℕ) : IsMarkovKernel (skewStepKernelOf A m₀ δ hm0 hm1 hδ hA_meas k) :=
  ⟨fun u ↦ by dsimp [skewStepKernelOf]; infer_instance⟩

/-- Generic adaptive Bernoulli law on `{0, 1}^ℕ ⊆ [0, 1]^ℕ` associated to skew process `A`. -/
@[expose]
noncomputable def skewLawOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1))) :
    Measure (ℕ → ℝ) :=
  Kernel.trajMeasure
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨m₀ + δ * Real.sign (A (fun _ ↦ 0) 0),
      by exact mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩)
    (skewStepKernelOf A m₀ δ hm0 hm1 hδ hA_meas)

/-- Definitional unfolding of `skewLawOf`. -/
theorem skewLawOf_def (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1))) :
    skewLawOf A m₀ δ hm0 hm1 hδ hA_meas =
      Kernel.trajMeasure
        (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨m₀ + δ * Real.sign (A (fun _ ↦ 0) 0),
          by exact mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩)
        (skewStepKernelOf A m₀ δ hm0 hm1 hδ hA_meas) := by rfl

/-- `skewLawOf` is a probability measure on `ℕ → ℝ`. -/
scoped instance instIsProbabilityMeasureSkewLawOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1))) :
    IsProbabilityMeasure (skewLawOf A m₀ δ hm0 hm1 hδ hA_meas) := by
  dsimp [skewLawOf]; infer_instance

private lemma map_zero_skewLawOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1))) :
    (skewLawOf A m₀ δ hm0 hm1 hδ hA_meas).map (fun ω ↦ ω 0) =
      bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨m₀ + δ * Real.sign (A (fun _ ↦ 0) 0),
        mem_unitInterval_add_mul_sign hm0 hm1 hδ _⟩ := by
  let e₀ := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)
  have hcoord : (fun ω : ℕ → ℝ ↦ ω 0) = e₀ ∘ Preorder.frestrictLe 0 := by
    ext ω; change ω 0 = (Preorder.frestrictLe 0 ω) (default : Finset.Iic 0)
    rw [Subsingleton.elim (default : Finset.Iic 0) ⟨0, mem_Iic.mpr le_rfl⟩]; rfl
  dsimp only [skewLawOf, Kernel.trajMeasure]
  rw [hcoord, ← Measure.map_map e₀.measurable (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e₀.measurable e₀.symm.measurable,
    e₀.self_comp_symm, Measure.map_id]

private lemma ae_mem_zero_one_skewLawOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (n : ℕ) :
    ∀ᵐ ω ∂skewLawOf A m₀ δ hm0 hm1 hδ hA_meas, ω n ∈ ({0, 1} : Set ℝ) := by
  have hm01 : MeasurableSet ({0, 1} : Set ℝ) := (measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)
  have hber : ∀ p : unitInterval, bernoulliMeasure (1 : ℝ) (0 : ℝ) p ({0, 1} : Set ℝ)ᶜ = 0 :=
    fun p ↦ (prob_compl_eq_zero_iff hm01).mpr (bernoulliMeasure_apply_of_mem_of_mem p hm01
      (mem_insert_of_mem 0 rfl) (mem_insert 0 {1}))
  rw [ae_iff]; cases n with
  | zero =>
    change (skewLawOf A m₀ δ hm0 hm1 hδ hA_meas) ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹'
      ({0, 1} : Set ℝ)ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) hm01.compl, map_zero_skewLawOf]; exact hber _
  | succ k =>
    have hpre : {ω : ℕ → ℝ | ω (k + 1) ∉ ({0, 1} : Set ℝ)} =
        (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹' (univ ×ˢ ({0, 1} : Set ℝ)ᶜ) := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply ((Preorder.measurable_frestrictLe k).prodMk
      (measurable_pi_apply (k + 1))) (MeasurableSet.univ.prod hm01.compl)]
    dsimp only [skewLawOf]
    rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod MeasurableSet.univ hm01.compl]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ by
      dsimp [skewStepKernelOf]; exact hber _)

private lemma ae_Icc_skewLawOf (A : (ℕ → ℝ) → ℕ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1))) :
    ∀ᵐ ω ∂skewLawOf A m₀ δ hm0 hm1 hδ hA_meas, ∀ i, ω i ∈ Icc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    (ae_mem_zero_one_skewLawOf A m₀ δ hm0 hm1 hδ hA_meas i).mono fun _ h ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num

private lemma condExp_coord_skewLawOf {A : (ℕ → ℝ) → ℕ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_dep : ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) → A ω₁ n = A ω₂ n)
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (n : ℕ) :
    let P := skewLawOf A m₀ δ hm0 hm1 hδ hA_meas
    P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P]
      fun ω ↦ m₀ + δ * Real.sign (A ω n) := by
  intro P
  have hint : Integrable (fun ω : ℕ → ℝ ↦ ω n) P :=
    Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable
      ((ae_Icc_skewLawOf A m₀ δ hm0 hm1 hδ hA_meas).mono fun _ h ↦ h n)
  cases n with
  | zero =>
    rw [coordFiltration_zero, condExp_bot]
    refine Eventually.of_forall fun ω ↦ ?_
    have himap : ∫ ω, ω 0 ∂P = ∫ x, x ∂(P.map (fun ω : ℕ → ℝ ↦ ω 0)) :=
      (integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun x : ℝ ↦ x)
        (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
    rw [himap, map_zero_skewLawOf, integral_bernoulliMeasure]
    have h0 : A ω 0 = A (fun _ ↦ 0) 0 :=
      hA_dep 0 ω (fun _ ↦ 0) fun _ h ↦ absurd h (Nat.not_lt_zero _)
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, h0]
  | succ k =>
    rw [coordFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
    have hcd := condExp_ae_eq_integral_condDistrib' (Preorder.measurable_frestrictLe k) hint
    have hae_k : ∀ᵐ ω ∂P, condDistrib (fun ω ↦ ω (k + 1)) (Preorder.frestrictLe k) P
        (Preorder.frestrictLe k ω) = skewStepKernelOf A m₀ δ hm0 hm1 hδ hA_meas k
        (Preorder.frestrictLe k ω) := by
      dsimp only [P, skewLawOf]
      exact ae_of_ae_map (Preorder.measurable_frestrictLe k).aemeasurable
        Kernel.condDistrib_trajMeasure
    filter_upwards [hcd, hae_k] with ω h1 h2
    have hpe : A (prefixExt k (Preorder.frestrictLe k ω)) (k + 1) = A ω (k + 1) :=
      hA_dep (k + 1) _ ω fun i hi ↦ by simp [prefixExt_def, Nat.lt_succ_iff.mp hi]
    rw [h1, h2]; dsimp [skewStepKernelOf]; rw [integral_bernoulliMeasure]; dsimp only
    rw [hpe]; simp only [smul_eq_mul, mul_one, mul_zero, add_zero]

private lemma stronglyMeasurable_skewLawOf_coeff {A : (ℕ → ℝ) → ℕ → ℝ}
    (hA_dep : ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) → A ω₁ n = A ω₂ n)
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (n : ℕ) : StronglyMeasurable[coordFiltration n] (fun ω ↦ A ω n) := by
  cases n with
  | zero =>
    rw [show (fun ω ↦ A ω 0) = fun _ ↦ A (fun _ ↦ 0) 0 from
      funext fun ω ↦ hA_dep 0 ω (fun _ ↦ 0) fun _ h ↦ absurd h (Nat.not_lt_zero _)]
    exact stronglyMeasurable_const
  | succ k =>
    rw [coordFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
    rw [show (fun ω ↦ A ω (k + 1)) =
        (fun u ↦ A (prefixExt k u) (k + 1)) ∘ Preorder.frestrictLe k from
      funext fun ω ↦ (hA_dep (k + 1) _ ω fun i hi ↦ by
        simp [prefixExt_def, Nat.lt_succ_iff.mp hi]).symm]
    exact ((hA_meas k).comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable

private lemma skewLawOf_ce_succ {W A : (ℕ → ℝ) → ℕ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hsucc : ∀ ω n, W ω (n + 1) = W ω n - A ω n * (ω n - m₀))
    (hW_adp : StronglyAdapted coordFiltration (fun n ω ↦ W ω n))
    (hA_dep : ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) → A ω₁ n = A ω₂ n)
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (hW_bdd : ∀ n, ∃ C, ∀ ω, (∀ i, ω i ∈ Icc (0 : ℝ) 1) → |W ω n| ≤ C)
    (hA_bdd : ∀ n, ∃ C, ∀ ω, (∀ i, ω i ∈ Icc (0 : ℝ) 1) → |A ω n| ≤ C) (n : ℕ) :
    let P := skewLawOf A m₀ δ hm0 hm1 hδ hA_meas
    Integrable (fun ω ↦ W ω n) P ∧
      P[fun ω ↦ W ω (n + 1) | coordFiltration n] =ᵐ[P] fun ω ↦ W ω n - δ * |A ω n| := by
  intro P
  have hae_all := ae_Icc_skewLawOf A m₀ δ hm0 hm1 hδ hA_meas
  obtain ⟨CW, hCW⟩ := hW_bdd n
  obtain ⟨CA, hCA⟩ := hA_bdd n
  have hint_W : Integrable (fun ω ↦ W ω n) P := Integrable.of_bound
    ((hW_adp n).mono (coordFiltration.le n)).aestronglyMeasurable CW
    (hae_all.mono fun ω hω ↦ by rw [norm_eq_abs]; exact hCW ω hω)
  refine ⟨hint_W, ?_⟩
  let A_n : (ℕ → ℝ) → ℝ := fun ω ↦ A ω n
  let Y : (ℕ → ℝ) → ℝ := fun ω ↦ ω n - m₀
  have hA_m : StronglyMeasurable[coordFiltration n] A_n :=
    stronglyMeasurable_skewLawOf_coeff hA_dep hA_meas n
  have hY_int : Integrable Y P :=
    (Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable
      (hae_all.mono fun _ h ↦ h n)).sub (integrable_const m₀)
  have hAY_int : Integrable (A_n * Y) P := Integrable.of_bound
    (((hA_m.mono (coordFiltration.le n)).aestronglyMeasurable).mul hY_int.aestronglyMeasurable) CA
    (hae_all.mono fun ω hω ↦ by
      have hY_abs : |Y ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hω n).1], by linarith [(hω n).2]⟩
      rw [Pi.mul_apply, norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hY_abs).trans (hCA ω hω))
  rw [show (fun ω ↦ W ω (n + 1)) = (fun ω ↦ W ω n) - A_n * Y from funext fun ω ↦ hsucc ω n]
  refine (condExp_sub hint_W hAY_int _).trans ?_
  have hW_id : P[fun ω ↦ W ω n | coordFiltration n] = fun ω ↦ W ω n :=
    condExp_of_stronglyMeasurable (coordFiltration.le n) (hW_adp n) hint_W
  have hY_cond : P[Y | coordFiltration n] =ᵐ[P]
      fun ω ↦ (m₀ + δ * Real.sign (A_n ω)) - m₀ :=
    (condExp_sub (Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable
      (hae_all.mono fun _ h ↦ h n)) (integrable_const m₀) _).trans (by
        filter_upwards [condExp_coord_skewLawOf hm0 hm1 hδ hA_dep hA_meas n] with ω hc
        simp only [Pi.sub_apply, condExp_const (coordFiltration.le n) m₀]
        dsimp only [A_n]; rw [hc])
  have hpull := condExp_mul_of_stronglyMeasurable_left hA_m hAY_int hY_int
  filter_upwards [hpull, hY_cond] with ω hp hy
  rw [hW_id, Pi.sub_apply, hp, Pi.mul_apply, hy]; dsimp only [A_n]
  rcases lt_trichotomy (A ω n) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [heq, Real.sign_zero, abs_zero]; ring
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private lemma skewLawOf_not_condExp_const {A : (ℕ → ℝ) → ℕ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hA_dep : ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) → A ω₁ n = A ω₂ n)
    (hA_meas : ∀ k, Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦ A (prefixExt k u) (k + 1)))
    (hA_nz : A (fun _ ↦ 0) 0 ≠ 0 ∨
      ∀ᵐ ω ∂skewLawOf A m₀ δ hm0 hm1 hδ hA_meas, A ω 1 ≠ 0) :
    let P := skewLawOf A m₀ δ hm0 hm1 hδ hA_meas
    ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀) := by
  intro P hcond
  have hne_sign : ∀ a, a ≠ 0 → m₀ + δ * Real.sign a ≠ m₀ := fun a ha h ↦
    (mul_eq_zero.mp (by linarith : δ * Real.sign a = 0)).elim hδ.1.ne'
      (Real.sign_eq_zero_iff.not.mpr ha)
  rcases hA_nz with h0 | h1
  · obtain ⟨ω, hc1, hc2⟩ :=
      ((condExp_coord_skewLawOf hm0 hm1 hδ hA_dep hA_meas 0).and (hcond 0)).exists
    have hA0 : A ω 0 = A (fun _ ↦ 0) 0 :=
      hA_dep 0 ω (fun _ ↦ 0) fun _ h ↦ absurd h (Nat.not_lt_zero _)
    exact hne_sign (A ω 0) (hA0.symm ▸ h0) (hc1.symm.trans hc2)
  · obtain ⟨ω, ⟨hc1, hc2⟩, hnz⟩ :=
      (((condExp_coord_skewLawOf hm0 hm1 hδ hA_dep hA_meas 1).and (hcond 1)).and h1).exists
    exact hne_sign (A ω 1) hnz (hc1.symm.trans hc2)

/-- Measurability of `u ↦ skewCoeff pi₀ lam₁ lam₂ m₀ (prefixExt n u) (n + 1)`. -/
theorem measurable_skewCoeff_prefixExt (pi₀ lam₁ lam₂ m₀ : ℝ) (n : ℕ) :
    Measurable (fun u : Π _ : Finset.Iic n, ℝ ↦
      skewCoeff pi₀ lam₁ lam₂ m₀ (prefixExt n u) (n + 1)) := by
  have hm : ∀ lam, Measurable (fun u : Π _ : Finset.Iic n, ℝ ↦
      singleBetWealth (prefixExt n u) m₀ lam (n + 1)) := fun lam ↦ by
    simp only [singleBetWealth_def]
    refine Finset.measurable_prod (range (n + 1)) fun i _ ↦ ?_
    have hcoord : Measurable (fun u : Π _ : Finset.Iic n, ℝ ↦ prefixExt n u i) := by
      by_cases hi : i ≤ n <;> simp only [prefixExt_def, hi, ↓reduceDIte]
      · exact measurable_pi_apply _
      · exact measurable_const
    exact measurable_const.sub (measurable_const.mul (hcoord.sub measurable_const))
  exact (((hm lam₁).const_mul pi₀).mul_const lam₁).add
    (((hm lam₂).const_mul (1 - pi₀)).mul_const lam₂)

/-- Step transition kernel for `\mathbf P_\delta` selecting
`Ber(1, 0, m₀ + δ * Real.sign A_n)`. -/
@[expose]
noncomputable def skewStepKernel (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
  skewStepKernelOf (skewCoeff pi₀ lam₁ lam₂ m₀) m₀ δ hm0 hm1 hδ
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀) n

/-- `skewStepKernel` is a Markov kernel at every step `n`. -/
scoped instance instIsMarkovKernelSkewStepKernel (pi₀ lam₁ lam₂ m₀ δ : ℝ) (hm0 : 0 < m₀)
    (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (n : ℕ) :
    IsMarkovKernel (skewStepKernel pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ n) :=
  instIsMarkovKernelSkewStepKernelOf (skewCoeff pi₀ lam₁ lam₂ m₀) m₀ δ hm0 hm1 hδ
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀) n

/-- Counterexample probability law `\mathbf P_\delta` on `{0, 1}^ℕ ⊆ [0, 1]^ℕ` constructed via
`Kernel.trajMeasure` and `bernoulliMeasure 1 0`. -/
@[expose]
noncomputable def counterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) : Measure (ℕ → ℝ) :=
  skewLawOf (skewCoeff pi₀ lam₁ lam₂ m₀) m₀ δ hm0 hm1 hδ
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀)

/-- `counterexampleLaw` is a probability measure on `ℕ → ℝ`. -/
scoped instance instIsProbabilityMeasureCounterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) :
    IsProbabilityMeasure (counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ) :=
  instIsProbabilityMeasureSkewLawOf (skewCoeff pi₀ lam₁ lam₂ m₀) m₀ δ hm0 hm1 hδ
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀)

/-- Under `counterexampleLaw`, every coordinate `ω n` lies in `{0, 1}` almost surely. -/
theorem ae_mem_zero_one_counterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (n : ℕ) :
    ∀ᵐ ω ∂counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ, ω n ∈ ({0, 1} : Set ℝ) :=
  ae_mem_zero_one_skewLawOf _ m₀ δ hm0 hm1 hδ (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀) n

private lemma skewCoeff_prefix_dep (pi₀ lam₁ lam₂ m₀ : ℝ) :
    ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) →
      skewCoeff pi₀ lam₁ lam₂ m₀ ω₁ n = skewCoeff pi₀ lam₁ lam₂ m₀ ω₂ n := fun n ω₁ ω₂ h ↦ by
  have hs : ∀ lam, singleBetWealth ω₁ m₀ lam n = singleBetWealth ω₂ m₀ lam n := fun lam ↦
    prod_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]
  simp only [skewCoeff_def, hs]

/-- Conditional expectation of `ω n` given `coordFiltration n` under `counterexampleLaw` equals
`m₀ + δ * Real.sign (skewCoeff pi₀ lam₁ lam₂ m₀ ω n)` almost surely. -/
theorem condExp_coord_counterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (n : ℕ) :
    (counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ)[fun ω ↦ ω n | coordFiltration n]
      =ᵐ[counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ]
      fun ω ↦ m₀ + δ * Real.sign (skewCoeff pi₀ lam₁ lam₂ m₀ ω n) :=
  condExp_coord_skewLawOf hm0 hm1 hδ (skewCoeff_prefix_dep pi₀ lam₁ lam₂ m₀)
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀) n

/-- Under `counterexampleLaw`, when `0 < pi₀ < 1` and `lam₁ ≠ 0 ∨ lam₂ ≠ 0`, `ω n` does not have
constant conditional expectation `m₀` at every step `n`. -/
theorem counterexampleLaw_not_condExp_const (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 < pi₀) (hpi1 : pi₀ < 1)
    (hlam : lam₁ ≠ 0 ∨ lam₂ ≠ 0) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) :
    let P := counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ
    ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀) := by
  refine skewLawOf_not_condExp_const hm0 hm1 hδ (skewCoeff_prefix_dep pi₀ lam₁ lam₂ m₀)
    (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀) ?_
  by_cases hA0 : skewCoeff pi₀ lam₁ lam₂ m₀ (fun _ ↦ 0) 0 = 0
  · refine Or.inr ?_
    simp only [skewCoeff_zero] at hA0
    have hq : 0 < pi₀ * lam₁ ^ 2 + (1 - pi₀) * lam₂ ^ 2 := by
      rcases hlam with hl₁ | hl₂
      · nlinarith [sq_pos_of_ne_zero hl₁, sq_nonneg lam₂]
      · nlinarith [sq_pos_of_ne_zero hl₂, sq_nonneg lam₁]
    filter_upwards [ae_mem_zero_one_counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ 0] with
      ω hω01 hω1
    have h1 : skewCoeff pi₀ lam₁ lam₂ m₀ ω 1 =
        -(pi₀ * lam₁ ^ 2 + (1 - pi₀) * lam₂ ^ 2) * (ω 0 - m₀) := by
      simp only [skewCoeff_def, singleBetWealth_def, prod_range_one]; linear_combination hA0
    rw [h1, mul_eq_zero, neg_eq_zero] at hω1
    rcases hω1 with hq0 | h0
    · linarith
    · simp only [mem_insert_iff, mem_singleton_iff] at hω01
      rcases hω01 with hz | ho <;> linarith
  · exact Or.inl hA0

/-- Measurability of `u ↦ continuousSkewCoeff pi m₀ (prefixExt k u) (k + 1)`. -/
theorem measurable_continuousSkewCoeff_prefixExt {pi : ℝ → ℝ} (hpi_meas : Measurable pi)
    (m₀ : ℝ) (k : ℕ) :
    Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦
      continuousSkewCoeff pi m₀ (prefixExt k u) (k + 1)) := by
  let F : ℝ → (Π _ : Finset.Iic k, ℝ) → ℝ := fun lam u ↦
    singleBetWealth (prefixExt k u) m₀ lam (k + 1) * lam * pi lam
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [F, Function.uncurry_def, singleBetWealth_def]
    have hprod : Measurable (fun p : ℝ × (Π _ : Finset.Iic k, ℝ) ↦
        ∏ i ∈ range (k + 1), (1 - p.1 * (prefixExt k p.2 i - m₀))) := by
      refine Finset.measurable_prod (range (k + 1)) fun i hi ↦ ?_
      have hle : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hcoord : Measurable (fun p : ℝ × (Π _ : Finset.Iic k, ℝ) ↦ prefixExt k p.2 i) := by
        simp only [prefixExt_def, hle, ↓reduceDIte]
        exact (measurable_pi_apply _).comp measurable_snd
      exact measurable_const.sub (measurable_fst.mul (hcoord.sub measurable_const))
    exact (hprod.mul measurable_fst).mul (hpi_meas.comp measurable_fst)
  simpa only [F, continuousSkewCoeff_def] using
    (MeasureTheory.StronglyMeasurable.integral_prod_left
      (μ := volume.restrict (betInterval m₀)) hF_meas.stronglyMeasurable).measurable

/-- Adaptive Bernoulli counterexample law `\mathbf P_\delta` on `{0, 1}^ℕ ⊆ [0, 1]^ℕ`
associated to a continuous mixture density `pi` (`Bounded_CR_Appendix.tex:884`). -/
@[expose]
noncomputable def continuousCounterexampleLaw (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) : Measure (ℕ → ℝ) :=
  skewLawOf (continuousSkewCoeff pi m₀) m₀ δ hm0 hm1 hδ
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀)

/-- Definitional unfolding of `continuousCounterexampleLaw`. -/
theorem continuousCounterexampleLaw_def (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) :
    continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas =
      skewLawOf (continuousSkewCoeff pi m₀) m₀ δ hm0 hm1 hδ
        (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀) := by rfl

/-- `continuousCounterexampleLaw` is a probability measure on `ℕ → ℝ`. -/
scoped instance instIsProbabilityMeasureContinuousCounterexampleLaw (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) :
    IsProbabilityMeasure (continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas) :=
  instIsProbabilityMeasureSkewLawOf (continuousSkewCoeff pi m₀) m₀ δ hm0 hm1 hδ
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀)

/-- Under `continuousCounterexampleLaw`, every coordinate `ω n` lies in `{0, 1}` a.s. -/
theorem ae_mem_zero_one_continuousCounterexampleLaw (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (n : ℕ) :
    ∀ᵐ ω ∂continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas,
      ω n ∈ ({0, 1} : Set ℝ) :=
  ae_mem_zero_one_skewLawOf _ m₀ δ hm0 hm1 hδ
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀) n

private lemma continuousSkewCoeff_prefix_dep (pi : ℝ → ℝ) (m₀ : ℝ) :
    ∀ n ω₁ ω₂, (∀ i < n, ω₁ i = ω₂ i) →
      continuousSkewCoeff pi m₀ ω₁ n = continuousSkewCoeff pi m₀ ω₂ n := fun n ω₁ ω₂ h ↦ by
  have hs : ∀ lam, singleBetWealth ω₁ m₀ lam n = singleBetWealth ω₂ m₀ lam n := fun lam ↦
    prod_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]
  simp only [continuousSkewCoeff_def, hs]

/-- Conditional expectation of `ω n` given `coordFiltration n` under `continuousCounterexampleLaw`
equals `m₀ + δ * Real.sign (continuousSkewCoeff pi m₀ ω n)` almost surely. -/
theorem condExp_coord_continuousCounterexampleLaw (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (n : ℕ) :
    (continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas)[fun ω ↦ ω n | coordFiltration n]
      =ᵐ[continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas]
      fun ω ↦ m₀ + δ * Real.sign (continuousSkewCoeff pi m₀ ω n) :=
  condExp_coord_skewLawOf hm0 hm1 hδ (continuousSkewCoeff_prefix_dep pi m₀)
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀) n

/-- Under `continuousCounterexampleLaw`, when `0 < ∫_{I_{m₀}} λ^2 π(λ) dλ`, `ω n` does not have
constant conditional expectation `m₀` at every step `n`. -/
theorem continuousCounterexampleLaw_not_condExp_const (pi : ℝ → ℝ) (m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (hpi_int : IntegrableOn pi (betInterval m₀))
    (hpi_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * pi lam) :
    let P := continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas
    ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀) := by
  refine skewLawOf_not_condExp_const hm0 hm1 hδ (continuousSkewCoeff_prefix_dep pi m₀)
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀) ?_
  by_cases hA0 : continuousSkewCoeff pi m₀ (fun _ ↦ 0) 0 = 0
  · refine Or.inr ?_
    rw [continuousSkewCoeff_zero] at hA0
    have h1 : IntegrableOn (fun lam ↦ lam * pi lam) (betInterval m₀) :=
      hpi_int.continuousOn_mul continuous_id.continuousOn (isCompact_betInterval m₀)
    filter_upwards [ae_mem_zero_one_continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas 0]
      with ω hω01 hω1
    have h2 : IntegrableOn (fun lam ↦ (ω 0 - m₀) * (lam ^ 2 * pi lam)) (betInterval m₀) :=
      (hpi_int.continuousOn_mul (continuous_id.pow 2).continuousOn
        (isCompact_betInterval m₀)).const_mul (ω 0 - m₀)
    have hpt : (fun lam ↦ singleBetWealth ω m₀ lam 1 * lam * pi lam) =
        fun lam ↦ lam * pi lam - (ω 0 - m₀) * (lam ^ 2 * pi lam) := by
      ext lam; simp only [singleBetWealth_def, prod_range_one]; ring
    rw [continuousSkewCoeff_def, hpt, integral_sub h1 h2, integral_const_mul, hA0, zero_sub,
      neg_eq_zero, mul_eq_zero] at hω1
    rcases hω1 with h0 | hq
    · simp only [mem_insert_iff, mem_singleton_iff] at hω01
      rcases hω01 with hz | ho <;> linarith
    · linarith
  · exact Or.inl hA0

/-! ### Two-point NSM vs. NM separation -/

private lemma twoPoint_ce_succ (pi₀ lam₁ lam₂ m₀ δ : ℝ) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) (n : ℕ) :
    let P := counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ
    Integrable (fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) P ∧
      P[fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω (n + 1) | coordFiltration n] =ᵐ[P]
        fun ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n - δ * |skewCoeff pi₀ lam₁ lam₂ m₀ ω n| := by
  intro P
  have hce := twoPoint_condExp_succ_eq (P := P) hm0 hm1 hpi0 hpi1 hlam₁ hlam₂
    (fun k ↦ (ae_Icc_skewLawOf _ m₀ δ hm0 hm1 hδ _).mono fun _ h ↦ h k) n
  refine ⟨hce.1, ?_⟩
  have hY_cond : P[fun ω ↦ ω n - m₀ | coordFiltration n] =ᵐ[P]
      fun ω ↦ (m₀ + δ * Real.sign (skewCoeff pi₀ lam₁ lam₂ m₀ ω n)) - m₀ := by
    have hae : ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1 :=
      (ae_Icc_skewLawOf _ m₀ δ hm0 hm1 hδ _).mono fun _ h ↦ h n
    refine (condExp_sub (Integrable.of_mem_Icc 0 1 (measurable_pi_apply n).aemeasurable hae)
      (integrable_const m₀) _).trans ?_
    filter_upwards [condExp_coord_counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ n] with ω hc
    change P[fun ω ↦ ω n | coordFiltration n] ω = _ at hc
    simp only [Pi.sub_apply, condExp_const (coordFiltration.le n) m₀]; rw [hc]
  filter_upwards [hce.2, hY_cond] with ω h1 h2
  rw [h1, h2]
  rcases lt_trichotomy (skewCoeff pi₀ lam₁ lam₂ m₀ ω n) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [heq, Real.sign_zero, abs_zero]; ring
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

/-- `twoPointWealth` is a test supermartingale under `counterexampleLaw` (`\mathbf P_\delta`). -/
theorem twoPoint_isTestSupermartingale_counterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 ≤ pi₀) (hpi1 : pi₀ ≤ 1)
    (hlam₁ : lam₁ ∈ betInterval m₀) (hlam₂ : lam₂ ∈ betInterval m₀)
    (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) :
    IsTestSupermartingale (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n)
      coordFiltration (counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ) := by
  have hprop := fun n ↦
    twoPoint_ce_succ pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hpi0 hpi1 hlam₁ hlam₂ hδ n
  have hadp :
      StronglyAdapted coordFiltration (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) :=
    fun k ↦ (((adapted_sbw m₀ lam₁ k).const_mul pi₀).add
      ((adapted_sbw m₀ lam₂ k).const_mul (1 - pi₀)))
  refine ⟨supermartingale_nat hadp (fun n ↦ (hprop n).1) fun n ↦ ?_, fun n ↦ ?_, by simp⟩
  · filter_upwards [(hprop n).2] with ω hω
    rw [hω]; linarith [mul_nonneg hδ.1.le (abs_nonneg (skewCoeff pi₀ lam₁ lam₂ m₀ ω n))]
  · filter_upwards [ae_Icc_skewLawOf (skewCoeff pi₀ lam₁ lam₂ m₀) m₀ δ hm0 hm1 hδ
      (measurable_skewCoeff_prefixExt pi₀ lam₁ lam₂ m₀)] with ω hω
    exact add_nonneg (mul_nonneg hpi0 (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hω i) hlam₁))
      (mul_nonneg (sub_nonneg.mpr hpi1) (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hω i) hlam₂))

/-- `twoPointWealth` is strictly not a martingale under `counterexampleLaw` (`\mathbf P_\delta`). -/
theorem twoPoint_not_martingale_counterexampleLaw (pi₀ lam₁ lam₂ m₀ δ : ℝ)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hpi0 : 0 < pi₀) (hpi1 : pi₀ < 1)
    (hlam₁ : lam₁ ∈ Ioc 0 (1 / (1 - m₀))) (hlam₂ : lam₂ ∈ Ico (-(1 / m₀)) 0)
    (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) :
    ¬ Martingale (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n)
        coordFiltration (counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ) := by
  have hlam₁_mem : lam₁ ∈ betInterval m₀ :=
    ⟨(neg_nonpos.mpr (one_div_nonneg.mpr hm0.le)).trans hlam₁.1.le, hlam₁.2⟩
  have hlam₂_mem : lam₂ ∈ betInterval m₀ :=
    ⟨hlam₂.1, hlam₂.2.le.trans (one_div_nonneg.mpr (sub_pos.mpr hm1).le)⟩
  intro hmg
  have hzero_ae : ∀ n, ∀ᵐ ω ∂counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ,
      skewCoeff pi₀ lam₁ lam₂ m₀ ω n = 0 := fun n ↦ by
    filter_upwards [hmg.condExp_ae_eq (Nat.le_succ n),
      (twoPoint_ce_succ pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hpi0.le hpi1.le hlam₁_mem hlam₂_mem hδ n).2]
      with ω h1 h2
    exact abs_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      δ * |skewCoeff pi₀ lam₁ lam₂ m₀ ω n| = 0)).resolve_left hδ.1.ne')
  by_cases hA0 : pi₀ * lam₁ + (1 - pi₀) * lam₂ = 0
  · obtain ⟨ω, hω1, hω01⟩ := ((hzero_ae 1).and
      (ae_mem_zero_one_counterexampleLaw pi₀ lam₁ lam₂ m₀ δ hm0 hm1 hδ 0)).exists
    have h1 : skewCoeff pi₀ lam₁ lam₂ m₀ ω 1 =
        -(pi₀ * lam₁ ^ 2 + (1 - pi₀) * lam₂ ^ 2) * (ω 0 - m₀) := by
      simp only [skewCoeff_def, singleBetWealth_def, prod_range_one]; linear_combination hA0
    rw [h1, mul_eq_zero, neg_eq_zero] at hω1
    have : 0 < pi₀ * lam₁ ^ 2 + (1 - pi₀) * lam₂ ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hlam₁.1.ne', sq_pos_of_ne_zero hlam₂.2.ne]
    rcases hω1 with hq | h0; · linarith
    · simp only [mem_insert_iff, mem_singleton_iff] at hω01; rcases hω01 with hz | ho <;> linarith
  · obtain ⟨ω, hω0⟩ := (hzero_ae 0).exists
    simp only [skewCoeff_zero] at hω0; exact hA0 hω0

/-- Existence of a law `P` on `[0, 1]^ℕ` separating `IsTestSupermartingale` from `Martingale`,
witnessing that NSM does not force conditional mean `m₀`
(`\label{app:supermartingale}`, `Bounded_CR_Appendix.tex:855–883`). -/
theorem exists_counterexampleLaw_testSupermartingale_not_martingale :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (pi₀ lam₁ lam₂ m₀ : ℝ),
      0 < m₀ ∧ m₀ < 1 ∧ 0 < pi₀ ∧ pi₀ < 1 ∧ lam₁ ∈ betInterval m₀ ∧ lam₂ ∈ betInterval m₀ ∧
      (∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1) ∧
      IsTestSupermartingale (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) coordFiltration P ∧
      ¬ Martingale (fun n ω ↦ twoPointWealth pi₀ lam₁ lam₂ m₀ ω n) coordFiltration P ∧
      ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀) := by
  have hm0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hδ : (1 / 4 : ℝ) ∈ Ioo 0 (min (1 / 2 : ℝ) (1 - 1 / 2)) := by norm_num
  refine ⟨counterexampleLaw (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2) (1 / 4) hm0 hm1 hδ,
    inferInstance, 1 / 2, 1 / 2, -(1 / 2), 1 / 2, hm0, hm1,
    by norm_num, by norm_num,
    by rw [mem_betInterval_iff]; norm_num,
    by rw [mem_betInterval_iff]; norm_num,
    fun n ↦ (ae_Icc_skewLawOf _ _ _ hm0 hm1 hδ _).mono fun _ h ↦ h n,
    twoPoint_isTestSupermartingale_counterexampleLaw _ _ _ _ _ hm0 hm1
      (by norm_num) (by norm_num) (by rw [mem_betInterval_iff]; norm_num)
      (by rw [mem_betInterval_iff]; norm_num) hδ,
    twoPoint_not_martingale_counterexampleLaw _ _ _ _ _ hm0 hm1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ,
    counterexampleLaw_not_condExp_const (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2) (1 / 4)
      hm0 hm1 (by norm_num) (by norm_num) (Or.inl (by norm_num)) hδ⟩

/-! ### Continuous-mixture NSM vs. NM separation (`Bounded_CR_Appendix.tex:884`) -/

private lemma abs_le_inv_betaLow_of_mem_betInterval {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) : |lam| ≤ 1 / betaLow m₀ := by
  have hbl := betaLow_pos hm0 hm1
  rw [mem_betInterval_iff] at hlam
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_le_neg (one_div_le_one_div_of_le hbl (betaLow_le_left m₀)); linarith
  · have := one_div_le_one_div_of_le hbl (betaLow_le_one_sub m₀); linarith

private lemma stronglyAdapted_mixtureWealth {pi : ℝ → ℝ} (hpi_meas : Measurable pi) (m₀ : ℝ) :
    StronglyAdapted coordFiltration (fun n ω ↦ mixtureWealth pi ω m₀ n) := by
  intro n; dsimp only
  cases n with
  | zero =>
    rw [show (fun ω : ℕ → ℝ ↦ mixtureWealth pi ω m₀ 0) =
        fun _ ↦ ∫ lam in betInterval m₀, pi lam from
      funext fun ω ↦ by simp [mixtureWealth_def]]
    exact stronglyMeasurable_const
  | succ k =>
    rw [coordFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
    let F : ℝ → (Π _ : Finset.Iic k, ℝ) → ℝ := fun lam u ↦
      singleBetWealth (prefixExt k u) m₀ lam (k + 1) * pi lam
    have hF_meas : Measurable (Function.uncurry F) := by
      simp only [F, Function.uncurry_def, singleBetWealth_def]
      have hprod : Measurable (fun p : ℝ × (Π _ : Finset.Iic k, ℝ) ↦
          ∏ i ∈ range (k + 1), (1 - p.1 * (prefixExt k p.2 i - m₀))) := by
        refine Finset.measurable_prod (range (k + 1)) fun i hi ↦ ?_
        have hle : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hcoord : Measurable (fun p : ℝ × (Π _ : Finset.Iic k, ℝ) ↦ prefixExt k p.2 i) := by
          simp only [prefixExt_def, hle, ↓reduceDIte]
          exact (measurable_pi_apply _).comp measurable_snd
        exact measurable_const.sub (measurable_fst.mul (hcoord.sub measurable_const))
      exact hprod.mul (hpi_meas.comp measurable_fst)
    have hsm_u : Measurable (fun u : Π _ : Finset.Iic k, ℝ ↦
        mixtureWealth pi (prefixExt k u) m₀ (k + 1)) := by
      simpa only [F, mixtureWealth_def] using
        (MeasureTheory.StronglyMeasurable.integral_prod_left
          (μ := volume.restrict (betInterval m₀)) hF_meas.stronglyMeasurable).measurable
    rw [show (fun ω : ℕ → ℝ ↦ mixtureWealth pi ω m₀ (k + 1)) =
        (fun u ↦ mixtureWealth pi (prefixExt k u) m₀ (k + 1)) ∘ Preorder.frestrictLe k from
      funext fun ω ↦ by
        simp only [Function.comp_apply, mixtureWealth_def]
        refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
        rw [show singleBetWealth ω m₀ lam (k + 1) =
            singleBetWealth (prefixExt k (Preorder.frestrictLe k ω)) m₀ lam (k + 1) from
          prod_congr rfl fun i hi ↦ by simp [prefixExt_def, Nat.lt_succ_iff.mp (mem_range.mp hi)]]]
    exact (hsm_u.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable

private lemma continuous_ce_succ {pi : ℝ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (hpi_int : IntegrableOn pi (betInterval m₀))
    (hpi_nn : ∀ lam ∈ betInterval m₀, 0 ≤ pi lam)
    (hpi_one : ∫ lam in betInterval m₀, pi lam = 1) (n : ℕ) :
    let P := continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas
    Integrable (fun ω ↦ mixtureWealth pi ω m₀ n) P ∧
      P[fun ω ↦ mixtureWealth pi ω m₀ (n + 1) | coordFiltration n] =ᵐ[P]
        fun ω ↦ mixtureWealth pi ω m₀ n - δ * |continuousSkewCoeff pi m₀ ω n| := by
  have hbl := betaLow_pos hm0 hm1
  have hW_bdd : ∀ k, ∃ C, ∀ ω, (∀ i, ω i ∈ Icc (0 : ℝ) 1) →
      |mixtureWealth pi ω m₀ k| ≤ C := fun k ↦ ⟨(1 + 1 / betaLow m₀) ^ k, fun ω hω ↦ by
    rw [mixtureWealth_def]
    have h_int : IntegrableOn (fun lam ↦ singleBetWealth ω m₀ lam k * pi lam) (betInterval m₀) :=
      hpi_int.continuousOn_mul (continuous_singleBetWealth ω m₀ k).continuousOn
        (isCompact_betInterval m₀)
    have h_abs : |∫ lam in betInterval m₀, singleBetWealth ω m₀ lam k * pi lam| ≤
        ∫ lam in betInterval m₀, (1 + 1 / betaLow m₀) ^ k * pi lam := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on h_int.norm
        (hpi_int.const_mul _) measurableSet_Icc fun lam hlam ↦ ?_)
      have h0 := singleBetWealth_nonneg (n := k) hm0 hm1 (fun i _ ↦ hω i) hlam
      have hu := (singleBetWealth_le_optimalWealth (n := k) hlam).trans
        (optimalWealth_le_pow hm0 hm1 (fun i _ ↦ hω i))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hpi_nn lam hlam))]
      exact mul_le_mul_of_nonneg_right hu (hpi_nn lam hlam)
    rwa [integral_const_mul, hpi_one, mul_one] at h_abs⟩
  have hA_bdd : ∀ k, ∃ C, ∀ ω, (∀ i, ω i ∈ Icc (0 : ℝ) 1) →
      |continuousSkewCoeff pi m₀ ω k| ≤ C := fun k ↦
    ⟨(1 + 1 / betaLow m₀) ^ k * (1 / betaLow m₀), fun ω hω ↦ by
      rw [continuousSkewCoeff_def]
      have h_int : IntegrableOn (fun lam ↦ singleBetWealth ω m₀ lam k * lam * pi lam)
          (betInterval m₀) :=
        hpi_int.continuousOn_mul
          ((continuous_singleBetWealth ω m₀ k).mul continuous_id).continuousOn
          (isCompact_betInterval m₀)
      have h_abs : |∫ lam in betInterval m₀, singleBetWealth ω m₀ lam k * lam * pi lam| ≤
          ∫ lam in betInterval m₀, ((1 + 1 / betaLow m₀) ^ k * (1 / betaLow m₀)) * pi lam := by
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on h_int.norm
          (hpi_int.const_mul _) measurableSet_Icc fun lam hlam ↦ ?_)
        have h0 := singleBetWealth_nonneg (n := k) hm0 hm1 (fun i _ ↦ hω i) hlam
        have hu := (singleBetWealth_le_optimalWealth (n := k) hlam).trans
          (optimalWealth_le_pow hm0 hm1 (fun i _ ↦ hω i))
        have hla := abs_le_inv_betaLow_of_mem_betInterval hm0 hm1 hlam
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (hpi_nn lam hlam)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hu hla (abs_nonneg _) (pow_nonneg (by positivity) k)) (hpi_nn lam hlam)
      rwa [integral_const_mul, hpi_one, mul_one] at h_abs⟩
  exact skewLawOf_ce_succ hm0 hm1 hδ (fun ω k ↦ mixtureWealth_succ hpi_int ω k)
    (stronglyAdapted_mixtureWealth hpi_meas m₀) (continuousSkewCoeff_prefix_dep pi m₀)
    (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀) hW_bdd hA_bdd n

/-- Any continuous mixture `mixtureWealth pi · m₀` with nonnegative normalized density `pi` on
`betInterval m₀` is a test supermartingale under `continuousCounterexampleLaw`. -/
theorem mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw {pi : ℝ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (hpi_int : IntegrableOn pi (betInterval m₀))
    (hpi_nn : ∀ lam ∈ betInterval m₀, 0 ≤ pi lam)
    (hpi_one : ∫ lam in betInterval m₀, pi lam = 1) :
    IsTestSupermartingale (fun n ω ↦ mixtureWealth pi ω m₀ n) coordFiltration
      (continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas) := by
  have hprop := fun n ↦ continuous_ce_succ hm0 hm1 hδ hpi_meas hpi_int hpi_nn hpi_one n
  refine ⟨supermartingale_nat (stronglyAdapted_mixtureWealth hpi_meas m₀)
      (fun n ↦ (hprop n).1) fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · filter_upwards [(hprop n).2] with ω hω
    rw [hω]; linarith [mul_nonneg hδ.1.le (abs_nonneg (continuousSkewCoeff pi m₀ ω n))]
  · filter_upwards [ae_Icc_skewLawOf (continuousSkewCoeff pi m₀) m₀ δ hm0 hm1 hδ
      (measurable_continuousSkewCoeff_prefixExt hpi_meas m₀)] with ω hω
    rw [mixtureWealth_def]
    exact setIntegral_nonneg measurableSet_Icc fun lam hlam ↦
      mul_nonneg (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hω i) hlam) (hpi_nn lam hlam)
  · simp [mixtureWealth_def, hpi_one]

/-- Any continuous mixture `mixtureWealth pi · m₀` with `0 < ∫_{I_{m₀}} λ^2 π(λ) dλ` is
strictly not a martingale under `continuousCounterexampleLaw` (`Bounded_CR_Appendix.tex:884`). -/
theorem mixtureWealth_not_martingale_continuousCounterexampleLaw {pi : ℝ → ℝ} {m₀ δ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀)))
    (hpi_meas : Measurable pi) (hpi_int : IntegrableOn pi (betInterval m₀))
    (hpi_nn : ∀ lam ∈ betInterval m₀, 0 ≤ pi lam)
    (hpi_one : ∫ lam in betInterval m₀, pi lam = 1)
    (hpi_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * pi lam) :
    ¬ Martingale (fun n ω ↦ mixtureWealth pi ω m₀ n) coordFiltration
      (continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas) := by
  intro hmg
  have hzero_ae : ∀ n, ∀ᵐ ω ∂continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas,
      continuousSkewCoeff pi m₀ ω n = 0 := fun n ↦ by
    filter_upwards [hmg.condExp_ae_eq (Nat.le_succ n),
      (continuous_ce_succ hm0 hm1 hδ hpi_meas hpi_int hpi_nn hpi_one n).2] with ω h1 h2
    exact abs_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      δ * |continuousSkewCoeff pi m₀ ω n| = 0)).resolve_left hδ.1.ne')
  by_cases hA0 : ∫ lam in betInterval m₀, lam * pi lam = 0
  · obtain ⟨ω, hω1, hω01⟩ := ((hzero_ae 1).and
      (ae_mem_zero_one_continuousCounterexampleLaw pi m₀ δ hm0 hm1 hδ hpi_meas 0)).exists
    have h1 : IntegrableOn (fun lam ↦ lam * pi lam) (betInterval m₀) :=
      hpi_int.continuousOn_mul continuous_id.continuousOn (isCompact_betInterval m₀)
    have h2 : IntegrableOn (fun lam ↦ (ω 0 - m₀) * (lam ^ 2 * pi lam)) (betInterval m₀) :=
      (hpi_int.continuousOn_mul (continuous_id.pow 2).continuousOn
        (isCompact_betInterval m₀)).const_mul (ω 0 - m₀)
    have hpt : (fun lam ↦ singleBetWealth ω m₀ lam 1 * lam * pi lam) =
        fun lam ↦ lam * pi lam - (ω 0 - m₀) * (lam ^ 2 * pi lam) := by
      ext lam; simp only [singleBetWealth_def, prod_range_one]; ring
    rw [continuousSkewCoeff_def, hpt, integral_sub h1 h2, integral_const_mul, hA0, zero_sub,
      neg_eq_zero, mul_eq_zero] at hω1
    rcases hω1 with h0 | hq
    · simp only [mem_insert_iff, mem_singleton_iff] at hω01; rcases hω01 with hz | ho <;> linarith
    · linarith
  · obtain ⟨ω, hω0⟩ := (hzero_ae 0).exists
    rw [continuousSkewCoeff_zero] at hω0; exact hA0 hω0

private lemma integral_sq_mul_pos_of_lower_bound {pi : ℝ → ℝ} {m₀ c : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hc : 0 < c)
    (hpi_int : IntegrableOn pi (betInterval m₀))
    (hpi_nn : ∀ lam ∈ betInterval m₀, 0 ≤ pi lam)
    (hlb : ∀ lam ∈ Icc (1 / 2 : ℝ) 1, c ≤ pi lam) :
    0 < ∫ lam in betInterval m₀, lam ^ 2 * pi lam := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ betInterval m₀ := fun lam hl ↦
    Icc_neg_one_one_subset_betInterval hm0 hm1 ⟨by linarith [hl.1], hl.2⟩
  have hint : IntegrableOn (fun lam ↦ lam ^ 2 * pi lam) (betInterval m₀) :=
    hpi_int.continuousOn_mul (continuous_id.pow 2).continuousOn (isCompact_betInterval m₀)
  have hmono1 : ∫ lam in Icc (1 / 2 : ℝ) 1, ((1 / 4 : ℝ) * c) ≤
      ∫ lam in Icc (1 / 2 : ℝ) 1, lam ^ 2 * pi lam :=
    setIntegral_mono_on (integrableOn_const (C := (1 / 4 : ℝ) * c) (by simp))
      (hint.mono_set hsub) measurableSet_Icc fun lam hl ↦
        mul_le_mul (by nlinarith [hl.1]) (hlb lam hl) hc.le (sq_nonneg lam)
  have hmono2 : ∫ lam in Icc (1 / 2 : ℝ) 1, lam ^ 2 * pi lam ≤
      ∫ lam in betInterval m₀, lam ^ 2 * pi lam :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun lam hlam ↦
      mul_nonneg (sq_nonneg lam) (hpi_nn lam hlam)) (Eventually.of_forall fun _ h ↦ hsub h)
  rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by norm_num)] at hmono1
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hc)]

/-- Instantiation of the Appendix E line 884 separation to all four continuous mixtures in
`arXiv:2604.20172v3`: `uniformMixtureWealth`, `robbinsMixtureWealth`, `bobWealth`, and
`ojMixtureWealth`. -/
theorem exists_continuous_mixtures_testSupermartingale_not_martingale
    {m₀ s₀ δ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1)
    (hδ : δ ∈ Ioo 0 (min m₀ (1 - m₀))) :
    (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      (∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1) ∧
      IsTestSupermartingale (fun n ω ↦ uniformMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ Martingale (fun n ω ↦ uniformMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀)) ∧
    (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      (∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1) ∧
      IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ Martingale (fun n ω ↦ robbinsMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀)) ∧
    (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      (∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1) ∧
      IsTestSupermartingale (fun n ω ↦ bobWealth s₀ ω m₀ n) coordFiltration P ∧
      ¬ Martingale (fun n ω ↦ bobWealth s₀ ω m₀ n) coordFiltration P ∧
      ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀)) ∧
    (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      (∀ n, ∀ᵐ ω ∂P, ω n ∈ Icc (0 : ℝ) 1) ∧
      IsTestSupermartingale (fun n ω ↦ ojMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ Martingale (fun n ω ↦ ojMixtureWealth ω m₀ n) coordFiltration P ∧
      ¬ (∀ n, P[fun ω ↦ ω n | coordFiltration n] =ᵐ[P] fun _ ↦ m₀)) := by
  let piU : ℝ → ℝ := fun _ ↦ uniformPriorDensity m₀
  have hU_meas : Measurable piU := measurable_const
  have hU_int : IntegrableOn piU (betInterval m₀) := continuous_const.continuousOn.integrableOn_Icc
  have hU_nn : ∀ lam ∈ betInterval m₀, 0 ≤ piU lam := fun _ _ ↦
    mul_nonneg hm0.le (sub_nonneg.mpr hm1.le)
  have hU_one : ∫ lam in betInterval m₀, piU lam = 1 := by
    have h0 := uniformMixtureWealth_zero (fun _ ↦ 0) hm0 hm1
    rw [uniformMixtureWealth_def, mixtureWealth_def] at h0
    simpa only [singleBetWealth_zero, one_mul] using h0
  have hU_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * piU lam :=
    integral_sq_mul_pos_of_lower_bound hm0 hm1 (mul_pos hm0 (sub_pos.mpr hm1)) hU_int hU_nn
      fun _ _ ↦ le_rfl
  let piR : ℝ → ℝ := robbinsPrior m₀
  have hR_meas : Measurable piR := measurable_robbinsPrior m₀
  have hR_int : IntegrableOn piR (betInterval m₀) :=
    robbinsPrior_integrableOn_betInterval hm0 hm1
  have hR_nn : ∀ lam ∈ betInterval m₀, 0 ≤ piR lam := fun _ hlam ↦
    robbinsPrior_nonneg hm0 hm1 hlam
  have hR_one : ∫ lam in betInterval m₀, piR lam = 1 :=
    robbinsPrior_integral_betInterval hm0 hm1
  have hR_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * piR lam := by
    have h1_lt : (1 : ℝ) < 1 / (1 - m₀) := one_lt_one_div (sub_pos.mpr hm1) (by linarith)
    have hr1 : 0 < robbinsPrior m₀ 1 := robbinsPrior_pos_of_mem_Ioc hm1 ⟨zero_lt_one, h1_lt.le⟩
    refine integral_sq_mul_pos_of_lower_bound hm0 hm1 hr1 hR_int hR_nn fun lam hl ↦
      robbinsPrior_antitoneOn_pos hm1 ⟨by linarith [hl.1], hl.2.trans h1_lt.le⟩
        ⟨zero_lt_one, h1_lt.le⟩ hl.2
  let piO : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) ojPrior
  have hO_meas : Measurable piO := measurable_ojPrior.indicator measurableSet_Icc
  have hO_sub : Icc (-1 : ℝ) 1 ⊆ betInterval m₀ := Icc_neg_one_one_subset_betInterval hm0 hm1
  have hO_int : IntegrableOn piO (betInterval m₀) := by
    rw [show piO = Set.indicator (Icc (-1 : ℝ) 1) ojPrior from rfl,
      integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet, Set.inter_eq_left.mpr hO_sub]
    exact ojPrior_integrableOn_Icc
  have hO_nn : ∀ lam ∈ betInterval m₀, 0 ≤ piO lam := fun lam _ ↦
    Set.indicator_nonneg (fun _ h ↦ ojPrior_nonneg (abs_le.mpr h)) _
  have hO_one : ∫ lam in betInterval m₀, piO lam = 1 := by
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hO_sub,
      ojPrior_integral_Icc]
  have hO_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * piO lam :=
    integral_sq_mul_pos_of_lower_bound hm0 hm1 ojPrior_one_pos hO_int hO_nn fun lam hl ↦ by
      have hm : lam ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hl.1], hl.2⟩
      simpa only [piO, Set.indicator_of_mem hm] using
        ojPrior_antitoneOn_Ioc ⟨by linarith [hl.1], hl.2⟩ ⟨zero_lt_one, le_rfl⟩ hl.2
  let piB : ℝ → ℝ := fun lam ↦ s₀ * piU lam + (1 - s₀) * piO lam
  have hB_meas : Measurable piB := (hU_meas.const_mul s₀).add (hO_meas.const_mul (1 - s₀))
  have hB_int : IntegrableOn piB (betInterval m₀) :=
    (hU_int.const_mul s₀).add (hO_int.const_mul (1 - s₀))
  have hB_nn : ∀ lam ∈ betInterval m₀, 0 ≤ piB lam := fun lam hlam ↦
    add_nonneg (mul_nonneg hs0 (hU_nn lam hlam)) (mul_nonneg (sub_nonneg.mpr hs1) (hO_nn lam hlam))
  have hB_one : ∫ lam in betInterval m₀, piB lam = 1 := by
    rw [integral_add (hU_int.const_mul s₀) (hO_int.const_mul (1 - s₀)),
      integral_const_mul, integral_const_mul, hU_one, hO_one]; ring
  have hB_sq : 0 < ∫ lam in betInterval m₀, lam ^ 2 * piB lam := by
    have hiU : IntegrableOn (fun lam ↦ lam ^ 2 * piU lam) (betInterval m₀) :=
      hU_int.continuousOn_mul (continuous_id.pow 2).continuousOn (isCompact_betInterval m₀)
    have hiO : IntegrableOn (fun lam ↦ lam ^ 2 * piO lam) (betInterval m₀) :=
      hO_int.continuousOn_mul (continuous_id.pow 2).continuousOn (isCompact_betInterval m₀)
    have hpt : (fun lam ↦ lam ^ 2 * piB lam) =
        fun lam ↦ s₀ * (lam ^ 2 * piU lam) + (1 - s₀) * (lam ^ 2 * piO lam) := by
      ext lam; dsimp only [piB]; ring
    rw [hpt, integral_add (hiU.const_mul s₀) (hiO.const_mul (1 - s₀)),
      integral_const_mul, integral_const_mul]
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · simpa using hO_sq
    · linarith [mul_pos hs0' hU_sq, mul_nonneg (sub_nonneg.mpr hs1) hO_sq.le]
  have hEq_rob : (fun n ω ↦ robbinsMixtureWealth ω m₀ n) =
      fun n ω ↦ mixtureWealth piR ω m₀ n := by
    ext n ω; exact robbinsMixtureWealth_def ω m₀ n
  have hEq_oj : (fun n ω ↦ ojMixtureWealth ω m₀ n) = fun n ω ↦ mixtureWealth piO ω m₀ n := by
    ext n ω
    rw [ojMixtureWealth_def, mixtureWealth_def]
    have hpt : (fun lam ↦ singleBetWealth ω m₀ lam n * piO lam) =
        (Icc (-1 : ℝ) 1).indicator (fun lam ↦ singleBetWealth ω m₀ lam n * ojPrior lam) := by
      ext lam; by_cases hl : lam ∈ Icc (-1 : ℝ) 1 <;> simp [piO, hl]
    rw [hpt, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hO_sub]
  have hEq_bob : (fun n ω ↦ bobWealth s₀ ω m₀ n) = fun n ω ↦ mixtureWealth piB ω m₀ n := by
    ext n ω
    have hiU := hU_int.continuousOn_mul (continuous_singleBetWealth ω m₀ n).continuousOn
      (isCompact_betInterval m₀)
    have hiO := hO_int.continuousOn_mul (continuous_singleBetWealth ω m₀ n).continuousOn
      (isCompact_betInterval m₀)
    have hpt : (fun lam ↦ singleBetWealth ω m₀ lam n * piB lam) = fun lam ↦
        s₀ * (singleBetWealth ω m₀ lam n * piU lam) +
          (1 - s₀) * (singleBetWealth ω m₀ lam n * piO lam) := by
      ext lam; dsimp only [piB]; ring
    have h_oj : ojMixtureWealth ω m₀ n = mixtureWealth piO ω m₀ n :=
      congrFun (congrFun hEq_oj n) ω
    rw [bobWealth_def, aggregateWealth_def, uniformMixtureWealth_def, h_oj, mixtureWealth_def,
      mixtureWealth_def, mixtureWealth_def, hpt,
      integral_add (hiU.const_mul s₀) (hiO.const_mul (1 - s₀)),
      integral_const_mul, integral_const_mul]
  refine ⟨⟨_, inferInstance, fun n ↦ (ae_Icc_skewLawOf _ _ _ hm0 hm1 hδ _).mono fun _ h ↦ h n,
      mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw
        hm0 hm1 hδ hU_meas hU_int hU_nn hU_one,
      mixtureWealth_not_martingale_continuousCounterexampleLaw
        hm0 hm1 hδ hU_meas hU_int hU_nn hU_one hU_sq,
      continuousCounterexampleLaw_not_condExp_const piU m₀ δ hm0 hm1 hδ hU_meas hU_int hU_sq⟩,
    ⟨_, inferInstance, fun n ↦ (ae_Icc_skewLawOf _ _ _ hm0 hm1 hδ _).mono fun _ h ↦ h n,
      hEq_rob ▸ mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw
        hm0 hm1 hδ hR_meas hR_int hR_nn hR_one,
      hEq_rob ▸ mixtureWealth_not_martingale_continuousCounterexampleLaw
        hm0 hm1 hδ hR_meas hR_int hR_nn hR_one hR_sq,
      continuousCounterexampleLaw_not_condExp_const piR m₀ δ hm0 hm1 hδ hR_meas hR_int hR_sq⟩,
    ⟨_, inferInstance, fun n ↦ (ae_Icc_skewLawOf _ _ _ hm0 hm1 hδ _).mono fun _ h ↦ h n,
      hEq_bob ▸ mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw
        hm0 hm1 hδ hB_meas hB_int hB_nn hB_one,
      hEq_bob ▸ mixtureWealth_not_martingale_continuousCounterexampleLaw
        hm0 hm1 hδ hB_meas hB_int hB_nn hB_one hB_sq,
      continuousCounterexampleLaw_not_condExp_const piB m₀ δ hm0 hm1 hδ hB_meas hB_int hB_sq⟩,
    ⟨_, inferInstance, fun n ↦ (ae_Icc_skewLawOf _ _ _ hm0 hm1 hδ _).mono fun _ h ↦ h n,
      hEq_oj ▸ mixtureWealth_isTestSupermartingale_continuousCounterexampleLaw
        hm0 hm1 hδ hO_meas hO_int hO_nn hO_one,
      hEq_oj ▸ mixtureWealth_not_martingale_continuousCounterexampleLaw
        hm0 hm1 hδ hO_meas hO_int hO_nn hO_one hO_sq,
      continuousCounterexampleLaw_not_condExp_const piO m₀ δ hm0 hm1 hδ hO_meas hO_int hO_sq⟩⟩

/-! ### Comprehensive joint non-vacuity witness -/

private lemma singleBetWealth_antithetic_even_half {X : ℕ → ℝ}
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2)) (lam : ℝ) (m : ℕ) :
    singleBetWealth X (1 / 2) lam (2 * m) =
      ∏ j ∈ range m, (1 - lam ^ 2 * (X (2 * j) - 1 / 2) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega, singleBetWealth_succ,
      singleBetWealth_succ, ih, prod_range_succ, hanti m]
    ring

private lemma singleBetWealth_antithetic_even_le_one {X : ℕ → ℝ} (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1)
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2))
    {lam : ℝ} (hlam : |lam| ≤ 2) (m : ℕ) :
    singleBetWealth X (1 / 2) lam (2 * m) ≤ 1 := by
  rw [singleBetWealth_antithetic_even_half hanti lam m]
  have hlam2 : lam ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
  simpa only [prod_const_one] using Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ by
    have hxj := hX (2 * j)
    have hsq2 : (X (2 * j) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hxj.1, hxj.2]
    nlinarith [sq_nonneg lam, sq_nonneg (X (2 * j) - 1 / 2)])
    fun j _ ↦ by nlinarith [sq_nonneg (lam * (X (2 * j) - 1 / 2))]

private lemma antithetic_odd_integral_eq {X : ℕ → ℝ}
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2))
    {prior : ℝ → ℝ} (hprior_neg : ∀ lam, prior (-lam) = prior lam) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ}
    (hint : IntegrableOn (fun lam ↦ singleBetWealth X (1 / 2) lam (2 * m + 1) * prior lam)
      (Icc (-a) a)) :
    (∫ lam in Icc (-a) a, singleBetWealth X (1 / 2) lam (2 * m + 1) * prior lam) =
      ∫ lam in Icc (-a) a, singleBetWealth X (1 / 2) lam (2 * m) * prior lam := by
  let f : ℝ → ℝ := fun lam ↦ singleBetWealth X (1 / 2) lam (2 * m + 1) * prior lam
  have hle : -a ≤ a := by linarith
  have hf_ii : IntervalIntegrable f volume (-a) a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hint.mono_set Ioc_subset_Icc_self)
  have hf_neg_ii : IntervalIntegrable (fun lam ↦ f (-lam)) volume (-a) a := by
    simpa only [neg_neg] using
      ((IntervalIntegrable.iff_comp_neg (f := f) (a := -a) (b := a) (by simp)).mp hf_ii).symm
  have hf_neg_eq : ∫ lam in (-a)..a, f (-lam) = ∫ lam in (-a)..a, f lam := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg f (a := -a) (b := a)
  have hsum_pt : ∀ lam : ℝ, f lam + f (-lam) =
      2 * (singleBetWealth X (1 / 2) lam (2 * m) * prior lam) := fun lam ↦ by
    have hev : singleBetWealth X (1 / 2) (-lam) (2 * m) =
        singleBetWealth X (1 / 2) lam (2 * m) := by
      rw [singleBetWealth_antithetic_even_half hanti, singleBetWealth_antithetic_even_half hanti]
      simp only [neg_sq]
    dsimp only [f]; rw [singleBetWealth_succ, singleBetWealth_succ, hev, hprior_neg]; ring
  have h2 : 2 * ∫ lam in Icc (-a) a, f lam =
      2 * ∫ lam in Icc (-a) a, singleBetWealth X (1 / 2) lam (2 * m) * prior lam := by
    calc 2 * ∫ lam in Icc (-a) a, f lam
        = (∫ lam in (-a)..a, f lam) + ∫ lam in (-a)..a, f (-lam) := by
            rw [hf_neg_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
            ring
      _ = ∫ lam in (-a)..a, (f lam + f (-lam)) :=
            (intervalIntegral.integral_add hf_ii hf_neg_ii).symm
      _ = 2 * ∫ lam in Icc (-a) a, singleBetWealth X (1 / 2) lam (2 * m) * prior lam := by
            simp_rw [hsum_pt, intervalIntegral.integral_const_mul]
            rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  linarith

private lemma uniformMixtureWealth_antithetic_le_one {X : ℕ → ℝ} (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1)
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2)) (k : ℕ) :
    uniformMixtureWealth X (1 / 2) k ≤ 1 := by
  have hm0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hbet : betInterval (1 / 2) = Icc (-2 : ℝ) 2 := by rw [betInterval_def]; norm_num
  have hU_one : ∫ _ in betInterval (1 / 2), uniformPriorDensity (1 / 2) = 1 := by
    have h0 := uniformMixtureWealth_zero (fun _ ↦ 0) hm0 hm1
    rw [uniformMixtureWealth_def, mixtureWealth_def] at h0
    simpa only [singleBetWealth_zero, one_mul] using h0
  have heven_le : ∀ m : ℕ, uniformMixtureWealth X (1 / 2) (2 * m) ≤ 1 := fun m ↦ by
    have hint : IntegrableOn (fun lam ↦ singleBetWealth X (1 / 2) lam (2 * m) *
        uniformPriorDensity (1 / 2)) (betInterval (1 / 2)) :=
      ((continuous_singleBetWealth X (1 / 2) (2 * m)).mul
        continuous_const).continuousOn.integrableOn_Icc
    rw [uniformMixtureWealth_def, mixtureWealth_def]
    refine (setIntegral_mono_on hint continuousOn_const.integrableOn_Icc measurableSet_Icc
      fun lam hlam ↦ ?_).trans_eq hU_one
    have hpd : 0 ≤ uniformPriorDensity (1 / 2) := by rw [uniformPriorDensity_def]; norm_num
    refine (mul_le_mul_of_nonneg_right (singleBetWealth_antithetic_even_le_one hX hanti
      (abs_le.mpr (by rw [hbet] at hlam; exact hlam)) m) hpd).trans_eq (one_mul _)
  have hodd_eq : ∀ m : ℕ,
      uniformMixtureWealth X (1 / 2) (2 * m + 1) = uniformMixtureWealth X (1 / 2) (2 * m) :=
    fun m ↦ by
      simp only [uniformMixtureWealth_def, mixtureWealth_def, hbet]
      exact antithetic_odd_integral_eq hanti (fun _ ↦ rfl) (by norm_num)
        (((continuous_singleBetWealth X (1 / 2) (2 * m + 1)).mul
          continuous_const).continuousOn.integrableOn_Icc)
  rcases show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega with hk | hk
  · rw [hk]; exact heven_le (k / 2)
  · rw [hk, hodd_eq (k / 2)]; exact heven_le (k / 2)

private lemma ojMixtureWealth_antithetic_le_one {X : ℕ → ℝ} (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1)
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2)) (k : ℕ) :
    ojMixtureWealth X (1 / 2) k ≤ 1 := by
  have heven_le : ∀ m : ℕ, ojMixtureWealth X (1 / 2) (2 * m) ≤ 1 := fun m ↦ by
    rw [ojMixtureWealth_def]
    refine (setIntegral_mono_on (integrableOn_singleBetWealth_mul_ojPrior X (1 / 2) (2 * m))
      ojPrior_integrableOn_Icc measurableSet_Icc fun lam hlam ↦ ?_).trans_eq ojPrior_integral_Icc
    exact (mul_le_mul_of_nonneg_right (singleBetWealth_antithetic_even_le_one hX hanti
      ((abs_le.mpr hlam).trans (by norm_num)) m)
      (ojPrior_nonneg (abs_le.mpr hlam))).trans_eq (one_mul _)
  have hodd_eq : ∀ m : ℕ,
      ojMixtureWealth X (1 / 2) (2 * m + 1) = ojMixtureWealth X (1 / 2) (2 * m) := fun m ↦ by
    rw [ojMixtureWealth_def]
    exact antithetic_odd_integral_eq hanti ojPrior_neg zero_le_one
      (integrableOn_singleBetWealth_mul_ojPrior X (1 / 2) (2 * m + 1))
  rcases show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega with hk | hk
  · rw [hk]; exact heven_le (k / 2)
  · rw [hk, hodd_eq (k / 2)]; exact heven_le (k / 2)

/-- Comprehensive non-vacuity witness covering all four mixtures (`uniformMixtureWealth`,
`robbinsMixtureWealth`, `bobWealth`, `ojMixtureWealth`), the large-drift Orabona–Jun bound,
`klInfEq > 0`, simultaneous `villeEvent` and `lilEvent` along an antithetic path with `V_n → ∞`,
and both the two-point and continuous Appendix E NSM-vs.-NM separations. -/
theorem exists_nontrivial_joint_domain_example :
    ∃ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ), 0 < m₀ ∧ m₀ < 1 ∧ 1 ≤ n ∧
      (∀ i, X i ∈ Icc (0 : ℝ) 1) ∧ optimalBet X m₀ n ≠ 0 ∧
      0 < uniformMixtureWealth X m₀ n ∧ 0 < robbinsMixtureWealth X m₀ n ∧
      0 < bobWealth (1 / 2) X m₀ n ∧ 0 < ojMixtureWealth X m₀ n ∧
      ojRegret X m₀ n ≤ 1 / 2 * log (ojOptimalWealth X m₀ n) - log (ojPrior 1 / 7) ∧
      (∃ Q ∈ probMeasuresOnIcc, ∫ x, x ∂(Q : Measure ℝ) ≠ m₀ ∧
        0 < (InformationTheory.klInfEq (Q : Measure ℝ) m₀).toReal) ∧
      (∃ (X_alt : ℕ → ℝ) (m₀' : ℝ), 0 < m₀' ∧ m₀' < 1 ∧ (∀ i, X_alt i ∈ Icc (0 : ℝ) 1) ∧
        Tendsto (intrinsicVariance X_alt m₀') atTop atTop ∧
        villeEvent (uniformMixtureWealth X_alt m₀') 1 ∧
        villeEvent (robbinsMixtureWealth X_alt m₀') 1 ∧
        villeEvent (bobWealth (1 / 2) X_alt m₀') 1 ∧
        villeEvent (ojMixtureWealth X_alt m₀') 1 ∧
        lilEvent (uniformMixtureWealth X_alt m₀') X_alt m₀' ∧
        lilEvent (robbinsMixtureWealth X_alt m₀') X_alt m₀' ∧
        lilEvent (bobWealth (1 / 2) X_alt m₀') X_alt m₀' ∧
        lilEvent (ojMixtureWealth X_alt m₀') X_alt m₀') ∧
      (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
        IsTestSupermartingale (fun k ω ↦ twoPointWealth (1 / 2) (1 / 2) (-(1 / 4)) m₀ ω k)
          coordFiltration P ∧
        ¬ Martingale (fun k ω ↦ twoPointWealth (1 / 2) (1 / 2) (-(1 / 4)) m₀ ω k)
          coordFiltration P) ∧
      ((∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
        IsTestSupermartingale (fun k ω ↦ uniformMixtureWealth ω m₀ k) coordFiltration P ∧
        ¬ Martingale (fun k ω ↦ uniformMixtureWealth ω m₀ k) coordFiltration P) ∧
      (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
        IsTestSupermartingale (fun k ω ↦ robbinsMixtureWealth ω m₀ k) coordFiltration P ∧
        ¬ Martingale (fun k ω ↦ robbinsMixtureWealth ω m₀ k) coordFiltration P) ∧
      (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
        IsTestSupermartingale (fun k ω ↦ bobWealth (1 / 2) ω m₀ k) coordFiltration P ∧
        ¬ Martingale (fun k ω ↦ bobWealth (1 / 2) ω m₀ k) coordFiltration P) ∧
      (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
        IsTestSupermartingale (fun k ω ↦ ojMixtureWealth ω m₀ k) coordFiltration P ∧
        ¬ Martingale (fun k ω ↦ ojMixtureWealth ω m₀ k) coordFiltration P)) := by
  let X : ℕ → ℝ := fun i ↦ if i % 2 = 0 then 1 else 3 / 4
  have hX : ∀ i, X i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    by_cases h : i % 2 = 0 <;> (simp only [X, h, ↓reduceIte]; norm_num)
  have hm0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hm1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hV2 : intrinsicVariance X (1 / 3) 2 = (2 / 3) ^ 2 + (5 / 12) ^ 2 := by
    simp [intrinsicVariance_def, X]; norm_num
  have hS2 : partialDrift X (1 / 3) 2 = 2 / 3 + 5 / 12 := by
    simp [partialDrift_def, X]; norm_num
  have hopt_ne : optimalBet X (1 / 3) 2 ≠ 0 := fun h0 ↦ by
    have hle : singleBetWealth X (1 / 3) (-(1 / 2)) 2 ≤
        singleBetWealth X (1 / 3) (optimalBet X (1 / 3) 2) 2 :=
      isMaxOn_optimalBet (X := X) hm0 hm1 2 (by rw [mem_betInterval_iff]; norm_num)
    rw [h0, singleBetWealth_zero_bet] at hle
    have hwm : 1 < singleBetWealth X (1 / 3) (-(1 / 2)) 2 := by
      simp [singleBetWealth_def, X]; norm_num
    linarith
  have hw_lb : ∀ lam ∈ Icc (0 : ℝ) (1 / 2), (1 / 2 : ℝ) ≤ singleBetWealth X (1 / 3) lam 2 :=
    fun lam hl ↦ by
      simp only [singleBetWealth_def, prod_range_succ, prod_range_zero, one_mul, X]
      norm_num; nlinarith [hl.1, hl.2]
  have hunif : 0 < uniformMixtureWealth X (1 / 3) 2 := by
    rw [uniformMixtureWealth_eq_density_mul_lebesgue, lebesgueMixtureWealth_def, mixtureWealth_def]
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ betInterval (1 / 3) := fun lam hl ↦ by
      rw [mem_betInterval_iff]; constructor <;> linarith [hl.1, hl.2]
    have hint : IntegrableOn (fun lam ↦ singleBetWealth X (1 / 3) lam 2 * 1)
        (betInterval (1 / 3)) :=
      ((continuous_singleBetWealth X (1 / 3) 2).mul
        continuous_const).continuousOn.integrableOn_Icc
    have hle := (setIntegral_mono_on (integrableOn_const (C := (1 / 2 : ℝ)) (by simp))
      (hint.mono_set hsub) measurableSet_Icc fun lam hl ↦ by
        simpa only [mul_one] using hw_lb lam hl).trans
        (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun lam hl ↦
          mul_nonneg (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hX i) hl) zero_le_one)
          (Eventually.of_forall fun _ h ↦ hsub h))
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by norm_num)] at hle
    exact mul_pos (by simp [uniformPriorDensity_def]; norm_num) (by linarith)
  have hrob : 0 < robbinsMixtureWealth X (1 / 3) 2 := by
    rw [robbinsMixtureWealth_def, mixtureWealth_def]
    have hint := (robbinsPrior_integrableOn_betInterval hm0 hm1).continuousOn_mul
      (continuous_singleBetWealth X (1 / 3) 2).continuousOn (isCompact_betInterval (1 / 3))
    have hsub : Icc (1 / 4 : ℝ) (1 / 2) ⊆ betInterval (1 / 3) := fun lam hl ↦ by
      rw [mem_betInterval_iff]; constructor <;> linarith [hl.1, hl.2]
    have hrp : 0 < robbinsPrior (1 / 3) (1 / 2) :=
      robbinsPrior_pos_of_mem_Ioc hm1 ⟨by norm_num, by norm_num⟩
    have hle := (setIntegral_mono_on
      (integrableOn_const (C := (1 / 2 : ℝ) * robbinsPrior (1 / 3) (1 / 2)) (by simp))
      (hint.mono_set hsub) measurableSet_Icc fun lam hl ↦ by
        have hr : robbinsPrior (1 / 3) (1 / 2) ≤ robbinsPrior (1 / 3) lam :=
          robbinsPrior_antitoneOn_pos hm1 ⟨by linarith [hl.1], by linarith [hl.2]⟩
            ⟨by norm_num, by norm_num⟩ hl.2
        exact mul_le_mul (hw_lb lam ⟨by linarith [hl.1], hl.2⟩) hr hrp.le
          (by linarith [hw_lb lam ⟨by linarith [hl.1], hl.2⟩])).trans
      (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun lam hl ↦
        mul_nonneg (singleBetWealth_nonneg hm0 hm1 (fun i _ ↦ hX i) hl)
          (robbinsPrior_nonneg hm0 hm1 hl)) (Eventually.of_forall fun _ h ↦ hsub h))
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by norm_num)] at hle
    exact (mul_pos (by norm_num) (mul_pos (by norm_num) hrp)).trans_le hle
  have hbob : 0 < bobWealth (1 / 2) X (1 / 3) 2 :=
    bobWealth_pos (by norm_num) (by norm_num) hm0 hm1 fun i _ ↦ hX i
  let Q : ProbabilityMeasure ℝ := (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  have hQ_ne : ∫ x, x ∂(Q : Measure ℝ) ≠ (1 / 3 : ℝ) := by
    dsimp only [Q]; rw [Measure.coe_toProbabilityMeasure, integral_dirac (fun x : ℝ ↦ x) 1]
    norm_num
  have hQ_kl : 0 < (InformationTheory.klInfEq (Q : Measure ℝ) (1 / 3)).toReal :=
    toReal_klInfEq_pos_of_integral_ne
      (mem_probMeasuresOnIcc_iff.mp dirac_one_mem_probMeasuresOnIcc) hm0 hm1 hQ_ne
  let X_alt : ℕ → ℝ := fun i ↦ if i % 2 = 0 then 1 else 0
  have hXa (i : ℕ) : X_alt i ∈ Icc (0 : ℝ) 1 := by dsimp only [X_alt]; split_ifs <;> norm_num
  have hanti (j : ℕ) : X_alt (2 * j + 1) - 1 / 2 = -(X_alt (2 * j) - 1 / 2) := by
    have h0 : (2 * j) % 2 = 0 := by omega
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    simp [X_alt, h0, h1]; norm_num
  have hV_top : Tendsto (intrinsicVariance X_alt (1 / 2)) atTop atTop := by
    have hsq (i : ℕ) : (X_alt i - 1 / 2) ^ 2 = 1 / 4 := by
      dsimp only [X_alt]; split_ifs <;> norm_num
    rw [show intrinsicVariance X_alt (1 / 2) = fun k : ℕ ↦ (k : ℝ) / 4 from funext fun k ↦ by
      rw [intrinsicVariance_def]; simp_rw [hsq]; rw [sum_const, card_range, nsmul_eq_mul]; ring]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hu_le := uniformMixtureWealth_antithetic_le_one hXa hanti
  have hr_le := robbinsMixtureWealth_antithetic_le_one hXa hanti
  have hoj_le := ojMixtureWealth_antithetic_le_one hXa hanti
  have hbob_le (k : ℕ) : bobWealth (1 / 2) X_alt (1 / 2) k ≤ 1 := by
    rw [bobWealth_def, aggregateWealth_def]; linarith [hu_le k, hoj_le k]
  obtain ⟨⟨P1, _, _, h1_sm, h1_nm, _⟩, ⟨P2, _, _, h2_sm, h2_nm, _⟩,
      ⟨P3, _, _, h3_sm, h3_nm, _⟩, ⟨P4, _, _, h4_sm, h4_nm, _⟩⟩ :=
    exists_continuous_mixtures_testSupermartingale_not_martingale hm0 hm1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (1 / 6 : ℝ) ∈ Ioo 0 (min (1 / 3 : ℝ) (1 - 1 / 3)))
  refine ⟨X, 1 / 3, 2, hm0, hm1, by norm_num, hX, hopt_ne, hunif, hrob, hbob,
    ojMixtureWealth_pos hm0 hm1 fun i _ ↦ hX i,
    ojRegret_largeDrift hm0 hm1 (fun i _ ↦ hX i)
      (by rw [hV2, hS2, abs_of_nonneg (by norm_num)]; norm_num),
    ⟨Q, dirac_one_mem_probMeasuresOnIcc, hQ_ne, hQ_kl⟩,
    ⟨X_alt, 1 / 2, by norm_num, by norm_num, hXa, hV_top,
      fun k _ ↦ (hu_le k).trans (by norm_num), fun k _ ↦ (hr_le k).trans (by norm_num),
      fun k _ ↦ (hbob_le k).trans (by norm_num), fun k _ ↦ (hoj_le k).trans (by norm_num),
      ⟨hV_top, limsupBoundedEvent_iff_exists_forall_le.mpr ⟨1, hu_le⟩⟩,
      ⟨hV_top, limsupBoundedEvent_iff_exists_forall_le.mpr ⟨1, hr_le⟩⟩,
      ⟨hV_top, limsupBoundedEvent_iff_exists_forall_le.mpr ⟨1, hbob_le⟩⟩,
      ⟨hV_top, limsupBoundedEvent_iff_exists_forall_le.mpr ⟨1, hoj_le⟩⟩⟩,
    ⟨counterexampleLaw (1 / 2) (1 / 2) (-(1 / 4)) (1 / 3) (1 / 6) hm0 hm1 (by norm_num),
      inferInstance,
      twoPoint_isTestSupermartingale_counterexampleLaw _ _ _ _ _ hm0 hm1 (by norm_num)
        (by norm_num) (by rw [mem_betInterval_iff]; norm_num)
        (by rw [mem_betInterval_iff]; norm_num) (by norm_num),
      twoPoint_not_martingale_counterexampleLaw _ _ _ _ _ hm0 hm1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨P1, inferInstance, h1_sm, h1_nm⟩, ⟨P2, inferInstance, h2_sm, h2_nm⟩,
    ⟨P3, inferInstance, h3_sm, h3_nm⟩, ⟨P4, inferInstance, h4_sm, h4_nm⟩⟩

end Papers.arxiv_2604_20172
