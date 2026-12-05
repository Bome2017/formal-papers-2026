module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oguzhan Baser, Mirac Sozen, Kaan Kale,
   Sandeep Chinchali, Sriram Vishwanath, "RoboShape: Information-Theoretic Point Cloud
   Representations for Privacy-Aware Robot Perception", arXiv:2608.21380 (v1),
   https://arxiv.org/abs/2608.21380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21380.Defs

import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Donsker--Varadhan Mutual Information Variational Identity and Finite-Sample Bias Analysis

This module establishes the Donsker--Varadhan variational representation of relative entropy and
mutual information, restricted critic-class and neural `DVCriticNet` lower bounds on Euclidean
feature-label spaces, exponential moving average (EMA) partition-function unbiasedness, and the
exact finite-sample log-mean-exp bias direction of mini-batch Donsker--Varadhan estimators, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21380.mutualInfoRV_eq_klDiv_map_prod`,
  `Papers.arxiv_2608_21380.ofReal_dvObjective_le_klDiv`,
  `Papers.arxiv_2608_21380.klDiv_eq_iSup_integrable_dvObjective`,
  `Papers.arxiv_2608_21380.klDiv_eq_iSup_bounded_dvObjective`,
  `Papers.arxiv_2608_21380.dvObjective_eq_toReal_klDiv_iff`,
  `Papers.arxiv_2608_21380.ofReal_dvMIObj_le_mutualInfoRV`,
  `Papers.arxiv_2608_21380.mutualInfoRV_eq_iSup_integrable_dvMIObj`,
  `Papers.arxiv_2608_21380.mutualInfoRV_eq_iSup_bounded_dvMIObj`: KL-divergence identity for
  random-variable mutual information, Donsker--Varadhan variational identities over all functions
  with finite joint and exponential marginal expectations (as well as bounded measurable functions),
  and Gibbs log-density optimality characterization.
* `Papers.arxiv_2608_21380.dvClassBound_le_klDiv`,
  `Papers.arxiv_2608_21380.dvClassBound_integrable_eq_klDiv`,
  `Papers.arxiv_2608_21380.dvMIClassBound_le_mutualInfoRV`,
  `Papers.arxiv_2608_21380.concatEuclidean`,
  `Papers.arxiv_2608_21380.DVCriticNet.integrable_eval_concatEuclidean`,
  `Papers.arxiv_2608_21380.ofReal_dvMIObj_dvCriticNet_le_mutualInfoRV`,
  `Papers.arxiv_2608_21380.iSup_dvCriticNet_le_mutualInfoRV`,
  `Papers.arxiv_2608_21380.iSup_roboShapeCriticNet_le_mutualInfoRV`: hypothesis-class lower bounds
  $\hat{I}_{\mathcal{F}} \le I$ and concrete instantiation for two-hidden-layer ReLU
  `DVCriticNet (d₁ + d₂) h₁ h₂` (including hidden widths $64$ and $32$) on almost-everywhere
  norm-bounded Euclidean random variables.
* `Papers.arxiv_2608_21380.integral_empPartFun_eq`, `Papers.arxiv_2608_21380.emaIter`,
  `Papers.arxiv_2608_21380.integral_emaIter_eq`, `Papers.arxiv_2608_21380.emaIter_pos`,
  `Papers.arxiv_2608_21380.integrable_empLogMeanExp`,
  `Papers.arxiv_2608_21380.integral_empLogMeanExp_le_log_integral_exp`,
  `Papers.arxiv_2608_21380.dvMIObj_le_integral_empDVEst`,
  `Papers.arxiv_2608_21380.dvMIObj_le_integral_empDVEst_of_bdd`: unbiasedness of the empirical
  partition-function average and its EMA recursion, downward Jensen bias of the empirical
  log-mean-exp functional, and upward finite-sample bias of the fixed-critic empirical
  Donsker--Varadhan estimator relative to the population Donsker--Varadhan objective.
* `Papers.arxiv_2608_21380.exists_bool_empLogMeanExp_strict_downward_bias_batchTwo`,
  `Papers.arxiv_2608_21380.exists_roboShape_dvCriticNet_empDVEst_gt_mutualInfoRV`,
  `Papers.arxiv_2608_21380.exists_indep_roboShape_dvCriticNet_batchTwo_pos`: concrete batch-size
  $n = 2$ witnesses on two-point distributions and on compressed RoboShape voxel embeddings
  ($512 \to 256 \to 128 \to 64$) paired with `DVCriticNet (roboShapeDim + 1) 64 32` critics.

## Source correspondence

*  (`example.tex`, lines 156--162):
  `mutualInfoRV_eq_iSup_integrable_dvMIObj`, `mutualInfoRV_eq_iSup_bounded_dvMIObj`.
*  and  (`example.tex`,
  lines 299--308): `mutualInfoRV_eq_klDiv_map_prod`, `ofReal_dvObjective_le_klDiv`,
  `klDiv_eq_iSup_integrable_dvObjective`, `dvObjective_eq_toReal_klDiv_iff`,
  `dvClassBound_le_klDiv`, `dvMIClassBound_le_mutualInfoRV`.
*  (`example.tex`, line 491):
  `concatEuclidean`, `DVCriticNet.integrable_eval_concatEuclidean`,
  `ofReal_dvMIObj_dvCriticNet_le_mutualInfoRV`, `iSup_roboShapeCriticNet_le_mutualInfoRV`.
*  (`example.tex`, lines 312--315):
  `integral_empPartFun_eq`, `integral_emaIter_eq`, `integral_empLogMeanExp_le_log_integral_exp`,
  `dvMIObj_le_integral_empDVEst`, `exists_roboShape_dvCriticNet_empDVEst_gt_mutualInfoRV`.

## Formalization Notes

* In `example.tex` (`arXiv:2608.21380v1`, ,
  line 314, paragraph *Log-sum-exp bias*), the text notes that $\log \mathbb{E}[e^F]$ is estimated
  by $\log\bigl(\frac{1}{n}\sum_{i=1}^n e^{F(\mathbf{a}_i, \mathbf{b}_i)}\bigr)$ and remarks that
  by Jensen's inequality this empirical log-mean-exp estimate is biased upward, causing
  $\hat{I}_{\mathrm{DV}}$ to underestimate the true mutual information. Because $\log$ is concave on
  $(0, \infty)$ while $\frac{1}{n}\sum_{i=1}^n e^{F(\mathbf{a}_i, \mathbf{b}_i)}$ is an unbiased
  estimator of $\mathbb{E}[e^F]$ (`integral_empPartFun_eq`), Jensen's inequality reverses both
  directions: the empirical log-mean-exp expectation is biased downward
  (`integral_empLogMeanExp_le_log_integral_exp`), and subtracting it biases the fixed-critic
  empirical Donsker--Varadhan estimator upward relative to the population Donsker--Varadhan
  objective (`dvMIObj_le_integral_empDVEst`). At mini-batch size $n = 2$, concrete
  `FeedforwardProj sonataDim 256 128 roboShapeDim` and `DVCriticNet (roboShapeDim + 1) 64 32`
  witnesses exhibit strict downward bias on the empirical log-mean-exp term and strict
  overestimation of the true mutual information
  (`exists_roboShape_dvCriticNet_empDVEst_gt_mutualInfoRV`,
  `exists_indep_roboShape_dvCriticNet_batchTwo_pos`).
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2608_21380

/-! ### 1. KL Characterization of Mutual Information and Full Donsker--Varadhan Identity -/

section VariationalIdentity

/-- Mutual information of two almost-everywhere measurable random variables $X$ and $Y$ under $P$
equals the Kullback--Leibler divergence of their joint pushforward law relative to the product of
their marginal laws. -/
theorem mutualInfoRV_eq_klDiv_map_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = klDiv (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) := by
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX hY,
    Measure.snd_map_prodMk₀ hX hY]

/-- **Donsker--Varadhan lower bound**: for probability measures $P$ and $Q$, every critic
$F \in L^1(P)$ with $e^F \in L^1(Q)$ satisfies
$\mathrm{ofReal}(\mathbb{E}_P[F] - \log \mathbb{E}_Q[e^F]) \le D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem ofReal_dvObjective_le_klDiv {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : α → ℝ}
    (hFP : Integrable F P) (hFQ : Integrable (fun x ↦ exp (F x)) Q) :
    ENNReal.ofReal (dvObjective P Q F) ≤ klDiv P Q := by
  rw [dvObjective_def]
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hFP hFQ

/-- **Full $L^1$ Donsker--Varadhan variational representation of relative entropy**: for probability
measures $P$ and $Q$, $D_{\mathrm{KL}}(P \Vert Q)$ equals the supremum of `dvObjective P Q F` over
all functions $F$ such that $F \in L^1(P)$ and $e^F \in L^1(Q)$. -/
theorem klDiv_eq_iSup_integrable_dvObjective {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q =
      ⨆ F : {G : α → ℝ // Integrable G P ∧ Integrable (fun x ↦ exp (G x)) Q},
        ENNReal.ofReal (dvObjective P Q F.1) := by
  refine le_antisymm ?_ (iSup_le fun F ↦ ofReal_dvObjective_le_klDiv F.2.1 F.2.2)
  rw [InformationTheory.klDiv_eq_iSup_integrable_integral_sub_log_integral_exp P Q]
  refine iSup₂_le fun G hGP ↦ iSup_le fun hGQ ↦ ?_
  rw [← dvObjective_def P Q G]
  exact le_iSup
    (fun F : {H : α → ℝ // Integrable H P ∧ Integrable (fun x ↦ exp (H x)) Q} ↦
      ENNReal.ofReal (dvObjective P Q F.1))
    ⟨G, hGP, hGQ⟩

/-- **Bounded-measurable Donsker--Varadhan variational representation of relative entropy**: for
probability measures $P$ and $Q$, $D_{\mathrm{KL}}(P \Vert Q)$ equals the supremum of
`dvObjective P Q F` over all bounded measurable functions $F : \alpha \to \mathbb{R}$. -/
theorem klDiv_eq_iSup_bounded_dvObjective {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q =
      ⨆ F : {G : α → ℝ // Measurable G ∧ ∃ C, ∀ x, |G x| ≤ C},
        ENNReal.ofReal (dvObjective P Q F.1) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp (μ := P) (ν := Q)]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun G hGm ↦ iSup_le fun hGb ↦ ?_
    rw [← dvObjective_def P Q G]
    exact le_iSup
      (fun F : {H : α → ℝ // Measurable H ∧ ∃ C, ∀ x, |H x| ≤ C} ↦
        ENNReal.ofReal (dvObjective P Q F.1))
      ⟨G, hGm, hGb⟩
  · refine iSup_le fun F ↦ ?_
    rw [dvObjective_def]
    exact le_iSup₂_of_le F.1 F.2.1 (le_iSup_of_le F.2.2 le_rfl)

/-- **Gibbs log-density optimality characterization**: when $D_{\mathrm{KL}}(P \Vert Q) < \infty$,
an integrable critic $F \in L^1(P)$ with $e^F \in L^1(Q)$ attains
$\mathbb{E}_P[F] - \log \mathbb{E}_Q[e^F] = D_{\mathrm{KL}}(P \Vert Q)$ if and only if $P$ has
normalized Gibbs density $e^{F(x)} / \int e^{F(y)}\,dQ(y)$ with respect to $Q$. -/
theorem dvObjective_eq_toReal_klDiv_iff {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : α → ℝ}
    (hFP : Integrable F P) (hFQ : Integrable (fun x ↦ exp (F x)) Q) (hfin : klDiv P Q ≠ ∞) :
    dvObjective P Q F = (klDiv P Q).toReal ↔
      P = Q.withDensity fun x ↦ ENNReal.ofReal (exp (F x) / ∫ y, exp (F y) ∂Q) := by
  let Z : ℝ := ∫ y, exp (F y) ∂Q
  have hZ : 0 < Z := integral_exp_pos hFQ
  let G : α → ℝ := fun x ↦ F x - log Z
  have hGP : Integrable G P := hFP.sub (integrable_const (log Z))
  have hexpG : ∀ x, exp (G x) = exp (F x) / Z := fun x ↦ by
    rw [exp_sub, exp_log hZ]
  have hGQ : Integrable (Set.univ.indicator fun x ↦ exp (G x)) Q := by
    rw [Set.indicator_univ, funext hexpG]
    exact hFQ.div_const Z
  have hobj : dvObjective P Q F =
      ∫ x, G x ∂P - ∫ x, (Set.univ.indicator (fun x ↦ exp (G x)) x - 1) ∂Q := by
    have hGQ' : Integrable (fun x ↦ exp (F x) / Z) Q := hFQ.div_const Z
    have hfun : (fun x ↦ Set.univ.indicator (fun x ↦ exp (G x)) x - 1) =
        fun x ↦ exp (F x) / Z - 1 := by
      ext x
      rw [Set.indicator_univ, hexpG]
    rw [dvObjective_def, hfun, integral_sub hFP (integrable_const (log Z)),
      integral_sub hGQ' (integrable_const 1), integral_const, integral_const, probReal_univ,
      probReal_univ, one_smul, one_smul, integral_div, div_self hZ.ne']
    dsimp only [Z]
    ring
  rw [hobj, TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
    (ae_of_all P fun _ ↦ mem_univ _) hGP hGQ hfin]
  simp only [Set.indicator_univ, hexpG, Z]

/-- **Donsker--Varadhan mutual information lower bound**: for almost-everywhere measurable $X, Y$
under a probability measure $P$, every joint critic $F$ with $F \in L^1(P_{X,Y})$ and
$e^F \in L^1(P_X \otimes P_Y)$ satisfies
$\mathrm{ofReal}(\mathcal{J}_{\mathrm{DV}}(F)) \le I_P(X; Y)$. -/
theorem ofReal_dvMIObj_le_mutualInfoRV {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : α × β → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hFJ : Integrable F (P.map fun ω ↦ (X ω, Y ω)))
    (hFM : Integrable (fun z ↦ exp (F z)) ((P.map X).prod (P.map Y))) :
    ENNReal.ofReal (dvMIObj X Y P F) ≤ mutualInfoRV X Y P := by
  rw [dvMIObj_def, mutualInfoRV_eq_klDiv_map_prod hX hY]
  exact ofReal_dvObjective_le_klDiv hFJ hFM

/-- **Full $L^1$ Donsker--Varadhan variational representation of mutual information**: for
almost-everywhere measurable $X$ and $Y$ under a probability measure $P$, $I_P(X; Y)$ equals the
supremum of `dvMIObj X Y P F` over all joint functions $F : \alpha \times \beta \to \mathbb{R}$
whose joint expectation under $P_{X,Y}$ and exponential expectation under $P_X \otimes P_Y$ are both
finite. -/
theorem mutualInfoRV_eq_iSup_integrable_dvMIObj {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P =
      ⨆ F : {G : α × β → ℝ //
          Integrable G (P.map fun ω ↦ (X ω, Y ω)) ∧
            Integrable (fun z ↦ exp (G z)) ((P.map X).prod (P.map Y))},
        ENNReal.ofReal (dvMIObj X Y P F.1) := by
  rw [mutualInfoRV_eq_klDiv_map_prod hX hY,
    klDiv_eq_iSup_integrable_dvObjective (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y))]
  exact iSup_congr fun F ↦ by rw [dvMIObj_def]

/-- **Bounded-measurable Donsker--Varadhan variational representation of mutual information**: for
almost-everywhere measurable $X$ and $Y$ under a probability measure $P$, $I_P(X; Y)$ equals the
supremum of `dvMIObj X Y P F` over all bounded measurable functions
$F : \alpha \times \beta \to \mathbb{R}$. -/
theorem mutualInfoRV_eq_iSup_bounded_dvMIObj {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P =
      ⨆ F : {G : α × β → ℝ // Measurable G ∧ ∃ C, ∀ z, |G z| ≤ C},
        ENNReal.ofReal (dvMIObj X Y P F.1) := by
  rw [mutualInfoRV_eq_klDiv_map_prod hX hY,
    klDiv_eq_iSup_bounded_dvObjective (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y))]
  exact iSup_congr fun F ↦ by rw [dvMIObj_def]

end VariationalIdentity

/-! ### 2. Hypothesis-Class Lower Bounds and Neural `DVCriticNet` Instantiation -/

section NeuralCritics

/-- **Hypothesis-class Donsker--Varadhan lower bound**: over any critic family
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ whose members satisfy $F \in L^1(P)$ and
$e^F \in L^1(Q)$, the restricted supremum `dvClassBound P Q ℱ` never exceeds
$D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem dvClassBound_le_klDiv {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Set (α → ℝ)}
    (hℱ : ∀ F ∈ ℱ, Integrable F P ∧ Integrable (fun x ↦ exp (F x)) Q) :
    dvClassBound P Q ℱ ≤ klDiv P Q := by
  rw [dvClassBound_def]
  exact iSup_le fun F ↦ ofReal_dvObjective_le_klDiv (hℱ F.1 F.2).1 (hℱ F.1 F.2).2

/-- Over the full admissible class $\{F \mid F \in L^1(P) \wedge e^F \in L^1(Q)\}$,
`dvClassBound` attains $D_{\mathrm{KL}}(P \Vert Q)$ with equality. -/
theorem dvClassBound_integrable_eq_klDiv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    dvClassBound P Q {F : α → ℝ | Integrable F P ∧ Integrable (fun x ↦ exp (F x)) Q} =
      klDiv P Q := by
  rw [dvClassBound_def, klDiv_eq_iSup_integrable_dvObjective P Q]
  rfl

/-- **Hypothesis-class mutual information lower bound** ($\hat{I}_{\mathcal{F}}(X; Y) \le
I_P(X; Y)$): for any joint critic family $\mathcal{F} \subseteq (\alpha \times \beta \to
\mathbb{R})$ with finite joint and exponential product-marginal expectations,
`dvMIClassBound X Y P ℱ ≤ mutualInfoRV X Y P`. -/
theorem dvMIClassBound_le_mutualInfoRV {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {ℱ : Set (α × β → ℝ)}
    (hℱ : ∀ F ∈ ℱ,
      Integrable F (P.map fun ω ↦ (X ω, Y ω)) ∧
        Integrable (fun z ↦ exp (F z)) ((P.map X).prod (P.map Y))) :
    dvMIClassBound X Y P ℱ ≤ mutualInfoRV X Y P := by
  rw [dvMIClassBound_def, mutualInfoRV_eq_klDiv_map_prod hX hY]
  exact dvClassBound_le_klDiv hℱ

/-- Concatenation of two Euclidean vectors $x \in \mathbb{R}^{d_1}$ and $y \in \mathbb{R}^{d_2}$
into a single joint vector in `EuclideanSpace ℝ (Fin (d₁ + d₂))` via `Fin.addCases`. -/
noncomputable def concatEuclidean {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)

/-- Definitional unfolding of `concatEuclidean`. -/
theorem concatEuclidean_def {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    concatEuclidean x y = WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp) :=
  (rfl)

/-- Evaluating `concatEuclidean x y` on a left-block index `Fin.castAdd d₂ i` returns `x.ofLp i`. -/
@[simp, grind =]
theorem concatEuclidean_ofLp_castAdd {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    (concatEuclidean x y).ofLp (Fin.castAdd d₂ i) = x.ofLp i := by
  simp [concatEuclidean]

/-- Evaluating `concatEuclidean x y` on a right-block index `Fin.natAdd d₁ j` returns `y.ofLp j`. -/
@[simp, grind =]
theorem concatEuclidean_ofLp_natAdd {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    (concatEuclidean x y).ofLp (Fin.natAdd d₁ j) = y.ofLp j := by
  simp [concatEuclidean]

/-- Concatenating two zero Euclidean vectors yields the zero vector in dimension `d₁ + d₂`. -/
@[simp]
theorem concatEuclidean_zero {d₁ d₂ : ℕ} :
    concatEuclidean (0 : EuclideanSpace ℝ (Fin d₁)) (0 : EuclideanSpace ℝ (Fin d₂)) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Squared Euclidean norm additivity under `concatEuclidean`:
$\Vert (x, y) \Vert_2^2 = \Vert x \Vert_2^2 + \Vert y \Vert_2^2$. -/
theorem norm_sq_concatEuclidean {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    ‖concatEuclidean x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp

/-- Triangle-type norm bound for `concatEuclidean`:
$\Vert \mathrm{concatEuclidean}(x, y) \Vert_2 \le \Vert x \Vert_2 + \Vert y \Vert_2$. -/
theorem norm_concatEuclidean_le {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    ‖concatEuclidean x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖concatEuclidean x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [norm_sq_concatEuclidean]
    nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (concatEuclidean x y), norm_nonneg x, norm_nonneg y]

/-- Uncurried `concatEuclidean` is continuous on the product of Euclidean spaces. -/
theorem continuous_concatEuclidean {d₁ d₂ : ℕ} :
    Continuous (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      concatEuclidean z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun z hz ↦ ?_⟩
  have hz1 : dist z.1 z₀.1 < ε / 2 := (le_max_left _ _).trans_lt hz
  have hz2 : dist z.2 z₀.2 < ε / 2 := (le_max_right _ _).trans_lt hz
  have hdist_sq : dist (concatEuclidean z.1 z.2) (concatEuclidean z₀.1 z₀.2) ^ 2 =
      dist z.1 z₀.1 ^ 2 + dist z.2 z₀.2 ^ 2 := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_add]
    simp
  have hlt_sq : dist (concatEuclidean z.1 z.2) (concatEuclidean z₀.1 z₀.2) ^ 2 < ε ^ 2 := by
    rw [hdist_sq]
    nlinarith [dist_nonneg (x := z.1) (y := z₀.1), dist_nonneg (x := z.2) (y := z₀.2)]
  nlinarith [dist_nonneg (x := concatEuclidean z.1 z.2) (y := concatEuclidean z₀.1 z₀.2)]

/-- Uncurried `concatEuclidean` is Borel measurable on the product of Euclidean spaces. -/
theorem measurable_concatEuclidean {d₁ d₂ : ℕ} :
    Measurable (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      concatEuclidean z.1 z.2) :=
  continuous_concatEuclidean.measurable

private lemma dVCriticNet_abs_eval_concat_le {d₁ d₂ h₁ h₂ : ℕ}
    (net : DVCriticNet (d₁ + d₂) h₁ h₂) :
    ∃ K : ℝ≥0, ∀ (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)),
      |net.eval (concatEuclidean x y)| ≤ |net.eval 0| + K * (‖x‖ + ‖y‖) := by
  obtain ⟨K, hK⟩ := net.exists_lipschitzWith
  refine ⟨K, fun x y ↦ ?_⟩
  have hlip : |net.eval (concatEuclidean x y) - net.eval 0| ≤ K * ‖concatEuclidean x y‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hK.dist_le_mul (concatEuclidean x y) 0
  have hnorm : (K : ℝ) * ‖concatEuclidean x y‖ ≤ K * (‖x‖ + ‖y‖) :=
    mul_le_mul_of_nonneg_left (norm_concatEuclidean_le x y) K.2
  have htri : |net.eval (concatEuclidean x y)| ≤
      |net.eval 0| + |net.eval (concatEuclidean x y) - net.eval 0| := by
    simpa [add_comm] using abs_add_le (net.eval 0) (net.eval (concatEuclidean x y) - net.eval 0)
  linarith

/-- Whenever Euclidean random variables $X : \Omega \to \mathbb{R}^{d_1}$ and
$Y : \Omega \to \mathbb{R}^{d_2}$ are almost-everywhere measurable and almost-everywhere
norm-bounded under a probability measure $P$, every two-hidden-layer ReLU critic
`net : DVCriticNet (d₁ + d₂) h₁ h₂` induces a joint critic with finite expectations under
$P_{X,Y}$ and $P_X \otimes P_Y$, as well as finite exponential expectation under
$P_X \otimes P_Y$. -/
theorem DVCriticNet.integrable_eval_concatEuclidean {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ h₁ h₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hbdd : ∃ R : ℝ, (∀ᵐ ω ∂P, ‖X ω‖ ≤ R) ∧ (∀ᵐ ω ∂P, ‖Y ω‖ ≤ R))
    (net : DVCriticNet (d₁ + d₂) h₁ h₂) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        net.eval (concatEuclidean z.1 z.2)) (P.map fun ω ↦ (X ω, Y ω)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        net.eval (concatEuclidean z.1 z.2)) ((P.map X).prod (P.map Y)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        exp (net.eval (concatEuclidean z.1 z.2))) ((P.map X).prod (P.map Y)) := by
  obtain ⟨R, hXR, hYR⟩ := hbdd
  obtain ⟨K, hK⟩ := dVCriticNet_abs_eval_concat_le net
  let B : ℝ := max R 0
  let C : ℝ := |net.eval 0| + K * (B + B)
  let F : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ :=
    fun z ↦ net.eval (concatEuclidean z.1 z.2)
  have hF_cont : Continuous F := net.continuous_eval.comp continuous_concatEuclidean
  have hXB : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B := hXR.mono fun _ h ↦ h.trans (le_max_left _ _)
  have hYB : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B := hYR.mono fun _ h ↦ h.trans (le_max_left _ _)
  have hPair_meas : MeasurableSet
      {z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) | ‖z.1‖ ≤ B ∧ ‖z.2‖ ≤ B} :=
    (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const).inter
      (measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const)
  have hae_J : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ‖F z‖ ≤ C := by
    have hmem : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ‖z.1‖ ≤ B ∧ ‖z.2‖ ≤ B :=
      (ae_map_iff (hX.prodMk hY) hPair_meas).2 (hXB.and hYB)
    refine hmem.mono fun z ⟨hz1, hz2⟩ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := hK z.1 z.2
    have h2 : (K : ℝ) * (‖z.1‖ + ‖z.2‖) ≤ K * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hz1 hz2) K.2
    linarith
  have hae_X : ∀ᵐ x ∂(P.map X), ‖x‖ ≤ B :=
    (ae_map_iff hX (measurableSet_le continuous_norm.measurable measurable_const)).2 hXB
  have hae_Y : ∀ᵐ y ∂(P.map Y), ‖y‖ ≤ B :=
    (ae_map_iff hY (measurableSet_le continuous_norm.measurable measurable_const)).2 hYB
  have hae_M_box : ∀ᵐ z ∂((P.map X).prod (P.map Y)), ‖z.1‖ ≤ B ∧ ‖z.2‖ ≤ B :=
    ((measurePreserving_fst (μ := P.map X) (ν := P.map Y)).quasiMeasurePreserving.ae hae_X).and
      ((measurePreserving_snd (μ := P.map X) (ν := P.map Y)).quasiMeasurePreserving.ae hae_Y)
  have hae_M : ∀ᵐ z ∂((P.map X).prod (P.map Y)), ‖F z‖ ≤ C := by
    refine hae_M_box.mono fun z ⟨hz1, hz2⟩ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := hK z.1 z.2
    have h2 : (K : ℝ) * (‖z.1‖ + ‖z.2‖) ≤ K * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hz1 hz2) K.2
    linarith
  have hae_M_exp : ∀ᵐ z ∂((P.map X).prod (P.map Y)), ‖exp (F z)‖ ≤ exp C := by
    refine hae_M.mono fun z hz ↦ ?_
    rw [Real.norm_eq_abs] at hz ⊢
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (le_of_abs_le hz)
  exact ⟨.of_bound hF_cont.aestronglyMeasurable C hae_J,
    .of_bound hF_cont.aestronglyMeasurable C hae_M,
    .of_bound (continuous_exp.comp hF_cont).aestronglyMeasurable (exp C) hae_M_exp⟩

/-- Every neural critic `net : DVCriticNet (d₁ + d₂) h₁ h₂` evaluated on concatenated
almost-everywhere norm-bounded Euclidean random variables $(X, Y)$ yields a valid lower bound on
the true mutual information $I_P(X; Y)$. -/
theorem ofReal_dvMIObj_dvCriticNet_le_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ h₁ h₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hbdd : ∃ R : ℝ, (∀ᵐ ω ∂P, ‖X ω‖ ≤ R) ∧ (∀ᵐ ω ∂P, ‖Y ω‖ ≤ R))
    (net : DVCriticNet (d₁ + d₂) h₁ h₂) :
    ENNReal.ofReal (dvMIObj X Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2))) ≤
      mutualInfoRV X Y P := by
  obtain ⟨hFJ, -, hFM⟩ := net.integrable_eval_concatEuclidean hX hY hbdd
  exact ofReal_dvMIObj_le_mutualInfoRV hX hY hFJ hFM

/-- Over all two-hidden-layer ReLU critic networks `DVCriticNet (d₁ + d₂) h₁ h₂`, the neural
Donsker--Varadhan supremum is bounded above by $I_P(X; Y)$ for almost-everywhere norm-bounded
Euclidean random variables $(X, Y)$. -/
theorem iSup_dvCriticNet_le_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ h₁ h₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hbdd : ∃ R : ℝ, (∀ᵐ ω ∂P, ‖X ω‖ ≤ R) ∧ (∀ᵐ ω ∂P, ‖Y ω‖ ≤ R)) :
    ⨆ net : DVCriticNet (d₁ + d₂) h₁ h₂,
        ENNReal.ofReal (dvMIObj X Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2))) ≤
      mutualInfoRV X Y P :=
  iSup_le fun net ↦ ofReal_dvMIObj_dvCriticNet_le_mutualInfoRV hX hY hbdd net

/-- Any constant neural critic `DVCriticNet.const c` evaluates to zero population Donsker--Varadhan
objective. -/
theorem dvMIObj_dvCriticNet_const {Ω : Type*} [MeasurableSpace Ω] {d₁ d₂ h₁ h₂ : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d₁)) (Y : Ω → EuclideanSpace ℝ (Fin d₂))
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    dvMIObj X Y P (fun z ↦
      (DVCriticNet.const (dIn := d₁ + d₂) (h₁ := h₁) (h₂ := h₂) c).eval
        (concatEuclidean z.1 z.2)) = 0 := by
  simpa only [DVCriticNet.eval_const] using dvMIObj_const X Y P c

/-- Concrete specialization to the $(64, 32)$ hidden-width neural Donsker--Varadhan critic
architecture: `DVCriticNet.const 0` attains real objective $0$, and the supremum over
`DVCriticNet (d₁ + d₂) 64 32` lies in $[0, I_P(X; Y)]$. -/
theorem iSup_roboShapeCriticNet_le_mutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {d₁ d₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hbdd : ∃ R : ℝ, (∀ᵐ ω ∂P, ‖X ω‖ ≤ R) ∧ (∀ᵐ ω ∂P, ‖Y ω‖ ≤ R)) :
    (∃ net : DVCriticNet (d₁ + d₂) 64 32,
        dvMIObj X Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)) = 0) ∧
      0 ≤ (⨆ net : DVCriticNet (d₁ + d₂) 64 32,
        ENNReal.ofReal (dvMIObj X Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)))) ∧
      (⨆ net : DVCriticNet (d₁ + d₂) 64 32,
        ENNReal.ofReal (dvMIObj X Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)))) ≤
        mutualInfoRV X Y P :=
  ⟨⟨DVCriticNet.const 0, dvMIObj_dvCriticNet_const X Y P 0⟩, bot_le,
    iSup_dvCriticNet_le_mutualInfoRV hX hY hbdd⟩

end NeuralCritics

/-! ### 3. Finite-Sample Partition Unbiasedness, EMA Recursion, and Jensen Bias Analysis -/

section FiniteSampleBias

private lemma integrable_sum_univ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ι → Ω → ℝ} (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i : ι, g i ω) μ := by
  classical
  have hs : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [heq]
      exact (hg a).add ih
  exact hs Finset.univ

private lemma integral_sum_univ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ι → Ω → ℝ} (hg : ∀ i, Integrable (g i) μ) :
    ∫ ω, (∑ i : ι, g i ω) ∂μ = ∑ i : ι, ∫ ω, g i ω ∂μ := by
  classical
  have hs : ∀ s : Finset ι,
      (Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ) ∧
        (∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
        ext ω
        exact Finset.sum_insert ha
      refine ⟨heq ▸ (hg a).add ih.1, ?_⟩
      rw [heq, integral_add (hg a) ih.1, ih.2, Finset.sum_insert ha]
  exact (hs Finset.univ).2

private lemma integrable_comp_pi_eval {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {g : α → ℝ} (hg : Integrable g Q) (i : Fin n) :
    Integrable (fun xs : Fin n → α ↦ g (xs i)) (Measure.pi fun _ : Fin n ↦ Q) := by
  have hmp : (Measure.pi fun _ : Fin n ↦ Q).map (Function.eval i) = Q :=
    (measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq
  exact (integrable_map_measure (hmp.symm ▸ hg.aestronglyMeasurable)
    (measurable_pi_apply i).aemeasurable).1 (hmp.symm ▸ hg)

private lemma integral_comp_pi_eval {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {g : α → ℝ} (hg : Integrable g Q) (i : Fin n) :
    ∫ xs, g (xs i) ∂(Measure.pi fun _ : Fin n ↦ Q) = ∫ x, g x ∂Q := by
  have hmp : (Measure.pi fun _ : Fin n ↦ Q).map (Function.eval i) = Q :=
    (measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq
  have h1 := integral_map (μ := Measure.pi fun _ : Fin n ↦ Q)
    (measurable_pi_apply i).aemeasurable (hmp.symm ▸ hg.aestronglyMeasurable)
  exact h1.symm.trans (by rw [hmp])

/-- When $e^F \in L^1(Q)$, the empirical partition-function estimator `empPartFun F` is integrable
under the i.i.d. product measure $Q^{\otimes n}$. -/
theorem integrable_empPartFun {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {F : α → ℝ}
    (hFQ : Integrable (fun x ↦ exp (F x)) Q) :
    Integrable (empPartFun (n := n) F) (Measure.pi fun _ : Fin n ↦ Q) := by
  rw [funext (empPartFun_def F)]
  exact (integrable_sum_univ fun i ↦ integrable_comp_pi_eval hFQ i).div_const (n : ℝ)

/-- **Unbiasedness of the empirical partition function**: for $n > 0$ and $e^F \in L^1(Q)$,
$\mathbb{E}_{Q^{\otimes n}}[\mathrm{empPartFun}_F] = \mathbb{E}_Q[e^F]$. -/
theorem integral_empPartFun_eq {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) {F : α → ℝ}
    (hFQ : Integrable (fun x ↦ exp (F x)) Q) :
    ∫ xs, empPartFun F xs ∂(Measure.pi fun _ : Fin n ↦ Q) = ∫ x, exp (F x) ∂Q := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp_rw [empPartFun_def]
  rw [integral_div, integral_sum_univ fun i ↦ integrable_comp_pi_eval hFQ i]
  simp_rw [integral_comp_pi_eval hFQ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn0]

/-- Exponential moving average (EMA) recursion $m_{t+1} = (1 - \beta)\,m_t + \beta\,b_t$ tracking
sequential mini-batch partition-function estimates $(b_t)_{t \in \mathbb{N}}$ from initial state
$m_0$. -/
def emaIter (β : ℝ) (m₀ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => m₀
  | t + 1 => (1 - β) * emaIter β m₀ b t + β * b t

/-- Definitional characterization of `emaIter` at step `0` and step `t + 1`. -/
theorem emaIter_def (β m₀ : ℝ) (b : ℕ → ℝ) :
    emaIter β m₀ b 0 = m₀ ∧
      ∀ t : ℕ, emaIter β m₀ b (t + 1) = (1 - β) * emaIter β m₀ b t + β * b t :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Initial value of `emaIter` at step `0`. -/
@[simp, grind =]
theorem emaIter_zero (β m₀ : ℝ) (b : ℕ → ℝ) :
    emaIter β m₀ b 0 = m₀ :=
  (rfl)

/-- One-step recurrence of `emaIter` at step `t + 1`. -/
@[simp, grind =]
theorem emaIter_succ (β m₀ : ℝ) (b : ℕ → ℝ) (t : ℕ) :
    emaIter β m₀ b (t + 1) = (1 - β) * emaIter β m₀ b t + β * b t :=
  (rfl)

/-- For $\beta \in [0, 1]$, strictly positive initialization $m_0 > 0$, and strictly positive batch
estimates $b_t > 0$, every EMA iterate `emaIter β m₀ b t` remains strictly positive. -/
theorem emaIter_pos {β m₀ : ℝ} {b : ℕ → ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hm₀ : 0 < m₀) (hb : ∀ t, 0 < b t) :
    ∀ t : ℕ, 0 < emaIter β m₀ b t
  | 0 => hm₀
  | t + 1 => by
    rw [emaIter_succ]
    have hprev := emaIter_pos hβ₀ hβ₁ hm₀ hb t
    have hbt := hb t
    rcases hβ₀.eq_or_lt with rfl | hβ_pos
    · simp [hprev]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hβ₁) hprev.le)
        (mul_pos hβ_pos hbt)

/-- A single EMA update $(1 - \beta)\,m + \beta\,b$ preserves any common expectation $Z$. -/
theorem integral_ema_update_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m b : Ω → ℝ} {β Z : ℝ} (hm_int : Integrable m P) (hb_int : Integrable b P)
    (hm : ∫ ω, m ω ∂P = Z) (hb : ∫ ω, b ω ∂P = Z) :
    ∫ ω, ((1 - β) * m ω + β * b ω) ∂P = Z := by
  rw [integral_add (hm_int.const_mul (1 - β)) (hb_int.const_mul β),
    integral_const_mul, integral_const_mul, hm, hb]
  ring

/-- **Multi-step EMA unbiasedness**: for any sequence of integrable random batch partition
estimates $B_t : \Omega \to \mathbb{R}$ with $\mathbb{E}_P[B_t] = Z$ and random initialization
$M_0 : \Omega \to \mathbb{R}$ with $\mathbb{E}_P[M_0] = Z$, every iterate of `emaIter` is
integrable and has expectation $Z$. -/
theorem integral_emaIter_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₀ : Ω → ℝ} {B : ℕ → Ω → ℝ} {β Z : ℝ}
    (hM₀_int : Integrable M₀ P) (hB_int : ∀ t, Integrable (B t) P)
    (hM₀ : ∫ ω, M₀ ω ∂P = Z) (hB : ∀ t, ∫ ω, B t ω ∂P = Z) (t : ℕ) :
    Integrable (fun ω ↦ emaIter β (M₀ ω) (fun k ↦ B k ω) t) P ∧
      ∫ ω, emaIter β (M₀ ω) (fun k ↦ B k ω) t ∂P = Z := by
  induction t with
  | zero =>
    simpa only [emaIter_zero] using ⟨hM₀_int, hM₀⟩
  | succ t ih =>
    simp only [emaIter_succ]
    exact ⟨(ih.1.const_mul (1 - β)).add ((hB_int t).const_mul β),
      integral_ema_update_eq ih.1 (hB_int t) ih.2 (hB t)⟩

/-- Pointwise finite-batch Jensen lower bound: on any nonempty mini-batch ($n > 0$), the sample
mean $\frac{1}{n}\sum_{i=0}^{n-1} F(x_i)$ never exceeds `empLogMeanExp F xs`. -/
theorem mean_le_empLogMeanExp {α : Type*} {n : ℕ} (hn : 0 < n) (F : α → ℝ) (xs : Fin n → α) :
    (∑ i : Fin n, F (xs i)) / (n : ℝ) ≤ empLogMeanExp F xs := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let m : ℝ := (∑ i : Fin n, F (xs i)) / (n : ℝ)
  have hsum_le : ∑ i : Fin n, ((F (xs i) - m) + 1) ≤
      ∑ i : Fin n, exp (F (xs i)) / exp m := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := add_one_le_exp (F (xs i) - m)
    rwa [exp_sub] at h
  have hleft : ∑ i : Fin n, ((F (xs i) - m) + 1) = (n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hm_mul : (n : ℝ) * m = ∑ i : Fin n, F (xs i) := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  rw [hleft, ← Finset.sum_div] at hsum_le
  have hexp_le : exp m ≤ empPartFun F xs := by
    rw [empPartFun_def, le_div_iff₀ hn_pos, mul_comm]
    exact (le_div_iff₀ (exp_pos m)).1 hsum_le
  rw [empLogMeanExp_def]
  exact (log_exp m).symm.trans_le (log_le_log (exp_pos m) hexp_le)

/-- Pointwise elementary upper bound: on any nonempty mini-batch ($n > 0$),
`empLogMeanExp F xs ≤ empPartFun F xs - 1`. -/
theorem empLogMeanExp_le_empPartFun_sub_one {α : Type*} {n : ℕ} (hn : 0 < n) (F : α → ℝ)
    (xs : Fin n → α) :
    empLogMeanExp F xs ≤ empPartFun F xs - 1 := by
  rw [empLogMeanExp_def]
  exact log_le_sub_one_of_pos (empPartFun_pos hn F xs)

/-- Whenever $F \in L^1(Q)$ and $e^F \in L^1(Q)$ under a probability measure $Q$ with $n > 0$, the
empirical log-mean-exp functional `empLogMeanExp F` is integrable on $Q^{\otimes n}$. -/
theorem integrable_empLogMeanExp {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) {F : α → ℝ}
    (hF : Integrable F Q) (hFQ : Integrable (fun x ↦ exp (F x)) Q) :
    Integrable (empLogMeanExp (n := n) F) (Measure.pi fun _ : Fin n ↦ Q) := by
  let μn := Measure.pi fun _ : Fin n ↦ Q
  have hL : Integrable (fun xs : Fin n → α ↦ (∑ i : Fin n, F (xs i)) / (n : ℝ)) μn :=
    (integrable_sum_univ fun i ↦ integrable_comp_pi_eval hF i).div_const (n : ℝ)
  have hPart : Integrable (empPartFun (n := n) F) μn := integrable_empPartFun hFQ
  have hU : Integrable (fun xs : Fin n → α ↦ empPartFun F xs - 1) μn :=
    hPart.sub (integrable_const 1)
  have haem : AEStronglyMeasurable (empLogMeanExp (n := n) F) μn := by
    rw [funext (empLogMeanExp_def F)]
    exact (measurable_log.comp_aemeasurable hPart.aemeasurable).aestronglyMeasurable
  refine (hL.abs.add hU.abs).mono' haem (ae_of_all _ fun xs ↦ ?_)
  have hlow := mean_le_empLogMeanExp hn F xs
  have hhigh := empLogMeanExp_le_empPartFun_sub_one hn F xs
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  rcases le_total 0 (empLogMeanExp F xs) with h0 | h0
  · rw [abs_of_nonneg h0]
    linarith [le_abs_self (empPartFun F xs - 1), abs_nonneg ((∑ i : Fin n, F (xs i)) / (n : ℝ))]
  · rw [abs_of_nonpos h0]
    linarith [neg_le_abs ((∑ i : Fin n, F (xs i)) / (n : ℝ)), abs_nonneg (empPartFun F xs - 1)]

/-- **Downward finite-sample Jensen bias of empirical log-mean-exp**: for any probability measure
$Q$, batch size $n > 0$, and critic $F \in L^1(Q)$ with $e^F \in L^1(Q)$,
$\mathbb{E}_{Q^{\otimes n}}[\mathrm{empLogMeanExp}_F] \le \log \mathbb{E}_Q[e^F]$. -/
theorem integral_empLogMeanExp_le_log_integral_exp {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) {F : α → ℝ}
    (hF : Integrable F Q) (hFQ : Integrable (fun x ↦ exp (F x)) Q) :
    ∫ xs, empLogMeanExp F xs ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ log (∫ x, exp (F x) ∂Q) := by
  let μn := Measure.pi fun _ : Fin n ↦ Q
  let Z : ℝ := ∫ x, exp (F x) ∂Q
  have hZ : 0 < Z := integral_exp_pos hFQ
  have hIntLME : Integrable (empLogMeanExp (n := n) F) μn :=
    integrable_empLogMeanExp hn hF hFQ
  have hPart : Integrable (empPartFun (n := n) F) μn := integrable_empPartFun hFQ
  have hSum : Integrable (fun xs : Fin n → α ↦ log Z + empPartFun F xs / Z) μn :=
    (integrable_const (log Z)).add (hPart.div_const Z)
  have hIntRHS : Integrable (fun xs : Fin n → α ↦ (log Z + empPartFun F xs / Z) - 1) μn :=
    hSum.sub (integrable_const 1)
  have hpt : ∀ xs : Fin n → α, empLogMeanExp F xs ≤ (log Z + empPartFun F xs / Z) - 1 := fun xs ↦ by
    have hp : 0 < empPartFun F xs := empPartFun_pos hn F xs
    have hlog := log_le_sub_one_of_pos (div_pos hp hZ)
    rw [log_div hp.ne' hZ.ne'] at hlog
    rw [empLogMeanExp_def]
    linarith
  calc ∫ xs, empLogMeanExp F xs ∂μn
      ≤ ∫ xs, ((log Z + empPartFun F xs / Z) - 1) ∂μn := integral_mono hIntLME hIntRHS hpt
    _ = (log Z + (∫ xs, empPartFun F xs ∂μn) / Z) - 1 := by
        rw [integral_sub hSum (integrable_const 1),
          integral_add (integrable_const (log Z)) (hPart.div_const Z),
          integral_const, integral_const, integral_div, probReal_univ, one_smul, one_smul]
    _ = log Z := by
        rw [integral_empPartFun_eq hn hFQ, div_self hZ.ne']
        ring

private lemma integral_empDVEst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {PJ PM : Measure (α × β)} [IsProbabilityMeasure PJ] [IsProbabilityMeasure PM]
    {n : ℕ} (hn : 0 < n) {F : α × β → ℝ} (hFJ : Integrable F PJ)
    (hFM_lin : Integrable F PM) (hFM_exp : Integrable (fun z ↦ exp (F z)) PM) :
    ∫ p, empDVEst F p.1 p.2 ∂
        ((Measure.pi fun _ : Fin n ↦ PJ).prod (Measure.pi fun _ : Fin n ↦ PM)) =
      ∫ z, F z ∂PJ - ∫ ms, empLogMeanExp F ms ∂(Measure.pi fun _ : Fin n ↦ PM) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let μJ := Measure.pi fun _ : Fin n ↦ PJ
  let μM := Measure.pi fun _ : Fin n ↦ PM
  have hMeanJ_int : Integrable (fun zs : Fin n → α × β ↦ (∑ i : Fin n, F (zs i)) / (n : ℝ)) μJ :=
    (integrable_sum_univ fun i ↦ integrable_comp_pi_eval hFJ i).div_const (n : ℝ)
  have hMeanJ_eq : ∫ zs, (∑ i : Fin n, F (zs i)) / (n : ℝ) ∂μJ = ∫ z, F z ∂PJ := by
    rw [integral_div, integral_sum_univ fun i ↦ integrable_comp_pi_eval hFJ i]
    simp_rw [integral_comp_pi_eval hFJ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn0]
  have hLME_int : Integrable (empLogMeanExp (n := n) F) μM :=
    integrable_empLogMeanExp hn hFM_lin hFM_exp
  simp_rw [empDVEst_def]
  rw [integral_sub (hMeanJ_int.comp_fst μM) (hLME_int.comp_snd μJ)]
  have hi1 : ∫ p, (∑ i : Fin n, F (p.1 i)) / (n : ℝ) ∂(μJ.prod μM) =
      ∫ zs, (∑ i : Fin n, F (zs i)) / (n : ℝ) ∂μJ := by
    simpa [probReal_univ] using
      integral_prod_mul (μ := μJ) (ν := μM)
        (fun zs : Fin n → α × β ↦ (∑ i : Fin n, F (zs i)) / (n : ℝ)) (fun _ ↦ (1 : ℝ))
  have hi2 : ∫ p, empLogMeanExp F p.2 ∂(μJ.prod μM) = ∫ ms, empLogMeanExp F ms ∂μM := by
    simpa [probReal_univ] using
      integral_prod_mul (μ := μJ) (ν := μM)
        (fun _ : Fin n → α × β ↦ (1 : ℝ)) (empLogMeanExp (n := n) F)
  rw [hi1, hi2, hMeanJ_eq]

/-- **Upward finite-sample bias of the fixed-critic empirical Donsker--Varadhan estimator**: for
independent joint mini-batch `zs` $\sim P_{X,Y}^{\otimes n}$ and marginal mini-batch
`ms` $\sim (P_X \otimes P_Y)^{\otimes n}$ of positive size $n > 0$, the expected empirical DV
estimate is at least the population DV objective `dvMIObj X Y P F`. -/
theorem dvMIObj_le_integral_empDVEst {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {F : α × β → ℝ}
    (hFJ : Integrable F (P.map fun ω ↦ (X ω, Y ω)))
    (hFM_lin : Integrable F ((P.map X).prod (P.map Y)))
    (hFM_exp : Integrable (fun z ↦ exp (F z)) ((P.map X).prod (P.map Y))) :
    dvMIObj X Y P F ≤
      ∫ p, empDVEst F p.1 p.2 ∂
        ((Measure.pi fun _ : Fin n ↦ P.map fun ω ↦ (X ω, Y ω)).prod
          (Measure.pi fun _ : Fin n ↦ (P.map X).prod (P.map Y))) := by
  rw [integral_empDVEst_prod hn hFJ hFM_lin hFM_exp, dvMIObj_def, dvObjective_def]
  linarith [integral_empLogMeanExp_le_log_integral_exp hn hFM_lin hFM_exp]

/-- Bounded-measurable specialization of `dvMIObj_le_integral_empDVEst`: every bounded measurable
joint critic $F$ yields an upward-biased empirical DV estimator on mini-batches of size $n > 0$. -/
theorem dvMIObj_le_integral_empDVEst_of_bdd {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {F : α × β → ℝ} (hFm : Measurable F)
    (hFb : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    dvMIObj X Y P F ≤
      ∫ p, empDVEst F p.1 p.2 ∂
        ((Measure.pi fun _ : Fin n ↦ P.map fun ω ↦ (X ω, Y ω)).prod
          (Measure.pi fun _ : Fin n ↦ (P.map X).prod (P.map Y))) := by
  obtain ⟨C, hC⟩ := hFb
  have hFJ : Integrable F (P.map fun ω ↦ (X ω, Y ω)) :=
    .of_bound hFm.aestronglyMeasurable C (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hC z))
  have hFM_lin : Integrable F ((P.map X).prod (P.map Y)) :=
    .of_bound hFm.aestronglyMeasurable C (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hC z))
  have hFM_exp : Integrable (fun z ↦ exp (F z)) ((P.map X).prod (P.map Y)) :=
    .of_bound (continuous_exp.measurable.comp hFm).aestronglyMeasurable (exp C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.2 (le_of_abs_le (hC z)))
  exact dvMIObj_le_integral_empDVEst hn hFJ hFM_lin hFM_exp

end FiniteSampleBias

/-! ### 4. Concrete Batch-Size $n = 2$ Counterexamples Refuting the Upward Log-Sum-Exp Claim -/

section Counterexamples

private lemma uniformBoolMeasure_real_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 1 / 2 := by
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma integral_uniformBoolMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolMeasure = (g false + g true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, uniformBoolMeasure_real_singleton,
    uniformBoolMeasure_real_singleton, smul_eq_mul, smul_eq_mul]
  ring

private lemma pi_two_uniformBoolMeasure_singleton (bs : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) {bs} = (4 : ℝ≥0∞)⁻¹ := by
  have hset : ({bs} : Set (Fin 2 → Bool)) = Set.univ.pi fun i : Fin 2 ↦ {bs i} := by
    ext x; simp [funext_iff]
  rw [hset, Measure.pi_pi, Fin.prod_univ_two, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma integral_pi_two_uniformBoolMeasure (h : (Fin 2 → Bool) → ℝ) :
    ∫ bs, h bs ∂(Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) =
      (h ![false, false] + h ![false, true] + h ![true, false] + h ![true, true]) / 4 := by
  let μ₂ := Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure
  let e : (Fin 2 → Bool) ≃ Bool × Bool := MeasurableEquiv.finTwoArrow.toEquiv
  have hreal : ∀ bs : Fin 2 → Bool, μ₂.real {bs} = 1 / 4 := fun bs ↦ by
    simp only [μ₂, Measure.real, pi_two_uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hsum_eq : ∑ bs : Fin 2 → Bool, μ₂.real {bs} • h bs =
      ∑ p : Bool × Bool, μ₂.real {e.symm p} • h (e.symm p) :=
    (e.symm.sum_comp (fun bs ↦ μ₂.real {bs} • h bs)).symm
  rw [integral_fintype Integrable.of_finite, hsum_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hreal, smul_eq_mul]
  have hp : ∀ b₀ b₁ : Bool, e.symm (b₀, b₁) = ![b₀, b₁] := fun b₀ b₁ ↦ by
    ext i; fin_cases i <;> rfl
  simp only [hp]
  ring

private lemma integral_empLogMeanExp_bool_step (c : ℝ) :
    ∫ bs, empLogMeanExp (fun b : Bool ↦ if b then c else 0) bs
        ∂(Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) =
      c / 4 + log ((1 + exp c) / 2) / 2 := by
  rw [integral_pi_two_uniformBoolMeasure]
  have hff : empLogMeanExp (fun b : Bool ↦ if b then c else 0) ![false, false] = 0 := by
    rw [empLogMeanExp_def, empPartFun_def, Fin.sum_univ_two]; norm_num
  have hft : empLogMeanExp (fun b : Bool ↦ if b then c else 0) ![false, true] =
      log ((1 + exp c) / 2) := by
    rw [empLogMeanExp_def, empPartFun_def, Fin.sum_univ_two]; simp
  have htf : empLogMeanExp (fun b : Bool ↦ if b then c else 0) ![true, false] =
      log ((1 + exp c) / 2) := by
    rw [empLogMeanExp_def, empPartFun_def, Fin.sum_univ_two]; simp [add_comm]
  have htt : empLogMeanExp (fun b : Bool ↦ if b then c else 0) ![true, true] = c := by
    rw [empLogMeanExp_def, empPartFun_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    norm_num
  rw [hff, hft, htf, htt]
  ring

private lemma half_mul_lt_log_one_add_exp_div_two {c : ℝ} (hc : 0 < c) :
    c / 2 < log ((1 + exp c) / 2) := by
  have hr_gt : 1 < exp (c / 2) := one_lt_exp_iff.2 (half_pos hc)
  have hexp_sq : exp c = exp (c / 2) ^ 2 := by
    rw [sq, ← exp_add, add_halves]
  have hlt : exp (c / 2) < (1 + exp c) / 2 := by
    rw [hexp_sq]
    nlinarith [sq_pos_of_pos (sub_pos.2 hr_gt)]
  exact (log_exp (c / 2)).symm.trans_lt (log_lt_log (exp_pos _) hlt)

/-- **Strict downward bias of empirical log-mean-exp at batch size $n = 2$**: on a two-point
probability space, the expected empirical log-mean-exp functional is strictly smaller than
$\log \mathbb{E}_Q[e^F]$, refuting the assertion that Jensen's inequality biases the empirical
log-mean-exp upward. -/
theorem exists_bool_empLogMeanExp_strict_downward_bias_batchTwo :
    ∃ (Q : Measure Bool) (F : Bool → ℝ),
      IsProbabilityMeasure Q ∧ Measurable F ∧
        ∫ ms, empLogMeanExp F ms ∂(Measure.pi fun _ : Fin 2 ↦ Q) <
          log (∫ z, exp (F z) ∂Q) ∧
        ¬ (log (∫ z, exp (F z) ∂Q) ≤
          ∫ ms, empLogMeanExp F ms ∂(Measure.pi fun _ : Fin 2 ↦ Q)) := by
  let F : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hLME := integral_empLogMeanExp_bool_step 1
  have hZ : ∫ z, exp (F z) ∂uniformBoolMeasure = (1 + exp 1) / 2 := by
    rw [integral_uniformBoolMeasure]
    simp [F]
  have hlt := half_mul_lt_log_one_add_exp_div_two zero_lt_one
  have hstrict : ∫ ms, empLogMeanExp F ms ∂(Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) <
      log (∫ z, exp (F z) ∂uniformBoolMeasure) := by
    rw [hLME, hZ]
    linarith
  exact ⟨uniformBoolMeasure, F, inferInstance, Measurable.of_discrete, hstrict, not_le.2 hstrict⟩

private def idxSonata0 : Fin sonataDim := ⟨0, by rw [sonataDim_def]; decide⟩

private def idxRobo0 : Fin roboShapeDim := ⟨0, by rw [roboShapeDim_def]; decide⟩

private noncomputable def witnessSonataFeat (b : Bool) : EuclideanSpace ℝ (Fin sonataDim) :=
  if b then WithLp.toLp 2 (fun i : Fin sonataDim ↦ if i.1 = 0 then 1 else 0) else 0

private noncomputable def witnessProjHead : FeedforwardProj sonataDim 256 128 roboShapeDim :=
  FeedforwardProj.ofAffine
    { weight := fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
      bias := 0 }
    (by rw [roboShapeDim_def]; decide)
    (by rw [roboShapeDim_def])

private noncomputable def witnessLabelVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  if b then WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) else 0

private noncomputable def witnessCriticNet : DVCriticNet (roboShapeDim + 1) 64 32 where
  layer1 :=
    { weight := fun r j ↦
        if r.1 = 0 then
          if j = Fin.castAdd 1 idxRobo0 then 1
          else if j = Fin.natAdd roboShapeDim (0 : Fin 1) then 1
          else 0
        else if r.1 = 1 then
          if j = Fin.castAdd 1 idxRobo0 then -1
          else if j = Fin.natAdd roboShapeDim (0 : Fin 1) then -1
          else 0
        else 0
      bias := WithLp.toLp 2 fun r : Fin 64 ↦
        if r.1 = 0 then -1 else if r.1 = 1 then 1 else 0 }
  layer2 :=
    { weight := fun m r ↦
        if m.1 = 0 then
          if r.1 = 0 then 1 else if r.1 = 1 then 1 else 0
        else 0
      bias := 0 }
  outWeight := WithLp.toLp 2 fun m : Fin 32 ↦ if m.1 = 0 then 4 else 0
  outBias := 0

private lemma witnessProjHead_eval_feat (b : Bool) :
    witnessProjHead.eval (witnessSonataFeat b) =
      if b then WithLp.toLp 2 (fun i : Fin roboShapeDim ↦ if i.1 = 0 then 1 else 0) else 0 := by
  unfold witnessProjHead witnessSonataFeat
  rw [FeedforwardProj.eval_ofAffine]
  ext i
  cases b
  · simp [AffineLayer.eval_ofLp_apply, Matrix.mulVec, dotProduct]
  · simp only [↓reduceIte, AffineLayer.eval_ofLp_apply, WithLp.ofLp_zero, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct]
    by_cases hi : i.1 = 0
    · simp only [hi, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single idxSonata0]
      · simp [idxSonata0]
      · intro j _ hj0
        have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [hjv]
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    · simp [hi]

private lemma norm_witnessSonataFeat_le (b : Bool) : ‖witnessSonataFeat b‖ ≤ 1 := by
  cases b
  · simp [witnessSonataFeat]
  · have hsq : ‖witnessSonataFeat true‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idxSonata0]
      · simp [witnessSonataFeat, idxSonata0]
      · intro j _ hj
        have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [witnessSonataFeat, hjv]
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg (witnessSonataFeat true)]

private lemma norm_witnessProj_le (b : Bool) :
    ‖witnessProjHead.eval (witnessSonataFeat b)‖ ≤ 1 := by
  cases b
  · simp [witnessProjHead_eval_feat]
  · have hsq : ‖witnessProjHead.eval (witnessSonataFeat true)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idxRobo0]
      · simp [witnessProjHead_eval_feat, idxRobo0]
      · intro j _ hj
        have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [witnessProjHead_eval_feat, hjv]
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg (witnessProjHead.eval (witnessSonataFeat true))]

private lemma norm_witnessLabelVec_le (b : Bool) : ‖witnessLabelVec b‖ ≤ 1 := by
  cases b
  · simp [witnessLabelVec]
  · have hsq : ‖witnessLabelVec true‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [witnessLabelVec]
    nlinarith [norm_nonneg (witnessLabelVec true)]

private lemma sum_two_hot {n : ℕ} (u : Fin n → ℝ) (i₀ i₁ : Fin n) (hne : i₁ ≠ i₀) (c : ℝ) :
    (∑ j : Fin n, (if j = i₀ then c else if j = i₁ then c else 0) * u j) =
      c * (u i₀ + u i₁) := by
  have hsplit : ∀ j : Fin n, (if j = i₀ then c else if j = i₁ then c else 0) * u j =
      c * ((if j = i₀ then u j else 0) + (if j = i₁ then u j else 0)) := fun j ↦ by
    by_cases h0 : j = i₀
    · subst h0; simp [hne.symm]
    · by_cases h1 : j = i₁
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp

private lemma witnessCriticNet_eval_pair (b₁ b₂ : Bool) :
    witnessCriticNet.eval
        (concatEuclidean (witnessProjHead.eval (witnessSonataFeat b₁)) (witnessLabelVec b₂)) =
      if b₁ = b₂ then 4 else 0 := by
  let u := concatEuclidean (witnessProjHead.eval (witnessSonataFeat b₁)) (witnessLabelVec b₂)
  let i₀ : Fin (roboShapeDim + 1) := Fin.castAdd 1 idxRobo0
  let i₁ : Fin (roboShapeDim + 1) := Fin.natAdd roboShapeDim (0 : Fin 1)
  have hi_ne : i₁ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁, idxRobo0, roboShapeDim_def] at hv
  have hu₀ : u.ofLp i₀ = if b₁ then 1 else 0 := by
    simp only [u, i₀, concatEuclidean_ofLp_castAdd, witnessProjHead_eval_feat, idxRobo0]
    cases b₁ <;> simp
  have hu₁ : u.ofLp i₁ = if b₂ then 1 else 0 := by
    simp only [u, i₁, concatEuclidean_ofLp_natAdd, witnessLabelVec]
    cases b₂ <;> simp
  let v₁ := reluVec (witnessCriticNet.layer1.eval u)
  have hv₁_0 : v₁.ofLp 0 = if b₁ ∧ b₂ then 1 else 0 := by
    simp only [v₁, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply, witnessCriticNet, Fin.val_zero,
      ↓reduceIte, Matrix.mulVec, dotProduct]
    change max ((∑ j : Fin (roboShapeDim + 1),
      (if j = i₀ then (1 : ℝ) else if j = i₁ then 1 else 0) * u.ofLp j) + (-1)) 0 = _
    rw [sum_two_hot u.ofLp i₀ i₁ hi_ne 1, hu₀, hu₁]
    cases b₁ <;> cases b₂ <;> norm_num
  have hv₁_1 : v₁.ofLp 1 = if ¬b₁ ∧ ¬b₂ then 1 else 0 := by
    have h1_val : (1 : Fin 64).1 = 1 := rfl
    simp only [v₁, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply, witnessCriticNet, h1_val,
      ↓reduceIte, Matrix.mulVec, dotProduct]
    change max ((∑ j : Fin (roboShapeDim + 1),
      (if j = i₀ then (-1 : ℝ) else if j = i₁ then -1 else 0) * u.ofLp j) + 1) 0 = _
    rw [sum_two_hot u.ofLp i₀ i₁ hi_ne (-1), hu₀, hu₁]
    cases b₁ <;> cases b₂ <;> norm_num
  let v₂ := reluVec (witnessCriticNet.layer2.eval v₁)
  have hv₂_0 : v₂.ofLp 0 = if b₁ = b₂ then 1 else 0 := by
    simp only [v₂, reluVec_ofLp_apply, AffineLayer.eval_ofLp_apply, witnessCriticNet, Fin.val_zero,
      ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    have hfin : ∀ r : Fin 64,
        (if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then 1 else 0) =
          (if r = (0 : Fin 64) then (1 : ℝ) else if r = (1 : Fin 64) then 1 else 0) := fun r ↦ by
      have hr0 : (r.1 = 0) ↔ r = (0 : Fin 64) := ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      have hr1 : (r.1 = 1) ↔ r = (1 : Fin 64) := ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      simp [hr0, hr1]
    simp_rw [hfin]
    rw [sum_two_hot v₁.ofLp 0 1 (by decide) 1, hv₁_0, hv₁_1]
    cases b₁ <;> cases b₂ <;> norm_num
  change witnessCriticNet.eval u = _
  rw [DVCriticNet.eval_def, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ m : Fin 32, v₂.ofLp m * witnessCriticNet.outWeight.ofLp m) +
    witnessCriticNet.outBias = _
  rw [Finset.sum_eq_single (0 : Fin 32)]
  · simp only [witnessCriticNet, Fin.val_zero, ↓reduceIte, WithLp.ofLp_toLp, add_zero, hv₂_0]
    cases b₁ <;> cases b₂ <;> norm_num
  · intro m _ hm0
    have hmv : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    simp only [witnessCriticNet, WithLp.ofLp_toLp, hmv, ↓reduceIte, mul_zero]
  · exact fun h0 ↦ (h0 (Finset.mem_univ _)).elim

private lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    Measurable (fun x ↦ decide (p x)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have h : (fun x ↦ decide (p x)) ⁻¹' s = Set.univ := by
      ext x; by_cases hx : p x <;> simp [hx, ht, hf]
    rw [h]; exact .univ
  · have h : (fun x ↦ decide (p x)) ⁻¹' s = {x | p x} := by
      ext x; by_cases hx : p x <;> simp [hx, ht, hf]
    rwa [h]
  · have h : (fun x ↦ decide (p x)) ⁻¹' s = {x | p x}ᶜ := by
      ext x; by_cases hx : p x <;> simp [hx, ht, hf]
    rw [h]; exact hp.compl
  · have h : (fun x ↦ decide (p x)) ⁻¹' s = ∅ := by
      ext x; by_cases hx : p x <;> simp [hx, ht, hf]
    rw [h]; exact .empty

private lemma map_xnor_prod_uniformBoolMeasure :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ decide (p.1 = p.2)) =
      uniformBoolMeasure := by
  have hm : Measurable (fun p : Bool × Bool ↦ decide (p.1 = p.2)) := Measurable.of_discrete
  have h4_add : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hprod : ∀ p : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
    rintro ⟨b₁, b₂⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hsing : ∀ b : Bool,
      ((uniformBoolMeasure.prod uniformBoolMeasure).map
        (fun p : Bool × Bool ↦ decide (p.1 = p.2))) {b} = uniformBoolMeasure {b} := fun b ↦ by
    rw [Measure.map_apply hm (measurableSet_singleton b)]
    cases b
    · have hpre : (fun p : Bool × Bool ↦ decide (p.1 = p.2)) ⁻¹' {false} =
          {(false, true)} ∪ {(true, false)} := by ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
      rw [hpre, measure_union (by simp) (measurableSet_singleton _), hprod, hprod,
        uniformBoolMeasure_singleton, h4_add]
    · have hpre : (fun p : Bool × Bool ↦ decide (p.1 = p.2)) ⁻¹' {true} =
          {(false, false)} ∪ {(true, true)} := by ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
      rw [hpre, measure_union (by simp) (measurableSet_singleton _), hprod, hprod,
        uniformBoolMeasure_singleton, h4_add]
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun b _ ↦ hsing b

private noncomputable def witnessJointCritic
    (z : EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  witnessCriticNet.eval (concatEuclidean z.1 z.2)

private lemma continuous_witnessJointCritic : Continuous witnessJointCritic :=
  witnessCriticNet.continuous_eval.comp continuous_concatEuclidean

private lemma witnessMarginalProd_map_critic :
    ((uniformBoolMeasure.map (witnessProjHead.eval ∘ witnessSonataFeat)).prod
        (uniformBoolMeasure.map witnessLabelVec)).map witnessJointCritic =
      uniformBoolMeasure.map (fun b : Bool ↦ if b then (4 : ℝ) else 0) := by
  have hZ_m : Measurable (witnessProjHead.eval ∘ witnessSonataFeat) := Measurable.of_discrete
  have hY_m : Measurable witnessLabelVec := Measurable.of_discrete
  have hF_m : Measurable witnessJointCritic := continuous_witnessJointCritic.measurable
  have hcomp : witnessJointCritic ∘
      Prod.map (witnessProjHead.eval ∘ witnessSonataFeat) witnessLabelVec =
      (fun b : Bool ↦ if b then (4 : ℝ) else 0) ∘ fun p : Bool × Bool ↦ decide (p.1 = p.2) := by
    ext ⟨b₁, b₂⟩
    simp only [Function.comp_apply, Prod.map_apply, witnessJointCritic, witnessCriticNet_eval_pair]
    cases b₁ <;> cases b₂ <;> simp
  rw [Measure.map_prod_map _ _ hZ_m hY_m, Measure.map_map hF_m (hZ_m.prodMap hY_m), hcomp,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_xnor_prod_uniformBoolMeasure]

private lemma witnessMarginalProd_integrals :
    (∫ z, witnessJointCritic z ∂
        ((uniformBoolMeasure.map (witnessProjHead.eval ∘ witnessSonataFeat)).prod
          (uniformBoolMeasure.map witnessLabelVec)) = 2) ∧
      (∫ z, exp (witnessJointCritic z) ∂
        ((uniformBoolMeasure.map (witnessProjHead.eval ∘ witnessSonataFeat)).prod
          (uniformBoolMeasure.map witnessLabelVec)) = (1 + exp 4) / 2) ∧
      (∫ ms, empLogMeanExp witnessJointCritic ms ∂
        (Measure.pi fun _ : Fin 2 ↦
          (uniformBoolMeasure.map (witnessProjHead.eval ∘ witnessSonataFeat)).prod
            (uniformBoolMeasure.map witnessLabelVec)) =
        1 + log ((1 + exp 4) / 2) / 2) := by
  let PM := (uniformBoolMeasure.map (witnessProjHead.eval ∘ witnessSonataFeat)).prod
    (uniformBoolMeasure.map witnessLabelVec)
  let step4 : Bool → ℝ := fun b ↦ if b then 4 else 0
  have hF_m : Measurable witnessJointCritic := continuous_witnessJointCritic.measurable
  have hstep_m : Measurable step4 := Measurable.of_discrete
  have hmapF : PM.map witnessJointCritic = uniformBoolMeasure.map step4 :=
    witnessMarginalProd_map_critic
  refine ⟨?_, ?_, ?_⟩
  · have h1 := integral_map (μ := PM) hF_m.aemeasurable (f := fun t : ℝ ↦ t)
      measurable_id.aestronglyMeasurable
    have h2 := integral_map (μ := uniformBoolMeasure) hstep_m.aemeasurable (f := fun t : ℝ ↦ t)
      measurable_id.aestronglyMeasurable
    rw [← h1, hmapF, h2, integral_uniformBoolMeasure]; simp [step4]; norm_num
  · have h1 := integral_map (μ := PM) hF_m.aemeasurable continuous_exp.aestronglyMeasurable
    have h2 := integral_map (μ := uniformBoolMeasure) hstep_m.aemeasurable
      continuous_exp.aestronglyMeasurable
    rw [← h1, hmapF, h2, integral_uniformBoolMeasure]; simp [step4]
  · have hvecF_m : Measurable (fun (ms : Fin 2 → _) (i : Fin 2) ↦ witnessJointCritic (ms i)) :=
      Measurable.of_eval fun i ↦ hF_m.comp (measurable_pi_apply i)
    have hvecS_m : Measurable (fun (bs : Fin 2 → Bool) (i : Fin 2) ↦ step4 (bs i)) :=
      Measurable.of_discrete
    have hm_id : Measurable (empLogMeanExp (n := 2) (id : ℝ → ℝ)) :=
      measurable_empLogMeanExp measurable_id
    have h1 := integral_map (μ := Measure.pi fun _ : Fin 2 ↦ PM) hvecF_m.aemeasurable
      hm_id.aestronglyMeasurable
    have h2 := integral_map (μ := Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure)
      hvecS_m.aemeasurable hm_id.aestronglyMeasurable
    have hpi1 : (Measure.pi fun _ : Fin 2 ↦ PM).map
        (fun ms i ↦ witnessJointCritic (ms i)) =
        Measure.pi (fun _ : Fin 2 ↦ PM.map witnessJointCritic) :=
      Measure.pi_map_pi fun _ ↦ hF_m.aemeasurable
    have hpi2 : Measure.pi (fun _ : Fin 2 ↦ uniformBoolMeasure.map step4) =
        (Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure).map (fun bs i ↦ step4 (bs i)) :=
      (Measure.pi_map_pi fun _ ↦ hstep_m.aemeasurable).symm
    have hf1 : (fun ms : Fin 2 → _ ↦ empLogMeanExp witnessJointCritic ms) =
        fun ms ↦ empLogMeanExp (id : ℝ → ℝ) (fun i ↦ witnessJointCritic (ms i)) := by
      ext ms; simp [empLogMeanExp_def, empPartFun_def]
    have hf2 : (fun bs : Fin 2 → Bool ↦ empLogMeanExp (id : ℝ → ℝ) (fun i ↦ step4 (bs i))) =
        fun bs ↦ empLogMeanExp step4 bs := by
      ext bs; simp [empLogMeanExp_def, empPartFun_def]
    rw [hf1, ← h1, hpi1, hmapF, hpi2, h2, hf2, integral_empLogMeanExp_bool_step 4]; ring

/-- **Concrete RoboShape architecture witness refuting the finite-sample underestimation claim at
batch size $n = 2$**: there exist a probability space $(\Omega, P)$, bounded 512-dimensional voxel
embeddings $X_0 : \Omega \to \mathbb{R}^{512}$, a trainable projection network
$\phi_\Theta : \mathrm{FeedforwardProj}\;512\;256\;128\;64$, bounded labels
$Y : \Omega \to \mathbb{R}^1$, and a two-hidden-layer ReLU critic
`net : DVCriticNet (roboShapeDim + 1) 64 32` such that for the compressed representation
$Z = \phi_\Theta \circ X_0$ and induced joint critic $F(z, y) = \mathrm{net.eval}(z \oplus y)$:
1. $I_P(Z; Y) = \mathrm{ofReal}(\log 2)$ is strictly positive and finite;
2. on $n = 2$ marginal mini-batches, $\mathbb{E}[\mathrm{empLogMeanExp}_F] < \log \mathbb{E}[e^F]$
   (strict downward log-mean-exp bias); and
3. on $n = 2$ mini-batches, the expected empirical DV estimate strictly exceeds both the population
   DV objective $\mathcal{J}_{\mathrm{DV}}(F)$ and the true mutual information $\log 2$. -/
theorem exists_roboShape_dvCriticNet_empDVEst_gt_mutualInfoRV :
    ∃ (P : Measure Bool)
      (X₀ : Bool → EuclideanSpace ℝ (Fin sonataDim))
      (ϕ : FeedforwardProj sonataDim 256 128 roboShapeDim)
      (Y : Bool → EuclideanSpace ℝ (Fin 1))
      (net : DVCriticNet (roboShapeDim + 1) 64 32),
      IsProbabilityMeasure P ∧ Measurable X₀ ∧ Measurable Y ∧
        (∀ b, ‖X₀ b‖ ≤ 1) ∧ (∀ b, ‖Y b‖ ≤ 1) ∧
        mutualInfoRV (ϕ.eval ∘ X₀) Y P = ENNReal.ofReal (log 2) ∧
        ∫ ms, empLogMeanExp (fun z ↦ net.eval (concatEuclidean z.1 z.2)) ms ∂
            (Measure.pi fun _ : Fin 2 ↦
              (P.map (ϕ.eval ∘ X₀)).prod (P.map Y)) <
          log (∫ z, exp (net.eval (concatEuclidean z.1 z.2)) ∂
            ((P.map (ϕ.eval ∘ X₀)).prod (P.map Y))) ∧
        dvMIObj (ϕ.eval ∘ X₀) Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)) < log 2 ∧
        log 2 <
          ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
            ((Measure.pi fun _ : Fin 2 ↦ P.map fun b ↦ ((ϕ.eval ∘ X₀) b, Y b)).prod
              (Measure.pi fun _ : Fin 2 ↦ (P.map (ϕ.eval ∘ X₀)).prod (P.map Y))) ∧
        mutualInfoRV (ϕ.eval ∘ X₀) Y P <
          ENNReal.ofReal
            (∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
              ((Measure.pi fun _ : Fin 2 ↦ P.map fun b ↦ ((ϕ.eval ∘ X₀) b, Y b)).prod
                (Measure.pi fun _ : Fin 2 ↦ (P.map (ϕ.eval ∘ X₀)).prod (P.map Y)))) := by
  let P := uniformBoolMeasure
  let X₀ := witnessSonataFeat
  let ϕ := witnessProjHead
  let Z := ϕ.eval ∘ X₀
  let Y := witnessLabelVec
  let net := witnessCriticNet
  have hZ_m : Measurable Z := Measurable.of_discrete
  have hY_m : Measurable Y := Measurable.of_discrete
  have hMI : mutualInfoRV Z Y P = ENNReal.ofReal (log 2) := by
    let retZ : EuclideanSpace ℝ (Fin roboShapeDim) → Bool :=
      fun z ↦ decide (1 / 2 ≤ z.ofLp idxRobo0)
    let retY : EuclideanSpace ℝ (Fin 1) → Bool := fun y ↦ decide (1 / 2 ≤ y.ofLp 0)
    have hretZ_m : Measurable retZ := measurable_decide_of_measurableSet
      (measurableSet_le measurable_const (EuclideanSpace.proj idxRobo0).continuous.measurable)
    have hretY_m : Measurable retY := measurable_decide_of_measurableSet
      (measurableSet_le measurable_const (EuclideanSpace.proj 0).continuous.measurable)
    have hretZ_comp : retZ ∘ Z = id := by
      ext b; simp only [Function.comp_apply, Z, ϕ, X₀, witnessProjHead_eval_feat, retZ, idxRobo0,
        id_eq]
      cases b <;> norm_num
    have hretY_comp : retY ∘ Y = id := by
      ext b; simp only [Function.comp_apply, Y, witnessLabelVec, retY, id_eq]
      cases b <;> norm_num
    have hid_mi : mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) P =
        ENNReal.ofReal (log 2) := by
      rw [mutualInfoRV_def]
      change mutualInfo (uniformBoolMeasure.map fun b ↦ (b, b)) = _
      rw [← diagonalBoolMeasure_def, mutualInfo_diagonalBoolMeasure]
    refine le_antisymm ?_ ?_
    · rw [← hid_mi]
      exact mutualInfoRV_comp_le measurable_id.aemeasurable measurable_id.aemeasurable hZ_m hY_m
    · have hle := mutualInfoRV_comp_le (P := P) hZ_m.aemeasurable hY_m.aemeasurable
        hretZ_m hretY_m
      rwa [hretZ_comp, hretY_comp, hid_mi] at hle
  obtain ⟨-, hIntExp_PM, hInt_LME⟩ := witnessMarginalProd_integrals
  have hInt_PJ : ∫ z, witnessJointCritic z ∂(P.map fun b ↦ (Z b, Y b)) = 4 := by
    rw [integral_map (hZ_m.prodMk hY_m).aemeasurable
      continuous_witnessJointCritic.aestronglyMeasurable, integral_uniformBoolMeasure]
    have h0 : witnessJointCritic (Z false, Y false) = 4 := witnessCriticNet_eval_pair false false
    have h1 : witnessJointCritic (Z true, Y true) = 4 := witnessCriticNet_eval_pair true true
    rw [h0, h1]; norm_num
  obtain ⟨hFJ, hFM_lin, hFM_exp⟩ := net.integrable_eval_concatEuclidean (P := P)
    hZ_m.aemeasurable hY_m.aemeasurable
    ⟨1, ae_of_all _ norm_witnessProj_le, ae_of_all _ norm_witnessLabelVec_le⟩
  have hInt_empDV : ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
      ((Measure.pi fun _ : Fin 2 ↦ P.map fun b ↦ (Z b, Y b)).prod
        (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y))) =
      3 - log ((1 + exp 4) / 2) / 2 := by
    rw [integral_empDVEst_prod (n := 2) (by decide) hFJ hFM_lin hFM_exp]
    exact congrArg₂ (· - ·) hInt_PJ hInt_LME |>.trans (by ring)
  have hlog_gt_two : 2 < log ((1 + exp 4) / 2) := by
    linarith [half_mul_lt_log_one_add_exp_div_two (by norm_num : (0 : ℝ) < 4)]
  have hlog_lt_four : log ((1 + exp 4) / 2) < 4 := by
    have h1 : 1 < exp (4 : ℝ) := one_lt_exp_iff.2 (by norm_num)
    exact (log_lt_log (by positivity) (by linarith : (1 + exp (4 : ℝ)) / 2 < exp 4)).trans_eq
      (log_exp 4)
  have hlog2_lt_one : log 2 < 1 := by
    have h2e : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact (log_lt_log zero_lt_two h2e).trans_eq (log_exp 1)
  have hdv_lt_log2 : dvMIObj Z Y P witnessJointCritic < log 2 := by
    rw [dvMIObj_def, dvObjective_def, hInt_PJ, hIntExp_PM]
    have hpos : 0 < (1 + exp (4 : ℝ)) / 2 := by positivity
    have hlog := log_lt_log (exp_pos 4) (by linarith : exp (4 : ℝ) < 2 * ((1 + exp 4) / 2))
    rw [log_exp, log_mul two_ne_zero hpos.ne'] at hlog
    linarith
  have hgt_log2 : log 2 < ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
      ((Measure.pi fun _ : Fin 2 ↦ P.map fun b ↦ (Z b, Y b)).prod
        (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y))) := by
    rw [hInt_empDV]; linarith
  have hgt_mi : mutualInfoRV Z Y P < ENNReal.ofReal
      (∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
        ((Measure.pi fun _ : Fin 2 ↦ P.map fun b ↦ (Z b, Y b)).prod
          (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y)))) := by
    rw [hMI, hInt_empDV, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
  have hstrict_lme : ∫ ms, empLogMeanExp witnessJointCritic ms ∂
      (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y)) <
      log (∫ z, exp (witnessJointCritic z) ∂((P.map Z).prod (P.map Y))) := by
    dsimp only [P, Z, ϕ, X₀, Y]; rw [hInt_LME, hIntExp_PM]; linarith
  exact ⟨P, X₀, ϕ, Y, net, inferInstance, Measurable.of_discrete, hY_m, norm_witnessSonataFeat_le,
    norm_witnessLabelVec_le, hMI, hstrict_lme, hdv_lt_log2, hgt_log2, hgt_mi⟩

/-- **Independent-feature RoboShape witness at batch size $n = 2$**: on independent compressed
RoboShape voxel embeddings $Z$ and labels $Y$ ($I_{P_{\mathrm{ind}}}(Z; Y) = 0$):
1. for a fixed `DVCriticNet (roboShapeDim + 1) 64 32` critic, the empirical log-mean-exp functional
   is strictly biased downward and the empirical DV estimator is strictly biased upward relative to
   `dvMIObj`; and
2. maximizing the empirical DV estimator over even the two-critic subset
   `{DVCriticNet.const 0, net}` in `DVCriticNet (roboShapeDim + 1) 64 32` yields a strictly positive
   expected MI estimate $> 0 = I_{P_{\mathrm{ind}}}(Z; Y)$. -/
theorem exists_indep_roboShape_dvCriticNet_batchTwo_pos :
    ∃ (P : Measure (Bool × Bool))
      (X₀ : Bool × Bool → EuclideanSpace ℝ (Fin sonataDim))
      (ϕ : FeedforwardProj sonataDim 256 128 roboShapeDim)
      (Y : Bool × Bool → EuclideanSpace ℝ (Fin 1))
      (net : DVCriticNet (roboShapeDim + 1) 64 32),
      IsProbabilityMeasure P ∧ ((ϕ.eval ∘ X₀) ⟂ᵢ[P] Y) ∧
        mutualInfoRV (ϕ.eval ∘ X₀) Y P = 0 ∧
        ∫ ms, empLogMeanExp (fun z ↦ net.eval (concatEuclidean z.1 z.2)) ms ∂
            (Measure.pi fun _ : Fin 2 ↦ (P.map (ϕ.eval ∘ X₀)).prod (P.map Y)) <
          log (∫ z, exp (net.eval (concatEuclidean z.1 z.2)) ∂
            ((P.map (ϕ.eval ∘ X₀)).prod (P.map Y))) ∧
        dvMIObj (ϕ.eval ∘ X₀) Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)) <
          ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
            ((Measure.pi fun _ : Fin 2 ↦ P.map fun ω ↦ ((ϕ.eval ∘ X₀) ω, Y ω)).prod
              (Measure.pi fun _ : Fin 2 ↦ (P.map (ϕ.eval ∘ X₀)).prod (P.map Y))) ∧
        0 < ∫ p, max
            (empDVEst (fun z ↦
              (DVCriticNet.const (dIn := roboShapeDim + 1) (h₁ := 64) (h₂ := 32) 0).eval
                (concatEuclidean z.1 z.2)) p.1 p.2)
            (empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2) ∂
            ((Measure.pi fun _ : Fin 2 ↦ P.map fun ω ↦ ((ϕ.eval ∘ X₀) ω, Y ω)).prod
              (Measure.pi fun _ : Fin 2 ↦ (P.map (ϕ.eval ∘ X₀)).prod (P.map Y))) := by
  let P₀ := uniformBoolMeasure
  let P := P₀.prod P₀
  let X₀ : Bool × Bool → EuclideanSpace ℝ (Fin sonataDim) := fun ω ↦ witnessSonataFeat ω.1
  let ϕ := witnessProjHead
  let Z := ϕ.eval ∘ X₀
  let Y : Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ witnessLabelVec ω.2
  let net := witnessCriticNet
  have hZ_m : Measurable Z := Measurable.of_discrete
  have hY_m : Measurable Y := Measurable.of_discrete
  have hF_m : Measurable witnessJointCritic := continuous_witnessJointCritic.measurable
  have hmap_Z : P.map Z = P₀.map (ϕ.eval ∘ witnessSonataFeat) := by
    have hcomp : Z = (ϕ.eval ∘ witnessSonataFeat) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap_Y : P.map Y = P₀.map witnessLabelVec := by
    have hcomp : Y = witnessLabelVec ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hmap_ZY : (P.map fun ω ↦ (Z ω, Y ω)) = (P.map Z).prod (P.map Y) := by
    rw [hmap_Z, hmap_Y]
    exact (Measure.map_prod_map P₀ P₀
      (Measurable.of_discrete : Measurable (ϕ.eval ∘ witnessSonataFeat))
      (Measurable.of_discrete : Measurable witnessLabelVec)).symm
  have hindep : Z ⟂ᵢ[P] Y :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_m.aemeasurable hY_m.aemeasurable).2 hmap_ZY
  have hMI0 : mutualInfoRV Z Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hZ_m.aemeasurable hY_m.aemeasurable).2 hindep
  let PM₀ := (P₀.map (ϕ.eval ∘ witnessSonataFeat)).prod (P₀.map witnessLabelVec)
  have hPM_eq : (P.map Z).prod (P.map Y) = PM₀ := by rw [hmap_Z, hmap_Y]
  obtain ⟨hIntLin_PM, hIntExp_PM, hInt_LME⟩ := witnessMarginalProd_integrals
  obtain ⟨hFJ, hFM_lin, hFM_exp⟩ := net.integrable_eval_concatEuclidean (P := P)
    hZ_m.aemeasurable hY_m.aemeasurable
    ⟨1, ae_of_all _ fun ω ↦ norm_witnessProj_le ω.1,
      ae_of_all _ fun ω ↦ norm_witnessLabelVec_le ω.2⟩
  have hInt_empDV : ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
      ((Measure.pi fun _ : Fin 2 ↦ P.map fun ω ↦ (Z ω, Y ω)).prod
        (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y))) =
      1 - log ((1 + exp 4) / 2) / 2 := by
    rw [integral_empDVEst_prod (n := 2) (by decide) hFJ hFM_lin hFM_exp, hmap_ZY, hPM_eq]
    exact congrArg₂ (· - ·) hIntLin_PM hInt_LME |>.trans (by ring)
  have hlog_gt_two : 2 < log ((1 + exp 4) / 2) := by
    linarith [half_mul_lt_log_one_add_exp_div_two (by norm_num : (0 : ℝ) < 4)]
  have hMax_pos : 0 < ∫ p, max
      (empDVEst (fun z ↦
        (DVCriticNet.const (dIn := roboShapeDim + 1) (h₁ := 64) (h₂ := 32) 0).eval
          (concatEuclidean z.1 z.2)) p.1 p.2)
      (empDVEst witnessJointCritic p.1 p.2) ∂
      ((Measure.pi fun _ : Fin 2 ↦ P.map fun ω ↦ (Z ω, Y ω)).prod
        (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y))) := by
    rw [hmap_ZY, hPM_eq]
    let step4 : Bool → ℝ := fun b ↦ if b then 4 else 0
    have hstep_m : Measurable step4 := Measurable.of_discrete
    let G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
      fun q ↦ max 0 ((∑ i : Fin 2, q.1 i) / (2 : ℝ) - empLogMeanExp (n := 2) id q.2)
    have hG_m : Measurable G := by
      have hm_lme : Measurable (empLogMeanExp (n := 2) (id : ℝ → ℝ)) :=
        measurable_empLogMeanExp measurable_id
      fun_prop
    let vecF : (Fin 2 → EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin 1)) →
        (Fin 2 → ℝ) := fun zs i ↦ witnessJointCritic (zs i)
    let vecS : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun bs i ↦ step4 (bs i)
    have hvecF_m : Measurable vecF :=
      Measurable.of_eval fun i ↦ hF_m.comp (measurable_pi_apply i)
    have hvecS_m : Measurable vecS := Measurable.of_discrete
    have hfun_eq : (fun p : (Fin 2 → _) × (Fin 2 → _) ↦
        max (empDVEst (fun z ↦
          (DVCriticNet.const (dIn := roboShapeDim + 1) (h₁ := 64) (h₂ := 32) 0).eval
            (concatEuclidean z.1 z.2)) p.1 p.2)
          (empDVEst witnessJointCritic p.1 p.2)) =
        fun p ↦ G (Prod.map vecF vecF p) := by
      ext ⟨zs, ms⟩
      have h0 : empDVEst (fun z : EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin 1) ↦
          (DVCriticNet.const (dIn := roboShapeDim + 1) (h₁ := 64) (h₂ := 32) 0).eval
            (concatEuclidean z.1 z.2)) zs ms = 0 := by
        simpa only [DVCriticNet.eval_const] using empDVEst_const (by decide : 0 < 2) 0 zs ms
      rw [h0]; simp [G, vecF, empDVEst_def, empLogMeanExp_def, empPartFun_def]
    let μB := Measure.pi fun _ : Fin 2 ↦ P₀
    have hpiF : (Measure.pi fun _ : Fin 2 ↦ PM₀).map vecF = μB.map vecS := by
      calc (Measure.pi fun _ : Fin 2 ↦ PM₀).map vecF
          = Measure.pi (fun _ : Fin 2 ↦ PM₀.map witnessJointCritic) :=
            Measure.pi_map_pi fun _ ↦ hF_m.aemeasurable
        _ = Measure.pi (fun _ : Fin 2 ↦ P₀.map step4) := by rw [witnessMarginalProd_map_critic]
        _ = μB.map vecS := (Measure.pi_map_pi fun _ ↦ hstep_m.aemeasurable).symm
    have hpush : ((Measure.pi fun _ : Fin 2 ↦ PM₀).prod (Measure.pi fun _ : Fin 2 ↦ PM₀)).map
        (Prod.map vecF vecF) = (μB.prod μB).map (Prod.map vecS vecS) := by
      rw [← Measure.map_prod_map _ _ hvecF_m hvecF_m, hpiF,
        Measure.map_prod_map _ _ hvecS_m hvecS_m]
    have h1 := integral_map
      (μ := (Measure.pi fun _ : Fin 2 ↦ PM₀).prod (Measure.pi fun _ : Fin 2 ↦ PM₀))
      (hvecF_m.prodMap hvecF_m).aemeasurable hG_m.aestronglyMeasurable
    have h2 := integral_map (μ := μB.prod μB)
      (hvecS_m.prodMap hvecS_m).aemeasurable hG_m.aestronglyMeasurable
    rw [hfun_eq, ← h1, hpush, h2, integral_fintype Integrable.of_finite]
    let bc₀ : (Fin 2 → Bool) × (Fin 2 → Bool) := (![true, true], ![false, false])
    have hterm_pos : 0 < (μB.prod μB).real {bc₀} • G (Prod.map vecS vecS bc₀) := by
      have hmeas_bc₀ : (μB.prod μB) {bc₀} = (16 : ℝ≥0∞)⁻¹ := by
        rw [show ({bc₀} : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) =
          {![true, true]} ×ˢ {![false, false]} by ext ⟨a, b⟩; simp [bc₀, Prod.ext_iff],
          Measure.prod_prod, pi_two_uniformBoolMeasure_singleton,
          pi_two_uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
        norm_num
      have hreal_bc₀ : (μB.prod μB).real {bc₀} = 1 / 16 := by
        simp only [Measure.real, hmeas_bc₀, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
      have hG_bc₀ : G (Prod.map vecS vecS bc₀) = 4 := by
        simp only [G, vecS, bc₀, Prod.map_apply, empLogMeanExp_def, empPartFun_def,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, step4,
          Bool.false_eq_true, ↓reduceIte, id_eq, Nat.cast_ofNat]
        norm_num
      rw [hreal_bc₀, hG_bc₀, smul_eq_mul]; norm_num
    refine hterm_pos.trans_le (Finset.single_le_sum
      (f := fun bc ↦ (μB.prod μB).real {bc} • G (Prod.map vecS vecS bc))
      (fun bc _ ↦ smul_nonneg measureReal_nonneg (le_max_left 0 _)) (Finset.mem_univ bc₀))
  have hstrict_lme : ∫ ms, empLogMeanExp witnessJointCritic ms ∂
      (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y)) <
      log (∫ z, exp (witnessJointCritic z) ∂((P.map Z).prod (P.map Y))) := by
    rw [hPM_eq, hInt_LME, hIntExp_PM]; linarith
  have hstrict_dv : dvMIObj Z Y P (fun z ↦ net.eval (concatEuclidean z.1 z.2)) <
      ∫ p, empDVEst (fun z ↦ net.eval (concatEuclidean z.1 z.2)) p.1 p.2 ∂
        ((Measure.pi fun _ : Fin 2 ↦ P.map fun ω ↦ (Z ω, Y ω)).prod
          (Measure.pi fun _ : Fin 2 ↦ (P.map Z).prod (P.map Y))) := by
    rw [hInt_empDV, dvMIObj_def, dvObjective_def, hmap_ZY, hPM_eq]
    change ∫ z, witnessJointCritic z ∂PM₀ - log (∫ z, exp (witnessJointCritic z) ∂PM₀) < _
    rw [hIntLin_PM, hIntExp_PM]; linarith
  exact ⟨P, X₀, ϕ, Y, net, inferInstance, hindep, hMI0, hstrict_lme, hstrict_dv, hMax_pos⟩

end Counterexamples

end Papers.arxiv_2608_21380
