module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2601_02705.Asymptotics
public import Papers.arxiv_2601_02705.StationaryMeasure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment Generating Functions and Partitioned Component Measures

This module formalizes under standard Lean axioms the four state-space-restricted scaled queue
length measures $\nu_{i,j}^{(n)}$, their exact partition identity
$\nu^{(n)} = \nu_{1,1}^{(n)} + \nu_{2,1}^{(n)} + \nu_{1,2}^{(n)} + \nu_{2,2}^{(n)}$,
the component and total moment generating functions $\psi_{i,j}(\theta)$, $\psi(\theta)$, and
$\varphi_{i,j}^{(n)}(\theta) = \psi_{i,j}^{(n)}(\theta / \sqrt{n})$, their exact finiteness
criteria, all closed-form evaluations for $\rho_1 \neq 1$ and $\rho_1 = 1$, and the bridge
identifying `piZero` with `piZeroClosed`.

## Main declarations

- `Papers.arxiv_2601_02705.scaledCompMeasure11`, `scaledCompMeasure21`,
  `scaledCompMeasure12`, `scaledCompMeasure22`: restricted pushforward measures $\nu_{i,j}^{(n)}$
  on $\mathbb{R}$.
- `Papers.arxiv_2601_02705.scaledQueueLengthMeasure_eq_sum_comp`: measure-level partition
  $\nu^{(n)} = \nu_{1,1}^{(n)} + \nu_{2,1}^{(n)} + \nu_{1,2}^{(n)} + \nu_{2,2}^{(n)}$.
- `Papers.arxiv_2601_02705.psiComp11`, `psiComp21`, `psiComp12`, `psiComp22`, `psiTotal`:
  component and total MGFs of the stationary queue length $L$.
- `Papers.arxiv_2601_02705.varphiComp11`, `varphiComp21`, `varphiComp12`, `varphiComp22`,
  `varphiTotal`: scaled component and total MGFs $\varphi_{i,j}^{(n)}(\theta) =
  \psi_{i,j}(\theta / \sqrt{n})$.
- `Papers.arxiv_2601_02705.integrableOn_exp_level_S11Set`,
  `integrableOn_exp_level_S21Set`, `integrableOn_exp_level_S12Set`,
  `integrableOn_exp_level_S22Set_iff`: exact exponential integrability criteria on each region.
- `Papers.arxiv_2601_02705.psiComp11_eq_of_rho1_ne_one`,
  `psiComp21_eq_of_rho1_ne_one`, `psiComp12_eq_of_rho1_ne_one`,
  `psiComp22_eq_of_rho1_ne_one`: closed-form component MGFs for $\rho_1 \neq 1$.
- `Papers.arxiv_2601_02705.psiComp11_eq_of_rho1_eq_one`,
  `psiComp21_eq_of_rho1_eq_one`, `psiComp12_eq_of_rho1_eq_one`,
  `psiComp22_eq_of_rho1_eq_one`: closed-form component MGFs for $\rho_1 = 1$.
- `Papers.arxiv_2601_02705.piZero_eq_piZeroClosed`: exact equivalence between `piZero` and
  `piZeroClosed`.

## Source correspondence

* `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`):
  - Section 2 (`\eqn{psi 11}`–`\eqn{psi 22 1}`): `psiComp11`–`psiComp22`, `psiTotal`,
    finiteness criteria, and closed-form identities.
  - Section 4 (`\eqn{partition}`): `scaledCompMeasure11`–`scaledCompMeasure22`,
    `scaledQueueLengthMeasure_eq_sum_comp`, `varphiComp11`–`varphiComp22`.

## Formalization notes

In Section 2 of `arXiv:2601.02705v1`, `\eqn{psi 11}` and `\eqn{psi 21}` omit the boundary side
condition $\rho_1 e^\theta \neq 1$ (equivalently $\theta \neq -\log \rho_1$). Here
`psiComp11_eq_of_rho1_ne_one` and `psiComp21_eq_of_rho1_ne_one` state the explicit
$\rho_1 e^\theta \neq 1$ hypothesis, and `psiComp11_eq_of_rho1_mul_exp_eq_one` /
`psiComp21_eq_of_rho1_mul_exp_eq_one` record the exact boundary values.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_02705

private lemma measurableSet_of_queueState {ℓd ℓu : ℕ} (s : Set (QueueState ℓd ℓu)) :
    MeasurableSet s := trivial

/-! ### 1. Partitioned scaled queue-length measures $\nu_{i,j}^{(n)}$ -/

/-- Scaled queue-length component measure $\nu_{1,1}^{(n)}$ supported on $S_{1,1}$. -/
def scaledCompMeasure11 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : Measure ℝ :=
  ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S11Set ℓd ℓu)).map
    (scaledQueueLengthRV n)

/-- Scaled queue-length component measure $\nu_{2,1}^{(n)}$ supported on $S_{2,1}$. -/
def scaledCompMeasure21 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : Measure ℝ :=
  ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S21Set ℓd ℓu)).map
    (scaledQueueLengthRV n)

/-- Scaled queue-length component measure $\nu_{1,2}^{(n)}$ supported on $S_{1,2}$. -/
def scaledCompMeasure12 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : Measure ℝ :=
  ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S12Set ℓd ℓu)).map
    (scaledQueueLengthRV n)

/-- Scaled queue-length component measure $\nu_{2,2}^{(n)}$ supported on $S_{2,2}$. -/
def scaledCompMeasure22 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : Measure ℝ :=
  ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S22Set ℓd ℓu)).map
    (scaledQueueLengthRV n)

lemma scaledCompMeasure11_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2 =
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S11Set ℓd ℓu)).map
        (scaledQueueLengthRV n) := rfl

lemma scaledCompMeasure21_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2 =
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S21Set ℓd ℓu)).map
        (scaledQueueLengthRV n) := rfl

lemma scaledCompMeasure12_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2 =
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S12Set ℓd ℓu)).map
        (scaledQueueLengthRV n) := rfl

lemma scaledCompMeasure22_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2 =
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S22Set ℓd ℓu)).map
        (scaledQueueLengthRV n) := rfl

/-- Finiteness of `scaledCompMeasure11` under stability. -/
theorem isFiniteMeasure_scaledCompMeasure11 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsFiniteMeasure (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hprob := isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [scaledCompMeasure11_def]; infer_instance

/-- Finiteness of `scaledCompMeasure21` under stability. -/
theorem isFiniteMeasure_scaledCompMeasure21 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsFiniteMeasure (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hprob := isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [scaledCompMeasure21_def]; infer_instance

/-- Finiteness of `scaledCompMeasure12` under stability. -/
theorem isFiniteMeasure_scaledCompMeasure12 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsFiniteMeasure (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hprob := isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [scaledCompMeasure12_def]; infer_instance

/-- Finiteness of `scaledCompMeasure22` under stability. -/
theorem isFiniteMeasure_scaledCompMeasure22 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    IsFiniteMeasure (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  have hprob := isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [scaledCompMeasure22_def]; infer_instance

/-- Measure-level partition identity
$\nu^{(n)} = \nu_{1,1}^{(n)} + \nu_{2,1}^{(n)} + \nu_{1,2}^{(n)} + \nu_{2,2}^{(n)}$. -/
theorem scaledQueueLengthMeasure_eq_sum_comp (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2 =
      scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2 +
        scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2 +
        scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2 +
        scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2 := by
  let μ := stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2
  have h1 := μ.restrict_union (disjoint_S11Set_S21Set ℓd ℓu)
    (measurableSet_of_queueState (S21Set ℓd ℓu))
  have h2 := μ.restrict_union ((disjoint_S11Set_S12Set ℓd ℓu).union_left
    (disjoint_S21Set_S12Set ℓd ℓu)) (measurableSet_of_queueState (S12Set ℓd ℓu))
  have h3 := μ.restrict_union (((disjoint_S11Set_S22Set ℓd ℓu).union_left
    (disjoint_S21Set_S22Set ℓd ℓu)).union_left (disjoint_S12Set_S22Set ℓd ℓu))
    (measurableSet_of_queueState (S22Set ℓd ℓu))
  have hμ : μ = μ.restrict (S11Set ℓd ℓu) + μ.restrict (S21Set ℓd ℓu) +
      μ.restrict (S12Set ℓd ℓu) + μ.restrict (S22Set ℓd ℓu) := by
    calc
      μ = μ.restrict Set.univ := Measure.restrict_univ.symm
      _ = μ.restrict (S11Set ℓd ℓu ∪ S21Set ℓd ℓu ∪ S12Set ℓd ℓu ∪ S22Set ℓd ℓu) := by
          rw [s11_union_s21_union_s12_union_s22]
      _ = _ := by rw [h3, h2, h1]
  have hm : Measurable (scaledQueueLengthRV n (ℓd := ℓd) (ℓu := ℓu)) :=
    measurable_scaledQueueLengthRV n ℓd ℓu
  rw [scaledQueueLengthMeasure_def, scaledCompMeasure11_def, scaledCompMeasure21_def,
    scaledCompMeasure12_def, scaledCompMeasure22_def]
  conv_lhs => rw [show stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2 = μ from rfl, hμ]
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm]

/-- Setwise partition identity $\nu^{(n)}(E) = \sum_{i,j} \nu_{i,j}^{(n)}(E)$. -/
theorem scaledQueueLengthMeasure_apply_eq_sum_comp (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ)
    (E : Set ℝ) :
    scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2 E =
      scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2 E +
        scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2 E +
        scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2 E +
        scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2 E := by
  rw [scaledQueueLengthMeasure_eq_sum_comp]
  simp

/-- Real-valued setwise partition identity
$\nu^{(n)}(E) = \sum_{i,j} \nu_{i,j}^{(n)}(E)$ under stability. -/
theorem scaledQueueLengthMeasure_real_eq_sum_comp (n : ℕ) {ℓd ℓu : ℕ}
    (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu) {lam1 lam2 mu1 mu2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hr2 : rho2 lam2 mu2 < 1) (E : Set ℝ) :
    (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2).real E =
      (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2).real E +
        (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2).real E +
        (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2).real E +
        (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2).real E := by
  have := isFiniteMeasure_scaledCompMeasure11 n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  have := isFiniteMeasure_scaledCompMeasure21 n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  have := isFiniteMeasure_scaledCompMeasure12 n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  have := isFiniteMeasure_scaledCompMeasure22 n hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  simp only [measureReal_def, scaledQueueLengthMeasure_eq_sum_comp, add_apply]
  rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ E),
    ENNReal.toReal_add (by finiteness) (measure_ne_top _ E),
    ENNReal.toReal_add (measure_ne_top _ E) (measure_ne_top _ E)]

/-! ### 2. Component and total MGFs $\psi_{i,j}, \psi, \varphi_{i,j}^{(n)}$ -/

/-- Component MGF $\psi_{1,1}(\theta) = \mathbb{E}[e^{\theta L} 1((L, B) \in S_{1,1})]$. -/
def psiComp11 (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  ∫ x in S11Set ℓd ℓu, Real.exp (θ * (x.level : ℝ)) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

/-- Component MGF $\psi_{2,1}(\theta) = \mathbb{E}[e^{\theta L} 1((L, B) \in S_{2,1})]$. -/
def psiComp21 (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  ∫ x in S21Set ℓd ℓu, Real.exp (θ * (x.level : ℝ)) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

/-- Component MGF $\psi_{1,2}(\theta) = \mathbb{E}[e^{\theta L} 1((L, B) \in S_{1,2})]$. -/
def psiComp12 (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  ∫ x in S12Set ℓd ℓu, Real.exp (θ * (x.level : ℝ)) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

/-- Component MGF $\psi_{2,2}(\theta) = \mathbb{E}[e^{\theta L} 1((L, B) \in S_{2,2})]$. -/
def psiComp22 (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  ∫ x in S22Set ℓd ℓu, Real.exp (θ * (x.level : ℝ)) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

/-- Total MGF $\psi(\theta) = \mathbb{E}[e^{\theta L}]$ of the stationary queue length $L$. -/
def psiTotal (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  ∫ x : QueueState ℓd ℓu, Real.exp (θ * (x.level : ℝ))
    ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

lemma psiComp11_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ∫ x in S11Set ℓd ℓu, Real.exp (θ * (x.level : ℝ))
        ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

lemma psiComp21_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ∫ x in S21Set ℓd ℓu, Real.exp (θ * (x.level : ℝ))
        ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

lemma psiComp12_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ∫ x in S12Set ℓd ℓu, Real.exp (θ * (x.level : ℝ))
        ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

lemma psiComp22_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ∫ x in S22Set ℓd ℓu, Real.exp (θ * (x.level : ℝ))
        ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

lemma psiTotal_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiTotal ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ∫ x : QueueState ℓd ℓu, Real.exp (θ * (x.level : ℝ))
        ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

/-- Identification of `psiTotal` with `ProbabilityTheory.mgf` of `x.level` under
`stationaryMeasure`. -/
lemma psiTotal_eq_mgf (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    psiTotal ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf (fun x : QueueState ℓd ℓu ↦ (x.level : ℝ))
        (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

/-- Scaled component MGF $\varphi_{1,1}^{(n)}(\theta) = \int e^{\theta x}\,\nu_{1,1}^{(n)}(dx)$. -/
def varphiComp11 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  mgf id (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2) θ

/-- Scaled component MGF $\varphi_{2,1}^{(n)}(\theta) = \int e^{\theta x}\,\nu_{2,1}^{(n)}(dx)$. -/
def varphiComp21 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  mgf id (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2) θ

/-- Scaled component MGF $\varphi_{1,2}^{(n)}(\theta) = \int e^{\theta x}\,\nu_{1,2}^{(n)}(dx)$. -/
def varphiComp12 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  mgf id (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2) θ

/-- Scaled component MGF $\varphi_{2,2}^{(n)}(\theta) = \int e^{\theta x}\,\nu_{2,2}^{(n)}(dx)$. -/
def varphiComp22 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  mgf id (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2) θ

/-- Scaled total MGF $\varphi^{(n)}(\theta) = \int e^{\theta x}\,\nu^{(n)}(dx)$. -/
def varphiTotal (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) : ℝ :=
  mgf id (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) θ

lemma varphiComp11_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp11 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf id (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

lemma varphiComp21_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp21 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf id (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

lemma varphiComp12_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp12 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf id (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

lemma varphiComp22_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp22 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf id (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

lemma varphiTotal_def (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiTotal n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      mgf id (scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) θ := rfl

private lemma exp_theta_mul_scaled (n : ℕ) {ℓd ℓu : ℕ} (θ : ℝ) (x : QueueState ℓd ℓu) :
    Real.exp (θ * scaledQueueLengthRV n x) = Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)) := by
  rw [scaledQueueLengthRV_def, mul_div_assoc', div_mul_eq_mul_div]

/-- Scaling identity $\varphi_{1,1}^{(n)}(\theta) = \psi_{1,1}(\theta / \sqrt{n})$. -/
lemma varphiComp11_eq_psiComp11 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp11 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 (θ / Real.sqrt n) := by
  rw [varphiComp11_def, mgf, scaledCompMeasure11_def,
    integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable (by fun_prop)]
  simp only [id_eq, exp_theta_mul_scaled, psiComp11_def]

/-- Scaling identity $\varphi_{2,1}^{(n)}(\theta) = \psi_{2,1}(\theta / \sqrt{n})$. -/
lemma varphiComp21_eq_psiComp21 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp21 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 (θ / Real.sqrt n) := by
  rw [varphiComp21_def, mgf, scaledCompMeasure21_def,
    integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable (by fun_prop)]
  simp only [id_eq, exp_theta_mul_scaled, psiComp21_def]

/-- Scaling identity $\varphi_{1,2}^{(n)}(\theta) = \psi_{1,2}(\theta / \sqrt{n})$. -/
lemma varphiComp12_eq_psiComp12 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp12 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 (θ / Real.sqrt n) := by
  rw [varphiComp12_def, mgf, scaledCompMeasure12_def,
    integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable (by fun_prop)]
  simp only [id_eq, exp_theta_mul_scaled, psiComp12_def]

/-- Scaling identity $\varphi_{2,2}^{(n)}(\theta) = \psi_{2,2}(\theta / \sqrt{n})$. -/
lemma varphiComp22_eq_psiComp22 (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiComp22 n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 (θ / Real.sqrt n) := by
  rw [varphiComp22_def, mgf, scaledCompMeasure22_def,
    integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable (by fun_prop)]
  simp only [id_eq, exp_theta_mul_scaled, psiComp22_def]

/-- Scaling identity $\varphi^{(n)}(\theta) = \psi(\theta / \sqrt{n})$. -/
lemma varphiTotal_eq_psiTotal (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 θ : ℝ) :
    varphiTotal n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiTotal ℓd ℓu lam1 lam2 mu1 mu2 (θ / Real.sqrt n) := by
  rw [varphiTotal_def, mgf, scaledQueueLengthMeasure_def,
    integral_map (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable (by fun_prop)]
  simp only [id_eq, exp_theta_mul_scaled, psiTotal_def]

/-! ### 3. Exponential integrability criteria and regionwise decompositions -/

/-- Unconditional integrability of $e^{\theta L}$ on $S_{1,1}$ for every $\theta \in \mathbb{R}$. -/
theorem integrableOn_exp_level_S11Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    IntegrableOn (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * (x.level : ℝ)))
      (S11Set ℓd ℓu) (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [← integrable_indicator_iff (measurableSet_of_queueState _),
    integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  refine summable_zero.congr fun m ↦ ?_
  rw [indicator_of_notMem (fun hm ↦ by cases (mem_S11Set.mp hm).1), mul_zero]

/-- Unconditional integrability of $e^{\theta L}$ on $S_{2,1}$ for every $\theta \in \mathbb{R}$. -/
theorem integrableOn_exp_level_S21Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    IntegrableOn (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * (x.level : ℝ)))
      (S21Set ℓd ℓu) (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [← integrable_indicator_iff (measurableSet_of_queueState _),
    integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  refine summable_zero.congr fun m ↦ ?_
  rw [indicator_of_notMem (fun hm ↦ by cases (mem_S21Set.mp hm).1), mul_zero]

/-- Unconditional integrability of $e^{\theta L}$ on $S_{1,2}$ for every $\theta \in \mathbb{R}$. -/
theorem integrableOn_exp_level_S12Set {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    IntegrableOn (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * (x.level : ℝ)))
      (S12Set ℓd ℓu) (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [← integrable_indicator_iff (measurableSet_of_queueState _),
    integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  refine summable_zero.congr fun m ↦ ?_
  rw [indicator_of_notMem (fun hm ↦ by
    have hle := (mem_S12Set.mp hm).2; simp only [QueueState.mk2_level] at hle; omega), mul_zero]

/-- Exact integrability criterion for $e^{\theta L}$ on $S_{2,2}$: finite iff
$\rho_2 e^\theta < 1$. -/
theorem integrableOn_exp_level_S22Set_iff {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    IntegrableOn (fun x : QueueState ℓd ℓu ↦ Real.exp (θ * (x.level : ℝ)))
        (S22Set ℓd ℓu) (stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) ↔
      rho2 lam2 mu2 * Real.exp θ < 1 := by
  rw [← integrable_indicator_iff (measurableSet_of_queueState _),
    integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le,
    ← integrable_exp_level_stationaryMeasure_iff hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 θ,
    integrable_stationaryMeasure_iff_summable hℓd hlam1 hlam2 hmu1 hmu2 hr2,
    summable_queueState_iff hℓ.le]
  refine iff_of_eq (congrArg Summable (funext fun m ↦ ?_))
  rw [indicator_of_mem (mem_S22Set.mpr ⟨rfl, by simp only [QueueState.mk2_level]; omega⟩)]

/-- Unconditional integrability of $e^{\theta y}$ under $\nu_{1,1}^{(n)}$ for all
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_scaledCompMeasure11 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y))
      (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [scaledCompMeasure11_def, integrable_map_measure (by fun_prop)
    (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable]
  have h : Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)))
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S11Set ℓd ℓu)) :=
    integrableOn_exp_level_S11Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 (θ / Real.sqrt n)
  simpa only [Function.comp_def, exp_theta_mul_scaled] using h

/-- Unconditional integrability of $e^{\theta y}$ under $\nu_{2,1}^{(n)}$ for all
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_scaledCompMeasure21 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y))
      (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [scaledCompMeasure21_def, integrable_map_measure (by fun_prop)
    (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable]
  have h : Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)))
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S21Set ℓd ℓu)) :=
    integrableOn_exp_level_S21Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 (θ / Real.sqrt n)
  simpa only [Function.comp_def, exp_theta_mul_scaled] using h

/-- Unconditional integrability of $e^{\theta y}$ under $\nu_{1,2}^{(n)}$ for all
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_scaledCompMeasure12 (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y))
      (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2) := by
  rw [scaledCompMeasure12_def, integrable_map_measure (by fun_prop)
    (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable]
  have h : Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)))
      ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S12Set ℓd ℓu)) :=
    integrableOn_exp_level_S12Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 (θ / Real.sqrt n)
  simpa only [Function.comp_def, exp_theta_mul_scaled] using h

/-- Exact integrability criterion for $e^{\theta y}$ under $\nu_{2,2}^{(n)}$: finite iff
$\rho_2 e^{\theta / \sqrt{n}} < 1$. -/
theorem integrable_exp_scaledCompMeasure22_iff (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (θ * y))
        (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2) ↔
      rho2 lam2 mu2 * Real.exp (θ / Real.sqrt n) < 1 := by
  rw [scaledCompMeasure22_def, integrable_map_measure (by fun_prop)
    (measurable_scaledQueueLengthRV n ℓd ℓu).aemeasurable]
  have h : Integrable (fun x : QueueState ℓd ℓu ↦ Real.exp ((θ / Real.sqrt n) * (x.level : ℝ)))
        ((stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2).restrict (S22Set ℓd ℓu)) ↔
      rho2 lam2 mu2 * Real.exp (θ / Real.sqrt n) < 1 :=
    integrableOn_exp_level_S22Set_iff hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 (θ / Real.sqrt n)
  simpa only [Function.comp_def, exp_theta_mul_scaled] using h

/-- Partition decomposition $\psi(\theta) = \sum_{i,j} \psi_{i,j}(\theta)$ whenever
$\rho_2 e^\theta < 1$. -/
theorem psiTotal_eq_sum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hθ : rho2 lam2 mu2 * Real.exp θ < 1) :
    psiTotal ℓd ℓu lam1 lam2 mu1 mu2 θ =
      psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ + psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ +
        psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ + psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 θ :=
  integral_stationaryMeasure_eq_sum_setIntegrals
    ((integrable_exp_level_stationaryMeasure_iff hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 θ).mpr hθ)

/-- Partition decomposition $\varphi^{(n)}(\theta) = \sum_{i,j} \varphi_{i,j}^{(n)}(\theta)$
whenever $\rho_2 e^{\theta / \sqrt{n}} < 1$. -/
theorem varphiTotal_eq_sum (n : ℕ) {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hθ : rho2 lam2 mu2 * Real.exp (θ / Real.sqrt n) < 1) :
    varphiTotal n ℓd ℓu lam1 lam2 mu1 mu2 θ =
      varphiComp11 n ℓd ℓu lam1 lam2 mu1 mu2 θ + varphiComp21 n ℓd ℓu lam1 lam2 mu1 mu2 θ +
        varphiComp12 n ℓd ℓu lam1 lam2 mu1 mu2 θ + varphiComp22 n ℓd ℓu lam1 lam2 mu1 mu2 θ := by
  rw [varphiTotal_eq_psiTotal, varphiComp11_eq_psiComp11, varphiComp21_eq_psiComp21,
    varphiComp12_eq_psiComp12, varphiComp22_eq_psiComp22]
  exact psiTotal_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hθ

/-! ### 4. Series representations and closed-form formulas for $\psi_{i,j}(\theta)$ -/

/-- Exact finite-sum expression for $\psi_{1,1}(\theta)$. -/
theorem psiComp11_eq_sum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (∑ ℓ ∈ range ℓd, (rho1 lam1 mu1 * Real.exp θ) ^ ℓ) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp11_def,
    setIntegral_stationaryMeasure_S11Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
      (fun ℓ ↦ Real.exp (θ * (ℓ : ℝ))),
    sum_mul]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have heq : (ℓ : ℝ) * θ = θ * (ℓ : ℝ) := mul_comm _ _
  rw [heq]; ring

/-- Exact finite-sum expression for $\psi_{2,1}(\theta)$. -/
theorem psiComp21_eq_sum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (∑ ℓ ∈ Finset.Icc ℓd ℓu,
        ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
          phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * Real.exp (θ * (ℓ : ℝ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp21_def,
    setIntegral_stationaryMeasure_S21Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
      (fun ℓ ↦ Real.exp (θ * (ℓ : ℝ))),
    sum_mul]
  refine sum_congr rfl fun ℓ _ ↦ by ring

/-- Exact finite-sum expression for $\psi_{1,2}(\theta)$. -/
theorem psiComp12_eq_sum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) (θ : ℝ) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (∑ ℓ ∈ Finset.Icc ℓd ℓu,
        (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
          ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
          rho12 lam1 mu2 * Real.exp (θ * (ℓ : ℝ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp12_def,
    setIntegral_stationaryMeasure_S12Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
      (fun ℓ ↦ Real.exp (θ * (ℓ : ℝ))),
    sum_mul]
  refine sum_congr rfl fun ℓ _ ↦ by ring

/-- Exact infinite-series expression for $\psi_{2,2}(\theta)$ whenever
$\rho_2 e^\theta < 1$. -/
theorem psiComp22_eq_tsum {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hθ : rho2 lam2 mu2 * Real.exp θ < 1) :
    psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ)) *
        (∑' m : ℕ, (rho2 lam2 mu2 * Real.exp θ) ^ m) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  have hint := (integrable_exp_level_stationaryMeasure_iff hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 θ).mpr
    hθ
  rw [psiComp22_def,
    setIntegral_stationaryMeasure_S22Set hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
      (h := fun ℓ : ℕ ↦ Real.exp (θ * (ℓ : ℝ))) hint,
    ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_add, mul_add, Real.exp_add, mul_comm θ (m : ℝ)]
  ring

/-- Closed-form expression for $\psi_{1,1}(\theta)$ when $\rho_1 e^\theta \neq 1$. -/
theorem psiComp11_eq_of_mul_exp_ne_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hre : rho1 lam1 mu1 * Real.exp θ ≠ 1) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((1 - (rho1 lam1 mu1 * Real.exp θ) ^ ℓd) / (1 - rho1 lam1 mu1 * Real.exp θ)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp11_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2, geom_sum_eq hre]
  have hsub : rho1 lam1 mu1 * Real.exp θ - 1 = -(1 - rho1 lam1 mu1 * Real.exp θ) := by ring
  have hnum : (rho1 lam1 mu1 * Real.exp θ) ^ ℓd - 1 =
      -(1 - (rho1 lam1 mu1 * Real.exp θ) ^ ℓd) := by ring
  rw [hnum, hsub, neg_div_neg_eq]

/-- Boundary value of $\psi_{1,1}(\theta)$ when $\rho_1 e^\theta = 1$. -/
theorem psiComp11_eq_of_mul_exp_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hre : rho1 lam1 mu1 * Real.exp θ = 1) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (ℓd : ℝ) * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp11_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2, hre]
  simp

private lemma phiAux_one_eq_loc (i : ℕ) : phiAux (1 : ℝ) i = (i : ℝ) + 1 := by
  rw [phiAux_eq_closed]; simp

private lemma phiAux_ne_one_eq_loc {r : ℝ} (hr : r ≠ 1) (i : ℕ) :
    phiAux r i = (1 - r ^ (i + 1)) / (1 - r) := by
  simp [phiAux_eq_closed, hr]

private lemma sum_Icc_exp_mul_eq {θ : ℝ} (hθ : θ ≠ 0) {ℓd ℓu : ℕ} (hℓ : ℓd ≤ ℓu) :
    ∑ ℓ ∈ Finset.Icc ℓd ℓu, Real.exp (θ * (ℓ : ℝ)) =
      (Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) / (1 - Real.exp θ) := by
  have heθ : Real.exp θ ≠ 1 := fun h ↦ by rw [Real.exp_eq_one_iff] at h; exact hθ h
  rw [← Ico_add_one_right_eq_Icc]
  have hcongr : ∑ ℓ ∈ Finset.Ico ℓd (ℓu + 1), Real.exp (θ * (ℓ : ℝ)) =
      ∑ ℓ ∈ Finset.Ico ℓd (ℓu + 1), (Real.exp θ) ^ ℓ :=
    sum_congr rfl fun ℓ _ ↦ by rw [← Real.exp_nat_mul, mul_comm]
  rw [hcongr, geom_sum_Ico' heθ (by omega : ℓd ≤ ℓu + 1), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, mul_comm (ℓd : ℝ) θ, mul_comm ((ℓu + 1 : ℕ) : ℝ) θ]

private lemma sum_Icc_mul_exp_eq {r θ : ℝ} (hre : r * Real.exp θ ≠ 1) {ℓd ℓu : ℕ}
    (hℓ : ℓd ≤ ℓu) :
    ∑ ℓ ∈ Finset.Icc ℓd ℓu, r ^ ℓ * Real.exp (θ * (ℓ : ℝ)) =
      ((r * Real.exp θ) ^ ℓd - (r * Real.exp θ) ^ (ℓu + 1)) / (1 - r * Real.exp θ) := by
  rw [← Ico_add_one_right_eq_Icc]
  have hcongr : ∑ ℓ ∈ Finset.Ico ℓd (ℓu + 1), r ^ ℓ * Real.exp (θ * (ℓ : ℝ)) =
      ∑ ℓ ∈ Finset.Ico ℓd (ℓu + 1), (r * Real.exp θ) ^ ℓ :=
    sum_congr rfl fun ℓ _ ↦ by rw [mul_pow, ← Real.exp_nat_mul, mul_comm (ℓ : ℝ) θ]
  rw [hcongr, geom_sum_Ico' hre (by omega : ℓd ≤ ℓu + 1)]

/-- Closed-form expression for $\psi_{2,1}(\theta)$ when $\rho_1 \neq 1$, $\theta \neq 0$, and
$\rho_1 e^\theta \neq 1$. -/
theorem psiComp21_eq_of_rho1_ne_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 ≠ 1) {θ : ℝ} (hθ : θ ≠ 0) (hre : rho1 lam1 mu1 * Real.exp θ ≠ 1) :
    psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((((rho1 lam1 mu1 * Real.exp θ) ^ ℓd - (rho1 lam1 mu1 * Real.exp θ) ^ (ℓu + 1)) /
          (1 - rho1 lam1 mu1 * Real.exp θ) -
        rho1 lam1 mu1 ^ (ℓu + 1) *
          ((Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) /
            (1 - Real.exp θ))) /
        (1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp21_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  set r1 := rho1 lam1 mu1
  have hr1_pos : 0 < r1 := div_pos hlam1 hmu1
  have h1r1 : 1 - r1 ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hrM : 1 - r1 ^ (ℓu - ℓd + 2) ≠ 0 := fun h0 ↦ by
    have hpow : r1 ^ (ℓu - ℓd + 2) = 1 := by linarith
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · linarith [pow_lt_one₀ hr1_pos.le hlt (by omega : ℓu - ℓd + 2 ≠ 0)]
    · linarith [one_lt_pow₀ hgt (by omega : ℓu - ℓd + 2 ≠ 0)]
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      ((phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) * Real.exp (θ * (ℓ : ℝ)) =
      (∑ ℓ ∈ Finset.Icc ℓd ℓu,
        (r1 ^ ℓ * Real.exp (θ * (ℓ : ℝ)) - r1 ^ (ℓu + 1) * Real.exp (θ * (ℓ : ℝ)))) /
        (1 - r1 ^ (ℓu - ℓd + 2)) := by
    rw [sum_div]
    refine sum_congr rfl fun ℓ hmem ↦ ?_
    have hmem' := Finset.mem_Icc.mp hmem
    rw [phiAux_ne_one_eq_loc hr1, phiAux_ne_one_eq_loc hr1, phiAux_ne_one_eq_loc hr1,
      show ℓ - 1 + 1 = ℓ by omega, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega]
    field_simp [h1r1, hrM]
    ring
  rw [hcongr, sum_sub_distrib, ← mul_sum, sum_Icc_mul_exp_eq hre hℓ.le,
    sum_Icc_exp_mul_eq hθ hℓ.le]

/-- Clean combined form of the numerator of $\psi_{2,1}(\theta)$ avoiding `g₁`-division in the
$b_1 = 0$ diffusion limit:
$((r_1 e^\theta)^{\ell_d} - (r_1 e^\theta)^{\ell_u + 1})(1 - e^\theta)
 - r_1^{\ell_u + 1}(e^{\theta \ell_d} - e^{\theta(\ell_u + 1)})(1 - r_1 e^\theta)
 = (r_1^{\ell_d} - r_1^{\ell_u + 1}) e^{\theta \ell_d}(1 - e^\theta)
 - r_1^{\ell_u + 1}(e^{\theta \ell_d} - e^{\theta(\ell_u + 1)}) e^\theta (1 - r_1)$. -/
lemma psiComp21_num_split (r1 eθ : ℝ) (ℓd ℓu : ℕ) :
    ((r1 * eθ) ^ ℓd - (r1 * eθ) ^ (ℓu + 1)) * (1 - eθ) -
        r1 ^ (ℓu + 1) * (eθ ^ ℓd - eθ ^ (ℓu + 1)) * (1 - r1 * eθ) =
      (r1 ^ ℓd - r1 ^ (ℓu + 1)) * eθ ^ ℓd * (1 - eθ) -
        r1 ^ (ℓu + 1) * (eθ ^ ℓd - eθ ^ (ℓu + 1)) * eθ * (1 - r1) := by
  rw [mul_pow, mul_pow]
  ring

/-- Boundary value of $\psi_{2,1}(\theta)$ when $\rho_1 \neq 1$, $\theta \neq 0$, and
$\rho_1 e^\theta = 1$. -/
theorem psiComp21_eq_of_rho1_ne_one_mul_exp_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 ≠ 1) {θ : ℝ} (hθ : θ ≠ 0) (hre : rho1 lam1 mu1 * Real.exp θ = 1) :
    psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((((ℓu - ℓd + 1 : ℕ) : ℝ) -
        rho1 lam1 mu1 ^ (ℓu + 1) *
          ((Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) /
            (1 - Real.exp θ))) /
        (1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp21_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  set r1 := rho1 lam1 mu1
  have hr1_pos : 0 < r1 := div_pos hlam1 hmu1
  have h1r1 : 1 - r1 ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hrM : 1 - r1 ^ (ℓu - ℓd + 2) ≠ 0 := fun h0 ↦ by
    have hpow : r1 ^ (ℓu - ℓd + 2) = 1 := by linarith
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · linarith [pow_lt_one₀ hr1_pos.le hlt (by omega : ℓu - ℓd + 2 ≠ 0)]
    · linarith [one_lt_pow₀ hgt (by omega : ℓu - ℓd + 2 ≠ 0)]
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      ((phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) * Real.exp (θ * (ℓ : ℝ)) =
      (∑ ℓ ∈ Finset.Icc ℓd ℓu,
        (r1 ^ ℓ * Real.exp (θ * (ℓ : ℝ)) - r1 ^ (ℓu + 1) * Real.exp (θ * (ℓ : ℝ)))) /
        (1 - r1 ^ (ℓu - ℓd + 2)) := by
    rw [sum_div]
    refine sum_congr rfl fun ℓ hmem ↦ ?_
    have hmem' := Finset.mem_Icc.mp hmem
    rw [phiAux_ne_one_eq_loc hr1, phiAux_ne_one_eq_loc hr1, phiAux_ne_one_eq_loc hr1,
      show ℓ - 1 + 1 = ℓ by omega, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega]
    field_simp [h1r1, hrM]
    ring
  have hones : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r1 ^ ℓ * Real.exp (θ * (ℓ : ℝ)) =
      ((ℓu - ℓd + 1 : ℕ) : ℝ) := by
    have hs : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r1 ^ ℓ * Real.exp (θ * (ℓ : ℝ)) =
        ∑ _ℓ ∈ Finset.Icc ℓd ℓu, (1 : ℝ) :=
      sum_congr rfl fun ℓ _ ↦ by
        rw [mul_comm θ (ℓ : ℝ), Real.exp_nat_mul, ← mul_pow, hre, one_pow]
    rw [hs, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega]
  rw [hcongr, sum_sub_distrib, hones, ← mul_sum, sum_Icc_exp_mul_eq hθ hℓ.le]

/-- Closed-form expression for $\psi_{1,2}(\theta)$ when $\rho_1 \neq 1$, $\theta \neq 0$, and
$\rho_2 e^\theta \neq 1$. -/
theorem psiComp12_eq_of_rho1_ne_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 ≠ 1) {θ : ℝ} (hθ : θ ≠ 0) (hr2e : rho2 lam2 mu2 * Real.exp θ ≠ 1) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((rho12 lam1 mu2 * (rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1))) /
        ((1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2)) * (1 - rho2 lam2 mu2))) *
        ((Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) / (1 - Real.exp θ) -
          Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
            ((rho2 lam2 mu2 * Real.exp θ - (rho2 lam2 mu2 * Real.exp θ) ^ (ℓu - ℓd + 2)) /
              (1 - rho2 lam2 mu2 * Real.exp θ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp12_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  set r1 := rho1 lam1 mu1
  set r2 := rho2 lam2 mu2
  set r12 := rho12 lam1 mu2
  have hpref : r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) =
      (r1 ^ ℓu - r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2)) := by
    rw [phiAux_ne_one_eq_loc hr1, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega,
      div_div_eq_mul_div, pow_succ]; ring
  have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) *
        ((1 - r2 ^ (ℓ - (ℓd - 1))) / (1 - r2)) * r12 * Real.exp (θ * (ℓ : ℝ)) =
      (r12 * (r1 ^ ℓu - r1 ^ (ℓu + 1)) / ((1 - r1 ^ (ℓu - ℓd + 2)) * (1 - r2))) *
        ∑ ℓ ∈ Finset.Icc ℓd ℓu,
          (Real.exp (θ * (ℓ : ℝ)) - r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [hpref]; field_simp [h1r2]
  have htail : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ)) =
      Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
        ((r2 * Real.exp θ - (r2 * Real.exp θ) ^ (ℓu - ℓd + 2)) / (1 - r2 * Real.exp θ)) := by
    have hshift : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ)) =
        Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Ico 1 (ℓu - ℓd + 2), (r2 * Real.exp θ) ^ j := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, mul_sum,
        show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega, show ℓu - ℓd + 2 - 1 = ℓu - ℓd + 1 by omega]
      refine sum_congr rfl fun k _ ↦ ?_
      have hk1 : ℓd + k - (ℓd - 1) = k + 1 := by omega
      have hk2 : ((ℓd + k : ℕ) : ℝ) = ((ℓd - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hℓd, Nat.cast_one]; ring
      rw [hk1, hk2, mul_add, Real.exp_add, mul_pow, ← Real.exp_nat_mul, add_comm 1 k,
        mul_comm ((k + 1 : ℕ) : ℝ) θ]; ring
    rw [hshift, geom_sum_Ico' hr2e (by omega : 1 ≤ ℓu - ℓd + 2), pow_one]
  rw [hcongr, sum_sub_distrib, sum_Icc_exp_mul_eq hθ hℓ.le, htail]

/-- Closed-form expression for $\psi_{2,2}(\theta)$ when $\rho_1 \neq 1$ and
$\rho_2 e^\theta < 1$. -/
theorem psiComp22_eq_of_rho1_ne_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 ≠ 1) {θ : ℝ} (hθ : rho2 lam2 mu2 * Real.exp θ < 1) :
    psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((rho12 lam1 mu2 * (rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1)) *
          (1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2))) /
        ((1 - rho1 lam1 mu1 ^ (ℓu - ℓd + 2)) * (1 - rho2 lam2 mu2))) *
        (Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ)) / (1 - rho2 lam2 mu2 * Real.exp θ)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp22_eq_tsum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hθ]
  congr 1
  set r1 := rho1 lam1 mu1
  set r2 := rho2 lam2 mu2
  set r12 := rho12 lam1 mu2
  have hr1_pos : 0 < r1 := div_pos hlam1 hmu1
  have hr2_nn : 0 ≤ r2 * Real.exp θ := mul_nonneg (div_pos hlam2 hmu2).le (Real.exp_pos θ).le
  have htsum : ∑' m : ℕ, (r2 * Real.exp θ) ^ m = (1 - r2 * Real.exp θ)⁻¹ :=
    tsum_geometric_of_lt_one hr2_nn hθ
  have hpref : r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1) =
      (r1 ^ ℓu - r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2)) := by
    rw [phiAux_ne_one_eq_loc hr1, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega,
      div_div_eq_mul_div, pow_succ]; ring
  have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hrM : 1 - r1 ^ (ℓu - ℓd + 2) ≠ 0 := fun h0 ↦ by
    have hpow : r1 ^ (ℓu - ℓd + 2) = 1 := by linarith
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · linarith [pow_lt_one₀ hr1_pos.le hlt (by omega : ℓu - ℓd + 2 ≠ 0)]
    · linarith [one_lt_pow₀ hgt (by omega : ℓu - ℓd + 2 ≠ 0)]
  rw [htsum, hpref]
  field_simp [h1r2, hrM]

/-- Closed-form expression for $\psi_{1,1}(\theta)$ when $\rho_1 = 1$ and $\theta \neq 0$. -/
theorem psiComp11_eq_of_rho1_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 = 1) {θ : ℝ} (hθ : θ ≠ 0) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((1 - Real.exp (θ * (ℓd : ℝ))) / (1 - Real.exp θ)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  have heθ : Real.exp θ ≠ 1 := fun h ↦ by rw [Real.exp_eq_one_iff] at h; exact hθ h
  have hre : rho1 lam1 mu1 * Real.exp θ ≠ 1 := by rwa [hr1, one_mul]
  rw [psiComp11_eq_of_mul_exp_ne_one hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hre, hr1, one_mul,
    ← Real.exp_nat_mul, mul_comm (ℓd : ℝ) θ]

/-- Closed-form expression for $\psi_{2,1}(\theta)$ when $\rho_1 = 1$ and $\theta \neq 0$. -/
theorem psiComp21_eq_of_rho1_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 = 1) {θ : ℝ} (hθ : θ ≠ 0) :
    psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((((ℓu - ℓd + 1 : ℕ) : ℝ) * Real.exp (θ * (ℓd : ℝ)) -
          (Real.exp (θ * ((ℓd + 1 : ℕ) : ℝ)) - Real.exp (θ * ((ℓu + 2 : ℕ) : ℝ))) /
            (1 - Real.exp θ)) /
        (((ℓu - ℓd + 2 : ℕ) : ℝ) * (1 - Real.exp θ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp21_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  have h1eθ : 1 - Real.exp θ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
    have h' : Real.exp θ = 1 := h.symm; rw [Real.exp_eq_one_iff] at h'; exact hθ h')
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
        phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * Real.exp (θ * (ℓ : ℝ)) =
      (∑ ℓ ∈ Finset.Icc ℓd ℓu,
        (((ℓu + 1 : ℕ) : ℝ) - (ℓ : ℝ)) * Real.exp (θ * (ℓ : ℝ))) /
        ((ℓu - ℓd + 2 : ℕ) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun ℓ hmem ↦ ?_
    have hmem' := Finset.mem_Icc.mp hmem
    rw [hr1, phiAux_one_eq_loc, phiAux_one_eq_loc, phiAux_one_eq_loc,
      show ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      show ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd + 2 : ℕ) : ℝ) by push_cast; ring]
    push_cast; ring
  have hshift_sum : (1 - Real.exp θ) *
      ∑ ℓ ∈ Finset.Icc ℓd ℓu, (((ℓu + 1 : ℕ) : ℝ) - (ℓ : ℝ)) * Real.exp (θ * (ℓ : ℝ)) =
      ((ℓu - ℓd + 1 : ℕ) : ℝ) * Real.exp (θ * (ℓd : ℝ)) -
        ∑ ℓ ∈ Finset.Icc (ℓd + 1) (ℓu + 1), Real.exp (θ * (ℓ : ℝ)) := by
    rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      sum_Ico_eq_sum_range, show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega,
      show ℓu + 1 + 1 - (ℓd + 1) = ℓu - ℓd + 1 by omega]
    let M : ℕ := ℓu - ℓd + 1
    have hsplit : ∀ k ∈ range M,
        (((ℓu + 1 : ℕ) : ℝ) - ((ℓd + k : ℕ) : ℝ)) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)) =
        ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)) := fun k hk ↦ by
      have hkM : k < M := mem_range.mp hk
      rw [Nat.cast_sub hkM.le, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hℓ.le]
      ring
    rw [sum_congr rfl hsplit]
    have hdiff_sum : (1 - Real.exp θ) *
        ∑ k ∈ range M, ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)) =
        (∑ k ∈ range M, ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ))) -
        ∑ k ∈ range M, ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by
      rw [sub_mul, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      have hexp : Real.exp θ * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)) =
          Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc
        Real.exp θ * (((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)))
            = ((M - k : ℕ) : ℝ) * (Real.exp θ * Real.exp (θ * ((ℓd + k : ℕ) : ℝ))) := by ring
        _ = ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by rw [hexp]
    rw [hdiff_sum]
    have hMpos : 1 ≤ M := by dsimp [M]; omega
    have hhead : ∑ k ∈ range M, ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + k : ℕ) : ℝ)) =
        (M : ℝ) * Real.exp (θ * (ℓd : ℝ)) +
        ∑ k ∈ range (M - 1), ((M - (k + 1) : ℕ) : ℝ) *
          Real.exp (θ * ((ℓd + (k + 1) : ℕ) : ℝ)) := by
      rw [← Nat.sub_add_cancel hMpos, sum_range_succ']
      simp [Nat.sub_add_cancel hMpos, add_comm]
    have htail : ∑ k ∈ range M, ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) =
        (∑ k ∈ range (M - 1), ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ))) +
        ((M - (M - 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)) := by
      rw [← Nat.sub_add_cancel hMpos, sum_range_succ]
      simp [Nat.sub_add_cancel hMpos]
    have hcomb : ∑ k ∈ range (M - 1),
        (((M - (k + 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + (k + 1) : ℕ) : ℝ)) -
          ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ))) =
        -∑ k ∈ range (M - 1), Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M - 1 := mem_range.mp hk
      have hle1 : k + 1 ≤ M := by omega
      have hle2 : k ≤ M := by omega
      have hcast : ((M - (k + 1) : ℕ) : ℝ) - ((M - k : ℕ) : ℝ) = -1 := by
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
        push_cast
        ring
      rw [show ℓd + (k + 1) = ℓd + 1 + k by omega]
      calc
        ((M - (k + 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) -
            ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ))
            = (((M - (k + 1) : ℕ) : ℝ) - ((M - k : ℕ) : ℝ)) *
                Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by ring
        _ = -Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) := by rw [hcast, neg_one_mul]
    have hlast : ((M - (M - 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)) =
        Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)) := by
      rw [show M - (M - 1) = 1 by omega, Nat.cast_one, one_mul]
    rw [hhead, htail, show (M : ℝ) * Real.exp (θ * (ℓd : ℝ)) +
        (∑ k ∈ range (M - 1), ((M - (k + 1) : ℕ) : ℝ) *
          Real.exp (θ * ((ℓd + (k + 1) : ℕ) : ℝ))) -
        ((∑ k ∈ range (M - 1), ((M - k : ℕ) : ℝ) *
          Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ))) +
          ((M - (M - 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ))) =
        (M : ℝ) * Real.exp (θ * (ℓd : ℝ)) +
          ∑ k ∈ range (M - 1),
            (((M - (k + 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + (k + 1) : ℕ) : ℝ)) -
              ((M - k : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ))) -
          ((M - (M - 1) : ℕ) : ℝ) * Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)) by
      rw [sum_sub_distrib]; ring, hcomb, hlast]
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓu - ℓd + 1), sum_range_succ]
    change (M : ℝ) * Real.exp (θ * (ℓd : ℝ)) +
        -∑ k ∈ range (M - 1), Real.exp (θ * ((ℓd + 1 + k : ℕ) : ℝ)) -
        Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)) =
      (M : ℝ) * Real.exp (θ * (ℓd : ℝ)) -
        (∑ x ∈ range (M - 1), Real.exp (θ * ((ℓd + 1 + x : ℕ) : ℝ)) +
          Real.exp (θ * ((ℓd + 1 + (M - 1) : ℕ) : ℝ)))
    ring
  rw [hcongr, ← mul_div_cancel_left₀
    (∑ ℓ ∈ Finset.Icc ℓd ℓu, (((ℓu + 1 : ℕ) : ℝ) - (ℓ : ℝ)) * Real.exp (θ * (ℓ : ℝ))) h1eθ,
    hshift_sum, sum_Icc_exp_mul_eq hθ (by omega : ℓd + 1 ≤ ℓu + 1),
    show ℓu + 1 + 1 = ℓu + 2 by omega, div_div, mul_comm (1 - Real.exp θ)]

/-- Closed-form expression for $\psi_{1,2}(\theta)$ when $\rho_1 = 1$, $\theta \neq 0$, and
$\rho_2 e^\theta \neq 1$. -/
theorem psiComp12_eq_of_rho1_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 = 1) {θ : ℝ} (hθ : θ ≠ 0) (hr2e : rho2 lam2 mu2 * Real.exp θ ≠ 1) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (rho12 lam1 mu2 / (((ℓu - ℓd + 2 : ℕ) : ℝ) * (1 - rho2 lam2 mu2))) *
        ((Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) / (1 - Real.exp θ) -
          Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
            ((rho2 lam2 mu2 * Real.exp θ - (rho2 lam2 mu2 * Real.exp θ) ^ (ℓu - ℓd + 2)) /
              (1 - rho2 lam2 mu2 * Real.exp θ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp12_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  set r2 := rho2 lam2 mu2
  set r12 := rho12 lam1 mu2
  have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hpref : rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) =
      1 / ((ℓu - ℓd + 2 : ℕ) : ℝ) := by
    rw [hr1, one_pow, phiAux_one_eq_loc]
    congr 1; push_cast; ring
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - r2 ^ (ℓ - (ℓd - 1))) / (1 - r2)) * r12 * Real.exp (θ * (ℓ : ℝ)) =
      (r12 / (((ℓu - ℓd + 2 : ℕ) : ℝ) * (1 - r2))) *
        ∑ ℓ ∈ Finset.Icc ℓd ℓu,
          (Real.exp (θ * (ℓ : ℝ)) - r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [hpref]; field_simp [h1r2]
  have htail : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ)) =
      Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
        ((r2 * Real.exp θ - (r2 * Real.exp θ) ^ (ℓu - ℓd + 2)) / (1 - r2 * Real.exp θ)) := by
    have hshift : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r2 ^ (ℓ - (ℓd - 1)) * Real.exp (θ * (ℓ : ℝ)) =
        Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Ico 1 (ℓu - ℓd + 2), (r2 * Real.exp θ) ^ j := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, mul_sum,
        show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega, show ℓu - ℓd + 2 - 1 = ℓu - ℓd + 1 by omega]
      refine sum_congr rfl fun k _ ↦ ?_
      have hk1 : ℓd + k - (ℓd - 1) = k + 1 := by omega
      have hk2 : ((ℓd + k : ℕ) : ℝ) = ((ℓd - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hℓd, Nat.cast_one]; ring
      rw [hk1, hk2, mul_add, Real.exp_add, mul_pow, ← Real.exp_nat_mul, add_comm 1 k,
        mul_comm ((k + 1 : ℕ) : ℝ) θ]; ring
    rw [hshift, geom_sum_Ico' hr2e (by omega : 1 ≤ ℓu - ℓd + 2), pow_one]
  rw [hcongr, sum_sub_distrib, sum_Icc_exp_mul_eq hθ hℓ.le, htail]

/-- Closed-form expression for $\psi_{2,2}(\theta)$ when $\rho_1 = 1$ and
$\rho_2 e^\theta < 1$. -/
theorem psiComp22_eq_of_rho1_eq_one {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    (hr1 : rho1 lam1 mu1 = 1) {θ : ℝ} (hθ : rho2 lam2 mu2 * Real.exp θ < 1) :
    psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      ((rho12 lam1 mu2 * (1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2))) /
        (((ℓu - ℓd + 2 : ℕ) : ℝ) * (1 - rho2 lam2 mu2))) *
        (Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ)) / (1 - rho2 lam2 mu2 * Real.exp θ)) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp22_eq_tsum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hθ]
  congr 1
  set r2 := rho2 lam2 mu2
  set r12 := rho12 lam1 mu2
  have hr2_nn : 0 ≤ r2 * Real.exp θ := mul_nonneg (div_pos hlam2 hmu2).le (Real.exp_pos θ).le
  have htsum : ∑' m : ℕ, (r2 * Real.exp θ) ^ m = (1 - r2 * Real.exp θ)⁻¹ :=
    tsum_geometric_of_lt_one hr2_nn hθ
  have hpref : rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1) =
      1 / ((ℓu - ℓd + 2 : ℕ) : ℝ) := by
    rw [hr1, one_pow, phiAux_one_eq_loc]
    congr 1; push_cast; ring
  have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hden : ((ℓu - ℓd + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htsum, hpref]
  field_simp [h1r2, hden]

/-! ### 5. Zero-point evaluations ($\theta = 0$) and `piZero` bridge -/

/-- At $\theta = 0$, the total MGF `psiTotal` equals $1$. -/
theorem psiTotal_zero {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    psiTotal ℓd ℓu lam1 lam2 mu1 mu2 0 = 1 := by
  have := isProbabilityMeasure_stationaryMeasure hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
  rw [psiTotal_eq_mgf, mgf_zero]

/-- At $\theta = 0$, $\varphi_{i,j}^{(n)}(0)$ equals the total mass of `scaledCompMeasure{i,j}`. -/
lemma varphiComp11_zero (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    varphiComp11 n ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (scaledCompMeasure11 n ℓd ℓu lam1 lam2 mu1 mu2).real Set.univ := by
  rw [varphiComp11_def, mgf_zero']

/-- At $\theta = 0$, $\varphi_{2,1}^{(n)}(0)$ equals the total mass of `scaledCompMeasure21`. -/
lemma varphiComp21_zero (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    varphiComp21 n ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (scaledCompMeasure21 n ℓd ℓu lam1 lam2 mu1 mu2).real Set.univ := by
  rw [varphiComp21_def, mgf_zero']

/-- At $\theta = 0$, $\varphi_{1,2}^{(n)}(0)$ equals the total mass of `scaledCompMeasure12`. -/
lemma varphiComp12_zero (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    varphiComp12 n ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (scaledCompMeasure12 n ℓd ℓu lam1 lam2 mu1 mu2).real Set.univ := by
  rw [varphiComp12_def, mgf_zero']

/-- At $\theta = 0$, $\varphi_{2,2}^{(n)}(0)$ equals the total mass of `scaledCompMeasure22`. -/
lemma varphiComp22_zero (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    varphiComp22 n ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (scaledCompMeasure22 n ℓd ℓu lam1 lam2 mu1 mu2).real Set.univ := by
  rw [varphiComp22_def, mgf_zero']

/-- Strict positivity of `psiComp11` at $\theta = 0$. -/
theorem psiComp11_zero_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 0 := by
  rw [psiComp11_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hpi0 := piZero_pos (ℓu := ℓu) hℓd hlam1 hmu1 hmu2 hr2
  have hsum : 0 < ∑ ℓ ∈ range ℓd, (rho1 lam1 mu1 * Real.exp 0) ^ ℓ :=
    sum_pos (fun ℓ _ ↦ pow_pos (mul_pos hr1_pos (Real.exp_pos 0)) ℓ)
      (nonempty_range_iff.mpr hℓd.ne')
  exact mul_pos hsum hpi0

/-- Strict positivity of `psiComp21` at $\theta = 0$. -/
theorem psiComp21_zero_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < psiComp21 ℓd ℓu lam1 lam2 mu1 mu2 0 := by
  rw [psiComp21_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hpi0 := piZero_pos (ℓu := ℓu) hℓd hlam1 hmu1 hmu2 hr2
  have hphi := phiAux_pos hr1_pos.le (ℓu - ℓd + 1)
  have hsum : 0 < ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      ((phiAux (rho1 lam1 mu1) ℓu - phiAux (rho1 lam1 mu1) (ℓ - 1)) /
        phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) * Real.exp (0 * (ℓ : ℝ)) := by
    refine sum_pos (fun ℓ hmem ↦ ?_) (Finset.nonempty_Icc.mpr hℓ.le)
    have hmem' := Finset.mem_Icc.mp hmem
    exact mul_pos (div_pos (phiAux_sub_pos hr1_pos (by omega)) hphi) (Real.exp_pos _)
  exact mul_pos hsum hpi0

/-- Strict positivity of `psiComp12` at $\theta = 0$. -/
theorem psiComp12_zero_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 0 := by
  rw [psiComp12_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hr2_pos : 0 < rho2 lam2 mu2 := div_pos hlam2 hmu2
  have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
  have hpi0 := piZero_pos (ℓu := ℓu) hℓd hlam1 hmu1 hmu2 hr2
  have hphi := phiAux_pos hr1_pos.le (ℓu - ℓd + 1)
  have hsum : 0 < ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓ - (ℓd - 1))) / (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * Real.exp (0 * (ℓ : ℝ)) := by
    refine sum_pos (fun ℓ hmem ↦ ?_) (Finset.nonempty_Icc.mpr hℓ.le)
    have hmem' := Finset.mem_Icc.mp hmem
    have hpow : rho2 lam2 mu2 ^ (ℓ - (ℓd - 1)) < 1 := pow_lt_one₀ hr2_pos.le hr2 (by omega)
    exact mul_pos (mul_pos (mul_pos (div_pos (pow_pos hr1_pos _) hphi)
      (div_pos (sub_pos.mpr hpow) (sub_pos.mpr hr2))) hr12_pos) (Real.exp_pos _)
  exact mul_pos hsum hpi0

/-- Strict positivity of `psiComp22` at $\theta = 0$. -/
theorem psiComp22_zero_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    0 < psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 0 := by
  have hr2e : rho2 lam2 mu2 * Real.exp 0 < 1 := by simpa using hr2
  rw [psiComp22_eq_tsum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hr2e]
  have hr1_pos : 0 < rho1 lam1 mu1 := div_pos hlam1 hmu1
  have hr2_pos : 0 < rho2 lam2 mu2 := div_pos hlam2 hmu2
  have hr12_pos : 0 < rho12 lam1 mu2 := div_pos hlam1 hmu2
  have hpi0 := piZero_pos (ℓu := ℓu) hℓd hlam1 hmu1 hmu2 hr2
  have hphi := phiAux_pos hr1_pos.le (ℓu - ℓd + 1)
  have hpow : rho2 lam2 mu2 ^ (ℓu - ℓd + 2) < 1 := pow_lt_one₀ hr2_pos.le hr2 (by omega)
  have htsum : 0 < ∑' m : ℕ, (rho2 lam2 mu2 * Real.exp 0) ^ m := by
    rw [tsum_geometric_of_lt_one (mul_nonneg hr2_pos.le (Real.exp_pos 0).le) hr2e]
    exact inv_pos.mpr (sub_pos.mpr hr2e)
  have h1 := div_pos (pow_pos hr1_pos ℓu) hphi
  have h2 := div_pos (sub_pos.mpr hpow) (sub_pos.mpr hr2)
  positivity

/-- Closed-form evaluation of `psiComp11` at $\theta = 0$. -/
theorem psiComp11_zero {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    psiComp11 ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (if rho1 lam1 mu1 ≠ 1 then (1 - rho1 lam1 mu1 ^ ℓd) / (1 - rho1 lam1 mu1)
       else (ℓd : ℝ)) * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  by_cases hr1 : rho1 lam1 mu1 = 1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hr1 h),
      psiComp11_eq_of_mul_exp_eq_one hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2
        (by rw [hr1, one_mul, Real.exp_zero])]
  · have hre : rho1 lam1 mu1 * Real.exp 0 ≠ 1 := by simpa using hr1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h),
      psiComp11_eq_of_mul_exp_ne_one hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hre]
    simp

/-- Closed-form evaluation of `psiComp12` at $\theta = 0$. -/
theorem psiComp12_zero {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((((ℓu - ℓd + 1 : ℕ) : ℝ) -
          (rho2 lam2 mu2 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2)) /
          (1 - rho2 lam2 mu2)) *
        rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  rw [psiComp12_eq_sum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2]
  congr 1
  set r1 := rho1 lam1 mu1
  set r2 := rho2 lam2 mu2
  set r12 := rho12 lam1 mu2
  have h1r2 : 1 - r2 ≠ 0 := (sub_pos.mpr hr2).ne'
  have hcongr : ∑ ℓ ∈ Finset.Icc ℓd ℓu,
      (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) * ((1 - r2 ^ (ℓ - (ℓd - 1))) / (1 - r2)) *
        r12 * Real.exp (0 * (ℓ : ℝ)) =
      (r1 ^ ℓu / phiAux r1 (ℓu - ℓd + 1)) * (r12 / (1 - r2)) *
        ∑ ℓ ∈ Finset.Icc ℓd ℓu, (1 - r2 ^ (ℓ - (ℓd - 1))) := by
    rw [mul_sum]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    simp only [zero_mul, Real.exp_zero, mul_one]; ring
  have hsum : ∑ ℓ ∈ Finset.Icc ℓd ℓu, (1 - r2 ^ (ℓ - (ℓd - 1))) =
      ((ℓu - ℓd + 1 : ℕ) : ℝ) - (r2 - r2 ^ (ℓu - ℓd + 2)) / (1 - r2) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega]
    congr 1
    have hshift : ∑ ℓ ∈ Finset.Icc ℓd ℓu, r2 ^ (ℓ - (ℓd - 1)) =
        ∑ j ∈ Finset.Ico 1 (ℓu - ℓd + 2), r2 ^ j := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
        show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega, show ℓu - ℓd + 2 - 1 = ℓu - ℓd + 1 by omega]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show ℓd + k - (ℓd - 1) = k + 1 by omega, add_comm 1 k]
    rw [hshift, geom_sum_Ico' hr2.ne (by omega : 1 ≤ ℓu - ℓd + 2), pow_one]
  rw [hcongr, hsum]; ring

/-- Closed-form evaluation of `psiComp22` at $\theta = 0$. -/
theorem psiComp22_zero {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1) :
    psiComp22 ℓd ℓu lam1 lam2 mu1 mu2 0 =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        ((1 - rho2 lam2 mu2 ^ (ℓu - ℓd + 2)) / (1 - rho2 lam2 mu2) ^ 2) *
        rho12 lam1 mu2 * piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  have hr2e : rho2 lam2 mu2 * Real.exp 0 < 1 := by simpa using hr2
  rw [psiComp22_eq_tsum hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hr2e]
  have hr2_nn : 0 ≤ rho2 lam2 mu2 * Real.exp 0 :=
    mul_nonneg (div_pos hlam2 hmu2).le (Real.exp_pos 0).le
  have h1r2 : 1 - rho2 lam2 mu2 ≠ 0 := (sub_pos.mpr hr2).ne'
  rw [tsum_geometric_of_lt_one hr2_nn hr2e, Real.exp_zero, mul_one, zero_mul, Real.exp_zero,
    mul_one]
  field_simp [h1r2]

/-- Identification of `Stationary.piZero` with `Asymptotics.piZeroClosed`. -/
theorem piZero_eq_piZeroClosed {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hmu1 : 0 < mu1) (hr2 : rho2 lam2 mu2 < 1) :
    piZero ℓd ℓu lam1 lam2 mu1 mu2 =
      piZeroClosed ℓd ℓu (rho1 lam1 mu1) (rho2 lam2 mu2) (rho12 lam1 mu2) := by
  rw [piZero_eq_closed hℓd hℓ hlam1 hmu1 hr2, piZeroClosed_def, stationaryNormSumClosed_def]
  simp only [Nat.cast_add, Nat.cast_sub hℓ.le, Nat.cast_ofNat, Nat.cast_one, apply_ite Inv.inv]

end Papers.arxiv_2601_02705

end
