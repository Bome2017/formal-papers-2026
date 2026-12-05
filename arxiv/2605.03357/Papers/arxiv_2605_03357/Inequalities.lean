module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht, Mathieu Laurière,
   "Population-Aware Imitation Learning in Mean-field Games with Common Noise", arXiv:2605.03357
   (v2), https://arxiv.org/abs/2605.03357v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03357.Divergences

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Mean-Field and Value Deviation Inequalities

Formalizes Appendix A (`\label{lemma:Vpi3pi1-Vpi3pi2}` through
`\label{lemma:muEA-muEE_ADV_LP}`) of Grégoire Lambrecht and Mathieu Laurière,
*Population-Aware Imitation Learning in Mean-field Games with Common Noise*
(`arXiv:2605.03357v2`), verified under standard Lean axioms:

- **Value perturbation bounds**: `lemma_A1`, `abs_value_sub_expert_le_stateActionLaw`,
  `lemma_A3_raw`, and `lemma_A3_lipschitz`.
- **Behavioral Cloning trajectory bounds**: `lemma_A2_rho`, `lemma_A2_mu`, `lemma_A4_bc`,
  `lemma_A4_bc_zero`, `lemma_A5_bc`, and `lemma_A5_bc_zero`.
- **Adversarial trajectory bounds**: `lemma_A4_adv`, `lemma_A5_adv`, `lemma_A6_full`, `lemma_A6`.

## Source correspondence

Corresponds to `Arxiv_v2.tex` (`arXiv:2605.03357v2`), Appendix A
*Useful Inequalities* (lines 878–1246), plus Theorem 3.5 proof line 1269:
- `\label{lemma:Vpi3pi1-Vpi3pi2}` (887–916): `lemma_A1` (plus Theorem 3.5 proof line 1269,
  `abs_value_sub_expert_le_stateActionLaw`).
- `\label{lemma:rhoE-rhoEA_BC-muE-muEA_BC}` (919–1064): `lemma_A2_rho`, `lemma_A2_mu`.
- `\label{lemma:Vpi1piA-VpiApiA}` (1066–1118): `lemma_A3_raw`, `lemma_A3_lipschitz`.
- `\label{lemma:rhoA-rhoE_LP}` (1121–1162): `lemma_A4_bc`, `lemma_A4_bc_zero`, `lemma_A4_adv`.
- `\label{lemma:rhoA1-rhoE1_LP=0}` (1163–1217): `lemma_A5_bc`, `lemma_A5_bc_zero`, `lemma_A5_adv`.
- `\label{lemma:muEA-muEE_ADV_LP}` (1219–1245): `lemma_A6_full`, `lemma_A6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03357

open Convexity MeasureTheory

private lemma measurable_weights_apply {S : Type*} (s : S) :
    Measurable fun p : StdSimplex ℝ S ↦ p.weights s :=
  (measurable_pi_apply s).comp StdSimplex.measurable_toFun_comp_weights

section AppendixA

variable {X A E0 : Type*} [Fintype X] [Fintype A]
  [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]

/-! ### Private Measurability, Integrability, and Simplex Algebra Helpers -/

private lemma integrable_simplexL1Dist {S : Type*} [Fintype S] (M : CommonNoiseMFG X A E0)
    {f g : NoiseTrajectory M → StdSimplex ℝ S} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω ↦ simplexL1Dist (f ω) (g ω)) (noiseMeasure M) :=
  integrable_of_bounded_noiseMeasure M (measurable_simplexL1Dist hf hg) (C := 2) fun _ ↦
    (abs_of_nonneg (simplexL1Dist_nonneg _ _)).trans_le (simplexL1Dist_le_two _ _)

private lemma integrable_sum_simplexL1Dist {S : Type*} [Fintype S] (M : CommonNoiseMFG X A E0)
    {f g : Fin M.H → NoiseTrajectory M → StdSimplex ℝ S}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) :
    Integrable (fun ω ↦ ∑ n : Fin M.H, simplexL1Dist (f n ω) (g n ω)) (noiseMeasure M) :=
  integrable_finsetSum Finset.univ fun n _ ↦ integrable_simplexL1Dist M (hf n) (hg n)

private lemma integrable_weights_mul_simplex (M : CommonNoiseMFG X A E0)
    {f : NoiseTrajectory M → StdSimplex ℝ X} {g₁ g₂ : X → NoiseTrajectory M → StdSimplex ℝ A}
    (hf : Measurable f) (hg₁ : ∀ x, Measurable (g₁ x)) (hg₂ : ∀ x, Measurable (g₂ x)) :
    Integrable (fun ω ↦ ∑ x : X, (f ω).weights x * simplexL1Dist (g₁ x ω) (g₂ x ω))
      (noiseMeasure M) := by
  refine integrable_of_bounded_noiseMeasure M
    (Finset.measurable_sum Finset.univ fun x _ ↦
      ((measurable_weights_apply x).comp hf).mul (measurable_simplexL1Dist (hg₁ x) (hg₂ x)))
    (C := 2) fun ω ↦ (abs_of_nonneg (Finset.sum_nonneg fun x _ ↦
      mul_nonneg ((f ω).weights_nonneg x) (simplexL1Dist_nonneg _ _))).trans_le ?_
  calc ∑ x : X, (f ω).weights x * simplexL1Dist (g₁ x ω) (g₂ x ω)
      ≤ ∑ x : X, (f ω).weights x * 2 := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (simplexL1Dist_le_two _ _) ((f ω).weights_nonneg x)
    _ = 2 := by rw [← Finset.sum_mul, (f ω).total_of_fintype, one_mul]

private lemma int_pop (M : CommonNoiseMFG X A E0) (π₁ π₂ : Policy X A M.H) (n : Fin M.H) :
    Integrable (fun ω ↦ simplexL1Dist (popMeanField M π₁ n ω) (popMeanField M π₂ n ω))
      (noiseMeasure M) :=
  integrable_simplexL1Dist M (measurable_popMeanField M π₁ n) (measurable_popMeanField M π₂ n)

private lemma int_ag (M : CommonNoiseMFG X A E0) (π₁ π₂ π : Policy X A M.H) (n : Fin M.H) :
    Integrable (fun ω ↦ simplexL1Dist (agentMeanField M π₁ π n ω) (agentMeanField M π₂ π n ω))
      (noiseMeasure M) :=
  integrable_simplexL1Dist M (measurable_agentMeanField M π₁ π n)
    (measurable_agentMeanField M π₂ π n)

private lemma int_psa (M : CommonNoiseMFG X A E0) (π₁ π₂ : Policy X A M.H) (n : Fin M.H) :
    Integrable (fun ω ↦ simplexL1Dist (popStateActionLaw M π₁ n ω)
      (popStateActionLaw M π₂ n ω)) (noiseMeasure M) :=
  integrable_simplexL1Dist M (measurable_popStateActionLaw M π₁ n)
    (measurable_popStateActionLaw M π₂ n)

private lemma int_sa_psa (M : CommonNoiseMFG X A E0) (π₁ π₁' π₂ : Policy X A M.H) (n : Fin M.H) :
    Integrable (fun ω ↦ simplexL1Dist (stateActionLaw M π₁ π₁' n ω)
      (popStateActionLaw M π₂ n ω)) (noiseMeasure M) :=
  integrable_simplexL1Dist M (measurable_stateActionLaw M π₁ π₁' n)
    (measurable_popStateActionLaw M π₂ n)

private lemma int_pol (M : CommonNoiseMFG X A E0) {f : NoiseTrajectory M → StdSimplex ℝ X}
    (hf : Measurable f) (π₁ π₂ : Policy X A M.H) (n : Fin M.H) (p₁ p₂ : Policy X A M.H) :
    Integrable (fun ω ↦ ∑ x : X, (f ω).weights x *
      simplexL1Dist (π₁ n x (popMeanField M p₁ n ω)) (π₂ n x (popMeanField M p₂ n ω)))
      (noiseMeasure M) :=
  integrable_weights_mul_simplex M hf
    (fun x ↦ (π₁ n).measurable_comp x (measurable_popMeanField M p₁ n))
    (fun x ↦ (π₂ n).measurable_comp x (measurable_popMeanField M p₂ n))

private lemma integral_le_add2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lhs f₁ f₂ : Ω → ℝ} (hl : Integrable lhs μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (hle : ∀ ω, lhs ω ≤ f₁ ω + f₂ ω) : ∫ ω, lhs ω ∂μ ≤ ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ :=
  (integral_mono hl (h₁.add h₂) hle).trans_eq (by
    have h := integral_add h₁ h₂; dsimp only [Pi.add_apply] at h ⊢; exact h)

private lemma integral_le_add3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lhs f₁ f₂ f₃ : Ω → ℝ} (hl : Integrable lhs μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (hle : ∀ ω, lhs ω ≤ f₁ ω + f₂ ω + f₃ ω) :
    ∫ ω, lhs ω ∂μ ≤ ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ :=
  (integral_le_add2 hl (h₁.add h₂) h₃ hle).trans
    (add_le_add (integral_le_add2 (h₁.add h₂) h₁ h₂ fun _ ↦ le_rfl) le_rfl)

private lemma integral_le_add4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lhs f₁ f₂ f₃ f₄ : Ω → ℝ} (hl : Integrable lhs μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hle : ∀ ω, lhs ω ≤ f₁ ω + f₂ ω + f₃ ω + f₄ ω) :
    ∫ ω, lhs ω ∂μ ≤ ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ :=
  (integral_le_add3 hl (h₁.add h₂) h₃ h₄ hle).trans
    (add_le_add (add_le_add (integral_le_add2 (h₁.add h₂) h₁ h₂ fun _ ↦ le_rfl) le_rfl) le_rfl)

private lemma integral_sum_fin_le (M : CommonNoiseMFG X A E0)
    {f : Fin M.H → NoiseTrajectory M → ℝ} (hf : ∀ n, Integrable (f n) (noiseMeasure M))
    (g : Fin M.H → ℝ) (hg : ∀ n, ∫ ω, f n ω ∂noiseMeasure M ≤ g n) {B : ℝ}
    (hB : ∑ n : Fin M.H, g n ≤ B) :
    ∫ ω, ∑ n : Fin M.H, f n ω ∂noiseMeasure M ≤ B := by
  rw [integral_finsetSum Finset.univ fun n _ ↦ hf n]
  exact (Finset.sum_le_sum fun n _ ↦ hg n).trans hB

private lemma isRewardBounded_ae_all (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {π : Policy X A M.H} {rmax : ℝ} (hrmax : IsRewardBounded M pols rmax) (hπ : π ∈ pols) :
    ∀ᵐ ω ∂noiseMeasure M, ∀ (n : Fin M.H) (x : X) (a : A),
      |M.r x a (popMeanField M π n ω)| ≤ rmax := by
  have h0 := ((isRewardBounded_iff_ae M pols).mp hrmax).2 π hπ
  rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro x; rw [ae_all_iff]; exact fun a ↦ h0 n x a

private lemma integrable_value_integrand_of_ae_bounded (M : CommonNoiseMFG X A E0)
    (π' π : Policy X A M.H) {R : ℝ}
    (hR : ∀ᵐ ω ∂noiseMeasure M, ∀ (n : Fin M.H) (x : X) (a : A),
      |M.r x a (popMeanField M π n ω)| ≤ R) :
    Integrable (fun ω ↦ ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
      (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))
      (noiseMeasure M) := by
  refine Integrable.of_mem_Icc (-((M.H : ℝ) * R)) ((M.H : ℝ) * R)
    (Finset.measurable_sum Finset.univ fun n _ ↦ Finset.measurable_sum Finset.univ fun x _ ↦
      Finset.measurable_sum Finset.univ fun a _ ↦
        ((measurable_weights_apply (x, a)).comp (measurable_stateActionLaw M π π' n)).mul
          ((M.measurable_r x a).comp (measurable_popMeanField M π n))).aemeasurable ?_
  filter_upwards [hR] with ω hω
  refine abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun n ↦ ∑ x : X, ∑ a : A, (stateActionLaw M π π' n ω).weights (x, a) * R) fun n _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
        have hw := (stateActionLaw M π π' n ω).weights_nonneg (x, a)
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hω n x a) hw))).trans_eq ?_))
  simp only [← Finset.sum_mul, ← Fintype.sum_prod_type, StdSimplex.total_of_fintype, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_mul_sub_mul_abs_le (w₁ w₂ v₁ v₂ : ℝ) (hw₁ : 0 ≤ w₁) :
    |w₁ * v₁ - w₂ * v₂| ≤ w₁ * |v₁ - v₂| + |w₁ - w₂| * |v₂| := by
  rw [show w₁ * v₁ - w₂ * v₂ = w₁ * (v₁ - v₂) + (w₁ - w₂) * v₂ by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hw₁])

private lemma sum_abs_mul_sub_mul_left (ρ₁ ρ₂ : StdSimplex ℝ X) (π₁ π₂ : X → StdSimplex ℝ A) :
    ∑ x : X, ∑ a : A, |ρ₁.weights x * (π₁ x).weights a - ρ₂.weights x * (π₂ x).weights a| ≤
      (∑ x : X, ρ₁.weights x * simplexL1Dist (π₁ x) (π₂ x)) + simplexL1Dist ρ₁ ρ₂ := by
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦
    (abs_mul_sub_mul_abs_le _ _ _ _ (ρ₁.weights_nonneg x)).trans_eq
      (by rw [abs_of_nonneg ((π₂ x).weights_nonneg a)])).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one,
    simplexL1Dist_def]

private lemma sum_abs_mul_sub_mul_right (ρ₁ ρ₂ : StdSimplex ℝ X) (π₁ π₂ : X → StdSimplex ℝ A) :
    ∑ x : X, ∑ a : A, |ρ₁.weights x * (π₁ x).weights a - ρ₂.weights x * (π₂ x).weights a| ≤
      simplexL1Dist ρ₁ ρ₂ + ∑ x : X, ρ₂.weights x * simplexL1Dist (π₁ x) (π₂ x) := by
  simpa only [abs_sub_comm, simplexL1Dist_comm, add_comm] using
    sum_abs_mul_sub_mul_left ρ₂ ρ₁ π₂ π₁

private lemma sum_abs_mul_sub_mul_three (ρ₁ ρ₂ : StdSimplex ℝ X)
    (π₁ π₂ π₃ : X → StdSimplex ℝ A) :
    ∑ x : X, ∑ a : A, |ρ₁.weights x * (π₁ x).weights a - ρ₂.weights x * (π₃ x).weights a| ≤
      simplexL1Dist ρ₁ ρ₂ + (∑ x : X, ρ₂.weights x * simplexL1Dist (π₁ x) (π₂ x)) +
        ∑ x : X, ρ₂.weights x * simplexL1Dist (π₂ x) (π₃ x) := by
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦
    (abs_sub_le _ (ρ₂.weights x * (π₂ x).weights a) _).trans_eq (by
      rw [← mul_sub, abs_mul, abs_of_nonneg (ρ₂.weights_nonneg x)])).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← simplexL1Dist_def]
  exact add_le_add (sum_abs_mul_sub_mul_right ρ₁ ρ₂ π₁ π₂) le_rfl

private lemma kernel_step_sum_le (M : CommonNoiseMFG X A E0) {LP : ℝ}
    (hLP : IsKernelLipschitz M LP) (n : Fin M.H) (ρ' ρ₁ ρ₂ : StdSimplex ℝ X)
    (π : Policy X A M.H) (e₀ : E0) :
    ∑ x : X, ∑ a : A, ρ'.weights x * (π n x ρ₁).weights a *
      simplexL1Dist (M.P x a ρ₁ e₀) (M.P x a ρ₂ e₀) ≤ LP * simplexL1Dist ρ₁ ρ₂ := by
  rw [isKernelLipschitz_iff] at hLP
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hLP.2 x a ρ₁ ρ₂ e₀)
      (mul_nonneg (ρ'.weights_nonneg x) ((π n x ρ₁).weights_nonneg a))).trans_eq ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one, one_mul]

private lemma simplexL1Dist_meanFieldStep_le (M : CommonNoiseMFG X A E0) (n : Fin M.H)
    (ρ₁' ρ₂' ρ₁ ρ₂ : StdSimplex ℝ X) (π₁ π₂ : Policy X A M.H) (e₀ : E0) :
    simplexL1Dist (meanFieldStep M n ρ₁' π₁ ρ₁ e₀) (meanFieldStep M n ρ₂' π₂ ρ₂ e₀) ≤
      (∑ x : X, ∑ a : A, ρ₁'.weights x * (π₁ n x ρ₁).weights a *
        simplexL1Dist (M.P x a ρ₁ e₀) (M.P x a ρ₂ e₀)) +
      ∑ x : X, ∑ a : A,
        |ρ₁'.weights x * (π₁ n x ρ₁).weights a - ρ₂'.weights x * (π₂ n x ρ₂).weights a| := by
  rw [simplexL1Dist_def]; simp only [weights_meanFieldStep]
  refine (Finset.sum_le_sum (g := fun x' ↦ ∑ x : X, ∑ a : A,
    (ρ₁'.weights x * (π₁ n x ρ₁).weights a *
      |(M.P x a ρ₁ e₀).weights x' - (M.P x a ρ₂ e₀).weights x'| +
    |ρ₁'.weights x * (π₁ n x ρ₁).weights a - ρ₂'.weights x * (π₂ n x ρ₂).weights a| *
      (M.P x a ρ₂ e₀).weights x')) fun x' _ ↦ ?_).trans_eq ?_
  · simp only [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
        (abs_mul_sub_mul_abs_le _ _ _ _ (mul_nonneg (ρ₁'.weights_nonneg x)
          ((π₁ n x ρ₁).weights_nonneg a))).trans_eq
          (by rw [abs_of_nonneg ((M.P x a ρ₂ e₀).weights_nonneg x')])))
  · simp only [Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun x _ ↦ ?_ <;>
      rw [Finset.sum_comm] <;> exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one, simplexL1Dist_def]

private lemma integral_weights_mul_lip_le (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {π π' π'' π₁ π₂ : Policy X A M.H} {LE : ℝ}
    (hLip : IsMeanFieldLipschitzPolicy M pols LE π)
    (hπ' : π' ∈ pols) (hπ'' : π'' ∈ pols) (hπ₁ : π₁ ∈ pols) (hπ₂ : π₂ ∈ pols) (n : Fin M.H) :
    ∫ ω, ∑ x : X, (agentMeanField M π' π'' n ω).weights x *
        simplexL1Dist (π n x (popMeanField M π₁ n ω)) (π n x (popMeanField M π₂ n ω))
        ∂noiseMeasure M ≤
      LE * ∫ ω, simplexL1Dist (popMeanField M π₁ n ω) (popMeanField M π₂ n ω)
        ∂noiseMeasure M := by
  rw [isMeanFieldLipschitzPolicy_def] at hLip
  simpa only [agentMeanField_self] using hLip.2 hπ' hπ'' hπ₁ hπ₁ hπ₂ hπ₂ n

private lemma sum_fin_nat_succ_mul_le_sq (H : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ n : Fin H, ((n.1 : ℝ) + 1) * C ≤ (H : ℝ) ^ 2 * C := by
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum (g := fun _ ↦ (H : ℝ)) fun n _ ↦ by
    exact_mod_cast n.isLt).trans_eq (by simp [sq])) hC

private lemma sum_fin_nat_mul_le_sq (H : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ n : Fin H, (n.1 : ℝ) * C ≤ (H : ℝ) ^ 2 * C :=
  (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (by linarith) hC).trans
    (sum_fin_nat_succ_mul_le_sq H hC)

private lemma sum_fin_geom_sub_div_le (H : ℕ) {d : ℝ} (hd : 0 < d) :
    ∑ n : Fin H, (((1 + d) ^ n.1 - 1) / d) ≤ (1 + d) ^ H / d ^ 2 := by
  have hgeom : (∑ k ∈ Finset.range H, (1 + d) ^ k) * d = (1 + d) ^ H - 1 := by
    induction H with | zero => simp | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hsum : ∑ k ∈ Finset.range H, (1 + d) ^ k ≤ (1 + d) ^ H / d := by
    rw [le_div_iff₀ hd, hgeom]; linarith
  refine (Finset.sum_le_sum (g := fun n : Fin H ↦ (1 + d) ^ n.1 / d) fun n _ ↦
    div_le_div_of_nonneg_right (by linarith) hd.le).trans ?_
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
  exact (div_le_div_of_nonneg_right hsum hd.le).trans_eq (by ring)

private lemma value_sub_le_of_ae_reward_bound (M : CommonNoiseMFG X A E0)
    (π1 π2 π3 : Policy X A M.H) {Lr R : ℝ} (hLr : IsRewardLipschitz M Lr) (hR0 : 0 ≤ R)
    (hR1 : ∀ᵐ ω ∂noiseMeasure M, ∀ (n : Fin M.H) (x : X) (a : A),
      |M.r x a (popMeanField M π1 n ω)| ≤ R)
    (hR2 : ∀ᵐ ω ∂noiseMeasure M, ∀ (n : Fin M.H) (x : X) (a : A),
      |M.r x a (popMeanField M π2 n ω)| ≤ R) :
    |value M π3 π1 - value M π3 π2| ≤
      Lr * ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M π1 n ω) (popMeanField M π2 n ω)
        ∂noiseMeasure M +
      R * ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (agentMeanField M π1 π3 n ω) (agentMeanField M π2 π3 n ω)
        ∂noiseMeasure M +
      R * ∑ n : Fin M.H, ∫ ω, ∑ x : X,
        (agentMeanField M π2 π3 n ω).weights x *
          simplexL1Dist (π3 n x (popMeanField M π1 n ω)) (π3 n x (popMeanField M π2 n ω))
        ∂noiseMeasure M := by
  have hLr' := (isRewardLipschitz_iff M).mp hLr
  have hint1 := integrable_value_integrand_of_ae_bounded M π3 π1 hR1
  have hint2 := integrable_value_integrand_of_ae_bounded M π3 π2 hR2
  rw [value_def, value_def, ← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hintA := (integrable_finsetSum Finset.univ fun n _ ↦ int_pop M π1 π2 n).const_mul Lr
  have hintB1 := (integrable_finsetSum Finset.univ fun n _ ↦ int_ag M π1 π2 π3 n).const_mul R
  have hintB2n : ∀ n : Fin M.H, _ := fun n ↦
    int_pol M (measurable_agentMeanField M π2 π3 n) π3 π3 n π1 π2
  have hintB2 := (integrable_finsetSum Finset.univ fun n _ ↦ hintB2n n).const_mul R
  refine (integral_mono_ae (hint1.sub hint2).norm ((hintA.add hintB1).add hintB2) ?_).trans_eq ?_
  · filter_upwards [hR2] with ω hω
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    calc |∑ n : Fin M.H, (∑ x : X, ∑ a : A,
          (stateActionLaw M π1 π3 n ω).weights (x, a) * M.r x a (popMeanField M π1 n ω) -
          ∑ x : X, ∑ a : A,
            (stateActionLaw M π2 π3 n ω).weights (x, a) * M.r x a (popMeanField M π2 n ω))|
        ≤ ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
            ((stateActionLaw M π1 π3 n ω).weights (x, a) *
              (Lr * simplexL1Dist (popMeanField M π1 n ω) (popMeanField M π2 n ω)) +
            |(stateActionLaw M π1 π3 n ω).weights (x, a) -
              (stateActionLaw M π2 π3 n ω).weights (x, a)| * R) := by
          simp only [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
                (abs_mul_sub_mul_abs_le _ _ _ _
                  ((stateActionLaw M π1 π3 n ω).weights_nonneg (x, a))).trans (add_le_add
                  (mul_le_mul_of_nonneg_left (hLr'.2 x a _ _)
                    ((stateActionLaw M π1 π3 n ω).weights_nonneg (x, a)))
                  (mul_le_mul_of_nonneg_left (hω n x a) (abs_nonneg _))))))
      _ = Lr * ∑ n : Fin M.H, simplexL1Dist (popMeanField M π1 n ω) (popMeanField M π2 n ω) +
            R * ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
              |(agentMeanField M π1 π3 n ω).weights x *
                (π3 n x (popMeanField M π1 n ω)).weights a -
                (agentMeanField M π2 π3 n ω).weights x *
                (π3 n x (popMeanField M π2 n ω)).weights a| := by
          simp only [Finset.sum_add_distrib]; congr 1
          · simp only [← Finset.sum_mul, ← Fintype.sum_prod_type, StdSimplex.total_of_fintype,
              one_mul, ← Finset.mul_sum]
          · simp only [← Finset.sum_mul, weights_stateActionLaw, mul_comm R _]
      _ ≤ Lr * ∑ n : Fin M.H, simplexL1Dist (popMeanField M π1 n ω) (popMeanField M π2 n ω) +
            R * ∑ n : Fin M.H,
              simplexL1Dist (agentMeanField M π1 π3 n ω) (agentMeanField M π2 π3 n ω) +
            R * ∑ n : Fin M.H, ∑ x : X, (agentMeanField M π2 π3 n ω).weights x *
              simplexL1Dist (π3 n x (popMeanField M π1 n ω))
                (π3 n x (popMeanField M π2 n ω)) := by
          have hB := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦
            sum_abs_mul_sub_mul_right (agentMeanField M π1 π3 n ω) (agentMeanField M π2 π3 n ω)
              (fun x ↦ π3 n x (popMeanField M π1 n ω)) (fun x ↦ π3 n x (popMeanField M π2 n ω))
          simp only [Finset.sum_add_distrib] at hB
          linarith [mul_le_mul_of_nonneg_left hB hR0]
  · have h1 := integral_add (hintA.add hintB1) hintB2
    have h2 := integral_add hintA hintB1
    dsimp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun n _ ↦ hintB2n n]

/-! ### Lemma A.1: Value Perturbation Bound -/

/-- Value-difference bound for policies `π1, π2 ∈ pols` and `π3` under `IsRewardLipschitz` and
`IsRewardBounded`. -/
theorem lemma_A1 (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    (π1 π2 π3 : Policy X A M.H) {Lr rmax : ℝ} (hLr : IsRewardLipschitz M Lr)
    (hrmax : IsRewardBounded M pols rmax) (hπ1 : π1 ∈ pols) (hπ2 : π2 ∈ pols) :
    |value M π3 π1 - value M π3 π2| ≤
      Lr * ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M π1 n ω) (popMeanField M π2 n ω)
        ∂noiseMeasure M +
      rmax * ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (agentMeanField M π1 π3 n ω) (agentMeanField M π2 π3 n ω)
        ∂noiseMeasure M +
      rmax * ∑ n : Fin M.H, ∫ ω, ∑ x : X,
        (agentMeanField M π2 π3 n ω).weights x *
          simplexL1Dist (π3 n x (popMeanField M π1 n ω)) (π3 n x (popMeanField M π2 n ω))
        ∂noiseMeasure M :=
  value_sub_le_of_ae_reward_bound M π1 π2 π3 hLr
    ((isRewardBounded_def M pols rmax).mp hrmax).1.le
    (isRewardBounded_ae_all M hrmax hπ1)
    (isRewardBounded_ae_all M hrmax hπ2)

/-- Performance gap against the expert population bounded by the state-action discrepancy under
`IsRewardBounded` alone. -/
theorem abs_value_sub_expert_le_stateActionLaw (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE : Policy X A M.H} {rmax : ℝ}
    (hrmax : IsRewardBounded M pols rmax) (hπE : πE ∈ pols) (π' : Policy X A M.H) :
    |value M πE πE - value M π' πE| ≤
      rmax * ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE π' n ω)
        ∂noiseMeasure M := by
  have hae := isRewardBounded_ae_all M hrmax hπE
  have hintE := integrable_value_integrand_of_ae_bounded M πE πE hae
  have hint' := integrable_value_integrand_of_ae_bounded M π' πE hae
  rw [value_def, value_def, ← integral_sub hintE hint', ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hintRhs := (integrable_sum_simplexL1Dist M (measurable_popStateActionLaw M πE)
    (measurable_stateActionLaw M πE π')).const_mul rmax
  refine (integral_mono_ae (hintE.sub hint').norm hintRhs ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [hae] with ω hω
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  calc |∑ n : Fin M.H, (∑ x : X, ∑ a : A,
          (stateActionLaw M πE πE n ω).weights (x, a) * M.r x a (popMeanField M πE n ω) -
        ∑ x : X, ∑ a : A,
          (stateActionLaw M πE π' n ω).weights (x, a) * M.r x a (popMeanField M πE n ω))|
      ≤ ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
          |(popStateActionLaw M πE n ω).weights (x, a) -
            (stateActionLaw M πE π' n ω).weights (x, a)| * rmax := by
        simp only [← Finset.sum_sub_distrib, ← sub_mul, popStateActionLaw_def]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hω n x a) (abs_nonneg _))))
    _ = rmax * ∑ n : Fin M.H,
          simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE π' n ω) := by
        simp only [← Finset.sum_mul, simplexL1Dist_def, Fintype.sum_prod_type, mul_comm rmax _]

/-! ### Lemma A.2: Behavioral Cloning Bounds Against Expert Population Flow -/

/-- Step-wise bound on the $\ell_1$ discrepancy between $\rho^{\pi^E}_n$ and
$\rho^{\pi^E, \pi^A}_n$ in terms of `bcDivergence`. -/
theorem integral_simplexL1Dist_pop_sub_agent_le_bc (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    ∫ ω, simplexL1Dist (popMeanField M πE n ω) (agentMeanField M πE πA n ω) ∂noiseMeasure M ≤
      (n.1 : ℝ) * bcDivergence M πE πA := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < M.H := Nat.lt_of_succ_lt hk
    have hint := integral_le_add2
      (integrable_simplexL1Dist M (measurable_popMeanField M πE ⟨m + 1, hk⟩)
        (measurable_agentMeanField M πE πA ⟨m + 1, hk⟩))
      (int_pol M (measurable_popMeanField M πE ⟨m, hm⟩) πA πE ⟨m, hm⟩ πE πE)
      (integrable_simplexL1Dist M (measurable_popMeanField M πE ⟨m, hm⟩)
        (measurable_agentMeanField M πE πA ⟨m, hm⟩)) fun ω ↦ by
        simp only [popMeanField_succ, agentMeanField_succ]
        refine (simplexL1Dist_meanFieldStep_le M ⟨m, hm⟩ _ _ _ _ πE πA _).trans ?_
        simp only [simplexL1Dist_self, mul_zero, Finset.sum_const_zero, zero_add]
        refine (sum_abs_mul_sub_mul_left _ _ _ _).trans_eq ?_
        simp_rw [simplexL1Dist_comm (πE ⟨m, hm⟩ _ _)]
    rw [← bcDivergenceStep_def] at hint
    have hm_ih := ih hm; have hbc := bcDivergenceStep_le_bcDivergence M πE πA ⟨m, hm⟩
    dsimp only at hm_ih ⊢; push_cast; linarith

/-- Step-wise bound on the $\ell_1$ discrepancy between $\mu^{\pi^E}_n$ and
$\mu^{\pi^E, \pi^A}_n$ in terms of `bcDivergence`. -/
theorem integral_simplexL1Dist_popStateAction_sub_stateAction_le_bc (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    ∫ ω, simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω)
        ∂noiseMeasure M ≤
      ((n.1 : ℝ) + 1) * bcDivergence M πE πA := by
  have hint := integral_le_add2
    (integrable_simplexL1Dist M (measurable_popStateActionLaw M πE n)
      (measurable_stateActionLaw M πE πA n))
    (int_pol M (measurable_popMeanField M πE n) πA πE n πE πE)
    (integrable_simplexL1Dist M (measurable_popMeanField M πE n)
      (measurable_agentMeanField M πE πA n)) fun ω ↦ by
      rw [simplexL1Dist_def, Fintype.sum_prod_type]
      simp only [weights_popStateActionLaw, weights_stateActionLaw]
      refine (sum_abs_mul_sub_mul_left _ _ _ _).trans_eq ?_
      simp_rw [simplexL1Dist_comm (πE n _ _)]
  rw [← bcDivergenceStep_def] at hint
  have hbc := bcDivergenceStep_le_bcDivergence M πE πA n
  have hpop := integral_simplexL1Dist_pop_sub_agent_le_bc M πE πA n
  linarith

/-- Total horizon $\ell_1$ bound between $\rho^{\pi^E}$ and $\rho^{\pi^E, \pi^A}$ in terms of
`bcDivergence`. -/
theorem lemma_A2_rho (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πE n ω) (agentMeanField M πE πA n ω)
        ∂noiseMeasure M ≤
      (M.H : ℝ) ^ 2 * bcDivergence M πE πA :=
  integral_sum_fin_le M
    (fun n ↦ integrable_simplexL1Dist M (measurable_popMeanField M πE n)
      (measurable_agentMeanField M πE πA n))
    (fun n ↦ (n.1 : ℝ) * bcDivergence M πE πA) (integral_simplexL1Dist_pop_sub_agent_le_bc M πE πA)
    (sum_fin_nat_mul_le_sq M.H (bcDivergence_nonneg M πE πA))

/-- Total horizon $\ell_1$ bound between $\mu^{\pi^E}$ and $\mu^{\pi^E, \pi^A}$ in terms of
`bcDivergence`. -/
theorem lemma_A2_mu (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    ∫ ω, ∑ n : Fin M.H,
      simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω)
      ∂noiseMeasure M ≤ (M.H : ℝ) ^ 2 * bcDivergence M πE πA :=
  integral_sum_fin_le M
    (fun n ↦ integrable_simplexL1Dist M (measurable_popStateActionLaw M πE n)
      (measurable_stateActionLaw M πE πA n))
    (fun n ↦ ((n.1 : ℝ) + 1) * bcDivergence M πE πA)
    (integral_simplexL1Dist_popStateAction_sub_stateAction_le_bc M πE πA)
    (sum_fin_nat_succ_mul_le_sq M.H (bcDivergence_nonneg M πE πA))

/-! ### Lemma A.3: Deviation Advantage Bound Against Candidate Population Flow -/

/-- Unilateral advantage bound $V(\pi^1, \pi^A) - V(\pi^A, \pi^A)$ relative to a Nash
equilibrium expert $\pi^E$. -/
theorem lemma_A3_raw (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    (πA : Policy X A M.H) {πE π1 : Policy X A M.H} {Lr rmax : ℝ}
    (hLr : IsRewardLipschitz M Lr) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπ1 : π1 ∈ pols) (hπA : πA ∈ pols) :
    value M π1 πA - value M πA πA ≤
      2 * Lr * ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
        ∂noiseMeasure M +
      rmax * (
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω) ∂noiseMeasure M +
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω) ∂noiseMeasure M +
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (agentMeanField M πA πA n ω) (agentMeanField M πE πA n ω) ∂noiseMeasure M +
        ∑ n : Fin M.H, ∫ ω, ∑ x : X,
          (agentMeanField M πE π1 n ω).weights x *
            simplexL1Dist (π1 n x (popMeanField M πA n ω)) (π1 n x (popMeanField M πE n ω))
          ∂noiseMeasure M +
        ∑ n : Fin M.H, ∫ ω, ∑ x : X,
          (agentMeanField M πE πA n ω).weights x *
            simplexL1Dist (πA n x (popMeanField M πA n ω)) (πA n x (popMeanField M πE n ω))
          ∂noiseMeasure M) := by
  have hπE : πE ∈ pols := ((isNashEquilibrium_iff M pols).mp hNE).1
  have hA1 := (le_abs_self _).trans (lemma_A1 M πA πE π1 hLr hrmax hπA hπE)
  have hA2 : value M π1 πE - value M πE πE ≤ 0 :=
    sub_nonpos.mpr (((isNashEquilibrium_iff M pols).mp hNE).2 π1 hπ1)
  have hB1 := (le_abs_self _).trans (abs_value_sub_expert_le_stateActionLaw M hrmax hπE πA)
  have hB2 := (neg_le_abs (value M πA πA - value M πA πE)).trans
    (lemma_A1 M πA πE πA hLr hrmax hπA hπE)
  rw [neg_sub] at hB2; linarith

/-- Mean-field Lipschitz refinement of `lemma_A3_raw`. -/
theorem lemma_A3_lipschitz (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA π1 : Policy X A M.H} {Lr LE rmax : ℝ}
    (hLr : IsRewardLipschitz M Lr) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπ1 : π1 ∈ pols) (hπA : πA ∈ pols)
    (hLip1 : IsMeanFieldLipschitzPolicy M pols LE π1)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) :
    value M π1 πA - value M πA πA ≤
      2 * (Lr + LE * rmax) *
        ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
          ∂noiseMeasure M +
      rmax * (
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω) ∂noiseMeasure M +
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω) ∂noiseMeasure M +
        ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (agentMeanField M πA πA n ω) (agentMeanField M πE πA n ω)
          ∂noiseMeasure M) := by
  have hπE : πE ∈ pols := ((isNashEquilibrium_iff M pols).mp hNE).1
  have hrmax0 : 0 ≤ rmax := ((isRewardBounded_def M pols rmax).mp hrmax).1.le
  have hLipSum : ∀ {π π' : Policy X A M.H}, IsMeanFieldLipschitzPolicy M pols LE π → π' ∈ pols →
      ∑ n : Fin M.H, ∫ ω, ∑ x : X, (agentMeanField M πE π' n ω).weights x *
        simplexL1Dist (π n x (popMeanField M πA n ω)) (π n x (popMeanField M πE n ω))
        ∂noiseMeasure M ≤
        LE * ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
          ∂noiseMeasure M := fun hLip hπ' ↦ by
    rw [integral_finsetSum Finset.univ fun n _ ↦ int_pop M πA πE n, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ integral_weights_mul_lip_le M hLip hπE hπ' hπA hπE n
  have h1 := mul_le_mul_of_nonneg_left (hLipSum hLip1 hπ1) hrmax0
  have hA := mul_le_mul_of_nonneg_left (hLipSum hLipA hπA) hrmax0
  linarith [lemma_A3_raw M πA hLr hrmax hNE hπ1 hπA]

/-! ### Lemma A.4: Population Distribution Discrepancy Bounds -/

/-- One-step mean-field recursion bounding $\mathbb{E}[\|\rho^A_{n+1} - \rho^E_{n+1}\|_1]$ by
$(1 + L_E + L_P)\,\mathbb{E}[\|\rho^A_n - \rho^E_n\|_1] + \delta^{\mathrm{BC}}$. -/
theorem integral_popMeanField_succ_sub_le (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {LP LE : ℝ}
    (hLP : IsKernelLipschitz M LP) (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) (n : ℕ) (hn : n + 1 < M.H) :
    ∫ ω, simplexL1Dist (popMeanField M πA ⟨n + 1, hn⟩ ω) (popMeanField M πE ⟨n + 1, hn⟩ ω)
        ∂noiseMeasure M ≤
      (1 + LE + LP) *
        ∫ ω, simplexL1Dist (popMeanField M πA ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
          (popMeanField M πE ⟨n, Nat.lt_of_succ_lt hn⟩ ω) ∂noiseMeasure M +
      bcDivergence M πE πA := by
  let n' : Fin M.H := ⟨n, Nat.lt_of_succ_lt hn⟩
  have hintDiff := int_pop M πA πE n'
  have hint := integral_le_add4 (int_pop M πA πE ⟨n + 1, hn⟩) (hintDiff.const_mul LP) hintDiff
    (int_pol M (measurable_popMeanField M πE n') πA πA n' πA πE)
    (int_pol M (measurable_popMeanField M πE n') πA πE n' πE πE) fun ω ↦ by
      simp only [popMeanField_succ]
      refine (simplexL1Dist_meanFieldStep_le M n' _ _ _ _ πA πE _).trans ?_
      have hK := kernel_step_sum_le M hLP n' (popMeanField M πA n' ω) (popMeanField M πA n' ω)
        (popMeanField M πE n' ω) πA (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩)
      have hD := sum_abs_mul_sub_mul_three (popMeanField M πA n' ω) (popMeanField M πE n' ω)
        (fun x ↦ πA n' x (popMeanField M πA n' ω)) (fun x ↦ πA n' x (popMeanField M πE n' ω))
        (fun x ↦ πE n' x (popMeanField M πE n' ω))
      linarith
  rw [integral_const_mul, ← bcDivergenceStep_def] at hint
  have hA2 := integral_weights_mul_lip_le M hLipA hπE hπE hπA hπE n'
  simp only [agentMeanField_self] at hA2
  have hA3 := bcDivergenceStep_le_bcDivergence M πE πA n'
  linarith

/-- Step-wise `bcDivergence` bound for $\mathbb{E}[\|\rho^A_n - \rho^E_n\|_1]$ when
`0 < LE + LP`. -/
theorem integral_popMeanField_sub_le_bc (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {LP LE : ℝ}
    (hLP : IsKernelLipschitz M LP) (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) (hpos : 0 < LE + LP) (n : Fin M.H) :
    ∫ ω, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M ≤
      bcDivergence M πE πA * (((1 + LE + LP) ^ n.1 - 1) / (LE + LP)) := by
  have hLP0 := ((isKernelLipschitz_iff M).mp hLP).1
  have hLE0 := ((isMeanFieldLipschitzPolicy_def M pols LE πA).mp hLipA).1
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hrec := integral_popMeanField_succ_sub_le M hLP hπE hπA hLipA m hk
    have hmul := add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk))
      (by linarith : 0 ≤ 1 + LE + LP)) (le_refl (bcDivergence M πE πA))
    refine hrec.trans (hmul.trans_eq ?_)
    have hd : LE + LP ≠ 0 := hpos.ne'
    field_simp; ring

/-- Total horizon Behavioral Cloning bound for $\mathbb{E}[\sum_n \|\rho^A_n - \rho^E_n\|_1]$ when
`0 < LE + LP`. -/
theorem lemma_A4_bc (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA : Policy X A M.H} {LP LE : ℝ} (hLP : IsKernelLipschitz M LP)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) (hpos : 0 < LE + LP) :
    ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
        ∂noiseMeasure M ≤
      bcDivergence M πE πA * ((1 + LE + LP) ^ M.H / (LE + LP) ^ 2) :=
  integral_sum_fin_le M (int_pop M πA πE)
    (fun n ↦ bcDivergence M πE πA * (((1 + LE + LP) ^ n.1 - 1) / (LE + LP)))
    (integral_popMeanField_sub_le_bc M hLP hπE hπA hLipA hpos) (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
        (by simpa only [← add_assoc] using sum_fin_geom_sub_div_le M.H hpos)
        (bcDivergence_nonneg M πE πA))

/-- Unconditional Behavioral Cloning bound for $\mathbb{E}[\sum_n \|\rho^A_n - \rho^E_n\|_1]$ in
the population-independent regime `LP = 0` and `LE = 0`. -/
theorem lemma_A4_bc_zero (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA : Policy X A M.H} (hLP : IsKernelLipschitz M 0)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols 0 πA) :
    ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
        ∂noiseMeasure M ≤
      (M.H : ℝ) ^ 2 * bcDivergence M πE πA := by
  have hstep : ∀ n : Fin M.H,
      ∫ ω, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M ≤
        (n.1 : ℝ) * bcDivergence M πE πA := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hrec := integral_popMeanField_succ_sub_le M hLP hπE hπA hLipA m hk
      have h100 : (1 : ℝ) + 0 + 0 = 1 := by norm_num
      rw [h100, one_mul] at hrec
      have hm_ih := ih (Nat.lt_of_succ_lt hk)
      dsimp only at hm_ih ⊢; push_cast; linarith
  exact integral_sum_fin_le M (int_pop M πA πE) (fun n ↦ (n.1 : ℝ) * bcDivergence M πE πA) hstep
    (sum_fin_nat_mul_le_sq M.H (bcDivergence_nonneg M πE πA))

/-- Contraction from state-action joint law $\ell_1$ distance to state marginal $\ell_1$
distance: $\mathbb{E}[\|\rho^A_n - \rho^E_n\|_1] \le \mathbb{E}[\|\mu^A_n - \mu^E_n\|_1]$. -/
theorem integral_popMeanField_sub_le_popStateActionLaw (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    ∫ ω, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M ≤
      ∫ ω, simplexL1Dist (popStateActionLaw M πA n ω) (popStateActionLaw M πE n ω)
        ∂noiseMeasure M := by
  refine integral_mono (int_pop M πA πE n) (int_psa M πA πE n) fun ω ↦ ?_
  rw [simplexL1Dist_def, simplexL1Dist_def, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hmarg : ∀ π : Policy X A M.H, (popMeanField M π n ω).weights x =
      ∑ a : A, (popStateActionLaw M π n ω).weights (x, a) := fun π ↦ by
    simp only [weights_popStateActionLaw, ← Finset.mul_sum,
      (π n x (popMeanField M π n ω)).total_of_fintype, mul_one]
  rw [hmarg πA, hmarg πE, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Step-wise Adversarial bound $\mathbb{E}[\|\rho^A_n - \rho^E_n\|_1] \le \delta^{\mathrm{ADV}}$.
-/
theorem lemma_A4_adv (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) (n : Fin M.H) :
    ∫ ω, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M ≤
      advDivergence M πE πA := by
  refine (integral_popMeanField_sub_le_popStateActionLaw M πE πA n).trans ?_
  rw [← advDivergenceStep_def, advDivergence_comm]
  exact advDivergenceStep_le_advDivergence M πA πE n

/-! ### Lemma A.5: Single-Agent Distribution Discrepancy Bounds -/

/-- One-step single-agent recursion bounding
$\mathbb{E}[\|\rho^{A,1}_{n+1} - \rho^{E,1}_{n+1}\|_1]$ by
$\mathbb{E}[\|\rho^{A,1}_n - \rho^{E,1}_n\|_1] +
(L_P + L_E)\,\mathbb{E}[\|\rho^A_n - \rho^E_n\|_1]$. -/
theorem integral_agentMeanField_succ_sub_le (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA π1 : Policy X A M.H} {LP LE : ℝ}
    (hLP : IsKernelLipschitz M LP) (hπE : πE ∈ pols) (hπA : πA ∈ pols) (hπ1 : π1 ∈ pols)
    (hLip1 : IsMeanFieldLipschitzPolicy M pols LE π1) (n : ℕ) (hn : n + 1 < M.H) :
    ∫ ω, simplexL1Dist (agentMeanField M πA π1 ⟨n + 1, hn⟩ ω)
        (agentMeanField M πE π1 ⟨n + 1, hn⟩ ω) ∂noiseMeasure M ≤
      ∫ ω, simplexL1Dist (agentMeanField M πA π1 ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
        (agentMeanField M πE π1 ⟨n, Nat.lt_of_succ_lt hn⟩ ω) ∂noiseMeasure M +
      (LP + LE) *
        ∫ ω, simplexL1Dist (popMeanField M πA ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
          (popMeanField M πE ⟨n, Nat.lt_of_succ_lt hn⟩ ω) ∂noiseMeasure M := by
  let n' : Fin M.H := ⟨n, Nat.lt_of_succ_lt hn⟩
  have hint := integral_le_add3 (int_ag M πA πE π1 ⟨n + 1, hn⟩)
    ((int_pop M πA πE n').const_mul LP) (int_ag M πA πE π1 n')
    (int_pol M (measurable_agentMeanField M πE π1 n') π1 π1 n' πA πE) fun ω ↦ by
      simp only [agentMeanField_succ]
      refine (simplexL1Dist_meanFieldStep_le M n' _ _ _ _ π1 π1 _).trans ?_
      have hK := kernel_step_sum_le M hLP n' (agentMeanField M πA π1 n' ω)
        (popMeanField M πA n' ω) (popMeanField M πE n' ω) π1 (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩)
      have hD := sum_abs_mul_sub_mul_right (agentMeanField M πA π1 n' ω)
        (agentMeanField M πE π1 n' ω) (fun x ↦ π1 n' x (popMeanField M πA n' ω))
        (fun x ↦ π1 n' x (popMeanField M πE n' ω))
      linarith
  rw [integral_const_mul] at hint
  linarith [integral_weights_mul_lip_le M hLip1 hπE hπ1 hπA hπE n']

/-- Total horizon Behavioral Cloning bound for
$\mathbb{E}[\sum_n \|\rho^{A,1}_n - \rho^{E,1}_n\|_1]$ when `0 < LP + LE`. -/
theorem lemma_A5_bc (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA π1 : Policy X A M.H} {LP LE : ℝ} (hLP : IsKernelLipschitz M LP)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols) (hπ1 : π1 ∈ pols)
    (hLip1 : IsMeanFieldLipschitzPolicy M pols LE π1)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) (hpos : 0 < LP + LE) :
    ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
        ∂noiseMeasure M ≤
      bcDivergence M πE πA * ((1 + LE + LP) ^ M.H / (LP + LE) ^ 2) := by
  have hpos' : 0 < LE + LP := by linarith
  have hbc := bcDivergence_nonneg M πE πA
  have hne : LP + LE ≠ 0 := hpos.ne'
  have hstep : ∀ n : Fin M.H,
      ∫ ω, simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
          ∂noiseMeasure M ≤
        bcDivergence M πE πA * (((1 + LE + LP) ^ n.1 - 1) / (LP + LE)) := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < M.H := Nat.lt_of_succ_lt hk
      have hrec := integral_agentMeanField_succ_sub_le M hLP hπE hπA hπ1 hLip1 m hk
      have hpop := mul_le_mul_of_nonneg_left
        (integral_popMeanField_sub_le_bc M hLP hπE hπA hLipA hpos' ⟨m, hm⟩) hpos.le
      have hpop' : (LP + LE) * (bcDivergence M πE πA * (((1 + LE + LP) ^ m - 1) / (LE + LP))) ≤
          bcDivergence M πE πA * (1 + LE + LP) ^ m := by
        rw [show (LP + LE) * (bcDivergence M πE πA * (((1 + LE + LP) ^ m - 1) / (LE + LP))) =
          bcDivergence M πE πA * ((1 + LE + LP) ^ m - 1) by field_simp [hne]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hbc
      refine hrec.trans ((add_le_add (ih hm) (hpop.trans hpop')).trans_eq ?_)
      field_simp [hne]; ring
  refine integral_sum_fin_le M (int_ag M πA πE π1)
    (fun n ↦ bcDivergence M πE πA * (((1 + LE + LP) ^ n.1 - 1) / (LP + LE))) hstep ?_
  rw [← Finset.mul_sum, add_comm LP LE]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [← add_assoc] using sum_fin_geom_sub_div_le M.H hpos') hbc

/-- In the population-independent regime `LP = 0` and `LE = 0`, single-agent trajectories under
`π1` are identical against `πA` and `πE`. -/
theorem lemma_A5_bc_zero (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA π1 : Policy X A M.H} (hLP : IsKernelLipschitz M 0)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols) (hπ1 : π1 ∈ pols)
    (hLip1 : IsMeanFieldLipschitzPolicy M pols 0 π1) :
    ∫ ω, ∑ n : Fin M.H,
      simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
      ∂noiseMeasure M = 0 := by
  rw [integral_finsetSum Finset.univ fun n _ ↦ int_ag M πA πE π1 n]
  refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
  induction k with
  | zero => simp
  | succ m ih =>
    have hrec := integral_agentMeanField_succ_sub_le M hLP hπE hπA hπ1 hLip1 m hk
    rw [ih (Nat.lt_of_succ_lt hk) (Finset.mem_univ _), add_zero, zero_mul, add_zero] at hrec
    exact le_antisymm hrec (integral_nonneg fun _ ↦ simplexL1Dist_nonneg _ _)

/-- Total horizon Adversarial bound for
$\mathbb{E}[\sum_n \|\rho^{A,1}_n - \rho^{E,1}_n\|_1]$ without positivity on $L_P + L_E$. -/
theorem lemma_A5_adv (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA π1 : Policy X A M.H} {LP LE : ℝ} (hLP : IsKernelLipschitz M LP)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols) (hπ1 : π1 ∈ pols)
    (hLip1 : IsMeanFieldLipschitzPolicy M pols LE π1) :
    ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
        ∂noiseMeasure M ≤
      advDivergence M πE πA * (LP + LE) * (M.H : ℝ) ^ 2 := by
  have hd0 : 0 ≤ LP + LE := add_nonneg ((isKernelLipschitz_iff M).mp hLP).1
    ((isMeanFieldLipschitzPolicy_def M pols LE π1).mp hLip1).1
  have hstep : ∀ n : Fin M.H,
      ∫ ω, simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
          ∂noiseMeasure M ≤
        (n.1 : ℝ) * (advDivergence M πE πA * (LP + LE)) := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hrec := integral_agentMeanField_succ_sub_le M hLP hπE hπA hπ1 hLip1 m hk
      have hadv := mul_le_mul_of_nonneg_left (lemma_A4_adv M πE πA ⟨m, Nat.lt_of_succ_lt hk⟩) hd0
      have hm_ih := ih (Nat.lt_of_succ_lt hk)
      dsimp only at hm_ih ⊢; push_cast; linarith
  exact (integral_sum_fin_le M (int_ag M πA πE π1)
    (fun n ↦ (n.1 : ℝ) * (advDivergence M πE πA * (LP + LE))) hstep
    (sum_fin_nat_mul_le_sq M.H (mul_nonneg (advDivergence_nonneg M πE πA) hd0))).trans_eq
    (by ring)

/-! ### Lemma A.6: Expert-Population Imitation State-Action Discrepancy -/

/-- Full-horizon Adversarial bound for $\mathbb{E}[\sum_{n=0}^{H-1} \|\mu^{E, A}_n - \mu^E_n\|_1]$
needed by the imitation performance theorems. -/
theorem lemma_A6_full (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA : Policy X A M.H} {LP LE : ℝ} (hLP : IsKernelLipschitz M LP)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) :
    ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (stateActionLaw M πE πA n ω) (popStateActionLaw M πE n ω)
        ∂noiseMeasure M ≤
      advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE)) := by
  have hLE0 := ((isMeanFieldLipschitzPolicy_def M pols LE πA).mp hLipA).1
  have htri := integral_le_add2
    (integrable_finsetSum Finset.univ fun n _ ↦ int_sa_psa M πE πA πE n)
    (integrable_finsetSum Finset.univ fun n _ ↦ int_sa_psa M πE πA πA n)
    (integrable_finsetSum Finset.univ fun n _ ↦ int_psa M πA πE n) fun ω ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ simplexL1Dist_triangle _ _ _
  have hstep : ∀ n : Fin M.H,
      ∫ ω, simplexL1Dist (stateActionLaw M πE πA n ω) (popStateActionLaw M πA n ω)
          ∂noiseMeasure M ≤
        LE * advDivergence M πE πA +
        ∫ ω, simplexL1Dist (agentMeanField M πA πA n ω) (agentMeanField M πE πA n ω)
          ∂noiseMeasure M := fun n ↦ by
    have hI := integral_le_add2 (int_sa_psa M πE πA πA n)
      (int_pol M (measurable_agentMeanField M πE πA n) πA πA n πE πA)
      (int_ag M πA πE πA n) fun ω ↦ by
        rw [popStateActionLaw_def, simplexL1Dist_def, Fintype.sum_prod_type]
        simp only [weights_stateActionLaw]
        refine (sum_abs_mul_sub_mul_left _ _ _ _).trans_eq ?_
        rw [simplexL1Dist_comm (agentMeanField M πE πA n ω)]
    have h1 := integral_weights_mul_lip_le M hLipA hπE hπA hπE hπA n
    have hadv : LE * ∫ ω, simplexL1Dist (popMeanField M πE n ω) (popMeanField M πA n ω)
          ∂noiseMeasure M ≤ LE * advDivergence M πE πA := by
      simpa only [simplexL1Dist_comm] using mul_le_mul_of_nonneg_left (lemma_A4_adv M πE πA n) hLE0
    exact hI.trans (add_le_add (h1.trans hadv) le_rfl)
  have hEA_A : ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (stateActionLaw M πE πA n ω) (popStateActionLaw M πA n ω) ∂noiseMeasure M ≤
      (M.H : ℝ) * (LE * advDivergence M πE πA) +
        advDivergence M πE πA * (LP + LE) * (M.H : ℝ) ^ 2 := by
    refine integral_sum_fin_le M (int_sa_psa M πE πA πA) (fun n ↦ LE * advDivergence M πE πA +
      ∫ ω, simplexL1Dist (agentMeanField M πA πA n ω) (agentMeanField M πE πA n ω)
        ∂noiseMeasure M) hstep ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← integral_finsetSum Finset.univ fun n _ ↦ int_ag M πA πE πA n]
    exact add_le_add le_rfl (lemma_A5_adv M hLP hπE hπA hπA hLipA)
  have hA_E : ∫ ω, ∑ n : Fin M.H,
        simplexL1Dist (popStateActionLaw M πA n ω) (popStateActionLaw M πE n ω) ∂noiseMeasure M ≤
      (M.H : ℝ) * advDivergence M πE πA :=
    integral_sum_fin_le M (int_psa M πA πE) (fun _ ↦ advDivergence M πE πA)
      (fun n ↦ by rw [← advDivergenceStep_def, advDivergence_comm]; exact
        advDivergenceStep_le_advDivergence M πA πE n) (by simp)
  exact (htri.trans (add_le_add hEA_A hA_E)).trans_eq (by ring)

/-- Adversarial bound for $\mathbb{E}[\sum_{n=1}^{H-1} \|\mu^{E, A}_n - \mu^E_n\|_1]$,
deduced from `lemma_A6_full`. -/
theorem lemma_A6 (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {πE πA : Policy X A M.H} {LP LE : ℝ} (hLP : IsKernelLipschitz M LP)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) :
    ∫ ω, ∑ n ∈ Finset.univ.filter (fun n : Fin M.H ↦ 1 ≤ n.1),
        simplexL1Dist (stateActionLaw M πE πA n ω) (popStateActionLaw M πE n ω)
        ∂noiseMeasure M ≤
      advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE)) := by
  refine (integral_mono (integrable_finsetSum _ fun n _ ↦ int_sa_psa M πE πA πE n)
    (integrable_finsetSum Finset.univ fun n _ ↦ int_sa_psa M πE πA πE n) fun ω ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ simplexL1Dist_nonneg _ _).trans (lemma_A6_full M hLP hπE hπA hLipA)

end AppendixA

end Papers.arxiv_2605_03357
