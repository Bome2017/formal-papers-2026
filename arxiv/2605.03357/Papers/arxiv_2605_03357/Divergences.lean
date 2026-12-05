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

public import Papers.arxiv_2605_03357.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Imitation Divergences, Regularity Assumptions, and Exploitability

Formalizes Subsection *Imitation in Unknown Reward Environments* of Grégoire Lambrecht and Mathieu
Laurière, *Population-Aware Imitation Learning in Mean-field Games with Common Noise*
(`arXiv:2605.03357v2`), verified under standard Lean axioms:

- **Behavioral Cloning and Adversarial divergences**: step and horizon-maximum divergences
  `bcDivergenceStep`, `bcDivergence` ($\delta^{\mathrm{BC}}_n, \delta^{\mathrm{BC}}$) and
  `advDivergenceStep`, `advDivergence` ($\delta^{\mathrm{ADV}}_n, \delta^{\mathrm{ADV}}$),
  symmetry, and nonnegativity.
- **Regularity assumptions and Lipschitz policy class**: `IsRewardLipschitz`, `IsKernelLipschitz`,
  `IsMeanFieldLipschitzMFG`, `IsRewardBounded` (with probability-one ↔ `noiseMeasure`-a.e.
  equivalence `isRewardBounded_iff_ae` and monotonicity `IsRewardBounded.mono`),
  `IsMeanFieldLipschitzPolicy`, `IsPointwiseLipschitzPolicy`, and `meanFieldLipschitzClass`
  ($\Pi^{\mathcal{M}}_{\mathrm{lip}}$).
- **Exploitability and $\varepsilon$-Nash equilibria**: `exploitability` ($\mathcal{E}(\pi)$),
  `IsEpsNashEquilibrium`, boundedness of `value` under bounded rewards
  (`bddAbove_value_image_of_rewardBounded`), and the zero-exploitability equilibrium
  characterization `isNashEquilibrium_iff_exploitability_eq_zero`.

## Main declarations

- `bcDivergenceStep`, `bcDivergence`, `advDivergenceStep`, `advDivergence`.
- `IsRewardLipschitz`, `IsKernelLipschitz`, `IsMeanFieldLipschitzMFG`, `IsRewardBounded`,
  `isRewardBounded_iff_ae`, `IsRewardBounded.mono`.
- `IsMeanFieldLipschitzPolicy`, `IsPointwiseLipschitzPolicy`, `meanFieldLipschitzClass`,
  `IsPointwiseLipschitzPolicy.isMeanFieldLipschitzPolicy`.
- `exploitability`, `IsEpsNashEquilibrium`, `isNashEquilibrium_iff_exploitability_eq_zero`,
  `bddAbove_value_image_of_rewardBounded`.

## Source correspondence

Corresponds to `Arxiv_v2.tex` (`arXiv:2605.03357v2`), Subsection *Imitation in Unknown Reward
Environments* (lines 268–350):
- Lines 287–300: `bcDivergenceStep`, `bcDivergence`, `advDivergenceStep`, `advDivergence`.
- `\label{assumption:Lipschitz}` (lines 304–307): `IsRewardLipschitz`, `IsKernelLipschitz`,
  `IsMeanFieldLipschitzMFG`.
- `\label{assumption:rmax}` (lines 309–317): `IsRewardBounded`, `isRewardBounded_iff_ae`.
- `\label{definition:piE-Lipschitz}` (lines 319–335): `IsMeanFieldLipschitzPolicy`,
  `meanFieldLipschitzClass`.
- Lines 337–347: `exploitability`, `IsEpsNashEquilibrium`,
  `isNashEquilibrium_iff_exploitability_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03357

open Convexity MeasureTheory

private lemma measurable_weights_apply {S : Type*} (s : S) :
    Measurable fun p : StdSimplex ℝ S ↦ p.weights s :=
  (measurable_pi_apply s).comp StdSimplex.measurable_toFun_comp_weights

section EquilibriumAndImitation

variable {X A E0 : Type*} [Fintype X] [Fintype A]
  [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]

/-! ### Behavioral Cloning and Adversarial Divergences -/

/-- Behavioral Cloning divergence at time step `n`:
$\delta^{\mathrm{BC}}_n = \mathbb{E}\bigl[\sum_{x \in \mathcal{X}} \rho^{\pi^E}_n(x)\,
\|\pi^A_n(x, \rho^{\pi^E}_n) - \pi^E_n(x, \rho^{\pi^E}_n)\|_1\bigr]$. -/
noncomputable def bcDivergenceStep (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) : ℝ :=
  ∫ ω, (∑ x : X, (popMeanField M πE n ω).weights x *
    simplexL1Dist (πA n x (popMeanField M πE n ω)) (πE n x (popMeanField M πE n ω)))
    ∂noiseMeasure M

lemma bcDivergenceStep_def (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    bcDivergenceStep M πE πA n =
      ∫ ω, (∑ x : X, (popMeanField M πE n ω).weights x *
        simplexL1Dist (πA n x (popMeanField M πE n ω)) (πE n x (popMeanField M πE n ω)))
        ∂noiseMeasure M := by rfl

/-- Horizon-maximum Behavioral Cloning divergence
$\delta^{\mathrm{BC}} = \max_{n \in \{0, \dots, H-1\}} \delta^{\mathrm{BC}}_n$. -/
noncomputable def bcDivergence (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) : ℝ :=
  Finset.univ.sup' (finH_nonempty M) (bcDivergenceStep M πE πA)

lemma bcDivergence_def (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    bcDivergence M πE πA = Finset.univ.sup' (finH_nonempty M) (bcDivergenceStep M πE πA) := by
  rfl

/-- Each step Behavioral Cloning divergence is bounded above by `bcDivergence`. -/
theorem bcDivergenceStep_le_bcDivergence (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    bcDivergenceStep M πE πA n ≤ bcDivergence M πE πA :=
  Finset.le_sup' (bcDivergenceStep M πE πA) (Finset.mem_univ n)

/-- Nonnegativity of `bcDivergenceStep`. -/
theorem bcDivergenceStep_nonneg (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    0 ≤ bcDivergenceStep M πE πA n :=
  integral_nonneg fun ω ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg ((popMeanField M πE n ω).weights_nonneg x) (simplexL1Dist_nonneg _ _)

/-- Nonnegativity of `bcDivergence`. -/
theorem bcDivergence_nonneg (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    0 ≤ bcDivergence M πE πA :=
  (bcDivergenceStep_nonneg M πE πA ⟨0, M.hH⟩).trans (bcDivergenceStep_le_bcDivergence M πE πA _)

/-- Adversarial state-action distribution divergence at time step `n`:
$\delta^{\mathrm{ADV}}_n = \mathbb{E}\bigl[\|\mu^{\pi^E}_n - \mu^{\pi^A}_n\|_1\bigr]$. -/
noncomputable def advDivergenceStep (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) : ℝ :=
  ∫ ω, simplexL1Dist (popStateActionLaw M πE n ω) (popStateActionLaw M πA n ω) ∂noiseMeasure M

lemma advDivergenceStep_def (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    advDivergenceStep M πE πA n =
      ∫ ω, simplexL1Dist (popStateActionLaw M πE n ω) (popStateActionLaw M πA n ω)
        ∂noiseMeasure M := by rfl

/-- Symmetry of `advDivergenceStep` in `(πE, πA)`. -/
theorem advDivergenceStep_comm (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    advDivergenceStep M πE πA n = advDivergenceStep M πA πE n := by
  simp only [advDivergenceStep_def, simplexL1Dist_comm]

/-- Horizon-maximum Adversarial divergence
$\delta^{\mathrm{ADV}} = \max_{n \in \{0, \dots, H-1\}} \delta^{\mathrm{ADV}}_n$. -/
noncomputable def advDivergence (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) : ℝ :=
  Finset.univ.sup' (finH_nonempty M) (advDivergenceStep M πE πA)

lemma advDivergence_def (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    advDivergence M πE πA = Finset.univ.sup' (finH_nonempty M) (advDivergenceStep M πE πA) := by
  rfl

/-- Symmetry of `advDivergence` in `(πE, πA)`. -/
theorem advDivergence_comm (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    advDivergence M πE πA = advDivergence M πA πE := by
  simp only [advDivergence_def, advDivergenceStep_comm]

/-- Each step Adversarial divergence is bounded above by `advDivergence`. -/
theorem advDivergenceStep_le_advDivergence (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    advDivergenceStep M πE πA n ≤ advDivergence M πE πA :=
  Finset.le_sup' (advDivergenceStep M πE πA) (Finset.mem_univ n)

/-- Nonnegativity of `advDivergenceStep`. -/
theorem advDivergenceStep_nonneg (M : CommonNoiseMFG X A E0)
    (πE πA : Policy X A M.H) (n : Fin M.H) :
    0 ≤ advDivergenceStep M πE πA n :=
  integral_nonneg fun _ ↦ simplexL1Dist_nonneg _ _

/-- Nonnegativity of `advDivergence`. -/
theorem advDivergence_nonneg (M : CommonNoiseMFG X A E0) (πE πA : Policy X A M.H) :
    0 ≤ advDivergence M πE πA :=
  (advDivergenceStep_nonneg M πE πA ⟨0, M.hH⟩).trans (advDivergenceStep_le_advDivergence M πE πA _)

/-! ### Regularity Assumptions and Mean-Field Lipschitz Policy Class -/

/-- Mean-field $\ell_1$-Lipschitz continuity of the reward function `M.r` with constant
`Lr ≥ 0`. -/
def IsRewardLipschitz (M : CommonNoiseMFG X A E0) (Lr : ℝ) : Prop :=
  0 ≤ Lr ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X),
    |M.r x a ρ₁ - M.r x a ρ₂| ≤ Lr * simplexL1Dist ρ₁ ρ₂

lemma isRewardLipschitz_def (M : CommonNoiseMFG X A E0) (Lr : ℝ) :
    IsRewardLipschitz M Lr =
      (0 ≤ Lr ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X),
        |M.r x a ρ₁ - M.r x a ρ₂| ≤ Lr * simplexL1Dist ρ₁ ρ₂) := by rfl

@[simp, grind =]
theorem isRewardLipschitz_iff (M : CommonNoiseMFG X A E0) {Lr : ℝ} :
    IsRewardLipschitz M Lr ↔
      0 ≤ Lr ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X),
        |M.r x a ρ₁ - M.r x a ρ₂| ≤ Lr * simplexL1Dist ρ₁ ρ₂ := by rfl

/-- Mean-field $\ell_1$-Lipschitz continuity of the transition kernel `M.P` with constant
`LP ≥ 0`. -/
def IsKernelLipschitz (M : CommonNoiseMFG X A E0) (LP : ℝ) : Prop :=
  0 ≤ LP ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X) (e0 : E0),
    simplexL1Dist (M.P x a ρ₁ e0) (M.P x a ρ₂ e0) ≤ LP * simplexL1Dist ρ₁ ρ₂

lemma isKernelLipschitz_def (M : CommonNoiseMFG X A E0) (LP : ℝ) :
    IsKernelLipschitz M LP =
      (0 ≤ LP ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X) (e0 : E0),
        simplexL1Dist (M.P x a ρ₁ e0) (M.P x a ρ₂ e0) ≤ LP * simplexL1Dist ρ₁ ρ₂) := by rfl

@[simp, grind =]
theorem isKernelLipschitz_iff (M : CommonNoiseMFG X A E0) {LP : ℝ} :
    IsKernelLipschitz M LP ↔
      0 ≤ LP ∧ ∀ (x : X) (a : A) (ρ₁ ρ₂ : StdSimplex ℝ X) (e0 : E0),
        simplexL1Dist (M.P x a ρ₁ e0) (M.P x a ρ₂ e0) ≤ LP * simplexL1Dist ρ₁ ρ₂ := by rfl

/-- Joint mean-field $\ell_1$-Lipschitz regularity of reward `M.r` (constant `Lr ≥ 0`) and
transition kernel `M.P` (constant `LP ≥ 0`). -/
def IsMeanFieldLipschitzMFG (M : CommonNoiseMFG X A E0) (Lr LP : ℝ) : Prop :=
  IsRewardLipschitz M Lr ∧ IsKernelLipschitz M LP

lemma isMeanFieldLipschitzMFG_def (M : CommonNoiseMFG X A E0) (Lr LP : ℝ) :
    IsMeanFieldLipschitzMFG M Lr LP = (IsRewardLipschitz M Lr ∧ IsKernelLipschitz M LP) := by rfl

@[simp, grind =]
theorem isMeanFieldLipschitzMFG_iff (M : CommonNoiseMFG X A E0) {Lr LP : ℝ} :
    IsMeanFieldLipschitzMFG M Lr LP ↔ IsRewardLipschitz M Lr ∧ IsKernelLipschitz M LP := by rfl

/-- Almost-sure uniform boundedness $\mathbb{P}(|r(x, a, \rho^{\pi}_n(\varepsilon^0_{1:n}))|
\le r_{\max}) = 1$ of the reward along the population mean-field trajectory for every policy
$\pi \in \mathrm{pols}$, with `0 < rmax`. -/
def IsRewardBounded (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H)) (rmax : ℝ) :
    Prop :=
  0 < rmax ∧ ∀ π ∈ pols, ∀ (n : Fin M.H) (x : X) (a : A),
    noiseMeasure M {ω | |M.r x a (popMeanField M π n ω)| ≤ rmax} = 1

lemma isRewardBounded_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H)) (rmax : ℝ) :
    IsRewardBounded M pols rmax =
      (0 < rmax ∧ ∀ π ∈ pols, ∀ (n : Fin M.H) (x : X) (a : A),
        noiseMeasure M {ω | |M.r x a (popMeanField M π n ω)| ≤ rmax} = 1) := by rfl

/-- Equivalence between probability-one uniform reward boundedness on `pols` and
`noiseMeasure`-a.e. boundedness. -/
theorem isRewardBounded_iff_ae (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {rmax : ℝ} :
    IsRewardBounded M pols rmax ↔
      0 < rmax ∧ ∀ π ∈ pols, ∀ (n : Fin M.H) (x : X) (a : A),
        ∀ᵐ ω ∂noiseMeasure M, |M.r x a (popMeanField M π n ω)| ≤ rmax := by
  rw [isRewardBounded_def]
  refine and_congr_right fun _ ↦ forall_congr' fun π ↦ imp_congr_right fun _ ↦
    forall_congr' fun n ↦ forall_congr' fun x ↦ forall_congr' fun a ↦ ?_
  have hmeas : MeasurableSet {ω | |M.r x a (popMeanField M π n ω)| ≤ rmax} :=
    measurableSet_Iic.preimage
      (continuous_abs.measurable.comp ((M.measurable_r x a).comp (measurable_popMeanField M π n)))
  rw [ae_iff]
  change noiseMeasure M {ω | |M.r x a (popMeanField M π n ω)| ≤ rmax} = 1 ↔
    noiseMeasure M {ω | |M.r x a (popMeanField M π n ω)| ≤ rmax}ᶜ = 0
  rw [← prob_compl_eq_zero_iff hmeas]

/-- Monotonicity of `IsRewardBounded` under policy-set inclusion. -/
theorem IsRewardBounded.mono {M : CommonNoiseMFG X A E0}
    {pols₁ pols₂ : Set (Policy X A M.H)} {rmax : ℝ}
    (hsub : pols₁ ⊆ pols₂) (hrmax : IsRewardBounded M pols₂ rmax) :
    IsRewardBounded M pols₁ rmax :=
  ⟨hrmax.1, fun π hπ ↦ hrmax.2 π (hsub hπ)⟩

/-- Expected mean-field $\ell_1$-Lipschitz regularity of a policy `π` over trajectories generated
by 6-tuples of policies in `pols` with constant `LE ≥ 0`. -/
def IsMeanFieldLipschitzPolicy (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (LE : ℝ) (π : Policy X A M.H) : Prop :=
  0 ≤ LE ∧ ∀ ⦃π' π'' π₁ π₂ π₃ π₄ : Policy X A M.H⦄,
    π' ∈ pols → π'' ∈ pols → π₁ ∈ pols → π₂ ∈ pols → π₃ ∈ pols → π₄ ∈ pols → ∀ n : Fin M.H,
      (∫ ω, (∑ x : X, (agentMeanField M π' π'' n ω).weights x *
        simplexL1Dist (π n x (agentMeanField M π₁ π₂ n ω))
          (π n x (agentMeanField M π₃ π₄ n ω))) ∂noiseMeasure M) ≤
        LE * ∫ ω, simplexL1Dist (agentMeanField M π₁ π₂ n ω)
          (agentMeanField M π₃ π₄ n ω) ∂noiseMeasure M

lemma isMeanFieldLipschitzPolicy_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (LE : ℝ) (π : Policy X A M.H) :
    IsMeanFieldLipschitzPolicy M pols LE π =
      (0 ≤ LE ∧ ∀ ⦃π' π'' π₁ π₂ π₃ π₄ : Policy X A M.H⦄,
        π' ∈ pols → π'' ∈ pols → π₁ ∈ pols → π₂ ∈ pols → π₃ ∈ pols → π₄ ∈ pols →
          ∀ n : Fin M.H,
            (∫ ω, (∑ x : X, (agentMeanField M π' π'' n ω).weights x *
              simplexL1Dist (π n x (agentMeanField M π₁ π₂ n ω))
                (π n x (agentMeanField M π₃ π₄ n ω))) ∂noiseMeasure M) ≤
              LE * ∫ ω, simplexL1Dist (agentMeanField M π₁ π₂ n ω)
                (agentMeanField M π₃ π₄ n ω) ∂noiseMeasure M) := by rfl

/-- The class $\Pi^{\mathcal{M}}_{\mathrm{lip}}$ of policies admitting some mean-field Lipschitz
constant `LE ≥ 0` over all policies in `pols`. -/
def meanFieldLipschitzClass (M : CommonNoiseMFG X A E0)
    (pols : Set (Policy X A M.H)) : Set (Policy X A M.H) :=
  {π ∈ pols | ∃ LE : ℝ, IsMeanFieldLipschitzPolicy M pols LE π}

lemma meanFieldLipschitzClass_def (M : CommonNoiseMFG X A E0)
    (pols : Set (Policy X A M.H)) :
    meanFieldLipschitzClass M pols =
      {π ∈ pols | ∃ LE : ℝ, IsMeanFieldLipschitzPolicy M pols LE π} := by rfl

/-- Pointwise $\ell_1$-Lipschitz continuity of a policy `π` in the population distribution with
constant `LE ≥ 0`. -/
def IsPointwiseLipschitzPolicy {H : ℕ} (LE : ℝ) (π : Policy X A H) : Prop :=
  0 ≤ LE ∧ ∀ (n : Fin H) (x : X) (ρ₁ ρ₂ : StdSimplex ℝ X),
    simplexL1Dist (π n x ρ₁) (π n x ρ₂) ≤ LE * simplexL1Dist ρ₁ ρ₂

lemma isPointwiseLipschitzPolicy_def {H : ℕ} (LE : ℝ) (π : Policy X A H) :
    IsPointwiseLipschitzPolicy LE π =
      (0 ≤ LE ∧ ∀ (n : Fin H) (x : X) (ρ₁ ρ₂ : StdSimplex ℝ X),
        simplexL1Dist (π n x ρ₁) (π n x ρ₂) ≤ LE * simplexL1Dist ρ₁ ρ₂) := by rfl

/-- Every pointwise `LE`-Lipschitz policy satisfies `IsMeanFieldLipschitzPolicy` on any policy
set `pols`. -/
theorem IsPointwiseLipschitzPolicy.isMeanFieldLipschitzPolicy
    {M : CommonNoiseMFG X A E0} {pols : Set (Policy X A M.H)} {LE : ℝ} {π : Policy X A M.H}
    (hπ : IsPointwiseLipschitzPolicy LE π) :
    IsMeanFieldLipschitzPolicy M pols LE π := by
  rw [isPointwiseLipschitzPolicy_def] at hπ
  rw [isMeanFieldLipschitzPolicy_def]
  refine ⟨hπ.1, fun π' π'' π₁ π₂ π₃ π₄ _ _ _ _ _ _ n ↦ ?_⟩
  rw [← integral_const_mul]
  have hint₁ : Integrable (fun ω ↦ ∑ x : X, (agentMeanField M π' π'' n ω).weights x *
      simplexL1Dist (π n x (agentMeanField M π₁ π₂ n ω))
        (π n x (agentMeanField M π₃ π₄ n ω))) (noiseMeasure M) := by
    refine integrable_of_bounded_noiseMeasure M ?_ (C := 2) fun ω ↦ ?_
    · refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
      exact ((measurable_weights_apply x).comp (measurable_agentMeanField M π' π'' n)).mul
        (measurable_simplexL1Dist
          ((π n).measurable_comp x (measurable_agentMeanField M π₁ π₂ n))
          ((π n).measurable_comp x (measurable_agentMeanField M π₃ π₄ n)))
    · rw [abs_of_nonneg (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ((agentMeanField M π' π'' n ω).weights_nonneg x) (simplexL1Dist_nonneg _ _))]
      calc ∑ x : X, (agentMeanField M π' π'' n ω).weights x *
            simplexL1Dist (π n x (agentMeanField M π₁ π₂ n ω))
              (π n x (agentMeanField M π₃ π₄ n ω))
          ≤ ∑ x : X, (agentMeanField M π' π'' n ω).weights x * 2 :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (simplexL1Dist_le_two _ _)
                ((agentMeanField M π' π'' n ω).weights_nonneg x)
        _ = 2 := by
            rw [← Finset.sum_mul, (agentMeanField M π' π'' n ω).total_of_fintype, one_mul]
  have hint₂ : Integrable (fun ω ↦ LE * simplexL1Dist (agentMeanField M π₁ π₂ n ω)
      (agentMeanField M π₃ π₄ n ω)) (noiseMeasure M) := by
    refine Integrable.const_mul ?_ LE
    refine integrable_of_bounded_noiseMeasure M
      (measurable_simplexL1Dist (measurable_agentMeanField M π₁ π₂ n)
        (measurable_agentMeanField M π₃ π₄ n)) (C := 2) fun ω ↦ ?_
    rw [abs_of_nonneg (simplexL1Dist_nonneg _ _)]
    exact simplexL1Dist_le_two _ _
  refine integral_mono hint₁ hint₂ fun ω ↦ ?_
  calc ∑ x : X, (agentMeanField M π' π'' n ω).weights x *
        simplexL1Dist (π n x (agentMeanField M π₁ π₂ n ω))
          (π n x (agentMeanField M π₃ π₄ n ω))
      ≤ ∑ x : X, (agentMeanField M π' π'' n ω).weights x *
          (LE * simplexL1Dist (agentMeanField M π₁ π₂ n ω) (agentMeanField M π₃ π₄ n ω)) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (hπ.2 n x _ _)
            ((agentMeanField M π' π'' n ω).weights_nonneg x)
    _ = LE * simplexL1Dist (agentMeanField M π₁ π₂ n ω) (agentMeanField M π₃ π₄ n ω) := by
        rw [← Finset.sum_mul, (agentMeanField M π' π'' n ω).total_of_fintype, one_mul]

/-! ### Exploitability and $\varepsilon$-Nash Equilibria -/

/-- Exploitability $\mathcal{E}(\pi) = \sup_{\pi' \in P_{\mathrm{set}}} V(\pi', \pi) - V(\pi, \pi)$
of a policy `π` relative to policy class `pols`. -/
noncomputable def exploitability (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) : ℝ :=
  sSup ((fun π' ↦ value M π' π) '' pols) - value M π π

lemma exploitability_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) :
    exploitability M pols π = sSup ((fun π' ↦ value M π' π) '' pols) - value M π π := by rfl

/-- Under `IsRewardBounded M pols rmax`, for any `π ∈ pols` and any deviation policy set `pols'`,
unilateral deviation values `{value M π' π | π' ∈ pols'}` are bounded above by `M.H * rmax`. -/
theorem bddAbove_value_image_of_rewardBounded (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} (pols' : Set (Policy X A M.H)) (π : Policy X A M.H)
    {rmax : ℝ} (hrmax : IsRewardBounded M pols rmax) (hπ : π ∈ pols) :
    BddAbove ((fun π' ↦ value M π' π) '' pols') := by
  refine ⟨M.H * rmax, ?_⟩
  rintro _ ⟨π', _, rfl⟩
  dsimp only
  rw [value_def]
  have hae_all : ∀ᵐ ω ∂noiseMeasure M, ∀ (n : Fin M.H) (x : X) (a : A),
      |M.r x a (popMeanField M π n ω)| ≤ rmax := by
    have h0 := ((isRewardBounded_iff_ae M pols).mp hrmax).2 π hπ
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro x; rw [ae_all_iff]; exact fun a ↦ h0 n x a
  have hae_bound : ∀ᵐ ω ∂noiseMeasure M,
      |(∑ n : Fin M.H, ∑ x : X, ∑ a : A,
        (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))| ≤
          M.H * rmax := by
    refine hae_all.mono fun ω hω ↦ ?_
    calc |(∑ n : Fin M.H, ∑ x : X, ∑ a : A,
          (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))|
        ≤ ∑ n : Fin M.H, |(∑ x : X, ∑ a : A,
            (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin M.H, rmax := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          calc |(∑ x : X, ∑ a : A,
                (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))|
              ≤ ∑ x : X, ∑ a : A,
                  |(stateActionLaw M π π' n ω).weights (x, a) *
                    M.r x a (popMeanField M π n ω)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ x : X, ∑ a : A,
                  (stateActionLaw M π π' n ω).weights (x, a) * rmax := by
                refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ((stateActionLaw M π π' n ω).weights_nonneg (x, a))]
                exact mul_le_mul_of_nonneg_left (hω n x a)
                  ((stateActionLaw M π π' n ω).weights_nonneg (x, a))
            _ = (∑ p : X × A, (stateActionLaw M π π' n ω).weights p) * rmax := by
                rw [Fintype.sum_prod_type, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            _ = rmax := by
                rw [(stateActionLaw M π π' n ω).total_of_fintype, one_mul]
      _ = M.H * rmax := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmeas : Measurable fun ω ↦ ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
      (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω) := by
    refine Finset.measurable_sum Finset.univ fun n _ ↦
      Finset.measurable_sum Finset.univ fun x _ ↦
        Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    exact ((measurable_weights_apply (x, a)).comp (measurable_stateActionLaw M π π' n)).mul
      ((M.measurable_r x a).comp (measurable_popMeanField M π n))
  have hint : Integrable (fun ω ↦ ∑ n : Fin M.H, ∑ x : X, ∑ a : A,
      (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))
      (noiseMeasure M) :=
    Integrable.of_mem_Icc (-(M.H * rmax)) (M.H * rmax) hmeas.aemeasurable
      (hae_bound.mono fun _ hω ↦ abs_le.mp hω)
  calc ∫ ω, (∑ n : Fin M.H, ∑ x : X, ∑ a : A,
        (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))
        ∂noiseMeasure M
      ≤ ∫ _ω, (M.H * rmax) ∂noiseMeasure M :=
        integral_mono_ae hint (integrable_const _)
          (hae_bound.mono fun _ hω ↦ (le_abs_self _).trans hω)
    _ = M.H * rmax := by simp only [integral_const, probReal_univ, one_smul]

/-- Nonnegativity of `exploitability` for any policy `π ∈ pols` when `value M · π` is bounded above
on `pols`. -/
theorem exploitability_nonneg (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    {π : Policy X A M.H} (hπ : π ∈ pols) (hbdd : BddAbove ((fun π' ↦ value M π' π) '' pols)) :
    0 ≤ exploitability M pols π := by
  rw [exploitability_def, sub_nonneg]
  exact le_csSup hbdd ⟨π, hπ, rfl⟩

/-- Upper bound criterion for `exploitability` from a uniform unilateral deviation bound over
`π' ∈ pols`. -/
theorem exploitability_le_of_forall_le (M : CommonNoiseMFG X A E0) {pols : Set (Policy X A M.H)}
    (hpols : pols.Nonempty) {π : Policy X A M.H} {B : ℝ}
    (hB : ∀ π' ∈ pols, value M π' π - value M π π ≤ B) :
    exploitability M pols π ≤ B := by
  rw [exploitability_def, sub_le_iff_le_add]
  refine csSup_le (hpols.image _) ?_
  rintro _ ⟨π', hπ', rfl⟩
  linarith [hB π' hπ']

/-- Equivalence between being a Nash equilibrium in `pols` and having zero exploitability, for any
policy `π ∈ pols` whose unilateral deviation values are bounded above on `pols`. -/
theorem isNashEquilibrium_iff_exploitability_eq_zero (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {π : Policy X A M.H} (hπ : π ∈ pols)
    (hbdd : BddAbove ((fun π' ↦ value M π' π) '' pols)) :
    IsNashEquilibrium M pols π ↔ exploitability M pols π = 0 := by
  rw [isNashEquilibrium_iff, exploitability_def, sub_eq_zero]
  refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm ?_ (le_csSup hbdd ⟨π, hπ, rfl⟩),
    fun heq ↦ ⟨hπ, fun π' hπ' ↦ ?_⟩⟩
  · refine csSup_le ⟨value M π π, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    exact hle π' hπ'
  · rw [← heq]
    exact le_csSup hbdd ⟨π', hπ', rfl⟩

/-- A policy `π` is an $\varepsilon$-Nash equilibrium in `pols` if `π ∈ pols` and
$\mathcal{E}(\pi) \le \varepsilon$. -/
def IsEpsNashEquilibrium (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (ε : ℝ) (π : Policy X A M.H) : Prop :=
  π ∈ pols ∧ exploitability M pols π ≤ ε

lemma isEpsNashEquilibrium_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (ε : ℝ) (π : Policy X A M.H) :
    IsEpsNashEquilibrium M pols ε π = (π ∈ pols ∧ exploitability M pols π ≤ ε) := by rfl

@[simp, grind =]
theorem isEpsNashEquilibrium_iff (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {ε : ℝ} {π : Policy X A M.H} :
    IsEpsNashEquilibrium M pols ε π ↔ π ∈ pols ∧ exploitability M pols π ≤ ε := by rfl

end EquilibriumAndImitation

end Papers.arxiv_2605_03357
