module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Sajad Khodadadian, "Finite-Time
   Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes",
   arXiv:2607.22982 (v1), https://arxiv.org/abs/2607.22982v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_22982.SublinearTabular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear MDPs, Softmax Policy Parametrization, and Exact-Oracle Q-NPG

Linear finite-horizon Markov decision processes on `EuclideanSpace ℝ (Fin d)`, linear
action-value realizability, tabular standard-basis recovery, log-linear softmax policy
parametrization, population-projection exact-oracle properties, Q-NPG parameter updates, and
global $\mathcal{O}((H - h + 1)^2 / T)$ sublinear convergence (`arXiv:2607.22982v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP.IsLinearMDP`, `tabularFeatureMap`,
  `NonstationaryMDP.isLinearMDP_tabular`, `NonstationaryMDP.exists_qValue_eq_inner`:
  linear MDP structure, standard-basis tabular recovery, and linear action-value representation.
- `Papers.arxiv_2607_22982.softmaxPolicy`, `toReal_softmaxPolicy_apply`,
  `fullSupportPolicy_softmaxPolicy`, `softmaxPolicy_eq_uniformPolicy_of_zero`:
  softmax policy parametrization via `ProbabilityTheory.gibbsPMF`, full support, and zero-parameter
  uniform initialization.
- `Papers.arxiv_2607_22982.FullSupportProj`, `HasPosDefFeatureCov`,
  `Papers.arxiv_2607_22982.NonstationaryMDP.popProjLoss`, `IsExactProjMinimizer`,
  `exists_isExactProjMinimizer`, `isExactProjMinimizer_iff_popProjLoss_eq_zero`,
  `inner_eq_qValue_of_isExactProjMinimizer`, `inner_eq_qValue_of_hasPosDefFeatureCov`,
  `isExactProjMinimizer_unique_of_hasPosDefFeatureCov`: population-projection loss, zero-loss
  attainment, pointwise exactness, and positive-definite covariance uniqueness.
- `Papers.arxiv_2607_22982.linearNormalizer`, `toReal_softmaxPolicy_add_smul`,
  `Papers.arxiv_2607_22982.NonstationaryMDP.softmaxPolicy_add_smul_eq_npgStep`,
  `softmaxPolicy_add_smul_congr_of_isExactProjMinimizer`,
  `log_linearNormalizer_sub_value_nonneg`, `stageLinearLogZTerm`, `sum_stageLinearLogZTerm_ge`,
  `linear_improvement_lower_bound`, `qNpg_linear_convergence`,
  `qNpg_linear_convergence_optValue`, `lowRankLinearExample`,
  `exists_lowRankLinearExample_qNpg_convergence`: Q-NPG policy equivalence, linear improvement
  lower bound, $\mathcal{O}(1/T)$ convergence, and low-rank `d = 2 < |S × A| = 4` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:prelim` (lines 322–383): `ass:LinMDP`, `eq:Q_w`, tabular recovery,
  `eq:policy_parametrization`, `eq:Q-NPG-update-oracle`.
- Section `sec:linear` (lines 469–618): `eq:v_full_support_linear`,
  `eq:linear_population_projection_loss`, `eq:linear_projection_oracle_choice`,
  `eq:linear_oracle_exact_at_t`, positive-definite covariance condition,
  `eq:linear_equals_tabular_update`, `prop:linMDP`, `rem:linMDP`.
- Section `app:Linlem` (lines 1729–2077): `lem:Qlin`, `lemma:logZilin`, `lem:Llin`,
  `lem:ILB_linear_oracle`, and proof of `prop:linMDP`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2607_22982

/-- Pointwise `toReal` extensionality helper for `PMF`. -/
private lemma pmf_ext_toReal {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).1 (h a)

/-! ### Linear MDP Structure, Tabular Recovery, and Linear Action-Value Realizability -/

/-- Standard basis feature map $\phi(s, a) = e_{e(s, a)} \in \mathbb{R}^d$ indexed by an
equivalence `e : S × A ≃ Fin d`, recovering tabular MDPs when $d = |\mathcal{S}||\mathcal{A}|$. -/
def tabularFeatureMap {S A : Type*} {d : ℕ} (e : S × A ≃ Fin d) (s : S) (a : A) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (e (s, a)) 1

lemma tabularFeatureMap_def {S A : Type*} {d : ℕ} (e : S × A ≃ Fin d) :
    tabularFeatureMap e = fun s a ↦ EuclideanSpace.single (e (s, a)) 1 := by
  rfl

@[simp, grind =]
lemma tabularFeatureMap_apply {S A : Type*} {d : ℕ} (e : S × A ≃ Fin d) (s : S) (a : A) :
    tabularFeatureMap e s a = EuclideanSpace.single (e (s, a)) 1 := by
  rfl

/-- Every standard-basis feature vector has unit Euclidean norm. -/
lemma norm_tabularFeatureMap {S A : Type*} {d : ℕ} (e : S × A ≃ Fin d) (s : S) (a : A) :
    ‖tabularFeatureMap e s a‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (e (s, a))

namespace NonstationaryMDP

section LinearMDPDefs

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Linear MDP condition on `M` with feature dimension `d`, feature map
`φ : S → A → EuclideanSpace ℝ (Fin d)`, and feature norm bound `B > 0`:
`‖φ s a‖ ≤ B` for all `(s, a)`, and at every active stage $1 \le h \le H$ there exist
`ω : S → EuclideanSpace ℝ (Fin d)` and `ζ : EuclideanSpace ℝ (Fin d)` representing transitions and
rewards linearly via inner products with `‖∑ s, ω s‖ ≤ √d` and `‖ζ‖ ≤ √d`. -/
def IsLinearMDP (d : ℕ) (φ : S → A → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Prop :=
  0 < B ∧ (∀ s a, ‖φ s a‖ ≤ B) ∧
    ∀ h, 1 ≤ h → h ≤ M.horizon →
      ∃ (ω : S → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)),
        (∀ s a s', (M.transition h s a s').toReal = inner ℝ (φ s a) (ω s')) ∧
        (∀ s a, M.reward h s a = inner ℝ (φ s a) ζ) ∧
        ‖∑ s : S, ω s‖ ≤ Real.sqrt d ∧ ‖ζ‖ ≤ Real.sqrt d

lemma isLinearMDP_def (d : ℕ) (φ : S → A → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    M.IsLinearMDP d φ B =
      (0 < B ∧ (∀ s a, ‖φ s a‖ ≤ B) ∧
        ∀ h, 1 ≤ h → h ≤ M.horizon →
          ∃ (ω : S → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)),
            (∀ s a s', (M.transition h s a s').toReal = inner ℝ (φ s a) (ω s')) ∧
            (∀ s a, M.reward h s a = inner ℝ (φ s a) ζ) ∧
            ‖∑ s : S, ω s‖ ≤ Real.sqrt d ∧ ‖ζ‖ ≤ Real.sqrt d) := by
  rfl

@[simp, grind =]
lemma isLinearMDP_iff {d : ℕ} {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} :
    M.IsLinearMDP d φ B ↔
      0 < B ∧ (∀ s a, ‖φ s a‖ ≤ B) ∧
        ∀ h, 1 ≤ h → h ≤ M.horizon →
          ∃ (ω : S → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)),
            (∀ s a s', (M.transition h s a s').toReal = inner ℝ (φ s a) (ω s')) ∧
            (∀ s a, M.reward h s a = inner ℝ (φ s a) ζ) ∧
            ‖∑ s : S, ω s‖ ≤ Real.sqrt d ∧ ‖ζ‖ ≤ Real.sqrt d := by
  rfl

/-- Tabular recovery: any finite-state `NonstationaryMDP` with unit-interval rewards is a linear
MDP with feature bound $B = 1$ under the standard basis feature map `tabularFeatureMap e` for any
equivalence `e : S × A ≃ Fin d`. -/
theorem isLinearMDP_tabular (hR : HasUnitRewards M) {d : ℕ} (e : S × A ≃ Fin d) :
    M.IsLinearMDP d (tabularFeatureMap e) 1 := by
  rw [isLinearMDP_iff]
  refine ⟨zero_lt_one, fun s a ↦ (norm_tabularFeatureMap e s a).le, fun h hh1 hhH ↦ ?_⟩
  let ω : S → EuclideanSpace ℝ (Fin d) := fun s' ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      (M.transition h (e.symm i).1 (e.symm i).2 s').toReal
  let ζ : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ M.reward h (e.symm i).1 (e.symm i).2
  refine ⟨ω, ζ, ?_, ?_, ?_, ?_⟩
  · intro s a s'
    rw [tabularFeatureMap_apply, EuclideanSpace.inner_single_left]
    simp [ω]
  · intro s a
    rw [tabularFeatureMap_apply, EuclideanSpace.inner_single_left]
    simp [ζ]
  · have hsq : ‖∑ s' : S, ω s'‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin d, ‖(∑ s' : S, ω s').ofLp i‖ ^ 2 = 1 := by
        intro i
        have hsum : (∑ s' : S, ω s').ofLp i = 1 := by
          simp only [ω, WithLp.ofLp_sum, Finset.sum_apply, WithLp.equiv_symm_apply]
          exact PMF.sum_toReal_eq_one (M.transition h (e.symm i).1 (e.symm i).2)
        rw [hsum, norm_one, one_pow]
      simp_rw [hcoord]
      simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  · have hsq : ‖ζ‖ ^ 2 ≤ (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      have hmem := hasUnitRewards_iff.1 hR h hh1 hhH (e.symm i).1 (e.symm i).2
      have hnorm : ‖ζ.ofLp i‖ ≤ 1 := by
        simp only [ζ, WithLp.equiv_symm_apply, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hmem.1], hmem.2⟩
      nlinarith [norm_nonneg (ζ.ofLp i)]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq

end LinearMDPDefs

section LinearQValue

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Explicit Bellman weight formula $w^{\pi, h} = \zeta^h + \sum_{s'} V^{\pi, h+1}(s') \omega^h(s')$
representing `M.qValue π h` linearly at stage `h`. -/
lemma qValue_eq_inner_of_linear_stage {d : ℕ} {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {ω : S → EuclideanSpace ℝ (Fin d)} {ζ : EuclideanSpace ℝ (Fin d)} {h : ℕ}
    (hP : ∀ s a s', (M.transition h s a s').toReal = inner ℝ (φ s a) (ω s'))
    (hR : ∀ s a, M.reward h s a = inner ℝ (φ s a) ζ)
    (π : NonstationaryPolicy S A) (s : S) (a : A) :
    M.qValue π h s a = inner ℝ (ζ + ∑ s' : S, M.value π (h + 1) s' • ω s') (φ s a) := by
  rw [qValue_def, hR s a, real_inner_comm (φ s a), inner_add_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hP s a s', inner_smul_right, mul_comm]

/-- Linear realizability of action-value functions: under `M.IsLinearMDP d φ B`, for every policy
`π` and stage $1 \le h \le H$, there exists $w \in \mathbb{R}^d$ such that
$Q^{\pi, h}(s, a) = \langle w, \phi(s, a) \rangle$ for all $(s, a) \in \mathcal{S} \times
\mathcal{A}$. -/
theorem exists_qValue_eq_inner {d : ℕ} {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) (π : NonstationaryPolicy S A) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) :
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ s a, M.qValue π h s a = inner ℝ w (φ s a) := by
  obtain ⟨_, _, hStage⟩ := M.isLinearMDP_iff.1 hLin
  obtain ⟨ω, ζ, hP, hR, _, _⟩ := hStage h hh1 hhH
  exact ⟨ζ + ∑ s' : S, M.value π (h + 1) s' • ω s',
    fun s a ↦ M.qValue_eq_inner_of_linear_stage hP hR π s a⟩

end LinearQValue

end NonstationaryMDP

/-! ### Softmax Policy Parametrization -/

section SoftmaxPolicy

variable {S A : Type*} [Fintype A] [Nonempty A] {d : ℕ}

/-- Horizon-dependent log-linear softmax policy
$\pi_\theta^h(a \mid s) = \frac{\exp(\langle \phi(s, a), \theta^h \rangle)}{\sum_{a'} \exp(\langle
\phi(s, a'), \theta^h \rangle)}$ defined via `ProbabilityTheory.gibbsPMF 1`. -/
def softmaxPolicy (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : NonstationaryPolicy S A :=
  fun h s ↦ gibbsPMF 1 (fun a ↦ inner ℝ (φ s a) (θ h))

lemma softmaxPolicy_def (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    softmaxPolicy φ θ = fun h s ↦ gibbsPMF 1 (fun a ↦ inner ℝ (φ s a) (θ h)) := by
  rfl

@[simp, grind =]
theorem toReal_softmaxPolicy_apply (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (h : ℕ) (s : S) (a : A) :
    (softmaxPolicy φ θ h s a).toReal =
      Real.exp (inner ℝ (φ s a) (θ h)) / ∑ a' : A, Real.exp (inner ℝ (φ s a') (θ h)) := by
  change (gibbsPMF 1 (fun b ↦ inner ℝ (φ s b) (θ h)) a).toReal = _
  rw [toReal_gibbsPMF_apply, gibbsWeight_def]
  simp only [div_one]

/-- Every action has strictly positive probability under `softmaxPolicy`. -/
lemma toReal_softmaxPolicy_pos (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (h : ℕ) (s : S) (a : A) :
    0 < (softmaxPolicy φ θ h s a).toReal := by
  change 0 < (gibbsPMF 1 (fun b ↦ inner ℝ (φ s b) (θ h)) a).toReal
  rw [toReal_gibbsPMF_apply]
  exact gibbsWeight_pos 1 _ a

/-- The softmax parametrization `softmaxPolicy φ θ` has full action support across all horizons. -/
theorem fullSupportPolicy_softmaxPolicy (φ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (H : ℕ) :
    FullSupportPolicy H (softmaxPolicy φ θ) := by
  rw [fullSupportPolicy_iff]
  intro h _ _ s a
  exact toReal_softmaxPolicy_pos φ θ h s a

/-- Zero parameter vector $\theta^h = 0$ induces the uniform action distribution at stage `h`. -/
theorem softmaxPolicy_eq_uniformPolicy_of_zero (φ : S → A → EuclideanSpace ℝ (Fin d))
    {θ : ℕ → EuclideanSpace ℝ (Fin d)} {h : ℕ} (hθ : θ h = 0) (s : S) :
    softmaxPolicy φ θ h s = uniformPolicy S A h s := by
  refine pmf_ext_toReal fun a ↦ ?_
  rw [toReal_softmaxPolicy_apply, toReal_uniformPolicy_apply, hθ]
  simp [inner_zero_right, one_div]

end SoftmaxPolicy

/-! ### Population-Projection Loss and Exact Projection Oracle -/

section ProjectionConditions

/-- Full-support condition $v(s, a) > 0$ for all $(s, a) \in \mathcal{S} \times \mathcal{A}$ on a
state-action projection distribution `v : PMF (S × A)`. -/
def FullSupportProj {S A : Type*} (v : PMF (S × A)) : Prop :=
  ∀ p : S × A, 0 < (v p).toReal

lemma fullSupportProj_def {S A : Type*} (v : PMF (S × A)) :
    FullSupportProj v = (∀ p : S × A, 0 < (v p).toReal) := by
  rfl

@[simp, grind =]
lemma fullSupportProj_iff {S A : Type*} {v : PMF (S × A)} :
    FullSupportProj v ↔ ∀ p : S × A, 0 < (v p).toReal := by
  rfl

/-- The uniform distribution `PMF.uniformFintype (S × A)` satisfies `FullSupportProj` on any
nonempty finite state-action space. -/
theorem fullSupportProj_uniformFintype (S A : Type*) [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] : FullSupportProj (PMF.uniformFintype (S × A)) := by
  rw [fullSupportProj_iff]
  intro p
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- Positive-definiteness of the feature covariance matrix
$\Sigma_v = \mathbb{E}_{(s, a) \sim v}[\phi(s, a) \phi(s, a)^\top]$, expressed via quadratic forms
$u^\top \Sigma_v u = \sum_{s, a} v(s, a) \langle u, \phi(s, a) \rangle^2 > 0$ for all $u \ne 0$. -/
def HasPosDefFeatureCov {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (v : PMF (S × A)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
    0 < ∑ s : S, ∑ a : A, (v (s, a)).toReal * (inner ℝ u (φ s a)) ^ 2

lemma hasPosDefFeatureCov_def {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (v : PMF (S × A)) :
    HasPosDefFeatureCov φ v =
      (∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        0 < ∑ s : S, ∑ a : A, (v (s, a)).toReal * (inner ℝ u (φ s a)) ^ 2) := by
  rfl

@[simp, grind =]
lemma hasPosDefFeatureCov_iff {S A : Type*} [Fintype S] [Fintype A] {d : ℕ}
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {v : PMF (S × A)} :
    HasPosDefFeatureCov φ v ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        0 < ∑ s : S, ∑ a : A, (v (s, a)).toReal * (inner ℝ u (φ s a)) ^ 2 := by
  rfl

end ProjectionConditions

namespace NonstationaryMDP

section PopulationProjection

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A) {d : ℕ}

/-- Population projection loss
$L_h(w; \pi, v) = \mathbb{E}_{(s, a) \sim v}[(Q^{\pi, h}(s, a) - \langle w, \phi(s, a)
\rangle)^2]$. -/
def popProjLoss (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (v : PMF (S × A)) (h : ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s : S, ∑ a : A, (v (s, a)).toReal * (M.qValue π h s a - inner ℝ w (φ s a)) ^ 2

lemma popProjLoss_def (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (v : PMF (S × A)) (h : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    M.popProjLoss φ π v h w =
      ∑ s : S, ∑ a : A, (v (s, a)).toReal * (M.qValue π h s a - inner ℝ w (φ s a)) ^ 2 := by
  rfl

/-- Nonnegativity of the population projection loss `popProjLoss`. -/
lemma popProjLoss_nonneg (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (v : PMF (S × A)) (h : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ M.popProjLoss φ π v h w := by
  rw [popProjLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Exact population-projection minimizer predicate $w \in \arg\min_{u \in \mathbb{R}^d}
L_h(u; \pi, v)$. -/
def IsExactProjMinimizer (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (v : PMF (S × A)) (h : ℕ) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), M.popProjLoss φ π v h w ≤ M.popProjLoss φ π v h u

lemma isExactProjMinimizer_def (φ : S → A → EuclideanSpace ℝ (Fin d))
    (π : NonstationaryPolicy S A) (v : PMF (S × A)) (h : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    M.IsExactProjMinimizer φ π v h w =
      (∀ u : EuclideanSpace ℝ (Fin d), M.popProjLoss φ π v h w ≤ M.popProjLoss φ π v h u) := by
  rfl

@[simp, grind =]
lemma isExactProjMinimizer_iff {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {π : NonstationaryPolicy S A} {v : PMF (S × A)} {h : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    M.IsExactProjMinimizer φ π v h w ↔
      ∀ u : EuclideanSpace ℝ (Fin d), M.popProjLoss φ π v h w ≤ M.popProjLoss φ π v h u := by
  rfl

/-- Any vector representing `M.qValue π h` pointwise has zero population projection loss. -/
lemma popProjLoss_eq_zero_of_qValue_eq_inner {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {π : NonstationaryPolicy S A} (v : PMF (S × A)) {h : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ s a, M.qValue π h s a = inner ℝ w (φ s a)) :
    M.popProjLoss φ π v h w = 0 := by
  rw [popProjLoss_def]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  rw [hw s a, sub_self, sq, zero_mul, mul_zero]

/-- Under `M.IsLinearMDP d φ B`, an exact minimizer of `popProjLoss` exists at every active stage
$1 \le h \le H$ with zero loss. -/
theorem exists_isExactProjMinimizer {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) (π : NonstationaryPolicy S A) (v : PMF (S × A)) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) :
    ∃ w : EuclideanSpace ℝ (Fin d), M.IsExactProjMinimizer φ π v h w := by
  obtain ⟨w, hw⟩ := M.exists_qValue_eq_inner hLin π hh1 hhH
  refine ⟨w, fun u ↦ ?_⟩
  rw [M.popProjLoss_eq_zero_of_qValue_eq_inner v hw]
  exact M.popProjLoss_nonneg φ π v h u

/-- Under `M.IsLinearMDP d φ B` and $1 \le h \le H$, `w` minimizes `popProjLoss` if and only if
`M.popProjLoss φ π v h w = 0`. -/
theorem isExactProjMinimizer_iff_popProjLoss_eq_zero {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hLin : M.IsLinearMDP d φ B) (π : NonstationaryPolicy S A) (v : PMF (S × A))
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (w : EuclideanSpace ℝ (Fin d)) :
    M.IsExactProjMinimizer φ π v h w ↔ M.popProjLoss φ π v h w = 0 := by
  refine ⟨fun hmin ↦ ?_, fun h0 u ↦ h0.le.trans (M.popProjLoss_nonneg φ π v h u)⟩
  obtain ⟨w₀, hw₀⟩ := M.exists_qValue_eq_inner hLin π hh1 hhH
  have hle := hmin w₀
  rw [M.popProjLoss_eq_zero_of_qValue_eq_inner v hw₀] at hle
  exact le_antisymm hle (M.popProjLoss_nonneg φ π v h w)

/-- Pointwise exactness under a full-support projection distribution: if `M.IsLinearMDP d φ B`,
`FullSupportProj v`, and `w` minimizes `popProjLoss` at stage $1 \le h \le H$, then
$\langle w, \phi(s, a) \rangle = Q^{\pi, h}(s, a)$ for all $(s, a) \in \mathcal{S} \times
\mathcal{A}$. -/
theorem inner_eq_qValue_of_isExactProjMinimizer {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) {π : NonstationaryPolicy S A} {v : PMF (S × A)}
    (hv : FullSupportProj v) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    {w : EuclideanSpace ℝ (Fin d)} (hw : M.IsExactProjMinimizer φ π v h w) (s : S) (a : A) :
    inner ℝ w (φ s a) = M.qValue π h s a := by
  have h0 := (M.isExactProjMinimizer_iff_popProjLoss_eq_zero hLin π v hh1 hhH w).1 hw
  rw [popProjLoss_def] at h0
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
    Finset.sum_nonneg fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 h0
      s (Finset.mem_univ s)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 hs a (Finset.mem_univ a)
  have hv_pos : 0 < (v (s, a)).toReal := fullSupportProj_iff.1 hv (s, a)
  have hsq : (M.qValue π h s a - inner ℝ w (φ s a)) ^ 2 = 0 :=
    (mul_eq_zero.1 ha).resolve_left hv_pos.ne'
  linarith [sq_eq_zero_iff.1 hsq]

/-- Alternative sufficient condition via positive-definite feature covariance: if
`M.IsLinearMDP d φ B` and `HasPosDefFeatureCov φ v`, any exact minimizer `w` at stage
$1 \le h \le H$ equals any linear action-value weight `wStar` satisfying
`∀ s a, M.qValue π h s a = inner ℝ wStar (φ s a)`. -/
private lemma eq_of_isExactProjMinimizer_of_hasPosDefFeatureCov
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B)
    {π : NonstationaryPolicy S A} {v : PMF (S × A)} (hCov : HasPosDefFeatureCov φ v)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) {w wStar : EuclideanSpace ℝ (Fin d)}
    (hw : M.IsExactProjMinimizer φ π v h w)
    (hwStar : ∀ s a, M.qValue π h s a = inner ℝ wStar (φ s a)) :
    w = wStar := by
  have h0 := (M.isExactProjMinimizer_iff_popProjLoss_eq_zero hLin π v hh1 hhH w).1 hw
  rw [popProjLoss_def] at h0
  have hquad : ∑ s : S, ∑ a : A, (v (s, a)).toReal * (inner ℝ (w - wStar) (φ s a)) ^ 2 = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hwStar s a, inner_sub_left]
    ring
  by_contra hne
  have hpos := hasPosDefFeatureCov_iff.1 hCov (w - wStar) (sub_ne_zero.2 hne)
  linarith

/-- Under `M.IsLinearMDP d φ B` and `HasPosDefFeatureCov φ v`, every exact projection minimizer
at stage $1 \le h \le H$ represents `M.qValue π h` pointwise even without `FullSupportProj v`. -/
theorem inner_eq_qValue_of_hasPosDefFeatureCov {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) {π : NonstationaryPolicy S A} {v : PMF (S × A)}
    (hCov : HasPosDefFeatureCov φ v) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    {w : EuclideanSpace ℝ (Fin d)} (hw : M.IsExactProjMinimizer φ π v h w) (s : S) (a : A) :
    inner ℝ w (φ s a) = M.qValue π h s a := by
  obtain ⟨wStar, hwStar⟩ := M.exists_qValue_eq_inner hLin π hh1 hhH
  rw [M.eq_of_isExactProjMinimizer_of_hasPosDefFeatureCov hLin hCov hh1 hhH hw hwStar, hwStar s a]

/-- Under `M.IsLinearMDP d φ B` and `HasPosDefFeatureCov φ v`, the exact projection minimizer at
stage $1 \le h \le H$ is unique. -/
theorem isExactProjMinimizer_unique_of_hasPosDefFeatureCov {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hLin : M.IsLinearMDP d φ B) {π : NonstationaryPolicy S A} {v : PMF (S × A)}
    (hCov : HasPosDefFeatureCov φ v) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : M.IsExactProjMinimizer φ π v h w₁)
    (hw₂ : M.IsExactProjMinimizer φ π v h w₂) :
    w₁ = w₂ := by
  obtain ⟨wStar, hwStar⟩ := M.exists_qValue_eq_inner hLin π hh1 hhH
  rw [M.eq_of_isExactProjMinimizer_of_hasPosDefFeatureCov hLin hCov hh1 hhH hw₁ hwStar,
    M.eq_of_isExactProjMinimizer_of_hasPosDefFeatureCov hLin hCov hh1 hhH hw₂ hwStar]

end PopulationProjection

end NonstationaryMDP

/-! ### Q-NPG Parameter Update and Linear Auxiliary Lemmas -/

section LinearNormalizer

variable {S A : Type*} [Fintype A] {d : ℕ}

/-- Linear Q-NPG partition function
$\widetilde{Z}_t^h(s) = \sum_{a' \in \mathcal{A}} \pi_t^h(a' \mid s) \exp(\eta \langle w,
\phi(s, a') \rangle)$. -/
def linearNormalizer (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) (h : ℕ) (s : S) : ℝ :=
  ∑ a : A, (π h s a).toReal * Real.exp (η * inner ℝ w (φ s a))

lemma linearNormalizer_def (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) (h : ℕ) (s : S) :
    linearNormalizer φ π w η h s =
      ∑ a : A, (π h s a).toReal * Real.exp (η * inner ℝ w (φ s a)) := by
  rfl

/-- Strict positivity of `linearNormalizer`. -/
lemma linearNormalizer_pos (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : NonstationaryPolicy S A)
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ) (h : ℕ) (s : S) :
    0 < linearNormalizer φ π w η h s := by
  have hne : ∃ a : A, 0 < (π h s a).toReal := by
    by_contra hall
    push Not at hall
    have hzero : ∑ a : A, (π h s a).toReal = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hall a) ENNReal.toReal_nonneg
    linarith [PMF.sum_toReal_eq_one (π h s)]
  obtain ⟨a₀, ha₀⟩ := hne
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (Real.exp_pos _)⟩

/-- Multiplicative policy update induced in action-probability space by an additive parameter
step $\theta_{\mathrm{next}}^h = \theta^h + \eta w$. -/
theorem toReal_softmaxPolicy_add_smul [Nonempty A] (φ : S → A → EuclideanSpace ℝ (Fin d))
    {θ θNext : ℕ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} {η : ℝ} {h : ℕ}
    (hStep : θNext h = θ h + η • w) (s : S) (a : A) :
    (softmaxPolicy φ θNext h s a).toReal =
      (softmaxPolicy φ θ h s a).toReal * Real.exp (η * inner ℝ w (φ s a)) /
        linearNormalizer φ (softmaxPolicy φ θ) w η h s := by
  have hexp : ∀ b : A, Real.exp (inner ℝ (φ s b) (θNext h)) =
      Real.exp (inner ℝ (φ s b) (θ h)) * Real.exp (η * inner ℝ w (φ s b)) := by
    intro b
    rw [hStep, inner_add_right, inner_smul_right, real_inner_comm (φ s b) w, Real.exp_add]
  set Z₀ : ℝ := ∑ b : A, Real.exp (inner ℝ (φ s b) (θ h))
  have hZ₀ : 0 < Z₀ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hnorm : linearNormalizer φ (softmaxPolicy φ θ) w η h s =
      (∑ b : A, Real.exp (inner ℝ (φ s b) (θNext h))) / Z₀ := by
    rw [linearNormalizer_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toReal_softmaxPolicy_apply, hexp b, div_mul_eq_mul_div]
  rw [toReal_softmaxPolicy_apply, toReal_softmaxPolicy_apply, hnorm, hexp a]
  change _ = ((Real.exp (inner ℝ (φ s a) (θ h)) / Z₀) * Real.exp (η * inner ℝ w (φ s a))) /
    ((∑ b : A, Real.exp (inner ℝ (φ s b) (θNext h))) / Z₀)
  have hZ₁ : 0 < ∑ b : A, Real.exp (inner ℝ (φ s b) (θNext h)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  field_simp [hZ₀.ne', hZ₁.ne']

end LinearNormalizer

namespace NonstationaryMDP

section QNPGAnalysis

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A) {d : ℕ}

/-- When `w` represents `M.qValue π h` pointwise, `linearNormalizer` coincides with
`M.npgNormalizer`. -/
lemma linearNormalizer_eq_npgNormalizer {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {π : NonstationaryPolicy S A} {w : EuclideanSpace ℝ (Fin d)} (η : ℝ) {h : ℕ}
    (hw : ∀ s a, inner ℝ w (φ s a) = M.qValue π h s a) (s : S) :
    linearNormalizer φ π w η h s = M.npgNormalizer π η h s := by
  rw [linearNormalizer_def, npgNormalizer_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hw s a]

/-- Policy-space equivalence: when $\theta_{\mathrm{next}}^h = \theta^h + \eta w$ and
$\langle w, \phi(s, a) \rangle = Q^{\pi_\theta, h}(s, a)$ for all $(s, a)$, the Q-NPG parameter
step induces `M.npgStep (softmaxPolicy φ θ) η` at stage `h`. -/
theorem softmaxPolicy_add_smul_eq_npgStep [Nonempty A] (φ : S → A → EuclideanSpace ℝ (Fin d))
    {θ θNext : ℕ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)} {η : ℝ} {h : ℕ}
    (hStep : θNext h = θ h + η • w)
    (hw : ∀ s a, inner ℝ w (φ s a) = M.qValue (softmaxPolicy φ θ) h s a) (s : S) :
    softmaxPolicy φ θNext h s = M.npgStep (softmaxPolicy φ θ) η h s := by
  refine pmf_ext_toReal fun a ↦ ?_
  rw [toReal_softmaxPolicy_add_smul φ hStep s a, M.linearNormalizer_eq_npgNormalizer η hw s,
    hw s a, M.toReal_npgStep_apply]

/-- Minimizer invariance of the induced Q-NPG policy update: under `M.IsLinearMDP d φ B` and
`FullSupportProj v`, any two exact projection minimizers `w₁, w₂` at stage $1 \le h \le H$ induce
the exact same updated softmax policy distribution. -/
theorem softmaxPolicy_add_smul_congr_of_isExactProjMinimizer [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B)
    {v : PMF (S × A)} (hv : FullSupportProj v) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) {w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (hw₁ : M.IsExactProjMinimizer φ (softmaxPolicy φ θ) v h w₁)
    (hw₂ : M.IsExactProjMinimizer φ (softmaxPolicy φ θ) v h w₂) (s : S) :
    softmaxPolicy φ (fun j ↦ θ j + η • w₁) h s =
      softmaxPolicy φ (fun j ↦ θ j + η • w₂) h s := by
  rw [M.softmaxPolicy_add_smul_eq_npgStep φ rfl
      (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hh1 hhH hw₁) s,
    M.softmaxPolicy_add_smul_eq_npgStep φ rfl
      (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hh1 hhH hw₂) s]

/-- Nonnegativity of the linear log-partition gap
$\frac{1}{\eta} \log \widetilde{Z}_t^h(s) - V^{\pi, h}(s) \ge 0$ under an exact
population-projection oracle with a full-support projection distribution. -/
theorem log_linearNormalizer_sub_value_nonneg {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) {π : NonstationaryPolicy S A} {v : PMF (S × A)}
    (hv : FullSupportProj v) {w : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 0 < η) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (hw : M.IsExactProjMinimizer φ π v h w) (s : S) :
    0 ≤ η⁻¹ * Real.log (linearNormalizer φ π w η h s) - M.value π h s := by
  rw [M.linearNormalizer_eq_npgNormalizer η
    (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hh1 hhH hw) s]
  exact M.log_npgNormalizer_sub_value_nonneg π hη hhH s

/-- Stagewise visitation-weighted linear log-partition excess
$F_l' = \sum_{\tilde{s} \in \mathcal{S}} d_s^{h \to l, \pi_{\mathrm{next}}}(\tilde{s})
(\frac{1}{\eta} \log \widetilde{Z}_t^l(\tilde{s}) - V^{\pi, l}(\tilde{s}))$. -/
def stageLinearLogZTerm (φ : S → A → EuclideanSpace ℝ (Fin d))
    (π πNext : NonstationaryPolicy S A) (w : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (h l : ℕ)
    (s : S) : ℝ :=
  ∑ s' : S, (M.stateVisitation πNext h l s s').toReal *
    (η⁻¹ * Real.log (linearNormalizer φ π (w l) η l s') - M.value π l s')

lemma stageLinearLogZTerm_def (φ : S → A → EuclideanSpace ℝ (Fin d))
    (π πNext : NonstationaryPolicy S A) (w : ℕ → EuclideanSpace ℝ (Fin d)) (η : ℝ) (h l : ℕ)
    (s : S) :
    M.stageLinearLogZTerm φ π πNext w η h l s =
      ∑ s' : S, (M.stateVisitation πNext h l s s').toReal *
        (η⁻¹ * Real.log (linearNormalizer φ π (w l) η l s') - M.value π l s') := by
  rfl

/-- Summing `stageLinearLogZTerm` across stages $l \in \{h, \dots, H\}$ under exact projection
minimizers dominates the initial-stage gap
$\frac{1}{\eta} \log \widetilde{Z}_t^h(s) - V^{\pi, h}(s)$. -/
theorem sum_stageLinearLogZTerm_ge {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hLin : M.IsLinearMDP d φ B) (π πNext : NonstationaryPolicy S A) {v : PMF (S × A)}
    (hv : FullSupportProj v) {w : ℕ → EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 0 < η) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    (hOracle : ∀ l, 1 ≤ l → l ≤ M.horizon → M.IsExactProjMinimizer φ π v l (w l)) (s : S) :
    η⁻¹ * Real.log (linearNormalizer φ π (w h) η h s) - M.value π h s ≤
      ∑ l ∈ Finset.Icc h M.horizon, M.stageLinearLogZTerm φ π πNext w η h l s := by
  classical
  have hh_mem : h ∈ Finset.Icc h M.horizon := Finset.mem_Icc.2 ⟨le_rfl, hhH⟩
  rw [← Finset.add_sum_erase _ _ hh_mem]
  have hfirst : M.stageLinearLogZTerm φ π πNext w η h h s =
      η⁻¹ * Real.log (linearNormalizer φ π (w h) η h s) - M.value π h s := by
    rw [stageLinearLogZTerm_def]
    simp only [toReal_stateVisitation_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hrest :
      0 ≤ ∑ l ∈ (Finset.Icc h M.horizon).erase h, M.stageLinearLogZTerm φ π πNext w η h l s := by
    refine Finset.sum_nonneg fun l hl ↦ ?_
    have hl_mem := Finset.mem_Icc.1 (Finset.mem_of_mem_erase hl)
    have hl1 : 1 ≤ l := le_trans hh1 hl_mem.1
    rw [stageLinearLogZTerm_def]
    exact Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (M.log_linearNormalizer_sub_value_nonneg hLin hv hη hl1 hl_mem.2
        (hOracle l hl1 hl_mem.2) s')
  linarith

/-- Action-value log-ratio identity for the linear Q-NPG softmax update under an exact
population-projection oracle:
$Q^{\pi_\theta, l}(s, a) = \frac{1}{\eta} \log \frac{\pi_{\theta_{\mathrm{next}}}^l(a \mid s)
\widetilde{Z}_t^l(s)}{\pi_\theta^l(a \mid s)}$. -/
lemma qValue_eq_one_div_eta_log_softmaxPolicy [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B)
    {v : PMF (S × A)} (hv : FullSupportProj v) {θ θNext : ℕ → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : η ≠ 0) {l : ℕ} (hl1 : 1 ≤ l)
    (hlH : l ≤ M.horizon) (hStep : θNext l = θ l + η • w)
    (hw : M.IsExactProjMinimizer φ (softmaxPolicy φ θ) v l w) (s : S) (a : A) :
    M.qValue (softmaxPolicy φ θ) l s a =
      η⁻¹ * Real.log
        ((softmaxPolicy φ θNext l s a).toReal *
          linearNormalizer φ (softmaxPolicy φ θ) w η l s /
            (softmaxPolicy φ θ l s a).toReal) := by
  have hπ_pos : 0 < (softmaxPolicy φ θ l s a).toReal := toReal_softmaxPolicy_pos φ θ l s a
  have hZ_pos : 0 < linearNormalizer φ (softmaxPolicy φ θ) w η l s :=
    linearNormalizer_pos φ (softmaxPolicy φ θ) w η l s
  rw [toReal_softmaxPolicy_add_smul φ hStep s a, div_mul_cancel₀ _ hZ_pos.ne',
    mul_div_cancel_left₀ _ hπ_pos.ne', Real.log_exp, inv_mul_cancel_left₀ hη,
    M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hl1 hlH hw s a]

/-- One-step policy-improvement lower bound for Q-NPG in the linear MDP setting under an exact
population-projection oracle with a full-support projection distribution:
$0 \le \frac{1}{\eta} \log \widetilde{Z}_t^h(s) - V^{\pi_t, h}(s) \le
V^{\pi_{t+1}, h}(s) - V^{\pi_t, h}(s)$. -/
theorem linear_improvement_lower_bound [Nonempty A] {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} (hLin : M.IsLinearMDP d φ B) {v : PMF (S × A)} (hv : FullSupportProj v)
    {θ θNext w : ℕ → EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 0 < η)
    (hStep : ∀ l, 1 ≤ l → l ≤ M.horizon → θNext l = θ l + η • w l)
    (hOracle : ∀ l, 1 ≤ l → l ≤ M.horizon →
      M.IsExactProjMinimizer φ (softmaxPolicy φ θ) v l (w l))
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    0 ≤ η⁻¹ * Real.log (linearNormalizer φ (softmaxPolicy φ θ) (w h) η h s) -
        M.value (softmaxPolicy φ θ) h s ∧
      η⁻¹ * Real.log (linearNormalizer φ (softmaxPolicy φ θ) (w h) η h s) -
        M.value (softmaxPolicy φ θ) h s ≤
        M.value (softmaxPolicy φ θNext) h s - M.value (softmaxPolicy φ θ) h s := by
  have heq : ∀ l, 1 ≤ l → l ≤ M.horizon → ∀ s',
      softmaxPolicy φ θNext l s' = M.npgStep (softmaxPolicy φ θ) η l s' :=
    fun l hl1 hlH s' ↦ M.softmaxPolicy_add_smul_eq_npgStep φ (hStep l hl1 hlH)
      (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hl1 hlH (hOracle l hl1 hlH)) s'
  rw [M.linearNormalizer_eq_npgNormalizer η
      (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hh1 hhH (hOracle h hh1 hhH)) s,
    M.value_congr heq hh1 s]
  exact M.improvement_lower_bound (fullSupportPolicy_softmaxPolicy φ θ M.horizon) hη hh1 hhH s

/-- Global $\mathcal{O}((H - h + 1)^2 / T)$ sublinear convergence of constant-stepsize Q-NPG in
linear MDPs under an exact population-projection oracle with a full-support projection
distribution and zero parameter initialization $\theta_0^h = 0$. -/
theorem qNpg_linear_convergence [Nonempty A] (hR : HasUnitRewards M)
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B) {η : ℝ}
    (hη : 0 < η) {v : PMF (S × A)} (hv : FullSupportProj v)
    {θ w : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ∀ h, 1 ≤ h → h ≤ M.horizon → θ 0 h = 0)
    (hStep : ∀ t h, 1 ≤ h → h ≤ M.horizon → θ (t + 1) h = θ t h + η • w t h)
    (hOracle : ∀ t h, 1 ≤ h → h ≤ M.horizon →
      M.IsExactProjMinimizer φ (softmaxPolicy φ (θ t)) v h (w t h))
    (πStar : NonstationaryPolicy S A) {T : ℕ} (hT : 1 ≤ T) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    M.value πStar h s - M.value (softmaxPolicy φ (θ T)) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) / (η * (T : ℝ)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) := by
  refine M.npg_global_convergence_of_congr (πSeq := fun t ↦ softmaxPolicy φ (θ t)) hR hη
    (fun j hj1 hjH s' ↦ softmaxPolicy_eq_uniformPolicy_of_zero φ (hθ₀ j hj1 hjH) s')
    (fun t j hj1 hjH s' ↦ M.softmaxPolicy_add_smul_eq_npgStep φ (hStep t j hj1 hjH)
      (M.inner_eq_qValue_of_isExactProjMinimizer hLin hv hj1 hjH (hOracle t j hj1 hjH)) s')
    πStar hT hh1 hhH s

/-- Global optimality-gap convergence of constant-stepsize linear Q-NPG with respect to the
optimal value function `M.optValue`. -/
theorem qNpg_linear_convergence_optValue [Nonempty A] (hR : HasUnitRewards M)
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B) {η : ℝ}
    (hη : 0 < η) {v : PMF (S × A)} (hv : FullSupportProj v)
    {θ w : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ∀ h, 1 ≤ h → h ≤ M.horizon → θ 0 h = 0)
    (hStep : ∀ t h, 1 ≤ h → h ≤ M.horizon → θ (t + 1) h = θ t h + η • w t h)
    (hOracle : ∀ t h, 1 ≤ h → h ≤ M.horizon →
      M.IsExactProjMinimizer φ (softmaxPolicy φ (θ t)) v h (w t h))
    {T : ℕ} (hT : 1 ≤ T) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.optValue h s - M.value (softmaxPolicy φ (θ T)) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) / (η * (T : ℝ)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) := by
  rw [← IsOptimalPolicy.value_eq_optValue M M.isOptimalPolicy_greedyOptimalPolicy hh1 hhH s]
  exact M.qNpg_linear_convergence hR hLin hη hv hθ₀ hStep hOracle M.greedyOptimalPolicy hT hh1
    hhH s

/-- Existence of exact-oracle Q-NPG parameter and weight trajectories `(θ, w)` starting from
`θ 0 = 0` for any linear MDP `M.IsLinearMDP d φ B`, step size `η`, and distribution `v`. -/
theorem exists_qNpg_oracle_trajectory [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hLin : M.IsLinearMDP d φ B) (η : ℝ)
    (v : PMF (S × A)) :
    ∃ θ w : ℕ → ℕ → EuclideanSpace ℝ (Fin d),
      (∀ h, 1 ≤ h → h ≤ M.horizon → θ 0 h = 0) ∧
      (∀ t h, 1 ≤ h → h ≤ M.horizon → θ (t + 1) h = θ t h + η • w t h) ∧
      (∀ t h, 1 ≤ h → h ≤ M.horizon →
        M.IsExactProjMinimizer φ (softmaxPolicy φ (θ t)) v h (w t h)) := by
  classical
  let pickW : (ℕ → EuclideanSpace ℝ (Fin d)) → ℕ → EuclideanSpace ℝ (Fin d) := fun θCur h ↦
    if hh : 1 ≤ h ∧ h ≤ M.horizon then
      (M.exists_isExactProjMinimizer hLin (softmaxPolicy φ θCur) v hh.1 hh.2).choose
    else 0
  let θSeq : ℕ → ℕ → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ ↦ 0) (fun _ θCur h ↦ θCur h + η • pickW θCur h)
  refine ⟨θSeq, fun t ↦ pickW (θSeq t), fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun t h hh1 hhH ↦ ?_⟩
  simp only [pickW, hh1, hhH, and_self, ↓reduceDIte]
  exact (M.exists_isExactProjMinimizer hLin (softmaxPolicy φ (θSeq t)) v hh1 hhH).choose_spec

end QNPGAnalysis

/-! ### Concrete Low-Dimensional Linear MDP Witness (`d = 2 < |S × A| = 4`) -/

section ConcreteLowRankWitness

/-- Bernoulli probability mass function on `Bool` assigning probability `q` to `true` and `1 - q`
to `false` for `q ∈ [0, 1]`. -/
private def bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.2 hq1), add_sub_cancel, ENNReal.ofReal_one])

private lemma toReal_bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (bernoulliBoolPMF q hq0 hq1 b).toReal = if b then q else 1 - q := by
  dsimp only [bernoulliBoolPMF]
  rw [PMF.ofFintype_apply]
  cases b
  · simp [ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]
  · simp [ENNReal.toReal_ofReal hq0]

/-- State-and-action dependent convex weight $p(s, a) \in \{1, 0, 3/4, 1/4\}$ for the low-rank
`Bool × Bool` linear MDP witness. -/
private def lowRankProb : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, false => 3 / 4
  | true, true => 1 / 4

private lemma lowRankProb_mem_Icc (s a : Bool) : lowRankProb s a ∈ Set.Icc 0 1 := by
  cases s <;> cases a <;> simp [lowRankProb] <;> norm_num

/-- Two-dimensional feature map $\phi : \mathrm{Bool} \times \mathrm{Bool} \to \mathbb{R}^2$
with $d = 2 < |\mathrm{Bool} \times \mathrm{Bool}| = 4$ and four distinct state-action feature
vectors. -/
def lowRankLinearFeature (s a : Bool) : EuclideanSpace ℝ (Fin 2) :=
  lowRankProb s a • EuclideanSpace.single (0 : Fin 2) 1 +
    (1 - lowRankProb s a) • EuclideanSpace.single (1 : Fin 2) 1

/-- Concrete two-stage nonstationary low-rank linear MDP on `Bool` states and `Bool` actions
(`|S × A| = 4`, `d = 2`, `H = 2`, `B = 1`) with stochastic nonstationary transitions and
stage-dependent rewards in $[0, 1]$. -/
def lowRankLinearExample : NonstationaryMDP Bool Bool where
  horizon := 2
  transition := fun h s a ↦
    let c : ℝ := if h = 1 then 3 / 4 else 1 / 2
    bernoulliBoolPMF (c * lowRankProb s a + (1 / 4 : ℝ) * (1 - lowRankProb s a))
      (by have hp := lowRankProb_mem_Icc s a; dsimp only [c]; split_ifs <;> linarith [hp.1, hp.2])
      (by have hp := lowRankProb_mem_Icc s a; dsimp only [c]; split_ifs <;> linarith [hp.1, hp.2])
  reward := fun h s a ↦
    (if h = 1 then (1 : ℝ) else 1 / 4) * lowRankProb s a +
      (if h = 1 then (1 / 2 : ℝ) else 3 / 4) * (1 - lowRankProb s a)

/-- `lowRankLinearExample` satisfies `HasUnitRewards`. -/
theorem hasUnitRewards_lowRankLinearExample : HasUnitRewards lowRankLinearExample := by
  rw [hasUnitRewards_iff]
  intro h _ _ s a
  dsimp only [lowRankLinearExample]
  have hp := lowRankProb_mem_Icc s a
  split_ifs <;> constructor <;> linarith [hp.1, hp.2]

/-- Inner-product evaluation helper against `lowRankLinearFeature s a`. -/
private lemma inner_lowRankLinearFeature (s a : Bool) (c₀ c₁ : ℝ) :
    inner ℝ (lowRankLinearFeature s a)
      (c₀ • EuclideanSpace.single (0 : Fin 2) 1 +
        c₁ • EuclideanSpace.single (1 : Fin 2) 1) =
      c₀ * lowRankProb s a + c₁ * (1 - lowRankProb s a) := by
  dsimp only [lowRankLinearFeature]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.isValue]
  norm_num

/-- Norm-squared evaluation helper in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_sq_two_single (c₀ c₁ : ℝ) :
    ‖c₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      c₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- `lowRankLinearExample` is a genuine low-dimensional linear MDP with $d = 2 < 4 =
|\mathrm{Bool} \times \mathrm{Bool}|$ and feature norm bound $B = 1$. -/
theorem isLinearMDP_lowRankLinearExample :
    lowRankLinearExample.IsLinearMDP 2 lowRankLinearFeature 1 := by
  rw [lowRankLinearExample.isLinearMDP_iff]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  refine ⟨zero_lt_one, fun s a ↦ ?_, fun h _ _ ↦ ?_⟩
  · have hp := lowRankProb_mem_Icc s a
    have hsq : ‖lowRankLinearFeature s a‖ ^ 2 ≤ 1 ^ 2 := by
      dsimp only [lowRankLinearFeature]
      rw [norm_sq_two_single]
      nlinarith [hp.1, hp.2]
    exact le_of_sq_le_sq hsq zero_le_one
  · let c : ℝ := if h = 1 then 3 / 4 else 1 / 2
    let d₀ : ℝ := if h = 1 then 1 else 1 / 4
    let d₁ : ℝ := if h = 1 then 1 / 2 else 3 / 4
    let ω : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
      if b then c • e₀ + (1 / 4 : ℝ) • e₁ else (1 - c) • e₀ + (3 / 4 : ℝ) • e₁
    let ζ : EuclideanSpace ℝ (Fin 2) := d₀ • e₀ + d₁ • e₁
    refine ⟨ω, ζ, ?_, ?_, ?_, ?_⟩
    · intro s a b
      dsimp only [lowRankLinearExample, ω, e₀, e₁, c]
      rw [toReal_bernoulliBoolPMF]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [inner_lowRankLinearFeature]; ring
      · rw [inner_lowRankLinearFeature]
    · intro s a
      dsimp only [lowRankLinearExample, ζ, e₀, e₁, d₀, d₁]
      rw [inner_lowRankLinearFeature]
    · have hsum : (∑ b : Bool, ω b) = (1 : ℝ) • e₀ + (1 : ℝ) • e₁ := by
        rw [Fintype.sum_bool]
        dsimp only [ω]
        ext i
        fin_cases i
        · simp [e₀, e₁]
        · simp [e₀, e₁]; norm_num
      rw [hsum, ← Real.sqrt_sq (norm_nonneg _), norm_sq_two_single]
      norm_num
    · rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [ζ, e₀, e₁, d₀, d₁]
      rw [norm_sq_two_single]
      split_ifs <;> norm_num

/-- `lowRankLinearFeature` has strictly positive-definite feature covariance under the uniform
projection distribution on `Bool × Bool`. -/
theorem hasPosDefFeatureCov_lowRankLinearFeature :
    HasPosDefFeatureCov lowRankLinearFeature (PMF.uniformFintype (Bool × Bool)) := by
  rw [hasPosDefFeatureCov_iff]
  intro u hu
  have hpos_norm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hpos_norm
  simp only [Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num
  have h00 : inner ℝ u (lowRankLinearFeature false false) = u.ofLp 0 := by
    dsimp only [lowRankLinearFeature, lowRankProb]
    simp [EuclideanSpace.inner_single_right]
  have h01 : inner ℝ u (lowRankLinearFeature false true) = u.ofLp 1 := by
    dsimp only [lowRankLinearFeature, lowRankProb]
    simp [EuclideanSpace.inner_single_right]
  rw [h00, h01]
  have hnn1 : 0 ≤ (inner ℝ u (lowRankLinearFeature true false)) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (inner ℝ u (lowRankLinearFeature true true)) ^ 2 := sq_nonneg _
  have hnorm0 : ‖u.ofLp 0‖ ^ 2 = (u.ofLp 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have hnorm1 : ‖u.ofLp 1‖ ^ 2 = (u.ofLp 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  linarith

/-- Concrete non-vacuity instantiation of `qNpg_linear_convergence` on `lowRankLinearExample`
(`d = 2 < |Bool × Bool| = 4`, `H = 2`): for every step size $\eta > 0$ and iteration count
$T \ge 1$, exact-oracle Q-NPG trajectories `(θ, w)` exist and satisfy the finite-time
suboptimality bound at stage $h = 1$. -/
theorem exists_lowRankLinearExample_qNpg_convergence {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T) :
    ∃ θ w : ℕ → ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ h, 1 ≤ h → h ≤ lowRankLinearExample.horizon → θ 0 h = 0) ∧
      (∀ t h, 1 ≤ h → h ≤ lowRankLinearExample.horizon → θ (t + 1) h = θ t h + η • w t h) ∧
      (∀ t h, 1 ≤ h → h ≤ lowRankLinearExample.horizon →
        lowRankLinearExample.IsExactProjMinimizer lowRankLinearFeature
          (softmaxPolicy lowRankLinearFeature (θ t)) (PMF.uniformFintype (Bool × Bool)) h
          (w t h)) ∧
      ∀ (πStar : NonstationaryPolicy Bool Bool) (s : Bool),
        lowRankLinearExample.value πStar 1 s -
            lowRankLinearExample.value (softmaxPolicy lowRankLinearFeature (θ T)) 1 s ≤
          ((lowRankLinearExample.horizon : ℝ) - ((1 : ℕ) : ℝ) + 1) *
              Real.log (Fintype.card Bool) / (η * (T : ℝ)) +
            ((lowRankLinearExample.horizon : ℝ) - ((1 : ℕ) : ℝ) + 1) ^ 2 / (T : ℝ) := by
  obtain ⟨θ, w, hθ₀, hStep, hOracle⟩ := lowRankLinearExample.exists_qNpg_oracle_trajectory
    isLinearMDP_lowRankLinearExample η (PMF.uniformFintype (Bool × Bool))
  refine ⟨θ, w, hθ₀, hStep, hOracle, fun πStar s ↦ ?_⟩
  exact lowRankLinearExample.qNpg_linear_convergence hasUnitRewards_lowRankLinearExample
    isLinearMDP_lowRankLinearExample hη (fullSupportProj_uniformFintype Bool Bool) hθ₀ hStep
    hOracle πStar hT le_rfl (by decide) s

end ConcreteLowRankWitness

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
