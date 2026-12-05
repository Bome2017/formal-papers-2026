module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04638.MirrorAndReadout

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Performance Difference, Policy Lipschitzness, and Replay Window Local Drift

Formalizes the performance difference lemma and Appendix F (Appendices F.1 and F.3) of Peng,
Gordon, and Brantley (`arXiv:2610.04638v1`):

- Performance difference lemma (Lemma F.1, Eq. (6)).
- Uniform boundedness of `randPolicyValue`, `randPolicyQValue`, and `randPolicyAdvantage` under
  `|r s a| ≤ Rmax`, and policy $\ell_1$-Lipschitz continuity (Lemma F.3).
- Local advantage drift (Corollary F.4) and recent-window advantage tracking (Lemma F.5) via
  convex-combination stability and a mean-value telescoping bound for $\sum_{t=2}^T t^{\zeta - 1}$.

## Main declarations

- `Papers.«arxiv-2610.04638».policyReturn_sub_eq_expectation_advantage`.
- `Papers.«arxiv-2610.04638».abs_randPolicyValue_le`,
  `Papers.«arxiv-2610.04638».abs_randPolicyQValue_le`,
  `Papers.«arxiv-2610.04638».abs_randPolicyAdvantage_le`.
- `Papers.«arxiv-2610.04638».norm_randPolicyValue_sub_le`,
  `Papers.«arxiv-2610.04638».norm_randPolicyAdvantage_sub_le`,
  `Papers.«arxiv-2610.04638».norm_advantage_succ_sub_le`.
- `Papers.«arxiv-2610.04638».sum_rpow_le_rpow_div`,
  `Papers.«arxiv-2610.04638».abs_sub_replayBayesTarget_le_max`,
  `Papers.«arxiv-2610.04638».abs_sub_densityWeightedWindowScore_le_max`,
  `Papers.«arxiv-2610.04638».norm_advantage_sub_of_mem_windowSet`,
  `Papers.«arxiv-2610.04638».norm_advantage_sub_replayBayesTarget_le`,
  `Papers.«arxiv-2610.04638».avg_norm_advantage_sub_replayBayesTarget_le`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Lemma F.1 and Eq. (6) (Appendix F.1): `policyReturn_sub_eq_expectation_advantage`.
- Lemma F.3 (Appendix F.3): `norm_randPolicyValue_sub_le`, `norm_randPolicyAdvantage_sub_le`.
- Corollary F.4 (Appendix F.3): `norm_advantage_succ_sub_le`.
- Lemma F.5 (Appendix F.3): `norm_advantage_sub_of_mem_windowSet`,
  `norm_advantage_sub_replayBayesTarget_le`, `avg_norm_advantage_sub_replayBayesTarget_le`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2610_04638

private lemma nonempty_of_pmf {α : Type*} (p : PMF α) : Nonempty α :=
  let ⟨a, _⟩ := p.support_nonempty
  ⟨a⟩

private lemma sum_Ico_succ_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    abel

section PerformanceDifferenceAndLipschitz

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Performance difference lemma (Lemma F.1, Eq. (6)):
$J(\pi^\star) - J(\pi) = \frac{1}{1 - \gamma} \mathbb{E}_{s \sim d^{\pi^\star}}
[\langle \pi^\star(\cdot \mid s) - \pi(\cdot \mid s), A^\pi(s, \cdot) \rangle]$. -/
theorem policyReturn_sub_eq_expectation_advantage {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ₀ : PMF S) (π πStar : S → PMF A) :
    policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ π =
      (1 - γ)⁻¹ * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
        ∑ a : A, ((πStar s a).toReal - (π s a).toReal) *
          randPolicyAdvantage P r hγ₀ hγ₁ π s a := by
  rw [policyReturn_def, policyReturn_def, ← Finset.sum_sub_distrib]
  have hlhs : ∑ s : S, ((ρ₀ s).toReal * randPolicyValue P r hγ₀ hγ₁ πStar s -
      (ρ₀ s).toReal * randPolicyValue P r hγ₀ hγ₁ π s) =
      ∑ s : S, (ρ₀ s).toReal *
        (randPolicyValue P r hγ₀ hγ₁ πStar s - randPolicyValue P r hγ₀ hγ₁ π s) :=
    Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hlhs, sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateDist_apply]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, sum_randPolicyAdvantage_eq_zero, sub_zero]

/-- Uniform reward bound `|r s a| ≤ Rmax` implies `|V^π(s)| ≤ Rmax / (1 - γ)`. -/
theorem abs_randPolicyValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (π : S → PMF A) (s : S) :
    |randPolicyValue P r hγ₀ hγ₁ π s| ≤ Rmax / (1 - γ) := by
  obtain ⟨a₀⟩ := nonempty_of_pmf (π s)
  have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s a₀)).trans (hRmax s a₀)
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  set c : ℝ := Rmax / (1 - γ)
  have hc : Rmax + γ * c = c := by
    dsimp [c]
    field_simp [hpos.ne']
    ring
  have hupper : randPolicyValue P r hγ₀ hγ₁ π ≤ Function.const S c := by
    refine randPolicyValue_le_of_randPolicyBellmanOp_le P r hγ₀ hγ₁ π fun s' ↦ ?_
    rw [randPolicyBellmanOp_apply, Function.const_apply]
    calc
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S c) s' a
        = ∑ a : A, (π s' a).toReal * (r s' a + γ * c) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [bellmanActionVal_def, Function.const_apply, ← Finset.sum_mul,
              PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (π s' a).toReal * (Rmax + γ * c) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (add_le_add ((le_abs_self _).trans (hRmax s' a)) le_rfl) ENNReal.toReal_nonneg
      _ = Rmax + γ * c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = c := hc
  have hlower : Function.const S (-c) ≤ randPolicyValue P r hγ₀ hγ₁ π := by
    refine le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁ π fun s' ↦ ?_
    rw [randPolicyBellmanOp_apply, Function.const_apply]
    calc
      -c = -Rmax + γ * (-c) := by linarith [hc]
      _ = ∑ a : A, (π s' a).toReal * (-Rmax + γ * (-c)) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (π s' a).toReal * (r s' a + γ * (-c)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (add_le_add (neg_le_of_abs_le (hRmax s' a)) le_rfl) ENNReal.toReal_nonneg
      _ = ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (Function.const S (-c)) s' a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [bellmanActionVal_def, Function.const_apply, ← Finset.sum_mul,
              PMF.sum_toReal_eq_one, one_mul]
  exact abs_le.mpr ⟨hlower s, hupper s⟩

/-- Uniform reward bound `|r s a| ≤ Rmax` implies `|Q^π(s, a)| ≤ Rmax / (1 - γ)`. -/
theorem abs_randPolicyQValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (π : S → PMF A) (s : S) (a : A) :
    |randPolicyQValue P r hγ₀ hγ₁ π (s, a)| ≤ Rmax / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hc : Rmax + γ * (Rmax / (1 - γ)) = Rmax / (1 - γ) := by
    field_simp [hpos.ne']
    ring
  rw [randPolicyQValue_eq_bellmanActionVal, bellmanActionVal_def]
  calc
    |r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'|
      ≤ |r s a| + |γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'| :=
          abs_add_le _ _
    _ = |r s a| + γ * |∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'| := by
          rw [abs_mul, abs_of_nonneg hγ₀]
    _ ≤ Rmax + γ * ∑ s' : S, |(P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s'| :=
          add_le_add (hRmax s a) (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ₀)
    _ ≤ Rmax + γ * ∑ s' : S, (P s a s').toReal * (Rmax / (1 - γ)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ ?_)
            hγ₀)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_randPolicyValue_le P r hγ₀ hγ₁ hRmax π s')
            ENNReal.toReal_nonneg
    _ = Rmax + γ * (Rmax / (1 - γ)) := by
          simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = Rmax / (1 - γ) := hc

/-- Uniform reward bound `|r s a| ≤ Rmax` implies `|A^π(s, a)| ≤ 2 * Rmax / (1 - γ)`. -/
theorem abs_randPolicyAdvantage_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (π : S → PMF A) (s : S) (a : A) :
    |randPolicyAdvantage P r hγ₀ hγ₁ π s a| ≤ 2 * Rmax / (1 - γ) := by
  rw [randPolicyAdvantage_apply]
  calc
    |randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyValue P r hγ₀ hγ₁ π s|
      ≤ |randPolicyQValue P r hγ₀ hγ₁ π (s, a)| + |randPolicyValue P r hγ₀ hγ₁ π s| :=
          abs_sub _ _
    _ ≤ Rmax / (1 - γ) + Rmax / (1 - γ) :=
          add_le_add (abs_randPolicyQValue_le P r hγ₀ hγ₁ hRmax π s a)
            (abs_randPolicyValue_le P r hγ₀ hγ₁ hRmax π s)
    _ = 2 * Rmax / (1 - γ) := by ring

/-- Lemma F.3 (value part):
$\|V^\pi - V^{\pi'}\|_\infty \le \frac{R_{\max}}{(1-\gamma)^2}
\sup_s \|\pi(\cdot \mid s) - \pi'(\cdot \mid s)\|_1$. -/
theorem norm_randPolicyValue_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (π π' : S → PMF A) :
    ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ ≤
      Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hzero : randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π' = 0 :=
      Subsingleton.elim _ _
    have hsup0 : supPolicyL1Dist π π' = 0 := by
      rw [supPolicyL1Dist_def]
      exact norm_eq_zero.mpr (Subsingleton.elim _ _)
    rw [hzero, norm_zero, hsup0, mul_zero]
  · obtain ⟨a₀⟩ := nonempty_of_pmf (π s₀)
    have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s₀ a₀)).trans (hRmax s₀ a₀)
    have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hpt : ∀ s : S,
        |randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ π' s| ≤
          Rmax / (1 - γ) * supPolicyL1Dist π π' +
            γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
      intro s
      have hsplit : randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ π' s =
          (∑ a : A, ((π s a).toReal - (π' s a).toReal) *
            randPolicyQValue P r hγ₀ hγ₁ π' (s, a)) +
          ∑ a : A, (π s a).toReal *
            (randPolicyQValue P r hγ₀ hγ₁ π (s, a) -
              randPolicyQValue P r hγ₀ hγ₁ π' (s, a)) := by
        rw [← sum_randPolicyQValue_eq_randPolicyValue P r hγ₀ hγ₁ π s,
          ← sum_randPolicyQValue_eq_randPolicyValue P r hγ₀ hγ₁ π' s]
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      have hQdiff : ∀ a : A,
          |randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyQValue P r hγ₀ hγ₁ π' (s, a)| ≤
            γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
        intro a
        rw [randPolicyQValue_eq_bellmanActionVal, randPolicyQValue_eq_bellmanActionVal,
          bellmanActionVal_def, bellmanActionVal_def]
        have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' -
            (r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π' s') =
            γ * ∑ s' : S, (P s a s').toReal *
              (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s') := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hsub, abs_mul, abs_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left ?_ hγ₀
        calc
          |∑ s' : S, (P s a s').toReal *
              (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s')|
            ≤ ∑ s' : S, |(P s a s').toReal *
                (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s')| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s' : S, (P s a s').toReal *
                ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
                refine Finset.sum_le_sum fun s' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have hn := norm_le_pi_norm
                  (randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π') s'
                rw [Pi.sub_apply, Real.norm_eq_abs] at hn
                exact mul_le_mul_of_nonneg_left hn ENNReal.toReal_nonneg
          _ = ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hterm1 : |∑ a : A, ((π s a).toReal - (π' s a).toReal) *
          randPolicyQValue P r hγ₀ hγ₁ π' (s, a)| ≤
          Rmax / (1 - γ) * supPolicyL1Dist π π' := by
        calc
          |∑ a : A, ((π s a).toReal - (π' s a).toReal) *
              randPolicyQValue P r hγ₀ hγ₁ π' (s, a)|
            ≤ ∑ a : A, |((π s a).toReal - (π' s a).toReal) *
                randPolicyQValue P r hγ₀ hγ₁ π' (s, a)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : A, |(π s a).toReal - (π' s a).toReal| * (Rmax / (1 - γ)) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (abs_randPolicyQValue_le P r hγ₀ hγ₁ hRmax π' s a) (abs_nonneg _)
          _ = policyL1Dist π π' s * (Rmax / (1 - γ)) := by
                rw [← Finset.sum_mul, policyL1Dist_def]
          _ ≤ supPolicyL1Dist π π' * (Rmax / (1 - γ)) :=
                mul_le_mul_of_nonneg_right (policyL1Dist_le_supPolicyL1Dist π π' s)
                  (div_nonneg hRmax₀ hpos.le)
          _ = Rmax / (1 - γ) * supPolicyL1Dist π π' := by ring
      have hterm2 : |∑ a : A, (π s a).toReal *
          (randPolicyQValue P r hγ₀ hγ₁ π (s, a) -
            randPolicyQValue P r hγ₀ hγ₁ π' (s, a))| ≤
          γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
        calc
          |∑ a : A, (π s a).toReal *
              (randPolicyQValue P r hγ₀ hγ₁ π (s, a) -
                randPolicyQValue P r hγ₀ hγ₁ π' (s, a))|
            ≤ ∑ a : A, |(π s a).toReal *
                (randPolicyQValue P r hγ₀ hγ₁ π (s, a) -
                  randPolicyQValue P r hγ₀ hγ₁ π' (s, a))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : A, (π s a).toReal *
                (γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (hQdiff a) ENNReal.toReal_nonneg
          _ = γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hrhs_nn : 0 ≤ Rmax / (1 - γ) * supPolicyL1Dist π π' +
        γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ :=
      add_nonneg (mul_nonneg (div_nonneg hRmax₀ hpos.le) (supPolicyL1Dist_nonneg π π'))
        (mul_nonneg hγ₀ (norm_nonneg _))
    have hnorm : ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ ≤
        Rmax / (1 - γ) * supPolicyL1Dist π π' +
          γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
      refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hpt s
    have hmul : (1 - γ) * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ ≤
        Rmax / (1 - γ) * supPolicyL1Dist π π' := by linarith
    calc
      ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖
        ≤ (Rmax / (1 - γ) * supPolicyL1Dist π π') / (1 - γ) :=
            (le_div_iff₀' hpos).mpr hmul
      _ = Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' := by
            field_simp [hpos.ne']

/-- Lemma F.3 (advantage part):
$\|A^\pi - A^{\pi'}\|_\infty \le \frac{(1+\gamma) R_{\max}}{(1-\gamma)^2}
\sup_s \|\pi(\cdot \mid s) - \pi'(\cdot \mid s)\|_1$. -/
theorem norm_randPolicyAdvantage_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (π π' : S → PMF A) :
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ π sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ π' sa.1 sa.2)‖ ≤
      (1 + γ) * Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hzero : (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ π sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ π' sa.1 sa.2) = 0 :=
      Subsingleton.elim _ _
    have hsup0 : supPolicyL1Dist π π' = 0 := by
      rw [supPolicyL1Dist_def]
      exact norm_eq_zero.mpr (Subsingleton.elim _ _)
    rw [hzero, norm_zero, hsup0, mul_zero]
  · obtain ⟨a₀⟩ := nonempty_of_pmf (π s₀)
    have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s₀ a₀)).trans (hRmax s₀ a₀)
    have hV := norm_randPolicyValue_sub_le P r hγ₀ hγ₁ hRmax π π'
    have hpt : ∀ sa : S × A,
        |randPolicyAdvantage P r hγ₀ hγ₁ π sa.1 sa.2 -
          randPolicyAdvantage P r hγ₀ hγ₁ π' sa.1 sa.2| ≤
          (1 + γ) * Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' := by
      intro ⟨s, a⟩
      have hQdiff :
          |randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyQValue P r hγ₀ hγ₁ π' (s, a)| ≤
            γ * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
        rw [randPolicyQValue_eq_bellmanActionVal, randPolicyQValue_eq_bellmanActionVal,
          bellmanActionVal_def, bellmanActionVal_def]
        have hsub : r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π s' -
            (r s a + γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ π' s') =
            γ * ∑ s' : S, (P s a s').toReal *
              (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s') := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hsub, abs_mul, abs_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left ?_ hγ₀
        calc
          |∑ s' : S, (P s a s').toReal *
              (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s')|
            ≤ ∑ s' : S, |(P s a s').toReal *
                (randPolicyValue P r hγ₀ hγ₁ π s' - randPolicyValue P r hγ₀ hγ₁ π' s')| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s' : S, (P s a s').toReal *
                ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
                refine Finset.sum_le_sum fun s' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have hn := norm_le_pi_norm
                  (randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π') s'
                rw [Pi.sub_apply, Real.norm_eq_abs] at hn
                exact mul_le_mul_of_nonneg_left hn ENNReal.toReal_nonneg
          _ = ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hVdiff : |randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ π' s| ≤
          ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
        have hn := norm_le_pi_norm
          (randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π') s
        rwa [Pi.sub_apply, Real.norm_eq_abs] at hn
      have hsplit : randPolicyAdvantage P r hγ₀ hγ₁ π s a -
          randPolicyAdvantage P r hγ₀ hγ₁ π' s a =
          (randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyQValue P r hγ₀ hγ₁ π' (s, a)) -
            (randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ π' s) := by
        simp only [randPolicyAdvantage_apply]
        ring
      calc
        |randPolicyAdvantage P r hγ₀ hγ₁ π s a - randPolicyAdvantage P r hγ₀ hγ₁ π' s a|
          ≤ |randPolicyQValue P r hγ₀ hγ₁ π (s, a) - randPolicyQValue P r hγ₀ hγ₁ π' (s, a)| +
              |randPolicyValue P r hγ₀ hγ₁ π s - randPolicyValue P r hγ₀ hγ₁ π' s| := by
              rw [hsplit]
              exact abs_sub _ _
        _ ≤ (1 + γ) * ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ π'‖ := by
              linarith
        _ ≤ (1 + γ) * (Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π') :=
              mul_le_mul_of_nonneg_left hV (by linarith)
        _ = (1 + γ) * Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' := by ring
    have hrhs_nn : 0 ≤ (1 + γ) * Rmax / (1 - γ) ^ 2 * supPolicyL1Dist π π' :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) hRmax₀) (sq_nonneg _))
        (supPolicyL1Dist_nonneg π π')
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun sa ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hpt sa

/-- Corollary F.4: under `PathStability πs Cpi`,
$\|A_{k+1} - A_k\|_\infty \le L_A / k$ for every $k \ge 1$. -/
theorem norm_advantage_succ_sub_le [Nonempty S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Rmax Cpi : ℝ} (hRmax : ∀ s a, |r s a| ≤ Rmax) {πs : ℕ → S → PMF A}
    (hstab : PathStability πs Cpi) {k : ℕ} (hk : 1 ≤ k) :
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs (k + 1)) sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)‖ ≤
      advDriftConst γ Rmax Cpi / (k : ℝ) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := nonempty_of_pmf (πs k s₀)
  have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s₀ a₀)).trans (hRmax s₀ a₀)
  have hcoeff_nn : 0 ≤ (1 + γ) * Rmax / (1 - γ) ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) hRmax₀) (sq_nonneg _)
  have hL := norm_randPolicyAdvantage_sub_le P r hγ₀ hγ₁ hRmax (πs (k + 1)) (πs k)
  have hstep := (pathStability_iff πs Cpi).mp hstab |>.2 k hk
  calc
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs (k + 1)) sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)‖
      ≤ (1 + γ) * Rmax / (1 - γ) ^ 2 * supPolicyL1Dist (πs (k + 1)) (πs k) := hL
    _ ≤ (1 + γ) * Rmax / (1 - γ) ^ 2 * (Cpi / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep hcoeff_nn
    _ = advDriftConst γ Rmax Cpi / (k : ℝ) := by
        rw [advDriftConst_def]
        ring

end PerformanceDifferenceAndLipschitz

section WindowTrackingAndTelescoping

/-- Mean-value telescoping inequality: for $p \in (0, 1]$ and $T \ge 2$,
$\sum_{t=2}^T t^{p - 1} \le T^p / p$. -/
theorem sum_rpow_le_rpow_div {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, (t : ℝ) ^ (p - 1) ≤ (T : ℝ) ^ p / p := by
  have hstep : ∀ t : ℕ, 2 ≤ t →
      (t : ℝ) ^ (p - 1) ≤ ((t : ℝ) ^ p - ((t - 1 : ℕ) : ℝ) ^ p) / p := by
    intro t ht
    let a : ℝ := ((t - 1 : ℕ) : ℝ)
    let b : ℝ := (t : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
    have hab : a < b := Nat.cast_lt.mpr (by omega)
    let f : ℝ → ℝ := fun x ↦ x ^ p / p
    let f' : ℝ → ℝ := fun x ↦ x ^ (p - 1)
    have hcont : ContinuousOn f (Set.Icc a b) := by
      refine ContinuousOn.div_const ?_ p
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha_pos.trans_le hx.1).ne'
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := by
      intro x hx
      have hx_ne : x ≠ 0 := (ha_pos.trans hx.1).ne'
      have hdr := (Real.hasDerivAt_rpow_const (Or.inl hx_ne) (p := p)).div_const p
      have hsimp : p * x ^ (p - 1) / p = x ^ (p - 1) := by
        field_simp [hp₀.ne']
      rwa [hsimp] at hdr
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hab hcont hderiv
    have hmono : b ^ (p - 1) ≤ c ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc_mem.1) hc_mem.2.le (by linarith)
    have hba : b - a = 1 := by
      dsimp [a, b]
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      ring
    dsimp [f, f'] at hc_eq
    rw [hba, div_one, ← sub_div] at hc_eq
    exact hmono.trans_eq hc_eq
  have hsum_le : ∑ t ∈ Finset.Icc 2 T, (t : ℝ) ^ (p - 1) ≤
      ∑ t ∈ Finset.Icc 2 T, ((t : ℝ) ^ p - ((t - 1 : ℕ) : ℝ) ^ p) / p :=
    Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1
  have htele : ∑ t ∈ Finset.Icc 2 T, ((t : ℝ) ^ p - ((t - 1 : ℕ) : ℝ) ^ p) / p =
      ((T : ℝ) ^ p - 1) / p := by
    rw [← Finset.sum_div]
    have hsub : ∑ t ∈ Finset.Icc 2 T, ((t : ℝ) ^ p - ((t - 1 : ℕ) : ℝ) ^ p) =
        (T : ℝ) ^ p - 1 := by
      have hIco : Finset.Icc 2 T = (Finset.Ico 1 T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h2, hle⟩
          refine ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨h1, hlt⟩, rfl⟩
          omega
      rw [hIco, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hsum_ico := sum_Ico_succ_sub (fun n : ℕ ↦ (n : ℝ) ^ p) (by omega : 1 ≤ T)
      simpa [Nat.cast_one, Real.one_rpow] using hsum_ico
    rw [hsub]
  have hle_top : ((T : ℝ) ^ p - 1) / p ≤ (T : ℝ) ^ p / p :=
    div_le_div_of_nonneg_right (by linarith) hp₀.le
  exact hsum_le.trans (htele.le.trans hle_top)

private lemma abs_sub_convexComb_le {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hw_nn : ∀ i ∈ I, 0 ≤ w i) (hw_pos : 0 < ∑ i ∈ I, w i) (y : ℝ) (x : ι → ℝ) {M : ℝ}
    (hM : ∀ i ∈ I, |y - x i| ≤ M) :
    |y - (∑ i ∈ I, w i * x i) / (∑ i ∈ I, w i)| ≤ M := by
  set W := ∑ i ∈ I, w i
  have hdiff : y - (∑ i ∈ I, w i * x i) / W = (∑ i ∈ I, w i * (y - x i)) / W := by
    have hnum : ∑ i ∈ I, w i * (y - x i) = y * W - ∑ i ∈ I, w i * x i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [mul_comm y W]
    rw [hnum, sub_div, mul_div_cancel_right₀ y hw_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
  calc
    |∑ i ∈ I, w i * (y - x i)|
      ≤ ∑ i ∈ I, |w i * (y - x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, w i * M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nn i hi)]
          exact mul_le_mul_of_nonneg_left (hM i hi) (hw_nn i hi)
    _ = M * W := by rw [← Finset.sum_mul, mul_comm]

private lemma abs_sub_unifAvg_le {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (y : ℝ) (x : ι → ℝ)
    {M : ℝ} (hM : ∀ i ∈ I, |y - x i| ≤ M) :
    |y - (I.card : ℝ)⁻¹ * ∑ i ∈ I, x i| ≤ M := by
  have hcard : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  have h := abs_sub_convexComb_le I (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (by simpa using hcard) y x hM
  simpa [div_eq_inv_mul, mul_comm] using h

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Convex-combination stability for `replayBayesTarget`: if every policy $k \in \mathcal{W}_t$
satisfies $|f(s, a) - A_k(s, a)| \le M$, then $|f(s, a) - Z_t^A(s, a)| \le M$. -/
theorem abs_sub_replayBayesTarget_le_max (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) {ζ : ℝ} (hζ₀ : 0 < ζ)
    (hζ₁ : ζ < 1) {t : ℕ} (ht : 2 ≤ t) (f : S × A → ℝ) (s : S) (a : A) {M : ℝ}
    (hM : ∀ k ∈ windowSet ζ t, |f (s, a) - randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a| ≤ M) :
    |f (s, a) - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)| ≤ M := by
  rw [replayBayesTarget_def]
  dsimp only
  set denom := ∑ k ∈ windowSet ζ t, stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) (s, a)
  by_cases hpos : 0 < denom
  · rw [ite_eq_left hpos]
    exact abs_sub_convexComb_le (windowSet ζ t)
      (fun k ↦ stateActionOccupancy P hγ₀ hγ₁ ρ₀ (πs k) (s, a))
      (fun k _ ↦ stateActionOccupancy_nonneg P hγ₀ hγ₁ ρ₀ (πs k) (s, a)) hpos
      (f (s, a)) (fun k ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) hM
  · simp only [hpos, ↓reduceIte, ← card_windowSet hζ₀ hζ₁ ht]
    exact abs_sub_unifAvg_le (windowSet ζ t) (windowSet_nonempty hζ₀ hζ₁ ht) (f (s, a))
      (fun k ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) hM

/-- Convex-combination stability for `densityWeightedWindowScore`: if every policy
$k \in \mathcal{W}_t$ satisfies $|f(s, a) - A_k(s, a)| \le M$, then
$|f(s, a) - \bar Z_t^W(s, a)| \le M$. -/
theorem abs_sub_densityWeightedWindowScore_le_max (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) (πs : ℕ → S → PMF A) {ζ : ℝ} (hζ₀ : 0 < ζ)
    (hζ₁ : ζ < 1) {t : ℕ} (ht : 2 ≤ t) (f : S × A → ℝ) (s : S) (a : A) {M : ℝ}
    (hM : ∀ k ∈ windowSet ζ t, |f (s, a) - randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a| ≤ M) :
    |f (s, a) - densityWeightedWindowScore P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)| ≤ M := by
  rw [densityWeightedWindowScore_def]
  dsimp only
  set denom := ∑ k ∈ windowSet ζ t, stateDist P hγ₀ hγ₁ ρ₀ (πs k) s
  by_cases hpos : 0 < denom
  · rw [ite_eq_left hpos]
    exact abs_sub_convexComb_le (windowSet ζ t)
      (fun k ↦ stateDist P hγ₀ hγ₁ ρ₀ (πs k) s)
      (fun k _ ↦ stateDist_nonneg P hγ₀ hγ₁ ρ₀ (πs k) s) hpos
      (f (s, a)) (fun k ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) hM
  · simp only [hpos, ↓reduceIte, ← card_windowSet hζ₀ hζ₁ ht]
    exact abs_sub_unifAvg_le (windowSet ζ t) (windowSet_nonempty hζ₀ hζ₁ ht) (f (s, a))
      (fun k ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) s a) hM

/-- Helper bound for Corollary F.12 and Lemma F.5: for every $k \in \mathcal{W}_t$,
$\|A_t - A_k\|_\infty \le C_{\mathrm{loc}} t^{\zeta - 1}$. -/
theorem norm_advantage_sub_of_mem_windowSet [Nonempty S] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Rmax Cpi ζ : ℝ} (hRmax : ∀ s a, |r s a| ≤ Rmax)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {πs : ℕ → S → PMF A} (hstab : PathStability πs Cpi)
    {t k : ℕ} (ht : 2 ≤ t) (hk : k ∈ windowSet ζ t) :
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)‖ ≤
      locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := nonempty_of_pmf (πs k s₀)
  have hRmax₀ : 0 ≤ Rmax := (abs_nonneg (r s₀ a₀)).trans (hRmax s₀ a₀)
  have hCpi : 0 < Cpi := ((pathStability_iff πs Cpi).mp hstab).1
  have hLA_nn : 0 ≤ advDriftConst γ Rmax Cpi := by
    rw [advDriftConst_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hRmax₀) hCpi.le) (sq_nonneg _)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h2t : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h2pow : (t : ℝ) ^ (ζ - 1) ≤ (2 : ℝ) ^ (ζ - 1) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h2t (by linarith)
  have hpow_lt : (2 : ℝ) ^ (ζ - 1) < 1 := by
    simpa [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : ζ - 1 < 0)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (ζ - 1) := sub_pos.mpr hpow_lt
  have hmem := mem_windowSet.mp hk
  have hk_ge_one : 1 ≤ k := one_le_of_mem_windowSet hζ₀ hζ₁ ht hk
  have hk_lt : k < t := hmem.2
  have hw_le_rpow : (windowLen ζ t : ℝ) ≤ (t : ℝ) ^ ζ := windowLen_cast_le_rpow hζ₀ ht
  have hw_le_pred : windowLen ζ t ≤ t - 1 := windowLen_le_pred hζ₀ hζ₁ ht
  have hmul_rpow : (t : ℝ) * (t : ℝ) ^ (ζ - 1) = (t : ℝ) ^ ζ := by
    calc
      (t : ℝ) * (t : ℝ) ^ (ζ - 1) = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (ζ - 1) := by
        rw [Real.rpow_one]
      _ = (t : ℝ) ^ ((1 : ℝ) + (ζ - 1)) := (Real.rpow_add ht_pos 1 (ζ - 1)).symm
      _ = (t : ℝ) ^ ζ := by ring_nf
  have hlow_real : (1 - (2 : ℝ) ^ (ζ - 1)) * t ≤ (t - windowLen ζ t : ℕ) := by
    have hsub_cast : ((t - windowLen ζ t : ℕ) : ℝ) = (t : ℝ) - (windowLen ζ t : ℝ) :=
      Nat.cast_sub (hw_le_pred.trans (Nat.sub_le t 1))
    rw [hsub_cast]
    nlinarith [hw_le_rpow, h2pow, hmul_rpow]
  have hlow_pos : (0 : ℝ) < (t - windowLen ζ t : ℕ) :=
    lt_of_lt_of_le (mul_pos hdenom_pos ht_pos) hlow_real
  have htele_diff : (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
      (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2) =
      ∑ j ∈ Finset.Ico k t,
        ((fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs (j + 1)) sa.1 sa.2) -
          (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs j) sa.1 sa.2)) :=
    (sum_Ico_succ_sub
      (fun j ↦ (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs j) sa.1 sa.2)) hk_lt.le).symm
  have hnorm_sum : ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
      (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)‖ ≤
      ∑ j ∈ Finset.Ico k t, advDriftConst γ Rmax Cpi / (j : ℝ) := by
    rw [htele_diff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Ico.mp hj
    exact norm_advantage_succ_sub_le P r hγ₀ hγ₁ hRmax hstab (hk_ge_one.trans hj_mem.1)
  have hinv_le : ∀ j ∈ Finset.Ico k t, (j : ℝ)⁻¹ ≤ ((t - windowLen ζ t : ℕ) : ℝ)⁻¹ := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    have hle_j : t - windowLen ζ t ≤ j := hmem.1.trans hj_mem.1
    exact inv_anti₀ hlow_pos (Nat.cast_le.mpr hle_j)
  have htk_le : ((t - k : ℕ) : ℝ) ≤ (windowLen ζ t : ℝ) := by
    exact_mod_cast (by omega : t - k ≤ windowLen ζ t)
  calc
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
        (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)‖
      ≤ ∑ j ∈ Finset.Ico k t, advDriftConst γ Rmax Cpi / (j : ℝ) := hnorm_sum
    _ ≤ ∑ _j ∈ Finset.Ico k t,
          advDriftConst γ Rmax Cpi / ((t - windowLen ζ t : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hinv_le j hj) hLA_nn
    _ = ((t - k : ℕ) : ℝ) * (advDriftConst γ Rmax Cpi / ((t - windowLen ζ t : ℕ) : ℝ)) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (windowLen ζ t : ℝ) * (advDriftConst γ Rmax Cpi / ((t - windowLen ζ t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right htk_le (div_nonneg hLA_nn hlow_pos.le)
    _ ≤ (t : ℝ) ^ ζ * (advDriftConst γ Rmax Cpi / ((1 - (2 : ℝ) ^ (ζ - 1)) * t)) := by
          refine mul_le_mul hw_le_rpow ?_ (div_nonneg hLA_nn hlow_pos.le) (by positivity)
          exact div_le_div_of_nonneg_left hLA_nn (mul_pos hdenom_pos ht_pos) hlow_real
    _ = locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) := by
          rw [locDriftConst_def, ← hmul_rpow]
          have hden_ne : 1 - (2 : ℝ) ^ (ζ - 1) ≠ 0 := hdenom_pos.ne'
          have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
          field_simp [hden_ne, ht_ne]

/-- Lemma F.5 (pointwise bound):
for every $t \ge 2$, $\|A_t - Z_t^A\|_\infty \le C_{\mathrm{loc}} t^{\zeta - 1}$. -/
theorem norm_advantage_sub_replayBayesTarget_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi ζ : ℝ} (hRmax : ∀ s a, |r s a| ≤ Rmax)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {πs : ℕ → S → PMF A} (hstab : PathStability πs Cpi)
    {t : ℕ} (ht : 2 ≤ t) :
    ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
        replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ ≤
      locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) := by
  have : Nonempty S := nonempty_of_pmf ρ₀
  have hrhs_nn : 0 ≤ locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) :=
    mul_nonneg (locDriftConst_nonneg_of_stability r hγ₀ hζ₁ ρ₀ hRmax hstab) (by positivity)
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine abs_sub_replayBayesTarget_le_max P r hγ₀ hγ₁ ρ₀ πs hζ₀ hζ₁ ht
    (fun sa ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) s a fun k hk ↦ ?_
  have hbound := norm_advantage_sub_of_mem_windowSet P r hγ₀ hγ₁ hRmax hζ₀ hζ₁ hstab ht hk
  have hn := norm_le_pi_norm
    ((fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
      (fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs k) sa.1 sa.2)) (s, a)
  rw [Pi.sub_apply, Real.norm_eq_abs] at hn
  exact hn.trans hbound

/-- Lemma F.5 (averaged bound):
for every $T \ge 2$,
$\frac{2}{T - 1}\sum_{t=2}^T \|A_t - Z_t^A\|_\infty \le
\frac{2 C_{\mathrm{loc}}}{\zeta} \frac{T^\zeta}{T - 1}$. -/
theorem avg_norm_advantage_sub_replayBayesTarget_le (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi ζ : ℝ} (hRmax : ∀ s a, |r s a| ≤ Rmax)
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {πs : ℕ → S → PMF A} (hstab : PathStability πs Cpi)
    {T : ℕ} (hT : 2 ≤ T) :
    (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
        ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
          replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ ≤
      (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) := by
  have hCloc_nn : 0 ≤ locDriftConst γ Rmax Cpi ζ :=
    locDriftConst_nonneg_of_stability r hγ₀ hζ₁ ρ₀ hRmax hstab
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hsum_le : ∑ t ∈ Finset.Icc 2 T,
      ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
        replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ ≤
      locDriftConst γ Rmax Cpi ζ * ((T : ℝ) ^ ζ / ζ) := by
    calc
      ∑ t ∈ Finset.Icc 2 T,
          ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖
        ≤ ∑ t ∈ Finset.Icc 2 T, locDriftConst γ Rmax Cpi ζ * (t : ℝ) ^ (ζ - 1) :=
            Finset.sum_le_sum fun t ht ↦
              norm_advantage_sub_replayBayesTarget_le P r hγ₀ hγ₁ ρ₀ hRmax hζ₀ hζ₁ hstab
                (Finset.mem_Icc.mp ht).1
      _ = locDriftConst γ Rmax Cpi ζ * ∑ t ∈ Finset.Icc 2 T, (t : ℝ) ^ (ζ - 1) := by
            rw [← Finset.mul_sum]
      _ ≤ locDriftConst γ Rmax Cpi ζ * ((T : ℝ) ^ ζ / ζ) :=
            mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_div hζ₀ hζ₁.le hT) hCloc_nn
  calc
    (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
        ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
          replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖
      ≤ (2 / ((T : ℝ) - 1)) * (locDriftConst γ Rmax Cpi ζ * ((T : ℝ) ^ ζ / ζ)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by norm_num) hT1_pos.le)
    _ = (2 * locDriftConst γ Rmax Cpi ζ / ζ) * ((T : ℝ) ^ ζ / ((T : ℝ) - 1)) := by ring

end WindowTrackingAndTelescoping

end Papers.arxiv_2610_04638

end
end
