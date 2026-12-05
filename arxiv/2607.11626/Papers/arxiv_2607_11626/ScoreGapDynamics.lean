module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.PMDCore

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Value Continuity, Dual Score-Gap Dynamics, and Optimal-Face Absorption

Sections 3 and 5.1–5.2 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): Lipschitz continuity of $V^\pi$ with respect to $\pi$ (Lemma 5.3), the
dual $\psi'$-score gaps `scoreGapAt`, `scoreGapAction`, `optScoreGapAt`, the local entrance
time `localEntranceTime`, and the one-step score-gap / optimal-face absorption results
(Lemma 3.2(a)–(c)).

## Main declarations

- `norm_randPolicyValue_sub_le`, `tendsto_randPolicyValue_of_tendsto`: explicit Lipschitz bound
  and sequential continuity of $V^\pi$ with respect to $\pi$.
- `scoreGapAt`, `scoreGapAction`, `optScoreGapAt`, `localEntranceTime`: dual $\psi'$-gap metrics
  and local entrance time $T(\sigma)$.
- `scoreGapAt_add_one_ge`, `scoreGapAt_add_one_ge_gap`, `scoreGapAction_add_one_le`,
  `suboptProb_eq_zero_of_le`, `isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero`:
  one-step score-gap evolution and optimal-face absorption (Lemma 3.2(a)–(c)).

## Source correspondence

- `main.tex`:
  - `\label{lem:V-continuity}` (lines 1715–1760): `norm_randPolicyValue_sub_le`,
    `tendsto_randPolicyValue_of_tendsto`.
  - `\eqref{eq:score-gap-definition}`, `\eqref{eq:score-gap-action-definition}`,
    `\eqref{eq:local-time-definition}` (lines 547–556) and `M_k(s)` (line 1764):
    `scoreGapAt`, `scoreGapAction`, `localEntranceTime`, `optScoreGapAt`.
  - `\label{lem:gap-metric-increase}` (lines 558–571, 1908–2038): `scoreGapAt_add_one_ge`,
    `scoreGapAt_add_one_ge_gap`, `scoreGapAction_add_one_le`, `suboptProb_eq_zero_of_le`,
    `isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Value Continuity with Respect to Policies -/

section ValueContinuity

variable {S A : Type*} [Fintype S] [Fintype A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Explicit Lipschitz continuity of $V^\pi$ with respect to $\pi$ in supremum norm:
$\|V^\pi - V^{\tilde\pi}\|_\infty \le \frac{1}{1-\gamma}\bigl(|\mathcal{A}| +
\frac{\gamma|\mathcal{S}||\mathcal{A}|}{1-\gamma}\bigr)\|\pi - \tilde\pi\|_\infty$. -/
theorem norm_randPolicyValue_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) (π πTilde : S → PMF A) :
    ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ πTilde‖ ≤
      (1 - γ)⁻¹ * ((Fintype.card A : ℝ) +
          γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) *
        ‖fun s a ↦ (π s a).toReal - (πTilde s a).toReal‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set dπ : ℝ := ‖fun s a ↦ (π s a).toReal - (πTilde s a).toReal‖
  set dV : ℝ := ‖randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ πTilde‖
  have hcoord (s : S) (a : A) : |(π s a).toReal - (πTilde s a).toReal| ≤ dπ := by
    have h1 := norm_le_pi_norm (fun s' a' ↦ (π s' a').toReal - (πTilde s' a').toReal) s
    have h2 := norm_le_pi_norm (fun a' ↦ (π s a').toReal - (πTilde s a').toReal) a
    rw [Real.norm_eq_abs] at h2
    exact h2.trans h1
  have hdiff_op : ‖randPolicyBellmanOp P r γ π (randPolicyValue P r hγ₀ hγ₁ πTilde) -
      randPolicyBellmanOp P r γ πTilde (randPolicyValue P r hγ₀ hγ₁ πTilde)‖ ≤
      ((Fintype.card A : ℝ) +
        γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by
    have hrhs_nn : 0 ≤ ((Fintype.card A : ℝ) +
        γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by
      have : 0 ≤ dπ := norm_nonneg _
      positivity
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun s ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, randPolicyBellmanOp_apply, randPolicyBellmanOp_apply]
    have heq : ∑ a : A, (π s a).toReal *
          bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ πTilde) s a -
        ∑ a : A, (πTilde s a).toReal *
          bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ πTilde) s a =
        ∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * r s a +
        γ * ∑ s' : S, (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal) *
          randPolicyValue P r hγ₀ hγ₁ πTilde s' := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, bellmanActionVal_def, mul_add, Finset.sum_add_distrib]
      have hcomm : ∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
          (γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ πTilde s') =
          γ * ∑ s' : S, (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal) *
            randPolicyValue P r hγ₀ hγ₁ πTilde s' := by
        calc ∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
              (γ * ∑ s' : S, (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ πTilde s')
            = ∑ a : A, ∑ s' : S, γ * (((π s a).toReal - (πTilde s a).toReal) *
                (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ πTilde s') := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s' _ ↦ by ring
          _ = ∑ s' : S, ∑ a : A, γ * (((π s a).toReal - (πTilde s a).toReal) *
                (P s a s').toReal * randPolicyValue P r hγ₀ hγ₁ πTilde s') := Finset.sum_comm
          _ = γ * ∑ s' : S, (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
                (P s a s').toReal) * randPolicyValue P r hγ₀ hγ₁ πTilde s' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
      rw [hcomm]
    rw [heq]
    have hr_bd : |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * r s a| ≤
        (Fintype.card A : ℝ) * dπ := by
      calc |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * r s a|
          ≤ ∑ a : A, |((π s a).toReal - (πTilde s a).toReal) * r s a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, dπ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hr s a).1]
            exact (mul_le_mul_of_nonneg_right (hcoord s a) (hr s a).1).trans
              (mul_le_of_le_one_right (norm_nonneg _) (hr s a).2)
        _ = (Fintype.card A : ℝ) * dπ := by simp
    have hP_bd : |γ * ∑ s' : S,
        (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal) *
          randPolicyValue P r hγ₀ hγ₁ πTilde s'| ≤
        γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ₀).trans ?_
      have hterm (s' : S) : |(∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
            (P s a s').toReal) * randPolicyValue P r hγ₀ hγ₁ πTilde s'| ≤
          (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ := by
        rw [abs_mul]
        have hv := randPolicyValue_mem_Icc P r hγ₀ hγ₁ hr πTilde s'
        have hv_abs : |randPolicyValue P r hγ₀ hγ₁ πTilde s'| ≤ (1 - γ)⁻¹ := by
          rw [abs_of_nonneg hv.1]; exact hv.2
        have hp_abs : |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal| ≤
            (Fintype.card A : ℝ) * dπ := by
          calc |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal|
              ≤ ∑ a : A, |((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a : A, dπ := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                have hle1 : (P s a s').toReal ≤ 1 := by
                  simpa only [ENNReal.toReal_one] using
                    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (P s a) s')
                exact (mul_le_of_le_one_right (abs_nonneg _) hle1).trans (hcoord s a)
            _ = (Fintype.card A : ℝ) * dπ := by simp
        calc |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * (P s a s').toReal| *
              |randPolicyValue P r hγ₀ hγ₁ πTilde s'|
            ≤ ((Fintype.card A : ℝ) * dπ) * (1 - γ)⁻¹ :=
              mul_le_mul hp_abs hv_abs (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
          _ = (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ := by ring
      calc γ * ∑ s' : S, |(∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
              (P s a s').toReal) * randPolicyValue P r hγ₀ hγ₁ πTilde s'|
          ≤ γ * ∑ _s' : S, (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ hterm s') hγ₀
        _ = γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ := by
            simp; ring
    calc |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * r s a +
            γ * ∑ s' : S, (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
              (P s a s').toReal) * randPolicyValue P r hγ₀ hγ₁ πTilde s'|
        ≤ |∑ a : A, ((π s a).toReal - (πTilde s a).toReal) * r s a| +
            |γ * ∑ s' : S, (∑ a : A, ((π s a).toReal - (πTilde s a).toReal) *
              (P s a s').toReal) * randPolicyValue P r hγ₀ hγ₁ πTilde s'| := abs_add_le _ _
      _ ≤ (Fintype.card A : ℝ) * dπ +
            γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹ * dπ :=
          add_le_add hr_bd hP_bd
      _ = ((Fintype.card A : ℝ) +
            γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by ring
  have htri : dV ≤ γ * dV +
      ((Fintype.card A : ℝ) +
        γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by
    have hsplit : randPolicyValue P r hγ₀ hγ₁ π - randPolicyValue P r hγ₀ hγ₁ πTilde =
        (randPolicyBellmanOp P r γ π (randPolicyValue P r hγ₀ hγ₁ π) -
          randPolicyBellmanOp P r γ π (randPolicyValue P r hγ₀ hγ₁ πTilde)) +
        (randPolicyBellmanOp P r γ π (randPolicyValue P r hγ₀ hγ₁ πTilde) -
          randPolicyBellmanOp P r γ πTilde (randPolicyValue P r hγ₀ hγ₁ πTilde)) := by
      rw [randPolicyBellmanOp_randPolicyValue, randPolicyBellmanOp_randPolicyValue]
      abel
    have hnorm := (congr_arg norm hsplit).le.trans (norm_add_le _ _)
    have h1 := norm_randPolicyBellmanOp_sub_le P r hγ₀ π
      (randPolicyValue P r hγ₀ hγ₁ π) (randPolicyValue P r hγ₀ hγ₁ πTilde)
    linarith
  have h1m : (1 - γ) * dV ≤ ((Fintype.card A : ℝ) +
      γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by linarith
  calc dV = (1 - γ)⁻¹ * ((1 - γ) * dV) := by field_simp [h1γ.ne']
    _ ≤ (1 - γ)⁻¹ * (((Fintype.card A : ℝ) +
          γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ) :=
        mul_le_mul_of_nonneg_left h1m (inv_nonneg.mpr h1γ.le)
    _ = (1 - γ)⁻¹ * ((Fintype.card A : ℝ) +
          γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹) * dπ := by ring

/-- Sequential continuity of $V^\pi$: if $\pi^{(i)}(a \mid s) \to \pi_\infty(a \mid s)$ for all
$(s, a)$, then $V^{\pi^{(i)}}(s) \to V^{\pi_\infty}(s)$ for all $s \in \mathcal{S}$. -/
theorem tendsto_randPolicyValue_of_tendsto {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {πSeq : ℕ → S → PMF A} {πLim : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A,
      Tendsto (fun i ↦ (πSeq i s a).toReal) atTop (𝓝 (πLim s a).toReal)) (s : S) :
    Tendsto (fun i ↦ randPolicyValue P r hγ₀ hγ₁ (πSeq i) s) atTop
      (𝓝 (randPolicyValue P r hγ₀ hγ₁ πLim s)) := by
  let C : ℝ := (1 - γ)⁻¹ * ((Fintype.card A : ℝ) +
    γ * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - γ)⁻¹)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpi : Tendsto (fun i ↦ ‖fun s' a' ↦ (πSeq i s' a').toReal - (πLim s' a').toReal‖)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun i (s' : S) (a' : A) ↦ (πSeq i s' a').toReal) atTop
        (𝓝 (fun s' a' ↦ (πLim s' a').toReal)) :=
      tendsto_pi_nhds.mpr fun s' ↦ tendsto_pi_nhds.mpr fun a' ↦ hlim s' a'
    have hnorm : Tendsto (fun i ↦ ‖(fun s' a' ↦ (πSeq i s' a').toReal) -
        (fun s' a' ↦ (πLim s' a').toReal)‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (ht.sub (tendsto_const_nhds (x := fun s' a' ↦ (πLim s' a').toReal))).norm
    refine hnorm.congr fun i ↦ congrArg norm ?_
    ext s' a'; rfl
  have hzero : Tendsto (fun i ↦ C * ‖fun s' a' ↦ (πSeq i s' a').toReal - (πLim s' a').toReal‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpi.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hnorm := norm_le_pi_norm (randPolicyValue P r hγ₀ hγ₁ (πSeq i) -
    randPolicyValue P r hγ₀ hγ₁ πLim) s
  rw [Pi.sub_apply] at hnorm
  exact hnorm.trans (norm_randPolicyValue_sub_le P r hγ₀ hγ₁ hr (πSeq i) πLim)

end ValueContinuity

/-! ### Dual Score Gaps and Local Entrance Time -/

section ScoreGapsAndEntranceTime

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → ℝ)

/-- Uniform $\psi'$-score gap at state $s \in \tilde{\mathcal{S}}$:
$G_k(s) = \min_{a^* \in \mathcal{A}^*_s} \psi'(\pi_k(a^* \mid s)) -
\max_{a' \notin \mathcal{A}^*_s} \psi'(\pi_k(a' \mid s))$ (and `0` outside $\tilde{\mathcal{S}}$).
-/
def scoreGapAt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) : ℝ :=
  if hs : (suboptActionSet P r hγ₀ hγ₁ s).Nonempty then
    (optActionSet P r hγ₀ hγ₁ s).inf' (optActionSet_nonempty P r hγ₀ hγ₁ s)
      (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
    (suboptActionSet P r hγ₀ hγ₁ s).sup' hs
      (fun a' ↦ deriv (fun z ↦ (ψ z).toReal) (π k s a').toReal)
  else 0

lemma scoreGapAt_eq_of_mem {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) {s : S} (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) :
    scoreGapAt P r hγ₀ hγ₁ ψ π k s =
      (optActionSet P r hγ₀ hγ₁ s).inf' (optActionSet_nonempty P r hγ₀ hγ₁ s)
        (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
      (suboptActionSet P r hγ₀ hγ₁ s).sup'
        ((suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs)
        (fun a' ↦ deriv (fun z ↦ (ψ z).toReal) (π k s a').toReal) := by
  simp only [scoreGapAt, (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs, ↓reduceDIte]

/-- Action-specific $\psi'$-score gap at state $s$ and suboptimal action
$a' \notin \mathcal{A}^*_s$:
$G_k(s, a') = \max_{a^* \in \mathcal{A}^*_s} \psi'(\pi_k(a^* \mid s)) - \psi'(\pi_k(a' \mid s))$.
-/
def scoreGapAction {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) (a' : A) : ℝ :=
  (optActionSet P r hγ₀ hγ₁ s).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s)
    (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
    deriv (fun z ↦ (ψ z).toReal) (π k s a').toReal

lemma scoreGapAction_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) (a' : A) :
    scoreGapAction P r hγ₀ hγ₁ ψ π k s a' =
      (optActionSet P r hγ₀ hγ₁ s).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s)
        (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
      deriv (fun z ↦ (ψ z).toReal) (π k s a').toReal := rfl

/-- Optimal-action $\psi'$-spread at state $s$:
$M_k(s) = \max_{a^* \in \mathcal{A}^*_s} \psi'(\pi_k(a^* \mid s)) -
\min_{\tilde a^* \in \mathcal{A}^*_s} \psi'(\pi_k(\tilde a^* \mid s))$. -/
def optScoreGapAt {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) : ℝ :=
  (optActionSet P r hγ₀ hγ₁ s).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s)
    (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
  (optActionSet P r hγ₀ hγ₁ s).inf' (optActionSet_nonempty P r hγ₀ hγ₁ s)
    (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal)

lemma optScoreGapAt_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    optScoreGapAt P r hγ₀ hγ₁ ψ π k s =
      (optActionSet P r hγ₀ hγ₁ s).sup' (optActionSet_nonempty P r hγ₀ hγ₁ s)
        (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) -
      (optActionSet P r hγ₀ hγ₁ s).inf' (optActionSet_nonempty P r hγ₀ hγ₁ s)
        (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) := rfl

lemma optScoreGapAt_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ψ : ℝ → EReal)
    (π : ℕ → S → PMF A) (k : ℕ) (s : S) :
    0 ≤ optScoreGapAt P r hγ₀ hγ₁ ψ π k s := by
  rw [optScoreGapAt_def, sub_nonneg]
  obtain ⟨a₀, ha₀⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s
  exact (Finset.inf'_le (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) ha₀).trans
    (Finset.le_sup' (fun aStar ↦ deriv (fun z ↦ (ψ z).toReal) (π k s aStar).toReal) ha₀)

/-- Local entrance time $T(\sigma) = \min \{ k \ge 0 : \|V^* - V^{\pi_k}\|_\infty \le \sigma \}$.
-/
def localEntranceTime {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) (σ : ℝ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ) : ℕ := by
  classical exact Nat.find hex

lemma exists_norm_optValue_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 < σ) :
    ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ :=
  ((tendsto_randPolicyValue_optValue hψ hη hr hπ₀ hseq).eventually
    (Iic_mem_nhds hσ)).exists

lemma localEntranceTime_spec {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) {σ : ℝ}
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ) :
    ‖optValue P r hγ₀ hγ₁ -
        randPolicyValue P r hγ₀ hγ₁ (π (localEntranceTime P r hγ₀ hγ₁ π σ hex))‖ ≤ σ := by
  classical exact Nat.find_spec hex

lemma localEntranceTime_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : ℕ → S → PMF A) {σ : ℝ}
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ) :
    localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k := by
  classical exact Nat.find_min' hex hk

theorem norm_optValue_sub_le_of_localEntranceTime {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) :
    ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ := by
  refine (pi_norm_le_iff_of_nonneg hσ).mpr fun s ↦ ?_
  have hnn : 0 ≤ optValue P r hγ₀ hγ₁ s - randPolicyValue P r hγ₀ hγ₁ (π k) s :=
    sub_nonneg.mpr (randPolicyValue_le_optValue P r hγ₀ hγ₁ (π k) s)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hmono := randPolicyValue_mono hψ hη hπ₀ hseq hk s
  have hspec := localEntranceTime_spec P r hγ₀ hγ₁ π hex
  have hs := norm_le_pi_norm (optValue P r hγ₀ hγ₁ -
    randPolicyValue P r hγ₀ hγ₁ (π (localEntranceTime P r hγ₀ hγ₁ π σ hex))) s
  rw [Pi.sub_apply, Real.norm_eq_abs] at hs
  linarith [(le_abs_self _).trans (hs.trans hspec)]

theorem localEntranceTime_le_xiao {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πStar : S → PMF A}
    (hstar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) {σ : ℝ} (hσ : 0 < σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ) :
    localEntranceTime P r hγ₀ hγ₁ π σ hex ≤
      Nat.ceil ((1 / σ) *
        (‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) - 1 := by
  set M : ℝ := ‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hM : 0 < M := by
    have h1 : 0 ≤ ‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ / (η * (1 - γ)) :=
      div_nonneg (norm_nonneg _) (mul_nonneg hη.le h1γ.le)
    have h2 : 0 < (1 - γ)⁻¹ ^ 2 := by positivity
    linarith
  have hceil_pos : 0 < Nat.ceil ((1 / σ) * M) :=
    Nat.ceil_pos.mpr (mul_pos (one_div_pos.mpr hσ) hM)
  set N : ℕ := Nat.ceil ((1 / σ) * M)
  have hN_ge : (1 / σ) * M ≤ (N : ℝ) := Nat.le_ceil _
  have hxiao := norm_optValue_sub_randPolicyValue_le_xiao hψ hη hr hπ₀ hseq hstar (N - 1)
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
  rw [hcast] at hxiao
  have hle_σ : (1 / (N : ℝ)) * M ≤ σ := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hceil_pos
    rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
    have := (div_le_iff₀' hσ).mp (by simpa only [one_div, inv_mul_eq_div] using hN_ge : M / σ ≤ N)
    linarith
  exact localEntranceTime_le P r hγ₀ hγ₁ π hex (hxiao.trans hle_σ)

end ScoreGapsAndEntranceTime

/-! ### One-Step Score-Gap Dynamics and Optimal-Face Absorption (Lemma 3.2) -/

section ScoreGapDynamics

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma abs_optActionVal_sub_policyActionVal_le (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 < η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) (s : S) (a : A) :
    |optActionVal P r hγ₀ hγ₁ s a - policyActionVal P r hγ₀ hγ₁ (π k) s a| ≤ σ := by
  have hq := norm_optActionVal_sub_policyActionVal_le P r hγ₀ hγ₁ (π k)
  have h1 := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ (π k)) s
  have h2 := norm_le_pi_norm
    ((optActionVal P r hγ₀ hγ₁ - policyActionVal P r hγ₀ hγ₁ (π k)) s) a
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at h2
  have hv := norm_optValue_sub_le_of_localEntranceTime P r hγ₀ hγ₁ hψ hη hπ₀ hseq hσ hex hk
  have hγ_le : γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ :=
    (mul_le_of_le_one_left (norm_nonneg _) hγ₁.le).trans hv
  exact h2.trans (h1.trans (hq.trans hγ_le))

/-- Local one-step lower bound on the statewise dual score gap: for $k \ge T(\sigma)$ and
$s \in \tilde{\mathcal{S}}$ with $b^{\pi_{k+1}}_s > 0$,
$G_{k+1}(s) \ge G_k(s) + \eta(\Delta_s - 2\sigma)$. -/
theorem scoreGapAt_add_one_ge (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) (hb : 0 < suboptProb P r hγ₀ hγ₁ (π (k + 1)) s) :
    scoreGapAt P r hγ₀ hγ₁ ψ π k s + η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) ≤
      scoreGapAt P r hγ₀ hγ₁ ψ π (k + 1) s := by
  let g' := deriv (fun z ↦ (ψ z).toReal)
  have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  obtain ⟨a', ha'_mem, ha'_eq⟩ := Finset.exists_mem_eq_sup' hsub_ne
    (fun b ↦ g' (π (k + 1) s b).toReal)
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ := Finset.exists_mem_eq_inf' hopt_ne
    (fun b ↦ g' (π (k + 1) s b).toReal)
  obtain ⟨b', hb'_not, hb'_pos⟩ := (suboptProb_pos_iff P r hγ₀ hγ₁ (π (k + 1)) s).mp hb
  have hb'_mem : b' ∈ suboptActionSet P r hγ₀ hγ₁ s :=
    (mem_suboptActionSet_iff P r hγ₀ hγ₁).mpr hb'_not
  have ha'_pos : 0 < (π (k + 1) s a').toReal := by
    have hgle : g' (π (k + 1) s b').toReal ≤ g' (π (k + 1) s a').toReal :=
      ha'_eq ▸ Finset.le_sup' (fun b ↦ g' (π (k + 1) s b).toReal) hb'_mem
    have hle : (π (k + 1) s b').toReal ≤ (π (k + 1) s a').toReal := by
      by_contra hlt
      have hgt := hψ.strictMonoOn_deriv_interior (hseq.mem_interior hψ hπ₀ (k + 1) s a')
        (hseq.mem_interior hψ hπ₀ (k + 1) s b') (not_le.mp hlt)
      linarith
    exact hb'_pos.trans_le hle
  obtain ⟨ν, lam, hlam0, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq k s
  have hlam_a' : lam a' = 0 := (mul_eq_zero.mp (hlam_cs a')).resolve_left ha'_pos.ne'
  have hk1 := hkkt aStar
  have hk2 := hkkt a'
  change g' (π (k + 1) s aStar).toReal =
    g' (π k s aStar).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s aStar + lam aStar + ν at hk1
  change g' (π (k + 1) s a').toReal =
    g' (π k s a').toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s a' + lam a' + ν at hk2
  have ha'_not : a' ∉ optActionSet P r hγ₀ hγ₁ s := (mem_suboptActionSet_iff P r hγ₀ hγ₁).mp ha'_mem
  have hq_diff : suboptGapAt P r hγ₀ hγ₁ s - 2 * σ ≤
      policyActionVal P r hγ₀ hγ₁ (π k) s aStar - policyActionVal P r hγ₀ hγ₁ (π k) s a' := by
    have hn1 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ hex hk s
      aStar)
    have hn2 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ hex hk s a')
    have hv : optActionVal P r hγ₀ hγ₁ s aStar = optValue P r hγ₀ hγ₁ s :=
      (mem_optActionSet_iff P r hγ₀ hγ₁).mp haStar_mem
    have hgap := suboptGapAt_le_optValue_sub P r hγ₀ hγ₁ ha'_not
    linarith
  rw [scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π (k + 1) hs,
    scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs]
  change (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun b ↦ g' (π k s b).toReal) -
      (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun b ↦ g' (π k s b).toReal) +
      η * (suboptGapAt P r hγ₀ hγ₁ s - 2 * σ) ≤
      (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun b ↦ g' (π (k + 1) s b).toReal) -
      (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun b ↦ g' (π (k + 1) s b).toReal)
  have hinfk : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun b ↦ g' (π k s b).toReal) ≤
      g' (π k s aStar).toReal := Finset.inf'_le _ haStar_mem
  have hsupk : g' (π k s a').toReal ≤
      (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne (fun b ↦ g' (π k s b).toReal) :=
    Finset.le_sup' (fun b ↦ g' (π k s b).toReal) ha'_mem
  have hmul := mul_le_mul_of_nonneg_left hq_diff hη.le
  rw [haStar_eq, ha'_eq]
  linarith [hlam0 aStar]

/-- Global-gap one-step lower bound on the statewise dual score gap: for $k \ge T(\sigma)$ and
$s \in \tilde{\mathcal{S}}$ with $b^{\pi_{k+1}}_s > 0$,
$G_{k+1}(s) \ge G_k(s) + \eta(\Delta - 2\sigma)$. -/
theorem scoreGapAt_add_one_ge_gap (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) (hb : 0 < suboptProb P r hγ₀ hγ₁ (π (k + 1)) s) :
    scoreGapAt P r hγ₀ hγ₁ ψ π k s + η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) ≤
      scoreGapAt P r hγ₀ hγ₁ ψ π (k + 1) s := by
  have hle := sub_le_sub_right (suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS hs) (2 * σ)
  have hmul := mul_le_mul_of_nonneg_left hle hη.le
  exact (add_le_add_right hmul _).trans
    (scoreGapAt_add_one_ge hψ hη hπ₀ hseq hσ hex hk hs hb)

/-- Local one-step upper bound on the actionwise dual score gap: for $k \ge T(\sigma)$,
$s \in \mathcal{S}$ with $b^{\pi_{k+1}}_s < 1$, and any $a' \in \mathcal{A}$,
$G_{k+1}(s, a') \le G_k(s, a') + \eta ([V^*(s) - Q^*(s, a')] + 2\sigma)$. -/
theorem scoreGapAction_add_one_le (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ : 0 ≤ σ)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) {s : S}
    (hb : suboptProb P r hγ₀ hγ₁ (π (k + 1)) s < 1) {a' : A} :
    scoreGapAction P r hγ₀ hγ₁ ψ π (k + 1) s a' ≤
      scoreGapAction P r hγ₀ hγ₁ ψ π k s a' +
        η * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a' + 2 * σ) := by
  let g' := deriv (fun z ↦ (ψ z).toReal)
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
    (fun b ↦ g' (π (k + 1) s b).toReal)
  have haStar_pos : 0 < (π (k + 1) s aStar).toReal := by
    have hsum_pos : 0 < ∑ b ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s b).toReal := by
      rw [suboptProb_eq_one_sub_sum_opt] at hb
      linarith
    by_contra hle0
    have haStar0 : (π (k + 1) s aStar).toReal ≤ 0 := not_lt.mp hle0
    have hzero : ∑ b ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s b).toReal ≤ 0 := by
      refine Finset.sum_nonpos fun b hb_mem ↦ ?_
      have hgle : g' (π (k + 1) s b).toReal ≤ g' (π (k + 1) s aStar).toReal :=
        haStar_eq ▸ Finset.le_sup' (fun c ↦ g' (π (k + 1) s c).toReal) hb_mem
      have hle : (π (k + 1) s b).toReal ≤ (π (k + 1) s aStar).toReal := by
        by_contra hgt
        have hgt' := hψ.strictMonoOn_deriv_interior (hseq.mem_interior hψ hπ₀ (k + 1) s aStar)
          (hseq.mem_interior hψ hπ₀ (k + 1) s b) (not_le.mp hgt)
        linarith
      exact hle.trans haStar0
    linarith
  obtain ⟨ν, lam, hlam0, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq k s
  have hlam_aStar : lam aStar = 0 := (mul_eq_zero.mp (hlam_cs aStar)).resolve_left haStar_pos.ne'
  have hk1 := hkkt aStar
  have hk2 := hkkt a'
  change g' (π (k + 1) s aStar).toReal =
    g' (π k s aStar).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s aStar + lam aStar + ν at hk1
  change g' (π (k + 1) s a').toReal =
    g' (π k s a').toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s a' + lam a' + ν at hk2
  have hq_diff : policyActionVal P r hγ₀ hγ₁ (π k) s aStar -
      policyActionVal P r hγ₀ hγ₁ (π k) s a' ≤
      optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a' + 2 * σ := by
    have hn1 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ hex hk s
      aStar)
    have hn2 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ hex hk s a')
    have hv : optActionVal P r hγ₀ hγ₁ s aStar = optValue P r hγ₀ hγ₁ s :=
      (mem_optActionSet_iff P r hγ₀ hγ₁).mp haStar_mem
    linarith
  rw [scoreGapAction_def, scoreGapAction_def]
  change (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun b ↦ g' (π (k + 1) s b).toReal) -
      g' (π (k + 1) s a').toReal ≤
    (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun b ↦ g' (π k s b).toReal) -
      g' (π k s a').toReal +
      η * (optValue P r hγ₀ hγ₁ s - optActionVal P r hγ₀ hγ₁ s a' + 2 * σ)
  have hsupk : g' (π k s aStar).toReal ≤
      (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun b ↦ g' (π k s b).toReal) :=
    Finset.le_sup' (fun b ↦ g' (π k s b).toReal) haStar_mem
  have hmul := mul_le_mul_of_nonneg_left hq_diff hη.le
  rw [haStar_eq]
  linarith [hlam0 a']

private lemma suboptProb_add_one_eq_zero (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ_lt : σ < suboptGap P r hγ₀ hγ₁ hS / 2)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) {s : S}
    (hb : suboptProb P r hγ₀ hγ₁ (π k) s = 0) :
    suboptProb P r hγ₀ hγ₁ (π (k + 1)) s = 0 := by
  classical
  by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
  · by_contra hne
    have hpos : 0 < suboptProb P r hγ₀ hγ₁ (π (k + 1)) s :=
      lt_of_le_of_ne (suboptProb_nonneg P r hγ₀ hγ₁ (π (k + 1)) s) (Ne.symm hne)
    obtain ⟨a', ha'_not, ha'_pos⟩ := (suboptProb_pos_iff P r hγ₀ hγ₁ (π (k + 1)) s).mp hpos
    have hsum_k : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π k s a).toReal = 1 := by
      rw [suboptProb_eq_one_sub_sum_opt] at hb
      linarith
    have hsum_k1 : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s a).toReal < 1 := by
      rw [suboptProb_eq_one_sub_sum_opt] at hpos
      linarith
    have hex_opt : ∃ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (π (k + 1) s aStar).toReal < (π k s aStar).toReal := by
      by_contra hnone
      push Not at hnone
      have hsum_le := Finset.sum_le_sum fun a ha ↦ hnone a ha
      linarith
    obtain ⟨aStar, haStar_mem, haStar_lt⟩ := hex_opt
    have ha_ne : a' ≠ aStar := fun h ↦ ha'_not (h ▸ haStar_mem)
    have ha'_k0 : (π k s a').toReal = 0 := by
      have hle := le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha'_not
      exact le_antisymm (hle.trans hb.le) ENNReal.toReal_nonneg
    let ε : ℝ := min ((1 / 2 : ℝ) * (π (k + 1) s a').toReal)
      ((1 / 2 : ℝ) * ((π k s aStar).toReal - (π (k + 1) s aStar).toReal))
    have hε : 0 < ε := lt_min (by positivity) (mul_pos (by norm_num) (sub_pos.mpr haStar_lt))
    have hε1 : ε ≤ (1 / 2 : ℝ) * (π (k + 1) s a').toReal := min_le_left _ _
    have hε2 : ε ≤ (1 / 2 : ℝ) * ((π k s aStar).toReal - (π (k + 1) s aStar).toReal) :=
      min_le_right _ _
    let w : A → ℝ := fun a ↦
      if a = a' then (π (k + 1) s a').toReal - ε
      else if a = aStar then (π (k + 1) s aStar).toReal + ε
      else (π (k + 1) s a).toReal
    have hw_nn (a : A) : 0 ≤ w a := by
      dsimp only [w]
      split_ifs
      · linarith
      · exact add_nonneg ENNReal.toReal_nonneg hε.le
      · exact ENNReal.toReal_nonneg
    have hw_sum : ∑ a : A, w a = 1 := by
      have heq_f : ∀ a : A, w a = (π (k + 1) s a).toReal +
          (if a = a' then -ε else 0) + (if a = aStar then ε else 0) := fun a ↦ by
        dsimp only [w]
        by_cases h1 : a = a'
        · subst h1
          simp only [↓reduceIte, ha_ne, add_zero]
          ring
        · by_cases h2 : a = aStar
          · subst h2
            simp only [h1, ↓reduceIte, add_zero]
          · simp only [h1, h2, ↓reduceIte, add_zero]
      simp only [heq_f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        PMF.sum_toReal_eq_one]
      ring
    let p : PMF A := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nn a), hw_sum, ENNReal.ofReal_one])
    have hp_toReal (a : A) : (p a).toReal = w a := by
      simp only [p, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (hw_nn a)
    have hmax := hseq k s p
    rw [pmdObjective_def, pmdObjective_def] at hmax
    have hlin : η * ∑ a : A, ((p a).toReal - (π (k + 1) s a).toReal) *
          policyActionVal P r hγ₀ hγ₁ (π k) s a =
        η * ε * (policyActionVal P r hγ₀ hγ₁ (π k) s aStar -
          policyActionVal P r hγ₀ hγ₁ (π k) s a') := by
      have hterm (a : A) : ((p a).toReal - (π (k + 1) s a).toReal) *
            policyActionVal P r hγ₀ hγ₁ (π k) s a =
          (if a = a' then (-ε) * policyActionVal P r hγ₀ hγ₁ (π k) s a' else 0) +
          (if a = aStar then ε * policyActionVal P r hγ₀ hγ₁ (π k) s aStar else 0) := by
        rw [hp_toReal]
        dsimp only [w]
        by_cases h1 : a = a'
        · subst h1; simp [ha_ne]
        · by_cases h2 : a = aStar
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hq_pos : 0 < η * ε * (policyActionVal P r hγ₀ hγ₁ (π k) s aStar -
        policyActionVal P r hγ₀ hγ₁ (π k) s a') := by
      have hn1 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ₀ hex hk s
        aStar)
      have hn2 := abs_le.mp (abs_optActionVal_sub_policyActionVal_le hψ hη hπ₀ hseq hσ₀ hex hk s
        a')
      have hv : optActionVal P r hγ₀ hγ₁ s aStar = optValue P r hγ₀ hγ₁ s :=
        (mem_optActionSet_iff P r hγ₀ hγ₁).mp haStar_mem
      have hgap := (suboptGap_le_suboptGapAt P r hγ₀ hγ₁ hS hs).trans
        (suboptGapAt_le_optValue_sub P r hγ₀ hγ₁ ha'_not)
      have hdiff_pos : 0 < policyActionVal P r hγ₀ hγ₁ (π k) s aStar -
          policyActionVal P r hγ₀ hγ₁ (π k) s a' := by linarith
      exact mul_pos (mul_pos hη hε) hdiff_pos
    let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
    have hbreg_le : policyBregmanDiv ψ p (π k s) -
        policyBregmanDiv ψ (π (k + 1) s) (π k s) ≤ 0 := by
      rw [policyBregmanDiv_def, policyBregmanDiv_def, ← Finset.sum_sub_distrib]
      have hterm (a : A) : bregman1D ψ (p a).toReal (π k s a).toReal -
            bregman1D ψ (π (k + 1) s a).toReal (π k s a).toReal =
          (if a = a' then bregman1D ψ ((π (k + 1) s a').toReal - ε) (π k s a').toReal -
            bregman1D ψ (π (k + 1) s a').toReal (π k s a').toReal else 0) +
          (if a = aStar then bregman1D ψ ((π (k + 1) s aStar).toReal + ε) (π k s aStar).toReal -
            bregman1D ψ (π (k + 1) s aStar).toReal (π k s aStar).toReal else 0) := by
        rw [hp_toReal]
        dsimp only [w]
        by_cases h1 : a = a'
        · subst h1; simp [ha_ne]
        · by_cases h2 : a = aStar
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd1 : bregman1D ψ ((π (k + 1) s a').toReal - ε) (π k s a').toReal -
          bregman1D ψ (π (k + 1) s a').toReal (π k s a').toReal ≤ 0 := by
        let u₁ : ℝ := (π (k + 1) s a').toReal - ε
        let u₂ : ℝ := (π (k + 1) s a').toReal
        have hu1_gt0 : (π k s a').toReal < u₁ := by rw [ha'_k0]; dsimp only [u₁]; linarith
        have hu1_int : u₁ ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
          hψ.convex_interior_dom.ordConnected.out (hseq.mem_interior hψ hπ₀ k s a')
            (hseq.mem_interior hψ hπ₀ (k + 1) s a') ⟨hu1_gt0.le, by dsimp only [u₁, u₂]; linarith⟩
        have h3pt := bregman1D_three_point ψ u₂ u₁ (π k s a').toReal
        have hnn := bregman1D_nonneg hψ (interior_subset (hseq.mem_interior hψ hπ₀ (k + 1) s a'))
          hu1_int
        have hmono := deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ k s a') hu1_int
          hu1_gt0.le
        have hprod : (g' (π k s a').toReal - g' u₁) * (u₂ - u₁) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmono) (by dsimp only [u₁, u₂]; linarith)
        change bregman1D ψ u₁ (π k s a').toReal + bregman1D ψ u₂ u₁ -
            bregman1D ψ u₂ (π k s a').toReal =
          (g' (π k s a').toReal - g' u₁) * (u₂ - u₁) at h3pt
        linarith
      have hd2 : bregman1D ψ ((π (k + 1) s aStar).toReal + ε) (π k s aStar).toReal -
          bregman1D ψ (π (k + 1) s aStar).toReal (π k s aStar).toReal ≤ 0 := by
        let v₁ : ℝ := (π (k + 1) s aStar).toReal
        let v₂ : ℝ := (π (k + 1) s aStar).toReal + ε
        have hv2_lt : v₂ < (π k s aStar).toReal := by dsimp only [v₂]; linarith
        have hv2_int : v₂ ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
          hψ.convex_interior_dom.ordConnected.out (hseq.mem_interior hψ hπ₀ (k + 1) s aStar)
            (hseq.mem_interior hψ hπ₀ k s aStar) ⟨by dsimp only [v₁, v₂]; linarith, hv2_lt.le⟩
        have h3pt := bregman1D_three_point ψ v₁ v₂ (π k s aStar).toReal
        have hnn := bregman1D_nonneg hψ
          (interior_subset (hseq.mem_interior hψ hπ₀ (k + 1) s aStar)) hv2_int
        have hmono := deriv_le_deriv_of_mem_interior hψ hv2_int
          (hseq.mem_interior hψ hπ₀ k s aStar) hv2_lt.le
        have hprod : (g' (π k s aStar).toReal - g' v₂) * (v₁ - v₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmono) (by dsimp only [v₁, v₂]; linarith)
        change bregman1D ψ v₂ (π k s aStar).toReal + bregman1D ψ v₁ v₂ -
            bregman1D ψ v₁ (π k s aStar).toReal =
          (g' (π k s aStar).toReal - g' v₂) * (v₁ - v₂) at h3pt
        linarith
      linarith
    have hsum_split : η * ∑ a : A, (p a).toReal * policyActionVal P r hγ₀ hγ₁ (π k) s a -
        η * ∑ a : A, (π (k + 1) s a).toReal * policyActionVal P r hγ₀ hγ₁ (π k) s a =
        η * ∑ a : A, ((p a).toReal - (π (k + 1) s a).toReal) *
          policyActionVal P r hγ₀ hγ₁ (π k) s a := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  · exact suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π (k + 1)) hs

/-- Local optimal-face absorption at a state: if $k \ge T(\sigma)$ with $0 \le \sigma < \Delta / 2$
and $b^{\pi_k}_s = 0$, then $b^{\pi_t}_s = 0$ for all $t \ge k$. -/
theorem suboptProb_eq_zero_of_le (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ_lt : σ < suboptGap P r hγ₀ hγ₁ hS / 2)
    (hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ)
    {k : ℕ} (hk : localEntranceTime P r hγ₀ hγ₁ π σ hex ≤ k) {s : S}
    (hb : suboptProb P r hγ₀ hγ₁ (π k) s = 0) {t : ℕ} (ht : k ≤ t) :
    suboptProb P r hγ₀ hγ₁ (π t) s = 0 := by
  induction ht with
  | refl => exact hb
  | @step m hm ih =>
    exact suboptProb_add_one_eq_zero hψ hη hS hπ₀ hseq hσ₀ hσ_lt hex (hk.trans hm) ih

/-- Global optimal-face stationarity: if $b^{\pi_k}_s = 0$ for all $s \in \tilde{\mathcal{S}}$,
then $\pi_k \in \Pi^*$ and PMD remains stationary thereafter: $\pi_t = \pi_k$ for all $t \ge k$. -/
theorem isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 ≤ η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {k : ℕ}
    (hb : ∀ s ∈ nontrivialStates P r hγ₀ hγ₁, suboptProb P r hγ₀ hγ₁ (π k) s = 0) :
    IsOptimalPolicy P r hγ₀ hγ₁ (π k) ∧ ∀ t : ℕ, k ≤ t → π t = π k := by
  have hzero_all : ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s = 0 := fun s ↦ by
    by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
    · exact hb s hs
    · exact suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ (π k) hs
  have hopt : IsOptimalPolicy P r hγ₀ hγ₁ (π k) :=
    (isOptimalPolicy_iff_suboptProb_eq_zero P r hγ₀ hγ₁).mpr hzero_all
  have hstat_step : ∀ m : ℕ, IsOptimalPolicy P r hγ₀ hγ₁ (π m) → π (m + 1) = π m := by
    intro m hm
    ext s a
    have hV : randPolicyValue P r hγ₀ hγ₁ (π m) = optValue P r hγ₀ hγ₁ := hm
    have hQ : policyActionVal P r hγ₀ hγ₁ (π m) s = optActionVal P r hγ₀ hγ₁ s := by
      ext a'; rw [policyActionVal_def, hV, optActionVal_def]
    have hmax := hseq m s (π m s)
    rw [pmdObjective_def, pmdObjective_def, policyBregmanDiv_self, sub_zero, hQ] at hmax
    have hsum_m : ∑ b : A, (π m s b).toReal * optActionVal P r hγ₀ hγ₁ s b =
        optValue P r hγ₀ hγ₁ s := by
      have hbell := randPolicyValue_eq_sum_mul_policyActionVal P r hγ₀ hγ₁ (π m) s
      rw [hV, hQ] at hbell
      exact hbell.symm
    have hsum_next : ∑ b : A, (π (m + 1) s b).toReal * optActionVal P r hγ₀ hγ₁ s b ≤
        optValue P r hγ₀ hγ₁ s := by
      calc ∑ b : A, (π (m + 1) s b).toReal * optActionVal P r hγ₀ hγ₁ s b
          ≤ ∑ b : A, (π (m + 1) s b).toReal * optValue P r hγ₀ hγ₁ s :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
              (optActionVal_le_optValue P r hγ₀ hγ₁ s b) ENNReal.toReal_nonneg
        _ = optValue P r hγ₀ hγ₁ s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hmul_le : η * ∑ b : A, (π (m + 1) s b).toReal * optActionVal P r hγ₀ hγ₁ s b ≤
        η * ∑ b : A, (π m s b).toReal * optActionVal P r hγ₀ hγ₁ s b := by
      rw [hsum_m]
      exact mul_le_mul_of_nonneg_left hsum_next hη
    have hb_le0 : policyBregmanDiv ψ (π (m + 1) s) (π m s) ≤ 0 := by linarith
    have ha_le0 : bregman1D ψ (π (m + 1) s a).toReal (π m s a).toReal ≤ 0 :=
      (bregman1D_le_policyBregmanDiv hψ (π (m + 1) s) (π m s)
        (hseq.mem_interior hψ hπ₀ m s) a).trans hb_le0
    have ha_dom : ψ (π (m + 1) s a).toReal ≠ ⊤ :=
      interior_subset (hseq.mem_interior hψ hπ₀ (m + 1) s a)
    have ha_nn : 0 ≤ bregman1D ψ (π (m + 1) s a).toReal (π m s a).toReal :=
      bregman1D_nonneg hψ ha_dom (hseq.mem_interior hψ hπ₀ m s a)
    have ha_eq : (π (m + 1) s a).toReal = (π m s a).toReal :=
      (bregman1D_eq_zero_iff hψ ha_dom (hseq.mem_interior hψ hπ₀ m s a)).mp
        (le_antisymm ha_le0 ha_nn)
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ha_eq
  refine ⟨hopt, fun t ht ↦ ?_⟩
  induction ht with
  | refl => rfl
  | @step m hm ih => rw [hstat_step m (ih ▸ hopt), ih]

end ScoreGapDynamics

end Papers.arxiv_2607_11626
