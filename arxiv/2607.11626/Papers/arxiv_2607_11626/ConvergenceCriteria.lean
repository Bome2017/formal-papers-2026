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

public import Papers.arxiv_2607_11626.ScoreGapDynamics

import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Summable Value-Error Policy Convergence Criterion

Sections 3 and 5.1 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): the summable value-error policy convergence criterion (Lemma 3.1 and
Eq. (12)) showing that $\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty < \infty$ implies
$\pi_k \to \pi_\infty \in \Pi^*$ with $\pi_\infty(a^* \mid s) \in \mathrm{int}(\mathrm{dom}\,\psi)$
for all $s \in \mathcal{S}_{>1}$ and $a^* \in \mathcal{A}^*_s$.

## Main declarations

- `summable_error_gives_policy_convergence`: summability of $\|V^* - V^{\pi_k}\|_\infty$ implies
  policy convergence $\pi_k \to \pi_\infty \in \Pi^*$ with interior support on $\mathcal{S}_{>1}$
  (Lemma 3.1 and Eq. (12)).

## Source correspondence

- `main.tex`:
  - `\label{lem:summable-error-gives-policy-convergence}` and
    `\eqref{eq:policy-convergence-to-interior}` (lines 516–527, 1767–1906):
    `summable_error_gives_policy_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Summable Value Errors Imply Policy Convergence (Lemma 3.1) -/

section SummableErrorPolicyConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
variable {ψ : ℝ → EReal}

private lemma bregman_opt_step_diff_le (hψ : IsAdmissiblePotential ψ) {η : ℝ} (hη : 0 < η)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) {πStar : S → PMF A}
    (hstar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) (k : ℕ) (s : S) :
    policyBregmanDiv ψ (πStar s) (π (k + 1) s) - policyBregmanDiv ψ (πStar s) (π k s) ≤
      2 * γ * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
  have hdesc := three_point_descent hψ hπ₀ hseq k s (πStar s)
  have hbreg := policyBregmanDiv_nonneg hψ (π (k + 1) s) (π k s)
    (hseq.mem_interior hψ hπ₀ k s)
  have hopt_le : ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
      optActionVal P r hγ₀ hγ₁ s a ≤ 0 := by
    have hstar_eq := (isOptimalPolicy_iff_subopt_eq_zero P r hγ₀ hγ₁).mp hstar s
    have hsum_star : ∑ a : A, (πStar s a).toReal * optActionVal P r hγ₀ hγ₁ s a =
        optValue P r hγ₀ hγ₁ s := by
      calc ∑ a : A, (πStar s a).toReal * optActionVal P r hγ₀ hγ₁ s a
          = ∑ a : A, (πStar s a).toReal * optValue P r hγ₀ hγ₁ s := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
            · rw [(mem_optActionSet_iff P r hγ₀ hγ₁).mp ha]
            · simp [hstar_eq a ha]
        _ = optValue P r hγ₀ hγ₁ s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hsum_next : ∑ a : A, (π (k + 1) s a).toReal * optActionVal P r hγ₀ hγ₁ s a ≤
        optValue P r hγ₀ hγ₁ s := by
      calc ∑ a : A, (π (k + 1) s a).toReal * optActionVal P r hγ₀ hγ₁ s a
          ≤ ∑ a : A, (π (k + 1) s a).toReal * optValue P r hγ₀ hγ₁ s :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (optActionVal_le_optValue P r hγ₀ hγ₁ s a) ENNReal.toReal_nonneg
        _ = optValue P r hγ₀ hγ₁ s := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have herr_le : ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
      (policyActionVal P r hγ₀ hγ₁ (π k) s a - optActionVal P r hγ₀ hγ₁ s a) ≤
      2 * γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    have hq_norm := norm_optActionVal_sub_policyActionVal_le P r hγ₀ hγ₁ (π k)
    calc ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
            (policyActionVal P r hγ₀ hγ₁ (π k) s a - optActionVal P r hγ₀ hγ₁ s a)
        ≤ ∑ a : A, |(π (k + 1) s a).toReal - (πStar s a).toReal| *
            |policyActionVal P r hγ₀ hγ₁ (π k) s a - optActionVal P r hγ₀ hγ₁ s a| :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ a : A, ((π (k + 1) s a).toReal + (πStar s a).toReal) *
            (γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _)
            (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          · exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
          · have h1 := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ -
              policyActionVal P r hγ₀ hγ₁ (π k)) s
            have h2 := norm_le_pi_norm ((optActionVal P r hγ₀ hγ₁ -
              policyActionVal P r hγ₀ hγ₁ (π k)) s) a
            rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h2
            exact h2.trans (h1.trans hq_norm)
      _ = (∑ a : A, ((π (k + 1) s a).toReal + (πStar s a).toReal)) *
            (γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) :=
          (Finset.sum_mul _ _ _).symm
      _ = 2 * γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
          rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]
          ring
  have hsplit : ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
      policyActionVal P r hγ₀ hγ₁ (π k) s a =
      ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) * optActionVal P r hγ₀ hγ₁ s a +
      ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
        (policyActionVal P r hγ₀ hγ₁ (π k) s a - optActionVal P r hγ₀ hγ₁ s a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hmul : η * ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
      policyActionVal P r hγ₀ hγ₁ (π k) s a ≤
      2 * γ * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    rw [hsplit]
    calc η * (∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
            optActionVal P r hγ₀ hγ₁ s a +
          ∑ a : A, ((π (k + 1) s a).toReal - (πStar s a).toReal) *
            (policyActionVal P r hγ₀ hγ₁ (π k) s a - optActionVal P r hγ₀ hγ₁ s a))
        ≤ η * (0 + 2 * γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hopt_le herr_le) hη.le
      _ = 2 * γ * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by ring
  linarith

private lemma tendsto_policyBregmanDiv_of_summable (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 < η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π)
    (hsum : Summable (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖))
    {πStar : S → PMF A} (hstar : IsOptimalPolicy P r hγ₀ hγ₁ πStar) (s : S) :
    ∃ l : ℝ, Tendsto (fun k ↦ policyBregmanDiv ψ (πStar s) (π k s)) atTop (𝓝 l) := by
  let y : ℕ → ℝ := fun k ↦
    2 * γ * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖
  let z : ℕ → ℝ := fun k ↦ policyBregmanDiv ψ (πStar s) (π k s) - ∑ t ∈ Finset.range k, y t
  have hy_nn (k : ℕ) : 0 ≤ y k := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ₀) hη.le)
    (norm_nonneg _)
  have hsum_y : Summable y := hsum.mul_left (2 * γ * η)
  have hz_anti : Antitone z := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [z]
    rw [Finset.sum_range_succ]
    linarith [bregman_opt_step_diff_le hψ hη hπ₀ hseq hstar k s]
  have hz_bdd : BddBelow (Set.range z) := by
    refine ⟨-(∑' t, y t), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [z]
    have hx_nn := policyBregmanDiv_nonneg hψ (πStar s) (π k s) (hseq.mem_interior hψ hπ₀ k s)
    have hsum_le : ∑ t ∈ Finset.range k, y t ≤ ∑' t, y t :=
      hsum_y.sum_le_tsum (Finset.range k) (fun t _ ↦ hy_nn t)
    linarith
  have hz_lim : Tendsto z atTop (𝓝 (⨅ k, z k)) := tendsto_atTop_ciInf hz_anti hz_bdd
  have hy_lim : Tendsto (fun k ↦ ∑ t ∈ Finset.range k, y t) atTop (𝓝 (∑' t, y t)) :=
    hsum_y.hasSum.tendsto_sum_nat
  refine ⟨(⨅ k, z k) + ∑' t, y t, ?_⟩
  simpa only [z, sub_add_cancel] using hz_lim.add hy_lim

/-- Whenever $\|V^* - V^{\pi_k}\|_\infty \to 0$, every suboptimal action probability $b^{\pi_k}_s$
converges to $0$. -/
theorem suboptProb_tendsto_zero_of_summable {π : ℕ → S → PMF A}
    (hlim : Tendsto (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖)
      atTop (𝓝 0)) (s : S) :
    Tendsto (fun k ↦ suboptProb P r hγ₀ hγ₁ (π k) s) atTop (𝓝 0) := by
  by_cases hs : s ∈ nontrivialStates P r hγ₀ hγ₁
  · have hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty := ⟨s, hs⟩
    have hΔ := suboptGap_pos P r hγ₀ hγ₁ hS
    have hdiv : Tendsto (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ /
        suboptGap P r hγ₀ hγ₁ hS) atTop (𝓝 0) := by
      simpa only [zero_div] using hlim.div_const (suboptGap P r hγ₀ hγ₁ hS)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun k ↦ suboptProb_nonneg P r hγ₀ hγ₁ (π k) s) fun k ↦ ?_
    rw [le_div_iff₀' hΔ]
    refine (suboptGap_mul_suboptProb_le_optValue_sub P r hγ₀ hγ₁ hS (π k) s).trans ?_
    have h := norm_le_pi_norm (optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)) s
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  · simp only [suboptProb_eq_zero_of_notMem_nontrivialStates P r hγ₀ hγ₁ _ hs, tendsto_const_nhds]

/-- Under summable value errors $\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty < \infty$, the
optimal-action $\psi'$-spread $M_k(s) = \max_{a^* \in \mathcal{A}^*_s} \psi'(\pi_k(a^* \mid s))
- \min_{\tilde a^* \in \mathcal{A}^*_s} \psi'(\pi_k(\tilde a^* \mid s))$ is uniformly bounded
above over $k \ge 0$ at every state $s$. -/
theorem optScoreGapAt_bddAbove_of_summable (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 < η) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π)
    (hsum : Summable (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖))
    (s : S) :
    BddAbove (Set.range (fun k ↦ optScoreGapAt P r hγ₀ hγ₁ ψ π k s)) := by
  let g' := deriv (fun z ↦ (ψ z).toReal)
  have hconv0 := suboptProb_tendsto_zero_of_summable (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
    hsum.tendsto_atTop_zero s
  obtain ⟨T, hT⟩ :=
    (hconv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hstep (k : ℕ) (hk : T ≤ k) :
      optScoreGapAt P r hγ₀ hγ₁ ψ π (k + 1) s ≤
        optScoreGapAt P r hγ₀ hγ₁ ψ π k s +
          2 * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
    have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
    obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
      (fun aStar ↦ (π (k + 1) s aStar).toReal)
    obtain ⟨aMin, haMin_mem, haMin_eq⟩ := Finset.exists_mem_eq_inf' hopt_ne
      (fun aStar ↦ (π (k + 1) s aStar).toReal)
    have hcard_pos : (0 : ℝ) < ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) :=
      Nat.cast_pos.mpr hopt_ne.card_pos
    have hsum_opt : 1 / 2 < ∑ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s aStar).toReal := by
      have hlt := hT (k + 1) (by omega)
      rw [suboptProb_eq_one_sub_sum_opt] at hlt
      linarith
    have hmax_pos : 0 < (π (k + 1) s aMax).toReal := by
      have hle_sum : ∑ aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s aStar).toReal ≤
          ∑ _aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s aMax).toReal :=
        Finset.sum_le_sum fun aStar haStar ↦
          haMax_eq ▸ Finset.le_sup' (fun b ↦ (π (k + 1) s b).toReal) haStar
      have heq_card : ∑ _aStar ∈ optActionSet P r hγ₀ hγ₁ s, (π (k + 1) s aMax).toReal =
          ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (π (k + 1) s aMax).toReal := by simp
      nlinarith
    obtain ⟨ν, lam, hlam0, hlam_cs, hkkt⟩ := kkt_of_isPMDSeq hψ hπ₀ hseq k s
    have hlam_max : lam aMax = 0 := (mul_eq_zero.mp (hlam_cs aMax)).resolve_left hmax_pos.ne'
    have hq_diff : policyActionVal P r hγ₀ hγ₁ (π k) s aMax -
        policyActionVal P r hγ₀ hγ₁ (π k) s aMin ≤
        2 * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
      have hV1 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp haMax_mem
      have hV2 := (mem_optActionSet_iff P r hγ₀ hγ₁).mp haMin_mem
      have hqn := norm_optActionVal_sub_policyActionVal_le P r hγ₀ hγ₁ (π k)
      have hn1 : |optActionVal P r hγ₀ hγ₁ s aMax - policyActionVal P r hγ₀ hγ₁ (π k) s aMax| ≤
          γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
        have h := norm_le_pi_norm ((optActionVal P r hγ₀ hγ₁ -
          policyActionVal P r hγ₀ hγ₁ (π k)) s) aMax
        have hs := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ -
          policyActionVal P r hγ₀ hγ₁ (π k)) s
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at h
        exact h.trans (hs.trans hqn)
      have hn2 : |optActionVal P r hγ₀ hγ₁ s aMin - policyActionVal P r hγ₀ hγ₁ (π k) s aMin| ≤
          γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
        have h := norm_le_pi_norm ((optActionVal P r hγ₀ hγ₁ -
          policyActionVal P r hγ₀ hγ₁ (π k)) s) aMin
        have hs := norm_le_pi_norm (optActionVal P r hγ₀ hγ₁ -
          policyActionVal P r hγ₀ hγ₁ (π k)) s
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at h
        exact h.trans (hs.trans hqn)
      rw [abs_le] at hn1 hn2
      have hγ_le : γ * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hγ₁.le
      linarith
    have hg'_max : (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne
        (fun aStar ↦ g' (π (k + 1) s aStar).toReal) = g' (π (k + 1) s aMax).toReal := by
      refine le_antisymm (Finset.sup'_le hopt_ne _ fun aStar haStar ↦ ?_)
        (Finset.le_sup' (fun aStar ↦ g' (π (k + 1) s aStar).toReal) haMax_mem)
      exact deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ (k + 1) s aStar)
        (hseq.mem_interior hψ hπ₀ (k + 1) s aMax)
        (haMax_eq ▸ Finset.le_sup' (fun b ↦ (π (k + 1) s b).toReal) haStar)
    have hg'_min : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
        (fun aStar ↦ g' (π (k + 1) s aStar).toReal) = g' (π (k + 1) s aMin).toReal := by
      refine le_antisymm (Finset.inf'_le (fun aStar ↦ g' (π (k + 1) s aStar).toReal) haMin_mem)
        (Finset.le_inf' hopt_ne _ fun aStar haStar ↦ ?_)
      exact deriv_le_deriv_of_mem_interior hψ (hseq.mem_interior hψ hπ₀ (k + 1) s aMin)
        (hseq.mem_interior hψ hπ₀ (k + 1) s aStar)
        (haMin_eq ▸ Finset.inf'_le (fun b ↦ (π (k + 1) s b).toReal) haStar)
    rw [optScoreGapAt_def, optScoreGapAt_def]
    change (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun aStar ↦ g' (π (k + 1) s aStar).toReal) -
        (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ g' (π (k + 1) s aStar).toReal) ≤
        ((optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal) -
          (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal)) +
        2 * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖
    rw [hg'_max, hg'_min]
    have hk1 := hkkt aMax
    have hk2 := hkkt aMin
    change g' (π (k + 1) s aMax).toReal =
      g' (π k s aMax).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s aMax + lam aMax + ν at hk1
    change g' (π (k + 1) s aMin).toReal =
      g' (π k s aMin).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s aMin + lam aMin + ν at hk2
    have hsupk : g' (π k s aMax).toReal ≤
        (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal) :=
      Finset.le_sup' (fun aStar ↦ g' (π k s aStar).toReal) haMax_mem
    have hinfk : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne (fun aStar ↦ g' (π k s aStar).toReal) ≤
        g' (π k s aMin).toReal :=
      Finset.inf'_le (fun aStar ↦ g' (π k s aStar).toReal) haMin_mem
    have hmule : η * (policyActionVal P r hγ₀ hγ₁ (π k) s aMax -
        policyActionVal P r hγ₀ hγ₁ (π k) s aMin) ≤
        2 * η * ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := by
      have := mul_le_mul_of_nonneg_left hq_diff hη.le
      linarith
    linarith [hlam0 aMin]
  have htail (k : ℕ) (hk : T ≤ k) :
      optScoreGapAt P r hγ₀ hγ₁ ψ π k s ≤ optScoreGapAt P r hγ₀ hγ₁ ψ π T s +
        2 * η * ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π t)‖ := by
    have htele (m : ℕ) : optScoreGapAt P r hγ₀ hγ₁ ψ π (T + m) s ≤
        optScoreGapAt P r hγ₀ hγ₁ ψ π T s + 2 * η * ∑ t ∈ Finset.range (T + m),
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π t)‖ := by
      induction m with
      | zero =>
        simp only [Nat.add_zero, le_add_iff_nonneg_right]
        exact mul_nonneg (mul_nonneg (by norm_num) hη.le)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      | succ m ih =>
        have hstep' := hstep (T + m) (by omega)
        rw [← add_assoc, Finset.sum_range_succ, mul_add]
        linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine (htele m).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (Finset.range (T + m)) (fun _ _ ↦ norm_nonneg _))
      (mul_nonneg (by norm_num) hη.le)
  let B : ℝ := (∑ t ∈ Finset.range (T + 1), optScoreGapAt P r hγ₀ hγ₁ ψ π t s) +
    2 * η * ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π t)‖
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : T ≤ k
  · refine (htail k hk).trans ?_
    have hle_sum : optScoreGapAt P r hγ₀ hγ₁ ψ π T s ≤
        ∑ t ∈ Finset.range (T + 1), optScoreGapAt P r hγ₀ hγ₁ ψ π t s :=
      Finset.single_le_sum (fun t _ ↦ optScoreGapAt_nonneg P r hγ₀ hγ₁ ψ π t s)
        (Finset.mem_range.mpr (Nat.lt_succ_self T))
    linarith
  · have hlt : k < T + 1 := by omega
    have hle_sum : optScoreGapAt P r hγ₀ hγ₁ ψ π k s ≤
        ∑ t ∈ Finset.range (T + 1), optScoreGapAt P r hγ₀ hγ₁ ψ π t s :=
      Finset.single_le_sum (fun t _ ↦ optScoreGapAt_nonneg P r hγ₀ hγ₁ ψ π t s)
        (Finset.mem_range.mpr hlt)
    have htsum_nn : 0 ≤ 2 * η * ∑' t : ℕ,
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π t)‖ :=
      mul_nonneg (mul_nonneg (by norm_num) hη.le) (tsum_nonneg fun _ ↦ norm_nonneg _)
    linarith

private lemma limit_opt_mem_interior_of_gt1 (hψ : IsAdmissiblePotential ψ)
    {π : ℕ → S → PMF A} {πInf : S → PMF A} {φ : ℕ → ℕ}
    (hsub : ∀ s : S, ∀ a : A, Tendsto (fun i ↦ (π (φ i) s a).toReal) atTop (𝓝 (πInf s a).toReal))
    (hopt : IsOptimalPolicy P r hγ₀ hγ₁ πInf)
    (hM_bdd : ∀ s : S, BddAbove (Set.range (fun k ↦ optScoreGapAt P r hγ₀ hγ₁ ψ π k s)))
    (hint : ∀ k : ℕ, ∀ s : S, ∀ a : A, (π k s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    {s : S} (hs : s ∈ statesGt1 P r hγ₀ hγ₁) {aStar : A}
    (haStar : aStar ∈ optActionSet P r hγ₀ hγ₁ s) :
    (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} := by
  classical
  by_contra hnot
  have hIcc : (πInf s aStar).toReal ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (πInf s) aStar)⟩
  have hor : (πInf s aStar).toReal = 0 ∨ (πInf s aStar).toReal = 1 := by
    rcases eq_or_lt_of_le hIcc.1 with h0 | h0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hIcc.2 with h1 | h1
      · exact Or.inr h1
      · exact (hnot (hψ.Ioo_subset_interior_dom ⟨h0, h1⟩)).elim
  let g' := deriv (fun z ↦ (ψ z).toReal)
  obtain ⟨B, hB⟩ := hM_bdd s
  have hM_le (i : ℕ) : optScoreGapAt P r hγ₀ hγ₁ ψ π (φ i) s ≤ B := hB ⟨φ i, rfl⟩
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  rcases hor with hzero | hone
  · have h0_not : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := hzero ▸ hnot
    have hpos_i : ∀ i : ℕ, 0 < (π (φ i) s aStar).toReal := fun i ↦
      zero_lt_of_notMem_interior hψ h0_not (hint (φ i) s aStar)
    have hgt : Tendsto (fun i ↦ (π (φ i) s aStar).toReal) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hzero] using hsub s aStar,
        Eventually.of_forall hpos_i⟩
    have hbot : Tendsto (fun i ↦ g' (π (φ i) s aStar).toReal) atTop atBot :=
      (tendsto_deriv_nhdsGT_zero_atBot hψ h0_not).comp hgt
    have hsum_opt : Tendsto (fun i ↦ ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π (φ i) s a).toReal)
        atTop (𝓝 1) := by
      have hopt_eq : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (πInf s a).toReal = 1 := by
        have hzero_sub := (isOptimalPolicy_iff_subopt_eq_zero P r hγ₀ hγ₁).mp hopt s
        have hpart := (Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s)
          (fun a ↦ (πInf s a).toReal)).symm
        rw [PMF.sum_toReal_eq_one, Finset.sum_eq_zero (fun a ha ↦
          hzero_sub a (Finset.mem_compl.mp ha)), add_zero] at hpart
        exact hpart.symm
      rw [← hopt_eq]
      exact tendsto_finsetSum _ fun a _ ↦ hsub s a
    have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmax_ge : ∀ᶠ i in atTop, 1 / (2 * (Fintype.card A : ℝ)) ≤
        (optActionSet P r hγ₀ hγ₁ s).sup' hopt_ne (fun a ↦ (π (φ i) s a).toReal) := by
      refine (hsum_opt.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun i hi ↦ ?_
      obtain ⟨aMax, -, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
        (fun a ↦ (π (φ i) s a).toReal)
      rw [haMax_eq]
      have hcard_le : ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) ≤ (Fintype.card A : ℝ) := by
        exact_mod_cast (optActionSet P r hγ₀ hγ₁ s).card_le_univ
      have hsum_le : ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π (φ i) s a).toReal ≤
          (Fintype.card A : ℝ) * (π (φ i) s aMax).toReal := by
        calc ∑ a ∈ optActionSet P r hγ₀ hγ₁ s, (π (φ i) s a).toReal
            ≤ ∑ _a ∈ optActionSet P r hγ₀ hγ₁ s, (π (φ i) s aMax).toReal :=
              Finset.sum_le_sum fun a ha ↦
                haMax_eq ▸ Finset.le_sup' (fun b ↦ (π (φ i) s b).toReal) ha
          _ = ((optActionSet P r hγ₀ hγ₁ s).card : ℝ) * (π (φ i) s aMax).toReal := by simp
          _ ≤ (Fintype.card A : ℝ) * (π (φ i) s aMax).toReal :=
              mul_le_mul_of_nonneg_right hcard_le ENNReal.toReal_nonneg
      rw [div_le_iff₀' (by positivity)]
      linarith
    have hbot_ev : ∀ᶠ i in atTop,
        g' (π (φ i) s aStar).toReal < g' (1 / (2 * (Fintype.card A : ℝ))) - B - 1 :=
      hbot.eventually_lt_atBot _
    obtain ⟨i, hi_max, hi_bot⟩ := (hmax_ge.and hbot_ev).exists
    obtain ⟨aMax, haMax_mem, haMax_eq⟩ := Finset.exists_mem_eq_sup' hopt_ne
      (fun a ↦ (π (φ i) s a).toReal)
    rw [haMax_eq] at hi_max
    have hlow_int : 1 / (2 * (Fintype.card A : ℝ)) ∈ interior {x : ℝ | ψ x ≠ ⊤} := by
      have hge1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
      exact hψ.Ioo_subset_interior_dom ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    have hg'_low : g' (1 / (2 * (Fintype.card A : ℝ))) ≤ g' (π (φ i) s aMax).toReal :=
      deriv_le_deriv_of_mem_interior hψ hlow_int (hint (φ i) s aMax) hi_max
    have hM_ge : g' (π (φ i) s aMax).toReal - g' (π (φ i) s aStar).toReal ≤
        optScoreGapAt P r hγ₀ hγ₁ ψ π (φ i) s := by
      rw [optScoreGapAt_def]
      exact sub_le_sub
        (Finset.le_sup' (fun a ↦ g' (π (φ i) s a).toReal) haMax_mem)
        (Finset.inf'_le (fun a ↦ g' (π (φ i) s a).toReal) haStar)
    linarith [hM_le i]
  · have h1_not : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := hone ▸ hnot
    have hlt1_i : ∀ i : ℕ, (π (φ i) s aStar).toReal < 1 := fun i ↦
      lt_one_of_notMem_interior hψ h1_not (hint (φ i) s aStar)
    have hlt : Tendsto (fun i ↦ (π (φ i) s aStar).toReal) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hone] using hsub s aStar,
        Eventually.of_forall hlt1_i⟩
    have htop : Tendsto (fun i ↦ g' (π (φ i) s aStar).toReal) atTop atTop :=
      (tendsto_deriv_nhdsLT_one_atTop hψ h1_not).comp hlt
    rw [mem_statesGt1_iff] at hs
    obtain ⟨a2, ha2_mem, ha2_ne⟩ := Finset.exists_mem_ne hs aStar
    have ha2_zero : (πInf s a2).toReal = 0 := by
      have hle : (πInf s aStar).toReal + (πInf s a2).toReal ≤ ∑ a : A, (πInf s a).toReal := by
        have hsub2 : ({aStar, a2} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2
          (fun _ _ _ ↦ ENNReal.toReal_nonneg : ∀ a ∈ Finset.univ, a ∉ _ → 0 ≤ (πInf s a).toReal)
        rwa [Finset.sum_pair ha2_ne.symm] at hsum2
      rw [PMF.sum_toReal_eq_one, hone] at hle
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (πInf s a2).toReal)]
    have ha2_ev : ∀ᶠ i in atTop, (π (φ i) s a2).toReal ≤ 1 / 2 :=
      (hsub s a2).eventually (Iic_mem_nhds (by linarith : (πInf s a2).toReal < 1 / 2))
    have htop_ev : ∀ᶠ i in atTop, g' (1 / 2) + B + 1 < g' (π (φ i) s aStar).toReal :=
      htop.eventually_gt_atTop _
    obtain ⟨i, hi_a2, hi_top⟩ := (ha2_ev.and htop_ev).exists
    have hg'_a2 : g' (π (φ i) s a2).toReal ≤ g' (1 / 2) :=
      deriv_le_deriv_of_mem_interior hψ (hint (φ i) s a2)
        (hψ.Ioo_subset_interior_dom (by norm_num)) hi_a2
    have hM_ge : g' (π (φ i) s aStar).toReal - g' (π (φ i) s a2).toReal ≤
        optScoreGapAt P r hγ₀ hγ₁ ψ π (φ i) s := by
      rw [optScoreGapAt_def]
      exact sub_le_sub
        (Finset.le_sup' (fun a ↦ g' (π (φ i) s a).toReal) haStar)
        (Finset.inf'_le (fun a ↦ g' (π (φ i) s a).toReal) ha2_mem)
    linarith [hM_le i]

/-- **Summable-error policy convergence criterion**: if
$\sum_{k=0}^\infty \|V^* - V^{\pi_k}\|_\infty < \infty$, then $\pi_k$ converges coordinate-wise
to an optimal policy $\pi_\infty \in \Pi^*$ satisfying:
- $\pi_\infty(a' \mid s) = 0$ for all $s \in \mathcal{S}$ and $a' \notin \mathcal{A}^*_s$;
- $\pi_\infty(a^* \mid s) = 1$ for all $s \in \mathcal{S}_{=1}$ and $a^* \in \mathcal{A}^*_s$;
- $\pi_\infty(a^* \mid s) \in \mathrm{int}(\mathrm{dom}\,\psi)$ for all $s \in \mathcal{S}_{>1}$
  and $a^* \in \mathcal{A}^*_s$. -/
theorem summable_error_gives_policy_convergence (hψ : IsAdmissiblePotential ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π)
    (hsum : Summable (fun k ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖)) :
    ∃ πInf : S → PMF A,
      IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
      (∀ s : S, ∀ a : A,
        Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
      (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
      (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal = 1) ∧
      (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
        (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤}) := by
  classical
  let K : Set (S × A → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let seqPi : ℕ → S × A → ℝ := fun k p ↦ (π k p.1 p.2).toReal
  have hseq_mem (k : ℕ) : seqPi k ∈ K := fun p _ ↦ ⟨ENNReal.toReal_nonneg, by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π k p.1) p.2)⟩
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hseq_mem
  have hsub (s : S) (a : A) :
      Tendsto (fun i ↦ (π (φ i) s a).toReal) atTop (𝓝 (w (s, a))) :=
    (continuous_apply (s, a)).continuousAt.tendsto.comp hφ_lim
  have hw_nn (s : S) (a : A) : 0 ≤ w (s, a) := (hw_mem (s, a) (Set.mem_univ _)).1
  have hw_sum (s : S) : ∑ a : A, w (s, a) = 1 := by
    have hlim1 : Tendsto (fun i ↦ ∑ a : A, (π (φ i) s a).toReal) atTop (𝓝 (∑ a : A, w (s, a))) :=
      tendsto_finsetSum _ fun a _ ↦ hsub s a
    have hconst : (fun i : ℕ ↦ ∑ a : A, (π (φ i) s a).toReal) = fun _ ↦ 1 := by
      ext i; exact PMF.sum_toReal_eq_one (π (φ i) s)
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  let πInf : S → PMF A := fun s ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (w (s, a))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nn s a), hw_sum s, ENNReal.ofReal_one])
  have hπInf_toReal (s : S) (a : A) : (πInf s a).toReal = w (s, a) := by
    simp only [πInf, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (hw_nn s a)
  have hsub' (s : S) (a : A) :
      Tendsto (fun i ↦ (π (φ i) s a).toReal) atTop (𝓝 (πInf s a).toReal) := by
    rw [hπInf_toReal]; exact hsub s a
  have hoptInf : IsOptimalPolicy P r hγ₀ hγ₁ πInf := by
    rw [isOptimalPolicy_iff]
    ext s
    have hv1 := tendsto_randPolicyValue_of_tendsto P r hγ₀ hγ₁ hr hsub' s
    have hδ0 : Tendsto (fun i ↦ ‖optValue P r hγ₀ hγ₁ -
        randPolicyValue P r hγ₀ hγ₁ (π (φ i))‖) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero.comp hφ_mono.tendsto_atTop
    have hv2 : Tendsto (fun i ↦ randPolicyValue P r hγ₀ hγ₁ (π (φ i)) s) atTop
        (𝓝 (optValue P r hγ₀ hγ₁ s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ0
        (fun _ ↦ norm_nonneg _) fun i ↦ ?_
      have h := norm_le_pi_norm (optValue P r hγ₀ hγ₁ -
        randPolicyValue P r hγ₀ hγ₁ (π (φ i))) s
      rw [Pi.sub_apply, norm_sub_rev] at h
      exact h
    exact tendsto_nhds_unique hv1 hv2
  have hint := hseq.mem_interior hψ hπ₀
  have hM_bdd (s : S) := optScoreGapAt_bddAbove_of_summable hψ hη hπ₀ hseq hsum s
  have hgt1_int : ∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      (πInf s aStar).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤} := fun s hs aStar haStar ↦
    limit_opt_mem_interior_of_gt1 hψ hsub' hoptInf hM_bdd hint hs haStar
  have hsub_zero : ∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0 :=
    (isOptimalPolicy_iff_subopt_eq_zero P r hγ₀ hγ₁).mp hoptInf
  have heq1_one : ∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
      (πInf s aStar).toReal = 1 := by
    intro s hs aStar haStar
    rw [mem_statesEq1_iff] at hs
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hs
    have ha_eq : aStar = a₀ := by simpa [ha₀] using haStar
    subst ha_eq
    have hsum1 := PMF.sum_toReal_eq_one (πInf s)
    rw [← Finset.sum_add_sum_compl (optActionSet P r hγ₀ hγ₁ s), ha₀, Finset.sum_singleton]
      at hsum1
    have hcomp0 : ∑ a' ∈ ({aStar}ᶜ : Finset A), (πInf s a').toReal = 0 :=
      Finset.sum_eq_zero fun a' ha' ↦ hsub_zero s a' (by simpa [ha₀] using Finset.mem_compl.mp ha')
    linarith
  have hbreg_zero (s : S) :
      Tendsto (fun k ↦ policyBregmanDiv ψ (πInf s) (π k s)) atTop (𝓝 0) := by
    obtain ⟨l, hl⟩ := tendsto_policyBregmanDiv_of_summable hψ hη hπ₀ hseq hsum hoptInf s
    have hsub_b : Tendsto (fun i ↦ policyBregmanDiv ψ (πInf s) (π (φ i) s)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _a ∈ (Finset.univ : Finset A), (0 : ℝ) by simp]
      refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
      have ha_dom : ψ (πInf s a).toReal ≠ ⊤ := hψ.Icc_subset_dom ⟨ENNReal.toReal_nonneg, by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (πInf s) a)⟩
      exact tendsto_bregman1D_zero_of_tendsto hψ ha_dom (fun i ↦ hint (φ i) s a) (hsub' s a)
    have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop) hsub_b
    exact hl0 ▸ hl
  have hconv_all : ∀ s : S, ∀ a : A,
      Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal) := by
    intro s a
    by_cases ha : a ∈ optActionSet P r hγ₀ hγ₁ s
    · rcases mem_statesEq1_or_statesGt1 P r hγ₀ hγ₁ s with hs1 | hsgt1
      · have hone := heq1_one s hs1 a ha
        have hb0 := suboptProb_tendsto_zero_of_summable (P := P) (r := r) (hγ₀ := hγ₀)
          (hγ₁ := hγ₁) hsum.tendsto_atTop_zero s
        rw [mem_statesEq1_iff] at hs1
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hs1
        have ha_eq : a = a₀ := by simpa [ha₀] using ha
        subst ha_eq
        have heq_f : (fun k ↦ (π k s a).toReal) = fun k ↦ 1 - suboptProb P r hγ₀ hγ₁ (π k) s := by
          ext k
          rw [suboptProb_eq_one_sub_sum_opt, ha₀, Finset.sum_singleton]; ring
        rw [heq_f, hone]
        simpa only [sub_zero] using tendsto_const_nhds.sub hb0
      · have ha_int := hgt1_int s hsgt1 a ha
        by_contra hnot_lim
        rw [Metric.tendsto_atTop] at hnot_lim
        push Not at hnot_lim
        obtain ⟨ε, hε, hfreq⟩ := hnot_lim
        have hfreq' : ∃ᶠ k in atTop, (π k s a).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
            ε ≤ dist (π k s a).toReal (πInf s a).toReal :=
          (frequently_atTop.mpr hfreq).mono fun k hk ↦ ⟨⟨ENNReal.toReal_nonneg, by
            simpa only [ENNReal.toReal_one] using
              ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π k s) a)⟩, hk⟩
        let Sε : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {y : ℝ | ε ≤ dist y (πInf s a).toReal}
        have hSε_comp : IsCompact Sε := isCompact_Icc.inter_right
          (isClosed_le continuous_const (continuous_id.dist continuous_const))
        obtain ⟨ψSub, hψ_mono, hψ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq'
        obtain ⟨y, hy_mem, τ, hτ_mono, hτ_lim⟩ :=
          hSε_comp.tendsto_subseq (x := fun i ↦ (π (ψSub i) s a).toReal) hψ_mem
        have hbreg_coord :
            Tendsto (fun k ↦ bregman1D ψ (πInf s a).toReal (π k s a).toReal) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbreg_zero s)
            (fun k ↦ bregman1D_nonneg hψ (interior_subset ha_int) (hint k s a))
            (fun k ↦ bregman1D_le_policyBregmanDiv hψ (πInf s) (π k s) (hint k s) a)
        have hsub_eq := (eq_of_tendsto_bregman1D_zero hψ
          (fun _ ↦ interior_subset ha_int) tendsto_const_nhds (interior_subset ha_int)
          (fun j ↦ hint (ψSub (τ j)) s a) hτ_lim (hψ.Icc_subset_dom hy_mem.1)
          (Or.inl ha_int)
          (hbreg_coord.comp (hψ_mono.comp hτ_mono).tendsto_atTop)).2
        have hdist_ge : ε ≤ dist y (πInf s a).toReal := hy_mem.2
        rw [← hsub_eq, dist_self] at hdist_ge
        linarith
    · have hb0 := suboptProb_tendsto_zero_of_summable (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
        hsum.tendsto_atTop_zero s
      rw [hsub_zero s a ha]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb0
        (fun _ ↦ ENNReal.toReal_nonneg) fun k ↦ le_suboptProb_of_notMem P r hγ₀ hγ₁ (π k) ha
  exact ⟨πInf, hoptInf, hconv_all, hsub_zero, heq1_one, hgt1_int⟩

end SummableErrorPolicyConvergence

end Papers.arxiv_2607_11626
