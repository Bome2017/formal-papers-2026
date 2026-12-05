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

public import Papers.arxiv_2607_22982.NPG
public import Papers.arxiv_2607_22982.Visitation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tabular Sublinear Convergence of Natural Policy Gradient

Finite-time global $\mathcal{O}((H - h + 1)^2 / T)$ sublinear convergence of constant-stepsize
multiplicative Natural Policy Gradient with uniform initialization in tabular finite-horizon
nonstationary Markov decision processes (`arXiv:2607.22982v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_22982.NonstationaryMDP.log_npgNormalizer_sub_value_nonneg`,
  `stageLogZTerm`, `sum_stageLogZTerm_ge`: nonnegativity of the log-partition gap
  $\frac{1}{\eta} \log Z_t^h(s) - V^{\pi_t, h}(s)$ and its stagewise state-visitation sum bound.
- `Papers.arxiv_2607_22982.NonstationaryMDP.improvement_lower_bound`,
  `value_le_value_npgStep`, `improvement_lower_bound_npgIterates`: one-step policy-improvement
  lower bound $V^{\pi_{t+1}, h}(s) - V^{\pi_t, h}(s) \ge \frac{1}{\eta} \log Z_t^h(s) -
  V^{\pi_t, h}(s) \ge 0$ and monotonicity of policy values.
- `Papers.arxiv_2607_22982.NonstationaryMDP.klPotential`,
  `klPotential_uniformPolicy_le`, `klPotential_uniformPolicy_le_sub`, `valuePotential`,
  `valuePotential_le_triangular`, `valuePotential_le_sq`, `valuePotential_le_sub_sq`:
  trajectory-weighted KL potential $m_t^{h \to H}(s)$ and value potential $n_t^{h \to H}(s)$
  together with uniform-initialization and unit-reward bounds.
- `Papers.arxiv_2607_22982.NonstationaryMDP.value_sub_le_potential_diff`,
  `npg_global_convergence_of_congr`, `npg_global_convergence`,
  `npg_global_convergence_optValue`, `npg_global_convergence_stepsize`,
  `npg_global_convergence_eps`: one-step potential telescoping bound and global $\mathcal{O}(1/T)$
  convergence rates for tabular NPG.
- `Papers.arxiv_2607_22982.NonstationaryMDP.twoStageExample`,
  `twoStageExample_npg_convergence`: concrete two-stage MDP witness instantiating `HasUnitRewards`
  and `npg_global_convergence`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.22982v1`):
- Section `sec:tabular` (lines 394–468): `lem:ILB` (`improvement_lower_bound`), `thm:GC`
  (`npg_global_convergence`, `npg_global_convergence_optValue`,
  `npg_global_convergence_stepsize`, `npg_global_convergence_eps`).
- Section `app:Tabularlem` (lines 1463–1728): `lemma:logZi`
  (`log_npgNormalizer_sub_value_nonneg`), `lem:L` (`stageLogZTerm`, `sum_stageLogZTerm_ge`),
  proof of `lem:ILB`, `lem:m_0` (`klPotential`, `klPotential_uniformPolicy_le`), `lem:nk`
  (`valuePotential`, `valuePotential_le_triangular`, `valuePotential_le_sq`), and proof of
  `thm:GC` (`value_sub_le_potential_diff`, `npg_global_convergence_of_congr`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory

namespace Papers.arxiv_2607_22982

namespace NonstationaryMDP

/-! ### Partition Function Lower Bound and Stagewise Visitation Sum -/

section ImprovementLowerBound

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Nonnegativity of the NPG log-partition excess over the current value function: for every
policy `π`, step size $\eta > 0$, stage $h \le H$, and state $s$,
$0 \le \frac{1}{\eta} \log Z^h(s) - V^{\pi, h}(s)$. -/
theorem log_npgNormalizer_sub_value_nonneg (π : NonstationaryPolicy S A) {η : ℝ} (hη : 0 < η)
    {h : ℕ} (hhH : h ≤ M.horizon) (s : S) :
    0 ≤ η⁻¹ * Real.log (M.npgNormalizer π η h s) - M.value π h s := by
  have hid := M.pmdObjective_real_eq_log_normalizer_sub_actionKL π η h s (Set.Subset.refl _)
  rw [actionKL_self, ENNReal.toReal_zero, sub_zero, ← M.value_eq_sum_qValue π hhH s] at hid
  have hle : η * M.value π h s ≤ Real.log (M.npgNormalizer π η h s) := by
    linarith [(ENNReal.toReal_nonneg : 0 ≤ (actionKL (π h s) (M.npgStep π η h s)).toReal)]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hη.le)
  rw [inv_mul_cancel_left₀ hη.ne'] at hmul
  exact sub_nonneg.2 hmul

/-- Stagewise visitation-weighted log-partition excess
$F_l = \sum_{\tilde{s} \in \mathcal{S}} d_s^{h \to l, \pi_{\mathrm{next}}}(\tilde{s})
(\frac{1}{\eta} \log Z^l(\tilde{s}) - V^{\pi, l}(\tilde{s}))$. -/
def stageLogZTerm (π πNext : NonstationaryPolicy S A) (η : ℝ) (h l : ℕ) (s : S) : ℝ :=
  ∑ s' : S, (M.stateVisitation πNext h l s s').toReal *
    (η⁻¹ * Real.log (M.npgNormalizer π η l s') - M.value π l s')

lemma stageLogZTerm_def (π πNext : NonstationaryPolicy S A) (η : ℝ) (h l : ℕ) (s : S) :
    M.stageLogZTerm π πNext η h l s =
      ∑ s' : S, (M.stateVisitation πNext h l s s').toReal *
        (η⁻¹ * Real.log (M.npgNormalizer π η l s') - M.value π l s') := by
  rfl

/-- Summing `stageLogZTerm` across horizons $l \in \{h, \dots, H\}$ dominates the initial-stage
log-partition excess $\frac{1}{\eta} \log Z^h(s) - V^{\pi, h}(s)$. -/
theorem sum_stageLogZTerm_ge (π πNext : NonstationaryPolicy S A) {η : ℝ} (hη : 0 < η)
    {h : ℕ} (hhH : h ≤ M.horizon) (s : S) :
    η⁻¹ * Real.log (M.npgNormalizer π η h s) - M.value π h s ≤
      ∑ l ∈ Finset.Icc h M.horizon, M.stageLogZTerm π πNext η h l s := by
  classical
  have hh_mem : h ∈ Finset.Icc h M.horizon := Finset.mem_Icc.2 ⟨le_rfl, hhH⟩
  rw [← Finset.add_sum_erase _ _ hh_mem]
  have hfirst : M.stageLogZTerm π πNext η h h s =
      η⁻¹ * Real.log (M.npgNormalizer π η h s) - M.value π h s := by
    rw [stageLogZTerm_def]
    simp only [toReal_stateVisitation_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hrest : 0 ≤ ∑ l ∈ (Finset.Icc h M.horizon).erase h, M.stageLogZTerm π πNext η h l s := by
    refine Finset.sum_nonneg fun l hl ↦ ?_
    have hlH : l ≤ M.horizon := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hl)).2
    rw [stageLogZTerm_def]
    exact Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (M.log_npgNormalizer_sub_value_nonneg π hη hlH s')
  linarith

/-- Expected advantage of a full-support policy `π` against an arbitrary action law `p : PMF A`
expressed via the multiplicative NPG log-ratio identity and `actionKL` differences. -/
private lemma sum_pmf_mul_advantage_eq {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : η ≠ 0) {l : ℕ} (hl1 : 1 ≤ l)
    (hlH : l ≤ M.horizon) (s' : S) (p : PMF A) :
    ∑ a : A, (p a).toReal * M.advantage π l s' a =
      η⁻¹ * ((actionKL p (π l s')).toReal - (actionKL p (M.npgStep π η l s')).toReal) +
        (η⁻¹ * Real.log (M.npgNormalizer π η l s') - M.value π l s') := by
  have hπNext : FullSupportPolicy M.horizon (M.npgStep π η) := M.fullSupportPolicy_npgStep hπ η
  have hsub1 : p.support ⊆ (π l s').support := fun a _ ↦ hπ.mem_support hl1 hlH s' a
  have hsub2 : p.support ⊆ (M.npgStep π η l s').support :=
    fun a _ ↦ hπNext.mem_support hl1 hlH s' a
  rw [toReal_actionKL_eq_discreteKLDiv hsub1, toReal_actionKL_eq_discreteKLDiv hsub2,
    discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hterm : ∀ a : A,
      (p a).toReal * M.advantage π l s' a =
        η⁻¹ * ((p a).toReal * Real.log ((p a).toReal / (π l s' a).toReal) -
          (p a).toReal * Real.log ((p a).toReal / (M.npgStep π η l s' a).toReal)) +
        (p a).toReal * (η⁻¹ * Real.log (M.npgNormalizer π η l s') - M.value π l s') := by
    intro a
    rw [advantage_def, M.qValue_eq_one_div_eta_log_npgStep hπ hη hl1 hlH s' a]
    by_cases hpa0 : (p a).toReal = 0
    · simp [hpa0]
    · have hp_pos : 0 < (p a).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpa0)
      have hπ_pos : 0 < (π l s' a).toReal := fullSupportPolicy_iff.1 hπ l hl1 hlH s' a
      have hnext_pos : 0 < (M.npgStep π η l s' a).toReal :=
        fullSupportPolicy_iff.1 hπNext l hl1 hlH s' a
      have hZ_pos : 0 < M.npgNormalizer π η l s' := M.npgNormalizer_pos π η l s'
      have hratio :
          ((M.npgStep π η l s' a).toReal * M.npgNormalizer π η l s') / (π l s' a).toReal =
            ((p a).toReal / (π l s' a).toReal) /
              ((p a).toReal / (M.npgStep π η l s' a).toReal) *
                M.npgNormalizer π η l s' := by
        field_simp [hp_pos.ne', hπ_pos.ne', hnext_pos.ne']
      have hq1 : 0 < (p a).toReal / (π l s' a).toReal := div_pos hp_pos hπ_pos
      have hq2 : 0 < (p a).toReal / (M.npgStep π η l s' a).toReal := div_pos hp_pos hnext_pos
      rw [hratio, Real.log_mul (div_pos hq1 hq2).ne' hZ_pos.ne',
        Real.log_div hq1.ne' hq2.ne']
      ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- One-step policy-improvement lower bound for multiplicative NPG: if `π` has full action support
across stages $1 \le i \le H$ and $\eta > 0$, then for every $1 \le h \le H$ and state $s$,
$0 \le \frac{1}{\eta} \log Z^h(s) - V^{\pi, h}(s) \le V^{\pi_{\mathrm{next}}, h}(s) -
V^{\pi, h}(s)$. -/
theorem improvement_lower_bound {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : 0 < η) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    0 ≤ η⁻¹ * Real.log (M.npgNormalizer π η h s) - M.value π h s ∧
      η⁻¹ * Real.log (M.npgNormalizer π η h s) - M.value π h s ≤
        M.value (M.npgStep π η) h s - M.value π h s := by
  refine ⟨M.log_npgNormalizer_sub_value_nonneg π hη hhH s, ?_⟩
  rw [M.performanceDifference (M.npgStep π η) π (by omega) s]
  refine (M.sum_stageLogZTerm_ge π (M.npgStep π η) hη hhH s).trans
    (Finset.sum_le_sum fun l hl ↦ ?_)
  have hl1 : 1 ≤ l := le_trans hh1 (Finset.mem_Icc.1 hl).1
  have hlH : l ≤ M.horizon := (Finset.mem_Icc.1 hl).2
  rw [stageLogZTerm_def]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [M.sum_pmf_mul_advantage_eq hπ hη.ne' hl1 hlH s' (M.npgStep π η l s'),
    actionKL_self, ENNReal.toReal_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  linarith [mul_nonneg (inv_nonneg.2 hη.le)
    (ENNReal.toReal_nonneg : 0 ≤ (actionKL (M.npgStep π η l s') (π l s')).toReal)]

/-- Monotonicity of policy values under a single NPG step from a full-support policy. -/
theorem value_le_value_npgStep {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : 0 < η) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    M.value π h s ≤ M.value (M.npgStep π η) h s := by
  linarith [M.improvement_lower_bound hπ hη hh1 hhH s]

/-- One-step policy-improvement lower bound specialized along constant-stepsize `npgIterates`
initialized at a full-support policy `π₀`. -/
theorem improvement_lower_bound_npgIterates {π₀ : NonstationaryPolicy S A}
    (hπ₀ : FullSupportPolicy M.horizon π₀) {η : ℝ} (hη : 0 < η) (t : ℕ) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    0 ≤ η⁻¹ * Real.log (M.npgNormalizer (M.npgIterates π₀ (fun _ ↦ η) t) η h s) -
        M.value (M.npgIterates π₀ (fun _ ↦ η) t) h s ∧
      η⁻¹ * Real.log (M.npgNormalizer (M.npgIterates π₀ (fun _ ↦ η) t) η h s) -
        M.value (M.npgIterates π₀ (fun _ ↦ η) t) h s ≤
        M.value (M.npgIterates π₀ (fun _ ↦ η) (t + 1)) h s -
          M.value (M.npgIterates π₀ (fun _ ↦ η) t) h s := by
  rw [npgIterates_succ]
  exact M.improvement_lower_bound (M.fullSupportPolicy_npgIterates hπ₀ (fun _ ↦ η) t)
    hη hh1 hhH s

end ImprovementLowerBound

/-! ### Trajectory-Weighted KL and Value Potentials -/

section KLPotentialCore

variable {S A : Type*} [Fintype S] (M : NonstationaryMDP S A)

/-- Trajectory-weighted KL potential
$m^{h \to H}(s) = \sum_{i = h}^H \sum_{\tilde{s} \in \mathcal{S}}
d_s^{h \to i, \pi^\star}(\tilde{s})\, D_{\mathrm{KL}}(\pi^{\star, i}(\cdot \mid \tilde{s}) \Vert
\pi^i(\cdot \mid \tilde{s}))$. -/
def klPotential (πStar π : NonstationaryPolicy S A) (h : ℕ) (s : S) : ℝ :=
  ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
    (M.stateVisitation πStar h i s s').toReal * (actionKL (πStar i s') (π i s')).toReal

lemma klPotential_def (πStar π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    M.klPotential πStar π h s =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
        (M.stateVisitation πStar h i s s').toReal * (actionKL (πStar i s') (π i s')).toReal := by
  rfl

/-- Nonnegativity of the trajectory-weighted KL potential `klPotential`. -/
lemma klPotential_nonneg (πStar π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    0 ≤ M.klPotential πStar π h s := by
  rw [klPotential_def]
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Policy congruence in the second policy argument of `klPotential` across active horizons
$1 \le j \le H$. -/
private lemma klPotential_congr_right (πStar : NonstationaryPolicy S A)
    {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h : ℕ} (hh1 : 1 ≤ h) (s : S) :
    M.klPotential πStar π₁ h s = M.klPotential πStar π₂ h s := by
  rw [klPotential_def, klPotential_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [heq i (le_trans hh1 (Finset.mem_Icc.1 hi).1) (Finset.mem_Icc.1 hi).2 s']

end KLPotentialCore

section PotentialBounds

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- Under uniform initialization $\pi_0 = \mathrm{Unif}(\mathcal{A})$, for any reference policy
$\pi^\star$, integer $j < H$, and state $s$,
$m_0^{H - j \to H}(s) \le (j + 1) \log |\mathcal{A}|$. -/
theorem klPotential_uniformPolicy_le [Nonempty A] (πStar : NonstationaryPolicy S A)
    {j : ℕ} (hj : j < M.horizon) (s : S) :
    M.klPotential πStar (uniformPolicy S A) (M.horizon - j) s ≤
      ((j : ℝ) + 1) * Real.log (Fintype.card A) := by
  rw [klPotential_def]
  have hcard : ((Finset.Icc (M.horizon - j) M.horizon).card : ℝ) = (j : ℝ) + 1 := by
    have hnat : (Finset.Icc (M.horizon - j) M.horizon).card = j + 1 := by
      rw [Nat.card_Icc]; omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.log (Fintype.card A)) fun i _ ↦ ?_).trans_eq ?_
  · calc
      ∑ s' : S, (M.stateVisitation πStar (M.horizon - j) i s s').toReal *
          (actionKL (πStar i s') (uniformPolicy S A i s')).toReal
        ≤ ∑ s' : S, (M.stateVisitation πStar (M.horizon - j) i s s').toReal *
            Real.log (Fintype.card A) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
            (toReal_actionKL_uniformPolicy_le (πStar i s') i s') ENNReal.toReal_nonneg
      _ = Real.log (Fintype.card A) := by
          rw [← Finset.sum_mul, M.sum_toReal_stateVisitation, one_mul]
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Horizon-indexed form of `klPotential_uniformPolicy_le`: for $1 \le h \le H$,
$m_0^{h \to H}(s) \le (H - h + 1) \log |\mathcal{A}|$. -/
theorem klPotential_uniformPolicy_le_sub [Nonempty A] (πStar : NonstationaryPolicy S A)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.klPotential πStar (uniformPolicy S A) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) := by
  have hj : M.horizon - h < M.horizon := Nat.sub_lt (by omega) hh1
  have hsub : M.horizon - (M.horizon - h) = h := Nat.sub_sub_self hhH
  have hcast : ((M.horizon - h : ℕ) : ℝ) + 1 = (M.horizon : ℝ) - (h : ℝ) + 1 := by
    rw [Nat.cast_sub hhH]
  have hbound := M.klPotential_uniformPolicy_le πStar hj s
  rwa [hsub, hcast] at hbound

/-- Trajectory-weighted value potential
$n^{h \to H}(s) = \sum_{i = h}^H \sum_{\tilde{s} \in \mathcal{S}}
d_s^{h \to i, \pi^\star}(\tilde{s})\, V^{\pi, i}(\tilde{s})$. -/
def valuePotential (πStar π : NonstationaryPolicy S A) (h : ℕ) (s : S) : ℝ :=
  ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
    (M.stateVisitation πStar h i s s').toReal * M.value π i s'

lemma valuePotential_def (πStar π : NonstationaryPolicy S A) (h : ℕ) (s : S) :
    M.valuePotential πStar π h s =
      ∑ i ∈ Finset.Icc h M.horizon, ∑ s' : S,
        (M.stateVisitation πStar h i s s').toReal * M.value π i s' := by
  rfl

/-- Nonnegativity of `valuePotential` under unit-interval rewards for $1 \le h$. -/
lemma valuePotential_nonneg (hR : HasUnitRewards M) (πStar π : NonstationaryPolicy S A)
    {h : ℕ} (hh1 : 1 ≤ h) (s : S) :
    0 ≤ M.valuePotential πStar π h s := by
  rw [valuePotential_def]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun s' _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (M.value_nonneg hR π
    (le_trans hh1 (Finset.mem_Icc.1 hi).1)
    (le_trans (Finset.mem_Icc.1 hi).2 (Nat.le_succ _)) s')

/-- Policy congruence in the second policy argument of `valuePotential` across active horizons
$1 \le j \le H$. -/
private lemma valuePotential_congr_right (πStar : NonstationaryPolicy S A)
    {π₁ π₂ : NonstationaryPolicy S A}
    (heq : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, π₁ j s = π₂ j s) {h : ℕ} (hh1 : 1 ≤ h) (s : S) :
    M.valuePotential πStar π₁ h s = M.valuePotential πStar π₂ h s := by
  rw [valuePotential_def, valuePotential_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [M.value_congr heq (le_trans hh1 (Finset.mem_Icc.1 hi).1) s']

/-- Arithmetic evaluation $\sum_{i = H - j}^H (H - i + 1) = \frac{(j + 1)(j + 2)}{2}$ for
$j \le H$. -/
private lemma sum_Icc_horizon_sub {H j : ℕ} (hj : j ≤ H) :
    ∑ i ∈ Finset.Icc (H - j) H, ((H : ℝ) - (i : ℝ) + 1) =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
  induction j with
  | zero =>
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero]
      ring
  | succ j ih =>
      have hins : Finset.Icc (H - (j + 1)) H =
          insert (H - (j + 1)) (Finset.Icc (H - j) H) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : H - (j + 1) ∉ Finset.Icc (H - j) H := by
        simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hj), Nat.cast_sub hj,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Triangular upper bound on the value potential under unit-interval rewards: for $j < H$,
$n^{H - j \to H}(s) \le \frac{(j + 1)(j + 2)}{2}$. -/
theorem valuePotential_le_triangular (hR : HasUnitRewards M) (πStar π : NonstationaryPolicy S A)
    {j : ℕ} (hj : j < M.horizon) (s : S) :
    M.valuePotential πStar π (M.horizon - j) s ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
  rw [valuePotential_def]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (sum_Icc_horizon_sub hj.le)
  have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.1 hi).1; omega
  have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
  calc
    ∑ s' : S, (M.stateVisitation πStar (M.horizon - j) i s s').toReal * M.value π i s'
      ≤ ∑ s' : S, (M.stateVisitation πStar (M.horizon - j) i s s').toReal *
          ((M.horizon : ℝ) - (i : ℝ) + 1) :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (M.value_le_horizon_sub_add_one hR π hi1 hiH s') ENNReal.toReal_nonneg
    _ = (M.horizon : ℝ) - (i : ℝ) + 1 := by
        rw [← Finset.sum_mul, M.sum_toReal_stateVisitation, one_mul]

/-- Quadratic upper bound on the value potential under unit-interval rewards: for $j < H$,
$n^{H - j \to H}(s) \le (j + 1)^2$. -/
theorem valuePotential_le_sq (hR : HasUnitRewards M) (πStar π : NonstationaryPolicy S A)
    {j : ℕ} (hj : j < M.horizon) (s : S) :
    M.valuePotential πStar π (M.horizon - j) s ≤ ((j : ℝ) + 1) ^ 2 := by
  refine (M.valuePotential_le_triangular hR πStar π hj s).trans ?_
  have hdiff : ((j : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 =
      (j : ℝ) * ((j : ℝ) + 1) / 2 := by ring
  linarith [show 0 ≤ (j : ℝ) * ((j : ℝ) + 1) / 2 by positivity]

/-- Horizon-indexed quadratic upper bound on `valuePotential`: under unit-interval rewards, for
$1 \le h \le H$, $n^{h \to H}(s) \le (H - h + 1)^2$. -/
theorem valuePotential_le_sub_sq (hR : HasUnitRewards M) (πStar π : NonstationaryPolicy S A)
    {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.valuePotential πStar π h s ≤ ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 := by
  have hj : M.horizon - h < M.horizon := Nat.sub_lt (by omega) hh1
  have hsub : M.horizon - (M.horizon - h) = h := Nat.sub_sub_self hhH
  have hcast : ((M.horizon - h : ℕ) : ℝ) + 1 = (M.horizon : ℝ) - (h : ℝ) + 1 := by
    rw [Nat.cast_sub hhH]
  have hbound := M.valuePotential_le_sq hR πStar π hj s
  rwa [hsub, hcast] at hbound

end PotentialBounds

/-! ### Global Sublinear Convergence of Tabular NPG -/

section GlobalConvergence

variable {S A : Type*} [Fintype S] [Fintype A] (M : NonstationaryMDP S A)

/-- One-step potential telescoping bound for multiplicative NPG: for any full-support policy `π`,
step size $\eta > 0$, comparator policy $\pi^\star$, stage $1 \le h \le H$, and state $s$,
$V^{\pi^\star, h}(s) - V^{\pi, h}(s) \le \frac{1}{\eta}(m^{h \to H}_{\pi}(s) -
m^{h \to H}_{\pi_{\mathrm{next}}}(s)) + (n^{h \to H}_{\pi_{\mathrm{next}}}(s) -
n^{h \to H}_{\pi}(s))$. -/
theorem value_sub_le_potential_diff {π : NonstationaryPolicy S A}
    (hπ : FullSupportPolicy M.horizon π) {η : ℝ} (hη : 0 < η)
    (πStar : NonstationaryPolicy S A) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.value πStar h s - M.value π h s ≤
      η⁻¹ * (M.klPotential πStar π h s - M.klPotential πStar (M.npgStep π η) h s) +
        (M.valuePotential πStar (M.npgStep π η) h s - M.valuePotential πStar π h s) := by
  rw [M.performanceDifference πStar π (by omega) s, klPotential_def, klPotential_def,
    valuePotential_def, valuePotential_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := le_trans hh1 (Finset.mem_Icc.1 hi).1
  have hiH : i ≤ M.horizon := (Finset.mem_Icc.1 hi).2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [M.sum_pmf_mul_advantage_eq hπ hη.ne' hi1 hiH s' (πStar i s')]
  have hle :
      (M.stateVisitation πStar h i s s').toReal *
          (η⁻¹ * ((actionKL (πStar i s') (π i s')).toReal -
              (actionKL (πStar i s') (M.npgStep π η i s')).toReal) +
            (η⁻¹ * Real.log (M.npgNormalizer π η i s') - M.value π i s')) ≤
        (M.stateVisitation πStar h i s s').toReal *
          (η⁻¹ * ((actionKL (πStar i s') (π i s')).toReal -
              (actionKL (πStar i s') (M.npgStep π η i s')).toReal) +
            (M.value (M.npgStep π η) i s' - M.value π i s')) := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    linarith [(M.improvement_lower_bound hπ hη hi1 hiH s').2]
  exact hle.trans_eq (by ring)

/-- Telescoping sum helper $\sum_{t = 0}^{T - 1} (\Phi(t) - \Phi(t + 1)) = \Phi(0) - \Phi(T)$. -/
private lemma sum_range_sub_succ (Φ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) = Φ 0 - Φ T := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Global convergence of constant-stepsize NPG for any policy sequence `πSeq` agreeing on active
horizons $1 \le j \le H$ with uniform initialization at $t = 0$ and `npgStep` updates for all
$t \ge 0$: for every comparator policy `πStar`, iteration count $T \ge 1$, stage $1 \le h \le H$,
and state $s$,
$V^{\pi^\star, h}(s) - V^{\pi_T, h}(s) \le \frac{(H - h + 1) \log |\mathcal{A}|}{\eta T} +
\frac{(H - h + 1)^2}{T}$. -/
theorem npg_global_convergence_of_congr [Nonempty A] (hR : HasUnitRewards M) {η : ℝ}
    (hη : 0 < η) {πSeq : ℕ → NonstationaryPolicy S A}
    (hInit : ∀ j, 1 ≤ j → j ≤ M.horizon → ∀ s, πSeq 0 j s = uniformPolicy S A j s)
    (hStep : ∀ t j, 1 ≤ j → j ≤ M.horizon → ∀ s, πSeq (t + 1) j s = M.npgStep (πSeq t) η j s)
    (πStar : NonstationaryPolicy S A) {T : ℕ} (hT : 1 ≤ T) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    M.value πStar h s - M.value (πSeq T) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) / (η * (T : ℝ)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) := by
  have hFull : ∀ t : ℕ, FullSupportPolicy M.horizon (πSeq t) := fun t ↦ by
    induction t with
    | zero =>
        exact (fullSupportPolicy_uniformPolicy S A M.horizon).congr
          fun j hj1 hjH s' ↦ (hInit j hj1 hjH s').symm
    | succ t ih =>
        exact (M.fullSupportPolicy_npgStep ih η).congr
          fun j hj1 hjH s' ↦ (hStep t j hj1 hjH s').symm
  have hmono : ∀ t < T, ∀ s' : S, M.value (πSeq t) h s' ≤ M.value (πSeq (t + 1)) h s' :=
    fun t _ s' ↦ by
      linarith [M.value_le_value_npgStep (hFull t) hη hh1 hhH s',
        M.value_congr (fun j hj1 hjH u ↦ (hStep t j hj1 hjH u).symm) hh1 s']
  let Φ : ℕ → ℝ := fun t ↦
    η⁻¹ * M.klPotential πStar (πSeq t) h s - M.valuePotential πStar (πSeq t) h s
  have hstep_le : ∀ t : ℕ, M.value πStar h s - M.value (πSeq t) h s ≤ Φ t - Φ (t + 1) :=
    fun t ↦ by
      have hpot := M.value_sub_le_potential_diff (hFull t) hη πStar hh1 hhH s
      rw [M.klPotential_congr_right πStar (fun j hj1 hjH u ↦ (hStep t j hj1 hjH u).symm) hh1 s,
        M.valuePotential_congr_right πStar
          (fun j hj1 hjH u ↦ (hStep t j hj1 hjH u).symm) hh1 s] at hpot
      dsimp only [Φ]
      linarith
  have hsum_gap :
      (T : ℝ) * (M.value πStar h s - M.value (πSeq T) h s) ≤ Φ 0 - Φ T := by
    calc
      (T : ℝ) * (M.value πStar h s - M.value (πSeq T) h s)
        = ∑ _t ∈ Finset.range T, (M.value πStar h s - M.value (πSeq T) h s) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (M.value πStar h s - M.value (πSeq t) h s) :=
            Finset.sum_le_sum fun t ht ↦
              M.gap_mono_of_value_mono hmono πStar (Nat.le_of_lt (Finset.mem_range.1 ht)) s
      _ ≤ ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) := Finset.sum_le_sum fun t _ ↦ hstep_le t
      _ = Φ 0 - Φ T := sum_range_sub_succ Φ T
  have hkl0 : M.klPotential πStar (πSeq 0) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) := by
    rw [M.klPotential_congr_right πStar hInit hh1 s]
    exact M.klPotential_uniformPolicy_le_sub πStar hh1 hhH s
  have hΦ_bound : Φ 0 - Φ T ≤
      η⁻¹ * (((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 := by
    dsimp only [Φ]
    linarith [mul_le_mul_of_nonneg_left hkl0 (inv_nonneg.2 hη.le),
      mul_nonneg (inv_nonneg.2 hη.le) (M.klPotential_nonneg πStar (πSeq T) h s),
      M.valuePotential_nonneg hR πStar (πSeq 0) hh1 s,
      M.valuePotential_le_sub_sq hR πStar (πSeq T) hh1 hhH s]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiv : M.value πStar h s - M.value (πSeq T) h s ≤
      (η⁻¹ * (((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2) / (T : ℝ) :=
    (le_div_iff₀' hT_pos).2 (hsum_gap.trans hΦ_bound)
  rwa [add_div, inv_mul_eq_div, div_div] at hdiv

/-- Finite-time global convergence of constant-stepsize tabular NPG starting from the uniform
policy: for every comparator policy `πStar`, iteration $T \ge 1$, stage $1 \le h \le H$, and
state $s$,
$V^{\pi^\star, h}(s) - V^{\pi_T, h}(s) \le \frac{(H - h + 1) \log |\mathcal{A}|}{\eta T} +
\frac{(H - h + 1)^2}{T}$. -/
theorem npg_global_convergence [Nonempty A] (hR : HasUnitRewards M) {η : ℝ} (hη : 0 < η)
    (πStar : NonstationaryPolicy S A) {T : ℕ} (hT : 1 ≤ T) {h : ℕ} (hh1 : 1 ≤ h)
    (hhH : h ≤ M.horizon) (s : S) :
    M.value πStar h s -
        M.value (M.npgIterates (uniformPolicy S A) (fun _ ↦ η) T) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) / (η * (T : ℝ)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) :=
  M.npg_global_convergence_of_congr hR hη
    (fun _ _ _ _ ↦ by rw [M.npgIterates_zero])
    (fun t _ _ _ _ ↦ by rw [M.npgIterates_succ])
    πStar hT hh1 hhH s

/-- Global optimality-gap convergence of constant-stepsize tabular NPG with respect to the
optimal value function `optValue`. -/
theorem npg_global_convergence_optValue [Nonempty A] (hR : HasUnitRewards M) {η : ℝ}
    (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T) {h : ℕ} (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon) (s : S) :
    M.optValue h s -
        M.value (M.npgIterates (uniformPolicy S A) (fun _ ↦ η) T) h s ≤
      ((M.horizon : ℝ) - (h : ℝ) + 1) * Real.log (Fintype.card A) / (η * (T : ℝ)) +
        ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) := by
  rw [← IsOptimalPolicy.value_eq_optValue M M.isOptimalPolicy_greedyOptimalPolicy hh1 hhH s]
  exact M.npg_global_convergence hR hη M.greedyOptimalPolicy hT hh1 hhH s

/-- Under the step-size condition $\eta \ge \frac{\log |\mathcal{A}|}{H - h + 1}$ with $\eta > 0$,
constant-stepsize tabular NPG achieves
$V^{\pi^\star, h}(s) - V^{\pi_T, h}(s) \le \frac{2 (H - h + 1)^2}{T}$ for every $T \ge 1$. -/
theorem npg_global_convergence_stepsize [Nonempty A] (hR : HasUnitRewards M) {η : ℝ}
    (hη : 0 < η) (πStar : NonstationaryPolicy S A) {T : ℕ} (hT : 1 ≤ T) {h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    (hη_ge : Real.log (Fintype.card A) / ((M.horizon : ℝ) - (h : ℝ) + 1) ≤ η) (s : S) :
    M.value πStar h s -
        M.value (M.npgIterates (uniformPolicy S A) (fun _ ↦ η) T) h s ≤
      2 * ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / (T : ℝ) := by
  refine (M.npg_global_convergence hR hη πStar hT hh1 hhH s).trans ?_
  set L : ℝ := (M.horizon : ℝ) - (h : ℝ) + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [Nat.cast_le (α := ℝ).2 hhH]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hmul_le : L * Real.log (Fintype.card A) ≤ η * L ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hL_pos).1 hη_ge) hL_pos.le,
      show L * (η * L) = η * L ^ 2 by ring]
  have hterm1 : L * Real.log (Fintype.card A) / (η * (T : ℝ)) ≤ L ^ 2 / (T : ℝ) :=
    (div_le_div_of_nonneg_right hmul_le (mul_pos hη hT_pos).le).trans_eq
      (mul_div_mul_left (L ^ 2) (T : ℝ) hη.ne')
  linarith [show L ^ 2 / (T : ℝ) + L ^ 2 / (T : ℝ) = 2 * L ^ 2 / (T : ℝ) by ring]

/-- Iteration-complexity bound for constant-stepsize tabular NPG: for any accuracy
$\varepsilon > 0$, step size $\eta > 0$ with $\eta \ge \frac{\log |\mathcal{A}|}{H - h + 1}$, and
iteration count $T$ satisfying $\frac{2(H - h + 1)^2}{\varepsilon} \le T$, the optimality gap at
stage $h$ is at most $\varepsilon$. -/
theorem npg_global_convergence_eps [Nonempty A] (hR : HasUnitRewards M) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (πStar : NonstationaryPolicy S A) {T h : ℕ}
    (hh1 : 1 ≤ h) (hhH : h ≤ M.horizon)
    (hη_ge : Real.log (Fintype.card A) / ((M.horizon : ℝ) - (h : ℝ) + 1) ≤ η)
    (hTε : 2 * ((M.horizon : ℝ) - (h : ℝ) + 1) ^ 2 / ε ≤ (T : ℝ)) (s : S) :
    M.value πStar h s -
        M.value (M.npgIterates (uniformPolicy S A) (fun _ ↦ η) T) h s ≤ ε := by
  set L : ℝ := (M.horizon : ℝ) - (h : ℝ) + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [Nat.cast_le (α := ℝ).2 hhH]
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hε) hTε
  have hT1 : 1 ≤ T := by have := Nat.cast_pos.1 hT_pos; omega
  refine (M.npg_global_convergence_stepsize hR hη πStar hT1 hh1 hhH hη_ge s).trans ?_
  rw [div_le_iff₀ hT_pos]
  linarith [(div_le_iff₀ hε).1 hTε]

end GlobalConvergence

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Concrete two-stage nonstationary MDP on `Bool` states and `Bool` actions with state-and-action
dependent transitions and four distinct stagewise rewards in $[0, 1]$. -/
def twoStageExample : NonstationaryMDP Bool Bool where
  horizon := 2
  transition := fun _ s a ↦ PMF.pure (xor s a)
  reward := fun h s a ↦
    if h = 1 then (if a then 1 else 1 / 4) else (if s then 3 / 4 else 0)

/-- `twoStageExample` satisfies `HasUnitRewards`. -/
theorem hasUnitRewards_twoStageExample : HasUnitRewards twoStageExample := by
  rw [hasUnitRewards_iff]
  intro h _ _ s a
  dsimp only [twoStageExample]
  split_ifs <;> constructor <;> norm_num

/-- Instantiation of `npg_global_convergence` on `twoStageExample` at initial horizon $h = 1$,
showing non-vacuous joint satisfiability on a genuine multi-stage nonstationary MDP. -/
theorem twoStageExample_npg_convergence (πStar : NonstationaryPolicy Bool Bool)
    {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 1 ≤ T) (s : Bool) :
    twoStageExample.value πStar 1 s -
        twoStageExample.value (twoStageExample.npgIterates (uniformPolicy Bool Bool)
          (fun _ ↦ η) T) 1 s ≤
      ((twoStageExample.horizon : ℝ) - ((1 : ℕ) : ℝ) + 1) * Real.log (Fintype.card Bool) /
        (η * (T : ℝ)) +
      ((twoStageExample.horizon : ℝ) - ((1 : ℕ) : ℝ) + 1) ^ 2 / (T : ℝ) :=
  twoStageExample.npg_global_convergence hasUnitRewards_twoStageExample hη πStar hT
    le_rfl (by decide) s

end ConcreteWitness

end NonstationaryMDP

end Papers.arxiv_2607_22982

end
