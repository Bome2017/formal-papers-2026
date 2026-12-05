module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2603_02155.AuxiliaryLemmas

/-!
# Minimax Regret Lower Bound in the Low-Regularization Regime (Section 5 & Appendix B.1)

This module formalizes the minimax regret lower bound in the low-regularization regime
($\eta \ge \sqrt{T \log^2 K / K}$ and $\eta \ge \sqrt{T / K}$) from Section 5 and Appendix B.1 of
`arXiv:2603.02155v1`:
- the two-spike hard-instance family $(r_1, r_2)$ under uniform reference policy
  $\pi^{\mathrm{ref}} = \mathrm{Unif}(A)$, together with closed-form Gibbs partition functions and
  optimal policies,
- the midpoint partition-function separation $\mathrm{SubOpt}_{r_1}(\pi) +
  \mathrm{SubOpt}_{r_2}(\pi) \ge (1 - 1 / \sqrt{2})\,\delta$,
- Theorem 5.1: $\Omega(\sqrt{K T})$ minimax expected regret lower
  bound via pigeonhole arm selection, trajectory KL decomposition, and Le Cam's two-point method
  (both on $[0, 1]$-bounded Gaussian bandits for $T \ge 8 K$ and on general Gaussian bandits for all
  $T \ge 1$),
- Corollary 5.2: $\Omega(\sqrt{K T} / \log K)$ minimax expected regret lower bound for
  $\eta \ge \sqrt{T / K}$ via horizon reduction $\tilde{T} = \lfloor T / \log^2 K \rfloor$, and
- counterexamples demonstrating that on $[0, 1]$-bounded bandits without a horizon lower bound on
  $T$, the $\Omega(\sqrt{K T})$ and $\Omega(\sqrt{K T} / \log K)$ lower bounds fail at $T = 1$.

## Main declarations

- `Papers.arxiv_2603_02155.slowHardReward₁`, `Papers.arxiv_2603_02155.slowHardReward₂`:
  baseline and perturbed mean-reward instances $r_1, r_2 : A \to \mathbb{R}$.
- `Papers.arxiv_2603_02155.slow_two_point_subOptGap_add_ge_log`,
  `Papers.arxiv_2603_02155.slow_two_point_subOptGap_add_ge`: two-instance suboptimality
  separation bounds.
- `Papers.arxiv_2603_02155.c_slow`, `Papers.arxiv_2603_02155.thm_lowerbound_slow`,
  `Papers.arxiv_2603_02155.thm_lowerbound_slow_unbounded`: Theorem 5.1.
- `Papers.arxiv_2603_02155.cor_lowerbound_slow`,
  `Papers.arxiv_2603_02155.cor_lowerbound_slow_unbounded`: Corollary 5.2.
- `Papers.arxiv_2603_02155.not_forall_horizon_slow_lower_bound_bounded`,
  `Papers.arxiv_2603_02155.not_forall_horizon_cor_lowerbound_slow_bounded`: counterexamples to
  the horizon-unguarded lower bounds on $[0, 1]$-bounded bandits.

## Source correspondence

- Theorem 5.1 (`\label{thm:lowerbound-slow}`, `main.tex:445-447`) and proof
  (`\label{sec:overview-slow}`, `main.tex:475-504, 831-885`): `slowHardReward₁`, `slowHardReward₂`,
  `gibbsPartition_slowHardReward₁`, `gibbsPartition_slowHardReward₂`,
  `toReal_gibbsPolicy_slowHardReward₁`, `toReal_gibbsPolicy_slowHardReward₂`,
  `slow_two_point_subOptGap_add_ge_log`, `slow_two_point_subOptGap_add_ge`, `c_slow`,
  `thm_lowerbound_slow`, `thm_lowerbound_slow_unbounded`.
- Corollary 5.2 (`main.tex:448-452`): `cor_lowerbound_slow`, `cor_lowerbound_slow_unbounded`.

## Formalization Notes

- Section 3 (`main.tex:253`) restricts bandit mean rewards to $r : A \to [0, 1]$, whereas
  Theorem 5.1 (`main.tex:445-447`) and Corollary 5.2 (`main.tex:449-452`) omit the horizon lower
  bounds $T \ge 8 K$ (needed for $r_2(2) = 2\delta = 2\sqrt{2K/T} \le 1$ on `main.tex:839, 863`) and
  $T \ge 9 K \log^2 K$, respectively; at $T = 1$, playing $\pi^{\mathrm{ref}}$ achieves expected
  regret $\le 1$, refuting both bounds for large $K$ (`not_forall_horizon_slow_lower_bound_bounded`,
  `not_forall_horizon_cor_lowerbound_slow_bounded`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Hard-instance reward pair and closed-form Gibbs policies (`main.tex:835-862`) -/

/-- Baseline single-spike mean reward $r_1(a) = \delta \mathbf{1}\{a = a_1\}$ in the
low-regularization lower-bound construction. -/
def slowHardReward₁ {A : Type*} [DecidableEq A] (a₁ : A) (δ : ℝ) (a : A) : ℝ :=
  if a = a₁ then δ else 0

private lemma slowHardReward₁_def {A : Type*} [DecidableEq A] (a₁ : A) (δ : ℝ) (a : A) :
    slowHardReward₁ a₁ δ a = if a = a₁ then δ else 0 := by rfl

@[simp]
lemma slowHardReward₁_self {A : Type*} [DecidableEq A] (a₁ : A) (δ : ℝ) :
    slowHardReward₁ a₁ δ a₁ = δ := by
  simp [slowHardReward₁]

private lemma slowHardReward₁_of_ne {A : Type*} [DecidableEq A] {a₁ a : A} (δ : ℝ) (ha : a ≠ a₁) :
    slowHardReward₁ a₁ δ a = 0 := by
  simp [slowHardReward₁, ha]

/-- Perturbed two-spike mean reward $r_2(a) = \delta \mathbf{1}\{a = a_1\} +
2\delta \mathbf{1}\{a = a_2\}$ ($a_1 \ne a_2$) in the low-regularization lower-bound
construction. -/
def slowHardReward₂ {A : Type*} [DecidableEq A] (a₁ a₂ : A) (δ : ℝ) (a : A) : ℝ :=
  if a = a₁ then δ else if a = a₂ then 2 * δ else 0

private lemma slowHardReward₂_def {A : Type*} [DecidableEq A] (a₁ a₂ : A) (δ : ℝ) (a : A) :
    slowHardReward₂ a₁ a₂ δ a = if a = a₁ then δ else if a = a₂ then 2 * δ else 0 := by rfl

@[simp]
lemma slowHardReward₂_fst {A : Type*} [DecidableEq A] (a₁ a₂ : A) (δ : ℝ) :
    slowHardReward₂ a₁ a₂ δ a₁ = δ := by
  simp [slowHardReward₂]

private lemma slowHardReward₂_snd {A : Type*} [DecidableEq A] {a₁ a₂ : A} (δ : ℝ) (ha : a₁ ≠ a₂) :
    slowHardReward₂ a₁ a₂ δ a₂ = 2 * δ := by
  simp [slowHardReward₂, ha.symm]

private lemma slowHardReward₂_eq_slowHardReward₁_of_ne {A : Type*} [DecidableEq A] {a₁ a₂ a : A}
    (δ : ℝ) (ha : a ≠ a₂) :
    slowHardReward₂ a₁ a₂ δ a = slowHardReward₁ a₁ δ a := by
  simp [slowHardReward₁, slowHardReward₂, ha]

private lemma slowHardReward₂_of_ne {A : Type*} [DecidableEq A] {a₁ a₂ a : A} (δ : ℝ)
    (ha₁ : a ≠ a₁) (ha₂ : a ≠ a₂) :
    slowHardReward₂ a₁ a₂ δ a = 0 := by
  simp [slowHardReward₂, ha₁, ha₂]

/-- Boundedness $r_1(a) \in [0, 1]$ whenever $0 \le \delta \le 1$. -/
theorem slowHardReward₁_mem_Icc {A : Type*} [DecidableEq A] (a₁ : A) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a : A) :
    slowHardReward₁ a₁ δ a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [slowHardReward₁_def]
  split_ifs
  · exact ⟨hδ0, hδ1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Boundedness $r_2(a) \in [0, 1]$ whenever $0 \le \delta$ and $2\delta \le 1$. -/
theorem slowHardReward₂_mem_Icc {A : Type*} [DecidableEq A] (a₁ a₂ : A) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ2 : 2 * δ ≤ 1) (a : A) :
    slowHardReward₂ a₁ a₂ δ a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [slowHardReward₂_def]
  split_ifs
  · exact ⟨hδ0, by linarith⟩
  · exact ⟨by linarith, hδ2⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma toReal_uniformFintype_apply {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (PMF.uniformFintype A a).toReal = (Fintype.card A : ℝ)⁻¹ := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma two_le_card_of_ne {A : Type*} [Fintype A] {a₁ a₂ : A} (ha : a₁ ≠ a₂) :
    2 ≤ Fintype.card A := by
  classical
  have hle : ({a₁, a₂} : Finset A).card ≤ Finset.univ.card :=
    Finset.card_le_card (Finset.subset_univ _)
  rwa [Finset.card_pair ha, Finset.card_univ] at hle

section UniformGibbsFormulas

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- Closed-form Gibbs partition function of $r_1$ under uniform reference policy:
$Z_{r_1} = (\exp(\eta \delta) + K - 1) / K$. -/
theorem gibbsPartition_slowHardReward₁ (a₁ : A) (η δ : ℝ) :
    gibbsPartition (PMF.uniformFintype A) η (slowHardReward₁ a₁ δ) =
      (Real.exp (η * δ) + ((Fintype.card A : ℝ) - 1)) / (Fintype.card A : ℝ) := by
  have hK1 : 1 ≤ Fintype.card A := Fintype.card_pos
  rw [gibbsPartition_def]
  simp_rw [toReal_uniformFintype_apply, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁), slowHardReward₁_self]
  have hrest : ∑ a ∈ Finset.univ.erase a₁, Real.exp (η * slowHardReward₁ a₁ δ a) =
      (Fintype.card A : ℝ) - 1 := by
    have hcongr : ∀ a ∈ Finset.univ.erase a₁, Real.exp (η * slowHardReward₁ a₁ δ a) = 1 := by
      intro a ha
      rw [slowHardReward₁_of_ne δ (Finset.mem_erase.mp ha).1, mul_zero, Real.exp_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hK1, Nat.cast_one]
  rw [hrest]
  ring

/-- Closed-form Gibbs partition function of $r_2$ ($a_1 \ne a_2$) under uniform reference policy:
$Z_{r_2} = (\exp(\eta \delta) + \exp(2\eta \delta) + K - 2) / K$. -/
theorem gibbsPartition_slowHardReward₂ {a₁ a₂ : A} (ha : a₁ ≠ a₂) (η δ : ℝ) :
    gibbsPartition (PMF.uniformFintype A) η (slowHardReward₂ a₁ a₂ δ) =
      (Real.exp (η * δ) + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2)) /
        (Fintype.card A : ℝ) := by
  have hK2 : 2 ≤ Fintype.card A := two_le_card_of_ne ha
  have hK1 : 1 ≤ Fintype.card A := by omega
  rw [gibbsPartition_def]
  simp_rw [toReal_uniformFintype_apply, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁), slowHardReward₂_fst]
  have ha₂_mem : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₂⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a₁) _ ha₂_mem, slowHardReward₂_snd δ ha,
    show η * (2 * δ) = 2 * η * δ by ring]
  have hrest : ∑ a ∈ (Finset.univ.erase a₁).erase a₂, Real.exp (η * slowHardReward₂ a₁ a₂ δ a) =
      (Fintype.card A : ℝ) - 2 := by
    have hcongr : ∀ a ∈ (Finset.univ.erase a₁).erase a₂,
        Real.exp (η * slowHardReward₂ a₁ a₂ δ a) = 1 := by
      intro a ha_mem
      rcases Finset.mem_erase.mp ha_mem with ⟨ha₂', ha₁_mem⟩
      rw [slowHardReward₂_of_ne δ (Finset.mem_erase.mp ha₁_mem).1 ha₂', mul_zero, Real.exp_zero]
    have hcard1 : (Finset.univ.erase a₁).card = Fintype.card A - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ]
    have hcard2 : ((Finset.univ.erase a₁).erase a₂).card = Fintype.card A - 2 := by
      rw [Finset.card_erase_of_mem ha₂_mem, hcard1]; omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one,
      Nat.cast_sub hK2, Nat.cast_ofNat]
  rw [hrest]
  ring

/-- Closed-form Gibbs partition function of the midpoint reward $(r_1 + r_2) / 2$ ($a_1 \ne a_2$)
under uniform reference policy: $Z_{(r_1 + r_2)/2} = (2 \exp(\eta \delta) + K - 2) / K$. -/
theorem gibbsPartition_slowHardReward_mid {a₁ a₂ : A} (ha : a₁ ≠ a₂) (η δ : ℝ) :
    gibbsPartition (PMF.uniformFintype A) η
        (fun a ↦ (slowHardReward₁ a₁ δ a + slowHardReward₂ a₁ a₂ δ a) / 2) =
      (2 * Real.exp (η * δ) + ((Fintype.card A : ℝ) - 2)) / (Fintype.card A : ℝ) := by
  have hK2 : 2 ≤ Fintype.card A := two_le_card_of_ne ha
  rw [gibbsPartition_def]
  simp_rw [toReal_uniformFintype_apply, ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁)]
  have ha₂_mem : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₂⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a₁) _ ha₂_mem]
  have hfst : Real.exp (η * ((slowHardReward₁ a₁ δ a₁ + slowHardReward₂ a₁ a₂ δ a₁) / 2)) =
      Real.exp (η * δ) := by
    rw [slowHardReward₁_self, slowHardReward₂_fst]; congr 1; ring
  have hsnd : Real.exp (η * ((slowHardReward₁ a₁ δ a₂ + slowHardReward₂ a₁ a₂ δ a₂) / 2)) =
      Real.exp (η * δ) := by
    rw [slowHardReward₁_of_ne δ ha.symm, slowHardReward₂_snd δ ha]; congr 1; ring
  have hrest : ∑ a ∈ (Finset.univ.erase a₁).erase a₂,
      Real.exp (η * ((slowHardReward₁ a₁ δ a + slowHardReward₂ a₁ a₂ δ a) / 2)) =
      (Fintype.card A : ℝ) - 2 := by
    have hcongr : ∀ a ∈ (Finset.univ.erase a₁).erase a₂,
        Real.exp (η * ((slowHardReward₁ a₁ δ a + slowHardReward₂ a₁ a₂ δ a) / 2)) = 1 := by
      intro a ha_mem
      rcases Finset.mem_erase.mp ha_mem with ⟨ha₂', ha₁_mem⟩
      have ha₁' : a ≠ a₁ := (Finset.mem_erase.mp ha₁_mem).1
      rw [slowHardReward₁_of_ne δ ha₁', slowHardReward₂_of_ne δ ha₁' ha₂']
      norm_num
    have hcard2 : ((Finset.univ.erase a₁).erase a₂).card = Fintype.card A - 2 := by
      rw [Finset.card_erase_of_mem ha₂_mem, Finset.card_erase_of_mem (Finset.mem_univ a₁),
        Finset.card_univ]
      omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one,
      Nat.cast_sub hK2, Nat.cast_ofNat]
  rw [hfst, hsnd, hrest]
  ring

/-- Closed-form optimal Gibbs policy $\pi^*_1$ under $r_1$ and uniform reference policy
(`main.tex:840-842`). -/
theorem toReal_gibbsPolicy_slowHardReward₁ (a₁ : A) (η δ : ℝ) (a : A) :
    (gibbsPolicy (PMF.uniformFintype A) η (slowHardReward₁ a₁ δ) a).toReal =
      (if a = a₁ then Real.exp (η * δ) else 1) /
        (Real.exp (η * δ) + ((Fintype.card A : ℝ) - 1)) := by
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hK1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hden_pos : 0 < Real.exp (η * δ) + ((Fintype.card A : ℝ) - 1) := by
    linarith [Real.exp_pos (η * δ)]
  rw [toReal_gibbsPolicy_apply, toReal_uniformFintype_apply, gibbsPartition_slowHardReward₁,
    slowHardReward₁_def]
  split_ifs
  · field_simp [hK_pos.ne', hden_pos.ne']
  · rw [mul_zero, Real.exp_zero]
    field_simp [hK_pos.ne', hden_pos.ne']

/-- Closed-form optimal Gibbs policy $\pi^*_2$ under $r_2$ ($a_1 \ne a_2$) and uniform reference
policy (`main.tex:844-850`). -/
theorem toReal_gibbsPolicy_slowHardReward₂ {a₁ a₂ : A} (ha : a₁ ≠ a₂) (η δ : ℝ) (a : A) :
    (gibbsPolicy (PMF.uniformFintype A) η (slowHardReward₂ a₁ a₂ δ) a).toReal =
      (if a = a₁ then Real.exp (η * δ) else if a = a₂ then Real.exp (2 * η * δ) else 1) /
        (Real.exp (η * δ) + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2)) := by
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hK2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two_le_card_of_ne ha
  have hden_pos : 0 < Real.exp (η * δ) + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2) := by
    linarith [Real.exp_pos (η * δ), Real.exp_pos (2 * η * δ)]
  rw [toReal_gibbsPolicy_apply, toReal_uniformFintype_apply, gibbsPartition_slowHardReward₂ ha,
    slowHardReward₂_def]
  split_ifs
  · field_simp [hK_pos.ne', hden_pos.ne']
  · rw [show η * (2 * δ) = 2 * η * δ by ring]
    field_simp [hK_pos.ne', hden_pos.ne']
  · rw [mul_zero, Real.exp_zero]
    field_simp [hK_pos.ne', hden_pos.ne']

end UniformGibbsFormulas

/-! ### Two-instance suboptimality separation (`main.tex:496-502, 851-870`) -/

section TwoPointSeparation

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Exact log-partition lower bound on $\mathrm{SubOpt}_{r_1}(\pi) + \mathrm{SubOpt}_{r_2}(\pi)$
for every policy $\pi \in \Delta(A)$ (`\label{eq:overview-slow-subopt-raw}`, `main.tex:860-865`). -/
theorem slow_two_point_subOptGap_add_ge_log {a₁ a₂ : A} {η δ : ℝ} (ha : a₁ ≠ a₂) (hη : 0 < η)
    (π : PMF A) :
    η⁻¹ * Real.log
        (((Real.exp (η * δ) + ((Fintype.card A : ℝ) - 1)) *
            (Real.exp (η * δ) + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2))) /
          (2 * Real.exp (η * δ) + ((Fintype.card A : ℝ) - 2)) ^ 2) ≤
      subOptGap (slowHardReward₁ a₁ δ) η (PMF.uniformFintype A) π +
        subOptGap (slowHardReward₂ a₁ a₂ δ) η (PMF.uniformFintype A) π := by
  have hsub : π.support ⊆ (PMF.uniformFintype A).support := by
    rw [PMF.support_uniformFintype]; exact Set.subset_univ _
  have hbase := add_subOptGap_ge_log_gibbsPartition
    (r₁ := slowHardReward₁ a₁ δ) (r₂ := slowHardReward₂ a₁ a₂ δ) hη hsub
  rw [gibbsPartition_slowHardReward₁, gibbsPartition_slowHardReward₂ ha,
    gibbsPartition_slowHardReward_mid ha] at hbase
  have hK_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hK2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two_le_card_of_ne ha
  let N₁ : ℝ := Real.exp (η * δ) + ((Fintype.card A : ℝ) - 1)
  let N₂ : ℝ := Real.exp (η * δ) + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2)
  let Nmid : ℝ := 2 * Real.exp (η * δ) + ((Fintype.card A : ℝ) - 2)
  have hN₁ : 0 < N₁ := by dsimp [N₁]; linarith [Real.exp_pos (η * δ)]
  have hN₂ : 0 < N₂ := by dsimp [N₂]; linarith [Real.exp_pos (η * δ), Real.exp_pos (2 * η * δ)]
  have hNmid : 0 < Nmid := by dsimp [Nmid]; linarith [Real.exp_pos (η * δ)]
  have hlog_eq : Real.log (N₁ * N₂ / Nmid ^ 2) =
      Real.log (N₁ / Fintype.card A) + Real.log (N₂ / Fintype.card A) -
        2 * Real.log (Nmid / Fintype.card A) := by
    rw [Real.log_div (mul_pos hN₁ hN₂).ne' (pow_pos hNmid 2).ne', Real.log_mul hN₁.ne' hN₂.ne',
      Real.log_pow, Real.log_div hN₁.ne' hK_pos.ne', Real.log_div hN₂.ne' hK_pos.ne',
      Real.log_div hNmid.ne' hK_pos.ne']
    push_cast; ring
  change η⁻¹ * Real.log (N₁ * N₂ / Nmid ^ 2) ≤ _
  rwa [hlog_eq]

/-- Two-point suboptimality separation in the low-regularization regime
(`\label{eq:overview-slow-subopt-final}`, `main.tex:863-870`): when $K = |A| \ge 9$, $a_1 \ne a_2$,
$\eta > 0$, and $\sqrt{2} \log K \le \eta \delta$, every policy $\pi \in \Delta(A)$ incurs combined
suboptimality at least $(1 - 1 / \sqrt{2})\,\delta$. -/
theorem slow_two_point_subOptGap_add_ge {a₁ a₂ : A} {δ η : ℝ} (hK : 9 ≤ Fintype.card A)
    (ha : a₁ ≠ a₂) (hη : 0 < η)
    (hηδ : Real.sqrt 2 * Real.log (Fintype.card A : ℝ) ≤ η * δ) (π : PMF A) :
    (1 - 1 / Real.sqrt 2) * δ ≤
      subOptGap (slowHardReward₁ a₁ δ) η (PMF.uniformFintype A) π +
        subOptGap (slowHardReward₂ a₁ a₂ δ) η (PMF.uniformFintype A) π := by
  refine le_trans ?_ (slow_two_point_subOptGap_add_ge_log ha hη π)
  have hK9 : (9 : ℝ) ≤ Fintype.card A := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < Fintype.card A := by linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have hlogK_pos : 0 < Real.log (Fintype.card A : ℝ) := Real.log_pos (by linarith)
  have hlogK_le : Real.log (Fintype.card A : ℝ) ≤ η * δ := by nlinarith
  have hK_le_exp : (Fintype.card A : ℝ) ≤ Real.exp (η * δ) := by
    rw [← Real.exp_log hK_pos]
    exact Real.exp_le_exp.mpr hlogK_le
  let E : ℝ := Real.exp (η * δ)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (2 * η * δ) = E ^ 2 := by
    dsimp [E]; rw [show 2 * η * δ = η * δ + η * δ by ring, Real.exp_add]; ring
  let N₁ : ℝ := E + ((Fintype.card A : ℝ) - 1)
  let N₂ : ℝ := E + Real.exp (2 * η * δ) + ((Fintype.card A : ℝ) - 2)
  let Nmid : ℝ := 2 * E + ((Fintype.card A : ℝ) - 2)
  have hNmid_pos : 0 < Nmid := by dsimp [Nmid]; linarith
  have hNmid_le : Nmid ≤ 3 * E := by dsimp [Nmid]; linarith
  have hN₁_ge : E ≤ N₁ := by dsimp [N₁]; linarith
  have hN₂_ge : E ^ 2 ≤ N₂ := by dsimp [N₂]; rw [hE2]; linarith
  have hquot : E / 9 ≤ N₁ * N₂ / Nmid ^ 2 := by
    rw [le_div_iff₀ (pow_pos hNmid_pos 2)]
    have hsq : Nmid ^ 2 ≤ 9 * E ^ 2 := by nlinarith
    have hprod : E ^ 3 ≤ N₁ * N₂ := by nlinarith
    nlinarith
  have hlog_ge : η * δ - Real.log 9 ≤ Real.log (N₁ * N₂ / Nmid ^ 2) := by
    have h1 : Real.log (E / 9) = η * δ - Real.log 9 := by
      dsimp [E]
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    rw [← h1]
    exact Real.log_le_log (by positivity) hquot
  have hlog9_le : Real.log 9 ≤ (1 / Real.sqrt 2) * (η * δ) := by
    have h9 : Real.log 9 ≤ Real.log (Fintype.card A : ℝ) :=
      Real.log_le_log (by norm_num) hK9
    have hdiv : Real.log (Fintype.card A : ℝ) ≤ (1 / Real.sqrt 2) * (η * δ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hsqrt2_pos]
      linarith
    exact h9.trans hdiv
  have hlin : (1 - 1 / Real.sqrt 2) * (η * δ) ≤ Real.log (N₁ * N₂ / Nmid ^ 2) := by linarith
  calc (1 - 1 / Real.sqrt 2) * δ
      = η⁻¹ * ((1 - 1 / Real.sqrt 2) * (η * δ)) := by field_simp [hη.ne']
    _ ≤ η⁻¹ * Real.log (N₁ * N₂ / Nmid ^ 2) :=
        mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hη.le)

end TwoPointSeparation

/-! ### Theorem 5.1 and Corollary 5.2 -/

/-- Universal constant $c_{\mathrm{slow}} = \frac{(1 - 1/\sqrt{2})\sqrt{2}}{4} e^{-9/2} > 0$ in the
low-regularization minimax lower bound (Theorem 5.1). -/
noncomputable def c_slow : ℝ :=
  ((1 - 1 / Real.sqrt 2) * Real.sqrt 2 / 4) * Real.exp (-9 / 2)

lemma c_slow_def :
    c_slow = ((1 - 1 / Real.sqrt 2) * Real.sqrt 2 / 4) * Real.exp (-9 / 2) := by rfl

/-- Strict positivity of `c_slow`. -/
theorem c_slow_pos : 0 < c_slow := by
  rw [c_slow_def]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have hsub : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one hsqrt2_pos]
    exact hsqrt2_gt1
  positivity

private lemma integrable_cast_pullCountHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} (a : A) (μ : Measure (Hist A T)) [IsFiniteMeasure μ] :
    Integrable (fun ω : Hist A T ↦ (pullCountHist a ω : ℝ)) μ := by
  have hm : Measurable (fun ω : Hist A T ↦ (pullCountHist a ω : ℝ)) := by
    simp_rw [pullCountHist_def]
    refine (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
      measurable_const measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable T (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (pullCountHist_le a ω)

/-- Trajectory KL divergence between the two Gaussian hard instances $r_1$ and $r_2$
(`main.tex:876-878`): $(\mathrm{KL}(\mathbb{P}_1 \| \mathbb{P}_2)).\mathrm{toReal} =
\mathbb{E}_1[N_T(a_2)] \cdot (2\delta^2)$. -/
theorem toReal_klDiv_trajMeasure_slowHardReward {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {a₁ a₂ : A} (ha : a₁ ≠ a₂) (δ : ℝ)
    (alg : BanditAlg A) (T : ℕ) :
    (klDiv (trajMeasure (gaussianBanditEnv (slowHardReward₁ a₁ δ)) alg T)
        (trajMeasure (gaussianBanditEnv (slowHardReward₂ a₁ a₂ δ)) alg T)).toReal =
      (∫ ω, (pullCountHist a₂ ω : ℝ)
          ∂(trajMeasure (gaussianBanditEnv (slowHardReward₁ a₁ δ)) alg T)) * (2 * δ ^ 2) := by
  rw [toReal_klDiv_trajMeasure_gaussian, Finset.sum_eq_single a₂]
  · rw [slowHardReward₁_of_ne δ ha.symm, slowHardReward₂_snd δ ha]
    ring
  · intro a _ ha_ne
    rw [slowHardReward₂_eq_slowHardReward₁_of_ne δ ha_ne]
    ring
  · intro hmem
    exact absurd (Finset.mem_univ a₂) hmem

private lemma exists_slowHardReward_lower_bound {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℕ} {η : ℝ}
    (hK : 9 ≤ Fintype.card A) (hT : 1 ≤ T)
    (hη : Real.sqrt ((T : ℝ) * Real.log (Fintype.card A : ℝ) ^ 2 / (Fintype.card A : ℝ)) ≤ η)
    (alg : BanditAlg A) :
    let δ : ℝ := Real.sqrt (2 * (Fintype.card A : ℝ) / (T : ℝ))
    ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧
      (c_slow * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) ≤
          expectedRegret (gaussianBanditEnv (slowHardReward₁ a₁ δ)) η
            (PMF.uniformFintype A) alg T ∨
        c_slow * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) ≤
          expectedRegret (gaussianBanditEnv (slowHardReward₂ a₁ a₂ δ)) η
            (PMF.uniformFintype A) alg T) := by
  intro δ
  let K : ℕ := Fintype.card A
  have hK9 : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hη
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = 2 * (K : ℝ) / (T : ℝ) := Real.sq_sqrt (by positivity)
  have hηδ : Real.sqrt 2 * Real.log (K : ℝ) ≤ η * δ := by
    calc Real.sqrt 2 * Real.log (K : ℝ)
        = Real.sqrt (2 * Real.log (K : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlogK_pos.le]
      _ = Real.sqrt (((T : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ)) * (2 * (K : ℝ) / (T : ℝ))) := by
          congr 1; field_simp [hK_pos.ne', hT_pos.ne']
      _ = Real.sqrt ((T : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ)) * δ :=
          Real.sqrt_mul (by positivity) _
      _ ≤ η * δ := mul_le_mul_of_nonneg_right hη hδ_pos.le
  let a₁ : A := Classical.arbitrary A
  let r₁ : A → ℝ := slowHardReward₁ a₁ δ
  let P₁ : Measure (Hist A T) := trajMeasure (gaussianBanditEnv r₁) alg T
  let s : Finset A := Finset.univ.erase a₁
  have hs_card : s.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ]
  have hs_nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  have hs_card_real : (s.card : ℝ) = (K : ℝ) - 1 := by
    rw [hs_card, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_pulls : ∑ a ∈ s, (∫ ω, (pullCountHist a ω : ℝ) ∂P₁) ≤ (T : ℝ) := by
    rw [← integral_finsetSum s (fun a _ ↦ integrable_cast_pullCountHist a P₁)]
    have hpt : ∀ ω : Hist A T, ∑ a ∈ s, (pullCountHist a ω : ℝ) ≤ (T : ℝ) := fun ω ↦ by
      calc ∑ a ∈ s, (pullCountHist a ω : ℝ)
          ≤ ∑ a ∈ Finset.univ, (pullCountHist a ω : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a₁ Finset.univ)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = ((∑ a : A, pullCountHist a ω : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
        _ = (T : ℝ) := by rw [sum_pullCountHist]
    calc ∫ ω, (∑ a ∈ s, (pullCountHist a ω : ℝ)) ∂P₁
        ≤ ∫ _ω, (T : ℝ) ∂P₁ :=
          integral_mono (integrable_finsetSum s (fun a _ ↦ integrable_cast_pullCountHist a P₁))
            (integrable_const _) hpt
      _ = (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨a₂, ha₂_mem, ha₂_le⟩ :
      ∃ a₂ ∈ s, (∫ ω, (pullCountHist a₂ ω : ℝ) ∂P₁) ≤ (T : ℝ) / ((K : ℝ) - 1) := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum_of_nonempty hs_nonempty hgt
    rw [Finset.sum_const, nsmul_eq_mul, hs_card_real,
      mul_div_cancel₀ _ (by linarith)] at hlt
    linarith
  have ha₁₂ : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂_mem).1.symm
  let r₂ : A → ℝ := slowHardReward₂ a₁ a₂ δ
  let πref : PMF A := PMF.uniformFintype A
  have hkl_le : (klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
      (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal ≤ 9 / 2 := by
    rw [toReal_klDiv_trajMeasure_slowHardReward ha₁₂ δ alg T, hδ_sq]
    calc (∫ ω, (pullCountHist a₂ ω : ℝ) ∂P₁) * (2 * (2 * (K : ℝ) / (T : ℝ)))
        ≤ ((T : ℝ) / ((K : ℝ) - 1)) * (2 * (2 * (K : ℝ) / (T : ℝ))) :=
          mul_le_mul_of_nonneg_right ha₂_le (by positivity)
      _ = 4 * (K : ℝ) / ((K : ℝ) - 1) := by
          field_simp [hT_pos.ne', (by linarith : (K : ℝ) - 1 ≠ 0)]
          ring
      _ ≤ 9 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
  let c : ℝ := (T : ℝ) * ((1 - 1 / Real.sqrt 2) * δ)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have hsub_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one hsqrt2_pos]; exact hsqrt2_gt1
  have hc_nn : 0 ≤ c := by positivity
  have hreg_nn : ∀ (r : A → ℝ) (ω : Hist A T), 0 ≤ cumulativeRegret r η πref alg T ω := by
    intro r ω
    rw [cumulativeRegret_def]
    refine Finset.sum_nonneg fun t _ ↦ subOptGap_nonneg r hη_pos ?_
    rw [PMF.support_uniformFintype]; exact Set.subset_univ _
  have hsep : ∀ ω : Hist A T,
      c ≤ cumulativeRegret r₁ η πref alg T ω + cumulativeRegret r₂ η πref alg T ω := by
    intro ω
    rw [cumulativeRegret_def, cumulativeRegret_def, ← Finset.sum_add_distrib]
    calc c = ∑ _t : Fin T, (1 - 1 / Real.sqrt 2) * δ := by
            simp [c]
      _ ≤ ∑ t : Fin T,
            (subOptGap r₁ η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω)) +
              subOptGap r₂ η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω))) :=
          Finset.sum_le_sum fun t _ ↦
            slow_two_point_subOptGap_add_ge hK ha₁₂ hη_pos hηδ _
  have hlecam := leCam_two_point
    (P := fun r : A → ℝ ↦ trajMeasure (gaussianBanditEnv r) alg T)
    (L := fun (ω : Hist A T) (r : A → ℝ) ↦ cumulativeRegret r η πref alg T ω)
    (hatπ := id) (r₁ := r₁) (r₂ := r₂) (c := c)
    hc_nn (hreg_nn r₁) (hreg_nn r₂)
    (integrable_cumulativeRegret r₁ η πref alg T _)
    (integrable_cumulativeRegret r₂ η πref alg T _)
    hsep (klDiv_trajMeasure_gaussian_ne_top r₁ r₂ alg T)
  have hTδ : (T : ℝ) * δ = Real.sqrt 2 * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
    calc (T : ℝ) * δ
        = Real.sqrt ((T : ℝ) ^ 2) * Real.sqrt (2 * (K : ℝ) / (T : ℝ)) := by
          rw [Real.sqrt_sq hT_pos.le]
      _ = Real.sqrt ((T : ℝ) ^ 2 * (2 * (K : ℝ) / (T : ℝ))) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 * ((K : ℝ) * (T : ℝ))) := by
          congr 1; field_simp [hT_pos.ne']
      _ = Real.sqrt 2 * Real.sqrt ((K : ℝ) * (T : ℝ)) := Real.sqrt_mul (by norm_num) _
  have hlhs : c_slow * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤
      (c / 4) * Real.exp (-(klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
        (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal) := by
    have hexp : Real.exp (-9 / 2) ≤
        Real.exp (-(klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
          (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal) :=
      Real.exp_le_exp.mpr (by linarith)
    have hc_eq : c / 4 = ((1 - 1 / Real.sqrt 2) * Real.sqrt 2 / 4) *
        Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      dsimp [c]; rw [show (T : ℝ) * ((1 - 1 / Real.sqrt 2) * δ) =
        (1 - 1 / Real.sqrt 2) * ((T : ℝ) * δ) by ring, hTδ]; ring
    let a0 : ℝ := ((1 - 1 / Real.sqrt 2) * Real.sqrt 2 / 4) * Real.sqrt ((K : ℝ) * (T : ℝ))
    have ha0_nn : 0 ≤ a0 := by dsimp [a0]; positivity
    calc c_slow * Real.sqrt ((K : ℝ) * (T : ℝ))
        = a0 * Real.exp (-9 / 2) := by dsimp [a0]; rw [c_slow_def]; ring
      _ ≤ a0 * Real.exp (-(klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
            (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal) :=
          mul_le_mul_of_nonneg_left hexp ha0_nn
      _ = (c / 4) * Real.exp (-(klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
            (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal) := by
          rw [hc_eq]
  have hmax : c_slow * Real.sqrt ((K : ℝ) * (T : ℝ)) ≤
      max (expectedRegret (gaussianBanditEnv r₁) η πref alg T)
        (expectedRegret (gaussianBanditEnv r₂) η πref alg T) := by
    refine hlhs.trans (hlecam.trans_eq ?_)
    simp [expectedRegret_def]
  exact ⟨a₁, a₂, ha₁₂, le_max_iff.mp hmax⟩

/-- **Theorem 5.1 (`\label{thm:lowerbound-slow}`, $[0, 1]$-bounded regime)**: for any finite action
set $A$ with $K = |A| \ge 9$, horizon $T \ge 8 K$, regularization parameter
$\eta \ge \sqrt{T (\log K)^2 / K}$, and online bandit algorithm `alg`, there exists a mean reward
function $r : A \to [0, 1]$ on which `alg` incurs expected KL-regularized regret at least
$c_{\mathrm{slow}} \sqrt{K T}$ under uniform reference policy $\mathrm{Unif}(A)$. -/
theorem thm_lowerbound_slow {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 9 ≤ Fintype.card A)
    (hTK : 8 * Fintype.card A ≤ T)
    (hη : Real.sqrt ((T : ℝ) * Real.log (Fintype.card A : ℝ) ^ 2 / (Fintype.card A : ℝ)) ≤ η)
    (alg : BanditAlg A) :
    ∃ r : A → ℝ, (∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      c_slow * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  classical
  have hT1 : 1 ≤ T := by omega
  obtain ⟨a₁, a₂, _, hchoice⟩ := exists_slowHardReward_lower_bound hK hT1 hη alg
  let δ : ℝ := Real.sqrt (2 * (Fintype.card A : ℝ) / (T : ℝ))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hTK_real : 8 * (Fintype.card A : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTK
  have h2δ_le1 : 2 * δ ≤ 1 := by
    have hdiv : 2 * (Fintype.card A : ℝ) / (T : ℝ) ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hT_pos]
      linarith
    have hle : δ ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  rcases hchoice with h1 | h2
  · exact ⟨slowHardReward₁ a₁ δ, slowHardReward₁_mem_Icc a₁ hδ0 (by linarith), h1⟩
  · exact ⟨slowHardReward₂ a₁ a₂ δ, slowHardReward₂_mem_Icc a₁ a₂ hδ0 h2δ_le1, h2⟩

/-- **Theorem 5.1 (`\label{thm:lowerbound-slow}`, unbounded Gaussian regime)**: without restricting
mean rewards to $[0, 1]$, the minimax lower bound $c_{\mathrm{slow}} \sqrt{K T}$ holds for all
$K = |A| \ge 9$, all horizons $T \ge 1$, and all $\eta \ge \sqrt{T (\log K)^2 / K}$. -/
theorem thm_lowerbound_slow_unbounded {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 9 ≤ Fintype.card A) (hT : 1 ≤ T)
    (hη : Real.sqrt ((T : ℝ) * Real.log (Fintype.card A : ℝ) ^ 2 / (Fintype.card A : ℝ)) ≤ η)
    (alg : BanditAlg A) :
    ∃ r : A → ℝ,
      c_slow * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  classical
  obtain ⟨a₁, a₂, _, h1 | h2⟩ := exists_slowHardReward_lower_bound hK hT hη alg
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩

/-- **Corollary 5.2 (`main.tex:449-452`)**: for any finite action set $A$ with $K = |A| \ge 9$,
horizon $T \ge 9 K (\log K)^2$, regularization parameter $\eta \ge \sqrt{T / K}$, and online bandit
algorithm `alg`, there exists a $[0, 1]$-bounded mean reward $r : A \to [0, 1]$ on which `alg`
incurs expected KL-regularized regret at least
$(c_{\mathrm{slow}} \cdot \frac{2\sqrt{2}}{3}) \frac{\sqrt{K T}}{\log K}$. -/
theorem cor_lowerbound_slow {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 9 ≤ Fintype.card A)
    (hT : 9 * (Fintype.card A : ℝ) * Real.log (Fintype.card A : ℝ) ^ 2 ≤ (T : ℝ))
    (hη : Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ)) ≤ η) (alg : BanditAlg A) :
    ∃ r : A → ℝ, (∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      (c_slow * (2 * Real.sqrt 2 / 3)) *
          (Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) / Real.log (Fintype.card A : ℝ)) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  let K : ℕ := Fintype.card A
  have hK9 : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hexp1_lt9 : Real.exp 1 < 9 := by
    have hm : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have heh : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    have he1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hlogK_gt1 : 1 < Real.log (K : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp1_lt9.trans_le hK9)
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hlogK_sq_pos : 0 < Real.log (K : ℝ) ^ 2 := sq_pos_of_pos hlogK_pos
  have hlogK_sq_ge1 : 1 ≤ Real.log (K : ℝ) ^ 2 := by nlinarith
  let x : ℝ := (T : ℝ) / Real.log (K : ℝ) ^ 2
  have hx_ge : 9 * (K : ℝ) ≤ x := (le_div_iff₀ hlogK_sq_pos).mpr hT
  have hx_nn : 0 ≤ x := by linarith
  let T_tilde : ℕ := Nat.floor x
  have hTK_tilde : 8 * K ≤ T_tilde := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hT_tilde_real_le : (T_tilde : ℝ) ≤ x := Nat.floor_le hx_nn
  have hT_tilde_le_T : T_tilde ≤ T := by
    have hle : (T_tilde : ℝ) ≤ (T : ℝ) :=
      hT_tilde_real_le.trans (div_le_self (Nat.cast_nonneg T) hlogK_sq_ge1)
    exact Nat.cast_le.mp hle
  have hη_tilde : Real.sqrt ((T_tilde : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ)) ≤ η := by
    have hmul : (T_tilde : ℝ) * Real.log (K : ℝ) ^ 2 ≤ (T : ℝ) :=
      (le_div_iff₀ hlogK_sq_pos).mp hT_tilde_real_le
    have hdiv : (T_tilde : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ) ≤ (T : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right hmul hK_pos.le
    exact (Real.sqrt_le_sqrt hdiv).trans hη
  have hT_pos : (0 : ℝ) < (T : ℝ) := by nlinarith
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hη
  obtain ⟨r, hr_Icc, hr_lb⟩ := thm_lowerbound_slow hK hTK_tilde hη_tilde alg
  have hT_tilde_ge : (8 / 9 : ℝ) * x ≤ (T_tilde : ℝ) := by
    have hfloor : x - 1 < (T_tilde : ℝ) := Nat.sub_one_lt_floor x
    linarith
  let L : ℝ := (2 * Real.sqrt 2 / 3) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.log (K : ℝ))
  have hL_nn : 0 ≤ L := by positivity
  have hL_le_sqrt : L ≤ Real.sqrt ((K : ℝ) * (T_tilde : ℝ)) := by
    rw [← Real.sqrt_sq hL_nn]
    refine Real.sqrt_le_sqrt ?_
    have hL_sq : L ^ 2 = (K : ℝ) * ((8 / 9 : ℝ) * x) := by
      dsimp [L, x]
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      ring
    rw [hL_sq]
    exact mul_le_mul_of_nonneg_left hT_tilde_ge hK_pos.le
  refine ⟨r, hr_Icc, ?_⟩
  calc (c_slow * (2 * Real.sqrt 2 / 3)) *
          (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.log (K : ℝ))
      = c_slow * L := by dsimp [L]; ring
    _ ≤ c_slow * Real.sqrt ((K : ℝ) * (T_tilde : ℝ)) :=
        mul_le_mul_of_nonneg_left hL_le_sqrt c_slow_pos.le
    _ ≤ expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T_tilde := hr_lb
    _ ≤ expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T :=
        expectedRegret_mono_T (gaussianBanditEnv r) hη_pos (PMF.support_uniformFintype A) alg
          hT_tilde_le_T

/-- **Corollary 5.2 (unbounded Gaussian regime)**: without restricting mean rewards to $[0, 1]$,
for any $K = |A| \ge 9$, $T \ge (\log K)^2$, $\eta \ge \sqrt{T / K}$, and `alg`, there exists a
Gaussian bandit $r : A \to \mathbb{R}$ with expected regret at least
$(c_{\mathrm{slow}} / \sqrt{2}) \sqrt{K T} / \log K$. -/
theorem cor_lowerbound_slow_unbounded {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {T : ℕ} {η : ℝ} (hK : 9 ≤ Fintype.card A)
    (hT : Real.log (Fintype.card A : ℝ) ^ 2 ≤ (T : ℝ))
    (hη : Real.sqrt ((T : ℝ) / (Fintype.card A : ℝ)) ≤ η) (alg : BanditAlg A) :
    ∃ r : A → ℝ,
      (c_slow / Real.sqrt 2) *
          (Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ)) / Real.log (Fintype.card A : ℝ)) ≤
        expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T := by
  let K : ℕ := Fintype.card A
  have hK9 : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hexp1_lt9 : Real.exp 1 < 9 := by
    have hm : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have heh : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    have he1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hlogK_gt1 : 1 < Real.log (K : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp1_lt9.trans_le hK9)
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hlogK_sq_pos : 0 < Real.log (K : ℝ) ^ 2 := sq_pos_of_pos hlogK_pos
  have hlogK_sq_ge1 : 1 ≤ Real.log (K : ℝ) ^ 2 := by nlinarith
  let x : ℝ := (T : ℝ) / Real.log (K : ℝ) ^ 2
  have hx_ge1 : 1 ≤ x := (one_le_div hlogK_sq_pos).mpr hT
  let T_tilde : ℕ := Nat.floor x
  have hT_tilde_ge1 : 1 ≤ T_tilde := Nat.le_floor (by exact_mod_cast hx_ge1)
  have hT_tilde_real_le : (T_tilde : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hT_tilde_le_T : T_tilde ≤ T :=
    Nat.cast_le.mp (hT_tilde_real_le.trans (div_le_self (Nat.cast_nonneg T) hlogK_sq_ge1))
  have hη_tilde : Real.sqrt ((T_tilde : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ)) ≤ η := by
    have hmul : (T_tilde : ℝ) * Real.log (K : ℝ) ^ 2 ≤ (T : ℝ) :=
      (le_div_iff₀ hlogK_sq_pos).mp hT_tilde_real_le
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmul hK_pos.le)).trans hη
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hη
  obtain ⟨r, hr_lb⟩ := thm_lowerbound_slow_unbounded hK hT_tilde_ge1 hη_tilde alg
  have hT_tilde_ge_half : x / 2 ≤ (T_tilde : ℝ) := by
    by_cases hx2 : x < 2
    · have h1 : (1 : ℝ) ≤ (T_tilde : ℝ) := by exact_mod_cast hT_tilde_ge1
      linarith
    · have hfloor : x - 1 < (T_tilde : ℝ) := Nat.sub_one_lt_floor x
      linarith
  let L : ℝ := (1 / Real.sqrt 2) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.log (K : ℝ))
  have hL_nn : 0 ≤ L := by positivity
  have hL_le_sqrt : L ≤ Real.sqrt ((K : ℝ) * (T_tilde : ℝ)) := by
    rw [← Real.sqrt_sq hL_nn]
    refine Real.sqrt_le_sqrt ?_
    have hL_sq : L ^ 2 = (K : ℝ) * (x / 2) := by
      dsimp [L, x]
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      ring
    rw [hL_sq]
    exact mul_le_mul_of_nonneg_left hT_tilde_ge_half hK_pos.le
  refine ⟨r, ?_⟩
  calc (c_slow / Real.sqrt 2) * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.log (K : ℝ))
      = c_slow * L := by dsimp [L]; ring
    _ ≤ c_slow * Real.sqrt ((K : ℝ) * (T_tilde : ℝ)) :=
        mul_le_mul_of_nonneg_left hL_le_sqrt c_slow_pos.le
    _ ≤ expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T_tilde := hr_lb
    _ ≤ expectedRegret (gaussianBanditEnv r) η (PMF.uniformFintype A) alg T :=
        expectedRegret_mono_T (gaussianBanditEnv r) hη_pos (PMF.support_uniformFintype A) alg
          hT_tilde_le_T

/-! ### Horizon-unguarded counterexamples on $[0, 1]$-bounded bandits -/

/-- **Counterexample to Theorem 5.1 without a horizon lower bound on $[0, 1]$-bounded bandits**:
for every constant $c > 0$, there exist $K \ge 9$, $T \ge 1$ ($T = 1$),
$\eta \ge \sqrt{T (\log K)^2 / K}$, and an online bandit algorithm `alg` on `Fin K` such that on
*every* $[0, 1]$-bounded bandit environment `env`,
$\mathbb{E}[\mathrm{Regret}(T)] < c \sqrt{K T}$. -/
theorem not_forall_horizon_slow_lower_bound_bounded (c : ℝ) (hc : 0 < c) :
    ∃ (K : ℕ) (_ : NeZero K) (T : ℕ) (η : ℝ) (alg : BanditAlg (Fin K)),
      9 ≤ K ∧ 1 ≤ T ∧ Real.sqrt ((T : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ)) ≤ η ∧
        ∀ env : BanditEnv (Fin K), env.IsBounded →
          expectedRegret env η (PMF.uniformFintype (Fin K)) alg T <
            c * Real.sqrt ((K : ℝ) * (T : ℝ)) := by
  let K : ℕ := max 9 (Nat.ceil (1 / c ^ 2) + 1)
  have hK9 : 9 ≤ K := le_max_left _ _
  have hne : NeZero K := ⟨by omega⟩
  have hK_nat : Nat.ceil (1 / c ^ 2) + 1 ≤ K := le_max_right 9 _
  have hK_gt : (Nat.ceil (1 / c ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_nat
  have hinv_lt : 1 / c ^ 2 < (K : ℝ) :=
    (Nat.le_ceil (1 / c ^ 2)).trans_lt (by linarith)
  have hcK_sq : 1 < (c * Real.sqrt (K : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    have hmul := mul_lt_mul_of_pos_left hinv_lt (sq_pos_of_pos hc)
    rwa [mul_one_div_cancel (sq_pos_of_pos hc).ne'] at hmul
  have hcK_gt1 : 1 < c * Real.sqrt (K : ℝ) := by
    nlinarith [mul_pos hc (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < K))]
  let η : ℝ := Real.sqrt (((1 : ℕ) : ℝ) * Real.log (K : ℝ) ^ 2 / (K : ℝ))
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K, hne, 1, η, constBanditAlg (PMF.uniformFintype (Fin K)), hK9, le_rfl, le_rfl, ?_⟩
  intro env hbdd
  have hle1 : expectedRegret env η (PMF.uniformFintype (Fin K))
      (constBanditAlg (PMF.uniformFintype (Fin K))) 1 ≤ (1 : ℝ) := by
    simpa using expectedRegret_constBanditAlg_le_T env hη_pos (PMF.uniformFintype (Fin K)) hbdd 1
  refine hle1.trans_lt ?_
  simpa using hcK_gt1

/-- **Counterexample to Corollary 5.2 without a horizon lower bound on $[0, 1]$-bounded bandits**:
for every constant $c > 0$, there exist $K \ge 9$, $T \ge 1$ ($T = 1$), $\eta \ge \sqrt{T / K}$,
and an online bandit algorithm `alg` on `Fin K` such that on *every* $[0, 1]$-bounded bandit
environment `env`, $\mathbb{E}[\mathrm{Regret}(T)] < c \sqrt{K T} / \log K$. -/
theorem not_forall_horizon_cor_lowerbound_slow_bounded (c : ℝ) (hc : 0 < c) :
    ∃ (K : ℕ) (_ : NeZero K) (T : ℕ) (η : ℝ) (alg : BanditAlg (Fin K)),
      9 ≤ K ∧ 1 ≤ T ∧ Real.sqrt ((T : ℝ) / (K : ℝ)) ≤ η ∧
        ∀ env : BanditEnv (Fin K), env.IsBounded →
          expectedRegret env η (PMF.uniformFintype (Fin K)) alg T <
            c * (Real.sqrt ((K : ℝ) * (T : ℝ)) / Real.log (K : ℝ)) := by
  let B : ℕ := Nat.ceil ((4 / c + 1) ^ 4) + 1
  let K : ℕ := max 9 B
  have hK9 : 9 ≤ K := le_max_left _ _
  have hne : NeZero K := ⟨by omega⟩
  have hK_ge_B : ((4 / c + 1) ^ 4 : ℝ) < (K : ℝ) := by
    have h1 : (Nat.ceil ((4 / c + 1) ^ 4) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast (le_max_right 9 B)
    exact (Nat.le_ceil _).trans_lt (by linarith)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let u : ℝ := Real.sqrt (Real.sqrt (K : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hK_pos)
  have hu2 : u ^ 2 = Real.sqrt (K : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (K : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (K : ℝ) := by rw [hu2, Real.sq_sqrt hK_pos.le]
  have hu_gt : 4 / c < u := by
    by_contra! hle
    have hbase_pos : 0 < 4 / c + 1 := by positivity
    have h1 : u < 4 / c + 1 := by linarith
    have h2 : u ^ 2 < (4 / c + 1) ^ 2 := by nlinarith
    have h4 : u ^ 4 < (4 / c + 1) ^ 4 := by nlinarith [sq_nonneg u]
    linarith [hu4]
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hlogK_le : Real.log (K : ℝ) ≤ 4 * u := by
    have hlu : Real.log u ≤ u :=
      (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    rw [← hu4, Real.log_pow]
    push_cast; linarith
  have hquot_gt1 : 1 < c * (Real.sqrt (K : ℝ) / Real.log (K : ℝ)) := by
    rw [← hu2]
    have hdiv : u / 4 ≤ u ^ 2 / Real.log (K : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlogK_pos]
      nlinarith
    have hcu : 1 < c * (u / 4) := by
      have hm := mul_lt_mul_of_pos_left hu_gt hc
      rw [mul_div_cancel₀ _ hc.ne'] at hm
      linarith
    exact hcu.trans_le (mul_le_mul_of_nonneg_left hdiv hc.le)
  let η : ℝ := Real.sqrt (((1 : ℕ) : ℝ) / (K : ℝ))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine ⟨K, hne, 1, η, constBanditAlg (PMF.uniformFintype (Fin K)), hK9, le_rfl, le_rfl, ?_⟩
  intro env hbdd
  have hle1 : expectedRegret env η (PMF.uniformFintype (Fin K))
      (constBanditAlg (PMF.uniformFintype (Fin K))) 1 ≤ (1 : ℝ) := by
    simpa using expectedRegret_constBanditAlg_le_T env hη_pos (PMF.uniformFintype (Fin K)) hbdd 1
  refine hle1.trans_lt ?_
  simpa using hquot_gt1

end Papers.arxiv_2603_02155
