module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Defs
public import Papers.arxiv_2609_08885.Rounding

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Historical Exponential Sums, Complete-Event Increments, and Covariance Feasibility

This module establishes the historical column birth-mass and exponential-sum bounds, current
active-family mass estimates, exact dangerous-family and centered exponential-sum complete-event
updates, mass-cap inequalities, dangerous-restriction counting via Jensen's inequality, and
next-step semidefinite covariance feasibility for `arXiv:2609.08885`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08885.RowMode.activeCoeff`, `Papers.arxiv_2609_08885.bornSlots_spec`,
  `Papers.arxiv_2609_08885.liveSlots_spec`, `Papers.arxiv_2609_08885.dangerousSlots_spec`:
  slot and active-row invariant extraction API.
* `Papers.arxiv_2609_08885.birthMass_le`, `Papers.arxiv_2609_08885.weightedExpSum_nonneg`,
  `Papers.arxiv_2609_08885.weightedExpSum_le`,
  `Papers.arxiv_2609_08885.exp_mul_sum_dangerousSlots_le`: historical column birth-mass and
  exponential-sum estimates.
* `Papers.arxiv_2609_08885.currentClassMass`,
  `Papers.arxiv_2609_08885.sum_currentClassMass_le`: current active-family alive squared mass
  $\mathcal{E}_k^{\mathrm{cur}}$ and total mass bound.
* `Papers.arxiv_2609_08885.retiringSlots`, `Papers.arxiv_2609_08885.newlyCrossingSlots`,
  `Papers.arxiv_2609_08885.dangerousSlots_completeStep_eq`,
  `Papers.arxiv_2609_08885.centeredExpSum_completeStep_sub`,
  `Papers.arxiv_2609_08885.centeredExpSum_completeStep_sub_le`: exact dangerous-set update
  $\mathcal{D}^+ = (\mathcal{D} \cup \mathcal{C}) \setminus \mathcal{T}$ and complete-event
  exponential-sum increment identity and smooth upper bound.
* `Papers.arxiv_2609_08885.affineSI_mul_slotWeight_le_classRho`,
  `Papers.arxiv_2609_08885.affineSI_mul_sq_le_classRho_mul_exp`,
  `Papers.arxiv_2609_08885.outer_exp_bracket_eq_zero`: mass-cap inequalities and potential
  normalization cancellation identity.
* `Papers.arxiv_2609_08885.jensen_centeredExpSum_le`,
  `Papers.arxiv_2609_08885.card_dangerousSlots_general_le`,
  `Papers.arxiv_2609_08885.card_dangerousSlots_lt`: Jensen potential estimate and dangerous
  restriction count $|\mathcal{D}_k| < (\delta_k / 2) h$.
* `Papers.arxiv_2609_08885.classAffineMatrix`, `Papers.arxiv_2609_08885.liveAffineMatrix`,
  `Papers.arxiv_2609_08885.affine_charge_le`,
  `Papers.arxiv_2609_08885.exists_feasible_state_covariance`: active and live signed
  moving-gradient matrices, affine SDP charge bound, and next-step covariance feasibility.

## Source correspondence

Anchored to `arXiv:2609.08885`:

* `sections/capital.tex`: `updatedLiveCapVal_eq_exp_of_lt`,
  `updatedLiveCapVal_eq_exp_of_crossing`, `birthMass_le`, `sum_liveSlots_slotWeight_le`,
  `weightedExpSum_nonneg`, `weightedExpSum_le`, `exp_mul_sum_dangerousSlots_le`,
  `currentClassMass`, `sum_currentClassMass_le`.
* `sections/capital.tex`: `retiringSlots`, `newlyCrossingSlots`,
  `dangerousSlots_completeStep_eq`, `centeredExpSum_completeStep_sub`,
  `centeredExpSum_completeStep_sub_le`, `affineSI_mul_slotWeight_le_classRho`,
  `affineSI_mul_sq_le_classRho_mul_exp`, `quadForm_liveSlots_le_classRho_mul_exp`,
  `outer_exp_bracket_eq_zero`.
* `sections/schedule.tex`:
  `jensen_centeredExpSum_le`, `card_dangerousSlots_general_le`, `card_dangerousSlots_lt`,
  `classAffineMatrix`, `liveAffineMatrix`, `affine_charge_le`,
  `exists_feasible_state_covariance`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_08885

/-! ### Slot and row extraction API from `RowStateInv` -/

/-- Active unsigned coefficient vector $c$ of a `RowMode` ($0$ when `.large` or `.terminal`). -/
def RowMode.activeCoeff {J : Type*} : RowMode J → (J → ℝ)
  | .active _ c _ => c
  | _ => 0

@[simp, grind =]
lemma RowMode.activeCoeff_large {J : Type*} :
    (RowMode.large : RowMode J).activeCoeff = 0 := by rfl

@[simp, grind =]
lemma RowMode.activeCoeff_active {J : Type*} (k : ℕ) (c u : J → ℝ) :
    (RowMode.active k c u).activeCoeff = c := by rfl

@[simp, grind =]
lemma RowMode.activeCoeff_terminal {J : Type*} (r u : J → ℝ) :
    (RowMode.terminal r u).activeCoeff = 0 := by rfl

private lemma exp_classLambda_mul_lt_of_lt {R Z : ℝ} {k : ℕ} (hR : 0 ≤ R)
    (hZ : Z < classThreshold R k) :
    Real.exp (classLambda R k * Z) < Real.exp (classLogParam k) := by
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  apply Real.exp_lt_exp.mpr
  calc
    classLambda R k * Z < classLambda R k * classThreshold R k := mul_lt_mul_of_pos_left hZ hlam
    _ = classLogParam k := by rw [classLambda_def, div_mul_cancel₀ _ hB.ne']

/-- An old live record that remains strictly below $B_k(R)$ at $x^+$ updates to
$\exp(\lambda_k(R) Z_a(x^+))$. -/
theorem updatedLiveCapVal_eq_exp_of_lt {J : Type*} [Fintype J] {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {sl : ClassSlot J} {x x' : J → ℝ} {ε : Sign}
    (hcap : sl.capVal =
      Real.exp (classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x))
    (hlt : regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' < classThreshold R k) :
    updatedLiveCapVal R k sl x x' ε =
      Real.exp (classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x') := by
  rw [updatedLiveCapVal_def, hcap, ← Real.exp_add]
  have hlin : classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x +
      classLambda R k * (regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' -
        regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x) =
      classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' := by ring
  rw [hlin]
  exact min_eq_right (exp_classLambda_mul_lt_of_lt hR hlt).le

/-- At a first threshold crossing $Z_a(x^+) \ge B_k(R)$, the capped live update sets
$X_a^+ = e^{L_k}$ exactly. -/
theorem updatedLiveCapVal_eq_exp_of_crossing {J : Type*} [Fintype J] {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {sl : ClassSlot J} {x x' : J → ℝ} {ε : Sign}
    (hcap : sl.capVal =
      Real.exp (classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x))
    (hge : classThreshold R k ≤ regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x') :
    updatedLiveCapVal R k sl x x' ε = Real.exp (classLogParam k) := by
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  rw [updatedLiveCapVal_def, hcap, ← Real.exp_add]
  have hlin : classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x +
      classLambda R k * (regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' -
        regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x) =
      classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' := by ring
  rw [hlin]; apply min_eq_left (Real.exp_le_exp.mpr ?_)
  calc
    classLogParam k = classLambda R k * classThreshold R k := by
      rw [classLambda_def, div_mul_cancel₀ _ hB.ne']
    _ ≤ classLambda R k * regDiscrepancy (classBeta R k) sl.coeff sl.birth ε x' :=
      mul_le_mul_of_nonneg_left hge hlam.le

private lemma bornSlot_coeff_eq_zero_or_entry {M J : Type*} [Fintype M] [Fintype J] {K : ℕ}
    {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) {k : ℕ} {a : M × Sign}
    (ha : a ∈ S.bornSlots k) (j : J) :
    (S.slots k a).coeff j = 0 ∨ (S.slots k a).coeff j = A a.1 j := by
  rcases a with ⟨i, ε⟩
  have hne : (S.slots k (i, ε)).status ≠ .unborn := (S.mem_bornSlots_iff).mp ha
  have hm := (hRow i).mode_inv
  cases hmode : (S.rows i).mode with
  | large =>
    rw [hmode, RowModeInv_large] at hm
    exact absurd (hm.2.2.2.2 k ε) hne
  | active k_act c_act u_act =>
    rw [hmode, RowModeInv_active] at hm
    rcases hm with ⟨_, _, hc_supp, _, _, _, _, _, _, hsl_act, hunborn_gt, hret_lt⟩
    rcases lt_trichotomy k k_act with hlt | rfl | hgt
    · rcases hret_lt k hlt ε with hunb | ⟨_, hsupp, _⟩
      · exact absurd hunb hne
      · exact hsupp j
    · exact (hsl_act ε).1 ▸ hc_supp j
    · exact absurd (hunborn_gt k hgt ε) hne
  | terminal r_term u_term =>
    rw [hmode, RowModeInv_terminal] at hm
    rcases hm with ⟨_, _, _, _, hret_le, hunborn_gt⟩
    by_cases hk : k ≤ K
    · rcases hret_le k hk ε with hunb | ⟨_, hsupp, _⟩
      · exact absurd hunb hne
      · exact hsupp j
    · exact absurd (hunborn_gt k (not_le.mp hk) ε) hne

/-- Extraction of class bound, input-coordinate support, and capped exponential bounds
$0 < X_a \le e^{L_k}$ for every born slot $a$ in class $k$. -/
theorem bornSlots_spec {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) {k : ℕ} {a : M × Sign}
    (ha : a ∈ S.bornSlots k) :
    k ≤ K ∧
      (∀ j : J, (S.slots k a).coeff j = 0 ∨ (S.slots k a).coeff j = A a.1 j) ∧
      0 < (S.slots k a).capVal ∧
      (S.slots k a).capVal ≤ Real.exp (classLogParam k) := by
  have hsupp := bornSlot_coeff_eq_zero_or_entry hRow ha
  rcases a with ⟨i, ε⟩
  have hne : (S.slots k (i, ε)).status ≠ .unborn := (S.mem_bornSlots_iff).mp ha
  have hm := (hRow i).mode_inv
  cases hmode : (S.rows i).mode with
  | large =>
    rw [hmode, RowModeInv_large] at hm
    exact absurd (hm.2.2.2.2 k ε) hne
  | active k_act c_act u_act =>
    rw [hmode, RowModeInv_active] at hm
    rcases hm with ⟨hk_act, _, _, _, _, _, _, _, _, hsl_act, hunborn_gt, hret_lt⟩
    rcases lt_trichotomy k k_act with hlt | rfl | hgt
    · rcases hret_lt k hlt ε with hunb | ⟨_, _, hpos, hle⟩
      · exact absurd hunb hne
      · exact ⟨hlt.le.trans hk_act, hsupp, hpos, hle⟩
    · rcases (hsl_act ε).2.2 with ⟨_, hZ, hcap⟩ | ⟨_, hcap, _⟩
      · exact ⟨hk_act, hsupp, hcap ▸ Real.exp_pos _,
          hcap ▸ (exp_classLambda_mul_lt_of_lt hR hZ).le⟩
      · exact ⟨hk_act, hsupp, hcap ▸ Real.exp_pos _, hcap.le⟩
    · exact absurd (hunborn_gt k hgt ε) hne
  | terminal r_term u_term =>
    rw [hmode, RowModeInv_terminal] at hm
    rcases hm with ⟨_, _, _, _, hret_le, hunborn_gt⟩
    by_cases hk : k ≤ K
    · rcases hret_le k hk ε with hunb | ⟨_, _, hpos, hle⟩
      · exact absurd hunb hne
      · exact ⟨hk, hsupp, hpos, hle⟩
    · exact absurd (hunborn_gt k (not_le.mp hk) ε) hne

private lemma mode_eq_active_of_not_unborn_not_retired {M J : Type*} [Fintype J] {K : ℕ}
    {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} {i : M}
    (hri : RowStateInv K R γ A b S i) {k : ℕ} {ε : Sign}
    (hunb : (S.slots k (i, ε)).status ≠ .unborn)
    (hret : (S.slots k (i, ε)).status ≠ .retired) :
    ∃ c_act u_act : J → ℝ, (S.rows i).mode = .active k c_act u_act := by
  have hm := hri.mode_inv
  cases hmode : (S.rows i).mode with
  | large =>
    rw [hmode, RowModeInv_large] at hm
    exact absurd (hm.2.2.2.2 k ε) hunb
  | active k_act c_act u_act =>
    rw [hmode, RowModeInv_active] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, hunborn_gt, hret_lt⟩
    rcases lt_trichotomy k k_act with hlt | rfl | hgt
    · rcases hret_lt k hlt ε with h1 | ⟨h2, _⟩
      · exact absurd h1 hunb
      · exact absurd h2 hret
    · exact ⟨c_act, u_act, rfl⟩
    · exact absurd (hunborn_gt k hgt ε) hunb
  | terminal r_term u_term =>
    rw [hmode, RowModeInv_terminal] at hm
    rcases hm with ⟨_, _, _, _, hret_le, hunborn_gt⟩
    by_cases hk : k ≤ K
    · rcases hret_le k hk ε with h1 | ⟨h2, _⟩
      · exact absurd h1 hunb
      · exact absurd h2 hret
    · exact absurd (hunborn_gt k (not_le.mp hk) ε) hunb

/-- Extraction of active-row synchronization, $\ell_2$ and $\ell_\infty$ bounds, and strict cap
bounds $0 < X_a < e^{L_k}$ for every live slot $a \in \mathcal{U}_k$. -/
theorem liveSlots_spec {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) {k : ℕ} {a : M × Sign}
    (ha : a ∈ S.liveSlots k) :
    k ≤ K ∧
      a.1 ∈ S.activeRows k ∧
      (S.slots k a).coeff = (S.rows a.1).mode.activeCoeff ∧
      ∑ p : J, (S.slots k a).coeff p ^ 2 ≤ classSize k ∧
      (∀ p : J, |(S.slots k a).coeff p| ≤ classSize k / classThreshold R k) ∧
      0 < (S.slots k a).capVal ∧
      (S.slots k a).capVal < Real.exp (classLogParam k) := by
  rcases a with ⟨i, ε⟩
  have hlive : (S.slots k (i, ε)).status = .live := (S.mem_liveSlots_iff).mp ha
  obtain ⟨c_act, u_act, hmode⟩ := mode_eq_active_of_not_unborn_not_retired (hRow i)
    (by rw [hlive]; decide) (by rw [hlive]; decide)
  have hm := (hRow i).mode_inv
  rw [hmode, RowModeInv_active] at hm
  rcases hm with ⟨hk_act, _, _, _, hsq, hcap_inf, _, _, _, hsl_act, _, _⟩
  obtain ⟨hcoeff, _, hbranch⟩ := hsl_act ε
  rcases hbranch with ⟨_, hZ, hcap⟩ | ⟨hdang, _⟩
  · refine ⟨hk_act, ?_, ?_, hcoeff ▸ hsq, fun p ↦ hcoeff ▸ hcap_inf p,
        hcap ▸ Real.exp_pos _, hcap ▸ exp_classLambda_mul_lt_of_lt hR hZ⟩
    · simp [S.mem_activeRows_iff, hmode]
    · simp [hcoeff, hmode]
  · rw [hlive] at hdang; cases hdang

/-- Extraction of active-row synchronization, frozen cap $X_a = e^{L_k}$, and active alive-mass
lower bound $r_x(c_a) > s_k / 2$ for every dangerous slot $a \in \mathcal{D}_k$. -/
theorem dangerousSlots_spec {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) {k : ℕ} {a : M × Sign}
    (ha : a ∈ S.dangerousSlots k) :
    k ≤ K ∧
      a.1 ∈ S.activeRows k ∧
      (S.slots k a).coeff = (S.rows a.1).mode.activeCoeff ∧
      (S.slots k a).capVal = Real.exp (classLogParam k) ∧
      classSize k / 2 < aliveSize γ S.point (S.slots k a).coeff := by
  rcases a with ⟨i, ε⟩
  have hdang : (S.slots k (i, ε)).status = .dangerous := (S.mem_dangerousSlots_iff).mp ha
  obtain ⟨c_act, u_act, hmode⟩ := mode_eq_active_of_not_unborn_not_retired (hRow i)
    (by rw [hdang]; decide) (by rw [hdang]; decide)
  have hm := (hRow i).mode_inv
  rw [hmode, RowModeInv_active] at hm
  rcases hm with ⟨hk_act, _, _, halive, _, _, _, _, _, hsl_act, _, _⟩
  obtain ⟨hcoeff, _, hbranch⟩ := hsl_act ε
  rcases hbranch with ⟨hlive, _⟩ | ⟨_, hcap, _⟩
  · rw [hdang] at hlive; cases hlive
  · refine ⟨hk_act, ?_, ?_, hcap, hcoeff ▸ halive⟩
    · simp [S.mem_activeRows_iff, hmode]
    · simp [hcoeff, hmode]

/-! ### Historical column mass and exponential-sum bounds -/

/-- Historical column birth mass $I^{(j,k)}$ is always nonnegative. -/
theorem birthMass_nonneg {M J : Type*} [Fintype M] (S : CompleteState M J) (k : ℕ) (j : J) :
    0 ≤ S.birthMass k j := by
  rw [CompleteState.birthMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ slotWeight_nonneg k _ j

/-- Historical column birth-mass bound $I^{(j,k)} \le 2 / s_k$. -/
theorem birthMass_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) {j : J}
    (hcol : ∑ i : M, A i j ^ 2 ≤ 1) :
    S.birthMass k j ≤ 2 / classSize k := by
  have hs : 0 < classSize k := classSize_pos k
  have hsum_sq : ∑ a ∈ S.bornSlots k, ((S.slots k a).coeff j) ^ 2 ≤ 2 := by
    calc
      ∑ a ∈ S.bornSlots k, ((S.slots k a).coeff j) ^ 2
        ≤ ∑ a ∈ S.bornSlots k, A a.1 j ^ 2 := Finset.sum_le_sum fun a ha ↦ by
          rcases bornSlot_coeff_eq_zero_or_entry hRow ha j with h0 | hAij
          · rw [h0, zero_pow (by omega)]; exact sq_nonneg _
          · rw [hAij]
      _ ≤ ∑ a : M × Sign, A a.1 j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 2 * ∑ i : M, A i j ^ 2 := by
          rw [Fintype.sum_prod_type]; simp only [Sign.sum_univ, ← two_mul, ← Finset.mul_sum]
      _ ≤ 2 := by linarith
  rw [CompleteState.birthMass_def]
  simp only [slotWeight_apply, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hsum_sq hs.le

/-- Live column weight sum $\sum_{a \in \mathcal{U}_k} q_a^{(j)}$ is at most $2 / s_k$. -/
theorem sum_liveSlots_slotWeight_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) {j : J}
    (hcol : ∑ i : M, A i j ^ 2 ≤ 1) :
    ∑ a ∈ S.liveSlots k, slotWeight k (S.slots k a).coeff j ≤ 2 / classSize k := by
  have hsub : S.liveSlots k ⊆ S.bornSlots k := fun a ha ↦ by
    rw [S.mem_liveSlots_iff] at ha; rw [S.mem_bornSlots_iff, ha]; decide
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ slotWeight_nonneg k _ j).trans ?_
  rw [← CompleteState.birthMass_def]
  exact birthMass_le hRow k hcol

/-- Nonnegativity $0 \le \Phi^{(j,k)}$ of the weighted historical exponential sum. -/
theorem weightedExpSum_nonneg {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) (j : J) :
    0 ≤ S.weightedExpSum k j := by
  rw [CompleteState.weightedExpSum_def]
  exact Finset.sum_nonneg fun _ ha ↦
    mul_nonneg (slotWeight_nonneg k _ j) (bornSlots_spec hR hRow ha).2.2.1.le

/-- Upper bound $\Phi^{(j,k)} \le 2 e^{L_k} / s_k$ on the weighted historical exponential sum. -/
theorem weightedExpSum_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) {j : J}
    (hcol : ∑ i : M, A i j ^ 2 ≤ 1) :
    S.weightedExpSum k j ≤ 2 * Real.exp (classLogParam k) / classSize k := by
  calc
    S.weightedExpSum k j
      ≤ ∑ a ∈ S.bornSlots k,
          slotWeight k (S.slots k a).coeff j * Real.exp (classLogParam k) := by
        rw [CompleteState.weightedExpSum_def]
        exact Finset.sum_le_sum fun _ ha ↦
          mul_le_mul_of_nonneg_left (bornSlots_spec hR hRow ha).2.2.2 (slotWeight_nonneg k _ j)
    _ = S.birthMass k j * Real.exp (classLogParam k) := by
        rw [CompleteState.birthMass_def, Finset.sum_mul]
    _ ≤ (2 / classSize k) * Real.exp (classLogParam k) :=
        mul_le_mul_of_nonneg_right (birthMass_le hRow k hcol) (Real.exp_pos _).le
    _ = 2 * Real.exp (classLogParam k) / classSize k := by ring

/-- Dangerous-family column capital lower bound
$e^{L_k} \sum_{a \in \mathcal{D}_k} q_a^{(j)} \le I^{(j,k)} + G^{(j,k)}$. -/
theorem exp_mul_sum_dangerousSlots_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) (j : J) :
    Real.exp (classLogParam k) *
        (∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j) ≤
      S.birthMass k j + S.centeredExpSum k j := by
  have hsub : S.dangerousSlots k ⊆ S.bornSlots k := fun a ha ↦ by
    rw [S.mem_dangerousSlots_iff] at ha; rw [S.mem_bornSlots_iff, ha]; decide
  have hsum_eq :
      Real.exp (classLogParam k) *
          (∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j) =
        ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j * (S.slots k a).capVal := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [(dangerousSlots_spec hRow ha).2.2.2.1, mul_comm]
  rw [hsum_eq, CompleteState.centeredExpSum_def, add_sub_cancel, CompleteState.weightedExpSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ ha _ ↦
    mul_nonneg (slotWeight_nonneg k _ j) (bornSlots_spec hR hRow ha).2.2.1.le

/-! ### Current active-family alive mass -/

/-- Total alive squared mass $\mathcal{E}_k^{\mathrm{cur}} = \sum_{i \in \mathrm{activeRows}_k}
r_x(c_i)$ of the current unsigned family in class $k$. -/
noncomputable def currentClassMass {M J : Type*} [Fintype M] [Fintype J] (γ : ℝ)
    (S : CompleteState M J) (k : ℕ) : ℝ :=
  ∑ i ∈ S.activeRows k, aliveSize γ S.point (S.rows i).mode.activeCoeff

lemma currentClassMass_def {M J : Type*} [Fintype M] [Fintype J] (γ : ℝ)
    (S : CompleteState M J) (k : ℕ) :
    currentClassMass γ S k =
      ∑ i ∈ S.activeRows k, aliveSize γ S.point (S.rows i).mode.activeCoeff := by rfl

/-- Current class alive mass $\mathcal{E}_k^{\mathrm{cur}}$ is always nonnegative. -/
theorem currentClassMass_nonneg {M J : Type*} [Fintype M] [Fintype J] (γ : ℝ)
    (S : CompleteState M J) (k : ℕ) :
    0 ≤ currentClassMass γ S k :=
  Finset.sum_nonneg fun _ _ ↦ aliveSize_nonneg γ S.point _

private lemma sq_activeCoeff_le_entry_sq {M J : Type*} [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} {i : M}
    (hri : RowStateInv K R γ A b S i) (j : J) :
    ((S.rows i).mode.activeCoeff j) ^ 2 ≤ A i j ^ 2 := by
  have hm := hri.mode_inv
  cases hmode : (S.rows i).mode with
  | large => simpa using sq_nonneg (A i j)
  | terminal r u => simpa using sq_nonneg (A i j)
  | active k c u =>
    rw [hmode, RowModeInv_active] at hm
    simp only [RowMode.activeCoeff_active]
    rcases hm.2.2.1 j with h0 | hAij
    · rw [h0, zero_pow (by omega)]; exact sq_nonneg _
    · rw [hAij]

/-- Total current active-family alive squared mass across all classes $0 \le k \le K$ is at most
$h = |\mathrm{aliveSet}(\gamma, x)|$. -/
theorem sum_currentClassMass_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1) :
    ∑ k ∈ Finset.range (K + 1), currentClassMass γ S k ≤ ((aliveSet γ S.point).card : ℝ) := by
  classical
  have hdisj : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint S.activeRows := by
    intro k₁ _ k₂ _ hne
    change Disjoint (S.activeRows k₁) (S.activeRows k₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [S.mem_activeRows_iff] at hi₁ hi₂
    cases hm : (S.rows i).mode with
    | large => rw [hm] at hi₁; exact (RowMode.not_isActiveIn_large k₁ hi₁).elim
    | terminal r u => rw [hm] at hi₁; exact (RowMode.not_isActiveIn_terminal k₁ r u hi₁).elim
    | active k_act c u =>
      rw [hm, RowMode.isActiveIn_active_iff] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
  calc
    ∑ k ∈ Finset.range (K + 1), currentClassMass γ S k
      = ∑ i ∈ (Finset.range (K + 1)).biUnion S.activeRows,
          aliveSize γ S.point (S.rows i).mode.activeCoeff := by
        simp only [currentClassMass_def]; exact (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ i ∈ (Finset.range (K + 1)).biUnion S.activeRows, aliveSize γ S.point (A i) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [aliveSize_def, aliveSize_def]
          exact Finset.sum_le_sum fun j _ ↦ sq_activeCoeff_le_entry_sq (hRow i) j
    _ ≤ ∑ i : M, aliveSize γ S.point (A i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ aliveSize_nonneg γ S.point (A i)
    _ = ∑ j ∈ aliveSet γ S.point, ∑ i : M, A i j ^ 2 := by
        simp only [aliveSize_def]; exact Finset.sum_comm
    _ ≤ ∑ _j ∈ aliveSet γ S.point, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hA j
    _ = ((aliveSet γ S.point).card : ℝ) := by simp

/-! ### Dangerous-family update and complete-event exponential-sum increment -/

/-- Finset $\mathcal{T}_k$ of signed slots $(i, \varepsilon)$ whose current class-$k$ restriction
retires at $x^+ = x + \gamma v$. -/
noncomputable def retiringSlots {M J : Type*} [Fintype M] [Fintype J] (γ : ℝ)
    (S : CompleteState M J) (v : J → ℝ) (k : ℕ) : Finset (M × Sign) := by
  classical
  exact Finset.univ.filter fun a ↦
    a.1 ∈ S.activeRows k ∧
      ¬ classSize k / 2 < aliveSize γ (S.point + γ • v) (S.rows a.1).mode.activeCoeff

@[simp, grind =]
lemma mem_retiringSlots_iff {M J : Type*} [Fintype M] [Fintype J] {γ : ℝ}
    {S : CompleteState M J} {v : J → ℝ} {k : ℕ} {a : M × Sign} :
    a ∈ retiringSlots γ S v k ↔
      a.1 ∈ S.activeRows k ∧
        ¬ classSize k / 2 < aliveSize γ (S.point + γ • v) (S.rows a.1).mode.activeCoeff := by
  classical simp [retiringSlots]

/-- Characterization of `retiringSlots` directly in terms of `.active k c_old u_old`. -/
theorem mem_retiringSlots_iff_exists {M J : Type*} [Fintype M] [Fintype J] {γ : ℝ}
    {S : CompleteState M J} {v : J → ℝ} {k : ℕ} {a : M × Sign} :
    a ∈ retiringSlots γ S v k ↔
      ∃ c_old u_old : J → ℝ,
        (S.rows a.1).mode = .active k c_old u_old ∧
        ¬ classSize k / 2 < aliveSize γ (S.point + γ • v) c_old := by
  rw [mem_retiringSlots_iff, S.mem_activeRows_iff]
  cases hm : (S.rows a.1).mode with
  | large => simp
  | terminal r u => simp
  | active k_old c_old u_old =>
    simp only [RowMode.isActiveIn_active_iff, RowMode.activeCoeff_active]
    exact ⟨fun ⟨rfl, hret⟩ ↦ ⟨c_old, u_old, rfl, hret⟩,
      fun ⟨_, _, heq, hret⟩ ↦ by cases heq; exact ⟨rfl, hret⟩⟩

/-- Finset $\mathcal{C}_k$ of old live signed slots $a \in \mathcal{U}_k$ whose regularized
discrepancy reaches $B_k(R)$ at $x^+ = x + \gamma v$. -/
noncomputable def newlyCrossingSlots {M J : Type*} [Fintype M] [Fintype J] (R γ : ℝ)
    (S : CompleteState M J) (v : J → ℝ) (k : ℕ) : Finset (M × Sign) := by
  classical
  exact (S.liveSlots k).filter fun a ↦
    classThreshold R k ≤
      regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
        (S.point + γ • v)

@[simp, grind =]
lemma mem_newlyCrossingSlots_iff {M J : Type*} [Fintype M] [Fintype J] {R γ : ℝ}
    {S : CompleteState M J} {v : J → ℝ} {k : ℕ} {a : M × Sign} :
    a ∈ newlyCrossingSlots R γ S v k ↔
      a ∈ S.liveSlots k ∧
        classThreshold R k ≤
          regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
            (S.point + γ • v) := by
  classical simp [newlyCrossingSlots]

private lemma le_of_normalizeAux_active {J : Type*} [Fintype J] (B : ℕ → ℝ) (V : Finset J) :
    ∀ (rem p k_new : ℕ) (v c_new : J → ℝ),
      (normalizeAux B V rem p v).outcome = .active k_new c_new → p ≤ k_new
  | 0, _, _, _, _, h => by simp at h
  | rem + 1, p, k_new, v, c_new, h => by
    by_cases hle : ∑ j : J, v j ^ 2 ≤ classSize (p + 1)
    · rw [normalizeAux_succ_of_le B V rem p hle] at h
      exact Nat.le_of_succ_le (le_of_normalizeAux_active B V rem (p + 1) k_new v c_new h)
    · by_cases hc : classSize (p + 1) < ∑ j : J, (peelRetained (classSize p) (B p) V v j) ^ 2
      · rw [normalizeAux_succ_of_gt_active B V rem p hle hc] at h
        cases h; exact le_rfl
      · rw [normalizeAux_succ_of_gt_cont B V rem p hle hc] at h
        exact Nat.le_of_succ_le (le_of_normalizeAux_active B V rem (p + 1) k_new _ c_new h)

private lemma le_of_normalizeFrom_active {J : Type*} [Fintype J] {K p k_new : ℕ} {B : ℕ → ℝ}
    {V : Finset J} {v c_new : J → ℝ}
    (h : (normalizeFrom K B p V v).outcome = .active k_new c_new) :
    p ≤ k_new := by
  rw [normalizeFrom_def] at h
  exact le_of_normalizeAux_active B V (K + 1 - p) p k_new v c_new h

/-- Exact dangerous-family update $\mathcal{D}_k^+ = (\mathcal{D}_k \cup \mathcal{C}_k) \setminus
\mathcal{T}_k$ across the provisional complete step along $v$. -/
theorem dangerousSlots_completeStep_eq {M J : Type*} [Fintype M] [DecidableEq M] [Fintype J]
    {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (v : J → ℝ) (k : ℕ) :
    (completeStep K R γ A S v).dangerousSlots k =
      (S.dangerousSlots k ∪ newlyCrossingSlots R γ S v k) \ retiringSlots γ S v k := by
  ext ⟨i, ε⟩
  simp only [CompleteState.mem_dangerousSlots_iff, Finset.mem_sdiff, Finset.mem_union,
    mem_newlyCrossingSlots_iff, CompleteState.mem_liveSlots_iff, mem_retiringSlots_iff,
    CompleteState.mem_activeRows_iff]
  have hm := (hRow i).mode_inv
  cases hmode : (S.rows i).mode with
  | large =>
    rw [hmode, RowModeInv_large] at hm
    have hunb : (S.slots k (i, ε)).status = .unborn := hm.2.2.2.2 k ε
    by_cases hl : largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)
    · rw [completeStep_slots_large_stay K R γ A S v k ε hmode hl]; simp [hunb]
    · rw [completeStep_slots_large_enter K R γ A S v k ε hmode hl]
      dsimp only
      cases (normalizeFrom K (classThreshold R) 0 (aliveSet γ (S.point + γ • v))
        (restrictVec (aliveSet γ (S.point + γ • v)) (A i))).outcome with
      | active k_new c_new =>
        rcases eq_or_ne k k_new with rfl | hk
        · simp [hunb]
        · simp [hk, hunb]
      | terminal r_new => simp [hunb]
  | terminal r_old u_old =>
    rw [hmode, RowModeInv_terminal] at hm
    rw [completeStep_slots_terminal K R γ A S v k ε hmode]
    rcases hm with ⟨_, _, _, _, hret_le, hunborn_gt⟩
    by_cases hk : k ≤ K
    · rcases hret_le k hk ε with hunb | ⟨hret, _⟩ <;> [simp [hunb]; simp [hret]]
    · simp [hunborn_gt k (not_le.mp hk) ε]
  | active k_old c_old u_old =>
    rw [hmode, RowModeInv_active] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, hsl_act, hunborn_gt, hret_lt⟩
    rcases eq_or_ne k k_old with rfl | hk
    · obtain ⟨hcoeff, hbirth, hbranch⟩ := hsl_act ε
      by_cases hsurv : classSize k / 2 < aliveSize γ (S.point + γ • v) c_old
      · rw [completeStep_slots_active_survive K R γ A S v k ε hmode hsurv]
        dsimp only; rw [hcoeff, hbirth]
        rcases hbranch with ⟨hlive, _⟩ | ⟨hdang, _⟩
        · by_cases hcross :
              classThreshold R k ≤
                regDiscrepancy (classBeta R k) c_old u_old ε (S.point + γ • v) <;>
            simp [hlive, hsurv, hcross]
        · simp [hdang, hsurv]
      · rw [completeStep_slots_active_retire K R γ A S v k ε hmode hsurv]; simp [hsurv]
    · have hne_old : k_old ≠ k := Ne.symm hk
      have hnot_dl :
          (S.slots k (i, ε)).status ≠ .dangerous ∧ (S.slots k (i, ε)).status ≠ .live := by
        rcases lt_trichotomy k k_old with hlt | rfl | hgt
        · rcases hret_lt k hlt ε with hunb | ⟨hret, _⟩ <;> [rw [hunb]; rw [hret]] <;> decide
        · exact absurd rfl hk
        · rw [hunborn_gt k hgt ε]; decide
      by_cases hsurv : classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old
      · rw [completeStep_slots_active_survive K R γ A S v k ε hmode hsurv]
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        simp [hnot_dl.1, hnot_dl.2, hne_old]
      · rw [completeStep_slots_active_retire K R γ A S v k ε hmode hsurv]
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        cases (normalizeFrom K (classThreshold R) (k_old + 1) (aliveSet γ (S.point + γ • v))
          (restrictVec (aliveSet γ (S.point + γ • v)) c_old)).outcome with
        | active k_new c_new =>
          rcases eq_or_ne k k_new with rfl | hkn <;>
            [simp [hnot_dl.1, hnot_dl.2, hne_old]; simp [hkn, hnot_dl.1, hnot_dl.2, hne_old]]
        | terminal r_new => simp [hnot_dl.1, hnot_dl.2, hne_old]

private noncomputable def centeredSlotTerm {J : Type*} (k : ℕ) (j : J) (sl : ClassSlot J) : ℝ :=
  if sl.status = .unborn then 0 else slotWeight k sl.coeff j * (sl.capVal - 1)

private lemma centeredExpSum_eq_univ_sum {M J : Type*} [Fintype M] (S : CompleteState M J)
    (k : ℕ) (j : J) :
    S.centeredExpSum k j = ∑ a : M × Sign, centeredSlotTerm k j (S.slots k a) := by
  classical
  have hborn : S.bornSlots k = Finset.univ.filter (fun a ↦ (S.slots k a).status ≠ .unborn) := by
    ext a; simp
  rw [CompleteState.centeredExpSum_eq_sum, hborn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [centeredSlotTerm]
  by_cases h : (S.slots k a).status = .unborn <;> simp [h]

/-- Exact complete-event increment identity for the centered exponential sum $G^{(j,k)}$:
$G^{+(j,k)} - G^{(j,k)} = \sum_{a \in \mathcal{U}_k} q_a^{(j)} (X_a^+ - X_a)$. -/
theorem centeredExpSum_completeStep_sub {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) (j : J) (v : J → ℝ) :
    (completeStep K R γ A S v).centeredExpSum k j - S.centeredExpSum k j =
      ∑ a ∈ S.liveSlots k,
        slotWeight k (S.slots k a).coeff j *
          (updatedLiveCapVal R k (S.slots k a) S.point (S.point + γ • v) a.2 -
            (S.slots k a).capVal) := by
  classical
  have hlive_set : S.liveSlots k = Finset.univ.filter (fun a ↦ (S.slots k a).status = .live) := by
    ext a; simp
  rw [centeredExpSum_eq_univ_sum, centeredExpSum_eq_univ_sum, ← Finset.sum_sub_distrib,
    hlive_set, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ⟨i, ε⟩ _ ↦ ?_
  have hm := (hRow i).mode_inv
  cases hmode : (S.rows i).mode with
  | large =>
    rw [hmode, RowModeInv_large] at hm
    have hunb : (S.slots k (i, ε)).status = .unborn := hm.2.2.2.2 k ε
    by_cases hl : largeRowCutoff < aliveSize γ (S.point + γ • v) (A i)
    · rw [completeStep_slots_large_stay K R γ A S v k ε hmode hl]
      simp [centeredSlotTerm, hunb]
    · rw [completeStep_slots_large_enter K R γ A S v k ε hmode hl]
      dsimp only
      cases (normalizeFrom K (classThreshold R) 0 (aliveSet γ (S.point + γ • v))
        (restrictVec (aliveSet γ (S.point + γ • v)) (A i))).outcome with
      | active k_new c_new =>
        rcases eq_or_ne k k_new with rfl | hk
        · simp [centeredSlotTerm, hunb]
        · simp [centeredSlotTerm, hk, hunb]
      | terminal r_new => simp [centeredSlotTerm, hunb]
  | terminal r_old u_old =>
    rw [hmode, RowModeInv_terminal] at hm
    rw [completeStep_slots_terminal K R γ A S v k ε hmode]
    rcases hm with ⟨_, _, _, _, hret_le, hunborn_gt⟩
    by_cases hk : k ≤ K
    · rcases hret_le k hk ε with hunb | ⟨hret, _⟩ <;> [simp [hunb]; simp [hret]]
    · simp [hunborn_gt k (not_le.mp hk) ε]
  | active k_old c_old u_old =>
    rw [hmode, RowModeInv_active] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, hsl_act, hunborn_gt, hret_lt⟩
    rcases eq_or_ne k k_old with rfl | hk
    · obtain ⟨_, _, hbranch⟩ := hsl_act ε
      by_cases hsurv : classSize k / 2 < aliveSize γ (S.point + γ • v) c_old
      · rw [completeStep_slots_active_survive K R γ A S v k ε hmode hsurv]
        dsimp only
        rcases hbranch with ⟨hlive, _⟩ | ⟨hdang, _⟩
        · by_cases hcross :
              classThreshold R k ≤
                regDiscrepancy (classBeta R k) c_old u_old ε (S.point + γ • v) <;>
            simp only [hlive, ↓reduceIte, hcross, centeredSlotTerm, reduceCtorEq] <;> ring
        · simp [hdang, centeredSlotTerm]
      · rw [completeStep_slots_active_retire K R γ A S v k ε hmode hsurv]
        dsimp only
        rcases hbranch with ⟨hlive, _⟩ | ⟨hdang, _⟩
        · simp only [hlive, ↓reduceIte, centeredSlotTerm, reduceCtorEq]; ring
        · simp [hdang, centeredSlotTerm]
    · have hnot_live : (S.slots k (i, ε)).status ≠ .live := by
        rcases lt_trichotomy k k_old with hlt | rfl | hgt
        · rcases hret_lt k hlt ε with hunb | ⟨hret, _⟩ <;> [rw [hunb]; rw [hret]] <;> decide
        · exact absurd rfl hk
        · rw [hunborn_gt k hgt ε]; decide
      by_cases hsurv : classSize k_old / 2 < aliveSize γ (S.point + γ • v) c_old
      · rw [completeStep_slots_active_survive K R γ A S v k ε hmode hsurv]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        simp [hnot_live]
      · rw [completeStep_slots_active_retire K R γ A S v k ε hmode hsurv]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        cases hout : (normalizeFrom K (classThreshold R) (k_old + 1)
          (aliveSet γ (S.point + γ • v))
          (restrictVec (aliveSet γ (S.point + γ • v)) c_old)).outcome with
        | active k_new c_new =>
          rcases eq_or_ne k k_new with rfl | hkn
          · have hgt : k_old < k := Nat.lt_of_succ_le (le_of_normalizeFrom_active hout)
            simp [centeredSlotTerm, hunborn_gt k hgt ε]
          · simp [hkn, hnot_live]
        | terminal r_new => simp [hnot_live]

/-- Pointwise uncapped upper bound on the complete-event increment of $G^{(j,k)}$:
$G^{+(j,k)} - G^{(j,k)} \le \sum_{a \in \mathcal{U}_k} r_a (\exp(\lambda_k \Delta Z_a) - 1)$. -/
theorem centeredExpSum_completeStep_sub_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ}
    {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (_hR : 0 ≤ R)
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) (j : J) (v : J → ℝ) :
    (completeStep K R γ A S v).centeredExpSum k j - S.centeredExpSum k j ≤
      ∑ a ∈ S.liveSlots k,
        (slotWeight k (S.slots k a).coeff j * (S.slots k a).capVal) *
          (Real.exp (classLambda R k *
            (regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
                (S.point + γ • v) -
              regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
                S.point)) - 1) := by
  rw [centeredExpSum_completeStep_sub hRow k j v]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hmin : updatedLiveCapVal R k (S.slots k a) S.point (S.point + γ • v) a.2 ≤
      (S.slots k a).capVal * Real.exp (classLambda R k *
        (regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
            (S.point + γ • v) -
          regDiscrepancy (classBeta R k) (S.slots k a).coeff (S.slots k a).birth a.2
            S.point)) := by rw [updatedLiveCapVal_def]; exact min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hmin (S.slots k a).capVal)
    (slotWeight_nonneg k (S.slots k a).coeff j)]

/-! ### Mass-cap inequalities and outer-exponential normalization cancellation -/

/-- First mass-cap bound $\alpha_k q_a^{(j)} \le \rho_k(R)$ from $|c(j)| \le s_k / B_k(R)$. -/
theorem affineSI_mul_slotWeight_le_classRho {J : Type*} {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {c : J → ℝ} {j : J} (hc : |c j| ≤ classSize k / classThreshold R k) :
    affineSI k * slotWeight k c j ≤ classRho R k := by
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hsq : c j ^ 2 ≤ classSize k ^ 2 / classThreshold R k ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (c j)) hc 2
    rwa [sq_abs, div_pow] at hpow
  calc
    affineSI k * slotWeight k c j
      = (1973 / (100 * classSize k)) * (c j ^ 2 / classSize k) := by
        rw [affineSI_def, slotWeight_apply]
    _ ≤ (1973 / (100 * classSize k)) *
          ((classSize k ^ 2 / classThreshold R k ^ 2) / classSize k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hs.le) (by positivity)
    _ = classRho R k := by rw [classRho_def]; field_simp [hs.ne', hB.ne']

/-- Second mass-cap inequality $\alpha_k r_a^2 \le \rho_k(R) e^{L_k} r_a$ for
$r_a = q_a^{(j)} X_a$ when $0 \le X_a \le e^{L_k}$ and $|c(j)| \le s_k / B_k(R)$. -/
theorem affineSI_mul_sq_le_classRho_mul_exp {J : Type*} {R X : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {c : J → ℝ} {j : J} (hc : |c j| ≤ classSize k / classThreshold R k)
    (hX0 : 0 ≤ X) (hX : X ≤ Real.exp (classLogParam k)) :
    affineSI k * (slotWeight k c j * X) ^ 2 ≤
      classRho R k * Real.exp (classLogParam k) * (slotWeight k c j * X) := by
  have hq : 0 ≤ slotWeight k c j := slotWeight_nonneg k c j
  have hprod : (affineSI k * slotWeight k c j) * X ≤ classRho R k * Real.exp (classLogParam k) :=
    mul_le_mul (affineSI_mul_slotWeight_le_classRho hR hc) hX hX0 (classRho_pos hR k).le
  calc
    affineSI k * (slotWeight k c j * X) ^ 2
      = ((affineSI k * slotWeight k c j) * X) * (slotWeight k c j * X) := by ring
    _ ≤ (classRho R k * Real.exp (classLogParam k)) * (slotWeight k c j * X) :=
        mul_le_mul_of_nonneg_right hprod (mul_nonneg hq hX0)

/-- Exact second-derivative bracket cancellation identity for $K_k(R)$:
$-2 \lambda_k (\theta_k - \lambda_k / 2) / K_k + \lambda_k^2 \rho_k e^{L_k} / K_k^2 = 0$. -/
theorem outer_exp_bracket_eq_zero {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    -(2 * classLambda R k * (classTheta R k - classLambda R k / 2) / classNormK R k) +
      classLambda R k ^ 2 * classRho R k * Real.exp (classLogParam k) /
        classNormK R k ^ 2 = 0 := by
  have hK : classNormK R k ≠ 0 := (classNormK_pos hR k).ne'
  have hle : classLambda R k ≤ classTheta R k := classLambda_le_classTheta hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hden : 2 * (classTheta R k - classLambda R k / 2) ≠ 0 := by linarith
  have hrel : 2 * (classTheta R k - classLambda R k / 2) * classNormK R k =
      classLambda R k * classRho R k * Real.exp (classLogParam k) := by
    rw [classNormK_def, mul_div_cancel₀ _ hden]
  field_simp [hK]; nlinarith [hrel]

/-! ### Counting dangerous restrictions via Jensen's inequality -/

/-- Normalized alive mass of any active restriction exceeds $1 / 2$:
if $s_k / 2 < r_x(c)$, then $1 / 2 < \sum_{j \in \mathrm{aliveSet}(\gamma, x)} q_c^{(j)}$. -/
theorem one_half_lt_sum_aliveSet_slotWeight {J : Type*} [Fintype J] {γ : ℝ} {k : ℕ}
    {x c : J → ℝ} (halive : classSize k / 2 < aliveSize γ x c) :
    (1 / 2 : ℝ) < ∑ j ∈ aliveSet γ x, slotWeight k c j := by
  have hs : 0 < classSize k := classSize_pos k
  simp only [slotWeight_apply, ← Finset.sum_div]
  rw [div_lt_div_iff₀ (by norm_num) hs]
  rw [aliveSize_def] at halive
  linarith

/-- Jensen upper bound on the alive-column average of $G^{(j,k)} / K_k(R)$ when
$\Psi \le |J|$ and $0 \le k \le K$. -/
theorem jensen_centeredExpSum_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hInv : StateInvariant K R γ A b S) {k : ℕ} (hk : k ≤ K)
    (hV : 0 < (aliveSet γ S.point).card) :
    (1 / ((aliveSet γ S.point).card : ℝ)) *
        (∑ j ∈ aliveSet γ S.point, S.centeredExpSum k j / classNormK R k) ≤
      Real.log ((Fintype.card J : ℝ) /
        (classWeight k * ((aliveSet γ S.point).card : ℝ))) := by
  let V := aliveSet γ S.point
  let h : ℝ := (V.card : ℝ)
  have hh : 0 < h := Nat.cast_pos.mpr hV
  have hw : 0 < classWeight k := classWeight_pos k
  let x : J → ℝ := fun j ↦ S.centeredExpSum k j / classNormK R k
  let μ : ℝ := (1 / h) * ∑ j ∈ V, x j
  have hsum_lin : ∑ j ∈ V, (x j - μ + 1) = h := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    dsimp only [μ]; field_simp [hh.ne']; ring
  have hsum_exp_lower : h ≤ Real.exp (-μ) * ∑ j ∈ V, Real.exp (x j) := by
    calc
      h = ∑ j ∈ V, (x j - μ + 1) := hsum_lin.symm
      _ ≤ ∑ j ∈ V, Real.exp (x j - μ) := Finset.sum_le_sum fun j _ ↦ Real.add_one_le_exp (x j - μ)
      _ = ∑ j ∈ V, Real.exp (-μ) * Real.exp (x j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sub_eq_neg_add, Real.exp_add]
      _ = Real.exp (-μ) * ∑ j ∈ V, Real.exp (x j) := (Finset.mul_sum _ _ _).symm
  have hsum_exp_upper : ∑ j ∈ V, Real.exp (x j) ≤ (Fintype.card J : ℝ) / classWeight k := by
    rw [le_div_iff₀ hw, mul_comm, Finset.mul_sum]
    calc
      ∑ j ∈ V, classWeight k * Real.exp (x j)
        ≤ ∑ j : J, classWeight k * Real.exp (S.centeredExpSum k j / classNormK R k) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg hw.le (Real.exp_pos _).le
      _ ≤ S.potential K R := by
          rw [CompleteState.potential_def]
          exact Finset.single_le_sum
            (f := fun k' ↦ ∑ j : J,
              classWeight k' * Real.exp (S.centeredExpSum k' j / classNormK R k'))
            (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (classWeight_pos k').le (Real.exp_pos _).le)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ ≤ (Fintype.card J : ℝ) := hInv.potential_le
  have hexp_μ_le : Real.exp μ ≤ (Fintype.card J : ℝ) / (classWeight k * h) := by
    have h1 : h * Real.exp μ ≤ ∑ j ∈ V, Real.exp (x j) := by
      calc
        h * Real.exp μ ≤ (Real.exp (-μ) * ∑ j ∈ V, Real.exp (x j)) * Real.exp μ :=
          mul_le_mul_of_nonneg_right hsum_exp_lower (Real.exp_pos μ).le
        _ = (Real.exp (-μ) * Real.exp μ) * ∑ j ∈ V, Real.exp (x j) := by ring
        _ = ∑ j ∈ V, Real.exp (x j) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [le_div_iff₀ (mul_pos hw hh)]
    rw [le_div_iff₀ hw] at hsum_exp_upper
    nlinarith
  exact (Real.log_exp μ).symm.trans_le (Real.log_le_log (Real.exp_pos μ) hexp_μ_le)

/-- General dangerous-family cardinality upper bound in terms of $s_k$, $K_k(R)$, $\log(|J| / h)$,
and $\log(1 / w_k)$ for $0 \le k \le K$ and $h = |\mathrm{aliveSet}(\gamma, x)| > 0$. -/
theorem card_dangerousSlots_general_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hInv : StateInvariant K R γ A b S)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    {k : ℕ} (hk : k ≤ K) (hV : 0 < (aliveSet γ S.point).card) :
    ((S.dangerousSlots k).card : ℝ) ≤
      2 * ((aliveSet γ S.point).card : ℝ) * Real.exp (-classLogParam k) *
        (2 / classSize k +
          classNormK R k *
            (Real.log ((Fintype.card J : ℝ) / ((aliveSet γ S.point).card : ℝ)) +
              Real.log (1 / classWeight k))) := by
  let V := aliveSet γ S.point
  let h : ℝ := (V.card : ℝ)
  let q : ℝ := (Fintype.card J : ℝ)
  have hh : 0 < h := Nat.cast_pos.mpr hV
  have hq : 0 < q := lt_of_lt_of_le hh (Nat.cast_le.mpr (Finset.card_le_univ V))
  have hw : 0 < classWeight k := classWeight_pos k
  have hK : 0 < classNormK R k := classNormK_pos hR k
  have hcard_le_mass :
      ((S.dangerousSlots k).card : ℝ) ≤
        2 * ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j := by
    calc
      ((S.dangerousSlots k).card : ℝ) = ∑ _a ∈ S.dangerousSlots k, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ S.dangerousSlots k, 2 * ∑ j ∈ V, slotWeight k (S.slots k a).coeff j := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          linarith [one_half_lt_sum_aliveSet_slotWeight
            (dangerousSlots_spec hInv.row_inv ha).2.2.2.2]
      _ = 2 * ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_col :
      Real.exp (classLogParam k) *
          ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j ≤
        h * (2 / classSize k) + ∑ j ∈ V, S.centeredExpSum k j := by
    calc
      Real.exp (classLogParam k) *
          ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j
        = ∑ j ∈ V, Real.exp (classLogParam k) *
            ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ V, (S.birthMass k j + S.centeredExpSum k j) :=
          Finset.sum_le_sum fun j _ ↦ exp_mul_sum_dangerousSlots_le hR hInv.row_inv k j
      _ = (∑ j ∈ V, S.birthMass k j) + ∑ j ∈ V, S.centeredExpSum k j := Finset.sum_add_distrib
      _ ≤ (∑ _j ∈ V, (2 / classSize k)) + ∑ j ∈ V, S.centeredExpSum k j :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ birthMass_le hInv.row_inv k (hA j)) le_rfl
      _ = h * (2 / classSize k) + ∑ j ∈ V, S.centeredExpSum k j := by simp [h]
  have hjensen := jensen_centeredExpSum_le hInv hk hV
  have hlog_split :
      Real.log (q / (classWeight k * h)) = Real.log (q / h) + Real.log (1 / classWeight k) := by
    have hrewrite : q / (classWeight k * h) = (q / h) * (1 / classWeight k) := by ring
    rw [hrewrite, Real.log_mul (div_pos hq hh).ne' (div_pos zero_lt_one hw).ne']
  have hsum_G :
      ∑ j ∈ V, S.centeredExpSum k j ≤
        h * classNormK R k * (Real.log (q / h) + Real.log (1 / classWeight k)) := by
    have hdiv : (1 / h) * ((∑ j ∈ V, S.centeredExpSum k j) / classNormK R k) ≤
        Real.log (q / h) + Real.log (1 / classWeight k) := by
      change (1 / h) * ∑ j ∈ V, S.centeredExpSum k j / classNormK R k ≤
        Real.log (q / (classWeight k * h)) at hjensen
      rwa [← Finset.sum_div, hlog_split] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_pos hh hK).le
    have hlhs : (h * classNormK R k) *
        ((1 / h) * ((∑ j ∈ V, S.centeredExpSum k j) / classNormK R k)) =
        ∑ j ∈ V, S.centeredExpSum k j := by field_simp [hh.ne', hK.ne']
    rwa [hlhs] at hmul
  have hmass_le :
      ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j ≤
        h * Real.exp (-classLogParam k) *
          (2 / classSize k +
            classNormK R k * (Real.log (q / h) + Real.log (1 / classWeight k))) := by
    have hcomb : Real.exp (classLogParam k) *
        ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j ≤
        h * (2 / classSize k +
          classNormK R k * (Real.log (q / h) + Real.log (1 / classWeight k))) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-classLogParam k)).le
    have hlhs : Real.exp (-classLogParam k) *
        (Real.exp (classLogParam k) *
          ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j) =
        ∑ j ∈ V, ∑ a ∈ S.dangerousSlots k, slotWeight k (S.slots k a).coeff j := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  linarith

/-- Strict dangerous-family dimension bound $|\mathcal{D}_k| < (\delta_k / 2) h$ in every class
$k \in \mathbb{N}$ whenever $h = |\mathrm{aliveSet}(\gamma, x)| > N_R(|J|)$. -/
theorem card_dangerousSlots_lt {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J} (hR : 0 ≤ R)
    (hInv : StateInvariant K R γ A b S)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (ht : targetAlive R (Fintype.card J) < (aliveSet γ S.point).card) (k : ℕ) :
    ((S.dangerousSlots k).card : ℝ) <
      (classDelta k / 2) * ((aliveSet γ S.point).card : ℝ) := by
  let V := aliveSet γ S.point
  obtain ⟨hh9, _, hlog_le⟩ := nine_le_and_log_le_of_targetAlive_lt (Finset.card_le_univ V) ht
  have hV_pos : 0 < V.card := by omega
  have hh_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_pos
  by_cases hk : k ≤ K
  · have hgen := card_dangerousSlots_general_le hR hInv hA hk hV_pos
    have hlog_w : Real.log (1 / classWeight k) < classLogParam k := log_inv_classWeight_lt k
    have hL_pos : 0 < classLogParam k := classLogParam_pos k
    have hK_pos : 0 < classNormK R k := classNormK_pos hR k
    have hexp_pos : 0 < Real.exp (-classLogParam k) := Real.exp_pos _
    have hterm1 : 2 * Real.exp (-classLogParam k) * (2 / classSize k) = classDelta k / 8 := by
      calc
        2 * Real.exp (-classLogParam k) * (2 / classSize k)
          = 4 * Real.exp (-classLogParam k) / classSize k := by ring
        _ = classDelta k / 8 := four_mul_exp_neg_classLogParam_div_classSize k
    have hLR_pos : 0 < classLogParam k + R := by linarith
    have hterm2 :
        2 * Real.exp (-classLogParam k) *
            (classNormK R k *
              (Real.log ((Fintype.card J : ℝ) / (V.card : ℝ)) +
                Real.log (1 / classWeight k))) <
          3 * classDelta k / 8 := by
      have hpos : 0 < 2 * Real.exp (-classLogParam k) * classNormK R k := by positivity
      have hK_le := exp_neg_classLogParam_mul_classNormK_le hR k
      have h4th := fourth_power_budget_lt hR k
      calc
        2 * Real.exp (-classLogParam k) *
            (classNormK R k *
              (Real.log ((Fintype.card J : ℝ) / (V.card : ℝ)) +
                Real.log (1 / classWeight k)))
          ≤ 2 * (Real.exp (-classLogParam k) * classNormK R k) * (classLogParam k + R) := by
            nlinarith
        _ ≤ 2 * ((120353 / 225) *
              (classSize k * classLogParam k / classThreshold R k ^ 4)) *
              (classLogParam k + R) := by nlinarith
        _ = (240706 / 225) *
              (classSize k * classLogParam k * (classLogParam k + R) /
                classThreshold R k ^ 4) := by ring
        _ < 3 * classDelta k / 8 := h4th
    have hbracket_lt :
        2 * Real.exp (-classLogParam k) *
            (2 / classSize k +
              classNormK R k *
                (Real.log ((Fintype.card J : ℝ) / (V.card : ℝ)) +
                  Real.log (1 / classWeight k))) <
          classDelta k / 2 := by linarith
    calc
      ((S.dangerousSlots k).card : ℝ)
        ≤ (V.card : ℝ) *
            (2 * Real.exp (-classLogParam k) *
              (2 / classSize k +
                classNormK R k *
                  (Real.log ((Fintype.card J : ℝ) / (V.card : ℝ)) +
                    Real.log (1 / classWeight k)))) := by linarith [hgen]
      _ < (V.card : ℝ) * (classDelta k / 2) := mul_lt_mul_of_pos_left hbracket_lt hh_pos
      _ = (classDelta k / 2) * (V.card : ℝ) := mul_comm _ _
  · have hempty : S.dangerousSlots k = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ ha ↦ hk (dangerousSlots_spec hInv.row_inv ha).1
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hd : 0 < classDelta k := classDelta_pos k
    positivity

/-! ### Feasibility of the next covariance -/

/-- Current active signed moving-gradient matrix
$E_k \in \mathbb{R}^{(\mathrm{activeRows}_k \times \mathrm{Sign}) \times J}$ in class $k$. -/
noncomputable def classAffineMatrix {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J)
    (k : ℕ) : Matrix (S.activeRows k × Sign) J ℝ :=
  fun p j ↦ movingGrad (classBeta R k) (S.rows p.1.1).mode.activeCoeff p.2 S.point j

lemma classAffineMatrix_def {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J) (k : ℕ) :
    classAffineMatrix R S k =
      fun p j ↦ movingGrad (classBeta R k) (S.rows p.1.1).mode.activeCoeff p.2 S.point j := by rfl

@[simp, grind =]
lemma classAffineMatrix_apply {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J) (k : ℕ)
    (p : S.activeRows k × Sign) (j : J) :
    classAffineMatrix R S k p j =
      movingGrad (classBeta R k) (S.rows p.1.1).mode.activeCoeff p.2 S.point j := by rfl

/-- Current live signed moving-gradient matrix in class $k$, indexed by $a \in \mathcal{U}_k$. -/
noncomputable def liveAffineMatrix {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J)
    (k : ℕ) : Matrix (S.liveSlots k) J ℝ :=
  fun a j ↦ movingGrad (classBeta R k) (S.slots k a.1).coeff a.1.2 S.point j

lemma liveAffineMatrix_def {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J) (k : ℕ) :
    liveAffineMatrix R S k =
      fun a j ↦ movingGrad (classBeta R k) (S.slots k a.1).coeff a.1.2 S.point j := by rfl

@[simp, grind =]
lemma liveAffineMatrix_apply {M J : Type*} [Fintype M] (R : ℝ) (S : CompleteState M J) (k : ℕ)
    (a : S.liveSlots k) (j : J) :
    liveAffineMatrix R S k a j =
      movingGrad (classBeta R k) (S.slots k a.1).coeff a.1.2 S.point j := by rfl

/-- Live-response covariance-to-diagonal bound
$r^{\mathsf T} C r \le \alpha_k \sum_a r_a^2 C_{aa} \le \rho_k(R) e^{L_k} \sum_a r_a C_{aa}$
for $C = E_{k,\mathrm{live}} U E_{k,\mathrm{live}}^{\mathsf T}$ and $r_a = q_a^{(j)} X_a$. -/
theorem quadForm_liveSlots_le_classRho_mul_exp {M J : Type*} [Fintype M] [DecidableEq M]
    [Fintype J] {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hR : 0 ≤ R) (hRow : ∀ i : M, RowStateInv K R γ A b S i)
    {U : Matrix J J ℝ} (hU : U.PosSemidef) {k : ℕ}
    (haff : liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ ≤
      affineSI k • diagMat (liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ))
    (j : J) :
    let C := liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ
    let r : S.liveSlots k → ℝ :=
      fun a ↦ slotWeight k (S.slots k a.1).coeff j * (S.slots k a.1).capVal
    r ⬝ᵥ (C *ᵥ r) ≤ affineSI k * ∑ a : S.liveSlots k, r a ^ 2 * C a a ∧
      affineSI k * ∑ a : S.liveSlots k, r a ^ 2 * C a a ≤
        classRho R k * Real.exp (classLogParam k) * ∑ a : S.liveSlots k, r a * C a a := by
  intro C r
  have hU_symm : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU.isHermitian
  have hC_symm : C.IsSymm := by
    dsimp only [C]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hU_symm.eq, Matrix.mul_assoc]
  have hC_psd : C.PosSemidef := by
    have h := hU.conjTranspose_mul_mul_same (liveAffineMatrix R S k)ᵀ
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_assoc] using h
  refine ⟨(le_smul_diagMat_iff hC_symm).mp haff r, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hspec := liveSlots_spec hR hRow a.2
  have hcap := affineSI_mul_sq_le_classRho_mul_exp hR (hspec.2.2.2.2.1 j)
    hspec.2.2.2.2.2.1.le hspec.2.2.2.2.2.2.le
  calc
    affineSI k * (r a ^ 2 * C a a) = (affineSI k * r a ^ 2) * C a a := by ring
    _ ≤ (classRho R k * Real.exp (classLogParam k) * r a) * C a a :=
        mul_le_mul_of_nonneg_right hcap hC_psd.diag_nonneg
    _ = classRho R k * Real.exp (classLogParam k) * (r a * C a a) := by ring

/-- Signed row-count bound
$|\mathrm{activeRows}_k \times \mathrm{Sign}| \le 4 \mathcal{E}_k^{\mathrm{cur}} / s_k$. -/
theorem card_activeRows_mul_sign_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i) (k : ℕ) :
    (Fintype.card (S.activeRows k × Sign) : ℝ) ≤ 4 * currentClassMass γ S k / classSize k := by
  have hs : 0 < classSize k := classSize_pos k
  have hcard : (Fintype.card (S.activeRows k × Sign) : ℝ) = 2 * ((S.activeRows k).card : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe, Sign.card_eq, Nat.cast_mul]; ring
  have hmass : ((S.activeRows k).card : ℝ) * (classSize k / 2) ≤ currentClassMass γ S k := by
    calc
      ((S.activeRows k).card : ℝ) * (classSize k / 2)
        = ∑ _i ∈ S.activeRows k, (classSize k / 2) := by simp
      _ ≤ ∑ i ∈ S.activeRows k, aliveSize γ S.point (S.rows i).mode.activeCoeff := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [S.mem_activeRows_iff] at hi
          have hm := (hRow i).mode_inv
          cases hmode : (S.rows i).mode with
          | large => simp [hmode] at hi
          | terminal r u => simp [hmode] at hi
          | active k_act c_act u_act =>
            rw [hmode, RowMode.isActiveIn_active_iff] at hi
            subst hi
            rw [hmode, RowModeInv_active] at hm
            exact hm.2.2.2.1.le
      _ = currentClassMass γ S k := (currentClassMass_def γ S k).symm
  rw [hcard, le_div_iff₀ hs]; linarith

/-- Total affine SDP row charge bound $\sum_{k=0}^K m_k / (\alpha_k h) \le 400 / 1973$ for
$h = |\mathrm{aliveSet}(\gamma, x)| > 0$. -/
theorem affine_charge_le {M J : Type*} [Fintype M] [Fintype J] {K : ℕ} {R γ : ℝ}
    {A : Matrix M J ℝ} {b : J → ℝ} {S : CompleteState M J}
    (hRow : ∀ i : M, RowStateInv K R γ A b S i)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (hV : 0 < (aliveSet γ S.point).card) :
    ∑ k ∈ Finset.range (K + 1),
        (Fintype.card (S.activeRows k × Sign) : ℝ) /
          (affineSI k * ((aliveSet γ S.point).card : ℝ)) ≤
      400 / 1973 := by
  let h : ℝ := ((aliveSet γ S.point).card : ℝ)
  have hh : 0 < h := Nat.cast_pos.mpr hV
  calc
    ∑ k ∈ Finset.range (K + 1), (Fintype.card (S.activeRows k × Sign) : ℝ) / (affineSI k * h)
      ≤ ∑ k ∈ Finset.range (K + 1), (400 / (1973 * h)) * currentClassMass γ S k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hs : 0 < classSize k := classSize_pos k
        have hα : 0 < affineSI k := affineSI_pos k
        calc
          (Fintype.card (S.activeRows k × Sign) : ℝ) / (affineSI k * h)
            ≤ (4 * currentClassMass γ S k / classSize k) / (affineSI k * h) :=
              div_le_div_of_nonneg_right (card_activeRows_mul_sign_le hRow k) (mul_pos hα hh).le
          _ = (400 / (1973 * h)) * currentClassMass γ S k := by
              rw [affineSI_def]; field_simp [hs.ne', hh.ne']; ring
    _ = (400 / (1973 * h)) * ∑ k ∈ Finset.range (K + 1), currentClassMass γ S k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (400 / (1973 * h)) * h :=
        mul_le_mul_of_nonneg_left (sum_currentClassMass_le hRow hA) (by positivity)
    _ = 400 / 1973 := by field_simp [hh.ne']

private def liftProj {J : Type*} [DecidableEq J] (V : Finset J) :
    Matrix {j : J // j ∈ V} J ℝ :=
  fun j' j ↦ if j'.1 = j then 1 else 0

@[simp]
private lemma liftProj_apply {J : Type*} [DecidableEq J] (V : Finset J)
    (j' : {j : J // j ∈ V}) (j : J) :
    liftProj V j' j = if j'.1 = j then 1 else 0 := by rfl

private lemma projConj_apply {J : Type*} [DecidableEq J] (V : Finset J)
    (M_V : Matrix {j : J // j ∈ V} {j : J // j ∈ V} ℝ) (j₁ j₂ : J) :
    ((liftProj V)ᵀ * M_V * liftProj V) j₁ j₂ =
      if h₁ : j₁ ∈ V then if h₂ : j₂ ∈ V then M_V ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ else 0 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftProj_apply]
  split_ifs with h₁ h₂
  · rw [Finset.sum_eq_single (⟨j₂, h₂⟩ : {j : J // j ∈ V})]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (⟨j₁, h₁⟩ : {j : J // j ∈ V})]
      · simp
      · intro p _ hp
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hp, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro q _ hq
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hq, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun q _ ↦ by simp [show q.1 ≠ j₂ from fun heq ↦ h₂ (heq ▸ q.2)]
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hzero : ∑ p : {j : J // j ∈ V}, (if p.1 = j₁ then (1 : ℝ) else 0) * M_V p q = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [show p.1 ≠ j₁ from fun heq ↦ h₁ (heq ▸ p.2)]
    rw [hzero, zero_mul]

/-- **Feasibility of the next covariance**: at any state satisfying `StateInvariant` whose alive
coordinate set $V = \mathrm{aliveSet}(\gamma, x)$ has cardinality $h > N_R(|J|)$, there exists a
nonzero positive semidefinite matrix $U \in \mathbb{R}^{J \times J}$ supported on $V \times V$
that annihilates all frozen unit vectors, $x|_V$, all large rows $a_i|_V$, and all dangerous
signed moving gradients, while satisfying the coordinate, trace, active-affine, and live-affine
spectral independence bounds. -/
theorem exists_feasible_state_covariance {M J : Type*} [Fintype M] [DecidableEq M]
    [Fintype J] [DecidableEq J] {K : ℕ} {R γ : ℝ} {A : Matrix M J ℝ} {b : J → ℝ}
    {S : CompleteState M J} (hR : 0 ≤ R)
    (hInv : StateInvariant K R γ A b S)
    (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (ht : targetAlive R (Fintype.card J) < (aliveSet γ S.point).card) :
    let V := aliveSet γ S.point
    ∃ U : Matrix J J ℝ,
      (U.PosSemidef ∧ U ≠ 0) ∧
      (∀ j₁ j₂ : J, (j₁ ∉ V ∨ j₂ ∉ V) → U j₁ j₂ = 0) ∧
      ((∀ j ∉ V, U *ᵥ Pi.single j 1 = 0) ∧
        U *ᵥ restrictVec V S.point = 0 ∧
        (∀ i ∈ S.largeRows, U *ᵥ restrictVec V (A i) = 0) ∧
        (∀ k ≤ K, ∀ a ∈ S.dangerousSlots k,
          U *ᵥ restrictVec V
            (movingGrad (classBeta R k) (S.slots k a).coeff a.2 S.point) = 0)) ∧
      ((∀ j : J, U j j ≤ 1) ∧
        ((V.card : ℝ) / 65536) ≤ U.trace ∧
        U ≤ coordSI • diagMat U) ∧
      (∀ k ≤ K,
        classAffineMatrix R S k * U * (classAffineMatrix R S k)ᵀ ≤
          affineSI k • diagMat (classAffineMatrix R S k * U * (classAffineMatrix R S k)ᵀ)) ∧
      (∀ k ≤ K,
        liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ ≤
          affineSI k • diagMat (liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ)) := by
  intro V
  classical
  let J' := {j : J // j ∈ V}
  have hcard_J' : Fintype.card J' = V.card := Fintype.card_coe V
  have hh9 : 9 ≤ V.card := nine_le_of_targetAlive_lt ht
  have hJ'_ge1 : 1 ≤ Fintype.card J' := by omega
  let h : ℝ := (V.card : ℝ)
  have hh9_real : (9 : ℝ) ≤ h := Nat.cast_le.mpr hh9
  let resV : (J → ℝ) → (J' → ℝ) := fun w j' ↦ w j'.1
  let B_large : Finset (J' → ℝ) := S.largeRows.image (fun i ↦ resV (A i))
  let B_dang : Finset (J' → ℝ) :=
    (Finset.range (K + 1)).biUnion fun k ↦
      (S.dangerousSlots k).image fun a ↦
        resV (movingGrad (classBeta R k) (S.slots k a).coeff a.2 S.point)
  let B_all : Finset (J' → ℝ) := insert (resV S.point) (B_large ∪ B_dang)
  let W_V : Submodule ℝ (J' → ℝ) := Submodule.span ℝ (B_all : Set (J' → ℝ))
  have hcard_large_le : (S.largeRows.card : ℝ) ≤ (7 / 60 : ℝ) * h := by
    have hsum : (S.largeRows.card : ℝ) * largeRowCutoff ≤ h := by
      calc
        (S.largeRows.card : ℝ) * largeRowCutoff = ∑ _i ∈ S.largeRows, largeRowCutoff := by simp
        _ ≤ ∑ i ∈ S.largeRows, aliveSize γ S.point (A i) := Finset.sum_le_sum fun i hi ↦ by
            rw [S.mem_largeRows_iff] at hi
            have hm := (hInv.row_inv i).mode_inv
            cases hmode : (S.rows i).mode with
            | large => rw [hmode, RowModeInv_large] at hm; exact hm.1.le
            | active _ _ _ => simp [hmode] at hi
            | terminal _ _ => simp [hmode] at hi
        _ ≤ ∑ i : M, aliveSize γ S.point (A i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ aliveSize_nonneg γ S.point (A i)
        _ = ∑ j ∈ V, ∑ i : M, A i j ^ 2 := by simp only [aliveSize_def]; exact Finset.sum_comm
        _ ≤ ∑ _j ∈ V, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hA j
        _ = h := by simp [h]
    rw [largeRowCutoff_def] at hsum; linarith
  have hcard_dang_le :
      (∑ k ∈ Finset.range (K + 1), ((S.dangerousSlots k).card : ℝ)) ≤ (43 / 160 : ℝ) * h := by
    calc
      ∑ k ∈ Finset.range (K + 1), ((S.dangerousSlots k).card : ℝ)
        ≤ ∑ k ∈ Finset.range (K + 1), (classDelta k / 2) * h :=
          Finset.sum_le_sum fun k _ ↦ (card_dangerousSlots_lt hR hInv hA ht k).le
      _ = (∑ k ∈ Finset.range (K + 1), classDelta k) * (h / 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (43 / 80 : ℝ) * (h / 2) :=
          mul_le_mul_of_nonneg_right (sum_classDelta_le K) (by linarith)
      _ = (43 / 160 : ℝ) * h := by ring
  have hW_dim : (Module.finrank ℝ W_V : ℝ) ≤ (241 / 480 : ℝ) * (Fintype.card J' : ℝ) := by
    have hnat : Module.finrank ℝ W_V ≤
        1 + S.largeRows.card + ∑ k ∈ Finset.range (K + 1), (S.dangerousSlots k).card := by
      refine (finrank_span_le_card (B_all : Set (J' → ℝ))).trans ?_
      have htf : ((B_all : Set (J' → ℝ)).toFinset) = B_all := by ext x; simp
      rw [htf]
      refine (Finset.card_insert_le _ _).trans ?_
      have hu := Finset.card_union_le B_large B_dang
      have hl : B_large.card ≤ S.largeRows.card := Finset.card_image_le
      have hd : B_dang.card ≤ ∑ k ∈ Finset.range (K + 1), (S.dangerousSlots k).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      omega
    have hcast : (Module.finrank ℝ W_V : ℝ) ≤
        1 + (S.largeRows.card : ℝ) +
          ∑ k ∈ Finset.range (K + 1), ((S.dangerousSlots k).card : ℝ) := by exact_mod_cast hnat
    rw [hcard_J']; change (Module.finrank ℝ W_V : ℝ) ≤ (241 / 480 : ℝ) * h; linarith
  let E_V : ∀ s : Fin (K + 1), Matrix (S.activeRows s.1 × Sign) J' ℝ :=
    fun s p j' ↦ classAffineMatrix R S s.1 p j'.1
  have hbudget :
      coordSI⁻¹ + traceFrac +
        ∑ s : Fin (K + 1),
          (Fintype.card (S.activeRows s.1 × Sign) : ℝ) /
            (affineSI s.1 * (Fintype.card J' : ℝ)) <
        1 - (241 / 480 : ℝ) := by
    rw [hcard_J', Fin.sum_univ_eq_sum_range
      (fun k ↦ (Fintype.card (S.activeRows k × Sign) : ℝ) / (affineSI k * (V.card : ℝ))) (K + 1)]
    linarith [affine_charge_le hInv.row_inv hA (by omega), exact_sdp_slack_pos]
  obtain ⟨U_V, hUV_psd, hUV_ker, hUV_diag, hUV_tr, hUV_coord, hUV_aff⟩ :=
    exists_posSemidef_finite_row hJ'_ge1 W_V hW_dim E_V
      (by rw [coordSI_def]; norm_num) traceFrac_pos (fun s ↦ affineSI_pos s.1) hbudget
  let P : Matrix J' J ℝ := liftProj V
  let U : Matrix J J ℝ := Pᵀ * U_V * P
  have hU_entry : ∀ j₁ j₂ : J,
      U j₁ j₂ = if h₁ : j₁ ∈ V then if h₂ : j₂ ∈ V then U_V ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ else 0 else 0 :=
    projConj_apply V U_V
  have hU_psd : U.PosSemidef := by
    simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hUV_psd.conjTranspose_mul_mul_same P
  have hU_symm : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU_psd.isHermitian
  have hU_supp : ∀ j₁ j₂ : J, (j₁ ∉ V ∨ j₂ ∉ V) → U j₁ j₂ = 0 := fun j₁ j₂ hor ↦ by
    rw [hU_entry]
    rcases hor with hj₁ | hj₂
    · simp [hj₁]
    · by_cases hj₁ : j₁ ∈ V <;> simp [hj₁, hj₂]
  have hU_diag_le : ∀ j : J, U j j ≤ 1 := fun j ↦ by
    rw [hU_entry]; split_ifs with hj <;> [exact hUV_diag ⟨j, hj⟩; exact zero_le_one]
  have hU_trace_ge : ((V.card : ℝ) / 65536) ≤ U.trace := by
    have htr_eq : U.trace = U_V.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← Finset.sum_subset (Finset.subset_univ V) fun j _ hj ↦ hU_supp j j (Or.inl hj),
        ← Finset.sum_coe_sort V]
      exact Finset.sum_congr rfl fun j' _ ↦ by rw [hU_entry]; simp [j'.2]
    rw [htr_eq]; rw [traceFrac_def, hcard_J'] at hUV_tr; linarith
  have hU_ne : U ≠ 0 := fun h0 ↦ by rw [h0, Matrix.trace_zero] at hU_trace_ge; linarith
  have hP_mulVec : ∀ w : J → ℝ, P *ᵥ w = resV w := fun w ↦ by
    ext j'; simp [P, resV, Matrix.mulVec, dotProduct]
  have hU_mulVec_of_mem : ∀ w : J → ℝ, resV w ∈ W_V → U *ᵥ restrictVec V w = 0 := fun w hw ↦ by
    have hPr : P *ᵥ restrictVec V w = resV w := by
      ext j'; rw [hP_mulVec]; exact restrictVec_apply_mem w j'.2
    change (Pᵀ * U_V * P) *ᵥ restrictVec V w = 0
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPr,
      hUV_ker _ hw, Matrix.mulVec_zero]
  have hU_single_out : ∀ j ∉ V, U *ᵥ Pi.single j 1 = 0 := fun j hj ↦ by
    have hP0 : P *ᵥ Pi.single j (1 : ℝ) = 0 := by
      ext j'; rw [hP_mulVec]; simp [resV, show j'.1 ≠ j from fun heq ↦ hj (heq ▸ j'.2)]
    change (Pᵀ * U_V * P) *ᵥ Pi.single j 1 = 0
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hU_point : U *ᵥ restrictVec V S.point = 0 :=
    hU_mulVec_of_mem S.point (Submodule.subset_span (Finset.mem_insert_self _ _))
  have hU_large : ∀ i ∈ S.largeRows, U *ᵥ restrictVec V (A i) = 0 := fun i hi ↦
    hU_mulVec_of_mem (A i) (Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))))
  have hU_dang : ∀ k ≤ K, ∀ a ∈ S.dangerousSlots k,
      U *ᵥ restrictVec V
        (movingGrad (classBeta R k) (S.slots k a).coeff a.2 S.point) = 0 := fun k hk a ha ↦
    hU_mulVec_of_mem _ (Submodule.subset_span (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_image_of_mem _ ha⟩))))
  have hU_coord : U ≤ coordSI • diagMat U := by
    have hdiag_eq : Pᵀ * diagMat U_V * P = diagMat U := by
      ext j₁ j₂; rw [projConj_apply V (diagMat U_V) j₁ j₂]
      rcases eq_or_ne j₁ j₂ with rfl | h12
      · rw [diagMat_apply_self, hU_entry]; by_cases hj : j₁ ∈ V <;> simp [hj]
      · rw [diagMat_apply_of_ne U h12]
        by_cases hj₁ : j₁ ∈ V
        · by_cases hj₂ : j₂ ∈ V
          · simp [hj₁, hj₂, diagMat_apply_of_ne U_V
              (show (⟨j₁, hj₁⟩ : J') ≠ ⟨j₂, hj₂⟩ from fun heq ↦ h12 (congrArg Subtype.val heq))]
          · simp [hj₁, hj₂]
        · simp [hj₁]
    rw [Matrix.le_iff] at hUV_coord ⊢
    have hpsd_conj := hUV_coord.conjTranspose_mul_mul_same P
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hdiag_eq] at hpsd_conj
  have hU_class_aff : ∀ k ≤ K,
      classAffineMatrix R S k * U * (classAffineMatrix R S k)ᵀ ≤
        affineSI k • diagMat (classAffineMatrix R S k * U * (classAffineMatrix R S k)ᵀ) := by
    intro k hk
    let s : Fin (K + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hEPt : classAffineMatrix R S k * Pᵀ = E_V s := by
      ext p j'; simp only [P, E_V, s, Matrix.mul_apply, Matrix.transpose_apply, liftProj_apply]
      rw [Finset.sum_eq_single j'.1]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hconj : classAffineMatrix R S k * U * (classAffineMatrix R S k)ᵀ =
        E_V s * U_V * (E_V s)ᵀ := by
      rw [← hEPt, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [U, Matrix.mul_assoc]
    rw [hconj]; exact hUV_aff s
  have hU_live_aff : ∀ k ≤ K,
      liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ ≤
        affineSI k • diagMat (liveAffineMatrix R S k * U * (liveAffineMatrix R S k)ᵀ) := by
    intro k hk
    have hact :=
      (conj_le_smul_diagMat_iff hU_symm (classAffineMatrix R S k)).mp (hU_class_aff k hk)
    rw [conj_le_smul_diagMat_iff hU_symm (liveAffineMatrix R S k)]; intro z
    let emb : S.liveSlots k → S.activeRows k × Sign := fun a ↦
      (⟨a.1.1, (liveSlots_spec hR hInv.row_inv a.2).2.1⟩, a.1.2)
    have hemb_inj : Function.Injective emb := fun a₁ a₂ h ↦
      Subtype.ext (Prod.ext (congrArg (fun p : S.activeRows k × Sign ↦ p.1.1) h)
        (congrArg (fun p : S.activeRows k × Sign ↦ p.2) h))
    have hrow_eq : ∀ a : S.liveSlots k,
        classAffineMatrix R S k (emb a) = liveAffineMatrix R S k a := fun a ↦ by
      ext j; simp only [classAffineMatrix_apply, liveAffineMatrix_apply, emb]
      rw [(liveSlots_spec hR hInv.row_inv a.2).2.2.1]
    classical
    let z' : S.activeRows k × Sign → ℝ := fun p ↦
      if hp : ∃ a : S.liveSlots k, emb a = p then z hp.choose else 0
    have hsum_emb : ∀ g : S.activeRows k × Sign → ℝ, (∀ p, (¬ ∃ a, emb a = p) → g p = 0) →
        ∑ p : S.activeRows k × Sign, g p = ∑ a : S.liveSlots k, g (emb a) := fun g hg ↦ by
      rw [← Finset.sum_image (f := g) (fun _ _ _ _ h ↦ hemb_inj h)]
      exact (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦
        hg p fun ⟨a, ha⟩ ↦ hp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)).symm
    have hz'_out : ∀ p, (¬ ∃ a, emb a = p) → z' p = 0 := fun p hp ↦
      dite_eq_right_iff.mpr fun hex ↦ absurd hex hp
    have hz'_in : ∀ a : S.liveSlots k, z' (emb a) = z a := fun a ↦ by
      have hex : ∃ b : S.liveSlots k, emb b = emb a := ⟨a, rfl⟩
      simp only [z', hex, ↓reduceDIte]
      exact congrArg z (hemb_inj hex.choose_spec)
    have hEt_eq : (classAffineMatrix R S k)ᵀ *ᵥ z' = (liveAffineMatrix R S k)ᵀ *ᵥ z := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hsum_emb _ (fun p hp ↦ by simp [hz'_out p hp])]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hz'_in a, congrFun (hrow_eq a) j]
    have hrhs_eq :
        ∑ p : S.activeRows k × Sign,
            z' p ^ 2 * ((classAffineMatrix R S k p) ⬝ᵥ (U *ᵥ classAffineMatrix R S k p)) =
          ∑ a : S.liveSlots k,
            z a ^ 2 * ((liveAffineMatrix R S k a) ⬝ᵥ (U *ᵥ liveAffineMatrix R S k a)) := by
      rw [hsum_emb _ (fun p hp ↦ by simp [hz'_out p hp])]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hz'_in a, hrow_eq a]
    exact hEt_eq ▸ hrhs_eq ▸ hact z'
  exact ⟨U, ⟨hU_psd, hU_ne⟩, hU_supp, ⟨hU_single_out, hU_point, hU_large, hU_dang⟩,
    ⟨hU_diag_le, hU_trace_ge, hU_coord⟩, hU_class_aff, hU_live_aff⟩

end Papers.arxiv_2609_08885
