module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.AchievabilitySubmartingale
import Papers.arxiv_2605_12063.AchievabilitySupermartingale

/-!
# Achievability State-Reversal Duality, End-State Balance, and Boundary Occupancy

This module formalizes the finite-$(\varepsilon, \delta, \eta)$ core of the achievability proof of
Managoli and Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms: state-reversal duality
between $H = 1$ and $H = 0$, quantitative $O(1 / n)$ and asymptotic `limsup ≤ 0` end-state balance
bounds, uniform boundary occupancy lower bounds, branch error bounds, and optimization over
$\kappa$, $\delta$, and $\varepsilon$ for positive directional ratios.

## Main declarations
* `achievabilityTrans_rev`, `revHistory`, `revHistoryEquiv`, `revAdvStrategy`,
  `trajectoryProb_revHistory`, `stateProb_rev`, `cesaroStateProb_rev`: state-reversal duality along
  `Fin.rev : Fin S → Fin S` mapping $(f_+^C, f_-^C, f_+^\gamma, f_-^\gamma, \delta, \kappa)$ to
  $(f_-^C, f_+^C, f_-^\gamma, f_+^\gamma, \kappa \delta, \kappa^{-1})$.
* `potential_diff_le_two_sum_abs`: uniform $L^1$ bound on potential boundary differences under any
  detector and adversarial strategy.
* `cesaroStateProb_ratio_eventually_le_zero`, `limsup_cesaroStateProb_ratio_le_zero`,
  `cesaroStateProb_ratio_eventually_le_one`, `limsup_cesaroStateProb_ratio_le_one`: quantitative
  $O(1 / n)$ and asymptotic `limsup ≤ 0` end-state balance bounds under $H = 0$ and $H = 1$.
* `boundary_cesaroStateProb_ge_sub_div`, `one_sub_eps_le_liminf_boundary_zero`,
  `one_sub_cesaroStateProb_zero_le`, `branchAsymptoticError_zero_le`,
  `one_sub_eps_le_liminf_boundary_one`, `branchAsymptoticError_one_le`,
  `minimaxRisk_le_of_pos_params`: finite-$\varepsilon$, finite-$\delta$ boundary occupancy and
  branch error bounds under $H = 0$ and $H = 1$, and optimization over $\kappa$ and $\varepsilon$.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section IV (`\label{sec:achievability}`, lines 344–370, 457–467):
    `limsup_cesaroStateProb_ratio_le_zero`,
    `limsup_cesaroStateProb_ratio_le_one`,
    `one_sub_eps_le_liminf_boundary_zero` and `one_sub_eps_le_liminf_boundary_one`,
    `branchAsymptoticError_zero_le`, `branchAsymptoticError_one_le`, and
    `minimaxRisk_le_of_pos_params`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: State-Reversal Duality and Asymptotic End-State Balance -/

/-- Reversing state indices via `Fin.rev` conjugates `achievabilityTrans` with parameters
`(fPlusC, fMinusC, fPlusG, fMinusG, δ, κ)` to `(fMinusC, fPlusC, fMinusG, fPlusG, κ * δ, κ⁻¹)`
whenever `2 ≤ S` and `κ ≠ 0`. -/
theorem achievabilityTrans_rev {S : ℕ} (hS : 2 ≤ S) {X : Type*}
    (fPlusC fMinusC fPlusG fMinusG : X → ℝ) (δ : ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    (s : Fin S) (x : X) (t : Fin S) :
    achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ (Fin.rev s) x (Fin.rev t) =
      achievabilityTrans S fMinusC fPlusC fMinusG fPlusG (κ * δ) κ⁻¹ s x t := by
  have hs_lt := s.isLt
  have ht_lt := t.isLt
  have hrev_s : (Fin.rev s).val = S - 1 - s.val := by rw [Fin.val_rev]; omega
  have hrev_t : (Fin.rev t).val = S - 1 - t.val := by rw [Fin.val_rev]; omega
  have hκ_inv : κ⁻¹ * (κ * δ) = δ := by rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [achievabilityTrans_def, achievabilityTrans_def, hrev_s, hrev_t, hκ_inv]
  by_cases hs0 : s.val = 0
  · simp only [hs0, Nat.sub_zero, show S - 1 ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · by_cases hsS : s.val = S - 1
    · simp only [hsS, Nat.sub_self, ↓reduceIte, show S - 1 ≠ 0 by omega]
      split_ifs <;> first | rfl | omega
    · have hs_int1 : S - 1 - s.val ≠ 0 := by omega
      have hs_int2 : S - 1 - s.val ≠ S - 1 := by omega
      simp only [hs0, hsS, hs_int1, hs_int2, ↓reduceIte]
      have h_plus : (S - 1 - t.val = S - 1 - s.val + 1) ↔ (t.val = s.val - 1) := by omega
      have h_minus : (S - 1 - t.val = S - 1 - s.val - 1) ↔ (t.val = s.val + 1) := by omega
      have h_self : (S - 1 - t.val = S - 1 - s.val) ↔ (t.val = s.val) := by omega
      simp only [h_plus, h_minus, h_self]
      by_cases ht_p : t.val = s.val + 1
      · have h1 : t.val ≠ s.val - 1 := by omega
        have h2 : t.val ≠ s.val := by omega
        split_ifs <;> first | rfl | contradiction
      · by_cases ht_m : t.val = s.val - 1
        · have h2 : t.val ≠ s.val := by omega
          split_ifs; rfl
        · by_cases ht_s : t.val = s.val
          · split_ifs; ring
          · split_ifs; rfl

/-- Reversal of the state trajectory in a length-`n` history along `Fin.rev`, defined recursively
via `historySuccEquiv` so that it commutes cleanly with `historySnoc`. -/
def revHistory {S : ℕ} {X : Type*} : ∀ {n : ℕ}, History S X n → History S X n
  | 0, h => (h.1, fun i ↦ Fin.rev (h.2 i))
  | n + 1, h =>
      let p := (historySuccEquiv S X n).symm h
      historySnoc (revHistory p.1) p.2.1 (Fin.rev p.2.2)

@[simp]
theorem revHistory_zero {S : ℕ} {X : Type*} (h : History S X 0) :
    revHistory h = (h.1, fun i ↦ Fin.rev (h.2 i)) := by rfl

@[simp]
theorem revHistory_historySnoc {S : ℕ} {X : Type*} {n : ℕ}
    (h₀ : History S X n) (x : X) (t : Fin S) :
    revHistory (historySnoc h₀ x t) = historySnoc (revHistory h₀) x (Fin.rev t) := by
  conv_lhs => rw [← historySuccEquiv_apply S X n (h₀, x, t)]
  change (let p := (historySuccEquiv S X n).symm (historySuccEquiv S X n (h₀, x, t))
    historySnoc (revHistory p.1) p.2.1 (Fin.rev p.2.2)) = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem revHistory_revHistory {S : ℕ} {X : Type*} :
    ∀ {n : ℕ} (h : History S X n), revHistory (revHistory h) = h
  | 0, ⟨xs, rs⟩ => Prod.ext rfl (funext fun i ↦ Fin.rev_rev (rs i))
  | n + 1, h => by
      obtain ⟨⟨h₀, x, t⟩, rfl⟩ := (historySuccEquiv S X n).surjective h
      simp [revHistory_revHistory, Fin.rev_rev]

@[simp]
theorem revHistory_snd_last {S : ℕ} {X : Type*} :
    ∀ {n : ℕ} (h : History S X n), (revHistory h).2 (Fin.last n) = Fin.rev (h.2 (Fin.last n))
  | 0, _ => rfl
  | n + 1, h => by
      obtain ⟨⟨h₀, x, t⟩, rfl⟩ := (historySuccEquiv S X n).surjective h
      simp

/-- Involutive equivalence on `History S X n` induced by `revHistory`. -/
def revHistoryEquiv (S : ℕ) (X : Type*) (n : ℕ) : History S X n ≃ History S X n where
  toFun := revHistory
  invFun := revHistory
  left_inv := revHistory_revHistory
  right_inv := revHistory_revHistory

@[simp]
theorem revHistoryEquiv_apply (S : ℕ) (X : Type*) (n : ℕ) (h : History S X n) :
    revHistoryEquiv S X n h = revHistory h := by rfl

/-- Adversarial strategy conjugated by `revHistory` along state-space reversal `Fin.rev`. -/
def revAdvStrategy {S : ℕ} {X : Type*} {P : Set (X → ℝ)} (A : AdvStrategy S X P) :
    AdvStrategy S X P where
  chooseDist n h := A.chooseDist n (revHistory h)
  chooseDist_mem n h := A.chooseDist_mem n (revHistory h)

@[simp]
theorem revAdvStrategy_chooseDist {S : ℕ} {X : Type*} {P : Set (X → ℝ)}
    (A : AdvStrategy S X P) (n : ℕ) (h : History S X n) :
    (revAdvStrategy A).chooseDist n h = A.chooseDist n (revHistory h) := by rfl

/-- Trajectory probability invariance under `revHistory` for any pair of detectors `(D, D')`
whose transition kernels and initial states are intertwined by `Fin.rev`. -/
theorem trajectoryProb_revHistory {S : ℕ} {X : Type*} {D D' : Detector S X}
    (htrans : ∀ s x t, D.trans (Fin.rev s) x (Fin.rev t) = D'.trans s x t)
    (hinit : D'.init = Fin.rev D.init) {P : Set (X → ℝ)} (A : AdvStrategy S X P) :
    ∀ (n : ℕ) (h : History S X n),
      trajectoryProb D A n (revHistory h) = trajectoryProb D' (revAdvStrategy A) n h
  | 0, h => by
      rw [trajectoryProb_zero, trajectoryProb_zero, revHistory_zero, hinit]
      have h_iff : Fin.rev (h.2 0) = D.init ↔ h.2 0 = Fin.rev D.init :=
        ⟨fun heq ↦ by rw [← heq, Fin.rev_rev], fun heq ↦ by rw [heq, Fin.rev_rev]⟩
      by_cases hc : h.2 0 = Fin.rev D.init <;> simp [h_iff, hc]
  | n + 1, h => by
      obtain ⟨⟨h₀, x, t⟩, rfl⟩ := (historySuccEquiv S X n).surjective h
      simp only [historySuccEquiv_apply, revHistory_historySnoc, trajectoryProb_historySnoc,
        revHistory_snd_last, revAdvStrategy_chooseDist, htrans,
        trajectoryProb_revHistory htrans hinit A n h₀]

/-- Marginal state probability invariance under `Fin.rev` for detectors intertwined by `Fin.rev`. -/
theorem stateProb_rev {S : ℕ} {X : Type*} [Fintype X] {D D' : Detector S X}
    (htrans : ∀ s x t, D.trans (Fin.rev s) x (Fin.rev t) = D'.trans s x t)
    (hinit : D'.init = Fin.rev D.init) {P : Set (X → ℝ)} (A : AdvStrategy S X P)
    (n : ℕ) (s : Fin S) :
    stateProb D A n (Fin.rev s) = stateProb D' (revAdvStrategy A) n s := by
  rw [stateProb_def, stateProb_def, ← Equiv.sum_comp (revHistoryEquiv S X n)]
  refine sum_congr rfl fun h _ ↦ ?_
  simp only [revHistoryEquiv_apply, revHistory_snd_last, Fin.rev_inj,
    trajectoryProb_revHistory htrans hinit A n h]

/-- Cesàro state probability invariance under `Fin.rev` for detectors intertwined by `Fin.rev`. -/
theorem cesaroStateProb_rev {S : ℕ} {X : Type*} [Fintype X] {D D' : Detector S X}
    (htrans : ∀ s x t, D.trans (Fin.rev s) x (Fin.rev t) = D'.trans s x t)
    (hinit : D'.init = Fin.rev D.init) {P : Set (X → ℝ)} (A : AdvStrategy S X P)
    (n : ℕ) (s : Fin S) :
    cesaroStateProb D A n (Fin.rev s) = cesaroStateProb D' (revAdvStrategy A) n s := by
  simp_rw [cesaroStateProb_def, stateProb_rev htrans hinit A _ s]

/-- Specialization of `cesaroStateProb_rev` to `achievabilityDetector` when `3 ≤ S` and `0 < κ`. -/
theorem cesaroStateProb_achievabilityDetector_rev {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1) (hκ_pos : 0 < κ) (hκδ_le : κ * δ ≤ 1)
    (init : Fin S) {P : Set (X → ℝ)} (A : AdvStrategy S X P) (n : ℕ) (s : Fin S) :
    cesaroStateProb
      (achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
        hδ_nonneg hδ_le hκ_pos.le hκδ_le init) A n (Fin.rev s) =
    cesaroStateProb
      (achievabilityDetector S hS fMinusC fPlusC fMinusG fPlusG
        (validWeightPairs_swap hC) (validWeightPairs_swap hG) (κ * δ) κ⁻¹
        (mul_nonneg hκ_pos.le hδ_nonneg) hκδ_le (inv_nonneg.mpr hκ_pos.le)
        (by rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]; exact hδ_le)
        (Fin.rev init)) (revAdvStrategy A) n s :=
  cesaroStateProb_rev
    (fun s' x t' ↦ by
      simp [achievabilityTrans_rev (by omega) fPlusC fMinusC fPlusG fMinusG δ hκ_pos.ne'
        s' x t']) (by simp) A n s

/-- Uniform $L^1$ bound on the expected potential difference
`V(init) - ∑ s, stateProb D A n s * V s` for any detector `D` and adversarial strategy `A`. -/
theorem potential_diff_le_two_sum_abs {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X)
    (A : AdvStrategy S X P) (V : Fin S → ℝ) (init : Fin S) (n : ℕ) :
    |V init - ∑ s : Fin S, stateProb D A n s * V s| ≤ 2 * ∑ s : Fin S, |V s| := by
  have h1 : |V init| ≤ ∑ s : Fin S, |V s| :=
    single_le_sum (fun s _ ↦ abs_nonneg (V s)) (mem_univ init)
  have h2 : |∑ s : Fin S, stateProb D A n s * V s| ≤ ∑ s : Fin S, |V s| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (stateProb_nonneg D hP A n s)]
    exact mul_le_of_le_one_left (abs_nonneg (V s)) (stateProb_le_one D hP A n s)
  linarith [abs_sub (V init) (∑ s : Fin S, stateProb D A n s * V s)]

private theorem limsup_le_of_le_tendsto {u v : ℕ → ℝ} {L b : ℝ}
    (hb : ∀ᶠ n in atTop, b ≤ u n) (hle : ∀ᶠ n in atTop, u n ≤ v n)
    (hv : Tendsto v atTop (𝓝 L)) :
    Filter.limsup u atTop ≤ L := by
  rw [← hv.limsup_eq]
  exact limsup_le_limsup hle (IsCoboundedUnder.of_frequently_ge hb.frequently) hv.isBoundedUnder_le

private theorem le_liminf_of_tendsto_le {u v : ℕ → ℝ} {L B : ℝ}
    (hB : ∀ᶠ n in atTop, u n ≤ B) (hle : ∀ᶠ n in atTop, v n ≤ u n)
    (hv : Tendsto v atTop (𝓝 L)) :
    L ≤ Filter.liminf u atTop := by
  rw [← hv.liminf_eq]
  exact liminf_le_liminf hle hv.isBoundedUnder_ge (IsCoboundedUnder.of_frequently_le hB.frequently)

private theorem tendsto_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Quantitative eventual $O(1 / n)$ end-state Cesàro balance bound under $H = 0$. -/
theorem cesaroStateProb_ratio_eventually_le_zero {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin S) (A0 : AdvStrategy S X P0) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      κ * C0 * γ0 ^ (S - 2) * cesaroStateProb D A0 n ⟨S - 1, by omega⟩ -
        cesaroStateProb D A0 n ⟨0, by omega⟩ ≤ c / (n : ℝ) := by
  intro D C0 γ0
  let ρ0Plus := rho0Plus P0 fPlusC
  let V := potentialV S δ κ C0 γ0 ρ0Plus
  refine ⟨2 * ∑ s : Fin S, |V s|, mul_nonneg zero_le_two (sum_nonneg fun _ _ ↦ abs_nonneg _),
    Filter.Eventually.of_forall fun n ↦ ?_⟩
  have h_ratio := cesaroStateProb_zero_ge_ratio hS hP0 hC hG hδ_pos hδ_le hκ_nonneg hκδ_le
    hρ0_pos init A0 n
  have h_pot : (V init - ∑ s : Fin S, stateProb D A0 n s * V s) / (n : ℝ) ≤
      (2 * ∑ s : Fin S, |V s|) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      ((le_abs_self _).trans
        (potential_diff_le_two_sum_abs D hP0.subset_probSimplex A0 V init n))
      (Nat.cast_nonneg n)
  linarith

/-- Asymptotic end-state Cesàro balance bound under $H = 0$:
`limsup (κ * C₀ * γ₀^{S-2} * cesaroStateProb (S - 1) - cesaroStateProb 0) ≤ 0`. -/
theorem limsup_cesaroStateProb_ratio_le_zero {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin S) (A0 : AdvStrategy S X P0) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    Filter.limsup (fun n : ℕ ↦
      κ * C0 * γ0 ^ (S - 2) * cesaroStateProb D A0 n ⟨S - 1, by omega⟩ -
        cesaroStateProb D A0 n ⟨0, by omega⟩) atTop ≤ 0 := by
  intro D C0 γ0
  obtain ⟨c, _, hc⟩ := cesaroStateProb_ratio_eventually_le_zero hS hP0 hC hG hδ_pos hδ_le
    hκ_nonneg hκδ_le hρ0_pos init A0
  have hR_nn : 0 ≤ κ * C0 * γ0 ^ (S - 2) :=
    mul_nonneg (mul_nonneg hκ_nonneg (paramC0_nonneg hP0.subset_probSimplex hC))
      (pow_nonneg (paramGamma0_nonneg hP0.subset_probSimplex hG) _)
  refine limsup_le_of_le_tendsto (b := -1) (Filter.Eventually.of_forall fun n ↦ ?_) hc
    (tendsto_const_div_natCast c)
  have h1 := mul_nonneg hR_nn
    (cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n ⟨S - 1, by omega⟩)
  have h2 := cesaroStateProb_le_one D hP0.subset_probSimplex A0 n ⟨0, by omega⟩
  linarith

/-- Quantitative eventual $O(1 / n)$ end-state Cesàro balance bound under $H = 1$, deduced from
$H = 0$ by `Fin.rev` duality. -/
theorem cesaroStateProb_ratio_eventually_le_one {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P1 : Set (X → ℝ)} (hP1 : IsHypothesisSet P1) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_pos : 0 < κ) (hκδ_le : κ * δ ≤ 1)
    (hρ1_pos : 0 < rho1Minus P1 fMinusC) (init : Fin S) (A1 : AdvStrategy S X P1) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_pos.le hκδ_le init
    let C1 := paramC1 P1 fPlusC fMinusC
    let γ1 := paramGamma1 P1 fPlusG fMinusG
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      (C1 * γ1 ^ (S - 2) / κ) * cesaroStateProb D A1 n ⟨0, by omega⟩ -
        cesaroStateProb D A1 n ⟨S - 1, by omega⟩ ≤ c / (n : ℝ) := by
  intro D C1 γ1
  have hκ'δ'_le : κ⁻¹ * (κ * δ) ≤ 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]; exact hδ_le
  have hρ_dual : 0 < rho0Plus P1 fMinusC := by rwa [← rho1Minus_eq_rho0Plus_swap]
  obtain ⟨c, hc_nn, hc⟩ := cesaroStateProb_ratio_eventually_le_zero hS hP1
    (validWeightPairs_swap hC) (validWeightPairs_swap hG) (mul_pos hκ_pos hδ_pos) hκδ_le
    (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le hρ_dual (Fin.rev init) (revAdvStrategy A1)
  refine ⟨c, hc_nn, ?_⟩
  filter_upwards [hc] with n hn
  have hrev0 : Fin.rev (⟨S - 1, by omega⟩ : Fin S) = ⟨0, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hrevS : Fin.rev (⟨0, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  have heq0 := cesaroStateProb_achievabilityDetector_rev hS hC hG hδ_pos.le hδ_le hκ_pos
    hκδ_le init A1 n ⟨S - 1, by omega⟩
  have heqS := cesaroStateProb_achievabilityDetector_rev hS hC hG hδ_pos.le hδ_le hκ_pos
    hκδ_le init A1 n ⟨0, by omega⟩
  rw [hrev0] at heq0
  rw [hrevS] at heqS
  rw [← paramC1_eq_paramC0_swap, ← paramGamma1_eq_paramGamma0_swap] at hn
  have h_coef : κ⁻¹ * C1 * γ1 ^ (S - 2) = C1 * γ1 ^ (S - 2) / κ := by ring
  dsimp [D, C1, γ1]
  rw [heq0, heqS, ← h_coef]
  exact hn

/-- Asymptotic end-state Cesàro balance bound under $H = 1$:
`limsup ((C₁ * γ₁^{S-2} / κ) * cesaroStateProb 0 - cesaroStateProb (S - 1)) ≤ 0`. -/
theorem limsup_cesaroStateProb_ratio_le_one {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P1 : Set (X → ℝ)} (hP1 : IsHypothesisSet P1) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_pos : 0 < κ) (hκδ_le : κ * δ ≤ 1)
    (hρ1_pos : 0 < rho1Minus P1 fMinusC) (init : Fin S) (A1 : AdvStrategy S X P1) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_pos.le hκδ_le init
    let C1 := paramC1 P1 fPlusC fMinusC
    let γ1 := paramGamma1 P1 fPlusG fMinusG
    Filter.limsup (fun n : ℕ ↦
      (C1 * γ1 ^ (S - 2) / κ) * cesaroStateProb D A1 n ⟨0, by omega⟩ -
        cesaroStateProb D A1 n ⟨S - 1, by omega⟩) atTop ≤ 0 := by
  intro D C1 γ1
  obtain ⟨c, _, hc⟩ := cesaroStateProb_ratio_eventually_le_one hS hP1 hC hG hδ_pos hδ_le
    hκ_pos hκδ_le hρ1_pos init A1
  have hR_nn : 0 ≤ C1 * γ1 ^ (S - 2) / κ := by
    have hC1_nn : 0 ≤ C1 := by
      dsimp [C1]; rw [paramC1_eq_paramC0_swap]
      exact paramC0_nonneg hP1.subset_probSimplex (validWeightPairs_swap hC)
    have hγ1_nn : 0 ≤ γ1 := by
      dsimp [γ1]; rw [paramGamma1_eq_paramGamma0_swap]
      exact paramGamma0_nonneg hP1.subset_probSimplex (validWeightPairs_swap hG)
    exact div_nonneg (mul_nonneg hC1_nn (pow_nonneg hγ1_nn _)) hκ_pos.le
  refine limsup_le_of_le_tendsto (b := -1) (Filter.Eventually.of_forall fun n ↦ ?_) hc
    (tendsto_const_div_natCast c)
  have h1 := mul_nonneg hR_nn
    (cesaroStateProb_nonneg D hP1.subset_probSimplex A1 n ⟨0, by omega⟩)
  have h2 := cesaroStateProb_le_one D hP1.subset_probSimplex A1 n ⟨S - 1, by omega⟩
  linarith

/-! ### Section 2: Finite-`ε`, Finite-`δ` Boundary Occupancy and Error Bounds -/

private def internalStates (S : ℕ) : Finset (Fin S) :=
  univ.filter fun s : Fin S ↦ 0 < s.val ∧ s.val < S - 1

private theorem univ_eq_insert_boundary_internal {S : ℕ} (hS : 2 ≤ S) :
    (univ : Finset (Fin S)) =
      insert ⟨0, by omega⟩ (insert ⟨S - 1, by omega⟩ (internalStates S)) := by
  ext s
  simp only [mem_univ, mem_insert, internalStates, mem_filter, true_and, true_iff]
  rcases eq_or_ne s.val 0 with h0 | h0
  · exact Or.inl (Fin.ext h0)
  · rcases eq_or_ne s.val (S - 1) with h1 | h1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · have := s.isLt
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private theorem sum_fin_eq_boundary_add_internal {S : ℕ} (hS : 2 ≤ S) (f : Fin S → ℝ) :
    (∑ s : Fin S, f s) =
      f ⟨0, by omega⟩ + f ⟨S - 1, by omega⟩ + ∑ s ∈ internalStates S, f s := by
  have h0_not : (⟨0, by omega⟩ : Fin S) ∉ insert ⟨S - 1, by omega⟩ (internalStates S) := by
    simp only [mem_insert, internalStates, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  have hS_not : (⟨S - 1, by omega⟩ : Fin S) ∉ internalStates S := by
    simp only [internalStates, mem_filter, mem_univ, true_and]
    omega
  conv_lhs => rw [univ_eq_insert_boundary_internal hS]
  rw [sum_insert h0_not, sum_insert hS_not, add_assoc]

private theorem card_internalStates {S : ℕ} (hS : 2 ≤ S) :
    ((internalStates S).card : ℝ) = (S : ℝ) - 2 := by
  have h := sum_fin_eq_boundary_add_internal hS (fun _ ↦ (1 : ℝ))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

section FiniteEpsDeltaZero

variable {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0)
  {fPlusC fMinusC fPlusG fMinusG : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
  (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
  (hfPG_ge : ∀ x, η ≤ fPlusG x) (hγ0_pos : 0 < paramGamma0 P0 fPlusG fMinusG)
  (hρ0_pos : 0 < rho0Plus P0 fPlusC) {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
  (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) {ε M₀ : ℝ} (hε1 : ε < 1)
  (hM₀ : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
    max (((1 - η) / η) * (paramGamma0 P0 fPlusG fMinusG)⁻¹ ^ s.val * rho0Plus P0 fPlusC)
      (κ * ((1 - η) / η) ^ (S - 2 - s.val) * rho0Minus P0 fMinusC) ≤ M₀)
  (hδ_small : ((S : ℝ) - 2) * δ * M₀ ≤ ε / (1 - ε)) (init : Fin S)

include hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos hδ_pos hδ_le hκ_nonneg hκδ_le hε1 hM₀ hδ_small

/-- Uniform finite-horizon lower bound `1 - ε - K / n` on the boundary Cesàro occupancy
`cesaroStateProb 0 + cesaroStateProb (S - 1)` under $H = 0$, with `K` independent of `A0` and
`n`. -/
theorem boundary_cesaroStateProb_ge_sub_div :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A0 : AdvStrategy S X P0) {n : ℕ}, 1 ≤ n →
      1 - ε - K / (n : ℝ) ≤
        cesaroStateProb D A0 n ⟨0, by omega⟩ + cesaroStateProb D A0 n ⟨S - 1, by omega⟩ := by
  intro D
  let γ0 := paramGamma0 P0 fPlusG fMinusG
  let ρ0Plus := rho0Plus P0 fPlusC
  let ρ0Minus := rho0Minus P0 fMinusC
  let Ks : Fin S → ℝ := fun s ↦
    2 * ∑ t : Fin S, |potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t|
  let Kint : ℝ := ∑ s ∈ internalStates S, Ks s
  have hKint_nn : 0 ≤ Kint := sum_nonneg fun s _ ↦
    mul_nonneg zero_le_two (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h1_sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨(1 - ε) * Kint, mul_nonneg h1_sub_pos.le hKint_nn, fun A0 n hn ↦ ?_⟩
  let b := cesaroStateProb D A0 n ⟨0, by omega⟩ + cesaroStateProb D A0 n ⟨S - 1, by omega⟩
  have hb_nn : 0 ≤ b := add_nonneg
    (cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n _)
    (cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n _)
  have h_sum1 : b + ∑ s ∈ internalStates S, cesaroStateProb D A0 n s = 1 := by
    rw [← sum_fin_eq_boundary_add_internal (by omega),
      sum_cesaroStateProb_eq_one D hP0.subset_probSimplex A0 hn]
  have h_each : ∀ s ∈ internalStates S,
      cesaroStateProb D A0 n s ≤ δ * M₀ * b + Ks s / (n : ℝ) := by
    intro s hs
    rcases (mem_filter.mp hs).2 with ⟨hs0, hsS⟩
    have h_int := cesaroStateProb_internal_le_max_boundary hS hP0 hC hG hη_pos hη_le hfPG_ge
      hγ0_pos hδ_pos.le hδ_le hκ_nonneg hκδ_le init s hs0 hsS A0 n
    have h_max : δ * max (((1 - η) / η) * γ0⁻¹ ^ s.val * ρ0Plus)
        (κ * ((1 - η) / η) ^ (S - 2 - s.val) * ρ0Minus) * b ≤ δ * M₀ * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM₀ s hs0 hsS) hδ_pos.le) hb_nn
    let Vs := potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus
    have h_pot : ((∑ t : Fin S, stateProb D A0 n t * Vs t) - Vs init) / (n : ℝ) ≤
        Ks s / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have habs : |(∑ t : Fin S, stateProb D A0 n t * Vs t) - Vs init| =
          |Vs init - ∑ t : Fin S, stateProb D A0 n t * Vs t| := abs_sub_comm _ _
      exact (le_abs_self _).trans (habs ▸
        potential_diff_le_two_sum_abs D hP0.subset_probSimplex A0 Vs init n)
    dsimp [D, γ0, ρ0Plus, ρ0Minus, b] at h_int ⊢
    linarith
  have h_int_sum : (∑ s ∈ internalStates S, cesaroStateProb D A0 n s) ≤
      (ε / (1 - ε)) * b + Kint / (n : ℝ) := by
    calc
      (∑ s ∈ internalStates S, cesaroStateProb D A0 n s)
        ≤ ∑ s ∈ internalStates S, (δ * M₀ * b + Ks s / (n : ℝ)) := sum_le_sum h_each
      _ = (((internalStates S).card : ℝ) * δ * M₀) * b + Kint / (n : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
        dsimp [Kint]; ring
      _ = (((S : ℝ) - 2) * δ * M₀) * b + Kint / (n : ℝ) := by
        rw [card_internalStates (by omega)]
      _ ≤ (ε / (1 - ε)) * b + Kint / (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hδ_small hb_nn) le_rfl
  have h_one_sub : 1 - b ≤ (ε / (1 - ε)) * b + Kint / (n : ℝ) := by linarith
  have h_mul := mul_le_mul_of_nonneg_left h_one_sub h1_sub_pos.le
  have h_alg : (1 - ε) * ((ε / (1 - ε)) * b + Kint / (n : ℝ)) =
      ε * b + ((1 - ε) * Kint) / (n : ℝ) := by
    have hne : 1 - ε ≠ 0 := h1_sub_pos.ne'
    field_simp
  rw [h_alg] at h_mul
  dsimp [b] at h_mul ⊢
  linarith

/-- Asymptotic boundary occupancy bound under $H = 0$:
`1 - ε ≤ liminf (cesaroStateProb 0 + cesaroStateProb (S - 1))`. -/
theorem one_sub_eps_le_liminf_boundary_zero (A0 : AdvStrategy S X P0) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    1 - ε ≤ Filter.liminf (fun n : ℕ ↦
      cesaroStateProb D A0 n ⟨0, by omega⟩ + cesaroStateProb D A0 n ⟨S - 1, by omega⟩) atTop := by
  intro D
  obtain ⟨K, _, hK⟩ := boundary_cesaroStateProb_ge_sub_div hS hP0 hC hG hη_pos hη_le hfPG_ge
    hγ0_pos hδ_pos hδ_le hκ_nonneg hκδ_le hε1 hM₀ hδ_small init
  have h_tend : Tendsto (fun n : ℕ ↦ (1 - ε) - K / (n : ℝ)) atTop (𝓝 (1 - ε)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast K)
  refine le_liminf_of_tendsto_le (B := 1) ?_ ?_ h_tend
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h_eq := sum_cesaroStateProb_eq_one D hP0.subset_probSimplex A0 hn
    rw [sum_fin_eq_boundary_add_internal (by omega)] at h_eq
    have h_int_nn : 0 ≤ ∑ s ∈ internalStates S, cesaroStateProb D A0 n s :=
      sum_nonneg fun s _ ↦ cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n s
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hK A0 hn

include hρ0_pos

/-- Uniform finite-horizon upper bound on `1 - cesaroStateProb D A0 n ⟨0, _⟩` combining the
boundary occupancy lower bound and the end-state balance ratio `R₀ = κ * C₀ * γ₀^{S-2}`. -/
theorem one_sub_cesaroStateProb_zero_le :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let R₀ := κ * C0 * γ0 ^ (S - 2)
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (A0 : AdvStrategy S X P0) {n : ℕ}, 1 ≤ n →
      1 - cesaroStateProb D A0 n ⟨0, by omega⟩ ≤
        (1 + ε * R₀) / (1 + R₀) + K' / (n : ℝ) := by
  intro D C0 γ0 R₀
  obtain ⟨K, hK_nn, hK⟩ := boundary_cesaroStateProb_ge_sub_div hS hP0 hC hG hη_pos hη_le hfPG_ge
    hγ0_pos hδ_pos hδ_le hκ_nonneg hκδ_le hε1 hM₀ hδ_small init
  let V := potentialV S δ κ C0 γ0 (rho0Plus P0 fPlusC)
  let KV : ℝ := 2 * ∑ s : Fin S, |V s|
  have hKV_nn : 0 ≤ KV := mul_nonneg zero_le_two (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hR₀_nn : 0 ≤ R₀ :=
    mul_nonneg (mul_nonneg hκ_nonneg (paramC0_nonneg hP0.subset_probSimplex hC))
      (pow_nonneg hγ0_pos.le _)
  have h1R_pos : 0 < 1 + R₀ := by linarith
  refine ⟨(R₀ * K + KV) / (1 + R₀), div_nonneg (by positivity) h1R_pos.le, fun A0 n hn ↦ ?_⟩
  let p0 := cesaroStateProb D A0 n ⟨0, by omega⟩
  let pS := cesaroStateProb D A0 n ⟨S - 1, by omega⟩
  have h_occ : 1 - ε - p0 - K / (n : ℝ) ≤ pS := by linarith [hK A0 hn]
  have h_bal0 := cesaroStateProb_zero_ge_ratio hS hP0 hC hG hδ_pos hδ_le hκ_nonneg hκδ_le
    hρ0_pos init A0 n
  have h_pot : (V init - ∑ s : Fin S, stateProb D A0 n s * V s) / (n : ℝ) ≤ KV / (n : ℝ) :=
    div_le_div_of_nonneg_right
      ((le_abs_self _).trans
        (potential_diff_le_two_sum_abs D hP0.subset_probSimplex A0 V init n))
      (Nat.cast_nonneg n)
  have h_bal : R₀ * pS - KV / (n : ℝ) ≤ p0 := by
    dsimp [D, C0, γ0, R₀, p0, pS, V] at h_bal0 ⊢
    linarith
  have h_comb : R₀ * (1 - ε - p0 - K / (n : ℝ)) - KV / (n : ℝ) ≤ p0 :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h_occ hR₀_nn) _).trans h_bal
  have h_lhs : (1 + R₀) * (1 - p0) ≤ (1 + ε * R₀) + (R₀ * K + KV) / (n : ℝ) := by
    have h_alg : R₀ * (1 - ε - p0 - K / (n : ℝ)) - KV / (n : ℝ) =
        R₀ * (1 - ε) - R₀ * p0 - (R₀ * K + KV) / (n : ℝ) := by ring
    rw [h_alg] at h_comb
    linarith
  rw [← le_div_iff₀' h1R_pos] at h_lhs
  have h_rhs : ((1 + ε * R₀) + (R₀ * K + KV) / (n : ℝ)) / (1 + R₀) =
      (1 + ε * R₀) / (1 + R₀) + ((R₀ * K + KV) / (1 + R₀)) / (n : ℝ) := by ring
  rw [h_rhs] at h_lhs
  exact h_lhs

/-- Finite-`ε`, finite-`δ` asymptotic error upper bound under $H = 0$. -/
theorem branchAsymptoticError_zero_le (A0 : AdvStrategy S X P0) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    branchAsymptoticError D A0 0 ≤
      (1 + ε * (κ * C0 * γ0 ^ (S - 2))) / (1 + κ * C0 * γ0 ^ (S - 2)) := by
  intro D C0 γ0
  let R₀ := κ * C0 * γ0 ^ (S - 2)
  obtain ⟨K', _, hK'⟩ := one_sub_cesaroStateProb_zero_le hS hP0 hC hG hη_pos hη_le hfPG_ge
    hγ0_pos hρ0_pos hδ_pos hδ_le hκ_nonneg hκδ_le hε1 hM₀ hδ_small init
  have h_tend : Tendsto (fun n : ℕ ↦ (1 + ε * R₀) / (1 + R₀) + K' / (n : ℝ)) atTop
      (𝓝 ((1 + ε * R₀) / (1 + R₀))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast K')
  refine branchAsymptoticError_le_of_tendsto D hP0.subset_probSimplex A0 0 h_tend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_err_le : cesaroErrorProb D A0 0 n ≤ 1 - cesaroStateProb D A0 n ⟨0, by omega⟩ := by
    rw [cesaroErrorProb_eq_sum_cesaroStateProb,
      ← sum_cesaroStateProb_eq_one D hP0.subset_probSimplex A0 hn]
    rw [sum_fin_eq_boundary_add_internal (by omega), sum_fin_eq_boundary_add_internal (by omega)]
    have hd0 : D.decide ⟨0, by omega⟩ = 0 := by simp [D]; omega
    simp only [hd0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    have h_last : (if D.decide ⟨S - 1, by omega⟩ ≠ 0 then
        cesaroStateProb D A0 n ⟨S - 1, by omega⟩ else 0) ≤
        cesaroStateProb D A0 n ⟨S - 1, by omega⟩ := by
      split_ifs
      exacts [le_rfl, cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n _]
    have h_int : (∑ s ∈ internalStates S,
        if D.decide s ≠ 0 then cesaroStateProb D A0 n s else 0) ≤
        ∑ s ∈ internalStates S, cesaroStateProb D A0 n s := by
      refine sum_le_sum fun s _ ↦ ?_
      split_ifs
      exacts [le_rfl, cesaroStateProb_nonneg D hP0.subset_probSimplex A0 n s]
    linarith
  exact h_err_le.trans (hK' A0 hn)

end FiniteEpsDeltaZero

section FiniteEpsDeltaOne

variable {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X] {P1 : Set (X → ℝ)} (hP1 : IsHypothesisSet P1)
  {fPlusC fMinusC fPlusG fMinusG : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
  (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
  (hfMG_ge : ∀ x, η ≤ fMinusG x) (hγ1_pos : 0 < paramGamma1 P1 fPlusG fMinusG)
  (hρ1_pos : 0 < rho1Minus P1 fMinusC) {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
  (hκ_pos : 0 < κ) (hκδ_le : κ * δ ≤ 1) {ε M₁ : ℝ} (hε1 : ε < 1)
  (hM₁ : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
    max (((1 - η) / η) * (paramGamma1 P1 fPlusG fMinusG)⁻¹ ^ s.val * rho1Minus P1 fMinusC)
      (κ⁻¹ * ((1 - η) / η) ^ (S - 2 - s.val) * rho1Plus P1 fPlusC) ≤ M₁)
  (hκδ_small : ((S : ℝ) - 2) * (κ * δ) * M₁ ≤ ε / (1 - ε)) (init : Fin S)

include hS hP1 hC hG hη_pos hη_le hfMG_ge hγ1_pos hδ_pos hδ_le hκ_pos hκδ_le hε1 hM₁ hκδ_small

/-- Asymptotic boundary occupancy bound under $H = 1$:
`1 - ε ≤ liminf (cesaroStateProb 0 + cesaroStateProb (S - 1))`. -/
theorem one_sub_eps_le_liminf_boundary_one (A1 : AdvStrategy S X P1) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_pos.le hκδ_le init
    1 - ε ≤ Filter.liminf (fun n : ℕ ↦
      cesaroStateProb D A1 n ⟨0, by omega⟩ + cesaroStateProb D A1 n ⟨S - 1, by omega⟩) atTop := by
  intro D
  have hκ'δ'_le : κ⁻¹ * (κ * δ) ≤ 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]; exact hδ_le
  have hγ_dual : 0 < paramGamma0 P1 fMinusG fPlusG := by rwa [← paramGamma1_eq_paramGamma0_swap]
  have hM_dual : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
      max (((1 - η) / η) * (paramGamma0 P1 fMinusG fPlusG)⁻¹ ^ s.val * rho0Plus P1 fMinusC)
        (κ⁻¹ * ((1 - η) / η) ^ (S - 2 - s.val) * rho0Minus P1 fPlusC) ≤ M₁ := by
    rw [← paramGamma1_eq_paramGamma0_swap, ← rho1Minus_eq_rho0Plus_swap,
      ← rho1Plus_eq_rho0Minus_swap]
    exact hM₁
  have h_dual := one_sub_eps_le_liminf_boundary_zero hS hP1 (validWeightPairs_swap hC)
    (validWeightPairs_swap hG) hη_pos hη_le hfMG_ge hγ_dual (mul_pos hκ_pos hδ_pos) hκδ_le
    (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le hε1 hM_dual hκδ_small (Fin.rev init)
    (revAdvStrategy A1)
  have h_fun_eq : (fun n : ℕ ↦
      cesaroStateProb D A1 n ⟨0, by omega⟩ + cesaroStateProb D A1 n ⟨S - 1, by omega⟩) =
      fun n : ℕ ↦
        cesaroStateProb (achievabilityDetector S hS fMinusC fPlusC fMinusG fPlusG
          (validWeightPairs_swap hC) (validWeightPairs_swap hG) (κ * δ) κ⁻¹
          (mul_pos hκ_pos hδ_pos).le hκδ_le (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le (Fin.rev init))
          (revAdvStrategy A1) n ⟨0, by omega⟩ +
        cesaroStateProb (achievabilityDetector S hS fMinusC fPlusC fMinusG fPlusG
          (validWeightPairs_swap hC) (validWeightPairs_swap hG) (κ * δ) κ⁻¹
          (mul_pos hκ_pos hδ_pos).le hκδ_le (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le (Fin.rev init))
          (revAdvStrategy A1) n ⟨S - 1, by omega⟩ := by
    ext n
    have hrev0 : Fin.rev (⟨S - 1, by omega⟩ : Fin S) = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hrevS : Fin.rev (⟨0, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]
    have heq0 := cesaroStateProb_achievabilityDetector_rev hS hC hG hδ_pos.le hδ_le hκ_pos
      hκδ_le init A1 n ⟨S - 1, by omega⟩
    have heqS := cesaroStateProb_achievabilityDetector_rev hS hC hG hδ_pos.le hδ_le hκ_pos
      hκδ_le init A1 n ⟨0, by omega⟩
    rw [hrev0] at heq0
    rw [hrevS] at heqS
    dsimp [D]
    rw [heq0, heqS, add_comm]
  rwa [h_fun_eq]

include hρ1_pos

/-- Finite-`ε`, finite-`δ` asymptotic error upper bound under $H = 1$, deduced from $H = 0$ via
`Fin.rev` duality. -/
theorem branchAsymptoticError_one_le (A1 : AdvStrategy S X P1) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_pos.le hκδ_le init
    let C1 := paramC1 P1 fPlusC fMinusC
    let γ1 := paramGamma1 P1 fPlusG fMinusG
    branchAsymptoticError D A1 1 ≤
      (1 + ε * (C1 * γ1 ^ (S - 2) / κ)) / (1 + C1 * γ1 ^ (S - 2) / κ) := by
  intro D C1 γ1
  have hκ'δ'_le : κ⁻¹ * (κ * δ) ≤ 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]; exact hδ_le
  have hγ_dual : 0 < paramGamma0 P1 fMinusG fPlusG := by rwa [← paramGamma1_eq_paramGamma0_swap]
  have hρ_dual : 0 < rho0Plus P1 fMinusC := by rwa [← rho1Minus_eq_rho0Plus_swap]
  have hM_dual : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
      max (((1 - η) / η) * (paramGamma0 P1 fMinusG fPlusG)⁻¹ ^ s.val * rho0Plus P1 fMinusC)
        (κ⁻¹ * ((1 - η) / η) ^ (S - 2 - s.val) * rho0Minus P1 fPlusC) ≤ M₁ := by
    rw [← paramGamma1_eq_paramGamma0_swap, ← rho1Minus_eq_rho0Plus_swap,
      ← rho1Plus_eq_rho0Minus_swap]
    exact hM₁
  obtain ⟨K', _, hK'⟩ := one_sub_cesaroStateProb_zero_le hS hP1 (validWeightPairs_swap hC)
    (validWeightPairs_swap hG) hη_pos hη_le hfMG_ge hγ_dual hρ_dual (mul_pos hκ_pos hδ_pos) hκδ_le
    (inv_nonneg.mpr hκ_pos.le) hκ'δ'_le hε1 hM_dual hκδ_small (Fin.rev init)
  let R₁ := C1 * γ1 ^ (S - 2) / κ
  have h_tend : Tendsto (fun n : ℕ ↦ (1 + ε * R₁) / (1 + R₁) + K' / (n : ℝ)) atTop
      (𝓝 ((1 + ε * R₁) / (1 + R₁))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_natCast K')
  refine branchAsymptoticError_le_of_tendsto D hP1.subset_probSimplex A1 1 h_tend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_err_eq : cesaroErrorProb D A1 1 n =
      1 - cesaroStateProb D A1 n ⟨S - 1, by omega⟩ := by
    have h_sum1 := sum_cesaroStateProb_eq_one D hP1.subset_probSimplex A1 hn
    have h_add : cesaroErrorProb D A1 1 n + cesaroStateProb D A1 n ⟨S - 1, by omega⟩ =
        ∑ s : Fin S, cesaroStateProb D A1 n s := by
      rw [cesaroErrorProb_eq_sum_cesaroStateProb]
      rw [sum_fin_eq_boundary_add_internal (by omega)
        (fun s ↦ if D.decide s ≠ 1 then cesaroStateProb D A1 n s else 0)]
      rw [sum_fin_eq_boundary_add_internal (by omega) (cesaroStateProb D A1 n)]
      have hd0 : D.decide ⟨0, by omega⟩ ≠ 1 := by simp [D]; omega
      have hdS : D.decide ⟨S - 1, by omega⟩ = 1 := by simp [D]
      have h_int : (∑ s ∈ internalStates S,
          if D.decide s ≠ 1 then cesaroStateProb D A1 n s else 0) =
          ∑ s ∈ internalStates S, cesaroStateProb D A1 n s := by
        refine sum_congr rfl fun s hs ↦ ?_
        have hsS : s.val ≠ S - 1 := by
          have := (mem_filter.mp hs).2; omega
        simp [D, hsS]
      simp only [hd0, ne_eq, not_false_eq_true, ↓reduceIte, hdS, not_true_eq_false, add_zero, h_int]
      ring
    linarith
  have hrevS : Fin.rev (⟨0, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  have heqS := cesaroStateProb_achievabilityDetector_rev hS hC hG hδ_pos.le hδ_le hκ_pos
    hκδ_le init A1 n ⟨0, by omega⟩
  rw [hrevS] at heqS
  have h_bound := hK' (revAdvStrategy A1) hn
  rw [← paramC1_eq_paramC0_swap, ← paramGamma1_eq_paramGamma0_swap] at h_bound
  have h_coef : κ⁻¹ * C1 * γ1 ^ (S - 2) = R₁ := by dsimp [R₁]; ring
  rw [h_err_eq]
  dsimp [D]
  rw [heqS]
  rwa [h_coef] at h_bound

end FiniteEpsDeltaOne

/-- Choosing `κ = √((C₁ * γ₁^{S-2}) / (C₀ * γ₀^{S-2}))` and sending `δ → 0⁺` then `ε → 0⁺` bounds
`minimaxRisk P0 P1 S` by `1 / (1 + √(C₁ * C₀ * (γ₁ * γ₀)^{S-2}))` whenever the directional ratios
and boundary activities are strictly positive and `f_+^γ, f_-^γ ≥ η > 0`. -/
theorem minimaxRisk_le_of_pos_params {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
    (hfPG_ge : ∀ x, η ≤ fPlusG x) (hfMG_ge : ∀ x, η ≤ fMinusG x)
    (hC0_pos : 0 < paramC0 P0 fPlusC fMinusC) (hC1_pos : 0 < paramC1 P1 fPlusC fMinusC)
    (hγ0_pos : 0 < paramGamma0 P0 fPlusG fMinusG) (hγ1_pos : 0 < paramGamma1 P1 fPlusG fMinusG)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (hρ1_pos : 0 < rho1Minus P1 fMinusC) :
    let C0 := paramC0 P0 fPlusC fMinusC
    let C1 := paramC1 P1 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let γ1 := paramGamma1 P1 fPlusG fMinusG
    minimaxRisk P0 P1 S ≤ 1 / (1 + Real.sqrt (C1 * C0 * (γ1 * γ0) ^ (S - 2))) := by
  intro C0 C1 γ0 γ1
  let X₀ : ℝ := C0 * γ0 ^ (S - 2)
  let X₁ : ℝ := C1 * γ1 ^ (S - 2)
  have hX₀_pos : 0 < X₀ := mul_pos hC0_pos (pow_pos hγ0_pos _)
  have hX₁_pos : 0 < X₁ := mul_pos hC1_pos (pow_pos hγ1_pos _)
  let κ : ℝ := Real.sqrt (X₁ / X₀)
  have hκ_pos : 0 < κ := Real.sqrt_pos_of_pos (div_pos hX₁_pos hX₀_pos)
  let R : ℝ := Real.sqrt (C1 * C0 * (γ1 * γ0) ^ (S - 2))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hX₁X₀ : X₁ * X₀ = C1 * C0 * (γ1 * γ0) ^ (S - 2) := by
    dsimp [X₀, X₁]; rw [mul_pow]; ring
  have hR₀_eq : κ * X₀ = R := by
    dsimp [κ, R]
    conv_lhs => rhs; rw [← Real.sqrt_sq hX₀_pos.le]
    rw [← Real.sqrt_mul (div_nonneg hX₁_pos.le hX₀_pos.le)]
    congr 1
    rw [← hX₁X₀]; field_simp
  have hR₁_eq : X₁ / κ = R := by
    have hmul : κ * R = X₁ := by
      dsimp [κ, R]
      rw [← hX₁X₀, ← Real.sqrt_mul (div_nonneg hX₁_pos.le hX₀_pos.le),
        show X₁ / X₀ * (X₁ * X₀) = X₁ ^ 2 by field_simp, Real.sqrt_sq hX₁_pos.le]
    rw [mul_comm] at hmul
    exact (div_eq_iff hκ_pos.ne').mpr hmul.symm
  let a : ℝ := (1 - η) / η
  let M₀ : ℝ := 1 + ∑ s : Fin S,
    |max (a * γ0⁻¹ ^ s.val * rho0Plus P0 fPlusC)
      (κ * a ^ (S - 2 - s.val) * rho0Minus P0 fMinusC)|
  let M₁ : ℝ := 1 + ∑ s : Fin S,
    |max (a * γ1⁻¹ ^ s.val * rho1Minus P1 fMinusC)
      (κ⁻¹ * a ^ (S - 2 - s.val) * rho1Plus P1 fPlusC)|
  have hM₀_pos : 0 < M₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM₁_pos : 0 < M₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM₀_bound : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
      max (a * γ0⁻¹ ^ s.val * rho0Plus P0 fPlusC)
        (κ * a ^ (S - 2 - s.val) * rho0Minus P0 fMinusC) ≤ M₀ := fun s _ _ ↦ by
    have hle := single_le_sum (f := fun t : Fin S ↦
      |max (a * γ0⁻¹ ^ t.val * rho0Plus P0 fPlusC)
        (κ * a ^ (S - 2 - t.val) * rho0Minus P0 fMinusC)|) (fun _ _ ↦ abs_nonneg _) (mem_univ s)
    dsimp [M₀]; linarith [le_abs_self (max (a * γ0⁻¹ ^ s.val * rho0Plus P0 fPlusC)
      (κ * a ^ (S - 2 - s.val) * rho0Minus P0 fMinusC))]
  have hM₁_bound : ∀ s : Fin S, 0 < s.val → s.val < S - 1 →
      max (a * γ1⁻¹ ^ s.val * rho1Minus P1 fMinusC)
        (κ⁻¹ * a ^ (S - 2 - s.val) * rho1Plus P1 fPlusC) ≤ M₁ := fun s _ _ ↦ by
    have hle := single_le_sum (f := fun t : Fin S ↦
      |max (a * γ1⁻¹ ^ t.val * rho1Minus P1 fMinusC)
        (κ⁻¹ * a ^ (S - 2 - t.val) * rho1Plus P1 fPlusC)|) (fun _ _ ↦ abs_nonneg _) (mem_univ s)
    dsimp [M₁]; linarith [le_abs_self (max (a * γ1⁻¹ ^ s.val * rho1Minus P1 fMinusC)
      (κ⁻¹ * a ^ (S - 2 - s.val) * rho1Plus P1 fPlusC))]
  have hS2_pos : 0 < (S : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hS
    linarith
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → minimaxRisk P0 P1 S ≤ (1 + ε * R) / (1 + R) := by
    intro ε hε0 hε1
    have hratio_pos : 0 < ε / (1 - ε) := div_pos hε0 (sub_pos.mpr hε1)
    let δ₁ : ℝ := min 1 (1 / κ)
    let δ₂ : ℝ := min ((ε / (1 - ε)) / (((S : ℝ) - 2) * M₀))
      ((ε / (1 - ε)) / (((S : ℝ) - 2) * κ * M₁))
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (div_pos zero_lt_one hκ_pos))
      (lt_min (div_pos hratio_pos (mul_pos hS2_pos hM₀_pos))
        (div_pos hratio_pos (mul_pos (mul_pos hS2_pos hκ_pos) hM₁_pos)))
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hκδ_le1 : κ * δ ≤ 1 := by
      have hle : δ ≤ 1 / κ := (min_le_left _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_left hle hκ_pos.le).trans_eq (mul_one_div_cancel hκ_pos.ne')
    have hδ_sm0 : ((S : ℝ) - 2) * δ * M₀ ≤ ε / (1 - ε) := by
      have hle : δ ≤ (ε / (1 - ε)) / (((S : ℝ) - 2) * M₀) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hden_ne : ((S : ℝ) - 2) * M₀ ≠ 0 := (mul_pos hS2_pos hM₀_pos).ne'
      calc
        ((S : ℝ) - 2) * δ * M₀ = (((S : ℝ) - 2) * M₀) * δ := by ring
        _ ≤ (((S : ℝ) - 2) * M₀) * ((ε / (1 - ε)) / (((S : ℝ) - 2) * M₀)) :=
          mul_le_mul_of_nonneg_left hle (mul_pos hS2_pos hM₀_pos).le
        _ = ε / (1 - ε) := mul_div_cancel₀ _ hden_ne
    have hδ_sm1 : ((S : ℝ) - 2) * (κ * δ) * M₁ ≤ ε / (1 - ε) := by
      have hle : δ ≤ (ε / (1 - ε)) / (((S : ℝ) - 2) * κ * M₁) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : 0 < ((S : ℝ) - 2) * κ * M₁ := mul_pos (mul_pos hS2_pos hκ_pos) hM₁_pos
      calc
        ((S : ℝ) - 2) * (κ * δ) * M₁ = (((S : ℝ) - 2) * κ * M₁) * δ := by ring
        _ ≤ (((S : ℝ) - 2) * κ * M₁) * ((ε / (1 - ε)) / (((S : ℝ) - 2) * κ * M₁)) :=
          mul_le_mul_of_nonneg_left hle hden_pos.le
        _ = ε / (1 - ε) := mul_div_cancel₀ _ hden_pos.ne'
    let init : Fin S := ⟨0, by omega⟩
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le1 hκ_pos.le hκδ_le1 init
    refine (minimaxRisk_le hP0.nonempty hP1.nonempty hP0.subset_probSimplex
      hP1.subset_probSimplex D).trans (detectorRisk_le D hP0.nonempty hP1.nonempty fun A0 A1 ↦ ?_)
    rw [asymptoticErrorProb_def]
    refine max_le ?_ ?_
    · have hb0 := branchAsymptoticError_zero_le hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos hρ0_pos
        hδ_pos hδ_le1 hκ_pos.le hκδ_le1 hε1 hM₀_bound hδ_sm0 init A0
      have h_eq : κ * C0 * γ0 ^ (S - 2) = R := by rw [← hR₀_eq]; dsimp [X₀]; ring
      dsimp [D, C0, γ0] at hb0 ⊢
      rwa [h_eq] at hb0
    · have hb1 := branchAsymptoticError_one_le hS hP1 hC hG hη_pos hη_le hfMG_ge hγ1_pos hρ1_pos
        hδ_pos hδ_le1 hκ_pos hκδ_le1 hε1 hM₁_bound hδ_sm1 init A1
      have h_eq : C1 * γ1 ^ (S - 2) / κ = R := hR₁_eq
      dsimp [D, C1, γ1] at hb1 ⊢
      rwa [h_eq] at hb1
  by_contra h_gt
  push Not at h_gt
  let ε : ℝ := min (1 / 2) ((minimaxRisk P0 P1 S - 1 / (1 + R)) / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_le := h_eps ε hε0 hε1
  have hR_div_le1 : R / (1 + R) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h_split : (1 + ε * R) / (1 + R) ≤ 1 / (1 + R) + ε := by
    have h_eq : (1 + ε * R) / (1 + R) = 1 / (1 + R) + ε * (R / (1 + R)) := by ring
    rw [h_eq]
    linarith [mul_le_of_le_one_right hε0.le hR_div_le1]
  have hε_half : ε ≤ (minimaxRisk P0 P1 S - 1 / (1 + R)) / 2 := min_le_right _ _
  linarith

end Papers.arxiv_2605_12063

end
