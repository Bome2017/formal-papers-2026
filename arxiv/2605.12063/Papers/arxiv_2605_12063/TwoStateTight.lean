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

public import Papers.arxiv_2605_12063.LikelihoodRatios
import Papers.arxiv_2605_12063.AchievabilityBound
import Papers.arxiv_2605_12063.HellmanCoverConverse

/-!
# Tight Two-State (`S = 2`) Minimax Risk Characterization

This module proves the exact two-state minimax risk characterization
$P_e^*(2) = (1 + \sqrt{C})^{-1}$ from Appendix A-B of Managoli and Prabhakaran
(`arXiv:2605.12063v2`) under standard Lean axioms, matching the upper bound
`minimaxRisk_two_le_advC` already established in `AchievabilityBound`.

## Main declarations
* `markovTwoStrategy`: state-dependent two-state adversarial strategy selecting distributions in
  $\mathcal{P}_h$ as a function of the previous detector state $R_{n-1}$.
* `detectorRisk_two_ge_advC`: lower bound
  `((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ detectorRisk D P0 P1` for every `2`-state
  detector `D`, covering constant decision rules, irreducible two-state chains via exact Cesàro
  telescoping, and all reducible / absorbing / infinite-$C$ boundary regimes.
* `minimaxRisk_two_ge_advC`, `minimaxRisk_two_eq_advC`, `minimaxRisk_two_eq_advC_real`: tight
  converse and exact characterization
  `minimaxRisk P0 P1 2 = ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal`
  (and its finite-$C$ real form `1 / (1 + Real.sqrt (advC P0 P1).toReal)`).

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Appendix A-B (`\label{sec:tight_lower_bound}`, lines 886–947): `markovTwoStrategy`,
    `detectorRisk_two_ge_advC`, `minimaxRisk_two_ge_advC`, `minimaxRisk_two_eq_advC`,
    `minimaxRisk_two_eq_advC_real`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Two-State Markov Adversarial Strategies and State-Probability Recursion -/

/-- State-dependent (Markov) two-state adversarial strategy choosing `p₀` whenever the previous
detector state equals `s₀`, and `p₁` otherwise. -/
def markovTwoStrategy {X : Type*} {P : Set (X → ℝ)} (s₀ : Fin 2)
    (p₀ p₁ : X → ℝ) (hp₀ : p₀ ∈ P) (hp₁ : p₁ ∈ P) : AdvStrategy 2 X P where
  chooseDist n h := if h.2 (Fin.last n) = s₀ then p₀ else p₁
  chooseDist_mem n h := by split_ifs <;> assumption

theorem markovTwoStrategy_def {X : Type*} {P : Set (X → ℝ)} (s₀ : Fin 2)
    (p₀ p₁ : X → ℝ) (hp₀ : p₀ ∈ P) (hp₁ : p₁ ∈ P) :
    markovTwoStrategy s₀ p₀ p₁ hp₀ hp₁ =
      ⟨fun n h ↦ if h.2 (Fin.last n) = s₀ then p₀ else p₁,
        fun _ _ ↦ by split_ifs <;> assumption⟩ := by rfl

@[simp]
theorem markovTwoStrategy_chooseDist {X : Type*} {P : Set (X → ℝ)} (s₀ : Fin 2)
    (p₀ p₁ : X → ℝ) (hp₀ : p₀ ∈ P) (hp₁ : p₁ ∈ P) (n : ℕ) (h : History 2 X n) :
    (markovTwoStrategy s₀ p₀ p₁ hp₀ hp₁).chooseDist n h =
      if h.2 (Fin.last n) = s₀ then p₀ else p₁ := by rfl

private theorem exists_decide_pair {X : Type*} (D : Detector 2 X) (hd : D.decide 0 ≠ D.decide 1) :
    ∃ s₀ s₁ : Fin 2, s₀ ≠ s₁ ∧ D.decide s₀ = 0 ∧ D.decide s₁ = 1 := by
  generalize hd0 : D.decide 0 = d0
  generalize hd1 : D.decide 1 = d1
  fin_cases d0 <;> fin_cases d1
  · exact absurd (hd0.trans hd1.symm) hd
  · exact ⟨0, 1, by decide, hd0, hd1⟩
  · exact ⟨1, 0, by decide, hd1, hd0⟩
  · exact absurd (hd0.trans hd1.symm) hd

private theorem fin_two_eq_or_eq {s₀ s₁ : Fin 2} (hne : s₀ ≠ s₁) (s : Fin 2) :
    s = s₀ ∨ s = s₁ := by
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s <;> simp_all

private theorem sum_fin_two_eq_add {α : Type*} [AddCommMonoid α] {s₀ s₁ : Fin 2}
    (hne : s₀ ≠ s₁) (g : Fin 2 → α) : ∑ s : Fin 2, g s = g s₀ + g s₁ := by
  fin_cases s₀ <;> fin_cases s₁
  · exact absurd rfl hne
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, add_comm]
  · exact absurd rfl hne

private theorem detector_trans_mem_Icc {X : Type*} (D : Detector 2 X) (s t : Fin 2) (x : X) :
    D.trans s x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨D.trans_nonneg s x t, (D.trans_sum_eq_one s x) ▸
    single_le_sum (fun t' _ ↦ D.trans_nonneg s x t') (mem_univ t)⟩

private theorem stateProb_markovTwo_succ {X : Type*} [Fintype X] (D : Detector 2 X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 2 X P)
    {t₀ t₁ : Fin 2} (hne : t₀ ≠ t₁) {r₀ r₁ : X → ℝ} (hr₁ : IsProbDist r₁)
    (hA : ∀ n (h : History 2 X n),
      A.chooseDist n h = if h.2 (Fin.last n) = t₀ then r₀ else r₁)
    (n : ℕ) :
    stateProb D A (n + 1) t₁ =
      distExpect r₀ (fun x ↦ D.trans t₀ x t₁) +
        (1 - distExpect r₀ (fun x ↦ D.trans t₀ x t₁) -
          distExpect r₁ (fun x ↦ D.trans t₁ x t₀)) * stateProb D A n t₁ := by
  have h_step : stateProb D A (n + 1) t₁ =
      ∑ s : Fin 2, stateProb D A n s *
        (∑ x : X, (if s = t₀ then r₀ else r₁) x * D.trans s x t₁) := by
    rw [stateProb_def, ← Equiv.sum_comp (historySuccEquiv 2 X n), Fintype.sum_prod_type]
    refine (sum_congr rfl fun h₀ _ ↦ Fintype.sum_prod_type _).trans ?_
    simp only [historySuccEquiv_apply, historySnoc_snd_last, trajectoryProb_historySnoc, hA]
    have h_lhs :
        (∑ h₀ : History 2 X n, ∑ x : X, ∑ t' : Fin 2,
            if t' = t₁ then trajectoryProb D A n h₀ *
              (if h₀.2 (Fin.last n) = t₀ then r₀ else r₁) x *
              D.trans (h₀.2 (Fin.last n)) x t' else 0) =
          ∑ h₀ : History 2 X n, trajectoryProb D A n h₀ *
            (∑ x : X, (if h₀.2 (Fin.last n) = t₀ then r₀ else r₁) x *
              D.trans (h₀.2 (Fin.last n)) x t₁) :=
      sum_congr rfl fun _ _ ↦ by
        simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_assoc, ← mul_sum]
    rw [h_lhs]; symm; simp only [stateProb_def, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by simp
  have h_u0 : stateProb D A n t₀ = 1 - stateProb D A n t₁ := by
    linarith [(sum_fin_two_eq_add hne (stateProb D A n)).symm.trans (sum_stateProb_eq_one D hP A n)]
  have h_t1 : ∑ x : X, r₁ x * D.trans t₁ x t₁ = 1 - distExpect r₁ (fun x ↦ D.trans t₁ x t₀) := by
    have h_trans : ∀ x : X, D.trans t₁ x t₁ = 1 - D.trans t₁ x t₀ := fun x ↦ by
      linarith [(sum_fin_two_eq_add hne.symm (D.trans t₁ x)).symm.trans (D.trans_sum_eq_one t₁ x)]
    simp_rw [h_trans, mul_sub, mul_one, sum_sub_distrib, hr₁.sum_eq_one, distExpect_def]
  rw [h_step, sum_fin_two_eq_add hne]; simp only [↓reduceIte, hne.symm]
  rw [h_u0, h_t1, ← distExpect_def]; ring

/-! ### Section 2: Elementary Two-State Cesàro Convergence and Boundary Helpers -/

private theorem sum_Icc_sub_succ (u : ℕ → ℝ) :
    ∀ n : ℕ, ∑ i ∈ Icc 1 n, (u i - u (i + 1)) = u 1 - u (n + 1)
  | 0 => by simp
  | n + 1 => by
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), sum_Icc_sub_succ u n]; ring

private theorem tendsto_cesaro_of_twoState_rec {u : ℕ → ℝ} {α β : ℝ}
    (h_nonneg : ∀ n, 0 ≤ u n) (h_le_one : ∀ n, u n ≤ 1)
    (h_rec : ∀ n, u (n + 1) = α + (1 - α - β) * u n) (h_pos : 0 < α + β) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, u i) atTop (𝓝 (α / (α + β))) := by
  let L : ℝ := α / (α + β)
  let c : ℝ := 1 / (α + β)
  have hc_lim : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hc_lim)
    (by simpa using tendsto_const_nhds.add hc_lim) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h_ne : α + β ≠ 0 := h_pos.ne'
    have h_sum_id : (α + β) * (∑ i ∈ Icc 1 n, u i) - (n : ℝ) * α = u 1 - u (n + 1) := by
      rw [mul_sum, ← show ∑ _i ∈ Icc 1 n, α = (n : ℝ) * α by
          simp [Nat.card_Icc], ← sum_sub_distrib]
      exact (sum_congr rfl fun i _ ↦ by rw [h_rec i]; ring).trans (sum_Icc_sub_succ u n)
    have h_diff : (1 / (n : ℝ)) * (∑ i ∈ Icc 1 n, u i) - L =
        (u 1 - u (n + 1)) / ((n : ℝ) * (α + β)) := by dsimp [L]; rw [← h_sum_id]; field_simp
    have h_den_pos : 0 < (n : ℝ) * (α + β) := mul_pos hn_pos h_pos
    have hc_eq : c / (n : ℝ) = 1 / ((n : ℝ) * (α + β)) := by dsimp [c]; field_simp
  · have h1 := div_le_div_of_nonneg_right
      (by linarith [h_nonneg 1, h_le_one (n + 1)] : -1 ≤ u 1 - u (n + 1)) h_den_pos.le
    rw [neg_div, ← hc_eq, ← h_diff] at h1; linarith
  · have h1 := div_le_div_of_nonneg_right
      (by linarith [h_le_one 1, h_nonneg (n + 1)] : u 1 - u (n + 1) ≤ 1) h_den_pos.le
    rw [← hc_eq, ← h_diff] at h1; linarith

private theorem cesaroErrorProb_eq_cesaroStateProb_of_decide {X : Type*} [Fintype X]
    (D : Detector 2 X) {P : Set (X → ℝ)} (A : AdvStrategy 2 X P) (hyp t₁ : Fin 2)
    (hdec : ∀ s : Fin 2, D.decide s ≠ hyp ↔ s = t₁) (n : ℕ) :
    cesaroErrorProb D A hyp n = (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, stateProb D A i t₁ := by
  rw [cesaroErrorProb_def]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [stepErrorProb_def]; simp_rw [hdec]; simp

private theorem branchAsymptoticError_eq_ratio_of_rec {X : Type*} [Fintype X]
    (D : Detector 2 X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 2 X P)
    {hyp t₁ : Fin 2} (hdec : ∀ s : Fin 2, D.decide s ≠ hyp ↔ s = t₁) {α β : ℝ}
    (h_rec : ∀ n, stateProb D A (n + 1) t₁ = α + (1 - α - β) * stateProb D A n t₁)
    (h_pos : 0 < α + β) :
    branchAsymptoticError D A hyp = α / (α + β) := by
  refine branchAsymptoticError_eq_of_tendsto D A hyp ?_
  simp_rw [cesaroErrorProb_eq_cesaroStateProb_of_decide D A hyp t₁ hdec]
  exact tendsto_cesaro_of_twoState_rec
    (fun n ↦ stateProb_nonneg D hP A n t₁) (fun n ↦ stateProb_le_one D hP A n t₁) h_rec h_pos

private theorem branchAsymptoticError_eq_one_of_zero_rec {X : Type*} [Fintype X]
    (D : Detector 2 X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 2 X P)
    {hyp t₁ : Fin 2} (hdec : ∀ s : Fin 2, D.decide s ≠ hyp ↔ s = t₁) (hinit : D.init = t₁)
    (h_rec : ∀ n, stateProb D A (n + 1) t₁ = stateProb D A n t₁) :
    1 ≤ branchAsymptoticError D A hyp := by
  have h_const : ∀ n : ℕ, stateProb D A n t₁ = 1 := fun n ↦ by
    induction n with
    | zero => simp [stateProb_zero, hinit]
    | succ k ih => rw [h_rec k, ih]
  refine le_branchAsymptoticError_of_eventually_le D hP A hyp ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [cesaroErrorProb_eq_cesaroStateProb_of_decide D A hyp t₁ hdec]
  simp only [h_const, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0), le_rfl]

/-! ### Section 3: Infinite-`C`, Algebraic, and Constant-Decision Lower Bounds -/

private theorem advC_eq_top_of_cRatio_eq_top {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    {fPlus fMinus : X → ℝ} (hfP : ∀ x, fPlus x ∈ Set.Icc (0 : ℝ) 1)
    (hfM : ∀ x, fMinus x ∈ Set.Icc (0 : ℝ) 1)
    (htop : ∀ p ∈ P0, ∀ p' ∈ P0, ∀ q ∈ P1, ∀ q' ∈ P1, cRatio fPlus fMinus p p' q q' = ⊤) :
    advC P0 P1 = ⊤ := by
  have hc : cObj P0 P1 fPlus fMinus = ⊤ := by
    rw [top_le_iff.symm, cObj_def]
    refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
    rw [htop p hp p' hp' q hq q' hq']
  exact top_unique (hc ▸ cObj_le_advC_of_Icc P0 P1 hfP hfM)

private theorem inv_one_add_sqrt_le_max_twoState {α₀ β₀ α₁ β₁ C : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hC : 0 ≤ C)
    (hbound : (α₁ * β₀) / (β₁ * α₀) ≤ C) :
    1 / (1 + Real.sqrt C) ≤ max (α₀ / (α₀ + β₀)) (β₁ / (α₁ + β₁)) := by
  let E₀ : ℝ := α₀ / (α₀ + β₀)
  let E₁ : ℝ := β₁ / (α₁ + β₁)
  let E : ℝ := max E₀ E₁
  have hden0 : 0 < α₀ + β₀ := by linarith
  have hden1 : 0 < α₁ + β₁ := by linarith
  have h1E₀ : 1 - E₀ = β₀ / (α₀ + β₀) := by
    dsimp [E₀]; rw [one_sub_div hden0.ne', add_sub_cancel_left]
  have h1E₁ : 1 - E₁ = α₁ / (α₁ + β₁) := by
    dsimp [E₁]; rw [one_sub_div hden1.ne', add_sub_cancel_right]
  have hE₁_pos : 0 < E₁ := div_pos hβ₁ hden1
  have h1E₁_pos : 0 < 1 - E₁ := by rw [h1E₁]; exact div_pos hα₁ hden1
  have hE_nn : 0 ≤ E := (div_pos hα₀ hden0).le.trans (le_max_left E₀ E₁)
  have hE_lt : E < 1 := max_lt (by rw [← sub_pos, h1E₀]; exact div_pos hβ₀ hden0) (by linarith)
  have h_prod : (1 - E₁) * (1 - E₀) ≤ C * E₀ * E₁ := by
    have h_num : α₁ * β₀ ≤ C * (β₁ * α₀) := (div_le_iff₀ (mul_pos hβ₁ hα₀)).mp hbound
    rw [h1E₁, h1E₀]; dsimp [E₀, E₁]
    rw [show (α₁ / (α₁ + β₁)) * (β₀ / (α₀ + β₀)) = (α₁ * β₀) / ((α₁ + β₁) * (α₀ + β₀)) by
      field_simp,
      show C * (α₀ / (α₀ + β₀)) * (β₁ / (α₁ + β₁)) =
        (C * (β₁ * α₀)) / ((α₁ + β₁) * (α₀ + β₀)) by field_simp]
    exact div_le_div_of_nonneg_right h_num (mul_pos hden1 hden0).le
  have h_sq : (1 - E) ^ 2 ≤ (Real.sqrt C * E) ^ 2 := calc
    (1 - E) ^ 2 = (1 - E) * (1 - E) := sq (1 - E)
    _ ≤ (1 - E₁) * (1 - E₀) := mul_le_mul (by linarith [le_max_right E₀ E₁])
        (by linarith [le_max_left E₀ E₁]) (sub_pos.mpr hE_lt).le h1E₁_pos.le
    _ ≤ C * E₀ * E₁ := h_prod
    _ ≤ C * E * E := by
        have h1 := mul_le_mul (le_max_left E₀ E₁) (le_max_right E₀ E₁) hE₁_pos.le hE_nn
        nlinarith
    _ = (Real.sqrt C * E) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC, sq]; ring
  have h_lin : 1 - E ≤ Real.sqrt C * E := by
    have := mul_nonneg (Real.sqrt_nonneg C) hE_nn; nlinarith
  rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg C])]; linarith

private theorem one_le_detectorRisk_of_const_decide {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    (D : Detector 2 X) (hd_eq : D.decide 0 = D.decide 1) :
    1 ≤ detectorRisk D P0 P1 := by
  have h_all : ∀ s : Fin 2, D.decide s = D.decide 0 := fun s ↦ by
    fin_cases s <;> [rfl; exact hd_eq.symm]
  rcases hP0.nonempty with ⟨p, hp⟩
  rcases hP1.nonempty with ⟨q, hq⟩
  let A0 := constAdvStrategy 2 p hp
  let A1 := constAdvStrategy 2 q hq
  have h_branch : ∀ {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy 2 X P)
      (hyp : Fin 2), D.decide 0 ≠ hyp → 1 ≤ branchAsymptoticError D A hyp := fun hP A hyp hne ↦ by
    refine le_branchAsymptoticError_of_eventually_le D hP A hyp ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hstep : ∀ i : ℕ, stepErrorProb D A hyp i = 1 := fun i ↦ by
      rw [stepErrorProb_def, ← sum_stateProb_eq_one D hP A i]
      exact sum_congr rfl fun s _ ↦ by simp [h_all s, hne]
    rw [cesaroErrorProb_def]
    simp only [hstep, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0), le_rfl]
  refine le_trans ?_ (le_detectorRisk D hP0.subset_probSimplex hP1.subset_probSimplex A0 A1)
  rw [asymptoticErrorProb_def]
  by_cases hd0 : D.decide 0 = 0
  · exact (h_branch hP1.subset_probSimplex A1 1 (by rw [hd0]; decide)).trans (le_max_right _ _)
  · exact (h_branch hP0.subset_probSimplex A0 0 hd0).trans (le_max_left _ _)

private theorem detectorRisk_ge_zero_of_advC_eq_top {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    (D : Detector 2 X) (htop : advC P0 P1 = ⊤) :
    ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ detectorRisk D P0 P1 := by
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.inv_top, ENNReal.toReal_zero]
  exact detectorRisk_nonneg D hP0.nonempty hP1.nonempty hP0.subset_probSimplex
    hP1.subset_probSimplex

/-! ### Section 4: Detector Risk Converse and Exact Two-State Minimax Risk Theorem -/

/-- For any `2`-state detector `D : Detector 2 X` and hypothesis sets `P₀, P₁ ⊆ Δ(X)`,
`((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ detectorRisk D P0 P1`. -/
theorem detectorRisk_two_ge_advC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (D : Detector 2 X) :
    ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ detectorRisk D P0 P1 := by
  have h_lhs_le_one : ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ 1 :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr le_self_add)
  by_cases hd_eq : D.decide 0 = D.decide 1
  · exact h_lhs_le_one.trans (one_le_detectorRisk_of_const_decide hP0 hP1 D hd_eq)
  · obtain ⟨s₀, s₁, hs_ne, hdec₀, hdec₁⟩ := exists_decide_pair D hd_eq
    have hdec_iff₀ : ∀ s : Fin 2, D.decide s ≠ 0 ↔ s = s₁ := fun s ↦ by
      rcases fin_two_eq_or_eq hs_ne s with rfl | rfl <;> simp [hdec₀, hdec₁, hs_ne]
    have hdec_iff₁ : ∀ s : Fin 2, D.decide s ≠ 1 ↔ s = s₀ := fun s ↦ by
      rcases fin_two_eq_or_eq hs_ne s with rfl | rfl <;> simp [hdec₀, hdec₁, hs_ne.symm]
    let fPlus : X → ℝ := fun x ↦ D.trans s₀ x s₁
    let fMinus : X → ℝ := fun x ↦ D.trans s₁ x s₀
    have hfP : ∀ x, fPlus x ∈ Set.Icc (0 : ℝ) 1 := detector_trans_mem_Icc D s₀ s₁
    have hfM : ∀ x, fMinus x ∈ Set.Icc (0 : ℝ) 1 := detector_trans_mem_Icc D s₁ s₀
    obtain ⟨p0Star, hp0_mem, hp0_max⟩ := hP0.isCompact.exists_isMaxOn hP0.nonempty
      (continuous_distExpect_left fPlus).continuousOn
    obtain ⟨p1Star, hp1_mem, hp1_min⟩ := hP0.isCompact.exists_isMinOn hP0.nonempty
      (continuous_distExpect_left fMinus).continuousOn
    obtain ⟨q0Star, hq0_mem, hq0_min⟩ := hP1.isCompact.exists_isMinOn hP1.nonempty
      (continuous_distExpect_left fPlus).continuousOn
    obtain ⟨q1Star, hq1_mem, hq1_max⟩ := hP1.isCompact.exists_isMaxOn hP1.nonempty
      (continuous_distExpect_left fMinus).continuousOn
    let α₀ : ℝ := distExpect p0Star fPlus
    let β₀ : ℝ := distExpect p1Star fMinus
    let α₁ : ℝ := distExpect q0Star fPlus
    let β₁ : ℝ := distExpect q1Star fMinus
    have hα₀_nn : 0 ≤ α₀ := distExpect_nonneg (hP0.isProbDist hp0_mem).nonneg fun x ↦ (hfP x).1
    have hβ₀_nn : 0 ≤ β₀ := distExpect_nonneg (hP0.isProbDist hp1_mem).nonneg fun x ↦ (hfM x).1
    have hα₁_nn : 0 ≤ α₁ := distExpect_nonneg (hP1.isProbDist hq0_mem).nonneg fun x ↦ (hfP x).1
    have hβ₁_nn : 0 ≤ β₁ := distExpect_nonneg (hP1.isProbDist hq1_mem).nonneg fun x ↦ (hfM x).1
    let A0 := markovTwoStrategy s₀ p0Star p1Star hp0_mem hp1_mem
    let A1 := markovTwoStrategy s₀ q0Star q1Star hq0_mem hq1_mem
    have h_rec₀ : ∀ n, stateProb D A0 (n + 1) s₁ =
        α₀ + (1 - α₀ - β₀) * stateProb D A0 n s₁ :=
      stateProb_markovTwo_succ D hP0.subset_probSimplex A0 hs_ne (hP0.isProbDist hp1_mem)
        fun _ _ ↦ rfl
    have h_rec₁ : ∀ n, stateProb D A1 (n + 1) s₀ =
        β₁ + (1 - β₁ - α₁) * stateProb D A1 n s₀ := by
      refine stateProb_markovTwo_succ D hP1.subset_probSimplex A1 hs_ne.symm
        (hP1.isProbDist hq0_mem) fun n h ↦ ?_
      simp only [A1, markovTwoStrategy_chooseDist]
      rcases fin_two_eq_or_eq hs_ne (h.2 (Fin.last n)) with h_eq | h_eq <;>
        simp [h_eq, hs_ne, hs_ne.symm]
    by_cases h_case1 : α₀ = 0 ∧ 0 < α₁
    · refine detectorRisk_ge_zero_of_advC_eq_top hP0 hP1 D
        (advC_eq_top_of_cRatio_eq_top hfP (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
          fun p hp p' hp' q hq q' hq' ↦ ?_)
      have hp'0 : distExpect p' fPlus = 0 :=
        le_antisymm (by simpa [α₀, h_case1.1] using hp0_max hp')
          (distExpect_nonneg (hP0.isProbDist hp').nonneg fun x ↦ (hfP x).1)
      have hq_pos : 0 < distExpect q fPlus := lt_of_lt_of_le h_case1.2 (hq0_min hq)
      rw [cRatio_def, ennrealExpect_const (hP0.isProbDist hp),
        ennrealExpect_const (hP1.isProbDist hq'), ENNReal.ofReal_one, ennrealExpect_def,
        ennrealExpect_def, hp'0, ENNReal.ofReal_zero, mul_one, mul_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr hq_pos).ne']
    · by_cases h_case2 : β₁ = 0 ∧ 0 < β₀
      · refine detectorRisk_ge_zero_of_advC_eq_top hP0 hP1 D
          (advC_eq_top_of_cRatio_eq_top (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hfM
            fun p hp p' hp' q hq q' hq' ↦ ?_)
        have hq'0 : distExpect q' fMinus = 0 :=
          le_antisymm (by simpa [β₁, h_case2.1] using hq1_max hq')
            (distExpect_nonneg (hP1.isProbDist hq').nonneg fun x ↦ (hfM x).1)
        have hp_pos : 0 < distExpect p fMinus := lt_of_lt_of_le h_case2.2 (hp1_min hp)
        rw [cRatio_def, ennrealExpect_const (hP1.isProbDist hq),
          ennrealExpect_const (hP0.isProbDist hp'), ENNReal.ofReal_one, ennrealExpect_def,
          ennrealExpect_def, hq'0, ENNReal.ofReal_zero, one_mul, zero_mul,
          ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp_pos).ne']
      · by_cases h_case3 : 0 < α₀ ∧ 0 < β₀ ∧ 0 < α₁ ∧ 0 < β₁
        · rcases h_case3 with ⟨hα₀_pos, hβ₀_pos, hα₁_pos, hβ₁_pos⟩
          have hb0 := branchAsymptoticError_eq_ratio_of_rec D hP0.subset_probSimplex A0 hdec_iff₀
            h_rec₀ (by linarith)
          have hb1 : branchAsymptoticError D A1 1 = β₁ / (α₁ + β₁) := by
            rw [add_comm α₁ β₁]
            exact branchAsymptoticError_eq_ratio_of_rec D hP1.subset_probSimplex A1 hdec_iff₁
              h_rec₁ (by linarith)
          by_cases htop : advC P0 P1 = ⊤
          · exact detectorRisk_ge_zero_of_advC_eq_top hP0 hP1 D htop
          · have h_ratio_le : ENNReal.ofReal ((α₁ * β₀) / (β₁ * α₀)) ≤ advC P0 P1 := by
              rw [← cRatio_eq_ofReal hα₁_nn hβ₁_pos hα₀_pos]
              have hc : cRatio fPlus fMinus p1Star p0Star q0Star q1Star ≤
                  cObj P0 P1 fPlus fMinus := by
                rw [cObj_def]
                refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦
                  le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
                rw [cRatio_def, cRatio_def]; simp only [ennrealExpect_def]
                exact ENNReal.div_le_div
                  (mul_le_mul' (ENNReal.ofReal_le_ofReal (hq0_min hq))
                    (ENNReal.ofReal_le_ofReal (hp1_min hp)))
                  (mul_le_mul' (ENNReal.ofReal_le_ofReal (hq1_max hq'))
                    (ENNReal.ofReal_le_ofReal (hp0_max hp')))
              exact hc.trans (cObj_le_advC_of_Icc P0 P1 hfP hfM)
            rw [inv_one_add_rpow_toReal_eq_rpow htop (by norm_num), ← Real.sqrt_eq_rpow]
            refine (inv_one_add_sqrt_le_max_twoState hα₀_pos hβ₀_pos hα₁_pos hβ₁_pos
              ENNReal.toReal_nonneg ((ENNReal.ofReal_le_iff_le_toReal htop).mp h_ratio_le)).trans ?_
            rw [← hb0, ← hb1, ← asymptoticErrorProb_def]
            exact le_detectorRisk D hP0.subset_probSimplex hP1.subset_probSimplex A0 A1
        · have h_one_le : 1 ≤ asymptoticErrorProb D A0 A1 := by
            rw [asymptoticErrorProb_def]
            by_cases h4a : 0 < α₀ ∧ β₀ = 0
            · have hb0 := branchAsymptoticError_eq_ratio_of_rec D hP0.subset_probSimplex A0
                hdec_iff₀ h_rec₀ (by linarith)
              rw [h4a.2, add_zero, div_self h4a.1.ne'] at hb0
              exact hb0.ge.trans (le_max_left _ _)
            · by_cases h4b : α₁ = 0 ∧ 0 < β₁
              · have hb1 := branchAsymptoticError_eq_ratio_of_rec D hP1.subset_probSimplex A1
                  hdec_iff₁ h_rec₁ (by linarith)
                rw [h4b.1, add_zero, div_self h4b.2.ne'] at hb1
                exact hb1.ge.trans (le_max_right _ _)
              · have hα₀_zero : α₀ = 0 := by_contra fun h ↦ by
                  have hαp : 0 < α₀ := lt_of_le_of_ne hα₀_nn (Ne.symm h)
                  have hβ₀p : 0 < β₀ := lt_of_le_of_ne hβ₀_nn fun h0 ↦ h4a ⟨hαp, h0.symm⟩
                  have hβ₁p : 0 < β₁ := lt_of_le_of_ne hβ₁_nn fun h0 ↦ h_case2 ⟨h0.symm, hβ₀p⟩
                  exact h_case3 ⟨hαp, hβ₀p, lt_of_le_of_ne hα₁_nn fun h0 ↦ h4b ⟨h0.symm, hβ₁p⟩,
                    hβ₁p⟩
                have hα₁_zero : α₁ = 0 :=
                  le_antisymm (not_lt.mp fun hpos ↦ h_case1 ⟨hα₀_zero, hpos⟩) hα₁_nn
                have hβ₁_zero : β₁ = 0 :=
                  le_antisymm (not_lt.mp fun hpos ↦ h4b ⟨hα₁_zero, hpos⟩) hβ₁_nn
                have hβ₀_zero : β₀ = 0 :=
                  le_antisymm (not_lt.mp fun hpos ↦ h_case2 ⟨hβ₁_zero, hpos⟩) hβ₀_nn
                rcases fin_two_eq_or_eq hs_ne D.init with hinit | hinit
                · exact (branchAsymptoticError_eq_one_of_zero_rec D hP1.subset_probSimplex A1
                    hdec_iff₁ hinit fun n ↦ by rw [h_rec₁ n, hα₁_zero, hβ₁_zero]; ring).trans
                    (le_max_right _ _)
                · exact (branchAsymptoticError_eq_one_of_zero_rec D hP0.subset_probSimplex A0
                    hdec_iff₀ hinit fun n ↦ by rw [h_rec₀ n, hα₀_zero, hβ₀_zero]; ring).trans
                    (le_max_left _ _)
          exact h_lhs_le_one.trans
            (h_one_le.trans (le_detectorRisk D hP0.subset_probSimplex hP1.subset_probSimplex A0 A1))

/-- Tight lower bound on the `2`-state asymptotic minimax risk for any hypothesis sets
`P₀, P₁ ⊆ Δ(X)`. -/
theorem minimaxRisk_two_ge_advC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal ≤ minimaxRisk P0 P1 2 :=
  le_minimaxRisk (by norm_num) fun D ↦ detectorRisk_two_ge_advC hP0 hP1 D

/-- Exact characterization of the `2`-state asymptotic minimax risk:
`minimaxRisk P0 P1 2 = ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal`. -/
theorem minimaxRisk_two_eq_advC {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    minimaxRisk P0 P1 2 = ((1 + (advC P0 P1) ^ (1 / 2 : ℝ))⁻¹).toReal :=
  le_antisymm (minimaxRisk_two_le_advC hP0 hP1) (minimaxRisk_two_ge_advC hP0 hP1)

/-- Finite-`C` real companion to `minimaxRisk_two_eq_advC`: when `advC P0 P1 ≠ ⊤`,
`minimaxRisk P0 P1 2 = 1 / (1 + Real.sqrt (advC P0 P1).toReal)`. -/
theorem minimaxRisk_two_eq_advC_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (hfin : advC P0 P1 ≠ ⊤) :
    minimaxRisk P0 P1 2 = 1 / (1 + Real.sqrt (advC P0 P1).toReal) := by
  rw [minimaxRisk_two_eq_advC hP0 hP1, inv_one_add_rpow_toReal_eq_rpow hfin (by norm_num),
    ← Real.sqrt_eq_rpow]

end Papers.arxiv_2605_12063

end
