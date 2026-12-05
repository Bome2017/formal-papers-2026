module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.UniformCutoffs

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Guesswork Tail Exponents (Theorem 2 and Remarks 2–4)

Theorem 2 and Remarks 2–4 of Girish–Motter–Telatar
(`arXiv:2608.17949v1`, Section 3) under standard Lean axioms, requiring only full $Y$-marginal
support and fiberwise unique strict maximizers of `condXGivenYPMF P_XY`.
-/

public section
noncomputable section

open Filter InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_17949

/-! ### 1. Private Helpers -/

section PrivateHelpers

private lemma exists_near_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {x₀ a b ε : ℝ}
    (hx₀ : x₀ = a ∨ x₀ = b) (ha : 0 < a) (hab : a < b) (hε : 0 < ε) :
    ∃ t : ℝ, a < t ∧ t < b ∧ |f t - f x₀| < ε := by
  have hx_pos : 0 < x₀ := by rcases hx₀ with rfl | rfl <;> linarith
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (Ioi_mem_nhds hx_pos)) ε hε
  let m := min (δ / 2) ((b - a) / 2)
  have hm0 : 0 < m := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hm1 : m ≤ δ / 2 := min_le_left _ _; have hm2 : m ≤ (b - a) / 2 := min_le_right _ _
  rcases hx₀ with rfl | rfl
  · exact ⟨x₀ + m, by linarith, by linarith, by simpa only [Real.dist_eq] using h (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)⟩
  · exact ⟨x₀ - m, by linarith, by linarith, by simpa only [Real.dist_eq] using h (by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)⟩

private lemma tendsto_poly_mul_rpow_neg_zero {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) ^ d) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c)) atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_poly_lt_rpow (d := d) (γ := c / 2) (half_pos hc)
  have hb : (2 : ℝ) ^ (-(c / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) hb).comp
      (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_ge_atTop N |>.mono fun n hn ↦ (mul_le_mul_of_nonneg_right (hN n hn).le
      (Real.rpow_nonneg zero_le_two _)).trans_eq (by
        simp only [Function.comp_apply]
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring))

private lemma condGuesswork_bounds {n : ℕ} {α β : Type*} [Fintype α] {W : β → PMF α}
    {G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ}
    (hG : IsOptimalCondGuesswork (n + 1) W G) (z : Fin (n + 1) → α × β) :
    1 ≤ G (fun i ↦ (z i).1) (fun i ↦ (z i).2) ∧
      G (fun i ↦ (z i).1) (fun i ↦ (z i).2) ≤ Fintype.card α ^ (n + 1) := by
  simpa [Fintype.card_pi] using
    ((isOptimalGuesswork_iff.mp ((isOptimalCondGuesswork_iff.mp hG) _)).1 _)

private lemma maxCondEntropy2_pos_of_fullSupport {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {W : β → PMF α} {R_Y : PMF β} (hRY : ∀ y : β, R_Y y ≠ 0)
    (hmax : 0 < maxFiberLogSupportCard W) : 0 < maxCondEntropy2 W R_Y := by
  rw [maxFiberLogSupportCard_def] at hmax; rw [maxCondEntropy2_def]
  obtain ⟨y₀, _, hy₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y : β ↦ Real.logb 2 (pmfSupportCard (W y)))
  exact (mul_pos (ENNReal.toReal_pos (hRY y₀) (R_Y.apply_ne_top y₀)) (hy₀.symm ▸ hmax)).trans_le
    (Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.logb_nonneg one_lt_two
      (by exact_mod_cast Nat.succ_le_of_lt (pmfSupportCard_pos (W y))))) (Finset.mem_univ y₀))

private lemma condEntropy2_le_maxCondEntropy2_of_condSuppLe {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] {V W : β → PMF α} {Q_Y : PMF β} (hVW : CondSuppLe V W Q_Y) :
    condEntropy2 (jointOfCondPMF Q_Y V) ≤ maxCondEntropy2 W Q_Y := by
  rw [condEntropy2_jointOfCondPMF, maxCondEntropy2_def]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : Q_Y y = 0 <;> [simp [hy]; exact mul_le_mul_of_nonneg_left
    (pmfEntropy2_le_logb_supportCard_of_support (hVW y hy)) ENNReal.toReal_nonneg]

private lemma maxCondEntropy2_le_maxFiberLogSupportCard {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (W : β → PMF α) (Q_Y : PMF β) :
    maxCondEntropy2 W Q_Y ≤ maxFiberLogSupportCard W := by
  rw [maxCondEntropy2_def, maxFiberLogSupportCard_def]
  calc ∑ y : β, (Q_Y y).toReal * Real.logb 2 (pmfSupportCard (W y))
      ≤ ∑ y : β, (Q_Y y).toReal * Finset.univ.sup' Finset.univ_nonempty
          (fun y' : β ↦ Real.logb 2 (pmfSupportCard (W y'))) := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun y' : β ↦
          Real.logb 2 (pmfSupportCard (W y'))) (Finset.mem_univ y)) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, Q_Y.sum_toReal_eq_one, one_mul]

private lemma condEntropy2_le_maxFiberLogSupportCard {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (P_XY : PMF (α × β)) :
    condEntropy2 P_XY ≤ maxFiberLogSupportCard (condXGivenYPMF P_XY) := by
  conv_lhs => rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY]
  exact (condEntropy2_le_maxCondEntropy2_of_condSuppLe (CondSuppLe_refl _ _)).trans
    (maxCondEntropy2_le_maxFiberLogSupportCard _ _)

private lemma condEntropy2_lt_maxFiberLogSupportCard_of_pos {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] {P_XY : PMF (α × β)} (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
    (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
    (hmax : 0 < maxFiberLogSupportCard (condXGivenYPMF P_XY)) :
    condEntropy2 P_XY < maxFiberLogSupportCard (condXGivenYPMF P_XY) := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  conv_lhs => rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY]
  rw [condEntropy2_jointOfCondPMF]; rw [maxFiberLogSupportCard_def] at hmax
  obtain ⟨y₀, _, hy₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y : β ↦ Real.logb 2 (pmfSupportCard (W y)))
  have hcard2 : 2 ≤ pmfSupportCard (W y₀) := by
    by_contra! hlt2
    have h1 : (pmfSupportCard (W y₀) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt2
    linarith [Real.logb_nonpos one_lt_two (Nat.cast_nonneg (pmfSupportCard (W y₀))) h1, hy₀]
  obtain ⟨x₀, hx₀⟩ := huniq y₀
  refine (Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (pmfEntropy2_le_logb_supportCard _)
    ENNReal.toReal_nonneg) ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left
      (pmfEntropy2_pos_and_lt_logb_supportCard_of_unique_max hx₀ hcard2).2
      (ENNReal.toReal_pos (hPY y₀) (P_Y.apply_ne_top y₀))⟩).trans_le ?_
  rw [← maxCondEntropy2_def]; exact maxCondEntropy2_le_maxFiberLogSupportCard W P_Y

private lemma eq_one_of_maxFiberLogSupportCard_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] {P_XY : PMF (α × β)}
    (hmax0 : maxFiberLogSupportCard (condXGivenYPMF P_XY) = 0) {n : ℕ}
    {G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ}
    (hG : IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) G)
    {z : Fin (n + 1) → α × β} (hz : PMF.pi (fun _ : Fin (n + 1) ↦ P_XY) z ≠ 0) :
    G (fun i ↦ (z i).1) (fun i ↦ (z i).2) = 1 := by
  classical
  set W := condXGivenYPMF P_XY; let x := fun i ↦ (z i).1; let y := fun i ↦ (z i).2
  have hcard1 : ∀ b : β, pmfSupportCard (W b) = 1 := fun b ↦ by
    have hpos := pmfSupportCard_pos (W b); by_contra hne
    have hle0 : Real.logb 2 (pmfSupportCard (W b)) ≤ 0 := hmax0 ▸ maxFiberLogSupportCard_def W ▸
      Finset.le_sup' (f := fun b' ↦ Real.logb 2 (pmfSupportCard (W b'))) (Finset.mem_univ b)
    have h2 : (2 : ℝ) ≤ pmfSupportCard (W b) := by exact_mod_cast (by omega : 2 ≤ _)
    linarith [Real.logb_le_logb_of_le one_lt_two zero_lt_two h2, Real.logb_self_eq_one one_lt_two]
  have hx_ne : ∀ i : Fin (n + 1), W (y i) (x i) ≠ 0 := fun i ↦ by
    have hzi : P_XY (z i) ≠ 0 :=
      fun h0 ↦ hz (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hyi : (P_XY.map Prod.snd) (y i) ≠ 0 := fun h0 ↦ hzi <| nonpos_iff_eq_zero.mp <| h0 ▸ by
      rw [PMF.map_snd_apply_fintype]
      exact Finset.single_le_sum (f := fun a : α ↦ P_XY (a, y i))
        (fun _ _ ↦ zero_le (α := ℝ≥0∞)) (Finset.mem_univ (x i))
    rw [condXGivenYPMF_apply_of_ne_zero hyi]
    exact ENNReal.div_ne_zero.mpr ⟨hzi, (P_XY.map Prod.snd).apply_ne_top _⟩
  have hGy := (isOptimalCondGuesswork_iff.mp hG) y
  refine le_antisymm ((le_card_filter_le_of_isOptimalGuesswork hGy x).trans ((Finset.card_le_card
    (t := {x}) fun x' hx' ↦ Finset.mem_singleton.mpr (funext fun i ↦ ?_)).trans
      (Finset.card_singleton x).le)) ((isOptimalGuesswork_iff.mp hGy).1 x).1
  have hx'_ne : W (y i) (x' i) ≠ 0 := by
    intro h0
    have hzero : PMF.pi (fun j ↦ W (y j)) x' = 0 := by
      rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hpos : 0 < PMF.pi (fun j ↦ W (y j)) x := by
      rw [PMF.pi_apply, pos_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne j
    have hle : PMF.pi (fun j ↦ W (y j)) x ≤ PMF.pi (fun j ↦ W (y j)) x' :=
      (Finset.mem_filter.mp hx').2
    rw [hzero] at hle
    exact not_lt.mpr hle hpos
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp (by simpa [pmfSupportCard_def] using hcard1 (y i))
  have hmem1 : x' i ∈ Finset.univ.filter (fun a : α ↦ W (y i) a ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'_ne⟩
  have hmem2 : x i ∈ Finset.univ.filter (fun a : α ↦ W (y i) a ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne i⟩
  rw [ha₀, Finset.mem_singleton] at hmem1 hmem2
  exact hmem1.trans hmem2.symm

private lemma condSuppLe_empirical_of_joint {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] {P_XY : PMF (α × β)}
    {x : Fin (n + 1) → α} {y : Fin (n + 1) → β} (h : SuppLe (empiricalJointType x y) P_XY) :
    CondSuppLe (condEmpiricalType x y) (condXGivenYPMF P_XY) (empiricalType y) := by
  have h0 := condSuppLe_of_suppLe h
  rwa [← jointOfCondPMF_empiricalType_condEmpiricalType x y, map_snd_jointOfCondPMF,
    jointOfCondPMF_empiricalType_condEmpiricalType, ← condEmpiricalType_def] at h0

private lemma pmfKLDiv2_jointTiltedPMF_pos_of_ne {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] {P_XY : PMF (α × β)} {lam h' : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h')
    (hne : h' ≠ condEntropy2 P_XY) :
    0 < pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY :=
  pmfKLDiv2_pos_of_ne_of_support (by
    have hs := suppLe_jointTiltedPMF_self (P_XY.map Prod.snd) (condXGivenYPMF P_XY) hlam.ne'
    rwa [jointOfCondPMF_snd_condXGivenYPMF] at hs) (fun heq ↦ hne (hh.symm.trans (congrArg _ heq)))

private lemma condTypeClass_mass_ge_of_mem {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] {Q : PMF β} {W V : β → PMF α}
    {y₀ y : Fin (n + 1) → β} (hy₀ : empiricalType y₀ = Q) (hV : V ∈ nCondTypes y₀)
    (hVW : CondSuppLe V W Q) (hy : y ∈ typeClass (n := n + 1) Q) :
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * condKLDiv2 V W Q) /
        (((n + 1 : ℕ) + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin (n + 1) ↦ W (y i)) x).toReal := by
  have hemp : empiricalType y = empiricalType y₀ := (mem_typeClass_iff.mp hy).trans hy₀.symm
  have hVy : V ∈ nCondTypes y := (nCondTypes_eq_of_empiricalType_eq (α := α) hemp).symm ▸ hV
  simpa only [mem_typeClass_iff.mp hy] using
    sum_toReal_pi_condTypeClass_ge_div_rpow_condKLDiv2 (W := W) hVy (mem_typeClass_iff.mp hy ▸ hVW)

section TailAsymptotics
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
  (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
  {h lam : ℝ} (hh0 : 0 < h) (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY))
  (hlam : 0 < lam) (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd)
    (condXGivenYPMF P_XY) lam) = h)
include P_XY hPY huniq hh0 hh1 hlam hh

private lemma exists_lam'_gt {ε : ℝ} (hε : 0 < ε) : ∃ lam' > 0,
    h < condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam') ∧
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam') P_XY <
      (if condEntropy2 P_XY < h then pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd)
        (condXGivenYPMF P_XY) lam) P_XY else 0) + ε / 4 := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hPW : jointOfCondPMF P_Y W = P_XY := jointOfCondPMF_snd_condXGivenYPMF P_XY
  let lam₀ : ℝ := if condEntropy2 P_XY < h then lam else 1
  have hlam₀ : 0 < lam₀ := by dsimp [lam₀]; split_ifs <;> linarith
  have hH₀ : h ≤ condEntropy2 (jointTiltedPMF P_Y W lam₀) := by
    dsimp [lam₀]; split_ifs with g
    · exact hh.ge
    · rw [jointTiltedPMF_one, hPW]; exact not_lt.mp g
  obtain ⟨t, ht0, ht, hD⟩ := exists_near_Ioo (hPW ▸ continuousOn_pmfKLDiv2_jointTiltedPMF P_Y W)
    (Or.inr rfl) (half_pos hlam₀) (half_lt_self hlam₀) (by linarith : 0 < ε / 4)
  have hD₀ : pmfKLDiv2 (jointTiltedPMF P_Y W lam₀) P_XY = if condEntropy2 P_XY < h then
      pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY else 0 := by
    dsimp [lam₀]; split_ifs <;> simp [jointTiltedPMF_one, hPW, pmfKLDiv2_self]
  exact ⟨t, (half_pos hlam₀).trans ht0, hH₀.trans_lt
    (strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq (hh0.trans hh1)
      ((half_pos hlam₀).trans ht0) hlam₀ ht), by linarith [(abs_lt.mp hD).2]⟩

private lemma exists_lam'_lt {ε : ℝ} (hε : 0 < ε) : ∃ lam' > 0,
    condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam') < h ∧
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam') P_XY <
      (if h < condEntropy2 P_XY then pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd)
        (condXGivenYPMF P_XY) lam) P_XY else 0) + ε / 4 := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hPW : jointOfCondPMF P_Y W = P_XY := jointOfCondPMF_snd_condXGivenYPMF P_XY
  let lam₀ : ℝ := if h < condEntropy2 P_XY then lam else 1
  have hlam₀ : 0 < lam₀ := by dsimp [lam₀]; split_ifs <;> linarith
  have hH₀ : condEntropy2 (jointTiltedPMF P_Y W lam₀) ≤ h := by
    dsimp [lam₀]; split_ifs with l
    · exact hh.le
    · rw [jointTiltedPMF_one, hPW]; exact not_lt.mp l
  obtain ⟨t, ht, _, hD⟩ := exists_near_Ioo (hPW ▸ continuousOn_pmfKLDiv2_jointTiltedPMF P_Y W)
    (Or.inl rfl) hlam₀ (lt_add_one lam₀) (by linarith : 0 < ε / 4)
  have hD₀ : pmfKLDiv2 (jointTiltedPMF P_Y W lam₀) P_XY = if h < condEntropy2 P_XY then
      pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY else 0 := by
    dsimp [lam₀]; split_ifs <;> simp [jointTiltedPMF_one, hPW, pmfKLDiv2_self]
  exact ⟨t, hlam₀.trans ht, (strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq
    (hh0.trans hh1) hlam₀ (hlam₀.trans ht) ht).trans_le hH₀, by linarith [(abs_lt.mp hD).2]⟩

omit huniq hlam hh in
private lemma exists_tilted_typeClass_lower [DecidableEq α] [DecidableEq β] {lam' target : ℝ}
    (hlam' : 0 < lam') (hD_lt : pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd)
      (condXGivenYPMF P_XY) lam') P_XY < target) :
    let P_Y := P_XY.map Prod.snd; let W := condXGivenYPMF P_XY
    let R_Y := tiltedMarginalPMF P_Y W lam'
    0 < maxCondEntropy2 W R_Y ∧
    ∃ (Qseq : ℕ → PMF β) (y₀ : ∀ n : ℕ, Fin (n + 1) → β) (Vseq : ℕ → β → PMF α),
      (∀ n, SuppLe (Qseq n) R_Y) ∧ (∀ n, empiricalType (y₀ n) = Qseq n) ∧
      (∀ n, Vseq n ∈ nCondTypes (y₀ n) ∧ CondSuppLe (Vseq n) W (Qseq n)) ∧
      (∀ b : β, Tendsto (fun n ↦ (empiricalType (y₀ n) b).toReal) atTop (nhds (R_Y b).toReal)) ∧
      Tendsto (fun n ↦ condCrossEntropy2 (Vseq n) W (Qseq n)) atTop
        (nhds (condCrossEntropy2 (condTiltedPMF W lam') W R_Y)) ∧
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * target) /
          ((n + 2 : ℝ) ^ (Fintype.card β + Fintype.card α * Fintype.card β)) ≤
        (∑ y ∈ typeClass (n := n + 1) (Qseq n), (PMF.pi (fun _ : Fin (n + 1) ↦ P_Y) y).toReal) *
          ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * condKLDiv2 (Vseq n) W (Qseq n)) /
            (((n + 1 : ℕ) + 1 : ℝ) ^ (Fintype.card α * Fintype.card β))) := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  set R_Y := tiltedMarginalPMF P_Y W lam'; set R_V := condTiltedPMF W lam'
  have hRY : SuppLe R_Y P_Y := fun _ hy ↦ (tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam' _).mpr hy
  have hRV : CondSuppLe R_V W R_Y := condSuppLe_condTiltedPMF_self W R_Y hlam'.ne'
  let Qseq : ℕ → PMF β := fun n ↦ (exists_nType_approx (n := n + 1) R_Y).choose
  have hQ := fun n ↦ (exists_nType_approx (n := n + 1) R_Y).choose_spec
  let y₀ : ∀ n : ℕ, Fin (n + 1) → β :=
    fun n ↦ (typeClass_nonempty_iff_mem_nTypes.mpr (hQ n).1).choose
  have hy₀ : ∀ n, empiricalType (y₀ n) = Qseq n :=
    fun n ↦ mem_typeClass_iff.mp (typeClass_nonempty_iff_mem_nTypes.mpr (hQ n).1).choose_spec
  let Vseq : ℕ → β → PMF α := fun n ↦ (exists_condType_approx (y₀ n) R_V).choose
  have hV := fun n ↦ (exists_condType_approx (y₀ n) R_V).choose_spec
  have hVsupp : ∀ n, CondSuppLe (Vseq n) W (empiricalType (y₀ n)) :=
    fun n b hb x hx ↦ (hV n).2.1 b hb x (hRV b (fun h0 ↦ hb (hy₀ n ▸ (hQ n).2.1 b h0)) x hx)
  have hy_lim : ∀ b : β, Tendsto (fun n : ℕ ↦ (empiricalType (y₀ n) b).toReal)
      atTop (nhds (R_Y b).toReal) := fun b ↦ Metric.tendsto_nhds.mpr fun r hr ↦ by
    have hrad := tendsto_const_nhds (x := (Fintype.card β : ℝ)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [(Metric.tendsto_nhds.mp hrad) r hr] with n hlt
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hlt
    rw [Real.dist_eq, hy₀ n]; exact ((hQ n).2.2 b).trans_lt hlt
  have hKL_sum : Tendsto (fun n ↦ pmfKLDiv2 (Qseq n) P_Y + condKLDiv2 (Vseq n) W (Qseq n)) atTop
      (nhds (pmfKLDiv2 (jointTiltedPMF P_Y W lam') P_XY)) := by
    have hsum := (tendsto_pmfKLDiv2_of_tendsto_toReal (fun n ↦ SuppLe_trans (hQ n).2.1 hRY) hRY
      (fun b ↦ by simpa only [hy₀] using hy_lim b)).add (by
      simpa only [hy₀] using tendsto_condKLDiv2_approx W R_V R_Y y₀ Vseq
        hVsupp hRV hy_lim (fun n ↦ (hV n).2.2))
    have hchain := pmfKLDiv2_jointOfCondPMF_of_support hRY hRV
    rw [jointOfCondPMF_snd_condXGivenYPMF, ← jointTiltedPMF_def] at hchain; rwa [← hchain] at hsum
  have hCE : Tendsto (fun n ↦ condCrossEntropy2 (Vseq n) W (Qseq n)) atTop
      (nhds (condCrossEntropy2 R_V W R_Y)) := by
    simpa only [hy₀] using tendsto_condCrossEntropy2_approx W R_V R_Y y₀ Vseq hy_lim
      (fun n ↦ (hV n).2.2)
  refine ⟨maxCondEntropy2_pos_of_fullSupport (tiltedMarginalPMF_apply_ne_zero hPY W lam')
    (hh0.trans hh1), Qseq, y₀, Vseq, fun n ↦ (hQ n).2.1, hy₀,
    fun n ↦ ⟨(hV n).1, hy₀ n ▸ hVsupp n⟩, hy_lim, hCE,
    (hKL_sum.eventually (Iio_mem_nhds hD_lt)).mono fun n hKL_n ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_toReal_pi_typeClass_ge_div_rpow_pmfKLDiv2
    (P := P_Y) (hQ n).1 (SuppLe_trans (hQ n).2.1 hRY)) (by positivity))
  rw [div_mul_div_comm, ← pow_add, ← Real.rpow_add zero_lt_two,
    show ((n + 1 : ℕ) + 1 : ℝ) = (n + 2 : ℝ) by push_cast; ring]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by push_cast; nlinarith [Set.mem_Iio.mp hKL_n])) (by positivity)

private lemma condGuessworkTail_mul_rpow_gt (hgt : condEntropy2 P_XY < h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY -
        ε / 2 < c ∧ ∀ᶠ n : ℕ in atTop, condGuessworkTailGt P_XY (G n) h ≤
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c) := by
  classical
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hPW : jointOfCondPMF P_Y W = P_XY := jointOfCondPMF_snd_condXGivenYPMF P_XY
  have hstrict := strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq (hh0.trans hh1)
  have hlam_lt1 := lt_one_of_condEntropy2_lt_jointTiltedPMF (P_Y := P_Y) (W := W) hlam
    (by rwa [hPW, hh])
  obtain ⟨lam', hlam'_gt, hlam'_lt1, hD_near⟩ := exists_near_Ioo
    (hPW ▸ continuousOn_pmfKLDiv2_jointTiltedPMF P_Y W) (Or.inl rfl) hlam hlam_lt1 (half_pos hε)
  have hlam'_pos := hlam.trans hlam'_gt
  have hH_gt : condEntropy2 P_XY < condEntropy2 (jointTiltedPMF P_Y W lam') := by
    simpa only [jointTiltedPMF_one, hPW] using hstrict hlam'_pos zero_lt_one hlam'_lt1
  have hH_lt : condEntropy2 (jointTiltedPMF P_Y W lam') < h := hh ▸ hstrict hlam hlam'_pos hlam'_gt
  let δ : ℝ := (h - condEntropy2 (jointTiltedPMF P_Y W lam')) / 3
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_le_sSup_condEntropy2_of_condGuesswork_gt W h (ε := δ) (by dsimp [δ]; linarith)
  refine ⟨pmfKLDiv2 (jointTiltedPMF P_Y W lam') P_XY, by linarith [(abs_lt.mp hD_near).1],
    eventually_ge_atTop N₀ |>.mono fun n hn ↦ ?_⟩
  have htail := condGuessworkTailGt_le_mul_rpow (n := n + 1) (P_XY := P_XY) (G := G n) (h := h)
    (c := pmfKLDiv2 (jointTiltedPMF P_Y W lam') P_XY) fun x y hsupp hGx ↦ ?_
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using htail
  have hQy_supp : SuppLe (empiricalType y) P_Y := by
    have h0 := suppLe_map_snd_of_suppLe hsupp
    rwa [← jointOfCondPMF_empiricalType_condEmpiricalType x y, map_snd_jointOfCondPMF] at h0
  have hV_supp := condSuppLe_empirical_of_joint hsupp
  have hsSup := hN₀ n hn (G n) (hG n) y x hV_supp
    (by simpa only [Nat.cast_add, Nat.cast_one] using hGx)
  let Qy := empiricalType y; let V := condEmpiricalType x y
  obtain ⟨V', hV'W, hV'le, hH_ge, hHV⟩ : ∃ V' : β → PMF α, CondSuppLe V' W Qy ∧
      condGuessTypeLe W Qy V' V ∧ h - 2 * δ ≤ condEntropy2 (jointOfCondPMF Qy V') ∧
      condEntropy2 (jointOfCondPMF Qy V) ≤ condEntropy2 (jointOfCondPMF Qy V') := by
    by_cases hcase : h - 2 * δ ≤ condEntropy2 (jointOfCondPMF Qy V)
    · exact ⟨V, hV_supp, (condGuessTypeLe_iff ..).mpr le_rfl, hcase, le_rfl⟩
    · push Not at hcase
      have hne : ((fun V' ↦ condEntropy2 (jointOfCondPMF Qy V')) ''
          {V' : β → PMF α | CondSuppLe V' W Qy ∧ condGuessTypeLe W Qy V' V}).Nonempty :=
        ⟨_, V, ⟨hV_supp, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨V', ⟨hV'W, hV'le⟩, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (b := h - 2 * δ) hne (by dsimp [Qy, V, δ] at *; linarith)
      exact ⟨V', hV'W, hV'le, hlt.le, (hcase.trans hlt).le⟩
  have hce := (condGuessTypeLe_iff ..).mp hV'le
  rw [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hV'W,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hV_supp] at hce
  have hkl_joint : pmfKLDiv2 (jointOfCondPMF Qy V') P_XY ≤
      pmfKLDiv2 (empiricalJointType x y) P_XY := by
    rw [← jointOfCondPMF_empiricalType_condEmpiricalType x y, ← hPW,
      pmfKLDiv2_jointOfCondPMF_of_support hQy_supp hV'W,
      pmfKLDiv2_jointOfCondPMF_of_support hQy_supp hV_supp]; linarith
  exact (pmfKLDiv2_jointTiltedPMF_le_of_le_condEntropy2 (hPW ▸ suppLe_jointOfCondPMF_iff.mpr
    ⟨hQy_supp, hV'W⟩) hlam'_pos rfl hH_gt (by dsimp [δ] at hH_ge; linarith)).trans hkl_joint

private lemma condGuessworkTail_mul_rpow_lt (hlt : h < condEntropy2 P_XY)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY -
        ε / 2 < c ∧ ∀ᶠ n : ℕ in atTop, condGuessworkTailLt P_XY (G n) h ≤
        ((n + 2 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c) := by
  classical
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hPW : jointOfCondPMF P_Y W = P_XY := jointOfCondPMF_snd_condXGivenYPMF P_XY
  have hstrict := strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq (hh0.trans hh1)
  have hlam_gt1 := one_lt_of_jointTiltedPMF_lt_condEntropy2 (P_Y := P_Y) (W := W) hlam
    (by rwa [hPW, hh])
  obtain ⟨lam', hlam'_gt1, hlam'_lt, hD_near⟩ := exists_near_Ioo
    (hPW ▸ continuousOn_pmfKLDiv2_jointTiltedPMF P_Y W) (Or.inr rfl)
    zero_lt_one hlam_gt1 (half_pos hε)
  have hlam'_pos := zero_lt_one.trans hlam'_gt1
  have hH_lt : condEntropy2 (jointTiltedPMF P_Y W lam') < condEntropy2 P_XY := by
    simpa only [jointTiltedPMF_one, hPW] using hstrict zero_lt_one hlam'_pos hlam'_gt1
  have hH_gt : h < condEntropy2 (jointTiltedPMF P_Y W lam') := hh ▸ hstrict hlam'_pos hlam hlam'_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_condEntropy2_le_of_condGuesswork_lt W huniq hh0 (sub_pos.mpr hH_gt)
  refine ⟨pmfKLDiv2 (jointTiltedPMF P_Y W lam') P_XY, by linarith [(abs_lt.mp hD_near).1],
    eventually_ge_atTop N₀ |>.mono fun n hn ↦ ?_⟩
  have htail := condGuessworkTailLt_le_mul_rpow (n := n + 1) (P_XY := P_XY) (G := G n) (h := h)
    (c := pmfKLDiv2 (jointTiltedPMF P_Y W lam') P_XY) fun x y hsupp hGx ↦ ?_
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using htail
  have hH_le := hN₀ n hn (G n) (hG n) y x (condSuppLe_empirical_of_joint hsupp)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hGx)
  exact pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_le hsupp hlam'_pos rfl hH_lt (by linarith)

private lemma condGuessworkTail_div_rpow_gt
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * ((if condEntropy2 P_XY < h then
        pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0) +
      ε / 2)) / ((n + 2 : ℝ) ^ (Fintype.card β + Fintype.card α * Fintype.card β)) ≤
      condGuessworkTailGt P_XY (G n) h := by
  classical
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  obtain ⟨lam', hlam', hH_gt, hD_lt⟩ := exists_lam'_gt P_XY hPY huniq hh0 hh1 hlam hh hε
  obtain ⟨hmaxRY, Qseq, y₀, Vseq, hQ, hy₀, hV, hy_lim, hlim_CE_V, hKL_ev⟩ :=
    exists_tilted_typeClass_lower P_XY hPY hh0 hh1 hlam'
      (target := (if condEntropy2 P_XY < h then pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY
        else 0) + ε / 2) (by linarith)
  set R_Y := tiltedMarginalPMF P_Y W lam'
  obtain ⟨lam'', hlam''_gt, _, hH_near⟩ := exists_near_Ioo
    (continuousOn_condEntropy2_condTiltedPMF W R_Y) (Or.inl rfl) hlam' (lt_add_one lam')
    (by linarith : 0 < (condEntropy2 (jointTiltedPMF P_Y W lam') - h) / 2)
  have hlam''_pos := hlam'.trans hlam''_gt
  have hH''_gt : h < condEntropy2 (jointOfCondPMF R_Y (condTiltedPMF W lam'')) := by
    rw [← jointTiltedPMF_def] at hH_near; linarith [(abs_lt.mp hH_near).1]
  have hCE_lt := strictAntiOn_condCrossEntropy2_condTiltedPMF_of_unique_max
    huniq hmaxRY hlam' hlam''_pos hlam''_gt
  let V'seq : ℕ → β → PMF α :=
    fun n ↦ (exists_condType_approx (y₀ n) (condTiltedPMF W lam'')).choose
  have hV' := fun n ↦ (exists_condType_approx (y₀ n) (condTiltedPMF W lam'')).choose_spec
  have hV'supp : ∀ n, CondSuppLe (V'seq n) W (empiricalType (y₀ n)) := fun n b hb x hx ↦
    (hV' n).2.1 b hb x (condSuppLe_condTiltedPMF_self W R_Y hlam''_pos.ne' b
      (fun h0 ↦ hb ((DFunLike.congr_fun (hy₀ n) b).trans (hQ n b h0))) x hx)
  let γ : ℝ := (condEntropy2 (jointOfCondPMF R_Y (condTiltedPMF W lam'')) - h) / 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β)
    (by dsimp [γ]; linarith : 0 < γ)
  have hlim_CE_V' : Tendsto (fun n ↦ condCrossEntropy2 (V'seq n) W (Qseq n)) atTop
      (nhds (condCrossEntropy2 (condTiltedPMF W lam'') W R_Y)) := by
    simpa only [hy₀] using tendsto_condCrossEntropy2_approx W (condTiltedPMF W lam'') R_Y y₀
      V'seq hy_lim (fun n ↦ (hV' n).2.2)
  filter_upwards [(hlim_CE_V.sub hlim_CE_V').eventually (Ioi_mem_nhds (sub_pos.mpr hCE_lt)),
    (tendsto_condEntropy2_approx (condTiltedPMF W lam'') R_Y y₀ V'seq hy_lim
      (fun n ↦ (hV' n).2.2)).eventually (Ioi_mem_nhds (by dsimp [γ]; linarith : h + γ < _)),
    hKL_ev, eventually_ge_atTop N₁] with n hCE_n hH_n hKL_n hn₁
  have hCE_lt_n : condGuessTypeLt W (Qseq n) (V'seq n) (Vseq n) := by
    rw [condGuessTypeLt_iff]; linarith [Set.mem_Ioi.mp hCE_n]
  have hcard_gt : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h) <
      ((condTypeClass (V'seq n) (y₀ n)).card : ℝ) := by
    refine ((lt_div_iff₀ (by positivity)).mpr (lt_trans (mul_lt_mul_of_pos_left (by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hN₁ n hn₁)
      (Real.rpow_pos_of_pos zero_lt_two _)) ?_)).trans_le
      (card_condTypeClass_ge_div_rpow_condEntropy2 (hV' n).1)
    rw [← Real.rpow_add zero_lt_two, show ((n + 1 : ℕ) : ℝ) * h + (n + 1 : ℝ) * γ =
      ((n + 1 : ℕ) : ℝ) * (h + γ) by push_cast; ring]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr
      (mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hH_n) (by positivity))
  refine hKL_n.trans (sum_typeClass_mul_le_condGuessworkTailGt (n := n + 1) P_XY
    (Q_y := Qseq n) (V := Vseq n) (G := G n) (h := h)
    (fun _ hy ↦ condTypeClass_mass_ge_of_mem (hy₀ n) (hV n).1 (hV n).2 hy) fun y hy x hx ↦ ?_)
  have hemp : empiricalType y = empiricalType (y₀ n) := (mem_typeClass_iff.mp hy).trans (hy₀ n).symm
  have hxV := (mem_condTypeClass_iff_condEmpiricalType_eq
    ((nCondTypes_eq_of_empiricalType_eq (α := α) hemp).symm ▸ (hV n).1)).mp hx
  have h1 := card_condTypeClass_le_condGuessworkTypeLower
    ((nCondTypes_eq_of_empiricalType_eq (α := α) hemp).symm ▸ (hV' n).1) (hemp ▸ hV'supp n)
    (by rwa [mem_typeClass_iff.mp hy])
  rw [card_condTypeClass_eq_of_empiricalType_eq (V'seq n) hemp] at h1
  exact hcard_gt.trans (by exact_mod_cast h1.trans_lt (hxV ▸
    condGuessworkTypeLower_lt_of_isOptimalCondGuesswork (hG n)
      (hxV ▸ mem_typeClass_iff.mp hy ▸ (hV n).2)))

private lemma condGuessworkTail_div_rpow_lt
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n + 1 : ℝ) * ((if h < condEntropy2 P_XY then
        pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0) +
      ε / 2)) / ((n + 2 : ℝ) ^ (Fintype.card β + Fintype.card α * Fintype.card β)) ≤
      condGuessworkTailLt P_XY (G n) h := by
  classical
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  obtain ⟨lam', hlam', hH_lt, hD_lt⟩ := exists_lam'_lt P_XY hPY huniq hh0 hh1 hlam hh hε
  obtain ⟨hmaxRY, Qseq, y₀, Vseq, _, hy₀, hV, hy_lim, hlim_CE_V, hKL_ev⟩ :=
    exists_tilted_typeClass_lower P_XY hPY hh0 hh1 hlam'
      (target := (if h < condEntropy2 P_XY then pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY
        else 0) + ε / 2) (by linarith)
  set R_Y := tiltedMarginalPMF P_Y W lam'
  obtain ⟨lam'', hlam''_0, hlam''_lt, hH_near⟩ := exists_near_Ioo
    (continuousOn_condEntropy2_condTiltedPMF W R_Y) (Or.inr rfl) (half_pos hlam')
    (half_lt_self hlam') (by linarith : 0 < (h - condEntropy2 (jointTiltedPMF P_Y W lam')) / 2)
  have hlam''_pos := (half_pos hlam').trans hlam''_0
  have hH''_lt : condEntropy2 (jointOfCondPMF R_Y (condTiltedPMF W lam'')) < h := by
    rw [← jointTiltedPMF_def] at hH_near; linarith [(abs_lt.mp hH_near).2]
  have hCE_lt := strictAntiOn_condCrossEntropy2_condTiltedPMF_of_unique_max
    huniq hmaxRY hlam''_pos hlam' hlam''_lt
  have htriv : ∀ (n : ℕ) (b : β), 0 < empiricalCount (y₀ n) b → ∀ a : α,
      |((condTiltedPMF W lam'') b a).toReal - ((condTiltedPMF W lam'') b a).toReal| ≤
        (Fintype.card α : ℝ) / (empiricalCount (y₀ n) b : ℝ) := fun _ _ _ _ ↦ by
    simpa only [sub_self, abs_zero] using div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let γ : ℝ := (h - condEntropy2 (jointOfCondPMF R_Y (condTiltedPMF W lam''))) / 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_poly_lt_rpow (d := Fintype.card α * Fintype.card β)
    (by dsimp [γ]; linarith : 0 < γ)
  have hlim_CE_W'' : Tendsto (fun n ↦ condCrossEntropy2 (condTiltedPMF W lam'') W (Qseq n)) atTop
      (nhds (condCrossEntropy2 (condTiltedPMF W lam'') W R_Y)) := by
    simpa only [hy₀] using tendsto_condCrossEntropy2_approx W (condTiltedPMF W lam'') R_Y y₀
      (fun _ ↦ condTiltedPMF W lam'') hy_lim htriv
  filter_upwards [(hlim_CE_W''.sub hlim_CE_V).eventually (Ioi_mem_nhds (sub_pos.mpr hCE_lt)),
    (tendsto_condEntropy2_approx (condTiltedPMF W lam'') R_Y y₀ (fun _ ↦ condTiltedPMF W lam'')
      hy_lim htriv).eventually (Iio_mem_nhds (by dsimp [γ]; linarith : _ < h - γ)),
    hKL_ev, eventually_ge_atTop N₁] with n hCE_n hH_n hKL_n hn₁
  have hCE_le_n : condGuessTypeLe W (Qseq n) (Vseq n) (condTiltedPMF W lam'') := by
    rw [condGuessTypeLe_iff]; linarith [Set.mem_Ioi.mp hCE_n]
  refine hKL_n.trans (sum_typeClass_mul_le_condGuessworkTailLt (n := n + 1) P_XY
    (Q_y := Qseq n) (V := Vseq n) (G := G n) (h := h)
    (fun _ hy ↦ condTypeClass_mass_ge_of_mem (hy₀ n) (hV n).1 (hV n).2 hy) fun y hy x hx ↦ ?_)
  have hemp : empiricalType y = empiricalType (y₀ n) := (mem_typeClass_iff.mp hy).trans (hy₀ n).symm
  have hxV := (mem_condTypeClass_iff_condEmpiricalType_eq
    ((nCondTypes_eq_of_empiricalType_eq (α := α) hemp).symm ▸ (hV n).1)).mp hx
  have hG_le : (G n x y : ℝ) ≤ (condGuessworkTypeUpper W (Vseq n) y : ℝ) := by
    exact_mod_cast hxV ▸ le_condGuessworkTypeUpper_of_isOptimalCondGuesswork (hG n)
      (hxV ▸ mem_typeClass_iff.mp hy ▸ (hV n).2)
  have hsSup_le : sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
      {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
        condGuessTypeLe W (empiricalType y) V' (Vseq n)}) ≤
      condEntropy2 (jointOfCondPMF (empiricalType (y₀ n)) (condTiltedPMF W lam'')) := by
    rw [hemp, ← sSup_condEntropy2_condGuessTypeLe_condTiltedPMF W (empiricalType (y₀ n)) hlam''_pos]
    refine csSup_le_csSup ⟨Real.logb 2 (Fintype.card α), (by
      rintro _ ⟨V', _, rfl⟩; exact condEntropy2_le_logb_card _)⟩
      ⟨_, Vseq n, ⟨hy₀ n ▸ (hV n).2, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨V', ⟨hV'W, hV'le⟩, rfl⟩
    exact ⟨V', ⟨hV'W, (condGuessTypeLe_iff ..).mpr (((condGuessTypeLe_iff ..).mp hV'le).trans
      ((condGuessTypeLe_iff ..).mp (hy₀ n ▸ hCE_le_n)))⟩, rfl⟩
  have hpoly : (((n + 1 : ℕ) + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) ≤
      (2 : ℝ) ^ ((n + 1 : ℝ) * γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using (hN₁ n hn₁).le
  have hpow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * condEntropy2 (jointOfCondPMF (empiricalType (y₀ n))
      (condTiltedPMF W lam''))) < (2 : ℝ) ^ ((n + 1 : ℝ) * (h - γ)) := by
    push_cast; exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr
      (mul_lt_mul_of_pos_left (Set.mem_Iio.mp hH_n) (by positivity))
  refine (hG_le.trans ((condGuessworkTypeUpper_le_mul_rpow_sSup W (Vseq n) y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hsSup_le (Nat.cast_nonneg _))) (by positivity)))).trans_lt ?_
  refine (mul_lt_mul' hpoly hpow (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq ?_
  rw [← Real.rpow_add zero_lt_two]; push_cast; ring_nf

end TailAsymptotics

private lemma tendsto_neg_inv_logb_of_sandwich {p : ℕ → ℝ} {L : ℝ} {d₁ d₂ : ℕ} (hle1 : ∀ n, p n ≤ 1)
    (hlow : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n + 1 : ℝ) * (L + ε / 2)) / ((n + 2 : ℝ) ^ d₁) ≤ p n)
    (hup : ∀ ε > 0, L = 0 ∨ ∃ c : ℝ, L - ε / 2 < c ∧ ∀ᶠ n : ℕ in atTop,
      p n ≤ ((n + 2 : ℝ) ^ d₂) * (2 : ℝ) ^ (-(n + 1 : ℝ) * c)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (p n)) atTop (nhds L) := by
  refine tendsto_of_eventually_Icc fun ε hε ↦ ?_
  have hpos := eventually_pos_of_div_rpow_le (hlow ε hε)
  have hub := eventually_neg_div_logb_le_of_div_rpow_le (hlow ε hε) (half_pos hε)
  have hrw : ∀ n : ℕ, -(1 / (n + 1 : ℝ)) * Real.logb 2 (p n) = -Real.logb 2 (p n) / (n + 1 : ℝ) :=
    fun n ↦ by ring
  rcases hup ε hε with rfl | ⟨c, _, hbound⟩
  · filter_upwards [hpos, hub] with n hpn hn2
    have h0 := neg_div_logb_nonneg_of_pos_of_le_one hpn (hle1 n) (by positivity : (0 : ℝ) ≤ n + 1)
    rw [hrw n]; exact ⟨by linarith, by linarith⟩
  · filter_upwards [eventually_le_neg_div_logb_of_le_mul_rpow hpos hbound (half_pos hε), hub]
      with n hn1 hn2; rw [hrw n]; exact ⟨by linarith, by linarith⟩

end PrivateHelpers

/-! ### 2. Theorem 2: Conditional Guesswork Tail Exponents -/

section Theorem2
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
  (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
include hPY huniq

/-- **Theorem 2 (Upper tail)**: asymptotic exponent of $\Pr\{G > 2^{n h}\}$. -/
theorem thm2_condGuesswork_gt_tendsto {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY)) (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailGt P_XY (G n) h))
      atTop (nhds (if condEntropy2 P_XY < h then pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd)
        (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  tendsto_neg_inv_logb_of_sandwich (d₁ := Fintype.card β + Fintype.card α * Fintype.card β)
    (d₂ := Fintype.card α * Fintype.card β) (fun n ↦ condGuessworkTailGt_le_one P_XY (G n) h)
    (fun _ hε ↦ condGuessworkTail_div_rpow_gt P_XY hPY huniq hh0 hh1 hlam hh G hG hε) fun _ hε ↦ by
      by_cases hgt : condEntropy2 P_XY < h
      · simp only [hgt, ↓reduceIte]
        exact Or.inr (condGuessworkTail_mul_rpow_gt P_XY hPY huniq hh0 hh1 hlam hh hgt G hG hε)
      · exact Or.inl (by simp [hgt])

/-- **Theorem 2 (Lower tail)**: asymptotic exponent of $\Pr\{G < 2^{n h}\}$. -/
theorem thm2_condGuesswork_lt_tendsto {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY)) (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailLt P_XY (G n) h))
      atTop (nhds (if h < condEntropy2 P_XY then pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd)
        (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  tendsto_neg_inv_logb_of_sandwich (d₁ := Fintype.card β + Fintype.card α * Fintype.card β)
    (d₂ := Fintype.card α * Fintype.card β) (fun n ↦ condGuessworkTailLt_le_one P_XY (G n) h)
    (fun _ hε ↦ condGuessworkTail_div_rpow_lt P_XY hPY huniq hh0 hh1 hlam hh G hG hε) fun _ hε ↦ by
      by_cases hlt : h < condEntropy2 P_XY
      · simp only [hlt, ↓reduceIte]
        exact Or.inr (condGuessworkTail_mul_rpow_lt P_XY hPY huniq hh0 hh1 hlam hh hlt G hG hε)
      · exact Or.inl (by simp [hlt])

/-- **Theorem 2 (Upper tail, `∃!` tilting parameter)**. -/
theorem thm2_condGuesswork_gt_existsUnique_tendsto {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd)
      (condXGivenYPMF P_XY) lam) = h ∧ Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailGt P_XY (G n) h)) atTop (nhds (if condEntropy2 P_XY < h then
          pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  let ⟨lam, ⟨hlam, hh⟩, hu⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh0 hh1
  ⟨lam, ⟨hlam, hh, thm2_condGuesswork_gt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG⟩,
    fun _ ⟨h1, h2, _⟩ ↦ hu _ ⟨h1, h2⟩⟩

/-- **Theorem 2 (Lower tail, `∃!` tilting parameter)**. -/
theorem thm2_condGuesswork_lt_existsUnique_tendsto {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd)
      (condXGivenYPMF P_XY) lam) = h ∧ Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailLt P_XY (G n) h)) atTop (nhds (if h < condEntropy2 P_XY then
          pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  let ⟨lam, ⟨hlam, hh⟩, hu⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh0 hh1
  ⟨lam, ⟨hlam, hh, thm2_condGuesswork_lt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG⟩,
    fun _ ⟨h1, h2, _⟩ ↦ hu _ ⟨h1, h2⟩⟩

/-- **Theorem 2 (Upper tail, variational exponent form `condGuessworkExpGt`)**. -/
theorem thm2_condGuesswork_gt_tendsto_exp {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailGt P_XY (G n) h))
      atTop (nhds (condGuessworkExpGt P_XY h)) :=
  let ⟨_, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh0 hh1
  (condGuessworkExpGt_eq P_XY hlam hh).symm ▸
    thm2_condGuesswork_gt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG

/-- **Theorem 2 (Lower tail, variational exponent form `condGuessworkExpLt`)**. -/
theorem thm2_condGuesswork_lt_tendsto_exp {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailLt P_XY (G n) h))
      atTop (nhds (condGuessworkExpLt P_XY h)) :=
  let ⟨_, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh0 hh1
  (condGuessworkExpLt_eq P_XY hlam hh).symm ▸
    thm2_condGuesswork_lt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG

end Theorem2

/-! ### 3. Remarks 2 and 3: Symmetric Channels and Two-Stage Marginal Decomposition -/

section Remarks2And3
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

private lemma pmfKLDiv2_jointTilted_sym (P_XY : PMF (α × β)) {lam : ℝ} (hlam : 0 < lam)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (condXGivenYPMF P_XY y₁) lam =
      tiltPartitionPMF (condXGivenYPMF P_XY y₂) lam) :
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY =
      condKLDiv2 (condTiltedPMF (condXGivenYPMF P_XY) lam) (condXGivenYPMF P_XY)
        (P_XY.map Prod.snd) := by
  simpa only [jointOfCondPMF_snd_condXGivenYPMF] using
    pmfKLDiv2_jointTiltedPMF_eq_condKLDiv2_of_const_tiltPartition
      (P_XY.map Prod.snd) (condXGivenYPMF P_XY) hlam.ne' hsym

section Remarks2And3FullY
variable [Nonempty β] (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
  (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
include hPY huniq

/-- **Remark 2 (Upper tail, symmetric channel)**: constant $Z_\lambda(y)$ gives
$Q_{Y,\lambda} = P_Y$. -/
theorem remark2_condGuesswork_gt_tendsto_of_const_tiltPartition {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY)) (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (condXGivenYPMF P_XY y₁) lam =
      tiltPartitionPMF (condXGivenYPMF P_XY y₂) lam)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam = P_XY.map Prod.snd ∧
      singleCondGuessworkExpGt (condXGivenYPMF P_XY) (P_XY.map Prod.snd) h =
        (if condEntropy2 P_XY < h then condKLDiv2 (condTiltedPMF (condXGivenYPMF P_XY) lam)
          (condXGivenYPMF P_XY) (P_XY.map Prod.snd) else 0) ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailGt P_XY (G n) h))
        atTop (nhds (if condEntropy2 P_XY < h then condKLDiv2
          (condTiltedPMF (condXGivenYPMF P_XY) lam) (condXGivenYPMF P_XY) (P_XY.map Prod.snd)
          else 0)) := by
  have hkl := pmfKLDiv2_jointTilted_sym P_XY hlam hsym
  refine ⟨tiltedMarginalPMF_eq_self_of_const_tiltPartition (P_Y := P_XY.map Prod.snd) hsym, ?_,
    by simpa only [hkl] using thm2_condGuesswork_gt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG⟩
  rw [← condGuessworkExpGt_eq_singleCondGuessworkExpGt_of_const_tiltPartition P_XY hlam hsym hh,
    condGuessworkExpGt_eq P_XY hlam hh, hkl]

/-- **Remark 2 (Lower tail, symmetric channel)**: constant $Z_\lambda(y)$ gives
$Q_{Y,\lambda} = P_Y$. -/
theorem remark2_condGuesswork_lt_tendsto_of_const_tiltPartition {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY)) (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (condXGivenYPMF P_XY y₁) lam =
      tiltPartitionPMF (condXGivenYPMF P_XY y₂) lam)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam = P_XY.map Prod.snd ∧
      singleCondGuessworkExpLt (condXGivenYPMF P_XY) (P_XY.map Prod.snd) h =
        (if h < condEntropy2 P_XY then condKLDiv2 (condTiltedPMF (condXGivenYPMF P_XY) lam)
          (condXGivenYPMF P_XY) (P_XY.map Prod.snd) else 0) ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailLt P_XY (G n) h))
        atTop (nhds (if h < condEntropy2 P_XY then condKLDiv2
          (condTiltedPMF (condXGivenYPMF P_XY) lam) (condXGivenYPMF P_XY) (P_XY.map Prod.snd)
          else 0)) := by
  have hkl := pmfKLDiv2_jointTilted_sym P_XY hlam hsym
  refine ⟨tiltedMarginalPMF_eq_self_of_const_tiltPartition (P_Y := P_XY.map Prod.snd) hsym, ?_,
    by simpa only [hkl] using thm2_condGuesswork_lt_tendsto P_XY hPY huniq hh0 hh1 hlam hh G hG⟩
  rw [← condGuessworkExpLt_eq_singleCondGuessworkExpLt_of_const_tiltPartition P_XY hlam hsym hh,
    condGuessworkExpLt_eq P_XY hlam hh, hkl]

/-- **Remark 3 (Two-stage upper-tail infimum)**: marginal form of $e_{X \mid Y}^{>}(h)$. -/
theorem remark3_condGuessworkExpGt_eq_sInf {h lam : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxFiberLogSupportCard (condXGivenYPMF P_XY)) (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpGt P_XY h = sInf {r : ℝ | ∃ Q_Y : PMF β, SuppLe Q_Y (P_XY.map Prod.snd) ∧
      h < maxCondEntropy2 (condXGivenYPMF P_XY) Q_Y ∧ r = pmfKLDiv2 Q_Y (P_XY.map Prod.snd) +
        singleCondGuessworkExpGt (condXGivenYPMF P_XY) Q_Y h} := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  set Q_lam := tiltedMarginalPMF P_Y W lam
  have hQ_supp : SuppLe Q_lam P_Y :=
    fun _ hy ↦ (tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam _).mpr hy
  have hQ_dom : h < maxCondEntropy2 W Q_lam := by
    refine (lt_of_eq_of_lt hh.symm ?_).trans_le (condEntropy2_le_maxCondEntropy2_of_condSuppLe
      (condSuppLe_condTiltedPMF_self W Q_lam (half_pos hlam).ne'))
    rw [jointTiltedPMF_def]; exact strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq
      (maxCondEntropy2_pos_of_fullSupport (tiltedMarginalPMF_apply_ne_zero hPY W lam)
        (hh0.trans hh1)) (half_pos hlam) hlam (half_lt_self hlam)
  have hbdd : BddBelow {r : ℝ | ∃ Q_Y : PMF β, SuppLe Q_Y P_Y ∧ h < maxCondEntropy2 W Q_Y ∧
      r = pmfKLDiv2 Q_Y P_Y + singleCondGuessworkExpGt W Q_Y h} :=
    ⟨condGuessworkExpGt P_XY h, fun _ ⟨_, hQ, hdom, hr⟩ ↦
      hr ▸ condGuessworkExpGt_le_pmfKLDiv2_add_singleCondGuessworkExpGt hQ hdom⟩
  refine le_antisymm (le_csInf ⟨_, Q_lam, hQ_supp, hQ_dom, rfl⟩ fun _ ⟨_, hQ, hdom, hr⟩ ↦
    hr ▸ condGuessworkExpGt_le_pmfKLDiv2_add_singleCondGuessworkExpGt hQ hdom) ?_
  by_cases hle : condEntropy2 P_XY ≤ h
  · rw [condGuessworkExpGt_eq_pmfKLDiv2_add_singleCondGuessworkExpGt_tiltedMarginalPMF
      P_XY hlam hh hle]
    exact csInf_le hbdd ⟨Q_lam, hQ_supp, hQ_dom, rfl⟩
  · have hlt : h < condEntropy2 P_XY := not_le.mp hle
    have hPY_dom : h < maxCondEntropy2 W P_Y := hlt.trans_le (by
      rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY]
      exact condEntropy2_le_maxCondEntropy2_of_condSuppLe (CondSuppLe_refl W P_Y))
    obtain ⟨lamP, ⟨hlamP, hhP⟩, _⟩ :=
      existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hPY_dom
    have hzero : pmfKLDiv2 P_Y P_Y + singleCondGuessworkExpGt W P_Y h =
        condGuessworkExpGt P_XY h := by
      rw [pmfKLDiv2_self, zero_add, singleCondGuessworkExpGt_eq W P_Y hlamP hhP,
        condGuessworkExpGt_eq P_XY hlam hh, jointOfCondPMF_snd_condXGivenYPMF]
      simp [not_lt.mpr hlt.le]
    exact hzero ▸ csInf_le hbdd ⟨P_Y, SuppLe_refl P_Y, hPY_dom, rfl⟩

end Remarks2And3FullY

/-- **Remark 3 (Two-stage lower-tail infimum)**: marginal form of $e_{X \mid Y}^{<}(h)$. -/
theorem remark3_condGuessworkExpLt_eq_sInf (P_XY : PMF (α × β))
    (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
    {h lam : ℝ} (hh0 : 0 < h) (hlam : 0 < lam) (hh : condEntropy2
      (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpLt P_XY h = sInf {r : ℝ | ∃ Q_Y : PMF β, SuppLe Q_Y (P_XY.map Prod.snd) ∧
      r = pmfKLDiv2 Q_Y (P_XY.map Prod.snd) +
        singleCondGuessworkExpLt (condXGivenYPMF P_XY) Q_Y h} := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  have hle_all : ∀ Q_Y : PMF β, SuppLe Q_Y P_Y →
      condGuessworkExpLt P_XY h ≤ pmfKLDiv2 Q_Y P_Y + singleCondGuessworkExpLt W Q_Y h := by
    intro Q_Y hQ; by_cases hdom : h < maxCondEntropy2 W Q_Y
    · obtain ⟨lamQ, ⟨hlamQ, hhQ⟩, _⟩ :=
        existsUnique_pos_condEntropy2_condTiltedPMF_eq huniq hh0 hdom
      exact condGuessworkExpLt_le_pmfKLDiv2_add_singleCondGuessworkExpLt hlam hh hQ hlamQ hhQ
    · have hsingle0 : 0 ≤ singleCondGuessworkExpLt W Q_Y h := singleCondGuessworkExpLt_def W Q_Y h ▸
        Real.sInf_nonneg fun _ ⟨_, hVW, _, hr⟩ ↦ hr ▸ condKLDiv2_nonneg_of_support hVW
      have hrelax : condGuessworkExpLt P_XY h ≤ pmfKLDiv2 (jointOfCondPMF Q_Y W) P_XY := by
        rw [condGuessworkExpLt_eq_condRelaxedExpLt P_XY hlam hh, condRelaxedExpLt_def]
        exact csInf_le ⟨0, fun _ ⟨_, hRP, _, hr⟩ ↦ hr ▸ pmfKLDiv2_nonneg_of_support hRP⟩
          ⟨jointOfCondPMF Q_Y W, (jointOfCondPMF_snd_condXGivenYPMF P_XY).symm ▸
            suppLe_jointOfCondPMF_iff.mpr ⟨hQ, CondSuppLe_refl W Q_Y⟩,
          (condEntropy2_le_maxCondEntropy2_of_condSuppLe (CondSuppLe_refl W Q_Y)).trans
            (not_lt.mp hdom), rfl⟩
      have hkl : pmfKLDiv2 (jointOfCondPMF Q_Y W) P_XY = pmfKLDiv2 Q_Y P_Y := by
        conv_lhs => rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY]
        rw [pmfKLDiv2_jointOfCondPMF_of_support hQ (CondSuppLe_refl W Q_Y), condKLDiv2_self,
          add_zero]
      linarith
  have hbdd : BddBelow {r : ℝ | ∃ Q_Y : PMF β, SuppLe Q_Y P_Y ∧
      r = pmfKLDiv2 Q_Y P_Y + singleCondGuessworkExpLt W Q_Y h} :=
    ⟨condGuessworkExpLt P_XY h, fun _ ⟨Q_Y, hQ, hr⟩ ↦ hr ▸ hle_all Q_Y hQ⟩
  refine le_antisymm (le_csInf ⟨_, P_Y, SuppLe_refl P_Y, rfl⟩ fun _ ⟨Q_Y, hQ, hr⟩ ↦
    hr ▸ hle_all Q_Y hQ) ?_
  by_cases hle : h ≤ condEntropy2 P_XY
  · rw [condGuessworkExpLt_eq_pmfKLDiv2_add_singleCondGuessworkExpLt_tiltedMarginalPMF
      P_XY hlam hh hle]
    exact csInf_le hbdd ⟨tiltedMarginalPMF P_Y W lam,
      fun _ hy ↦ (tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam _).mpr hy, rfl⟩
  · have hgt : condEntropy2 P_XY < h := not_le.mp hle
    have hsingle0 : singleCondGuessworkExpLt W P_Y h = 0 := singleCondGuessworkExpLt_def W P_Y h ▸
      le_antisymm (csInf_le ⟨0, fun _ ⟨_, hVW, _, hr⟩ ↦ hr ▸ condKLDiv2_nonneg_of_support hVW⟩
        ⟨W, CondSuppLe_refl W P_Y, by rw [sSup_condEntropy2_condGuessTypeLe_self,
          jointOfCondPMF_snd_condXGivenYPMF]; exact hgt.le, (condKLDiv2_self W P_Y).symm⟩)
        (Real.sInf_nonneg fun _ ⟨_, hVW, _, hr⟩ ↦ hr ▸ condKLDiv2_nonneg_of_support hVW)
    have hzero : pmfKLDiv2 P_Y P_Y + singleCondGuessworkExpLt W P_Y h =
        condGuessworkExpLt P_XY h := by
      rw [pmfKLDiv2_self, hsingle0, add_zero, condGuessworkExpLt_eq P_XY hlam hh]
      simp [not_lt.mpr hgt.le]
    exact hzero ▸ csInf_le hbdd ⟨P_Y, SuppLe_refl P_Y, rfl⟩

end Remarks2And3

/-! ### 4. Remark 4: Phase Transition and Expected Normalized Log-Guesswork -/

section Remark4

/-- Expected normalized base-2 log conditional guesswork. -/
def expectedNormLogCondGuesswork {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (P_XY : PMF (α × β)) (G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ) : ℝ :=
  (1 / (n + 1 : ℝ)) * ∑ z : Fin (n + 1) → α × β, (PMF.pi (fun _ : Fin (n + 1) ↦ P_XY) z).toReal *
    Real.logb 2 (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ)

/-- Definitional unfolding of `expectedNormLogCondGuesswork`. -/
lemma expectedNormLogCondGuesswork_def {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (P_XY : PMF (α × β)) (G : (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ) :
    expectedNormLogCondGuesswork n P_XY G = (1 / (n + 1 : ℝ)) * ∑ z : Fin (n + 1) → α × β,
      (PMF.pi (fun _ : Fin (n + 1) ↦ P_XY) z).toReal *
        Real.logb 2 (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) := by rfl

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
  (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
include hPY huniq

/-- **Remark 4 (Lower-tail vanishing)**: for $h < H(X \mid Y)$, $\Pr\{G < 2^{n h}\} \to 0$. -/
theorem remark4_condGuessworkTailLt_tendsto_zero {h : ℝ} (hlt : h < condEntropy2 P_XY)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ condGuessworkTailLt P_XY (G n) h) atTop (nhds 0) := by
  by_cases hh0 : 0 < h
  · have hmax := hlt.trans_le (condEntropy2_le_maxFiberLogSupportCard P_XY)
    obtain ⟨lam, ⟨hlam, hh⟩, _⟩ :=
      existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh0 hmax
    have hD := pmfKLDiv2_jointTiltedPMF_pos_of_ne hlam hh hlt.ne
    obtain ⟨c, hc, hup⟩ := condGuessworkTail_mul_rpow_lt P_XY hPY huniq hh0 hmax hlam hh hlt G hG hD
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_poly_mul_rpow_neg_zero (by linarith : 0 < c))
      (Eventually.of_forall fun n ↦ condGuessworkTailLt_nonneg P_XY (G n) h) hup
  · have hzero : ∀ n : ℕ, condGuessworkTailLt P_XY (G n) h = 0 := fun n ↦ by
      classical
      rw [condGuessworkTailLt_def]; refine Finset.sum_eq_zero fun z hz ↦ ?_
      have h1 : (1 : ℝ) ≤ (G n (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) := by
        exact_mod_cast (condGuesswork_bounds (hG n) z).1
      linarith [(Finset.mem_filter.mp hz).2, Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n + 1)) (not_lt.mp hh0))]
    simp only [hzero, tendsto_const_nhds]

/-- **Remark 4 (Upper-tail vanishing)**: for $H(X \mid Y) < h$, $\Pr\{G > 2^{n h}\} \to 0$. -/
theorem remark4_condGuessworkTailGt_tendsto_zero {h : ℝ} (hgt : condEntropy2 P_XY < h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ condGuessworkTailGt P_XY (G n) h) atTop (nhds 0) := by
  by_cases hmax0 : 0 < maxFiberLogSupportCard (condXGivenYPMF P_XY)
  · let h' : ℝ := (condEntropy2 P_XY + min h (maxFiberLogSupportCard (condXGivenYPMF P_XY))) / 2
    have hltM := condEntropy2_lt_maxFiberLogSupportCard_of_pos hPY huniq hmax0
    have hh'_gt : condEntropy2 P_XY < h' := by dsimp [h']; linarith [lt_min hgt hltM]
    have hh'_pos : 0 < h' := (condEntropy2_nonneg P_XY).trans_lt hh'_gt
    have hh'_max : h' < maxFiberLogSupportCard (condXGivenYPMF P_XY) := by
      dsimp [h']; linarith [min_le_right h (maxFiberLogSupportCard (condXGivenYPMF P_XY)), hltM]
    obtain ⟨lam, ⟨hlam, hh⟩, _⟩ :=
      existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq hh'_pos hh'_max
    have hD := pmfKLDiv2_jointTiltedPMF_pos_of_ne hlam hh hh'_gt.ne'
    obtain ⟨c, hc, hup⟩ :=
      condGuessworkTail_mul_rpow_gt P_XY hPY huniq hh'_pos hh'_max hlam hh hh'_gt G hG hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_poly_mul_rpow_neg_zero (d := Fintype.card α * Fintype.card β)
        (by linarith : 0 < c))
      (Eventually.of_forall fun n ↦ condGuessworkTailGt_nonneg P_XY (G n) h)
      (hup.mono fun n hn ↦ ?_)
    classical
    rw [condGuessworkTailGt_def]
    rw [condGuessworkTailGt_def] at hn
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
        (by dsimp [h']; linarith [min_le_left h (maxFiberLogSupportCard (condXGivenYPMF P_XY))])
        (Nat.cast_nonneg _))).trans_lt (Finset.mem_filter.mp hz).2⟩)
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans hn
  · have hmax_eq : maxFiberLogSupportCard (condXGivenYPMF P_XY) = 0 :=
      le_antisymm (not_lt.mp hmax0)
        ((condEntropy2_nonneg P_XY).trans (condEntropy2_le_maxFiberLogSupportCard _))
    have hzero : ∀ n : ℕ, condGuessworkTailGt P_XY (G n) h = 0 := fun n ↦ by
      classical
      rw [condGuessworkTailGt_def]; refine Finset.sum_eq_zero fun z hz ↦ ?_
      by_cases hpz : PMF.pi (fun _ : Fin (n + 1) ↦ P_XY) z = 0
      · simp [hpz]
      · exfalso
        have hG1 := eq_one_of_maxFiberLogSupportCard_eq_zero hmax_eq (hG n) hpz
        have hpow1 : (1 : ℝ) < (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h) := Real.one_lt_rpow one_lt_two
          (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) ((condEntropy2_nonneg P_XY).trans_lt hgt))
        have hltz := (Finset.mem_filter.mp hz).2; rw [hG1, Nat.cast_one] at hltz; linarith
    simp only [hzero, tendsto_const_nhds]

/-- **Remark 4 (Lower-tail convergence to $1$)**: for $H(X \mid Y) < h$,
$\Pr\{G < 2^{n h}\} \to 1$. -/
theorem remark4_condGuessworkTailLt_tendsto_one {h : ℝ} (hgt : condEntropy2 P_XY < h)
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ condGuessworkTailLt P_XY (G n) h) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - condGuessworkTailGt P_XY (G n) ((condEntropy2 P_XY + h) / 2))
      atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (remark4_condGuessworkTailGt_tendsto_zero P_XY hPY huniq (by linarith) G hG)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ condGuessworkTailLt_le_one P_XY (G n) h)
  classical
  let g := fun z : Fin (n + 1) → α × β ↦ (G n (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ)
  rw [condGuessworkTailGt_def, condGuessworkTailLt_def, sub_le_iff_le_add,
    ← (PMF.pi (fun _ : Fin (n + 1) ↦ P_XY)).sum_toReal_eq_one,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z ↦ g z < (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h))]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ z, ((Real.rpow_lt_rpow_left_iff one_lt_two).mpr (mul_lt_mul_of_pos_left
      (by linarith) (by positivity))).trans_le (not_lt.mp (Finset.mem_filter.mp hz).2)⟩)
    fun _ _ _ ↦ ENNReal.toReal_nonneg) _

/-- **Remark 4 (Expected normalized log-guesswork)**:
$\frac{1}{n + 1} \mathbb{E}[\log_2 G(\boldsymbol{X} \mid \boldsymbol{Y})] \to H(X \mid Y)$. -/
theorem remark4_expectedNormLogCondGuesswork_tendsto
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    Tendsto (fun n : ℕ ↦ expectedNormLogCondGuesswork n P_XY (G n))
      atTop (nhds (condEntropy2 P_XY)) := by
  refine tendsto_of_eventually_Icc fun ε hε ↦ ?_
  set H := condEntropy2 P_XY
  let g (n : ℕ) (z : Fin (n + 1) → α × β) : ℝ := (G n (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ)
  let w (n : ℕ) (z : Fin (n + 1) → α × β) : ℝ := (PMF.pi (fun _ : Fin (n + 1) ↦ P_XY) z).toReal
  have hG1 : ∀ n z, (1 : ℝ) ≤ g n z := fun n z ↦ by
    dsimp [g]; exact_mod_cast (condGuesswork_bounds (hG n) z).1
  have hG_b : ∀ n z, 0 ≤ Real.logb 2 (g n z) ∧
      Real.logb 2 (g n z) ≤ (n + 1 : ℝ) * Real.logb 2 (Fintype.card α) := fun n z ↦
    ⟨Real.logb_nonneg one_lt_two (hG1 n z), (Real.logb_le_logb_of_le one_lt_two
      (zero_lt_one.trans_le (hG1 n z))
      (show g n z ≤ (Fintype.card α : ℝ) ^ (n + 1) by
        dsimp [g]; exact_mod_cast (condGuesswork_bounds (hG n) z).2)).trans_eq
      (by rw [Real.logb_pow]; push_cast; ring)⟩
  have hupper : ∀ᶠ n : ℕ in atTop, expectedNormLogCondGuesswork n P_XY (G n) ≤ H + ε := by
    have hgt_lim := (remark4_condGuessworkTailGt_tendsto_zero P_XY hPY huniq
      (by linarith : H < H + ε / 2) G hG).mul_const (Real.logb 2 (Fintype.card α))
    rw [zero_mul] at hgt_lim
    filter_upwards [hgt_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
    classical
    let Q := fun z : Fin (n + 1) → α × β ↦ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (H + ε / 2)) < g n z
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hS1 : ∑ z ∈ Finset.univ.filter Q, w n z * Real.logb 2 (g n z) ≤ (n + 1 : ℝ) * (ε / 2) :=
      calc ∑ z ∈ Finset.univ.filter Q, w n z * Real.logb 2 (g n z)
          ≤ ∑ z ∈ Finset.univ.filter Q, w n z * ((n + 1 : ℝ) * Real.logb 2 (Fintype.card α)) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hG_b n z).2 ENNReal.toReal_nonneg
        _ = (n + 1 : ℝ) * (condGuessworkTailGt P_XY (G n) (H + ε / 2) *
              Real.logb 2 (Fintype.card α)) := by
            rw [condGuessworkTailGt_def, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ (n + 1 : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_left (Set.mem_Iio.mp hn).le hpos.le
    have hHE : 0 ≤ (n + 1 : ℝ) * (H + ε / 2) :=
      mul_nonneg hpos.le (add_nonneg (condEntropy2_nonneg P_XY) (half_pos hε).le)
    have hS2 : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ Q z), w n z * Real.logb 2 (g n z) ≤
        (n + 1 : ℝ) * (H + ε / 2) := by
      have hterm : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ Q z), w n z * Real.logb 2 (g n z) ≤
          ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ Q z), w n z * ((n + 1 : ℝ) * (H + ε / 2)) :=
        Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (by
          have hl := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (hG1 n z))
            (not_lt.mp (Finset.mem_filter.mp hz).2)
          rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hl; push_cast at hl; exact hl)
          ENNReal.toReal_nonneg
      calc ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ Q z), w n z * Real.logb 2 (g n z)
          ≤ ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ Q z), w n z * ((n + 1 : ℝ) * (H + ε / 2)) := hterm
        _ ≤ (∑ z : Fin (n + 1) → α × β, w n z) * ((n + 1 : ℝ) * (H + ε / 2)) :=
            (Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg) hHE)
        _ = (n + 1 : ℝ) * (H + ε / 2) := by
            rw [(PMF.pi (fun _ : Fin (n + 1) ↦ P_XY)).sum_toReal_eq_one, one_mul]
    rw [expectedNormLogCondGuesswork_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
    calc (1 / (n + 1 : ℝ)) * _ ≤ (1 / (n + 1 : ℝ)) * ((n + 1 : ℝ) * (H + ε)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = H + ε := by field_simp [hpos.ne']
  have hlower : ∀ᶠ n : ℕ in atTop, H - ε ≤ expectedNormLogCondGuesswork n P_XY (G n) := by
    rcases eq_or_lt_of_le (condEntropy2_nonneg P_XY) with hH0 | hHpos
    · exact Eventually.of_forall fun n ↦ by
        have h0 : 0 ≤ expectedNormLogCondGuesswork n P_XY (G n) := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hG_b n z).1)
        linarith
    · let h_lo : ℝ := max (H / 2) (H - ε / 2)
      have hlt_lim : Tendsto (fun n : ℕ ↦ h_lo * (1 - condGuessworkTailLt P_XY (G n) h_lo))
          atTop (nhds h_lo) := by simpa only [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (remark4_condGuessworkTailLt_tendsto_zero
          P_XY hPY huniq (max_lt (half_lt_self hHpos) (by linarith)) G hG)).const_mul h_lo
      filter_upwards [hlt_lim.eventually (Ioi_mem_nhds
        (by linarith [le_max_right (H / 2) (H - ε / 2)] : H - ε < h_lo))] with n hn
      classical
      let P := fun z : Fin (n + 1) → α × β ↦ g n z < (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * h_lo)
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hcomp : 1 - condGuessworkTailLt P_XY (G n) h_lo =
          ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ P z), w n z := by
        rw [condGuessworkTailLt_def, ← (PMF.pi (fun _ : Fin (n + 1) ↦ P_XY)).sum_toReal_eq_one]
        linarith [Finset.sum_filter_add_sum_filter_not Finset.univ P (w n)]
      have hsum : (n + 1 : ℝ) * (h_lo * (1 - condGuessworkTailLt P_XY (G n) h_lo)) ≤
          ∑ z : Fin (n + 1) → α × β, w n z * Real.logb 2 (g n z) := by
        rw [hcomp, Finset.mul_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun z hz ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun z ↦
          mul_nonneg ENNReal.toReal_nonneg (hG_b n z).1)
        have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
          (not_lt.mp (Finset.mem_filter.mp hz).2)
        rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog; push_cast at hlog
        exact (mul_le_mul_of_nonneg_left hlog ENNReal.toReal_nonneg).trans_eq' (by ring)
      calc H - ε ≤ h_lo * (1 - condGuessworkTailLt P_XY (G n) h_lo) := (Set.mem_Ioi.mp hn).le
        _ = (1 / (n + 1 : ℝ)) * ((n + 1 : ℝ) * (h_lo *
              (1 - condGuessworkTailLt P_XY (G n) h_lo))) := by field_simp [hpos.ne']
        _ ≤ expectedNormLogCondGuesswork n P_XY (G n) := by
          rw [expectedNormLogCondGuesswork_def]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
  filter_upwards [hlower, hupper] with n h1 h2; exact ⟨h1, h2⟩

end Remark4

/-! ### 5. Non-Vacuity Witness (Non-Full Joint Support) -/

section NonVacuity

/-- Joint non-vacuity witness on `Bool × Bool` with non-full joint support
(`P_XY (false, false) = 0`), satisfying every hypothesis of Theorem 2 (`h = 1/4`). -/
theorem thm2_nonvacuous_witness :
    ∃ (P_XY : PMF (Bool × Bool)) (h lam : ℝ)
      (G : ∀ n : ℕ, (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℕ),
      P_XY (false, false) = 0 ∧ (∀ y : Bool, P_XY.map Prod.snd y ≠ 0) ∧
      (∀ y : Bool, ∃ x₀ : Bool, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀) ∧
      0 < h ∧ h < maxFiberLogSupportCard (condXGivenYPMF P_XY) ∧ 0 < lam ∧
      condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h ∧
      (∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) := by
  let P_Y : PMF Bool := PMF.uniformFintype Bool
  let W : Bool → PMF Bool := fun y ↦ if y then PMF.ofFintype (fun x : Bool ↦
    if x then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4)) (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) else PMF.pure true
  let P_XY : PMF (Bool × Bool) := jointOfCondPMF P_Y W
  have hPY_ne : ∀ y : Bool, P_Y y ≠ 0 := fun y ↦ by simp [P_Y]
  have hPY : ∀ y : Bool, P_XY.map Prod.snd y ≠ 0 := by
    simpa only [P_XY, map_snd_jointOfCondPMF] using hPY_ne
  have hcond : ∀ y : Bool, condXGivenYPMF P_XY y = W y :=
    fun y ↦ condXGivenYPMF_jointOfCondPMF W (hPY_ne y)
  have huniq : ∀ y : Bool, ∃ x₀ : Bool, ∀ x ≠ x₀,
      condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀ := fun y ↦ ⟨true, fun x hx ↦ by
    have hxf : x = false := by cases x <;> simp_all
    subst hxf; rw [hcond y]; cases y with
    | false => change PMF.pure true false < PMF.pure true true; simp
    | true => change ENNReal.ofReal (1 / 4) < ENNReal.ofReal (3 / 4)
              exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩
  have hmax : maxFiberLogSupportCard (condXGivenYPMF P_XY) = 1 := by
    classical
    have ht : pmfSupportCard (condXGivenYPMF P_XY true) = 2 := by
      rw [hcond true, pmfSupportCard_eq_card (fun x ↦ by
        cases x <;> change ENNReal.ofReal _ ≠ 0 <;> simp), Fintype.card_bool]
    have hf : pmfSupportCard (condXGivenYPMF P_XY false) = 1 := by
      rw [hcond false, pmfSupportCard_def, show Finset.univ.filter (fun x : Bool ↦ W false x ≠ 0)
        = {true} from by ext x; cases x <;> simp [W], Finset.card_singleton]
    rw [maxFiberLogSupportCard_def]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by
      cases y <;> [rw [hf]; rw [ht]] <;> norm_num [Real.logb_self_eq_one])
      ((Finset.le_sup' (f := fun y : Bool ↦ Real.logb 2 (pmfSupportCard (condXGivenYPMF P_XY y)))
        (Finset.mem_univ true)).trans_eq' (by rw [ht]; norm_num [Real.logb_self_eq_one]))
  obtain ⟨lam, ⟨hlam, hh⟩, _⟩ := existsUnique_pos_condEntropy2_jointTiltedPMF_eq hPY huniq
    (h := 1 / 4) (by norm_num) (by rw [hmax]; norm_num)
  exact ⟨P_XY, 1 / 4, lam, fun n ↦ optimalCondGuesswork (n + 1) (condXGivenYPMF P_XY),
    (by change P_Y false * W false false = 0; simp [W]), hPY, huniq, by norm_num,
    by rw [hmax]; norm_num, hlam, hh,
    fun n ↦ isOptimalCondGuesswork_optimalCondGuesswork (n + 1) (condXGivenYPMF P_XY)⟩

end NonVacuity

end Papers.arxiv_2608_17949

end
