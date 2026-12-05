module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.MaskingDiscretization
public import Papers.arxiv_2608_23554.ApproximationBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pure Masking Boundary ($p_M = 1$): Approximation Error and $q_0 > 0$ End-to-End Bounds

This module establishes the approximation error identity, score entropy bridge, and end-to-end
KL guarantees at the $p_M = 1$ (pure masking) boundary for strictly positive $q_0 > 0$:

1. **Exact approximation error & score entropy identity at $p_M = 1$ ($q_0 > 0$)**:
   `condLooKLDivOptMask`, `lem_approx_exact_mask_pos` (Proposition 7),
   `scoreEntropyLoss_optMask_eq`, `scoreEntropyLoss_remask_one_eq_opt`,
   `prop_main_approx_mask_pos` (Corollary 1),
   `lem_approx_to_se_mask_pos` (Proposition 4, sharp constant $2 \le
   625$), `thm_main_approx_mask_pos` (Theorem 3, at $p_M = 1$),
   and `sum_approxErrStep_mask_le_two_escore_pos`.
2. **End-to-end KL bounds at $p_M = 1$ ($q_0 > 0$)**:
   - `thm_main_mask_of_pos`: end-to-end KL bound (Theorem 1) using
     `scoreEntropyLoss` and `dualTotalCorrelation q0`
     (sharp constants $2, 2$, hence also $625, 74$).
   - `thm_main_mask_etc_of_pos`: Appendix D effective-total-correlation bound ($q_0 > 0$,
     `effectiveTotalCorrelation S q0`).

## Main declarations

- `Papers.arxiv_2608_23554.condLooKLDivOptMask`,
  `Papers.arxiv_2608_23554.lem_approx_exact_mask_pos`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss_optMask_eq`,
  `Papers.arxiv_2608_23554.scoreEntropyLoss_remask_one_eq_opt`,
  `Papers.arxiv_2608_23554.prop_main_approx_mask_pos`,
  `Papers.arxiv_2608_23554.lem_approx_to_se_mask_pos`,
  `Papers.arxiv_2608_23554.thm_main_approx_mask_pos`,
  `Papers.arxiv_2608_23554.sum_approxErrStep_mask_le_two_escore_pos`,
  `Papers.arxiv_2608_23554.thm_main_mask_of_pos`,
  `Papers.arxiv_2608_23554.thm_main_mask_etc_of_pos`.

## Source correspondence

- `results.tex`:
  `prop_main_approx_mask_pos`, `lem_approx_to_se_mask_pos`, `thm_main_approx_mask_pos`,
  `sum_approxErrStep_mask_le_two_escore_pos`, `thm_main_mask_of_pos`.
- `appendix/etc.tex` (lines 43–51):
  `thm_main_mask_etc_of_pos`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_23554

open Finset InformationTheory Matrix MeasureTheory Set Filter Topology

public section

variable {d : ℕ}

/-! ### 1. Exact Approximation Error and Score Entropy Identity at $p_M = 1$ ($q_0 > 0$) -/

/-- Expected leave-one-out clean-token KL divergence for the pure masking process on
`Option (Fin S)` at time $\ell$. -/
noncomputable def condLooKLDivOptMask (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
    looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM *
      discreteKLDiv
        (fun c ↦ twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S ℓ)
          i zM (some c))
        (p0Hat i zM)

lemma condLooKLDivOptMask_def (S : ℕ) (q0 : (Fin d → Fin S) → ℝ) (ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ) :
    condLooKLDivOptMask S q0 ℓ p0Hat =
      ∑ i : Fin d, ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
        looMarginal (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM *
          discreteKLDiv
            (fun c ↦ twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
              (fun _ ↦ optMaskTransition S ℓ) i zM (some c))
            (p0Hat i zM) := by
  unfold condLooKLDivOptMask; rfl

private lemma exp_sub_one_le_two_mul' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private lemma optMask_discreteKLDiv_eq_exp_mul (S : ℕ) {t : ℝ} (ht : 0 < t)
    {p0True p0Hat : Fin S → ℝ} :
    let pT : Option (Fin S) → ℝ := fun b ↦
      match b with | some c => p0True c * Real.exp (-t) | none => 1 - Real.exp (-t)
    let pH : Option (Fin S) → ℝ := fun b ↦
      match b with | some c => p0Hat c * Real.exp (-t) | none => 1 - Real.exp (-t)
    discreteKLDiv pT pH = Real.exp (-t) * discreteKLDiv p0True p0Hat := by
  intro pT pH
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Fintype.sum_option, mul_sum]
  have h1m : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hnone : pT none * Real.log (pT none / pH none) = 0 := by
    change (1 - Real.exp (-t)) * Real.log ((1 - Real.exp (-t)) / (1 - Real.exp (-t))) = 0
    rw [div_self h1m, Real.log_one, mul_zero]
  rw [hnone, zero_add]
  refine sum_congr rfl fun c _ ↦ ?_
  change (p0True c * Real.exp (-t)) *
      Real.log ((p0True c * Real.exp (-t)) / (p0Hat c * Real.exp (-t))) =
    Real.exp (-t) * (p0True c * Real.log (p0True c / p0Hat c))
  rw [mul_div_mul_right _ _ (Real.exp_pos (-t)).ne']
  ring

private lemma optMask_inflow_bregman_eq_zero (S : ℕ) {t : ℝ} (ht : 0 < t)
    {pT pH : Option (Fin S) → ℝ} (hpT : pT none = 1 - Real.exp (-t))
    (hpH : pH none = 1 - Real.exp (-t)) :
    ∑ b : Option (Fin S), (match b with | some _ => (0 : ℝ) | none => 1) *
      bregmanIS (pT b) (pH b) = 0 := by
  rw [Fintype.sum_option]
  have h1m : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  simp [hpT, hpH, bregmanIS_self h1m]

private lemma optMask_p0True_props (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S)) :
    (∀ c : Fin S, 0 ≤ twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
      (fun _ ↦ optMaskTransition S ℓ) i zM (some c)) ∧
    ∑ c : Fin S, twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
      (fun _ ↦ optMaskTransition S ℓ) i zM (some c) = 1 := by
  have hloo_pos : 0 < looMarginal
      (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)) i zM := by
    have hle := le_looMarginal (fun z ↦ (optMask_marginal_pos S hq0_pos hℓ z).le)
      (insertCoord i zM none) i
    rw [eraseCoord_insertCoord] at hle
    exact lt_of_lt_of_le (optMask_marginal_pos S hq0_pos hℓ (insertCoord i zM none)) hle
  have hmul : (fun _ : Fin d ↦ (1 : Matrix (Option (Fin S)) _ ℝ) * optMaskTransition S ℓ) =
      fun _ ↦ optMaskTransition S ℓ := funext fun _ ↦ Matrix.one_mul _
  constructor
  · intro c
    rw [twoTimeLooCondProb_eq_div_looMarginal (optLiftDist q0) i
      (fun _ ↦ by simp [Matrix.one_apply]) (sum_optMaskTransition_row S ℓ) zM (some c), hmul]
    refine div_nonneg ?_ hloo_pos.le
    rw [twoTimeLooJoint_def]
    refine sum_nonneg fun x0 _ ↦ mul_nonneg (mul_nonneg ?_ ?_) (prod_nonneg fun j _ ↦ ?_)
    · rw [optLiftDist_def]
      exact sum_nonneg fun y0 _ ↦ by split_ifs <;> [exact (hq0_pos y0).le; exact le_rfl]
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · rw [Matrix.one_mul]; exact optMaskTransition_nonneg S hℓ.le _ _
  · have htot := sum_twoTimeLooCondProb (optLiftDist q0) (Pt := fun _ ↦ 1)
      (PΔ := fun _ ↦ optMaskTransition S ℓ) i (fun _ ↦ by simp [Matrix.one_apply])
      (sum_optMaskTransition_row S ℓ) zM (by rw [hmul]; exact hloo_pos.ne')
    have hnone0 : twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
        (fun _ ↦ optMaskTransition S ℓ) i zM none = 0 := by
      rw [twoTimeLooCondProb_eq_div_looMarginal (optLiftDist q0) i
        (fun _ ↦ by simp [Matrix.one_apply]) (sum_optMaskTransition_row S ℓ) zM none]
      have hnum : twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1)
          (fun _ ↦ optMaskTransition S ℓ) i zM none = 0 := by
        rw [twoTimeLooJoint_def]
        refine sum_eq_zero fun x0 _ ↦ ?_
        by_cases hx : ∃ y0 : Fin d → Fin S, x0 = fun k ↦ some (y0 k)
        · obtain ⟨y0, rfl⟩ := hx; simp
        · have h0 : optLiftDist q0 x0 = 0 := by
            rw [optLiftDist_def]
            exact sum_eq_zero fun y0 _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hx ⟨y0,
              h'⟩)
          simp [h0]
      rw [hnum, zero_div]
    rw [Fintype.sum_option, hnone0, zero_add] at htot
    exact htot

lemma condLooKLDivOptMask_nonneg (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i zM c, 0 < p0Hat i zM c) (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    0 ≤ condLooKLDivOptMask S q0 ℓ p0Hat := by
  rw [condLooKLDivOptMask_def]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun zM _ ↦ mul_nonneg ?_ ?_
  · rw [looMarginal_def]
    exact sum_nonneg fun b _ ↦ (optMask_marginal_pos S hq0_pos hℓ _).le
  · obtain ⟨hnn, hsum⟩ := optMask_p0True_props S hq0_pos hℓ i zM
    exact discreteKLDiv_nonneg hnn (fun c ↦ (hp0Hat_pos i zM c).le) hsum (hp0Hat_sum i zM)
      (fun c h0 ↦ absurd h0 (hp0Hat_pos i zM c).ne')

private lemma optMask_has_sum_one (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0) {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let pHat := fun r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat i zM) c * optMaskTransition S r c b
    (∀ t ∈ Set.Icc u ℓ, ∀ i zM b,
      ∑ a : Option (Fin S), optMaskQtok S a b * twoTimeLooCondProb qOpt (P t) (P (ℓ - t)) i zM a =
        match b with | some _ => 0 | none => 1) ∧
    (∀ t (i : Fin d) zM b,
      ∑ a : Option (Fin S), optMaskQtok S a b * pHat t i zM a =
        match b with | some _ => 0 | none => 1) := by
  intro qOpt P pHat
  have hℓ : 0 < ℓ := lt_of_lt_of_le hu huℓ
  refine ⟨fun t _ i zM b ↦ ?_, fun t i zM b ↦ ?_⟩
  · have hsum : ∑ a : Option (Fin S), twoTimeLooCondProb qOpt (P t) (P (ℓ - t)) i zM a = 1 := by
      have hmul : (fun _ : Fin d ↦ optMaskTransition S t * optMaskTransition S (ℓ - t)) =
          P ℓ := funext fun _ ↦ by rw [optMaskTransition_mul, add_sub_cancel]
      refine sum_twoTimeLooCondProb qOpt i (sum_optMaskTransition_row S t)
        (sum_optMaskTransition_row S (ℓ - t)) zM ?_
      rw [hmul]
      have hle := le_looMarginal (fun z ↦ (optMask_marginal_pos S hq0_pos hℓ z).le)
        (insertCoord i zM none) i
      rw [eraseCoord_insertCoord] at hle
      exact (lt_of_lt_of_le (optMask_marginal_pos S hq0_pos hℓ (insertCoord i zM none)) hle).ne'
    exact optMask_inflow_true_and_hat S hsum b
  · have hsum : ∑ a : Option (Fin S), pHat t i zM a = 1 := by
      simp_rw [pHat, sum_optTokenLift_mul_transition S t (hp0Hat_sum i zM)]
      rw [Fintype.sum_option, ← sum_mul, hp0Hat_sum i zM, one_mul]; ring
    exact optMask_inflow_true_and_hat S hsum b

private lemma optMask_pT_pH_eq (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) (t : ℝ)
    (i : Fin d) (zM : {j : Fin d // j ≠ i} → Option (Fin S)) :
    (twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
      (fun _ ↦ optMaskTransition S (ℓ - t)) i zM = fun b ↦
      match b with
      | some c => twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
          (fun _ ↦ optMaskTransition S ℓ) i zM (some c) * Real.exp (-t)
      | none => 1 - Real.exp (-t)) ∧
    ((fun b ↦ ∑ c : Option (Fin S),
        optTokenLift (p0Hat i zM) c * optMaskTransition S t c b) = fun b ↦
      match b with
      | some c => p0Hat i zM c * Real.exp (-t)
      | none => 1 - Real.exp (-t)) := by
  refine ⟨funext fun b ↦ optMask_twoTimeLooCondProb_eq S hq0_pos hℓ i zM b,
    funext fun b ↦ sum_optTokenLift_mul_transition S t (hp0Hat_sum i zM) b⟩

/-- **Proposition 7 at $p_M = 1$ ($q_0 > 0$)**:
on `Option (Fin S)`, the single-step approximation error equals
$(e^{-u} - e^{-\ell})\,\mathcal{K}_{\mathrm{mask}}(\ell)$. -/
theorem lem_approx_exact_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i zM c, 0 < p0Hat i zM c) (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    approxErrStep (fun _ ↦ optMaskQtok S)
        (fun t ↦ twoTimeJoint
          (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S t))
          (fun _ ↦ optMaskTransition S (ℓ - t)))
        (fun t xEll y x ↦ bayesOptScore (optLiftDist q0)
          (fun _ ↦ optMaskTransition S t) (fun _ ↦ optMaskTransition S (ℓ - t)) xEll y x)
        (fun t xEll ↦ estScore (fun i _ b ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat i (eraseCoord xEll i)) c * optMaskTransition S t c b))
        u ℓ =
      (Real.exp (-u) - Real.exp (-ℓ)) * condLooKLDivOptMask S q0 ℓ p0Hat := by
  let qOpt := optLiftDist q0
  let P : ℝ → Fin d → Matrix (Option (Fin S)) (Option (Fin S)) ℝ :=
    fun r _ ↦ optMaskTransition S r
  let pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Option (Fin S) → ℝ :=
    fun r i zM b ↦ ∑ c : Option (Fin S), optTokenLift (p0Hat i zM) c * optMaskTransition S r c b
  have hℓ : 0 < ℓ := lt_of_lt_of_le hu huℓ
  have hq_row : ∀ a : Option (Fin S), ∑ b : Option (Fin S), optMaskQtok S a b = 1 := by
    intro a; rw [Fintype.sum_option]; simp [optMaskQtok_apply_none, optMaskQtok_apply_some]
  obtain ⟨hin_true, hin_hat⟩ := optMask_has_sum_one S q0 hq0_pos hu huℓ p0Hat hp0Hat_sum
  have hexact := lem_approx_exact (optMaskQtok S) qOpt P pHat
    (fun _ b ↦ match b with | some _ => 0 | none => 1) u ℓ huℓ hq_row
    (fun r _ ↦ sum_optMaskTransition_row S r)
    (fun t _ _ ↦ by
      change optMaskTransition S t * optMaskTransition S (ℓ - t) = _
      rw [optMaskTransition_mul, add_sub_cancel])
    (fun t ht i zM b ↦ twoTimeLooJoint_optMask_pos S hq0_pos (lt_of_lt_of_le hu ht.1) hℓ i zM b)
    (fun t ht i zM b ↦ sum_optTokenLift_mul_transition_pos S (lt_of_lt_of_le hu ht.1)
      (hp0Hat_pos i zM) (hp0Hat_sum i zM) b)
    hin_true (fun t _ i zM b ↦ hin_hat t i zM b)
  change approxErrStep (fun _ ↦ optMaskQtok S) _ _ _ u ℓ = _ at hexact
  rw [hexact]
  have hcongr : ∀ t ∈ Set.uIcc u ℓ,
      (∑ i : Fin d, ∑ zM : {j : Fin d // j ≠ i} → Option (Fin S),
        looMarginal (forwardMarginal qOpt (P ℓ)) i zM *
          (discreteKLDiv (twoTimeLooCondProb qOpt (P t) (P (ℓ - t)) i zM) (pHat t i zM) +
            ∑ b : Option (Fin S), (match b with | some _ => (0 : ℝ) | none => 1) *
              bregmanIS (twoTimeLooCondProb qOpt (P t) (P (ℓ - t)) i zM b) (pHat t i zM b))) =
      Real.exp (-t) * condLooKLDivOptMask S q0 ℓ p0Hat := by
    intro t ht
    rw [Set.uIcc_of_le huℓ] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    rw [condLooKLDivOptMask_def, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun zM _ ↦ ?_
    obtain ⟨h1, h2⟩ := optMask_pT_pH_eq S q0 hq0_pos hℓ p0Hat hp0Hat_sum t i zM
    dsimp only [pHat]
    rw [optMask_inflow_bregman_eq_zero S ht_pos (congrFun h1 none) (congrFun h2 none), add_zero]
    have hkl : discreteKLDiv (twoTimeLooCondProb qOpt (P t) (P (ℓ - t)) i zM) (pHat t i zM) =
        Real.exp (-t) * discreteKLDiv
          (fun c ↦ twoTimeLooCondProb qOpt (fun _ ↦ 1) (P ℓ) i zM (some c)) (p0Hat i zM) := by
      dsimp only [pHat]
      rw [h1, h2]
      exact optMask_discreteKLDiv_eq_exp_mul S ht_pos
    rw [hkl]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
  congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -Real.exp (-t)) (f' := fun t : ℝ ↦ Real.exp (-t))
    (fun t _ ↦ by
      have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).fun_neg
      simpa using hd)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable (μ := volume) u ℓ)
  linarith

/-- Exact score entropy loss on `Option (Fin S)` at $p_M = 1$ ($q_0 > 0$). -/
theorem scoreEntropyLoss_optMask_eq (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i zM c, 0 < p0Hat i zM c) (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    let qOpt := forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)
    let pHat := fun i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat i zM) c * optMaskTransition S ℓ c b
    scoreEntropyLoss (productRateMatrix d (optMaskQtok S)) qOpt
        (estScore pHat) (concreteScore qOpt) =
      Real.exp (-ℓ) * condLooKLDivOptMask S q0 ℓ p0Hat := by
  intro qOpt pHat
  have hq_row : ∀ a : Option (Fin S), ∑ b : Option (Fin S), optMaskQtok S a b = 1 := by
    intro a; rw [Fintype.sum_option]; simp [optMaskQtok_apply_none, optMaskQtok_apply_some]
  have hq_pos : ∀ z : Fin d → Option (Fin S), 0 < qOpt z :=
    fun z ↦ optMask_marginal_pos S hq0_pos hℓ z
  have hloo_eq : ∀ i zM b, looCondProb qOpt i zM b =
      twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)
        (fun _ ↦ optMaskTransition S (ℓ - ℓ)) i zM b := fun i zM b ↦ by
    rw [sub_self]
    have hP0 : (fun _ : Fin d ↦ optMaskTransition S 0) =
        fun _ ↦ (1 : Matrix (Option (Fin S)) (Option (Fin S)) ℝ) :=
      funext fun _ ↦ optMaskTransition_zero S
    rw [hP0, twoTimeLooCondProb_one_eq_looCondProb (optLiftDist q0) i
      (sum_optMaskTransition_row S ℓ)]
  have hse := scoreEntropyLoss_eq_sum_kl_add_inflow (optMaskQtok S) qOpt pHat
    (fun b ↦ match b with | some _ => 0 | none => 1) hq_row hq_pos
    (fun i zM b ↦ sum_optTokenLift_mul_transition_pos S hℓ (hp0Hat_pos i zM) (hp0Hat_sum i zM) b)
    (fun i zM b ↦ by
      have hsum : ∑ a : Option (Fin S), looCondProb qOpt i zM a = 1 := by
        have hle := le_looMarginal (fun z ↦ (hq_pos z).le) (insertCoord i zM none) i
        rw [eraseCoord_insertCoord] at hle
        exact sum_looCondProb (lt_of_lt_of_le (hq_pos (insertCoord i zM none)) hle).ne'
      exact optMask_inflow_true_and_hat S hsum b)
    (fun i zM b ↦ by
      have hsum : ∑ a : Option (Fin S), pHat i zM a = 1 := by
        simp_rw [pHat, sum_optTokenLift_mul_transition S ℓ (hp0Hat_sum i zM)]
        rw [Fintype.sum_option, ← sum_mul, hp0Hat_sum i zM, one_mul]; ring
      exact optMask_inflow_true_and_hat S hsum b)
  rw [hse, condLooKLDivOptMask_def, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun zM _ ↦ ?_
  have hpT : ∀ b, looCondProb qOpt i zM b =
      match b with
      | some c => twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
          (fun _ ↦ optMaskTransition S ℓ) i zM (some c) * Real.exp (-ℓ)
      | none => 1 - Real.exp (-ℓ) := fun b ↦ by
    rw [hloo_eq i zM b]
    exact optMask_twoTimeLooCondProb_eq S hq0_pos hℓ i zM b
  have hpH : ∀ b, pHat i zM b =
      match b with
      | some c => p0Hat i zM c * Real.exp (-ℓ)
      | none => 1 - Real.exp (-ℓ) := fun b ↦ sum_optTokenLift_mul_transition S ℓ (hp0Hat_sum i zM) b
  rw [optMask_inflow_bregman_eq_zero S hℓ (hpT none) (hpH none), add_zero]
  have hkl : discreteKLDiv (looCondProb qOpt i zM) (pHat i zM) =
      Real.exp (-ℓ) * discreteKLDiv
        (fun c ↦ twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
          (fun _ ↦ optMaskTransition S ℓ) i zM (some c)) (p0Hat i zM) := by
    have h1 : looCondProb qOpt i zM = fun b ↦
        match b with
        | some c => twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1)
            (fun _ ↦ optMaskTransition S ℓ) i zM (some c) * Real.exp (-ℓ)
        | none => 1 - Real.exp (-ℓ) := funext hpT
    have h2 : pHat i zM = fun b ↦
        match b with
        | some c => p0Hat i zM c * Real.exp (-ℓ)
        | none => 1 - Real.exp (-ℓ) := funext hpH
    rw [h1, h2]
    exact optMask_discreteKLDiv_eq_exp_mul S hℓ
  rw [hkl]; ring

private lemma exists_remask_of_not_optEmb_vec' {S : ℕ} (x : Fin d → RemaskState S)
    (hnot : ∀ z : Fin d → Option (Fin S), optEmb ∘ z ≠ x) :
    ∃ i : Fin d, x i = .remask := by
  by_contra! hall
  let z : Fin d → Option (Fin S) := fun k ↦
    match x k with | .token c => some c | .mask => none | .remask => none
  refine hnot z (funext fun k ↦ ?_)
  have hk := hall k
  cases hxk : x k <;> simp [z, hxk, optEmb_some, optEmb_none] at hk ⊢

/-- Bridge for `scoreEntropyLoss` at $p_M = 1$: the `RemaskState S` score entropy loss equals the
`Option (Fin S)` score entropy loss (for $q_0 > 0$). -/
theorem scoreEntropyLoss_remask_one_eq_opt (S : ℕ)
    (q0 : (Fin d → Fin S) → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_sum : ∀ i xM, ∑ c : Fin S, p0Hat i xM c = 1) :
    let qRem := forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 ℓ)
    let pHatRem := fun i xM ↦
      estTimeCondProb (remaskTokenLift (p0Hat i xM)) (remaskNu S 1 ℓ) ℓ
    let qOpt := forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S ℓ)
    let pHatOpt := fun i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat i (optEmb ∘ zM)) c * optMaskTransition S ℓ c b
    scoreEntropyLoss (productRateMatrix d (remaskQtok S 1)) qRem
        (estScore pHatRem) (concreteScore qRem) =
      scoreEntropyLoss (productRateMatrix d (optMaskQtok S)) qOpt
        (estScore pHatOpt) (concreteScore qOpt) := by
  intro qRem pHatRem qOpt pHatOpt
  obtain ⟨hrem_opt, hrem_zero, _, _⟩ := mask_marginals_eq_opt S q0 ℓ
  rw [scoreEntropyLoss_def, scoreEntropyLoss_def]
  let emb : (Fin d → Option (Fin S)) → (Fin d → RemaskState S) := fun z ↦ optEmb ∘ z
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦
    funext fun i ↦ optEmb_injective (congrFun h i)
  have hsubX : (∑ x : Fin d → RemaskState S, qRem x * ∑ y ∈ univ.erase x,
        productRateMatrix d (remaskQtok S 1) y x * concreteScore qRem y x *
          bregmanIS (estScore pHatRem y x) (concreteScore qRem y x)) =
      ∑ x ∈ univ.image emb, qRem x * ∑ y ∈ univ.erase x,
        productRateMatrix d (remaskQtok S 1) y x * concreteScore qRem y x *
          bregmanIS (estScore pHatRem y x) (concreteScore qRem y x) := by
    refine (sum_subset (subset_univ _) fun x _ hnot ↦ ?_).symm
    have hall : ∀ z, emb z ≠ x := fun z hz ↦ hnot (mem_image.mpr ⟨z, mem_univ z, hz⟩)
    have hqx0 : qRem x = 0 := hrem_zero x hall
    rw [hqx0, zero_mul]
  rw [hsubX, sum_image fun _ _ _ _ h ↦ hemb_inj h]
  refine sum_congr rfl fun z _ ↦ ?_
  dsimp only [qRem, qOpt, emb]
  rw [hrem_opt z]
  congr 1
  have hsubY : (∑ y ∈ univ.erase (emb z),
        productRateMatrix d (remaskQtok S 1) y (emb z) * concreteScore qRem y (emb z) *
          bregmanIS (estScore pHatRem y (emb z)) (concreteScore qRem y (emb z))) =
      ∑ y ∈ (univ.erase z).image emb,
        productRateMatrix d (remaskQtok S 1) y (emb z) * concreteScore qRem y (emb z) *
          bregmanIS (estScore pHatRem y (emb z)) (concreteScore qRem y (emb z)) := by
    refine (sum_subset (fun y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hw).1 (hemb_inj h), mem_univ _⟩)
      fun y hy hnot ↦ ?_).symm
    have hall : ∀ w, emb w ≠ y := by
      intro w hw
      apply hnot
      refine mem_image.mpr ⟨w, mem_erase.mpr ⟨?_, mem_univ w⟩, hw⟩
      intro hEq; subst hEq; exact (mem_erase.mp hy).1 hw.symm
    have hqy0 : qRem y = 0 := hrem_zero y hall
    rw [concreteScore_def, hqy0, zero_div, mul_zero, zero_mul]
  rw [hsubY, sum_image fun _ _ _ _ h ↦ hemb_inj h]
  refine sum_congr rfl fun w hw ↦ ?_
  have hwz : w ≠ z := (mem_erase.mp hw).1
  have hcs : concreteScore qRem (emb w) (emb z) = concreteScore qOpt w z := by
    dsimp only [qRem, qOpt, emb]
    rw [concreteScore_def, concreteScore_def, hrem_opt w, hrem_opt z]
  have hQ : productRateMatrix d (remaskQtok S 1) (emb w) (emb z) =
      productRateMatrix d (optMaskQtok S) w z := by
    rw [productRateMatrix_def, productRateMatrix_def, Matrix.of_apply, Matrix.of_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    have herase_iff : eraseCoord (emb w) i = eraseCoord (emb z) i ↔
        eraseCoord w i = eraseCoord z i := by
      constructor <;> intro h <;> funext j
      · exact optEmb_injective (congrFun h j)
      · exact congrArg optEmb (congrFun h j)
    by_cases he : eraseCoord w i = eraseCoord z i
    · rw [ite_eq_left (herase_iff.mpr he), ite_eq_left he]
      have hwi : w i ≠ z i := by
        intro hEq; apply hwz; funext j
        by_cases hji : j = i
        · subst hji; exact hEq
        · exact congrFun he ⟨j, hji⟩
      have hwi' : emb w i ≠ emb z i := fun h ↦ hwi (optEmb_injective h)
      rw [coordRateMatrix_offDiag _ hwi', coordRateMatrix_offDiag _ hwi]
      dsimp only [emb]
      cases hwa : w i <;> cases hza : z i <;>
        simp [hwa, hza, optEmb_none, optEmb_some, optMaskQtok_apply_none, optMaskQtok_apply_some]
    · rw [ite_eq_right (fun h ↦ he (herase_iff.mp h)), ite_eq_right he]
  have hsHat : estScore pHatRem (emb w) (emb z) = estScore pHatOpt w z := by
    have hne_wz : emb w ≠ emb z := fun h ↦ hwz (hemb_inj h)
    rw [estScore_def, estScore_def, ite_eq_right hne_wz, ite_eq_right hwz]
    refine sum_congr rfl fun i _ ↦ ?_
    have herase_iff : eraseCoord (emb z) i = eraseCoord (emb w) i ↔
        eraseCoord z i = eraseCoord w i := by
      constructor <;> intro h <;> funext j
      · exact optEmb_injective (congrFun h j)
      · exact congrArg optEmb (congrFun h j)
    by_cases he : eraseCoord z i = eraseCoord w i
    · rw [ite_eq_left (herase_iff.mpr he), ite_eq_left he]
      have her : eraseCoord (emb z) i = optEmb ∘ eraseCoord z i := rfl
      dsimp only [pHatRem, pHatOpt, emb]
      rw [her, estCoordScore_def, estCoordScore_def, Function.comp_apply, Function.comp_apply]
      have h1 := estTimeCondProb_remask_one_optEmb S hℓ.ne' (hp0Hat_sum i (optEmb ∘ eraseCoord z i))
        (w i)
      have h2 := estTimeCondProb_remask_one_optEmb S hℓ.ne' (hp0Hat_sum i (optEmb ∘ eraseCoord z i))
        (z i)
      rw [h1, h2]
    · rw [ite_eq_right (fun h ↦ he (herase_iff.mp h)), ite_eq_right he]
  rw [hcs, hQ, hsHat]

private lemma exp_sub_exp_le_step (u ℓ : ℝ) :
    Real.exp (-u) - Real.exp (-ℓ) ≤ (ℓ - u) * Real.exp (-u) := by
  have hsub : 1 - Real.exp (-(ℓ - u)) ≤ ℓ - u := by
    have h := Real.add_one_le_exp (-(ℓ - u))
    linarith
  have hmul : Real.exp (-u) * (1 - Real.exp (-(ℓ - u))) = Real.exp (-u) - Real.exp (-ℓ) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hle := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-u)).le
  linarith

/-- **Corollary 1 at $p_M = 1$ ($q_0 > 0$)**:
$\mathcal{L}_{\mathrm{approx}}^{(k)} \le (\ell - u) e^{-u}\,\mathcal{K}_{\mathrm{mask}}(\ell)$. -/
theorem prop_main_approx_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i zM c, 0 < p0Hat i zM c) (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal qOpt (P t)) (P (ℓ - t))
    let pHat := fun r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat i zM) c * optMaskTransition S r c b
    let sTilde := fun t xEll y x ↦ bayesOptScore qOpt (P t) (P (ℓ - t)) xEll y x
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ optMaskQtok S) qJoint sTilde sHat u ℓ ≤
      (ℓ - u) * Real.exp (-u) * condLooKLDivOptMask S q0 ℓ p0Hat := by
  dsimp only
  rw [lem_approx_exact_mask_pos S q0 hq0_pos hu huℓ p0Hat hp0Hat_pos hp0Hat_sum]
  exact mul_le_mul_of_nonneg_right (exp_sub_exp_le_step u ℓ)
    (condLooKLDivOptMask_nonneg S hq0_pos (lt_of_lt_of_le hu huℓ) p0Hat hp0Hat_pos hp0Hat_sum)

/-- **Proposition 4 at $p_M = 1$ ($q_0 > 0$)**:
for $0 < u \le \ell$ with $\ell - u \le 1$,
$$\mathcal{L}_{\mathrm{approx}}^{(k)} \le 2(\ell - u)\,\mathcal{L}_{\mathrm{SE}}(\ell).$$ -/
theorem lem_approx_to_se_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hstep1 : ℓ - u ≤ 1)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ i zM c, 0 < p0Hat i zM c) (hp0Hat_sum : ∀ i zM, ∑ c, p0Hat i zM c = 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal qOpt (P t)) (P (ℓ - t))
    let pHat := fun r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat i zM) c * optMaskTransition S r c b
    let sTilde := fun t xEll y x ↦ bayesOptScore qOpt (P t) (P (ℓ - t)) xEll y x
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    approxErrStep (fun _ ↦ optMaskQtok S) qJoint sTilde sHat u ℓ ≤
      2 * (ℓ - u) * scoreEntropyLoss (productRateMatrix d (optMaskQtok S))
        (forwardMarginal qOpt (P ℓ)) (estScore (pHat ℓ))
        (concreteScore (forwardMarginal qOpt (P ℓ))) := by
  dsimp only
  have hℓ : 0 < ℓ := lt_of_lt_of_le hu huℓ
  rw [lem_approx_exact_mask_pos S q0 hq0_pos hu huℓ p0Hat hp0Hat_pos hp0Hat_sum,
    scoreEntropyLoss_optMask_eq S q0 hq0_pos hℓ p0Hat hp0Hat_pos hp0Hat_sum]
  have hK_nn := condLooKLDivOptMask_nonneg S hq0_pos hℓ p0Hat hp0Hat_pos hp0Hat_sum
  have hexp : Real.exp (-u) - Real.exp (-ℓ) ≤ 2 * (ℓ - u) * Real.exp (-ℓ) := by
    have h1 := exp_sub_one_le_two_mul' (sub_nonneg.mpr huℓ) hstep1
    have hmul : (Real.exp (ℓ - u) - 1) * Real.exp (-ℓ) = Real.exp (-u) - Real.exp (-ℓ) := by
      rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
    have hle := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-ℓ)).le
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hexp hK_nn

/-- **Theorem 3 (`\label{thm:main-approx}`, `results.tex`, lines 99–106) at $p_M = 1$ ($q_0 > 0$)**:
along any grid with $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$,
$$\sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{approx}}^{(k)} \le
  \kappa \sum_{k=0}^{N-1} e^{-(T - t_{k+1})} \, \mathcal{K}_{\mathrm{mask}}(T - t_k).$$ -/
theorem thm_main_approx_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (N : ℕ) (T κ : ℝ) (t : Fin (N + 1) → ℝ)
    (hTN : t (Fin.last N) < T) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i zM c, 0 < p0Hat k i zM c)
    (hp0Hat_sum : ∀ k i zM, ∑ c, p0Hat k i zM c = 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let q := fun r ↦ forwardMarginal qOpt (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let pHat := fun k r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat k i zM) c * optMaskTransition S r c b
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qOpt (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    (∑ k : Fin N, approxErrStep (fun _ ↦ optMaskQtok S) (qJoint k) (sTilde k) (sHat k)
      (T - t k.succ) (T - t k.castSucc)) ≤
      κ * ∑ k : Fin N, Real.exp (-(T - t k.succ)) *
        condLooKLDivOptMask S q0 (T - t k.castSucc) (p0Hat k) := by
  intro qOpt P q qJoint pHat sTilde sHat
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hu_pos : 0 < T - t k.succ := by
    have hle : t k.succ ≤ t (Fin.last N) :=
      (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
    linarith
  have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
  have hℓ_pos : 0 < T - t k.castSucc := lt_of_lt_of_le hu_pos huℓ
  have hprop := prop_main_approx_mask_pos S q0 hq0_pos hu_pos huℓ (p0Hat k)
    (hp0Hat_pos k) (hp0Hat_sum k)
  have hK_nn : 0 ≤ Real.exp (-(T - t k.succ)) *
      condLooKLDivOptMask S q0 (T - t k.castSucc) (p0Hat k) :=
    mul_nonneg (Real.exp_pos _).le
      (condLooKLDivOptMask_nonneg S hq0_pos hℓ_pos (p0Hat k) (hp0Hat_pos k) (hp0Hat_sum k))
  have hdiv_le : ((T - t k.castSucc) - (T - t k.succ)) / min 1 (T - t k.succ) ≤ κ := by
    rw [div_le_iff₀ (lt_min zero_lt_one hu_pos)]
    linarith [hstep k]
  have hstep_le : (T - t k.castSucc) - (T - t k.succ) ≤ κ :=
    (le_trans (le_of_eq (by
      rw [div_mul_cancel₀ _ (lt_min zero_lt_one hu_pos).ne']))
      (mul_le_mul_of_nonneg_right hdiv_le (lt_min zero_lt_one hu_pos).le)).trans
      (by
        have hmin : min 1 (T - t k.succ) ≤ 1 := min_le_left 1 _
        by_cases hκ_nn : 0 ≤ κ
        · exact mul_le_of_le_one_right hκ_nn hmin
        · push Not at hκ_nn
          have h0 : 0 ≤ ((T - t k.castSucc) - (T - t k.succ)) / min 1 (T - t k.succ) :=
            div_nonneg (sub_nonneg.mpr huℓ) (lt_min zero_lt_one hu_pos).le
          exact absurd (h0.trans hdiv_le) (not_le.mpr hκ_nn))
  calc approxErrStep (fun _ ↦ optMaskQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)
      ≤ ((T - t k.castSucc) - (T - t k.succ)) * Real.exp (-(T - t k.succ)) *
          condLooKLDivOptMask S q0 (T - t k.castSucc) (p0Hat k) := hprop
    _ = ((T - t k.castSucc) - (T - t k.succ)) * (Real.exp (-(T - t k.succ)) *
          condLooKLDivOptMask S q0 (T - t k.castSucc) (p0Hat k)) := by ring
    _ ≤ κ * (Real.exp (-(T - t k.succ)) *
          condLooKLDivOptMask S q0 (T - t k.castSucc) (p0Hat k)) :=
        mul_le_mul_of_nonneg_right hstep_le hK_nn

/-- **Multi-step score-entropy approximation bound at $p_M = 1$ ($q_0 > 0$)**:
along any grid with $t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ ($0 \le \kappa \le 1$),
$\sum_k \mathcal{L}_{\mathrm{approx}}^{(k)} \le 2\varepsilon_{\mathrm{score}}$. -/
theorem sum_approxErrStep_mask_le_two_escore_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (hTN : t (Fin.last N) < T) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i zM c, 0 < p0Hat k i zM c)
    (hp0Hat_sum : ∀ k i zM, ∑ c, p0Hat k i zM c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (optMaskQtok S))
        (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S (T - t k.castSucc)))
        (estScore (fun i zM b ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat k i zM) c * optMaskTransition S (T - t k.castSucc) c b))
        (concreteScore (forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S (T - t k.castSucc)))) ≤ escore) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let q := fun r ↦ forwardMarginal qOpt (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let pHat := fun k r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat k i zM) c * optMaskTransition S r c b
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qOpt (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    (∑ k : Fin N, approxErrStep (fun _ ↦ optMaskQtok S) (qJoint k) (sTilde k) (sHat k)
      (T - t k.succ) (T - t k.castSucc)) ≤ 2 * escore := by
  intro qOpt P q qJoint pHat sTilde sHat
  calc ∑ k : Fin N, approxErrStep (fun _ ↦ optMaskQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)
      ≤ ∑ k : Fin N, 2 * ((T - t k.castSucc) - (T - t k.succ)) *
          scoreEntropyLoss (productRateMatrix d (optMaskQtok S)) (q (T - t k.castSucc))
            (estScore (pHat k (T - t k.castSucc))) (concreteScore (q (T - t k.castSucc))) := by
        refine sum_le_sum fun k _ ↦ ?_
        have hu_pos : 0 < T - t k.succ := by
          have hle : t k.succ ≤ t (Fin.last N) :=
            (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
          linarith
        have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
        have hstep1 : (T - t k.castSucc) - (T - t k.succ) ≤ 1 := by
          have hs := hstep k
          have hle1 : κ * min 1 (T - t k.succ) ≤ 1 :=
            (mul_le_of_le_one_right hκ0 (min_le_left 1 _)).trans hκ1
          linarith
        exact lem_approx_to_se_mask_pos S q0 hq0_pos hu_pos huℓ hstep1 (p0Hat k)
          (hp0Hat_pos k) (hp0Hat_sum k)
    _ = 2 * ∑ k : Fin N, (t k.succ - t k.castSucc) *
          scoreEntropyLoss (productRateMatrix d (optMaskQtok S)) (q (T - t k.castSucc))
            (estScore (pHat k (T - t k.castSucc))) (concreteScore (q (T - t k.castSucc))) := by
        rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * escore := mul_le_mul_of_nonneg_left hse (by norm_num)

/-! ### 2. End-to-End KL Bounds at $p_M = 1$ ($q_0 > 0$) -/

private lemma remaskNoiseDist_one_remask_eq_zero (S : ℕ) {T : ℝ} (hT : 0 < T)
    (x : Fin d → RemaskState S) (hrem : ∃ i, x i = .remask) :
    remaskNoiseDist d S 1 T x = 0 := by
  obtain ⟨i, hi⟩ := hrem
  rw [remaskNoiseDist_apply]
  refine prod_eq_zero (mem_univ i) ?_
  rw [hi, remaskNoiseCoord_apply, remaskTokenLift_remask, (remaskNu_of_pM_eq_one S hT.ne').2.1]
  ring

private lemma remaskNoiseDist_one_optEmb_pos (S : ℕ) [NeZero S] {T : ℝ} (hT : 0 < T)
    (z : Fin d → Option (Fin S)) :
    0 < remaskNoiseDist d S 1 T (optEmb ∘ z) := by
  rw [remaskNoiseDist_apply]
  refine prod_pos fun i _ ↦ ?_
  rw [Function.comp_apply, remaskNoiseCoord_apply]
  cases hz : z i with
  | some c =>
    rw [optEmb_some, remaskTokenLift_token, (remaskNu_of_pM_eq_one S hT.ne').1 c]
    have hS : (0 : ℝ) < (S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos S))
    have hexp : 0 < Real.exp (-T) := Real.exp_pos (-T)
    linarith [mul_pos hS hexp]
  | none =>
    rw [optEmb_none, remaskTokenLift_mask, (remaskNu_of_pM_eq_one S hT.ne').2.2]
    have h1m : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    linarith

private lemma thm_main_mask_core_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))
        (estScore (fun i xM ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xM))
            (remaskNu S 1 (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let qO := fun r ↦ forwardMarginal qOpt (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (qO r) (P ((T - t k.castSucc) - r))
    let sTrue := fun r ↦ concreteScore (qO r)
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qOpt (P r) (P ((T - t k.castSucc) - r)) xEll y x
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        ∑ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc) := by
  intro q μ qOpt P qO qJoint sTrue sTilde
  have hT_pos : 0 < T := by
    have h0_le : t 0 ≤ t (Fin.last N) :=
      (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
    linarith
  let p0Opt : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ :=
    fun k i zM ↦ p0Hat k i (optEmb ∘ zM)
  let pInitOpt : (Fin d → Option (Fin S)) → ℝ := fun z ↦ remaskNoiseDist d S 1 T (optEmb ∘ z)
  let μOpt : ℕ → Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ := fun k ↦
    optMaskSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Opt k)
  have hrem_q : ∀ r x, (∃ i, x i = .remask) → q r x = 0 := fun r x ⟨i, hi⟩ ↦
    (mask_marginals_eq_opt S q0 r).2.1 x fun z hz ↦ optEmb_ne_remask (z i)
      ((congrFun hz i).trans hi)
  have hkl_bridge : discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) =
      discreteKLDiv (qO (T - t (Fin.last N))) (samplerMultiStepDist pInitOpt μOpt N) := by
    rw [discreteKLDiv_remask_one_eq_opt S (hrem_q _)]
    have hq_eq : (fun z ↦ q (T - t (Fin.last N)) (optEmb ∘ z)) = qO (T - t (Fin.last N)) :=
      funext fun z ↦ (mask_marginals_eq_opt S q0 _).1 z
    have hsam_eq : (fun z ↦ samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N (optEmb ∘ z)) =
        samplerMultiStepDist pInitOpt μOpt N := funext fun z ↦
      (samplerMultiStepDist_remask_one_eq_opt S (remaskNoiseDist d S 1 T)
        (remaskNoiseDist_one_remask_eq_zero S hT_pos) N T t ht_mono hTN p0Hat hp0Hat_sum N
        le_rfl).2 z
    rw [hq_eq, hsam_eq]
  rw [hkl_bridge]
  have hdecomp := thm_main_err_decomp_mask_pos S q0 hq0_pos pInitOpt
    (remaskNoiseDist_one_optEmb_pos S hT_pos) N T t ht0 ht_mono hTN p0Opt
    (fun k i zM c ↦ hp0Hat_pos k i (optEmb ∘ zM) c)
    (fun k i zM ↦ hp0Hat_sum k i (optEmb ∘ zM))
  have hmix : discreteKLDiv (qO T) pInitOpt ≤ Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) := by
    have hbridgeT : discreteKLDiv (q T) (remaskNoiseDist d S 1 T) =
        discreteKLDiv (qO T) pInitOpt := by
      rw [discreteKLDiv_remask_one_eq_opt S (hrem_q T)]
      have hqT : (fun z ↦ q T (optEmb ∘ z)) = qO T :=
        funext fun z ↦ (mask_marginals_eq_opt S q0 T).1 z
      rw [hqT]
    rw [← hbridgeT]
    exact kl_remask_forwardMarginal_le S (fun x0 ↦ (hq0_pos x0).le) hq0_sum
      zero_le_one le_rfl hT_pos
  have hse_opt : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (optMaskQtok S)) (qO (T - t k.castSucc))
        (estScore (fun i zM b ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Opt k i zM) c * optMaskTransition S (T - t k.castSucc) c b))
        (concreteScore (qO (T - t k.castSucc))) ≤ escore := by
    refine le_trans (le_of_eq ?_) hse
    refine sum_congr rfl fun k _ ↦ congrArg _ ?_
    have hℓ_pos : 0 < T - t k.castSucc := by
      have hle : t k.castSucc ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.castSucc)
      linarith
    exact (scoreEntropyLoss_remask_one_eq_opt S q0 hℓ_pos (p0Hat k) (hp0Hat_sum k)).symm
  have happrox := sum_approxErrStep_mask_le_two_escore_pos S q0 hq0_pos N T κ escore t hTN ht_mono
    hκ0 hκ1 hstep p0Opt (fun k i zM c ↦ hp0Hat_pos k i (optEmb ∘ zM) c)
    (fun k i zM ↦ hp0Hat_sum k i (optEmb ∘ zM)) hse_opt
  linarith

/-- **Theorem 1 at $p_M = 1$ ($q_0 > 0$, DTC bound)**:
end-to-end KL guarantee with sharp constants $2, 2$ (hence also $625, 74$). -/
theorem thm_main_mask_of_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))
        (estScore (fun i xM ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xM))
            (remaskNu S 1 (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        2 * κ * dualTotalCorrelation q0 := by
  intro q μ
  have hcore := thm_main_mask_core_pos S q0 hq0_pos hq0_sum N T κ escore t ht0 ht_mono hTN
    hκ0 hκ1 hstep p0Hat hp0Hat_pos hp0Hat_sum hse
  have hdiscr : (∑ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S)
      (fun r ↦ twoTimeJoint (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S r))
        (fun _ ↦ optMaskTransition S ((T - t k.castSucc) - r)))
      (fun r ↦ concreteScore (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S r)))
      (fun r xEll y x ↦ bayesOptScore (optLiftDist q0) (fun _ ↦ optMaskTransition S r)
        (fun _ ↦ optMaskTransition S ((T - t k.castSucc) - r)) xEll y x)
      (T - t k.succ) (T - t k.castSucc)) ≤ 2 * κ * dualTotalCorrelation q0 := by
    let dtcOpt : Fin (N + 1) → ℝ := fun k ↦
      dualTotalCorrelation (forwardMarginal (optLiftDist q0)
        (fun _ ↦ optMaskTransition S (T - t k)))
    have hstep_le : ∀ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S)
        (fun r ↦ twoTimeJoint (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S r))
          (fun _ ↦ optMaskTransition S ((T - t k.castSucc) - r)))
        (fun r ↦ concreteScore (forwardMarginal (optLiftDist q0) (fun _ ↦ optMaskTransition S r)))
        (fun r xEll y x ↦ bayesOptScore (optLiftDist q0) (fun _ ↦ optMaskTransition S r)
          (fun _ ↦ optMaskTransition S ((T - t k.castSucc) - r)) xEll y x)
        (T - t k.succ) (T - t k.castSucc) ≤
        2 * κ * (dtcOpt k.succ - dtcOpt k.castSucc) := fun k ↦ by
      have hu_pos : 0 < T - t k.succ := by
        have hle : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        linarith
      exact prop_main_discr_mask_pos S q0 hq0_pos hq0_sum hu_pos (by linarith [ht_mono k])
        hκ0 hκ1 (by linarith [hstep k])
    have htel := sum_fin_succ_sub_castSucc N dtcOpt
    have hT_pos : 0 < T := by
      have h0_le : t 0 ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le (Fin.last N))
      linarith
    have hdtc_last_le : dtcOpt (Fin.last N) ≤ dualTotalCorrelation q0 := by
      dsimp only [dtcOpt]
      rw [← (mask_marginals_eq_opt S q0 (T - t (Fin.last N))).2.2.1]
      have hanti := dualTotalCorrelation_mask_antitone_pos S hq0_pos hq0_sum le_rfl
        (sub_nonneg.mpr hTN.le)
      have h0 : forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 0) =
          remaskLiftDist q0 := by
        ext x; rw [forwardMarginal_def]
        have htr : ∀ x0, productTransition (fun _ : Fin d ↦ remaskTransition S 1 0) x0 x =
            if x0 = x then 1 else 0 := fun x0 ↦ by
          rw [productTransition_apply]
          by_cases h : x0 = x
          · subst h; simp only [↓reduceIte]
            exact prod_eq_one fun i _ ↦ by rw [remaskTransition_zero]; simp
          · obtain ⟨i, hi⟩ : ∃ i, x0 i ≠ x i := Function.ne_iff.mp h
            rw [ite_eq_right h]
            exact prod_eq_zero (mem_univ i) (by rw [remaskTransition_zero]; simp [hi])
        simp_rw [htr, mul_ite, mul_one, mul_zero]; simp
      rw [h0, dualTotalCorrelation_remaskLiftDist] at hanti
      exact hanti
    have hdtc_0_nn : 0 ≤ dtcOpt 0 := by
      dsimp only [dtcOpt]
      have hq_nn : ∀ z, 0 ≤ forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S (T - t 0)) z :=
        fun z ↦ (optMask_marginal_pos S hq0_pos (by linarith) z).le
      have hq_sum : ∑ z, forwardMarginal (optLiftDist q0)
          (fun _ ↦ optMaskTransition S (T - t 0)) z = 1 := by
        have hopt_sum : ∑ z, optLiftDist q0 z = 1 := by
          simp_rw [optLiftDist_def]; rw [sum_comm]
          have h1 : ∀ x0 : Fin d → Fin S, (∑ z : Fin d → Option (Fin S),
              if z = (fun k ↦ some (x0 k)) then q0 x0 else 0) = q0 x0 := fun x0 ↦ by simp
          simp_rw [h1]; exact hq0_sum
        exact sum_forwardMarginal hopt_sum (fun _ ↦ sum_optMaskTransition_row S (T - t 0))
      exact dualTotalCorrelation_nonneg hq_nn hq_sum
    calc ∑ k : Fin N, discrErrStep _ _ _ _ (T - t k.succ) (T - t k.castSucc)
        ≤ ∑ k : Fin N, 2 * κ * (dtcOpt k.succ - dtcOpt k.castSucc) :=
          sum_le_sum fun k _ ↦ hstep_le k
      _ = 2 * κ * (dtcOpt (Fin.last N) - dtcOpt 0) := by rw [← mul_sum, htel]
      _ ≤ 2 * κ * dualTotalCorrelation q0 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Appendix D / Theorem 1 effective total correlation bound at
$p_M = 1$ ($q_0 > 0$)**:
$$\mathrm{KL}(q_{T - t_N} \,\|\, p_{t_N}) \le e^{-T} d \log S +
  2\varepsilon_{\mathrm{score}} + 2\kappa\,\mathcal{D}(q_0).$$ -/
theorem thm_main_mask_etc_of_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (N : ℕ) (T κ escore : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ∀ k : Fin N, t k.succ - t k.castSucc ≤ κ * min 1 (T - t k.succ))
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i xMinus c, 0 < p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1)
    (hse : ∑ k : Fin N, (t k.succ - t k.castSucc) *
      scoreEntropyLoss (productRateMatrix d (remaskQtok S 1))
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))
        (estScore (fun i xM ↦
          estTimeCondProb (remaskTokenLift (p0Hat k i xM))
            (remaskNu S 1 (T - t k.castSucc)) (T - t k.castSucc)))
        (concreteScore (forwardMarginal (remaskLiftDist q0)
          (fun _ ↦ remaskTransition S 1 (T - t k.castSucc)))) ≤ escore) :
    let q := fun r ↦ forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S 1 r)
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N)))
        (samplerMultiStepDist (remaskNoiseDist d S 1 T) μ N) ≤
      Real.exp (-T) * (d : ℝ) * Real.log (S : ℝ) + 2 * escore +
        2 * κ * effectiveTotalCorrelation S q0 := by
  intro q μ
  have hcore := thm_main_mask_core_pos S q0 hq0_pos hq0_sum N T κ escore t ht0 ht_mono hTN
    hκ0 hκ1 hstep p0Hat hp0Hat_pos hp0Hat_sum hse
  have hetc := sum_discrErrStep_mask_le_effectiveTotalCorrelation S q0 hq0_pos hq0_sum N T κ t
    ht0 ht_mono hTN hκ0 hκ1 hstep
  linarith

end

end Papers.arxiv_2608_23554
