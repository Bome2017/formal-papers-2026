module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishan Shao, Liang Tian, Georgiy
   Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen,
   Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen, "The Functional Structure of Post-Compression
   Recovery in Low-Rank LLMs", arXiv:2610.05504 (v1), https://arxiv.org/abs/2610.05504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05504.RecoveryPressure
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Profile Total Variation and Pressure-Informed Stopping Criteria

This module formalizes the module-profile total variation shift metric and the controlled
comparison between validation-loss-only stopping (`Loss`) and pressure-informed stopping
(`Loss+P`) under standard Lean axioms:

1. **Profile total variation distance (`Papers.«arxiv-2610.05504».profileTV`)**: finite-module
   total variation shift $\mathrm{TV}(q, q') = \frac{1}{2} \sum_{m \in \mathcal{M}} |q_m - q'_m|$,
   bridged to half the canonical `PiLp 1` $\ell^1$ norm $\frac{1}{2} \|q - q'\|_1$, together with
   metric axioms, the `[0, 1]` simplex bound, and single-module shift domination
   $|q_m - q'_m| \le \mathrm{TV}(q, q')$.
2. **`Loss` and `Loss+P` checkpoint selection (`Papers.«arxiv-2610.05504».lossTrigger`,
   `Papers.«arxiv-2610.05504».lossPressureTrigger`,
   `Papers.«arxiv-2610.05504».trajectoryLossPressureTrigger`,
   `Papers.«arxiv-2610.05504».stoppingStep`)**: formalization of consecutive-interval stopping
   triggers with full-budget fallback $J$.
3. **Shared-threshold monotonicity, calibrated advance/delay, and identical-loss trajectory
   separation (`Papers.«arxiv-2610.05504».stoppingStep_loss_le_lossPressure`,
   `Papers.«arxiv-2610.05504».exists_calibrated_advance_and_delay`,
   `Papers.«arxiv-2610.05504».lossTrigger_invariant_of_same_loss`,
   `Papers.«arxiv-2610.05504».exists_same_loss_distinct_lossPressure_stopping`)**: proof that
   under an identical NLL threshold `Loss` never stops later than `Loss+P`, under calibrated
   thresholds `Loss+P` can either advance or delay stopping, and on trajectories sharing the exact
   same validation-loss sequence `Loss` is blind to pressure reorganization while `Loss+P`
   distinguishes stabilized from still-evolving pressure trajectories.

## Main declarations

- `Papers.«arxiv-2610.05504».profileTV`, `Papers.«arxiv-2610.05504».profileTV_eq_half_l1_norm`,
  `Papers.«arxiv-2610.05504».profileTV_le_one`, `Papers.«arxiv-2610.05504».abs_sub_le_profileTV`.
- `Papers.«arxiv-2610.05504».lossTrigger`, `Papers.«arxiv-2610.05504».lossPressureTrigger`,
  `Papers.«arxiv-2610.05504».trajectoryLossPressureTrigger`,
  `Papers.«arxiv-2610.05504».stoppingStep`, `Papers.«arxiv-2610.05504».stoppingStep_spec`.
- `Papers.«arxiv-2610.05504».stoppingStep_loss_le_lossPressure`,
  `Papers.«arxiv-2610.05504».exists_calibrated_advance_and_delay`,
  `Papers.«arxiv-2610.05504».lossTrigger_invariant_of_same_loss`,
  `Papers.«arxiv-2610.05504».exists_same_loss_distinct_lossPressure_stopping`.

## Source correspondence

- `\label{sec:beyond-loss}` and `\label{app:pressure-stopping}` (`arXiv:2610.05504v1`,
  `text/findings/finding_4.tex:262-276`, `text/appendix_experiment.tex:56-62, 767`):
  `profileTV`, `lossTrigger`, `lossPressureTrigger`, `trajectoryLossPressureTrigger`,
  `stoppingStep`, `stoppingStep_loss_le_lossPressure`, `exists_calibrated_advance_and_delay`,
  `lossTrigger_invariant_of_same_loss`, `exists_same_loss_distinct_lossPressure_stopping`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05504

/-! ### Module-Profile Total Variation Distance -/

section ProfileTV

/-- Total variation distance
$\mathrm{TV}(q, q') = \frac{1}{2} \sum_{m \in \mathcal{M}} |q_m - q'_m|$ between two
module-wise profile vectors on `M`. -/
noncomputable def profileTV {M : Type*} [Fintype M] (q q' : M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : M, |q m - q' m|

lemma profileTV_def {M : Type*} [Fintype M] (q q' : M → ℝ) :
    profileTV q q' = (1 / 2 : ℝ) * ∑ m : M, |q m - q' m| := by rfl

/-- `profileTV q q'` equals half of Mathlib's canonical `PiLp 1` $\ell^1$ distance
`‖WithLp.toLp 1 (q - q')‖`. -/
theorem profileTV_eq_half_l1_norm {M : Type*} [Fintype M] (q q' : M → ℝ) :
    profileTV q q' = (1 / 2 : ℝ) * ‖WithLp.toLp 1 (q - q')‖ := by
  rw [profileTV_def, PiLp.norm_eq_of_nat 1 (by norm_num : (1 : ENNReal) = (1 : ℕ))]
  simp [Real.norm_eq_abs]

/-- Nonnegativity of `profileTV`. -/
theorem profileTV_nonneg {M : Type*} [Fintype M] (q q' : M → ℝ) :
    0 ≤ profileTV q q' := by
  rw [profileTV_eq_half_l1_norm]
  exact mul_nonneg (by norm_num) (norm_nonneg _)

@[simp, grind =]
lemma profileTV_self {M : Type*} [Fintype M] (q : M → ℝ) :
    profileTV q q = 0 := by
  simp [profileTV_def]

/-- Symmetry of `profileTV`. -/
theorem profileTV_comm {M : Type*} [Fintype M] (q q' : M → ℝ) :
    profileTV q q' = profileTV q' q := by
  simp only [profileTV_def, abs_sub_comm]

/-- Triangle inequality for `profileTV`. -/
theorem profileTV_triangle {M : Type*} [Fintype M] (q q' q'' : M → ℝ) :
    profileTV q q'' ≤ profileTV q q' + profileTV q' q'' := by
  simp only [profileTV_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun m _ ↦ abs_sub_le (q m) (q' m) (q'' m)

/-- Definiteness of `profileTV`: `profileTV q q' = 0` if and only if `q = q'`. -/
theorem profileTV_eq_zero_iff {M : Type*} [Fintype M] (q q' : M → ℝ) :
    profileTV q q' = 0 ↔ q = q' := by
  rw [profileTV_eq_half_l1_norm, mul_eq_zero]
  simp [sub_eq_zero]

/-- On probability profiles ($q_m, q'_m \ge 0$ and $\sum_m q_m = \sum_m q'_m = 1$), the total
variation distance satisfies $\mathrm{TV}(q, q') \le 1$. -/
theorem profileTV_le_one {M : Type*} [Fintype M] {q q' : M → ℝ}
    (hq : ∀ m : M, 0 ≤ q m) (hq' : ∀ m : M, 0 ≤ q' m)
    (hsum : ∑ m : M, q m = 1) (hsum' : ∑ m : M, q' m = 1) :
    profileTV q q' ≤ 1 := by
  rw [profileTV_def]
  have hle : ∑ m : M, |q m - q' m| ≤ ∑ m : M, (q m + q' m) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    calc |q m - q' m|
      _ ≤ |q m| + |q' m| := abs_sub (q m) (q' m)
      _ = q m + q' m := by rw [abs_of_nonneg (hq m), abs_of_nonneg (hq' m)]
  rw [Finset.sum_add_distrib, hsum, hsum'] at hle
  linarith

/-- On any two vectors with equal total mass ($\sum_m q_m = \sum_m q'_m$), every single-module
share shift $|q_m - q'_m|$ is bounded above by $\mathrm{TV}(q, q')$. -/
theorem abs_sub_le_profileTV {M : Type*} [Fintype M]
    {q q' : M → ℝ} (hsum : ∑ m : M, q m = ∑ m : M, q' m) (m : M) :
    |q m - q' m| ≤ profileTV q q' := by
  classical
  have hzero : ∑ j : M, (q j - q' j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : (q m - q' m) + ∑ j ∈ Finset.univ.erase m, (q j - q' j) = 0 := by
    have herase := Finset.add_sum_erase Finset.univ (fun j ↦ q j - q' j) (Finset.mem_univ m)
    exact herase.trans hzero
  have hrest_eq : q m - q' m = -∑ j ∈ Finset.univ.erase m, (q j - q' j) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hrest_le : |q m - q' m| ≤ ∑ j ∈ Finset.univ.erase m, |q j - q' j| := by
    rw [hrest_eq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_eq : ∑ j : M, |q j - q' j| =
      |q m - q' m| + ∑ j ∈ Finset.univ.erase m, |q j - q' j| :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ |q j - q' j|) (Finset.mem_univ m)).symm
  rw [profileTV_def]
  linarith

end ProfileTV

/-! ### `Loss` and `Loss+P` Stopping Rules and Complementary Trajectory Decisions -/

section StoppingRules

/-- Loss-only stopping trigger (`Loss`) at checkpoint index `j`: validation loss improvement
$L_{r-1} - L_r$ remains at or below $\tau_L$ for `k` (`1 ≤ k`) consecutive intervals ending at
`j`. -/
def lossTrigger (L : ℕ → ℝ) (k : ℕ) (τL : ℝ) (j : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ j ∧ ∀ i ∈ Finset.range k, L (j - i - 1) - L (j - i) ≤ τL

lemma lossTrigger_def (L : ℕ → ℝ) (k : ℕ) (τL : ℝ) (j : ℕ) :
    lossTrigger L k τL j ↔
      1 ≤ k ∧ k ≤ j ∧ ∀ i ∈ Finset.range k, L (j - i - 1) - L (j - i) ≤ τL := by rfl

/-- Pressure-informed stopping trigger (`Loss+P`) at checkpoint index `j` (with $P_0 > 0$ and
$1 \le k \le j$): requires validation loss improvement $L_{r-1} - L_r \le \tau_L$, relative
pressure-magnitude change $|P_r - P_{r-1}| / P_0 \le \tau_P$, and module-profile shift
$\mathrm{TV}(q_{\cdot, r}, q_{\cdot, r-1}) \le \tau_q$ for `k` consecutive intervals ending at
`j`. -/
def lossPressureTrigger {M : Type*} [Fintype M]
    (L P : ℕ → ℝ) (q : ℕ → M → ℝ) (k : ℕ) (τL τP τq : ℝ) (j : ℕ) : Prop :=
  0 < P 0 ∧ 1 ≤ k ∧ k ≤ j ∧ ∀ i ∈ Finset.range k,
    L (j - i - 1) - L (j - i) ≤ τL ∧
    |P (j - i) - P (j - i - 1)| / P 0 ≤ τP ∧
    profileTV (q (j - i)) (q (j - i - 1)) ≤ τq

lemma lossPressureTrigger_def {M : Type*} [Fintype M]
    (L P : ℕ → ℝ) (q : ℕ → M → ℝ) (k : ℕ) (τL τP τq : ℝ) (j : ℕ) :
    lossPressureTrigger L P q k τL τP τq j ↔
      0 < P 0 ∧ 1 ≤ k ∧ k ≤ j ∧ ∀ i ∈ Finset.range k,
        L (j - i - 1) - L (j - i) ≤ τL ∧
        |P (j - i) - P (j - i - 1)| / P 0 ≤ τP ∧
        profileTV (q (j - i)) (q (j - i - 1)) ≤ τq := by rfl

/-- Direct specialization of `lossPressureTrigger` to a sequence of backward recovery-pressure
vectors `p : ℕ → EuclideanSpace ℝ (GateIdx M d)` via `pressureMagnitude` and
`modulePressureShare`, requiring positive pressure magnitude $P_r > 0$ on `{0, …, j}` so that
every evaluated module-wise share vector $q_{\cdot, r}$ is well-defined and sums to `1`. -/
def trajectoryLossPressureTrigger {M : Type*} [Fintype M] {d : M → ℕ}
    (L : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (GateIdx M d))
    (k : ℕ) (τL τP τq : ℝ) (j : ℕ) : Prop :=
  (∀ r ≤ j, 0 < pressureMagnitude (p r)) ∧
    lossPressureTrigger L (fun r ↦ pressureMagnitude (p r)) (fun r ↦ modulePressureShare (p r))
      k τL τP τq j

lemma trajectoryLossPressureTrigger_def {M : Type*} [Fintype M] {d : M → ℕ}
    (L : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (GateIdx M d))
    (k : ℕ) (τL τP τq : ℝ) (j : ℕ) :
    trajectoryLossPressureTrigger L p k τL τP τq j ↔
      (∀ r ≤ j, 0 < pressureMagnitude (p r)) ∧
        lossPressureTrigger L (fun r ↦ pressureMagnitude (p r)) (fun r ↦ modulePressureShare (p r))
          k τL τP τq j := by rfl

/-- Checkpoint index selected by a stopping predicate `pred` under full-budget horizon `J`:
returns the earliest checkpoint $j \le J$ where `pred j` triggers, or `J` if `pred` never
triggers on `{0, …, J}`. -/
noncomputable def stoppingStep (pred : ℕ → Prop) (J : ℕ) : ℕ := by
  classical
  exact if h : ∃ j ≤ J, pred j then Nat.find h else J

lemma stoppingStep_def (pred : ℕ → Prop) (J : ℕ) :
    stoppingStep pred J = by
      classical
      exact if h : ∃ j ≤ J, pred j then Nat.find h else J := by rfl

/-- The selected stopping checkpoint never exceeds the full-budget horizon `J`. -/
theorem stoppingStep_le (pred : ℕ → Prop) (J : ℕ) :
    stoppingStep pred J ≤ J := by
  classical
  rw [stoppingStep_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- When `pred` triggers at some checkpoint `j ≤ J`, `stoppingStep pred J` satisfies `pred` and
is the earliest such checkpoint. -/
theorem stoppingStep_spec {pred : ℕ → Prop} {J : ℕ} (h : ∃ j ≤ J, pred j) :
    pred (stoppingStep pred J) ∧ ∀ j < stoppingStep pred J, ¬ pred j := by
  classical
  rw [stoppingStep_def]
  split_ifs
  refine ⟨(Nat.find_spec h).2, fun j hj hpred ↦ ?_⟩
  have hjJ : j ≤ J := le_of_lt (lt_of_lt_of_le hj (Nat.find_spec h).1)
  exact Nat.find_min h hj ⟨hjJ, hpred⟩

/-- When `pred` never triggers on `{0, …, J}`, `stoppingStep pred J` returns `J`. -/
theorem stoppingStep_eq_horizon_of_not_exists {pred : ℕ → Prop} {J : ℕ}
    (h : ¬ ∃ j ≤ J, pred j) :
    stoppingStep pred J = J := by
  classical
  rw [stoppingStep_def]
  split_ifs
  rfl

private lemma stoppingStep_eq_of_first {pred : ℕ → Prop} {j J : ℕ}
    (hjJ : j ≤ J) (hpred : pred j) (hmin : ∀ i < j, ¬ pred i) :
    stoppingStep pred J = j := by
  have hspec := stoppingStep_spec ⟨j, hjJ, hpred⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin _ hlt hspec.1
  · exact hspec.2 j hgt hpred

/-- Every checkpoint triggering `Loss+P` also triggers `Loss` at the same loss threshold
$\tau_L$. -/
theorem lossTrigger_of_lossPressureTrigger {M : Type*} [Fintype M]
    {L P : ℕ → ℝ} {q : ℕ → M → ℝ} {k : ℕ} {τL τP τq : ℝ} {j : ℕ}
    (h : lossPressureTrigger L P q k τL τP τq j) :
    lossTrigger L k τL j := by
  rw [lossPressureTrigger_def] at h
  rw [lossTrigger_def]
  exact ⟨h.2.1, h.2.2.1, fun i hi ↦ (h.2.2.2 i hi).1⟩

/-- Monotonicity of stopping time with respect to predicate implication. -/
theorem stoppingStep_mono {p₁ p₂ : ℕ → Prop} (himp : ∀ j, p₁ j → p₂ j) (J : ℕ) :
    stoppingStep p₂ J ≤ stoppingStep p₁ J := by
  classical
  rw [stoppingStep_def, stoppingStep_def]
  split_ifs with h₂ h₁ h₁
  · rcases Nat.find_spec h₁ with ⟨hj₁J, hp₁⟩
    exact Nat.find_min' h₂ (m := Nat.find h₁) ⟨hj₁J, himp _ hp₁⟩
  · exact (Nat.find_spec h₂).1
  · obtain ⟨j₁, hj₁J, hp₁⟩ := h₁
    exact False.elim (h₂ ⟨j₁, hj₁J, himp j₁ hp₁⟩)
  · exact le_rfl

/-- Under a shared loss threshold $\tau_L$, `Loss` never triggers later than `Loss+P`. -/
theorem stoppingStep_loss_le_lossPressure {M : Type*} [Fintype M]
    (L P : ℕ → ℝ) (q : ℕ → M → ℝ) (k : ℕ) (τL τP τq : ℝ) (J : ℕ) :
    stoppingStep (lossTrigger L k τL) J ≤
      stoppingStep (lossPressureTrigger L P q k τL τP τq) J :=
  stoppingStep_mono (fun _ h ↦ lossTrigger_of_lossPressureTrigger h) J

/-- Under calibrated thresholds $(\tau_L^{\mathrm{Loss}}, \tau_L^{\mathrm{Loss+P}})$, `Loss+P` is
not uniformly more aggressive or more conservative than `Loss`: there exist calibrated parameters
and trajectories on which `Loss+P` strictly advances stopping (`<`) and trajectories on which
`Loss+P` strictly delays stopping (`>`). -/
theorem exists_calibrated_advance_and_delay :
    ∃ (τL_loss τL_lossP τP τq : ℝ)
      (L_adv P_adv L_del P_del : ℕ → ℝ) (q_adv q_del : ℕ → Fin 2 → ℝ),
      stoppingStep (lossPressureTrigger L_adv P_adv q_adv 1 τL_lossP τP τq) 2 <
        stoppingStep (lossTrigger L_adv 1 τL_loss) 2 ∧
      stoppingStep (lossTrigger L_del 1 τL_loss) 2 <
        stoppingStep (lossPressureTrigger L_del P_del q_del 1 τL_lossP τP τq) 2 := by
  let L_seq : ℕ → ℝ := fun j ↦ if j = 0 then 4 else 2
  let L_flat : ℕ → ℝ := fun _ ↦ 2
  let P_fast : ℕ → ℝ := fun _ ↦ 1
  let P_slow : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 3
  let q_const : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  refine ⟨1, 2, 1 / 2, 1 / 4, L_seq, P_fast, L_flat, P_slow, q_const, q_const, ?_, ?_⟩
  · have hstepLP :
        stoppingStep (lossPressureTrigger L_seq P_fast q_const 1 2 (1 / 2) (1 / 4)) 2 = 1 := by
      refine stoppingStep_eq_of_first (by omega) ?_ (fun i hi ↦ ?_)
      · rw [lossPressureTrigger_def]
        refine ⟨by norm_num [P_fast], le_rfl, le_rfl, fun i hi ↦ ?_⟩
        rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
        simp [L_seq, P_fast, q_const]; norm_num
      · rw [Nat.lt_one_iff] at hi; subst hi
        rw [lossPressureTrigger_def]; omega
    have hstepL : stoppingStep (lossTrigger L_seq 1 1) 2 = 2 := by
      refine stoppingStep_eq_of_first le_rfl ?_ (fun i hi ↦ ?_)
      · rw [lossTrigger_def]
        refine ⟨le_rfl, by omega, fun i hi ↦ ?_⟩
        rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
        norm_num [L_seq]
      · interval_cases i
        · rw [lossTrigger_def]; omega
        · rw [lossTrigger_def]
          rintro ⟨_, _, h⟩
          have h0 := h 0 (by simp)
          norm_num [L_seq] at h0
    omega
  · have hstepLf : stoppingStep (lossTrigger L_flat 1 1) 2 = 1 := by
      refine stoppingStep_eq_of_first (by omega) ?_ (fun i hi ↦ ?_)
      · rw [lossTrigger_def]
        refine ⟨le_rfl, le_rfl, fun i hi ↦ ?_⟩
        rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
        norm_num [L_flat]
      · rw [Nat.lt_one_iff] at hi; subst hi
        rw [lossTrigger_def]; omega
    have hstepLPs :
        stoppingStep (lossPressureTrigger L_flat P_slow q_const 1 2 (1 / 2) (1 / 4)) 2 = 2 := by
      refine stoppingStep_eq_of_first le_rfl ?_ (fun i hi ↦ ?_)
      · rw [lossPressureTrigger_def]
        refine ⟨by norm_num [P_slow], le_rfl, by omega, fun i hi ↦ ?_⟩
        rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
        simp [L_flat, P_slow, q_const]
      · interval_cases i
        · rw [lossPressureTrigger_def]; omega
        · rw [lossPressureTrigger_def]
          rintro ⟨_, _, _, h⟩
          have h0 := (h 0 (by simp)).2.1
          norm_num [P_slow] at h0
    omega

/-- Any two recovery trajectories sharing the same validation loss values on `{0, …, J}` receive
the exact same stopping checkpoint under `Loss`. -/
theorem lossTrigger_invariant_of_same_loss {L₁ L₂ : ℕ → ℝ}
    (k : ℕ) (τL : ℝ) (J : ℕ) (hL : ∀ j ≤ J, L₁ j = L₂ j) :
    stoppingStep (lossTrigger L₁ k τL) J = stoppingStep (lossTrigger L₂ k τL) J := by
  classical
  have heq : ∀ j ≤ J, lossTrigger L₁ k τL j ↔ lossTrigger L₂ k τL j := by
    intro j hj
    rw [lossTrigger_def, lossTrigger_def]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    rw [hL (j - i - 1) (by omega), hL (j - i) (by omega)]
  have hex : (∃ j ≤ J, lossTrigger L₁ k τL j) ↔ (∃ j ≤ J, lossTrigger L₂ k τL j) :=
    exists_congr fun j ↦ and_congr_right (heq j)
  rw [stoppingStep_def, stoppingStep_def]
  split_ifs with h₁ h₂ h₂
  · exact Nat.find_congr' (fun {j} ↦ and_congr_right (heq j))
  · exact False.elim (h₂ (hex.mp h₁))
  · exact False.elim (h₁ (hex.mpr h₂))
  · rfl

/-- Complementary stopping information beyond scalar validation loss: there exist two recovery
trajectories sharing the **exact same** checkpoint loss sequence `L` (so `Loss` selects the exact
same checkpoint on both) on which `trajectoryLossPressureTrigger` selects strictly different
recovery checkpoints because one pressure profile has stabilized while the other continues to
reorganize across modules. -/
theorem exists_same_loss_distinct_lossPressure_stopping :
    ∃ (L : ℕ → ℝ)
      (p₁ p₂ : ℕ → EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 1)))
      (τL τP τq : ℝ),
      stoppingStep (trajectoryLossPressureTrigger L p₁ 1 τL τP τq) 2 <
        stoppingStep (trajectoryLossPressureTrigger L p₂ 1 τL τP τq) 2 := by
  let e₀ : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 1)) :=
    WithLp.toLp 2 fun k ↦ if k.1 = 0 then 1 else 0
  let e₁ : EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 1)) :=
    WithLp.toLp 2 fun k ↦ if k.1 = 1 then 1 else 0
  let L : ℕ → ℝ := fun _ ↦ 2
  let p₁ : ℕ → EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 1)) := fun _ ↦ e₀
  let p₂ : ℕ → EuclideanSpace ℝ (GateIdx (Fin 2) (fun _ ↦ 1)) :=
    fun j ↦ if j = 0 then e₀ else e₁
  refine ⟨L, p₁, p₂, 1 / 2, 1 / 4, 1 / 4, ?_⟩
  have he₀_norm : pressureMagnitude e₀ = 1 := by
    rw [pressureMagnitude_def]
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₁_norm : pressureMagnitude e₁ = 1 := by
    rw [pressureMagnitude_def]
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
      simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hp₁_pos : ∀ r : ℕ, 0 < pressureMagnitude (p₁ r) := fun _ ↦ by simp [p₁, he₀_norm]
  have hp₂_pos : ∀ r : ℕ, 0 < pressureMagnitude (p₂ r) := fun r ↦ by
    by_cases hr : r = 0 <;> simp [p₂, hr, he₀_norm, he₁_norm]
  have hstep1 :
      stoppingStep (trajectoryLossPressureTrigger L p₁ 1 (1 / 2) (1 / 4) (1 / 4)) 2 = 1 := by
    refine stoppingStep_eq_of_first (by omega) ?_ (fun i hi ↦ ?_)
    · rw [trajectoryLossPressureTrigger_def, lossPressureTrigger_def]
      refine ⟨fun r _ ↦ hp₁_pos r, hp₁_pos 0, le_rfl, le_rfl, fun i hi ↦ ?_⟩
      rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
      simp [L, p₁]
    · rw [Nat.lt_one_iff] at hi; subst hi
      rw [trajectoryLossPressureTrigger_def, lossPressureTrigger_def]; omega
  have hstep2 :
      stoppingStep (trajectoryLossPressureTrigger L p₂ 1 (1 / 2) (1 / 4) (1 / 4)) 2 = 2 := by
    refine stoppingStep_eq_of_first le_rfl ?_ (fun i hi ↦ ?_)
    · rw [trajectoryLossPressureTrigger_def, lossPressureTrigger_def]
      refine ⟨fun r _ ↦ hp₂_pos r, hp₂_pos 0, le_rfl, by omega, fun i hi ↦ ?_⟩
      rw [Finset.mem_range, Nat.lt_one_iff] at hi; subst hi
      simp [L, p₂]
    · interval_cases i
      · rw [trajectoryLossPressureTrigger_def, lossPressureTrigger_def]; omega
      · rw [trajectoryLossPressureTrigger_def, lossPressureTrigger_def]
        rintro ⟨_, _, _, _, h⟩
        have htv := (h 0 (by simp)).2.2
        have hq₀0 : modulePressureShare e₀ 0 = 1 := by
          rw [modulePressureShare_def, he₀_norm, modulePressureEnergy_def, PiLp.norm_sq_eq_of_L2]
          simp [e₀]
        have hq₁0 : modulePressureShare e₁ 0 = 0 := by
          rw [modulePressureShare_def, he₁_norm, modulePressureEnergy_def, PiLp.norm_sq_eq_of_L2]
          simp [e₁]
        have hge := abs_sub_le_profileTV (q := modulePressureShare e₁)
          (q' := modulePressureShare e₀)
          (by rw [sum_modulePressureShare_eq_one (by linarith),
                sum_modulePressureShare_eq_one (by linarith)]) 0
        rw [hq₁0, hq₀0] at hge
        norm_num at hge
        simp only [Nat.sub_zero, Nat.reduceSub, p₂, one_ne_zero, ↓reduceIte] at htv
        linarith
  omega

end StoppingRules

end Papers.arxiv_2610_05504
