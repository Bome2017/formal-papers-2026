module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Similarity Random Moran IFS: Configuration, Thresholds, and Envelope

Foundational configuration `TwoSimConfig`, cumulative probability weights `S`, weighted exponents
`T`, log-ratio curves `f_j`, threshold curves, condition index `condIdx`, fixed-point equation
for `G_p`, and continuity of `M(p) = max_j f_j(p)` on `(0, 1)`.

## Main declarations

- `TwoSimConfig`: ordered family of `L` two-similarity IFSs with contraction exponents `α`, `β`,
  base `a ∈ (0, 1)`, selection weights `π`, and threshold count `N`.
- `TwoSimConfig.S`, `TwoSimConfig.T`, `TwoSimConfig.f`, `TwoSimConfig.threshold`,
  `TwoSimConfig.condIdx`, `TwoSimConfig.G`, `TwoSimConfig.M`, `TwoSimConfig.θj`: log-ratio
  functions, threshold curves, condition index, dimension map `G`, and upper envelope `M`.
- `TwoSimConfig.M_eq_sup_f`, `TwoSimConfig.G_fixedPoint_iff`, `TwoSimConfig.continuousOn_M`:
  identification of `M(p)` with `max_j f_j(p)` and fixed-point characterization.

## Source correspondence

Formalizes Section 6.1 (`\label{sec:algorithm}`, lines 1579–1758) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

None.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2604_09899.TwoSimilarities

/-- Configuration of `L` finite IFSs, each consisting of two similarities with contraction factors
`a ^ (α i)` and `a ^ (β i)` (`0 < a < 1`), chosen with probabilities `π i > 0`, ordered so that
`i ↦ β i - α i` is strictly decreasing with `β i - α i ≥ 0` for `i < N` and `β i - α i < 0` for
`i ≥ N` (`1 ≤ N ≤ L`). -/
structure TwoSimConfig where
  /-- Number of IFSs. -/
  L : ℕ
  /-- At least one IFS is present. -/
  hL : 0 < L
  /-- Common contraction base in `(0, 1)`. -/
  a : ℝ
  /-- Positivity of the base `a`. -/
  ha_pos : 0 < a
  /-- Strict upper bound `a < 1`. -/
  ha_lt_one : a < 1
  /-- Left contraction exponents `α i > 0`. -/
  α : Fin L → ℝ
  /-- Right contraction exponents `β i > 0`. -/
  β : Fin L → ℝ
  /-- Positivity of left exponents. -/
  hα : ∀ i, 0 < α i
  /-- Positivity of right exponents. -/
  hβ : ∀ i, 0 < β i
  /-- Probability weights `π i > 0` for choosing the `i`-th IFS. -/
  π : Fin L → ℝ
  /-- Positivity of selection probabilities. -/
  hπ_pos : ∀ i, 0 < π i
  /-- Normalization of selection probabilities. -/
  hπ_sum : ∑ i, π i = 1
  /-- Strict decrease of exponent differences `i ↦ β i - α i`. -/
  strictAnti_diff : StrictAnti (fun i ↦ β i - α i)
  /-- Count of indices with `β i - α i ≥ 0` (`1 ≤ N ≤ L`). -/
  N : ℕ
  /-- At least one index has `β i - α i ≥ 0`. -/
  hN_pos : 1 ≤ N
  /-- `N` does not exceed the number of IFSs `L`. -/
  hN_le : N ≤ L
  /-- Nonnegativity of `β i - α i` for `i < N`. -/
  diff_nonneg : ∀ i : Fin L, (i : ℕ) < N → 0 ≤ β i - α i
  /-- Strict negativity of `β i - α i` for `N ≤ i`. -/
  diff_neg : ∀ i : Fin L, N ≤ (i : ℕ) → β i - α i < 0

namespace TwoSimConfig

variable (cfg : TwoSimConfig)

/-- Cumulative probability weight `S j = ∑_{i < j} π i` for `j ∈ {0, ..., L}`. -/
def S (j : Fin (cfg.L + 1)) : ℝ :=
  ∑ i : Fin cfg.L, if (i : ℕ) < j then cfg.π i else 0

/-- Weighted contraction exponent `T j = ∑_{i < j} α i π i + ∑_{i ≥ j} β i π i`. -/
def T (j : Fin (cfg.L + 1)) : ℝ :=
  ∑ i : Fin cfg.L, if (i : ℕ) < j then cfg.α i * cfg.π i else cfg.β i * cfg.π i

/-- The `j`-th log-ratio function `f_j(p) = (S_j log p + (1 - S_j) log(1 - p)) / (T_j log a)`. -/
noncomputable def f (j : Fin (cfg.L + 1)) (p : ℝ) : ℝ :=
  (cfg.S j * Real.log p + (1 - cfg.S j) * Real.log (1 - p)) / (cfg.T j * Real.log cfg.a)

/-- The `i`-th threshold curve `θ ↦ 1 / (1 + a ^ ((β i - α i) θ))`. -/
noncomputable def threshold (i : Fin cfg.L) (θ : ℝ) : ℝ :=
  1 / (1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ))

/-- Condition index `condIdx p θ ∈ {0, ..., L}` counting `i : Fin L` with `p ≤ threshold i θ`. -/
noncomputable def condIdx (p θ : ℝ) : Fin (cfg.L + 1) :=
  let _ := Classical.decPred (fun i : Fin cfg.L ↦ p ≤ cfg.threshold i θ)
  ⟨((Finset.univ : Finset (Fin cfg.L)).filter (fun i ↦ p ≤ cfg.threshold i θ)).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin cfg.L))
        (fun i ↦ p ≤ cfg.threshold i θ))⟩

/-- Dimension function `G_p(θ) = f_{condIdx(p, θ)}(p)`. -/
noncomputable def G (p θ : ℝ) : ℝ := cfg.f (cfg.condIdx p θ) p

/-- Upper envelope `M(p) = sup_{θ ≥ 0} G_p(θ)`. -/
noncomputable def M (p : ℝ) : ℝ := sSup (cfg.G p '' Ici (0 : ℝ))

/-- Inverse threshold function `θ_i(p) = log((1 - p) / p) / ((β_i - α_i) log a)`. -/
noncomputable def θj (i : Fin cfg.L) (p : ℝ) : ℝ :=
  Real.log ((1 - p) / p) / ((cfg.β i - cfg.α i) * Real.log cfg.a)

lemma S_def (j : Fin (cfg.L + 1)) :
    cfg.S j = ∑ i : Fin cfg.L, if (i : ℕ) < j then cfg.π i else 0 := rfl

lemma T_def (j : Fin (cfg.L + 1)) :
    cfg.T j = ∑ i : Fin cfg.L, if (i : ℕ) < j then cfg.α i * cfg.π i else cfg.β i * cfg.π i := rfl

lemma f_def (j : Fin (cfg.L + 1)) (p : ℝ) :
    cfg.f j p =
      (cfg.S j * Real.log p + (1 - cfg.S j) * Real.log (1 - p)) / (cfg.T j * Real.log cfg.a) := rfl

lemma threshold_def (i : Fin cfg.L) (θ : ℝ) :
    cfg.threshold i θ = 1 / (1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ)) := rfl

lemma G_def (p θ : ℝ) : cfg.G p θ = cfg.f (cfg.condIdx p θ) p := rfl

lemma M_def (p : ℝ) : cfg.M p = sSup (cfg.G p '' Ici (0 : ℝ)) := rfl

lemma θj_def (i : Fin cfg.L) (p : ℝ) :
    cfg.θj i p = Real.log ((1 - p) / p) / ((cfg.β i - cfg.α i) * Real.log cfg.a) := rfl

/-! ### Elementary properties of `log a`, `S`, and `T` -/

lemma log_a_neg : Real.log cfg.a < 0 := Real.log_neg cfg.ha_pos cfg.ha_lt_one

lemma pred_N_lt_L : cfg.N - 1 < cfg.L := by have := cfg.hN_pos; have := cfg.hN_le; omega

lemma pred_N_lt_succ : cfg.N - 1 < cfg.L + 1 := Nat.lt_succ_of_lt cfg.pred_N_lt_L

lemma pred_L_lt_L : cfg.L - 1 < cfg.L := by have := cfg.hL; omega

private lemma diff_pos_of_lt_pred_N {i : Fin cfg.L} (hi : (i : ℕ) + 1 < cfg.N) :
    0 < cfg.β i - cfg.α i := by
  have hlt : i < ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ := by change (i : ℕ) < cfg.N - 1; omega
  exact lt_of_le_of_lt
    (cfg.diff_nonneg ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ (by dsimp; have := cfg.hN_pos; omega))
    (cfg.strictAnti_diff hlt)

private lemma sum_ite_lt_step (u v : Fin cfg.L → ℝ) {j : ℕ} (hj : j < cfg.L) :
    (∑ i : Fin cfg.L, if (i : ℕ) < j + 1 then u i else v i) -
      (∑ i : Fin cfg.L, if (i : ℕ) < j then u i else v i) = u ⟨j, hj⟩ - v ⟨j, hj⟩ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h)
    by_cases h : (i : ℕ) < j
    · simp [h, show (i : ℕ) < j + 1 by omega]
    · simp [h, show ¬ ((i : ℕ) < j + 1) by omega]
  · simp

@[simp, grind =] lemma S_zero : cfg.S 0 = 0 := by simp [S_def]

@[simp, grind =] lemma S_last : cfg.S ⟨cfg.L, Nat.lt_succ_self _⟩ = 1 := by
  rw [S_def, ← cfg.hπ_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- Recurrence `S (j + 1) = S j + π j`. -/
lemma S_step {j : ℕ} (hj : j < cfg.L) :
    cfg.S ⟨j + 1, Nat.succ_lt_succ hj⟩ = cfg.S ⟨j, Nat.lt_succ_of_lt hj⟩ + cfg.π ⟨j, hj⟩ := by
  rw [S_def, S_def]; have h := cfg.sum_ite_lt_step cfg.π (fun _ ↦ 0) hj; simp only [sub_zero] at h
  linarith

/-- `S` is strictly increasing on `Fin (L + 1)`. -/
lemma strictMono_S : StrictMono cfg.S := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  change cfg.S ⟨j, Nat.lt_succ_of_lt j.isLt⟩ < cfg.S ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩
  rw [cfg.S_step j.isLt]; linarith [cfg.hπ_pos ⟨j, j.isLt⟩]

lemma S_nonneg (j : Fin (cfg.L + 1)) : 0 ≤ cfg.S j :=
  cfg.S_zero ▸ cfg.strictMono_S.monotone (Fin.zero_le j)

lemma S_le_one (j : Fin (cfg.L + 1)) : cfg.S j ≤ 1 :=
  cfg.S_last ▸ cfg.strictMono_S.monotone (Fin.le_last j)

lemma S_pos_of_pos {j : Fin (cfg.L + 1)} (hj : 0 < (j : ℕ)) : 0 < cfg.S j :=
  cfg.S_zero ▸ cfg.strictMono_S hj

lemma S_lt_one_of_lt {j : Fin (cfg.L + 1)} (hj : (j : ℕ) < cfg.L) : cfg.S j < 1 :=
  cfg.S_last ▸ cfg.strictMono_S hj

lemma one_sub_S_eq (j : Fin (cfg.L + 1)) :
    1 - cfg.S j = ∑ i : Fin cfg.L, if (i : ℕ) < j then 0 else cfg.π i := by
  rw [← cfg.hπ_sum, S_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- Every `T j` is strictly positive. -/
lemma T_pos (j : Fin (cfg.L + 1)) : 0 < cfg.T j :=
  Finset.sum_pos (fun i _ ↦ by
    split_ifs
    · exact mul_pos (cfg.hα i) (cfg.hπ_pos i)
    · exact mul_pos (cfg.hβ i) (cfg.hπ_pos i)) ⟨⟨0, cfg.hL⟩, Finset.mem_univ _⟩

lemma T_mul_log_a_neg (j : Fin (cfg.L + 1)) : cfg.T j * Real.log cfg.a < 0 :=
  mul_neg_of_pos_of_neg (cfg.T_pos j) cfg.log_a_neg

/-- Step identity `T (j + 1) = T j + (α j - β j) * π j`. -/
lemma T_step {j : ℕ} (hj : j < cfg.L) :
    cfg.T ⟨j + 1, Nat.succ_lt_succ hj⟩ =
      cfg.T ⟨j, Nat.lt_succ_of_lt hj⟩ + (cfg.α ⟨j, hj⟩ - cfg.β ⟨j, hj⟩) * cfg.π ⟨j, hj⟩ := by
  rw [T_def, T_def]
  have h := cfg.sum_ite_lt_step (fun i ↦ cfg.α i * cfg.π i) (fun i ↦ cfg.β i * cfg.π i) hj
  linarith [sub_mul (cfg.α ⟨j, hj⟩) (cfg.β ⟨j, hj⟩) (cfg.π ⟨j, hj⟩)]

/-- For `j < N`, `T (j + 1) ≤ T j`. -/
lemma T_le_of_lt_N {j : ℕ} (hj : j < cfg.N) :
    cfg.T ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hj cfg.hN_le)⟩ ≤
      cfg.T ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hj cfg.hN_le)⟩ := by
  have hjL := lt_of_lt_of_le hj cfg.hN_le
  rw [cfg.T_step hjL]
  have := mul_nonpos_of_nonpos_of_nonneg (show cfg.α ⟨j, hjL⟩ - cfg.β ⟨j, hjL⟩ ≤ 0 by
    linarith [cfg.diff_nonneg ⟨j, hjL⟩ hj]) (cfg.hπ_pos ⟨j, hjL⟩).le
  linarith

private lemma T_lt_of_lt_pred_N {j : ℕ} (hj : j + 1 < cfg.N) :
    cfg.T ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le (Nat.lt_of_succ_lt hj) cfg.hN_le)⟩ <
      cfg.T ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le (Nat.lt_of_succ_lt hj) cfg.hN_le)⟩ := by
  have hjL := lt_of_lt_of_le (Nat.lt_of_succ_lt hj) cfg.hN_le
  rw [cfg.T_step hjL]
  have := mul_neg_of_neg_of_pos (show cfg.α ⟨j, hjL⟩ - cfg.β ⟨j, hjL⟩ < 0 by
    linarith [cfg.diff_pos_of_lt_pred_N (i := ⟨j, hjL⟩) hj]) (cfg.hπ_pos ⟨j, hjL⟩)
  linarith

/-- For `N ≤ j < L`, `T j < T (j + 1)` strictly. -/
lemma T_lt_of_ge_N {j : ℕ} (hjN : cfg.N ≤ j) (hjL : j < cfg.L) :
    cfg.T ⟨j, Nat.lt_succ_of_lt hjL⟩ < cfg.T ⟨j + 1, Nat.succ_lt_succ hjL⟩ := by
  rw [cfg.T_step hjL]
  have := mul_pos (show 0 < cfg.α ⟨j, hjL⟩ - cfg.β ⟨j, hjL⟩ by
    linarith [cfg.diff_neg ⟨j, hjL⟩ hjN]) (cfg.hπ_pos ⟨j, hjL⟩)
  linarith

/-- Equality `T (N - 1) = T N` holds if and only if `α (N - 1) = β (N - 1)`. -/
lemma T_pred_N_eq_iff :
    cfg.T ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ = cfg.T ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ ↔
      cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ = cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ := by
  have hstep := cfg.T_step cfg.pred_N_lt_L
  have hidx : (⟨cfg.N - 1 + 1, Nat.succ_lt_succ cfg.pred_N_lt_L⟩ : Fin (cfg.L + 1)) =
      ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ := by ext; simp; have := cfg.hN_pos; omega
  rw [hidx] at hstep
  constructor
  · intro heq
    have h0 : (cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ - cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩) *
        cfg.π ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (cfg.hπ_pos _).ne')
  · intro heq; rw [hstep, heq, sub_self, zero_mul, add_zero]

lemma T_N_lt_of_gt {j : Fin (cfg.L + 1)} (hj : cfg.N < (j : ℕ)) :
    cfg.T ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ < cfg.T j := by
  obtain ⟨k, hk⟩ := j; dsimp at hj
  induction k with
  | zero => omega
  | succ m ih =>
    have hmL : m < cfg.L := by omega
    by_cases hEq : m = cfg.N
    · subst hEq; exact cfg.T_lt_of_ge_N le_rfl hmL
    · exact lt_trans (ih (Nat.lt_succ_of_lt hmL) (by omega)) (cfg.T_lt_of_ge_N (by omega) hmL)

lemma T_pred_N_lt_of_lt {j : Fin (cfg.L + 1)} (hj : (j : ℕ) < cfg.N - 1) :
    cfg.T ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ < cfg.T j := by
  obtain ⟨k, hk⟩ := j; dsimp at hj; have hNL := cfg.hN_le; have hNp := cfg.hN_pos
  have hd : ∀ d : ℕ, (hle : k + d ≤ cfg.N - 1) → 0 < d →
      cfg.T ⟨k + d, by omega⟩ < cfg.T ⟨k, hk⟩ := by
    intro d; induction d with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hle _
      by_cases hm : m = 0
      · subst hm; simpa using cfg.T_lt_of_lt_pred_N (j := k) (by omega)
      · exact lt_trans (cfg.T_lt_of_lt_pred_N (j := k + m) (by omega)) (ih (by omega) (by omega))
  have h := hd (cfg.N - 1 - k) (by omega) (by omega)
  rwa [show (⟨k + (cfg.N - 1 - k), by omega⟩ : Fin (cfg.L + 1)) = ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ by
    ext; dsimp; omega] at h

lemma T_N_le (j : Fin (cfg.L + 1)) :
    cfg.T ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ ≤ cfg.T j := by
  have hNp := cfg.hN_pos; have hNL := cfg.hN_le
  have hpred : cfg.T ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ ≤
      cfg.T ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ := by
    have h := cfg.T_le_of_lt_N (j := cfg.N - 1) (by omega)
    rwa [show (⟨cfg.N - 1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le (by omega) cfg.hN_le)⟩ :
      Fin (cfg.L + 1)) = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ by ext; dsimp; omega] at h
  by_cases h1 : (j : ℕ) < cfg.N - 1
  · exact le_trans hpred (cfg.T_pred_N_lt_of_lt h1).le
  · by_cases h2 : (j : ℕ) = cfg.N - 1
    · rwa [show j = ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ from Fin.ext h2]
    · by_cases h3 : (j : ℕ) = cfg.N
      · rw [show j = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ from Fin.ext h3]
      · exact (cfg.T_N_lt_of_gt (by omega)).le

/-! ### Thresholds, `condIdx`, and `θj` characterizations -/

lemma threshold_denom_pos (i : Fin cfg.L) (θ : ℝ) :
    0 < 1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ) := by
  linarith [Real.rpow_pos_of_pos cfg.ha_pos ((cfg.β i - cfg.α i) * θ)]

/-- Every `threshold i θ` lies in `(0, 1)`. -/
lemma threshold_mem_Ioo (i : Fin cfg.L) (θ : ℝ) : cfg.threshold i θ ∈ Ioo (0 : ℝ) 1 := by
  rw [threshold_def]
  refine ⟨div_pos one_pos (cfg.threshold_denom_pos i θ),
    (div_lt_one (cfg.threshold_denom_pos i θ)).mpr ?_⟩
  linarith [Real.rpow_pos_of_pos cfg.ha_pos ((cfg.β i - cfg.α i) * θ)]

/-- For `θ ≥ 0`, `i ↦ threshold i θ` is antitone. -/
lemma antitone_threshold {θ : ℝ} (hθ : 0 ≤ θ) : Antitone (fun i ↦ cfg.threshold i θ) := by
  intro i k hik; dsimp only; rw [threshold_def, threshold_def,
    one_div_le_one_div (cfg.threshold_denom_pos k θ) (cfg.threshold_denom_pos i θ)]
  linarith [Real.rpow_le_rpow_of_exponent_ge cfg.ha_pos cfg.ha_lt_one.le
    (mul_le_mul_of_nonneg_right (cfg.strictAnti_diff.antitone hik) hθ)]

/-- For `θ > 0`, `i ↦ threshold i θ` is strictly decreasing. -/
lemma strictAnti_threshold {θ : ℝ} (hθ : 0 < θ) : StrictAnti (fun i ↦ cfg.threshold i θ) := by
  intro i k hik; dsimp only; rw [threshold_def, threshold_def,
    one_div_lt_one_div (cfg.threshold_denom_pos k θ) (cfg.threshold_denom_pos i θ)]
  linarith [Real.rpow_lt_rpow_of_exponent_gt cfg.ha_pos cfg.ha_lt_one
    (mul_lt_mul_of_pos_right (cfg.strictAnti_diff hik) hθ)]

/-- For `i < N` and `θ ≥ 0`, `1 / 2 ≤ threshold i θ`. -/
lemma half_le_threshold_of_lt_N {i : Fin cfg.L} (hi : (i : ℕ) < cfg.N) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 : ℝ) / 2 ≤ cfg.threshold i θ := by
  rw [threshold_def, one_div_le_one_div (by norm_num) (cfg.threshold_denom_pos i θ)]
  linarith [Real.rpow_le_one cfg.ha_pos.le cfg.ha_lt_one.le (mul_nonneg (cfg.diff_nonneg i hi) hθ)]

/-- For `N ≤ i` and `θ ≥ 0`, `threshold i θ ≤ 1 / 2`. -/
lemma threshold_le_half_of_ge_N {i : Fin cfg.L} (hi : cfg.N ≤ (i : ℕ)) {θ : ℝ} (hθ : 0 ≤ θ) :
    cfg.threshold i θ ≤ (1 : ℝ) / 2 := by
  rw [threshold_def, one_div_le_one_div (cfg.threshold_denom_pos i θ) (by norm_num)]
  have := Real.rpow_le_rpow_of_exponent_ge cfg.ha_pos cfg.ha_lt_one.le
    (mul_nonpos_of_nonpos_of_nonneg (cfg.diff_neg i hi).le hθ)
  rw [Real.rpow_zero] at this; linarith

/-- For `N ≤ i` and `θ > 0`, `threshold i θ < 1 / 2`. -/
lemma threshold_lt_half_of_ge_N {i : Fin cfg.L} (hi : cfg.N ≤ (i : ℕ)) {θ : ℝ} (hθ : 0 < θ) :
    cfg.threshold i θ < (1 : ℝ) / 2 := by
  rw [threshold_def, one_div_lt_one_div (cfg.threshold_denom_pos i θ) (by norm_num)]
  have := Real.rpow_lt_rpow_of_exponent_gt cfg.ha_pos cfg.ha_lt_one
    (mul_neg_of_neg_of_pos (cfg.diff_neg i hi) hθ)
  rw [Real.rpow_zero] at this; linarith

lemma le_threshold_iff_log {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (i : Fin cfg.L) (θ : ℝ) :
    p ≤ cfg.threshold i θ ↔
      Real.log p - θ * cfg.α i * Real.log cfg.a ≤
        Real.log (1 - p) - θ * cfg.β i * Real.log cfg.a := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  rw [threshold_def, le_div_iff₀ (cfg.threshold_denom_pos i θ)]
  have h1 : p * (1 + cfg.a ^ ((cfg.β i - cfg.α i) * θ)) ≤ 1 ↔
      cfg.a ^ ((cfg.β i - cfg.α i) * θ) ≤ (1 - p) / p := by
    rw [le_div_iff₀ hp.1]; constructor <;> intro h <;> linarith
  rw [h1, ← Real.log_le_log_iff (Real.rpow_pos_of_pos cfg.ha_pos _) (div_pos hp1 hp.1),
    Real.log_rpow cfg.ha_pos, Real.log_div hp1.ne' hp.1.ne']
  constructor <;> intro h <;> linarith

/-- Characterization of `i < condIdx p θ` for `θ ≥ 0`: `i < condIdx p θ ↔ p ≤ threshold i θ`. -/
lemma lt_condIdx_iff {p θ : ℝ} (hθ : 0 ≤ θ) (i : Fin cfg.L) :
    (i : ℕ) < (cfg.condIdx p θ : ℕ) ↔ p ≤ cfg.threshold i θ := by
  classical
  have hanti := cfg.antitone_threshold hθ
  set s : Finset (Fin cfg.L) :=
    (Finset.univ : Finset (Fin cfg.L)).filter (fun k ↦ p ≤ cfg.threshold k θ)
  have hcard : (cfg.condIdx p θ : ℕ) = s.card := by simp only [condIdx, s]
  rw [hcard]
  have hsub : s ⊆ (Finset.univ : Finset (Fin cfg.L)).filter
      (fun k : Fin cfg.L ↦ (k : ℕ) < s.card) := by
    intro k hk
    have hk' : p ≤ cfg.threshold k θ := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := Finset.card_le_card (show Finset.Iic k ⊆ s from fun a ha ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans hk' (hanti (Finset.mem_Iic.mp ha)))
    rw [Fin.card_Iic] at hle; omega
  have hs_eq :
      s = (Finset.univ : Finset (Fin cfg.L)).filter (fun k : Fin cfg.L ↦ (k : ℕ) < s.card) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hleL : s.card ≤ cfg.L := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin cfg.L))
        (fun k ↦ p ≤ cfg.threshold k θ)
    have hlt_card :
        ((Finset.univ : Finset (Fin cfg.L)).filter (fun k : Fin cfg.L ↦ (k : ℕ) < s.card)).card =
          s.card := by
      conv_rhs => rw [← Finset.card_range s.card]
      refine Finset.card_bij (fun (k : Fin cfg.L) _ ↦ (k : ℕ))
        (fun k hk ↦ Finset.mem_range.mpr (by simpa using hk))
        (fun _ _ _ _ heq ↦ Fin.ext heq)
        (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hleL⟩, by
          simp [Finset.mem_range.mp hb], rfl⟩)
    omega
  have hi' : i ∈ s ↔ (i : ℕ) < s.card := by conv_lhs => rw [hs_eq]; simp
  exact hi'.symm.trans (by simp [s])

/-- Matching Condition `j`: for `θ ≥ 0`, `condIdx p θ = j` holds iff `p ≤ threshold i θ` for all
`i < j` and `threshold i θ < p` for all `i ≥ j`. -/
lemma condIdx_eq_iff {p θ : ℝ} (hθ : 0 ≤ θ) (j : Fin (cfg.L + 1)) :
    cfg.condIdx p θ = j ↔
      (∀ i : Fin cfg.L, (i : ℕ) < j → p ≤ cfg.threshold i θ) ∧
      (∀ i : Fin cfg.L, (j : ℕ) ≤ i → cfg.threshold i θ < p) := by
  constructor
  · rintro rfl
    exact ⟨fun i hi ↦ (cfg.lt_condIdx_iff hθ i).mp hi,
      fun i hi ↦ not_le.mp fun hle ↦ not_lt.mpr hi ((cfg.lt_condIdx_iff hθ i).mpr hle)⟩
  · rintro ⟨h1, h2⟩; ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ ((cfg.lt_condIdx_iff hθ ⟨cfg.condIdx p θ, by omega⟩).mpr (h1 _ hlt))
    · linarith [h2 ⟨j, by omega⟩ le_rfl, (cfg.lt_condIdx_iff hθ ⟨j, by omega⟩).mp hgt]

/-- Explicit boundary form of Condition `j` (`1 ≤ j < L`): `condIdx p θ = j` iff
`threshold j θ < p ≤ threshold (j - 1) θ`. -/
lemma condIdx_eq_iff_between {p θ : ℝ} (hθ : 0 ≤ θ) {j : Fin (cfg.L + 1)}
    (hj0 : 0 < (j : ℕ)) (hjL : (j : ℕ) < cfg.L) :
    cfg.condIdx p θ = j ↔
      cfg.threshold ⟨j, hjL⟩ θ < p ∧ p ≤ cfg.threshold ⟨(j : ℕ) - 1, by omega⟩ θ := by
  rw [cfg.condIdx_eq_iff hθ]; have hanti := cfg.antitone_threshold hθ
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ⟨j, hjL⟩ le_rfl, h1 ⟨(j : ℕ) - 1, by omega⟩ (by dsimp; omega)⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨fun i hi ↦ le_trans hhi (hanti (show i ≤ ⟨(j : ℕ) - 1, by omega⟩ by
        change (i : ℕ) ≤ (j : ℕ) - 1; omega)),
      fun i hi ↦ lt_of_le_of_lt (hanti (show ⟨j, hjL⟩ ≤ i from hi)) hlo⟩⟩

/-- Boundary form of Condition `0`: `condIdx p θ = 0 ↔ threshold 0 θ < p`. -/
lemma condIdx_eq_zero_iff {p θ : ℝ} (hθ : 0 ≤ θ) :
    cfg.condIdx p θ = 0 ↔ cfg.threshold ⟨0, cfg.hL⟩ θ < p := by
  rw [cfg.condIdx_eq_iff hθ]; have hanti := cfg.antitone_threshold hθ
  exact ⟨fun ⟨_, h2⟩ ↦ h2 ⟨0, cfg.hL⟩ (Nat.zero_le _), fun h ↦
    ⟨fun i hi ↦ by simp at hi,
      fun i _ ↦ lt_of_le_of_lt (hanti (show (⟨0, cfg.hL⟩ : Fin cfg.L) ≤ i from Nat.zero_le _)) h⟩⟩

/-- Boundary form of Condition `L`: `condIdx p θ = L ↔ p ≤ threshold (L - 1) θ`. -/
lemma condIdx_eq_last_iff {p θ : ℝ} (hθ : 0 ≤ θ) :
    cfg.condIdx p θ = ⟨cfg.L, Nat.lt_succ_self _⟩ ↔
      p ≤ cfg.threshold ⟨cfg.L - 1, cfg.pred_L_lt_L⟩ θ := by
  rw [cfg.condIdx_eq_iff hθ]; have hanti := cfg.antitone_threshold hθ
  exact ⟨fun ⟨h1, _⟩ ↦ h1 ⟨cfg.L - 1, cfg.pred_L_lt_L⟩ (by dsimp; have := cfg.hL; omega),
    fun h ↦ ⟨fun i _ ↦ le_trans h (hanti (show i ≤ ⟨cfg.L - 1, cfg.pred_L_lt_L⟩ by
        change (i : ℕ) ≤ cfg.L - 1; have := i.isLt; omega)),
      fun i hi ↦ absurd hi (not_le.mpr i.isLt)⟩⟩

/-- For `p = 1/2` and `θ > 0`, Condition `N` holds (`condIdx (1/2) θ = N`). -/
lemma condIdx_half_of_pos {θ : ℝ} (hθ : 0 < θ) :
    cfg.condIdx (1 / 2) θ = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ :=
  (cfg.condIdx_eq_iff hθ.le _).mpr
    ⟨fun _ hi ↦ cfg.half_le_threshold_of_lt_N hi hθ.le,
      fun _ hi ↦ cfg.threshold_lt_half_of_ge_N hi hθ⟩

lemma N_le_condIdx_of_lt_half {p θ : ℝ} (hp : p < 1 / 2) (hθ : 0 ≤ θ) :
    cfg.N ≤ (cfg.condIdx p θ : ℕ) := by
  by_contra hlt; push Not at hlt
  have hiL := lt_of_lt_of_le hlt cfg.hN_le
  exact lt_irrefl _ ((cfg.lt_condIdx_iff hθ ⟨cfg.condIdx p θ, hiL⟩).mpr
    (le_trans hp.le (cfg.half_le_threshold_of_lt_N hlt hθ)))

lemma condIdx_le_N_of_gt_half {p θ : ℝ} (hp : 1 / 2 < p) (hθ : 0 ≤ θ) :
    (cfg.condIdx p θ : ℕ) ≤ cfg.N := by
  by_contra hgt; push Not at hgt
  have hNL : cfg.N < cfg.L := by have := (cfg.condIdx p θ).isLt; omega
  linarith [cfg.threshold_le_half_of_ge_N (i := ⟨cfg.N, hNL⟩) le_rfl hθ,
    (cfg.lt_condIdx_iff hθ ⟨cfg.N, hNL⟩).mp hgt]

private lemma le_threshold_iff_θj_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : Fin cfg.L}
    (hdiff : 0 < cfg.β i - cfg.α i) (θ : ℝ) :
    p ≤ cfg.threshold i θ ↔ cfg.θj i p ≤ θ := by
  rw [cfg.le_threshold_iff_log hp, θj_def, Real.log_div (sub_pos.mpr hp.2).ne' hp.1.ne',
    div_le_iff_of_neg (mul_neg_of_pos_of_neg hdiff cfg.log_a_neg)]
  constructor <;> intro h <;> linarith

private lemma le_threshold_iff_le_θj {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : Fin cfg.L}
    (hdiff : cfg.β i - cfg.α i < 0) (θ : ℝ) :
    p ≤ cfg.threshold i θ ↔ θ ≤ cfg.θj i p := by
  rw [cfg.le_threshold_iff_log hp, θj_def, Real.log_div (sub_pos.mpr hp.2).ne' hp.1.ne',
    le_div_iff₀ (mul_pos_of_neg_of_neg hdiff cfg.log_a_neg)]
  constructor <;> intro h <;> linarith

/-- Condition `j` via `θj` for `p < 1/2` and `N < j < L`:
`condIdx p θ = j ↔ θ_j(p) < θ ≤ θ_{j-1}(p)`. -/
lemma condIdx_eq_iff_θj_lt_half {p θ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hθ : 0 ≤ θ)
    {j : Fin (cfg.L + 1)} (hjN : cfg.N < (j : ℕ)) (hjL : (j : ℕ) < cfg.L) :
    cfg.condIdx p θ = j ↔
      cfg.θj ⟨j, hjL⟩ p < θ ∧ θ ≤ cfg.θj ⟨(j : ℕ) - 1, by omega⟩ p := by
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  rw [cfg.condIdx_eq_iff_between hθ (by omega) hjL, ← not_le (a := p),
    cfg.le_threshold_iff_le_θj hpIoo (cfg.diff_neg ⟨j, hjL⟩ (by dsimp; omega)), not_le,
    cfg.le_threshold_iff_le_θj hpIoo (cfg.diff_neg ⟨(j : ℕ) - 1, by omega⟩ (by dsimp; omega))]

/-- Condition `N` via `θj` for `p < 1/2` when `N < L`: `condIdx p θ = N ↔ θ_N(p) < θ`. -/
lemma condIdx_eq_N_iff_θj_lt_half {p θ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hθ : 0 ≤ θ)
    (hNL : cfg.N < cfg.L) :
    cfg.condIdx p θ = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ ↔ cfg.θj ⟨cfg.N, hNL⟩ p < θ := by
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hNpos : 0 < (⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ : Fin (cfg.L + 1)).1 := cfg.hN_pos
  rw [cfg.condIdx_eq_iff_between hθ hNpos hNL, ← not_le (a := p),
    cfg.le_threshold_iff_le_θj hpIoo (cfg.diff_neg ⟨cfg.N, hNL⟩ le_rfl), not_le]
  exact and_iff_left (le_trans hp.le (cfg.half_le_threshold_of_lt_N
    (by dsimp; have := cfg.hN_pos; omega) hθ))

/-- Condition `L` via `θj` for `p < 1/2` when `N < L`: `condIdx p θ = L ↔ θ ≤ θ_{L-1}(p)`. -/
lemma condIdx_eq_last_iff_θj_lt_half {p θ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hθ : 0 ≤ θ)
    (hNL : cfg.N < cfg.L) :
    cfg.condIdx p θ = ⟨cfg.L, Nat.lt_succ_self _⟩ ↔ θ ≤ cfg.θj ⟨cfg.L - 1, cfg.pred_L_lt_L⟩ p := by
  rw [cfg.condIdx_eq_last_iff hθ]
  exact cfg.le_threshold_iff_le_θj ⟨hp0, by linarith⟩
    (cfg.diff_neg ⟨cfg.L - 1, cfg.pred_L_lt_L⟩ (by dsimp; omega)) θ

/-- Condition `j` via `θj` for `1/2 < p` and `1 ≤ j ≤ N - 1` (with `β_j - α_j > 0`):
`condIdx p θ = j ↔ θ_{j-1}(p) ≤ θ < θ_j(p)`. -/
lemma condIdx_eq_iff_θj_gt_half {p θ : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hθ : 0 ≤ θ)
    {j : Fin (cfg.L + 1)} (hj0 : 0 < (j : ℕ)) (hjN : (j : ℕ) < cfg.N)
    (hdiff : 0 < cfg.β ⟨j, lt_of_lt_of_le hjN cfg.hN_le⟩ -
      cfg.α ⟨j, lt_of_lt_of_le hjN cfg.hN_le⟩) :
    cfg.condIdx p θ = j ↔
      cfg.θj ⟨(j : ℕ) - 1, by omega⟩ p ≤ θ ∧ θ < cfg.θj ⟨j, lt_of_lt_of_le hjN cfg.hN_le⟩ p := by
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hp1⟩
  rw [cfg.condIdx_eq_iff_between hθ hj0 (lt_of_lt_of_le hjN cfg.hN_le), ← not_le (a := p),
    cfg.le_threshold_iff_θj_le hpIoo hdiff, not_le,
    cfg.le_threshold_iff_θj_le hpIoo
      (cfg.diff_pos_of_lt_pred_N (i := ⟨(j : ℕ) - 1, by omega⟩) (by dsimp; omega)), and_comm]

/-- Condition `0` via `θj` for `1/2 < p` when `β 0 - α 0 > 0`: `condIdx p θ = 0 ↔ θ < θ_0(p)`. -/
lemma condIdx_eq_zero_iff_θj_gt_half {p θ : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hθ : 0 ≤ θ)
    (hdiff0 : 0 < cfg.β ⟨0, cfg.hL⟩ - cfg.α ⟨0, cfg.hL⟩) :
    cfg.condIdx p θ = 0 ↔ θ < cfg.θj ⟨0, cfg.hL⟩ p := by
  rw [cfg.condIdx_eq_zero_iff hθ, ← not_le (a := p),
    cfg.le_threshold_iff_θj_le ⟨by linarith, hp1⟩ hdiff0, not_le]

/-- Condition `N` via `θj` for `1/2 < p` when `α (N - 1) ≠ β (N - 1)`:
`condIdx p θ = N ↔ θ_{N-1}(p) ≤ θ`. -/
lemma condIdx_eq_N_iff_θj_gt_half {p θ : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hθ : 0 ≤ θ)
    (hne : cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ ≠ cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩) :
    cfg.condIdx p θ = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ ↔
      cfg.θj ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ p ≤ θ := by
  have hdiff : 0 < cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ - cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ :=
    lt_of_le_of_ne (cfg.diff_nonneg _ (by dsimp; have := cfg.hN_pos; omega))
      fun h ↦ hne (by linarith)
  have h1 := cfg.le_threshold_iff_θj_le ⟨by linarith, hp1⟩ hdiff θ
  by_cases hNL : cfg.N = cfg.L
  · rw [show (⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ : Fin (cfg.L + 1)) = ⟨cfg.L, Nat.lt_succ_self _⟩
      from Fin.ext hNL, cfg.condIdx_eq_last_iff hθ,
      show (⟨cfg.L - 1, cfg.pred_L_lt_L⟩ : Fin cfg.L) = ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ by
        ext; dsimp; omega]
    exact h1
  · have hltL := lt_of_le_of_ne cfg.hN_le hNL
    have hNpos : 0 < (⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ : Fin (cfg.L + 1)).1 := cfg.hN_pos
    rw [cfg.condIdx_eq_iff_between hθ hNpos hltL]
    exact (and_iff_right (lt_of_le_of_lt (cfg.threshold_le_half_of_ge_N le_rfl hθ) hp)).trans h1

/-! ### Fundamental identity `M p = sup_j f_j(p)` and fixed-point theorem -/

/-- For `p ∈ (0, 1)`, every `f j p` is strictly positive. -/
lemma f_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : Fin (cfg.L + 1)) : 0 < cfg.f j p := by
  rw [f_def]
  have hlp := Real.log_neg hp.1 hp.2
  have hlq := Real.log_neg (sub_pos.mpr hp.2) (by linarith [hp.1])
  have hnum : cfg.S j * Real.log p + (1 - cfg.S j) * Real.log (1 - p) < 0 := by
    by_cases h0 : cfg.S j = 0
    · rw [h0]; linarith
    · have h1 := mul_neg_of_pos_of_neg (lt_of_le_of_ne (cfg.S_nonneg j) (Ne.symm h0)) hlp
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cfg.S_le_one j)) hlq.le
      linarith
  exact div_pos_of_neg_of_neg hnum (cfg.T_mul_log_a_neg j)

private lemma phi_condIdx_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : Fin (cfg.L + 1)) :
    (cfg.f (cfg.condIdx p θ) p - θ) * (cfg.T (cfg.condIdx p θ) * Real.log cfg.a) ≤
      (cfg.f j p - θ) * (cfg.T j * Real.log cfg.a) := by
  have hphi : ∀ k : Fin (cfg.L + 1),
      (cfg.f k p - θ) * (cfg.T k * Real.log cfg.a) =
        ∑ i : Fin cfg.L, cfg.π i * (if (i : ℕ) < k then Real.log p - θ * cfg.α i * Real.log cfg.a
          else Real.log (1 - p) - θ * cfg.β i * Real.log cfg.a) := by
    intro k
    rw [sub_mul, f_def, div_mul_cancel₀ _ (cfg.T_mul_log_a_neg k).ne, cfg.one_sub_S_eq, S_def,
      T_def, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hphi, hphi]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (cfg.hπ_pos i).le
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (cfg.le_threshold_iff_log hp i θ).mp ((cfg.lt_condIdx_iff hθ i).mp h1)
  · exact (not_le.mp fun h ↦ h1 ((cfg.lt_condIdx_iff hθ i).mpr
      ((cfg.le_threshold_iff_log hp i θ).mpr h))).le
  · exact le_rfl

private lemma G_sup_f_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let m := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ cfg.f j p)
    cfg.G p m = m := by
  intro m
  obtain ⟨jstar, _, hjstar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ cfg.f j p)
  have hm_eq : m = cfg.f jstar p := hjstar
  have hm_pos : 0 < m := hm_eq ▸ cfg.f_pos hp jstar
  have hle_m : cfg.f (cfg.condIdx p m) p ≤ m :=
    Finset.le_sup' (fun j ↦ cfg.f j p) (Finset.mem_univ _)
  have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle_m)
    (cfg.T_mul_log_a_neg (cfg.condIdx p m)).le
  have h2 := le_trans (cfg.phi_condIdx_le hp hm_pos.le jstar) (by rw [hm_eq, sub_self, zero_mul])
  rw [G_def]
  linarith [(mul_eq_zero.mp (le_antisymm h2 h1)).resolve_right
    (cfg.T_mul_log_a_neg (cfg.condIdx p m)).ne]

/-- Fundamental identity: for `p ∈ (0, 1)`, `M(p) = max_{j : Fin (L + 1)} f_j(p)`. -/
theorem M_eq_sup_f {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cfg.M p = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ cfg.f j p) := by
  set m := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ cfg.f j p)
  have hm_pos : 0 < m := lt_of_lt_of_le (cfg.f_pos hp 0)
    (Finset.le_sup' (fun j ↦ cfg.f j p) (Finset.mem_univ 0))
  have hm_mem : m ∈ cfg.G p '' Ici (0 : ℝ) := ⟨m, hm_pos.le, cfg.G_sup_f_eq hp⟩
  have hle : ∀ y ∈ cfg.G p '' Ici (0 : ℝ), y ≤ m := by
    rintro _ ⟨θ, _, rfl⟩; exact Finset.le_sup' (fun j ↦ cfg.f j p) (Finset.mem_univ _)
  exact le_antisymm (csSup_le ⟨m, hm_mem⟩ hle) (le_csSup ⟨m, hle⟩ hm_mem)

lemma f_le_M {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : Fin (cfg.L + 1)) : cfg.f j p ≤ cfg.M p :=
  cfg.M_eq_sup_f hp ▸ Finset.le_sup' (fun k ↦ cfg.f k p) (Finset.mem_univ j)

/-- Fixed-point characterization: for `p ∈ (0, 1)` and `t ≥ 0`, `G_p(t) = t ↔ t = M(p)`. -/
theorem G_fixedPoint_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    cfg.G p t = t ↔ t = cfg.M p := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ h ▸ cfg.M_eq_sup_f hp ▸ cfg.G_sup_f_eq hp⟩
  rw [cfg.M_eq_sup_f hp]
  refine le_antisymm (hfix ▸ Finset.le_sup' (fun j ↦ cfg.f j p) (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  have hphi := cfg.phi_condIdx_le hp ht j
  rw [show cfg.f (cfg.condIdx p t) p = t from hfix, sub_self, zero_mul] at hphi
  by_contra hlt; push Not at hlt
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (cfg.T_mul_log_a_neg j)]

lemma M_eq_of_unique_max {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : Fin (cfg.L + 1)}
    (hmax : ∀ l ≠ i, cfg.f l p < cfg.f i p) : cfg.M p = cfg.f i p := by
  rw [cfg.M_eq_sup_f hp]
  exact le_antisymm (Finset.sup'_le _ _ fun l _ ↦ by
    by_cases h : l = i; · rw [h]
    · exact (hmax l h).le) (Finset.le_sup' (fun l ↦ cfg.f l p) (Finset.mem_univ i))

lemma condIdx_f_eq_of_unique_max {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : Fin (cfg.L + 1)}
    (hmax : ∀ l ≠ i, cfg.f l p < cfg.f i p) : cfg.condIdx p (cfg.f i p) = i := by
  have hfix : cfg.f (cfg.condIdx p (cfg.f i p)) p = cfg.f i p :=
    (cfg.G_fixedPoint_iff hp (cfg.f_pos hp i).le).mpr (cfg.M_eq_of_unique_max hp hmax).symm
  by_contra hne; linarith [hmax _ hne]

/-- Each `f_j` is continuous on `(0, 1)`. -/
lemma continuousOn_f (j : Fin (cfg.L + 1)) : ContinuousOn (cfg.f j) (Ioo (0 : ℝ) 1) :=
  ((continuousOn_const.mul (Real.continuousOn_log.mono fun _ (hp : _ ∈ Ioo 0 1) ↦ hp.1.ne')).add
    (continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hp : _ ∈ Ioo 0 1) ↦ (sub_pos.mpr hp.2).ne'))).div_const _

/-- Continuity of `M` on `(0, 1)`. -/
theorem continuousOn_M : ContinuousOn cfg.M (Ioo (0 : ℝ) 1) := by
  have hfin : ∀ s : Finset (Fin (cfg.L + 1)), (hs : s.Nonempty) →
      ContinuousOn (fun p ↦ s.sup' hs (fun j ↦ cfg.f j p)) (Ioo 0 1) := fun s ↦
    Finset.Nonempty.cons_induction (fun j ↦ by simpa using cfg.continuousOn_f j)
      (fun j t hjt ht ih ↦ by
        have hsup : (fun p ↦ (Finset.cons j t hjt).sup' (Finset.cons_nonempty hjt)
            (fun k ↦ cfg.f k p)) = fun p ↦ cfg.f j p ⊔ t.sup' ht (fun k ↦ cfg.f k p) :=
          funext fun p ↦ Finset.sup'_cons ht (fun k ↦ cfg.f k p)
        exact hsup ▸ (cfg.continuousOn_f j).sup ih)
  exact (hfin Finset.univ Finset.univ_nonempty).congr fun _ hp ↦ cfg.M_eq_sup_f hp


end TwoSimConfig

end Papers.arxiv_2604_09899.TwoSimilarities
