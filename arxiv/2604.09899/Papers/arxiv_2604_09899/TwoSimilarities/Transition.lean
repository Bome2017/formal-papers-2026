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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2604_09899.TwoSimilarities.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Similarity Random Moran IFS: Calculus and Transitioning Lemmas

Derivative monotonicity of `f_j`, root counts for `f_i - f_j`, midpoint domination at `p = 1/2`
(with erratum repair when `α_N = β_N`), and the left/right transitioning adjacency lemmas.

## Main declarations

- `TwoSimConfig.strictAntiOn_f`, `TwoSimConfig.strictMonoOn_f`,
  `TwoSimConfig.strictMonoOn_f_sub_succ_of_ge_N`,
  `TwoSimConfig.strictMonoOn_f_sub_succ_of_lt_N`, `TwoSimConfig.ncard_eq_le_two`:
  calculus properties of `f_j`.
- `TwoSimConfig.M_half_unique_of_ne`, `TwoSimConfig.M_half_tie_of_eq`: midpoint domination at
  `p = 1/2`.
- `TwoSimConfig.LeftTransitions`, `TwoSimConfig.RightTransitions`,
  `TwoSimConfig.leftTransitions_adj`, `TwoSimConfig.rightTransitions_adj`,
  `TwoSimConfig.leftTransitions_from_N`, `TwoSimConfig.rightTransitions_from_N`,
  `TwoSimConfig.leftTransitions_of_increasing`, `TwoSimConfig.rightTransitions_of_decreasing`:
  transitioning predicates and adjacency/direction lemmas.

## Source correspondence

Formalizes Lemma `\label{calculus}`, Lemma 7 (repaired), and Section 6.2 Lemma
`\label{transition}` (lines 1759–1877) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

In Lemma 7 (`arXiv:2604.09899v1`, lines 1791–1806), when `α_N = β_N` (0-indexed `N - 1`), the tie
at `p = 1/2` occurs between `f_{N-1}` and `f_N` (`T_{N-1} = T_N < T_{N+1}`), repaired in
`TwoSimConfig.M_half_tie_of_eq`.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2604_09899.TwoSimilarities

namespace TwoSimConfig

variable (cfg : TwoSimConfig)

/-! ### Calculus of the log-ratio functions (`Lemma \label{calculus}`) -/

private lemma hasDerivAt_f (j : Fin (cfg.L + 1)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (cfg.f j) ((cfg.S j - p) / (p * (1 - p) * cfg.T j * Real.log cfg.a)) p := by
  have hp0 : p ≠ 0 := hp.1.ne'; have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hd := (((Real.hasDerivAt_log hp0).const_mul (cfg.S j)).add
    (((Real.hasDerivAt_log hp1).comp p ((hasDerivAt_id p).const_sub (1 : ℝ))).const_mul
      (1 - cfg.S j))).div_const (cfg.T j * Real.log cfg.a)
  have hEq : (cfg.S j * p⁻¹ + (1 - cfg.S j) * ((1 - p)⁻¹ * -1)) / (cfg.T j * Real.log cfg.a) =
      (cfg.S j - p) / (p * (1 - p) * cfg.T j * Real.log cfg.a) := by
    have hT := (cfg.T_mul_log_a_neg j).ne; field_simp [hp0, hp1, hT]; ring
  rwa [hEq] at hd

/-- `f_j` is strictly decreasing on `(0, 1) ∩ (-∞, S_j]`. -/
theorem strictAntiOn_f (j : Fin (cfg.L + 1)) :
    StrictAntiOn (cfg.f j) (Ioo (0 : ℝ) 1 ∩ Iic (cfg.S j)) := by
  refine strictAntiOn_of_deriv_neg ((convex_Ioo 0 1).inter (convex_Iic (cfg.S j)))
    ((cfg.continuousOn_f j).mono Set.inter_subset_left) fun p hp ↦ ?_
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := by
    have h := interior_mono Set.inter_subset_left hp; rwa [interior_Ioo] at h
  have hpLt : p < cfg.S j := by
    have h := interior_mono Set.inter_subset_right hp; rwa [interior_Iic] at h
  rw [(cfg.hasDerivAt_f j hpIoo).deriv]
  have hden : p * (1 - p) * cfg.T j * Real.log cfg.a < 0 := by
    have := mul_neg_of_pos_of_neg (mul_pos hpIoo.1 (sub_pos.mpr hpIoo.2)) (cfg.T_mul_log_a_neg j)
    linarith
  exact div_neg_of_pos_of_neg (sub_pos.mpr hpLt) hden

/-- `f_j` is strictly increasing on `(0, 1) ∩ [S_j, ∞)`. -/
theorem strictMonoOn_f (j : Fin (cfg.L + 1)) :
    StrictMonoOn (cfg.f j) (Ioo (0 : ℝ) 1 ∩ Ici (cfg.S j)) := by
  refine strictMonoOn_of_deriv_pos ((convex_Ioo 0 1).inter (convex_Ici (cfg.S j)))
    ((cfg.continuousOn_f j).mono Set.inter_subset_left) fun p hp ↦ ?_
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := by
    have h := interior_mono Set.inter_subset_left hp; rwa [interior_Ioo] at h
  have hpGt : cfg.S j < p := by
    have h := interior_mono Set.inter_subset_right hp; rwa [interior_Ici] at h
  rw [(cfg.hasDerivAt_f j hpIoo).deriv]
  have hden : p * (1 - p) * cfg.T j * Real.log cfg.a < 0 := by
    have := mul_neg_of_pos_of_neg (mul_pos hpIoo.1 (sub_pos.mpr hpIoo.2)) (cfg.T_mul_log_a_neg j)
    linarith
  exact div_pos_of_neg_of_neg (sub_neg.mpr hpGt) hden

lemma hasDerivAt_f_sub_succ {j : Fin (cfg.L + 1)} (hj : (j : ℕ) < cfg.L)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ cfg.f j x - cfg.f ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ x)
      (((cfg.S j - p) * ((cfg.T j)⁻¹ - (cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩)⁻¹) -
        cfg.π ⟨j, hj⟩ / cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩) /
        (p * (1 - p) * Real.log cfg.a)) p := by
  have hd := (cfg.hasDerivAt_f j hp).sub (cfg.hasDerivAt_f ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ hp)
  have hS : cfg.S ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ = cfg.S j + cfg.π ⟨j, hj⟩ := by
    have h := cfg.S_step hj
    rwa [show (⟨(j : ℕ), Nat.lt_succ_of_lt hj⟩ : Fin (cfg.L + 1)) = j from Fin.ext rfl] at h
  have hEq :
      (cfg.S j - p) / (p * (1 - p) * cfg.T j * Real.log cfg.a) -
        (cfg.S ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ - p) /
          (p * (1 - p) * cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ * Real.log cfg.a) =
      ((cfg.S j - p) * ((cfg.T j)⁻¹ - (cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩)⁻¹) -
        cfg.π ⟨j, hj⟩ / cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩) /
        (p * (1 - p) * Real.log cfg.a) := by
    have hp0 := hp.1.ne'; have hp1 := (sub_pos.mpr hp.2).ne'
    have hT1 := (cfg.T_pos j).ne'; have hT2 := (cfg.T_pos ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩).ne'
    have hla := cfg.log_a_neg.ne; rw [hS]; field_simp [hp0, hp1, hT1, hT2, hla]; ring
  rwa [hEq] at hd

/-- If `N ≤ j < L`, then `f_j - f_{j+1}` is strictly increasing on `(0, 1) ∩ [S_j, ∞)`. -/
theorem strictMonoOn_f_sub_succ_of_ge_N {j : Fin (cfg.L + 1)} (hjN : cfg.N ≤ (j : ℕ))
    (hjL : (j : ℕ) < cfg.L) :
    StrictMonoOn (fun p ↦ cfg.f j p - cfg.f ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩ p)
      (Ioo (0 : ℝ) 1 ∩ Ici (cfg.S j)) := by
  refine strictMonoOn_of_deriv_pos ((convex_Ioo 0 1).inter (convex_Ici (cfg.S j)))
    (((cfg.continuousOn_f j).sub (cfg.continuousOn_f _)).mono Set.inter_subset_left) fun p hp ↦ ?_
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := by
    have h := interior_mono Set.inter_subset_left hp; rwa [interior_Ioo] at h
  have hpGe : cfg.S j ≤ p := le_of_lt (by
    have h := interior_mono Set.inter_subset_right hp; rwa [interior_Ici] at h)
  rw [(cfg.hasDerivAt_f_sub_succ hjL hpIoo).deriv]
  have hTlt : cfg.T j < cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩ := by
    have h := cfg.T_lt_of_ge_N hjN hjL
    rwa [show (⟨(j : ℕ), Nat.lt_succ_of_lt hjL⟩ : Fin (cfg.L + 1)) = j from Fin.ext rfl] at h
  have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpGe)
    (sub_pos.mpr (inv_strictAnti₀ (cfg.T_pos j) hTlt)).le
  have h2 := div_pos (cfg.hπ_pos ⟨j, hjL⟩) (cfg.T_pos ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩)
  exact div_pos_of_neg_of_neg (by linarith)
    (mul_neg_of_pos_of_neg (mul_pos hpIoo.1 (sub_pos.mpr hpIoo.2)) cfg.log_a_neg)

/-- If `j < N`, then `f_j - f_{j+1}` is strictly increasing on `(0, 1) ∩ (-∞, S_j]`. -/
theorem strictMonoOn_f_sub_succ_of_lt_N {j : Fin (cfg.L + 1)} (hjN : (j : ℕ) < cfg.N) :
    StrictMonoOn
      (fun p ↦ cfg.f j p - cfg.f ⟨(j : ℕ) + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjN cfg.hN_le)⟩ p)
      (Ioo (0 : ℝ) 1 ∩ Iic (cfg.S j)) := by
  have hjL := lt_of_lt_of_le hjN cfg.hN_le
  refine strictMonoOn_of_deriv_pos ((convex_Ioo 0 1).inter (convex_Iic (cfg.S j)))
    (((cfg.continuousOn_f j).sub (cfg.continuousOn_f _)).mono Set.inter_subset_left) fun p hp ↦ ?_
  have hpIoo : p ∈ Ioo (0 : ℝ) 1 := by
    have h := interior_mono Set.inter_subset_left hp; rwa [interior_Ioo] at h
  have hpLe : p ≤ cfg.S j := le_of_lt (by
    have h := interior_mono Set.inter_subset_right hp; rwa [interior_Iic] at h)
  rw [(cfg.hasDerivAt_f_sub_succ hjL hpIoo).deriv]
  have hTle : cfg.T ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩ ≤ cfg.T j := by
    have h := cfg.T_le_of_lt_N hjN
    rwa [show (⟨(j : ℕ), Nat.lt_succ_of_lt hjL⟩ : Fin (cfg.L + 1)) = j from Fin.ext rfl] at h
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpLe)
    (sub_nonpos.mpr (inv_anti₀ (cfg.T_pos _) hTle))
  have h2 := div_pos (cfg.hπ_pos ⟨j, hjL⟩) (cfg.T_pos ⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩)
  exact div_pos_of_neg_of_neg (by linarith)
    (mul_neg_of_pos_of_neg (mul_pos hpIoo.1 (sub_pos.mpr hpIoo.2)) cfg.log_a_neg)

private lemma deriv_f_sub_unique_root {i j : Fin (cfg.L + 1)} (hij : i ≠ j)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : deriv (fun p ↦ cfg.f i p - cfg.f j p) c₁ = 0)
    (h2 : deriv (fun p ↦ cfg.f i p - cfg.f j p) c₂ = 0) : c₁ = c₂ := by
  have hlin : ∀ p ∈ Ioo (0 : ℝ) 1, deriv (fun x ↦ cfg.f i x - cfg.f j x) p = 0 →
      cfg.S i * cfg.T j - cfg.S j * cfg.T i = p * (cfg.T j - cfg.T i) := by
    intro p hp hdp
    have hd : HasDerivAt (fun x ↦ cfg.f i x - cfg.f j x)
        ((cfg.S i - p) / (p * (1 - p) * cfg.T i * Real.log cfg.a) -
          (cfg.S j - p) / (p * (1 - p) * cfg.T j * Real.log cfg.a)) p :=
      (cfg.hasDerivAt_f i hp).sub (cfg.hasDerivAt_f j hp)
    rw [hd.deriv] at hdp
    have hp0 := hp.1.ne'; have hp1 := (sub_pos.mpr hp.2).ne'
    have hTi := (cfg.T_pos i).ne'; have hTj := (cfg.T_pos j).ne'; have hla := cfg.log_a_neg.ne
    have hcomb : (cfg.S i - p) / (p * (1 - p) * cfg.T i * Real.log cfg.a) -
        (cfg.S j - p) / (p * (1 - p) * cfg.T j * Real.log cfg.a) =
        ((cfg.S i * cfg.T j - cfg.S j * cfg.T i) - p * (cfg.T j - cfg.T i)) /
          (p * (1 - p) * cfg.T i * cfg.T j * Real.log cfg.a) := by
      field_simp [hp0, hp1, hTi, hTj, hla]; ring
    rw [hcomb] at hdp
    have hnum := (div_eq_zero_iff.mp hdp).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hp1) hTi) hTj) hla)
    linarith
  have e1 := hlin c₁ hc₁ h1; have e2 := hlin c₂ hc₂ h2
  by_cases hT : cfg.T j = cfg.T i
  · rw [hT] at e1
    have hmul : (cfg.S i - cfg.S j) * cfg.T i = 0 := by linarith
    have hS : cfg.S i = cfg.S j :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (cfg.T_pos i).ne')
    exact absurd (cfg.strictMono_S.injective hS) hij
  · have hmul : (c₁ - c₂) * (cfg.T j - cfg.T i) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hT))

/-- For any `i ≠ j`, the equation `f_i(p) = f_j(p)` has at most two solutions in `(0, 1)`. -/
theorem ncard_eq_le_two {i j : Fin (cfg.L + 1)} (hij : i ≠ j) :
    {p ∈ Ioo (0 : ℝ) 1 | cfg.f i p = cfg.f j p}.encard ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hgt)
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
  have hs_card : ht_fin.toFinset.card = 3 := by
    have := ht_fin.encard_eq_coe_toFinset_card; rw [ht_card] at this; exact_mod_cast this.symm
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem : ∀ x ∈ ({a, b, c} : Finset ℝ), x ∈ Ioo (0 : ℝ) 1 ∧ cfg.f i x = cfg.f j x :=
    fun x hx ↦ ht_sub ((Set.Finite.mem_toFinset ht_fin).mp (hs_eq.symm ▸ hx))
  have h3pts : ∃ p₁ p₂ p₃ : ℝ, p₁ < p₂ ∧ p₂ < p₃ ∧
      (p₁ ∈ Ioo (0 : ℝ) 1 ∧ cfg.f i p₁ = cfg.f j p₁) ∧
      (p₂ ∈ Ioo (0 : ℝ) 1 ∧ cfg.f i p₂ = cfg.f j p₂) ∧
      (p₃ ∈ Ioo (0 : ℝ) 1 ∧ cfg.f i p₃ = cfg.f j p₃) := by
    have ha := hmem a (by simp); have hb := hmem b (by simp); have hc := hmem c (by simp)
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact ⟨a, b, c, h1, h3, ha, hb, hc⟩
    · exact ⟨a, c, b, h2, h3, ha, hc, hb⟩
    · exact absurd (lt_trans h1 h3) (not_lt.mpr h2.le)
    · exact ⟨c, a, b, h2, h1, hc, ha, hb⟩
    · exact ⟨b, a, c, h1, h2, hb, ha, hc⟩
    · exact absurd (lt_trans h3 h1) (not_lt.mpr h2.le)
    · exact ⟨b, c, a, h3, h2, hb, hc, ha⟩
    · exact ⟨c, b, a, h3, h1, hc, hb, ha⟩
  obtain ⟨p₁, p₂, p₃, h12, h23, ⟨hp₁, hf₁⟩, ⟨hp₂, hf₂⟩, ⟨hp₃, hf₃⟩⟩ := h3pts
  have hcont : ContinuousOn (fun p ↦ cfg.f i p - cfg.f j p) (Ioo 0 1) :=
    (cfg.continuousOn_f i).sub (cfg.continuousOn_f j)
  obtain ⟨c₁, hc₁, hd₁⟩ := exists_deriv_eq_zero h12
    (hcont.mono fun x hx ↦ ⟨lt_of_lt_of_le hp₁.1 hx.1, lt_of_le_of_lt hx.2 hp₂.2⟩) (by linarith)
  obtain ⟨c₂, hc₂, hd₂⟩ := exists_deriv_eq_zero h23
    (hcont.mono fun x hx ↦ ⟨lt_of_lt_of_le hp₂.1 hx.1, lt_of_le_of_lt hx.2 hp₃.2⟩) (by linarith)
  have heq := cfg.deriv_f_sub_unique_root hij
    ⟨lt_trans hp₁.1 hc₁.1, lt_trans hc₁.2 hp₂.2⟩
    ⟨lt_trans hp₂.1 hc₂.1, lt_trans hc₂.2 hp₃.2⟩ hd₁ hd₂
  linarith [hc₁.2, hc₂.1]

/-! ### Value of `M` at `p = 1 / 2` (repaired Lemma 7 and counterexample) -/

/-- Closed form `f_j(1/2) = log(1/2) / (T_j * log a)`. -/
lemma f_half (j : Fin (cfg.L + 1)) :
    cfg.f j (1 / 2) = Real.log (1 / 2) / (cfg.T j * Real.log cfg.a) := by
  rw [f_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; congr 1; ring

/-- Order comparison at `p = 1/2`: `f_i(1/2) < f_j(1/2) ↔ T_j < T_i`. -/
lemma f_half_lt_iff (i j : Fin (cfg.L + 1)) :
    cfg.f i (1 / 2) < cfg.f j (1 / 2) ↔ cfg.T j < cfg.T i := by
  rw [cfg.f_half i, cfg.f_half j,
    ← neg_div_neg_eq (Real.log ((1 : ℝ) / 2)) (cfg.T i * Real.log cfg.a),
    ← neg_div_neg_eq (Real.log ((1 : ℝ) / 2)) (cfg.T j * Real.log cfg.a),
    div_lt_div_iff₀ (neg_pos.mpr (cfg.T_mul_log_a_neg i)) (neg_pos.mpr (cfg.T_mul_log_a_neg j))]
  have hlog : 0 < -Real.log ((1 : ℝ) / 2) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  rw [mul_lt_mul_iff_right₀ hlog]
  have hla := cfg.log_a_neg
  constructor <;> intro h <;> nlinarith

/-- Repaired Lemma 7 (non-tie case): if `α (N - 1) ≠ β (N - 1)`, then `M(1/2) = f_N(1/2)` and
`f_j(1/2) < f_N(1/2)` for all `j ≠ N`. -/
theorem M_half_unique_of_ne
    (hne : cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ ≠ cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩) :
    cfg.M (1 / 2) = cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) ∧
      ∀ j ≠ ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩,
        cfg.f j (1 / 2) < cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) := by
  have hstrict : ∀ j ≠ ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩,
      cfg.f j (1 / 2) < cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) := by
    intro j hj; rw [cfg.f_half_lt_iff]
    refine lt_of_le_of_ne (cfg.T_N_le j) fun heq ↦ ?_
    have hNp := cfg.hN_pos
    by_cases h1 : (j : ℕ) < cfg.N - 1
    · linarith [cfg.T_N_le ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩, cfg.T_pred_N_lt_of_lt h1]
    · by_cases h2 : (j : ℕ) = cfg.N - 1
      · have hj' : j = ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ := Fin.ext h2
        rw [hj'] at heq; exact hne (cfg.T_pred_N_eq_iff.mp heq.symm)
      · by_cases h3 : (j : ℕ) = cfg.N
        · exact hj (Fin.ext h3)
        · linarith [cfg.T_N_lt_of_gt (j := j) (by omega)]
  exact ⟨cfg.M_eq_of_unique_max (by norm_num) hstrict, hstrict⟩

/-- Repaired Lemma 7 (tie case): if `α (N - 1) = β (N - 1)`, then
`M(1/2) = f_N(1/2) = f_{N-1}(1/2)` and `f_j(1/2) < f_N(1/2)` for all `j ∉ {N, N - 1}`. -/
theorem M_half_tie_of_eq
    (heq : cfg.α ⟨cfg.N - 1, cfg.pred_N_lt_L⟩ = cfg.β ⟨cfg.N - 1, cfg.pred_N_lt_L⟩) :
    cfg.M (1 / 2) = cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) ∧
      cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) =
        cfg.f ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ (1 / 2) ∧
      ∀ j : Fin (cfg.L + 1),
        j ≠ ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ →
        j ≠ ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ →
        cfg.f j (1 / 2) < cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) := by
  have hT := cfg.T_pred_N_eq_iff.mpr heq
  have hf : cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) =
      cfg.f ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ (1 / 2) := by rw [cfg.f_half, cfg.f_half, hT]
  have hstrict : ∀ j : Fin (cfg.L + 1), j ≠ ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ →
      j ≠ ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩ →
      cfg.f j (1 / 2) < cfg.f ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ (1 / 2) := by
    intro j hjN hjP; rw [cfg.f_half_lt_iff]
    have h1 : (j : ℕ) ≠ cfg.N := fun h ↦ hjN (Fin.ext h)
    have h2 : (j : ℕ) ≠ cfg.N - 1 := fun h ↦ hjP (Fin.ext h)
    have hNp := cfg.hN_pos
    by_cases hlt : (j : ℕ) < cfg.N - 1
    · rw [← hT]; exact cfg.T_pred_N_lt_of_lt hlt
    · exact cfg.T_N_lt_of_gt (by omega)
  refine ⟨?_, hf, hstrict⟩
  rw [cfg.M_eq_sup_f (by norm_num)]
  exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
    by_cases hjN : j = ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩
    · rw [hjN]
    · by_cases hjP : j = ⟨cfg.N - 1, cfg.pred_N_lt_succ⟩
      · rw [hjP, hf]
      · exact (hstrict j hjN hjP).le) (Finset.le_sup' (fun j ↦ cfg.f j (1 / 2)) (Finset.mem_univ _))

/-! ### Transitioning and `Lemma \label{transition}` -/

/-- `M` left transitions from `f_i` to `f_j` at `b` (`i ≠ j`). -/
def LeftTransitions (i j : Fin (cfg.L + 1)) (b : ℝ) : Prop :=
  i ≠ j ∧ ∃ ε > 0,
    (∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = i) ∧
      ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
    (∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧
      ∀ l ≠ j, cfg.f l p < cfg.f j p)

/-- `M` right transitions from `f_i` to `f_j` at `b` (`i ≠ j`). -/
def RightTransitions (i j : Fin (cfg.L + 1)) (b : ℝ) : Prop :=
  i ≠ j ∧ ∃ ε > 0,
    (∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = i) ∧
      ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
    (∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧
      ∀ l ≠ j, cfg.f l p < cfg.f j p)

@[simp, grind =] lemma leftTransitions_iff (i j : Fin (cfg.L + 1)) (b : ℝ) :
    cfg.LeftTransitions i j b ↔
      i ≠ j ∧ ∃ ε > 0,
        (∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = i) ∧
          ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
        (∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧
          ∀ l ≠ j, cfg.f l p < cfg.f j p) := Iff.rfl

@[simp, grind =] lemma rightTransitions_iff (i j : Fin (cfg.L + 1)) (b : ℝ) :
    cfg.RightTransitions i j b ↔
      i ≠ j ∧ ∃ ε > 0,
        (∀ p ∈ Ioo (b - ε) b, p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = i) ∧
          ∀ l ≠ i, cfg.f l p < cfg.f i p) ∧
        (∀ p ∈ Ioo b (b + ε), p ∈ Ioo (0 : ℝ) 1 ∧ (∃ θ ≥ 0, cfg.condIdx p θ = j) ∧
          ∀ l ≠ j, cfg.f l p < cfg.f j p) := Iff.rfl

/-- Symmetry between `LeftTransitions` and `RightTransitions`. -/
lemma leftTransitions_iff_rightTransitions (i j : Fin (cfg.L + 1)) (b : ℝ) :
    cfg.LeftTransitions i j b ↔ cfg.RightTransitions j i b := by
  simp only [leftTransitions_iff, rightTransitions_iff, ne_comm]
  exact ⟨fun ⟨h, ε, hε, hR, hL⟩ ↦ ⟨h, ε, hε, hL, hR⟩, fun ⟨h, ε, hε, hL, hR⟩ ↦ ⟨h, ε, hε, hR, hL⟩⟩

/-- At a left transition point `b`, `b ∈ (0, 1)` and `f_i(b) = f_j(b) = M(b)`. -/
lemma leftTransitions_mem_and_eq {i j : Fin (cfg.L + 1)} {b : ℝ}
    (h : cfg.LeftTransitions i j b) :
    b ∈ Ioo (0 : ℝ) 1 ∧ cfg.f i b = cfg.f j b ∧ cfg.f i b = cfg.M b := by
  obtain ⟨_, ε, hε, hR, hL⟩ := h
  have h1 : b - ε / 2 ∈ Ioo (b - ε) b := ⟨by linarith, by linarith⟩
  have h2 : b + ε / 2 ∈ Ioo b (b + ε) := ⟨by linarith, by linarith⟩
  have hbIoo : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (hL _ h1).1.1 (by linarith), lt_trans (by linarith) (hR _ h2).1.2⟩
  have hlim : ∀ k (s : Set ℝ), (𝓝[s] b).NeBot → (∀ p ∈ s, p ∈ Ioo (0 : ℝ) 1 ∧
      ∀ l ≠ k, cfg.f l p < cfg.f k p) → cfg.f k b = cfg.M b := by
    intro k s _ hs
    have hc1 := ((cfg.continuousOn_f k).continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := s))
    have hc2 := (cfg.continuousOn_M.continuousAt (isOpen_Ioo.mem_nhds hbIoo)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := s))
    exact tendsto_nhds_unique (hc1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
      (cfg.M_eq_of_unique_max (hs p hp).1 (hs p hp).2).symm)) hc2
  have hfi := hlim i (Ioo b (b + ε))
    (by rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith)]; infer_instance)
    fun p hp ↦ ⟨(hR p hp).1, (hR p hp).2.2⟩
  have hfj := hlim j (Ioo (b - ε) b)
    (by rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)]; infer_instance)
    fun p hp ↦ ⟨(hL p hp).1, (hL p hp).2.2⟩
  exact ⟨hbIoo, hfi.trans hfj.symm, hfi⟩

private lemma leftTransitions_ge_N {i j : Fin (cfg.L + 1)} {b : ℝ} (hb : b < 1 / 2)
    (h : cfg.LeftTransitions i j b) : cfg.N ≤ (i : ℕ) ∧ cfg.N ≤ (j : ℕ) := by
  obtain ⟨_, ε, hε, hR, hL⟩ := h
  set δ := min ε (1 / 2 - b); have hδ : 0 < δ := lt_min hε (sub_pos.mpr hb)
  have hpR : b + δ / 2 ∈ Ioo b (b + ε) := ⟨by linarith, by linarith [min_le_left ε (1 / 2 - b)]⟩
  obtain ⟨θR, hθR, hiR⟩ := (hR _ hpR).2.1
  obtain ⟨θL, hθL, hjL⟩ := (hL (b - ε / 2) ⟨by linarith, by linarith⟩).2.1
  exact ⟨hiR ▸ cfg.N_le_condIdx_of_lt_half (by linarith [min_le_right ε (1 / 2 - b)]) hθR,
    hjL ▸ cfg.N_le_condIdx_of_lt_half (by linarith) hθL⟩

private lemma rightTransitions_le_N {i j : Fin (cfg.L + 1)} {b : ℝ} (hb : 1 / 2 < b)
    (h : cfg.RightTransitions i j b) : (i : ℕ) ≤ cfg.N ∧ (j : ℕ) ≤ cfg.N := by
  obtain ⟨_, ε, hε, hL, hR⟩ := h
  set δ := min ε (b - 1 / 2); have hδ : 0 < δ := lt_min hε (sub_pos.mpr hb)
  have hpL : b - δ / 2 ∈ Ioo (b - ε) b := ⟨by linarith [min_le_left ε (b - 1 / 2)], by linarith⟩
  obtain ⟨θL, hθL, hiL⟩ := (hL _ hpL).2.1
  obtain ⟨θR, hθR, hjR⟩ := (hR (b + ε / 2) ⟨by linarith, by linarith⟩).2.1
  exact ⟨hiL ▸ cfg.condIdx_le_N_of_gt_half (by linarith [min_le_right ε (b - 1 / 2)]) hθL,
    hjR ▸ cfg.condIdx_le_N_of_gt_half (by linarith) hθR⟩

lemma threshold_bounds_at_limit {k : Fin (cfg.L + 1)} {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    {s : Set ℝ} (hs : Filter.NeBot (𝓝[s] b)) (hsub : s ⊆ Ioo (0 : ℝ) 1)
    (hmax : ∀ p ∈ s, ∀ l ≠ k, cfg.f l p < cfg.f k p) :
    (∀ r : Fin cfg.L, (r : ℕ) < k → b ≤ cfg.threshold r (cfg.f k b)) ∧
    (∀ r : Fin cfg.L, (k : ℕ) ≤ r → cfg.threshold r (cfg.f k b) ≤ b) := by
  have hcont_th : ∀ r : Fin cfg.L, ContinuousAt (fun p ↦ cfg.threshold r (cfg.f k p)) b := fun r ↦
    (continuous_const.div (continuous_const.add (continuous_const.rpow
      (continuous_const.mul continuous_id) fun _ ↦ Or.inl cfg.ha_pos.ne'))
      fun θ ↦ (cfg.threshold_denom_pos r θ).ne').continuousAt.comp
      ((cfg.continuousOn_f k).continuousAt (isOpen_Ioo.mem_nhds hb))
  refine ⟨fun r hr ↦ le_of_tendsto_of_tendsto
      (continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := s)))
      ((hcont_th r).tendsto.mono_left (nhdsWithin_le_nhds (s := s)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_),
    fun r hr ↦ le_of_tendsto_of_tendsto
      ((hcont_th r).tendsto.mono_left (nhdsWithin_le_nhds (s := s)))
      (continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := s)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_)⟩
  · have hidx := cfg.condIdx_f_eq_of_unique_max (hsub hp) (hmax p hp)
    exact (cfg.lt_condIdx_iff (cfg.f_pos (hsub hp) k).le r).mp
      (by change (r : ℕ) < (cfg.condIdx p (cfg.f k p) : ℕ); rwa [hidx])
  · exact (((cfg.condIdx_eq_iff (cfg.f_pos (hsub hp) k).le k).mp
      (cfg.condIdx_f_eq_of_unique_max (hsub hp) (hmax p hp))).2 r hr).le

/-- `Lemma \label{transition}` (a), left case: a left transition between `f_i` and `f_j` must
have adjacent indices `j = i + 1` or `i = j + 1`. -/
theorem leftTransitions_adj {i j : Fin (cfg.L + 1)} {b : ℝ}
    (h : cfg.LeftTransitions i j b) : (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 := by
  obtain ⟨hne, ε, hε, hR, hL⟩ := h
  obtain ⟨hbIoo, hf_eq, _⟩ := cfg.leftTransitions_mem_and_eq ⟨hne, ε, hε, hR, hL⟩
  obtain ⟨hi_lo, hi_hi⟩ := cfg.threshold_bounds_at_limit hbIoo
    (by rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith)]; infer_instance)
    (fun p hp ↦ (hR p hp).1) (fun p hp ↦ (hR p hp).2.2)
  obtain ⟨hj_lo, hj_hi⟩ := cfg.threshold_bounds_at_limit hbIoo
    (by rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)]; infer_instance)
    (fun p hp ↦ (hL p hp).1) (fun p hp ↦ (hL p hp).2.2)
  have hgap : ∀ u v : Fin (cfg.L + 1), (u : ℕ) + 1 < (v : ℕ) →
      (∀ r : Fin cfg.L, (u : ℕ) ≤ r → cfg.threshold r (cfg.f i b) ≤ b) →
      (∀ r : Fin cfg.L, (r : ℕ) < v → b ≤ cfg.threshold r (cfg.f i b)) → False := by
    intro u v huv hu hv
    have huL : (u : ℕ) < cfg.L := by omega
    have hu1L : (u : ℕ) + 1 < cfg.L := by omega
    have hlt := cfg.strictAnti_threshold (cfg.f_pos hbIoo i)
      (show (⟨u, huL⟩ : Fin cfg.L) < ⟨(u : ℕ) + 1, hu1L⟩ from Nat.lt_succ_self _)
    linarith [hu ⟨u, huL⟩ le_rfl, hv ⟨(u : ℕ) + 1, hu1L⟩ huv]
  have hneNat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
  by_contra hnot; push Not at hnot
  rcases lt_or_gt_of_ne hneNat with hlt | hgt
  · exact hgap i j (by omega) hi_hi (fun r hr ↦ hf_eq ▸ hj_lo r hr)
  · exact hgap j i (by omega) (fun r hr ↦ hf_eq ▸ hj_hi r hr) hi_lo

/-- `Lemma \label{transition}` (a), right case: a right transition between `f_i` and `f_j` must
have adjacent indices `j = i + 1` or `i = j + 1`. -/
theorem rightTransitions_adj {i j : Fin (cfg.L + 1)} {b : ℝ}
    (h : cfg.RightTransitions i j b) : (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 :=
  (cfg.leftTransitions_adj ((cfg.leftTransitions_iff_rightTransitions j i b).mpr h)).symm

/-- `Lemma \label{transition}` (b), left case: a left transition from `f_N` at `b < 1/2` goes to
`f_{N+1}`. -/
theorem leftTransitions_from_N {j : Fin (cfg.L + 1)} {b : ℝ} (hb : b < 1 / 2)
    (h : cfg.LeftTransitions ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ j b) :
    (j : ℕ) = cfg.N + 1 := by
  have hge := (cfg.leftTransitions_ge_N hb h).2
  rcases cfg.leftTransitions_adj h with h1 | h2
  · exact h1
  · dsimp at h2; omega

/-- `Lemma \label{transition}` (b), right case: a right transition from `f_N` at `b > 1/2` goes to
`f_{N-1}`. -/
theorem rightTransitions_from_N {j : Fin (cfg.L + 1)} {b : ℝ} (hb : 1 / 2 < b)
    (h : cfg.RightTransitions ⟨cfg.N, Nat.lt_succ_of_le cfg.hN_le⟩ j b) :
    (j : ℕ) = cfg.N - 1 := by
  have hle := (cfg.rightTransitions_le_N hb h).2
  rcases cfg.rightTransitions_adj h with h1 | h2 <;> (dsimp at *; omega)

/-- `Lemma \label{transition}` (c), left case: if `M` left transitions from `f_i` to `f_j` at
`b < 1/2` and `S_i ≤ b` (`f_i` is increasing at `b`), then `j = i + 1`. -/
theorem leftTransitions_of_increasing {i j : Fin (cfg.L + 1)} {b : ℝ} (hb : b < 1 / 2)
    (hSb : cfg.S i ≤ b) (h : cfg.LeftTransitions i j b) : (j : ℕ) = (i : ℕ) + 1 := by
  rcases cfg.leftTransitions_adj h with h1 | h2
  · exact h1
  · exfalso
    have ⟨_, hjN⟩ := cfg.leftTransitions_ge_N hb h
    obtain ⟨hbIoo, hf_eq, _⟩ := cfg.leftTransitions_mem_and_eq h
    obtain ⟨hne, ε, hε, hR, _⟩ := h
    have hjL : (j : ℕ) < cfg.L := by have := i.isLt; omega
    have hSj : cfg.S j ≤ b :=
      le_trans (cfg.strictMono_S (show j < i by change (j : ℕ) < i; omega)).le hSb
    have hp : b + ε / 2 ∈ Ioo b (b + ε) := ⟨by linarith, by linarith⟩
    have hlt := cfg.strictMonoOn_f_sub_succ_of_ge_N hjN hjL ⟨hbIoo, hSj⟩
      ⟨(hR _ hp).1, le_trans hSj (by linarith)⟩ (by linarith)
    dsimp only at hlt
    have hi_eq : (⟨(j : ℕ) + 1, Nat.succ_lt_succ hjL⟩ : Fin (cfg.L + 1)) = i := Fin.ext h2.symm
    rw [hi_eq] at hlt
    linarith [hf_eq, (hR _ hp).2.2 j hne.symm]

/-- `Lemma \label{transition}` (c), right case: if `M` right transitions from `f_i` to `f_j` at
`b > 1/2` and `b ≤ S_i` (`f_i` is decreasing at `b`), then `j = i - 1`. -/
theorem rightTransitions_of_decreasing {i j : Fin (cfg.L + 1)} {b : ℝ} (hb : 1 / 2 < b)
    (hSb : b ≤ cfg.S i) (h : cfg.RightTransitions i j b) : (j : ℕ) + 1 = (i : ℕ) := by
  rcases cfg.rightTransitions_adj h with h1 | h2
  · exfalso
    have ⟨_, hjN⟩ := cfg.rightTransitions_le_N hb h
    obtain ⟨hbIoo, hf_eq, _⟩ :=
      cfg.leftTransitions_mem_and_eq ((cfg.leftTransitions_iff_rightTransitions j i b).mpr h)
    obtain ⟨hne, ε, hε, hL, _⟩ := h
    have hiL : (i : ℕ) < cfg.L := by have := j.isLt; omega
    have hp : b - ε / 2 ∈ Ioo (b - ε) b := ⟨by linarith, by linarith⟩
    have hlt := cfg.strictMonoOn_f_sub_succ_of_lt_N (j := i) (by omega)
      ⟨(hL _ hp).1, le_trans (by linarith) hSb⟩ ⟨hbIoo, hSb⟩ (by linarith)
    dsimp only at hlt
    have hj_eq : (⟨(i : ℕ) + 1, Nat.succ_lt_succ hiL⟩ : Fin (cfg.L + 1)) = j := Fin.ext h1.symm
    rw [hj_eq] at hlt
    linarith [hf_eq, (hL _ hp).2.2 j hne.symm]
  · exact h2.symm


end TwoSimConfig

end Papers.arxiv_2604_09899.TwoSimilarities
