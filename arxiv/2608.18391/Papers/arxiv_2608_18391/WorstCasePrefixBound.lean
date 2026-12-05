module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.WorstCaseMarkov

import Papers.arxiv_2608_18391.AQuTeBounds
import all Papers.arxiv_2608_18391.WorstCaseMarkov
import all Papers.arxiv_2608_18391.WorstCaseBridge
import all Papers.arxiv_2608_18391.WorstCaseCounterexample
import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Deterministic-Prefix Upper Bound for `lem:worst-case`

This module proves the uniform zero-change expected stopping-time upper bound `≤ 19 / 2` over all
deterministic `2`-step initial threshold vectors `c : Fin 2 → ℝ` in `[0, 1]` for the
counterexample family `cexFamily` (`w = 2`, `θ₀ = 0`, `θ₁ = 3`, `γ = 5 / 2`).

## Main declarations

- `Papers.arxiv_2608_18391.cex_constPrefix_le`: for every deterministic `2`-step initial
  threshold prefix `c : Fin 2 → ℝ` in `[0, 1]`, the zero-change expected stopping time under
  `constPrefixPolicy 2 c` is at most `19 / 2`.
- `Papers.arxiv_2608_18391.cex_sup_constPrefix_le`: supremum upper bound `≤ 19 / 2` over all
  deterministic `2`-step initial threshold prefixes in `[0, 1]`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`): uniform upper
  bound on the right-hand side of the literal deterministic-prefix inequality for the
  counterexample family `cexFamily`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) :=
  rfl

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) :=
  rfl

private lemma affine_le_max_endpoints {a b x α β : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    (1 - x) * α + x * β ≤ max ((1 - a) * α + a * β) ((1 - b) * α + b * β) := by
  have heq : ∀ t : ℝ, (1 - t) * α + t * β = α + t * (β - α) := fun t ↦ by ring
  rw [heq x, heq a, heq b]
  rcases le_total 0 (β - α) with h | h
  · linarith [mul_le_mul_of_nonneg_right hxb h,
      le_max_right (α + a * (β - α)) (α + b * (β - α))]
  · linarith [mul_le_mul_of_nonpos_right hxa h,
      le_max_left (α + a * (β - α)) (α + b * (β - α))]

private lemma valK2N_den_pos (b₁ : Bool) (j : Fin 10) (k₂ : Fin 3) :
    0 < (valK2N b₁ j k₂).2 := by
  have hbr : ∀ b₂ : Bool, 0 < (if qLt (lrN k₂ b₂) (5, 2) then
      qMul (pbN b₂ 3 (bitQN (tauStarQ k₂))) (maxFin3Q fun k₃ ↦
        if adm3Bool b₁ (tauStarQ k₂) b₂ j k₃ then
          match findState? (tauStarQ k₂) b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
          | some s₃ => rUb s₃
          | none => (0, 1)
        else (0, 1))
      else (0, 1)).2 := fun b₂ ↦ by
    split_ifs
    · have hvt := bitQN_valid (tauStarQ k₂)
      rw [qMul_def]
      refine Nat.mul_pos (pbN_valid b₂ hvt.1 hvt.2).2.2 ?_
      refine (qReal_maxFin3Q_eq_sup _ fun k₃ ↦ ?_).1
      split_ifs
      · cases findState? (tauStarQ k₂) b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
        | none => decide
        | some s₃ => exact rUb_den_pos s₃
      · decide
    · decide
  rw [valK2N_def]; dsimp only; rw [qAdd_def, qAdd_def]
  exact Nat.mul_pos (by decide) (Nat.mul_pos (hbr true) (hbr false))

private lemma cornerN_formula (i j : Fin 10) (c₀ c₁ : QN)
    (hc₀1 : c₀.1 ≤ c₀.2) (hc₀2 : 0 < c₀.2) (hc₁1 : c₁.1 ≤ c₁.2) (hc₁2 : 0 < c₁.2) :
    0 < (cornerN i j c₀ c₁).2 ∧
      qReal (cornerN i j c₀ c₁) = 2 +
        (qReal (pbN true 3 c₀) * qReal (pbN true 3 c₁) * qReal (wBoxN i j true true) +
         qReal (pbN true 3 c₀) * qReal (pbN false 3 c₁) * qReal (wBoxN i j true false) +
         qReal (pbN false 3 c₀) * qReal (pbN true 3 c₁) * qReal (wBoxN i j false true) +
         qReal (pbN false 3 c₀) * qReal (pbN false 3 c₁) * qReal (wBoxN i j false false)) := by
  have hpos_wBox : ∀ b₀ b₁ : Bool, 0 < (wBoxN i j b₀ b₁).2 := fun b₀ b₁ ↦ by
    rw [wBoxN_def]
    refine (qReal_maxFin3Q_eq_sup _ fun k₂ ↦ ?_).1
    split_ifs <;> [exact valK2N_den_pos b₁ j k₂; decide]
  have hp0T := pbN_valid true (k := 3) hc₀1 hc₀2
  have hp0F := pbN_valid false (k := 3) hc₀1 hc₀2
  have hp1T := pbN_valid true (k := 3) hc₁1 hc₁2
  have hp1F := pbN_valid false (k := 3) hc₁1 hc₁2
  have ht_pos : ∀ b₀ b₁ : Bool,
      0 < (qMul (qMul (pbN b₀ 3 c₀) (pbN b₁ 3 c₁)) (wBoxN i j b₀ b₁)).2 := fun b₀ b₁ ↦ by
    rw [qMul_def, qMul_def]
    exact Nat.mul_pos
      (Nat.mul_pos (pbN_valid b₀ (k := 3) hc₀1 hc₀2).2.2 (pbN_valid b₁ (k := 3) hc₁1 hc₁2).2.2)
      (hpos_wBox b₀ b₁)
  have hd12 : 0 < (qAdd (qMul (qMul (pbN true 3 c₀) (pbN true 3 c₁)) (wBoxN i j true true))
      (qMul (qMul (pbN true 3 c₀) (pbN false 3 c₁)) (wBoxN i j true false))).2 := by
    rw [qAdd_def]; exact Nat.mul_pos (ht_pos true true) (ht_pos true false)
  have hd34 : 0 < (qAdd (qMul (qMul (pbN false 3 c₀) (pbN true 3 c₁)) (wBoxN i j false true))
      (qMul (qMul (pbN false 3 c₀) (pbN false 3 c₁)) (wBoxN i j false false))).2 := by
    rw [qAdd_def]; exact Nat.mul_pos (ht_pos false true) (ht_pos false false)
  refine ⟨?_, ?_⟩
  · rw [cornerN_def]; dsimp only; rw [qAdd_def]
    exact Nat.mul_pos (by decide) (by rw [qAdd_def]; exact Nat.mul_pos hd12 hd34)
  · rw [cornerN_def]; dsimp only
    rw [qReal_add (by decide) (by rw [qAdd_def]; exact (Nat.mul_pos hd12 hd34).ne'),
      qReal_add hd12.ne' hd34.ne',
      qReal_add (ht_pos true true).ne' (ht_pos true false).ne',
      qReal_add (ht_pos false true).ne' (ht_pos false false).ne']
    have h2 : qReal (2, 1) = (2 : ℝ) := by simp [qReal_def]
    simp only [qReal_mul, h2]
    ring

private lemma boxUB_ge_bilinear (i j : Fin 10) {c₀ c₁ : ℝ}
    (hc₀ : c₀ ∈ Set.Icc ((i.1 : ℝ) / 10) (((i.1 : ℝ) + 1) / 10))
    (hc₁ : c₁ ∈ Set.Icc ((j.1 : ℝ) / 10) (((j.1 : ℝ) + 1) / 10)) :
    2 +
      (bitProb cexFamily (boolToBit true) 3 c₀ * bitProb cexFamily (boolToBit true) 3 c₁ *
          qReal (wBoxN i j true true) +
        bitProb cexFamily (boolToBit true) 3 c₀ * bitProb cexFamily (boolToBit false) 3 c₁ *
          qReal (wBoxN i j true false) +
        bitProb cexFamily (boolToBit false) 3 c₀ * bitProb cexFamily (boolToBit true) 3 c₁ *
          qReal (wBoxN i j false true) +
        bitProb cexFamily (boolToBit false) 3 c₀ * bitProb cexFamily (boolToBit false) 3 c₁ *
          qReal (wBoxN i j false false)) ≤ 19 / 2 := by
  let lo₀ : QN := (i.1, 10); let hi₀ : QN := (i.1 + 1, 10)
  let lo₁ : QN := (j.1, 10); let hi₁ : QN := (j.1 + 1, 10)
  have hlo₀v : lo₀.1 ≤ lo₀.2 ∧ 0 < lo₀.2 := by dsimp [lo₀]; omega
  have hhi₀v : hi₀.1 ≤ hi₀.2 ∧ 0 < hi₀.2 := by dsimp [hi₀]; omega
  have hlo₁v : lo₁.1 ≤ lo₁.2 ∧ 0 < lo₁.2 := by dsimp [lo₁]; omega
  have hhi₁v : hi₁.1 ≤ hi₁.2 ∧ 0 < hi₁.2 := by dsimp [hi₁]; omega
  have hc₀_01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hc₀.1,
    hc₀.2.trans ((div_le_one (by norm_num)).mpr (by exact_mod_cast hhi₀v.1))⟩
  have hc₁_01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hc₁.1,
    hc₁.2.trans ((div_le_one (by norm_num)).mpr (by exact_mod_cast hhi₁v.1))⟩
  let F : ℝ → ℝ → ℝ := fun x y ↦ 2 +
    (bitProb cexFamily (boolToBit true) 3 x * bitProb cexFamily (boolToBit true) 3 y *
        qReal (wBoxN i j true true) +
      bitProb cexFamily (boolToBit true) 3 x * bitProb cexFamily (boolToBit false) 3 y *
        qReal (wBoxN i j true false) +
      bitProb cexFamily (boolToBit false) 3 x * bitProb cexFamily (boolToBit true) 3 y *
        qReal (wBoxN i j false true) +
      bitProb cexFamily (boolToBit false) 3 x * bitProb cexFamily (boolToBit false) 3 y *
        qReal (wBoxN i j false false))
  have hF_aff0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
      F x y = (1 - x) * F 0 y + x * F 1 y := fun x hx y ↦ by
    simp only [F, bitProb_boolToBit_cex, cdf_cexFamily_of_mem hx,
      cdf_cexFamily_of_mem (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1),
      cdf_cexFamily_of_mem (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)]
    simp; ring
  have hF_aff1 : ∀ x y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 →
      F x y = (1 - y) * F x 0 + y * F x 1 := fun x y hy ↦ by
    simp only [F, bitProb_boolToBit_cex, cdf_cexFamily_of_mem hy,
      cdf_cexFamily_of_mem (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1),
      cdf_cexFamily_of_mem (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)]
    simp; ring
  have hmax0 : F c₀ c₁ ≤ max (F (qReal lo₀) c₁) (F (qReal hi₀) c₁) := by
    have hq₀_0 : qReal lo₀ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [qReal_def]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hlo₀v.1)⟩
    have hq₀_1 : qReal hi₀ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [qReal_def]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hhi₀v.1)⟩
    have h_aff : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        F x c₁ = (1 - x) * F 0 c₁ + x * F 1 c₁ := fun x hx ↦ hF_aff0 x hx c₁
    rw [h_aff c₀ hc₀_01]
    have hc₀' : c₀ ∈ Set.Icc (qReal lo₀) (qReal hi₀) := by
      simpa [lo₀, hi₀, qReal_def, Nat.cast_add, Nat.cast_one] using hc₀
    have h := affine_le_max_endpoints hc₀'.1 hc₀'.2 (α := F 0 c₁) (β := F 1 c₁)
    rwa [← h_aff (qReal lo₀) hq₀_0, ← h_aff (qReal hi₀) hq₀_1] at h
  have hmax1 : ∀ x : ℝ, F x c₁ ≤ max (F x (qReal lo₁)) (F x (qReal hi₁)) := fun x ↦ by
    have hq₁_0 : qReal lo₁ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [qReal_def]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hlo₁v.1)⟩
    have hq₁_1 : qReal hi₁ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [qReal_def]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hhi₁v.1)⟩
    rw [hF_aff1 x c₁ hc₁_01]
    have hc₁' : c₁ ∈ Set.Icc (qReal lo₁) (qReal hi₁) := by
      simpa [lo₁, hi₁, qReal_def, Nat.cast_add, Nat.cast_one] using hc₁
    have h := affine_le_max_endpoints hc₁'.1 hc₁'.2 (α := F x 0) (β := F x 1)
    rwa [← hF_aff1 x (qReal lo₁) hq₁_0, ← hF_aff1 x (qReal hi₁) hq₁_1] at h
  have hc₀₀ := cornerN_formula i j lo₀ lo₁ hlo₀v.1 hlo₀v.2 hlo₁v.1 hlo₁v.2
  have hc₀₁ := cornerN_formula i j lo₀ hi₁ hlo₀v.1 hlo₀v.2 hhi₁v.1 hhi₁v.2
  have hc₁₀ := cornerN_formula i j hi₀ lo₁ hhi₀v.1 hhi₀v.2 hlo₁v.1 hlo₁v.2
  have hc₁₁ := cornerN_formula i j hi₀ hi₁ hhi₀v.1 hhi₀v.2 hhi₁v.1 hhi₁v.2
  have hF_c : ∀ x₀ x₁, x₀.1 ≤ x₀.2 → 0 < x₀.2 → x₁.1 ≤ x₁.2 → 0 < x₁.2 →
      F (qReal x₀) (qReal x₁) = qReal (cornerN i j x₀ x₁) := fun x₀ x₁ h1 h2 h3 h4 ↦ by
    rw [(cornerN_formula i j x₀ x₁ h1 h2 h3 h4).2]
    simp only [F, qReal_pbN _ (k := 3) h1 h2, qReal_pbN _ (k := 3) h3 h4]
    norm_num
  have hqmax : ∀ a b : QN, 0 < a.2 → 0 < b.2 →
      0 < (qMax a b).2 ∧ qReal (qMax a b) = max (qReal a) (qReal b) := fun a b ha hb ↦
    ⟨by rw [qMax_def]; split_ifs <;> assumption, qReal_max ha hb⟩
  have hL := hqmax _ _ hc₀₀.1 hc₀₁.1
  have hR := hqmax _ _ hc₁₀.1 hc₁₁.1
  have hB := hqmax _ _ hL.1 hR.1
  have hbox_den : 0 < (boxUB i j).2 := by rw [boxUB_def]; exact hB.1
  have hbox_le : qReal (boxUB i j) ≤ 19 / 2 := by
    have hdec := (List.all_eq_true.mp ((List.all_eq_true.mp boxUB_le) i
      (List.mem_finRange i))) j (List.mem_finRange j)
    have hle := (qLe_iff hbox_den (by decide)).mp hdec
    rwa [show qReal (19, 2) = (19 / 2 : ℝ) by norm_num [qReal_def]] at hle
  have hF_le : F c₀ c₁ ≤ qReal (boxUB i j) := by
    calc F c₀ c₁ ≤ max (F (qReal lo₀) c₁) (F (qReal hi₀) c₁) := hmax0
      _ ≤ max (max (F (qReal lo₀) (qReal lo₁)) (F (qReal lo₀) (qReal hi₁)))
            (max (F (qReal hi₀) (qReal lo₁)) (F (qReal hi₀) (qReal hi₁))) :=
          max_le_max (hmax1 _) (hmax1 _)
      _ = qReal (boxUB i j) := by
          rw [boxUB_def, hB.2, hL.2, hR.2,
            hF_c lo₀ lo₁ hlo₀v.1 hlo₀v.2 hlo₁v.1 hlo₁v.2,
            hF_c lo₀ hi₁ hlo₀v.1 hlo₀v.2 hhi₁v.1 hhi₁v.2,
            hF_c hi₀ lo₁ hhi₀v.1 hhi₀v.2 hlo₁v.1 hlo₁v.2,
            hF_c hi₀ hi₁ hhi₀v.1 hhi₀v.2 hhi₁v.1 hhi₁v.2]
  exact hF_le.trans hbox_le

private lemma ceil_grid_mem (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin 10, c ∈ Set.Icc ((i.1 : ℝ) / 10) (((i.1 : ℝ) + 1) / 10) := by
  let idx : ℕ := min 9 ⌊10 * c⌋₊
  refine ⟨⟨idx, Nat.lt_succ_of_le (min_le_left 9 _)⟩, ?_, ?_⟩
  · have h1 : (idx : ℝ) ≤ (⌊10 * c⌋₊ : ℝ) := by exact_mod_cast min_le_right 9 _
    have h2 : (⌊10 * c⌋₊ : ℝ) ≤ 10 * c := Nat.floor_le (by linarith [hc.1])
    linarith
  · change c ≤ ((idx : ℝ) + 1) / 10
    by_cases h9 : 9 ≤ ⌊10 * c⌋₊
    · have hidx : idx = 9 := min_eq_left h9
      rw [hidx]; norm_num; exact hc.2
    · have hidx : idx = ⌊10 * c⌋₊ := min_eq_right (lt_of_not_ge h9).le
      rw [hidx]
      have h1 : 10 * c < (⌊10 * c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (10 * c)
      linarith

/-- For every deterministic `2`-step initial threshold choice `c : Fin 2 → ℝ` in `[0, 1]`, the
zero-change expected stopping time under `constPrefixPolicy 2 c` is at most `19 / 2`. -/
theorem cex_constPrefix_le (c : Fin 2 → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ENat.toENNReal (aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num)
        (constPrefixPolicy 2 c hc (by norm_num)) (Real.log (5 / 2)) ω)
      ∂(changeMeasure cexFamily 0 3 0) ≤ ENNReal.ofReal (19 / 2) := by
  let init := constPrefixPolicy 2 c hc (by norm_num)
  let π := aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
  let T := aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init (Real.log (5 / 2))
  let P := changeMeasure cexFamily 0 3 0
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure cexFamily 0 3 0
  obtain ⟨i, hi_mem⟩ := ceil_grid_mem (c 0) (hc 0)
  obtain ⟨j, hj_mem⟩ := ceil_grid_mem (c 1) (hc 1)
  have hT_meas : ∀ t : ℕ, MeasurableSet {ω | (t : WithTop ℕ) < T ω} := fun t ↦ by
    rw [show {ω | (t : WithTop ℕ) < T ω} = {ω | T ω ≤ (t : WithTop ℕ)}ᶜ by ext ω; simp]
    exact ((bitFiltration π).le t _
      (isStoppingTime_aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
        (Real.log (5 / 2)) t)).compl
  have hlint_eq : ∫⁻ ω, ENat.toENNReal (T ω) ∂P = ∑' t : ℕ, P {ω | (t : WithTop ℕ) < T ω} := by
    have hpt : ∀ ω, ENat.toENNReal (T ω) =
        ∑' t : ℕ, {ω' | (t : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
      cases hTw : T ω with
      | top =>
        change ENat.toENNReal (⊤ : ℕ∞) = _
        have hmem : ∀ t : ℕ, ω ∈ {ω' | (t : WithTop ℕ) < T ω'} := fun t ↦ by
          change (t : WithTop ℕ) < T ω; rw [hTw]; exact WithTop.coe_lt_top t
        rw [ENat.toENNReal_top, tsum_congr fun t ↦ Set.indicator_of_mem (hmem t) _]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      | coe n =>
        rw [tsum_eq_sum (s := Finset.range n) fun t ht ↦ by
          simp only [Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, hTw]
          intro hlt; exact absurd (Nat.cast_lt.mp hlt) (Finset.mem_range.not.mp ht)]
        change ENat.toENNReal (n : ℕ∞) = _; rw [ENat.toENNReal_coe]
        calc (n : ℝ≥0∞) = ∑ _ ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
          _ = ∑ t ∈ Finset.range n, {ω' | (t : WithTop ℕ) < T ω'}.indicator (fun _ ↦ 1) ω :=
              Finset.sum_congr rfl fun t ht ↦ by
                rw [Set.indicator_of_mem]
                change (t : WithTop ℕ) < T ω; rw [hTw]
                exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp ht)
    simp_rw [hpt]
    rw [lintegral_tsum fun t ↦ (measurable_const.indicator (hT_meas t)).aemeasurable]
    exact tsum_congr fun t ↦ by rw [lintegral_indicator (hT_meas t), setLIntegral_const, one_mul]
  have hprefix_le : ∀ N : ℕ,
      ∑ t ∈ Finset.range (3 + N), P {ω | (t : WithTop ℕ) < T ω} ≤ ENNReal.ofReal (19 / 2) := by
    intro N
    have hreal_sum : ∑ t ∈ Finset.range (3 + N), P.real {ω | (t : WithTop ℕ) < T ω} =
        2 + ∫ ω, (1 + remTail init 3 N ω) ∂P := by
      have h0 : P.real {ω | ((0 : ℕ) : WithTop ℕ) < T ω} = 1 := by
        have huniv : {ω | ((0 : ℕ) : WithTop ℕ) < T ω} = Set.univ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega : 0 ≤ 2)) (aquteStop_gt_two init _ ω)
        rw [huniv, probReal_univ]
      have h1 : P.real {ω | ((1 : ℕ) : WithTop ℕ) < T ω} = 1 := by
        have huniv : {ω | ((1 : ℕ) : WithTop ℕ) < T ω} = Set.univ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega : 1 ≤ 2)) (aquteStop_gt_two init _ ω)
        rw [huniv, probReal_univ]
      have h2 : P.real {ω | ((2 : ℕ) : WithTop ℕ) < T ω} = 1 := by
        have huniv : {ω | ((2 : ℕ) : WithTop ℕ) < T ω} = Set.univ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact aquteStop_gt_two init _ ω
        rw [huniv, probReal_univ]
      have htail : ∑ n ∈ Finset.range N, P.real {ω | ((3 + n : ℕ) : WithTop ℕ) < T ω} =
          ∫ ω, remTail init 3 N ω ∂P := by
        simp_rw [remTail_def]
        rw [integral_finsetSum _ fun n _ ↦ by
          refine Integrable.of_bound ((Measurable.ite (hT_meas (3 + n)) measurable_const
            measurable_const).aestronglyMeasurable) 1
            (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hind : (fun ω ↦ if ((3 + n : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) =
            {ω | ((3 + n : ℕ) : WithTop ℕ) < T ω}.indicator (fun _ ↦ 1) := by
          ext ω; simp [Set.indicator_apply]
        rw [hind, integral_indicator (hT_meas (3 + n)), setIntegral_const, smul_eq_mul, mul_one]
      rw [Finset.sum_range_add]
      have h3 : ∑ x ∈ Finset.range 3, P.real {ω | (x : WithTop ℕ) < T ω} = 3 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; linarith
      have hint_rem : Integrable (remTail init 3 N) P :=
        Integrable.of_bound (measurable_remTail init 3 N).aestronglyMeasurable (N : ℝ)
          (Eventually.of_forall fun ω ↦ by
            rw [remTail_def, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
            exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
              split_ifs <;> norm_num).trans_eq (by simp))
      rw [integral_add (integrable_const (1 : ℝ)) hint_rem, integral_const, probReal_univ, one_smul]
      linarith [h3, htail]
    have hstep0 : ∀ ω, threshSeq π 0 ω = c 0 := fun ω ↦ by
      rw [aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
        (by norm_num : 0 < 2) ω]
      dsimp only [init]
      rw [constPrefixPolicy_step]; simp
    let B₁ : Bool → Set (ℕ → ℝ) := fun b₀ ↦ {ω | bitSeq π 0 ω = boolToBit b₀}
    let C₂ : Bool → Bool → Set (ℕ → ℝ) := fun b₀ b₁ ↦ B₁ b₀ ∩ {ω | bitSeq π 1 ω = boolToBit b₁}
    have hB₁_meas : ∀ b₀, MeasurableSet[bitFiltration π 1] (B₁ b₀) := fun b₀ ↦ by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π 1
      exact (measurable_bitSeq_succ π 0) (measurableSet_singleton _)
    have hC₂_meas : ∀ b₀ b₁, MeasurableSet[bitFiltration π 2] (C₂ b₀ b₁) := fun b₀ b₁ ↦ by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π 2
      exact ((bitFiltration π).mono (by norm_num : 1 ≤ 2) _ (hB₁_meas b₀)).inter
        ((measurable_bitSeq_succ π 1) (measurableSet_singleton _))
    have hC₂_amb : ∀ b₀ b₁, MeasurableSet (C₂ b₀ b₁) :=
      fun b₀ b₁ ↦ (bitFiltration π).le 2 _ (hC₂_meas b₀ b₁)
    have hC₂_prob : ∀ b₀ b₁, P.real (C₂ b₀ b₁) =
        bitProb cexFamily (boolToBit b₀) 3 (c 0) * bitProb cexFamily (boolToBit b₁) 3 (c 1) := by
      intro b₀ b₁
      have hp0 : P.real (B₁ b₀) = bitProb cexFamily (boolToBit b₀) 3 (c 0) := by
        have h := measureReal_inter_bitSeq_eq cexFamily π (θ₀ := 0) (θ₁ := 3) (κ := 0) (m := 0)
          le_rfl MeasurableSet.univ (fun ω _ ↦ hstep0 ω) b₀
        rw [Set.univ_inter] at h
        simpa [B₁, P] using h
      have hstep1 : ∀ ω ∈ B₁ b₀, threshSeq π 1 ω = c 1 := fun ω _ ↦ by
        rw [aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
          (by norm_num : 1 < 2) ω]
        rw [constPrefixPolicy_step]; simp
      have hp1 := measureReal_inter_bitSeq_eq cexFamily π (θ₀ := 0) (θ₁ := 3) (κ := 0) (m := 1)
        (by norm_num) (hB₁_meas b₀) hstep1 b₁
      simpa [C₂, B₁, P, hp0, mul_comm] using hp1
    have hC₂_bound : ∀ b₀ b₁,
        ∫ ω in C₂ b₀ b₁, (1 + remTail init 3 N ω) ∂P ≤
          P.real (C₂ b₀ b₁) * qReal (wBoxN i j b₀ b₁) := by
      intro b₀ b₁
      have hτ_win : ∀ ω ∈ C₂ b₀ b₁,
          (fun s : Fin 2 ↦ threshSeq π (2 - 2 + s.1) ω) =
            fun s : Fin 2 ↦ if s = 0 then c 0 else c 1 := fun ω _ ↦ by
        ext s; fin_cases s
        · exact hstep0 ω
        · rw [show 2 - 2 + 1 = 1 by rfl,
            aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
              (by norm_num : 1 < 2) ω, constPrefixPolicy_step]; simp
      have hb_win : ∀ ω ∈ C₂ b₀ b₁,
          (fun s : Fin 2 ↦ bitSeq π (2 - 2 + s.1) ω) =
            fun s : Fin 2 ↦ if s = 0 then boolToBit b₀ else boolToBit b₁ :=
        fun ω ⟨hω₀, hω₁⟩ ↦ by ext s; fin_cases s <;> [exact hω₀; exact hω₁]
      obtain ⟨k₂, hk₂_eq, hadm2⟩ := cex_mle_exists_adm2 hi_mem hj_mem b₀ b₁
      have hest2 : ∀ ω ∈ C₂ b₀ b₁,
          aquteEst cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init 2 ω = fin3Theta k₂ :=
        fun ω hω ↦ by rw [aquteEst_eq, hτ_win ω hω, hb_win ω hω, hk₂_eq]
      have hthresh2 : ∀ ω ∈ C₂ b₀ b₁, threshSeq π 2 ω = ((tauStarQ k₂).1 : ℝ) := fun ω hω ↦ by
        rw [aqutePolicy_threshSeq_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 (by norm_num) (by norm_num)
          init le_rfl ω, hest2 ω hω, aquteOptThresh_cexFamily_fin3]
      let C₃ : Bool → Set (ℕ → ℝ) := fun b₂ ↦ C₂ b₀ b₁ ∩ {ω | bitSeq π 2 ω = boolToBit b₂}
      have hC₃_meas : ∀ b₂, MeasurableSet[bitFiltration π 3] (C₃ b₂) := fun b₂ ↦ by
        let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π 3
        exact ((bitFiltration π).mono (by norm_num : 2 ≤ 3) _ (hC₂_meas b₀ b₁)).inter
          ((measurable_bitSeq_succ π 2) (measurableSet_singleton _))
      have hC₃_amb : ∀ b₂, MeasurableSet (C₃ b₂) := fun b₂ ↦ (bitFiltration π).le 3 _ (hC₃_meas b₂)
      have hC₃_disj : Disjoint (C₃ true) (C₃ false) :=
        Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
          have : (1 : ℤ) = -1 := h1.symm.trans h2; norm_num at this
      have hC₃_union : C₂ b₀ b₁ = C₃ true ∪ C₃ false := by
        ext ω; constructor
        · intro hω
          rcases bitSeq_eq_one_or_neg_one π 2 ω with h1 | h2
          · exact Or.inl ⟨hω, h1⟩
          · exact Or.inr ⟨hω, h2⟩
        · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
      have hC₃_prob : ∀ b₂, P.real (C₃ b₂) =
          P.real (C₂ b₀ b₁) * qReal (pbN b₂ 3 (bitQN (tauStarQ k₂))) := fun b₂ ↦ by
        have h1 := measureReal_inter_bitSeq_eq cexFamily π (θ₀ := 0) (θ₁ := 3) (κ := 0) (m := 2)
          (by norm_num) (hC₂_meas b₀ b₁) hthresh2 b₂
        have hvt := bitQN_valid (tauStarQ k₂)
        have h2 := qReal_pbN b₂ (k := 3) hvt.1 hvt.2
        rw [qReal_bitQN] at h2
        norm_num at h2
        simpa [C₃, P, boolToBit_def, h2, mul_comm] using h1
      have hC₃_bound : ∀ b₂ : Bool,
          ∫ ω in C₃ b₂, remTail init 3 N ω ∂P ≤ P.real (C₂ b₀ b₁) *
            qReal (if qLt (lrN k₂ b₂) (5, 2) then
              qMul (pbN b₂ 3 (bitQN (tauStarQ k₂))) (maxFin3Q fun k₃ ↦
                if adm3Bool b₁ (tauStarQ k₂) b₂ j k₃ then
                  match findState? (tauStarQ k₂) b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
                  | some s₃ => rUb s₃
                  | none => (0, 1)
                else (0, 1))
              else (0, 1)) := by
        intro b₂
        have hlr3 : ∀ ω ∈ C₃ b₂,
            aquteLLR cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init 2 ω =
              Real.log (qReal (lrN k₂ b₂)) := fun ω ⟨hω₂, hωb₂⟩ ↦ by
          rw [aquteLLR_eq]
          rw [hωb₂, hest2 ω hω₂, hthresh2 ω hω₂, qReal_lrN]
        have hstat3 : ∀ ω ∈ C₃ b₂,
            aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init 3 ω =
              Real.log (qReal (lrN k₂ b₂)) := fun ω hω ↦ by
          rw [aquteStat_succ_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init le_rfl ω,
            aquteStat_of_le cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init le_rfl ω,
            max_self, zero_add, hlr3 ω hω]
        have hlr_pos : 0 < qReal (lrN k₂ b₂) := by
          rw [qReal_def]
          exact div_pos (Nat.cast_pos.mpr (lrN_valid k₂ b₂).1)
            (Nat.cast_pos.mpr (lrN_valid k₂ b₂).2)
        have hlr_den : 0 < (lrN k₂ b₂).2 := (lrN_valid k₂ b₂).2
        by_cases hlt : qLt (lrN k₂ b₂) (5, 2) = true
        · simp only [hlt, ↓reduceIte]
          have hltR : qReal (lrN k₂ b₂) < 5 / 2 := by
            simpa [qReal_def] using (qLt_iff hlr_den (by norm_num)).mp hlt
          have hτ3_win : ∀ ω ∈ C₃ b₂,
              (fun s : Fin 2 ↦ threshSeq π (3 - 2 + s.1) ω) =
                fun s : Fin 2 ↦ if s = 0 then c 1 else ((tauStarQ k₂).1 : ℝ) :=
            fun ω ⟨hω₂, _⟩ ↦ by
              ext s; fin_cases s
              · rw [show 3 - 2 + 0 = 1 by rfl,
                  aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init
                    (by norm_num : 1 < 2) ω, constPrefixPolicy_step]; simp
              · exact hthresh2 ω hω₂
          have hb3_win : ∀ ω ∈ C₃ b₂,
              (fun s : Fin 2 ↦ bitSeq π (3 - 2 + s.1) ω) =
                fun s : Fin 2 ↦ if s = 0 then boolToBit b₁ else boolToBit b₂ :=
            fun ω ⟨⟨_, hω₁⟩, hω₂⟩ ↦ by ext s; fin_cases s <;> [exact hω₁; exact hω₂]
          obtain ⟨k₃, hk₃_eq, hadm3⟩ := cex_mle_exists_adm3 hj_mem b₁ (tauStarQ k₂) b₂
          have hsound := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
            ((List.all_eq_true.mp ((List.all_eq_true.mp state_init3_sound) j (List.mem_finRange j)))
              b₁ (by cases b₁ <;> simp))) k₂ (List.mem_finRange k₂))) b₂
              (by cases b₂ <;> simp))) k₃ (List.mem_finRange k₃)
          have hcond : (qLt (lrN k₂ b₂) (5, 2) && adm3Bool b₁ (tauStarQ k₂) b₂ j k₃) = true := by
            simp [hlt, hadm3]
          dsimp only at hsound; simp only [hcond, ↓reduceIte] at hsound
          cases hfnd : findState? (tauStarQ k₂) b₂ k₃ (qMax (lrN k₂ b₂) (1, 1)) with
          | none => rw [hfnd] at hsound; simp at hsound
          | some s₃ =>
            rw [hfnd] at hsound
            simp only [Bool.and_eq_true, beq_iff_eq] at hsound
            rcases hsound with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            have hC₃_in : ∀ ω ∈ C₃ b₂, inState init 3 s₃ ω := fun ω hω ↦ by
              have hstat_lt : aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init 3 ω <
                  Real.log (5 / 2) := by
                rw [hstat3 ω hω]; exact (Real.log_lt_log_iff hlr_pos (by norm_num)).mpr hltR
              have hT3 := aquteStop_step_lt init (Real.log (5 / 2)) le_rfl
                (aquteStop_gt_two init _ ω) hstat_lt
              rw [inState_def]
              refine ⟨le_rfl, hT3, ?_, ?_, ?_, ?_⟩
              · change threshSeq π 2 ω = _
                rw [hthresh2 ω hω.1, h1]
              · change bitSeq π 2 ω = _
                rw [hω.2, h2]
              · rw [aquteEst_eq, hτ3_win ω hω, hb3_win ω hω, hk₃_eq, h3]
              · have hs₃_pos := stateSpec_es_pos s₃
                have heq_R := (qEq_iff hs₃_pos.1
                  (by rw [qMax_def]; split_ifs <;> first | decide | exact hlr_den)).mp h4
                rw [qReal_max hlr_den (by decide)] at heq_R
                rw [Real.exp_monotone.map_max, hstat3 ω hω, Real.exp_log hlr_pos, Real.exp_zero]
                simpa [qReal_def] using heq_R.symm
            rw [integral_remTail_eq_valN init N 3 (by norm_num) s₃ (C₃ b₂) (hC₃_meas b₂) hC₃_in,
              hC₃_prob b₂, qReal_mul]
            let mFun : Fin 3 → QN := fun k' ↦
              if adm3Bool b₁ (tauStarQ k₂) b₂ j k' then
                match findState? (tauStarQ k₂) b₂ k' (qMax (lrN k₂ b₂) (1, 1)) with
                | some s' => rUb s' | none => (0, 1)
              else (0, 1)
            have hmFun_pos : ∀ k' : Fin 3, 0 < (mFun k').2 := fun k' ↦ by
              dsimp [mFun]; split_ifs
              · cases findState? (tauStarQ k₂) b₂ k' (qMax (lrN k₂ b₂) (1, 1)) with
                | none => decide
                | some s' => exact rUb_den_pos s'
              · decide
            have hle_m := qReal_maxFin3Q mFun hmFun_pos k₃
            have hmk₃ : qReal (mFun k₃) = qReal (rUb s₃) := by
              dsimp [mFun]; simp only [hadm3, ↓reduceIte, hfnd]
            rw [hmk₃] at hle_m
            have hp_nn : 0 ≤ qReal (pbN b₂ 3 (bitQN (tauStarQ k₂))) := by
              rw [qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            calc P.real (C₂ b₀ b₁) * qReal (pbN b₂ 3 (bitQN (tauStarQ k₂))) * valN N s₃
                ≤ P.real (C₂ b₀ b₁) * qReal (pbN b₂ 3 (bitQN (tauStarQ k₂))) * qReal (rUb s₃) :=
                  mul_le_mul_of_nonneg_left (valN_le_rUb N s₃)
                    (mul_nonneg measureReal_nonneg hp_nn)
              _ ≤ P.real (C₂ b₀ b₁) *
                    (qReal (pbN b₂ 3 (bitQN (tauStarQ k₂))) * qReal (maxFin3Q mFun)) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hle_m hp_nn) measureReal_nonneg
        · have hgeR : 5 / 2 ≤ qReal (lrN k₂ b₂) := not_lt.mp fun hl ↦ hlt <|
            (qLt_iff hlr_den (by norm_num)).mpr (by simpa [qReal_def] using hl)
          have hstop : ∀ ω ∈ C₃ b₂, remTail init 3 N ω = 0 := fun ω hω ↦ by
            have hstat_ge : Real.log (5 / 2) ≤
                aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init 3 ω := by
              rw [hstat3 ω hω, ← Real.exp_le_exp, Real.exp_log hlr_pos, Real.exp_log (by norm_num)]
              exact hgeR
            have hns := aquteStop_step_not_lt init (Real.log (5 / 2)) le_rfl hstat_ge
            rw [remTail_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
            have hnlt : ¬ (((3 + n : ℕ) : WithTop ℕ) < T ω) := fun h ↦
              hns (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right 3 n)) h)
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
          have hlt_f : qLt (lrN k₂ b₂) (5, 2) = false := Bool.eq_false_iff.mpr hlt
          simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
          rw [setIntegral_congr_fun (hC₃_amb b₂) hstop]
          simp [qReal_def]
      have hrem_int2 : IntegrableOn (remTail init 3 N) (C₂ b₀ b₁) P :=
        (Integrable.of_bound (measurable_remTail init 3 N).aestronglyMeasurable (N : ℝ)
          (Eventually.of_forall fun ω ↦ by
            rw [remTail_def, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
            exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
              split_ifs <;> norm_num).trans_eq (by simp))
          ).integrableOn
      have hvalK2_eq : ∀ k₂' : Fin 3, qReal (valK2N b₁ j k₂') = 1 +
          qReal (if qLt (lrN k₂' true) (5, 2) then
            qMul (pbN true 3 (bitQN (tauStarQ k₂'))) (maxFin3Q fun k₃ ↦
              if adm3Bool b₁ (tauStarQ k₂') true j k₃ then
                match findState? (tauStarQ k₂') true k₃ (qMax (lrN k₂' true) (1, 1)) with
                | some s₃ => rUb s₃ | none => (0, 1)
              else (0, 1))
            else (0, 1)) +
          qReal (if qLt (lrN k₂' false) (5, 2) then
            qMul (pbN false 3 (bitQN (tauStarQ k₂'))) (maxFin3Q fun k₃ ↦
              if adm3Bool b₁ (tauStarQ k₂') false j k₃ then
                match findState? (tauStarQ k₂') false k₃ (qMax (lrN k₂' false) (1, 1)) with
                | some s₃ => rUb s₃ | none => (0, 1)
              else (0, 1))
            else (0, 1)) := fun k₂' ↦ by
        have hbr : ∀ b₂ : Bool, 0 < (if qLt (lrN k₂' b₂) (5, 2) then
            qMul (pbN b₂ 3 (bitQN (tauStarQ k₂'))) (maxFin3Q fun k₃ ↦
              if adm3Bool b₁ (tauStarQ k₂') b₂ j k₃ then
                match findState? (tauStarQ k₂') b₂ k₃ (qMax (lrN k₂' b₂) (1, 1)) with
                | some s₃ => rUb s₃ | none => (0, 1)
              else (0, 1))
            else (0, 1)).2 := fun b₂ ↦ by
          split_ifs
          · have hvt := bitQN_valid (tauStarQ k₂')
            rw [qMul_def]
            refine Nat.mul_pos (pbN_valid b₂ hvt.1 hvt.2).2.2
              (qReal_maxFin3Q_eq_sup _ fun k₃ ↦ ?_).1
            split_ifs
            · cases findState? (tauStarQ k₂') b₂ k₃ (qMax (lrN k₂' b₂) (1, 1)) with
              | none => decide
              | some s₃ => exact rUb_den_pos s₃
            · decide
          · decide
        have hadd_den : 0 < (qAdd (if qLt (lrN k₂' true) (5, 2) then
            qMul (pbN true 3 (bitQN (tauStarQ k₂'))) (maxFin3Q fun k₃ ↦
              if adm3Bool b₁ (tauStarQ k₂') true j k₃ then
                match findState? (tauStarQ k₂') true k₃ (qMax (lrN k₂' true) (1, 1)) with
                | some s₃ => rUb s₃ | none => (0, 1)
              else (0, 1))
            else (0, 1))
            (if qLt (lrN k₂' false) (5, 2) then
            qMul (pbN false 3 (bitQN (tauStarQ k₂'))) (maxFin3Q fun k₃ ↦
              if adm3Bool b₁ (tauStarQ k₂') false j k₃ then
                match findState? (tauStarQ k₂') false k₃ (qMax (lrN k₂' false) (1, 1)) with
                | some s₃ => rUb s₃ | none => (0, 1)
              else (0, 1))
            else (0, 1))).2 := by
          rw [qAdd_def]; exact Nat.mul_pos (hbr true) (hbr false)
        simp only [valK2N_def]
        have hadd := qReal_add (a := (1, 1)) (by decide) hadd_den.ne'
        have hadd2 := qReal_add (hbr true).ne' (hbr false).ne'
        have h11 : qReal (1, 1) = (1 : ℝ) := by simp [qReal_def]
        exact hadd.trans (by rw [h11, hadd2]; push_cast; ring)
      let wFun : Fin 3 → QN := fun k₂' ↦ if adm2Bool b₀ b₁ i j k₂' then valK2N b₁ j k₂' else (0, 1)
      have hwFun_pos : ∀ k₂', 0 < (wFun k₂').2 := fun k₂' ↦ by
        dsimp [wFun]; split_ifs <;> [exact valK2N_den_pos b₁ j k₂'; decide]
      have hle_wBox : qReal (valK2N b₁ j k₂) ≤ qReal (wBoxN i j b₀ b₁) := by
        have h1 := qReal_maxFin3Q wFun hwFun_pos k₂
        have h2 : wFun k₂ = valK2N b₁ j k₂ := by dsimp [wFun]; simp only [hadm2, ↓reduceIte]
        rw [h2] at h1
        exact h1
      have hsplit2 : ∫ ω in C₂ b₀ b₁, (1 + remTail init 3 N ω) ∂P =
          P.real (C₂ b₀ b₁) +
            (∫ ω in C₃ true, remTail init 3 N ω ∂P +
              ∫ ω in C₃ false, remTail init 3 N ω ∂P) := by
        rw [integral_add (integrableOn_const (C := (1 : ℝ))) hrem_int2,
          setIntegral_const, smul_eq_mul, mul_one]
        congr 1
        rw [hC₃_union, setIntegral_union hC₃_disj (hC₃_amb false)
          (hrem_int2.mono_set (hC₃_union ▸ Set.subset_union_left))
          (hrem_int2.mono_set (hC₃_union ▸ Set.subset_union_right))]
      have ht_bd := hC₃_bound true
      have hf_bd := hC₃_bound false
      have hsum_bd : ∫ ω in C₃ true, remTail init 3 N ω ∂P +
        ∫ ω in C₃ false, remTail init 3 N ω ∂P ≤
          P.real (C₂ b₀ b₁) * (qReal (valK2N b₁ j k₂) - 1) := by
        calc ∫ ω in C₃ true, remTail init 3 N ω ∂P +
              ∫ ω in C₃ false, remTail init 3 N ω ∂P
            ≤ P.real (C₂ b₀ b₁) * qReal (if qLt (lrN k₂ true) (5, 2) then _ else (0, 1)) +
                P.real (C₂ b₀ b₁) * qReal (if qLt (lrN k₂ false) (5, 2) then _ else (0, 1)) :=
              add_le_add ht_bd hf_bd
          _ = P.real (C₂ b₀ b₁) * (qReal (valK2N b₁ j k₂) - 1) := by
              rw [hvalK2_eq k₂]; ring
      calc ∫ ω in C₂ b₀ b₁, (1 + remTail init 3 N ω) ∂P
          = P.real (C₂ b₀ b₁) +
              (∫ ω in C₃ true, remTail init 3 N ω ∂P +
                ∫ ω in C₃ false, remTail init 3 N ω ∂P) := hsplit2
        _ ≤ P.real (C₂ b₀ b₁) + P.real (C₂ b₀ b₁) * (qReal (valK2N b₁ j k₂) - 1) := by linarith
        _ = P.real (C₂ b₀ b₁) * qReal (valK2N b₁ j k₂) := by ring
        _ ≤ P.real (C₂ b₀ b₁) * qReal (wBoxN i j b₀ b₁) :=
            mul_le_mul_of_nonneg_left hle_wBox measureReal_nonneg
    have hdisjB : Disjoint (B₁ true) (B₁ false) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have : (1 : ℤ) = -1 := h1.symm.trans h2; norm_num at this
    have hunionB : (Set.univ : Set (ℕ → ℝ)) = B₁ true ∪ B₁ false := by
      ext ω; simp only [Set.mem_univ, Set.mem_union, B₁, Set.mem_ofPred_eq, true_iff]
      rcases bitSeq_eq_one_or_neg_one π 0 ω with h1 | h2 <;> [exact Or.inl h1; exact Or.inr h2]
    have hdisjC : ∀ b₀, Disjoint (C₂ b₀ true) (C₂ b₀ false) := fun b₀ ↦
      Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        have : (1 : ℤ) = -1 := h1.symm.trans h2; norm_num at this
    have hunionC : ∀ b₀, B₁ b₀ = C₂ b₀ true ∪ C₂ b₀ false := fun b₀ ↦ by
      ext ω; constructor
      · intro hω
        rcases bitSeq_eq_one_or_neg_one π 1 ω with h1 | h2
        · exact Or.inl ⟨hω, h1⟩
        · exact Or.inr ⟨hω, h2⟩
      · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
    have hint_all : Integrable (fun ω ↦ 1 + remTail init 3 N ω) P :=
      (integrable_const (1 : ℝ)).add <| Integrable.of_bound
        (measurable_remTail init 3 N).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [remTail_def, Real.norm_eq_abs,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
          have hle : (∑ n ∈ Finset.range N,
              if ((3 + n : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) ≤
              ∑ _ ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          simpa using hle)
    have hint_split : ∫ ω, (1 + remTail init 3 N ω) ∂P =
        ∫ ω in C₂ true true, (1 + remTail init 3 N ω) ∂P +
        ∫ ω in C₂ true false, (1 + remTail init 3 N ω) ∂P +
        ∫ ω in C₂ false true, (1 + remTail init 3 N ω) ∂P +
        ∫ ω in C₂ false false, (1 + remTail init 3 N ω) ∂P := by
      rw [← setIntegral_univ, hunionB, setIntegral_union hdisjB
        ((bitFiltration π).le 1 _ (hB₁_meas false))
        (hint_all.integrableOn) (hint_all.integrableOn),
        hunionC true, setIntegral_union (hdisjC true) (hC₂_amb true false)
          hint_all.integrableOn hint_all.integrableOn,
        hunionC false, setIntegral_union (hdisjC false) (hC₂_amb false false)
          hint_all.integrableOn hint_all.integrableOn]
      ring
    have hsum_le_192 : ∑ t ∈ Finset.range (3 + N), P.real {ω | (t : WithTop ℕ) < T ω} ≤ 19 / 2 := by
      rw [hreal_sum, hint_split]
      have hbox := boxUB_ge_bilinear i j hi_mem hj_mem
      have h11 := hC₂_bound true true; rw [hC₂_prob] at h11
      have h10 := hC₂_bound true false; rw [hC₂_prob] at h10
      have h01 := hC₂_bound false true; rw [hC₂_prob] at h01
      have h00 := hC₂_bound false false; rw [hC₂_prob] at h00
      linarith
    calc ∑ t ∈ Finset.range (3 + N), P {ω | (t : WithTop ℕ) < T ω}
        = ∑ t ∈ Finset.range (3 + N), ENNReal.ofReal (P.real {ω | (t : WithTop ℕ) < T ω}) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ = ENNReal.ofReal (∑ t ∈ Finset.range (3 + N), P.real {ω | (t : WithTop ℕ) < T ω}) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg).symm
      _ ≤ ENNReal.ofReal (19 / 2) := ENNReal.ofReal_le_ofReal hsum_le_192
  rw [hlint_eq, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (3 + N) := fun t ht ↦ by
    rw [Finset.mem_range]
    have h1 : t < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
    omega
  exact (Finset.sum_le_sum_of_subset hsub).trans (hprefix_le N)

/-- Uniform supremum bound over all deterministic `2`-step initial prefixes `c : Fin 2 → ℝ` in
`[0, 1]`. -/
theorem cex_sup_constPrefix_le :
    ⨆ (c : Fin 2 → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1),
      ∫⁻ ω, ENat.toENNReal (aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num)
          (constPrefixPolicy 2 c hc (by norm_num)) (Real.log (5 / 2)) ω)
        ∂(changeMeasure cexFamily 0 3 0) ≤ ENNReal.ofReal (19 / 2) :=
  iSup_le fun c ↦ iSup_le fun hc ↦ cex_constPrefix_le c hc

end Papers.arxiv_2608_18391
