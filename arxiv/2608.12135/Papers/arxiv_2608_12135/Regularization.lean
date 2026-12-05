module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12135.RainsDuality

import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularization of Exact PPT Distillation and the Min-Rains Upper Bound

This module formalizes Appendix A (`lem:regularized-rate-exists`, `main.tex` lines 1169–1256)
and the Section 2 upper bound `E_{0,PPT}^∞(ρ) ≤ R_min(ρ)` (`main.tex` Eqs. (2.4), (2.11)–(2.12)).

## Main results

* `Papers.arxiv_2608_12135.W0_bipartiteKron_le`: submultiplicativity `W₀(P ⊗ Q) ≤ W₀(P) W₀(Q)`
  (Eq. (A.1)).
* `Papers.arxiv_2608_12135.regularized_rate_exists` (Lemma A.1): superadditivity and Fekete
  convergence of both continuous and integer-output normalized rates to the same finite supremum
  (Eq. (A.3)).
* `Papers.arxiv_2608_12135.regularizedDistillable_eq_iSup_continuousRateSeq` and
  `Papers.arxiv_2608_12135.tendsto_oneShotDistillable_div_regularizedDistillable`: equivalence of
  operational and continuous regularizations (Eq. (2.4)).
* `Papers.arxiv_2608_12135.regularizedDistillable_le_minRains`: general upper bound
  `E_{0,PPT}^∞(ρ) ≤ R_min(ρ)` (Eq. (2.12)).
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

section Submultiplicativity

/-- **Submultiplicativity of `W₀`** (`main.tex` Lemma A.1, Eq. (A.1)):
for orthogonal projections `P` and `Q`, `W₀(P ⊗ Q) ≤ W₀(P) W₀(Q)`. -/
theorem W0_bipartiteKron_le {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [DecidableEq α₁] [DecidableEq β₁]
    [Fintype α₂] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    {P : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {Q : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    W₀ (bipartiteKron P Q) ≤ W₀ P * W₀ Q := by
  obtain ⟨E, hPE, hE1, hEW⟩ := exists_W0_attained hP
  obtain ⟨F, hQF, hF1, hFW⟩ := exists_W0_attained hQ
  have hE_psd : E.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hP.nonneg.trans hPE)
  have hF_psd : F.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hQ.nonneg.trans hQF)
  have hlow : bipartiteKron P Q ≤ bipartiteKron E F :=
    bipartiteKron_le_bipartiteKron hP.posSemidef hPE hQ.posSemidef hQF
  have hhigh : bipartiteKron E F ≤ 1 := by
    rw [← bipartiteKron_one]
    exact bipartiteKron_le_bipartiteKron hE_psd hE1 hF_psd hF1
  calc W₀ (bipartiteKron P Q)
      ≤ ‖partialTranspose (bipartiteKron E F)‖ := W0_le_of_feasible hlow hhigh
    _ = ‖partialTranspose E‖ * ‖partialTranspose F‖ := by
        rw [partialTranspose_bipartiteKron, l2_opNorm_bipartiteKron]
    _ = W₀ P * W₀ Q := by rw [hEW, hFW]

/-- `W₀ (bipartitePow P 0) = 1`. -/
theorem W0_bipartitePow_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ) :
    W₀ (bipartitePow P 0) = 1 := by
  rw [bipartitePow_zero]
  have h1ne : (1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ) ≠ 0 := by
    intro h0
    let p : (Fin 0 → α) × (Fin 0 → β) := (Fin.elim0, Fin.elim0)
    have hp := congrFun (congrFun h0 p) p
    simp at hp
  have hb := W0_bounds isOrthProj_one h1ne
  have htr : (1 : Matrix ((Fin 0 → α) × (Fin 0 → β)) ((Fin 0 → α) × (Fin 0 → β)) ℂ).trace.re /
      (Fintype.card ((Fin 0 → α) × (Fin 0 → β)) : ℝ) = 1 := by
    simp
  rw [htr] at hb
  exact le_antisymm hb.2.2 hb.2.1

/-- `W₀ (P^{⊗ 1}) = W₀ P`. -/
theorem W0_bipartitePow_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ) :
    W₀ (bipartitePow P 1) = W₀ P := by
  have h := W0_reindex_prod (finOneArrowEquiv α) (finOneArrowEquiv β) (bipartitePow P 1)
  rw [bipartitePow_one_reindex] at h
  exact h.symm

/-- Submultiplicativity along tensor powers: `W₀ (P^{⊗ (m + n)}) ≤ W₀ (P^{⊗ m}) W₀ (P^{⊗ n})`. -/
theorem W0_bipartitePow_add_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (m n : ℕ) :
    W₀ (bipartitePow P (m + n)) ≤ W₀ (bipartitePow P m) * W₀ (bipartitePow P n) := by
  have h := W0_reindex_prod (finAddArrowEquiv α m n) (finAddArrowEquiv β m n)
    (bipartitePow P (m + n))
  rw [bipartitePow_add_reindex] at h
  rw [← h]
  exact W0_bipartiteKron_le (hP.bipartitePow m) (hP.bipartitePow n)

/-- Finite-dimensional bounds on `W₀(P^{⊗ n})` (`main.tex` Eq. (A.4)):
`0 < (Tr(P) / d)^n ≤ W₀(P^{⊗ n}) ≤ 1`. -/
theorem W0_bipartitePow_bounds {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) (n : ℕ) :
    0 < (P.trace.re / (Fintype.card (α × β) : ℝ)) ^ n ∧
      (P.trace.re / (Fintype.card (α × β) : ℝ)) ^ n ≤ W₀ (bipartitePow P n) ∧
      W₀ (bipartitePow P n) ≤ 1 := by
  have hb := W0_bounds (hP.bipartitePow n) (bipartitePow_ne_zero hP hne n)
  have htr : (bipartitePow P n).trace.re = P.trace.re ^ n := by
    rw [trace_bipartitePow]
    conv_lhs => rw [posSemidef_trace_eq_ofReal_re hP.posSemidef]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hcard : (Fintype.card ((Fin n → α) × (Fin n → β)) : ℝ) =
      (Fintype.card (α × β) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [htr, hcard, ← div_pow] at hb
  exact hb

end Submultiplicativity

/-! ### Continuous and integer-output regularization (Appendix A, Lemma A.1) -/

section FeketeRegularization

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Continuous block-length sequence `a_n := -log₂ W₀(P^{⊗ n})` (`main.tex` Eq. (A.2)). -/
@[expose] noncomputable def continuousRateSeq (P : Matrix (α × β) (α × β) ℂ) (n : ℕ) : ℝ :=
  -Real.logb 2 (W₀ (bipartitePow P n))

/-- Integer-output block-length sequence `b_n := log₂ ⌊W₀(P^{⊗ n})⁻¹⌋` (`main.tex` Eq. (A.2)). -/
@[expose] noncomputable def integerRateSeq (P : Matrix (α × β) (α × β) ℂ) (n : ℕ) : ℝ :=
  Real.logb 2 (Nat.floor (W₀ (bipartitePow P n))⁻¹ : ℝ)

theorem continuousRateSeq_zero (P : Matrix (α × β) (α × β) ℂ) :
    continuousRateSeq P 0 = 0 := by
  simp [continuousRateSeq, W0_bipartitePow_zero]

theorem integerRateSeq_zero (P : Matrix (α × β) (α × β) ℂ) :
    integerRateSeq P 0 = 0 := by
  simp [integerRateSeq, W0_bipartitePow_zero]

/-- Finite bounds `0 ≤ a_n ≤ n log₂(d / Tr(P))` (`main.tex` Eq. (A.4)). -/
theorem continuousRateSeq_bounds {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) (n : ℕ) :
    0 ≤ continuousRateSeq P n ∧
      continuousRateSeq P n ≤ (n : ℝ) * Real.logb 2 ((Fintype.card (α × β) : ℝ) / P.trace.re) := by
  have hb := W0_bipartitePow_bounds hP hne n
  have htr_pos : 0 < P.trace.re := hP.trace_re_pos_of_ne_zero hne
  have hcard_pos : (0 : ℝ) < Fintype.card (α × β) := by
    have hnonempty : Nonempty (α × β) := by
      by_contra hempty
      have : IsEmpty (α × β) := not_nonempty_iff.mp hempty
      exact hne (Subsingleton.elim P 0)
    exact_mod_cast Fintype.card_pos
  have hWpos : 0 < W₀ (bipartitePow P n) := lt_of_lt_of_le hb.1 hb.2.1
  constructor
  · unfold continuousRateSeq
    have hlog : Real.logb 2 (W₀ (bipartitePow P n)) ≤ 0 := by
      simpa using Real.logb_le_logb_of_le one_lt_two hWpos hb.2.2
    linarith
  · unfold continuousRateSeq
    have hlog := Real.logb_le_logb_of_le one_lt_two hb.1 hb.2.1
    rw [Real.logb_pow, Real.logb_div htr_pos.ne' hcard_pos.ne'] at hlog
    rw [Real.logb_div hcard_pos.ne' htr_pos.ne']
    linarith

/-- Superadditivity of `a_n`: `a_m + a_n ≤ a_{m + n}`. -/
theorem continuousRateSeq_superadditive {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) (m n : ℕ) :
    continuousRateSeq P m + continuousRateSeq P n ≤ continuousRateSeq P (m + n) := by
  have hm := W0_pos (hP.bipartitePow m) (bipartitePow_ne_zero hP hne m)
  have hn := W0_pos (hP.bipartitePow n) (bipartitePow_ne_zero hP hne n)
  have hmn := W0_pos (hP.bipartitePow (m + n)) (bipartitePow_ne_zero hP hne (m + n))
  have hle := W0_bipartitePow_add_le hP m n
  have hlog := Real.logb_le_logb_of_le one_lt_two hmn hle
  rw [Real.logb_mul hm.ne' hn.ne'] at hlog
  unfold continuousRateSeq
  linarith

/-- Superadditivity of `b_n`: `b_m + b_n ≤ b_{m + n}` (`main.tex` Eq. (A.5)). -/
theorem integerRateSeq_superadditive {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) (m n : ℕ) :
    integerRateSeq P m + integerRateSeq P n ≤ integerRateSeq P (m + n) := by
  have hm := W0_pos (hP.bipartitePow m) (bipartitePow_ne_zero hP hne m)
  have hn := W0_pos (hP.bipartitePow n) (bipartitePow_ne_zero hP hne n)
  have hmn := W0_pos (hP.bipartitePow (m + n)) (bipartitePow_ne_zero hP hne (m + n))
  have hm_le : W₀ (bipartitePow P m) ≤ 1 := W0_le_one (hP.bipartitePow m)
  have hn_le : W₀ (bipartitePow P n) ≤ 1 := W0_le_one (hP.bipartitePow n)
  have hxm : 1 ≤ (W₀ (bipartitePow P m))⁻¹ := (one_le_inv₀ hm).mpr hm_le
  have hxn : 1 ≤ (W₀ (bipartitePow P n))⁻¹ := (one_le_inv₀ hn).mpr hn_le
  have hfm_ge : 1 ≤ Nat.floor (W₀ (bipartitePow P m))⁻¹ := Nat.le_floor (by simpa using hxm)
  have hfn_ge : 1 ≤ Nat.floor (W₀ (bipartitePow P n))⁻¹ := Nat.le_floor (by simpa using hxn)
  have hinv_le : (W₀ (bipartitePow P m))⁻¹ * (W₀ (bipartitePow P n))⁻¹ ≤
      (W₀ (bipartitePow P (m + n)))⁻¹ := by
    rw [← mul_inv]
    exact (inv_le_inv₀ (mul_pos hm hn) hmn).mpr (W0_bipartitePow_add_le hP m n)
  have hprod_le : (Nat.floor (W₀ (bipartitePow P m))⁻¹ *
      Nat.floor (W₀ (bipartitePow P n))⁻¹ : ℕ) ≤
      Nat.floor (W₀ (bipartitePow P (m + n)))⁻¹ := by
    refine Nat.le_floor ?_
    push_cast
    calc (Nat.floor (W₀ (bipartitePow P m))⁻¹ : ℝ) * (Nat.floor (W₀ (bipartitePow P n))⁻¹ : ℝ)
        ≤ (W₀ (bipartitePow P m))⁻¹ * (W₀ (bipartitePow P n))⁻¹ :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
      _ ≤ (W₀ (bipartitePow P (m + n)))⁻¹ := hinv_le
  have hfm_pos : (0 : ℝ) < (Nat.floor (W₀ (bipartitePow P m))⁻¹ : ℝ) := by exact_mod_cast hfm_ge
  have hfn_pos : (0 : ℝ) < (Nat.floor (W₀ (bipartitePow P n))⁻¹ : ℝ) := by exact_mod_cast hfn_ge
  have hlog := Real.logb_le_logb_of_le one_lt_two (mul_pos hfm_pos hfn_pos)
    (by exact_mod_cast hprod_le : (Nat.floor (W₀ (bipartitePow P m))⁻¹ : ℝ) *
      (Nat.floor (W₀ (bipartitePow P n))⁻¹ : ℝ) ≤ (Nat.floor (W₀ (bipartitePow P (m + n)))⁻¹ : ℝ))
  rw [Real.logb_mul hfm_pos.ne' hfn_pos.ne'] at hlog
  exact hlog

/-- Blockwise comparison `a_n - 1 ≤ b_n ≤ a_n` (`main.tex` Eq. (A.6)). -/
theorem continuousRateSeq_sub_one_le_integerRateSeq {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) (n : ℕ) :
    continuousRateSeq P n - 1 ≤ integerRateSeq P n ∧
      integerRateSeq P n ≤ continuousRateSeq P n := by
  have hWpos := W0_pos (hP.bipartitePow n) (bipartitePow_ne_zero hP hne n)
  have hWle := W0_le_one (hP.bipartitePow n)
  let x : ℝ := (W₀ (bipartitePow P n))⁻¹
  have hx1 : 1 ≤ x := (one_le_inv₀ hWpos).mpr hWle
  have hxpos : 0 < x := by linarith
  have hfl_ge : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx1)
  have hfl_pos : (0 : ℝ) < (Nat.floor x : ℝ) := by exact_mod_cast hfl_ge
  have ha : continuousRateSeq P n = Real.logb 2 x := by
    simp [continuousRateSeq, x, Real.logb_inv]
  rw [ha]
  constructor
  · have hhalf : x / 2 ≤ (Nat.floor x : ℝ) := by
      by_cases hx2 : x < 2
      · have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl_ge
        linarith
      · push Not at hx2
        have hsub : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
        linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : 0 < x / 2) hhalf
    rw [Real.logb_div hxpos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two] at hlog
    exact hlog
  · exact Real.logb_le_logb_of_le one_lt_two hfl_pos (Nat.floor_le hxpos.le)

/-- **Lemma A.1 (Continuous and integer-output regularization)** (`main.tex`
`lem:regularized-rate-exists`, Eq. (A.3)): both sequences `a_n` and `b_n` are superadditive,
their normalized limits exist and are finite, and all four quantities coincide:
`sup_{n ≥ 1} b_n / n = lim_{n → ∞} b_n / n = lim_{n → ∞} a_n / n = sup_{n ≥ 1} a_n / n`. -/
theorem regularized_rate_exists {P : Matrix (α × β) (α × β) ℂ}
    (hP : IsOrthProj P) (hne : P ≠ 0) :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ => integerRateSeq P n / (n : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => continuousRateSeq P n / (n : ℝ)) atTop (𝓝 L) ∧
      (⨆ n : { n : ℕ // 1 ≤ n }, integerRateSeq P n.1 / (n.1 : ℝ)) = L ∧
      (⨆ n : { n : ℕ // 1 ≤ n }, continuousRateSeq P n.1 / (n.1 : ℝ)) = L := by
  let C : ℝ := Real.logb 2 ((Fintype.card (α × β) : ℝ) / P.trace.re)
  have hC_nn : 0 ≤ C := by
    have hb1 := continuousRateSeq_bounds hP hne 1
    simp only [Nat.cast_one, one_mul] at hb1
    exact hb1.1.trans hb1.2
  -- Apply Fekete's lemma (`Subadditive.tendsto_lim`) to `-a_n` and `-b_n`.
  let ua : ℕ → ℝ := fun n => -continuousRateSeq P n
  let ub : ℕ → ℝ := fun n => -integerRateSeq P n
  have hua : Subadditive ua := fun m n => by
    dsimp only [ua]; linarith [continuousRateSeq_superadditive hP hne m n]
  have hub : Subadditive ub := fun m n => by
    dsimp only [ub]; linarith [integerRateSeq_superadditive hP hne m n]
  have hbdd_a : BddBelow (Set.range fun n : ℕ => ua n / (n : ℝ)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp [ua, continuousRateSeq_zero, hC_nn]
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hle := (continuousRateSeq_bounds hP hne n).2
      dsimp only [ua]
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hn_pos, mul_comm]
      exact hle
  have hbdd_b : BddBelow (Set.range fun n : ℕ => ub n / (n : ℝ)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp [ub, integerRateSeq_zero, hC_nn]
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hba := (continuousRateSeq_sub_one_le_integerRateSeq hP hne n).2
      have hle := hba.trans (continuousRateSeq_bounds hP hne n).2
      dsimp only [ub]
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hn_pos, mul_comm]
      exact hle
  let La : ℝ := -hua.lim
  let Lb : ℝ := -hub.lim
  have hta : Tendsto (fun n : ℕ => continuousRateSeq P n / (n : ℝ)) atTop (𝓝 La) := by
    have h := (hua.tendsto_lim hbdd_a).neg
    refine h.congr fun n => ?_
    simp [ua, neg_div]
  have htb : Tendsto (fun n : ℕ => integerRateSeq P n / (n : ℝ)) atTop (𝓝 Lb) := by
    have h := (hub.tendsto_lim hbdd_b).neg
    refine h.congr fun n => ?_
    simp [ub, neg_div]
  -- Show `Lb = La` by the squeeze `a_n / n - 1 / n ≤ b_n / n ≤ a_n / n`.
  have hLa_eq_Lb : Lb = La := by
    have hsub : Tendsto (fun n : ℕ => continuousRateSeq P n / (n : ℝ) - 1 / (n : ℝ))
        atTop (𝓝 (La - 0)) :=
      hta.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub
    have hle1 : La ≤ Lb :=
      le_of_tendsto_of_tendsto hsub htb (eventually_atTop.mpr ⟨1, fun n hn => by
        dsimp only
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hcomp := (continuousRateSeq_sub_one_le_integerRateSeq hP hne n).1
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hcomp hn_pos.le⟩)
    have hle2 : Lb ≤ La :=
      le_of_tendsto_of_tendsto htb hta (eventually_atTop.mpr ⟨1, fun n hn => by
        dsimp only
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hcomp := (continuousRateSeq_sub_one_le_integerRateSeq hP hne n).2
        exact div_le_div_of_nonneg_right hcomp hn_pos.le⟩)
    exact le_antisymm hle2 hle1
  rw [hLa_eq_Lb] at htb
  -- Identify both suprema over `n ≥ 1` with `La`.
  have hsup_a : (⨆ n : { n : ℕ // 1 ≤ n }, continuousRateSeq P n.1 / (n.1 : ℝ)) = La := by
    have hle : ∀ n : { n : ℕ // 1 ≤ n }, continuousRateSeq P n.1 / (n.1 : ℝ) ≤ La := by
      intro ⟨n, hn⟩
      have h := hua.lim_le_div hbdd_a (Nat.pos_iff_ne_zero.mp hn)
      dsimp only [ua, La] at h ⊢
      rw [neg_div] at h
      linarith
    apply le_antisymm (ciSup_le hle)
    have hbdd_sup : BddAbove (Set.range fun m : { n : ℕ // 1 ≤ n } =>
        continuousRateSeq P m.1 / (m.1 : ℝ)) := ⟨La, by rintro _ ⟨m, rfl⟩; exact hle m⟩
    refine le_of_tendsto hta (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    exact le_ciSup hbdd_sup ⟨n, hn⟩
  have hsup_b : (⨆ n : { n : ℕ // 1 ≤ n }, integerRateSeq P n.1 / (n.1 : ℝ)) = La := by
    have hle : ∀ n : { n : ℕ // 1 ≤ n }, integerRateSeq P n.1 / (n.1 : ℝ) ≤ La := by
      intro ⟨n, hn⟩
      have h := hub.lim_le_div hbdd_b (Nat.pos_iff_ne_zero.mp hn)
      dsimp only [ub] at h
      rw [neg_div] at h
      have : integerRateSeq P n / (n : ℝ) ≤ Lb := by dsimp only [Lb]; linarith
      rwa [hLa_eq_Lb] at this
    apply le_antisymm (ciSup_le hle)
    have hbdd_sup : BddAbove (Set.range fun m : { n : ℕ // 1 ≤ n } =>
        integerRateSeq P m.1 / (m.1 : ℝ)) := ⟨La, by rintro _ ⟨m, rfl⟩; exact hle m⟩
    refine le_of_tendsto htb (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    exact le_ciSup hbdd_sup ⟨n, hn⟩
  exact ⟨La, htb, hta, hsup_b, hsup_a⟩

end FeketeRegularization

/-! ### Equivalence of operational and continuous regularizations and min-Rains bound -/

section RegularizedRate

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- On tensor powers of a density matrix `ρ`, operational one-shot distillation equals `b_n`. -/
theorem oneShotDistillableOperational_bipartitePow_eq_integerRateSeq
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (n : ℕ) :
    oneShotDistillableOperational (bipartitePow ρ n) = integerRateSeq (supportProj ρ) n := by
  rw [oneShotDistillableOperational_eq_logb_floor (isDensityMatrix_bipartitePow hρ n),
    supportProj_bipartitePow hρ.posSemidef n]
  rfl

/-- On tensor powers of a density matrix `ρ`, continuous one-shot distillation equals `a_n`. -/
theorem oneShotDistillable_bipartitePow_eq_continuousRateSeq
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (n : ℕ) :
    oneShotDistillable (bipartitePow ρ n) = continuousRateSeq (supportProj ρ) n := by
  change -Real.logb 2 (W₀ (supportProj (bipartitePow ρ n))) = _
  rw [supportProj_bipartitePow hρ.posSemidef n]
  rfl

/-- `regularizedDistillable ρ` equals `⨆_{n ≥ 1} a_n / n` (`main.tex` Eq. (2.4)). -/
theorem regularizedDistillable_eq_iSup_continuousRateSeq {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    regularizedDistillable ρ =
      ⨆ n : { n : ℕ // 1 ≤ n }, continuousRateSeq (supportProj ρ) n.1 / (n.1 : ℝ) := by
  obtain ⟨L, _, _, hsup_b, hsup_a⟩ :=
    regularized_rate_exists (isOrthProj_supportProj ρ) (supportProj_ne_zero_of_isDensityMatrix hρ)
  have heq : regularizedDistillable ρ =
      ⨆ n : { n : ℕ // 1 ≤ n }, integerRateSeq (supportProj ρ) n.1 / (n.1 : ℝ) :=
    regularizedDistillable_eq_iSup_of_eq fun n _ =>
      oneShotDistillableOperational_bipartitePow_eq_integerRateSeq hρ n
  rw [heq, hsup_b, hsup_a]

/-- Both normalized one-shot operational and continuous sequences converge to
`regularizedDistillable ρ` (`main.tex` Eq. (2.4)). -/
theorem tendsto_oneShotDistillable_div_regularizedDistillable {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * oneShotDistillableOperational (bipartitePow ρ n))
        atTop (𝓝 (regularizedDistillable ρ)) ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * oneShotDistillable (bipartitePow ρ n))
        atTop (𝓝 (regularizedDistillable ρ)) := by
  obtain ⟨L, htb, hta, _, hsup_a⟩ :=
    regularized_rate_exists (isOrthProj_supportProj ρ) (supportProj_ne_zero_of_isDensityMatrix hρ)
  have hL : regularizedDistillable ρ = L := by
    rw [regularizedDistillable_eq_iSup_continuousRateSeq hρ, hsup_a]
  rw [hL]
  constructor
  · refine htb.congr fun n => ?_
    rw [oneShotDistillableOperational_bipartitePow_eq_integerRateSeq hρ n, one_div_mul_eq_div]
  · refine hta.congr fun n => ?_
    rw [oneShotDistillable_bipartitePow_eq_continuousRateSeq hρ n, one_div_mul_eq_div]

/-- A power lower bound `c^n ≤ W₀(P^{⊗ n})` for all `n ≥ 1` implies
`E_{0,PPT}^∞(ρ) ≤ -log₂ c`. -/
theorem regularizedDistillable_le_of_pow_W0_ge {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) {c : ℝ} (hc : 0 < c)
    (hW : ∀ n : ℕ, 1 ≤ n → c ^ n ≤ W₀ (bipartitePow (supportProj ρ) n)) :
    regularizedDistillable ρ ≤ -Real.logb 2 c := by
  rw [regularizedDistillable_eq_iSup_continuousRateSeq hρ]
  refine ciSup_le fun ⟨n, hn⟩ => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le one_lt_two (pow_pos hc n) (hW n hn)
  rw [Real.logb_pow] at hlog
  rw [div_le_iff₀ hn_pos]
  unfold continuousRateSeq
  linarith

/-- A power upper bound `W₀(P^{⊗ n}) ≤ c^n` for all `n ≥ 1` implies
`-log₂ c ≤ E_{0,PPT}^∞(ρ)`. -/
theorem neg_logb_le_regularizedDistillable_of_pow_W0_le {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) {c : ℝ}
    (hW : ∀ n : ℕ, 1 ≤ n → W₀ (bipartitePow (supportProj ρ) n) ≤ c ^ n) :
    -Real.logb 2 c ≤ regularizedDistillable ρ := by
  have h1 := hW 1 le_rfl
  rw [pow_one, W0_bipartitePow_one] at h1
  have hWpos := W0_pos (isOrthProj_supportProj ρ) (supportProj_ne_zero_of_isDensityMatrix hρ)
  have hlog := Real.logb_le_logb_of_le one_lt_two hWpos h1
  rw [regularizedDistillable_eq_iSup_continuousRateSeq hρ]
  have hbdd : BddAbove (Set.range fun n : { n : ℕ // 1 ≤ n } =>
      continuousRateSeq (supportProj ρ) n.1 / (n.1 : ℝ)) := by
    refine ⟨Real.logb 2 ((Fintype.card (α × β) : ℝ) / (supportProj ρ).trace.re), ?_⟩
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact (continuousRateSeq_bounds (isOrthProj_supportProj ρ)
      (supportProj_ne_zero_of_isDensityMatrix hρ) m).2
  have hle1 : continuousRateSeq (supportProj ρ) 1 / (1 : ℝ) ≤
      ⨆ n : { n : ℕ // 1 ≤ n }, continuousRateSeq (supportProj ρ) n.1 / (n.1 : ℝ) := by
    simpa using le_ciSup hbdd ⟨1, le_rfl⟩
  have h1eq :
      continuousRateSeq (supportProj ρ) 1 / (1 : ℝ) = -Real.logb 2 (W₀ (supportProj ρ)) := by
    simp [continuousRateSeq, W0_bipartitePow_one]
  linarith

/-- Blockwise min-Rains bound (`main.tex` Eq. (2.11)):
for every `n ≥ 1`, `-(1/n) log₂ W₀(P^{⊗ n}) ≤ -(1/n) log₂ M(P^{⊗ n}) = R_min(ρ)`. -/
theorem oneShotDistillable_pow_div_le_minRains {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * oneShotDistillable (bipartitePow ρ n) ≤
        -(1 / (n : ℝ)) * Real.logb 2 (minRainsVal (bipartitePow (supportProj ρ) n)) ∧
      -(1 / (n : ℝ)) * Real.logb 2 (minRainsVal (bipartitePow (supportProj ρ) n)) =
        minRainsRelativeEntropy ρ := by
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hMP_pos : 0 < minRainsVal P := minRainsVal_pos hP hPne
  have hMpow : minRainsVal (bipartitePow P n) = (minRainsVal P) ^ n :=
    minRainsVal_bipartitePow hP.posSemidef n
  have hMpow_pos : 0 < minRainsVal (bipartitePow P n) := by
    rw [hMpow]; exact pow_pos hMP_pos n
  have hMW : minRainsVal (bipartitePow P n) ≤ W₀ (bipartitePow P n) :=
    minRainsVal_le_W0 (hP.bipartitePow n)
  constructor
  · rw [oneShotDistillable_bipartitePow_eq_continuousRateSeq hρ n]
    unfold continuousRateSeq
    have hlog := Real.logb_le_logb_of_le one_lt_two hMpow_pos hMW
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ))
    linarith
  · rw [hMpow, Real.logb_pow]
    change -(1 / (n : ℝ)) * ((n : ℝ) * Real.logb 2 (minRainsVal P)) = -Real.logb 2 (minRainsVal P)
    field_simp [hn_pos.ne']

/-- **General min-Rains upper bound on regularized exact PPT distillation** (`main.tex` Eq. (2.12)):
every bipartite state `ρ` satisfies `E_{0,PPT}^∞(ρ) ≤ R_min(ρ)`. -/
theorem regularizedDistillable_le_minRains {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    regularizedDistillable ρ ≤ minRainsRelativeEntropy ρ := by
  let P := supportProj ρ
  have hP : IsOrthProj P := isOrthProj_supportProj ρ
  have hPne : P ≠ 0 := supportProj_ne_zero_of_isDensityMatrix hρ
  have hMP_pos : 0 < minRainsVal P := minRainsVal_pos hP hPne
  exact regularizedDistillable_le_of_pow_W0_ge hρ hMP_pos fun n _ => by
    rw [← minRainsVal_bipartitePow hP.posSemidef n]
    exact minRainsVal_le_W0 (hP.bipartitePow n)

end RegularizedRate

end Papers.arxiv_2608_12135
