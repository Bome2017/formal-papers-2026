module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2604_02115.ConditionalExpectation
public import Papers.arxiv_2604_02115.NegativeDirection
public import Papers.arxiv_2604_02115.Preliminaries
public import Papers.arxiv_2604_02115.Transfer

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Main Theorem and Resolution of the Butler--Costello--Graham Conjecture

This module formalizes Section 5 (`From a negative direction to deterministic colorings`) and the
main theorem (`thm:main`) from Section 1 of Gang Yang and Yaping Mao, *Complete Resolution of the
Butler--Costello--Graham Conjecture on Monochromatic Constellations* (`arXiv:2604.02115`),
resolving Conjecture `con` (`ButlerCostelloGrahamConjecture`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02115.exists_bias_phiFunctional_lt`: scales the negative second-variation
  direction `g` to obtain an `L`-Lipschitz bias function `b : [0, 1] → [-1, 1]` satisfying
  `Φ_Q(b) ≤ 2⁻ᵏ - c` for some `c > 0`.
* `Papers.arxiv_2604_02115.exists_coloring_monoCount_le_linear_err`: applies the discrete-to-
  continuous transfer and the method of conditional expectations to produce deterministic
  two-colorings `χ_n : [n] → {±1}` satisfying
  `M_Q(χ_n) ≤ (γ_rand(Q) - δ) n² + C n` with `δ > 0` and `0 ≤ C`.
* `Papers.arxiv_2604_02115.main_theorem`: asymptotic form with `O(n)` remainder (`thm:main`).
* `Papers.arxiv_2604_02115.butlerCostelloGraham_resolved`: complete resolution of
  `ButlerCostelloGrahamConjecture`.

## Source correspondence

* `Ramsey_Minimal_Graphs.tex` (`arXiv:2604.02115`):
  * `\label{eq:Phi-improvement}` — `exists_bias_phiFunctional_lt`.
  * `\label{eq:expected-ordered}`, `\label{eq:deterministic-ordered}` — intermediate steps inside
    `exists_coloring_monoCount_le_linear_err`.
  * `\label{thm:main}` — `exists_coloring_monoCount_le_linear_err`, `main_theorem`.
  * `\label{con}` — `butlerCostelloGraham_resolved`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

/-- For every rational constellation pattern `Q` with `2 ≤ k`, there exist `c > 0`, `L : NNReal`,
and an `L`-Lipschitz bias function `b : [0, 1] → [-1, 1]` such that `Φ_Q(b) ≤ 2⁻ᵏ - c`. -/
theorem exists_bias_phiFunctional_lt {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : NNReal, ∃ b : ℝ → ℝ,
      LipschitzOnWith L b (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1) ∧
      phiFunctional Q b ≤ 1 / (2 : ℝ) ^ k - c := by
  obtain ⟨g, hg_smooth, ⟨Lg, hg_lip⟩, hg_abs, hg_T2⟩ :=
    exists_smooth_lipschitz_neg_quadFormT2 hk Q
  let eta : ℝ := -quadFormT2 Q g
  have heta_pos : 0 < eta := by
    dsimp [eta]
    linarith
  have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  let lam : ℝ := min 1 (Real.sqrt (eta / (2 : ℝ) ^ (k + 1)))
  have hsqrt_pos : 0 < Real.sqrt (eta / (2 : ℝ) ^ (k + 1)) :=
    Real.sqrt_pos.mpr (div_pos heta_pos h2k1_pos)
  have hlam_pos : 0 < lam := lt_min zero_lt_one hsqrt_pos
  have hlam_le_one : lam ≤ 1 := min_le_left _ _
  have hlam_abs : |lam| ≤ 1 := abs_le.mpr ⟨by linarith, hlam_le_one⟩
  have hlam_sq : lam ^ 2 ≤ eta / (2 : ℝ) ^ (k + 1) := by
    have hle : lam ≤ Real.sqrt (eta / (2 : ℝ) ^ (k + 1)) := min_le_right _ _
    have hsq : lam ^ 2 ≤ (Real.sqrt (eta / (2 : ℝ) ^ (k + 1))) ^ 2 :=
      pow_le_pow_left₀ hlam_pos.le hle 2
    rwa [Real.sq_sqrt (div_pos heta_pos h2k1_pos).le] at hsq
  let b : ℝ → ℝ := fun x ↦ lam * g x
  let L : NNReal := ‖lam‖₊ * Lg
  have hb_lip : LipschitzOnWith L b (Set.Icc 0 1) := by
    have hcomp := (lipschitzWith_smul lam).comp hg_lip
    have hlip : LipschitzWith L b := by
      simpa only [L, b, Function.comp_def, smul_eq_mul] using hcomp
    exact hlip.lipschitzOnWith
  have hb_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, b x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x _
    apply abs_le.mp
    dsimp [b]
    rw [abs_mul]
    exact (mul_le_mul hlam_abs (hg_abs x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hg_meas : Measurable g := hg_smooth.continuous.measurable
  have hexp := abs_phiFunctional_smul_sub_le Q hg_meas (fun x _ ↦ hg_abs x) hlam_abs
  have hexp_le : phiFunctional Q b ≤
      1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g + lam ^ 4 := by
    have h := (abs_le.mp hexp).2
    dsimp [b]
    linarith
  have hlam4_le : lam ^ 4 ≤ (1 / (2 : ℝ) ^ (k + 1)) * eta * lam ^ 2 := by
    calc
      lam ^ 4 = lam ^ 2 * lam ^ 2 := by ring
      _ ≤ lam ^ 2 * (eta / (2 : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg lam)
      _ = (1 / (2 : ℝ) ^ (k + 1)) * eta * lam ^ 2 := by ring
  let c : ℝ := (1 / (2 : ℝ) ^ (k + 1)) * eta * lam ^ 2
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hphi_le : phiFunctional Q b ≤ 1 / (2 : ℝ) ^ k - c := by
    have hT2_eq : quadFormT2 Q g = -eta := by
      dsimp [eta]
      ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    calc
      phiFunctional Q b
        ≤ 1 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) * lam ^ 2 * quadFormT2 Q g + lam ^ 4 := hexp_le
      _ = 1 / (2 : ℝ) ^ k - 2 * c + lam ^ 4 := by
          dsimp [c]
          rw [hT2_eq, hpow]
          field_simp
          ring
      _ ≤ 1 / (2 : ℝ) ^ k - 2 * c + c := by linarith [hlam4_le]
      _ = 1 / (2 : ℝ) ^ k - c := by ring
  exact ⟨c, hc_pos, L, b, hb_lip, hb_range, hphi_le⟩

/-- Deterministic two-colorings beating the random-coloring coefficient `γ_rand(Q)` with an
explicit linear error term `C n`. -/
theorem exists_coloring_monoCount_le_linear_err {k : ℕ} (hk : 2 ≤ k)
    (Q : ConstellationPattern k) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ∀ n, TwoColoring n, ∀ n : ℕ,
      (monoCount Q (χ n) : ℝ) ≤ (gammaRand Q - δ) * (n : ℝ) ^ 2 + C * (n : ℝ) := by
  obtain ⟨c, hc_pos, L, b, hb_lip, hb_range, hphi_le⟩ := exists_bias_phiFunctional_lt hk Q
  let C : ℝ := 2 * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) + 3
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hD_pos : (0 : ℝ) < (Q.lcd : ℝ) := by exact_mod_cast Q.lcd_pos
  let δ : ℝ := c / (2 * (Q.lcd : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hex_ord : ∀ n : ℕ, ∃ χn : TwoColoring n,
      (monoOrderedCount Q χn : ℝ) ≤
        (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 + C * (n : ℝ) := by
    intro n
    obtain ⟨χn, _, hχn_le⟩ := exists_Icc_coloring_le_sum_prod n
      (fun m ↦ coordColorPMF b n m hb_range)
      (fun χ ↦ (monoOrderedCount Q χ : ℝ))
    have hexp_eq :
        (∑ σ : TwoColoring n,
            (∏ m : Finset.Icc 1 n, (coordColorPMF b n m hb_range (σ m)).toReal) *
              (monoOrderedCount Q σ : ℝ)) =
          expectedMonoOrdered Q n b hb_range := by
      rw [expectedMonoOrdered_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [prodColoringPMF_apply_toReal]
    have htransfer := (abs_le.mp (abs_expectedMonoOrdered_sub_le Q n hb_lip hb_range)).2
    have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 / (Q.lcd : ℝ) := by positivity
    have hphi_mul :
        (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b ≤
          (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 := by
      calc
        (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b
          ≤ (n : ℝ) ^ 2 / (Q.lcd : ℝ) * (1 / (2 : ℝ) ^ k - c) :=
            mul_le_mul_of_nonneg_left hphi_le hn2_nonneg
        _ = (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 := by
            ring
    refine ⟨χn, ?_⟩
    calc
      (monoOrderedCount Q χn : ℝ)
        ≤ expectedMonoOrdered Q n b hb_range := hχn_le.trans_eq hexp_eq
      _ ≤ (n : ℝ) ^ 2 / (Q.lcd : ℝ) * phiFunctional Q b + C * (n : ℝ) := by
          dsimp [C]
          linarith
      _ ≤ (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 + C * (n : ℝ) := by
          linarith [hphi_mul]
  choose χ hχ using hex_ord
  refine ⟨δ, hδ_pos, C, hC_nonneg, χ, fun n ↦ ?_⟩
  classical
  by_cases hsym : Q.IsSymmetric
  · have htwo : (2 : ℝ) * (monoCount Q (χ n) : ℝ) = (monoOrderedCount Q (χ n) : ℝ) := by
      exact_mod_cast two_mul_monoCount_of_isSymmetric Q hsym (χ n)
    have hgam : gammaRand Q = 1 / ((2 : ℝ) ^ (k + 1) * (Q.lcd : ℝ)) :=
      gammaRand_of_isSymmetric Q hsym
    have hgam_eq :
        gammaRand Q - δ = (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) / 2 := by
      rw [hgam, pow_succ]
      dsimp [δ]
      ring
    have hCn : (C / 2) * (n : ℝ) ≤ C * (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hgam_eq]
    calc
      (monoCount Q (χ n) : ℝ)
        = (monoOrderedCount Q (χ n) : ℝ) / 2 := by linarith [htwo]
      _ ≤ ((1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 +
            C * (n : ℝ)) / 2 := by linarith [hχ n]
      _ = ((1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) / 2) * (n : ℝ) ^ 2 +
            (C / 2) * (n : ℝ) := by ring
      _ ≤ ((1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) / 2) * (n : ℝ) ^ 2 +
            C * (n : ℝ) := by linarith [hCn]
  · have heq : (monoCount Q (χ n) : ℝ) = (monoOrderedCount Q (χ n) : ℝ) := by
      exact_mod_cast monoCount_of_not_isSymmetric Q hsym (χ n)
    have hgam : gammaRand Q = 1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) :=
      gammaRand_of_not_isSymmetric Q hsym
    have hδ_eq : δ = (c / (Q.lcd : ℝ)) / 2 := by
      dsimp [δ]
      ring
    have hδ_le : δ ≤ c / (Q.lcd : ℝ) := by
      have hpos : (0 : ℝ) < c / (Q.lcd : ℝ) := by positivity
      linarith [hδ_eq]
    have hcoef :
        (1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) - c / (Q.lcd : ℝ)) * (n : ℝ) ^ 2 ≤
          (gammaRand Q - δ) * (n : ℝ) ^ 2 := by
      rw [hgam]
      exact mul_le_mul_of_nonneg_right (by linarith [hδ_le]) (sq_nonneg _)
    have hbound := hχ n
    linarith

/-- For every rational constellation pattern `Q` with `2 ≤ k`, there exist `δ > 0` and
two-colorings `χ_n : [n] → {±1}` whose monochromatic `Q`-constellation count satisfies
`M_Q(χ_n) ≤ (γ_rand(Q) - δ) n² + O(n)`. -/
theorem main_theorem {k : ℕ} (hk : 2 ≤ k) (Q : ConstellationPattern k) :
    ∃ δ > 0, ∃ χ : ∀ n, TwoColoring n, ∃ err : ℕ → ℝ,
      err =O[Filter.atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (monoCount Q (χ n) : ℝ) ≤ (gammaRand Q - δ) * (n : ℝ) ^ 2 + err n := by
  obtain ⟨δ, hδ, C, hC, χ, hχ⟩ := exists_coloring_monoCount_le_linear_err hk Q
  refine ⟨δ, hδ, χ, fun n ↦ C * (n : ℝ), ?_, hχ⟩
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards with n
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), le_rfl]

/-- Complete resolution of the Butler--Costello--Graham conjecture on monochromatic rational
constellations. -/
theorem butlerCostelloGraham_resolved : ButlerCostelloGrahamConjecture := by
  intro k hk Q
  obtain ⟨δ, hδ, χ, err, herr_O, hχ⟩ := main_theorem hk Q
  have hno : (fun n : ℕ ↦ (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    simpa only [Function.comp_def, pow_one] using
      (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two).comp_tendsto
        tendsto_natCast_atTop_atTop
  exact ⟨gammaRand Q - δ, sub_lt_self _ hδ, χ, err, herr_O.trans_isLittleO hno, hχ⟩

end Papers.arxiv_2604_02115
