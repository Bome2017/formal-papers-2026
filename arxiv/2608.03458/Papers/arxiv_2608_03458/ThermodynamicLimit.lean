module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Fibonacci number systems
   and the localization criterion in the many-body Aubry-André model", arXiv:2608.03458 (v1),
   https://arxiv.org/abs/2608.03458v1, DOI: https://doi.org/10.1088/1751-8121/ae91a5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.RealExpansions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Self-Similar Base-$\varphi$ IFS, Directional Thermodynamic Limits, and Appendix Proofs

This module formalizes the self-similar decomposition of the unit-interval base-$\varphi$
numeration set, the directional thermodynamic limit sequences $\gamma_+$ and $\gamma_-$, the
three Appendix proofs, and explicit compiling counterexamples for the errata of Balázs Hetényi,
*Fibonacci number systems and the localization criterion in the many-body Aubry-André model*
(`arXiv:2608.03458v1`).

## Main declarations

* `unitSetZero`, `unitSetOne`, `unitSetZero_eq_image`, `unitSetOne_eq_image`,
  `unitSet_eq_union`, `unitSetZero_inter_unitSetOne`, `disjoint_interior_unitSetZero_unitSetOne`,
  `volume_unitSetZero_inter_unitSetOne`: decomposition of $S = [0, 1]$ into the two affine
  contraction branches $S_0 = [0, \varphi^{-1}]$ and $S_1 = [\varphi^{-1}, 1]$ intersecting only
  at the single boundary point $\varphi^{-1}$ of empty interior and zero Lebesgue measure.
* `gammaPlusSeq`, `gammaMinusSeq`, `zeckendorf_fib_pred_add_one`, `zeckendorf_fib_two_mul_sub_one`,
  `gammaMinus_lt_fib_ratio`, `fib_ratio_lt_gammaPlus`, `tendsto_gammaPlusSeq`,
  `tendsto_gammaMinusSeq`, `goldenRatio_inv_eq_repeating_zero_one`: directional filling sequences
  $(F_{n-1} \pm 1) / F_n$ converging from above and below to
  $\varphi^{-1} = 0.1_\varphi = 0.\overline{01}_\varphi$.
* `binet_fib`, `appendix_proof1_ratio_limit`, `goldenRatio_zpow_recurrence`,
  `appendix_proof2_greedy_step`, `appendix_proof2_greedy_nonneg`,
  `appendix_proof3_closure_fib_rationals`: formalizations of Appendix Proofs 1–3.
* `counterexample_neg_one_no_base_phi`, `counterexample_greedy_half_infinite_support`,
  `counterexample_greedy_half_nonterminating`, `counterexample_gammaPlus_zero_count`,
  `counterexample_small_system_index`: compiling counterexamples supporting
  `README.md#formalization-notes`.

## Source correspondence

* `artcl_3.tex`:
  * Eqs. (17)–(23) (lines 153–173) — `unitSet_eq_unit_interval`, `unitSetZero`,
    `unitSetZero_eq_image`, `unitSetOne`, `unitSetOne_eq_image`, `unitSet_eq_union`,
    `unitSetZero_inter_unitSetOne`, `disjoint_interior_unitSetZero_unitSetOne`,
    `volume_unitSetZero_inter_unitSetOne`
  * Eqs. (24)–(25) (lines 199–208) — `gammaPlusSeq`, `gammaMinusSeq`,
    `zeckendorf_fib_pred_add_one`, `zeckendorf_fib_two_mul_sub_one`, `gammaMinus_lt_fib_ratio`,
    `fib_ratio_lt_gammaPlus`, `tendsto_gammaPlusSeq`, `tendsto_gammaMinusSeq`,
    `goldenRatio_inv_eq_repeating_zero_one`
  * Eqs. (26)–(28) (Appendix Proof 1, lines 225–235) — `goldenRatio_quadratic_root`,
    `goldenConj_quadratic_root`, `binet_fib`, `appendix_proof1_ratio_limit`
  * Eqs. (29)–(32) (Appendix Proof 2, lines 236–259) — `goldenRatio_zpow_recurrence`,
    `appendix_proof2_greedy_step`, `appendix_proof2_greedy_nonneg`,
    `appendix_proof2_density_unit`
  * Line 260 (Appendix Proof 3) — `appendix_proof3_closure_fib_rationals`,
    `appendix_proof3_dense_in_unit_interval`
  * Lines 195, 206, 239, 250 — `counterexample_neg_one_no_base_phi`,
    `counterexample_greedy_half_infinite_support`, `counterexample_greedy_half_nonterminating`,
    `counterexample_gammaPlus_zero_count`, `counterexample_small_system_index`
-/

public section

namespace Papers.arxiv_2608_03458

open Filter Topology MeasureTheory PaperLib

/-! ### 1. Self-similar IFS structure of the unit-interval base-$\varphi$ set -/

/-- The unit-interval base-$\varphi$ numeration set `BasePhi.unitSet` coincides with `[0, 1]`. -/
theorem unitSet_eq_unit_interval : BasePhi.unitSet = Set.Icc (0 : ℝ) 1 :=
  BasePhi.unitSet_eq_Icc

/-- The subset $S_0 \subseteq S$ of unit-interval base-$\varphi$ expansions whose first digit
after the radix point is $0$. -/
@[expose] def unitSetZero : Set ℝ :=
  { x : ℝ | ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 0 ∧ BasePhi.unitEval b = x }

/-- Definitional equality for `unitSetZero`. -/
theorem unitSetZero_def :
    unitSetZero =
      { x : ℝ | ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 0 ∧ BasePhi.unitEval b = x } :=
  rfl

/-- Membership characterization for `unitSetZero`. -/
@[simp]
theorem mem_unitSetZero_iff {x : ℝ} :
    x ∈ unitSetZero ↔
      ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 0 ∧ BasePhi.unitEval b = x :=
  Iff.rfl

/-- Shifted-series characterization of $S_0$: elements of `unitSetZero` are precisely sums
$\sum_{k=0}^\infty b_k \varphi^{-(k+2)}$ for admissible binary sequences $b$. -/
theorem mem_unitSetZero_iff_shifted {x : ℝ} :
    x ∈ unitSetZero ↔
      ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧
        (∑' k : ℕ, (b k : ℝ) * Real.goldenRatio ^ (-(k + 2 : ℤ))) = x := by
  constructor
  · rintro ⟨b, hb, hb0, rfl⟩
    refine ⟨fun k ↦ b (k + 1), hb.shift, ?_⟩
    have hshift := BasePhi.unitEval_eq_add_shift hb
    rw [hb0, Nat.cast_zero, zero_mul, zero_add] at hshift
    rw [hshift, BasePhi.unitEval_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_left_comm, ← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; omega
  · rintro ⟨b', hb', rfl⟩
    let b : ℕ → ℕ := fun k ↦ match k with | 0 => 0 | k + 1 => b' k
    have hb0 : b 0 = 0 := rfl
    have htail : (fun k ↦ b (k + 1)) = b' := rfl
    refine ⟨b, hb'.cons_zero, hb0, ?_⟩
    have hshift := BasePhi.unitEval_eq_add_shift hb'.cons_zero
    change BasePhi.unitEval b = (b 0 : ℝ) * Real.goldenRatio⁻¹ +
      Real.goldenRatio⁻¹ * BasePhi.unitEval (fun k ↦ b (k + 1)) at hshift
    rw [hb0, Nat.cast_zero, zero_mul, zero_add, htail] at hshift
    rw [hshift, BasePhi.unitEval_def]
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_left_comm, ← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; omega

/-- Self-similar image identity $S_0 = \varphi^{-1} S$. -/
theorem unitSetZero_eq_image :
    unitSetZero = BasePhi.unitBranch 0 '' BasePhi.unitSet := by
  ext x
  constructor
  · rintro ⟨b, hb, hb0, rfl⟩
    refine ⟨BasePhi.unitEval (fun k ↦ b (k + 1)),
      BasePhi.mem_unitSet_iff.mpr ⟨fun k ↦ b (k + 1), hb.shift, rfl⟩, ?_⟩
    rw [BasePhi.unitBranch_zero, BasePhi.unitEval_eq_add_shift hb, hb0, Nat.cast_zero,
      zero_mul, zero_add]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b', hb', rfl⟩ := BasePhi.mem_unitSet_iff.mp hy
    let b : ℕ → ℕ := fun k ↦ match k with | 0 => 0 | k + 1 => b' k
    have hb0 : b 0 = 0 := rfl
    have htail : (fun k ↦ b (k + 1)) = b' := rfl
    refine ⟨b, hb'.cons_zero, hb0, ?_⟩
    have hshift := BasePhi.unitEval_eq_add_shift hb'.cons_zero
    change BasePhi.unitEval b = (b 0 : ℝ) * Real.goldenRatio⁻¹ +
      Real.goldenRatio⁻¹ * BasePhi.unitEval (fun k ↦ b (k + 1)) at hshift
    rw [hb0, Nat.cast_zero, zero_mul, zero_add, htail] at hshift
    rw [hshift, BasePhi.unitBranch_zero]

/-- Explicit closed-interval form $S_0 = [0, \varphi^{-1}]$. -/
theorem unitSetZero_eq_Icc : unitSetZero = Set.Icc (0 : ℝ) Real.goldenRatio⁻¹ :=
  unitSetZero_eq_image.trans BasePhi.unitSet_zeroBranch_eq

/-- The subset $S_1 \subseteq S$ of unit-interval base-$\varphi$ expansions whose first digit
after the radix point is $1$. -/
@[expose] def unitSetOne : Set ℝ :=
  { x : ℝ | ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 1 ∧ BasePhi.unitEval b = x }

/-- Definitional equality for `unitSetOne`. -/
theorem unitSetOne_def :
    unitSetOne =
      { x : ℝ | ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 1 ∧ BasePhi.unitEval b = x } :=
  rfl

/-- Membership characterization for `unitSetOne`. -/
@[simp]
theorem mem_unitSetOne_iff {x : ℝ} :
    x ∈ unitSetOne ↔
      ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ b 0 = 1 ∧ BasePhi.unitEval b = x :=
  Iff.rfl

/-- In any admissible fractional base-$\varphi$ sequence starting with $b_0 = 1$, the second
digit $b_1$ is forced to vanish by the no-consecutive-ones constraint. -/
theorem unitSetOne_second_digit_zero {b : ℕ → ℕ}
    (hb : BasePhi.IsAdmissibleUnitSeq b) (hb0 : b 0 = 1) : b 1 = 0 := by
  rcases BasePhi.isAdmissibleUnitSeq_iff.mp hb with ⟨hb1, hb2⟩
  have h01 : b 0 + b 1 ≤ 1 := hb2 0
  rcases hb1 1 with h | h
  · exact h
  · exfalso; omega

/-- Shifted-series characterization of $S_1$: elements of `unitSetOne` are precisely sums
$\varphi^{-1} + \sum_{k=0}^\infty b_k \varphi^{-(k+3)}$ for admissible binary sequences $b$. -/
theorem mem_unitSetOne_iff_shifted {x : ℝ} :
    x ∈ unitSetOne ↔
      ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧
        Real.goldenRatio⁻¹ + (∑' k : ℕ, (b k : ℝ) * Real.goldenRatio ^ (-(k + 3 : ℤ))) = x := by
  constructor
  · rintro ⟨b, hb, hb0, rfl⟩
    refine ⟨fun k ↦ b (k + 2), hb.shiftTwo, ?_⟩
    rw [BasePhi.unitEval_eq_of_zero_eq_one hb hb0, BasePhi.unitEval_def, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [← mul_left_comm, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; omega
  · rintro ⟨b', hb', rfl⟩
    let b : ℕ → ℕ := fun k ↦ match k with | 0 => 1 | 1 => 0 | k + 2 => b' k
    have hb0 : b 0 = 1 := rfl
    have htail : (fun k ↦ b (k + 2)) = b' := rfl
    refine ⟨b, hb'.cons_one_zero, hb0, ?_⟩
    have hshift := BasePhi.unitEval_eq_of_zero_eq_one hb'.cons_one_zero hb0
    change BasePhi.unitEval b = Real.goldenRatio⁻¹ +
      Real.goldenRatio ^ (-2 : ℤ) * BasePhi.unitEval (fun k ↦ b (k + 2)) at hshift
    rw [hshift, htail, BasePhi.unitEval_def, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [← mul_left_comm, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; omega

/-- Self-similar image identity $S_1 = \varphi^{-1} + \varphi^{-2} S$. -/
theorem unitSetOne_eq_image :
    unitSetOne = BasePhi.unitBranch 1 '' BasePhi.unitSet := by
  ext x
  constructor
  · rintro ⟨b, hb, hb0, rfl⟩
    refine ⟨BasePhi.unitEval (fun k ↦ b (k + 2)),
      BasePhi.mem_unitSet_iff.mpr ⟨fun k ↦ b (k + 2), hb.shiftTwo, rfl⟩, ?_⟩
    rw [BasePhi.unitBranch_one, BasePhi.unitEval_eq_of_zero_eq_one hb hb0]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b', hb', rfl⟩ := BasePhi.mem_unitSet_iff.mp hy
    let b : ℕ → ℕ := fun k ↦ match k with | 0 => 1 | 1 => 0 | k + 2 => b' k
    have hb0 : b 0 = 1 := rfl
    have htail : (fun k ↦ b (k + 2)) = b' := rfl
    refine ⟨b, hb'.cons_one_zero, hb0, ?_⟩
    have hshift := BasePhi.unitEval_eq_of_zero_eq_one hb'.cons_one_zero hb0
    change BasePhi.unitEval b = Real.goldenRatio⁻¹ +
      Real.goldenRatio ^ (-2 : ℤ) * BasePhi.unitEval (fun k ↦ b (k + 2)) at hshift
    rw [hshift, htail, BasePhi.unitBranch_one]

/-- Explicit closed-interval form $S_1 = [\varphi^{-1}, 1]$. -/
theorem unitSetOne_eq_Icc : unitSetOne = Set.Icc Real.goldenRatio⁻¹ 1 :=
  unitSetOne_eq_image.trans BasePhi.unitSet_oneBranch_eq

/-- Self-similar decomposition $S = S_0 \cup S_1$. -/
theorem unitSet_eq_union : BasePhi.unitSet = unitSetZero ∪ unitSetOne := by
  rw [unitSetZero_eq_image, unitSetOne_eq_image]
  exact BasePhi.unitSet_eq_union_branches

/-- The two branches $S_0$ and $S_1$ intersect precisely at the single boundary point
$\varphi^{-1}$. -/
theorem unitSetZero_inter_unitSetOne :
    unitSetZero ∩ unitSetOne = {Real.goldenRatio⁻¹} := by
  rw [unitSetZero_eq_image, unitSetOne_eq_image]
  exact BasePhi.unitSet_branches_inter

/-- The interiors of $S_0$ and $S_1$ are disjoint. -/
theorem disjoint_interior_unitSetZero_unitSetOne :
    Disjoint (interior unitSetZero) (interior unitSetOne) := by
  rw [unitSetZero_eq_Icc, unitSetOne_eq_Icc, interior_Icc, interior_Icc, Set.disjoint_left]
  intro x hx0 hx1
  linarith [hx0.2, hx1.1]

/-- The boundary overlap $S_0 \cap S_1 = \{\varphi^{-1}\}$ has zero Lebesgue measure. -/
theorem volume_unitSetZero_inter_unitSetOne :
    MeasureTheory.volume (unitSetZero ∩ unitSetOne) = 0 := by
  rw [unitSetZero_inter_unitSetOne, Real.volume_singleton]

/-- The union $S_0 \cup S_1$ equals the unique Hutchinson attractor of the golden-ratio IFS
`BasePhi.unitBranchIFS`. -/
theorem selfSimilar_unitSet_ifs :
    (BasePhi.isHyperbolicIFSWith_unitBranchIFS.isHyperbolicIFS.attractor : Set ℝ) =
      unitSetZero ∪ unitSetOne :=
  BasePhi.attractor_unitBranchIFS.trans (unitSet_eq_unit_interval.symm.trans unitSet_eq_union)

/-! ### 2. Directional thermodynamic limit sequences $\gamma_+$ and $\gamma_-$ -/

/-- Upper directional approximant sequence $\gamma_+(n) = (F_{n-1} + 1) / F_n$ approaching
$\varphi^{-1}$ from above. -/
@[expose] noncomputable def gammaPlusSeq (n : ℕ) : ℝ :=
  ((Nat.fib (n - 1) + 1 : ℕ) : ℝ) / (Nat.fib n : ℝ)

/-- Definitional equality for `gammaPlusSeq`. -/
theorem gammaPlusSeq_def (n : ℕ) :
    gammaPlusSeq n = ((Nat.fib (n - 1) + 1 : ℕ) : ℝ) / (Nat.fib n : ℝ) :=
  rfl

/-- Evaluation formula for `gammaPlusSeq`. -/
@[simp]
theorem gammaPlusSeq_apply (n : ℕ) :
    gammaPlusSeq n = ((Nat.fib (n - 1) + 1 : ℕ) : ℝ) / (Nat.fib n : ℝ) :=
  rfl

/-- Lower directional approximant sequence $\gamma_-(n) = (F_{n-1} - 1) / F_n$ approaching
$\varphi^{-1}$ from below. -/
@[expose] noncomputable def gammaMinusSeq (n : ℕ) : ℝ :=
  ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) / (Nat.fib n : ℝ)

/-- Definitional equality for `gammaMinusSeq`. -/
theorem gammaMinusSeq_def (n : ℕ) :
    gammaMinusSeq n = ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) / (Nat.fib n : ℝ) :=
  rfl

/-- Evaluation formula for `gammaMinusSeq`. -/
@[simp]
theorem gammaMinusSeq_apply (n : ℕ) :
    gammaMinusSeq n = ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) / (Nat.fib n : ℝ) :=
  rfl

/-- For $n \ge 5$, the numerator $F_{n-1} + 1$ of $\gamma_+(n)$ has Zeckendorf support
$[n - 1, 2]$ (corresponding to $10\dots01_F$ with $n - 4$ intermediate zero digits). -/
theorem zeckendorf_fib_pred_add_one {n : ℕ} (hn : 5 ≤ n) :
    Nat.zeckendorf (Nat.fib (n - 1) + 1) = [n - 1, 2] := by
  have hrep : ([n - 1, 2] : List ℕ).IsZeckendorfRep := by
    rw [List.isZeckendorfRep_cons_iff, List.isZeckendorfRep_singleton_iff]
    refine ⟨by omega, ?_, by omega⟩
    simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
    omega
  have hsum : (([n - 1, 2] : List ℕ).map Nat.fib).sum = Nat.fib (n - 1) + 1 := by
    simp [Nat.fib_two]
  rw [← hsum]
  exact Nat.zeckendorf_sum_fib hrep

/-- At the boundary $n = 4$, $F_3 + 1 = 3 = F_4$, so the two adjacent $1$s merge into $[4]$. -/
theorem zeckendorf_fib_three_add_one :
    Nat.zeckendorf (Nat.fib 3 + 1) = [4] := by
  have h : Nat.fib 3 + 1 = Nat.fib 4 := by decide
  rw [h]
  exact Nat.zeckendorf_fib (by omega)

/-- For $m \ge 1$ (corresponding to $n = 2m + 2 \ge 4$), the numerator $F_{2m+1} - 1$ of
$\gamma_-(2m + 2)$ has alternating Zeckendorf support $[2m, 2m - 2, \dots, 2]$. -/
theorem zeckendorf_fib_two_mul_sub_one {m : ℕ} (_hm : 1 ≤ m) :
    Nat.zeckendorf (Nat.fib (2 * m + 1) - 1) =
      ((List.range m).map fun i ↦ 2 * i + 2).reverse :=
  Nat.zeckendorf_fib_two_mul_add_one_sub_one m

/-- Strict lower inequality $\gamma_-(n) < F_{n-1} / F_n$ for all $n \ge 3$. -/
theorem gammaMinus_lt_fib_ratio {n : ℕ} (hn : 3 ≤ n) :
    gammaMinusSeq n < (Nat.fib (n - 1) : ℝ) / (Nat.fib n : ℝ) := by
  rw [gammaMinusSeq_apply]
  have hfn_pos : (0 : ℝ) < (Nat.fib n : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hpred_ge : 1 ≤ Nat.fib (n - 1) := Nat.fib_pos.mpr (by omega)
  refine div_lt_div_of_pos_right ?_ hfn_pos
  have hsub : ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) = (Nat.fib (n - 1) : ℝ) - 1 := by
    rw [Nat.cast_sub hpred_ge, Nat.cast_one]
  linarith

/-- Strict upper inequality $F_{n-1} / F_n < \gamma_+(n)$ for all $n \ge 3$. -/
theorem fib_ratio_lt_gammaPlus {n : ℕ} (hn : 3 ≤ n) :
    (Nat.fib (n - 1) : ℝ) / (Nat.fib n : ℝ) < gammaPlusSeq n := by
  rw [gammaPlusSeq_apply]
  have hfn_pos : (0 : ℝ) < (Nat.fib n : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  refine div_lt_div_of_pos_right ?_ hfn_pos
  push_cast
  linarith

private lemma fib_ge_pred (n : ℕ) : n - 1 ≤ Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp
    · have h1 : k ≤ Nat.fib (k + 1) := ih (k + 1) (by omega)
      have h2 : k + 1 ≤ Nat.fib (k + 1 + 1) := ih (k + 1 + 1) (by omega)
      have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]
      omega

private lemma tendsto_one_div_fib_atTop :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib n : ℝ)) atTop (𝓝 0) := by
  have hfib_top : Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have h1 : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ n - 1 by omega)
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (Nat.fib n : ℝ) := by exact_mod_cast fib_ge_pred n
    linarith
  exact tendsto_const_nhds.div_atTop hfib_top

private lemma tendsto_fib_pred_div_fib_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n - 1) : ℝ) / (Nat.fib n : ℝ))
      atTop (𝓝 Real.goldenRatio⁻¹) := by
  have hbase := Real.tendsto_fib_add_div_fib_add_atTop 0 1
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, zero_sub, zpow_neg_one] at hbase
  have hcomp : Tendsto (fun n : ℕ ↦ (Nat.fib (n - 1) : ℝ) / (Nat.fib (1 + (n - 1)) : ℝ))
      atTop (𝓝 Real.goldenRatio⁻¹) :=
    hbase.comp (tendsto_sub_atTop_nat 1)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show 1 + (n - 1) = n by omega]

/-- Directional convergence from above: $\gamma_+(n) = (F_{n-1} + 1) / F_n \to \varphi^{-1}$
as $n \to \infty$. -/
theorem tendsto_gammaPlusSeq :
    Tendsto gammaPlusSeq atTop (𝓝 Real.goldenRatio⁻¹) := by
  have heq : gammaPlusSeq = fun n : ℕ ↦
      (Nat.fib (n - 1) : ℝ) / (Nat.fib n : ℝ) + (1 : ℝ) / (Nat.fib n : ℝ) := by
    ext n
    simp only [gammaPlusSeq_apply]
    push_cast
    rw [add_div]
  rw [heq]
  simpa only [add_zero] using tendsto_fib_pred_div_fib_atTop.add tendsto_one_div_fib_atTop

/-- Directional convergence from below: $\gamma_-(n) = (F_{n-1} - 1) / F_n \to \varphi^{-1}$
as $n \to \infty$. -/
theorem tendsto_gammaMinusSeq :
    Tendsto gammaMinusSeq atTop (𝓝 Real.goldenRatio⁻¹) := by
  have hsub : Tendsto (fun n : ℕ ↦
      (Nat.fib (n - 1) : ℝ) / (Nat.fib n : ℝ) - (1 : ℝ) / (Nat.fib n : ℝ))
      atTop (𝓝 Real.goldenRatio⁻¹) := by
    simpa only [sub_zero] using tendsto_fib_pred_div_fib_atTop.sub tendsto_one_div_fib_atTop
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpred_ge : 1 ≤ Nat.fib (n - 1) := Nat.fib_pos.mpr (by omega)
  simp only [gammaMinusSeq_apply]
  rw [Nat.cast_sub hpred_ge, Nat.cast_one, sub_div]

/-- Single-digit base-$\varphi$ representation $\varphi^{-1} = 0.1_\varphi$. -/
theorem goldenRatio_inv_eq_unitEval_single :
    Real.goldenRatio⁻¹ = BasePhi.unitEval (fun k ↦ if k = 0 then 1 else 0) := by
  have hb : BasePhi.IsAdmissibleUnitSeq (fun k ↦ if k = 0 then 1 else 0) := by
    rw [BasePhi.isAdmissibleUnitSeq_iff]
    refine ⟨fun k ↦ by split_ifs <;> [right; left] <;> rfl, fun k ↦ ?_⟩
    rcases k with _ | k <;> simp
  rw [BasePhi.unitEval_eq_add_shift hb]
  simp [BasePhi.unitEval_def]

/-- Infinite alternating base-$\varphi$ representation $\varphi^{-1} = 0.\overline{01}_\varphi$,
establishing $0.1_\varphi = 0.\overline{01}_\varphi$. -/
theorem goldenRatio_inv_eq_repeating_zero_one :
    Real.goldenRatio⁻¹ = BasePhi.unitEval (fun k ↦ if Odd k then 1 else 0) := by
  let b : ℕ → ℕ := fun k ↦ if Odd k then 1 else 0
  have hb : BasePhi.IsAdmissibleUnitSeq b := by
    rw [BasePhi.isAdmissibleUnitSeq_iff]
    refine ⟨fun k ↦ by dsimp [b]; split_ifs <;> [right; left] <;> rfl, fun k ↦ ?_⟩
    dsimp [b]
    by_cases hk : Odd k
    · have hke : ¬ Odd (k + 1) := by simpa [Nat.odd_add_one] using hk
      simp [hk, hke]
    · have hko : Odd (k + 1) := by simpa [Nat.odd_add_one] using hk
      simp [hk, hko]
  have hs := hb.summable
  have hsplit : BasePhi.unitEval b =
      ∑' m : ℕ, ((b (2 * m) : ℝ) * Real.goldenRatio ^ (-((2 * m : ℕ) + 1 : ℤ)) +
        (b (2 * m + 1) : ℝ) * Real.goldenRatio ^ (-((2 * m + 1 : ℕ) + 1 : ℤ))) := by
    let f : ℕ → ℝ := fun k ↦ (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))
    have hpair : Summable fun m : ℕ ↦ f (2 * m) + f (2 * m + 1) :=
      (hs.comp_injective (fun a c (h : 2 * a = 2 * c) ↦ by omega)).add
        (hs.comp_injective (fun a c (h : 2 * a + 1 = 2 * c + 1) ↦ by omega))
    have hmul : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun a ha ↦ by omega⟩
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), f k) atTop (𝓝 (∑' k, f k)) :=
      (hs.hasSum.tendsto_sum_nat).comp hmul
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)))
        atTop (𝓝 (∑' m, (f (2 * m) + f (2 * m + 1)))) :=
      hpair.hasSum.tendsto_sum_nat
    have heq_sum : ∀ N : ℕ,
        ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
    simp_rw [heq_sum] at hlim1
    rw [BasePhi.unitEval_def]
    exact tendsto_nhds_unique hlim1 hlim2
  have hterm : ∀ m : ℕ,
      (b (2 * m) : ℝ) * Real.goldenRatio ^ (-((2 * m : ℕ) + 1 : ℤ)) +
        (b (2 * m + 1) : ℝ) * Real.goldenRatio ^ (-((2 * m + 1 : ℕ) + 1 : ℤ)) =
      Real.goldenRatio ^ (-2 : ℤ) * (Real.goldenRatio ^ (-2 : ℤ)) ^ m := by
    intro m
    have he : ¬ Odd (2 * m) := by simp
    have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
    simp only [b, he, ho, ↓reduceIte, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 1; omega
  have hlt1 : Real.goldenRatio ^ (-2 : ℤ) < 1 := by
    have h : (1 : ℝ) < Real.goldenRatio ^ (2 : ℕ) :=
      one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ h
  have hsub1 : 1 - Real.goldenRatio ^ (-2 : ℤ) = Real.goldenRatio⁻¹ := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hmul : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by nlinarith
    have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := inv_eq_of_mul_eq_one_right hmul
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, hinv]
    nlinarith
  change Real.goldenRatio⁻¹ = BasePhi.unitEval b
  rw [hsplit]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (zpow_nonneg Real.goldenRatio_pos.le _) hlt1,
    hsub1, inv_inv, show (-2 : ℤ) = -1 + -1 by omega,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg_one, mul_assoc,
    inv_mul_cancel₀ Real.goldenRatio_ne_zero, mul_one]

/-! ### 3. Appendix: Three relevant proofs -/

/-- Quadratic root identity $\varphi^2 - \varphi - 1 = 0$. -/
theorem goldenRatio_quadratic_root : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
  linarith [Real.goldenRatio_sq]

/-- Quadratic root identity $\psi^2 - \psi - 1 = 0$ for the conjugate root
$\psi = (1 - \sqrt{5}) / 2$. -/
theorem goldenConj_quadratic_root : Real.goldenConj ^ 2 - Real.goldenConj - 1 = 0 := by
  linarith [Real.goldenConj_sq]

/-- Binet's formula $F_n = (\varphi^n - \psi^n) / (\varphi - \psi)$ for every $n \in \mathbb{N}$. -/
theorem binet_fib (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_fib_eq n, Real.goldenRatio_sub_goldenConj]

/-- Appendix Proof 1: shifted Fibonacci ratio limit $\lim_{m \to \infty} F_{j+m} / F_{n+m} =
\varphi^{j - n}$ for all $j, n \in \mathbb{N}$. -/
theorem appendix_proof1_ratio_limit (j n : ℕ) :
    Tendsto (fun m : ℕ ↦ (Nat.fib (j + m) : ℝ) / (Nat.fib (n + m) : ℝ))
      atTop (𝓝 (Real.goldenRatio ^ ((j : ℤ) - (n : ℤ)))) :=
  Real.tendsto_fib_add_div_fib_add_atTop j n

/-- Appendix Proof 2 recurrence: $\varphi^{n+1} = \varphi^n + \varphi^{n-1}$ for all
$n \in \mathbb{Z}$. -/
theorem goldenRatio_zpow_recurrence (n : ℤ) :
    Real.goldenRatio ^ (n + 1) = Real.goldenRatio ^ n + Real.goldenRatio ^ (n - 1) := by
  have h := Real.goldenRatio_zpow_add_two (n - 1)
  rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h

/-- Appendix Proof 2 greedy step inequality: at any positive remainder `0 < bergmanGreedyRem R k`
satisfying `φ ^ greedyExp R k < bergmanGreedyRem R k < φ ^ (greedyExp R k + 1)`, subtracting
`φ ^ n` gives `0 < bergmanGreedyRem R k - φ ^ n < φ ^ (n - 1)`, forcing the next greedy digit
`b_{n-1}` to vanish. -/
theorem appendix_proof2_greedy_step {R : ℝ} {k : ℕ}
    (hk : 0 < BasePhi.bergmanGreedyRem R k)
    (hstrict : Real.goldenRatio ^ BasePhi.greedyExp R k < BasePhi.bergmanGreedyRem R k) :
    0 < BasePhi.bergmanGreedyRem R k - Real.goldenRatio ^ BasePhi.greedyExp R k ∧
      BasePhi.bergmanGreedyRem R k - Real.goldenRatio ^ BasePhi.greedyExp R k <
        Real.goldenRatio ^ (BasePhi.greedyExp R k - 1) := by
  have hlt := BasePhi.lt_goldenRatio_zpow_greedyExp_add_one hk
  refine ⟨sub_pos.mpr hstrict, ?_⟩
  linarith [goldenRatio_zpow_recurrence (BasePhi.greedyExp R k)]

/-- Appendix Proof 2 main existence theorem (repaired domain $R \ge 0$): every nonnegative real
number $R \ge 0$ admits a bounded-above Bergman expansion $R = \sum_{i \in S} \varphi^i$. -/
theorem appendix_proof2_greedy_nonneg {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Set ℤ, BasePhi.IsBergmanSet S ∧
      HasSum (S.indicator fun i : ℤ ↦ Real.goldenRatio ^ i) R :=
  BasePhi.exists_isBergmanSet_hasSum hR

/-- Appendix Proof 2 unit-interval corollary: every density $\rho \in [0, 1]$ admits an admissible
fractional base-$\varphi$ expansion. -/
theorem appendix_proof2_density_unit {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ b : ℕ → ℕ, BasePhi.IsAdmissibleUnitSeq b ∧ BasePhi.unitEval b = ρ :=
  BasePhi.exists_isAdmissibleUnitSeq_unitEval h0 h1

/-- Appendix Proof 3: the topological closure of the set of fermionic Fibonacci-denominator
densities $\{N / F_n \mid 0 < F_n,\, N \le F_n\}$ equals $[0, 1]$. -/
theorem appendix_proof3_closure_fib_rationals :
    closure BasePhi.fibUnitRationals = Set.Icc (0 : ℝ) 1 :=
  BasePhi.closure_fibUnitRationals

/-- Explicit $\varepsilon$-ball density form of Appendix Proof 3: for every $x \in [0, 1]$ and
$\varepsilon > 0$, there exists $a \in \{N / F_n \mid 0 < F_n,\, N \le F_n\}$ within distance
$\varepsilon$ of $x$. -/
theorem appendix_proof3_dense_in_unit_interval {x ε : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    ∃ a ∈ BasePhi.fibUnitRationals, |x - a| < ε := by
  have hx : x ∈ closure BasePhi.fibUnitRationals :=
    appendix_proof3_closure_fib_rationals.symm ▸ ⟨hx0, hx1⟩
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨a, ha, by rwa [Real.dist_eq] at hdist⟩

/-! ### 4. Compiling counterexamples for `README.md#formalization-notes` -/

/-- Erratum counterexample for negative reals: $-1$ cannot be represented as any convergent
sum $\sum_{i \in S} \varphi^i$ with binary digits $0, 1$, since every term $\varphi^i > 0$ is
positive. -/
theorem counterexample_neg_one_no_base_phi :
    ¬ ∃ S : Set ℤ, BddAbove S ∧
      HasSum (S.indicator fun i : ℤ ↦ Real.goldenRatio ^ i) (-1 : ℝ) := by
  classical
  rintro ⟨S, _, hsum⟩
  have hnonneg : (0 : ℝ) ≤ -1 := by
    rw [← hsum.tsum_eq]
    exact tsum_nonneg fun i ↦ by
      simp only [Set.indicator_apply]
      split_ifs <;> positivity
  linarith

/-- Erratum counterexample for finite termination of the greedy base-$\varphi$ algorithm:
at $R = 1/2$, the greedy support set `BasePhi.greedySupport (1 / 2)` is infinite, because
$1/2 \notin \mathbb{Z}[\varphi]$. -/
theorem counterexample_greedy_half_infinite_support :
    (BasePhi.greedySupport (1 / 2)).Infinite := by
  classical
  intro hfin
  let F : Finset ℤ := hfin.toFinset
  have hF_coe : (F : Set ℤ) = BasePhi.greedySupport (1 / 2) := hfin.coe_toFinset
  have hsum := BasePhi.hasSum_greedySupport (R := 1 / 2) (by norm_num)
  rw [← hF_coe, ← hasSum_subtype_iff_indicator] at hsum
  have hfin_sum : (∑ i ∈ F, Real.goldenRatio ^ i) = 1 / 2 := by
    rw [← Finset.sum_coe_sort F (fun i : ℤ ↦ Real.goldenRatio ^ i)]
    exact (hasSum_fintype _).unique hsum
  let a : ℤ := ∑ i ∈ F, 2 * Int.fib i
  let c : ℤ := ∑ i ∈ F, 2 * Int.fib (i - 1)
  have hlin : (1 : ℝ) = (a : ℝ) * Real.goldenRatio + (c : ℝ) := by
    have hmul2 : (1 : ℝ) = ∑ i ∈ F, 2 * Real.goldenRatio ^ i := by
      have h2 := congr_arg (fun x : ℝ ↦ 2 * x) hfin_sum
      norm_num at h2
      rw [← h2, Finset.mul_sum]
    rw [hmul2]
    dsimp [a, c]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.goldenRatio_zpow_eq_intFib]
    ring
  by_cases ha : a = 0
  · rw [ha, Int.cast_zero, zero_mul, zero_add] at hlin
    have hc1 : c = 1 := by exact_mod_cast hlin.symm
    have heven : Even c := by
      dsimp [c]
      exact Finset.sum_induction _ (fun x ↦ Even x)
        (fun _ _ hx hy ↦ hx.add hy) Even.zero fun i _ ↦ even_two_mul _
    rcases heven with ⟨r, hr⟩
    omega
  · have hane : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hrat : Real.goldenRatio = (((1 : ℚ) - (c : ℚ)) / (a : ℚ) : ℚ) := by
      push_cast
      apply mul_right_cancel₀ hane
      rw [div_mul_cancel₀ _ hane]
      linarith
    exact Real.goldenRatio_irrational ⟨((1 : ℚ) - (c : ℚ)) / (a : ℚ), hrat.symm⟩

/-- Non-termination of the greedy algorithm at $R = 1/2$: for every step bound $N \in \mathbb{N}$,
there exists a step $k \ge N$ with strictly positive remainder
`BasePhi.bergmanGreedyRem (1 / 2) k`. -/
theorem counterexample_greedy_half_nonterminating :
    ∀ N : ℕ, ∃ k ≥ N, 0 < BasePhi.bergmanGreedyRem (1 / 2) k := by
  intro N
  by_contra hnot
  push Not at hnot
  have hsub : BasePhi.greedySupport (1 / 2) ⊆
      ((Finset.range N).image (BasePhi.greedyExp (1 / 2)) : Set ℤ) := by
    intro i hi
    obtain ⟨k, hk_pos, rfl⟩ := BasePhi.mem_greedySupport_iff.mp hi
    have hk_lt : k < N := by
      by_contra hge
      exact not_lt.mpr (hnot k (by omega)) hk_pos
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩)
  exact counterexample_greedy_half_infinite_support
    (((Finset.range N).image (BasePhi.greedyExp (1 / 2))).finite_toSet.subset hsub)

/-- Erratum counterexample for the intermediate zero count in $F_{n-1} + 1$: at $n = 6$,
$F_5 + 1 = 6 = F_5 + F_2$ has Zeckendorf support $[5, 2]$ ($1001_F$, two intermediate zeros,
i.e. $n - 4 = 2$ rather than $n - 1 = 5$). -/
theorem counterexample_gammaPlus_zero_count :
    Nat.zeckendorf (Nat.fib (6 - 1) + 1) = [5, 2] ∧
      (Nat.zeckendorf (Nat.fib (6 - 1) + 1)).length = 2 := by
  have h5 : Nat.zeckendorf (Nat.fib (6 - 1) + 1) = [5, 2] :=
    zeckendorf_fib_pred_add_one (by omega)
  exact ⟨h5, by rw [h5]; rfl⟩

/-- Erratum counterexample for the Fibonacci index shift on $L = 5$ and $L = 8$: under standard
indexing $F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3, F_5 = 5, F_6 = 8$, the system sizes
$L = 5$ and $L = 8$ are $F_5$ and $F_6$ rather than $F_4$ and $F_5$. -/
theorem counterexample_small_system_index :
    Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 4 = 3 ∧
      Nat.zeckendorf 5 = [5] ∧ Nat.zeckendorf 8 = [6] := by
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf6 : Nat.fib 6 = 8 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  have hz5 : Nat.zeckendorf 5 = [5] := by
    rw [← hf5]; exact Nat.zeckendorf_fib (by omega)
  have hz8 : Nat.zeckendorf 8 = [6] := by
    rw [← hf6]; exact Nat.zeckendorf_fib (by omega)
  exact ⟨hf5, hf6, hf4, hz5, hz8⟩

end Papers.arxiv_2608_03458
