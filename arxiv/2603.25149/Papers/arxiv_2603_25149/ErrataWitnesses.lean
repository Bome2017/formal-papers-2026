/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.MelnikovFirst
public import Papers.arxiv_2603_25149.ChebyshevFamilies
import PaperLib.Analysis.ODE.PiecewiseBifurcation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses and Sharp Repairs

Constructive counterexamples and sharp repair theorems under standard Lean axioms for five
mathematical source discrepancies (plus a Lean `Real.rpow` encoding-convention lemma for
`(equa1I)`) in `arXiv:2603.25149` inside `namespace Papers.arxiv_2603_25149`:

1. Lean `Real.rpow` encoding-convention note for the real odd-root branch of `h(p)` when `p < 1`
   is even (`equa1I`, not a source mathematical error).
2. Omitted hypothesis `n₀ ≤ l₀` in the mixed secular sine ECT system (`prop3-3`).
3. Nonnegativity typo `β ∉ ℤ_{≤ 2}` instead of `β ∉ ℤ_{≥ 0}` (`prop3-5`, `prop3-7`).
4. Extraneous index factor `i` in the second-order reduction at `m ≥ 3` (`equa18`, `lem5`,
   `lem6`, `prop3`).
5. Disconnected reduced period annulus `Ihat` allowing `4 > Z₁(2) = 3` simple zeros (`thm1-1`
   Table 1) at `(p, q) = (2, 4)` (`α = -2` even, literal `y^(-2)`, `branchScale 2 4 ±1 = 1`)
   and `2m = 2 > 2m - 1` simple zeros on a single connected component in Case 2.
6. Failure of parity doubling for odd `p` and even `q` (`(p, q) = (3, 2)`), together with sharp
   parity-doubling repair conditions (formalized in `ErrataParity.lean`).

## Main declarations

* `equa1I_real_odd_root_convention`
* `errata_prop3_3_counterexample_not_ect`, `errata_prop3_3_counterexample_not_tSystem`
* `errata_prop3_7_beta_three_counterexample`, `errata_prop3_5_beta_three_counterexample`
* `errata_equa18_m3_counterexample`
* `errata_thm1_1_disconnected_counterexample`, `errata_case2_two_m_zeros_witness`

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`), and `\label{prop3-7}`.

## Implementation notes

The five mathematical source discrepancies are demonstrated on genuine canonical carriers under
standard Lean axioms and paired with repaired formulations proved across `Defs.lean`,
`ChebyshevFamilies.lean`, `ErrataParity.lean` (`errata_parity_doubling_counterexample`,
`errata_parity_doubling_repair`), and this module; `equa1I_real_odd_root_convention` records
the `Real.rpow` versus real odd-root branch convention for `(equa1I)`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2603_25149

/-! ### 1. Threshold Real-Root Branch Convention for Even `p < 1` (`equa1I`) -/

section Equa1IConvention

/-- Encoding-convention note for `(equa1I)` (not a mathematical error in the source): for even
`p < 1`, `1 - p` is odd and `2p - 2 < 0`, so `(2p - 2) ^ (1 / (1 - p))` in standard real notation
denotes the real odd `(1 - p)`-th root `-((2 - 2p) ^ (1 / (1 - p)))`. In Lean, however,
`Real.rpow` uses the principal complex branch on negative bases, so at `p = -2` the literal
`Real.rpow` formula `(2 * p - 2) ^ (1 / (1 - p)) = (-6 : ℝ) ^ (1 / 3 : ℝ)` evaluates to a
strictly positive value failing `x ^ (1 - p) / (1 - p) = -2`; accordingly `abelThreshold`
explicitly uses `-((2 - 2 * p) ^ (1 / (1 - p)))` for `p < 1`. -/
theorem equa1I_real_odd_root_convention :
    ((-2 : ℤ) < 1 ∧ Even (-2 : ℤ)) ∧
      0 < (2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ))) ∧
      ((2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ)))) ^ (1 - (-2 : ℤ)) /
        (1 - ((-2 : ℤ) : ℝ)) ≠ -2 ∧
      abelThreshold (-2) < 0 ∧
      (abelThreshold (-2)) ^ (1 - (-2 : ℤ)) / (1 - ((-2 : ℤ) : ℝ)) = -2 := by
  have hlt : (-2 : ℤ) < 1 := by norm_num
  have hev : Even (-2 : ℤ) := by decide
  have hval : (2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ))) = (-6 : ℝ) ^ (1 / 3 : ℝ) := by
    norm_num
  have hpos : 0 < (-6 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_def_of_neg (by norm_num), show (1 / 3 : ℝ) * π = π / 3 by ring,
      Real.cos_pi_div_three]
    positivity
  have hpos' : 0 < (2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ))) := by rwa [hval]
  have hne : ((2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ)))) ^ (1 - (-2 : ℤ)) /
      (1 - ((-2 : ℤ) : ℝ)) ≠ -2 := by
    have hdiv_pos :
        0 < ((2 * ((-2 : ℤ) : ℝ) - 2) ^ (1 / (1 - ((-2 : ℤ) : ℝ)))) ^ (1 - (-2 : ℤ)) /
          (1 - ((-2 : ℤ) : ℝ)) :=
      div_pos (zpow_pos hpos' _) (by norm_num)
    linarith
  exact ⟨⟨hlt, hev⟩, hpos', hne, abelThreshold_neg_of_lt_one hlt,
    abelThreshold_zpow_eq_neg_two (Or.inr ⟨hlt, hev⟩)⟩

end Equa1IConvention

/-! ### 2. Omitted `n₀ ≤ l₀` Hypothesis in the Mixed Secular Sine System (`prop3-3`) -/

section Prop33Erratum

/-- For `(n₀, k₀, l₀) = (1, 2, 0)` (which satisfies `k₀ > n₀ ≥ 1` and `k₀ > l₀ ≥ 0`, but violates
`n₀ ≤ l₀`), `Real.trigThetaSinTuple 1 2 0` repeats `sin θ` and fails `HasNonvanishingWronskiansOn`
on `(0, π)`; the sharp repair under `n₀ ≤ l₀ ≤ k₀` is `prop3_3_ect`. -/
theorem errata_prop3_3_counterexample_not_ect :
    ¬ Real.HasNonvanishingWronskiansOn (Real.trigThetaSinTuple 1 2 0) (Ioo 0 π) :=
  Real.not_hasNonvanishingWronskiansOn_trigThetaSinTuple_one_two_zero

/-- At `(n₀, k₀, l₀) = (1, 2, 0)`, `Real.trigThetaSinTuple 1 2 0` also fails to be a T-system on
`(0, π)`. -/
theorem errata_prop3_3_counterexample_not_tSystem :
    ¬ Real.IsTSystemOn (Real.trigThetaSinTuple 1 2 0) (Ioo 0 π) :=
  Real.not_isTSystemOn_trigThetaSinTuple_one_two_zero

end Prop33Erratum

/-! ### 3. Nonnegative Integer Exponent Counterexamples at `β = 3` (`prop3-5`, `prop3-7`) -/

section BetaThreeErratum

private lemma not_isTSystemOn_of_poly4_span_Ioi {N : ℕ} (hN : 4 < N) (u : Fin N → ℝ → ℝ)
    (C : Fin N → Fin 4 → ℝ)
    (hu : ∀ i, ∀ ρ ∈ Ioi (0 : ℝ), u i ρ = ∑ j : Fin 4, C i j * ρ ^ j.1) :
    ¬ Real.IsTSystemOn u (Ioi 0) ∧ ¬ Real.HasNonvanishingWronskiansOn u (Ioi 0) := by
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun d j ↦ ∑ i : Fin N, d i * C i j
      map_add' := fun x y ↦ funext fun j ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle
    omega
  have hker : ∃ d : Fin N → ℝ, d ≠ 0 ∧ T d = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    by_contra hd0
    exact hnone d hd0 (LinearMap.mem_ker.mp hd)
  obtain ⟨d, hd0, hTd⟩ := hker
  have hvan : ∀ ρ ∈ Ioi (0 : ℝ), ∑ i : Fin N, d i * u i ρ = 0 := fun ρ hρ ↦ by
    calc ∑ i : Fin N, d i * u i ρ
        = ∑ i : Fin N, d i * ∑ j : Fin 4, C i j * ρ ^ j.1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hu i ρ hρ]
      _ = ∑ j : Fin 4, (∑ i : Fin N, d i * C i j) * ρ ^ j.1 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin 4, T d j * ρ ^ j.1 := rfl
      _ = 0 := by simp [hTd]
  have hnot_t : ¬ Real.IsTSystemOn u (Ioi 0) := by
    intro ht
    let pts : Fin N → ℝ := fun k ↦ (k.1 : ℝ) + 1
    have hpts_inj : Function.Injective pts := fun a b hab ↦ Fin.ext (by
      have : (a.1 : ℝ) = b.1 := by dsimp [pts] at hab; linarith
      exact Nat.cast_injective this)
    let Z : Finset ℝ := Finset.univ.image pts
    have hZ_sub : (↑Z : Set ℝ) ⊆ Ioi 0 := fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [mem_Ioi]; positivity
    have hlt := Real.isTSystemOn_iff.mp ht d hd0 Z hZ_sub fun x hx ↦ hvan x (hZ_sub hx)
    have hcard : Z.card = N := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
    omega
  refine ⟨hnot_t, fun hnw ↦ hnot_t ?_⟩
  exact (hnw.isCTSystemOn_of_convex isOpen_Ioi (convex_Ioi 0)).isTSystemOn

private lemma integral_mul_abs_one_add_sub_cos_cube {a₀ c₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a₀ c₀)) (hac : a₀ ≤ c₀) :
    ∃ c : Fin 4 → ℝ, ∀ ρ ∈ Ioi (0 : ℝ),
      (∫ θ in a₀..c₀, g θ * |1 + ρ - cos θ| ^ (3 : ℝ)) = ∑ j : Fin 4, c j * ρ ^ j.1 := by
  let a : ℝ → ℝ := fun θ ↦ 1 - cos θ
  have ha_cont : Continuous a := continuous_const.sub continuous_cos
  have hint : ∀ k : ℕ, IntervalIntegrable (fun θ ↦ g θ * a θ ^ k) volume a₀ c₀ := fun k ↦
    ((hg.mul (ha_cont.pow k).continuousOn).intervalIntegrable_of_Icc hac)
  let c : Fin 4 → ℝ :=
    ![∫ θ in a₀..c₀, g θ * a θ ^ 3, 3 * ∫ θ in a₀..c₀, g θ * a θ ^ 2,
      3 * ∫ θ in a₀..c₀, g θ * a θ ^ 1, ∫ θ in a₀..c₀, g θ * a θ ^ 0]
  refine ⟨c, fun ρ hρ ↦ ?_⟩
  have hρm : ρ ∈ reducedPosComponent := by rwa [reducedPosComponent_def]
  have heq : (fun θ ↦ g θ * |1 + ρ - cos θ| ^ (3 : ℝ)) =
      fun θ ↦ g θ * a θ ^ 3 + 3 * ρ * (g θ * a θ ^ 2) +
        3 * ρ ^ 2 * (g θ * a θ ^ 1) + ρ ^ 3 * (g θ * a θ ^ 0) := by
    ext θ
    have hpos : 0 < 1 + ρ - cos θ := one_add_sub_cos_pos hρm
    rw [abs_of_pos hpos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [a]
    ring
  rw [heq,
    intervalIntegral.integral_add
      (((hint 3).add ((hint 2).const_mul (3 * ρ))).add ((hint 1).const_mul (3 * ρ ^ 2)))
      ((hint 0).const_mul (ρ ^ 3)),
    intervalIntegral.integral_add ((hint 3).add ((hint 2).const_mul (3 * ρ)))
      ((hint 1).const_mul (3 * ρ ^ 2)),
    intervalIntegral.integral_add (hint 3) ((hint 2).const_mul (3 * ρ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, Fin.sum_univ_four,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  dsimp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma rpow_three_of_pos {x : ℝ} (hx : 0 < x) : |x| ^ (3 : ℝ) = x ^ 3 := by
  rw [abs_of_pos hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- At `β = 3` (which satisfies `∀ k : ℤ, k ≤ 2 → β ≠ k` but is a nonnegative integer) and
`m = 1`, all `6` entries of `prop37Tuple 1 3` lie in `span(1, ρ, ρ², ρ³)` on `(0, +∞)`, so
`prop37Tuple 1 3` fails both `HasNonvanishingWronskiansOn` and `IsTSystemOn` on `(0, +∞)`. -/
theorem errata_prop3_7_beta_three_counterexample :
    (∀ k : ℤ, k ≤ 2 → (3 : ℝ) ≠ k) ∧
      ¬ Real.HasNonvanishingWronskiansOn (prop37Tuple 1 3) (Ioi 0) ∧
      ¬ Real.IsTSystemOn (prop37Tuple 1 3) (Ioi 0) := by
  have hne : ∀ k : ℤ, k ≤ 2 → (3 : ℝ) ≠ k := fun k hk h ↦ by
    have hk' : k = 3 := by exact_mod_cast h.symm
    omega
  have hcont_hl : ∀ j : Fin 3, ContinuousOn (Real.trigHL2022Tuple 1 j) (Icc 0 π) := fun j ↦ by
    rw [Real.trigHL2022Tuple_def]
    dsimp only
    split_ifs
    · exact continuousOn_const
    · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous.continuousOn
    · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous.continuousOn
  have hex_int : ∀ j : Fin 3, ∃ c : Fin 4 → ℝ, ∀ ρ ∈ Ioi (0 : ℝ),
      (∫ θ in (0 : ℝ)..π, Real.trigHL2022Tuple 1 j θ * |1 + ρ - cos θ| ^ (3 : ℝ)) =
        ∑ r : Fin 4, c r * ρ ^ r.1 := fun j ↦
    integral_mul_abs_one_add_sub_cos_cube (hcont_hl j) Real.pi_pos.le
  choose cInt hcInt using hex_int
  let C : Fin 6 → Fin 4 → ℝ := fun i ↦
    if i.1 = 0 then ![1, 0, 0, 0]
    else if i.1 = 1 then ![0, 0, 0, 1]
    else if i.1 = 2 then ![8, 12, 6, 1]
    else cInt ⟨i.1 - 3, by omega⟩
  have hspan : ∀ i : Fin 6, ∀ ρ ∈ Ioi (0 : ℝ),
      prop37Tuple 1 3 i ρ = ∑ r : Fin 4, C i r * ρ ^ r.1 := fun i ρ hρ ↦ by
    have hρ0 : (0 : ℝ) < ρ := hρ
    fin_cases i
    · simp [C, prop37Tuple_apply, Fin.sum_univ_four]
    · simp [C, prop37Tuple_apply, rpow_three_of_pos hρ0, Fin.sum_univ_four]
    · simp only [C, prop37Tuple_apply, Fin.sum_univ_four,
        rpow_three_of_pos (by linarith : 0 < ρ + 2)]
      norm_num; ring
    · simpa [C, prop37Tuple_apply] using hcInt 0 ρ hρ
    · simpa [C, prop37Tuple_apply] using hcInt 1 ρ hρ
    · simpa [C, prop37Tuple_apply] using hcInt 2 ρ hρ
  obtain ⟨hnt, hnw⟩ := not_isTSystemOn_of_poly4_span_Ioi (by norm_num : 4 < 6)
    (prop37Tuple 1 3) C hspan
  exact ⟨hne, hnw, hnt⟩

/-- At `β = 3` (which satisfies `∀ k : ℤ, k ≤ 2 → β ≠ k`), `ϑ = π / 2 ∈ (0, π)`, and `n = 2`,
all `8` entries of `prop35TupleI (π / 2) 2 3` lie in `span(1, ρ, ρ², ρ³)` on `(0, +∞)`, failing
both `HasNonvanishingWronskiansOn` and `IsTSystemOn` on `(0, +∞)`. -/
theorem errata_prop3_5_beta_three_counterexample :
    (∀ k : ℤ, k ≤ 2 → (3 : ℝ) ≠ k) ∧
      (0 < π / 2 ∧ π / 2 < π) ∧
      ¬ Real.HasNonvanishingWronskiansOn (prop35TupleI (π / 2) 2 3) (Ioi 0) ∧
      ¬ Real.IsTSystemOn (prop35TupleI (π / 2) 2 3) (Ioi 0) := by
  have hne : ∀ k : ℤ, k ≤ 2 → (3 : ℝ) ≠ k := fun k hk h ↦ by
    have hk' : k = 3 := by exact_mod_cast h.symm
    omega
  have hϑ0 : 0 < π / 2 := by positivity
  have hϑπ : π / 2 < π := by linarith [Real.pi_pos]
  have hcont_ts : ∀ n₀ k₀ l₀ (j : Fin (2 * n₀ + k₀ + (k₀ - l₀) + 1)) a c,
      ContinuousOn (Real.trigThetaSinTuple n₀ k₀ l₀ j) (Icc a c) := fun n₀ k₀ l₀ j _ _ ↦ by
    rw [Real.trigThetaSinTuple_def]
    dsimp only
    split_ifs
    · exact continuousOn_const
    · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous.continuousOn
    · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous.continuousOn
    · exact (Real.contDiff_trigThetaSin _ (m := ⊤)).continuous.continuousOn
    · exact (Real.contDiff_trigCos _ (m := ⊤)).continuous.continuousOn
    · exact (Real.contDiff_trigSin _ (m := ⊤)).continuous.continuousOn
  have hex1 : ∀ j : Fin (2 * 0 + 2 + (2 - 0) + 1), ∃ c : Fin 4 → ℝ, ∀ ρ ∈ Ioi (0 : ℝ),
      trigThetaSinIntegralTuple 0 (π / 2) 0 2 0 3 j ρ = ∑ r : Fin 4, c r * ρ ^ r.1 := fun j ↦ by
    simpa only [trigThetaSinIntegralTuple_apply] using
      integral_mul_abs_one_add_sub_cos_cube (hcont_ts 0 2 0 j 0 (π / 2)) hϑ0.le
  have hex2 : ∀ j : Fin (2 * 0 + 2 + (2 - 2) + 1), ∃ c : Fin 4 → ℝ, ∀ ρ ∈ Ioi (0 : ℝ),
      trigThetaSinIntegralTuple (π / 2) π 0 2 2 3 j ρ = ∑ r : Fin 4, c r * ρ ^ r.1 := fun j ↦ by
    simpa only [trigThetaSinIntegralTuple_apply] using
      integral_mul_abs_one_add_sub_cos_cube (hcont_ts 0 2 2 j (π / 2) π) hϑπ.le
  choose c1 hc1 using hex1
  choose c2 hc2 using hex2
  let C : Fin 8 → Fin 4 → ℝ := fun i ↦
    if h : i.1 < 5 then c1 ⟨i.1, h⟩ else c2 ⟨i.1 - 5, by omega⟩
  have hspan : ∀ i : Fin 8, ∀ ρ ∈ Ioi (0 : ℝ),
      prop35TupleI (π / 2) 2 3 i ρ = ∑ r : Fin 4, C i r * ρ ^ r.1 := fun i ρ hρ ↦ by
    rw [prop35TupleI_apply]
    by_cases h5 : i.1 < 5
    · let j : Fin 5 := ⟨i.1, h5⟩
      have hcast : Fin.cast (by omega : 3 * 2 + 2 = 5 + 3) i = Fin.castAdd 3 j := Fin.ext rfl
      rw [hcast, prop35TupleSplit_apply_left]
      simpa only [C, dite_eq_left h5] using hc1 j ρ hρ
    · let j : Fin 3 := ⟨i.1 - 5, by omega⟩
      have hcast : Fin.cast (by omega : 3 * 2 + 2 = 5 + 3) i = Fin.natAdd 5 j :=
        Fin.ext (by dsimp [j]; omega)
      rw [hcast, prop35TupleSplit_apply_right]
      simpa only [C, dite_eq_right h5] using hc2 j ρ hρ
  obtain ⟨hnt, hnw⟩ := not_isTSystemOn_of_poly4_span_Ioi (by norm_num : 4 < 8)
    (prop35TupleI (π / 2) 2 3) C hspan
  exact ⟨hne, ⟨hϑ0, hϑπ⟩, hnw, hnt⟩

end BetaThreeErratum

/-! ### 4. Extraneous Factor `i` in `(equa18)`, `lem5`, `lem6`, and `prop3` at `m ≥ 3` -/

section Equa18Erratum

private lemma integral_cos_mul_cos_two_pi (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∫ θ in (0 : ℝ)..(2 * π), cos ((j : ℝ) * θ) * cos ((k : ℝ) * θ)) =
      if j = k then π else 0 := by
  have hint_cos : ∀ n : ℕ, 1 ≤ n →
      (∫ θ in (0 : ℝ)..(2 * π), cos ((n : ℝ) * θ)) = 0 := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t ↦ sin ((n : ℝ) * t) / (n : ℝ)) (cos ((n : ℝ) * θ)) θ := fun θ _ ↦ by
      have h := ((hasDerivAt_sin ((n : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (n : ℝ))).div_const (n : ℝ)
      refine h.congr_deriv ?_
      simp only [mul_one]; field_simp [hn0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π))]
    have hsin : sin ((n : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
    simp [hsin]
  by_cases heq : j = k
  · subst heq
    simp only [↓reduceIte]
    have htrig : (fun θ : ℝ ↦ cos ((j : ℝ) * θ) * cos ((j : ℝ) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * cos (((2 * j : ℕ) : ℝ) * θ) := by
      ext θ
      have h2 := cos_two_mul ((j : ℝ) * θ)
      push_cast
      rw [show (2 : ℝ) * ((j : ℝ) * θ) = 2 * (j : ℝ) * θ by ring] at h2
      linarith
    have hi2j : IntervalIntegrable (fun θ ↦ (1 / 2 : ℝ) * cos (((2 * j : ℕ) : ℝ) * θ))
        volume 0 (2 * π) :=
      ((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
        |>.intervalIntegrable 0 (2 * π))
    rw [htrig, intervalIntegral.integral_add intervalIntegrable_const hi2j,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      hint_cos (2 * j) (by omega), mul_zero, add_zero, sub_zero, smul_eq_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
    wlog hlt : j < k generalizing j k
    · have hlt' : k < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hswap : (fun θ : ℝ ↦ cos ((j : ℝ) * θ) * cos ((k : ℝ) * θ)) =
          fun θ ↦ cos ((k : ℝ) * θ) * cos ((j : ℝ) * θ) := funext fun θ ↦ mul_comm _ _
      rw [hswap]
      exact this k j hk hj (Ne.symm heq) hlt'
    have htrig : (fun θ : ℝ ↦ cos ((j : ℝ) * θ) * cos ((k : ℝ) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) * cos (((k + j : ℕ) : ℝ) * θ) +
          (1 / 2 : ℝ) * cos (((k - j : ℕ) : ℝ) * θ) := by
      ext θ
      have h1 := cos_add ((k : ℝ) * θ) ((j : ℝ) * θ)
      have h2 := cos_sub ((k : ℝ) * θ) ((j : ℝ) * θ)
      rw [Nat.cast_add, Nat.cast_sub hlt.le]
      rw [show ((k : ℝ) + (j : ℝ)) * θ = (k : ℝ) * θ + (j : ℝ) * θ by ring,
        show ((k : ℝ) - (j : ℝ)) * θ = (k : ℝ) * θ - (j : ℝ) * θ by ring]
      linarith [mul_comm (cos ((j : ℝ) * θ)) (cos ((k : ℝ) * θ))]
    have hi1 : IntervalIntegrable (fun θ ↦ (1 / 2 : ℝ) * cos (((k + j : ℕ) : ℝ) * θ))
        volume 0 (2 * π) :=
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
        (2 * π)).const_mul _
    have hi2 : IntervalIntegrable (fun θ ↦ (1 / 2 : ℝ) * cos (((k - j : ℕ) : ℝ) * θ))
        volume 0 (2 * π) :=
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
        (2 * π)).const_mul _
    rw [htrig, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_cos (k + j) (by omega),
      hint_cos (k - j) (by omega)]
    ring

/-- At `m = 3` with `P₁(θ) = cos(3θ)` and `Qtilde₁(θ) = sin(3θ)` (`ZonesAgree 3`,
`IsQtildeOddShift 3 (2π) Qtilde₁`, `zoneMeanDrift (2π) 3 P₁ = 0`), the true derivative of
`R(θ)/sin θ = (1 + 2 cos(2θ)) · (1/3) sin(3θ)` equals `(1/3) cos θ + cos(3θ) + (5/3) cos(5θ)`,
having `cos(5θ)` Fourier projection `(5/3) π`, whereas the paper's `(equa18)`/`lem5` formula
(with extraneous factor `i = 2` on `cos((ℓ + i)θ)`) gives `cos(5θ)` coefficient
`(m - 1) * ((m + 1) / m) = 8/3 ≠ 5/3` and Fourier projection `(8/3) π ≠ (5/3) π`. -/
theorem errata_equa18_m3_counterexample :
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 3 then 1 else 0, fun k ↦ if k = 3 then 1 else 0⟩
    let Qtilde₁ : TwoZoneTrigCoeffs := ⟨fun k ↦ if k = 3 then 1 else 0,
      fun k ↦ if k = 3 then 1 else 0, fun _ ↦ 0, fun _ ↦ 0⟩
    let qQuot : ℝ → ℝ := fun θ ↦ (1 + 2 * cos (2 * θ)) * ((1 / 3 : ℝ) * sin (3 * θ))
    let equa18Claimed : ℝ → ℝ := fun θ ↦
      cos (3 * θ) + (1 / 3 : ℝ) * 2 * (cos (5 * θ) - cos θ) + 2 * (cos (5 * θ) + cos θ)
    P₁.ZonesAgree 3 ∧ Qtilde₁.ZonesAgree 3 ∧ IsQtildeOddShift 3 (2 * π) Qtilde₁ ∧
      zoneMeanDrift (2 * π) 3 P₁ = 0 ∧
      (∀ θ : ℝ, sin θ * qQuot θ = Qtilde₁.evalPlus 3 θ * ∫ s in (0 : ℝ)..θ, P₁.evalPlus 3 s) ∧
      (∀ θ : ℝ, deriv qQuot θ = (1 / 3 : ℝ) * cos θ + cos (3 * θ) + (5 / 3 : ℝ) * cos (5 * θ)) ∧
      (∫ θ in (0 : ℝ)..(2 * π), deriv qQuot θ * cos (5 * θ)) = (5 / 3 : ℝ) * π ∧
      (∀ θ : ℝ, equa18Claimed θ =
        (4 / 3 : ℝ) * cos θ + cos (3 * θ) +
          (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ))) * cos (5 * θ)) ∧
      (∫ θ in (0 : ℝ)..(2 * π), equa18Claimed θ * cos (5 * θ)) =
        (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ))) * π ∧
      deriv qQuot 0 ≠ equa18Claimed 0 ∧
      (∫ θ in (0 : ℝ)..(2 * π), deriv qQuot θ * cos (5 * θ)) ≠
        ∫ θ in (0 : ℝ)..(2 * π), equa18Claimed θ * cos (5 * θ) := by
  intro P₁ Qtilde₁ qQuot equa18Claimed
  have hP1_ag : P₁.ZonesAgree 3 := (TwoZoneTrigCoeffs.zonesAgree_iff 3 P₁).mpr fun k _ ↦ by
    simp [P₁]
  have hQ1_ag : Qtilde₁.ZonesAgree 3 :=
    (TwoZoneTrigCoeffs.zonesAgree_iff 3 Qtilde₁).mpr fun k _ ↦ by simp [Qtilde₁]
  have hodd : IsQtildeOddShift 3 (2 * π) Qtilde₁ := by
    rw [isQtildeOddShift_iff]
    left
    refine ⟨by linarith [Real.pi_pos], fun k _ ↦ by simp [Qtilde₁]⟩
  have hdrift : zoneMeanDrift (2 * π) 3 P₁ = 0 := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP1_ag]
    simp [P₁]
  have hP1_eval : ∀ s : ℝ, P₁.evalPlus 3 s = cos (3 * s) := fun s ↦ by
    simp [P₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
  have hQ1_eval : ∀ s : ℝ, Qtilde₁.evalPlus 3 s = sin (3 * s) := fun s ↦ by
    simp [Qtilde₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
  have hsin3 : ∀ θ : ℝ, sin θ * (1 + 2 * cos (2 * θ)) = sin (3 * θ) := fun θ ↦ by
    have h1 := sin_add (2 * θ) θ
    have h2 := sin_sub (2 * θ) θ
    rw [show 2 * θ + θ = 3 * θ by ring] at h1
    rw [show 2 * θ - θ = θ by ring] at h2
    linarith
  have hprod : ∀ θ : ℝ,
      sin θ * qQuot θ = Qtilde₁.evalPlus 3 θ * ∫ s in (0 : ℝ)..θ, P₁.evalPlus 3 s := fun θ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) θ,
        HasDerivAt (fun t ↦ (1 / 3 : ℝ) * sin (3 * t)) (P₁.evalPlus 3 s) s := fun s _ ↦ by
      rw [hP1_eval]
      have h := ((hasDerivAt_sin (3 * s)).comp s ((hasDerivAt_id s).const_mul 3)).const_mul
        (1 / 3 : ℝ)
      refine h.congr_deriv ?_
      simp only [mul_one]; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_cos.comp (continuous_const.mul continuous_id)).congr
        (fun s ↦ (hP1_eval s).symm) |>.intervalIntegrable 0 θ)
    simp only [mul_zero, sin_zero, sub_zero] at hi
    rw [hi, hQ1_eval]
    dsimp only [qQuot]
    rw [← mul_assoc, hsin3 θ]
  have hderiv : ∀ θ : ℝ,
      deriv qQuot θ = (1 / 3 : ℝ) * cos θ + cos (3 * θ) + (5 / 3 : ℝ) * cos (5 * θ) := fun θ ↦ by
    have hd1 : HasDerivAt (fun t ↦ 1 + 2 * cos (2 * t)) (-4 * sin (2 * θ)) θ := by
      have h := (hasDerivAt_const θ (1 : ℝ)).add
        (((hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul 2)
      refine h.congr_deriv ?_
      simp only [mul_one, zero_add]; ring
    have hd2 : HasDerivAt (fun t ↦ (1 / 3 : ℝ) * sin (3 * t)) (cos (3 * θ)) θ := by
      have h := ((hasDerivAt_sin (3 * θ)).comp θ ((hasDerivAt_id θ).const_mul 3)).const_mul
        (1 / 3 : ℝ)
      refine h.congr_deriv ?_
      simp only [mul_one]; ring
    have hmul := (hd1.mul hd2).deriv
    change deriv qQuot θ = _ at hmul
    rw [hmul]
    have hs : 2 * sin (2 * θ) * sin (3 * θ) = cos θ - cos (5 * θ) := by
      have ha := cos_add (3 * θ) (2 * θ)
      have hb := cos_sub (3 * θ) (2 * θ)
      rw [show 3 * θ + 2 * θ = 5 * θ by ring] at ha
      rw [show 3 * θ - 2 * θ = θ by ring] at hb
      linarith
    have hc : 2 * cos (2 * θ) * cos (3 * θ) = cos θ + cos (5 * θ) := by
      have ha := cos_add (3 * θ) (2 * θ)
      have hb := cos_sub (3 * θ) (2 * θ)
      rw [show 3 * θ + 2 * θ = 5 * θ by ring] at ha
      rw [show 3 * θ - 2 * θ = θ by ring] at hb
      linarith
    linarith
  have hint_proj : ∀ a b c : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π), (a * cos θ + b * cos (3 * θ) + c * cos (5 * θ)) * cos (5 * θ)) =
        c * π := fun a b c ↦ by
    have hi : ∀ k : ℕ, IntervalIntegrable (fun θ ↦ cos ((k : ℝ) * θ) * cos ((5 : ℕ) * θ))
        volume 0 (2 * π) := fun k ↦
      ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * π)
    have heq : (fun θ ↦ (a * cos θ + b * cos (3 * θ) + c * cos (5 * θ)) * cos (5 * θ)) =
        fun θ ↦ a * (cos ((1 : ℕ) * θ) * cos ((5 : ℕ) * θ)) +
          b * (cos ((3 : ℕ) * θ) * cos ((5 : ℕ) * θ)) +
          c * (cos ((5 : ℕ) * θ) * cos ((5 : ℕ) * θ)) := by
      ext θ; push_cast; simp only [one_mul]; ring
    rw [heq,
      intervalIntegral.integral_add (((hi 1).const_mul a).add ((hi 3).const_mul b))
        ((hi 5).const_mul c),
      intervalIntegral.integral_add ((hi 1).const_mul a) ((hi 3).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_pi 1 5 (by omega) (by omega),
      integral_cos_mul_cos_two_pi 3 5 (by omega) (by omega),
      integral_cos_mul_cos_two_pi 5 5 (by omega) (by omega)]
    simp
  have hq_int : (∫ θ in (0 : ℝ)..(2 * π), deriv qQuot θ * cos (5 * θ)) = (5 / 3 : ℝ) * π := by
    rw [show (fun θ ↦ deriv qQuot θ * cos (5 * θ)) =
        fun θ ↦ ((1 / 3 : ℝ) * cos θ + cos (3 * θ) + (5 / 3 : ℝ) * cos (5 * θ)) * cos (5 * θ)
        from funext fun θ ↦ by rw [hderiv θ]]
    simpa only [one_mul] using hint_proj (1 / 3) 1 (5 / 3)
  have hcl_eq : ∀ θ : ℝ, equa18Claimed θ =
      (4 / 3 : ℝ) * cos θ + cos (3 * θ) +
        (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ))) * cos (5 * θ) := fun θ ↦ by
    dsimp only [equa18Claimed]; ring
  have hcl_int : (∫ θ in (0 : ℝ)..(2 * π), equa18Claimed θ * cos (5 * θ)) =
      (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ))) * π := by
    rw [show (fun θ ↦ equa18Claimed θ * cos (5 * θ)) = fun θ ↦
        ((4 / 3 : ℝ) * cos θ + cos (3 * θ) +
          (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ))) * cos (5 * θ)) * cos (5 * θ)
        from funext fun θ ↦ by rw [hcl_eq θ]]
    simpa only [one_mul] using hint_proj (4 / 3) 1 (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ)))
  have hne0 : deriv qQuot 0 ≠ equa18Claimed 0 := by
    rw [hderiv 0, hcl_eq 0]; simp; norm_num
  have hne_int : (∫ θ in (0 : ℝ)..(2 * π), deriv qQuot θ * cos (5 * θ)) ≠
      ∫ θ in (0 : ℝ)..(2 * π), equa18Claimed θ * cos (5 * θ) := by
    rw [hq_int, hcl_int]
    intro h
    have h1 : ((5 / 3 : ℝ) - (((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 : ℝ)))) * π = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | hpi
    · norm_num at h2
    · linarith [Real.pi_pos]
  exact ⟨hP1_ag, hQ1_ag, hodd, hdrift, hprod, hderiv, hq_int, hcl_eq, hcl_int, hne0, hne_int⟩

end Equa18Erratum

/-! ### 5. Disconnected Annulus (`thm1-1`) and Case 2 `2m` Zeros Counterexamples -/

section DisconnectedAndCase2Errata

private lemma integCos_zero_zero_pi_neg_one {ρ : ℝ} (hρ : 0 < ρ) :
    integCos 0 0 π ρ (-1) = π / √(ρ * (ρ + 2)) := by
  let a : ℝ := √((ρ + 2) / ρ)
  let c : ℝ := 2 / √(ρ * (ρ + 2))
  let F : ℝ → ℝ := fun θ ↦ c * arctan (a * tan (θ / 2))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hrad_pos : 0 < ρ * (ρ + 2) := by positivity
  have hρm : ρ ∈ reducedPosComponent := by rw [reducedPosComponent_def]; exact hρ
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) π,
      HasDerivAt F (cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-1 : ℝ)) θ := by
    intro θ hθ
    have hcos_half_pos : 0 < cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have htan : HasDerivAt (fun t ↦ tan (t / 2)) (1 / (2 * cos (θ / 2) ^ 2)) θ := by
      have h := (Real.hasDerivAt_tan hcos_half_pos.ne').comp θ
        (by simpa using (hasDerivAt_id θ).div_const 2)
      refine h.congr_deriv ?_
      ring
    have hu : HasDerivAt (fun t ↦ a * tan (t / 2)) (a / (2 * cos (θ / 2) ^ 2)) θ := by
      refine (htan.const_mul a).congr_deriv ?_
      ring
    have hF : HasDerivAt F
        (c * (1 / (1 + (a * tan (θ / 2)) ^ 2)) * (a / (2 * cos (θ / 2) ^ 2))) θ := by
      refine ((Real.hasDerivAt_arctan (a * tan (θ / 2))).comp θ hu |>.const_mul c).congr_deriv ?_
      ring
    refine hF.congr_deriv ?_
    have hpos_den : 0 < 1 + ρ - cos θ := one_add_sub_cos_pos hρm
    have ha_sq : a ^ 2 = (ρ + 2) / ρ := Real.sq_sqrt (by positivity)
    have hca : c * a = 2 / ρ := by
      dsimp only [c, a]
      rw [Real.sqrt_div (by linarith), Real.sqrt_mul hρ.le]
      field_simp [Real.sqrt_pos.mpr hρ, Real.sqrt_pos.mpr (by linarith : 0 < ρ + 2)]
      rw [Real.sq_sqrt hρ.le]
    have hsin_cos_half :
        ρ * cos (θ / 2) ^ 2 + (ρ + 2) * sin (θ / 2) ^ 2 = 1 + ρ - cos θ := by
      have hcos_θ : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
      have hid := Real.sin_sq_add_cos_sq (θ / 2)
      calc ρ * cos (θ / 2) ^ 2 + (ρ + 2) * sin (θ / 2) ^ 2
          = ρ * (sin (θ / 2) ^ 2 + cos (θ / 2) ^ 2) +
              (sin (θ / 2) ^ 2 + cos (θ / 2) ^ 2) -
              (cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2) := by ring
        _ = 1 + ρ - cos θ := by rw [hid, ← hcos_θ]; ring
    have hden_eq : (1 + (a * tan (θ / 2)) ^ 2) * (2 * cos (θ / 2) ^ 2) =
        2 * (1 + ρ - cos θ) / ρ := by
      rw [mul_pow, ha_sq, tan_eq_sin_div_cos, div_pow]
      have h1 : (1 + (ρ + 2) / ρ * (sin (θ / 2) ^ 2 / cos (θ / 2) ^ 2)) * (2 * cos (θ / 2) ^ 2) =
          2 * (ρ * cos (θ / 2) ^ 2 + (ρ + 2) * sin (θ / 2) ^ 2) / ρ := by
        field_simp [hρ.ne', hcos_half_pos.ne']
      rw [h1, hsin_cos_half]
    rw [Nat.cast_zero, zero_mul, cos_zero, one_mul, abs_of_pos hpos_den, Real.rpow_neg_one]
    calc c * (1 / (1 + (a * tan (θ / 2)) ^ 2)) * (a / (2 * cos (θ / 2) ^ 2))
        = (c * a) / ((1 + (a * tan (θ / 2)) ^ 2) * (2 * cos (θ / 2) ^ 2)) := by field_simp
      _ = (2 / ρ) / (2 * (1 + ρ - cos θ) / ρ) := by rw [hca, hden_eq]
      _ = (1 + ρ - cos θ)⁻¹ := by field_simp [hρ.ne', hpos_den.ne']
  have h_left : Tendsto F (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h0 : ContinuousAt F 0 := by
      refine continuousAt_const.mul ((Real.continuous_arctan.continuousAt).comp ?_)
      refine continuousAt_const.mul ((Real.continuousAt_tan.mpr (by simp)).comp ?_)
      exact continuousAt_id.div_const 2
    have hF0 : F 0 = 0 := by simp [F]
    conv_rhs => rw [← hF0]
    exact h0.continuousWithinAt
  have h_right : Tendsto F (nhdsWithin π (Iio π)) (𝓝 (π / √(ρ * (ρ + 2)))) := by
    have hdiv : Tendsto (fun θ : ℝ ↦ θ / 2) (nhdsWithin π (Iio π))
        (nhdsWithin (π / 2) (Iio (π / 2))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.div_const 2).tendsto π).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < π)
        exact show θ / 2 < π / 2 by linarith
    have htan : Tendsto (fun θ : ℝ ↦ tan (θ / 2)) (nhdsWithin π (Iio π)) atTop :=
      Real.tendsto_tan_pi_div_two.comp hdiv
    have hmul : Tendsto (fun θ : ℝ ↦ a * tan (θ / 2)) (nhdsWithin π (Iio π)) atTop :=
      Filter.Tendsto.const_mul_atTop ha_pos htan
    have harctan : Tendsto (fun θ : ℝ ↦ arctan (a * tan (θ / 2)))
        (nhdsWithin π (Iio π)) (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
    have hc_eq : c * (π / 2) = π / √(ρ * (ρ + 2)) := by dsimp only [c]; ring
    simpa only [F, hc_eq] using harctan.const_mul c
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hderiv
    (intervalIntegrable_integCos 0 0 π (Or.inr hρm) (-1)) h_left h_right
  rw [integCos_apply, hint, sub_zero]

private lemma integCos_zero_zero_pi_neg_two {ρ : ℝ} (hρ : 0 < ρ) :
    integCos 0 0 π ρ (-2) = (1 + ρ) * π / (ρ * (ρ + 2) * √(ρ * (ρ + 2))) := by
  have hρm : ρ ∈ reducedPosComponent := by rw [reducedPosComponent_def]; exact hρ
  let G : ℝ → ℝ := fun θ ↦ sin θ / (1 + ρ - cos θ)
  let f' : ℝ → ℝ := fun θ ↦
    ρ * (ρ + 2) * (cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-2 : ℝ)) -
      (1 + ρ) * (cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-1 : ℝ))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt G (f' θ) θ := by
    intro θ _
    have hpos : 0 < 1 + ρ - cos θ := one_add_sub_cos_pos hρm
    have hden : HasDerivAt (fun t ↦ 1 + ρ - cos t) (sin θ) θ :=
      ((hasDerivAt_const θ (1 + ρ)).sub (hasDerivAt_cos θ)).congr_deriv (by simp)
    have hG : HasDerivAt G
        ((cos θ * (1 + ρ - cos θ) - sin θ * sin θ) / (1 + ρ - cos θ) ^ 2) θ :=
      (hasDerivAt_sin θ).div hden hpos.ne'
    refine hG.congr_deriv ?_
    have hrp2 : |1 + ρ - cos θ| ^ (-2 : ℝ) = ((1 + ρ - cos θ) ^ 2)⁻¹ := by
      rw [abs_of_pos hpos, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrp1 : |1 + ρ - cos θ| ^ (-1 : ℝ) = (1 + ρ - cos θ)⁻¹ := by
      rw [abs_of_pos hpos, Real.rpow_neg_one]
    dsimp only [f']
    simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul, hrp2, hrp1]
    have htrig : sin θ * sin θ = 1 - cos θ ^ 2 := by
      rw [← sq]
      linarith [Real.sin_sq_add_cos_sq θ]
    calc (cos θ * (1 + ρ - cos θ) - sin θ * sin θ) / (1 + ρ - cos θ) ^ 2
        = (cos θ * (1 + ρ - cos θ) - (1 - cos θ ^ 2)) / (1 + ρ - cos θ) ^ 2 := by rw [htrig]
      _ = (ρ * (ρ + 2) - (1 + ρ) * (1 + ρ - cos θ)) / (1 + ρ - cos θ) ^ 2 := by
          congr 1; ring
      _ = ρ * (ρ + 2) * ((1 + ρ - cos θ) ^ 2)⁻¹ - (1 + ρ) * (1 + ρ - cos θ)⁻¹ := by
          field_simp [hpos.ne']
  have hi2 : IntervalIntegrable (fun θ ↦ cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-2 : ℝ))
      volume 0 π := intervalIntegrable_integCos 0 0 π (Or.inr hρm) (-2)
  have hi1 : IntervalIntegrable (fun θ ↦ cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-1 : ℝ))
      volume 0 π := intervalIntegrable_integCos 0 0 π (Or.inr hρm) (-1)
  have hi : IntervalIntegrable f' volume 0 π :=
    (hi2.const_mul (ρ * (ρ + 2))).sub (hi1.const_mul (1 + ρ))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  have hG0 : G 0 = 0 := by simp [G]
  have hGpi : G π = 0 := by simp [G]
  rw [hGpi, hG0, sub_zero] at hint
  have hint_eq : (∫ θ in (0 : ℝ)..π, f' θ) =
      ρ * (ρ + 2) * integCos 0 0 π ρ (-2) - (1 + ρ) * integCos 0 0 π ρ (-1) := by
    simp only [f']
    rw [intervalIntegral.integral_sub (hi2.const_mul (ρ * (ρ + 2))) (hi1.const_mul (1 + ρ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integCos_apply, integCos_apply]
  have hrel : ρ * (ρ + 2) * integCos 0 0 π ρ (-2) =
      (1 + ρ) * integCos 0 0 π ρ (-1) := by linarith
  have hρ2 : ρ * (ρ + 2) ≠ 0 := by positivity
  calc integCos 0 0 π ρ (-2)
      = (ρ * (ρ + 2) * integCos 0 0 π ρ (-2)) / (ρ * (ρ + 2)) := by field_simp [hρ2]
    _ = (1 + ρ) * integCos 0 0 π ρ (-1) / (ρ * (ρ + 2)) := by rw [hrel]
    _ = (1 + ρ) * (π / √(ρ * (ρ + 2))) / (ρ * (ρ + 2)) := by rw [integCos_zero_zero_pi_neg_one hρ]
    _ = (1 + ρ) * π / (ρ * (ρ + 2) * √(ρ * (ρ + 2))) := by
        rw [mul_div_assoc', div_div, mul_comm (√(ρ * (ρ + 2)))]

private lemma integCos_two_zero_pi_neg_two {ρ : ℝ} (hρ : 0 < ρ) :
    integCos 2 0 π ρ (-2) =
      2 * π - 4 * (1 + ρ) * integCos 0 0 π ρ (-1) +
        (2 * (1 + ρ) ^ 2 - 1) * integCos 0 0 π ρ (-2) := by
  have hρm : ρ ∈ reducedPosComponent := by rw [reducedPosComponent_def]; exact hρ
  have heq : (fun θ : ℝ ↦ cos ((2 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-2 : ℝ)) =
      fun θ ↦ 2 - 4 * (1 + ρ) * (cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-1 : ℝ)) +
        (2 * (1 + ρ) ^ 2 - 1) * (cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-2 : ℝ)) := by
    ext θ
    have hpos : 0 < 1 + ρ - cos θ := one_add_sub_cos_pos hρm
    have hcos2 : cos ((2 : ℕ) * θ) = 2 * cos θ ^ 2 - 1 := by
      push_cast; simpa [two_mul] using Real.cos_two_mul θ
    have hcos0 : cos ((0 : ℕ) * θ) = 1 := by simp
    have hrp2 : |1 + ρ - cos θ| ^ (-2 : ℝ) = ((1 + ρ - cos θ) ^ 2)⁻¹ := by
      rw [abs_of_pos hpos, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrp1 : |1 + ρ - cos θ| ^ (-1 : ℝ) = (1 + ρ - cos θ)⁻¹ := by
      rw [abs_of_pos hpos, Real.rpow_neg_one]
    rw [hcos2, hcos0, one_mul, hrp2, hrp1]
    field_simp [hpos.ne']
    ring
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 π := intervalIntegrable_const
  have hi_1 : IntervalIntegrable (fun θ ↦ cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-1 : ℝ))
      volume 0 π := intervalIntegrable_integCos 0 0 π (Or.inr hρm) (-1)
  have hi_2 : IntervalIntegrable (fun θ ↦ cos ((0 : ℕ) * θ) * |1 + ρ - cos θ| ^ (-2 : ℝ))
      volume 0 π := intervalIntegrable_integCos 0 0 π (Or.inr hρm) (-2)
  rw [integCos_apply, heq,
    intervalIntegral.integral_add (hi_c.sub (hi_1.const_mul (4 * (1 + ρ))))
      (hi_2.const_mul (2 * (1 + ρ) ^ 2 - 1)),
    intervalIntegral.integral_sub hi_c (hi_1.const_mul (4 * (1 + ρ))),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, integCos_apply, integCos_apply]
  ring

private lemma integCos_reflect_neg_two (k : ℕ) (ρ β : ℝ) :
    integCos k 0 π (-2 - ρ) β = (-1 : ℝ) ^ k * integCos k 0 π ρ β := by
  rw [integCos_apply, integCos_apply]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ cos ((k : ℝ) * θ) * |1 + (-2 - ρ) - cos θ| ^ β) π (a := 0) (b := π)
  simp only [sub_self, sub_zero] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcosk : cos ((k : ℝ) * (π - θ)) = (-1 : ℝ) ^ k * cos ((k : ℝ) * θ) := by
    rw [mul_sub, cos_sub, cos_nat_mul_pi, sin_nat_mul_pi, zero_mul, add_zero]
  have hcos1 : 1 + (-2 - ρ) - cos (π - θ) = -(1 + ρ - cos θ) := by
    rw [cos_pi_sub]; ring
  rw [hcosk, hcos1, abs_neg]
  ring

private lemma exists_extra_zero_of_deriv_eq_zero_pos {f : ℝ → ℝ} {a b z : ℝ}
    (hab : a < z) (hzb : z < b) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hcd2 : ContDiffAt ℝ 2 f z)
    (hfz : f z = 0) (hfab : f a * f b < 0) (hd0 : deriv f z = 0)
    (hd2 : 0 < iteratedDeriv 2 f z) :
    ∃ w ∈ Ioo a b, w ≠ z ∧ f w = 0 := by
  have hf_diff2 : DifferentiableAt ℝ (deriv f) z :=
    (by simpa using hcd2.derivWithin (m := (1 : ℕ)) (by norm_num) :
      ContDiffAt ℝ 1 (deriv f) z).differentiableAt one_ne_zero
  have hdrv2_pos : 0 < deriv (deriv f) z := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2
  obtain ⟨δ, hδ, hslope_pos⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hf_diff2.hasDerivAt).eventually (lt_mem_nhds hdrv2_pos))
  have hpos_slope : ∀ y ∈ ball z δ, y ≠ z → 0 < (y - z)⁻¹ * deriv f y := fun y hy hyz ↦ by
    have hs : 0 < slope (deriv f) z y := hslope_pos ⟨hy, hyz⟩
    rwa [slope_def_field, hd0, sub_zero, div_eq_inv_mul] at hs
  have hfa0 : f a ≠ 0 := fun h ↦ by simp [h] at hfab
  rcases lt_or_gt_of_ne hfa0 with hfa | hfa
  · let t : ℝ := (max a (z - δ / 2) + z) / 2
    have hat : a < t := by dsimp [t]; linarith [le_max_left a (z - δ / 2)]
    have htz : t < z := by
      dsimp [t]; linarith [max_lt hab (by linarith : z - δ / 2 < z)]
    have hzt : z - t < δ / 2 := by dsimp [t]; linarith [le_max_right a (z - δ / 2)]
    have hderiv_neg : ∀ ξ ∈ Ioo t z, deriv f ξ < 0 := fun ξ hξ ↦ by
      have hξ_ball : ξ ∈ ball z δ := by
        rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
        linarith [hξ.1]
      have hs := hpos_slope ξ hξ_ball hξ.2.ne
      have hinv : (ξ - z)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hξ.2)
      nlinarith
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f htz
      (hcont.mono (Icc_subset_Icc hat.le hzb.le))
      (fun y hy ↦ (hdiff y ⟨hat.trans hy.1, hy.2.trans hzb⟩).differentiableWithinAt)
    have hft : 0 < f t := by
      have hd := hderiv_neg ξ hξ
      rw [hξ_eq, hfz, zero_sub] at hd
      have hz_t : 0 < z - t := sub_pos.mpr htz
      have hm := mul_neg_of_neg_of_pos hd hz_t
      rw [div_mul_cancel₀ _ hz_t.ne'] at hm
      linarith
    obtain ⟨w, hw_cc, hw0⟩ := intermediate_value_Icc hat.le
      (hcont.mono (Icc_subset_Icc_right (htz.le.trans hzb.le))) ⟨hfa.le, hft.le⟩
    have hwa : a < w := lt_of_le_of_ne hw_cc.1 fun h ↦ by linarith [h ▸ hw0]
    have hwz : w < z := hw_cc.2.trans_lt htz
    exact ⟨w, ⟨hwa, hwz.trans hzb⟩, hwz.ne, hw0⟩
  · have hfb : f b < 0 := by nlinarith
    let t : ℝ := (z + min b (z + δ / 2)) / 2
    have hzt : z < t := by
      dsimp [t]; linarith [lt_min hzb (by linarith : z < z + δ / 2)]
    have htb : t < b := by dsimp [t]; linarith [min_le_left b (z + δ / 2)]
    have htz_le : t - z < δ / 2 := by dsimp [t]; linarith [min_le_right b (z + δ / 2)]
    have hderiv_pos : ∀ ξ ∈ Ioo z t, 0 < deriv f ξ := fun ξ hξ ↦ by
      have hξ_ball : ξ ∈ ball z δ := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        linarith [hξ.2]
      have hs := hpos_slope ξ hξ_ball hξ.1.ne'
      have hinv : 0 < (ξ - z)⁻¹ := inv_pos.mpr (sub_pos.mpr hξ.1)
      nlinarith
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hzt
      (hcont.mono (Icc_subset_Icc hab.le htb.le))
      (fun y hy ↦ (hdiff y ⟨hab.trans hy.1, hy.2.trans htb⟩).differentiableWithinAt)
    have hft : 0 < f t := by
      have hd := hderiv_pos ξ hξ
      rw [hξ_eq, hfz, sub_zero] at hd
      exact mul_pos hd (sub_pos.mpr hzt) |>.trans_eq (div_mul_cancel₀ _ (sub_pos.mpr hzt).ne')
    obtain ⟨w, hw_cc, hw0⟩ := intermediate_value_Icc' htb.le
      (hcont.mono (Icc_subset_Icc_left (hab.le.trans hzt.le))) ⟨hfb.le, hft.le⟩
    have hzw : z < w := hzt.trans_le hw_cc.1
    have hwb : w < b := lt_of_le_of_ne hw_cc.2 fun h ↦ by linarith [h ▸ hw0]
    exact ⟨w, ⟨hab.trans hzw, hwb⟩, hzw.ne', hw0⟩

private lemma exists_extra_zero_of_deriv_eq_zero {f : ℝ → ℝ} {a b z : ℝ}
    (hab : a < z) (hzb : z < b) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hcd2 : ContDiffAt ℝ 2 f z)
    (hfz : f z = 0) (hfab : f a * f b < 0) (hd0 : deriv f z = 0)
    (hd2 : iteratedDeriv 2 f z ≠ 0) :
    ∃ w ∈ Ioo a b, w ≠ z ∧ f w = 0 := by
  rcases lt_or_gt_of_ne hd2 with hneg | hpos
  · obtain ⟨w, hw, hwz, hgw⟩ := exists_extra_zero_of_deriv_eq_zero_pos (f := -f) hab hzb hcont.neg
      (fun y hy ↦ (hdiff y hy).neg) hcd2.neg (by simp [hfz]) (by simpa using hfab)
      (by rw [show (-f) = fun x ↦ -f x from rfl, deriv.fun_neg, hd0, neg_zero])
      (by rw [iteratedDeriv_neg]; linarith)
    exact ⟨w, hw, hwz, by simpa using hgw⟩
  · exact exists_extra_zero_of_deriv_eq_zero_pos hab hzb hcont hdiff hcd2 hfz hfab hd0 hpos

private lemma exists_two_simple_zeros_of_sign_change {f : ℝ → ℝ} {a b c R : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hcR : c < R)
    (hcont : ContinuousOn f (Ioo 0 R)) (hcd2 : ∀ x ∈ Ioo 0 R, ContDiffAt ℝ 2 f x)
    (hfa : f a < 0) (hfb : 0 < f b) (hfc : f c < 0)
    (hmult : ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Ioo (0 : ℝ) R → ∀ m : ℝ → ℕ,
      (∀ x ∈ Z, ∀ j < m x, iteratedDeriv j f x = 0) → ∑ x ∈ Z, m x ≤ 3) :
    ∃ z₁ ∈ Ioo a b, ∃ z₂ ∈ Ioo b c,
      f z₁ = 0 ∧ f z₂ = 0 ∧ deriv f z₁ ≠ 0 ∧ deriv f z₂ ≠ 0 := by
  have hab_sub : Icc a b ⊆ Ioo 0 R := Icc_subset_Ioo ha0 (hbc.trans hcR)
  have hbc_sub : Icc b c ⊆ Ioo 0 R := Icc_subset_Ioo (ha0.trans hab) hcR
  obtain ⟨z₁, hz1_cc, hz1_eq⟩ := intermediate_value_Icc hab.le (hcont.mono hab_sub) ⟨hfa.le, hfb.le⟩
  have hz1_oo : z₁ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hz1_cc.1 fun h ↦ by linarith [h ▸ hz1_eq],
     lt_of_le_of_ne hz1_cc.2 fun h ↦ by linarith [h ▸ hz1_eq]⟩
  obtain ⟨z₂, hz2_cc, hz2_eq⟩ :=
    intermediate_value_Icc' hbc.le (hcont.mono hbc_sub) ⟨hfc.le, hfb.le⟩
  have hz2_oo : z₂ ∈ Ioo b c :=
    ⟨lt_of_le_of_ne hz2_cc.1 fun h ↦ by linarith [h ▸ hz2_eq],
     lt_of_le_of_ne hz2_cc.2 fun h ↦ by linarith [h ▸ hz2_eq]⟩
  have hz12 : z₁ ≠ z₂ := (hz1_oo.2.trans hz2_oo.1).ne
  have hdiff : ∀ y ∈ Ioo 0 R, DifferentiableAt ℝ f y := fun y hy ↦
    ((hcd2 y hy).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hd1_ne : deriv f z₁ ≠ 0 := by
    intro hd1
    by_cases hd2 : iteratedDeriv 2 f z₁ = 0
    · let Z : Finset ℝ := {z₁, z₂}
      let m : ℝ → ℕ := fun x ↦ if x = z₁ then 3 else 1
      have hbound := hmult Z (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, Z] at hx
        rcases hx with rfl | rfl
        · exact hab_sub hz1_cc
        · exact hbc_sub hz2_cc) m fun x hx j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Z] at hx
        rcases hx with rfl | rfl
        · simp only [m, ↓reduceIte] at hj
          interval_cases j
          · simpa [iteratedDeriv_zero] using hz1_eq
          · simpa [iteratedDeriv_one] using hd1
          · exact hd2
        · simp only [m, hz12.symm, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hz2_eq
      rw [Finset.sum_pair hz12] at hbound
      simp only [m, ↓reduceIte, hz12.symm] at hbound
      omega
    · obtain ⟨w, hw_oo, hwz1, hw0⟩ := exists_extra_zero_of_deriv_eq_zero hz1_oo.1 hz1_oo.2
        (hcont.mono hab_sub) (fun y hy ↦ hdiff y (hab_sub (Ioo_subset_Icc_self hy)))
        (hcd2 z₁ (hab_sub hz1_cc)) hz1_eq (mul_neg_of_neg_of_pos hfa hfb) hd1 hd2
      have hwz2 : w ≠ z₂ := (hw_oo.2.trans hz2_oo.1).ne
      let Z : Finset ℝ := {w, z₁, z₂}
      let m : ℝ → ℕ := fun x ↦ if x = z₁ then 2 else 1
      have hbound := hmult Z (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, Z] at hx
        rcases hx with rfl | rfl | rfl
        · exact hab_sub (Ioo_subset_Icc_self hw_oo)
        · exact hab_sub hz1_cc
        · exact hbc_sub hz2_cc) m fun x hx j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Z] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [m, hwz1, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hw0
        · simp only [m, ↓reduceIte] at hj
          interval_cases j <;> [simpa [iteratedDeriv_zero] using hz1_eq;
            simpa [iteratedDeriv_one] using hd1]
        · simp only [m, hz12.symm, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hz2_eq
      have hsum : ∑ x ∈ Z, m x = 4 := by
        rw [Finset.sum_insert (by simp [hwz1, hwz2]), Finset.sum_pair hz12]
        simp [m, hwz1, hz12.symm]
      omega
  have hd2_ne : deriv f z₂ ≠ 0 := by
    intro hd1
    by_cases hd2 : iteratedDeriv 2 f z₂ = 0
    · let Z : Finset ℝ := {z₁, z₂}
      let m : ℝ → ℕ := fun x ↦ if x = z₂ then 3 else 1
      have hbound := hmult Z (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, Z] at hx
        rcases hx with rfl | rfl
        · exact hab_sub hz1_cc
        · exact hbc_sub hz2_cc) m fun x hx j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Z] at hx
        rcases hx with rfl | rfl
        · simp only [m, hz12, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hz1_eq
        · simp only [m, ↓reduceIte] at hj
          interval_cases j
          · simpa [iteratedDeriv_zero] using hz2_eq
          · simpa [iteratedDeriv_one] using hd1
          · exact hd2
      rw [Finset.sum_pair hz12] at hbound
      simp only [m, hz12, ↓reduceIte] at hbound
      omega
    · obtain ⟨w, hw_oo, hwz2, hw0⟩ := exists_extra_zero_of_deriv_eq_zero hz2_oo.1 hz2_oo.2
        (hcont.mono hbc_sub) (fun y hy ↦ hdiff y (hbc_sub (Ioo_subset_Icc_self hy)))
        (hcd2 z₂ (hbc_sub hz2_cc)) hz2_eq (mul_neg_of_pos_of_neg hfb hfc) hd1 hd2
      have hwz1 : w ≠ z₁ := (hz1_oo.2.trans hw_oo.1).ne'
      let Z : Finset ℝ := {w, z₁, z₂}
      let m : ℝ → ℕ := fun x ↦ if x = z₂ then 2 else 1
      have hbound := hmult Z (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, Z] at hx
        rcases hx with rfl | rfl | rfl
        · exact hbc_sub (Ioo_subset_Icc_self hw_oo)
        · exact hab_sub hz1_cc
        · exact hbc_sub hz2_cc) m fun x hx j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Z] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [m, hwz2, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hw0
        · simp only [m, hz12, ↓reduceIte, Nat.lt_one_iff] at hj
          subst hj; simpa [iteratedDeriv_zero] using hz1_eq
        · simp only [m, ↓reduceIte] at hj
          interval_cases j <;> [simpa [iteratedDeriv_zero] using hz2_eq;
            simpa [iteratedDeriv_one] using hd1]
      have hsum : ∑ x ∈ Z, m x = 4 := by
        rw [Finset.sum_insert (by simp [hwz1, hwz2]), Finset.sum_pair hz12]
        simp [m, hwz2, hz12]
      omega
  exact ⟨z₁, hz1_oo, z₂, hz2_oo, hz1_eq, hz2_eq, hd1_ne, hd2_ne⟩

private noncomputable def errataP1 : TwoZoneTrigCoeffs :=
  ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then -1 / 4 else 0,
    fun k ↦ if k = 0 then -1 / 4 else 0⟩

private noncomputable def errataQ1 : TwoZoneTrigCoeffs :=
  ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then 3 / 4 else if k = 2 then -1 else 0,
    fun k ↦ if k = 0 then 3 / 4 else if k = 2 then -1 else 0⟩

private lemma errataP1_zonesAgree : errataP1.ZonesAgree 2 :=
  (TwoZoneTrigCoeffs.zonesAgree_iff 2 errataP1).mpr fun k _ ↦ by simp [errataP1]

private lemma errataQ1_zonesAgree : errataQ1.ZonesAgree 2 :=
  (TwoZoneTrigCoeffs.zonesAgree_iff 2 errataQ1).mpr fun k _ ↦ by simp [errataQ1]

private lemma errata_hm_eq {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ =
      2 * π * (-1 / 4) + 2 * ((3 / 4) * integCos 0 0 π ρ (-2) - integCos 2 0 π ρ (-2)) := by
  rw [prop1_case3_two_pi_of_zonesAgree 2 errataP1_zonesAgree errataQ1 (-2) hρ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [errataP1, errataQ1]; ring

private lemma errata_hm_pos_formula {ρ : ℝ} (hρ : 0 < ρ) :
    abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ =
      -(9 / 2) * π +
        (1 + ρ) * (8 * (1 + ρ) ^ 2 - 9) * π / (2 * ρ * (ρ + 2) * √(ρ * (ρ + 2))) := by
  have hρm : ρ ∈ reducedPosComponent := by rw [reducedPosComponent_def]; exact hρ
  have hρ2 : ρ + 2 ≠ 0 := by linarith
  have hsq : √(ρ * (ρ + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [errata_hm_eq (Or.inr hρm), integCos_two_zero_pi_neg_two hρ, integCos_zero_zero_pi_neg_one hρ,
    integCos_zero_zero_pi_neg_two hρ]
  field_simp [hρ.ne', hρ2, hsq]
  ring

private lemma errata_hm_lit {ρ : ℝ} (hρ : ρ ∈ reducedAnnulus 2) :
    2 * π * errataP1.bP 0 +
      ∫ θ in (0 : ℝ)..(2 * π), errataQ1.evalPlus 2 θ * (1 + ρ - cos θ) ^ (-2 : ℤ) =
      abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ := by
  rw [abelM1_eq_zoneMeanDrift_add (2 * π) 2 errataP1 errataQ1 (-2)
      (reducedAnnulus_subset_union 2 hρ),
    zoneMeanDrift_eq_two_pi_b0_of_zonesAgree errataP1_zonesAgree,
    intervalIntegral.integral_same, add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hp2 : |1 + ρ - cos θ| ^ (-2 : ℝ) = (1 + ρ - cos θ) ^ (-2 : ℤ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_neg,
      zpow_ofNat, zpow_ofNat, sq_abs]
  rw [hp2]

private lemma errata_hrefl {ρ : ℝ} (hρ : ρ ∈ reducedPosComponent) :
    abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (-2 - ρ) =
      abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ := by
  have hρ_gt : 0 < ρ := by rwa [reducedPosComponent_def, mem_Ioi] at hρ
  have hneg_m : -2 - ρ ∈ reducedNegComponent := by
    rw [reducedNegComponent_def, mem_Iio]; linarith
  rw [errata_hm_eq (Or.inl hneg_m), errata_hm_eq (Or.inr hρ), integCos_reflect_neg_two,
    integCos_reflect_neg_two]
  norm_num

/-- For `(p, q) = (2, 4)` (`ValidExponents 2 4`, `alpha 2 4 = -2` even), `m = 2`, and `θ₁ = 2π`,
both the paper's literal `(equa3)` formula with `y ^ (-2 : ℤ)` and `abelM1` agree across all of
`reducedAnnulus 2 = Iio (-2) ∪ Ioi 0` (`branchScale 2 4 1 = 1 = branchScale 2 4 (-1)`) and
attain `4` distinct simple zeros (`z₁ < z₂ < -2 < 0 < z₃ < z₄`), exceeding `Z₁(2) = 3` in
Table 1. -/
theorem errata_thm1_1_disconnected_counterexample :
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then -1 / 4 else 0, fun k ↦ if k = 0 then -1 / 4 else 0⟩
    let Q₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then 3 / 4 else if k = 2 then -1 else 0,
      fun k ↦ if k = 0 then 3 / 4 else if k = 2 then -1 else 0⟩
    ValidExponents 2 4 ∧ alpha 2 4 = -2 ∧
      branchScale 2 4 1 = 1 ∧ branchScale 2 4 (-1) = 1 ∧
      P₁.ZonesAgree 2 ∧ Q₁.ZonesAgree 2 ∧
      (∀ ρ ∈ reducedAnnulus 2,
        2 * π * P₁.bP 0 +
          ∫ θ in (0 : ℝ)..(2 * π), Q₁.evalPlus 2 θ * (1 + ρ - cos θ) ^ (-2 : ℤ) =
          abelM1 (2 * π) 2 P₁ Q₁ (-2) ρ) ∧
      ∃ z : Fin 4 → ℝ, StrictMono z ∧
        z 0 ∈ reducedNegComponent ∧ z 1 ∈ reducedNegComponent ∧
        z 2 ∈ reducedPosComponent ∧ z 3 ∈ reducedPosComponent ∧
        (∀ i, z i ∈ reducedAnnulus 2) ∧
        (∀ i, abelM1 (2 * π) 2 P₁ Q₁ (-2) (z i) = 0) ∧
        (∀ i, deriv (abelM1 (2 * π) 2 P₁ Q₁ (-2)) (z i) ≠ 0) := by
  intro P₁ Q₁
  change ValidExponents 2 4 ∧ alpha 2 4 = -2 ∧
      branchScale 2 4 1 = 1 ∧ branchScale 2 4 (-1) = 1 ∧
      errataP1.ZonesAgree 2 ∧ errataQ1.ZonesAgree 2 ∧
      (∀ ρ ∈ reducedAnnulus 2,
        2 * π * errataP1.bP 0 +
          ∫ θ in (0 : ℝ)..(2 * π), errataQ1.evalPlus 2 θ * (1 + ρ - cos θ) ^ (-2 : ℤ) =
          abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ) ∧
      ∃ z : Fin 4 → ℝ, StrictMono z ∧
        z 0 ∈ reducedNegComponent ∧ z 1 ∈ reducedNegComponent ∧
        z 2 ∈ reducedPosComponent ∧ z 3 ∈ reducedPosComponent ∧
        (∀ i, z i ∈ reducedAnnulus 2) ∧
        (∀ i, abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (z i) = 0) ∧
        (∀ i, deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (z i) ≠ 0)
  have hval : ValidExponents 2 4 := by
    rw [validExponents_iff]
    refine ⟨by decide, by decide, by decide, by decide, fun k hk heq ↦ ?_⟩
    have h3 : (((4 : ℤ) : ℝ) - 1) / (((2 : ℤ) : ℝ) - 1) = 3 := by norm_num
    rw [h3] at heq
    have hk3 : k = 3 := by exact_mod_cast heq.symm
    omega
  have hal : alpha 2 4 = -2 := by rw [alpha_apply]; norm_num
  have hbs1 : branchScale 2 4 1 = 1 := by
    rw [branchScale_apply, hal, one_zpow, one_mul,
      show |1 - ((2 : ℤ) : ℝ)| = 1 by norm_num, Real.one_rpow]
  have hbsm1 : branchScale 2 4 (-1) = 1 :=
    (branchScale_neg_of_even_sub (by decide : Even ((4 : ℤ) - 2))).trans hbs1
  let u : Fin 4 → ℝ → ℝ := Fin.cons (fun _ ↦ 1) (prop35TupleCos 2 (-2))
  let c : Fin 4 → ℝ := ![2 * π * (-1 / 4), 2 * (3 / 4), 0, 2 * (-1)]
  have hc0 : c ≠ 0 := fun h ↦ by have h3 := congrFun h 3; simp [c] at h3
  have hu3 : ∀ ρ : ℝ, u 3 ρ = integCos 2 0 π ρ (-2) := fun ρ ↦ by
    dsimp [u]
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, Fin.cons_succ, prop35TupleCos_apply]
    rfl
  have hm_span : ∀ ρ ∈ reducedPosComponent,
      abelM1 (2 * π) 2 errataP1 errataQ1 (-2) ρ = ∑ i : Fin 4, c i * u i ρ := fun ρ hρ ↦ by
    rw [errata_hm_eq (Or.inr hρ), Fin.sum_univ_four, hu3]
    simp [c, u, prop35TupleCos_apply]; ring
  have hbeta : ∀ j : ℕ, (-2 : ℝ) ≠ j := fun j h ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hW_pos : Real.HasNonvanishingWronskiansOn u reducedPosComponent :=
    prop3_5_i_cos_cons_one 2 hbeta (Or.inr rfl)
  have hW_neg : Real.HasNonvanishingWronskiansOn u reducedNegComponent :=
    prop3_5_i_cos_cons_one 2 hbeta (Or.inl rfl)
  have hIoo_sub : Ioo (0 : ℝ) 2 ⊆ reducedPosComponent := fun x hx ↦ by
    rw [reducedPosComponent_def, mem_Ioi]; exact hx.1
  have hcd2_pos : ∀ x ∈ Ioo (0 : ℝ) 2,
      ContDiffAt ℝ 2 (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) x := by
    intro x hx
    have hmem : x ∈ Ioi (0 : ℝ) := by simpa [reducedPosComponent_def] using hIoo_sub hx
    have hev : abelM1 (2 * π) 2 errataP1 errataQ1 (-2) =ᶠ[𝓝 x]
        fun y ↦ ∑ i : Fin 4, c i * u i y :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hmem)
        fun y hy ↦ hm_span y (by rwa [reducedPosComponent_def])
    have hcd : ContDiffAt ℝ 2 (fun y ↦ ∑ i : Fin 4, c i * u i y) x :=
      ContDiffAt.sum fun i _ ↦ (contDiffAt_const (c := c i)).mul
        ((hW_pos.1 i x (hIoo_sub hx)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 - 1 : ℕ)))
    exact hcd.congr_of_eventuallyEq hev
  have hcont : ContinuousOn (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (Ioo 0 2) :=
    fun x hx ↦ (hcd2_pos x hx).continuousAt.continuousWithinAt
  have hmult : ∀ Z : Finset ℝ, (↑Z : Set ℝ) ⊆ Ioo (0 : ℝ) 2 → ∀ m : ℝ → ℕ,
      (∀ x ∈ Z, ∀ j < m x, iteratedDeriv j (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) x = 0) →
      ∑ x ∈ Z, m x ≤ 3 := by
    intro Z hZ m hm
    refine (hW_pos.mono hIoo_sub).sum_zero_multiplicity_le hc0 hZ m fun x hx j hj ↦ ?_
    have hmem : x ∈ Ioi (0 : ℝ) := by simpa [reducedPosComponent_def] using hIoo_sub (hZ hx)
    have hev : (fun y ↦ ∑ i : Fin 4, c i * u i y) =ᶠ[𝓝 x]
        abelM1 (2 * π) 2 errataP1 errataQ1 (-2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hmem)
        fun y hy ↦ (hm_span y (by rwa [reducedPosComponent_def])).symm
    rw [hev.iteratedDeriv_eq j]
    exact hm x hx j hj
  have hfa : abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (1 / 12) < 0 := by
    rw [errata_hm_pos_formula (by norm_num)]
    have hsq : √((1 / 12 : ℝ) * (1 / 12 + 2)) = 5 / 12 := by
      rw [show (1 / 12 : ℝ) * (1 / 12 + 2) = (5 / 12 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hval' : -(9 / 2) * π + (1 + 1 / 12) * (8 * (1 + 1 / 12) ^ 2 - 9) * π /
        (2 * (1 / 12) * (1 / 12 + 2) * (5 / 12)) = -(397 / 250) * π := by ring
    rw [hval']
    linarith [Real.pi_pos]
  have hfb : 0 < abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (1 / 4) := by
    rw [errata_hm_pos_formula (by norm_num)]
    have hsq : √((1 / 4 : ℝ) * (1 / 4 + 2)) = 3 / 4 := by
      rw [show (1 / 4 : ℝ) * (1 / 4 + 2) = (3 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hval' : -(9 / 2) * π + (1 + 1 / 4) * (8 * (1 + 1 / 4) ^ 2 - 9) * π /
        (2 * (1 / 4) * (1 / 4 + 2) * (3 / 4)) = (37 / 54) * π := by ring
    rw [hval']
    linarith [Real.pi_pos]
  have hfc : abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (8 / 5) < 0 := by
    rw [errata_hm_pos_formula (by norm_num)]
    have hsq : √((8 / 5 : ℝ) * (8 / 5 + 2)) = 12 / 5 := by
      rw [show (8 / 5 : ℝ) * (8 / 5 + 2) = (12 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hval' : -(9 / 2) * π + (1 + 8 / 5) * (8 * (1 + 8 / 5) ^ 2 - 9) * π /
        (2 * (8 / 5) * (8 / 5 + 2) * (12 / 5)) = -(901 / 3456) * π := by ring
    rw [hval']
    linarith [Real.pi_pos]
  obtain ⟨z₃, hz3_oo, z₄, hz4_oo, hz3_eq, hz4_eq, hd3_ne, hd4_ne⟩ :=
    exists_two_simple_zeros_of_sign_change (R := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hcont hcd2_pos hfa hfb hfc hmult
  have hz3_pos : z₃ ∈ reducedPosComponent := by
    rw [reducedPosComponent_def, mem_Ioi]; linarith [hz3_oo.1]
  have hz4_pos : z₄ ∈ reducedPosComponent := by
    rw [reducedPosComponent_def, mem_Ioi]; linarith [hz4_oo.1]
  have hrefl_deriv : ∀ {ρ : ℝ}, ρ ∈ reducedPosComponent →
      deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) ρ ≠ 0 →
      deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (-2 - ρ) ≠ 0 := by
    intro ρ hρ hd_ne
    have hneg_m : -2 - ρ ∈ reducedNegComponent := by
      rw [reducedNegComponent_def, mem_Iio]
      rw [reducedPosComponent_def, mem_Ioi] at hρ; linarith
    have hd_at_neg : DifferentiableAt ℝ (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (-2 - ρ) := by
      have hmem : -2 - ρ ∈ Iio (-2 : ℝ) := by simpa [reducedNegComponent_def] using hneg_m
      have hev : abelM1 (2 * π) 2 errataP1 errataQ1 (-2) =ᶠ[𝓝 (-2 - ρ)]
          fun y ↦ ∑ i : Fin 4, c i * u i y :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hmem) fun y hy ↦ by
          have hym : y ∈ reducedNegComponent := by rwa [reducedNegComponent_def]
          dsimp only
          rw [errata_hm_eq (Or.inl hym), Fin.sum_univ_four, hu3]
          simp [c, u, prop35TupleCos_apply]; ring
      have hcd : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 4, c i * u i y) (-2 - ρ) :=
        DifferentiableAt.fun_sum fun i _ ↦
          (((hW_neg.1 i (-2 - ρ) hneg_m).of_le
            (by norm_num : (1 : WithTop ℕ∞) ≤ (4 - 1 : ℕ))).differentiableAt
              one_ne_zero).const_mul (c i)
      exact hcd.congr_of_eventuallyEq hev
    have hev_comp : (fun y ↦ abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (-2 - y)) =ᶠ[𝓝 ρ]
        abelM1 (2 * π) 2 errataP1 errataQ1 (-2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by simpa [reducedPosComponent_def] using hρ))
        fun y hy ↦ errata_hrefl (by rwa [reducedPosComponent_def])
    have hc : HasDerivAt (fun y ↦ abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (-2 - y))
        (-deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (-2 - ρ)) ρ :=
      (hd_at_neg.hasDerivAt.comp ρ
        ((hasDerivAt_const ρ (-2 : ℝ)).sub (hasDerivAt_id ρ))).congr_deriv
        (by rw [zero_sub, mul_neg_one])
    have hdeq : -deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (-2 - ρ) =
        deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) ρ :=
      hc.deriv.symm.trans hev_comp.deriv_eq
    intro h0
    rw [h0, neg_zero] at hdeq
    exact hd_ne hdeq.symm
  let z : Fin 4 → ℝ := ![-2 - z₄, -2 - z₃, z₃, z₄]
  have hz3_pos_gt : 0 < z₃ := by rwa [reducedPosComponent_def, mem_Ioi] at hz3_pos
  have hz4_pos_gt : 0 < z₄ := by rwa [reducedPosComponent_def, mem_Ioi] at hz4_pos
  have hz_mono : StrictMono z := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    have hz34 : z₃ < z₄ := hz3_oo.2.trans hz4_oo.1
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => change -2 - z₄ < -2 - z₃; linarith
    | 1 => change -2 - z₃ < z₃; linarith
    | 2 => change z₃ < z₄; exact hz34
  have hz0_neg : z 0 ∈ reducedNegComponent := by
    dsimp [z]; rw [reducedNegComponent_def, mem_Iio]; linarith
  have hz1_neg : z 1 ∈ reducedNegComponent := by
    dsimp [z]; rw [reducedNegComponent_def, mem_Iio]; linarith
  have hz_mem_ann : ∀ i : Fin 4, z i ∈ reducedAnnulus 2 := by
    have hnotodd2 : ¬ Odd (2 : ℤ) := Int.not_odd_iff_even.mpr ⟨1, rfl⟩
    have hann : reducedAnnulus 2 = reducedNegComponent ∪ reducedPosComponent := by
      rw [reducedAnnulus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : ℤ) < 2) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnotodd2)]
    intro i
    rw [hann]
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact Or.inl hz0_neg
    | 1 => exact Or.inl hz1_neg
    | 2 => exact Or.inr hz3_pos
    | 3 => exact Or.inr hz4_pos
  have hz_zero : ∀ i : Fin 4, abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (z i) = 0 := by
    intro i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      change abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (-2 - z₄) = 0
      rw [errata_hrefl hz4_pos]; exact hz4_eq
    | 1 =>
      change abelM1 (2 * π) 2 errataP1 errataQ1 (-2) (-2 - z₃) = 0
      rw [errata_hrefl hz3_pos]; exact hz3_eq
    | 2 => exact hz3_eq
    | 3 => exact hz4_eq
  have hz_deriv : ∀ i : Fin 4, deriv (abelM1 (2 * π) 2 errataP1 errataQ1 (-2)) (z i) ≠ 0 := by
    intro i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact hrefl_deriv hz4_pos hd4_ne
    | 1 => exact hrefl_deriv hz3_pos hd3_ne
    | 2 => exact hd3_ne
    | 3 => exact hd4_ne
  exact ⟨hval, hal, hbs1, hbsm1, errataP1_zonesAgree, errataQ1_zonesAgree,
    fun ρ hρ ↦ errata_hm_lit hρ, z, hz_mono, hz0_neg, hz1_neg, hz3_pos, hz4_pos,
    hz_mem_ann, hz_zero, hz_deriv⟩

/-- In Case 2 (`θ₁ = 2π`) at `(p, q) = (2, 3)` (`alpha 2 3 = -1`) and `m = 1`, there exist smooth
`2π`-periodic trigonometric polynomials with `M₁ ≡ 0` whose second-order Melnikov function `abelM2`
has `2` distinct simple zeros in the single connected component `reducedPosComponent = Ioi 0`
(`2 > 2 * 1 - 1 = 1`), refuting `Z₂(m) = 2m - 1`. -/
theorem errata_case2_two_m_zeros_witness :
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    let Qtilde₁ : TwoZoneTrigCoeffs := ⟨fun k ↦ if k = 1 then 1 else 0,
      fun k ↦ if k = 1 then 1 else 0, fun _ ↦ 0, fun _ ↦ 0⟩
    ValidExponents 2 3 ∧ alpha 2 3 = -1 ∧
      P₁.ZonesAgree 1 ∧ Qtilde₁.ZonesAgree 1 ∧
      IsQtildeOddShift 1 (2 * π) Qtilde₁ ∧
      (∀ ρ ∈ reducedAnnulus 2, abelM1 (2 * π) 1 P₁ Qtilde₁ (-1) ρ = 0) ∧
      ∃ P₂ Qtilde₂ : TwoZoneTrigCoeffs,
        P₂.ZonesAgree 1 ∧ Qtilde₂.ZonesAgree 1 ∧
        ∃ z : Fin 2 → ℝ, StrictMono z ∧
          (∀ i, z i ∈ reducedPosComponent) ∧
          (∀ i, z i ∈ reducedAnnulus 2) ∧
          (∀ i, abelM2 (2 * π) 1 P₁ P₂ Qtilde₁ Qtilde₂ (-1) (z i) = 0) ∧
          (∀ i, deriv (abelM2 (2 * π) 1 P₁ P₂ Qtilde₁ Qtilde₂ (-1)) (z i) ≠ 0) := by
  intro P₁ Qtilde₁
  have hval : ValidExponents 2 3 := by
    simpa [show (2 : ℤ) * 2 - 1 = 3 by norm_num] using
      validExponents_two_mul_sub_one (p := 2) (by omega) (by omega)
  have hal : alpha 2 3 = -1 := by
    rw [alpha_apply]
    norm_num
  have hP1_ag : P₁.ZonesAgree 1 :=
    (TwoZoneTrigCoeffs.zonesAgree_iff 1 P₁).mpr fun k _ ↦ by simp [P₁]
  have hQ1_ag : Qtilde₁.ZonesAgree 1 :=
    (TwoZoneTrigCoeffs.zonesAgree_iff 1 Qtilde₁).mpr fun k _ ↦ by simp [Qtilde₁]
  have hodd : IsQtildeOddShift 1 (2 * π) Qtilde₁ :=
    isQtildeOddShift_iff.mpr (Or.inl ⟨by linarith [Real.pi_pos], fun k _ ↦ by simp [Qtilde₁]⟩)
  have hm1_zero : ∀ ρ ∈ reducedAnnulus 2, abelM1 (2 * π) 1 P₁ Qtilde₁ (-1) ρ = 0 := by
    intro ρ hρ
    rw [prop1_case3_two_pi_of_zonesAgree 1 hP1_ag Qtilde₁ (-1) (reducedAnnulus_subset_union 2 hρ),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [P₁, Qtilde₁]
  let u : Fin 3 → ℝ → ℝ := Fin.cons (fun _ ↦ 1) (prop35TupleCos 1 (-1))
  have hbeta : ∀ j : ℕ, (-1 : ℝ) ≠ j := fun j h ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hW_pos : Real.HasNonvanishingWronskiansOn u reducedPosComponent :=
    prop3_5_i_cos_cons_one 1 hbeta (Or.inr rfl)
  have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ reducedPosComponent := fun x hx ↦ by
    rw [reducedPosComponent_def, mem_Ioi]; exact hx.1
  obtain ⟨c, δ, hδ, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := 3) (by omega) (by norm_num : (0 : ℝ) < 1) (hW_pos.mono hIoo_sub)
  obtain ⟨_, z, hz_mono, hz_oo, hz_zero, hz_deriv, _⟩ := hball c (Metric.mem_ball_self hδ)
  let P₂ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0, fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  let Qtilde₂ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 1 / 2 else if k = 1 then c 2 / 2 else 0,
    fun k ↦ if k = 0 then c 1 / 2 else if k = 1 then c 2 / 2 else 0⟩
  have hP2_ag : P₂.ZonesAgree 1 :=
    (TwoZoneTrigCoeffs.zonesAgree_iff 1 P₂).mpr fun k _ ↦ by simp [P₂]
  have hQ2_ag : Qtilde₂.ZonesAgree 1 :=
    (TwoZoneTrigCoeffs.zonesAgree_iff 1 Qtilde₂).mpr fun k _ ↦ by simp [Qtilde₂]
  have hu1 : ∀ ρ : ℝ, u 1 ρ = integCos 0 0 π ρ (-1) := fun ρ ↦ by
    dsimp [u]; rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, Fin.cons_succ,
      prop35TupleCos_apply]; rfl
  have hu2 : ∀ ρ : ℝ, u 2 ρ = integCos 1 0 π ρ (-1) := fun ρ ↦ by
    dsimp [u]; rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.cons_succ,
      prop35TupleCos_apply]; rfl
  have hm2_eq : ∀ ρ ∈ reducedPosComponent,
      abelM2 (2 * π) 1 P₁ P₂ Qtilde₁ Qtilde₂ (-1) ρ = ∑ j : Fin 3, c j * u j ρ := by
    intro ρ hρ
    rw [abelM2_eq_drift_add_signedI ⟨by positivity, le_rfl⟩ 1 P₁ P₂ hodd (-1) (Or.inr hρ),
      zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP2_ag, intervalIntegral.integral_same, add_zero]
    have hI0 : signedSecondOrderI (2 * π) 1 P₁ Qtilde₁ (-1) ρ = 0 := by
      rw [signedSecondOrderI_apply]
      have hev0 : ∀ s : ℝ, P₁.eval 1 (2 * π) s = 0 := fun s ↦ by
        rw [TwoZoneTrigCoeffs.eval_apply]
        split_ifs <;> simp [P₁, trigPoly_apply]
      simp_rw [hev0, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_zero]
    have hQ_int :
        (∫ θ in (0 : ℝ)..(2 * π), Qtilde₂.evalPlus 1 θ * |1 + ρ - cos θ| ^ (-1 : ℝ)) =
          c 1 * u 1 ρ + c 2 * u 2 ρ := by
      simp_rw [TwoZoneTrigCoeffs.evalPlus_apply]
      rw [integral_trigPoly_mul_abs_rpow 1 Qtilde₂.aP Qtilde₂.bP 0 (2 * π) (Or.inr hρ) (-1),
        Finset.sum_range_succ, Finset.sum_range_one,
        integSin_zero_two_pi, integSin_zero_two_pi,
        integCos_zero_two_pi, integCos_zero_two_pi, hu1, hu2]
      dsimp only [Qtilde₂]
      norm_num
      ring
    have hpi0 : (2 * π : ℝ) ≠ 0 := by positivity
    rw [hI0, mul_zero, add_zero, hQ_int, Fin.sum_univ_three]
    simp only [P₂, ↓reduceIte, u, Fin.cons_zero, mul_one]
    field_simp [hpi0]
    ring
  have hz_pos : ∀ i, z i ∈ reducedPosComponent := fun i ↦ hIoo_sub (hz_oo i)
  have hz_ann : ∀ i, z i ∈ reducedAnnulus 2 := fun i ↦ by
    have hnotodd2 : ¬ Odd (2 : ℤ) := Int.not_odd_iff_even.mpr ⟨1, rfl⟩
    rw [reducedAnnulus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : ℤ) < 2) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnotodd2)]
    exact Or.inr (hz_pos i)
  refine ⟨hval, hal, hP1_ag, hQ1_ag, hodd, hm1_zero, P₂, Qtilde₂, hP2_ag, hQ2_ag, z, hz_mono,
    hz_pos, hz_ann, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hm2_eq (z i) (hz_pos i)]
    exact hz_zero i
  · have hev : abelM2 (2 * π) 1 P₁ P₂ Qtilde₁ Qtilde₂ (-1) =ᶠ[𝓝 (z i)]
        fun t ↦ ∑ j : Fin 3, c j * u j t :=
      Filter.eventually_of_mem
        (isOpen_Ioi.mem_nhds (by simpa [reducedPosComponent_def] using hz_pos i))
        fun t ht ↦ hm2_eq t (by rwa [reducedPosComponent_def])
    rw [hev.deriv_eq]
    exact hz_deriv i

end DisconnectedAndCase2Errata

end Papers.arxiv_2603_25149
