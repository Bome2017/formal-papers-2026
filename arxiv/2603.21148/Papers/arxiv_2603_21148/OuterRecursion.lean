module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.GridBase
public import Papers.arxiv_2603_21148.JLBase
public import Papers.arxiv_2603_21148.MazurChain

/-!
# Outer Doubling Recursion and Claim 2 Space/Preprocessing Analysis

This module constructs the outer recursion over intermediate $\ell_{2^{i+1}}^d$ spaces
(`ANN.tex:76-86, 148-270`) and the final single Mazur-cover chain step from $\ell_{2^{L+1}}^d$ to
arbitrary $\ell_p^d$ ($p > 2$), establishing correctness, approximation, space, preprocessing-time,
and query-time bounds together with Claim `claim:Space-Analysis` (`ANN.tex:188-270`) from
`arXiv:2603.21148v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_21148.outerExp`: exponent $2^{i+1}$ at outer recursion level $i$.
* `Papers.arxiv_2603_21148.OuterSpace`, `Papers.arxiv_2603_21148.outerMeasurableSpace`,
  `Papers.arxiv_2603_21148.outerMeasure`: product sample space and probability measure for
  level $i$.
* `Papers.arxiv_2603_21148.outerApprox`, `Papers.arxiv_2603_21148.outerApprox_le`:
  approximation factor at level $i$ and upper bound $2 (80 k_{\mathrm{cov}})^i$.
* `Papers.arxiv_2603_21148.buildOuter`,
  `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_buildOuter`,
  `Papers.arxiv_2603_21148.space_buildOuter_le`,
  `Papers.arxiv_2603_21148.preprocTime_buildOuter_le`,
  `Papers.arxiv_2603_21148.queryTime_buildOuter_le`: level-$i$ concrete ANN data structure and
  its correctness and complexity bounds.
* `Papers.arxiv_2603_21148.topLevel`, `Papers.arxiv_2603_21148.buildTopLp`,
  `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_buildTopLp`,
  `Papers.arxiv_2603_21148.topLpApprox_le`,
  `Papers.arxiv_2603_21148.space_buildTopLp_le`,
  `Papers.arxiv_2603_21148.preprocTime_buildTopLp_le`,
  `Papers.arxiv_2603_21148.queryTime_buildTopLp_le`: concrete ANN data structure for arbitrary
  $p > 2$ obtained by one top Mazur-cover chain step from $2^{\mathrm{topLevel}(p) + 1}$.
* `Papers.arxiv_2603_21148.claim_Space_Analysis`: Claim `claim:Space-Analysis`
  (`ANN.tex:188-270`).

## Source correspondence

* Outer doubling recursion (`ANN.tex:76-86, 148-185`): `outerExp`, `OuterSpace`, `outerMeasure`,
  `outerApprox`, `buildOuter`, `isMeasurableRandomizedANN_buildOuter`, `queryTime_buildOuter_le`,
  `buildTopLp`
* Claim `claim:Space-Analysis` (`ANN.tex:188-270`): `space_buildOuter_le`,
  `preprocTime_buildOuter_le`, `claim_Space_Analysis`
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open Metric Finset MeasureTheory ProbabilityTheory

/-! ### 1. Outer Recursion Exponents, Sample Spaces, and Measures -/

/-- Exponent $t_i = 2^{i+1}$ at outer recursion level $i$, with level $0$ corresponding to
$\ell_2^d$ (`ANN.tex:84, 191, 208`). -/
def outerExp : ℕ → ℝ
  | 0 => 2
  | i + 1 => 2 * outerExp i

theorem outerExp_zero : outerExp 0 = 2 := by rfl

theorem outerExp_succ (i : ℕ) : outerExp (i + 1) = 2 * outerExp i := by rfl

/-- Closed form `outerExp i = 2 ^ (i + 1)`. -/
theorem outerExp_eq_pow (i : ℕ) : outerExp i = (2 : ℝ) ^ (i + 1) := by
  induction i with
  | zero => simp [outerExp_zero]
  | succ i ih => rw [outerExp_succ, ih, ← pow_succ']

/-- `outerExp i ≥ 2` for every level $i$. -/
theorem two_le_outerExp (i : ℕ) : 2 ≤ outerExp i := by
  rw [outerExp_eq_pow]
  have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (i + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le i))
  simpa using h1

/-- `outerExp i ≥ 1` for every level $i$. -/
theorem one_le_outerExp (i : ℕ) : 1 ≤ outerExp i := by linarith [two_le_outerExp i]

/-- Strict doubling `outerExp i < outerExp (i + 1)`. -/
theorem outerExp_lt_succ (i : ℕ) : outerExp i < outerExp (i + 1) := by
  rw [outerExp_succ]; linarith [two_le_outerExp i]

/-- `Fact (1 ≤ ENNReal.ofReal (outerExp i))` for every level $i$. -/
theorem fact_outerExp (i : ℕ) : Fact (1 ≤ ENNReal.ofReal (outerExp i)) :=
  fact_one_le_ofReal (one_le_outerExp i)

/-- Recursive product sample space for outer recursion level $i$ in dimension $d$ with maximum
dataset cardinality `nMax`. -/
noncomputable def OuterSpace (d nMax : ℕ) : ℕ → Type
  | 0 => Fin (jlDim nMax) → Fin d → ℝ
  | i + 1 => MazurChainSpace (GridShiftSpace d) (OuterSpace d nMax i)
      (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

/-- Measurable space structure on `OuterSpace d nMax i`. -/
@[instance_reducible] noncomputable def outerMeasurableSpace (d nMax : ℕ) :
    (i : ℕ) → MeasurableSpace (OuterSpace d nMax i)
  | 0 => inferInstanceAs (MeasurableSpace (Fin (jlDim nMax) → Fin d → ℝ))
  | i + 1 =>
      let _ : MeasurableSpace (OuterSpace d nMax i) := outerMeasurableSpace d nMax i
      inferInstanceAs (MeasurableSpace (MazurChainSpace (GridShiftSpace d) (OuterSpace d nMax i)
        (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))))

/-- Product probability measure on `OuterSpace d nMax i`. -/
noncomputable def outerMeasure (d nMax : ℕ) :
    (i : ℕ) → @Measure (OuterSpace d nMax i) (outerMeasurableSpace d nMax i)
  | 0 => jlGaussianMatrixMeasure (jlDim nMax) d
  | i + 1 =>
      let _ : MeasurableSpace (OuterSpace d nMax i) := outerMeasurableSpace d nMax i
      mazurChainMeasure (gridShiftMeasure d) (outerMeasure d nMax i)
        (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

/-- `outerMeasure d nMax i` is a probability measure for every $d \ge 1$ and level $i$. -/
theorem isProbabilityMeasure_outerMeasure {d : ℕ} (hd : 1 ≤ d) (nMax i : ℕ) :
    @IsProbabilityMeasure (OuterSpace d nMax i) (outerMeasurableSpace d nMax i)
      (outerMeasure d nMax i) := by
  induction i with
  | zero =>
      change IsProbabilityMeasure (jlGaussianMatrixMeasure (jlDim nMax) d)
      infer_instance
  | succ i ih =>
      let _ : MeasurableSpace (OuterSpace d nMax i) := outerMeasurableSpace d nMax i
      have _ : IsProbabilityMeasure (outerMeasure d nMax i) := ih
      have _ : IsProbabilityMeasure (gridShiftMeasure d) :=
        isProbabilityMeasure_gridShiftMeasure hd
      exact isProbabilityMeasure_mazurChainMeasure (gridShiftMeasure d) (outerMeasure d nMax i)
        (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

/-! ### 2. Level-$i$ Approximation Sequence and Concrete Builder -/

/-- Recursive approximation factor achieved at outer recursion level $i$ with sparse-cover
parameter $k_{\mathrm{cov}}$. -/
noncomputable def outerApprox (d kCov : ℕ) : ℕ → ℝ
  | 0 => 2
  | i + 1 => innerApproxSeq (outerExp (i + 1)) (outerExp i) (4 * (kCov : ℝ) - 2)
      (3 * (d : ℝ) ^ 2) (outerApprox d kCov i) (innerSteps (3 * (d : ℝ) ^ 2))

theorem outerApprox_zero (d kCov : ℕ) : outerApprox d kCov 0 = 2 := by rfl

theorem outerApprox_succ (d kCov i : ℕ) :
    outerApprox d kCov (i + 1) =
      innerApproxSeq (outerExp (i + 1)) (outerExp i) (4 * (kCov : ℝ) - 2)
        (3 * (d : ℝ) ^ 2) (outerApprox d kCov i) (innerSteps (3 * (d : ℝ) ^ 2)) := by rfl

/-- `outerApprox d kCov i ≥ 1` for every $d \ge 1$, $k_{\mathrm{cov}} \ge 1$, and level $i$. -/
theorem outerApprox_ge_one {d kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) (i : ℕ) :
    1 ≤ outerApprox d kCov i := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  induction i with
  | zero => rw [outerApprox_zero]; norm_num
  | succ i ih =>
      rw [outerApprox_succ]
      exact innerApproxSeq_ge_one (one_le_outerExp i) (outerExp_lt_succ i)
        (by linarith) (by nlinarith) ih _

/-- Inductive approximation bound `outerApprox d kCov i ≤ 2 * (80 * kCov) ^ i`. -/
theorem outerApprox_le {d kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) (i : ℕ) :
    outerApprox d kCov i ≤ 2 * (80 * (kCov : ℝ)) ^ i := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  induction i with
  | zero => rw [outerApprox_zero, pow_zero, mul_one]
  | succ i ih =>
      rw [outerApprox_succ]
      have hstep := innerApproxSeq_innerSteps_le (one_le_outerExp i) (outerExp_lt_succ i)
        (by rw [outerExp_succ]) (by linarith : (2 : ℝ) ≤ 4 * (kCov : ℝ) - 2)
        (by nlinarith : (2 : ℝ) ≤ 3 * (d : ℝ) ^ 2) (outerApprox_ge_one hd hkCov i)
      calc outerApprox d kCov (i + 1)
            ≤ 20 * (4 * (kCov : ℝ) - 2) * outerApprox d kCov i := by
                rw [outerApprox_succ]; exact hstep
        _ ≤ 80 * (kCov : ℝ) * outerApprox d kCov i := by
              have h1 := outerApprox_ge_one hd hkCov i
              nlinarith
        _ ≤ 80 * (kCov : ℝ) * (2 * (80 * (kCov : ℝ)) ^ i) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 * (80 * (kCov : ℝ)) ^ (i + 1) := by rw [pow_succ']; ring

/-- Concrete `ConcreteANN d` builder at outer recursion level $i$ for a nonempty dataset
$Y \subset \ell_{2^{i+1}}^d$ with $|Y| \le n_{\max}$. -/
noncomputable def buildOuter {d nMax kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov)
    {r : ℝ} (hr : 0 < r) :
    (i : ℕ) → (Y : Finset (LpSpace (outerExp i) d)) → Y.Nonempty → Y.card ≤ nMax →
      OuterSpace d nMax i → ConcreteANN d
  | 0, Y, hY, hle, ω => buildJLANN Y hY (jlDim_mono hY.card_pos hle) r ω
  | i + 1, Y, hY, hle, ω =>
      let _ : Fact (1 ≤ ENNReal.ofReal (outerExp (i + 1))) := fact_outerExp (i + 1)
      have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
      buildMazurChain (one_le_outerExp i) (outerExp_lt_succ i) kCov hkCov
        hc₀ (outerApprox_ge_one hd hkCov i) hr Y hY
        (buildGridANN Y hY r)
        (fun Z hZ hZle ↦ buildOuter hd hkCov hr i Z hZ (hZle.trans hle))
        ω

/-- Correctness of `buildOuter` at every level $i$: measurable randomized
`(outerApprox d kCov i, r)`-ANN with success probability at least $2/3$. -/
theorem isMeasurableRandomizedANN_buildOuter {d nMax kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov)
    {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) (Y : Finset (LpSpace (outerExp i) d)) (hY : Y.Nonempty) (hle : Y.card ≤ nMax),
      let _ : MeasurableSpace (OuterSpace d nMax i) := outerMeasurableSpace d nMax i
      let _ : Fact (1 ≤ ENNReal.ofReal (outerExp i)) := fact_outerExp i
      IsMeasurableRandomizedANN (outerMeasure d nMax i) Y (outerApprox d kCov i) r
        (buildOuter hd hkCov hr i Y hY hle) := by
  intro i
  induction i with
  | zero =>
      intro Y hY hle
      exact isMeasurableRandomizedANN_buildJLANN hd Y hY (jlDim_mono hY.card_pos hle) hr
  | succ i ih =>
      intro Y hY hle
      let _ : MeasurableSpace (OuterSpace d nMax i) := outerMeasurableSpace d nMax i
      have _ : IsProbabilityMeasure (outerMeasure d nMax i) :=
        isProbabilityMeasure_outerMeasure hd nMax i
      have _ : IsProbabilityMeasure (gridShiftMeasure d) :=
        isProbabilityMeasure_gridShiftMeasure hd
      have _ : Fact (1 ≤ ENNReal.ofReal (outerExp i)) := fact_outerExp i
      have _ : Fact (1 ≤ ENNReal.ofReal (outerExp (i + 1))) := fact_outerExp (i + 1)
      have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
      exact isMeasurableRandomizedANN_buildMazurChain (one_le_outerExp i) (outerExp_lt_succ i)
        kCov hkCov hc₀ (outerApprox_ge_one hd hkCov i) hr Y hY
        (buildGridANN Y hY r)
        (isMeasurableRandomizedANN_buildGridANN (one_le_outerExp (i + 1)) hd Y hY hr)
        (fun Z hZ hZle ↦ buildOuter hd hkCov hr i Z hZ (hZle.trans hle))
        (fun Z hZ hZle ↦ ih Z hZ (hZle.trans hle))

/-! ### 3. Inductive Space, Preprocessing-Time, and Query-Time Bounds -/

/-- Per-level multiplicative overhead factor in the space and preprocessing-time recurrence. -/
noncomputable def outerSpaceFactor (d kCov : ℕ) : ℝ :=
  10 * ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
    (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ)

theorem outerSpaceFactor_def (d kCov : ℕ) :
    outerSpaceFactor d kCov =
      10 * ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
        (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ) := by rfl

/-- `outerSpaceFactor d kCov ≥ 10` whenever `1 ≤ kCov`. -/
theorem ten_le_outerSpaceFactor (d : ℕ) {kCov : ℕ} (hkCov : 1 ≤ kCov) :
    10 ≤ outerSpaceFactor d kCov := by
  rw [outerSpaceFactor_def]
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  have hm1 : (1 : ℝ) ≤ (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) :=
    Nat.one_le_cast.mpr (one_le_innerReps _)
  have hs1 : (1 : ℝ) ≤ (innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (innerSteps (3 * (d : ℝ) ^ 2) : ℝ) := Nat.cast_nonneg _
    linarith
  have hprod : (1 : ℝ) ≤ ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
      (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs1 hm1) hk1
  linarith

/-- Per-level multiplicative overhead factor in the query-time recurrence. -/
noncomputable def outerQueryFactor (d : ℕ) : ℕ :=
  4 * (innerSteps (3 * (d : ℝ) ^ 2) + 1) * innerReps (innerSteps (3 * (d : ℝ) ^ 2))

theorem outerQueryFactor_def (d : ℕ) :
    outerQueryFactor d =
      4 * (innerSteps (3 * (d : ℝ) ^ 2) + 1) * innerReps (innerSteps (3 * (d : ℝ) ^ 2)) := by rfl

/-- `outerQueryFactor d ≥ 4`. -/
theorem four_le_outerQueryFactor (d : ℕ) : 4 ≤ outerQueryFactor d := by
  rw [outerQueryFactor_def]
  have hm1 : 1 ≤ innerReps (innerSteps (3 * (d : ℝ) ^ 2)) := one_le_innerReps _
  have hs1 : 1 ≤ innerSteps (3 * (d : ℝ) ^ 2) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  nlinarith

private theorem nat_log_add_one_le {m : ℕ} (hm : 1 ≤ m) : Nat.log 2 m + 1 ≤ m := by
  have h1 : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem space_mazurChain_step_bound {d kCov m : ℕ} {A α : ℝ}
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) (hm : 1 ≤ m)
    (hA : (jlSpaceConst : ℝ) * (d : ℝ) ≤ A) (hα : (jlSpaceExp : ℝ) ≤ α) :
    let kInner := innerSteps (3 * (d : ℝ) ^ 2)
    let mRep := innerReps kInner
    (2 * (d : ℝ) + (mRep : ℝ) * ((2 * d * m + 2 * d : ℕ) : ℝ)) +
      (kInner : ℝ) *
        ((m : ℝ) * ((d : ℝ) + 1) +
         2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (2 * (d : ℝ) + 1) +
         2 * (kCov : ℝ) * (mRep : ℝ) * A * (m : ℝ) ^ (α + 1 / (kCov : ℝ))) ≤
      outerSpaceFactor d kCov * A * (m : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
  dsimp only
  set kInner := innerSteps (3 * (d : ℝ) ^ 2); set mRep := innerReps kInner
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmRep1 : (1 : ℝ) ≤ (mRep : ℝ) := Nat.one_le_cast.mpr (one_le_innerReps _)
  have hki0 : (0 : ℝ) ≤ (kInner : ℝ) := Nat.cast_nonneg _
  have hjl_ge : (10 : ℝ) * (d : ℝ) ≤ A := by
    have hconst : (10 : ℝ) ≤ (jlSpaceConst : ℝ) := by
      rw [jlSpaceConst_def]; norm_num
    nlinarith
  have hA0 : 0 ≤ A := by linarith
  have hα_ge : (3 : ℝ) ≤ α := by
    have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
    linarith
  have hm_pow_ge1 : (m : ℝ) ≤ (m : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (α + 1 / (kCov : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hm1
            (by have hk0 : (0 : ℝ) ≤ 1 / (kCov : ℝ) := by positivity
                linarith)
  have hm_pow_cov : (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) ≤ (m : ℝ) ^ (α + 1 / (kCov : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  set P : ℝ := (m : ℝ) ^ (α + 1 / (kCov : ℝ))
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have h1 : 2 * (d : ℝ) + (mRep : ℝ) * ((2 * d * m + 2 * d : ℕ) : ℝ) ≤ 6 * (mRep : ℝ) * A * P := by
    push_cast
    have hdm : (d : ℝ) * (m : ℝ) ≤ A * P :=
      mul_le_mul (by linarith) hm_pow_ge1 (by linarith) hA0
    have hd_le_dm : (d : ℝ) ≤ (d : ℝ) * (m : ℝ) := le_mul_of_one_le_right (by linarith) hm1
    have hstep1 : 2 * (d : ℝ) + (mRep : ℝ) * (2 * (d : ℝ) * (m : ℝ) + 2 * (d : ℝ)) ≤
        6 * (mRep : ℝ) * ((d : ℝ) * (m : ℝ)) := by nlinarith
    exact hstep1.trans (by nlinarith)
  have h2 : (m : ℝ) * ((d : ℝ) + 1) ≤ 2 * A * P := by
    have hdm : (d : ℝ) * (m : ℝ) ≤ A * P :=
      mul_le_mul (by linarith) hm_pow_ge1 (by linarith) hA0
    nlinarith
  have h3 : 2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (2 * (d : ℝ) + 1) ≤
      6 * (kCov : ℝ) * A * P := by
    have hdp : (2 * (d : ℝ) + 1) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) ≤ 3 * A * P := by
      have h2d : 2 * (d : ℝ) + 1 ≤ 3 * A := by linarith
      exact (mul_le_mul h2d hm_pow_cov (Real.rpow_nonneg (by linarith) _) (by linarith)).trans_eq
        (by ring)
    nlinarith
  have hlayer :
      (m : ℝ) * ((d : ℝ) + 1) +
        2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (2 * (d : ℝ) + 1) +
        2 * (kCov : ℝ) * (mRep : ℝ) * A * P ≤
      10 * (mRep : ℝ) * (kCov : ℝ) * A * P := by
    have hAP0 : 0 ≤ A * P := mul_nonneg hA0 hP0
    have hmk : (1 : ℝ) ≤ (mRep : ℝ) * (kCov : ℝ) := one_le_mul_of_one_le_of_one_le hmRep1 hk1
    have h2' : 2 * A * P ≤ 2 * (mRep : ℝ) * (kCov : ℝ) * A * P := by
      calc 2 * A * P = 2 * 1 * (A * P) := by ring
        _ ≤ 2 * ((mRep : ℝ) * (kCov : ℝ)) * (A * P) := by nlinarith
        _ = 2 * (mRep : ℝ) * (kCov : ℝ) * A * P := by ring
    have h3' : 6 * (kCov : ℝ) * A * P ≤ 6 * (mRep : ℝ) * (kCov : ℝ) * A * P := by
      have hkAP : 0 ≤ (kCov : ℝ) * (A * P) := mul_nonneg (by linarith) hAP0
      calc 6 * (kCov : ℝ) * A * P = 6 * 1 * ((kCov : ℝ) * (A * P)) := by ring
        _ ≤ 6 * (mRep : ℝ) * ((kCov : ℝ) * (A * P)) := by nlinarith
        _ = 6 * (mRep : ℝ) * (kCov : ℝ) * A * P := by ring
    linarith
  have htotal :
      6 * (mRep : ℝ) * A * P + (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * A * P) ≤
      outerSpaceFactor d kCov * A * P := by
    rw [outerSpaceFactor_def]
    have hAP0 : 0 ≤ A * P := mul_nonneg hA0 hP0
    have hmAP : 0 ≤ (mRep : ℝ) * (A * P) := mul_nonneg (by linarith) hAP0
    have h6 : 6 * (mRep : ℝ) * A * P ≤ 10 * (mRep : ℝ) * (kCov : ℝ) * A * P := by
      calc 6 * (mRep : ℝ) * A * P = 6 * 1 * ((mRep : ℝ) * (A * P)) := by ring
        _ ≤ 10 * (kCov : ℝ) * ((mRep : ℝ) * (A * P)) := by nlinarith
        _ = 10 * (mRep : ℝ) * (kCov : ℝ) * A * P := by ring
    calc 6 * (mRep : ℝ) * A * P + (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * A * P)
          ≤ 10 * (mRep : ℝ) * (kCov : ℝ) * A * P +
            (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * A * P) := by linarith
      _ = 10 * ((kInner : ℝ) + 1) * (mRep : ℝ) * (kCov : ℝ) * A * P := by ring
  have hk_mul := mul_le_mul_of_nonneg_left hlayer hki0
  linarith

private theorem preproc_mazurChain_step_bound {d kCov m : ℕ} {B α : ℝ}
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) (hm : 1 ≤ m)
    (hB : (jlSpaceConst : ℝ) * (d : ℝ) ≤ B) (hα : (jlSpaceExp : ℝ) ≤ α) :
    let kInner := innerSteps (3 * (d : ℝ) ^ 2)
    let mRep := innerReps kInner
    (mRep : ℝ) * ((m * d * (Nat.log 2 m + 3) + d : ℕ) : ℝ) +
      (kInner : ℝ) *
        ((kCov : ℝ) * (m : ℝ) ^ 3 * ((d : ℝ) + 1) +
         (m : ℝ) * (d : ℝ) * ((Nat.log 2 m : ℝ) + 2) +
         2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (d : ℝ) +
         2 * (kCov : ℝ) * (mRep : ℝ) * B * (m : ℝ) ^ (α + 1 / (kCov : ℝ))) ≤
      outerSpaceFactor d kCov * B * (m : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
  dsimp only
  set kInner := innerSteps (3 * (d : ℝ) ^ 2); set mRep := innerReps kInner
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmRep1 : (1 : ℝ) ≤ (mRep : ℝ) := Nat.one_le_cast.mpr (one_le_innerReps _)
  have hki0 : (0 : ℝ) ≤ (kInner : ℝ) := Nat.cast_nonneg _
  have hlog_le : (Nat.log 2 m : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast nat_log_add_one_le hm
  have hjl_ge : (10 : ℝ) * (d : ℝ) ≤ B := by
    have hconst : (10 : ℝ) ≤ (jlSpaceConst : ℝ) := by rw [jlSpaceConst_def]; norm_num
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hα_ge : (3 : ℝ) ≤ α := by
    have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
    linarith
  set P : ℝ := (m : ℝ) ^ (α + 1 / (kCov : ℝ))
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have hm3_le : (m : ℝ) ^ 3 ≤ P := by
    calc (m : ℝ) ^ 3 = (m : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      _ ≤ P := Real.rpow_le_rpow_of_exponent_le hm1
          (by have hk0 : (0 : ℝ) ≤ 1 / (kCov : ℝ) := by positivity
              linarith)
  have hm2_le : (m : ℝ) ^ 2 ≤ P := by
    have : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
    exact this.trans hm3_le
  have hm_cov_le : (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hBP0 : 0 ≤ B * P := mul_nonneg hB0 hP0
  have h1 : (mRep : ℝ) * ((m * d * (Nat.log 2 m + 3) + d : ℕ) : ℝ) ≤ 5 * (mRep : ℝ) * B * P := by
    push_cast
    have hlog3 : (Nat.log 2 m : ℝ) + 3 ≤ 3 * (m : ℝ) := by linarith
    have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hd_le_m2 : (d : ℝ) ≤ (d : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) hm2_ge1
    have hinner : (m : ℝ) * (d : ℝ) * ((Nat.log 2 m : ℝ) + 3) + (d : ℝ) ≤
        4 * (d : ℝ) * (m : ℝ) ^ 2 := by nlinarith
    have hdm2 : (d : ℝ) * (m : ℝ) ^ 2 ≤ B * P :=
      mul_le_mul (by linarith) hm2_le (by positivity) hB0
    nlinarith
  have h2 : (kCov : ℝ) * (m : ℝ) ^ 3 * ((d : ℝ) + 1) ≤ 2 * (kCov : ℝ) * B * P := by
    have hdm3 : ((d : ℝ) + 1) * (m : ℝ) ^ 3 ≤ 2 * B * P :=
      (mul_le_mul (by linarith : (d : ℝ) + 1 ≤ 2 * B) hm3_le (by positivity) (by linarith)).trans_eq
        (by ring)
    nlinarith
  have h3 : (m : ℝ) * (d : ℝ) * ((Nat.log 2 m : ℝ) + 2) ≤ 2 * B * P := by
    have hlog2 : (Nat.log 2 m : ℝ) + 2 ≤ 2 * (m : ℝ) := by linarith
    have hdm2 : (d : ℝ) * (m : ℝ) ^ 2 ≤ B * P :=
      mul_le_mul (by linarith) hm2_le (by positivity) hB0
    nlinarith
  have h4 : 2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (d : ℝ) ≤ 2 * (kCov : ℝ) * B * P := by
    have hdmc : (d : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) ≤ B * P :=
      mul_le_mul (by linarith) hm_cov_le (Real.rpow_nonneg (by linarith) _) hB0
    nlinarith
  have hlayer :
      (kCov : ℝ) * (m : ℝ) ^ 3 * ((d : ℝ) + 1) +
        (m : ℝ) * (d : ℝ) * ((Nat.log 2 m : ℝ) + 2) +
        2 * (kCov : ℝ) * (m : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (d : ℝ) +
        2 * (kCov : ℝ) * (mRep : ℝ) * B * P ≤
      10 * (mRep : ℝ) * (kCov : ℝ) * B * P := by
    have hmk : (1 : ℝ) ≤ (mRep : ℝ) * (kCov : ℝ) := one_le_mul_of_one_le_of_one_le hmRep1 hk1
    have hkBP : 0 ≤ (kCov : ℝ) * (B * P) := mul_nonneg (by linarith) hBP0
    have h2' : 2 * (kCov : ℝ) * B * P ≤ 2 * (mRep : ℝ) * (kCov : ℝ) * B * P := by
      calc 2 * (kCov : ℝ) * B * P = 2 * 1 * ((kCov : ℝ) * (B * P)) := by ring
        _ ≤ 2 * (mRep : ℝ) * ((kCov : ℝ) * (B * P)) := by nlinarith
        _ = 2 * (mRep : ℝ) * (kCov : ℝ) * B * P := by ring
    have h3' : 2 * B * P ≤ 2 * (mRep : ℝ) * (kCov : ℝ) * B * P := by
      calc 2 * B * P = 2 * 1 * (B * P) := by ring
        _ ≤ 2 * ((mRep : ℝ) * (kCov : ℝ)) * (B * P) := by nlinarith
        _ = 2 * (mRep : ℝ) * (kCov : ℝ) * B * P := by ring
    linarith
  have htotal :
      5 * (mRep : ℝ) * B * P + (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * B * P) ≤
      outerSpaceFactor d kCov * B * P := by
    rw [outerSpaceFactor_def]
    have hmBP : 0 ≤ (mRep : ℝ) * (B * P) := mul_nonneg (by linarith) hBP0
    have h5 : 5 * (mRep : ℝ) * B * P ≤ 10 * (mRep : ℝ) * (kCov : ℝ) * B * P := by
      calc 5 * (mRep : ℝ) * B * P = 5 * 1 * ((mRep : ℝ) * (B * P)) := by ring
        _ ≤ 10 * (kCov : ℝ) * ((mRep : ℝ) * (B * P)) := by nlinarith
        _ = 10 * (mRep : ℝ) * (kCov : ℝ) * B * P := by ring
    calc 5 * (mRep : ℝ) * B * P + (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * B * P)
          ≤ 10 * (mRep : ℝ) * (kCov : ℝ) * B * P +
            (kInner : ℝ) * (10 * (mRep : ℝ) * (kCov : ℝ) * B * P) := by linarith
      _ = 10 * ((kInner : ℝ) + 1) * (mRep : ℝ) * (kCov : ℝ) * B * P := by ring
  have hk_mul := mul_le_mul_of_nonneg_left hlayer hki0
  linarith

private theorem query_mazurChain_step_bound {d m nMax T : ℕ}
    (hd : 1 ≤ d) (hle : m ≤ nMax)
    (hT : jlQueryConst * (d * (Nat.log 2 nMax + 1) + (Nat.log 2 nMax + 1) ^ 2) ≤ T) :
    let kInner := innerSteps (3 * (d : ℝ) ^ 2)
    let mRep := innerReps kInner
    mRep * (d * (Nat.log 2 m + 3) + d + 1) +
      kInner * (d * (Nat.log 2 m + 2) + 2 * d + mRep * (T + d + 1)) ≤
      outerQueryFactor d * T := by
  dsimp only
  set kInner := innerSteps (3 * (d : ℝ) ^ 2); set mRep := innerReps kInner
  have hmRep1 : 1 ≤ mRep := one_le_innerReps _
  have hlog : Nat.log 2 m ≤ Nat.log 2 nMax := Nat.log_mono_right hle
  have hL : 1 ≤ Nat.log 2 nMax + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hT_ge_dL : 4 * (d * (Nat.log 2 nMax + 1)) ≤ T := by
    have hq : 4 ≤ jlQueryConst := by rw [jlQueryConst_def]; norm_num
    have h1 : 4 * (d * (Nat.log 2 nMax + 1)) ≤
        jlQueryConst * (d * (Nat.log 2 nMax + 1) + (Nat.log 2 nMax + 1) ^ 2) :=
      Nat.mul_le_mul hq (Nat.le_add_right _ _)
    exact h1.trans hT
  have hd1_le : d + 1 ≤ T := by nlinarith
  have hinit_le : d * (Nat.log 2 m + 3) + d + 1 ≤ 4 * T := by
    have h1 : d * (Nat.log 2 m + 3) ≤ 3 * (d * (Nat.log 2 nMax + 1)) := by nlinarith
    omega
  have hmid_le : d * (Nat.log 2 m + 2) + 2 * d ≤ T := by
    have h1 : d * (Nat.log 2 m + 2) + 2 * d ≤ 4 * (d * (Nat.log 2 nMax + 1)) := by nlinarith
    omega
  have hterm1 : mRep * (d * (Nat.log 2 m + 3) + d + 1) ≤ 4 * mRep * T := by
    calc mRep * (d * (Nat.log 2 m + 3) + d + 1)
          ≤ mRep * (4 * T) := Nat.mul_le_mul_left mRep hinit_le
      _ = 4 * mRep * T := by ring
  have hterm2 : d * (Nat.log 2 m + 2) + 2 * d + mRep * (T + d + 1) ≤ 4 * mRep * T := by
    have h1 : mRep * (T + d + 1) ≤ mRep * (2 * T) := Nat.mul_le_mul_left mRep (by omega)
    have h2 : T ≤ mRep * T := Nat.le_mul_of_pos_left T hmRep1
    calc d * (Nat.log 2 m + 2) + 2 * d + mRep * (T + d + 1)
          ≤ T + mRep * (2 * T) := Nat.add_le_add hmid_le h1
      _ ≤ mRep * T + mRep * (2 * T) := Nat.add_le_add_right h2 _
      _ = 3 * mRep * T := by ring
      _ ≤ 4 * mRep * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_right mRep (by norm_num))
  rw [outerQueryFactor_def]
  calc mRep * (d * (Nat.log 2 m + 3) + d + 1) +
        kInner * (d * (Nat.log 2 m + 2) + 2 * d + mRep * (T + d + 1))
        ≤ 4 * mRep * T + kInner * (4 * mRep * T) :=
          Nat.add_le_add hterm1 (Nat.mul_le_mul_left kInner hterm2)
    _ = 4 * (kInner + 1) * mRep * T := by ring

/-- Inductive space bound for `buildOuter` at level $i$: at most
`outerSpaceFactor d kCov ^ i * (jlSpaceConst * d) * |Y| ^ (jlSpaceExp + i / kCov)`. -/
theorem space_buildOuter_le {d nMax kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov)
    {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) (Y : Finset (LpSpace (outerExp i) d)) (hY : Y.Nonempty) (hle : Y.card ≤ nMax)
      (ω : OuterSpace d nMax i),
      ((buildOuter hd hkCov hr i Y hY hle ω).space : ℝ) ≤
        outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ)) *
          (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + (i : ℝ) / (kCov : ℝ)) := by
  intro i
  induction i with
  | zero =>
      intro Y hY hle ω
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero, Real.rpow_natCast]
      have hjl := space_buildJLANN_le hd Y hY (jlDim_mono hY.card_pos hle) r ω
      exact_mod_cast hjl
  | succ i ih =>
      intro Y hY hle ω
      have _ : Fact (1 ≤ ENNReal.ofReal (outerExp (i + 1))) := fact_outerExp (i + 1)
      have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
      have hF_ge1 : (1 : ℝ) ≤ outerSpaceFactor d kCov := by
        linarith [ten_le_outerSpaceFactor d hkCov]
      have hF_pow_ge1 : (1 : ℝ) ≤ outerSpaceFactor d kCov ^ i := one_le_pow₀ hF_ge1
      set A : ℝ := outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ))
      set α : ℝ := (jlSpaceExp : ℝ) + (i : ℝ) / (kCov : ℝ)
      have hA_ge : (jlSpaceConst : ℝ) * (d : ℝ) ≤ A :=
        le_mul_of_one_le_left (by positivity) hF_pow_ge1
      have hα_ge : (jlSpaceExp : ℝ) ≤ α := by
        dsimp [α]; linarith [show (0 : ℝ) ≤ (i : ℝ) / (kCov : ℝ) by positivity]
      have hα1 : 1 ≤ α := by
        have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
        linarith
      have hchain := space_buildMazurChain_le (one_le_outerExp i) (outerExp_lt_succ i) kCov hkCov
        hc₀ (outerApprox_ge_one hd hkCov i) hr Y hY (buildGridANN Y hY r)
        (fun Z hZ hZle ↦ buildOuter hd hkCov hr i Z hZ (hZle.trans hle))
        (2 * d * Y.card + 2 * d) (fun s ↦ space_buildGridANN_le Y hY r s)
        (by positivity : 0 ≤ A) hα1 (fun Z hZ hZle ω' ↦ ih Z hZ (hZle.trans hle) ω') ω
      have hstep := space_mazurChain_step_bound hd hkCov hY.card_pos hA_ge hα_ge
      have hexp : α + 1 / (kCov : ℝ) = (jlSpaceExp : ℝ) + ((i + 1 : ℕ) : ℝ) / (kCov : ℝ) := by
        dsimp [α]; push_cast; ring
      have hcoeff : outerSpaceFactor d kCov * A =
          outerSpaceFactor d kCov ^ (i + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) := by
        dsimp [A]; rw [pow_succ']; ring
      exact (hchain.trans hstep).trans_eq (by rw [hexp, hcoeff])

/-- Inductive preprocessing-time bound for `buildOuter` at level $i$: at most
`outerSpaceFactor d kCov ^ i * (jlSpaceConst * d) * |Y| ^ (jlSpaceExp + i / kCov)`. -/
theorem preprocTime_buildOuter_le {d nMax kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov)
    {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) (Y : Finset (LpSpace (outerExp i) d)) (hY : Y.Nonempty) (hle : Y.card ≤ nMax)
      (ω : OuterSpace d nMax i),
      ((buildOuter hd hkCov hr i Y hY hle ω).preprocTime : ℝ) ≤
        outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ)) *
          (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + (i : ℝ) / (kCov : ℝ)) := by
  intro i
  induction i with
  | zero =>
      intro Y hY hle ω
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero, Real.rpow_natCast]
      have hjl := preprocTime_buildJLANN_le hd Y hY (jlDim_mono hY.card_pos hle) r ω
      exact_mod_cast hjl
  | succ i ih =>
      intro Y hY hle ω
      have _ : Fact (1 ≤ ENNReal.ofReal (outerExp (i + 1))) := fact_outerExp (i + 1)
      have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
      have hF_ge1 : (1 : ℝ) ≤ outerSpaceFactor d kCov := by
        linarith [ten_le_outerSpaceFactor d hkCov]
      have hF_pow_ge1 : (1 : ℝ) ≤ outerSpaceFactor d kCov ^ i := one_le_pow₀ hF_ge1
      set B : ℝ := outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ))
      set α : ℝ := (jlSpaceExp : ℝ) + (i : ℝ) / (kCov : ℝ)
      have hB_ge : (jlSpaceConst : ℝ) * (d : ℝ) ≤ B :=
        le_mul_of_one_le_left (by positivity) hF_pow_ge1
      have hα_ge : (jlSpaceExp : ℝ) ≤ α := by
        dsimp [α]; linarith [show (0 : ℝ) ≤ (i : ℝ) / (kCov : ℝ) by positivity]
      have hα1 : 1 ≤ α := by
        have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
        linarith
      have hchain := preprocTime_buildMazurChain_le (one_le_outerExp i) (outerExp_lt_succ i)
        kCov hkCov hc₀ (outerApprox_ge_one hd hkCov i) hr Y hY (buildGridANN Y hY r)
        (fun Z hZ hZle ↦ buildOuter hd hkCov hr i Z hZ (hZle.trans hle))
        (Y.card * d * (Nat.log 2 Y.card + 3) + d) (fun s ↦ preprocTime_buildGridANN_le Y hY r s)
        (by positivity : 0 ≤ B) hα1 (fun Z hZ hZle ω' ↦ ih Z hZ (hZle.trans hle) ω') ω
      have hstep := preproc_mazurChain_step_bound hd hkCov hY.card_pos hB_ge hα_ge
      have hexp : α + 1 / (kCov : ℝ) = (jlSpaceExp : ℝ) + ((i + 1 : ℕ) : ℝ) / (kCov : ℝ) := by
        dsimp [α]; push_cast; ring
      have hcoeff : outerSpaceFactor d kCov * B =
          outerSpaceFactor d kCov ^ (i + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) := by
        dsimp [B]; rw [pow_succ']; ring
      exact (hchain.trans hstep).trans_eq (by rw [hexp, hcoeff])

/-- Inductive query-time bound for `buildOuter` at level $i$: at most
`outerQueryFactor d ^ i * jlQueryConst * (d * (Nat.log 2 nMax + 1) + (Nat.log 2 nMax + 1) ^ 2)`.
-/
theorem queryTime_buildOuter_le {d nMax kCov : ℕ} (hd : 1 ≤ d) (hkCov : 1 ≤ kCov)
    {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) (Y : Finset (LpSpace (outerExp i) d)) (hY : Y.Nonempty) (hle : Y.card ≤ nMax)
      (ω : OuterSpace d nMax i),
      (buildOuter hd hkCov hr i Y hY hle ω).queryTime ≤
        outerQueryFactor d ^ i *
          (jlQueryConst * (d * (Nat.log 2 nMax + 1) + (Nat.log 2 nMax + 1) ^ 2)) := by
  intro i
  induction i with
  | zero =>
      intro Y hY hle ω
      rw [pow_zero, one_mul]
      have hjl := queryTime_buildJLANN_le hd Y hY (jlDim_mono hY.card_pos hle) r ω
      have hlog : Nat.log 2 Y.card ≤ Nat.log 2 nMax := Nat.log_mono_right hle
      have hlog1 : Nat.log 2 Y.card + 1 ≤ Nat.log 2 nMax + 1 := Nat.add_le_add_right hlog 1
      exact hjl.trans (Nat.mul_le_mul_left jlQueryConst
        (Nat.add_le_add (Nat.mul_le_mul_left d hlog1) (Nat.pow_le_pow_left hlog1 2)))
  | succ i ih =>
      intro Y hY hle ω
      have _ : Fact (1 ≤ ENNReal.ofReal (outerExp (i + 1))) := fact_outerExp (i + 1)
      have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
      set Q₀ := jlQueryConst * (d * (Nat.log 2 nMax + 1) + (Nat.log 2 nMax + 1) ^ 2)
      have hF_pow_ge1 : 1 ≤ outerQueryFactor d ^ i :=
        Nat.one_le_pow i _ (by linarith [four_le_outerQueryFactor d])
      have hchain := queryTime_buildMazurChain_le (one_le_outerExp i) (outerExp_lt_succ i)
        kCov hkCov hc₀ (outerApprox_ge_one hd hkCov i) hr Y hY (buildGridANN Y hY r)
        (fun Z hZ hZle ↦ buildOuter hd hkCov hr i Z hZ (hZle.trans hle))
        (d * (Nat.log 2 Y.card + 3)) (outerQueryFactor d ^ i * Q₀)
        (fun s ↦ queryTime_buildGridANN_le Y hY r s)
        (fun Z hZ hZle ω' ↦ ih Z hZ (hZle.trans hle) ω') ω
      have hstep := query_mazurChain_step_bound hd hle (Nat.le_mul_of_pos_left Q₀ hF_pow_ge1)
      calc (buildOuter hd hkCov hr (i + 1) Y hY hle ω).queryTime
            ≤ outerQueryFactor d * (outerQueryFactor d ^ i * Q₀) := hchain.trans hstep
        _ = outerQueryFactor d ^ (i + 1) * Q₀ := by rw [pow_succ']; ring

/-! ### 4. Top-Level Step for Arbitrary $p > 2$ -/

/-- Outer recursion depth $L = \lceil \log_2 p \rceil - 2$ below an arbitrary exponent $p > 2$,
satisfying $2^{L + 1} < p \le 2^{L + 2}$ and $L + 1 \le \log_2 p$. -/
noncomputable def topLevel (p : ℝ) : ℕ := Nat.ceil (Real.logb 2 p) - 2

theorem topLevel_def (p : ℝ) : topLevel p = Nat.ceil (Real.logb 2 p) - 2 := by rfl

/-- For every $p > 2$, `outerExp (topLevel p) < p`, `p ≤ 2 * outerExp (topLevel p)`, and
`(topLevel p : ℝ) + 1 ≤ Real.logb 2 p`. -/
theorem topLevel_spec {p : ℝ} (hp : 2 < p) :
    outerExp (topLevel p) < p ∧
    p ≤ 2 * outerExp (topLevel p) ∧
    ((topLevel p : ℝ) + 1) ≤ Real.logb 2 p := by
  have hp0 : 0 < p := by linarith
  have hlog_gt1 : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) hp0).mpr hp
  have hceil_ge2 : 2 ≤ Nat.ceil (Real.logb 2 p) := by
    have hgt1 : 1 < Nat.ceil (Real.logb 2 p) := (Nat.lt_ceil).mpr (by simpa using hlog_gt1)
    omega
  set m := Nat.ceil (Real.logb 2 p)
  have hm_eq : topLevel p + 2 = m := by rw [topLevel_def]; omega
  have hm_lt : (m : ℝ) - 1 < Real.logb 2 p := by
    have h1 : (m - 1 : ℕ) < m := by omega
    have h2 : ¬(Real.logb 2 p ≤ ((m - 1 : ℕ) : ℝ)) := by
      intro hle; have := Nat.ceil_le.mpr hle; omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  have htop_lt : ((topLevel p : ℝ) + 1) < Real.logb 2 p := by
    have hcast : (topLevel p : ℝ) + 2 = (m : ℝ) := by exact_mod_cast hm_eq
    linarith
  have htop_ge : Real.logb 2 p ≤ (topLevel p : ℝ) + 2 := by
    have hcast : (topLevel p : ℝ) + 2 = (m : ℝ) := by exact_mod_cast hm_eq
    rw [hcast]; exact Nat.le_ceil _
  refine ⟨?_, ?_, htop_lt.le⟩
  · rw [outerExp_eq_pow]
    calc (2 : ℝ) ^ (topLevel p + 1)
          = (2 : ℝ) ^ ((topLevel p : ℝ) + 1) := by
              rw [← Real.rpow_natCast]; push_cast; rfl
      _ < (2 : ℝ) ^ Real.logb 2 p :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htop_lt
      _ = p := Real.rpow_logb (by norm_num) (by norm_num) hp0
  · rw [outerExp_eq_pow]
    calc p = (2 : ℝ) ^ Real.logb 2 p := (Real.rpow_logb (by norm_num) (by norm_num) hp0).symm
      _ ≤ (2 : ℝ) ^ ((topLevel p : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) htop_ge
      _ = 2 * (2 : ℝ) ^ (topLevel p + 1) := by
          rw [show (topLevel p : ℝ) + 2 = ((topLevel p + 2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_succ']

/-- Sample space for the top-level $\ell_p^d$ data structure. -/
noncomputable abbrev TopLpSpace (d nMax : ℕ) (p : ℝ) : Type :=
  MazurChainSpace (GridShiftSpace d) (OuterSpace d nMax (topLevel p))
    (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

/-- Measurable space for `TopLpSpace d nMax p`. -/
@[instance_reducible] noncomputable def topLpMeasurableSpace (d nMax : ℕ) (p : ℝ) :
    MeasurableSpace (TopLpSpace d nMax p) :=
  let _ : MeasurableSpace (OuterSpace d nMax (topLevel p)) :=
    outerMeasurableSpace d nMax (topLevel p)
  inferInstance

/-- Probability measure on `TopLpSpace d nMax p`. -/
noncomputable def topLpMeasure (d nMax : ℕ) (p : ℝ) :
    @Measure (TopLpSpace d nMax p) (topLpMeasurableSpace d nMax p) :=
  let _ : MeasurableSpace (OuterSpace d nMax (topLevel p)) :=
    outerMeasurableSpace d nMax (topLevel p)
  mazurChainMeasure (gridShiftMeasure d) (outerMeasure d nMax (topLevel p))
    (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

theorem isProbabilityMeasure_topLpMeasure {d : ℕ} (hd : 1 ≤ d) (nMax : ℕ) (p : ℝ) :
    @IsProbabilityMeasure (TopLpSpace d nMax p) (topLpMeasurableSpace d nMax p)
      (topLpMeasure d nMax p) := by
  let _ : MeasurableSpace (OuterSpace d nMax (topLevel p)) :=
    outerMeasurableSpace d nMax (topLevel p)
  have _ : IsProbabilityMeasure (outerMeasure d nMax (topLevel p)) :=
    isProbabilityMeasure_outerMeasure hd nMax (topLevel p)
  have _ : IsProbabilityMeasure (gridShiftMeasure d) := isProbabilityMeasure_gridShiftMeasure hd
  exact isProbabilityMeasure_mazurChainMeasure (gridShiftMeasure d)
    (outerMeasure d nMax (topLevel p))
    (innerSteps (3 * (d : ℝ) ^ 2)) (innerReps (innerSteps (3 * (d : ℝ) ^ 2)))

/-- Approximation factor achieved by `buildTopLp` for $p > 2$ and sparse-cover parameter `kCov`. -/
noncomputable def topLpApprox (p : ℝ) (d kCov : ℕ) : ℝ :=
  innerApproxSeq p (outerExp (topLevel p)) (4 * (kCov : ℝ) - 2)
    (3 * (d : ℝ) ^ 2) (outerApprox d kCov (topLevel p)) (innerSteps (3 * (d : ℝ) ^ 2))

/-- Upper bound `topLpApprox p d kCov ≤ 2 * (80 * kCov) ^ (topLevel p + 1)`. -/
theorem topLpApprox_le {p : ℝ} {d kCov : ℕ} (hp : 2 < p) (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) :
    topLpApprox p d kCov ≤ 2 * (80 * (kCov : ℝ)) ^ (topLevel p + 1) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov
  have hspec := topLevel_spec hp
  have hstep := innerApproxSeq_innerSteps_le (one_le_outerExp (topLevel p)) hspec.1 hspec.2.1
    (by linarith : (2 : ℝ) ≤ 4 * (kCov : ℝ) - 2) (by nlinarith : (2 : ℝ) ≤ 3 * (d : ℝ) ^ 2)
    (outerApprox_ge_one hd hkCov (topLevel p))
  have hprev := outerApprox_le hd hkCov (topLevel p)
  calc topLpApprox p d kCov
        ≤ 20 * (4 * (kCov : ℝ) - 2) * outerApprox d kCov (topLevel p) := hstep
    _ ≤ 80 * (kCov : ℝ) * outerApprox d kCov (topLevel p) := by
          have := outerApprox_ge_one hd hkCov (topLevel p); nlinarith
    _ ≤ 80 * (kCov : ℝ) * (2 * (80 * (kCov : ℝ)) ^ topLevel p) :=
          mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = 2 * (80 * (kCov : ℝ)) ^ (topLevel p + 1) := by rw [pow_succ']; ring

/-- Concrete top-level `ConcreteANN d` builder for arbitrary $p > 2$ and nonempty
$X \subset \ell_p^d$. -/
noncomputable def buildTopLp {p : ℝ} {d kCov : ℕ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) {r : ℝ} (hr : 0 < r)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (ω : TopLpSpace d X.card p) : ConcreteANN d :=
  have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
  buildMazurChain (one_le_outerExp (topLevel p)) (topLevel_spec hp).1 kCov hkCov
    hc₀ (outerApprox_ge_one hd hkCov (topLevel p)) hr X hX
    (buildGridANN X hX r)
    (fun Z hZ hZle ↦ buildOuter hd hkCov hr (topLevel p) Z hZ hZle) ω

/-- Correctness of `buildTopLp` for arbitrary $p > 2$. -/
theorem isMeasurableRandomizedANN_buildTopLp {p : ℝ} {d kCov : ℕ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) {r : ℝ} (hr : 0 < r)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty) :
    let _ : MeasurableSpace (TopLpSpace d X.card p) := topLpMeasurableSpace d X.card p
    IsMeasurableRandomizedANN (topLpMeasure d X.card p) X (topLpApprox p d kCov) r
      (buildTopLp hp hd hkCov hr X hX) := by
  let _ : MeasurableSpace (OuterSpace d X.card (topLevel p)) :=
    outerMeasurableSpace d X.card (topLevel p)
  have _ : IsProbabilityMeasure (outerMeasure d X.card (topLevel p)) :=
    isProbabilityMeasure_outerMeasure hd X.card (topLevel p)
  have _ : IsProbabilityMeasure (gridShiftMeasure d) := isProbabilityMeasure_gridShiftMeasure hd
  have _ : Fact (1 ≤ ENNReal.ofReal (outerExp (topLevel p))) := fact_outerExp (topLevel p)
  have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
  exact isMeasurableRandomizedANN_buildMazurChain (one_le_outerExp (topLevel p))
    (topLevel_spec hp).1 kCov hkCov hc₀ (outerApprox_ge_one hd hkCov (topLevel p)) hr X hX
    (buildGridANN X hX r)
    (isMeasurableRandomizedANN_buildGridANN (by linarith) hd X hX hr)
    (fun Z hZ hZle ↦ buildOuter hd hkCov hr (topLevel p) Z hZ hZle)
    (fun Z hZ hZle ↦ isMeasurableRandomizedANN_buildOuter hd hkCov hr (topLevel p) Z hZ hZle)

/-- Worst-case space bound for `buildTopLp`. -/
theorem space_buildTopLp_le {p : ℝ} {d kCov : ℕ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) {r : ℝ} (hr : 0 < r)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty) (ω : TopLpSpace d X.card p) :
    ((buildTopLp hp hd hkCov hr X hX ω).space : ℝ) ≤
      outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ)) := by
  have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
  have hF_pow : (1 : ℝ) ≤ outerSpaceFactor d kCov ^ topLevel p :=
    one_le_pow₀ (by linarith [ten_le_outerSpaceFactor d hkCov])
  set A : ℝ := outerSpaceFactor d kCov ^ topLevel p * ((jlSpaceConst : ℝ) * (d : ℝ))
  set α : ℝ := (jlSpaceExp : ℝ) + (topLevel p : ℝ) / (kCov : ℝ)
  have hα_ge : (jlSpaceExp : ℝ) ≤ α := by
    dsimp [α]; linarith [show (0 : ℝ) ≤ (topLevel p : ℝ) / (kCov : ℝ) by positivity]
  have hα1 : 1 ≤ α := by
    have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
    linarith
  have hchain := space_buildMazurChain_le (one_le_outerExp (topLevel p)) (topLevel_spec hp).1
    kCov hkCov hc₀ (outerApprox_ge_one hd hkCov (topLevel p)) hr X hX (buildGridANN X hX r)
    (fun Z hZ hZle ↦ buildOuter hd hkCov hr (topLevel p) Z hZ hZle)
    (2 * d * X.card + 2 * d) (fun s ↦ space_buildGridANN_le X hX r s)
    (by positivity : 0 ≤ A) hα1
    (fun Z hZ hZle ω' ↦ space_buildOuter_le hd hkCov hr (topLevel p) Z hZ hZle ω') ω
  have hstep := space_mazurChain_step_bound hd hkCov hX.card_pos
    (le_mul_of_one_le_left (by positivity) hF_pow) hα_ge
  have hexp : α + 1 / (kCov : ℝ) = (jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ) := by
    dsimp [α]; push_cast; ring
  have hcoeff : outerSpaceFactor d kCov * A =
      outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) := by
    dsimp [A]; rw [pow_succ']; ring
  exact (hchain.trans hstep).trans_eq (by rw [hexp, hcoeff])

/-- Worst-case preprocessing-time bound for `buildTopLp`. -/
theorem preprocTime_buildTopLp_le {p : ℝ} {d kCov : ℕ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) {r : ℝ} (hr : 0 < r)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty) (ω : TopLpSpace d X.card p) :
    ((buildTopLp hp hd hkCov hr X hX ω).preprocTime : ℝ) ≤
      outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ)) := by
  have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
  have hF_pow : (1 : ℝ) ≤ outerSpaceFactor d kCov ^ topLevel p :=
    one_le_pow₀ (by linarith [ten_le_outerSpaceFactor d hkCov])
  set B : ℝ := outerSpaceFactor d kCov ^ topLevel p * ((jlSpaceConst : ℝ) * (d : ℝ))
  set α : ℝ := (jlSpaceExp : ℝ) + (topLevel p : ℝ) / (kCov : ℝ)
  have hα_ge : (jlSpaceExp : ℝ) ≤ α := by
    dsimp [α]; linarith [show (0 : ℝ) ≤ (topLevel p : ℝ) / (kCov : ℝ) by positivity]
  have hα1 : 1 ≤ α := by
    have : (jlSpaceExp : ℝ) = 123 := by rw [jlSpaceExp_def]; norm_num
    linarith
  have hchain := preprocTime_buildMazurChain_le (one_le_outerExp (topLevel p)) (topLevel_spec hp).1
    kCov hkCov hc₀ (outerApprox_ge_one hd hkCov (topLevel p)) hr X hX (buildGridANN X hX r)
    (fun Z hZ hZle ↦ buildOuter hd hkCov hr (topLevel p) Z hZ hZle)
    (X.card * d * (Nat.log 2 X.card + 3) + d) (fun s ↦ preprocTime_buildGridANN_le X hX r s)
    (by positivity : 0 ≤ B) hα1
    (fun Z hZ hZle ω' ↦ preprocTime_buildOuter_le hd hkCov hr (topLevel p) Z hZ hZle ω') ω
  have hstep := preproc_mazurChain_step_bound hd hkCov hX.card_pos
    (le_mul_of_one_le_left (by positivity) hF_pow) hα_ge
  have hexp : α + 1 / (kCov : ℝ) = (jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ) := by
    dsimp [α]; push_cast; ring
  have hcoeff : outerSpaceFactor d kCov * B =
      outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) := by
    dsimp [B]; rw [pow_succ']; ring
  exact (hchain.trans hstep).trans_eq (by rw [hexp, hcoeff])

/-- Worst-case query-time bound for `buildTopLp`. -/
theorem queryTime_buildTopLp_le {p : ℝ} {d kCov : ℕ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hd : 1 ≤ d) (hkCov : 1 ≤ kCov) {r : ℝ} (hr : 0 < r)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty) (ω : TopLpSpace d X.card p) :
    (buildTopLp hp hd hkCov hr X hX ω).queryTime ≤
      outerQueryFactor d ^ (topLevel p + 1) *
        (jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2)) := by
  have hc₀ : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; nlinarith
  set Q₀ := jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2)
  have hF_pow : 1 ≤ outerQueryFactor d ^ topLevel p :=
    Nat.one_le_pow (topLevel p) _ (by linarith [four_le_outerQueryFactor d])
  have hchain := queryTime_buildMazurChain_le (one_le_outerExp (topLevel p)) (topLevel_spec hp).1
    kCov hkCov hc₀ (outerApprox_ge_one hd hkCov (topLevel p)) hr X hX (buildGridANN X hX r)
    (fun Z hZ hZle ↦ buildOuter hd hkCov hr (topLevel p) Z hZ hZle)
    (d * (Nat.log 2 X.card + 3)) (outerQueryFactor d ^ topLevel p * Q₀)
    (fun s ↦ queryTime_buildGridANN_le X hX r s)
    (fun Z hZ hZle ω' ↦ queryTime_buildOuter_le hd hkCov hr (topLevel p) Z hZ hZle ω') ω
  have hstep := query_mazurChain_step_bound hd le_rfl (Nat.le_mul_of_pos_left Q₀ hF_pow)
  calc (buildTopLp hp hd hkCov hr X hX ω).queryTime
        ≤ outerQueryFactor d * (outerQueryFactor d ^ topLevel p * Q₀) := hchain.trans hstep
    _ = outerQueryFactor d ^ (topLevel p + 1) * Q₀ := by rw [pow_succ']; ring

/-! ### 5. Claim `claim:Space-Analysis` (`ANN.tex:188-270`) -/

/-- Claim `claim:Space-Analysis` (`ANN.tex:188-270`): there exists an absolute constant $D > 2$
(explicitly $D = \mathrm{jlSpaceExp} = 123$) such that with
$k_{\mathrm{cov}} = \lceil \log_2 p \rceil$,
the level-$i$ data structure `buildOuter` for $\ell_{2^{i+1}}^d$ on an $m$-point dataset
$Y$ ($|Y| = m \le n_{\max}$) uses space and preprocessing time at most
`outerSpaceFactor d kCov ^ i * (jlSpaceConst * d) * m ^ (D + i / log₂ p)`. -/
theorem claim_Space_Analysis :
    ∃ D : ℕ, 2 < D ∧
      ∀ {p : ℝ} {d nMax : ℕ} (hp : 2 < p) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
        (i : ℕ) (Y : Finset (LpSpace (outerExp i) d)) (hY : Y.Nonempty) (hle : Y.card ≤ nMax),
        let kCov := Nat.ceil (Real.logb 2 p)
        have hkCov : 1 ≤ kCov := by
          have hlog : 1 < Real.logb 2 p := by
            rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr hp
          exact Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hlog))
        ∀ ω : OuterSpace d nMax i,
          ((buildOuter hd hkCov hr i Y hY hle ω).space : ℝ) ≤
            outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ)) *
              (Y.card : ℝ) ^ ((D : ℝ) + (i : ℝ) / Real.logb 2 p) ∧
          ((buildOuter hd hkCov hr i Y hY hle ω).preprocTime : ℝ) ≤
            outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ)) *
              (Y.card : ℝ) ^ ((D : ℝ) + (i : ℝ) / Real.logb 2 p) := by
  refine ⟨jlSpaceExp, by rw [jlSpaceExp_def]; norm_num, ?_⟩
  intro p d nMax hp hd r hr i Y hY hle
  dsimp only
  set kCov := Nat.ceil (Real.logb 2 p)
  have hlog : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr hp
  have hkCov : 1 ≤ kCov := Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hlog))
  have hdiv : (i : ℝ) / (kCov : ℝ) ≤ (i : ℝ) / Real.logb 2 p :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by linarith) (Nat.le_ceil _)
  have hm1 : (1 : ℝ) ≤ (Y.card : ℝ) := Nat.one_le_cast.mpr hY.card_pos
  have hrpow : (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + (i : ℝ) / (kCov : ℝ)) ≤
      (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + (i : ℝ) / Real.logb 2 p) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hF0 : 0 ≤ outerSpaceFactor d kCov ^ i * ((jlSpaceConst : ℝ) * (d : ℝ)) := by
    have := ten_le_outerSpaceFactor d hkCov; positivity
  intro ω
  exact ⟨(space_buildOuter_le hd hkCov hr i Y hY hle ω).trans
      (mul_le_mul_of_nonneg_left hrpow hF0),
    (preprocTime_buildOuter_le hd hkCov hr i Y hY hle ω).trans
      (mul_le_mul_of_nonneg_left hrpow hF0)⟩

end Papers.arxiv_2603_21148
