module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Quantitative longest-run laws for
partial quotients", arXiv:2602.11462 (v1), https://arxiv.org/abs/2602.11462. Original paper
copyright (c) 2026 Ying Wai Lee, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2602_11462/README.md. -/

public import Papers.arxiv_2602_11462.GaussCylinders
public import Papers.arxiv_2602_11462.LongestRunProcess

/-!
# Continued-Fraction Longest-Run Statistics and Gauss Mixing Bridge

This module connects the abstract symbolic longest-run framework of
`Papers.arxiv_2602_11462.LongestRunProcess` to the continued-fraction cylinder and mixing
estimates on `UnitIrrational` (`[0, 1) \ ℚ`) established in
`Papers.arxiv_2602_11462.GaussCylinders`. We specialize the generated dynamical process,
constant-word cylinders, head and tail `σ`-algebras, and longest-run statistics to
`(unitGaussMap, unitFirstDigit)`, verify the golden-ratio benchmark point `φ - 1 = [1, 1, 1, …]`,
instantiate the quantitative `ψ`-mixing and constant-word cylinder scale hypotheses under
`unitGaussMeasure`, and show that no digit-independent horizon threshold can hold simultaneously
across all digits in the fixed-symbol additive error bound.

## Main declarations

- `Papers.arxiv_2602_11462.dynProcess_unitGaussMap_unitFirstDigit`,
  `Papers.arxiv_2602_11462.constCylinder_unitGaussMap_unitFirstDigit`,
  `Papers.arxiv_2602_11462.headProcessSigma_unitGaussMap_unitFirstDigit`,
  `Papers.arxiv_2602_11462.tailProcessSigma_unitGaussMap_unitFirstDigit`: alignment of the
  abstract dynamical process, constant-word cylinders, and head/tail `σ`-algebras with
  `cfPartQuot`, `cfConstCylinder`, `cfHeadSigma`, and `cfTailSigma`.
- `Papers.arxiv_2602_11462.cfLongestRun`, `Papers.arxiv_2602_11462.cfLongestRun_def`,
  `Papers.arxiv_2602_11462.cfLongestRun_eq_sup_sum_prod`,
  `Papers.arxiv_2602_11462.cfLongestRun_zero_left`,
  `Papers.arxiv_2602_11462.cfLongestRun_zero_right`, `Papers.arxiv_2602_11462.cfLongestRun_le`,
  `Papers.arxiv_2602_11462.cfLongestRun_mono`,
  `Papers.arxiv_2602_11462.measurable_cfLongestRun`: the fixed-digit continued-fraction
  longest-run statistic $L_n(x, m)$ and its basic properties.
- `Papers.arxiv_2602_11462.cfMaxLongestRun`, `Papers.arxiv_2602_11462.cfMaxLongestRun_def`,
  `Papers.arxiv_2602_11462.cfMaxLongestRun_eq_sSup_pos`,
  `Papers.arxiv_2602_11462.cfMaxLongestRun_zero`,
  `Papers.arxiv_2602_11462.cfLongestRun_le_cfMaxLongestRun`,
  `Papers.arxiv_2602_11462.one_le_cfMaxLongestRun`,
  `Papers.arxiv_2602_11462.measurable_cfMaxLongestRun`: the maximised continued-fraction
  longest-run statistic $R_n(x)$ and agreement with the supremum over positive digits `m ≥ 1`.
- `Papers.arxiv_2602_11462.unitGaussMap_goldenRatioSubOne`,
  `Papers.arxiv_2602_11462.cfPartQuot_goldenRatioSubOne`,
  `Papers.arxiv_2602_11462.cfLongestRun_goldenRatioSubOne_one`,
  `Papers.arxiv_2602_11462.cfLongestRun_goldenRatioSubOne_of_ne_one`,
  `Papers.arxiv_2602_11462.cfMaxLongestRun_goldenRatioSubOne`: exact evaluations along the fixed
  point `goldenRatioSubOne` (`φ - 1 = [1, 1, 1, …]`).
- `Papers.arxiv_2602_11462.isExpPsiMixing_unitGaussMeasure`,
  `Papers.arxiv_2602_11462.hasConstCylinderScale_unitGaussMeasure`,
  `Papers.arxiv_2602_11462.hasSummedConstCylinderBound_unitGaussMeasure`,
  `Papers.arxiv_2602_11462.exists_nondegenerate_longestRunSystem`: instantiation of the abstract
  quantitative mixing and exponential constant-word cylinder hypotheses for the Gauss system and
  joint non-vacuity witness.
- `Papers.arxiv_2602_11462.not_exists_uniform_digit_threshold_cfLongestRun`,
  `Papers.arxiv_2602_11462.not_ae_unitGaussMeasure_uniform_digit_threshold_cfLongestRun`,
  `Papers.arxiv_2602_11462.not_ae_unitLebesgueMeasure_uniform_digit_threshold_cfLongestRun`:
  impossibility of a digit-uniform threshold `n₀` in the fixed-digit two-sided additive bound,
  pointwise and almost everywhere under both Gauss and Lebesgue measures.

## Source correspondence

- Source file: `main_0108.tex` (`arXiv:2602.11462v1`)
  - Section 2 (`\label{eq:Ln-def}`, lines 64–72) and Section 5 (lines
    357–370): `Papers.arxiv_2602_11462.dynProcess_unitGaussMap_unitFirstDigit`,
    `Papers.arxiv_2602_11462.cfLongestRun`,
    `Papers.arxiv_2602_11462.cfLongestRun_eq_sup_sum_prod`,
    `Papers.arxiv_2602_11462.cfMaxLongestRun`,
    `Papers.arxiv_2602_11462.cfMaxLongestRun_eq_sSup_pos`.
  - Section 3 (`\label{ass: 1}`, lines 122–153) and Section 5
    (`\label{lem: assumption 1}`, lines
    371–476): `Papers.arxiv_2602_11462.constCylinder_unitGaussMap_unitFirstDigit`,
    `Papers.arxiv_2602_11462.headProcessSigma_unitGaussMap_unitFirstDigit`,
    `Papers.arxiv_2602_11462.tailProcessSigma_unitGaussMap_unitFirstDigit`,
    `Papers.arxiv_2602_11462.isExpPsiMixing_unitGaussMeasure`,
    `Papers.arxiv_2602_11462.hasConstCylinderScale_unitGaussMeasure`,
    `Papers.arxiv_2602_11462.hasSummedConstCylinderBound_unitGaussMeasure`.

## Formalization Notes

In Section 3 (`\label{thm: 2}`, lines 176–182 of `main_0108.tex`), the digit
parameter $\lambda \in \mathbb{N}$ in the fixed-symbol bound is left implicitly quantified while
the threshold notation $n_{c,x}$ omits dependence on $\lambda$. Because the proof deduces
`\eqref{eq: main-L}` by applying `\label{thm: 1}`(1) to a prescribed symbol $m_* = \lambda$ (whose
cylinder scale constants $c_-, c_+$ in `\label{lem: assumption 2}` depend on $\lambda$), the
threshold depends on $\lambda$ as well: for each $\lambda \ge 1$ and almost every $x$, there exists
$n_{c,\lambda,x}$. The theorem
`Papers.arxiv_2602_11462.not_exists_uniform_digit_threshold_cfLongestRun` and its Gauss and
Lebesgue measure corollaries verify that no $\lambda$-independent threshold $n_{c,x}$ can
hold simultaneously for all $\lambda \ge 1$, since at any fixed horizon $n$ choosing
$m > \max_{1 \le i \le n} a_i(x)$ forces $L_n(x, m) = 0$.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2602_11462

open GenContFract

/-! ### 1. Dynamical alignment with `LongestRunProcess` -/

section DynamicalAlignment

/-- The `k`-th coordinate of the symbolic process generated by `(unitGaussMap, unitFirstDigit)` on
`UnitIrrational` agrees with the `k`-th continued-fraction partial quotient `cfPartQuot x k`. -/
@[simp, grind =]
theorem dynProcess_unitGaussMap_unitFirstDigit (k : ℕ) (x : UnitIrrational) :
    dynProcess unitGaussMap unitFirstDigit k x = cfPartQuot x k := by
  rw [dynProcess_def, cfPartQuot_def]

/-- The abstract constant-word cylinder event of `(unitGaussMap, unitFirstDigit)` coincides with
`cfConstCylinder k m`. -/
@[simp, grind =]
theorem constCylinder_unitGaussMap_unitFirstDigit (k m : ℕ) :
    constCylinder unitGaussMap unitFirstDigit k m = cfConstCylinder k m := by
  ext x
  simp only [mem_constCylinder_iff, dynProcess_unitGaussMap_unitFirstDigit,
    mem_cfConstCylinder_iff]

/-- The finite-horizon head `σ`-algebra of `(unitGaussMap, unitFirstDigit)` coincides with
`cfHeadSigma r`. -/
@[simp]
theorem headProcessSigma_unitGaussMap_unitFirstDigit (r : ℕ) :
    headProcessSigma unitGaussMap unitFirstDigit r = cfHeadSigma r := by
  rw [headProcessSigma_def, cfHeadSigma_def]
  have hfun : ∀ j : ℕ, dynProcess unitGaussMap unitFirstDigit j =
      fun x ↦ cfPartQuot x j :=
    fun j ↦ funext (dynProcess_unitGaussMap_unitFirstDigit j)
  simp_rw [hfun]

/-- The infinite-horizon tail `σ`-algebra of `(unitGaussMap, unitFirstDigit)` coincides with
`cfTailSigma m`. -/
@[simp]
theorem tailProcessSigma_unitGaussMap_unitFirstDigit (m : ℕ) :
    tailProcessSigma unitGaussMap unitFirstDigit m = cfTailSigma m := by
  rw [tailProcessSigma_def, cfTailSigma_def]
  have hfun : ∀ j : ℕ, dynProcess unitGaussMap unitFirstDigit (m + j) =
      fun x ↦ cfPartQuot x (m + j) :=
    fun j ↦ funext (dynProcess_unitGaussMap_unitFirstDigit (m + j))
  simp_rw [hfun]

end DynamicalAlignment

/-! ### 2. Continued-fraction longest-run statistics -/

section LongestRunStatistics

/-- Fixed-digit longest-run statistic $L_n(x, m)$ on `UnitIrrational`, giving the maximum length of
a consecutive run of the value `m` within the first `n` partial quotients of `x`. -/
noncomputable def cfLongestRun (n m : ℕ) (x : UnitIrrational) : ℕ :=
  longestRun unitGaussMap unitFirstDigit n m x

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfLongestRun`. -/
theorem cfLongestRun_def (n m : ℕ) (x : UnitIrrational) :
    cfLongestRun n m x = longestRun unitGaussMap unitFirstDigit n m x := by
  rfl

/-- Explicit indicator-product formula for `cfLongestRun`:
$L_n(x, m) = \max_{0 \le j < n} \sum_{k=1}^{n-j} \prod_{i=1}^k \mathbf{1}_{\{a_{j+i}(x) = m\}}$. -/
theorem cfLongestRun_eq_sup_sum_prod (n m : ℕ) (x : UnitIrrational) :
    cfLongestRun n m x =
      (Finset.range n).sup fun j ↦
        ∑ k ∈ Finset.Icc 1 (n - j),
          ∏ i ∈ Finset.Icc 1 k,
            ({x' : UnitIrrational | cfPartQuot x' (j + i) = m}).indicator 1 x := by
  rw [cfLongestRun_def, longestRun_def]
  simp only [dynProcess_unitGaussMap_unitFirstDigit]

/-- At horizon `0`, `cfLongestRun 0 m x = 0`. -/
@[simp, grind =]
theorem cfLongestRun_zero_left (m : ℕ) (x : UnitIrrational) :
    cfLongestRun 0 m x = 0 := by
  rw [cfLongestRun_def, longestRun_zero]

/-- At digit `0`, `cfLongestRun n 0 x = 0` because every partial quotient on `UnitIrrational` is
at least `1`. -/
@[simp, grind =]
theorem cfLongestRun_zero_right (n : ℕ) (x : UnitIrrational) :
    cfLongestRun n 0 x = 0 := by
  rw [cfLongestRun_def, longestRun_eq_zero_iff]
  intro i _
  rw [dynProcess_unitGaussMap_unitFirstDigit]
  exact Nat.ne_of_gt (one_le_cfPartQuot x i)

/-- The longest run of digit `m` within the first `n` partial quotients never exceeds `n`. -/
theorem cfLongestRun_le (n m : ℕ) (x : UnitIrrational) :
    cfLongestRun n m x ≤ n := by
  rw [cfLongestRun_def]
  exact longestRun_le

/-- The fixed-digit longest-run statistic `cfLongestRun n m x` is monotone in `n`. -/
theorem cfLongestRun_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (m : ℕ) (x : UnitIrrational) :
    cfLongestRun n₁ m x ≤ cfLongestRun n₂ m x := by
  rw [cfLongestRun_def, cfLongestRun_def]
  exact longestRun_mono h

/-- For every horizon `n` and digit `m`, `cfLongestRun n m` is Borel measurable on
`UnitIrrational`. -/
theorem measurable_cfLongestRun (n m : ℕ) :
    Measurable (cfLongestRun n m) := by
  have heq : cfLongestRun n m = longestRun unitGaussMap unitFirstDigit n m :=
    funext (cfLongestRun_def n m)
  rw [heq]
  exact measurable_longestRun measurable_unitGaussMap measurable_unitFirstDigit n m

/-- Maximised longest-run statistic $R_n(x)$ on `UnitIrrational`, giving the maximum length of a
consecutive constant block over all partial-quotient values within the first `n` partial quotients
of `x`. -/
noncomputable def cfMaxLongestRun (n : ℕ) (x : UnitIrrational) : ℕ :=
  maxLongestRun unitGaussMap unitFirstDigit n x

/-- Definitional unfolding of `Papers.arxiv_2602_11462.cfMaxLongestRun`. -/
theorem cfMaxLongestRun_def (n : ℕ) (x : UnitIrrational) :
    cfMaxLongestRun n x = maxLongestRun unitGaussMap unitFirstDigit n x := by
  rfl

/-- Taking the supremum of `cfLongestRun n m x` over positive integers `m ≥ 1` agrees identically
with `cfMaxLongestRun n x`, since `cfLongestRun n 0 x = 0`. -/
theorem cfMaxLongestRun_eq_sSup_pos (n : ℕ) (x : UnitIrrational) :
    cfMaxLongestRun n x = sSup (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ cfLongestRun n m.1 x) := by
  rw [cfMaxLongestRun_def, maxLongestRun_def]
  have hfun : (fun m : ℕ ↦ longestRun unitGaussMap unitFirstDigit n m x) =
      fun m : ℕ ↦ cfLongestRun n m x :=
    funext fun m ↦ (cfLongestRun_def n m x).symm
  rw [hfun]
  have hbdd_all : BddAbove (Set.range fun m : ℕ ↦ cfLongestRun n m x) :=
    ⟨n, by rintro _ ⟨m, rfl⟩; exact cfLongestRun_le n m x⟩
  have hbdd_pos : BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ cfLongestRun n m.1 x) :=
    ⟨n, by rintro _ ⟨m, rfl⟩; exact cfLongestRun_le n m.1 x⟩
  have hne_pos : (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ cfLongestRun n m.1 x).Nonempty :=
    ⟨cfLongestRun n 1 x, ⟨⟨1, le_rfl⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨m, rfl⟩
    rcases eq_zero_or_pos m with rfl | hm
    · dsimp only
      rw [cfLongestRun_zero_right]
      exact Nat.zero_le _
    · exact le_csSup hbdd_pos ⟨⟨m, hm⟩, rfl⟩
  · refine csSup_le hne_pos ?_
    rintro _ ⟨m, rfl⟩
    exact le_csSup hbdd_all (Set.mem_range_self m.1)

/-- At horizon `0`, `cfMaxLongestRun 0 x = 0`. -/
@[simp, grind =]
theorem cfMaxLongestRun_zero (x : UnitIrrational) :
    cfMaxLongestRun 0 x = 0 := by
  rw [cfMaxLongestRun_def, maxLongestRun_zero]

/-- Every fixed-digit longest-run length is bounded above by `cfMaxLongestRun n x`. -/
theorem cfLongestRun_le_cfMaxLongestRun (n m : ℕ) (x : UnitIrrational) :
    cfLongestRun n m x ≤ cfMaxLongestRun n x := by
  rw [cfLongestRun_def, cfMaxLongestRun_def]
  exact longestRun_le_maxLongestRun m x

/-- Whenever `1 ≤ n`, `cfMaxLongestRun n x` is at least `1`. -/
theorem one_le_cfMaxLongestRun {n : ℕ} (hn : 1 ≤ n) (x : UnitIrrational) :
    1 ≤ cfMaxLongestRun n x := by
  rw [cfMaxLongestRun_def]
  exact one_le_maxLongestRun hn x

/-- For every horizon `n`, `cfMaxLongestRun n` is Borel measurable on `UnitIrrational`. -/
theorem measurable_cfMaxLongestRun (n : ℕ) :
    Measurable (cfMaxLongestRun n) := by
  have heq : cfMaxLongestRun n = maxLongestRun unitGaussMap unitFirstDigit n :=
    funext (cfMaxLongestRun_def n)
  rw [heq]
  exact measurable_maxLongestRun measurable_unitGaussMap measurable_unitFirstDigit n

end LongestRunStatistics

/-! ### 3. Benchmark checks at `goldenRatioSubOne` (`φ - 1 = [1, 1, 1, …]`) -/

section GoldenRatioBenchmark

private lemma inv_goldenRatio_sub_one :
    1 / (Real.goldenRatio - 1) = Real.goldenRatio := by
  have hpos : 0 < Real.goldenRatio - 1 := sub_pos.mpr Real.one_lt_goldenRatio
  rw [div_eq_iff hpos.ne']
  linarith [Real.goldenRatio_sq]

private lemma floor_goldenRatio :
    ⌊Real.goldenRatio⌋ = 1 := by
  rw [Int.floor_eq_iff]
  exact ⟨by norm_num; exact Real.one_lt_goldenRatio.le,
    by norm_num; exact Real.goldenRatio_lt_two⟩

/-- The golden-ratio point `goldenRatioSubOne` (`φ - 1`) is a fixed point of `unitGaussMap`. -/
@[simp]
theorem unitGaussMap_goldenRatioSubOne :
    unitGaussMap goldenRatioSubOne = goldenRatioSubOne := by
  apply Subtype.ext
  rw [coe_unitGaussMap_eq_inv_sub_floor, coe_goldenRatioSubOne, inv_goldenRatio_sub_one,
    floor_goldenRatio, Int.cast_one]

/-- Every continued-fraction partial quotient of `goldenRatioSubOne` (`φ - 1 = [1, 1, 1, …]`) is
equal to `1`. -/
@[simp]
theorem cfPartQuot_goldenRatioSubOne (n : ℕ) :
    cfPartQuot goldenRatioSubOne n = 1 := by
  rw [cfPartQuot_def, Function.iterate_fixed unitGaussMap_goldenRatioSubOne]
  have hint : (unitFirstDigit goldenRatioSubOne : ℤ) = ((1 : ℕ) : ℤ) := by
    rw [unitFirstDigit_cast_int, coe_goldenRatioSubOne, inv_goldenRatio_sub_one,
      floor_goldenRatio, Nat.cast_one]
  exact Nat.cast_injective hint

/-- At `goldenRatioSubOne`, the longest run of digit `1` in the first `n` partial quotients has
full length `n`. -/
@[simp]
theorem cfLongestRun_goldenRatioSubOne_one (n : ℕ) :
    cfLongestRun n 1 goldenRatioSubOne = n := by
  rcases eq_zero_or_pos n with rfl | hn
  · exact cfLongestRun_zero_left 1 goldenRatioSubOne
  · refine le_antisymm (cfLongestRun_le n 1 goldenRatioSubOne) ?_
    rw [cfLongestRun_def, le_longestRun_iff hn]
    refine ⟨le_rfl, 0, Nat.zero_le _, fun i _ ↦ ?_⟩
    rw [dynProcess_unitGaussMap_unitFirstDigit, cfPartQuot_goldenRatioSubOne]

/-- At `goldenRatioSubOne`, every digit `m ≠ 1` has longest-run length `0` at all horizons `n`. -/
theorem cfLongestRun_goldenRatioSubOne_of_ne_one {m : ℕ} (hm : m ≠ 1) (n : ℕ) :
    cfLongestRun n m goldenRatioSubOne = 0 := by
  rw [cfLongestRun_def, longestRun_eq_zero_iff]
  intro i _
  rw [dynProcess_unitGaussMap_unitFirstDigit, cfPartQuot_goldenRatioSubOne]
  exact hm.symm

/-- At `goldenRatioSubOne`, the maximised longest-run statistic in the first `n` partial quotients
has full length `n`. -/
@[simp]
theorem cfMaxLongestRun_goldenRatioSubOne (n : ℕ) :
    cfMaxLongestRun n goldenRatioSubOne = n := by
  refine le_antisymm ?_ ?_
  · rw [cfMaxLongestRun_def]
    exact maxLongestRun_le goldenRatioSubOne
  · calc n = cfLongestRun n 1 goldenRatioSubOne := (cfLongestRun_goldenRatioSubOne_one n).symm
      _ ≤ cfMaxLongestRun n goldenRatioSubOne :=
          cfLongestRun_le_cfMaxLongestRun n 1 goldenRatioSubOne

end GoldenRatioBenchmark

/-! ### 4. Instantiation of abstract mixing and cylinder-scale hypotheses -/

section MixingBridge

/-- The partial-quotient process `(unitGaussMap, unitFirstDigit)` is exponentially `ψ`-mixing with
a gap under `unitGaussMeasure`. -/
theorem isExpPsiMixing_unitGaussMeasure :
    IsExpPsiMixing unitGaussMeasure unitGaussMap unitFirstDigit := by
  rw [isExpPsiMixing_iff]
  obtain ⟨C₀, hC₀, θ, hθ, hmix⟩ := exists_unitGaussMeasure_psiMixing
  refine ⟨C₀, hC₀, θ, hθ, fun r hr g hg A B hA hB ↦ hmix r hr g hg A B ?_ ?_⟩
  · exact headProcessSigma_unitGaussMap_unitFirstDigit r ▸ hA
  · exact tailProcessSigma_unitGaussMap_unitFirstDigit (r + g + 1) ▸ hB

/-- For every positive digit `m ≥ 1`, constant-word cylinders of `(unitGaussMap, unitFirstDigit)`
under `unitGaussMeasure` satisfy two-sided exponential scaling with base `cfMetallicRatio m`. -/
theorem hasConstCylinderScale_unitGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    HasConstCylinderScale unitGaussMeasure unitGaussMap unitFirstDigit
      (cfMetallicRatio m) m := by
  rw [hasConstCylinderScale_iff]
  simpa only [constCylinder_unitGaussMap_unitFirstDigit] using
    exists_unitGaussMeasure_cfConstCylinder_bounds hm

/-- Constant-word cylinders of `(unitGaussMap, unitFirstDigit)` under `unitGaussMeasure` satisfy a
uniform summed exponential upper bound over all digits with base `Real.goldenRatio`. -/
theorem hasSummedConstCylinderBound_unitGaussMeasure :
    HasSummedConstCylinderBound unitGaussMeasure unitGaussMap unitFirstDigit
      Real.goldenRatio := by
  rw [hasSummedConstCylinderBound_iff]
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  refine ⟨Real.goldenRatio ^ 2, sq_pos_of_pos hφ_pos, fun k hk ↦ ?_⟩
  simp only [constCylinder_unitGaussMap_unitFirstDigit]
  refine ⟨summable_unitGaussMeasure_real_cfConstCylinder hk, ?_⟩
  have hexp : Real.goldenRatio ^ (-2 * ((k : ℤ) - 1)) =
      Real.goldenRatio ^ 2 * Real.goldenRatio ^ (-(2 * (k : ℤ))) := by
    have hsplit : -2 * ((k : ℤ) - 1) = (2 : ℕ) + (-(2 * (k : ℤ))) := by omega
    rw [hsplit, zpow_add₀ hφ_pos.ne', zpow_natCast]
  exact (tsum_unitGaussMeasure_real_cfConstCylinder_le hk).trans_eq hexp

/-- Joint non-vacuity and non-degenerate dynamics witness for the abstract longest-run system
hypotheses (`IsExpPsiMixing`, `HasConstCylinderScale`, `HasSummedConstCylinderBound`) on the
irrational unit interval `UnitIrrational` (`[0, 1) \ ℚ`) equipped with `unitGaussMeasure`,
`unitGaussMap`, `unitFirstDigit`, base `Real.goldenRatio`, symbol `1`, and error constant `1`:
all hypotheses hold simultaneously alongside a non-trivial orbit at `goldenRatioSubOne`
(`φ - 1 = [1, 1, 1, …]`) where `cfLongestRun 5 1 goldenRatioSubOne = 5` and
`cfMaxLongestRun 5 goldenRatioSubOne = 5`. -/
theorem exists_nondegenerate_longestRunSystem :
    ∃ (x₀ : UnitIrrational),
      IsProbabilityMeasure unitGaussMeasure ∧
      MeasurePreserving unitGaussMap unitGaussMeasure unitGaussMeasure ∧
      Measurable unitFirstDigit ∧
      1 < Real.goldenRatio ∧
      IsExpPsiMixing unitGaussMeasure unitGaussMap unitFirstDigit ∧
      HasConstCylinderScale unitGaussMeasure unitGaussMap unitFirstDigit Real.goldenRatio 1 ∧
      HasSummedConstCylinderBound unitGaussMeasure unitGaussMap unitFirstDigit Real.goldenRatio ∧
      (1 : ℝ) / 2 < 1 ∧
      unitGaussMap x₀ = x₀ ∧
      cfPartQuot x₀ 1 = 1 ∧
      cfLongestRun 5 1 x₀ = 5 ∧
      cfMaxLongestRun 5 x₀ = 5 := by
  refine ⟨goldenRatioSubOne, inferInstance, measurePreserving_unitGaussMap,
    measurable_unitFirstDigit, Real.one_lt_goldenRatio, isExpPsiMixing_unitGaussMeasure,
    cfMetallicRatio_one ▸ hasConstCylinderScale_unitGaussMeasure le_rfl,
    hasSummedConstCylinderBound_unitGaussMeasure, by norm_num,
    unitGaussMap_goldenRatioSubOne, cfPartQuot_goldenRatioSubOne 1,
    cfLongestRun_goldenRatioSubOne_one 5, cfMaxLongestRun_goldenRatioSubOne 5⟩

end MixingBridge

/-! ### 5. Non-existence of a digit-uniform threshold in the fixed-digit bound -/

section UniformThresholdCounterexample

private lemma exists_nat_ge_mul_log_log_lt_half_log (c : ℝ) (N : ℕ) :
    ∃ n ≥ max N 3, c * Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
  have hdiv : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    hdiv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul : Tendsto (fun n : ℕ ↦ c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul c
  have hev := (hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop (max N 3))
  obtain ⟨n, ⟨hlt, hn⟩⟩ := hev.exists
  have hn3 : 3 ≤ n := (le_max_right N 3).trans hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  refine ⟨n, hn, ?_⟩
  have hscaled := mul_lt_mul_of_pos_right hlt hlog_pos
  have hlhs : c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
      c * Real.log (Real.log (n : ℝ)) := by
    rw [mul_assoc, div_mul_cancel₀ _ hlog_pos.ne']
  linarith

/-- For every real constant `c` and every irrational point `x ∈ [0, 1) \ ℚ`, there is no
digit-independent threshold `n₀ ≥ 1` above which the two-sided double-logarithmic error bound for
`cfLongestRun n m x` holds simultaneously for all digits `m ≥ 1`. -/
theorem not_exists_uniform_digit_threshold_cfLongestRun (c : ℝ) (x : UnitIrrational) :
    ¬ ∃ n₀ ≥ 1, ∀ n ≥ n₀, ∀ m ≥ 1,
      |(cfLongestRun n m x : ℝ) - Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m) := by
  rintro ⟨n₀, _, hbound⟩
  obtain ⟨n, hn_max, hlt_log⟩ := exists_nat_ge_mul_log_log_lt_half_log c n₀
  have hn₀ : n₀ ≤ n := (le_max_left n₀ 3).trans hn_max
  have hn3 : 3 ≤ n := (le_max_right n₀ 3).trans hn_max
  let m : ℕ := 1 + (Finset.Icc 1 n).sup (cfPartQuot x)
  have hm : 1 ≤ m := Nat.le_add_right 1 _
  have hrun_zero : cfLongestRun n m x = 0 := by
    rw [cfLongestRun_def, longestRun_eq_zero_iff]
    intro i hi
    rw [dynProcess_unitGaussMap_unitFirstDigit]
    have hi_le : cfPartQuot x i ≤ (Finset.Icc 1 n).sup (cfPartQuot x) :=
      Finset.le_sup (f := cfPartQuot x) hi
    omega
  have hspec := hbound n hn₀ m hm
  rw [hrun_zero, Nat.cast_zero, zero_sub, abs_neg] at hspec
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_τ_pos : 0 < Real.log (cfMetallicRatio m) :=
    Real.log_pos (one_lt_cfMetallicRatio hm)
  have hdiv_pos : 0 < Real.log (n : ℝ) / (2 * Real.log (cfMetallicRatio m)) := by positivity
  rw [abs_of_pos hdiv_pos,
    show Real.log (n : ℝ) / (2 * Real.log (cfMetallicRatio m)) =
      (Real.log (n : ℝ) / 2) / Real.log (cfMetallicRatio m) by ring,
    div_le_div_iff_of_pos_right hlog_τ_pos] at hspec
  linarith

/-- For every real constant `c`, the existence of a digit-uniform threshold `n₀ ≥ 1` in the
fixed-digit longest-run error bound fails to hold `unitGaussMeasure`-almost everywhere. -/
theorem not_ae_unitGaussMeasure_uniform_digit_threshold_cfLongestRun (c : ℝ) :
    ¬ (∀ᵐ x ∂unitGaussMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀, ∀ m ≥ 1,
      |(cfLongestRun n m x : ℝ) - Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)) := by
  intro hae
  obtain ⟨x, hx⟩ := hae.exists
  exact not_exists_uniform_digit_threshold_cfLongestRun c x hx

/-- For every real constant `c`, the existence of a digit-uniform threshold `n₀ ≥ 1` in the
fixed-digit longest-run error bound fails to hold `unitLebesgueMeasure`-almost everywhere. -/
theorem not_ae_unitLebesgueMeasure_uniform_digit_threshold_cfLongestRun (c : ℝ) :
    ¬ (∀ᵐ x ∂unitLebesgueMeasure, ∃ n₀ ≥ 1, ∀ n ≥ n₀, ∀ m ≥ 1,
      |(cfLongestRun n m x : ℝ) - Real.log n / (2 * Real.log (cfMetallicRatio m))| ≤
        c * Real.log (Real.log n) / Real.log (cfMetallicRatio m)) := by
  intro hae
  obtain ⟨x, hx⟩ := hae.exists
  exact not_exists_uniform_digit_threshold_cfLongestRun c x hx

end UniformThresholdCounterexample

end Papers.arxiv_2602_11462

end
