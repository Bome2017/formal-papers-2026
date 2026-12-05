module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_22666.Defs

import Papers.arxiv_2605_22666.AffineSampling

/-!
# Elementary Examples and Non-Examples of Holographic Functions

Concrete positive and negative benchmarks for $(k, \varepsilon)$-holography and identically
sampled $(k, \varepsilon)$-holography of fuzzy Boolean functions $f : \{0, 1\}^n \to [0, 1]$:

1. **Functions of weighted coordinate averages**: for any probability measure $\mu$ on
   $\{0, \ldots, n - 1\}$ and any $1$-Lipschitz map $\sigma : [0, 1] \to [0, 1]$, the function
   $x \mapsto \sigma(\sum_i \mu(\{i\}) x_i)$ is identically sampled $(r, \varepsilon)$-holographic
   (and hence $(r, \varepsilon)$-holographic) with
   $r = \max(1, \lceil (2 \varepsilon^2)^{-1} \log(2 / \varepsilon) \rceil)$ via Hoeffding
   concentration of the empirical coordinate mean.
2. **Small juntas**: any fuzzy Boolean function depending on at most $r$ coordinates
   $i_1, \ldots, i_r$ is $(r, \varepsilon)$-holographic for every $\varepsilon \ge 0$ via point-mass
   sampling measures, and identically sampled $(k, \varepsilon)$-holographic for $r > 0$ and
   $\varepsilon \in (0, 1)$ with coupon-collector sample bound
   $k = \max(1, \lceil r \log(r / \varepsilon) \rceil)$.
3. **Parity non-example**: the parity function $x \mapsto (x_1 + \cdots + x_n) \bmod 2$ is fuzzy
   Boolean and satisfies $f(x^{\oplus i}) = 1 - f(x)$, so it is **not**
   $(k, \varepsilon)$-holographic whenever $k < n$ and $\varepsilon < 1 / 2$ (with both thresholds
   $k < n$ and $\varepsilon < 1 / 2$ sharp).

## Main declarations

- **Weighted coordinate averages (`BooleanFunction`)**:
  `BooleanFunction.weightedCoordAvg`, `BooleanFunction.weightedCoordAvg_def`,
  `BooleanFunction.weightedCoordAvg_eq_sum`, `BooleanFunction.weightedAvgSampleCount`,
  `BooleanFunction.weightedAvgSampleCount_def`, `BooleanFunction.weightedAvgSampleCount_pos`,
  `BooleanFunction.isFuzzyBoolean_weightedCoordAvg`,
  `BooleanFunction.isIdSampledHolographic_weightedCoordAvg`,
  `BooleanFunction.isHolographic_weightedCoordAvg`.
- **Small juntas (`BooleanFunction`)**:
  `BooleanFunction.DependsOnCoords`, `BooleanFunction.dependsOnCoords_def`,
  `BooleanFunction.dependsOnCoords_iff_exists_comp`,
  `BooleanFunction.DependsOnCoords.isHolographic`,
  `BooleanFunction.juntaSampleCount`, `BooleanFunction.juntaSampleCount_def`,
  `BooleanFunction.juntaSampleCount_pos`,
  `BooleanFunction.DependsOnCoords.isIdSampledHolographic`.
- **Parity non-example (`BooleanFunction`)**:
  `BooleanFunction.parityFun`, `BooleanFunction.parityFun_def`,
  `BooleanFunction.isFuzzyBoolean_parityFun`, `BooleanFunction.parityFun_update_not`,
  `BooleanFunction.not_isHolographic_parityFun`,
  `BooleanFunction.isHolographic_parityFun_self`,
  `BooleanFunction.isHolographic_parityFun_of_one_half_le`.

## Source correspondence

- `holoarxiv.tex` (`arXiv:2605.22666v1`), Section 2
  (`Elementary examples`, lines 236–268):
  - Example 2.1 (`Functions of weighted coordinate averages`, lines 238–254):
    `BooleanFunction.weightedCoordAvg`, `BooleanFunction.weightedAvgSampleCount`,
    `BooleanFunction.isIdSampledHolographic_weightedCoordAvg`,
    `BooleanFunction.isHolographic_weightedCoordAvg`.
  - Example 2.2 (`Small juntas`, lines 257–259):
    `BooleanFunction.DependsOnCoords`, `BooleanFunction.DependsOnCoords.isHolographic`,
    `BooleanFunction.juntaSampleCount`,
    `BooleanFunction.DependsOnCoords.isIdSampledHolographic`.
  - Example 2.3 (`A non-example`, lines 261–267):
    `BooleanFunction.parityFun`, `BooleanFunction.parityFun_update_not`,
    `BooleanFunction.not_isHolographic_parityFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BooleanFunction

open scoped BigOperators NNReal

/-! ### 1. Functions of Weighted Coordinate Averages -/

section WeightedCoordAvg

/-- Function of a weighted coordinate average `x ↦ σ (∫ i, boolToReal (x i) ∂μ)` on `{0, 1}^n`
with respect to a measure `μ` on `Fin n` and transfer function `σ : ℝ → ℝ`. -/
noncomputable def weightedCoordAvg {n : ℕ} (μ : MeasureTheory.Measure (Fin n)) (σ : ℝ → ℝ)
    (x : Fin n → Bool) : ℝ :=
  σ (∫ i : Fin n, boolToReal (x i) ∂μ)

lemma weightedCoordAvg_def {n : ℕ} (μ : MeasureTheory.Measure (Fin n)) (σ : ℝ → ℝ)
    (x : Fin n → Bool) :
    weightedCoordAvg μ σ x = σ (∫ i : Fin n, boolToReal (x i) ∂μ) := rfl

/-- For any finite measure `μ` on `Fin n`, `weightedCoordAvg μ σ x` equals `σ` evaluated at the
finite weighted sum `∑ i, μ.real {i} * boolToReal (x i)`. -/
theorem weightedCoordAvg_eq_sum {n : ℕ} (μ : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsFiniteMeasure μ] (σ : ℝ → ℝ) (x : Fin n → Bool) :
    weightedCoordAvg μ σ x = σ (∑ i : Fin n, μ.real {i} * boolToReal (x i)) := by
  rw [weightedCoordAvg_def,
    MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [smul_eq_mul]

/-- Explicit Hoeffding sample-count bound `max 1 ⌈(2 * ε ^ 2)⁻¹ * Real.log (2 / ε)⌉₊` for
functions of weighted coordinate averages. -/
noncomputable def weightedAvgSampleCount (ε : ℝ) : ℕ :=
  max 1 ⌈(2 * ε ^ 2)⁻¹ * Real.log (2 / ε)⌉₊

lemma weightedAvgSampleCount_def (ε : ℝ) :
    weightedAvgSampleCount ε = max 1 ⌈(2 * ε ^ 2)⁻¹ * Real.log (2 / ε)⌉₊ := rfl

/-- `weightedAvgSampleCount ε` is strictly positive for every `ε : ℝ`. -/
theorem weightedAvgSampleCount_pos (ε : ℝ) : 0 < weightedAvgSampleCount ε := by
  rw [weightedAvgSampleCount_def]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

private lemma integral_boolToReal_mem_Icc {n : ℕ} (μ : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsProbabilityMeasure μ] (x : Fin n → Bool) :
    (∫ i : Fin n, boolToReal (x i) ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [smul_eq_mul]
  constructor
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg MeasureTheory.measureReal_nonneg (boolToReal_nonneg (x i))
  · calc ∑ i : Fin n, μ.real {i} * boolToReal (x i)
        ≤ ∑ i : Fin n, μ.real {i} * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (boolToReal_le_one (x i))
            MeasureTheory.measureReal_nonneg
      _ = ∑ i : Fin n, μ.real {i} := by simp only [mul_one]
      _ = μ.real Set.univ := by
          rw [MeasureTheory.sum_measureReal_singleton]
          simp
      _ = 1 := MeasureTheory.probReal_univ

private lemma empirical_boolToReal_mem_Icc {r : ℕ} (hr : 0 < r) (α : Fin r → Bool) :
    ((r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (α j)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hr_pos.le)
      (Finset.sum_nonneg fun j _ ↦ boolToReal_nonneg (α j))
  · have hsum_le : ∑ j : Fin r, boolToReal (α j) ≤ (r : ℝ) := by
      calc ∑ j : Fin r, boolToReal (α j)
          ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ boolToReal_le_one (α j)
        _ = (r : ℝ) := by simp
    calc (r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (α j)
        ≤ (r : ℝ)⁻¹ * (r : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'

private lemma two_mul_exp_neg_weightedAvgSampleCount_le {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    2 * Real.exp (- 2 * (weightedAvgSampleCount ε : ℝ) * ε ^ 2) ≤ ε := by
  have hε0 : 0 < ε := hε.1
  have hceil : (2 * ε ^ 2)⁻¹ * Real.log (2 / ε) ≤ (weightedAvgSampleCount ε : ℝ) := by
    rw [weightedAvgSampleCount_def]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hfac_pos : 0 < 2 * ε ^ 2 := by positivity
  have hlog : Real.log (2 / ε) ≤ 2 * (weightedAvgSampleCount ε : ℝ) * ε ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hceil hfac_pos.le
    have hcancel : 2 * ε ^ 2 * ((2 * ε ^ 2)⁻¹ * Real.log (2 / ε)) = Real.log (2 / ε) := by
      field_simp [hε0.ne']
    linarith
  have hexp_arg : - 2 * (weightedAvgSampleCount ε : ℝ) * ε ^ 2 ≤ Real.log (ε / 2) := by
    have hneg := neg_le_neg hlog
    rw [← Real.log_inv (2 / ε), inv_div] at hneg
    linarith
  calc 2 * Real.exp (- 2 * (weightedAvgSampleCount ε : ℝ) * ε ^ 2)
      ≤ 2 * Real.exp (Real.log (ε / 2)) := by gcongr
    _ = 2 * (ε / 2) := by rw [Real.exp_log (by positivity)]
    _ = ε := by ring

/-- If `μ` is a probability measure on `Fin n` and `σ` maps `[0, 1]` into `[0, 1]`, then
`weightedCoordAvg μ σ` is fuzzy Boolean. -/
theorem isFuzzyBoolean_weightedCoordAvg {n : ℕ} (μ : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsProbabilityMeasure μ] {σ : ℝ → ℝ}
    (hσ_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ Set.Icc (0 : ℝ) 1) :
    IsFuzzyBoolean (weightedCoordAvg μ σ) := by
  rw [isFuzzyBoolean_iff]
  intro x
  rw [weightedCoordAvg_def]
  exact hσ_range _ (integral_boolToReal_mem_Icc μ x)

/-- If `μ` is a probability measure on `Fin n` and `σ : ℝ → ℝ` maps `[0, 1]` into `[0, 1]` and
is `1`-Lipschitz on `[0, 1]`, then `weightedCoordAvg μ σ` is identically sampled
`(weightedAvgSampleCount ε, ε)`-holographic for every `ε ∈ (0, 1)`. -/
theorem isIdSampledHolographic_weightedCoordAvg {n : ℕ} (μ : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsProbabilityMeasure μ] {σ : ℝ → ℝ}
    (hσ_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ Set.Icc (0 : ℝ) 1)
    (hσ_lip : LipschitzOnWith 1 σ (Set.Icc (0 : ℝ) 1)) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsIdSampledHolographic (weightedAvgSampleCount ε) ε (weightedCoordAvg μ σ) := by
  let r : ℕ := weightedAvgSampleCount ε
  have hr : 0 < r := weightedAvgSampleCount_pos ε
  rw [isIdSampledHolographic_def]
  refine ⟨μ, inferInstance,
    fun _ α ↦ σ ((r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (α j)),
    fun _ α ↦ hσ_range _ (empirical_boolToReal_mem_Icc hr α),
    fun x ↦ ?_⟩
  have hhoeff := ProbabilityTheory.one_sub_le_measureReal_pi_abs_inv_mul_sum_sub_integral_le
    hr (μ := μ) (x := fun i ↦ boolToReal (x i)) (fun i ↦ boolToReal_mem_Icc (x i)) hε.1.le
  have htail := two_mul_exp_neg_weightedAvgSampleCount_le hε
  have hsub :
      {s : Fin r → Fin n |
        |(r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (x (s j)) -
          ∫ i : Fin n, boolToReal (x i) ∂μ| ≤ ε} ⊆
      {s : Fin r → Fin n |
        |weightedCoordAvg μ σ x -
          σ ((r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal ((x ∘ s) j))| ≤ ε} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    rw [weightedCoordAvg_def]
    have hm_mem : (∫ i : Fin n, boolToReal (x i) ∂μ) ∈ Set.Icc (0 : ℝ) 1 :=
      integral_boolToReal_mem_Icc μ x
    have hms_mem : ((r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (x (s j))) ∈ Set.Icc (0 : ℝ) 1 :=
      empirical_boolToReal_mem_Icc hr (x ∘ s)
    have hlip := hσ_lip.dist_le_mul _ hm_mem _ hms_mem
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, Function.comp_apply] at hlip ⊢
    rw [abs_sub_comm] at hs
    exact hlip.trans hs
  calc 1 - ε ≤ 1 - 2 * Real.exp (- 2 * (r : ℝ) * ε ^ 2) := by linarith
    _ ≤ (MeasureTheory.Measure.pi (fun _ : Fin r ↦ μ)).real
          {s : Fin r → Fin n |
            |(r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal (x (s j)) -
              ∫ i : Fin n, boolToReal (x i) ∂μ| ≤ ε} := hhoeff
    _ ≤ (MeasureTheory.Measure.pi (fun _ : Fin r ↦ μ)).real
          {s : Fin r → Fin n |
            |weightedCoordAvg μ σ x -
              σ ((r : ℝ)⁻¹ * ∑ j : Fin r, boolToReal ((x ∘ s) j))| ≤ ε} :=
        MeasureTheory.measureReal_mono hsub

/-- If `μ` is a probability measure on `Fin n` and `σ : ℝ → ℝ` maps `[0, 1]` into `[0, 1]` and
is `1`-Lipschitz on `[0, 1]`, then `weightedCoordAvg μ σ` is
`(weightedAvgSampleCount ε, ε)`-holographic for every `ε ∈ (0, 1)`. -/
theorem isHolographic_weightedCoordAvg {n : ℕ} (μ : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsProbabilityMeasure μ] {σ : ℝ → ℝ}
    (hσ_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ Set.Icc (0 : ℝ) 1)
    (hσ_lip : LipschitzOnWith 1 σ (Set.Icc (0 : ℝ) 1)) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsHolographic (weightedAvgSampleCount ε) ε (weightedCoordAvg μ σ) :=
  (isIdSampledHolographic_weightedCoordAvg μ hσ_range hσ_lip hε).isHolographic

end WeightedCoordAvg

/-! ### 2. Small Juntas -/

section Juntas

/-- A function `f : (Fin n → Bool) → ℝ` depends only on the coordinate tuple
`coords : Fin r → Fin n` if inputs agreeing at every `coords j` have equal `f`-values. -/
def DependsOnCoords {n r : ℕ} (coords : Fin r → Fin n) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, (∀ j : Fin r, x (coords j) = y (coords j)) → f x = f y

lemma dependsOnCoords_def {n r : ℕ} (coords : Fin r → Fin n) (f : (Fin n → Bool) → ℝ) :
    DependsOnCoords coords f =
      (∀ x y : Fin n → Bool, (∀ j : Fin r, x (coords j) = y (coords j)) → f x = f y) := rfl

/-- `DependsOnCoords coords f` holds if and only if `f` factors through coordinate restriction
`x ↦ x ∘ coords` via some function `g : (Fin r → Bool) → ℝ`. -/
theorem dependsOnCoords_iff_exists_comp {n r : ℕ} (coords : Fin r → Fin n)
    (f : (Fin n → Bool) → ℝ) :
    DependsOnCoords coords f ↔ ∃ g : (Fin r → Bool) → ℝ, ∀ x, f x = g (x ∘ coords) := by
  rw [dependsOnCoords_def]
  constructor
  · intro hdep
    classical
    refine ⟨fun α ↦ if h : ∃ x : Fin n → Bool, x ∘ coords = α then f h.choose else 0, fun x ↦ ?_⟩
    have hex : ∃ y : Fin n → Bool, y ∘ coords = x ∘ coords := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hdep x hex.choose fun j ↦ (congr_fun hex.choose_spec j).symm
  · rintro ⟨g, hg⟩ x y hxy
    have hcomp : x ∘ coords = y ∘ coords := funext hxy
    rw [hg x, hg y, hcomp]

/-- Any fuzzy Boolean function depending on at most `r` coordinates `coords : Fin r → Fin n` is
`(r, ε)`-holographic for every `ε ≥ 0` via Dirac point-mass sampling measures. -/
theorem DependsOnCoords.isHolographic {n r : ℕ} {coords : Fin r → Fin n}
    {f : (Fin n → Bool) → ℝ} (hdep : DependsOnCoords coords f) (hf : IsFuzzyBoolean f)
    {ε : ℝ} (hε : 0 ≤ ε) : IsHolographic r ε f := by
  obtain ⟨g, hg⟩ := (dependsOnCoords_iff_exists_comp coords f).mp hdep
  rw [isFuzzyBoolean_iff] at hf
  rw [isHolographic_def]
  let μ : Fin r → MeasureTheory.Measure (Fin n) := fun j ↦ MeasureTheory.Measure.dirac (coords j)
  have hμ : ∀ j : Fin r, MeasureTheory.IsProbabilityMeasure (μ j) :=
    fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure
  refine ⟨μ, hμ, fun _ α ↦ NeuralNetwork.clipIcc (g α),
    fun _ α ↦ NeuralNetwork.clipIcc_mem_Icc (g α), fun x ↦ ?_⟩
  have hsing : ({coords} : Set (Fin r → Fin n)) ⊆
      {s : Fin r → Fin n | |f x - NeuralNetwork.clipIcc (g (x ∘ s))| ≤ ε} := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs, Set.mem_ofPred_eq, ← hg x,
      NeuralNetwork.clipIcc_of_mem_Icc (hf x), sub_self, abs_zero]
    exact hε
  have hmeas_one : (MeasureTheory.Measure.pi μ).real ({coords} : Set (Fin r → Fin n)) = 1 := by
    rw [measureReal_pi_singleton]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [μ, MeasureTheory.measureReal_def]
  calc 1 - ε ≤ 1 := by linarith
    _ = (MeasureTheory.Measure.pi μ).real ({coords} : Set (Fin r → Fin n)) := hmeas_one.symm
    _ ≤ (MeasureTheory.Measure.pi μ).real
          {s : Fin r → Fin n | |f x - NeuralNetwork.clipIcc (g (x ∘ s))| ≤ ε} :=
        MeasureTheory.measureReal_mono hsing

/-- Coupon-collector sample-count bound `max 1 ⌈(r : ℝ) * Real.log ((r : ℝ) / ε)⌉₊` for
identically sampled holography of an `r`-junta. -/
noncomputable def juntaSampleCount (r : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈(r : ℝ) * Real.log ((r : ℝ) / ε)⌉₊

lemma juntaSampleCount_def (r : ℕ) (ε : ℝ) :
    juntaSampleCount r ε = max 1 ⌈(r : ℝ) * Real.log ((r : ℝ) / ε)⌉₊ := rfl

/-- `juntaSampleCount r ε` is strictly positive for every `r : ℕ` and `ε : ℝ`. -/
theorem juntaSampleCount_pos (r : ℕ) (ε : ℝ) : 0 < juntaSampleCount r ε := by
  rw [juntaSampleCount_def]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

private lemma one_sub_div_pow_juntaSampleCount_le {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {p : ℝ} (hp_lo : (1 : ℝ) / (r : ℝ) ≤ p) (hp_hi : p ≤ 1) :
    (1 - p) ^ juntaSampleCount r ε ≤ ε / (r : ℝ) := by
  let k : ℕ := juntaSampleCount r ε
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hε0 : 0 < ε := hε.1
  have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi
  have h1p_exp : 1 - p ≤ Real.exp (- (1 / (r : ℝ))) := by
    have hstep : 1 - p ≤ - (1 / (r : ℝ)) + 1 := by linarith
    exact hstep.trans (Real.add_one_le_exp (- (1 / (r : ℝ))))
  have hpow : (1 - p) ^ k ≤ Real.exp (- (k : ℝ) / (r : ℝ)) := by
    calc (1 - p) ^ k
        ≤ (Real.exp (- (1 / (r : ℝ)))) ^ k := pow_le_pow_left₀ h1p_nonneg h1p_exp k
      _ = Real.exp ((k : ℝ) * (- (1 / (r : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (- (k : ℝ) / (r : ℝ)) := by ring_nf
  have hceil : (r : ℝ) * Real.log ((r : ℝ) / ε) ≤ (k : ℝ) := by
    dsimp only [k]
    rw [juntaSampleCount_def]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hlog : Real.log ((r : ℝ) / ε) ≤ (k : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hr_pos).mpr (by linarith)
  have hexp_arg : - (k : ℝ) / (r : ℝ) ≤ Real.log (ε / (r : ℝ)) := by
    have hneg := neg_le_neg hlog
    rw [← Real.log_inv ((r : ℝ) / ε), inv_div, ← neg_div] at hneg
    exact hneg
  calc (1 - p) ^ k
      ≤ Real.exp (- (k : ℝ) / (r : ℝ)) := hpow
    _ ≤ Real.exp (Real.log (ε / (r : ℝ))) := Real.exp_le_exp.mpr hexp_arg
    _ = ε / (r : ℝ) := Real.exp_log (div_pos hε0 hr_pos)

/-- Coupon-collector identically sampled holography for juntas: if `0 < r`, `ε ∈ (0, 1)`, and
`f` is a fuzzy Boolean function depending only on `coords : Fin r → Fin n`, then `f` is
identically sampled `(juntaSampleCount r ε, ε)`-holographic. -/
theorem DependsOnCoords.isIdSampledHolographic {n r : ℕ} {coords : Fin r → Fin n}
    {f : (Fin n → Bool) → ℝ} (hdep : DependsOnCoords coords f) (hf : IsFuzzyBoolean f)
    (hr : 0 < r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsIdSampledHolographic (juntaSampleCount r ε) ε f := by
  classical
  obtain ⟨g, hg⟩ := (dependsOnCoords_iff_exists_comp coords f).mp hdep
  rw [isFuzzyBoolean_iff] at hf
  rw [isIdSampledHolographic_def]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let k : ℕ := juntaSampleCount r ε
  let w : Fin n → ℝ := fun i ↦
    ((Finset.univ.filter (fun j : Fin r ↦ coords j = i)).card : ℝ) / (r : ℝ)
  have hw_nonneg : ∀ i : Fin n, 0 ≤ w i :=
    fun _ ↦ div_nonneg (Nat.cast_nonneg _) hr_pos.le
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hcard_sum :
        ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin r ↦ coords j = i)).card : ℝ) = (r : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      simp
    rw [hcard_sum, div_self hr_pos.ne']
  let μ : MeasureTheory.Measure (Fin n) := probMeasureOfWeights w hw_nonneg hw_sum
  let recon : (Fin k → Fin n) → (Fin k → Bool) → Fin r → Bool :=
    fun s α j ↦ if h : ∃ m : Fin k, s m = coords j then α h.choose else false
  let fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ :=
    fun s α ↦ NeuralNetwork.clipIcc (g (recon s α))
  refine ⟨μ, inferInstance, fs, fun s α ↦ NeuralNetwork.clipIcc_mem_Icc _, fun x ↦ ?_⟩
  let P : MeasureTheory.Measure (Fin k → Fin n) := MeasureTheory.Measure.pi (fun _ : Fin k ↦ μ)
  let G : Set (Fin k → Fin n) := {s | ∀ j : Fin r, ∃ m : Fin k, s m = coords j}
  have hG_sub : G ⊆ {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε} := by
    intro s hs
    rw [Set.mem_ofPred_eq]
    have hrecon : recon s (x ∘ s) = x ∘ coords := by
      ext j
      dsimp only [recon]
      simp only [hs j, ↓reduceDIte, Function.comp_apply, (hs j).choose_spec]
    dsimp only [fs]
    rw [hrecon, ← hg x, NeuralNetwork.clipIcc_of_mem_Icc (hf x), sub_self, abs_zero]
    exact hε.1.le
  have hGc_eq : Gᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin r)),
      {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j} := by
    ext s
    simp [G]
  have hmiss : ∀ j : Fin r,
      P.real {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j} ≤ ε / (r : ℝ) := by
    intro j
    have hpi_set : {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j} =
        Set.univ.pi (fun _ : Fin k ↦ ({coords j}ᶜ : Set (Fin n))) := by
      ext s
      simp
    have hpi_val : P.real {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j} =
        (1 - μ.real {coords j}) ^ k := by
      rw [hpi_set, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← MeasureTheory.measureReal_def,
        MeasureTheory.probReal_compl_eq_one_sub (measurableSet_singleton (coords j))]
    rw [hpi_val]
    have hp_lo : (1 : ℝ) / (r : ℝ) ≤ μ.real {coords j} := by
      rw [probMeasureOfWeights_real_singleton]
      dsimp only [w]
      have h1 : (1 : ℕ) ≤ (Finset.univ.filter (fun l : Fin r ↦ coords l = coords j)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      have h1r : (1 : ℝ) ≤ ((Finset.univ.filter (fun l : Fin r ↦ coords l = coords j)).card : ℝ) :=
        Nat.one_le_cast.mpr h1
      exact div_le_div_of_nonneg_right h1r hr_pos.le
    have hp_hi : μ.real {coords j} ≤ 1 :=
      (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
    exact one_sub_div_pow_juntaSampleCount_le hr hε hp_lo hp_hi
  have hGc_le : P.real Gᶜ ≤ ε := by
    rw [hGc_eq]
    calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin r)),
            {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j})
        ≤ ∑ j : Fin r, P.real {s : Fin k → Fin n | ∀ m : Fin k, s m ≠ coords j} :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin r, (ε / (r : ℝ)) := Finset.sum_le_sum fun j _ ↦ hmiss j
      _ = (r : ℝ) * (ε / (r : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε hr_pos.ne'
  have hG_compl : P.real Gᶜ = 1 - P.real G :=
    MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hG_ge : 1 - ε ≤ P.real G := by linarith
  exact hG_ge.trans (MeasureTheory.measureReal_mono hG_sub)

end Juntas

/-! ### 3. Parity Non-Example -/

section Parity

/-- Real-valued parity function on `{0, 1}^n`: `1` if the number of `true` coordinates is odd,
and `0` otherwise. -/
def parityFun (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if Odd (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card then 1 else 0

lemma parityFun_def (n : ℕ) (x : Fin n → Bool) :
    parityFun n x =
      if Odd (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card then 1 else 0 := rfl

/-- `parityFun n` is fuzzy Boolean for every `n : ℕ`. -/
theorem isFuzzyBoolean_parityFun (n : ℕ) : IsFuzzyBoolean (parityFun n) := by
  rw [isFuzzyBoolean_iff]
  intro x
  rw [parityFun_def]
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- `parityFun n x` takes values in `{0, 1}`. -/
lemma parityFun_eq_zero_or_one {n : ℕ} (x : Fin n → Bool) :
    parityFun n x = 0 ∨ parityFun n x = 1 := by
  rw [parityFun_def]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Flipping any single bit `i : Fin n` switches `parityFun n` to `1 - parityFun n`. -/
theorem parityFun_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parityFun n (Function.update x i (!x i)) = 1 - parityFun n x := by
  rw [parityFun_def, parityFun_def]
  set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ x j = true)
  cases hxi : x i with
  | false =>
    have hi_notMem : i ∉ S := by simp [S, hxi]
    have hfilter : Finset.univ.filter
        (fun j : Fin n ↦ Function.update x i (!false) j = true) = insert i S := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [S, hxi]
      · simp [S, hji]
    rw [hfilter, Finset.card_insert_of_notMem hi_notMem]
    by_cases hodd : Odd S.card <;> simp [Nat.odd_add_one, hodd]
  | true =>
    have hi_mem : i ∈ S := by simp [S, hxi]
    have hfilter : Finset.univ.filter
        (fun j : Fin n ↦ Function.update x i (!true) j = true) = S.erase i := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [S, hxi]
      · simp [S, hji]
    have hcard : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi_mem).symm
    rw [hfilter, hcard]
    by_cases hodd : Odd (S.erase i).card <;> simp [Nat.odd_add_one, hodd]

private lemma two_mul_card_good_parityFun_le {k n : ℕ} {ε : ℝ} (hkn : k < n) (hε : ε < 1 / 2)
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ) (s : Fin k → Fin n) :
    2 * (Finset.univ.filter (fun x : Fin n → Bool ↦
      |parityFun n x - fs s (x ∘ s)| ≤ ε)).card ≤ 2 ^ n := by
  classical
  have himg_lt : (Finset.univ.image s).card < (Finset.univ : Finset (Fin n)).card := by
    calc (Finset.univ.image s).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ < n := hkn
      _ = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  have hs_ne : ∀ j : Fin k, s j ≠ i₀ := by
    intro j hjeq
    exact hi₀ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjeq⟩)
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hflip_invol : Function.Involutive flip := by
    intro x
    ext j
    by_cases hji : j = i₀
    · subst hji
      simp [flip]
    · simp [flip, Function.update_of_ne hji]
  have hflip_comp : ∀ x : Fin n → Bool, (flip x) ∘ s = x ∘ s := by
    intro x
    ext j
    simp [flip, Function.update_of_ne (hs_ne j)]
  let G : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool ↦ |parityFun n x - fs s (x ∘ s)| ≤ ε)
  have hdisj : Disjoint G (G.image flip) := by
    refine Finset.disjoint_left.mpr fun y hyG hyImg ↦ ?_
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hyImg
    have hx_le : |parityFun n x - fs s (x ∘ s)| ≤ ε := (Finset.mem_filter.mp hxG).2
    have hfx_le : |parityFun n (flip x) - fs s ((flip x) ∘ s)| ≤ ε :=
      (Finset.mem_filter.mp hyG).2
    rw [hflip_comp x, parityFun_update_not x i₀] at hfx_le
    rcases parityFun_eq_zero_or_one x with hp0 | hp1
    · rw [hp0] at hx_le hfx_le
      linarith [(abs_le.mp hx_le).1, (abs_le.mp hfx_le).2]
    · rw [hp1] at hx_le hfx_le
      linarith [(abs_le.mp hx_le).2, (abs_le.mp hfx_le).1]
  calc 2 * G.card
      = G.card + G.card := two_mul G.card
    _ = G.card + (G.image flip).card := by
        rw [Finset.card_image_of_injective G hflip_invol.injective]
    _ = (G ∪ G.image flip).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

/-- **Parity is not holographic**: whenever `k < n` and `ε < 1 / 2`, the parity function
`parityFun n` is not `(k, ε)`-holographic. -/
theorem not_isHolographic_parityFun {k n : ℕ} {ε : ℝ} (hkn : k < n) (hε : ε < 1 / 2) :
    ¬ IsHolographic k ε (parityFun n) := by
  classical
  rw [isHolographic_def]
  rintro ⟨μ, hμ, fs, -, hprob⟩
  have hμ_inst : ∀ j : Fin k, MeasureTheory.IsProbabilityMeasure (μ j) := hμ
  rcases lt_or_ge ε 0 with hε_neg | hε_nonneg
  · let x₀ : Fin n → Bool := fun _ ↦ false
    have hempty : {s : Fin k → Fin n | |parityFun n x₀ - fs s (x₀ ∘ s)| ≤ ε} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε_neg.trans_le (abs_nonneg _)
    have h0 := hprob x₀
    rw [hempty, MeasureTheory.measureReal_empty] at h0
    linarith
  · let w : (Fin k → Fin n) → ℝ := fun s ↦ ∏ j : Fin k, (μ j).real {s j}
    have hw_nonneg : ∀ s : Fin k → Fin n, 0 ≤ w s :=
      fun s ↦ Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
    have hw_sum : ∑ s : Fin k → Fin n, w s = 1 := by
      have huniv := measureReal_pi_eq_sum μ (Set.univ : Set (Fin k → Fin n))
      rw [MeasureTheory.probReal_univ] at huniv
      simpa [w] using huniv.symm
    have hpoint : ∀ x : Fin n → Bool,
        1 - ε ≤ ∑ s : Fin k → Fin n,
          if |parityFun n x - fs s (x ∘ s)| ≤ ε then w s else 0 := by
      intro x
      have hx := hprob x
      rw [measureReal_pi_eq_sum] at hx
      refine hx.trans (le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_))
      by_cases hs : |parityFun n x - fs s (x ∘ s)| ≤ ε <;> simp [hs, w]
    have hsum_lower : ((2 : ℝ) ^ n) * (1 - ε) ≤
        ∑ x : Fin n → Bool, ∑ s : Fin k → Fin n,
          if |parityFun n x - fs s (x ∘ s)| ≤ ε then w s else 0 := by
      calc ((2 : ℝ) ^ n) * (1 - ε)
          = ∑ _x : Fin n → Bool, (1 - ε) := by
            rw [Finset.sum_const, Finset.card_univ]
            simp
        _ ≤ ∑ x : Fin n → Bool, ∑ s : Fin k → Fin n,
              if |parityFun n x - fs s (x ∘ s)| ≤ ε then w s else 0 :=
            Finset.sum_le_sum fun x _ ↦ hpoint x
    have hsum_upper :
        (∑ x : Fin n → Bool, ∑ s : Fin k → Fin n,
          if |parityFun n x - fs s (x ∘ s)| ≤ ε then w s else 0) ≤ ((2 : ℝ) ^ n) / 2 := by
      rw [Finset.sum_comm]
      calc ∑ s : Fin k → Fin n, ∑ x : Fin n → Bool,
              (if |parityFun n x - fs s (x ∘ s)| ≤ ε then w s else 0)
          = ∑ s : Fin k → Fin n,
              ((Finset.univ.filter (fun x : Fin n → Bool ↦
                |parityFun n x - fs s (x ∘ s)| ≤ ε)).card : ℝ) * w s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s : Fin k → Fin n, (((2 : ℝ) ^ n) / 2) * w s := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hcard_nat := two_mul_card_good_parityFun_le hkn hε fs s
            have hcard_real :
                2 * ((Finset.univ.filter (fun x : Fin n → Bool ↦
                  |parityFun n x - fs s (x ∘ s)| ≤ ε)).card : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast hcard_nat
            exact mul_le_mul_of_nonneg_right (by linarith) (hw_nonneg s)
        _ = (((2 : ℝ) ^ n) / 2) * ∑ s : Fin k → Fin n, w s := (Finset.mul_sum _ _ _).symm
        _ = ((2 : ℝ) ^ n) / 2 := by rw [hw_sum, mul_one]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith [hsum_lower.trans hsum_upper, hε_nonneg]

/-- Sharpness of `k < n` in `not_isHolographic_parityFun`: `parityFun n` is `(n, ε)`-holographic
for every `n : ℕ` and `ε ≥ 0`. -/
theorem isHolographic_parityFun_self (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsHolographic n ε (parityFun n) := by
  have hdep : DependsOnCoords (id : Fin n → Fin n) (parityFun n) := by
    rw [dependsOnCoords_def]
    intro x y hxy
    congr 1
    exact funext hxy
  exact hdep.isHolographic (isFuzzyBoolean_parityFun n) hε

/-- Sharpness of `ε < 1 / 2` in `not_isHolographic_parityFun`: for `NeZero n` and `1 / 2 ≤ ε`,
`parityFun n` is `(k, ε)`-holographic for every `k : ℕ` via the constant `1 / 2` estimator. -/
theorem isHolographic_parityFun_of_one_half_le {k n : ℕ} [NeZero n] {ε : ℝ}
    (hε : 1 / 2 ≤ ε) : IsHolographic k ε (parityFun n) := by
  rw [isHolographic_def]
  let μ : Fin k → MeasureTheory.Measure (Fin n) := fun _ ↦ MeasureTheory.Measure.dirac 0
  have hμ : ∀ j : Fin k, MeasureTheory.IsProbabilityMeasure (μ j) :=
    fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure
  refine ⟨μ, hμ, fun _ _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun x ↦ ?_⟩
  have huniv : {s : Fin k → Fin n | |parityFun n x - 1 / 2| ≤ ε} = Set.univ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases parityFun_eq_zero_or_one x with hp0 | hp1
    · rw [hp0]
      exact (by norm_num : |(0 : ℝ) - 1 / 2| ≤ 1 / 2).trans hε
    · rw [hp1]
      exact (by norm_num : |(1 : ℝ) - 1 / 2| ≤ 1 / 2).trans hε
  rw [huniv, MeasureTheory.probReal_univ]
  linarith

end Parity

end BooleanFunction
