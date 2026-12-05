module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Core Lattice Grid, Quantized Gaussian Measure, and Functional Definitions

This module sets up the core probabilistic objects from Section 1.3 of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`):

## Main declarations

* `Papers.arxiv_2608_16144.latticePoint` ($x_{n,k} = (na + kh)/\sqrt{n}$),
  `Papers.arxiv_2608_16144.latticeSpanN` ($\delta_n = h/\sqrt{n}$), and
  `Papers.arxiv_2608_16144.stdGaussianPDF` ($\varphi$).
* `Papers.arxiv_2608_16144.quantizedGaussianWeight` ($q_{n,k}$),
  `Papers.arxiv_2608_16144.quantizedGaussianMassSum` ($Q_n$), and
  `Papers.arxiv_2608_16144.quantizedGaussianMeasure` ($Z_n$), with summability, positivity,
  probability-measure, and lattice-law properties.
* `Papers.arxiv_2608_16144.normalizedSum` ($S_n$),
  `Papers.arxiv_2608_16144.normalizedSumLaw`, `Papers.arxiv_2608_16144.sumMass` ($p_{n,k}$),
  `Papers.arxiv_2608_16144.renyiSumA` ($A_{n,\alpha}$), and
  `Papers.arxiv_2608_16144.supRatioGamma` ($\Gamma_n$).

## Source correspondence

* Section 1.3 (`sec:1.3`) of `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Lattice Grid and Quantized Gaussian Measure `Z_n` -/

/-- Lattice support point `x_{n,k} = (n * a + k * h) / √n` of the normalized sum `S_n`. -/
def latticePoint (a h : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n

/-- Definitional unfolding of `latticePoint`. -/
theorem latticePoint_def (a h : ℝ) (n : ℕ) (k : ℤ) :
    latticePoint a h n k = ((n : ℝ) * a + (k : ℝ) * h) / Real.sqrt n := rfl

/-- Lattice span `δ_n = h / √n` of the normalized sum `S_n`. -/
def latticeSpanN (h : ℝ) (n : ℕ) : ℝ := h / Real.sqrt n

/-- Definitional unfolding of `latticeSpanN`. -/
theorem latticeSpanN_def (h : ℝ) (n : ℕ) : latticeSpanN h n = h / Real.sqrt n := rfl

/-- Decomposition `x_{n,k} = (n * a / √n) + k * δ_n`. -/
theorem latticePoint_eq_add (a h : ℝ) (n : ℕ) (k : ℤ) :
    latticePoint a h n k = ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n := by
  simp only [latticePoint_def, latticeSpanN_def]; ring

/-- At `n = 1`, `latticePoint a h 1 k = a + k * h`. -/
@[simp] theorem latticePoint_one (a h : ℝ) (k : ℤ) :
    latticePoint a h 1 k = a + (k : ℝ) * h := by
  simp [latticePoint_def]

/-- At `n = 1`, `latticeSpanN h 1 = h`. -/
@[simp] theorem latticeSpanN_one (h : ℝ) : latticeSpanN h 1 = h := by
  simp [latticeSpanN_def]

/-- Strict positivity of `latticeSpanN h n` when `0 < h` and `0 < n`. -/
theorem latticeSpanN_pos {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) : 0 < latticeSpanN h n :=
  div_pos hh (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

/-- Adjacent lattice spacing `x_{n,k+1} - x_{n,k} = δ_n`. -/
theorem latticePoint_succ_sub (a h : ℝ) (n : ℕ) (k : ℤ) :
    latticePoint a h n (k + 1) - latticePoint a h n k = latticeSpanN h n := by
  simp only [latticePoint_def, latticeSpanN_def, Int.cast_add, Int.cast_one]; ring

/-- Injectivity of `k ↦ latticePoint a h n k` when `0 < h` and `0 < n`. -/
theorem latticePoint_injective {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    Function.Injective (latticePoint a h n) := by
  intro k₁ k₂ hk
  have hδ : latticeSpanN h n ≠ 0 := (latticeSpanN_pos hh hn).ne'
  rw [latticePoint_eq_add, latticePoint_eq_add] at hk
  exact Int.cast_injective (mul_right_cancel₀ hδ (add_left_cancel hk))

/-- Standard normal density `φ(x) = (2π)^(-1/2) * exp (-x^2 / 2)`. -/
def stdGaussianPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Definitional unfolding of `stdGaussianPDF`. -/
theorem stdGaussianPDF_def (x : ℝ) : stdGaussianPDF x = gaussianPDFReal 0 1 x := rfl

/-- Explicit exponential formula `φ(x) = (√(2π))⁻¹ * exp (-(x^2 / 2))`. -/
theorem stdGaussianPDF_eq (x : ℝ) :
    stdGaussianPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [stdGaussianPDF_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

/-- Strict positivity of `stdGaussianPDF`. -/
theorem stdGaussianPDF_pos (x : ℝ) : 0 < stdGaussianPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Nonnegativity of `stdGaussianPDF`. -/
theorem stdGaussianPDF_nonneg (x : ℝ) : 0 ≤ stdGaussianPDF x := (stdGaussianPDF_pos x).le

/-- Symmetry `φ(-x) = φ(x)`. -/
@[simp] theorem stdGaussianPDF_neg (x : ℝ) : stdGaussianPDF (-x) = stdGaussianPDF x := by
  simp [stdGaussianPDF_eq]

/-- `stdGaussianPDF` is antitone on `[0, ∞)`. -/
theorem stdGaussianPDF_antitoneOn : AntitoneOn stdGaussianPDF (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [stdGaussianPDF_eq, stdGaussianPDF_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]

/-- Unnormalized quantized Gaussian weight `q_{n,k} = δ_n * φ(x_{n,k})`. -/
def quantizedGaussianWeight (a h : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  latticeSpanN h n * stdGaussianPDF (latticePoint a h n k)

/-- Definitional unfolding of `quantizedGaussianWeight`. -/
theorem quantizedGaussianWeight_def (a h : ℝ) (n : ℕ) (k : ℤ) :
    quantizedGaussianWeight a h n k =
      latticeSpanN h n * stdGaussianPDF (latticePoint a h n k) := rfl

/-- Strict positivity of `quantizedGaussianWeight a h n k` when `0 < h` and `0 < n`. -/
theorem quantizedGaussianWeight_pos {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    0 < quantizedGaussianWeight a h n k :=
  mul_pos (latticeSpanN_pos hh hn) (stdGaussianPDF_pos _)

/-- Nonnegativity of `quantizedGaussianWeight a h n k` when `0 ≤ h`. -/
theorem quantizedGaussianWeight_nonneg {a h : ℝ} (hh : 0 ≤ h) (n : ℕ) (k : ℤ) :
    0 ≤ quantizedGaussianWeight a h n k :=
  mul_nonneg (div_nonneg hh (Real.sqrt_nonneg _)) (stdGaussianPDF_nonneg _)

/-- Total unnormalized mass `Q_n = ∑' k : ℤ, q_{n,k}`. -/
def quantizedGaussianMassSum (a h : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℤ, quantizedGaussianWeight a h n k

/-- Definitional unfolding of `quantizedGaussianMassSum`. -/
theorem quantizedGaussianMassSum_def (a h : ℝ) (n : ℕ) :
    quantizedGaussianMassSum a h n = ∑' k : ℤ, quantizedGaussianWeight a h n k := rfl

private lemma summable_exp_neg_sq_shift (α₀ δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (α₀ + (k : ℝ) * δ) ^ 2) := by
  let B : ℝ := 2 * (|α₀| / δ) + 1
  let r : ℝ := c * δ ^ 2 / 4
  have hr : 0 < r := by positivity
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-r)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hint_sum : Summable fun k : ℤ ↦ Real.exp (-r * |(k : ℝ)|) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine hgeom.congr fun k ↦ ?_
      rw [← Real.exp_nat_mul]
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), mul_comm]
    · refine hgeom.congr fun k ↦ ?_
      rw [← Real.exp_nat_mul]
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), mul_comm]
  let s : Finset ℤ := Finset.Icc (-⌈B⌉) ⌈B⌉
  have hdom : ∀ k : ℤ, k ∉ s →
      Real.exp (-c * (α₀ + (k : ℝ) * δ) ^ 2) ≤ Real.exp (-r * |(k : ℝ)|) := by
    intro k hk
    refine Real.exp_le_exp.mpr ?_
    have hgt : B < |(k : ℝ)| := by
      have hk_ceil : ⌈B⌉ < |k| := not_le.mp fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
      have hk' : (⌈B⌉ : ℝ) + 1 ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast (by omega : ⌈B⌉ + 1 ≤ |k|)
      have hB : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
      have hk_real : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
      linarith
    have htri : |(k : ℝ)| * δ - |α₀| ≤ |α₀ + (k : ℝ) * δ| := by
      have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * δ) (-α₀)
      rw [sub_neg_eq_add, abs_neg, add_comm ((k : ℝ) * δ) α₀, abs_mul, abs_of_pos hδ] at h1
      exact h1
    have hpos : |(k : ℝ)| * δ / 2 ≤ |α₀ + (k : ℝ) * δ| := by
      dsimp [B] at hgt
      nlinarith [div_mul_cancel₀ |α₀| hδ.ne']
    have hge1 : 1 ≤ |(k : ℝ)| := by
      have hB1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg (abs_nonneg α₀) hδ.le]
      linarith
    have hsq2 : (|(k : ℝ)| * δ / 2) ^ 2 ≤ (α₀ + (k : ℝ) * δ) ^ 2 := by
      rw [← sq_abs (α₀ + (k : ℝ) * δ)]
      exact pow_le_pow_left₀ (by positivity) hpos 2
    have hlin : |(k : ℝ)| ≤ |(k : ℝ)| ^ 2 := by nlinarith
    have hmul : r * |(k : ℝ)| ≤ c * (α₀ + (k : ℝ) * δ) ^ 2 := by
      calc r * |(k : ℝ)| = c * (δ ^ 2 / 4 * |(k : ℝ)|) := by dsimp [r]; ring
        _ ≤ c * (δ ^ 2 / 4 * |(k : ℝ)| ^ 2) := by gcongr
        _ = c * (|(k : ℝ)| * δ / 2) ^ 2 := by ring
        _ ≤ c * (α₀ + (k : ℝ) * δ) ^ 2 := by gcongr
    linarith
  have hsum_compl : Summable fun k : ℤ ↦
      if k ∈ s then (0 : ℝ) else Real.exp (-c * (α₀ + (k : ℝ) * δ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hint_sum
    split_ifs with hk
    · exact (Real.exp_pos _).le
    · exact hdom k hk
  have hfin : Summable fun k : ℤ ↦
      if k ∈ s then Real.exp (-c * (α₀ + (k : ℝ) * δ) ^ 2) else 0 :=
    summable_of_ne_finset_zero (s := s) fun k hk ↦ ite_eq_right hk
  exact (hfin.add hsum_compl).congr fun k ↦ by split_ifs <;> ring

private lemma summable_stdGaussianPDF_lattice_shift (α₀ δ : ℝ) (hδ : 0 < δ) :
    Summable fun k : ℤ ↦ stdGaussianPDF (α₀ + (k : ℝ) * δ) := by
  simp_rw [stdGaussianPDF_eq, show ∀ x : ℝ, -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 from
    fun x ↦ by ring]
  exact (summable_exp_neg_sq_shift α₀ δ (1 / 2) hδ (by norm_num)).mul_left _

/-- Summability of `k ↦ quantizedGaussianWeight a h n k` when `0 < h` and `0 < n`. -/
theorem summable_quantizedGaussianWeight {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    Summable (quantizedGaussianWeight a h n) := by
  have hfn : quantizedGaussianWeight a h n =
      fun k : ℤ ↦ latticeSpanN h n * stdGaussianPDF ((n : ℝ) * a / Real.sqrt n +
        (k : ℝ) * latticeSpanN h n) := by
    ext k; rw [quantizedGaussianWeight_def, latticePoint_eq_add]
  rw [hfn]
  exact (summable_stdGaussianPDF_lattice_shift ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n)
    (latticeSpanN_pos hh hn)).mul_left _

/-- Strict positivity of `quantizedGaussianMassSum a h n` when `0 < h` and `0 < n`. -/
theorem quantizedGaussianMassSum_pos {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    0 < quantizedGaussianMassSum a h n := by
  rw [quantizedGaussianMassSum_def]
  exact Summable.tsum_pos (summable_quantizedGaussianWeight hh hn)
    (fun k ↦ (quantizedGaussianWeight_pos hh hn k).le) 0 (quantizedGaussianWeight_pos hh hn 0)

/-- Quantized Gaussian probability measure `Z_n` supported on `L_n = {x_{n,k}}`. -/
def quantizedGaussianMeasure (a h : ℝ) (n : ℕ) : Measure ℝ :=
  Measure.sum fun k : ℤ ↦
    ENNReal.ofReal (quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n) •
      Measure.dirac (latticePoint a h n k)

/-- Definitional unfolding of `quantizedGaussianMeasure`. -/
theorem quantizedGaussianMeasure_def (a h : ℝ) (n : ℕ) :
    quantizedGaussianMeasure a h n =
      Measure.sum fun k : ℤ ↦
        ENNReal.ofReal (quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n) •
          Measure.dirac (latticePoint a h n k) := rfl

/-- Total mass of `quantizedGaussianMeasure a h n` is `1` when `0 < h` and `0 < n`. -/
theorem isProbabilityMeasure_quantizedGaussianMeasure {a h : ℝ} (hh : 0 < h) {n : ℕ}
    (hn : 0 < n) : IsProbabilityMeasure (quantizedGaussianMeasure a h n) := by
  refine ⟨?_⟩
  rw [quantizedGaussianMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hQ_pos : 0 < quantizedGaussianMassSum a h n := quantizedGaussianMassSum_pos hh hn
  have hsum : Summable fun k : ℤ ↦
      quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n :=
    (summable_quantizedGaussianWeight hh hn).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (quantizedGaussianWeight_pos hh hn k).le hQ_pos.le) hsum,
    tsum_div_const, ← quantizedGaussianMassSum_def, div_self hQ_pos.ne', ENNReal.ofReal_one]

/-- `quantizedGaussianMeasure a h n` is a lattice law on `(n * a / √n) + ℤ * δ_n`. -/
theorem isLatticeLaw_quantizedGaussianMeasure {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    IsLatticeLaw (quantizedGaussianMeasure a h n)
      ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) := by
  rw [isLatticeLaw_iff]
  refine ⟨latticeSpanN_pos hh hn, ?_⟩
  let R : Set ℝ := Set.range fun k : ℤ ↦ ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n
  have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
  rw [quantizedGaussianMeasure_def, Measure.sum_apply _ hR_meas.compl]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  have hk_mem : latticePoint a h n k ∈ R := ⟨k, (latticePoint_eq_add a h n k).symm⟩
  simp [Measure.dirac_apply' _ hR_meas.compl, hk_mem]

/-- Exact singleton mass `(Z_n) {x_{n,k}} = ENNReal.ofReal (q_{n,k} / Q_n)`. -/
theorem quantizedGaussianMeasure_singleton {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    quantizedGaussianMeasure a h n {latticePoint a h n k} =
      ENNReal.ofReal (quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n) := by
  rw [quantizedGaussianMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  have hinj := latticePoint_injective (a := a) hh hn
  rw [tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro j hj
    have hne : latticePoint a h n j ≠ latticePoint a h n k := hinj.ne hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm]

/-- Real singleton mass `(Z_n).real {x_{n,k}} = q_{n,k} / Q_n`. -/
theorem quantizedGaussianMeasure_real_singleton {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (k : ℤ) :
    (quantizedGaussianMeasure a h n).real {latticePoint a h n k} =
      quantizedGaussianWeight a h n k / quantizedGaussianMassSum a h n := by
  rw [measureReal_def, quantizedGaussianMeasure_singleton hh hn k, ENNReal.toReal_ofReal]
  exact div_nonneg (quantizedGaussianWeight_pos hh hn k).le
    (quantizedGaussianMassSum_pos hh hn).le

/-- Every lattice point `x_{n,k}` has strictly positive mass under `Z_n`. -/
theorem quantizedGaussianMeasure_singleton_ne_zero {a h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (k : ℤ) : quantizedGaussianMeasure a h n {latticePoint a h n k} ≠ 0 := by
  rw [quantizedGaussianMeasure_singleton hh hn k]
  exact (ENNReal.ofReal_pos.mpr (div_pos (quantizedGaussianWeight_pos hh hn k)
    (quantizedGaussianMassSum_pos hh hn))).ne'

/-! ### 2. Normalized Sums, Masses, `A_{n,α}`, and `Γ_n` -/

/-- Normalized partial sum `S_n = (X_0 + ⋯ + X_{n-1}) / √n`. -/
def normalizedSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n

/-- Definitional unfolding of `normalizedSum`. -/
theorem normalizedSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    normalizedSum X n ω = (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n := rfl

/-- Pushforward probability law `P.map (normalizedSum X n)` on `ℝ`. -/
def normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) : Measure ℝ := P.map (normalizedSum X n)

/-- Definitional unfolding of `normalizedSumLaw`. -/
theorem normalizedSumLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) : normalizedSumLaw P X n = P.map (normalizedSum X n) := rfl

/-- `normalizedSumLaw` is a probability measure whenever `P` is a probability measure and `X` is
a.e. measurable. -/
theorem isProbabilityMeasure_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    IsProbabilityMeasure (normalizedSumLaw P X n) := by
  have hm : AEMeasurable (normalizedSum X n) P := by
    rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
      funext (normalizedSum_def X n)]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
  rw [normalizedSumLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance

/-- Point mass `p_{n,k} = P(S_n = x_{n,k})`. -/
def sumMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) (k : ℤ) : ℝ :=
  (normalizedSumLaw P X n).real {latticePoint a h n k}

/-- Definitional unfolding of `sumMass`. -/
theorem sumMass_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) (k : ℤ) :
    sumMass P X a h n k = (normalizedSumLaw P X n).real {latticePoint a h n k} := rfl

/-- `sumMass P X a h n k = P.real {ω | normalizedSum X n ω = x_{n,k}}`. -/
theorem sumMass_eq_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (a h : ℝ) (n : ℕ) (k : ℤ) :
    sumMass P X a h n k = P.real {ω | normalizedSum X n ω = latticePoint a h n k} := by
  have hm : AEMeasurable (normalizedSum X n) P := by
    rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
      funext (normalizedSum_def X n)]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
  rw [sumMass_def, normalizedSumLaw_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _)]
  rfl

/-- `normalizedSumLaw P X n` is a lattice law on `(n * a / √n) + ℤ * δ_n` for `1 ≤ n`. -/
theorem isLatticeLaw_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLatticeLaw (normalizedSumLaw P X n) ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) := by
  have hres := IsLatticeLaw.map_inv_sqrt_mul_sum_fin_sub (n := n) hn (fun i : Fin n ↦ hX i)
    (fun i : Fin n ↦ by rw [h_law i]; exact hlat) 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfun : (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((∑ i : Fin n, X i ω) - (n : ℝ) * 0)) =
      normalizedSum X n := by
    ext ω
    rw [normalizedSum_def, mul_zero, sub_zero, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow,
      div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n]
  have ha' : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * a - (n : ℝ) * 0) =
      (n : ℝ) * a / Real.sqrt n := by
    rw [mul_zero, sub_zero, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  have hh' : (n : ℝ) ^ (-(1 / 2 : ℝ)) * h = latticeSpanN h n := by
    rw [latticeSpanN_def, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
  rw [normalizedSumLaw_def]
  simpa only [hfun, ha', hh'] using hres

/-- Characteristic function of `normalizedSumLaw P X n` equals `(charFun μ (u / √n)) ^ n`. -/
theorem charFun_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (u : ℝ) :
    charFun (normalizedSumLaw P X n) u = (charFun μ (u / Real.sqrt n)) ^ n := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  have hS : AEMeasurable S P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
  have hSn : AEMeasurable (normalizedSum X n) P := by
    rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
      funext (normalizedSum_def X n)]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
  have hS_eq : normalizedSum X n = fun ω ↦ S ω / Real.sqrt n := by
    ext ω
    dsimp [S]
    rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n]
  have hc : Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
  have hc' :
      Continuous fun x : ℝ ↦ Complex.exp (((u / Real.sqrt n : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    fun_prop
  rw [normalizedSumLaw_def, charFun_apply_real, integral_map hSn hc.aestronglyMeasurable,
    ← (h_indep.precomp Fin.val_injective).charFun_map_sum_fin_eq_pow (fun i ↦ hX i)
      (fun i ↦ h_law i),
    charFun_apply_real, integral_map hS hc'.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  rw [hS_eq]
  simp only [Complex.ofReal_div]
  ring_nf

/-- Measure-level `α`-Rényi sum `A_{n,α}(ν) = ∑' k : ℤ, (ν.real {x_{n,k}})^α / q_{n,k}^{α-1}`. -/
def latticeRenyiSumA (ν : Measure ℝ) (a h : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  ∑' k : ℤ, (ν.real {latticePoint a h n k}) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)

/-- Definitional unfolding of `latticeRenyiSumA`. -/
theorem latticeRenyiSumA_def (ν : Measure ℝ) (a h : ℝ) (n : ℕ) (α : ℝ) :
    latticeRenyiSumA ν a h n α =
      ∑' k : ℤ, (ν.real {latticePoint a h n k}) ^ α /
        (quantizedGaussianWeight a h n k) ^ (α - 1) := rfl

/-- Normalized-sum `α`-Rényi sum `A_{n,α} = ∑' k : ℤ, p_{n,k}^α / q_{n,k}^{α-1}`. -/
def renyiSumA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) (α : ℝ) : ℝ :=
  latticeRenyiSumA (normalizedSumLaw P X n) a h n α

/-- Definitional unfolding of `renyiSumA`. -/
theorem renyiSumA_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) (α : ℝ) :
    renyiSumA P X a h n α =
      ∑' k : ℤ, (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := rfl

/-- Measure-level supremum probability ratio `Γ_n(ν) = ⨆ k : ℤ, ν.real {x_{n,k}} / q_{n,k}`. -/
def latticeSupRatio (ν : Measure ℝ) (a h : ℝ) (n : ℕ) : ℝ :=
  ⨆ k : ℤ, ν.real {latticePoint a h n k} / quantizedGaussianWeight a h n k

/-- Definitional unfolding of `latticeSupRatio`. -/
theorem latticeSupRatio_def (ν : Measure ℝ) (a h : ℝ) (n : ℕ) :
    latticeSupRatio ν a h n =
      ⨆ k : ℤ, ν.real {latticePoint a h n k} / quantizedGaussianWeight a h n k := rfl

/-- Normalized-sum supremum probability ratio `Γ_n = ⨆ k : ℤ, p_{n,k} / q_{n,k}`. -/
def supRatioGamma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) : ℝ :=
  latticeSupRatio (normalizedSumLaw P X n) a h n

/-- Definitional unfolding of `supRatioGamma`. -/
theorem supRatioGamma_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (a h : ℝ)
    (n : ℕ) :
    supRatioGamma P X a h n =
      ⨆ k : ℤ, sumMass P X a h n k / quantizedGaussianWeight a h n k := rfl

end Papers.arxiv_2608_16144
