module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.DiscreteOrderThree
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_37795.CandidateBank

/-!
# Order-Three Rényi Entropy and Dual-Domain Resolution Loss

This module formalizes order-three base-2 Rényi entropy on finite probability mass functions (via
`InformationTheory.discreteRenyiEntropyBits 3` and `ProbabilityTheory.IsProbDist`), dual-domain
temporal and spectral energy distributions, right-aligned zero-padding, and the normalized joint
time-frequency resolution loss for the Universal Short-Time Fourier Transform (U-STFT), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_37795.IsFinPMF`, `Papers.arxiv_2610_37795.renyiEntropy3`,
  `Papers.arxiv_2610_37795.IsPointMass`: finite PMF abbreviation (`ProbabilityTheory.IsProbDist`),
  order-three base-2 Rényi entropy (`InformationTheory.discreteRenyiEntropyBits 3`), point-mass
  characterization of $H_3(v) = 0$, and uniform-distribution upper bound.
* `Papers.arxiv_2610_37795.frameEnergy`, `Papers.arxiv_2610_37795.rightPadComplex`,
  `Papers.arxiv_2610_37795.temporalEnergyPMF`, `Papers.arxiv_2610_37795.spectralEnergyPMF`,
  `Papers.arxiv_2610_37795.normalizedResolutionLoss`: dual-domain energy PMFs and normalized
  joint time-frequency resolution score bounded in $[0, 2]$.

## Source correspondence

* `paper.tex`, Section III (lines 139–182):
  - Eqs. (10)–(12) (`paper.tex:145-163`): `frameEnergy`, `realFrameEnergy`,
    `temporalEnergyPMF`, `weightedSpectralEnergy`, `spectralEnergyPMF`.
  - Eqs. (13)–(14) (`paper.tex:168-180`): `renyiEntropy3`,
    `renyiEntropy3_nonneg`, `sum_cube_eq_one_iff_isPointMass`,
    `renyiEntropy3_eq_zero_iff_isPointMass`, `renyiEntropy3_le_logb_card`,
    `div_logb_card_mem_Icc`, `normalizedResolutionLoss`, `normalizedResolutionLoss_mem_Icc`.

## Formalization notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37795

/-! ### Order-Three Rényi Entropy on Finite Probability Mass Functions -/

/-- Canonical finite probability mass function (PMF) predicate `ProbabilityTheory.IsProbDist`
over a finite index type $\iota$. -/
abbrev IsFinPMF {ι : Type*} [Fintype ι] (v : ι → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist v

/-- Characterization of `IsFinPMF` as componentwise nonnegativity and unit total sum. -/
theorem isFinPMF_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    IsFinPMF v ↔ (∀ i : ι, 0 ≤ v i) ∧ ∑ i : ι, v i = 1 :=
  ProbabilityTheory.isProbDist_iff

/-- Every probability mass of a finite PMF is bounded above by $1$. -/
theorem IsFinPMF.le_one {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) (i : ι) :
    v i ≤ 1 :=
  ProbabilityTheory.IsProbDist.le_one hv i

/-- Every finite PMF has at least one strictly positive coordinate. -/
theorem IsFinPMF.exists_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) :
    ∃ i : ι, 0 < v i :=
  ProbabilityTheory.IsProbDist.exists_pos hv

/-- For any finite PMF $v$, every coordinate satisfies $v_i^3 \le v_i$. -/
theorem IsFinPMF.cube_le_self {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) (i : ι) :
    (v i) ^ 3 ≤ v i := by
  have hdiff : 0 ≤ v i * (1 - v i) * (1 + v i) :=
    mul_nonneg (mul_nonneg (hv.nonneg i) (sub_nonneg.mpr (hv.le_one i))) (by linarith [hv.nonneg i])
  linarith [show v i - (v i) ^ 3 = v i * (1 - v i) * (1 + v i) by ring]

/-- The cubic concentration sum $\sum_i v_i^3$ of a finite PMF is strictly positive. -/
theorem IsFinPMF.sum_cube_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) :
    0 < ∑ i : ι, (v i) ^ 3 := by
  obtain ⟨i₀, hi₀⟩ := hv.exists_pos
  exact Finset.sum_pos' (fun i _ ↦ pow_nonneg (hv.nonneg i) 3)
    ⟨i₀, Finset.mem_univ i₀, pow_pos hi₀ 3⟩

/-- The cubic concentration sum $\sum_i v_i^3$ of a finite PMF is at most $1$. -/
theorem IsFinPMF.sum_cube_le_one {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) :
    ∑ i : ι, (v i) ^ 3 ≤ 1 := by
  rw [← hv.sum_eq_one]; exact Finset.sum_le_sum fun i _ ↦ hv.cube_le_self i

/-- Order-three base-2 Rényi entropy $H_3(v) = -\frac{1}{2} \log_2 \left(\sum_i v_i^3\right)$ of a
real vector $v \colon \iota \to \mathbb{R}$, instantiated directly via
`InformationTheory.discreteRenyiEntropyBits 3`. -/
noncomputable abbrev renyiEntropy3 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  InformationTheory.discreteRenyiEntropyBits 3 v

/-- Function-level definitional formula for `renyiEntropy3`. -/
theorem renyiEntropy3_def {ι : Type*} [Fintype ι] :
    renyiEntropy3 (ι := ι) = fun v ↦ -(1 / 2 : ℝ) * Real.logb 2 (∑ i : ι, (v i) ^ 3) := by
  ext v; exact InformationTheory.discreteRenyiEntropyBits_three_eq v

/-- Pointwise evaluation formula for `renyiEntropy3`. -/
@[grind =]
theorem renyiEntropy3_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    renyiEntropy3 v = -(1 / 2 : ℝ) * Real.logb 2 (∑ i : ι, (v i) ^ 3) :=
  InformationTheory.discreteRenyiEntropyBits_three_eq v

/-- The order-three Rényi entropy of any finite PMF is nonnegative: $H_3(v) \ge 0$. -/
theorem renyiEntropy3_nonneg {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) :
    0 ≤ renyiEntropy3 v :=
  InformationTheory.discreteRenyiEntropyBits_nonneg hv (by norm_num)

/-- Point-mass (Kronecker-delta) predicate: $v$ concentrates unit mass at a single index $i_0$ and
vanishes at all other indices $i \ne i_0$. -/
def IsPointMass {ι : Type*} (v : ι → ℝ) : Prop :=
  ∃ i₀ : ι, v i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → v i = 0

/-- Function-level definitional formula for `IsPointMass`. -/
theorem isPointMass_def {ι : Type*} :
    IsPointMass (ι := ι) = fun v ↦ ∃ i₀ : ι, v i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → v i = 0 := by rfl

/-- Pointwise characterization of `IsPointMass`. -/
@[simp, grind =]
theorem isPointMass_iff {ι : Type*} (v : ι → ℝ) :
    IsPointMass v ↔ ∃ i₀ : ι, v i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → v i = 0 := Iff.rfl

private theorem isPointMass_iff_exists_pi_single {ι : Type*} [DecidableEq ι] (v : ι → ℝ) :
    IsPointMass v ↔ ∃ i₀ : ι, v = Pi.single i₀ (1 : ℝ) := by
  constructor
  · rintro ⟨i₀, hi₀, hzero⟩
    refine ⟨i₀, funext fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; simp [hi₀]
    · simp [Pi.single_eq_of_ne hi, hzero i hi]
  · rintro ⟨i₀, rfl⟩
    exact ⟨i₀, by simp, fun i hi ↦ Pi.single_eq_of_ne hi 1⟩

/-- For a finite PMF $v$, the cubic sum satisfies $\sum_i v_i^3 = 1$ if and only if $v$ is a
point mass. -/
theorem sum_cube_eq_one_iff_isPointMass {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : IsFinPMF v) :
    (∑ i : ι, (v i) ^ 3 = 1) ↔ IsPointMass v := by
  classical
  have hsum : (∑ i : ι, v i ^ (3 : ℝ)) = ∑ i : ι, (v i) ^ 3 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast (v i) 3]
      norm_num
  rw [← hsum, InformationTheory.sum_rpow_eq_one_iff_eq_pi_single hv (by norm_num),
    isPointMass_iff_exists_pi_single]

/-- Characterization of zero order-three Rényi entropy: for any finite PMF $v$,
$H_3(v) = 0$ if and only if $v$ is a point mass. -/
theorem renyiEntropy3_eq_zero_iff_isPointMass {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : IsFinPMF v) : renyiEntropy3 v = 0 ↔ IsPointMass v := by
  classical
  rw [renyiEntropy3, InformationTheory.discreteRenyiEntropyBits_eq_zero_iff hv (by norm_num),
    isPointMass_iff_exists_pi_single]

/-- For a finite PMF $v$, the order-three Rényi entropy $H_3(v)$ is strictly positive if and only
if $v$ is not a point mass. -/
theorem renyiEntropy3_pos_iff_not_isPointMass {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : IsFinPMF v) : 0 < renyiEntropy3 v ↔ ¬ IsPointMass v := by
  classical
  rw [renyiEntropy3, InformationTheory.discreteRenyiEntropyBits_pos_iff hv (by norm_num),
    isPointMass_iff_exists_pi_single, not_exists]

/-- Any vector $v$ with at least two distinct strictly positive coordinates cannot be a point
mass. -/
theorem not_isPointMass_of_two_pos {ι : Type*} {v : ι → ℝ} {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (h₁ : 0 < v i₁) (h₂ : 0 < v i₂) : ¬ IsPointMass v := by
  rintro ⟨i₀, _, hzero⟩
  by_cases h : i₁ = i₀
  · subst h; exact h₂.ne' (hzero i₂ hne.symm)
  · exact h₁.ne' (hzero i₁ h)

/-- If a finite set $s$ of cardinality at least $2$ has strictly positive values $v(i) > 0$ for all
$i \in s$, then $v$ is not a point mass. -/
theorem not_isPointMass_of_card_ge_two_pos {ι : Type*} {s : Finset ι} (hs : 2 ≤ s.card)
    {v : ι → ℝ} (hpos : ∀ i ∈ s, 0 < v i) : ¬ IsPointMass v := by
  classical
  rw [isPointMass_iff_exists_pi_single, not_exists]
  exact InformationTheory.ne_pi_single_of_card_ge_two_pos hs hpos

/-- Lower bound on the cubic concentration sum of a finite PMF attained by the uniform
distribution: $1 / |\iota|^2 \le \sum_i v_i^3$. -/
theorem one_div_card_sq_le_sum_cube {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ}
    (hv : IsFinPMF v) : 1 / (Fintype.card ι : ℝ) ^ 2 ≤ ∑ i : ι, (v i) ^ 3 := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := 1 / (Fintype.card ι : ℝ)
  have hc : 0 < c := div_pos one_pos hcard
  have hnonneg : 0 ≤ ∑ i : ι, (v i - c) ^ 2 * (v i + 2 * c) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg (v i - c)) (by linarith [hv.nonneg i])
  have hexpand : ∑ i : ι, (v i - c) ^ 2 * (v i + 2 * c) =
      (∑ i : ι, (v i) ^ 3) - 1 / (Fintype.card ι : ℝ) ^ 2 := by
    have h1 : ∀ i : ι, (v i - c) ^ 2 * (v i + 2 * c) =
        (v i) ^ 3 - 3 * c ^ 2 * v i + 2 * c ^ 3 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv.sum_eq_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c]; field_simp; ring
  linarith

/-- The order-three Rényi entropy of any finite PMF over $\iota$ is bounded above by the
uniform-distribution maximum $\log_2 |\iota|$. -/
theorem renyiEntropy3_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ}
    (hv : IsFinPMF v) : renyiEntropy3 v ≤ Real.logb 2 (Fintype.card ι : ℝ) :=
  InformationTheory.discreteRenyiEntropyBits_le_logb_card hv (by norm_num) (by norm_num)

/-- The order-three Rényi entropy of the uniform distribution `fun _ : ι ↦ 1 / card ι` achieves the
maximum value $\log_2 |\iota|$. -/
theorem renyiEntropy3_uniform (ι : Type*) [Fintype ι] [Nonempty ι] :
    renyiEntropy3 (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) =
      Real.logb 2 (Fintype.card ι : ℝ) := by
  simpa only [one_div] using
    InformationTheory.discreteRenyiEntropyBits_uniform ι (α := 3) (by norm_num)

/-- Normalization of order-three Rényi entropy by the uniform-distribution maximum $\log_2 |\iota|$
lies in the unit interval $[0, 1]$ whenever $|\iota| \ge 2$. -/
theorem div_logb_card_mem_Icc {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {v : ι → ℝ}
    (hv : IsFinPMF v) :
    renyiEntropy3 v / Real.logb 2 (Fintype.card ι : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  InformationTheory.discreteRenyiEntropyBits_div_logb_card_mem_Icc hcard hv (by norm_num)

/-! ### Dual-Domain Energy Distributions and Normalized Resolution Loss -/

/-- Total $L^2$ energy $E = \|\mathbf{z}\|_2^2 = \sum_{\nu=0}^{N-1} |z[\nu]|^2$ of a complex frame
$\mathbf{z} \in \mathbb{C}^N$. -/
noncomputable def frameEnergy {N : ℕ} (z : Fin N → ℂ) : ℝ := ∑ ν : Fin N, ‖z ν‖ ^ 2

/-- Function-level definitional formula for `frameEnergy`. -/
theorem frameEnergy_def {N : ℕ} : frameEnergy (N := N) = fun z ↦ ∑ ν : Fin N, ‖z ν‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `frameEnergy`. -/
@[simp, grind =]
theorem frameEnergy_apply {N : ℕ} (z : Fin N → ℂ) : frameEnergy z = ∑ ν : Fin N, ‖z ν‖ ^ 2 := by rfl

/-- Total $L^2$ energy $E = \|\mathbf{z}\|_2^2 = \sum_{\nu=0}^{N-1} z[\nu]^2$ of a real frame
$\mathbf{z} \in \mathbb{R}^N$. -/
def realFrameEnergy {N : ℕ} (z : Fin N → ℝ) : ℝ := ∑ ν : Fin N, (z ν) ^ 2

/-- Function-level definitional formula for `realFrameEnergy`. -/
theorem realFrameEnergy_def {N : ℕ} :
    realFrameEnergy (N := N) = fun z ↦ ∑ ν : Fin N, (z ν) ^ 2 := by rfl

/-- Pointwise evaluation formula for `realFrameEnergy`. -/
@[simp, grind =]
theorem realFrameEnergy_apply {N : ℕ} (z : Fin N → ℝ) :
    realFrameEnergy z = ∑ ν : Fin N, (z ν) ^ 2 := by rfl

/-- Embedding a real frame into $\mathbb{C}^N$ preserves its total $L^2$ energy. -/
theorem frameEnergy_realToComplexFrame {N : ℕ} (z : Fin N → ℝ) :
    frameEnergy (realToComplexFrame z) = realFrameEnergy z := sum_norm_realToComplexFrame_sq z

/-- The energy of any complex frame is nonnegative. -/
theorem frameEnergy_nonneg {N : ℕ} (z : Fin N → ℂ) : 0 ≤ frameEnergy z :=
  Finset.sum_nonneg fun ν _ ↦ sq_nonneg ‖z ν‖

/-- The energy of any real frame is nonnegative. -/
theorem realFrameEnergy_nonneg {N : ℕ} (z : Fin N → ℝ) : 0 ≤ realFrameEnergy z :=
  Finset.sum_nonneg fun ν _ ↦ sq_nonneg (z ν)

/-- The energy of a complex frame vanishes if and only if the frame is identically zero. -/
theorem frameEnergy_eq_zero_iff {N : ℕ} (z : Fin N → ℂ) : frameEnergy z = 0 ↔ z = 0 := by
  constructor
  · intro h; ext ν
    have hν : ‖z ν‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦ sq_nonneg ‖z μ‖)).mp h ν (Finset.mem_univ ν)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hν)
  · rintro rfl; simp [frameEnergy]

/-- The energy of a complex frame is strictly positive if and only if the frame is non-zero. -/
theorem frameEnergy_pos_iff {N : ℕ} (z : Fin N → ℂ) : 0 < frameEnergy z ↔ z ≠ 0 := by
  rw [Ne, ← frameEnergy_eq_zero_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (frameEnergy_nonneg z) (Ne.symm h)⟩

/-- The energy of a real frame vanishes if and only if the frame is identically zero. -/
theorem realFrameEnergy_eq_zero_iff {N : ℕ} (z : Fin N → ℝ) : realFrameEnergy z = 0 ↔ z = 0 := by
  rw [← frameEnergy_realToComplexFrame, frameEnergy_eq_zero_iff, realToComplexFrame_eq_zero_iff]

/-- The energy of a real frame is strictly positive if and only if the frame is non-zero. -/
theorem realFrameEnergy_pos_iff {N : ℕ} (z : Fin N → ℝ) : 0 < realFrameEnergy z ↔ z ≠ 0 := by
  rw [← frameEnergy_realToComplexFrame, frameEnergy_pos_iff, Ne, realToComplexFrame_eq_zero_iff]

/-- Quadratic homogeneity of `frameEnergy` under complex scalar multiplication. -/
theorem frameEnergy_smul {N : ℕ} (c : ℂ) (z : Fin N → ℂ) :
    frameEnergy (c • z) = ‖c‖ ^ 2 * frameEnergy z := by
  simp only [frameEnergy_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Quadratic homogeneity of `realFrameEnergy` under real scalar multiplication. -/
theorem realFrameEnergy_smul {N : ℕ} (c : ℝ) (z : Fin N → ℝ) :
    realFrameEnergy (c • z) = c ^ 2 * realFrameEnergy z := by
  simp only [realFrameEnergy_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Right-aligned zero-padding embedding $\iota_L \colon \mathbb{C}^L \to \mathbb{C}^N$ that pads a
length-$L$ complex vector with zeros on the left to align with the rightmost $L$ coordinates
$\{N - L, \dots, N - 1\}$ of $\mathbb{C}^N$. -/
def rightPadComplex {N L : ℕ} (z : Fin L → ℂ) (ν : Fin N) : ℂ :=
  if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0

/-- Function-level definitional formula for `rightPadComplex`. -/
theorem rightPadComplex_def {N L : ℕ} (z : Fin L → ℂ) :
    rightPadComplex (N := N) z = fun ν : Fin N ↦
      if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0 := by rfl

/-- Pointwise evaluation formula for `rightPadComplex`. -/
@[simp, grind =]
theorem rightPadComplex_apply {N L : ℕ} (z : Fin L → ℂ) (ν : Fin N) :
    rightPadComplex z ν =
      if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0 := by rfl

/-- Right-aligned zero-padding embedding $\iota_L \colon \mathbb{R}^L \to \mathbb{R}^N$ that pads a
length-$L$ real vector with zeros on the left to align with the rightmost $L$ coordinates
$\{N - L, \dots, N - 1\}$ of $\mathbb{R}^N$. -/
def rightPadReal {N L : ℕ} (z : Fin L → ℝ) (ν : Fin N) : ℝ :=
  if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0

/-- Function-level definitional formula for `rightPadReal`. -/
theorem rightPadReal_def {N L : ℕ} (z : Fin L → ℝ) :
    rightPadReal (N := N) z = fun ν : Fin N ↦
      if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0 := by rfl

/-- Pointwise evaluation formula for `rightPadReal`. -/
@[simp, grind =]
theorem rightPadReal_apply {N L : ℕ} (z : Fin L → ℝ) (ν : Fin N) :
    rightPadReal z ν =
      if h : N - L ≤ ν.1 ∧ ν.1 - (N - L) < L then z ⟨ν.1 - (N - L), h.2⟩ else 0 := by rfl

/-- Right-aligned zero-padding commutes with `realToComplexFrame`. -/
theorem rightPadComplex_realToComplexFrame {N L : ℕ} (z : Fin L → ℝ) :
    rightPadComplex (N := N) (realToComplexFrame z) =
      realToComplexFrame (rightPadReal (N := N) z) := by
  ext ν; simp only [rightPadComplex_apply, realToComplexFrame_apply, rightPadReal_apply]
  split_ifs <;> simp

/-- Complex scalar homogeneity of `rightPadComplex`. -/
theorem rightPadComplex_smul {N L : ℕ} (c : ℂ) (z : Fin L → ℂ) :
    rightPadComplex (N := N) (c • z) = c • rightPadComplex (N := N) z := by
  ext ν; simp only [rightPadComplex_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `rightPadComplex z` vanishes on the inactive prefix $0 \le \nu < N - L$. -/
theorem rightPadComplex_eq_zero_of_lt {N L : ℕ} (z : Fin L → ℂ) (ν : Fin N) (hν : ν.1 < N - L) :
    rightPadComplex z ν = 0 := by
  rw [rightPadComplex_apply]; split_ifs with h <;> [omega; rfl]

/-- On the active right-aligned support $N - L + \ell$ (with $L \le N$), `rightPadComplex z`
evaluates to $z[\ell]$. -/
theorem rightPadComplex_active {N L : ℕ} (hLN : L ≤ N) (z : Fin L → ℂ) (ℓ : Fin L) :
    rightPadComplex (N := N) z ⟨N - L + ℓ.1, by omega⟩ = z ℓ := by
  rw [rightPadComplex_apply]
  split_ifs with h
  · congr 1; ext; dsimp; omega
  · exfalso; exact h ⟨Nat.le_add_right (N - L) ℓ.1, by dsimp; omega⟩

/-- Extraction of the active rightmost $L$ samples $\{N - L, \dots, N - 1\}$ from a length-$N$
complex frame $z \in \mathbb{C}^N$. -/
def activeSliceComplex {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) (ℓ : Fin L) : ℂ :=
  z ⟨N - L + ℓ.1, by omega⟩

/-- Function-level definitional formula for `activeSliceComplex`. -/
theorem activeSliceComplex_def {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) :
    activeSliceComplex hLN z = fun ℓ : Fin L ↦ z ⟨N - L + ℓ.1, by omega⟩ := by rfl

/-- Pointwise evaluation formula for `activeSliceComplex`. -/
@[simp, grind =]
theorem activeSliceComplex_apply {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) (ℓ : Fin L) :
    activeSliceComplex hLN z ℓ = z ⟨N - L + ℓ.1, by omega⟩ := by rfl

/-- Extraction of the active rightmost $L$ samples $\{N - L, \dots, N - 1\}$ from a length-$N$
real frame $z \in \mathbb{R}^N$. -/
def activeSliceReal {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℝ) (ℓ : Fin L) : ℝ :=
  z ⟨N - L + ℓ.1, by omega⟩

/-- Function-level definitional formula for `activeSliceReal`. -/
theorem activeSliceReal_def {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℝ) :
    activeSliceReal hLN z = fun ℓ : Fin L ↦ z ⟨N - L + ℓ.1, by omega⟩ := by rfl

/-- Pointwise evaluation formula for `activeSliceReal`. -/
@[simp, grind =]
theorem activeSliceReal_apply {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℝ) (ℓ : Fin L) :
    activeSliceReal hLN z ℓ = z ⟨N - L + ℓ.1, by omega⟩ := by rfl

/-- Active-slice extraction is a left inverse of `rightPadComplex` when $L \le N$. -/
@[simp]
theorem activeSliceComplex_rightPadComplex {N L : ℕ} (hLN : L ≤ N) (z : Fin L → ℂ) :
    activeSliceComplex hLN (rightPadComplex (N := N) z) = z := by
  ext ℓ; exact rightPadComplex_active hLN z ℓ

/-- Any complex frame $z \in \mathbb{C}^N$ supported on the rightmost $L$ samples
($z[\nu] = 0$ for $\nu < N - L$) is the image under `rightPadComplex` of its active slice. -/
theorem rightPadComplex_activeSliceComplex {N L : ℕ} (hLN : L ≤ N) {z : Fin N → ℂ}
    (hz : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) :
    rightPadComplex (N := N) (activeSliceComplex hLN z) = z := by
  ext ν; rw [rightPadComplex_apply]
  split_ifs with h
  · rw [activeSliceComplex_apply]; congr 1; ext; dsimp; omega
  · exact (hz ν (by omega)).symm

/-- Any real frame $z \in \mathbb{R}^N$ supported on the rightmost $L$ samples
($z[\nu] = 0$ for $\nu < N - L$) is the image under `rightPadReal` of its active slice. -/
theorem rightPadReal_activeSliceReal {N L : ℕ} (hLN : L ≤ N) {z : Fin N → ℝ}
    (hz : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) :
    rightPadReal (N := N) (activeSliceReal hLN z) = z := by
  ext ν; rw [rightPadReal_apply]
  split_ifs with h
  · rw [activeSliceReal_apply]; congr 1; ext; dsimp; omega
  · exact (hz ν (by omega)).symm

/-- When $L \le N$, the right-aligned zero-padding operator `rightPadComplex` has full column rank
(is injective). -/
theorem rightPadComplex_injective {N L : ℕ} (hLN : L ≤ N) :
    Function.Injective (rightPadComplex (N := N) (L := L)) :=
  Function.LeftInverse.injective (activeSliceComplex_rightPadComplex hLN)

/-- `rightPadComplex` maps the zero vector to the zero frame. -/
@[simp]
theorem rightPadComplex_zero {N L : ℕ} :
    rightPadComplex (N := N) (0 : Fin L → ℂ) = 0 := by
  ext ν; rw [rightPadComplex_apply]; split_ifs <;> rfl

/-- For $L \le N$, `rightPadComplex z` vanishes if and only if $z = 0$. -/
@[simp]
theorem rightPadComplex_eq_zero_iff {N L : ℕ} (hLN : L ≤ N) (z : Fin L → ℂ) :
    rightPadComplex (N := N) z = 0 ↔ z = 0 :=
  ⟨fun h ↦ rightPadComplex_injective hLN (h.trans rightPadComplex_zero.symm),
    fun h ↦ by rw [h, rightPadComplex_zero]⟩

/-- Right-aligned zero-padding maps a single-sample impulse `Pi.single j c` on `Fin L` to the
shifted single-sample impulse `Pi.single ⟨N - L + j.1, _⟩ c` on `Fin N`. -/
theorem rightPadComplex_single {N L : ℕ} (hLN : L ≤ N) (j : Fin L) (c : ℂ) :
    rightPadComplex (N := N) (Pi.single j c) =
      Pi.single (⟨N - L + j.1, by omega⟩ : Fin N) c := by
  ext ν; rw [rightPadComplex_apply]
  split_ifs with h
  · by_cases hj : (⟨ν.1 - (N - L), h.2⟩ : Fin L) = j
    · have hν : ν = ⟨N - L + j.1, by omega⟩ := by
        have hval : ν.1 - (N - L) = j.1 := congr_arg Fin.val hj
        ext; dsimp; omega
      rw [hj, hν, Pi.single_eq_same, Pi.single_eq_same]
    · have hν : ν ≠ ⟨N - L + j.1, by omega⟩ := by
        intro hEq; apply hj
        have hval : ν.1 = N - L + j.1 := congr_arg Fin.val hEq
        ext; dsimp; omega
      rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hν]
  · have hν : ν ≠ ⟨N - L + j.1, by omega⟩ := by
      intro hEq
      have hval : ν.1 = N - L + j.1 := congr_arg Fin.val hEq
      exact h ⟨by omega, by omega⟩
    rw [Pi.single_eq_of_ne hν]

/-- If $f \colon \mathrm{Fin}\,N \to M$ vanishes on the inactive prefix $0 \le \nu < N - L$
(with $L \le N$), its sum over `Fin N` equals the sum over the active suffix indexed by `Fin L`. -/
theorem sum_eq_sum_active {N L : ℕ} {M : Type*} [AddCommMonoid M] (hLN : L ≤ N)
    (f : Fin N → M) (hf : ∀ ν : Fin N, ν.1 < N - L → f ν = 0) :
    ∑ ν : Fin N, f ν = ∑ ℓ : Fin L, f ⟨N - L + ℓ.1, by omega⟩ := by
  have hsub : ∑ ν : Fin N, f ν =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ N - L ≤ ν.1), f ν := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hf ν hnot
  rw [hsub]
  refine (Finset.sum_bij (fun (ℓ : Fin L) _ ↦ (⟨N - L + ℓ.1, by omega⟩ : Fin N))
    ?_ ?_ ?_ ?_).symm
  · intro ℓ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right (N - L) ℓ.1
  · intro ℓ₁ _ ℓ₂ _ h
    have hval : N - L + ℓ₁.1 = N - L + ℓ₂.1 := congr_arg Fin.val h
    exact Fin.ext (by omega)
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨⟨ν.1 - (N - L), by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega
  · intro _ _; rfl

/-- For a complex frame $z \in \mathbb{C}^N$ vanishing on the inactive prefix $0 \le \nu < N - L$,
its total energy equals the sum of squared magnitudes over the active suffix of length $L$. -/
theorem frameEnergy_eq_sum_active {N L : ℕ} (hLN : L ≤ N) {z : Fin N → ℂ}
    (hz : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) :
    frameEnergy z = ∑ ℓ : Fin L, ‖z ⟨N - L + ℓ.1, by omega⟩‖ ^ 2 := by
  rw [frameEnergy_apply]
  refine sum_eq_sum_active hLN (fun ν ↦ ‖z ν‖ ^ 2) fun ν hν ↦ ?_
  rw [hz ν hν, norm_zero, zero_pow (by decide)]

/-- Right-aligned zero-padding preserves complex $L^2$ frame energy when $L \le N$. -/
theorem frameEnergy_rightPadComplex {N L : ℕ} (hLN : L ≤ N) (z : Fin L → ℂ) :
    frameEnergy (rightPadComplex (N := N) z) = frameEnergy z := by
  rw [frameEnergy_eq_sum_active hLN (rightPadComplex_eq_zero_of_lt z), frameEnergy_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [rightPadComplex_active hLN z ℓ]

/-- Normalized temporal energy probability mass function
$p_{m,s}[\ell] = |z_{m,s}[N - L_s + \ell]|^2 / E_{m,s}$ over the active window support
$0 \le \ell < L_s$. -/
noncomputable def temporalEnergyPMF {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) (ℓ : Fin L) : ℝ :=
  ‖z ⟨N - L + ℓ.1, by omega⟩‖ ^ 2 / frameEnergy z

/-- Function-level definitional formula for `temporalEnergyPMF`. -/
theorem temporalEnergyPMF_def {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) :
    temporalEnergyPMF hLN z =
      fun ℓ : Fin L ↦ ‖z ⟨N - L + ℓ.1, by omega⟩‖ ^ 2 / frameEnergy z := by rfl

/-- Pointwise evaluation formula for `temporalEnergyPMF`. -/
@[simp, grind =]
theorem temporalEnergyPMF_apply {N L : ℕ} (hLN : L ≤ N) (z : Fin N → ℂ) (ℓ : Fin L) :
    temporalEnergyPMF hLN z ℓ = ‖z ⟨N - L + ℓ.1, by omega⟩‖ ^ 2 / frameEnergy z := by rfl

/-- For any non-zero frame $z \in \mathbb{C}^N$ supported on the rightmost $L$ coordinates,
`temporalEnergyPMF hLN z` is a valid probability mass function over `Fin L`. -/
theorem isFinPMF_temporalEnergyPMF {N L : ℕ} (hLN : L ≤ N) {z : Fin N → ℂ} (hz_ne : z ≠ 0)
    (hz_supp : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) :
    IsFinPMF (temporalEnergyPMF hLN z) :=
  ⟨fun _ ↦ div_nonneg (sq_nonneg _) (frameEnergy_nonneg z), by
    simp only [temporalEnergyPMF_apply, ← Finset.sum_div, ← frameEnergy_eq_sum_active hLN hz_supp]
    exact div_self ((frameEnergy_pos_iff z).mpr hz_ne).ne'⟩

/-- On a right-padded length-$L$ vector $\iota_L u$, `temporalEnergyPMF` evaluates directly to
$|u[\ell]|^2 / \|u\|_2^2$. -/
theorem temporalEnergyPMF_rightPadComplex {N L : ℕ} (hLN : L ≤ N) (u : Fin L → ℂ) (ℓ : Fin L) :
    temporalEnergyPMF hLN (rightPadComplex (N := N) u) ℓ = ‖u ℓ‖ ^ 2 / frameEnergy u := by
  rw [temporalEnergyPMF_apply, rightPadComplex_active hLN u ℓ, frameEnergy_rightPadComplex hLN]

/-- On the complex unit sphere $\|u\|_2^2 = 1$, the temporal energy PMF of $\iota_L u$ simplifies to
$p_\ell(u) = |u[\ell]|^2$. -/
theorem temporalEnergyPMF_rightPadComplex_of_frameEnergy_eq_one {N L : ℕ} (hLN : L ≤ N)
    {u : Fin L → ℂ} (hu : frameEnergy u = 1) (ℓ : Fin L) :
    temporalEnergyPMF hLN (rightPadComplex (N := N) u) ℓ = ‖u ℓ‖ ^ 2 := by
  rw [temporalEnergyPMF_rightPadComplex, hu, div_one]

/-- For any non-zero vector $u \in \mathbb{C}^L$, `temporalEnergyPMF hLN (rightPadComplex u)` is a
valid probability mass function over `Fin L`. -/
theorem isFinPMF_temporalEnergyPMF_rightPadComplex {N L : ℕ} (hLN : L ≤ N) {u : Fin L → ℂ}
    (hu : u ≠ 0) : IsFinPMF (temporalEnergyPMF hLN (rightPadComplex (N := N) u)) :=
  isFinPMF_temporalEnergyPMF hLN ((rightPadComplex_eq_zero_iff hLN u).not.mpr hu)
    (rightPadComplex_eq_zero_of_lt u)

/-- Scale invariance of `temporalEnergyPMF` under non-zero complex scalar multiplication. -/
theorem temporalEnergyPMF_smul {N L : ℕ} (hLN : L ≤ N) {c : ℂ} (hc : c ≠ 0) (z : Fin N → ℂ) :
    temporalEnergyPMF hLN (c • z) = temporalEnergyPMF hLN z := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  ext ℓ
  simp only [temporalEnergyPMF_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    frameEnergy_smul, mul_div_mul_left _ _ hc2]

/-- Weighted spectral energy $\sum_{j \in \mathcal{K}} \alpha_j |X[j]|^2$ across a retained set of
frequency bins $\mathcal{K} \subseteq \mathrm{Fin}\,N$ with quadrature weights $\alpha$. -/
noncomputable def weightedSpectralEnergy {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ)
    (X : Fin N → ℂ) : ℝ := ∑ j ∈ K, α j * ‖X j‖ ^ 2

/-- Function-level definitional formula for `weightedSpectralEnergy`. -/
theorem weightedSpectralEnergy_def {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) :
    weightedSpectralEnergy K α = fun X : Fin N → ℂ ↦ ∑ j ∈ K, α j * ‖X j‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `weightedSpectralEnergy`. -/
@[simp, grind =]
theorem weightedSpectralEnergy_apply {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ)
    (X : Fin N → ℂ) : weightedSpectralEnergy K α X = ∑ j ∈ K, α j * ‖X j‖ ^ 2 := by rfl

/-- When the quadrature weights $\alpha_k$ are nonnegative on $\mathcal{K}$, the weighted spectral
energy is nonnegative. -/
theorem weightedSpectralEnergy_nonneg {N : ℕ} (K : Finset (Fin N)) {α : Fin N → ℝ}
    (hα : ∀ k ∈ K, 0 ≤ α k) (X : Fin N → ℂ) : 0 ≤ weightedSpectralEnergy K α X :=
  Finset.sum_nonneg fun j hj ↦ mul_nonneg (hα j hj) (sq_nonneg _)

/-- When the quadrature weights $\alpha_k$ are strictly positive on $\mathcal{K}$ and $X$ does not
vanish identically on $\mathcal{K}$, the weighted spectral energy is strictly positive. -/
theorem weightedSpectralEnergy_pos {N : ℕ} (K : Finset (Fin N)) {α : Fin N → ℝ}
    (hα : ∀ k ∈ K, 0 < α k) {X : Fin N → ℂ} (hX : ∃ k ∈ K, X k ≠ 0) :
    0 < weightedSpectralEnergy K α X := by
  obtain ⟨k₀, hk₀, hXk₀⟩ := hX
  exact Finset.sum_pos' (fun j hj ↦ mul_nonneg (le_of_lt (hα j hj)) (sq_nonneg _))
    ⟨k₀, hk₀, mul_pos (hα k₀ hk₀) (sq_pos_of_pos (norm_pos_iff.mpr hXk₀))⟩

/-- Quadratic homogeneity of `weightedSpectralEnergy` under complex scalar multiplication. -/
theorem weightedSpectralEnergy_smul {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) (c : ℂ)
    (X : Fin N → ℂ) :
    weightedSpectralEnergy K α (c • X) = ‖c‖ ^ 2 * weightedSpectralEnergy K α X := by
  simp only [weightedSpectralEnergy_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Normalized spectral energy probability mass function
$q_{m,s}[k] = \alpha_k |X_{m,s}[k]|^2 / \sum_{j \in \mathcal{K}} \alpha_j |X_{m,s}[j]|^2$ across
retained frequency bins $k \in \mathcal{K}$. -/
noncomputable def spectralEnergyPMF {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) (X : Fin N → ℂ)
    (k : K) : ℝ := (α k.1 * ‖X k.1‖ ^ 2) / weightedSpectralEnergy K α X

/-- Function-level definitional formula for `spectralEnergyPMF`. -/
theorem spectralEnergyPMF_def {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) (X : Fin N → ℂ) :
    spectralEnergyPMF K α X =
      fun k : K ↦ (α k.1 * ‖X k.1‖ ^ 2) / weightedSpectralEnergy K α X := by rfl

/-- Pointwise evaluation formula for `spectralEnergyPMF`. -/
@[simp, grind =]
theorem spectralEnergyPMF_apply {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) (X : Fin N → ℂ)
    (k : K) :
    spectralEnergyPMF K α X k = (α k.1 * ‖X k.1‖ ^ 2) / weightedSpectralEnergy K α X := by rfl

/-- Whenever the quadrature weights $\alpha_k$ are strictly positive on $\mathcal{K}$ and $X$ is not
identically zero on $\mathcal{K}$, `spectralEnergyPMF K α X` is a valid probability mass function
over $\mathcal{K}$. -/
theorem isFinPMF_spectralEnergyPMF {N : ℕ} (K : Finset (Fin N)) {α : Fin N → ℝ}
    (hα : ∀ k ∈ K, 0 < α k) {X : Fin N → ℂ} (hX : ∃ k ∈ K, X k ≠ 0) :
    IsFinPMF (spectralEnergyPMF K α X) :=
  ⟨fun k ↦ div_nonneg (mul_nonneg (le_of_lt (hα k.1 k.2)) (sq_nonneg _))
    (weightedSpectralEnergy_nonneg K (fun j hj ↦ le_of_lt (hα j hj)) X), by
    simp only [spectralEnergyPMF_apply, ← Finset.sum_div]
    have hsum : (∑ k : K, α k.1 * ‖X k.1‖ ^ 2) = weightedSpectralEnergy K α X := by
      rw [weightedSpectralEnergy_apply, ← Finset.sum_coe_sort K (fun j ↦ α j * ‖X j‖ ^ 2)]
    rw [hsum]; exact div_self (weightedSpectralEnergy_pos K hα hX).ne'⟩

/-- Scale invariance of `spectralEnergyPMF` under non-zero complex scalar multiplication. -/
theorem spectralEnergyPMF_smul {N : ℕ} (K : Finset (Fin N)) (α : Fin N → ℝ) {c : ℂ} (hc : c ≠ 0)
    (X : Fin N → ℂ) : spectralEnergyPMF K α (c • X) = spectralEnergyPMF K α X := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  ext k
  simp only [spectralEnergyPMF_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    weightedSpectralEnergy_smul]
  rw [show α k.1 * (‖c‖ ^ 2 * ‖X k.1‖ ^ 2) = ‖c‖ ^ 2 * (α k.1 * ‖X k.1‖ ^ 2) by ring,
    mul_div_mul_left _ _ hc2]

/-- Normalized joint time-frequency resolution loss
$\ell_{m,s} = H_3(p_{m,s}) / \log_2 L_s + H_3(q_{m,s}) / \log_2 F$ combining normalized temporal
and spectral order-three Rényi entropies. -/
noncomputable def normalizedResolutionLoss {N L : ℕ} (hLN : L ≤ N) (K : Finset (Fin N))
    (α : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  renyiEntropy3 (temporalEnergyPMF hLN z) / Real.logb 2 (L : ℝ) +
    renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT z)) / Real.logb 2 (K.card : ℝ)

/-- Function-level definitional formula for `normalizedResolutionLoss`. -/
theorem normalizedResolutionLoss_def {N L : ℕ} (hLN : L ≤ N) (K : Finset (Fin N))
    (α : Fin N → ℝ) :
    normalizedResolutionLoss hLN K α = fun z : Fin N → ℂ ↦
      renyiEntropy3 (temporalEnergyPMF hLN z) / Real.logb 2 (L : ℝ) +
        renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT z)) / Real.logb 2 (K.card : ℝ) := by rfl

/-- Pointwise evaluation formula for `normalizedResolutionLoss`. -/
@[simp, grind =]
theorem normalizedResolutionLoss_apply {N L : ℕ} (hLN : L ≤ N) (K : Finset (Fin N))
    (α : Fin N → ℝ) (z : Fin N → ℂ) :
    normalizedResolutionLoss hLN K α z =
      renyiEntropy3 (temporalEnergyPMF hLN z) / Real.logb 2 (L : ℝ) +
        renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT z)) / Real.logb 2 (K.card : ℝ) := by rfl

/-- Scale invariance of `normalizedResolutionLoss` under non-zero complex scalar multiplication. -/
theorem normalizedResolutionLoss_smul {N L : ℕ} (hLN : L ≤ N) (K : Finset (Fin N))
    (α : Fin N → ℝ) {c : ℂ} (hc : c ≠ 0) (z : Fin N → ℂ) :
    normalizedResolutionLoss hLN K α (c • z) = normalizedResolutionLoss hLN K α z := by
  rw [normalizedResolutionLoss_apply, normalizedResolutionLoss_apply,
    temporalEnergyPMF_smul hLN hc z, unitaryDFT_smul, spectralEnergyPMF_smul K α hc]

/-- The normalized temporal Rényi entropy term $H_3(p_{m,s}) / \log_2 L_s$ lies in $[0, 1]$
whenever $L_s \ge 2$ and $z \ne 0$ is supported on the rightmost $L_s$ samples. -/
theorem temporalResolutionTerm_mem_Icc {N L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N) {z : Fin N → ℂ}
    (hz_ne : z ≠ 0) (hz_supp : ∀ ν : Fin N, ν.1 < N - L → z ν = 0) :
    renyiEntropy3 (temporalEnergyPMF hLN z) / Real.logb 2 (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := div_logb_card_mem_Icc (by simp [hL]) (isFinPMF_temporalEnergyPMF hLN hz_ne hz_supp)
  rwa [Fintype.card_fin] at h

/-- The normalized spectral Rényi entropy term $H_3(q_{m,s}) / \log_2 |\mathcal{K}|$ lies in
$[0, 1]$ whenever $|\mathcal{K}| \ge 2$, $\alpha_k > 0$ on $\mathcal{K}$, and $\mathcal{F}_N z$ is
not identically zero on $\mathcal{K}$. -/
theorem spectralResolutionTerm_mem_Icc {N : ℕ} {K : Finset (Fin N)} (hK : 2 ≤ K.card)
    {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k) {z : Fin N → ℂ}
    (hX : ∃ k ∈ K, unitaryDFT z k ≠ 0) :
    renyiEntropy3 (spectralEnergyPMF K α (unitaryDFT z)) / Real.logb 2 (K.card : ℝ) ∈
      Set.Icc (0 : ℝ) 1 := by
  have h := div_logb_card_mem_Icc (by simp [hK]) (isFinPMF_spectralEnergyPMF K hα hX)
  rwa [Fintype.card_coe] at h

/-- The normalized joint resolution loss $\ell_{m,s}$ lies in $[0, 2]$ whenever both its temporal
and spectral summands lie in $[0, 1]$. -/
theorem normalizedResolutionLoss_mem_Icc {N L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N)
    {K : Finset (Fin N)} (hK : 2 ≤ K.card) {α : Fin N → ℝ} (hα : ∀ k ∈ K, 0 < α k)
    {z : Fin N → ℂ} (hz_ne : z ≠ 0) (hz_supp : ∀ ν : Fin N, ν.1 < N - L → z ν = 0)
    (hX : ∃ k ∈ K, unitaryDFT z k ≠ 0) :
    normalizedResolutionLoss hLN K α z ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨ht0, ht1⟩ := temporalResolutionTerm_mem_Icc hL hLN hz_ne hz_supp
  obtain ⟨hs0, hs1⟩ := spectralResolutionTerm_mem_Icc hK hα hX
  rw [normalizedResolutionLoss_apply]; exact ⟨by linarith, by linarith⟩


attribute [nolint defsWithUnderscore]
  IsFinPMF renyiEntropy3 IsPointMass frameEnergy realFrameEnergy rightPadComplex rightPadReal
  activeSliceComplex activeSliceReal temporalEnergyPMF weightedSpectralEnergy spectralEnergyPMF
  normalizedResolutionLoss

end Papers.arxiv_2610_37795
