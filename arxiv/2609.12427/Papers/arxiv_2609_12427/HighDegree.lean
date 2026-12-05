module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_12427.AnalyticBounds
public import Papers.arxiv_2609_12427.Defs
public import Papers.arxiv_2609_12427.Partition

import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity

/-!
# High-Degree Tail Contraction via Random Coordinate Partitions and Hypercontractivity

High-degree bootstrap contraction for the weighted Walsh–Fourier square function on the Hamming
cube, formalizing the middle portion of Section 2 (`lines 256–607`) of Paata Ivanisvili,
*"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube"*
(`arXiv:2609.12427v1`, https://arxiv.org/abs/2609.12427), under standard Lean axioms.

At fixed ambient index type $\iota$ (`[Fintype ι]`) and degree bound $m$, we introduce the extremal
weighted square function supremum $M = \mathrm{cubeWeightedSup}\,\iota\,m$, prove its finiteness
and stability under coordinate slicing, capture high-degree Fourier mass ($12 \le r \le m$) across
uniformly random coordinate bipartitions $\omega = (I_\omega, J_\omega)$ into balanced two-block
degree pairs $(d, e)$, insert the Bonami–Beckner hypercontractive damping factors
$\rho_d = \sqrt{(d - 1)/(d + 1)}$, bound the damped row and column sums by $M^2$ via Parseval and
real-parameter complex Bonami–Beckner hypercontractivity, and conclude the uniform contraction
$T_m(f) \le \frac{3}{4} M$ whenever $\deg(f) \le m$ and $\|f\|_\infty \le 1$.

## Main declarations

- **Fixed-dimension extremal supremum $M$ and coordinate-slice stability**:
  - `Papers.«arxiv-2609.12427».cubeWeightedSupSet`, `Papers.«arxiv-2609.12427».cubeWeightedSup`,
    `Papers.«arxiv-2609.12427».zero_mem_cubeWeightedSupSet`,
    `Papers.«arxiv-2609.12427».nonempty_cubeWeightedSupSet`,
    `Papers.«arxiv-2609.12427».bddAbove_cubeWeightedSupSet`,
    `Papers.«arxiv-2609.12427».cubeWeightedSup_nonneg`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_cubeWeightedSup_of_norm_le_one`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_cubeWeightedSup_mul_norm`,
    `Papers.«arxiv-2609.12427».cubeWeightedSup_le_iff`.
  - `Papers.«arxiv-2609.12427».levelCoeffNorm_freezeRight`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_freezeLeft`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_freezeRight`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_freezeLeft`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_slice_left_le_cubeWeightedSup`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_slice_right_le_cubeWeightedSup`.
- **Random partition capture and balanced two-block reduction**:
  - `Papers.«arxiv-2609.12427».balancedPairs`, `Papers.«arxiv-2609.12427».mem_balancedPairs_iff`,
    `Papers.«arxiv-2609.12427».bounds_of_mem_balancedPairs`,
    `Papers.«arxiv-2609.12427».balancedLevelNorm`, `Papers.«arxiv-2609.12427».blockCoeffNorm`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_balancedLevelNorm`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_balancedPairs`.
- **Damped mixed norms, hypercontractive row/column bounds, and tail contraction**:
  - `Papers.«arxiv-2609.12427».dampingFactor`, `Papers.«arxiv-2609.12427».dampedRowNorm`,
    `Papers.«arxiv-2609.12427».dampedColNorm`, `Papers.«arxiv-2609.12427».weightedRowTerm`,
    `Papers.«arxiv-2609.12427».weightedColTerm`,
    `Papers.«arxiv-2609.12427».dampedColNorm_eq_dampedRowNorm_antipodal`,
    `Papers.«arxiv-2609.12427».weightedColTerm_eq_weightedRowTerm_antipodal`.
  - `Papers.«arxiv-2609.12427».blockCoeffNorm_le_three_mul_damped`,
    `Papers.«arxiv-2609.12427».blockCoeffNorm_sq_div_le_weighted`,
    `Papers.«arxiv-2609.12427».sum_dampedRowNorm_sq_rpow_le`,
    `Papers.«arxiv-2609.12427».sum_weightedRowTerm_sq_le`,
    `Papers.«arxiv-2609.12427».sum_weightedColTerm_sq_le`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_tailContractionFactor_mul`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_three_fourths_cubeWeightedSup`.

## Source correspondence

- `mainV15.tex`, Section 2 (`\label{sec:proof}`):
  - Fixed-dimension supremum $M$ and freezing stability (`lines 258–288`):
    `Papers.«arxiv-2609.12427».cubeWeightedSupSet`, `Papers.«arxiv-2609.12427».cubeWeightedSup`,
    `Papers.«arxiv-2609.12427».bddAbove_cubeWeightedSupSet`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_cubeWeightedSup_mul_norm`,
    `Papers.«arxiv-2609.12427».cubeWeightedSup_le_iff`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_slice_left_le_cubeWeightedSup`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_slice_right_le_cubeWeightedSup`.
  - Random partition capture and balanced pairs (`lines 328–404`, `\label{eq:capture}`,
    `\label{eq:blocks}`):
    `Papers.«arxiv-2609.12427».balancedPairs`,
    `Papers.«arxiv-2609.12427».bounds_of_mem_balancedPairs`,
    `Papers.«arxiv-2609.12427».balancedLevelNorm`, `Papers.«arxiv-2609.12427».blockCoeffNorm`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_balancedLevelNorm`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_balancedPairs`.
  - Damping, entropy contraction, and weighted AM–GM (`lines 444–520`, `\label{eq:damped}`,
    `\label{eq:young}`):
    `Papers.«arxiv-2609.12427».dampingFactor`, `Papers.«arxiv-2609.12427».dampedRowNorm`,
    `Papers.«arxiv-2609.12427».dampedColNorm`, `Papers.«arxiv-2609.12427».weightedRowTerm`,
    `Papers.«arxiv-2609.12427».weightedColTerm`,
    `Papers.«arxiv-2609.12427».blockCoeffNorm_le_three_mul_damped`,
    `Papers.«arxiv-2609.12427».blockCoeffNorm_sq_div_le_weighted`.
  - Bonami–Beckner row/column bounds and tail contraction (`lines 526–602`, `\label{eq:rows}`,
    `\label{eq:rowbound}`, `\label{eq:colbound}`, `\label{eq:tail}`):
    `Papers.«arxiv-2609.12427».sum_dampedRowNorm_sq_rpow_le`,
    `Papers.«arxiv-2609.12427».sum_weightedRowTerm_sq_le`,
    `Papers.«arxiv-2609.12427».sum_weightedColTerm_sq_le`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_tailContractionFactor_mul`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_le_three_fourths_cubeWeightedSup`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

/-! ### Fixed-Dimension Extremal Supremum $M$ and Coordinate-Slice Stability -/

section CubeWeightedSup

/-- Set of weighted square function values $S_m(g)$ attained by complex functions
$g : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$ and supremum
norm $\|g\|_\infty \le 1$. -/
def cubeWeightedSupSet (ι : Type*) [Fintype ι] (m : ℕ) : Set ℝ :=
  {s : ℝ | ∃ g : (ι → Bool) → ℂ, HasFourierDegreeLEC m g ∧ ‖g‖ ≤ 1 ∧ s = weightedSquareFun m g}

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».cubeWeightedSupSet`. -/
lemma cubeWeightedSupSet_def (ι : Type*) [Fintype ι] (m : ℕ) :
    cubeWeightedSupSet ι m =
      {s : ℝ | ∃ g : (ι → Bool) → ℂ,
        HasFourierDegreeLEC m g ∧ ‖g‖ ≤ 1 ∧ s = weightedSquareFun m g} := rfl

/-- Membership characterization of `Papers.«arxiv-2609.12427».cubeWeightedSupSet`. -/
@[simp, grind =]
lemma mem_cubeWeightedSupSet_iff {ι : Type*} [Fintype ι] {m : ℕ} {s : ℝ} :
    s ∈ cubeWeightedSupSet ι m ↔
      ∃ g : (ι → Bool) → ℂ, HasFourierDegreeLEC m g ∧ ‖g‖ ≤ 1 ∧ s = weightedSquareFun m g :=
  Iff.rfl

/-- Fixed-dimension extremal supremum
$M := \sup \{ S_m(g) \mid \deg(g) \le m,\; \|g\|_\infty \le 1 \}$ on $\iota \to \mathrm{Bool}$. -/
def cubeWeightedSup (ι : Type*) [Fintype ι] (m : ℕ) : ℝ :=
  sSup (cubeWeightedSupSet ι m)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».cubeWeightedSup`. -/
lemma cubeWeightedSup_def (ι : Type*) [Fintype ι] (m : ℕ) :
    cubeWeightedSup ι m = sSup (cubeWeightedSupSet ι m) := rfl

/-- The zero function witnesses $0 \in \mathrm{cubeWeightedSupSet}\,\iota\,m$. -/
theorem zero_mem_cubeWeightedSupSet (ι : Type*) [Fintype ι] (m : ℕ) :
    (0 : ℝ) ∈ cubeWeightedSupSet ι m :=
  ⟨0, hasFourierDegreeLEC_zero m, by simp, (weightedSquareFun_zero_fun m).symm⟩

/-- `Papers.«arxiv-2609.12427».cubeWeightedSupSet` is nonempty for every finite index type $\iota$
and degree bound $m$. -/
theorem nonempty_cubeWeightedSupSet (ι : Type*) [Fintype ι] (m : ℕ) :
    (cubeWeightedSupSet ι m).Nonempty :=
  ⟨0, zero_mem_cubeWeightedSupSet ι m⟩

private lemma norm_fourierCoeffC_le_one_of_norm_le_one {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℂ} (hnorm : ‖g‖ ≤ 1) (S : Finset ι) :
    ‖fourierCoeffC g S‖ ≤ 1 := by
  rw [fourierCoeffC_def]
  refine (norm_cubeExpectC_le _).trans ?_
  refine (cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_const 1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_walshChar, mul_one]
  exact (norm_le_pi_norm g x).trans hnorm

/-- At fixed finite dimension $|\iota|$ and degree bound $m$,
`Papers.«arxiv-2609.12427».cubeWeightedSupSet` is bounded above. -/
theorem bddAbove_cubeWeightedSupSet (ι : Type*) [Fintype ι] (m : ℕ) :
    BddAbove (cubeWeightedSupSet ι m) := by
  refine ⟨(∑ r ∈ Finset.Icc 1 m,
      (((Finset.powersetCard r (Finset.univ : Finset ι)).card : ℝ) ^ (1 / bhExponent r)) ^ 2 /
        (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2), ?_⟩
  rintro s ⟨g, -, hnorm, rfl⟩
  rw [weightedSquareFun_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hq : 0 < bhExponent r := bhExponent_pos hr1
  have hlvl : levelCoeffNorm r g ≤
      ((Finset.powersetCard r (Finset.univ : Finset ι)).card : ℝ) ^ (1 / bhExponent r) := by
    rw [levelCoeffNorm_def]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    have hsum_le : ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
          ‖fourierCoeffC g S‖ ^ bhExponent r ≤
        ∑ _S ∈ Finset.powersetCard r (Finset.univ : Finset ι), (1 : ℝ) :=
      Finset.sum_le_sum fun S _ ↦
        (Real.rpow_le_rpow (norm_nonneg _)
          (norm_fourierCoeffC_le_one_of_norm_le_one hnorm S) hq.le).trans_eq (Real.one_rpow _)
    exact hsum_le.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (levelCoeffNorm_nonneg r g) hlvl 2) (by positivity)

/-- Nonnegativity $0 \le \mathrm{cubeWeightedSup}\,\iota\,m$. -/
theorem cubeWeightedSup_nonneg (ι : Type*) [Fintype ι] (m : ℕ) :
    0 ≤ cubeWeightedSup ι m := by
  rw [cubeWeightedSup_def]
  exact le_csSup (bddAbove_cubeWeightedSupSet ι m) (zero_mem_cubeWeightedSupSet ι m)

/-- Every function $g : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most
$m$ with $\|g\|_\infty \le 1$ satisfies $S_m(g) \le \mathrm{cubeWeightedSup}\,\iota\,m$. -/
theorem weightedSquareFun_le_cubeWeightedSup_of_norm_le_one
    {ι : Type*} [Fintype ι] {m : ℕ} {g : (ι → Bool) → ℂ}
    (hg : HasFourierDegreeLEC m g) (hnorm : ‖g‖ ≤ 1) :
    weightedSquareFun m g ≤ cubeWeightedSup ι m := by
  rw [cubeWeightedSup_def]
  exact le_csSup (bddAbove_cubeWeightedSupSet ι m) ⟨g, hg, hnorm, rfl⟩

/-- Scaling bound $S_m(g) \le \mathrm{cubeWeightedSup}\,\iota\,m \cdot \|g\|_\infty$ for every
complex function $g$ of Walsh–Fourier degree at most $m$. -/
theorem weightedSquareFun_le_cubeWeightedSup_mul_norm
    {ι : Type*} [Fintype ι] {m : ℕ} {g : (ι → Bool) → ℂ}
    (hg : HasFourierDegreeLEC m g) :
    weightedSquareFun m g ≤ cubeWeightedSup ι m * ‖g‖ := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let c : ℂ := ((‖g‖ : ℂ))⁻¹
    have hc_norm : ‖c‖ = ‖g‖⁻¹ := by simp [c]
    have hg_deg : HasFourierDegreeLEC m (fun x ↦ c * g x) := hg.smul c
    have hg_norm : ‖fun x ↦ c * g x‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
      rw [norm_mul, hc_norm]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using norm_le_pi_norm g x)
    have hle := weightedSquareFun_le_cubeWeightedSup_of_norm_le_one hg_deg hg_norm
    rw [weightedSquareFun_smul, hc_norm] at hle
    exact ((inv_mul_le_iff₀ hpos).mp hle).trans_eq (mul_comm _ _)

/-- Upper-bound characterization of `Papers.«arxiv-2609.12427».cubeWeightedSup` against any
nonnegative threshold $B \ge 0$. -/
theorem cubeWeightedSup_le_iff {ι : Type*} [Fintype ι] {m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    cubeWeightedSup ι m ≤ B ↔
      ∀ g : (ι → Bool) → ℂ, HasFourierDegreeLEC m g → ‖g‖ ≤ 1 → weightedSquareFun m g ≤ B := by
  refine ⟨fun h g hg hnorm ↦
    (weightedSquareFun_le_cubeWeightedSup_of_norm_le_one hg hnorm).trans h, fun h ↦ ?_⟩
  rw [cubeWeightedSup_def]
  exact Real.sSup_le (by rintro s ⟨g, hg, hnorm, rfl⟩; exact h g hg hnorm) hB

/-- Freezing right coordinates $J_\omega$ to $y$ preserves
`Papers.«arxiv-2609.12427».levelCoeffNorm` at every degree level $d \ge 1$. -/
theorem levelCoeffNorm_freezeRight {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool) {d : ℕ} (hd : 1 ≤ d) :
    levelCoeffNorm d (freezeRight ω f y) =
      levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) := by
  rw [levelCoeffNorm_def, levelCoeffNorm_def,
    sum_powersetCard_norm_fourierCoeffC_freezeRight ω f y d (bhExponent_pos hd)]

/-- Freezing left coordinates $I_\omega$ to $x$ preserves `Papers.«arxiv-2609.12427».levelCoeffNorm`
at every degree level $d \ge 1$. -/
theorem levelCoeffNorm_freezeLeft {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (x : {i : ι // ω i = false} → Bool) {d : ℕ} (hd : 1 ≤ d) :
    levelCoeffNorm d (freezeLeft ω f x) =
      levelCoeffNorm d (fun y ↦ f (partitionGlue ω x y)) := by
  rw [levelCoeffNorm_def, levelCoeffNorm_def,
    sum_powersetCard_norm_fourierCoeffC_freezeLeft ω f x d (bhExponent_pos hd)]

/-- Freezing right coordinates $J_\omega$ to $y$ preserves
`Papers.«arxiv-2609.12427».weightedSquareFun`. -/
theorem weightedSquareFun_freezeRight {ι : Type*} [Fintype ι] (m : ℕ) (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool) :
    weightedSquareFun m (freezeRight ω f y) =
      weightedSquareFun m (fun x ↦ f (partitionGlue ω x y)) := by
  rw [weightedSquareFun_def, weightedSquareFun_def]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [levelCoeffNorm_freezeRight ω f y (Finset.mem_Icc.mp hr).1]

/-- Freezing left coordinates $I_\omega$ to $x$ preserves
`Papers.«arxiv-2609.12427».weightedSquareFun`. -/
theorem weightedSquareFun_freezeLeft {ι : Type*} [Fintype ι] (m : ℕ) (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (x : {i : ι // ω i = false} → Bool) :
    weightedSquareFun m (freezeLeft ω f x) =
      weightedSquareFun m (fun y ↦ f (partitionGlue ω x y)) := by
  rw [weightedSquareFun_def, weightedSquareFun_def]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [levelCoeffNorm_freezeLeft ω f x (Finset.mem_Icc.mp hr).1]

/-- For every $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$
with $\|f\|_\infty \le 1$, restricting to the left subcube $I_\omega \to \mathrm{Bool}$ with
$y : J_\omega \to \mathrm{Bool}$ fixed yields weighted square function bounded by the ambient
supremum $\mathrm{cubeWeightedSup}\,\iota\,m$. -/
theorem weightedSquareFun_slice_left_le_cubeWeightedSup
    {ι : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → ℂ}
    (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1)
    (ω : ι → Bool) (y : {j : ι // ω j = true} → Bool) :
    weightedSquareFun m (fun x ↦ f (partitionGlue ω x y)) ≤ cubeWeightedSup ι m := by
  rw [← weightedSquareFun_freezeRight m ω f y]
  exact weightedSquareFun_le_cubeWeightedSup_of_norm_le_one
    (hasFourierDegreeLEC_freezeRight hf ω y) ((norm_freezeRight_le ω f y).trans hnorm)

/-- For every $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$
with $\|f\|_\infty \le 1$, restricting to the right subcube $J_\omega \to \mathrm{Bool}$ with
$x : I_\omega \to \mathrm{Bool}$ fixed yields weighted square function bounded by the ambient
supremum $\mathrm{cubeWeightedSup}\,\iota\,m$. -/
theorem weightedSquareFun_slice_right_le_cubeWeightedSup
    {ι : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → ℂ}
    (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1)
    (ω : ι → Bool) (x : {i : ι // ω i = false} → Bool) :
    weightedSquareFun m (fun y ↦ f (partitionGlue ω x y)) ≤ cubeWeightedSup ι m := by
  rw [← weightedSquareFun_freezeLeft m ω f x]
  exact weightedSquareFun_le_cubeWeightedSup_of_norm_le_one
    (hasFourierDegreeLEC_freezeLeft hf ω x) ((norm_freezeLeft_le ω f x).trans hnorm)

end CubeWeightedSup

/-! ### Random Partition Capture and Balanced Two-Block Reduction -/

section BalancedReduction

/-- Finite set $\mathrm{Bal}_m$ of balanced high-degree block-degree pairs $(d, e) \in \mathbb{N}^2$
satisfying $12 \le d + e \le m$ and $\frac{d + e}{6} \le d, e \le \frac{5(d + e)}{6}$. -/
def balancedPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun p ↦
    12 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧
      ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6 ∧
      ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».balancedPairs`. -/
lemma balancedPairs_def (m : ℕ) :
    balancedPairs m =
      (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun p ↦
        12 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧
          ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.1 : ℝ) ∧
          (p.1 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6 ∧
          ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6) := rfl

/-- Membership characterization of `Papers.«arxiv-2609.12427».balancedPairs`. -/
@[simp, grind =]
theorem mem_balancedPairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ balancedPairs m ↔
      12 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m ∧
        ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.1 : ℝ) ∧
        (p.1 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6 ∧
        ((p.1 + p.2 : ℕ) : ℝ) / 6 ≤ (p.2 : ℝ) ∧
        (p.2 : ℝ) ≤ 5 * ((p.1 + p.2 : ℕ) : ℝ) / 6 := by
  rw [balancedPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hm := h.2.1
  exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩

/-- Every balanced pair $(d, e) \in \mathrm{balancedPairs}(m)$ satisfies $2 \le d \le m$,
$2 \le e \le m$, and $12 \le d + e \le m$. -/
theorem bounds_of_mem_balancedPairs {m d e : ℕ} (hp : (d, e) ∈ balancedPairs m) :
    2 ≤ d ∧ d ≤ m ∧ 2 ≤ e ∧ e ≤ m ∧ 12 ≤ d + e ∧ d + e ≤ m := by
  rcases mem_balancedPairs_iff.mp hp with ⟨h12, hm, hd1, -, he1, -⟩
  have h12R : (12 : ℝ) ≤ ((d + e : ℕ) : ℝ) := by exact_mod_cast h12
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by linarith
  have he2R : (2 : ℝ) ≤ (e : ℝ) := by linarith
  have hd2 : 2 ≤ d := by exact_mod_cast hd2R
  have he2 : 2 ≤ e := by exact_mod_cast he2R
  exact ⟨hd2, by omega, he2, by omega, h12, hm⟩

private lemma balancedPairs_subset_product_Icc (m : ℕ) :
    balancedPairs m ⊆ Finset.Icc 2 m ×ˢ Finset.Icc 2 m := by
  intro ⟨d, e⟩ hp
  rcases bounds_of_mem_balancedPairs hp with ⟨hd2, hdm, he2, hem, -, -⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, hdm⟩, Finset.mem_Icc.mpr ⟨he2, hem⟩⟩

/-- Balanced degree-$r$ Walsh–Fourier coefficient functional
$C_r(\omega) := \left(\sum_{|S| = r,\; r/6 \le |S \cap I_\omega| \le 5r/6}
\|\widehat{f}(S)\|^{q_r}\right)^{1/q_r}$ captured by a coordinate partition $\omega$. -/
def balancedLevelNorm {ι : Type*} [Fintype ι] (ω : ι → Bool) (r : ℕ)
    (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
      (fun S ↦ (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
        (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6),
    ‖fourierCoeffC f S‖ ^ bhExponent r) ^ (1 / bhExponent r)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».balancedLevelNorm`. -/
lemma balancedLevelNorm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (r : ℕ)
    (f : (ι → Bool) → ℂ) :
    balancedLevelNorm ω r f =
      (∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
          (fun S ↦ (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
            (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6),
        ‖fourierCoeffC f S‖ ^ bhExponent r) ^ (1 / bhExponent r) := rfl

private lemma balancedLevelNorm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool) (r : ℕ)
    (f : (ι → Bool) → ℂ) :
    0 ≤ balancedLevelNorm ω r f := by
  rw [balancedLevelNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

private lemma balancedLevelNorm_rpow {ι : Type*} [Fintype ι] (ω : ι → Bool) {r : ℕ}
    (hr : 1 ≤ r) (f : (ι → Bool) → ℂ) :
    balancedLevelNorm ω r f ^ bhExponent r =
      ∑ S ∈ (Finset.powersetCard r (Finset.univ : Finset ι)).filter
          (fun S ↦ (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
            (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6),
        ‖fourierCoeffC f S‖ ^ bhExponent r := by
  have hq : 0 < bhExponent r := bhExponent_pos hr
  rw [balancedLevelNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Two-block Walsh–Fourier coefficient $\ell_{q_{d+e}}$ norm
$b_{d,e}(\omega) := \left(\sum_{|A| = d,\; |B| = e}
\|\widehat{f}(A \sqcup B)\|^{q_{d+e}}\right)^{1/q_{d+e}}$ across $(I_\omega, J_\omega)$. -/
def blockCoeffNorm {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ) (d e : ℕ) : ℝ :=
  (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
    ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
      ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ bhExponent (d + e)) ^ (1 / bhExponent (d + e))

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».blockCoeffNorm`. -/
lemma blockCoeffNorm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (d e : ℕ) :
    blockCoeffNorm ω f d e =
      (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ bhExponent (d + e)) ^
        (1 / bhExponent (d + e)) := rfl

private lemma blockCoeffNorm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    0 ≤ blockCoeffNorm ω f d e := by
  rw [blockCoeffNorm_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _

private lemma blockCoeffNorm_rpow {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) {d e : ℕ} (hde : 1 ≤ d + e) :
    blockCoeffNorm ω f d e ^ bhExponent (d + e) =
      ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ bhExponent (d + e) := by
  have hq : 0 < bhExponent (d + e) := bhExponent_pos hde
  rw [blockCoeffNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma levelCoeffNorm_sq_le_cubeExpect_balancedLevelNorm_sq {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 12 ≤ r) (f : (ι → Bool) → ℂ) :
    levelCoeffNorm r f ^ 2 ≤
      (balanceProbLower ^ (-(13 : ℝ) / 24)) ^ 2 *
        cubeExpect (fun ω : ι → Bool ↦ balancedLevelNorm ω r f ^ 2) := by
  have hr1 : 1 ≤ r := by omega
  have hq : 0 < bhExponent r := bhExponent_pos hr1
  have hp_pos : 0 < balanceProbLower := balanceProbLower_pos
  have hp_lt : balanceProbLower < 1 := balanceProbLower_lt_one
  have hexpect : balanceProbLower * levelCoeffNorm r f ^ bhExponent r ≤
      cubeExpect (fun ω : ι → Bool ↦ balancedLevelNorm ω r f ^ bhExponent r) := by
    have hpt : (fun ω : ι → Bool ↦ balancedLevelNorm ω r f ^ bhExponent r) =
        fun ω ↦ ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
          ‖fourierCoeffC f S‖ ^ bhExponent r *
            (if (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
                (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6
              then (1 : ℝ) else 0) := by
      ext ω
      rw [balancedLevelNorm_rpow ω hr1 f, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hpt, cubeExpect_sum, levelCoeffNorm_rpow hr1 f, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [cubeExpect_smul, mul_comm balanceProbLower _]
    exact mul_le_mul_of_nonneg_left
      (balanceProbLower_le_cubeExpect_balanced (Finset.mem_powersetCard.mp hS).2 hr)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg hp_pos.le (Real.rpow_nonneg (levelCoeffNorm_nonneg r f) _))
    hexpect (by positivity : 0 ≤ 1 / bhExponent r)
  have hlhs : (balanceProbLower * levelCoeffNorm r f ^ bhExponent r) ^ (1 / bhExponent r) =
      balanceProbLower ^ (1 / bhExponent r) * levelCoeffNorm r f := by
    rw [Real.mul_rpow hp_pos.le (Real.rpow_nonneg (levelCoeffNorm_nonneg r f) _),
      ← Real.rpow_mul (levelCoeffNorm_nonneg r f), mul_one_div_cancel hq.ne', Real.rpow_one]
  have hrhs_lp : (cubeExpect (fun ω : ι → Bool ↦ balancedLevelNorm ω r f ^ bhExponent r)) ^
      (1 / bhExponent r) = cubeLpNorm (bhExponent r) (fun ω ↦ balancedLevelNorm ω r f) := by
    rw [cubeLpNorm_def]
    congr 2
    ext ω
    rw [abs_of_nonneg (balancedLevelNorm_nonneg ω r f)]
  rw [hlhs, hrhs_lp] at hrpow
  have hmono := hrpow.trans
    (cubeLpNorm_mono hq (bhExponent_le_two r) (fun ω ↦ balancedLevelNorm ω r f))
  have hstep1 : levelCoeffNorm r f ≤
      balanceProbLower ^ (-(1 / bhExponent r)) *
        cubeLpNorm 2 (fun ω ↦ balancedLevelNorm ω r f) := by
    have hmul := mul_le_mul_of_nonneg_left hmono
      (Real.rpow_nonneg hp_pos.le (-(1 / bhExponent r)))
    rwa [← mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  have hp_exp : balanceProbLower ^ (-(1 / bhExponent r)) ≤
      balanceProbLower ^ (-(13 : ℝ) / 24) := by
    have hq12 : (24 : ℝ) / 13 ≤ bhExponent r := by
      refine (le_of_eq ?_).trans (bhExponent_mono hr)
      norm_num [bhExponent_def]
    have hinv : 1 / bhExponent r ≤ (13 : ℝ) / 24 :=
      (one_div_le_one_div_of_le (by norm_num) hq12).trans_eq (by norm_num)
    rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos hp_pos]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
      (Real.log_nonpos hp_pos.le hp_lt.le))
  have hstep2 : levelCoeffNorm r f ≤
      balanceProbLower ^ (-(13 : ℝ) / 24) *
        cubeLpNorm 2 (fun ω ↦ balancedLevelNorm ω r f) :=
    hstep1.trans (mul_le_mul_of_nonneg_right hp_exp (cubeLpNorm_nonneg 2 _))
  refine (pow_le_pow_left₀ (levelCoeffNorm_nonneg r f) hstep2 2).trans_eq ?_
  rw [mul_pow, cubeLpNorm_two_sq]

/-- Random partition capture inequality bounding the high-degree tail square function $T_m(f)$ by
$p^{-13/24} \left(\mathbb{E}_\omega \sum_{r = 12}^m C_r(\omega)^2 / r^{10}\right)^{1/2}$. -/
theorem highDegreeSquareFun_le_balancedLevelNorm {ι : Type*} [Fintype ι] (m : ℕ)
    (f : (ι → Bool) → ℂ) :
    highDegreeSquareFun m f ≤
      balanceProbLower ^ (-(13 : ℝ) / 24) *
        (cubeExpect (fun ω : ι → Bool ↦
          ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10)) ^ ((1 : ℝ) / 2) := by
  have hp_pos : 0 < balanceProbLower := balanceProbLower_pos
  have hsum_le : highDegreeSquareFun m f ^ 2 ≤
      (balanceProbLower ^ (-(13 : ℝ) / 24)) ^ 2 *
        cubeExpect (fun ω : ι → Bool ↦
          ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10) := by
    rw [highDegreeSquareFun_sq, cubeExpect_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr12 : 12 ≤ r := (Finset.mem_Icc.mp hr).1
    have hdiv := div_le_div_of_nonneg_right
      (levelCoeffNorm_sq_le_cubeExpect_balancedLevelNorm_sq hr12 f)
      (by positivity : 0 ≤ (r : ℝ) ^ 10)
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, div_eq_inv_mul (cubeExpect _), ← cubeExpect_smul]
    congr 2
    ext ω
    ring
  have hexp_nn : 0 ≤ cubeExpect (fun ω : ι → Bool ↦
      ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10) :=
    cubeExpect_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrhs_sq : (balanceProbLower ^ (-(13 : ℝ) / 24) *
      (cubeExpect (fun ω : ι → Bool ↦
        ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10)) ^ ((1 : ℝ) / 2)) ^ 2 =
      (balanceProbLower ^ (-(13 : ℝ) / 24)) ^ 2 *
        cubeExpect (fun ω : ι → Bool ↦
          ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10) := by
    rw [mul_pow, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hexp_nn]
    norm_num
  exact le_of_sq_le_sq (hsum_le.trans_eq hrhs_sq.symm)
    (mul_nonneg (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hexp_nn _))

private def balancedLeftDegrees (r : ℕ) : Finset ℕ :=
  (Finset.Icc 0 r).filter (fun d ↦ (r : ℝ) / 6 ≤ (d : ℝ) ∧ (d : ℝ) ≤ 5 * (r : ℝ) / 6)

private lemma balancedLevelNorm_rpow_eq_sum_blockCoeffNorm {ι : Type*} [Fintype ι]
    (ω : ι → Bool) {r : ℕ} (hr : 1 ≤ r) (f : (ι → Bool) → ℂ) :
    balancedLevelNorm ω r f ^ bhExponent r =
      ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ bhExponent r := by
  rw [balancedLevelNorm_rpow ω hr f,
    ← Finset.sum_fiberwise_of_maps_to (t := balancedLeftDegrees r)
      (g := fun S ↦ partitionLeftCount S ω) (fun S hS ↦ by
        rcases Finset.mem_filter.mp hS with ⟨hSc, hbal⟩
        have hle : partitionLeftCount S ω ≤ r :=
          (partitionLeftCount_le_card S ω).trans_eq (Finset.mem_powersetCard.mp hSc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hbal⟩)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rcases Finset.mem_filter.mp hd with ⟨hd_Icc, hd_bal⟩
  have hdr : d ≤ r := (Finset.mem_Icc.mp hd_Icc).2
  have hadd : d + (r - d) = r := Nat.add_sub_of_le hdr
  have hfilt_eq : ((Finset.powersetCard r (Finset.univ : Finset ι)).filter
        (fun S ↦ (r : ℝ) / 6 ≤ (partitionLeftCount S ω : ℝ) ∧
          (partitionLeftCount S ω : ℝ) ≤ 5 * (r : ℝ) / 6)).filter
        (fun S ↦ partitionLeftCount S ω = d) =
      (Finset.powersetCard (d + (r - d)) (Finset.univ : Finset ι)).filter
        (fun S ↦ (S.filter (fun i ↦ ω i = false)).card = d) := by
    ext S
    simp only [Finset.mem_filter, hadd, ← partitionLeftCount_def]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rwa [h.2]
  rw [hfilt_eq, sum_powersetCard_filter_left_card ω d (r - d)]
  have hexp := blockCoeffNorm_rpow ω f (d := d) (e := r - d) (by omega)
  rw [hadd] at hexp
  exact hexp.symm

private lemma lq_Icc_zero_le_succ_rpow_mul_l2 {r : ℕ} (hr : 1 ≤ r) (a : ℕ → ℝ)
    (ha : ∀ d ∈ Finset.Icc 0 r, 0 ≤ a d) :
    (∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r) ≤
      ((r : ℝ) + 1) ^ (1 / (2 * (r : ℝ))) *
        (∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ ((1 : ℝ) / 2) := by
  have hq : 0 < bhExponent r := bhExponent_pos hr
  set N : ℝ := (r : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hp : 1 ≤ 2 / bhExponent r := (one_le_div hq).mpr (bhExponent_le_two r)
  have hcard : ((Finset.Icc 0 r).card : ℝ) = N := by simp [N]
  have hw : ∑ _d ∈ Finset.Icc 0 r, (1 / N) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hN_pos.ne']
  have hmean := Real.arith_mean_le_rpow_mean (Finset.Icc 0 r) (fun _ ↦ 1 / N)
    (fun d ↦ a d ^ bhExponent r) (fun _ _ ↦ by positivity) hw
    (fun d hd ↦ Real.rpow_nonneg (ha d hd) _) hp
  have hrhs_eq : (∑ d ∈ Finset.Icc 0 r,
        (1 / N) * (a d ^ bhExponent r) ^ (2 / bhExponent r)) ^ (1 / (2 / bhExponent r)) =
      ((1 / N) * ∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ (bhExponent r / 2) := by
    have hinner : ∀ d ∈ Finset.Icc 0 r,
        (1 / N) * (a d ^ bhExponent r) ^ (2 / bhExponent r) = (1 / N) * a d ^ 2 := fun d hd ↦ by
      rw [← Real.rpow_mul (ha d hd), mul_div_cancel₀ 2 hq.ne', Real.rpow_two]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, one_div_div]
  have hsum_q : 0 ≤ ∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r :=
    Finset.sum_nonneg fun d hd ↦ Real.rpow_nonneg (ha d hd) _
  have hsum_2 : 0 ≤ ∑ d ∈ Finset.Icc 0 r, a d ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Finset.mul_sum, hrhs_eq] at hmean
  have hrpow := Real.rpow_le_rpow (mul_nonneg (by positivity) hsum_q) hmean
    (by positivity : 0 ≤ 1 / bhExponent r)
  have hlhs : ((1 / N) * ∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r) =
      (1 / N) ^ (1 / bhExponent r) *
        (∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r) :=
    Real.mul_rpow (by positivity) hsum_q
  have hrhs : (((1 / N) * ∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ (bhExponent r / 2)) ^
        (1 / bhExponent r) =
      (1 / N) ^ ((1 : ℝ) / 2) * (∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ ((1 : ℝ) / 2) := by
    have hbase : 0 ≤ (1 / N) * ∑ d ∈ Finset.Icc 0 r, a d ^ 2 := mul_nonneg (by positivity) hsum_2
    rw [← Real.rpow_mul hbase,
      show (bhExponent r / 2) * (1 / bhExponent r) = (1 : ℝ) / 2 by field_simp [hq.ne'],
      Real.mul_rpow (by positivity) hsum_2]
  rw [hlhs, hrhs] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hN_pos.le (1 / bhExponent r))
  have hcancel : N ^ (1 / bhExponent r) * (1 / N) ^ (1 / bhExponent r) = 1 := by
    rw [← Real.mul_rpow hN_pos.le (by positivity), mul_one_div_cancel hN_pos.ne', Real.one_rpow]
  have hexp : N ^ (1 / bhExponent r) * (1 / N) ^ ((1 : ℝ) / 2) =
      N ^ (1 / (2 * (r : ℝ))) := by
    rw [Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow, ← div_eq_mul_one_div,
      ← Real.rpow_sub hN_pos, one_div_bhExponent_eq_add hr]
    congr 1
    ring
  calc
    (∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r)
      = N ^ (1 / bhExponent r) * ((1 / N) ^ (1 / bhExponent r) *
          (∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ N ^ (1 / bhExponent r) *
          ((1 / N) ^ ((1 : ℝ) / 2) * (∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ ((1 : ℝ) / 2)) := hmul
    _ = N ^ (1 / (2 * (r : ℝ))) * (∑ d ∈ Finset.Icc 0 r, a d ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← mul_assoc, hexp]

private lemma balancedLevelNorm_sq_le_thirteen_mul_sum {ι : Type*} [Fintype ι]
    (ω : ι → Bool) {r : ℕ} (hr : 12 ≤ r) (f : (ι → Bool) → ℂ) :
    balancedLevelNorm ω r f ^ 2 ≤
      ((13 : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 *
        ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have hq : 0 < bhExponent r := bhExponent_pos hr1
  let a : ℕ → ℝ := fun d ↦
    if d ∈ balancedLeftDegrees r then blockCoeffNorm ω f d (r - d) else 0
  have ha_nn : ∀ d ∈ Finset.Icc 0 r, 0 ≤ a d := fun d _ ↦ by
    dsimp [a]
    split_ifs
    · exact blockCoeffNorm_nonneg ω f d (r - d)
    · exact le_rfl
  have hsum_q : ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ bhExponent r =
      ∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r := by
    dsimp [balancedLeftDegrees, a]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    by_cases hbal : (r : ℝ) / 6 ≤ (d : ℝ) ∧ (d : ℝ) ≤ 5 * (r : ℝ) / 6
    · simp [Finset.mem_filter, hd, hbal]
    · simp [Finset.mem_filter, hd, hbal, Real.zero_rpow hq.ne']
  have hsum_2 : ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ 2 =
      ∑ d ∈ Finset.Icc 0 r, a d ^ 2 := by
    dsimp [balancedLeftDegrees, a]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    by_cases hbal : (r : ℝ) / 6 ≤ (d : ℝ) ∧ (d : ℝ) ≤ 5 * (r : ℝ) / 6 <;>
      simp [Finset.mem_filter, hd, hbal]
  have hCr : balancedLevelNorm ω r f =
      (∑ d ∈ Finset.Icc 0 r, a d ^ bhExponent r) ^ (1 / bhExponent r) := by
    have hpow := balancedLevelNorm_rpow_eq_sum_blockCoeffNorm ω hr1 f
    rw [hsum_q] at hpow
    have hrpow := congr_arg (fun t : ℝ ↦ t ^ (1 / bhExponent r)) hpow
    rwa [← Real.rpow_mul (balancedLevelNorm_nonneg ω r f), mul_one_div_cancel hq.ne',
      Real.rpow_one] at hrpow
  have hstep : balancedLevelNorm ω r f ≤
      (13 : ℝ) ^ ((1 : ℝ) / 24) *
        (∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [hCr, hsum_2]
    exact (lq_Icc_zero_le_succ_rpow_mul_l2 hr1 a ha_nn).trans
      (mul_le_mul_of_nonneg_right (succ_rpow_one_div_two_mul_le_thirteen hr)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
  have hbase_nn : 0 ≤ ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (pow_le_pow_left₀ (balancedLevelNorm_nonneg ω r f) hstep 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hbase_nn]
  norm_num

private lemma sum_Icc_balancedLeftDegrees_eq_balancedPairs {ι : Type*} [Fintype ι]
    (m : ℕ) (ω : ι → Bool) (f : (ι → Bool) → ℂ) :
    ∑ r ∈ Finset.Icc 12 m,
      ∑ d ∈ balancedLeftDegrees r, blockCoeffNorm ω f d (r - d) ^ 2 / (r : ℝ) ^ 10 =
    ∑ p ∈ balancedPairs m,
      blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10 := by
  rw [Finset.sum_sigma' (Finset.Icc 12 m) balancedLeftDegrees
    (fun r d ↦ blockCoeffNorm ω f d (r - d) ^ 2 / (r : ℝ) ^ 10)]
  refine Finset.sum_bij' (fun s _ ↦ (s.2, s.1 - s.2)) (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨r, d⟩ hs
    rcases Finset.mem_sigma.mp hs with ⟨hr, hd⟩
    dsimp at hr hd ⊢
    rcases Finset.mem_Icc.mp hr with ⟨hr12, hrm⟩
    rcases Finset.mem_filter.mp hd with ⟨hd_Icc, hd1, hd2⟩
    have hdr : d ≤ r := (Finset.mem_Icc.mp hd_Icc).2
    have hadd : d + (r - d) = r := Nat.add_sub_of_le hdr
    have hsubR : ((r - d : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) := Nat.cast_sub hdr
    rw [mem_balancedPairs_iff]
    dsimp
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simpa only [hadd] using hd1
    · simpa only [hadd] using hd2
    · rw [hadd, hsubR]; linarith
    · rw [hadd, hsubR]; linarith
  · intro ⟨d, e⟩ hp
    rcases mem_balancedPairs_iff.mp hp with ⟨h12, hm, hd1, hd2, -, -⟩
    dsimp at h12 hm hd1 hd2 ⊢
    rw [Finset.mem_sigma]
    dsimp
    exact ⟨Finset.mem_Icc.mpr ⟨h12, hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hd1, hd2⟩⟩
  · intro ⟨r, d⟩ hs
    rcases Finset.mem_sigma.mp hs with ⟨_, hd⟩
    have hdr : d ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    ext <;> dsimp
    · exact Nat.add_sub_of_le hdr
    · rfl
  · intro ⟨d, e⟩ _
    ext <;> dsimp
    omega
  · intro ⟨r, d⟩ hs
    rcases Finset.mem_sigma.mp hs with ⟨_, hd⟩
    have hdr : d ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    dsimp
    rw [Nat.add_sub_of_le hdr]

/-- Reduction of the high-degree tail square function $T_m(f)$ to the uniform expectation over
coordinate partitions $\omega$ of the weighted two-block sum over balanced degree pairs
`Papers.«arxiv-2609.12427».balancedPairs`. -/
theorem highDegreeSquareFun_le_balancedPairs {ι : Type*} [Fintype ι] (m : ℕ)
    (f : (ι → Bool) → ℂ) :
    highDegreeSquareFun m f ≤
      balanceProbLower ^ (-(13 : ℝ) / 24) * (13 : ℝ) ^ ((1 : ℝ) / 24) *
        (cubeExpect (fun ω : ι → Bool ↦
          ∑ p ∈ balancedPairs m,
            blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10)) ^ ((1 : ℝ) / 2) := by
  have hp_pos : 0 < balanceProbLower := balanceProbLower_pos
  have hpt : ∀ ω : ι → Bool,
      ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10 ≤
        ((13 : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 *
          ∑ p ∈ balancedPairs m,
            blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10 := fun ω ↦ by
    rw [← sum_Icc_balancedLeftDegrees_eq_balancedPairs m ω f, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr12 : 12 ≤ r := (Finset.mem_Icc.mp hr).1
    have hdiv := div_le_div_of_nonneg_right
      (balancedLevelNorm_sq_le_thirteen_mul_sum ω hr12 f)
      (by positivity : 0 ≤ (r : ℝ) ^ 10)
    rwa [mul_div_assoc, Finset.sum_div] at hdiv
  have hexp_le := cubeExpect_mono hpt
  rw [cubeExpect_smul] at hexp_le
  have hexp_nn1 : 0 ≤ cubeExpect (fun ω : ι → Bool ↦
      ∑ r ∈ Finset.Icc 12 m, balancedLevelNorm ω r f ^ 2 / (r : ℝ) ^ 10) :=
    cubeExpect_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp_nn2 : 0 ≤ cubeExpect (fun ω : ι → Bool ↦
      ∑ p ∈ balancedPairs m,
        blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10) :=
    cubeExpect_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrpow := Real.rpow_le_rpow hexp_nn1 hexp_le (by positivity : 0 ≤ (1 : ℝ) / 2)
  have h13 : (((13 : ℝ) ^ ((1 : ℝ) / 24)) ^ 2) ^ ((1 : ℝ) / 2) =
      (13 : ℝ) ^ ((1 : ℝ) / 24) := by
    rw [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 24)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [Real.mul_rpow (sq_nonneg _) hexp_nn2, h13] at hrpow
  exact (highDegreeSquareFun_le_balancedLevelNorm m f).trans
    ((mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hp_pos.le _)).trans_eq
      (mul_assoc _ _ _).symm)

end BalancedReduction

/-! ### Damped Mixed Norms, Bonami–Beckner Row/Column Estimates, and Tail Contraction -/

section DampedAndHypercontractive

/-- Bonami–Beckner hypercontractive damping factor $\rho_d := \sqrt{\frac{d - 1}{d + 1}}$. -/
def dampingFactor (d : ℕ) : ℝ :=
  Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) + 1))

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».dampingFactor`. -/
lemma dampingFactor_def (d : ℕ) :
    dampingFactor d = Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) + 1)) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».dampingFactor`. -/
lemma dampingFactor_nonneg (d : ℕ) : 0 ≤ dampingFactor d := by
  rw [dampingFactor_def]
  exact Real.sqrt_nonneg _

/-- For $d \ge 2$, `Papers.«arxiv-2609.12427».dampingFactor` is strictly positive. -/
lemma dampingFactor_pos {d : ℕ} (hd : 2 ≤ d) : 0 < dampingFactor d := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [dampingFactor_def]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- For $d \ge 1$, $\rho_d^2 = \frac{d - 1}{d + 1} = q_d - 1$. -/
lemma dampingFactor_sq {d : ℕ} (hd : 1 ≤ d) :
    dampingFactor d ^ 2 = bhExponent d - 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [dampingFactor_def, Real.sq_sqrt (div_nonneg (by linarith) (by positivity)),
    bhExponent_sub_one]

/-- Damped row mixed norm
$\widehat{X}_{d,e}(\omega) := \rho_d^e \left[\sum_{|A| = d}
\left(\sum_{|B| = e} \|\widehat{f}(A \sqcup B)\|^2\right)^{q_d / 2}\right]^{1 / q_d}$. -/
def dampedRowNorm {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ) (d e : ℕ) : ℝ :=
  dampingFactor d ^ e *
    (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
      (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
        ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent d / 2)) ^ (1 / bhExponent d)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».dampedRowNorm`. -/
lemma dampedRowNorm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (d e : ℕ) :
    dampedRowNorm ω f d e =
      dampingFactor d ^ e *
        (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
          (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
            ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent d / 2)) ^
          (1 / bhExponent d) := rfl

private lemma dampedRowNorm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    0 ≤ dampedRowNorm ω f d e := by
  rw [dampedRowNorm_def]
  exact mul_nonneg (pow_nonneg (dampingFactor_nonneg d) e)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)

/-- Damped column mixed norm
$\widehat{Y}_{d,e}(\omega) := \rho_e^d \left[\sum_{|B| = e}
\left(\sum_{|A| = d} \|\widehat{f}(A \sqcup B)\|^2\right)^{q_e / 2}\right]^{1 / q_e}$. -/
def dampedColNorm {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ) (d e : ℕ) : ℝ :=
  dampingFactor e ^ d *
    (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
      (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent e / 2)) ^ (1 / bhExponent e)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».dampedColNorm`. -/
lemma dampedColNorm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (d e : ℕ) :
    dampedColNorm ω f d e =
      dampingFactor e ^ d *
        (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
            ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent e / 2)) ^
          (1 / bhExponent e) := rfl

private lemma dampedColNorm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    0 ≤ dampedColNorm ω f d e := by
  rw [dampedColNorm_def]
  exact mul_nonneg (pow_nonneg (dampingFactor_nonneg e) d)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)

/-- Weighted damped row term $U_{d,e}(\omega) := \widehat{X}_{d,e}(\omega) / d^5$. -/
def weightedRowTerm {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ) (d e : ℕ) : ℝ :=
  dampedRowNorm ω f d e / (d : ℝ) ^ 5

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».weightedRowTerm`. -/
lemma weightedRowTerm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (d e : ℕ) :
    weightedRowTerm ω f d e = dampedRowNorm ω f d e / (d : ℝ) ^ 5 := rfl

private lemma weightedRowTerm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    0 ≤ weightedRowTerm ω f d e := by
  rw [weightedRowTerm_def]
  exact div_nonneg (dampedRowNorm_nonneg ω f d e) (by positivity)

/-- Weighted damped column term $V_{d,e}(\omega) := \widehat{Y}_{d,e}(\omega) / e^5$. -/
def weightedColTerm {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ) (d e : ℕ) : ℝ :=
  dampedColNorm ω f d e / (e : ℝ) ^ 5

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».weightedColTerm`. -/
lemma weightedColTerm_def {ι : Type*} [Fintype ι] (ω : ι → Bool) (f : (ι → Bool) → ℂ)
    (d e : ℕ) :
    weightedColTerm ω f d e = dampedColNorm ω f d e / (e : ℝ) ^ 5 := rfl

private lemma weightedColTerm_nonneg {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    0 ≤ weightedColTerm ω f d e := by
  rw [weightedColTerm_def]
  exact div_nonneg (dampedColNorm_nonneg ω f d e) (by positivity)

/-- Negating the partition $\omega \mapsto \mathrm{antipodal}\,\omega$ interchanges
`Papers.«arxiv-2609.12427».dampedColNorm` at $(d, e)$ and `Papers.«arxiv-2609.12427».dampedRowNorm`
at $(e, d)$. -/
theorem dampedColNorm_eq_dampedRowNorm_antipodal {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    dampedColNorm ω f d e = dampedRowNorm (antipodal ω) f e d := by
  rw [dampedColNorm_def, dampedRowNorm_def]
  congr 2
  refine Finset.sum_nbij
    (fun B ↦ B.map (antipodalSubtypeFalseEquiv ω).symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_powersetCard] at hB ⊢
    exact ⟨Finset.subset_univ _, by simpa using hB.2⟩
  · intro B₁ _ B₂ _ hEq
    exact Finset.map_injective _ hEq
  · intro A' hA'
    refine ⟨A'.map (antipodalSubtypeFalseEquiv ω).toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA' ⊢
      exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hA'.2⟩
    · ext i
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  · intro B _
    congr 1
    refine Finset.sum_nbij
      (fun A ↦ A.map (antipodalSubtypeTrueEquiv ω).symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_powersetCard] at hA ⊢
      exact ⟨Finset.subset_univ _, by simpa using hA.2⟩
    · intro A₁ _ A₂ _ hEq
      exact Finset.map_injective _ hEq
    · intro B' hB'
      refine ⟨B'.map (antipodalSubtypeTrueEquiv ω).toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB' ⊢
        exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hB'.2⟩
      · ext j
        rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    · intro A _
      rw [partitionUnion_antipodal]

/-- Negating the partition $\omega \mapsto \mathrm{antipodal}\,\omega$ interchanges
`Papers.«arxiv-2609.12427».weightedColTerm` at $(d, e)$ and
`Papers.«arxiv-2609.12427».weightedRowTerm` at $(e, d)$. -/
theorem weightedColTerm_eq_weightedRowTerm_antipodal {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) (d e : ℕ) :
    weightedColTerm ω f d e = weightedRowTerm (antipodal ω) f e d := by
  rw [weightedColTerm_def, weightedRowTerm_def, dampedColNorm_eq_dampedRowNorm_antipodal]

private lemma inv_dampingFactor_pow_rpow {k m : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    (dampingFactor k ^ m)⁻¹ ^ θ =
      (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ ((m : ℝ) * θ / 2) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hk_add : 0 < (k : ℝ) + 1 := by linarith
  have hinv_rho : (dampingFactor k)⁻¹ =
      (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ ((1 : ℝ) / 2) := by
    rw [dampingFactor_def, Real.sqrt_div hk_sub.le, inv_div, ← Real.sqrt_div hk_add.le,
      Real.sqrt_eq_rpow]
  rw [← inv_pow, hinv_rho, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) m,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Damped two-block mixed-norm inequality
$b_{d,e}(\omega) \le 3\,\widehat{X}_{d,e}(\omega)^{d/(d+e)}
\widehat{Y}_{d,e}(\omega)^{e/(d+e)}$ for all $d, e \ge 2$. -/
theorem blockCoeffNorm_le_three_mul_damped {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    blockCoeffNorm ω f d e ≤
      3 * dampedRowNorm ω f d e ^ ((d : ℝ) / ((d + e : ℕ) : ℝ)) *
        dampedColNorm ω f d e ^ ((e : ℝ) / ((d + e : ℕ) : ℝ)) := by
  have hm := two_block_mixed_norm_le
    (Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}))
    (Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}))
    (by omega : 1 ≤ d) (by omega : 1 ≤ e) (fun A B ↦ fourierCoeffC f (partitionUnion ω A B))
  simp_rw [← bhExponent_def] at hm
  rw [← blockCoeffNorm_def] at hm
  set X : ℝ :=
    (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
      (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
        ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent d / 2)) ^ (1 / bhExponent d)
  set Y : ℝ :=
    (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
      (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent e / 2)) ^ (1 / bhExponent e)
  have hρd_pos : 0 < dampingFactor d ^ e := pow_pos (dampingFactor_pos hd) e
  have hρe_pos : 0 < dampingFactor e ^ d := pow_pos (dampingFactor_pos he) d
  have hX_eq : X = (dampingFactor d ^ e)⁻¹ * dampedRowNorm ω f d e := by
    rw [dampedRowNorm_def]
    change X = (dampingFactor d ^ e)⁻¹ * (dampingFactor d ^ e * X)
    rw [inv_mul_cancel_left₀ hρd_pos.ne']
  have hY_eq : Y = (dampingFactor e ^ d)⁻¹ * dampedColNorm ω f d e := by
    rw [dampedColNorm_def]
    change Y = (dampingFactor e ^ d)⁻¹ * (dampingFactor e ^ d * Y)
    rw [inv_mul_cancel_left₀ hρe_pos.ne']
  set θ₁ : ℝ := (d : ℝ) / ((d + e : ℕ) : ℝ)
  set θ₂ : ℝ := (e : ℝ) / ((d + e : ℕ) : ℝ)
  rw [hX_eq, hY_eq, Real.mul_rpow (by positivity) (dampedRowNorm_nonneg ω f d e),
    Real.mul_rpow (by positivity) (dampedColNorm_nonneg ω f d e),
    inv_dampingFactor_pow_rpow hd θ₁, inv_dampingFactor_pow_rpow he θ₂] at hm
  have hsum_ne : (d : ℝ) + (e : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hexp₁ : (e : ℝ) * θ₁ / 2 = ((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ))) := by
    simp only [θ₁, Nat.cast_add]; field_simp [hsum_ne]
  have hexp₂ : (d : ℝ) * θ₂ / 2 = ((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ))) := by
    simp only [θ₂, Nat.cast_add]; field_simp [hsum_ne]
  rw [hexp₁, hexp₂] at hm
  have hrearr :
      ((((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ)))) *
          dampedRowNorm ω f d e ^ θ₁) *
        ((((e : ℝ) + 1) / ((e : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ)))) *
          dampedColNorm ω f d e ^ θ₂) =
      ((((d : ℝ) + 1) / ((d : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ)))) *
          (((e : ℝ) + 1) / ((e : ℝ) - 1)) ^ (((d : ℝ) * (e : ℝ)) / (2 * ((d : ℝ) + (e : ℝ))))) *
        (dampedRowNorm ω f d e ^ θ₁ * dampedColNorm ω f d e ^ θ₂) := by ring
  rw [hrearr] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_right (damping_factor_prod_le_three hd he)
    (mul_nonneg (Real.rpow_nonneg (dampedRowNorm_nonneg ω f d e) _)
      (Real.rpow_nonneg (dampedColNorm_nonneg ω f d e) _))).trans_eq ?_)
  ring

/-- Weighted entropy-contraction and AM–GM bound
$\frac{b_{d,e}(\omega)^2}{(d + e)^{10}} \le 9\left(\frac{2}{3}\right)^{10}
\bigl(U_{d,e}(\omega)^2 + V_{d,e}(\omega)^2\bigr)$ for every balanced pair
$(d, e) \in \mathrm{balancedPairs}(m)$. -/
theorem blockCoeffNorm_sq_div_le_weighted {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) {m d e : ℕ} (hp : (d, e) ∈ balancedPairs m) :
    blockCoeffNorm ω f d e ^ 2 / ((d + e : ℕ) : ℝ) ^ 10 ≤
      9 * ((2 : ℝ) / 3) ^ 10 *
        (weightedRowTerm ω f d e ^ 2 + weightedColTerm ω f d e ^ 2) := by
  rcases bounds_of_mem_balancedPairs hp with ⟨hd2, -, he2, -, h12, -⟩
  rcases mem_balancedPairs_iff.mp hp with ⟨-, -, hd_lo, hd_hi, -, -⟩
  set dR : ℝ := (d : ℝ)
  set eR : ℝ := (e : ℝ)
  set rR : ℝ := ((d + e : ℕ) : ℝ)
  have hrR_eq : rR = dR + eR := by simp [rR, dR, eR]
  have hd_pos : 0 < dR := Nat.cast_pos.mpr (by omega)
  have he_pos : 0 < eR := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < rR := by linarith
  set θ : ℝ := dR / rR
  have h1mθ : 1 - θ = eR / rR := by simp only [θ, hrR_eq]; field_simp [hr_pos.ne']; ring
  have hθ_lo : (1 : ℝ) / 6 ≤ θ := (div_le_div_iff₀ (by norm_num) hr_pos).mpr (by linarith)
  have hθ_hi : θ ≤ (5 : ℝ) / 6 := (div_le_div_iff₀ hr_pos (by norm_num)).mpr (by linarith)
  have hθ0 : 0 ≤ θ := by linarith
  have h1mθ0 : 0 ≤ 1 - θ := by linarith
  have hU_eq : dampedRowNorm ω f d e = dR ^ 5 * weightedRowTerm ω f d e := by
    rw [weightedRowTerm_def, mul_div_cancel₀ _ (pow_ne_zero 5 hd_pos.ne')]
  have hV_eq : dampedColNorm ω f d e = eR ^ 5 * weightedColTerm ω f d e := by
    rw [weightedColTerm_def, mul_div_cancel₀ _ (pow_ne_zero 5 he_pos.ne')]
  have hdamped := blockCoeffNorm_le_three_mul_damped ω f hd2 he2
  rw [show (d : ℝ) / ((d + e : ℕ) : ℝ) = θ from rfl,
    show (e : ℝ) / ((d + e : ℕ) : ℝ) = 1 - θ from h1mθ.symm,
    hU_eq, hV_eq,
    Real.mul_rpow (by positivity) (weightedRowTerm_nonneg ω f d e),
    Real.mul_rpow (by positivity) (weightedColTerm_nonneg ω f d e)] at hdamped
  have hent_id : ((dR ^ 5) ^ θ * (eR ^ 5) ^ (1 - θ)) / rR ^ 5 =
      (θ ^ θ * (1 - θ) ^ (1 - θ)) ^ 5 := by
    have hp5 : ∀ {x : ℝ} (_hx : 0 ≤ x) (t : ℝ), (x ^ 5) ^ t = (x ^ t) ^ 5 := fun {x} hx t ↦ by
      rw [← Real.rpow_natCast x 5, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx,
        Real.rpow_natCast]
    have hr_split : rR = rR ^ θ * rR ^ (1 - θ) := by
      rw [← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_one]
    rw [hp5 hd_pos.le θ, hp5 he_pos.le (1 - θ), ← mul_pow, ← div_pow,
      show (dR ^ θ * eR ^ (1 - θ)) / rR =
        (dR ^ θ / rR ^ θ) * (eR ^ (1 - θ) / rR ^ (1 - θ)) by
          conv_lhs => rw [hr_split]
          exact (div_mul_div_comm _ _ _ _).symm,
      ← Real.div_rpow hd_pos.le hr_pos.le, ← Real.div_rpow he_pos.le hr_pos.le, ← h1mθ]
  have hent_le : ((dR ^ 5) ^ θ * (eR ^ 5) ^ (1 - θ)) / rR ^ 5 ≤ ((2 : ℝ) / 3) ^ 5 := by
    rw [hent_id]
    exact pow_le_pow_left₀ (by positivity)
      (balanced_entropy_factor_lt_two_thirds hθ_lo hθ_hi).le 5
  have hdiv5 : blockCoeffNorm ω f d e / rR ^ 5 ≤
      3 * ((2 : ℝ) / 3) ^ 5 *
        (weightedRowTerm ω f d e ^ θ * weightedColTerm ω f d e ^ (1 - θ)) := by
    have h1 := div_le_div_of_nonneg_right hdamped (by positivity : 0 ≤ rR ^ 5)
    have hrearr :
        (3 * ((dR ^ 5) ^ θ * weightedRowTerm ω f d e ^ θ) *
            ((eR ^ 5) ^ (1 - θ) * weightedColTerm ω f d e ^ (1 - θ))) / rR ^ 5 =
        3 * (((dR ^ 5) ^ θ * (eR ^ 5) ^ (1 - θ)) / rR ^ 5) *
          (weightedRowTerm ω f d e ^ θ * weightedColTerm ω f d e ^ (1 - θ)) := by ring
    rw [hrearr] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
      (Real.rpow_nonneg (weightedRowTerm_nonneg ω f d e) _)
      (Real.rpow_nonneg (weightedColTerm_nonneg ω f d e) _)))
    exact mul_le_mul_of_nonneg_left hent_le (by norm_num)
  have hsq : blockCoeffNorm ω f d e ^ 2 / rR ^ 10 ≤
      9 * ((2 : ℝ) / 3) ^ 10 *
        ((weightedRowTerm ω f d e ^ 2) ^ θ * (weightedColTerm ω f d e ^ 2) ^ (1 - θ)) := by
    have h2 := pow_le_pow_left₀
      (div_nonneg (blockCoeffNorm_nonneg ω f d e) (by positivity)) hdiv5 2
    have hlhs : (blockCoeffNorm ω f d e / rR ^ 5) ^ 2 =
        blockCoeffNorm ω f d e ^ 2 / rR ^ 10 := by ring
    have hrhs_pow : ∀ {u : ℝ} (_hu : 0 ≤ u) (t : ℝ), (u ^ t) ^ 2 = (u ^ 2) ^ t :=
      fun {u} hu t ↦ by
        rw [← Real.rpow_natCast (u ^ t) 2, ← Real.rpow_mul hu, mul_comm, Real.rpow_mul hu,
          Real.rpow_natCast]
    rw [hlhs, mul_pow, mul_pow, mul_pow, hrhs_pow (weightedRowTerm_nonneg ω f d e) θ,
      hrhs_pow (weightedColTerm_nonneg ω f d e) (1 - θ)] at h2
    refine h2.trans_eq ?_
    ring
  have hamgm : (weightedRowTerm ω f d e ^ 2) ^ θ * (weightedColTerm ω f d e ^ 2) ^ (1 - θ) ≤
      weightedRowTerm ω f d e ^ 2 + weightedColTerm ω f d e ^ 2 := by
    refine (Real.geom_mean_le_arith_mean2_weighted hθ0 h1mθ0 (sq_nonneg _) (sq_nonneg _)
      (add_sub_cancel θ 1)).trans ?_
    nlinarith [sq_nonneg (weightedRowTerm ω f d e), sq_nonneg (weightedColTerm ω f d e)]
  exact hsq.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))

private lemma dampedRowNorm_eq_inner_rpow {ι : Type*} [Fintype ι] (ω : ι → Bool)
    (f : (ι → Bool) → ℂ) {d : ℕ} (hd : 1 ≤ d) (e : ℕ) :
    dampedRowNorm ω f d e =
      (∑ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
        (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          (dampingFactor d ^ e * ‖fourierCoeffC f (partitionUnion ω A B)‖) ^ 2) ^
            (bhExponent d / 2)) ^ (1 / bhExponent d) := by
  have hq : 0 < bhExponent d := bhExponent_pos hd
  have hρ_nn : 0 ≤ dampingFactor d ^ e := pow_nonneg (dampingFactor_nonneg d) e
  rw [dampedRowNorm_def]
  have hinner : ∀ A ∈ Finset.powersetCard d (Finset.univ : Finset {i : ι // ω i = false}),
      (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          (dampingFactor d ^ e * ‖fourierCoeffC f (partitionUnion ω A B)‖) ^ 2) ^
        (bhExponent d / 2) =
      (dampingFactor d ^ e) ^ bhExponent d *
        (∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2) ^ (bhExponent d / 2) := fun A _ ↦ by
    have hsum_eq : ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
          (dampingFactor d ^ e * ‖fourierCoeffC f (partitionUnion ω A B)‖) ^ 2 =
        (dampingFactor d ^ e) ^ 2 *
          ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
            ‖fourierCoeffC f (partitionUnion ω A B)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (dampingFactor d ^ e) 2, ← Real.rpow_mul hρ_nn,
      Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    Real.mul_rpow (Real.rpow_nonneg hρ_nn _) (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
    ← Real.rpow_mul hρ_nn, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Row-wise Minkowski, Parseval, and Bonami–Beckner hypercontractive inequality: for every
coordinate partition $\omega$, degree bound $m$, and left degree $d \ge 2$,
$\left(\sum_{e = 2}^m \widehat{X}_{d,e}(\omega)^2\right)^{1/2} \le
\left(\mathbb{E}_y \mathcal{S}_d(f(\,\cdot\,, y))^{q_d}\right)^{1/q_d}$. -/
theorem sum_dampedRowNorm_sq_rpow_le {ι : Type*} [Fintype ι] (ω : ι → Bool) (m : ℕ)
    (f : (ι → Bool) → ℂ) {d : ℕ} (hd : 2 ≤ d) :
    (∑ e ∈ Finset.Icc 2 m, dampedRowNorm ω f d e ^ 2) ^ ((1 : ℝ) / 2) ≤
      (cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
        levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) ^ bhExponent d)) ^
        (1 / bhExponent d) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hqd1 : 1 < bhExponent d := one_lt_bhExponent hd
  have hqd0 : 0 < bhExponent d := zero_lt_one.trans hqd1
  have hqd2 : bhExponent d ≤ 2 := bhExponent_le_two d
  let sA : Finset (Finset {i : ι // ω i = false}) := Finset.powersetCard d Finset.univ
  let u : ℕ → Finset {i : ι // ω i = false} → ℝ := fun e A ↦
    ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
      (dampingFactor d ^ e * ‖fourierCoeffC f (partitionUnion ω A B)‖) ^ 2
  have hu_nn : ∀ e ∈ Finset.Icc 2 m, ∀ A ∈ sA, 0 ≤ u e A :=
    fun _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_eq : ∀ e ∈ Finset.Icc 2 m,
      dampedRowNorm ω f d e ^ 2 = (∑ A ∈ sA, u e A ^ (bhExponent d / 2)) ^ (2 / bhExponent d) :=
    fun e _ ↦ by
      rw [dampedRowNorm_eq_inner_rpow ω f hd1 e, ← Real.rpow_natCast (_ ^ (1 / bhExponent d)) 2,
        ← Real.rpow_mul (Finset.sum_nonneg fun A _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
        Nat.cast_ofNat, one_div_mul_eq_div]
  have hmink : (∑ e ∈ Finset.Icc 2 m, dampedRowNorm ω f d e ^ 2) ^ ((1 : ℝ) / 2) ≤
      (∑ A ∈ sA, (∑ e ∈ Finset.Icc 2 m, u e A) ^ (bhExponent d / 2)) ^ (1 / bhExponent d) := by
    rw [Finset.sum_congr rfl hsq_eq]
    exact rpow_sum_rpow_le_sum_rpow_of_le_two (Finset.Icc 2 m) sA hqd0 hqd2 u hu_nn
  have hrow_bb : ∀ A ∈ sA,
      (∑ e ∈ Finset.Icc 2 m, u e A) ^ (bhExponent d / 2) ≤
        cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦ ‖rowPoly ω f A y‖ ^ bhExponent d) := by
    intro A _
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 2 m))
        (fun e ↦ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true})) := by
      intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦
        hne ((Finset.mem_powersetCard.mp hB₁).2.symm.trans (Finset.mem_powersetCard.mp hB₂).2)
    have hsum_u : ∑ e ∈ Finset.Icc 2 m, u e A ≤
        cubeLpNormC 2 (complexNoiseOp (dampingFactor d : ℂ) (rowPoly ω f A)) ^ 2 := by
      have hcard_rw : ∑ e ∈ Finset.Icc 2 m, u e A =
          ∑ e ∈ Finset.Icc 2 m,
            ∑ B ∈ Finset.powersetCard e (Finset.univ : Finset {j : ι // ω j = true}),
              ‖fourierCoeffC (complexNoiseOp (dampingFactor d : ℂ) (rowPoly ω f A)) B‖ ^ 2 := by
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun B hB ↦ ?_
        have hBc : B.card = e := (Finset.mem_powersetCard.mp hB).2
        rw [fourierCoeffC_complexNoiseOp, fourierCoeffC_rowPoly, hBc, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dampingFactor_nonneg d)]
      rw [hcard_rw, ← Finset.sum_biUnion hdisj, parseval_C]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hrpow_u := Real.rpow_le_rpow
      (Finset.sum_nonneg fun e he ↦ hu_nn e he A ‹A ∈ sA›) hsum_u
      (by positivity : 0 ≤ bhExponent d / 2)
    rw [← Real.rpow_natCast (cubeLpNormC 2 _) 2, ← Real.rpow_mul (cubeLpNormC_nonneg 2 _),
      Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hrpow_u
    have hρ_cond : |dampingFactor d| ≤ Real.sqrt ((bhExponent d - 1) / (2 - 1)) := by
      rw [abs_of_nonneg (dampingFactor_nonneg d), dampingFactor_def, bhExponent_sub_one,
        show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    have hbb := cubeLpNormC_complexNoiseOp_real_le hqd1 hqd2 hρ_cond (rowPoly ω f A)
    exact hrpow_u.trans ((Real.rpow_le_rpow (cubeLpNormC_nonneg 2 _) hbb hqd0.le).trans_eq
      (cubeLpNormC_rpow hqd0 (rowPoly ω f A)))
  refine hmink.trans ((Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun e he ↦ hu_nn e he _ ‹_›) _)
    (Finset.sum_le_sum hrow_bb) (by positivity)).trans_eq ?_)
  rw [← cubeExpect_sum]
  congr 2
  ext y
  rw [levelCoeffNorm_rpow hd1]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [rowPoly_def]

/-- Uniform row-sum bound $\sum_{d = 2}^m \sum_{e = 2}^m U_{d,e}(\omega)^2 \le M^2$ for every
partition $\omega$ and complex function $f$ of Walsh–Fourier degree at most $m$ with
$\|f\|_\infty \le 1$. -/
theorem sum_weightedRowTerm_sq_le {ι : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1) (ω : ι → Bool) :
    ∑ d ∈ Finset.Icc 2 m, ∑ e ∈ Finset.Icc 2 m, weightedRowTerm ω f d e ^ 2 ≤
      cubeWeightedSup ι m ^ 2 := by
  have hd_bound : ∀ d ∈ Finset.Icc 2 m,
      ∑ e ∈ Finset.Icc 2 m, weightedRowTerm ω f d e ^ 2 ≤
        cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
          levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) ^ 2 / (d : ℝ) ^ 10) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hqd0 : 0 < bhExponent d := bhExponent_pos (by omega)
    have hrows := sum_dampedRowNorm_sq_rpow_le ω m f hd2
    have hlp_eq : (cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
          levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) ^ bhExponent d)) ^
          (1 / bhExponent d) =
        cubeLpNorm (bhExponent d)
          (fun y ↦ levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y))) := by
      rw [cubeLpNorm_def]
      congr 2
      ext y
      rw [abs_of_nonneg (levelCoeffNorm_nonneg d _)]
    rw [hlp_eq] at hrows
    have hmono := hrows.trans (cubeLpNorm_mono hqd0 (bhExponent_le_two d) _)
    have hsq := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) hmono 2
    have hlhs : ((∑ e ∈ Finset.Icc 2 m, dampedRowNorm ω f d e ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
        ∑ e ∈ Finset.Icc 2 m, dampedRowNorm ω f d e ^ 2 := by
      rw [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num
    rw [hlhs, cubeLpNorm_two_sq] at hsq
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ (d : ℝ) ^ 10)
    have hlhs_div : (∑ e ∈ Finset.Icc 2 m, dampedRowNorm ω f d e ^ 2) / (d : ℝ) ^ 10 =
        ∑ e ∈ Finset.Icc 2 m, weightedRowTerm ω f d e ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [weightedRowTerm_def]; ring
    have hrhs_div : cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
          levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) ^ 2) / (d : ℝ) ^ 10 =
        cubeExpect (fun y : {j : ι // ω j = true} → Bool ↦
          levelCoeffNorm d (fun x ↦ f (partitionGlue ω x y)) ^ 2 / (d : ℝ) ^ 10) := by
      rw [div_eq_inv_mul, ← cubeExpect_smul]
      congr 1
      ext y
      ring
    rwa [hlhs_div, hrhs_div] at hdiv
  refine (Finset.sum_le_sum hd_bound).trans ?_
  rw [← cubeExpect_sum]
  refine (cubeExpect_mono fun y ↦ ?_).trans_eq (cubeExpect_const _)
  have hsub : Finset.Icc 2 m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_left (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  rw [← weightedSquareFun_sq]
  exact pow_le_pow_left₀ (weightedSquareFun_nonneg m _)
    (weightedSquareFun_slice_left_le_cubeWeightedSup hf hnorm ω y) 2

/-- Uniform column-sum bound $\sum_{d = 2}^m \sum_{e = 2}^m V_{d,e}(\omega)^2 \le M^2$ for every
partition $\omega$ and complex function $f$ of Walsh–Fourier degree at most $m$ with
$\|f\|_\infty \le 1$. -/
theorem sum_weightedColTerm_sq_le {ι : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1) (ω : ι → Bool) :
    ∑ d ∈ Finset.Icc 2 m, ∑ e ∈ Finset.Icc 2 m, weightedColTerm ω f d e ^ 2 ≤
      cubeWeightedSup ι m ^ 2 := by
  simp_rw [weightedColTerm_eq_weightedRowTerm_antipodal]
  rw [Finset.sum_comm]
  exact sum_weightedRowTerm_sq_le hf hnorm (antipodal ω)

/-- Explicit contraction bound $T_m(f) \le c \cdot M$ on
`Papers.«arxiv-2609.12427».highDegreeSquareFun` with prefactor
`Papers.«arxiv-2609.12427».tailContractionFactor` whenever $\deg(f) \le m$ and $\|f\|_\infty \le 1$.
-/
theorem highDegreeSquareFun_le_tailContractionFactor_mul
    {ι : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → ℂ}
    (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1) :
    highDegreeSquareFun m f ≤ tailContractionFactor * cubeWeightedSup ι m := by
  have hp_pos : 0 < balanceProbLower := balanceProbLower_pos
  have hM_nn : 0 ≤ cubeWeightedSup ι m := cubeWeightedSup_nonneg ι m
  have hpt : ∀ ω : ι → Bool,
      ∑ p ∈ balancedPairs m,
        blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10 ≤
      (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 * cubeWeightedSup ι m) ^ 2 := fun ω ↦ by
    have hstep1 : ∑ p ∈ balancedPairs m,
          blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10 ≤
        9 * ((2 : ℝ) / 3) ^ 10 *
          ((∑ p ∈ balancedPairs m, weightedRowTerm ω f p.1 p.2 ^ 2) +
            ∑ p ∈ balancedPairs m, weightedColTerm ω f p.1 p.2 ^ 2) := by
      refine (Finset.sum_le_sum fun p hp ↦ blockCoeffNorm_sq_div_le_weighted ω f hp).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hrow : ∑ p ∈ balancedPairs m, weightedRowTerm ω f p.1 p.2 ^ 2 ≤
        cubeWeightedSup ι m ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (balancedPairs_subset_product_Icc m)
        fun _ _ _ ↦ sq_nonneg _).trans ?_
      rw [Finset.sum_product' (Finset.Icc 2 m) (Finset.Icc 2 m)
        (fun d e ↦ weightedRowTerm ω f d e ^ 2)]
      exact sum_weightedRowTerm_sq_le hf hnorm ω
    have hcol : ∑ p ∈ balancedPairs m, weightedColTerm ω f p.1 p.2 ^ 2 ≤
        cubeWeightedSup ι m ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (balancedPairs_subset_product_Icc m)
        fun _ _ _ ↦ sq_nonneg _).trans ?_
      rw [Finset.sum_product' (Finset.Icc 2 m) (Finset.Icc 2 m)
        (fun d e ↦ weightedColTerm ω f d e ^ 2)]
      exact sum_weightedColTerm_sq_le hf hnorm ω
    refine hstep1.trans ((mul_le_mul_of_nonneg_left (add_le_add hrow hcol)
      (by positivity)).trans_eq ?_)
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc
      9 * ((2 : ℝ) / 3) ^ 10 * (cubeWeightedSup ι m ^ 2 + cubeWeightedSup ι m ^ 2)
        = 9 * 2 * (((2 : ℝ) / 3) ^ 5) ^ 2 * cubeWeightedSup ι m ^ 2 := by ring
      _ = 9 * Real.sqrt 2 ^ 2 * (((2 : ℝ) / 3) ^ 5) ^ 2 * cubeWeightedSup ι m ^ 2 := by
        rw [hsqrt2]
      _ = (3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 * cubeWeightedSup ι m) ^ 2 := by ring
  have hexp_le := (cubeExpect_mono hpt).trans_eq (cubeExpect_const _)
  have hexp_nn : 0 ≤ cubeExpect (fun ω : ι → Bool ↦
      ∑ p ∈ balancedPairs m,
        blockCoeffNorm ω f p.1 p.2 ^ 2 / ((p.1 + p.2 : ℕ) : ℝ) ^ 10) :=
    cubeExpect_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrpow := Real.rpow_le_rpow hexp_nn hexp_le (by positivity : 0 ≤ (1 : ℝ) / 2)
  have hrhs : ((3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 * cubeWeightedSup ι m) ^ 2) ^
      ((1 : ℝ) / 2) = 3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 * cubeWeightedSup ι m := by
    have hc_nn : 0 ≤ 3 * Real.sqrt 2 * ((2 : ℝ) / 3) ^ 5 * cubeWeightedSup ι m := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_nn]
    norm_num
  rw [hrhs] at hrpow
  refine (highDegreeSquareFun_le_balancedPairs m f).trans ?_
  refine (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq ?_
  rw [tailContractionFactor_def]
  ring

/-- High-degree tail contraction inequality $T_m(f) \le \frac{3}{4} M$ for every complex function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$ with
$\|f\|_\infty \le 1$. -/
theorem highDegreeSquareFun_le_three_fourths_cubeWeightedSup
    {ι : Type*} [Fintype ι] {m : ℕ} {f : (ι → Bool) → ℂ}
    (hf : HasFourierDegreeLEC m f) (hnorm : ‖f‖ ≤ 1) :
    highDegreeSquareFun m f ≤ ((3 : ℝ) / 4) * cubeWeightedSup ι m :=
  (highDegreeSquareFun_le_tailContractionFactor_mul hf hnorm).trans
    (mul_le_mul_of_nonneg_right tailContractionFactor_le_three_fourths (cubeWeightedSup_nonneg ι m))

end DampedAndHypercontractive

end Papers.arxiv_2609_12427
end
