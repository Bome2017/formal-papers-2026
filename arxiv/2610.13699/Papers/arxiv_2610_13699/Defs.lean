module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HypergeometricMean

/-!
# Core Definitions and Algebraic Identities for Second-Type Power Mean Bounds

This module defines the parameter polynomials, parameter regions, comparison functions, and
power-series coefficient sequences used across the paper *The second type of power mean bounds for
the hypergeometric mean* (`arXiv:2610.13699`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.deltaParam`, `Papers.arxiv_2610_13699.deltaGammaOne`,
  `Papers.arxiv_2610_13699.gammaOne`: the discriminant functions $\delta(p)$,
  $\Delta\gamma_1(p)$, and $\gamma_1(p)$.
* `Papers.arxiv_2610_13699.regionE11pm1`, `Papers.arxiv_2610_13699.regionE1pm1neg1`,
  `Papers.arxiv_2610_13699.regionE00neg1`, `Papers.arxiv_2610_13699.secondUpperRegion`,
  `Papers.arxiv_2610_13699.regionEneg1neg1pm1`, `Papers.arxiv_2610_13699.regionEneg1pm11`,
  `Papers.arxiv_2610_13699.regionE001`, `Papers.arxiv_2610_13699.secondLowerRegion`:
  parameter sets for the second-type upper and lower hypergeometric-mean inequalities and their
  exhaustive four-case decompositions.
* `Papers.arxiv_2610_13699.ratioFunc`, `Papers.arxiv_2610_13699.auxFuncOrig`,
  `Papers.arxiv_2610_13699.auxFunc`: the comparison ratio $f_p(x)$ and auxiliary difference
  functions $g_p(x)$.
* `Papers.arxiv_2610_13699.coeffU`, `Papers.arxiv_2610_13699.coeffV`,
  `Papers.arxiv_2610_13699.coeffXi`, `Papers.arxiv_2610_13699.coeffAlpha`,
  `Papers.arxiv_2610_13699.coeffBeta`, `Papers.arxiv_2610_13699.coeffGamma`,
  `Papers.arxiv_2610_13699.coeffTau`, `Papers.arxiv_2610_13699.coeffTheta`,
  `Papers.arxiv_2610_13699.coeffLambda`, `Papers.arxiv_2610_13699.coeffEta`: the Cauchy-product
  and recurrence sequences together with initial values $\xi_0(p)$, $\xi_1(p)$, $\xi_2(p)$ and
  shifted-ratio identities.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - Equations `\label{dp}`, `\label{g1p}` (lines 267–274) and parameter sets in
    `\label{MT-3}` and `\label{MT-4}` (lines 276–322, 1189–1207, 1420–1438).
  - Equations `\label{fp}`, `\label{ln}` (lines 825–961), initial coefficients $\xi_0, \xi_1, \xi_2$
    (lines 1155–1162), and shifted difference $\eta_n$ (lines 1242–1245).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13699

open Finset Polynomial Real
open scoped Nat

/-! ### 1. Discriminant Polynomials and Parameter Regions -/

/-- Linear excess parameter $\delta(p) = a - b + c - p$. -/
def deltaParam (a b c p : ℝ) : ℝ := a - b + c - p

theorem deltaParam_def : deltaParam = fun a b c p ↦ a - b + c - p := by rfl

@[simp, grind =]
theorem deltaParam_apply (a b c p : ℝ) : deltaParam a b c p = a - b + c - p := by rfl

/-- First forward difference $\Delta\gamma_1(p) = -(c + 3) p^2 + 2(2a - 2b + 2c + ab)p - a(a + c)$
of the quadratic sequence $\gamma_n(p)$ at $n = 1$. -/
def deltaGammaOne (a b c p : ℝ) : ℝ :=
  -(c + 3) * p ^ 2 + 2 * (2 * a - 2 * b + 2 * c + a * b) * p - a * (a + c)

theorem deltaGammaOne_def :
    deltaGammaOne = fun a b c p ↦
      -(c + 3) * p ^ 2 + 2 * (2 * a - 2 * b + 2 * c + a * b) * p - a * (a + c) := by rfl

@[simp, grind =]
theorem deltaGammaOne_apply (a b c p : ℝ) :
    deltaGammaOne a b c p =
      -(c + 3) * p ^ 2 + 2 * (2 * a - 2 * b + 2 * c + a * b) * p - a * (a + c) := by rfl

/-- Initial quadratic term
$\gamma_1(p) = -(c + 1) p^2 + (2a - 2b + 2c + 3ab + abc)p - a(b + 1)(a + c)$. -/
def gammaOne (a b c p : ℝ) : ℝ :=
  -(c + 1) * p ^ 2 + (2 * a - 2 * b + 2 * c + 3 * a * b + a * b * c) * p -
    a * (b + 1) * (a + c)

theorem gammaOne_def :
    gammaOne = fun a b c p ↦
      -(c + 1) * p ^ 2 + (2 * a - 2 * b + 2 * c + 3 * a * b + a * b * c) * p -
        a * (b + 1) * (a + c) := by rfl

@[simp, grind =]
theorem gammaOne_apply (a b c p : ℝ) :
    gammaOne a b c p =
      -(c + 1) * p ^ 2 + (2 * a - 2 * b + 2 * c + 3 * a * b + a * b * c) * p -
        a * (b + 1) * (a + c) := by rfl

/-- Parameter set $E_{1, 1, \pm 1} = \{(a, b, c) : \delta(p_0^\ast) \ge 0,\;
\Delta\gamma_1(p_0^\ast) \ge 0\}$. -/
def regionE11pm1 : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ∧
    0 ≤ deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)}

theorem regionE11pm1_def :
    regionE11pm1 =
      {q | 0 ≤ deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ∧
        0 ≤ deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)} := by rfl

@[simp, grind =]
theorem mem_regionE11pm1_iff {a b c : ℝ} :
    (a, b, c) ∈ regionE11pm1 ↔
      0 ≤ deltaParam a b c (hypergeomSecondOrder a b c) ∧
        0 ≤ deltaGammaOne a b c (hypergeomSecondOrder a b c) := by rfl

/-- Parameter set $E_{1, \pm 1, -1} = \{(a, b, c) : \delta(p_0^\ast) > 0,\;
\gamma_1(p_0^\ast) \le 0\}$. -/
def regionE1pm1neg1 : Set (ℝ × ℝ × ℝ) :=
  {q | 0 < deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ∧
    gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0}

theorem regionE1pm1neg1_def :
    regionE1pm1neg1 =
      {q | 0 < deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ∧
        gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_regionE1pm1neg1_iff {a b c : ℝ} :
    (a, b, c) ∈ regionE1pm1neg1 ↔
      0 < deltaParam a b c (hypergeomSecondOrder a b c) ∧
        gammaOne a b c (hypergeomSecondOrder a b c) ≤ 0 := by rfl

/-- Degenerate boundary set $E_{0, 0, -1} = \{(a, b, c) : \delta(p_0^\ast) = 0,\;
\Delta\gamma_1(p_0^\ast) = 0,\; \gamma_1(p_0^\ast) \le 0\}$. -/
def regionE00neg1 : Set (ℝ × ℝ × ℝ) :=
  {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
    deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
    gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0}

theorem regionE00neg1_def :
    regionE00neg1 =
      {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
        deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
        gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_regionE00neg1_iff {a b c : ℝ} :
    (a, b, c) ∈ regionE00neg1 ↔
      deltaParam a b c (hypergeomSecondOrder a b c) = 0 ∧
        deltaGammaOne a b c (hypergeomSecondOrder a b c) = 0 ∧
        gammaOne a b c (hypergeomSecondOrder a b c) ≤ 0 := by rfl

/-- Combined parameter region $(E_{1, 1, \pm 1} \cup E_{1, \pm 1, -1}) \setminus E_{0, 0, -1}$
for the second-type upper power-mean bound. -/
def secondUpperRegion : Set (ℝ × ℝ × ℝ) :=
  (regionE11pm1 ∪ regionE1pm1neg1) \ regionE00neg1

theorem secondUpperRegion_def :
    secondUpperRegion = (regionE11pm1 ∪ regionE1pm1neg1) \ regionE00neg1 := by rfl

@[simp, grind =]
theorem mem_secondUpperRegion_iff {a b c : ℝ} :
    (a, b, c) ∈ secondUpperRegion ↔
      ((a, b, c) ∈ regionE11pm1 ∨ (a, b, c) ∈ regionE1pm1neg1) ∧
        (a, b, c) ∉ regionE00neg1 := by rfl

/-- Four-case partition of $(E_{1, 1, \pm 1} \cup E_{1, \pm 1, -1}) \setminus E_{0, 0, -1}$
into Cases 1–4. -/
theorem mem_secondUpperRegion_cases {a b c : ℝ} :
    (a, b, c) ∈ secondUpperRegion ↔
      let p := hypergeomSecondOrder a b c
      (0 ≤ deltaParam a b c p ∧ 0 ≤ deltaGammaOne a b c p ∧ 0 < gammaOne a b c p) ∨
      (0 < deltaParam a b c p ∧ 0 ≤ deltaGammaOne a b c p ∧ gammaOne a b c p ≤ 0) ∨
      (deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p ∧ gammaOne a b c p ≤ 0) ∨
      (0 < deltaParam a b c p ∧ deltaGammaOne a b c p < 0 ∧ gammaOne a b c p ≤ 0) := by
  simp only [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE1pm1neg1_iff,
    mem_regionE00neg1_iff]
  set d := deltaParam a b c (hypergeomSecondOrder a b c)
  set dg := deltaGammaOne a b c (hypergeomSecondOrder a b c)
  set g1 := gammaOne a b c (hypergeomSecondOrder a b c)
  constructor
  · rintro ⟨⟨hd, hdg⟩ | ⟨hd, hg1⟩, hnot⟩
    · rcases lt_or_ge 0 g1 with hg1 | hg1
      · exact Or.inl ⟨hd, hdg, hg1⟩
      · rcases eq_or_lt_of_le hd with hd0 | hd_pos
        · rcases eq_or_lt_of_le hdg with hdg0 | hdg_pos
          · exact False.elim (hnot ⟨hd0.symm, hdg0.symm, hg1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hd0.symm, hdg_pos, hg1⟩))
        · exact Or.inr (Or.inl ⟨hd_pos, hdg, hg1⟩)
    · rcases le_or_gt 0 dg with hdg | hdg
      · exact Or.inr (Or.inl ⟨hd, hdg, hg1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hdg, hg1⟩))
  · rintro (⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩)
    · exact ⟨Or.inl ⟨hd, hdg⟩, fun ⟨_, _, hle⟩ ↦ by linarith⟩
    · exact ⟨Or.inl ⟨hd.le, hdg⟩, fun ⟨hd0, _, _⟩ ↦ by linarith⟩
    · exact ⟨Or.inl ⟨hd.symm.le, hdg.le⟩, fun ⟨_, hdg0, _⟩ ↦ by linarith⟩
    · exact ⟨Or.inr ⟨hd, hg1⟩, fun ⟨hd0, _, _⟩ ↦ by linarith⟩

/-- Parameter set $E_{-1, -1, \pm 1} = \{(a, b, c) : \delta(p_0^\ast) \le 0,\;
\Delta\gamma_1(p_0^\ast) \le 0\}$. -/
def regionEneg1neg1pm1 : Set (ℝ × ℝ × ℝ) :=
  {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0 ∧
    deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0}

theorem regionEneg1neg1pm1_def :
    regionEneg1neg1pm1 =
      {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0 ∧
        deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) ≤ 0} := by rfl

@[simp, grind =]
theorem mem_regionEneg1neg1pm1_iff {a b c : ℝ} :
    (a, b, c) ∈ regionEneg1neg1pm1 ↔
      deltaParam a b c (hypergeomSecondOrder a b c) ≤ 0 ∧
        deltaGammaOne a b c (hypergeomSecondOrder a b c) ≤ 0 := by rfl

/-- Parameter set $E_{-1, \pm 1, 1} = \{(a, b, c) : \delta(p_0^\ast) < 0,\;
\gamma_1(p_0^\ast) \ge 0\}$. -/
def regionEneg1pm11 : Set (ℝ × ℝ × ℝ) :=
  {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) < 0 ∧
    0 ≤ gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)}

theorem regionEneg1pm11_def :
    regionEneg1pm11 =
      {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) < 0 ∧
        0 ≤ gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)} := by rfl

@[simp, grind =]
theorem mem_regionEneg1pm11_iff {a b c : ℝ} :
    (a, b, c) ∈ regionEneg1pm11 ↔
      deltaParam a b c (hypergeomSecondOrder a b c) < 0 ∧
        0 ≤ gammaOne a b c (hypergeomSecondOrder a b c) := by rfl

/-- Degenerate boundary set $E_{0, 0, 1} = \{(a, b, c) : \delta(p_0^\ast) = 0,\;
\Delta\gamma_1(p_0^\ast) = 0,\; \gamma_1(p_0^\ast) \ge 0\}$. -/
def regionE001 : Set (ℝ × ℝ × ℝ) :=
  {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
    deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
    0 ≤ gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)}

theorem regionE001_def :
    regionE001 =
      {q | deltaParam q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
        deltaGammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2) = 0 ∧
        0 ≤ gammaOne q.1 q.2.1 q.2.2 (hypergeomSecondOrder q.1 q.2.1 q.2.2)} := by rfl

@[simp, grind =]
theorem mem_regionE001_iff {a b c : ℝ} :
    (a, b, c) ∈ regionE001 ↔
      deltaParam a b c (hypergeomSecondOrder a b c) = 0 ∧
        deltaGammaOne a b c (hypergeomSecondOrder a b c) = 0 ∧
        0 ≤ gammaOne a b c (hypergeomSecondOrder a b c) := by rfl

/-- Combined parameter region $(E_{-1, -1, \pm 1} \cup E_{-1, \pm 1, 1}) \setminus E_{0, 0, 1}$
for the second-type lower power-mean bound. -/
def secondLowerRegion : Set (ℝ × ℝ × ℝ) :=
  (regionEneg1neg1pm1 ∪ regionEneg1pm11) \ regionE001

theorem secondLowerRegion_def :
    secondLowerRegion = (regionEneg1neg1pm1 ∪ regionEneg1pm11) \ regionE001 := by rfl

@[simp, grind =]
theorem mem_secondLowerRegion_iff {a b c : ℝ} :
    (a, b, c) ∈ secondLowerRegion ↔
      ((a, b, c) ∈ regionEneg1neg1pm1 ∨ (a, b, c) ∈ regionEneg1pm11) ∧
        (a, b, c) ∉ regionE001 := by rfl

/-- Four-case partition of $(E_{-1, -1, \pm 1} \cup E_{-1, \pm 1, 1}) \setminus E_{0, 0, 1}$
into Cases 1–4. -/
theorem mem_secondLowerRegion_cases {a b c : ℝ} :
    (a, b, c) ∈ secondLowerRegion ↔
      let p := hypergeomSecondOrder a b c
      (deltaParam a b c p ≤ 0 ∧ deltaGammaOne a b c p ≤ 0 ∧ gammaOne a b c p < 0) ∨
      (deltaParam a b c p < 0 ∧ deltaGammaOne a b c p ≤ 0 ∧ 0 ≤ gammaOne a b c p) ∨
      (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p < 0 ∧ 0 ≤ gammaOne a b c p) ∨
      (deltaParam a b c p < 0 ∧ 0 < deltaGammaOne a b c p ∧ 0 ≤ gammaOne a b c p) := by
  simp only [mem_secondLowerRegion_iff, mem_regionEneg1neg1pm1_iff, mem_regionEneg1pm11_iff,
    mem_regionE001_iff]
  set d := deltaParam a b c (hypergeomSecondOrder a b c)
  set dg := deltaGammaOne a b c (hypergeomSecondOrder a b c)
  set g1 := gammaOne a b c (hypergeomSecondOrder a b c)
  constructor
  · rintro ⟨⟨hd, hdg⟩ | ⟨hd, hg1⟩, hnot⟩
    · rcases lt_or_ge g1 0 with hg1 | hg1
      · exact Or.inl ⟨hd, hdg, hg1⟩
      · rcases lt_or_eq_of_le hd with hd_neg | hd0
        · exact Or.inr (Or.inl ⟨hd_neg, hdg, hg1⟩)
        · rcases lt_or_eq_of_le hdg with hdg_neg | hdg0
          · exact Or.inr (Or.inr (Or.inl ⟨hd0, hdg_neg, hg1⟩))
          · exact False.elim (hnot ⟨hd0, hdg0, hg1⟩)
    · rcases le_or_gt dg 0 with hdg | hdg
      · exact Or.inr (Or.inl ⟨hd, hdg, hg1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hdg, hg1⟩))
  · rintro (⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩ | ⟨hd, hdg, hg1⟩)
    · exact ⟨Or.inl ⟨hd, hdg⟩, fun ⟨_, _, hge⟩ ↦ by linarith⟩
    · exact ⟨Or.inl ⟨hd.le, hdg⟩, fun ⟨hd0, _, _⟩ ↦ by linarith⟩
    · exact ⟨Or.inl ⟨hd.le, hdg.le⟩, fun ⟨_, hdg0, _⟩ ↦ by linarith⟩
    · exact ⟨Or.inr ⟨hd, hg1⟩, fun ⟨hd0, _, _⟩ ↦ by linarith⟩

/-! ### 2. Ratio Function $f_p(x)$ and Auxiliary Functions $g_p(x)$ -/

/-- Comparison ratio $f_p(x) = \mathrm{Hm}_a(b, c; x) / M_p(1 - x; b / c)$. -/
def ratioFunc (a b c p x : ℝ) : ℝ :=
  hypergeomMean a b c x / binPowerMean p (1 - x) (b / c)

theorem ratioFunc_def :
    ratioFunc = fun a b c p x ↦ hypergeomMean a b c x / binPowerMean p (1 - x) (b / c) := by rfl

@[simp, grind =]
theorem ratioFunc_apply (a b c p x : ℝ) :
    ratioFunc a b c p x = hypergeomMean a b c x / binPowerMean p (1 - x) (b / c) := by rfl

/-- Unit initial value $f_p(0) = 1$ of the comparison ratio. -/
theorem ratioFunc_zero (a b c p : ℝ) : ratioFunc a b c p 0 = 1 := by
  simp

/-- Unsimplified logarithmic-derivative numerator
$\frac{c}{c - b}(1 - x)^{p - 1} F(-a, b; c; x) -
(1 + \frac{b}{c - b}(1 - x)^p) F(1 - a, b + 1; c + 1; x)$. -/
def auxFuncOrig (a b c p x : ℝ) : ℝ :=
  (c / (c - b)) * (1 - x) ^ (p - 1) * ordinaryHypergeometric (-a) b c x -
    (1 + (b / (c - b)) * (1 - x) ^ p) * ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x

theorem auxFuncOrig_def :
    auxFuncOrig = fun a b c p x ↦
      (c / (c - b)) * (1 - x) ^ (p - 1) * ordinaryHypergeometric (-a) b c x -
        (1 + (b / (c - b)) * (1 - x) ^ p) *
          ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x := by rfl

@[simp, grind =]
theorem auxFuncOrig_apply (a b c p x : ℝ) :
    auxFuncOrig a b c p x =
      (c / (c - b)) * (1 - x) ^ (p - 1) * ordinaryHypergeometric (-a) b c x -
        (1 + (b / (c - b)) * (1 - x) ^ p) *
          ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x := by rfl

/-- Simplified auxiliary function
$g_p(x) = (1 - x)^{p - 1} F(1 - a, b; c + 1; x) - F(1 - a, b + 1; c + 1; x)$. -/
def auxFunc (a b c p x : ℝ) : ℝ :=
  (1 - x) ^ (p - 1) * ordinaryHypergeometric (1 - a) b (c + 1) x -
    ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x

theorem auxFunc_def :
    auxFunc = fun a b c p x ↦
      (1 - x) ^ (p - 1) * ordinaryHypergeometric (1 - a) b (c + 1) x -
        ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x := by rfl

@[simp, grind =]
theorem auxFunc_apply (a b c p x : ℝ) :
    auxFunc a b c p x =
      (1 - x) ^ (p - 1) * ordinaryHypergeometric (1 - a) b (c + 1) x -
        ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x := by rfl

/-! ### 3. Power-Series Coefficient Sequences and Recurrence Parameters -/

/-- Cauchy-product coefficient
$u_n(p) = \sum_{k=0}^{n} \frac{(1 - p)_{n - k}}{(n - k)!}
\frac{(1 - a)_k (b)_k}{k! (c + 1)_k}$ of $(1 - x)^{p - 1} F(1 - a, b; c + 1; x)$. -/
def coeffU (a b c p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1),
    ((ascPochhammer ℝ (n - k)).eval (1 - p) / ((n - k)! : ℝ)) *
      (((ascPochhammer ℝ k).eval (1 - a) * (ascPochhammer ℝ k).eval b) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval (c + 1)))

theorem coeffU_def :
    coeffU = fun a b c p (n : ℕ) ↦
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (1 - p) / ((n - k)! : ℝ)) *
          (((ascPochhammer ℝ k).eval (1 - a) * (ascPochhammer ℝ k).eval b) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval (c + 1))) := by rfl

theorem coeffU_apply (a b c p : ℝ) (n : ℕ) :
    coeffU a b c p n =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (1 - p) / ((n - k)! : ℝ)) *
          (((ascPochhammer ℝ k).eval (1 - a) * (ascPochhammer ℝ k).eval b) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval (c + 1))) := by rfl

/-- Power-series coefficient $v_n = \frac{(1 - a)_n (b + 1)_n}{n! (c + 1)_n}$ of
$F(1 - a, b + 1; c + 1; x)$. -/
def coeffV (a b c : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval (1 - a) * (ascPochhammer ℝ n).eval (b + 1)) /
    ((n ! : ℝ) * (ascPochhammer ℝ n).eval (c + 1))

theorem coeffV_def :
    coeffV = fun a b c (n : ℕ) ↦
      ((ascPochhammer ℝ n).eval (1 - a) * (ascPochhammer ℝ n).eval (b + 1)) /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval (c + 1)) := by rfl

@[simp, grind =]
theorem coeffV_apply (a b c : ℝ) (n : ℕ) :
    coeffV a b c n =
      ((ascPochhammer ℝ n).eval (1 - a) * (ascPochhammer ℝ n).eval (b + 1)) /
        ((n ! : ℝ) * (ascPochhammer ℝ n).eval (c + 1)) := by rfl

/-- Difference sequence $\xi_n(p) = u_n(p) - v_n$ of coefficients of $g_p(x)$. -/
def coeffXi (a b c p : ℝ) (n : ℕ) : ℝ :=
  coeffU a b c p n - coeffV a b c n

theorem coeffXi_def :
    coeffXi = fun a b c p (n : ℕ) ↦ coeffU a b c p n - coeffV a b c n := by rfl

theorem coeffXi_apply (a b c p : ℝ) (n : ℕ) :
    coeffXi a b c p n = coeffU a b c p n - coeffV a b c n := by rfl

/-- First recurrence multiplier $\alpha_n$ in $u_{n + 1} = \alpha_n u_n - \beta_n u_{n - 1}$. -/
def coeffAlpha (a b c p : ℝ) (n : ℕ) : ℝ :=
  (2 * (n : ℝ) ^ 2 + (c - a + b - 2 * p + 3) * (n : ℝ) +
    (1 - a) * b + (c + 1) * (1 - p)) /
    (((n : ℝ) + 1) * ((n : ℝ) + c + 1))

theorem coeffAlpha_def :
    coeffAlpha = fun a b c p (n : ℕ) ↦
      (2 * (n : ℝ) ^ 2 + (c - a + b - 2 * p + 3) * (n : ℝ) +
        (1 - a) * b + (c + 1) * (1 - p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

@[simp, grind =]
theorem coeffAlpha_apply (a b c p : ℝ) (n : ℕ) :
    coeffAlpha a b c p n =
      (2 * (n : ℝ) ^ 2 + (c - a + b - 2 * p + 3) * (n : ℝ) +
        (1 - a) * b + (c + 1) * (1 - p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

/-- Second recurrence multiplier $\beta_n = \frac{(n + 1 - a - p)(n + b - p)}{(n + 1)(n + c + 1)}$.
-/
def coeffBeta (a b c p : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) + 1 - a - p) * ((n : ℝ) + b - p)) /
    (((n : ℝ) + 1) * ((n : ℝ) + c + 1))

theorem coeffBeta_def :
    coeffBeta = fun a b c p (n : ℕ) ↦
      (((n : ℝ) + 1 - a - p) * ((n : ℝ) + b - p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

@[simp, grind =]
theorem coeffBeta_apply (a b c p : ℝ) (n : ℕ) :
    coeffBeta a b c p n =
      (((n : ℝ) + 1 - a - p) * ((n : ℝ) + b - p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

/-- Quadratic residual sequence
$\gamma_n(p) = n^2 p(a - b + c - p) + ab(p(c + 1) - (c + a))
- n[c p^2 - (a - b + c + 2ab)p + a(a + c)]$. -/
def coeffGamma (a b c p : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * p * (a - b + c - p) + a * b * (p * (c + 1) - (c + a)) -
    (n : ℝ) * (c * p ^ 2 - (a - b + c + 2 * a * b) * p + a * (a + c))

theorem coeffGamma_def :
    coeffGamma = fun a b c p (n : ℕ) ↦
      (n : ℝ) ^ 2 * p * (a - b + c - p) + a * b * (p * (c + 1) - (c + a)) -
        (n : ℝ) * (c * p ^ 2 - (a - b + c + 2 * a * b) * p + a * (a + c)) := by rfl

@[simp, grind =]
theorem coeffGamma_apply (a b c p : ℝ) (n : ℕ) :
    coeffGamma a b c p n =
      (n : ℝ) ^ 2 * p * (a - b + c - p) + a * b * (p * (c + 1) - (c + a)) -
        (n : ℝ) * (c * p ^ 2 - (a - b + c + 2 * a * b) * p + a * (a + c)) := by rfl

/-- Reciprocal denominator factor $\tau_n = [n(n + 1)(n + c)(n + c + 1)]^{-1}$. -/
def coeffTau (c : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + c) * ((n : ℝ) + c + 1))⁻¹

theorem coeffTau_def :
    coeffTau = fun c (n : ℕ) ↦
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + c) * ((n : ℝ) + c + 1))⁻¹ := by rfl

@[simp, grind =]
theorem coeffTau_apply (c : ℝ) (n : ℕ) :
    coeffTau c n = ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + c) * ((n : ℝ) + c + 1))⁻¹ := by rfl

/-- Consecutive ratio $\theta_n = \frac{v_{n + 1}}{v_n} =
\frac{(n + 1 - a)(n + b + 1)}{(n + 1)(n + c + 1)}$. -/
def coeffTheta (a b c : ℝ) (n : ℕ) : ℝ :=
  (((n : ℝ) + 1 - a) * ((n : ℝ) + b + 1)) /
    (((n : ℝ) + 1) * ((n : ℝ) + c + 1))

theorem coeffTheta_def :
    coeffTheta = fun a b c (n : ℕ) ↦
      (((n : ℝ) + 1 - a) * ((n : ℝ) + b + 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

@[simp, grind =]
theorem coeffTheta_apply (a b c : ℝ) (n : ℕ) :
    coeffTheta a b c n =
      (((n : ℝ) + 1 - a) * ((n : ℝ) + b + 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

/-- Shifted recurrence multiplier
$\lambda_n(p) = \alpha_n - \theta_n =
\frac{n^2 + (c - 2p + 1)n + (a + c - p - cp)}{(n + 1)(n + c + 1)}$. -/
def coeffLambda (a c p : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + (c - 2 * p + 1) * (n : ℝ) + (a + c - p - c * p)) /
    (((n : ℝ) + 1) * ((n : ℝ) + c + 1))

theorem coeffLambda_def :
    coeffLambda = fun a c p (n : ℕ) ↦
      ((n : ℝ) ^ 2 + (c - 2 * p + 1) * (n : ℝ) + (a + c - p - c * p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

@[simp, grind =]
theorem coeffLambda_apply (a c p : ℝ) (n : ℕ) :
    coeffLambda a c p n =
      ((n : ℝ) ^ 2 + (c - 2 * p + 1) * (n : ℝ) + (a + c - p - c * p)) /
        (((n : ℝ) + 1) * ((n : ℝ) + c + 1)) := by rfl

/-- Auxiliary first-order difference $\eta_{n + 1}(p) = \xi_{n + 1}(p) - \theta_n \xi_n(p)$
(with $\eta_0(p) = 0$). -/
def coeffEta (a b c p : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => coeffXi a b c p (m + 1) - coeffTheta a b c m * coeffXi a b c p m

theorem coeffEta_def :
    coeffEta = fun a b c p (n : ℕ) ↦
      match n with
      | 0 => 0
      | m + 1 => coeffXi a b c p (m + 1) - coeffTheta a b c m * coeffXi a b c p m := by rfl

@[simp, grind =]
theorem coeffEta_zero (a b c p : ℝ) : coeffEta a b c p 0 = 0 := by rfl

@[simp, grind =]
theorem coeffEta_succ (a b c p : ℝ) (n : ℕ) :
    coeffEta a b c p (n + 1) =
      coeffXi a b c p (n + 1) - coeffTheta a b c n * coeffXi a b c p n := by rfl

/-! ### 4. Initial Values and Elementary Algebraic Identities -/

@[simp, grind =]
theorem coeffU_zero (a b c p : ℝ) : coeffU a b c p 0 = 1 := by
  simp [coeffU_apply]

/-- Initial series coefficient $v_0 = 1$. -/
theorem coeffV_zero (a b c : ℝ) : coeffV a b c 0 = 1 := by
  simp

@[simp, grind =]
theorem coeffXi_zero (a b c p : ℝ) : coeffXi a b c p 0 = 0 := by
  simp [coeffXi_apply]

/-- Initial Cauchy-product coefficient $u_1(p) = \frac{(1 - a)b}{c + 1} - p + 1$ when
$c + 1 \ne 0$. -/
theorem coeffU_one (a b : ℝ) {c : ℝ} (hc : c + 1 ≠ 0) (p : ℝ) :
    coeffU a b c p 1 = (1 - a) * b / (c + 1) - p + 1 := by
  rw [coeffU_apply, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, tsub_self, ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one]
  field_simp [hc]
  ring

/-- Initial series coefficient $v_1 = \frac{(1 - a)(b + 1)}{c + 1}$. -/
theorem coeffV_one (a b c : ℝ) : coeffV a b c 1 = (1 - a) * (b + 1) / (c + 1) := by
  simp [coeffV_apply]

/-- Linear coefficient $\xi_1(p) = \frac{a + c}{c + 1} - p = p_0 - p$ when $c + 1 \ne 0$. -/
theorem coeffXi_one (a b : ℝ) {c : ℝ} (hc : c + 1 ≠ 0) (p : ℝ) :
    coeffXi a b c p 1 = hypergeomFirstOrder a c - p := by
  rw [coeffXi_apply, coeffU_one a b hc p, coeffV_one, hypergeomFirstOrder_apply]
  have hc' : 1 + c ≠ 0 := fun h ↦ hc (by linarith)
  field_simp [hc, hc']
  ring

/-- Initial shifted difference $\eta_1(p) = \xi_1(p)$. -/
theorem coeffEta_one (a b c p : ℝ) : coeffEta a b c p 1 = coeffXi a b c p 1 := by
  simp

/-- Quadratic coefficient formula for $\xi_2(p)$ when $c + 1 \ne 0$ and $c + 2 \ne 0$. -/
theorem coeffXi_two (a b : ℝ) {c : ℝ} (hc1 : c + 1 ≠ 0) (hc2 : c + 2 ≠ 0) (p : ℝ) :
    coeffXi a b c p 2 =
      (1 / 2 : ℝ) * p ^ 2 - (1 / 2 : ℝ) * p * ((2 * b + 3 * c - 2 * a * b + 3) / (c + 1)) -
        (a + c) * (a - b - c + a * b - 3) / ((c + 1) * (c + 2)) := by
  rw [coeffXi_apply, coeffU_apply, coeffV_apply]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, tsub_self, show 2 - 1 = 1 from rfl, ascPochhammer_zero, eval_one,
    ascPochhammer_one, eval_X, ascPochhammer_succ_eval, Nat.cast_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, div_one, one_mul, mul_one]
  have hc2' : c + 1 + 1 ≠ 0 := fun h ↦ hc2 (by linarith)
  field_simp [hc1, hc2, hc2']
  ring

/-- Agreement $\gamma_n(p)\big|_{n = 1} = \gamma_1(p)$. -/
theorem coeffGamma_one (a b c p : ℝ) : coeffGamma a b c p 1 = gammaOne a b c p := by
  simp only [coeffGamma_apply, gammaOne_apply, Nat.cast_one]
  ring

/-- Consecutive ratio identity $v_{n + 1} = \theta_n v_n$ when $c + 1 + n \ne 0$. -/
theorem coeffV_succ (a b : ℝ) {c : ℝ} {n : ℕ} (hc : c + 1 + (n : ℝ) ≠ 0) :
    coeffV a b c (n + 1) = coeffTheta a b c n * coeffV a b c n := by
  simp only [coeffV_apply, coeffTheta_apply, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcn : (n : ℝ) + c + 1 ≠ 0 := fun h ↦ hc (by linarith)
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn1, hcn, hc, hfac]
  ring

/-- Difference identity $\alpha_n - \theta_n = \lambda_n(p)$. -/
theorem coeffAlpha_sub_coeffTheta (a b c p : ℝ) (n : ℕ) :
    coeffAlpha a b c p n - coeffTheta a b c n = coeffLambda a c p n := by
  simp only [coeffAlpha_apply, coeffTheta_apply, coeffLambda_apply]
  rw [← sub_div]
  congr 1
  ring

/-- Evaluation $\lambda_1(p) = \frac{a + 2c + 2 - (3 + c)p}{2(c + 2)}$. -/
theorem coeffLambda_one (a c p : ℝ) :
    coeffLambda a c p 1 = (a + 2 * c + 2 - (3 + c) * p) / (2 * (c + 2)) := by
  simp only [coeffLambda_apply, Nat.cast_one]
  congr 1 <;> ring

end Papers.arxiv_2610_13699

end
