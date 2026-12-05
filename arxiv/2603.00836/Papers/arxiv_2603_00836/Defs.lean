module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Shared Definitions for `arXiv:2603.00836v3`

This spine module defines the Rogers dilogarithm on top of `Complex.polylog`
(`PaperLib.Analysis.SpecialFunctions.ComplexPolylog`), together with the canonical parameters,
rank-$2$ exponent matrices, symmetrizers, and Neumann–Zagier / Nahm systems used throughout
Cetin Hakimoglu-Brown, *On a conjecture due to Kanade related to Nahm sums*
(`arXiv:2603.00836v3`, `main.tex`).

## Main declarations

* `Papers.arxiv_2603_00836.rogersDilog`, `Papers.arxiv_2603_00836.rogersDilog_def`
* `Papers.arxiv_2603_00836.kanadeQ₁`, `Papers.arxiv_2603_00836.kanadeQ₁_def`,
  `Papers.arxiv_2603_00836.kanadeQ₂`, `Papers.arxiv_2603_00836.kanadeQ₂_def`
* `Papers.arxiv_2603_00836.kanadeX`, `Papers.arxiv_2603_00836.kanadeY`,
  `Papers.arxiv_2603_00836.kanadeZ`, `Papers.arxiv_2603_00836.kanadeA`,
  `Papers.arxiv_2603_00836.kanadeB`, `Papers.arxiv_2603_00836.kanadeC`,
  `Papers.arxiv_2603_00836.kanadeH`
* `Papers.arxiv_2603_00836.kanadeJ`, `Papers.arxiv_2603_00836.kanadeBeta`,
  `Papers.arxiv_2603_00836.kanadeAlpha`, `Papers.arxiv_2603_00836.m19Eta`,
  `Papers.arxiv_2603_00836.m19Lambda`
* `Papers.arxiv_2603_00836.rankTwoExponentMatrix`,
  `Papers.arxiv_2603_00836.symmetrizerDiag`,
  `Papers.arxiv_2603_00836.IsRankTwoExponentSolution`,
  `Papers.arxiv_2603_00836.IsNeumannZagierSolution`,
  `Papers.arxiv_2603_00836.effectiveCentralCharge`
* `Papers.arxiv_2603_00836.kanadeExponentMatrixB`,
  `Papers.arxiv_2603_00836.kanadeSymmetrizerD`,
  `Papers.arxiv_2603_00836.weight19MatrixB₁`,
  `Papers.arxiv_2603_00836.weight19SymmetrizerD₁`,
  `Papers.arxiv_2603_00836.weight19MatrixB₂`,
  `Papers.arxiv_2603_00836.weight19SymmetrizerD₂`
-/

public section

namespace Papers.arxiv_2603_00836

open Matrix Real

/-! ### Rogers Dilogarithm via `Complex.polylog` (`\eqref{eq:Ldef}`) -/

/-- Rogers dilogarithm $\mathrm{L}(x) = \mathrm{Li}_2(x) + \frac{1}{2} \log x \log(1 - x)$
(`\eqref{eq:Ldef}`), built on `Complex.polylog`
(`PaperLib.Analysis.SpecialFunctions.ComplexPolylog`); for $x \in [0, 1]$ this gives
$\sum_{n \ge 1} x^n / n^2 + \frac{1}{2}\log x \log(1 - x)$ and satisfies
$\mathrm{L}(1) = \pi^2 / 6$. -/
noncomputable def rogersDilog (x : ℝ) : ℝ :=
  (Complex.polylog 2 (x : ℂ)).re + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x)

/-- Definitional formula for `rogersDilog`. -/
theorem rogersDilog_def (x : ℝ) :
    rogersDilog x =
      (Complex.polylog 2 (x : ℂ)).re + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x) := by
  rfl

/-! ### Kanade Conjecture Parameters (Sections 1–2) -/

/-- Kanade's first argument $Q_1 = 1 - 2\sin(\pi / 18)$ (`\eqref{eq:Qdef}`). -/
noncomputable def kanadeQ₁ : ℝ := 1 - 2 * Real.sin (Real.pi / 18)

/-- Definitional formula for `kanadeQ₁`. -/
theorem kanadeQ₁_def : kanadeQ₁ = 1 - 2 * Real.sin (Real.pi / 18) := by rfl

/-- Kanade's second argument $Q_2 = \bigl(4\sin^2(\pi / 18) + 4\sin(\pi / 18)\bigr)^{1/3}$
(`\eqref{eq:Qdef}`). -/
noncomputable def kanadeQ₂ : ℝ :=
  Real.rpow (4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18)) (1 / 3 : ℝ)

/-- Definitional formula for `kanadeQ₂`. -/
theorem kanadeQ₂_def :
    kanadeQ₂ =
      Real.rpow (4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18)) (1 / 3 : ℝ) := by
  rfl

/-- The algebraic parameter $x = \frac{1}{2}\sec(\pi / 9)$ (`\eqref{eq:xyz}`). -/
noncomputable def kanadeX : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / 9))⁻¹

/-- Definitional formula for `kanadeX`. -/
theorem kanadeX_def : kanadeX = (1 / 2 : ℝ) * (Real.cos (Real.pi / 9))⁻¹ := by rfl

/-- The parameter $y = \frac{1}{1 + x}$ (`\eqref{eq:xyz}`). -/
noncomputable def kanadeY : ℝ := 1 / (1 + kanadeX)

/-- Definitional formula for `kanadeY`. -/
theorem kanadeY_def : kanadeY = 1 / (1 + kanadeX) := by rfl

/-- The parameter $z = \frac{x}{1 + x}$ (`\eqref{eq:xyz}`). -/
noncomputable def kanadeZ : ℝ := kanadeX / (1 + kanadeX)

/-- Definitional formula for `kanadeZ`. -/
theorem kanadeZ_def : kanadeZ = kanadeX / (1 + kanadeX) := by rfl

/-- The auxiliary parameter $a = \frac{1}{x + 2}$ (`\eqref{eq:aux}`). -/
noncomputable def kanadeA : ℝ := 1 / (kanadeX + 2)

/-- Definitional formula for `kanadeA`. -/
theorem kanadeA_def : kanadeA = 1 / (kanadeX + 2) := by rfl

/-- The auxiliary parameter $b = \frac{x^2}{1 + x}$ (`\eqref{eq:aux}`). -/
noncomputable def kanadeB : ℝ := kanadeX ^ 2 / (1 + kanadeX)

/-- Definitional formula for `kanadeB`. -/
theorem kanadeB_def : kanadeB = kanadeX ^ 2 / (1 + kanadeX) := by rfl

/-- The auxiliary parameter $c = \frac{1}{x(x + 2)}$ (`\eqref{eq:aux}`). -/
noncomputable def kanadeC : ℝ := 1 / (kanadeX * (kanadeX + 2))

/-- Definitional formula for `kanadeC`. -/
theorem kanadeC_def : kanadeC = 1 / (kanadeX * (kanadeX + 2)) := by rfl

/-- The auxiliary parameter $h = \frac{x}{1 + 2x}$ (`\eqref{eq:aux}`). -/
noncomputable def kanadeH : ℝ := kanadeX / (1 + 2 * kanadeX)

/-- Definitional formula for `kanadeH`. -/
theorem kanadeH_def : kanadeH = kanadeX / (1 + 2 * kanadeX) := by rfl

/-! ### Parameters for the Weight-$19$ Identity and Appendix A (Sections 2, 4, Appendix A) -/

/-- The cubic root parameter $j = \frac{1}{2}\sec(2\pi / 9)$ (`\eqref{eq:jbeta}`). -/
noncomputable def kanadeJ : ℝ := (1 / 2 : ℝ) * (Real.cos (2 * Real.pi / 9))⁻¹

/-- Definitional formula for `kanadeJ`. -/
theorem kanadeJ_def : kanadeJ = (1 / 2 : ℝ) * (Real.cos (2 * Real.pi / 9))⁻¹ := by rfl

/-- The parameter $\beta = \frac{(1 - j)^2}{j}$ (`\eqref{eq:jbeta}`, `\eqref{eq:alphabeta}`). -/
noncomputable def kanadeBeta : ℝ := (1 - kanadeJ) ^ 2 / kanadeJ

/-- Definitional formula for `kanadeBeta`. -/
theorem kanadeBeta_def : kanadeBeta = (1 - kanadeJ) ^ 2 / kanadeJ := by rfl

/-- The weight-$19$ parameter $\alpha = j^2 (1 - j)^3$ (`\eqref{eq:alphabeta}`). -/
noncomputable def kanadeAlpha : ℝ := kanadeJ ^ 2 * (1 - kanadeJ) ^ 3

/-- Definitional formula for `kanadeAlpha`. -/
theorem kanadeAlpha_def : kanadeAlpha = kanadeJ ^ 2 * (1 - kanadeJ) ^ 3 := by rfl

/-- The Appendix A parameter $\eta = 1 - j$ (`\eqref{eq:xylambda}`). -/
noncomputable def m19Eta : ℝ := 1 - kanadeJ

/-- Definitional formula for `m19Eta`. -/
theorem m19Eta_def : m19Eta = 1 - kanadeJ := by rfl

/-- The Appendix A parameter $\lambda = 2 - j^{-1}$ (`\eqref{eq:xylambda}`). -/
noncomputable def m19Lambda : ℝ := 2 - kanadeJ⁻¹

/-- Definitional formula for `m19Lambda`. -/
theorem m19Lambda_def : m19Lambda = 2 - kanadeJ⁻¹ := by rfl

/-! ### Rank-$2$ Exponent Matrices, Symmetrizers, and Nahm/Neumann–Zagier Systems (Sections 3–5) -/

/-- Rank-$2$ exponent matrix $B = \frac{1}{u} \begin{pmatrix} a & M \\ m & d \end{pmatrix}$
(`\eqref{eq:exponentmatrix}`). -/
noncomputable def rankTwoExponentMatrix (u a M m d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  u⁻¹ • Matrix.of ![![a, M], ![m, d]]

/-- Definitional representation of `rankTwoExponentMatrix`. -/
theorem rankTwoExponentMatrix_def (u a M m d : ℝ) :
    rankTwoExponentMatrix u a M m d = u⁻¹ • Matrix.of ![![a, M], ![m, d]] := by rfl

/-- Entrywise evaluation of `rankTwoExponentMatrix`. -/
@[simp, grind =]
theorem rankTwoExponentMatrix_apply (u a M m d : ℝ) (i j : Fin 2) :
    rankTwoExponentMatrix u a M m d i j = u⁻¹ * ![![a, M], ![m, d]] i j := by rfl

/-- Diagonal symmetrizer $D = \mathrm{diag}(M, m)$ (`\eqref{eq:symmetrizergeneral}`). -/
noncomputable def symmetrizerDiag (M m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![M, m]

/-- Definitional representation of `symmetrizerDiag`. -/
theorem symmetrizerDiag_def (M m : ℝ) :
    symmetrizerDiag M m = Matrix.diagonal ![M, m] := by rfl

/-- Entrywise evaluation of `symmetrizerDiag`. -/
@[simp, grind =]
theorem symmetrizerDiag_apply (M m : ℝ) (i j : Fin 2) :
    symmetrizerDiag M m i j = if i = j then ![M, m] i else 0 := by
  simp [symmetrizerDiag, Matrix.diagonal_apply]

/-- Solution predicate for the rank-$2$ exponent system (`\eqref{eq:exponentsys}`):
$0 < z_0, z_1 < 1$, $1 - z_0 = z_0^{a/u} z_1^{M/u}$, and $1 - z_1 = z_0^{m/u} z_1^{d/u}$. -/
def IsRankTwoExponentSolution (u a M m d z₀ z₁ : ℝ) : Prop :=
  z₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ z₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - z₀ = z₀ ^ (a / u) * z₁ ^ (M / u) ∧
    1 - z₁ = z₀ ^ (m / u) * z₁ ^ (d / u)

/-- Definitional equality for `IsRankTwoExponentSolution`. -/
theorem isRankTwoExponentSolution_def (u a M m d z₀ z₁ : ℝ) :
    IsRankTwoExponentSolution u a M m d z₀ z₁ =
      (z₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ z₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
        1 - z₀ = z₀ ^ (a / u) * z₁ ^ (M / u) ∧
        1 - z₁ = z₀ ^ (m / u) * z₁ ^ (d / u)) := by rfl

/-- Equivalence characterization of `IsRankTwoExponentSolution`. -/
@[simp, grind =]
theorem isRankTwoExponentSolution_iff (u a M m d z₀ z₁ : ℝ) :
    IsRankTwoExponentSolution u a M m d z₀ z₁ ↔
      z₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ z₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
        1 - z₀ = z₀ ^ (a / u) * z₁ ^ (M / u) ∧
        1 - z₁ = z₀ ^ (m / u) * z₁ ^ (d / u) :=
  Iff.rfl

/-- Solution predicate for Mizuno's Neumann–Zagier system (Section 5):
$0 < w_0, w_1 < 1$, $w_0 = (1 - w_0)^{a/u} (1 - w_1)^{M/u}$, and
$w_1 = (1 - w_0)^{m/u} (1 - w_1)^{d/u}$. -/
def IsNeumannZagierSolution (u a M m d w₀ w₁ : ℝ) : Prop :=
  w₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ w₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
    w₀ = (1 - w₀) ^ (a / u) * (1 - w₁) ^ (M / u) ∧
    w₁ = (1 - w₀) ^ (m / u) * (1 - w₁) ^ (d / u)

/-- Definitional equality for `IsNeumannZagierSolution`. -/
theorem isNeumannZagierSolution_def (u a M m d w₀ w₁ : ℝ) :
    IsNeumannZagierSolution u a M m d w₀ w₁ =
      (w₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ w₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
        w₀ = (1 - w₀) ^ (a / u) * (1 - w₁) ^ (M / u) ∧
        w₁ = (1 - w₀) ^ (m / u) * (1 - w₁) ^ (d / u)) := by rfl

/-- Equivalence characterization of `IsNeumannZagierSolution`. -/
@[simp, grind =]
theorem isNeumannZagierSolution_iff (u a M m d w₀ w₁ : ℝ) :
    IsNeumannZagierSolution u a M m d w₀ w₁ ↔
      w₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ w₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
        w₀ = (1 - w₀) ^ (a / u) * (1 - w₁) ^ (M / u) ∧
        w₁ = (1 - w₀) ^ (m / u) * (1 - w₁) ^ (d / u) :=
  Iff.rfl

/-- Effective central charge $\frac{6}{\pi^2}\bigl(m\,\mathrm{L}(z_0) + M\,\mathrm{L}(z_1)\bigr)$
(Section 5). -/
noncomputable def effectiveCentralCharge (m M z₀ z₁ : ℝ) : ℝ :=
  (6 / Real.pi ^ 2) * (m * rogersDilog z₀ + M * rogersDilog z₁)

/-- Definitional formula for `effectiveCentralCharge`. -/
theorem effectiveCentralCharge_def (m M z₀ z₁ : ℝ) :
    effectiveCentralCharge m M z₀ z₁ =
      (6 / Real.pi ^ 2) * (m * rogersDilog z₀ + M * rogersDilog z₁) := by rfl

/-- Kanade's exponent matrix $B_K = \begin{pmatrix} 2 & 1 \\ 3 & 2 \end{pmatrix}$
(`\eqref{eq:BK}`). -/
noncomputable def kanadeExponentMatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  rankTwoExponentMatrix 1 2 1 3 2

/-- Definitional formula for `kanadeExponentMatrixB`. -/
theorem kanadeExponentMatrixB_def :
    kanadeExponentMatrixB = rankTwoExponentMatrix 1 2 1 3 2 := by rfl

/-- Kanade's diagonal symmetrizer $D_K = \mathrm{diag}(1, 3)$ (`\eqref{eq:BK}`). -/
noncomputable def kanadeSymmetrizerD : Matrix (Fin 2) (Fin 2) ℝ :=
  symmetrizerDiag 1 3

/-- Definitional formula for `kanadeSymmetrizerD`. -/
theorem kanadeSymmetrizerD_def : kanadeSymmetrizerD = symmetrizerDiag 1 3 := by rfl

/-- First weight-$19$ exponent matrix
$B_1 = \frac{1}{5} \begin{pmatrix} 2 & 1 \\ 19 & 2 \end{pmatrix}$ (`\eqref{eq:B1}`). -/
noncomputable def weight19MatrixB₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  rankTwoExponentMatrix 5 2 1 19 2

/-- Definitional formula for `weight19MatrixB₁`. -/
theorem weight19MatrixB₁_def : weight19MatrixB₁ = rankTwoExponentMatrix 5 2 1 19 2 := by rfl

/-- First weight-$19$ diagonal symmetrizer $D_1 = \mathrm{diag}(1, 19)$ (Section 5). -/
noncomputable def weight19SymmetrizerD₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  symmetrizerDiag 1 19

/-- Definitional formula for `weight19SymmetrizerD₁`. -/
theorem weight19SymmetrizerD₁_def : weight19SymmetrizerD₁ = symmetrizerDiag 1 19 := by rfl

/-- Second weight-$19$ exponent matrix
$B_2 = \begin{pmatrix} 8 & 3 \\ 19 & 8 \end{pmatrix}$ (`\eqref{eq:B2}`). -/
noncomputable def weight19MatrixB₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  rankTwoExponentMatrix 1 8 3 19 8

/-- Definitional formula for `weight19MatrixB₂`. -/
theorem weight19MatrixB₂_def : weight19MatrixB₂ = rankTwoExponentMatrix 1 8 3 19 8 := by rfl

/-- Second weight-$19$ diagonal symmetrizer $D_2 = \mathrm{diag}(3, 19)$
(`\eqref{eq:D2}`). -/
noncomputable def weight19SymmetrizerD₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  symmetrizerDiag 3 19

/-- Definitional formula for `weight19SymmetrizerD₂`. -/
theorem weight19SymmetrizerD₂_def : weight19SymmetrizerD₂ = symmetrizerDiag 3 19 := by rfl

end Papers.arxiv_2603_00836
