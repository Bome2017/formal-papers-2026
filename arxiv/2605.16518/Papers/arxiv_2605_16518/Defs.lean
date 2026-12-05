module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import PaperLib.NumberTheory.LSeries.LerchTranscendent
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm

/-!
# Shared Definitions for `arxiv-2605.16518`

Core physical parameters, infinite square well (ISW) eigenstates, probability densities,
Fourier representations, asymptotic special-function expressions, equiprobable and Gaussian
superpositions, classical bouncing trajectory, and exact finite-sum expressions from
Cañas–Bonilla–Bernal–Martín-Ruiz (`arXiv:2605.16518v1`).
-/

public section

open Real Complex

namespace Papers.arxiv_2605_16518

/-! ### Physical Parameters and Confinement Indicator -/

/-- Standing positive physical parameters of a particle of mass `m` with speed `vcl` in an
infinite square well of width `L`, with reduced Planck constant `hbar`. -/
structure BoxParams where
  /-- Well width `L > 0`. -/
  L : ℝ
  /-- Particle mass `m > 0`. -/
  m : ℝ
  /-- Reduced Planck constant `ℏ > 0`. -/
  hbar : ℝ
  /-- Classical particle speed `v_cl > 0`. -/
  vcl : ℝ
  hL : 0 < L
  hm : 0 < m
  hhbar : 0 < hbar
  hvcl : 0 < vcl

/-- Canonical non-degenerate witness of the standing box parameters `(1, 1, 1, 1)`. -/
noncomputable def BoxParams.canonical : BoxParams where
  L := 1
  m := 1
  hbar := 1
  vcl := 1
  hL := one_pos
  hm := one_pos
  hhbar := one_pos
  hvcl := one_pos

@[simp] lemma BoxParams.canonical_L : BoxParams.canonical.L = 1 := by rfl
@[simp] lemma BoxParams.canonical_m : BoxParams.canonical.m = 1 := by rfl
@[simp] lemma BoxParams.canonical_hbar : BoxParams.canonical.hbar = 1 := by rfl
@[simp] lemma BoxParams.canonical_vcl : BoxParams.canonical.vcl = 1 := by rfl

/-- Heaviside step function `H(x)` equal to `1` for `0 < x` and `0` otherwise.
On `[0, L]`, `H(x) * H(L - x)` coincides with the open-interval indicator `1_{(0, L)}(x)`,
which differs from `1_{[0, L]}(x)` only on the null boundary `{0, L}`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

lemma heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by rfl

@[simp]
lemma heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside, hx]

@[simp]
lemma heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  simp [heaviside, not_lt.mpr hx]

lemma heaviside_box_eq_one {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    heaviside x * heaviside (L - x) = 1 := by
  simp [heaviside_of_pos hx0, heaviside_of_pos (sub_pos.mpr hxL)]

lemma heaviside_box_eq_zero_of_le {L x : ℝ} (hx : x ≤ 0 ∨ L ≤ x) :
    heaviside x * heaviside (L - x) = 0 := by
  rcases hx with hx0 | hxL
  · simp [heaviside_of_nonpos hx0]
  · simp [heaviside_of_nonpos (sub_nonpos.mpr hxL)]

/-! ### Classical and Quantum Eigenstate Quantities (Sections 2 and 3) -/

/-- Classical probability density `ρ_cl(x) = (1 / L) H(x) H(L - x)` in Eq. (414). -/
noncomputable def classicalDensity (L x : ℝ) : ℝ :=
  (1 / L) * heaviside x * heaviside (L - x)

lemma classicalDensity_def (L x : ℝ) :
    classicalDensity L x = (1 / L) * heaviside x * heaviside (L - x) := by rfl

@[simp]
lemma classicalDensity_of_mem_Ioo {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    classicalDensity L x = 1 / L := by
  rw [classicalDensity_def, mul_assoc, heaviside_box_eq_one hx0 hxL, mul_one]

/-- Classical period `τ = 2L / v` of a particle bouncing in `[0, L]` at speed `v`. -/
noncomputable def classicalPeriod (L v : ℝ) : ℝ :=
  2 * L / v

lemma classicalPeriod_def (L v : ℝ) : classicalPeriod L v = 2 * L / v := by rfl

/-- Constant-speed classical probability density `2 / (τ * |v|)` from Eq. (323). -/
noncomputable def periodicCPD (L v : ℝ) : ℝ :=
  2 / (classicalPeriod L v * |v|)

lemma periodicCPD_def (L v : ℝ) : periodicCPD L v = 2 / (classicalPeriod L v * |v|) := by rfl

/-- Normalized ISW energy eigenfunction `ψ_n(x)` from Eq. (421). -/
noncomputable def iswEigenfn (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) * heaviside x * heaviside (L - x)

lemma iswEigenfn_def (L : ℝ) (n : ℕ) (x : ℝ) :
    iswEigenfn L n x =
      Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) *
        heaviside x * heaviside (L - x) := by rfl

@[simp]
lemma iswEigenfn_of_mem_Ioo {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (n : ℕ) :
    iswEigenfn L n x = Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) := by
  rw [iswEigenfn_def, mul_assoc _ (heaviside x), heaviside_box_eq_one hx0 hxL, mul_one]

lemma iswEigenfn_of_not_mem_Ioo {L x : ℝ} (hx : x ≤ 0 ∨ L ≤ x) (n : ℕ) :
    iswEigenfn L n x = 0 := by
  rw [iswEigenfn_def, mul_assoc _ (heaviside x), heaviside_box_eq_zero_of_le hx, mul_zero]

/-- ISW energy eigenvalue `E_n = n² π² ℏ² / (2 m L²)` from Eq. (424). -/
noncomputable def iswEnergy (m hbar L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2)

lemma iswEnergy_def (m hbar L : ℝ) (n : ℕ) :
    iswEnergy m hbar L n = (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) := by rfl

/-- Quantized momentum `p_n = n π ℏ / L` from Section 3. -/
noncomputable def iswMomentum (hbar L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi * hbar / L

lemma iswMomentum_def (hbar L : ℝ) (n : ℕ) :
    iswMomentum hbar L n = (n : ℝ) * Real.pi * hbar / L := by rfl

/-- Diagonal quantum probability density `ρ_n^qm(x) = |ψ_n(x)|²` from Eq. (331). -/
noncomputable def iswDiagonalQPD (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (iswEigenfn L n x) ^ 2

lemma iswDiagonalQPD_def (L : ℝ) (n : ℕ) (x : ℝ) :
    iswDiagonalQPD L n x = (iswEigenfn L n x) ^ 2 := by rfl

/-- Dimensionless momentum variable `Q = p L / ℏ`. -/
noncomputable def dimlessQ (L hbar p : ℝ) : ℝ :=
  p * L / hbar

lemma dimlessQ_def (L hbar p : ℝ) : dimlessQ L hbar p = p * L / hbar := by rfl

/-- Corrected exact Fourier integral `∫ x, ρ_n^qm(x) exp(-i p x / ℏ) dx` with unit-normalized
sign convention matching Eq. (357). -/
noncomputable def iswDiagonalFourierTrue (L hbar : ℝ) (n : ℕ) (p : ℝ) : ℂ :=
  let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
  (-Complex.I / Q) * ((1 - Complex.exp (-Complex.I * Q)) /
    (1 - (Q / (2 * Real.pi * (n : ℂ))) ^ 2))

lemma iswDiagonalFourierTrue_def (L hbar : ℝ) (n : ℕ) (p : ℝ) :
    iswDiagonalFourierTrue L hbar n p =
      let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
      (-Complex.I / Q) * ((1 - Complex.exp (-Complex.I * Q)) /
        (1 - (Q / (2 * Real.pi * (n : ℂ))) ^ 2)) := by rfl

/-- Literal expression written in Eq. (433) of the manuscript. -/
noncomputable def iswDiagonalFourierPaper (L hbar : ℝ) (n : ℕ) (p : ℝ) : ℂ :=
  let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
  (Complex.I / (2 * Real.pi * (hbar : ℂ) * Q)) * ((1 - Complex.exp (-Complex.I * Q)) /
    (1 - (Q / (2 * Real.pi * (n : ℂ))) ^ 2))

lemma iswDiagonalFourierPaper_def (L hbar : ℝ) (n : ℕ) (p : ℝ) :
    iswDiagonalFourierPaper L hbar n p =
      let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
      (Complex.I / (2 * Real.pi * (hbar : ℂ) * Q)) * ((1 - Complex.exp (-Complex.I * Q)) /
        (1 - (Q / (2 * Real.pi * (n : ℂ))) ^ 2)) := by rfl

/-- Leading-order asymptotic diagonal density `ρ_n^a(x)` in Eq. (440). -/
noncomputable def iswDiagonalAsymp (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (L * Real.pi)) *
    (Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) +
      Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L)))

lemma iswDiagonalAsymp_def (L : ℝ) (n : ℕ) (x : ℝ) :
    iswDiagonalAsymp L n x =
      (1 / (L * Real.pi)) *
        (Real.sineIntegral (2 * (n : ℝ) * Real.pi * (1 - x / L)) +
          Real.sineIntegral (2 * (n : ℝ) * Real.pi * (x / L))) := by rfl

/-! ### Off-Diagonal Interference Terms (Section 3) -/

/-- Off-diagonal interference density `ρ_α^qm(x) = ψ_n(x) ψ_{n+α}(x)` from Eq. (466). -/
noncomputable def iswOffDiagQPD (L : ℝ) (n alpha : ℕ) (x : ℝ) : ℝ :=
  iswEigenfn L n x * iswEigenfn L (n + alpha) x

lemma iswOffDiagQPD_def (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    iswOffDiagQPD L n alpha x = iswEigenfn L n x * iswEigenfn L (n + alpha) x := by rfl

/-- Prefactor `Γ_α^n = n (n + α) / (n + α / 2)²` from Eq. (486). -/
noncomputable def gammaPrefactor (n alpha : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + (alpha : ℝ)) / ((n : ℝ) + (alpha : ℝ) / 2) ^ 2

lemma gammaPrefactor_def (n alpha : ℕ) :
    gammaPrefactor n alpha =
      (n : ℝ) * ((n : ℝ) + (alpha : ℝ)) / ((n : ℝ) + (alpha : ℝ) / 2) ^ 2 := by rfl

/-- Corrected exact Fourier integral `∫ x, ρ_α^qm(x) exp(-i p x / ℏ) dx` with unit-normalized
sign convention matching Eq. (357). -/
noncomputable def iswOffDiagFourierTrue (L hbar : ℝ) (n alpha : ℕ) (p : ℝ) : ℂ :=
  let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
  ((gammaPrefactor n alpha : ℝ) : ℂ) *
    ((-Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q))) /
      ((Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2) *
        (1 - (Q / (Real.pi * (2 * (n : ℂ) + (alpha : ℂ)))) ^ 2)))

lemma iswOffDiagFourierTrue_def (L hbar : ℝ) (n alpha : ℕ) (p : ℝ) :
    iswOffDiagFourierTrue L hbar n alpha p =
      let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
      ((gammaPrefactor n alpha : ℝ) : ℂ) *
        ((-Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q))) /
          ((Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2) *
            (1 - (Q / (Real.pi * (2 * (n : ℂ) + (alpha : ℂ)))) ^ 2))) := by rfl

/-- Literal expression written in Eq. (477) of the manuscript. -/
noncomputable def iswOffDiagFourierPaper (L hbar : ℝ) (n alpha : ℕ) (p : ℝ) : ℂ :=
  let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
  ((gammaPrefactor n alpha : ℝ) : ℂ) *
    ((Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q))) /
      (2 * Real.pi * (hbar : ℂ) * (Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2) *
        (1 - (Q / (Real.pi * (2 * (n : ℂ) + (alpha : ℂ)))) ^ 2)))

lemma iswOffDiagFourierPaper_def (L hbar : ℝ) (n alpha : ℕ) (p : ℝ) :
    iswOffDiagFourierPaper L hbar n alpha p =
      let Q : ℂ := ((dimlessQ L hbar p : ℝ) : ℂ)
      ((gammaPrefactor n alpha : ℝ) : ℂ) *
        ((Complex.I * Q * (1 - (-1 : ℂ) ^ alpha * Complex.exp (-Complex.I * Q))) /
          (2 * Real.pi * (hbar : ℂ) * (Q ^ 2 - (Real.pi : ℂ) ^ 2 * (alpha : ℂ) ^ 2) *
            (1 - (Q / (Real.pi * (2 * (n : ℂ) + (alpha : ℂ)))) ^ 2))) := by rfl

/-- Exponential integral on the imaginary axis `Ei(i y) = Ci(y) + i Si(y)` (line 509). -/
noncomputable def eiImag (y : ℝ) : ℂ :=
  (Real.cosineIntegral y : ℂ) + Complex.I * (Real.sineIntegral y : ℂ)

lemma eiImag_def (y : ℝ) :
    eiImag y = (Real.cosineIntegral y : ℂ) + Complex.I * (Real.sineIntegral y : ℂ) := by rfl

/-- Real factor `y_α^ξ(x) = 2 π x^(1-ξ) (L - x)^ξ (n + α) / L` for `ξ ∈ {0, 1}` in `ζ_α^ξ`. -/
noncomputable def zetaReal (L : ℝ) (n alpha : ℕ) (xi : Fin 2) (x : ℝ) : ℝ :=
  if xi = 0 then 2 * Real.pi * x * ((n : ℝ) + (alpha : ℝ)) / L
  else 2 * Real.pi * (L - x) * ((n : ℝ) + (alpha : ℝ)) / L

lemma zetaReal_zero (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    zetaReal L n alpha 0 x = 2 * Real.pi * x * ((n : ℝ) + (alpha : ℝ)) / L := by rfl

lemma zetaReal_one (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    zetaReal L n alpha 1 x = 2 * Real.pi * (L - x) * ((n : ℝ) + (alpha : ℝ)) / L := by rfl

/-- Leading-order asymptotic interference term `ρ_α^a(x)` in Eq. (501)-(504) of the manuscript
(matching the exact `k = 0` truncated inverse Fourier integral over `|Q| < π(2n + α)`, with index
`n` in `Γ_α^n`). -/
noncomputable def iswOffDiagAsymp (L : ℝ) (n alpha : ℕ) (x : ℝ) : ℂ :=
  let θ : ℂ := ((Real.pi * (alpha : ℝ) * x / L : ℝ) : ℂ)
  let b1 : ℂ :=
    eiImag (-zetaReal L n alpha 1 x) - eiImag (zetaReal L n 0 1 x) +
      eiImag (-zetaReal L n 0 0 x) - eiImag (zetaReal L n alpha 0 x)
  let b2 : ℂ :=
    -eiImag (zetaReal L n alpha 1 x) + eiImag (-zetaReal L n alpha 0 x) -
      eiImag (zetaReal L n 0 0 x) + eiImag (-zetaReal L n 0 1 x)
  (Complex.I * ((gammaPrefactor n alpha : ℝ) : ℂ) / (4 * Real.pi * (L : ℂ))) *
    (Complex.exp (-Complex.I * θ) * b1 + Complex.exp (Complex.I * θ) * b2)

lemma iswOffDiagAsymp_def (L : ℝ) (n alpha : ℕ) (x : ℝ) :
    iswOffDiagAsymp L n alpha x =
      let θ : ℂ := ((Real.pi * (alpha : ℝ) * x / L : ℝ) : ℂ)
      let b1 : ℂ :=
        eiImag (-zetaReal L n alpha 1 x) - eiImag (zetaReal L n 0 1 x) +
          eiImag (-zetaReal L n 0 0 x) - eiImag (zetaReal L n alpha 0 x)
      let b2 : ℂ :=
        -eiImag (zetaReal L n alpha 1 x) + eiImag (-zetaReal L n alpha 0 x) -
          eiImag (zetaReal L n 0 0 x) + eiImag (-zetaReal L n 0 1 x)
      (Complex.I * ((gammaPrefactor n alpha : ℝ) : ℂ) / (4 * Real.pi * (L : ℂ))) *
        (Complex.exp (-Complex.I * θ) * b1 + Complex.exp (Complex.I * θ) * b2) := by rfl

/-- Paper's claimed `n → ∞` interference envelope `(2 / L) cos(π α x / L) H(x) H(L - x)`
in Eq. (511). -/
noncomputable def iswOffDiagAsympLimitPaper (L : ℝ) (alpha : ℕ) (x : ℝ) : ℝ :=
  (2 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L) * heaviside x * heaviside (L - x)

lemma iswOffDiagAsympLimitPaper_def (L : ℝ) (alpha : ℕ) (x : ℝ) :
    iswOffDiagAsympLimitPaper L alpha x =
      (2 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L) * heaviside x * heaviside (L - x) := by rfl

/-- True `n → ∞` local-average / weak limit `(1 / L) cos(π α x / L) H(x) H(L - x)`. -/
noncomputable def iswOffDiagAsympLimitTrue (L : ℝ) (alpha : ℕ) (x : ℝ) : ℝ :=
  (1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L) * heaviside x * heaviside (L - x)

lemma iswOffDiagAsympLimitTrue_def (L : ℝ) (alpha : ℕ) (x : ℝ) :
    iswOffDiagAsympLimitTrue L alpha x =
      (1 / L) * Real.cos (Real.pi * (alpha : ℝ) * x / L) * heaviside x * heaviside (L - x) := by rfl

/-! ### Equiprobable and Gaussian Superpositions (Sections 4 and 5, Appendix A) -/

/-- Equiprobable superposition wave function `Ψ(x)` from Eq. (561), summing `ψ_{n+k}` over
`k ∈ [-Δ, Δ]` (indexed by `j ∈ Fin (2 * Δ + 1)` as `n + j - Δ`, valid when `Δ < n`). -/
noncomputable def equiprobSuperposition (L : ℝ) (n Delta : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * (Delta : ℝ) + 1)) *
    ∑ j ∈ Finset.range (2 * Delta + 1), iswEigenfn L (n - Delta + j) x

lemma equiprobSuperposition_def (L : ℝ) (n Delta : ℕ) (x : ℝ) :
    equiprobSuperposition L n Delta x =
      (1 / Real.sqrt (2 * (Delta : ℝ) + 1)) *
        ∑ j ∈ Finset.range (2 * Delta + 1), iswEigenfn L (n - Delta + j) x := by rfl

/-- Appendix A sum `S(N, y) = ∑_{α=1}^N (N - α + 1) cos(α y)` from Eq. (827). -/
noncomputable def fejerCosineSum (N : ℕ) (y : ℝ) : ℝ :=
  ∑ alpha ∈ Finset.Icc 1 N, ((N : ℝ) - (alpha : ℝ) + 1) * Real.cos ((alpha : ℝ) * y)

lemma fejerCosineSum_def (N : ℕ) (y : ℝ) :
    fejerCosineSum N y =
      ∑ alpha ∈ Finset.Icc 1 N, ((N : ℝ) - (alpha : ℝ) + 1) * Real.cos ((alpha : ℝ) * y) := by rfl

/-- Signed inner expression inside `|·|` in Eq. (599)-(602). -/
noncomputable def paperSuperpositionSignedInner (L : ℝ) (Delta : ℕ) (x : ℝ) : ℝ :=
  1 - (4 * (Delta : ℝ)) / (2 * (Delta : ℝ) + 1) +
    ((Real.sin (Real.pi * x / (2 * L))) ^ 2)⁻¹ *
      (Real.cos (Real.pi * x / L) - Real.cos (Real.pi * (2 * (Delta : ℝ) + 1) * x / L)) /
      (2 * (Delta : ℝ) + 1)

lemma paperSuperpositionSignedInner_def (L : ℝ) (Delta : ℕ) (x : ℝ) :
    paperSuperpositionSignedInner L Delta x =
      1 - (4 * (Delta : ℝ)) / (2 * (Delta : ℝ) + 1) +
        ((Real.sin (Real.pi * x / (2 * L))) ^ 2)⁻¹ *
          (Real.cos (Real.pi * x / L) - Real.cos (Real.pi * (2 * (Delta : ℝ) + 1) * x / L)) /
          (2 * (Delta : ℝ) + 1) := by rfl

/-- Paper's Eq. (578) sum `|ρ_cl(x) + 2/(2Δ+1) ∑_{α=1}^{2Δ} (2Δ-α+1) ρ_α^a(x)|` using
the paper's `iswOffDiagAsympLimitPaper`. -/
noncomputable def paperQPDNosum (L : ℝ) (Delta : ℕ) (x : ℝ) : ℝ :=
  |classicalDensity L x +
    (2 / (2 * (Delta : ℝ) + 1)) *
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x)|

lemma paperQPDNosum_def (L : ℝ) (Delta : ℕ) (x : ℝ) :
    paperQPDNosum L Delta x =
      |classicalDensity L x +
        (2 / (2 * (Delta : ℝ) + 1)) *
          ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitPaper L alpha x)| := by rfl

/-- Paper's closed-form density `ρ(x)` in Eq. (595)-(603). -/
noncomputable def paperSuperpositionPDF (L : ℝ) (Delta : ℕ) (x : ℝ) : ℝ :=
  (heaviside x * heaviside (L - x) / L) * |paperSuperpositionSignedInner L Delta x|

lemma paperSuperpositionPDF_def (L : ℝ) (Delta : ℕ) (x : ℝ) :
    paperSuperpositionPDF L Delta x =
      (heaviside x * heaviside (L - x) / L) * |paperSuperpositionSignedInner L Delta x| := by rfl

/-- Corrected Fejér-kernel `n → ∞` local-average probability density of `|Ψ(x)|²`. -/
noncomputable def correctedSuperpositionPDF (L : ℝ) (Delta : ℕ) (x : ℝ) : ℝ :=
  classicalDensity L x +
    (2 / (2 * (Delta : ℝ) + 1)) *
      ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
        ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha x)

lemma correctedSuperpositionPDF_def (L : ℝ) (Delta : ℕ) (x : ℝ) :
    correctedSuperpositionPDF L Delta x =
      classicalDensity L x +
        (2 / (2 * (Delta : ℝ) + 1)) *
          ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ((2 * (Delta : ℝ) - (alpha : ℝ) + 1) * iswOffDiagAsympLimitTrue L alpha x) := by rfl

/-- Gaussian superposition asymptotic factor `|1 + 2 ∑_{α=1}^∞ exp(-α²/(8σ²)) cos(π α x / L)|`
divided by `L` from Eq. (661). -/
noncomputable def gaussianSuperpositionPDF (L sigma x : ℝ) : ℝ :=
  (heaviside x * heaviside (L - x) / L) *
    |1 + 2 * ∑' alpha : ℕ,
      Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
        Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L)|

lemma gaussianSuperpositionPDF_def (L sigma x : ℝ) :
    gaussianSuperpositionPDF L sigma x =
      (heaviside x * heaviside (L - x) / L) *
        |1 + 2 * ∑' alpha : ℕ,
          Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
            Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L)| := by rfl

/-! ### Dynamical Correspondence and Appendix B Sums (Section 6 and Appendix B) -/

/-- Time-evolved equiprobable superposition `Ψ(x, t)` from Eq. (677). -/
noncomputable def equiprobSuperpositionTime
    (m hbar L : ℝ) (n Delta : ℕ) (t x : ℝ) : ℂ :=
  (1 / (Real.sqrt (2 * (Delta : ℝ) + 1) : ℂ)) *
    ∑ j ∈ Finset.range (2 * Delta + 1),
      Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
        (iswEigenfn L (n - Delta + j) x : ℂ)

lemma equiprobSuperpositionTime_def
    (m hbar L : ℝ) (n Delta : ℕ) (t x : ℝ) :
    equiprobSuperpositionTime m hbar L n Delta t x =
      (1 / (Real.sqrt (2 * (Delta : ℝ) + 1) : ℂ)) *
        ∑ j ∈ Finset.range (2 * Delta + 1),
          Complex.exp (-Complex.I * ((iswEnergy m hbar L (n - Delta + j) * t / hbar : ℝ) : ℂ)) *
            (iswEigenfn L (n - Delta + j) x : ℂ) := by rfl

/-- Classical triangular bouncing trajectory `x(t) = |(v_cl t mod 2L) - L|` from Eq. (711),
written using `Int.fract` as `|2 L * fract(v_cl t / (2 L)) - L|`. -/
noncomputable def classicalPosition (L vcl t : ℝ) : ℝ :=
  |2 * L * Int.fract (vcl * t / (2 * L)) - L|

lemma classicalPosition_def (L vcl t : ℝ) :
    classicalPosition L vcl t = |2 * L * Int.fract (vcl * t / (2 * L)) - L| := by rfl

/-- Dimensionless dynamical frequency `ω = π v_cl t / L` from Eq. (707). -/
noncomputable def dynamicalOmega (L vcl t : ℝ) : ℝ :=
  Real.pi * (vcl / L) * t

lemma dynamicalOmega_def (L vcl t : ℝ) :
    dynamicalOmega L vcl t = Real.pi * (vcl / L) * t := by rfl

/-- Appendix B finite sum `S_t(N, ω)` from Eq. (855). -/
noncomputable def oscillatoryExpectSum (N : ℕ) (omega : ℝ) : ℝ :=
  ∑ alpha ∈ Finset.Icc 1 N,
    ((N : ℝ) - (alpha : ℝ) + 1) * (((-1 : ℝ) ^ alpha - 1) / (alpha : ℝ) ^ 2) *
      Real.cos (omega * (alpha : ℝ))

lemma oscillatoryExpectSum_def (N : ℕ) (omega : ℝ) :
    oscillatoryExpectSum N omega =
      ∑ alpha ∈ Finset.Icc 1 N,
        ((N : ℝ) - (alpha : ℝ) + 1) * (((-1 : ℝ) ^ alpha - 1) / (alpha : ℝ) ^ 2) *
          Real.cos (omega * (alpha : ℝ)) := by rfl

/-- Literal paper position expectation `⟨x⟩(t)` from Eq. (696) using Eq. (689). -/
noncomputable def paperTimeExpectation (L vcl : ℝ) (Delta : ℕ) (t : ℝ) : ℝ :=
  L / 2 + (4 * L / (Real.pi ^ 2 * (2 * (Delta : ℝ) + 1))) *
    oscillatoryExpectSum (2 * Delta) (dynamicalOmega L vcl t)

lemma paperTimeExpectation_def (L vcl : ℝ) (Delta : ℕ) (t : ℝ) :
    paperTimeExpectation L vcl Delta t =
      L / 2 + (4 * L / (Real.pi ^ 2 * (2 * (Delta : ℝ) + 1))) *
        oscillatoryExpectSum (2 * Delta) (dynamicalOmega L vcl t) := by rfl

/-- Repaired position expectation `⟨x⟩(t)` matching the true `n → ∞` off-diagonal matrix
elements `2((-1)^α - 1) L / (π² α²)`. -/
noncomputable def correctedTimeExpectation (L vcl : ℝ) (Delta : ℕ) (t : ℝ) : ℝ :=
  L / 2 + (2 * L / (Real.pi ^ 2 * (2 * (Delta : ℝ) + 1))) *
    oscillatoryExpectSum (2 * Delta) (dynamicalOmega L vcl t)

lemma correctedTimeExpectation_def (L vcl : ℝ) (Delta : ℕ) (t : ℝ) :
    correctedTimeExpectation L vcl Delta t =
      L / 2 + (2 * L / (Real.pi ^ 2 * (2 * (Delta : ℝ) + 1))) *
        oscillatoryExpectSum (2 * Delta) (dynamicalOmega L vcl t) := by rfl

/-- Gaussian wave-packet position expectation from Eq. (734). -/
noncomputable def gaussianTimeExpectation (L vcl sigma t : ℝ) : ℝ :=
  L / 2 - (4 * L / Real.pi ^ 2) *
    ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)) *
        Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1))

lemma gaussianTimeExpectation_def (L vcl sigma t : ℝ) :
    gaussianTimeExpectation L vcl sigma t =
      L / 2 - (4 * L / Real.pi ^ 2) *
        ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2)) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2) / (8 * sigma ^ 2)) *
            Real.cos (dynamicalOmega L vcl t * (2 * (k : ℝ) + 1)) := by rfl

/-- Appendix B generating function `F_N(ξ) = ∑_{α=1}^N (N - α + 1) ξ^α / α²` from Eq. (859). -/
noncomputable def appendixBGenFun (N : ℕ) (xi : ℂ) : ℂ :=
  ∑ alpha ∈ Finset.Icc 1 N, (((N : ℝ) - (alpha : ℝ) + 1 : ℝ) : ℂ) * xi ^ alpha / (alpha : ℂ) ^ 2

lemma appendixBGenFun_def (N : ℕ) (xi : ℂ) :
    appendixBGenFun N xi =
      ∑ alpha ∈ Finset.Icc 1 N,
        (((N : ℝ) - (alpha : ℝ) + 1 : ℝ) : ℂ) * xi ^ alpha / (alpha : ℂ) ^ 2 := by rfl

/-- Principal complex inverse hyperbolic tangent `artanh z = (1/2) log((1 + z)/(1 - z))`. -/
noncomputable def complexArtanh (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))

lemma complexArtanh_def (z : ℂ) :
    complexArtanh z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by rfl

/-- Principal complex inverse hyperbolic cotangent `arcoth z = (1/2) log((z + 1)/(z - 1))`. -/
noncomputable def complexArcoth (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((z + 1) / (z - 1))

lemma complexArcoth_def (z : ℂ) :
    complexArcoth z = (1 / 2 : ℂ) * Complex.log ((z + 1) / (z - 1)) := by rfl

/-- Unit-circle / disc Lerch transcendent evaluation for integer `s ∈ {1, 2}` and `a ≥ 1`,
agreeing with `Complex.lerchPhi` on `0 < ‖ξ‖ < 1` and its radial limit as `r → 1⁻` for
`‖ξ‖ = 1, ξ ≠ 1`. -/
noncomputable def lerchUnit (xi : ℂ) (s : ℕ) (a : ℕ) : ℂ :=
  xi ^ (-(a : ℤ)) *
    (TauCeti.Polylog.polylog (s : ℤ) xi -
      ∑ m ∈ Finset.Icc 1 (a - 1), xi ^ m / (m : ℂ) ^ s)

lemma lerchUnit_def (xi : ℂ) (s a : ℕ) :
    lerchUnit xi s a =
      xi ^ (-(a : ℤ)) *
        (TauCeti.Polylog.polylog (s : ℤ) xi -
          ∑ m ∈ Finset.Icc 1 (a - 1), xi ^ m / (m : ℂ) ^ s) := by rfl

/-- Appendix B closed-form expression for `S_t(N, ω)` from Eq. (876)-(928). -/
noncomputable def appendixBClosedForm (N : ℕ) (omega : ℝ) : ℂ :=
  let z : ℂ := Complex.exp (Complex.I * (omega : ℂ))
  let zi : ℂ := Complex.exp (-Complex.I * (omega : ℂ))
  let zN : ℂ := Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ)))
  let z2N : ℂ := Complex.exp (Complex.I * ((2 * (N : ℂ) * (omega : ℂ))))
  let factor : ℂ := Complex.exp (-Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) /
    (2 * (N : ℂ) ^ 2)
  let block1 : ℂ := z * (2 * (N : ℂ) ^ 2 * zN * (complexArtanh z + complexArcoth z) + z2N + 1)
  let block2a : ℂ :=
    z * lerchUnit (-zi) 1 N - ((N : ℂ) + 1) * z * lerchUnit (-zi) 2 N -
      lerchUnit zi 1 (N + 1) + ((N : ℂ) + 1) * lerchUnit zi 2 (N + 1)
  let block2b : ℂ :=
    Complex.exp (Complex.I * (2 * (N : ℂ) * (omega : ℂ) + (omega : ℂ))) *
      (lerchUnit (-z) 1 N - ((N : ℂ) + 1) * lerchUnit (-z) 2 N +
        z * (((N : ℂ) + 1) * lerchUnit z 2 (N + 1) - lerchUnit z 1 (N + 1)))
  let block2c : ℂ :=
    ((N : ℂ) + 1) * Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) *
      (TauCeti.Polylog.polylog 2 (-zi) - TauCeti.Polylog.polylog 2 zi +
        TauCeti.Polylog.polylog 2 (-z) - TauCeti.Polylog.polylog 2 z)
  factor * (block1 + (N : ℂ) ^ 2 * (block2a + block2b + block2c))

lemma appendixBClosedForm_def (N : ℕ) (omega : ℝ) :
    appendixBClosedForm N omega =
      let z : ℂ := Complex.exp (Complex.I * (omega : ℂ))
      let zi : ℂ := Complex.exp (-Complex.I * (omega : ℂ))
      let zN : ℂ := Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ)))
      let z2N : ℂ := Complex.exp (Complex.I * ((2 * (N : ℂ) * (omega : ℂ))))
      let factor : ℂ := Complex.exp (-Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) /
        (2 * (N : ℂ) ^ 2)
      let block1 : ℂ := z * (2 * (N : ℂ) ^ 2 * zN * (complexArtanh z + complexArcoth z) + z2N + 1)
      let block2a : ℂ :=
        z * lerchUnit (-zi) 1 N - ((N : ℂ) + 1) * z * lerchUnit (-zi) 2 N -
          lerchUnit zi 1 (N + 1) + ((N : ℂ) + 1) * lerchUnit zi 2 (N + 1)
      let block2b : ℂ :=
        Complex.exp (Complex.I * (2 * (N : ℂ) * (omega : ℂ) + (omega : ℂ))) *
          (lerchUnit (-z) 1 N - ((N : ℂ) + 1) * lerchUnit (-z) 2 N +
            z * (((N : ℂ) + 1) * lerchUnit z 2 (N + 1) - lerchUnit z 1 (N + 1)))
      let block2c : ℂ :=
        ((N : ℂ) + 1) * Complex.exp (Complex.I * ((N : ℂ) * (omega : ℂ) + (omega : ℂ))) *
          (TauCeti.Polylog.polylog 2 (-zi) - TauCeti.Polylog.polylog 2 zi +
            TauCeti.Polylog.polylog 2 (-z) - TauCeti.Polylog.polylog 2 z)
      factor * (block1 + (N : ℂ) ^ 2 * (block2a + block2b + block2c)) := by rfl

end Papers.arxiv_2605_16518
