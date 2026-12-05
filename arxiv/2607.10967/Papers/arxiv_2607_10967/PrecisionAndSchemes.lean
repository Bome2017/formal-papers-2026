module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Herrera, John Driscoll, Sigal Gottlieb,
   Zachary J. Grant, Tej Sai Kakumanu, and Andrew Christlieb, "Performance Evaluation of Stabilized
   Corrections for Mixed Precision Runge--Kutta Methods", arXiv:2607.10967,
   https://arxiv.org/abs/2607.10967. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   models, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# IEEE-754 Precision Formats, Newton Solver Parameters, and Study SDIRK Schemes

Formalization of the floating-point precision formats, Newton solver settings, precision pairings,
and singly diagonally implicit Runge–Kutta (SDIRK) schemes studied by Herrera, Driscoll, Gottlieb,
Grant, Kakumanu, and Christlieb (`arXiv:2607.10967`, Sections 2.1–2.2, 3, and 4):

1. **IEEE-754 precision formats & machine epsilons**: significand bit precisions (`11`, `24`, `53`,
   `113`), machine epsilons `ε_mach = 2 ^ (1 - p)` (`2 ^ (-10)`, `2 ^ (-23)`, `2 ^ (-52)`,
   `2 ^ (-112)`), strict ordering, and the half-precision decimal enclosure
   `9e-4 < fp16MachineEps < 1e-3`.
2. **Newton solver & precision pairings**: stopping tolerance `10 * ε_mach`, iteration cap `20`,
   the `PrecisionPairing` structure with `IsMixedPrecision` and `IsIEEEStandard`, and the seven
   study pairings (`64/16`, `64/32`, `64/64`, `128/16`, `128/32`, `128/64`, `128/128`).
3. **Study SDIRK schemes**: the 1-stage 2nd-order Implicit Midpoint (`sdirk2Tableau`), 2-stage
   3rd-order Nørsett (`sdirk3Tableau`), and 3-stage 4th-order Crouzeix (`sdirk4Tableau`) tableaus,
   diagonal entries, stage counts, node consistency, SDIRK property, exact classical orders, strict
   order sharpness, algebraic stability, $A$-stability, non-$L$-stability, and $B$-stability.
4. **Experimental study parameters**: explicit correction count `p - 1`, SDIRK4 `Φ_J` sweep counts
   `{1, 2, 3, 4}`, spatial grid sizes `{50, 100, 200}`, and time steps `{10⁻², 10⁻³, 10⁻⁴}`.

## Main declarations

- `Papers.arxiv_2607_10967.fp16Precision`, `Papers.arxiv_2607_10967.fp32Precision`,
  `Papers.arxiv_2607_10967.fp64Precision`, `Papers.arxiv_2607_10967.fp128Precision`,
  `Papers.arxiv_2607_10967.fp16MachineEps`, `Papers.arxiv_2607_10967.fp32MachineEps`,
  `Papers.arxiv_2607_10967.fp64MachineEps`, `Papers.arxiv_2607_10967.fp128MachineEps`,
  `Papers.arxiv_2607_10967.machineEps_strict_order`,
  `Papers.arxiv_2607_10967.fp16MachineEps_bounds`.
- `Papers.arxiv_2607_10967.newtonStoppingTol`, `Papers.arxiv_2607_10967.newtonMaxIters`,
  `Papers.arxiv_2607_10967.newtonStoppingTol_pos`,
  `Papers.arxiv_2607_10967.newtonStoppingTol_strictAnti`,
  `Papers.arxiv_2607_10967.newtonStoppingTol_order`.
- `Papers.arxiv_2607_10967.PrecisionPairing`,
  `Papers.arxiv_2607_10967.PrecisionPairing.IsMixedPrecision`,
  `Papers.arxiv_2607_10967.precisionSignificandBits`,
  `Papers.arxiv_2607_10967.PrecisionPairing.IsIEEEStandard`,
  `Papers.arxiv_2607_10967.PrecisionPairing.fullSignificandBits`,
  `Papers.arxiv_2607_10967.PrecisionPairing.reducedSignificandBits`,
  `Papers.arxiv_2607_10967.PrecisionPairing.fullMachineEps`,
  `Papers.arxiv_2607_10967.PrecisionPairing.reducedMachineEps`,
  `Papers.arxiv_2607_10967.pairDoubleHalf`, `Papers.arxiv_2607_10967.pairDoubleSingle`,
  `Papers.arxiv_2607_10967.pairDoubleDouble`, `Papers.arxiv_2607_10967.pairQuadHalf`,
  `Papers.arxiv_2607_10967.pairQuadSingle`, `Papers.arxiv_2607_10967.pairQuadDouble`,
  `Papers.arxiv_2607_10967.pairQuadQuad`.
- `Papers.arxiv_2607_10967.sdirk2Diag`, `Papers.arxiv_2607_10967.sdirk3Diag`,
  `Papers.arxiv_2607_10967.sdirk4Alpha`, `Papers.arxiv_2607_10967.sdirk4Diag`,
  `Papers.arxiv_2607_10967.sdirk2Tableau`, `Papers.arxiv_2607_10967.sdirk3Tableau`,
  `Papers.arxiv_2607_10967.sdirk4Tableau`, `Papers.arxiv_2607_10967.tableauStageCount`.
- `Papers.arxiv_2607_10967.explicitCorrectionCount`,
  `Papers.arxiv_2607_10967.sdirk4SweepCounts`,
  `Papers.arxiv_2607_10967.studyGridSizes`, `Papers.arxiv_2607_10967.studyTimeSteps`.

## Source correspondence

- `conference_101719.tex`:
  - Section 2.1 (`\label{eq:sdirk2-coeff}`,
    lines 118–143): `sdirk2Diag`, `sdirk3Diag`, `sdirk4Alpha`, `sdirk4Diag`, `sdirk2Tableau`,
    `sdirk3Tableau`, `sdirk4Tableau`, and their tableau, order, and stability theorems.
  - Section 2.2 (lines 145–156): `explicitCorrectionCount`.
  - Section 3 (`\label{sec:impl}`, lines 217–233): `fp16Precision`, `fp32Precision`,
    `fp64Precision`, `fp128Precision`, `fp16MachineEps`, `fp32MachineEps`, `fp64MachineEps`,
    `fp128MachineEps`, `newtonStoppingTol`, `newtonMaxIters`, `PrecisionPairing`,
    `pairDoubleHalf`, `pairDoubleSingle`, `pairDoubleDouble`, `pairQuadHalf`,
    `pairQuadSingle`, `pairQuadDouble`, `pairQuadQuad`.
  - Section 4 (`\label{sec:results}`, lines 250–255, 405–407, 497, 514, 586, 601):
    `sdirk4SweepCounts`, `studyGridSizes`, `studyTimeSteps`.

## Formalization Notes

None (stage abscissa vectors `c_i = ∑_j a_{ij}` omitted from display in `eq:sdirk2-coeff`,
`eq:sdirk3-coeff`, and `eq:sdirk4-coeff` are determined uniquely by node consistency).
-/

@[expose] public section

namespace Papers.arxiv_2607_10967

/-! ### IEEE-754 Precision Formats and Machine Epsilons -/

section PrecisionFormats

/-- Significand bit precision `p = 11` of IEEE-754 binary16 (`Float16`, half precision). -/
def fp16Precision : ℕ := 11

/-- Definitional unfolding of `fp16Precision`. -/
lemma fp16Precision_def : fp16Precision = 11 := rfl

/-- Significand bit precision `p = 24` of IEEE-754 binary32 (`Float32`, single precision). -/
def fp32Precision : ℕ := 24

/-- Definitional unfolding of `fp32Precision`. -/
lemma fp32Precision_def : fp32Precision = 24 := rfl

/-- Significand bit precision `p = 53` of IEEE-754 binary64 (`Float64`, double precision). -/
def fp64Precision : ℕ := FloatingPoint.binary64Precision

/-- Definitional unfolding of `fp64Precision`. -/
lemma fp64Precision_def : fp64Precision = FloatingPoint.binary64Precision := rfl

/-- Exact numerical value `fp64Precision = 53`. -/
theorem fp64Precision_eq : fp64Precision = 53 := by
  rw [fp64Precision_def, FloatingPoint.binary64Precision_def]

/-- Significand bit precision `p = 113` of IEEE-754 binary128 (`Float128`, quadruple precision). -/
def fp128Precision : ℕ := 113

/-- Definitional unfolding of `fp128Precision`. -/
lemma fp128Precision_def : fp128Precision = 113 := rfl

/-- Strict ordering of the four IEEE-754 significand bit precisions: `11 < 24 < 53 < 113`. -/
theorem fpPrecision_strict_order :
    fp16Precision < fp32Precision ∧ fp32Precision < fp64Precision ∧
      fp64Precision < fp128Precision := by
  rw [fp16Precision_def, fp32Precision_def, fp64Precision_eq, fp128Precision_def]
  omega

/-- Machine epsilon `2 ^ (-10)` of IEEE-754 binary16 (`Float16`). -/
noncomputable def fp16MachineEps : ℝ := FloatingPoint.machineEps fp16Precision

/-- Definitional unfolding of `fp16MachineEps`. -/
lemma fp16MachineEps_def : fp16MachineEps = FloatingPoint.machineEps fp16Precision := rfl

/-- Machine epsilon `2 ^ (-23)` of IEEE-754 binary32 (`Float32`). -/
noncomputable def fp32MachineEps : ℝ := FloatingPoint.machineEps fp32Precision

/-- Definitional unfolding of `fp32MachineEps`. -/
lemma fp32MachineEps_def : fp32MachineEps = FloatingPoint.machineEps fp32Precision := rfl

/-- Machine epsilon `2 ^ (-52)` of IEEE-754 binary64 (`Float64`). -/
noncomputable def fp64MachineEps : ℝ := FloatingPoint.machineEps fp64Precision

/-- Definitional unfolding of `fp64MachineEps`. -/
lemma fp64MachineEps_def : fp64MachineEps = FloatingPoint.machineEps fp64Precision := rfl

/-- Machine epsilon `2 ^ (-112)` of IEEE-754 binary128 (`Float128`). -/
noncomputable def fp128MachineEps : ℝ := FloatingPoint.machineEps fp128Precision

/-- Definitional unfolding of `fp128MachineEps`. -/
lemma fp128MachineEps_def : fp128MachineEps = FloatingPoint.machineEps fp128Precision := rfl

/-- Exact power-of-2 value `fp16MachineEps = 2 ^ (-10)`. -/
theorem fp16MachineEps_eq : fp16MachineEps = (2 : ℝ) ^ (-10 : ℤ) := by
  rw [fp16MachineEps_def, fp16Precision_def, FloatingPoint.machineEps_def]
  norm_num

/-- Exact power-of-2 value `fp32MachineEps = 2 ^ (-23)`. -/
theorem fp32MachineEps_eq : fp32MachineEps = (2 : ℝ) ^ (-23 : ℤ) := by
  rw [fp32MachineEps_def, fp32Precision_def, FloatingPoint.machineEps_def]
  norm_num

/-- Exact power-of-2 value `fp64MachineEps = 2 ^ (-52)`. -/
theorem fp64MachineEps_eq : fp64MachineEps = (2 : ℝ) ^ (-52 : ℤ) := by
  rw [fp64MachineEps_def, fp64Precision_eq, FloatingPoint.machineEps_def]
  norm_num

/-- Agreement of `fp64MachineEps` with `FloatingPoint.binary64MachineEps`. -/
theorem fp64MachineEps_eq_binary64 : fp64MachineEps = FloatingPoint.binary64MachineEps := by
  rw [fp64MachineEps_def, fp64Precision_eq, FloatingPoint.binary64MachineEps_def]

/-- Exact power-of-2 value `fp128MachineEps = 2 ^ (-112)`. -/
theorem fp128MachineEps_eq : fp128MachineEps = (2 : ℝ) ^ (-112 : ℤ) := by
  rw [fp128MachineEps_def, fp128Precision_def, FloatingPoint.machineEps_def]
  norm_num

/-- Strict positivity of `fp16MachineEps`. -/
theorem fp16MachineEps_pos : 0 < fp16MachineEps := by
  rw [fp16MachineEps_def]
  exact FloatingPoint.machineEps_pos fp16Precision

/-- Strict positivity of `fp32MachineEps`. -/
theorem fp32MachineEps_pos : 0 < fp32MachineEps := by
  rw [fp32MachineEps_def]
  exact FloatingPoint.machineEps_pos fp32Precision

/-- Strict positivity of `fp64MachineEps`. -/
theorem fp64MachineEps_pos : 0 < fp64MachineEps := by
  rw [fp64MachineEps_def]
  exact FloatingPoint.machineEps_pos fp64Precision

/-- Strict positivity of `fp128MachineEps`. -/
theorem fp128MachineEps_pos : 0 < fp128MachineEps := by
  rw [fp128MachineEps_def]
  exact FloatingPoint.machineEps_pos fp128Precision

/-- `FloatingPoint.machineEps` is strictly decreasing with significand bit precision `p`. -/
theorem machineEps_strictAnti : StrictAnti FloatingPoint.machineEps := by
  intro p q hpq
  rw [FloatingPoint.machineEps_def, FloatingPoint.machineEps_def]
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Strict ordering of the four IEEE-754 machine epsilons:
`fp128MachineEps < fp64MachineEps < fp32MachineEps < fp16MachineEps`. -/
theorem machineEps_strict_order :
    fp128MachineEps < fp64MachineEps ∧ fp64MachineEps < fp32MachineEps ∧
      fp32MachineEps < fp16MachineEps := by
  obtain ⟨h1, h2, h3⟩ := fpPrecision_strict_order
  refine ⟨?_, ?_, ?_⟩
  · rw [fp128MachineEps_def, fp64MachineEps_def]
    exact machineEps_strictAnti h3
  · rw [fp64MachineEps_def, fp32MachineEps_def]
    exact machineEps_strictAnti h2
  · rw [fp32MachineEps_def, fp16MachineEps_def]
    exact machineEps_strictAnti h1

/-- Tight decimal enclosure `9e-4 < fp16MachineEps < 1e-3` for IEEE-754 half precision. -/
theorem fp16MachineEps_bounds :
    (9e-4 : ℝ) < fp16MachineEps ∧ fp16MachineEps < (1e-3 : ℝ) := by
  rw [fp16MachineEps_eq]
  norm_num

end PrecisionFormats

/-! ### Newton Solver Stopping Tolerance and Iteration Cap -/

section NewtonParameters

/-- Newton stopping tolerance `10 * ε_mach` for working significand precision `p`. -/
noncomputable def newtonStoppingTol (p : ℕ) : ℝ := 10 * FloatingPoint.machineEps p

/-- Definitional unfolding of `newtonStoppingTol`. -/
lemma newtonStoppingTol_def (p : ℕ) :
    newtonStoppingTol p = 10 * FloatingPoint.machineEps p := rfl

/-- Maximum number of Newton iterations (`20`) per implicit stage solve, regardless of precision. -/
def newtonMaxIters : ℕ := 20

/-- Definitional unfolding of `newtonMaxIters`. -/
lemma newtonMaxIters_def : newtonMaxIters = 20 := rfl

/-- `newtonMaxIters` is strictly positive. -/
theorem newtonMaxIters_pos : 0 < newtonMaxIters := by
  rw [newtonMaxIters_def]
  omega

/-- `newtonStoppingTol p` is strictly positive for every precision `p`. -/
theorem newtonStoppingTol_pos (p : ℕ) : 0 < newtonStoppingTol p := by
  rw [newtonStoppingTol_def]
  exact mul_pos (by norm_num) (FloatingPoint.machineEps_pos p)

/-- `newtonStoppingTol` is strictly antitone in the significand precision `p`. -/
theorem newtonStoppingTol_strictAnti : StrictAnti newtonStoppingTol := by
  intro p q hpq
  rw [newtonStoppingTol_def, newtonStoppingTol_def]
  exact mul_lt_mul_of_pos_left (machineEps_strictAnti hpq) (by norm_num)

/-- `newtonStoppingTol` is antitone in the significand precision `p`. -/
theorem newtonStoppingTol_antitone : Antitone newtonStoppingTol :=
  newtonStoppingTol_strictAnti.antitone

/-- Strict ordering of Newton stopping tolerances across the four IEEE-754 precisions. -/
theorem newtonStoppingTol_order :
    newtonStoppingTol fp128Precision < newtonStoppingTol fp64Precision ∧
      newtonStoppingTol fp64Precision < newtonStoppingTol fp32Precision ∧
      newtonStoppingTol fp32Precision < newtonStoppingTol fp16Precision := by
  obtain ⟨h1, h2, h3⟩ := fpPrecision_strict_order
  exact ⟨newtonStoppingTol_strictAnti h3, newtonStoppingTol_strictAnti h2,
    newtonStoppingTol_strictAnti h1⟩

/-- Tight decimal enclosure `9e-3 < newtonStoppingTol fp16Precision < 1e-2` explaining the
`O(10⁻³)` Newton tolerance floor in half precision. -/
theorem newtonStoppingTol_fp16_bounds :
    (9e-3 : ℝ) < newtonStoppingTol fp16Precision ∧
      newtonStoppingTol fp16Precision < (1e-2 : ℝ) := by
  rw [newtonStoppingTol_def, ← fp16MachineEps_def, fp16MachineEps_eq]
  norm_num

end NewtonParameters

/-! ### Precision Pairings and Study Formats -/

section PrecisionPairings

/-- A precision pairing `(fullBits, reducedBits)` specifying the high-precision outer format
`fullBits` and the working/implicit-solve format `reducedBits`. -/
@[ext]
structure PrecisionPairing where
  /-- Bit width of the full (high) precision format (e.g. `64` or `128`). -/
  fullBits : ℕ
  /-- Bit width of the reduced (working) precision format (e.g. `16`, `32`, `64`, or `128`). -/
  reducedBits : ℕ

/-- Map IEEE-754 total bit widths `16, 32, 64, 128` to their significand precisions
`11, 24, 53, 113` (and `0` elsewhere). -/
def precisionSignificandBits : ℕ → ℕ
  | 16 => fp16Precision
  | 32 => fp32Precision
  | 64 => fp64Precision
  | 128 => fp128Precision
  | _ => 0

/-- Definitional unfolding of `precisionSignificandBits`. -/
lemma precisionSignificandBits_def (b : ℕ) :
    precisionSignificandBits b = match b with
      | 16 => fp16Precision
      | 32 => fp32Precision
      | 64 => fp64Precision
      | 128 => fp128Precision
      | _ => 0 := by
  cases b <;> rfl

@[simp, grind =] lemma precisionSignificandBits_16 : precisionSignificandBits 16 = 11 := rfl
@[simp, grind =] lemma precisionSignificandBits_32 : precisionSignificandBits 32 = 24 := rfl
@[simp, grind =] lemma precisionSignificandBits_64 : precisionSignificandBits 64 = 53 := by
  rw [precisionSignificandBits_def]; exact fp64Precision_eq
@[simp, grind =] lemma precisionSignificandBits_128 : precisionSignificandBits 128 = 113 := rfl

/-- Outside `{16, 32, 64, 128}`, `precisionSignificandBits` returns `0`. -/
theorem precisionSignificandBits_of_not_mem {b : ℕ}
    (hb : b ∉ ({16, 32, 64, 128} : Finset ℕ)) : precisionSignificandBits b = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  rcases hb with ⟨h16, h32, h64, h128⟩
  rw [precisionSignificandBits_def]
  split
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · rfl

/-- Every standard IEEE-754 width in `{16, 32, 64, 128}` has at least `11` significand bits. -/
theorem eleven_le_precisionSignificandBits_of_mem {b : ℕ}
    (hb : b ∈ ({16, 32, 64, 128} : Finset ℕ)) : 11 ≤ precisionSignificandBits b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp

/-- On `{16, 32, 64, 128}`, `precisionSignificandBits` is strictly increasing. -/
theorem precisionSignificandBits_lt_of_lt {b₁ b₂ : ℕ}
    (hb₁ : b₁ ∈ ({16, 32, 64, 128} : Finset ℕ))
    (hb₂ : b₂ ∈ ({16, 32, 64, 128} : Finset ℕ)) (hlt : b₁ < b₂) :
    precisionSignificandBits b₁ < precisionSignificandBits b₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
  rcases hb₁ with rfl | rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl | rfl <;>
    simp_all

/-- On `{16, 32, 64, 128}`, `precisionSignificandBits` is monotone. -/
theorem precisionSignificandBits_le_of_le {b₁ b₂ : ℕ}
    (hb₁ : b₁ ∈ ({16, 32, 64, 128} : Finset ℕ))
    (hb₂ : b₂ ∈ ({16, 32, 64, 128} : Finset ℕ)) (hle : b₁ ≤ b₂) :
    precisionSignificandBits b₁ ≤ precisionSignificandBits b₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (precisionSignificandBits_lt_of_lt hb₁ hb₂ hlt).le

namespace PrecisionPairing

/-- A precision pairing `P` is mixed-precision if `P.reducedBits < P.fullBits`. -/
def IsMixedPrecision (P : PrecisionPairing) : Prop := P.reducedBits < P.fullBits

/-- Definitional equality unfolding `PrecisionPairing.IsMixedPrecision`. -/
lemma isMixedPrecision_def (P : PrecisionPairing) :
    P.IsMixedPrecision = (P.reducedBits < P.fullBits) := rfl

/-- Characterization of `PrecisionPairing.IsMixedPrecision`. -/
@[simp, grind =] lemma isMixedPrecision_iff {P : PrecisionPairing} :
    P.IsMixedPrecision ↔ P.reducedBits < P.fullBits := Iff.rfl

/-- A precision pairing `P` is IEEE-standard if both bit widths belong to `{16, 32, 64, 128}` and
`P.reducedBits ≤ P.fullBits`. -/
def IsIEEEStandard (P : PrecisionPairing) : Prop :=
  P.fullBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
    P.reducedBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
    P.reducedBits ≤ P.fullBits

/-- Definitional equality unfolding `PrecisionPairing.IsIEEEStandard`. -/
lemma isIEEEStandard_def (P : PrecisionPairing) :
    P.IsIEEEStandard =
      (P.fullBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
        P.reducedBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
        P.reducedBits ≤ P.fullBits) := rfl

/-- Characterization of `PrecisionPairing.IsIEEEStandard`. -/
@[simp, grind =] lemma isIEEEStandard_iff {P : PrecisionPairing} :
    P.IsIEEEStandard ↔
      P.fullBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
        P.reducedBits ∈ ({16, 32, 64, 128} : Finset ℕ) ∧
        P.reducedBits ≤ P.fullBits := Iff.rfl

/-- Significand bit precision of the full-precision format of `P`. -/
def fullSignificandBits (P : PrecisionPairing) : ℕ := precisionSignificandBits P.fullBits

/-- Definitional unfolding of `PrecisionPairing.fullSignificandBits`. -/
lemma fullSignificandBits_def (P : PrecisionPairing) :
    P.fullSignificandBits = precisionSignificandBits P.fullBits := rfl

/-- Significand bit precision of the reduced-precision format of `P`. -/
def reducedSignificandBits (P : PrecisionPairing) : ℕ := precisionSignificandBits P.reducedBits

/-- Definitional unfolding of `PrecisionPairing.reducedSignificandBits`. -/
lemma reducedSignificandBits_def (P : PrecisionPairing) :
    P.reducedSignificandBits = precisionSignificandBits P.reducedBits := rfl

/-- Machine epsilon `ε_full` of the full-precision format of `P`. -/
noncomputable def fullMachineEps (P : PrecisionPairing) : ℝ :=
  FloatingPoint.machineEps P.fullSignificandBits

/-- Definitional unfolding of `PrecisionPairing.fullMachineEps`. -/
lemma fullMachineEps_def (P : PrecisionPairing) :
    P.fullMachineEps = FloatingPoint.machineEps P.fullSignificandBits := rfl

/-- Machine epsilon `ε_reduced` of the reduced-precision format of `P`. -/
noncomputable def reducedMachineEps (P : PrecisionPairing) : ℝ :=
  FloatingPoint.machineEps P.reducedSignificandBits

/-- Definitional unfolding of `PrecisionPairing.reducedMachineEps`. -/
lemma reducedMachineEps_def (P : PrecisionPairing) :
    P.reducedMachineEps = FloatingPoint.machineEps P.reducedSignificandBits := rfl

/-- Positivity of `P.fullMachineEps` for every precision pairing `P`. -/
theorem fullMachineEps_pos (P : PrecisionPairing) : 0 < P.fullMachineEps := by
  rw [fullMachineEps_def]
  exact FloatingPoint.machineEps_pos _

/-- Positivity of `P.reducedMachineEps` for every precision pairing `P`. -/
theorem reducedMachineEps_pos (P : PrecisionPairing) : 0 < P.reducedMachineEps := by
  rw [reducedMachineEps_def]
  exact FloatingPoint.machineEps_pos _

/-- Every IEEE-standard pairing satisfies `ε_full ≤ ε_reduced`. -/
theorem IsIEEEStandard.fullMachineEps_le_reducedMachineEps {P : PrecisionPairing}
    (hP : P.IsIEEEStandard) : P.fullMachineEps ≤ P.reducedMachineEps := by
  rw [fullMachineEps_def, reducedMachineEps_def, fullSignificandBits_def,
    reducedSignificandBits_def]
  exact machineEps_strictAnti.antitone (precisionSignificandBits_le_of_le hP.2.1 hP.1 hP.2.2)

/-- Every mixed-precision IEEE-standard pairing satisfies `ε_full < ε_reduced`. -/
theorem IsIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
    {P : PrecisionPairing} (hP : P.IsIEEEStandard) (hmix : P.IsMixedPrecision) :
    P.fullMachineEps < P.reducedMachineEps := by
  rw [fullMachineEps_def, reducedMachineEps_def, fullSignificandBits_def,
    reducedSignificandBits_def]
  exact machineEps_strictAnti (precisionSignificandBits_lt_of_lt hP.2.1 hP.1 hmix)

/-- For an IEEE-standard pairing `P`, `ε_full < ε_reduced` holds if and only if `P` is mixed
precision. -/
theorem IsIEEEStandard.fullMachineEps_lt_reducedMachineEps_iff {P : PrecisionPairing}
    (hP : P.IsIEEEStandard) :
    P.fullMachineEps < P.reducedMachineEps ↔ P.IsMixedPrecision := by
  refine ⟨fun hlt ↦ ?_, hP.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision⟩
  by_contra hnot
  have heq : P.reducedBits = P.fullBits := le_antisymm hP.2.2 (le_of_not_gt hnot)
  have hmeq : P.fullMachineEps = P.reducedMachineEps := by
    rw [fullMachineEps_def, reducedMachineEps_def, fullSignificandBits_def,
      reducedSignificandBits_def, heq]
  exact hlt.ne hmeq

/-- Every non-mixed IEEE-standard baseline pairing satisfies `ε_full = ε_reduced`. -/
theorem IsIEEEStandard.fullMachineEps_eq_reducedMachineEps_of_not_isMixedPrecision
    {P : PrecisionPairing} (hP : P.IsIEEEStandard) (hnot : ¬ P.IsMixedPrecision) :
    P.fullMachineEps = P.reducedMachineEps := by
  have heq : P.reducedBits = P.fullBits := le_antisymm hP.2.2 (le_of_not_gt hnot)
  rw [fullMachineEps_def, reducedMachineEps_def, fullSignificandBits_def,
    reducedSignificandBits_def, heq]

/-- Every mixed-precision IEEE-standard pairing has a strictly tighter Newton stopping tolerance
in full precision than in reduced precision. -/
theorem IsIEEEStandard.newtonStoppingTol_full_lt_reduced {P : PrecisionPairing}
    (hP : P.IsIEEEStandard) (hmix : P.IsMixedPrecision) :
    newtonStoppingTol P.fullSignificandBits < newtonStoppingTol P.reducedSignificandBits := by
  rw [fullSignificandBits_def, reducedSignificandBits_def]
  exact newtonStoppingTol_strictAnti (precisionSignificandBits_lt_of_lt hP.2.1 hP.1 hmix)

end PrecisionPairing

/-- Double/half precision pairing `64/16`. -/
def pairDoubleHalf : PrecisionPairing := ⟨64, 16⟩
lemma pairDoubleHalf_def : pairDoubleHalf = ⟨64, 16⟩ := rfl

/-- Double/single precision pairing `64/32`. -/
def pairDoubleSingle : PrecisionPairing := ⟨64, 32⟩
lemma pairDoubleSingle_def : pairDoubleSingle = ⟨64, 32⟩ := rfl

/-- Full double precision baseline pairing `64/64`. -/
def pairDoubleDouble : PrecisionPairing := ⟨64, 64⟩
lemma pairDoubleDouble_def : pairDoubleDouble = ⟨64, 64⟩ := rfl

/-- Quadruple/half precision pairing `128/16`. -/
def pairQuadHalf : PrecisionPairing := ⟨128, 16⟩
lemma pairQuadHalf_def : pairQuadHalf = ⟨128, 16⟩ := rfl

/-- Quadruple/single precision pairing `128/32`. -/
def pairQuadSingle : PrecisionPairing := ⟨128, 32⟩
lemma pairQuadSingle_def : pairQuadSingle = ⟨128, 32⟩ := rfl

/-- Quadruple/double precision pairing `128/64`. -/
def pairQuadDouble : PrecisionPairing := ⟨128, 64⟩
lemma pairQuadDouble_def : pairQuadDouble = ⟨128, 64⟩ := rfl

/-- Full quadruple precision baseline pairing `128/128`. -/
def pairQuadQuad : PrecisionPairing := ⟨128, 128⟩
lemma pairQuadQuad_def : pairQuadQuad = ⟨128, 128⟩ := rfl

/-- `pairDoubleHalf` is IEEE-standard. -/
theorem pairDoubleHalf_isIEEEStandard : pairDoubleHalf.IsIEEEStandard := by
  simp [pairDoubleHalf_def]
/-- `pairDoubleSingle` is IEEE-standard. -/
theorem pairDoubleSingle_isIEEEStandard : pairDoubleSingle.IsIEEEStandard := by
  simp [pairDoubleSingle_def]
/-- `pairDoubleDouble` is IEEE-standard. -/
theorem pairDoubleDouble_isIEEEStandard : pairDoubleDouble.IsIEEEStandard := by
  simp [pairDoubleDouble_def]
/-- `pairQuadHalf` is IEEE-standard. -/
theorem pairQuadHalf_isIEEEStandard : pairQuadHalf.IsIEEEStandard := by
  simp [pairQuadHalf_def]
/-- `pairQuadSingle` is IEEE-standard. -/
theorem pairQuadSingle_isIEEEStandard : pairQuadSingle.IsIEEEStandard := by
  simp [pairQuadSingle_def]
/-- `pairQuadDouble` is IEEE-standard. -/
theorem pairQuadDouble_isIEEEStandard : pairQuadDouble.IsIEEEStandard := by
  simp [pairQuadDouble_def]
/-- `pairQuadQuad` is IEEE-standard. -/
theorem pairQuadQuad_isIEEEStandard : pairQuadQuad.IsIEEEStandard := by
  simp [pairQuadQuad_def]

/-- `pairDoubleHalf` is mixed-precision and satisfies `ε_full < ε_reduced`. -/
theorem pairDoubleHalf_isMixedPrecision :
    pairDoubleHalf.IsMixedPrecision ∧
      pairDoubleHalf.fullMachineEps < pairDoubleHalf.reducedMachineEps :=
  ⟨by simp [pairDoubleHalf_def],
    pairDoubleHalf_isIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
      (by simp [pairDoubleHalf_def])⟩

/-- `pairDoubleSingle` is mixed-precision and satisfies `ε_full < ε_reduced`. -/
theorem pairDoubleSingle_isMixedPrecision :
    pairDoubleSingle.IsMixedPrecision ∧
      pairDoubleSingle.fullMachineEps < pairDoubleSingle.reducedMachineEps :=
  ⟨by simp [pairDoubleSingle_def],
    pairDoubleSingle_isIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
      (by simp [pairDoubleSingle_def])⟩

/-- `pairQuadHalf` is mixed-precision and satisfies `ε_full < ε_reduced`. -/
theorem pairQuadHalf_isMixedPrecision :
    pairQuadHalf.IsMixedPrecision ∧
      pairQuadHalf.fullMachineEps < pairQuadHalf.reducedMachineEps :=
  ⟨by simp [pairQuadHalf_def],
    pairQuadHalf_isIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
      (by simp [pairQuadHalf_def])⟩

/-- `pairQuadSingle` is mixed-precision and satisfies `ε_full < ε_reduced`. -/
theorem pairQuadSingle_isMixedPrecision :
    pairQuadSingle.IsMixedPrecision ∧
      pairQuadSingle.fullMachineEps < pairQuadSingle.reducedMachineEps :=
  ⟨by simp [pairQuadSingle_def],
    pairQuadSingle_isIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
      (by simp [pairQuadSingle_def])⟩

/-- `pairQuadDouble` is mixed-precision and satisfies `ε_full < ε_reduced`. -/
theorem pairQuadDouble_isMixedPrecision :
    pairQuadDouble.IsMixedPrecision ∧
      pairQuadDouble.fullMachineEps < pairQuadDouble.reducedMachineEps :=
  ⟨by simp [pairQuadDouble_def],
    pairQuadDouble_isIEEEStandard.fullMachineEps_lt_reducedMachineEps_of_isMixedPrecision
      (by simp [pairQuadDouble_def])⟩

/-- Full double-precision baseline `pairDoubleDouble` is not mixed-precision and has equal machine
epsilons. -/
theorem not_pairDoubleDouble_isMixedPrecision :
    ¬ pairDoubleDouble.IsMixedPrecision ∧
      pairDoubleDouble.fullMachineEps = pairDoubleDouble.reducedMachineEps :=
  ⟨by simp [pairDoubleDouble_def],
    pairDoubleDouble_isIEEEStandard.fullMachineEps_eq_reducedMachineEps_of_not_isMixedPrecision
      (by simp [pairDoubleDouble_def])⟩

/-- Full quadruple-precision baseline `pairQuadQuad` is not mixed-precision and has equal machine
epsilons. -/
theorem not_pairQuadQuad_isMixedPrecision :
    ¬ pairQuadQuad.IsMixedPrecision ∧
      pairQuadQuad.fullMachineEps = pairQuadQuad.reducedMachineEps :=
  ⟨by simp [pairQuadQuad_def],
    pairQuadQuad_isIEEEStandard.fullMachineEps_eq_reducedMachineEps_of_not_isMixedPrecision
      (by simp [pairQuadQuad_def])⟩

/-- Sanity witnesses showing `IsIEEEStandard` rejects inverted (`32/64`) and non-IEEE (`8/8`) bit
pairings. -/
theorem not_isIEEEStandard_witnesses :
    ¬ (⟨32, 64⟩ : PrecisionPairing).IsIEEEStandard ∧
      ¬ (⟨8, 8⟩ : PrecisionPairing).IsIEEEStandard := by
  simp

end PrecisionPairings

/-! ### Study SDIRK Schemes (`SDIRK2`, `SDIRK3`, `SDIRK4`) -/

section StudySDIRKSchemes

/-- Stage count `s` of an `s`-stage Butcher tableau. -/
def tableauStageCount {s : ℕ} (_ : ButcherTableau s) : ℕ := s

/-- Definitional unfolding of `tableauStageCount`. -/
lemma tableauStageCount_def {s : ℕ} (T : ButcherTableau s) : tableauStageCount T = s := rfl

/-- Shared diagonal entry `1 / 2` of the 1-stage, 2nd-order SDIRK2 (Implicit Midpoint) scheme. -/
noncomputable def sdirk2Diag : ℝ := 1 / 2

/-- Definitional unfolding of `sdirk2Diag`. -/
lemma sdirk2Diag_def : sdirk2Diag = 1 / 2 := rfl

/-- Shared diagonal entry `γ = (√3 + 3) / 6` of the 2-stage, 3rd-order SDIRK3 (Nørsett) scheme. -/
noncomputable def sdirk3Diag : ℝ := (Real.sqrt 3 + 3) / 6

/-- Definitional unfolding of `sdirk3Diag`. -/
lemma sdirk3Diag_def : sdirk3Diag = (Real.sqrt 3 + 3) / 6 := rfl

/-- Agreement of `sdirk3Diag` with `norsettSdirk3Gamma`. -/
theorem sdirk3Diag_eq_norsettSdirk3Gamma : sdirk3Diag = norsettSdirk3Gamma := by
  rw [sdirk3Diag_def, norsettSdirk3Gamma_def]

/-- Parameter `α = (2 / √3) cos(π / 18)` of the 3-stage, 4th-order SDIRK4 (Crouzeix) scheme. -/
noncomputable def sdirk4Alpha : ℝ := 2 / Real.sqrt 3 * Real.cos (Real.pi / 18)

/-- Definitional unfolding of `sdirk4Alpha`. -/
lemma sdirk4Alpha_def : sdirk4Alpha = 2 / Real.sqrt 3 * Real.cos (Real.pi / 18) := rfl

/-- Agreement of `sdirk4Alpha` with `crouzeixSdirk4Alpha`. -/
theorem sdirk4Alpha_eq_crouzeixSdirk4Alpha : sdirk4Alpha = crouzeixSdirk4Alpha := by
  rw [sdirk4Alpha_def, crouzeixSdirk4Alpha_def]

/-- Shared diagonal entry `(1 + (2 / √3) cos(π / 18)) / 2` of the 3-stage, 4th-order SDIRK4
(Crouzeix) scheme. -/
noncomputable def sdirk4Diag : ℝ := (1 + 2 / Real.sqrt 3 * Real.cos (Real.pi / 18)) / 2

/-- Definitional unfolding of `sdirk4Diag`. -/
lemma sdirk4Diag_def : sdirk4Diag = (1 + 2 / Real.sqrt 3 * Real.cos (Real.pi / 18)) / 2 := rfl

/-- Agreement of `sdirk4Diag` with `crouzeixSdirk4Diag`. -/
theorem sdirk4Diag_eq_crouzeixSdirk4Diag : sdirk4Diag = crouzeixSdirk4Diag := by
  rw [sdirk4Diag_def, crouzeixSdirk4Diag_def, crouzeixSdirk4Alpha_def]

/-- Expression `sdirk4Diag = (1 + sdirk4Alpha) / 2`. -/
theorem sdirk4Diag_eq_half_one_add_alpha : sdirk4Diag = (1 + sdirk4Alpha) / 2 := by
  rw [sdirk4Diag_def, sdirk4Alpha_def]

/-- Positivity `0 < sdirk2Diag`. -/
theorem sdirk2Diag_pos : 0 < sdirk2Diag := by rw [sdirk2Diag_def]; norm_num

/-- Strict interval bounds `1 / 2 < sdirk3Diag < 1`. -/
theorem sdirk3Diag_bounds : 1 / 2 < sdirk3Diag ∧ sdirk3Diag < 1 := by
  rw [sdirk3Diag_eq_norsettSdirk3Gamma]
  exact ⟨norsettSdirk3Gamma_gt_half, norsettSdirk3Gamma_lt_one⟩

/-- Positivity `0 < sdirk3Diag`. -/
theorem sdirk3Diag_pos : 0 < sdirk3Diag := by
  rw [sdirk3Diag_eq_norsettSdirk3Gamma]; exact norsettSdirk3Gamma_pos

/-- Strict lower bound `1 < sdirk4Diag`. -/
theorem one_lt_sdirk4Diag : 1 < sdirk4Diag := by
  rw [sdirk4Diag_eq_crouzeixSdirk4Diag]; exact one_lt_crouzeixSdirk4Diag

/-- Positivity `0 < sdirk4Diag`. -/
theorem sdirk4Diag_pos : 0 < sdirk4Diag := by
  rw [sdirk4Diag_eq_crouzeixSdirk4Diag]; exact crouzeixSdirk4Diag_pos

/-- The 1-stage, 2nd-order SDIRK2 (Implicit Midpoint Rule) Butcher tableau (`A = (1/2)`,
`b = (1)`, `c = (1/2)`). -/
noncomputable def sdirk2Tableau : ButcherTableau 1 := implicitMidpointTableau

/-- Definitional unfolding of `sdirk2Tableau`. -/
lemma sdirk2Tableau_def : sdirk2Tableau = implicitMidpointTableau := rfl

/-- The 2-stage, 3rd-order SDIRK3 (Nørsett 1974) Butcher tableau. -/
noncomputable def sdirk3Tableau : ButcherTableau 2 := norsettSdirk3Tableau

/-- Definitional unfolding of `sdirk3Tableau`. -/
lemma sdirk3Tableau_def : sdirk3Tableau = norsettSdirk3Tableau := rfl

/-- The 3-stage, 4th-order SDIRK4 (Crouzeix 1979) Butcher tableau. -/
noncomputable def sdirk4Tableau : ButcherTableau 3 := crouzeixSdirk4Tableau

/-- Definitional unfolding of `sdirk4Tableau`. -/
lemma sdirk4Tableau_def : sdirk4Tableau = crouzeixSdirk4Tableau := rfl

/-! #### SDIRK2 Entries, Order, and Stability -/

@[simp, grind =] lemma sdirk2Tableau_stageCount : tableauStageCount sdirk2Tableau = 1 := rfl
@[simp, grind =] lemma sdirk2Tableau_matrix_apply (i j : Fin 1) :
    sdirk2Tableau.matrix i j = sdirk2Diag := by
  rw [sdirk2Tableau_def, sdirk2Diag_def, implicitMidpointTableau_matrix_apply]
@[simp, grind =] lemma sdirk2Tableau_weights_apply (i : Fin 1) :
    sdirk2Tableau.weights i = 1 := by
  rw [sdirk2Tableau_def, implicitMidpointTableau_weights_apply]
@[simp, grind =] lemma sdirk2Tableau_nodes_apply (i : Fin 1) :
    sdirk2Tableau.nodes i = sdirk2Diag := by
  rw [sdirk2Tableau_def, sdirk2Diag_def, implicitMidpointTableau_nodes_apply]

/-- Every diagonal entry of `sdirk2Tableau` equals `sdirk2Diag`. -/
theorem sdirk2Tableau_diag (i : Fin 1) : sdirk2Tableau.matrix i i = sdirk2Diag :=
  sdirk2Tableau_matrix_apply i i

/-- `sdirk2Tableau` is node-consistent. -/
theorem sdirk2Tableau_isNodeConsistent : sdirk2Tableau.IsNodeConsistent := by
  rw [sdirk2Tableau_def]; exact implicitMidpointTableau_isNodeConsistent

/-- `sdirk2Tableau` is SDIRK. -/
theorem sdirk2Tableau_isSDIRK : sdirk2Tableau.IsSDIRK := by
  rw [sdirk2Tableau_def]; exact implicitMidpointTableau_isSDIRK

/-- `sdirk2Tableau` is not explicit. -/
theorem not_sdirk2Tableau_isExplicit : ¬ sdirk2Tableau.IsExplicit := by
  rw [sdirk2Tableau_def]; exact not_implicitMidpointTableau_isExplicit

/-- `sdirk2Tableau` satisfies the classical order-2 Butcher conditions. -/
theorem sdirk2Tableau_isOrderTwo : sdirk2Tableau.IsOrderTwo := by
  rw [sdirk2Tableau_def]; exact implicitMidpointTableau_isOrderTwo

/-- `sdirk2Tableau` does not satisfy the classical order-3 Butcher conditions (sharp order 2). -/
theorem not_sdirk2Tableau_isOrderThree : ¬ sdirk2Tableau.IsOrderThree := by
  rw [sdirk2Tableau_def]; exact not_implicitMidpointTableau_isOrderThree

/-- `sdirk2Tableau` is algebraically stable. -/
theorem sdirk2Tableau_isAlgebraicallyStable : sdirk2Tableau.IsAlgebraicallyStable := by
  rw [sdirk2Tableau_def]; exact implicitMidpointTableau_isAlgebraicallyStable

/-- `sdirk2Tableau` is $A$-stable. -/
theorem sdirk2Tableau_isAStable : sdirk2Tableau.IsAStable := by
  rw [sdirk2Tableau_def]; exact implicitMidpointTableau_isAStable

/-- `sdirk2Tableau` is not $L$-stable. -/
theorem not_sdirk2Tableau_isLStable : ¬ sdirk2Tableau.IsLStable := by
  rw [sdirk2Tableau_def]; exact not_implicitMidpointTableau_isLStable

/-- Nonlinear $B$-stability of `sdirk2Tableau` for dissipative vector fields on any real inner
product space. -/
theorem sdirk2Tableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 1 → H}
    (hY : sdirk2Tableau.IsStageSolution f h y₀ Y)
    (hY' : sdirk2Tableau.IsStageSolution f h y₀' Y') :
    ‖sdirk2Tableau.stageOut f h y₀ Y - sdirk2Tableau.stageOut f h y₀' Y'‖ ≤ ‖y₀ - y₀'‖ :=
  sdirk2Tableau.norm_stageOut_sub_le_of_dissipative
    sdirk2Tableau_isAlgebraicallyStable hh hdiss hY hY'

/-! #### SDIRK3 Entries, Order, and Stability -/

@[simp, grind =] lemma sdirk3Tableau_stageCount : tableauStageCount sdirk3Tableau = 2 := rfl
@[simp, grind =] lemma sdirk3Tableau_matrix_zero_zero :
    sdirk3Tableau.matrix 0 0 = sdirk3Diag := by
  rw [sdirk3Tableau_def, sdirk3Diag_eq_norsettSdirk3Gamma, norsettSdirk3Tableau_matrix_zero_zero]
@[simp, grind =] lemma sdirk3Tableau_matrix_zero_one :
    sdirk3Tableau.matrix 0 1 = 0 := by
  rw [sdirk3Tableau_def, norsettSdirk3Tableau_matrix_zero_one]
@[simp, grind =] lemma sdirk3Tableau_matrix_one_zero :
    sdirk3Tableau.matrix 1 0 = 1 - 2 * sdirk3Diag := by
  rw [sdirk3Tableau_def, sdirk3Diag_eq_norsettSdirk3Gamma, norsettSdirk3Tableau_matrix_one_zero]
@[simp, grind =] lemma sdirk3Tableau_matrix_one_one :
    sdirk3Tableau.matrix 1 1 = sdirk3Diag := by
  rw [sdirk3Tableau_def, sdirk3Diag_eq_norsettSdirk3Gamma, norsettSdirk3Tableau_matrix_one_one]
@[simp, grind =] lemma sdirk3Tableau_weights_apply (i : Fin 2) :
    sdirk3Tableau.weights i = 1 / 2 := by
  rw [sdirk3Tableau_def, norsettSdirk3Tableau_weights_apply]
@[simp, grind =] lemma sdirk3Tableau_nodes_zero :
    sdirk3Tableau.nodes 0 = sdirk3Diag := by
  rw [sdirk3Tableau_def, sdirk3Diag_eq_norsettSdirk3Gamma, norsettSdirk3Tableau_nodes_zero]
@[simp, grind =] lemma sdirk3Tableau_nodes_one :
    sdirk3Tableau.nodes 1 = 1 - sdirk3Diag := by
  rw [sdirk3Tableau_def, sdirk3Diag_eq_norsettSdirk3Gamma, norsettSdirk3Tableau_nodes_one]

/-- Every diagonal entry of `sdirk3Tableau` equals `sdirk3Diag`. -/
theorem sdirk3Tableau_diag (i : Fin 2) : sdirk3Tableau.matrix i i = sdirk3Diag := by
  fin_cases i <;> simp

/-- `sdirk3Tableau` is node-consistent. -/
theorem sdirk3Tableau_isNodeConsistent : sdirk3Tableau.IsNodeConsistent := by
  rw [sdirk3Tableau_def]; exact norsettSdirk3Tableau_isNodeConsistent

/-- `sdirk3Tableau` is SDIRK. -/
theorem sdirk3Tableau_isSDIRK : sdirk3Tableau.IsSDIRK := by
  rw [sdirk3Tableau_def]; exact norsettSdirk3Tableau_isSDIRK

/-- `sdirk3Tableau` is not explicit. -/
theorem not_sdirk3Tableau_isExplicit : ¬ sdirk3Tableau.IsExplicit := by
  rw [sdirk3Tableau_def]; exact not_norsettSdirk3Tableau_isExplicit

/-- `sdirk3Tableau` satisfies the classical order-3 Butcher conditions. -/
theorem sdirk3Tableau_isOrderThree : sdirk3Tableau.IsOrderThree := by
  rw [sdirk3Tableau_def]; exact norsettSdirk3Tableau_isOrderThree

/-- `sdirk3Tableau` does not satisfy the classical order-4 Butcher conditions (sharp order 3). -/
theorem not_sdirk3Tableau_isOrderFour : ¬ sdirk3Tableau.IsOrderFour := by
  rw [sdirk3Tableau_def]; exact not_norsettSdirk3Tableau_isOrderFour

/-- `sdirk3Tableau` is algebraically stable. -/
theorem sdirk3Tableau_isAlgebraicallyStable : sdirk3Tableau.IsAlgebraicallyStable := by
  rw [sdirk3Tableau_def]; exact norsettSdirk3Tableau_isAlgebraicallyStable

/-- `sdirk3Tableau` is $A$-stable. -/
theorem sdirk3Tableau_isAStable : sdirk3Tableau.IsAStable := by
  rw [sdirk3Tableau_def]; exact norsettSdirk3Tableau_isAStable

/-- `sdirk3Tableau` is not $L$-stable. -/
theorem not_sdirk3Tableau_isLStable : ¬ sdirk3Tableau.IsLStable := by
  rw [sdirk3Tableau_def]; exact not_norsettSdirk3Tableau_isLStable

/-- Nonlinear $B$-stability of `sdirk3Tableau` for dissipative vector fields on any real inner
product space. -/
theorem sdirk3Tableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 2 → H}
    (hY : sdirk3Tableau.IsStageSolution f h y₀ Y)
    (hY' : sdirk3Tableau.IsStageSolution f h y₀' Y') :
    ‖sdirk3Tableau.stageOut f h y₀ Y - sdirk3Tableau.stageOut f h y₀' Y'‖ ≤ ‖y₀ - y₀'‖ := by
  rw [sdirk3Tableau_def] at hY hY' ⊢
  exact norsettSdirk3Tableau_norm_stageOut_sub_le_of_dissipative hh hdiss hY hY'

/-! #### SDIRK4 Entries, Order, and Stability -/

@[simp, grind =] lemma sdirk4Tableau_stageCount : tableauStageCount sdirk4Tableau = 3 := rfl
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_zero :
    sdirk4Tableau.matrix 0 0 = sdirk4Diag := by
  rw [sdirk4Tableau_def, sdirk4Diag_eq_crouzeixSdirk4Diag, crouzeixSdirk4Tableau_matrix_zero_zero]
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_one :
    sdirk4Tableau.matrix 0 1 = 0 := by
  rw [sdirk4Tableau_def, crouzeixSdirk4Tableau_matrix_zero_one]
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_two :
    sdirk4Tableau.matrix 0 2 = 0 := by
  rw [sdirk4Tableau_def, crouzeixSdirk4Tableau_matrix_zero_two]
@[simp, grind =] lemma sdirk4Tableau_matrix_one_zero :
    sdirk4Tableau.matrix 1 0 = -sdirk4Alpha / 2 := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_matrix_one_zero]
@[simp, grind =] lemma sdirk4Tableau_matrix_one_one :
    sdirk4Tableau.matrix 1 1 = sdirk4Diag := by
  rw [sdirk4Tableau_def, sdirk4Diag_eq_crouzeixSdirk4Diag, crouzeixSdirk4Tableau_matrix_one_one]
@[simp, grind =] lemma sdirk4Tableau_matrix_one_two :
    sdirk4Tableau.matrix 1 2 = 0 := by
  rw [sdirk4Tableau_def, crouzeixSdirk4Tableau_matrix_one_two]
@[simp, grind =] lemma sdirk4Tableau_matrix_two_zero :
    sdirk4Tableau.matrix 2 0 = 1 + sdirk4Alpha := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_matrix_two_zero]
@[simp, grind =] lemma sdirk4Tableau_matrix_two_one :
    sdirk4Tableau.matrix 2 1 = -(1 + 2 * sdirk4Alpha) := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_matrix_two_one]
@[simp, grind =] lemma sdirk4Tableau_matrix_two_two :
    sdirk4Tableau.matrix 2 2 = sdirk4Diag := by
  rw [sdirk4Tableau_def, sdirk4Diag_eq_crouzeixSdirk4Diag, crouzeixSdirk4Tableau_matrix_two_two]
@[simp, grind =] lemma sdirk4Tableau_weights_zero :
    sdirk4Tableau.weights 0 = 1 / (6 * sdirk4Alpha ^ 2) := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_weights_zero]
@[simp, grind =] lemma sdirk4Tableau_weights_one :
    sdirk4Tableau.weights 1 = 1 - 1 / (3 * sdirk4Alpha ^ 2) := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_weights_one]
@[simp, grind =] lemma sdirk4Tableau_weights_two :
    sdirk4Tableau.weights 2 = 1 / (6 * sdirk4Alpha ^ 2) := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_weights_two]
@[simp, grind =] lemma sdirk4Tableau_nodes_zero :
    sdirk4Tableau.nodes 0 = sdirk4Diag := by
  rw [sdirk4Tableau_def, sdirk4Diag_eq_crouzeixSdirk4Diag, crouzeixSdirk4Tableau_nodes_zero]
@[simp, grind =] lemma sdirk4Tableau_nodes_one :
    sdirk4Tableau.nodes 1 = 1 / 2 := by
  rw [sdirk4Tableau_def, crouzeixSdirk4Tableau_nodes_one]
@[simp, grind =] lemma sdirk4Tableau_nodes_two :
    sdirk4Tableau.nodes 2 = (1 - sdirk4Alpha) / 2 := by
  rw [sdirk4Tableau_def, sdirk4Alpha_eq_crouzeixSdirk4Alpha, crouzeixSdirk4Tableau_nodes_two]

/-- Every diagonal entry of `sdirk4Tableau` equals `sdirk4Diag`. -/
theorem sdirk4Tableau_diag (i : Fin 3) : sdirk4Tableau.matrix i i = sdirk4Diag := by
  fin_cases i <;> simp

/-- `sdirk4Tableau` is node-consistent. -/
theorem sdirk4Tableau_isNodeConsistent : sdirk4Tableau.IsNodeConsistent := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_isNodeConsistent

/-- `sdirk4Tableau` is SDIRK. -/
theorem sdirk4Tableau_isSDIRK : sdirk4Tableau.IsSDIRK := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_isSDIRK

/-- `sdirk4Tableau` is not explicit. -/
theorem not_sdirk4Tableau_isExplicit : ¬ sdirk4Tableau.IsExplicit := by
  rw [sdirk4Tableau_def]; exact not_crouzeixSdirk4Tableau_isExplicit

/-- `sdirk4Tableau` satisfies all classical order-4 Butcher conditions. -/
theorem sdirk4Tableau_isOrderFour : sdirk4Tableau.IsOrderFour := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_isOrderFour

/-- Strict 5th-order quadrature separation `1 / 5 < ∑_i b_i c_i^4` for `sdirk4Tableau`, showing
the 5th-order quadrature condition fails (sharp order 4). -/
theorem sdirk4Tableau_quad5_gt :
    1 / 5 < ∑ i : Fin 3, sdirk4Tableau.weights i * sdirk4Tableau.nodes i ^ 4 := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_quad5_gt

/-- Failure of the 5th-order quadrature identity `∑_i b_i c_i^4 = 1 / 5` for `sdirk4Tableau`. -/
theorem sdirk4Tableau_quad5_ne :
    (∑ i : Fin 3, sdirk4Tableau.weights i * sdirk4Tableau.nodes i ^ 4) ≠ 1 / 5 :=
  sdirk4Tableau_quad5_gt.ne'

/-- `sdirk4Tableau` is algebraically stable. -/
theorem sdirk4Tableau_isAlgebraicallyStable : sdirk4Tableau.IsAlgebraicallyStable := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_isAlgebraicallyStable

/-- `sdirk4Tableau` is $A$-stable. -/
theorem sdirk4Tableau_isAStable : sdirk4Tableau.IsAStable := by
  rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_isAStable

/-- `sdirk4Tableau` is not $L$-stable. -/
theorem not_sdirk4Tableau_isLStable : ¬ sdirk4Tableau.IsLStable := by
  rw [sdirk4Tableau_def]; exact not_crouzeixSdirk4Tableau_isLStable

/-- Nonlinear $B$-stability of `sdirk4Tableau` for dissipative vector fields on any real inner
product space. -/
theorem sdirk4Tableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 3 → H}
    (hY : sdirk4Tableau.IsStageSolution f h y₀ Y)
    (hY' : sdirk4Tableau.IsStageSolution f h y₀' Y') :
    ‖sdirk4Tableau.stageOut f h y₀ Y - sdirk4Tableau.stageOut f h y₀' Y'‖ ≤ ‖y₀ - y₀'‖ := by
  rw [sdirk4Tableau_def] at hY hY' ⊢
  exact crouzeixSdirk4Tableau_norm_stageOut_sub_le_of_dissipative hh hdiss hY hY'

end StudySDIRKSchemes

/-! ### Correction Counts and Experimental Benchmark Parameter Sets -/

section BenchmarkParameters

/-- Standard number of explicit/stabilized correction sweeps `p - 1` applied to an order-`p`
mixed-precision DIRK scheme. -/
def explicitCorrectionCount (p : ℕ) : ℕ := p - 1

/-- Definitional unfolding of `explicitCorrectionCount`. -/
lemma explicitCorrectionCount_def (p : ℕ) : explicitCorrectionCount p = p - 1 := rfl

/-- Reconstruction `explicitCorrectionCount p + 1 = p` for any order `p ≥ 1`. -/
theorem explicitCorrectionCount_add_one {p : ℕ} (hp : 1 ≤ p) :
    explicitCorrectionCount p + 1 = p := by
  rw [explicitCorrectionCount_def]
  omega

/-- For SDIRK2 (`p = 2`), `1` correction step is used. -/
@[simp, grind =] lemma explicitCorrectionCount_two : explicitCorrectionCount 2 = 1 := rfl
/-- For SDIRK3 (`p = 3`), `2` correction steps are used. -/
@[simp, grind =] lemma explicitCorrectionCount_three : explicitCorrectionCount 3 = 2 := rfl
/-- For SDIRK4 (`p = 4`), `3` correction steps are used. -/
@[simp, grind =] lemma explicitCorrectionCount_four : explicitCorrectionCount 4 = 3 := rfl

/-- Set of `Φ_J` correction sweep counts `{1, 2, 3, 4}` evaluated for SDIRK4. -/
def sdirk4SweepCounts : Finset ℕ := {1, 2, 3, 4}

/-- Definitional unfolding of `sdirk4SweepCounts`. -/
lemma sdirk4SweepCounts_def : sdirk4SweepCounts = {1, 2, 3, 4} := rfl

/-- Characterization of `sdirk4SweepCounts` as the integer interval `1 ≤ k ≤ 4`. -/
@[simp, grind =] lemma mem_sdirk4SweepCounts_iff {k : ℕ} :
    k ∈ sdirk4SweepCounts ↔ 1 ≤ k ∧ k ≤ 4 := by
  rw [sdirk4SweepCounts_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Cardinality of `sdirk4SweepCounts` is `4`. -/
theorem sdirk4SweepCounts_card : sdirk4SweepCounts.card = 4 := by
  rw [sdirk4SweepCounts_def]
  decide

/-- The default order-4 correction count `explicitCorrectionCount 4 = 3` belongs to
`sdirk4SweepCounts`. -/
theorem explicitCorrectionCount_four_mem_sdirk4SweepCounts :
    explicitCorrectionCount 4 ∈ sdirk4SweepCounts := by
  simp

/-- Spatial Fourier spectral grid sizes `N_x ∈ {50, 100, 200}` used in the numerical study. -/
def studyGridSizes : Finset ℕ := {50, 100, 200}

/-- Definitional unfolding of `studyGridSizes`. -/
lemma studyGridSizes_def : studyGridSizes = {50, 100, 200} := rfl

/-- Membership characterization for `studyGridSizes`. -/
@[simp, grind =] lemma mem_studyGridSizes_iff {n : ℕ} :
    n ∈ studyGridSizes ↔ n = 50 ∨ n = 100 ∨ n = 200 := by
  rw [studyGridSizes_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Cardinality of `studyGridSizes` is `3`. -/
theorem studyGridSizes_card : studyGridSizes.card = 3 := by
  rw [studyGridSizes_def]
  decide

/-- Every spatial grid size in `studyGridSizes` is strictly positive. -/
theorem pos_of_mem_studyGridSizes {n : ℕ} (hn : n ∈ studyGridSizes) : 0 < n := by
  rw [mem_studyGridSizes_iff] at hn
  omega

/-- Every spatial grid size in `studyGridSizes` is even. -/
theorem even_of_mem_studyGridSizes {n : ℕ} (hn : n ∈ studyGridSizes) : Even n := by
  rw [mem_studyGridSizes_iff] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨25, rfl⟩
  · exact ⟨50, rfl⟩
  · exact ⟨100, rfl⟩

/-- Time-step sizes `Δt ∈ {10⁻², 10⁻³, 10⁻⁴}` used in the convergence benchmarks. -/
noncomputable def studyTimeSteps : Finset ℝ :=
  {(10 : ℝ) ^ (-2 : ℤ), (10 : ℝ) ^ (-3 : ℤ), (10 : ℝ) ^ (-4 : ℤ)}

/-- Definitional unfolding of `studyTimeSteps`. -/
lemma studyTimeSteps_def :
    studyTimeSteps = {(10 : ℝ) ^ (-2 : ℤ), (10 : ℝ) ^ (-3 : ℤ), (10 : ℝ) ^ (-4 : ℤ)} := rfl

/-- Membership characterization for `studyTimeSteps`. -/
@[simp, grind =] lemma mem_studyTimeSteps_iff {dt : ℝ} :
    dt ∈ studyTimeSteps ↔
      dt = (10 : ℝ) ^ (-2 : ℤ) ∨ dt = (10 : ℝ) ^ (-3 : ℤ) ∨ dt = (10 : ℝ) ^ (-4 : ℤ) := by
  rw [studyTimeSteps_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Cardinality of `studyTimeSteps` is `3`. -/
theorem studyTimeSteps_card : studyTimeSteps.card = 3 := by
  rw [studyTimeSteps_def]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num

/-- Every time step in `studyTimeSteps` is strictly positive. -/
theorem pos_of_mem_studyTimeSteps {dt : ℝ} (hdt : dt ∈ studyTimeSteps) : 0 < dt := by
  rw [mem_studyTimeSteps_iff] at hdt
  rcases hdt with rfl | rfl | rfl <;> positivity

/-- Every time step in `studyTimeSteps` is bounded above by `10⁻²`. -/
theorem le_of_mem_studyTimeSteps {dt : ℝ} (hdt : dt ∈ studyTimeSteps) :
    dt ≤ (10 : ℝ) ^ (-2 : ℤ) := by
  rw [mem_studyTimeSteps_iff] at hdt
  rcases hdt with rfl | rfl | rfl <;> norm_num

end BenchmarkParameters

end Papers.arxiv_2607_10967
