module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.CalabiYau.Monodromy.Symplectic
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Yukawa
public import PaperLib.AlgebraicGeometry.CalabiYau.Quintic.HodgeWall
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Large-Order Enumerative Geometry and 5D/4D BPS Indices

This module defines the shared geometric, enumerative, and supergravity quantities studied in
`arXiv:2605.19552v3` (*Large Order Enumerative Geometry, Black Holes and Black Rings*):

1. `HypergeometricCYModel` wrapping canonical `AlgebraicGeometry.IsWallCalabiYauIntersection` data
   for smooth one-parameter hypergeometric Calabi–Yau threefolds, together with all 13 models from
   Table 1 (`X5`, `X6`, `X8`, `X10`, `X3_3`, `X4_2`, `X4_3`, `X4_4`, `X6_2`, `X6_4`, `X6_6`,
   `X3_2_2`, `X2_2_2_2`).
2. Standard block symplectic form `sigmaStd`, signed permutation `sigmaPerm` conjugating it to
   `AlgebraicGeometry.cySymplecticMatrix`, and large-volume / conifold period transition matrices
   `largeVolumeTransMatrix` and `conifoldTransMatrix`.
3. Castelnuovo genus bound `castelnuovoMaxGenus`, minimal PT $D_0$ charge `ptMinD0Charge`, 5D BPS
   indices `omega5D` and `tildeOmega5D`, shell sums `ptShellSum`, genus-$g$ asymptotics
   `gvAsympCoeff` and `gvLeadingAsymp`, and MacMahon power coefficients `macMahonPowerCoeff`.
4. Supergravity BMPV black hole and black ring charge/entropy definitions (`bmpvScaleW`,
   `bmpvChargeQ`, `bmpvSpinJ`, `bmpvOmega`, `bmpvEntropy0`, `HigherDerivModel`, `bmpvCorrectionG`,
   `bmpvEntropyLin`, `bmpvEntropyNonlin`, `blackRingQHat0`, `blackRingEntropy0`,
   `blackRingEntropyC2`, `staticB0`, `staticB1`, `kinkChargeExact`, `kinkOmegaApprox`).

## Main declarations

- `Papers.«arxiv-2605.19552».HypergeometricCYModel`, `X5`, `X6`, `X8`, `X10`, `X3_3`, `X4_2`,
  `X4_3`, `X4_4`, `X6_2`, `X6_4`, `X6_6`, `X3_2_2`, `X2_2_2_2`.
- `Papers.«arxiv-2605.19552».sigmaStd`, `sigmaPerm`, `largeVolumeTransMatrix`,
  `conifoldTransMatrix`.
- `Papers.«arxiv-2605.19552».castelnuovoMaxGenus`, `ptMinD0Charge`, `omega5D`, `tildeOmega5D`,
  `ptShellSum`, `gvAsympCoeff`, `gvLeadingAsymp`, `polyFreeEnergy`, `macMahonPowerCoeff`.
- `Papers.«arxiv-2605.19552».bmpvScaleW`, `bmpvEntropy0`, `HigherDerivModel`, `bmpvEntropyLin`,
  `bmpvEntropyNonlin`, `blackRingQHat0`, `blackRingEntropy0`, `blackRingEntropyC2`,
  `kinkChargeExact`.

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), Table 1 (`\label{tab_cydata}`),
  `\eqref{eq:hypergeom}`–`\eqref{Fgap}`, `\eqref{aggrowth}`–`\eqref{allgenusleading}`,
  `\eqref{Om5D}`–`\eqref{Sbrc2}`, `\eqref{coeff-b}`, `\eqref{allp}`, `\eqref{Sbhfull}`,
  `\eqref{omkink}`, `\eqref{omkink-app}`, `\eqref{PTbefore}`, App. D.

## Formalization notes

See `README.md#formalization-notes` for minor formula discrepancies in `\eqref{aggrowth}`,
`\eqref{allgenusleading}`, `\eqref{omkink-app}`, `\eqref{ZPTOm5}`, `\eqref{E_N}`, and
`\eqref{assMcMpos}`. Both original and sharp repaired formulas are declared below where needed.
-/

@[expose] public section

namespace Papers.arxiv_2605_19552

open Matrix

/-! ### 1. Hypergeometric Calabi–Yau Threefold Models and Wall's Intersection Form -/

/-- One-parameter smooth hypergeometric Calabi–Yau threefold model `(χ, κ, c₂, μ⁻¹, a₁..a₄)`
carrying Wall's cubic intersection integrality condition on rank-`1` Picard lattice `ℤ`. -/
@[ext]
structure HypergeometricCYModel where
  /-- Model identifier matching Table 1. -/
  name : String
  /-- Topological Euler characteristic `χ_X = c₃(TX)`. -/
  eulerChar : ℤ
  /-- Triple self-intersection `κ = H³`. -/
  kappa : ℤ
  /-- Second Chern number `c₂ = c₂(TX) · H`. -/
  c2 : ℤ
  /-- Positivity of `κ`. -/
  kappa_pos : 0 < kappa
  /-- Positivity of `c₂`. -/
  c2_pos : 0 < c2
  /-- Inverse conifold discriminant locus `μ⁻¹`. -/
  muInv : ℕ
  /-- Positivity of `μ⁻¹`. -/
  muInv_pos : 0 < muInv
  /-- Local Picard–Fuchs exponents `(a₁, a₂, a₃, a₄)` at `z = ∞`. -/
  exponents : Fin 4 → ℚ
  /-- Mirror/hypergeometric duality `a₁ + a₄ = 1 ∧ a₂ + a₃ = 1`. -/
  exponents_symm : exponents 0 + exponents 3 = 1 ∧ exponents 1 + exponents 2 = 1
  /-- Wall's integrality condition for the cubic intersection form and second Chern linear form
  on `L = ℤ`. -/
  wallIntersection : AlgebraicGeometry.IsWallCalabiYauIntersection
    (kappa • AlgebraicGeometry.unitTripleForm) (LinearMap.mulLeft ℤ c2)

namespace HypergeometricCYModel

/-- Triple intersection form `κ • unitTripleForm` on `ℤ`. -/
noncomputable def tripleForm (M : HypergeometricCYModel) : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  M.kappa • AlgebraicGeometry.unitTripleForm

/-- Definitional unfolding of `tripleForm`. -/
theorem tripleForm_def (M : HypergeometricCYModel) :
    M.tripleForm = M.kappa • AlgebraicGeometry.unitTripleForm := rfl

/-- Evaluation of `tripleForm`. -/
@[simp]
theorem tripleForm_apply (M : HypergeometricCYModel) (x y z : ℤ) :
    M.tripleForm x y z = M.kappa * (x * y * z) := by
  simp [tripleForm_def]

/-- Second Chern linear form `LinearMap.mulLeft ℤ M.c2` on `ℤ`. -/
noncomputable def c2Map (M : HypergeometricCYModel) : ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mulLeft ℤ M.c2

/-- Definitional unfolding of `c2Map`. -/
theorem c2Map_def (M : HypergeometricCYModel) :
    M.c2Map = LinearMap.mulLeft ℤ M.c2 := rfl

/-- Evaluation of `c2Map`. -/
@[simp]
theorem c2Map_apply (M : HypergeometricCYModel) (x : ℤ) :
    M.c2Map x = M.c2 * x := by
  simp [c2Map_def]

/-- Every hypergeometric CY model satisfies `2 ∣ c₂`. -/
theorem two_dvd_c2 (M : HypergeometricCYModel) : (2 : ℤ) ∣ M.c2 := by
  simpa using M.wallIntersection.two_dvd_c2 1

/-- Every hypergeometric CY model satisfies `12 ∣ 2 * κ + c₂`. -/
theorem twelve_dvd_two_mul_add_c2 (M : HypergeometricCYModel) :
    (12 : ℤ) ∣ 2 * M.kappa + M.c2 := by
  simpa using M.wallIntersection.twelve_dvd_two_mul_add_c2 1

/-- Holomorphic Euler characteristic `χ(𝒪_{rD}) = κ r³ / 6 + c₂ r / 12` for a divisor `r H`. -/
noncomputable def divisorEuler (M : HypergeometricCYModel) (r : ℤ) : ℚ :=
  AlgebraicGeometry.calabiYauRiemannRochEuler M.tripleForm M.c2Map r

/-- Definitional unfolding of `divisorEuler`. -/
theorem divisorEuler_def (M : HypergeometricCYModel) (r : ℤ) :
    M.divisorEuler r = AlgebraicGeometry.calabiYauRiemannRochEuler M.tripleForm M.c2Map r := rfl

/-- Rational formula for `divisorEuler` on `ℤ`. -/
@[simp]
theorem divisorEuler_apply (M : HypergeometricCYModel) (r : ℤ) :
    M.divisorEuler r = (2 * (M.kappa : ℚ) * (r : ℚ) ^ 3 + (M.c2 : ℚ) * (r : ℚ)) / 12 := by
  rw [divisorEuler_def, AlgebraicGeometry.calabiYauRiemannRochEuler_def]
  simp [tripleForm_apply, c2Map_apply]
  ring

/-- `divisorEuler M r` is always an integer (`D0`-charge quantization in `eq:D420charge`). -/
theorem existsUnique_int_divisorEuler (M : HypergeometricCYModel) (r : ℤ) :
    ∃! m : ℤ, (m : ℚ) = M.divisorEuler r :=
  M.wallIntersection.existsUnique_int_eq_calabiYauRiemannRochEuler r

/-- Quadratic prepotential shift `σ = (κ mod 2) / 2` (`0` if `κ` is even, `1/2` if odd). -/
noncomputable def sigma (M : HypergeometricCYModel) : ℚ :=
  if M.kappa % 2 = 0 then 0 else 1 / 2

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (M : HypergeometricCYModel) :
    M.sigma = if M.kappa % 2 = 0 then 0 else 1 / 2 := rfl

/-- Positive natural-number cast `M.kappaNat` for `κ`. -/
def kappaNat (M : HypergeometricCYModel) : ℕ := M.kappa.toNat

/-- Definitional unfolding of `kappaNat`. -/
theorem kappaNat_def (M : HypergeometricCYModel) : M.kappaNat = M.kappa.toNat := rfl

/-- `0 < M.kappaNat` and `(M.kappaNat : ℤ) = M.kappa`. -/
@[simp]
theorem coe_kappaNat (M : HypergeometricCYModel) : (M.kappaNat : ℤ) = M.kappa :=
  Int.toNat_of_nonneg (le_of_lt M.kappa_pos)

/-- Positivity of `M.kappaNat`. -/
theorem kappaNat_pos (M : HypergeometricCYModel) : 0 < M.kappaNat := by
  have hk : 0 < M.kappa := M.kappa_pos
  rw [kappaNat_def]
  omega

/-- Positive natural-number cast `M.c2Nat` for `c₂`. -/
def c2Nat (M : HypergeometricCYModel) : ℕ := M.c2.toNat

/-- Definitional unfolding of `c2Nat`. -/
theorem c2Nat_def (M : HypergeometricCYModel) : M.c2Nat = M.c2.toNat := rfl

/-- `(M.c2Nat : ℤ) = M.c2`. -/
@[simp]
theorem coe_c2Nat (M : HypergeometricCYModel) : (M.c2Nat : ℤ) = M.c2 :=
  Int.toNat_of_nonneg (le_of_lt M.c2_pos)

end HypergeometricCYModel

private lemma isWall_of_twelve_dvd {k c2 : ℤ} (h12 : (12 : ℤ) ∣ 2 * k + c2) :
    AlgebraicGeometry.IsWallCalabiYauIntersection
      (k • AlgebraicGeometry.unitTripleForm) (LinearMap.mulLeft ℤ c2) := by
  rw [AlgebraicGeometry.isWallCalabiYauIntersection_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    simp only [LinearMap.smul_apply, AlgebraicGeometry.unitTripleForm_apply, smul_eq_mul]
    constructor <;> ring
  · intro x y
    simp only [LinearMap.smul_apply, AlgebraicGeometry.unitTripleForm_apply, smul_eq_mul]
    have hpar : (2 : ℤ) ∣ x * y * (x - y) := by
      rcases Int.even_or_odd x with hx | hx <;> rcases Int.even_or_odd y with hy | hy
      · obtain ⟨a, rfl⟩ := hx; refine ⟨a * y * (a + a - y), by ring⟩
      · obtain ⟨a, rfl⟩ := hx; refine ⟨a * y * (a + a - y), by ring⟩
      · obtain ⟨b, rfl⟩ := hy; refine ⟨x * b * (x - (b + b)), by ring⟩
      · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        refine ⟨(2 * a + 1) * (2 * b + 1) * (a - b), by ring⟩
    obtain ⟨t, ht⟩ := hpar
    refine ⟨k * t, ?_⟩
    linear_combination k * ht
  · intro x
    simp only [LinearMap.smul_apply, AlgebraicGeometry.unitTripleForm_apply, smul_eq_mul,
      LinearMap.mulLeft_apply]
    have h6 : (6 : ℤ) ∣ x ^ 3 - x := by
      have h2 : (2 : ℤ) ∣ x * (x - 1) := by
        rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨a * (a + a - 1), by ring⟩
        · exact ⟨(2 * a + 1) * a, by ring⟩
      have h3 : (3 : ℤ) ∣ (x - 1) * x * (x + 1) := by
        have hm := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
        have hd : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
        rcases show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega with h0 | h1 | h2'
        · rw [h0, add_zero] at hd; rw [hd]
          exact ⟨(3 * (x / 3) - 1) * (x / 3) * (3 * (x / 3) + 1), by ring⟩
        · rw [h1] at hd; rw [hd]
          exact ⟨(x / 3) * (3 * (x / 3) + 1) * (3 * (x / 3) + 2), by ring⟩
        · rw [h2'] at hd; rw [hd]
          exact ⟨(3 * (x / 3) + 1) * (3 * (x / 3) + 2) * (x / 3 + 1), by ring⟩
      obtain ⟨u, hu⟩ := h2
      have hfac : x ^ 3 - x = (x - 1) * x * (x + 1) := by ring
      rw [hfac]
      have h2' : (2 : ℤ) ∣ (x - 1) * x * (x + 1) :=
        ⟨u * (x + 1), by linear_combination (x + 1) * hu⟩
      have hco : IsCoprime (2 : ℤ) 3 := by decide
      exact hco.mul_dvd h2' h3
    obtain ⟨m, hm⟩ := h12
    obtain ⟨q, hq⟩ := h6
    refine ⟨m * x + k * q, ?_⟩
    linear_combination x * hm + 2 * k * hq

/-- Quintic threefold `X₅ ⊂ ℙ⁴` (`χ = -200, κ = 5, c₂ = 50, μ⁻¹ = 5⁵`). -/
noncomputable def X5 : HypergeometricCYModel where
  name := "X_5"
  eulerChar := -200
  kappa := 5
  c2 := 50
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 5 ^ 5
  muInv_pos := by norm_num
  exponents := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by
    simpa [AlgebraicGeometry.quinticTripleForm_def, AlgebraicGeometry.quinticSecondChern_def] using
      AlgebraicGeometry.isWallCalabiYauIntersection_quintic

/-- Degree-6 hypersurface in `ℙ(1,1,1,1,2)` (`χ = -204, κ = 3, c₂ = 42, μ⁻¹ = 2⁴ 3⁶`). -/
noncomputable def X6 : HypergeometricCYModel where
  name := "X_6"
  eulerChar := -204
  kappa := 3
  c2 := 42
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 4 * 3 ^ 6
  muInv_pos := by norm_num
  exponents := ![1 / 6, 1 / 3, 2 / 3, 5 / 6]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨4, by norm_num⟩

/-- Degree-8 hypersurface in `ℙ(1,1,1,1,4)` (`χ = -296, κ = 2, c₂ = 44, μ⁻¹ = 2¹⁶`). -/
noncomputable def X8 : HypergeometricCYModel where
  name := "X_8"
  eulerChar := -296
  kappa := 2
  c2 := 44
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 16
  muInv_pos := by norm_num
  exponents := ![1 / 8, 3 / 8, 5 / 8, 7 / 8]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨4, by norm_num⟩

/-- Degree-10 hypersurface in `ℙ(1,1,1,2,5)` (`χ = -288, κ = 1, c₂ = 34, μ⁻¹ = 2⁸ 5⁵`). -/
noncomputable def X10 : HypergeometricCYModel where
  name := "X_10"
  eulerChar := -288
  kappa := 1
  c2 := 34
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 8 * 5 ^ 5
  muInv_pos := by norm_num
  exponents := ![1 / 10, 3 / 10, 7 / 10, 9 / 10]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨3, by norm_num⟩

/-- Complete intersection `X_{3,3} ⊂ ℙ⁵` (`χ = -144, κ = 9, c₂ = 54, μ⁻¹ = 3⁶`). -/
noncomputable def X3_3 : HypergeometricCYModel where
  name := "X_{3,3}"
  eulerChar := -144
  kappa := 9
  c2 := 54
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 3 ^ 6
  muInv_pos := by norm_num
  exponents := ![1 / 3, 1 / 3, 2 / 3, 2 / 3]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨6, by norm_num⟩

/-- Complete intersection `X_{4,2} ⊂ ℙ⁵` (`χ = -176, κ = 8, c₂ = 56, μ⁻¹ = 2¹⁰`). -/
noncomputable def X4_2 : HypergeometricCYModel where
  name := "X_{4,2}"
  eulerChar := -176
  kappa := 8
  c2 := 56
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 10
  muInv_pos := by norm_num
  exponents := ![1 / 4, 1 / 2, 1 / 2, 3 / 4]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨6, by norm_num⟩

/-- Complete intersection `X_{4,3} ⊂ ℙ(1,1,1,1,1,2)` (`χ = -156, κ = 6, c₂ = 48`). -/
noncomputable def X4_3 : HypergeometricCYModel where
  name := "X_{4,3}"
  eulerChar := -156
  kappa := 6
  c2 := 48
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 6 * 3 ^ 3
  muInv_pos := by norm_num
  exponents := ![1 / 4, 1 / 3, 2 / 3, 3 / 4]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨5, by norm_num⟩

/-- Complete intersection `X_{4,4} ⊂ ℙ(1,1,1,1,2,2)` (`χ = -144, κ = 4, c₂ = 40`). -/
noncomputable def X4_4 : HypergeometricCYModel where
  name := "X_{4,4}"
  eulerChar := -144
  kappa := 4
  c2 := 40
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 12
  muInv_pos := by norm_num
  exponents := ![1 / 4, 1 / 4, 3 / 4, 3 / 4]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨4, by norm_num⟩

/-- Complete intersection `X_{6,2} ⊂ ℙ(1,1,1,1,1,3)` (`χ = -256, κ = 4, c₂ = 52`). -/
noncomputable def X6_2 : HypergeometricCYModel where
  name := "X_{6,2}"
  eulerChar := -256
  kappa := 4
  c2 := 52
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 8 * 3 ^ 3
  muInv_pos := by norm_num
  exponents := ![1 / 6, 1 / 2, 1 / 2, 5 / 6]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨5, by norm_num⟩

/-- Complete intersection `X_{6,4} ⊂ ℙ(1,1,1,2,2,3)` (`χ = -156, κ = 2, c₂ = 32`). -/
noncomputable def X6_4 : HypergeometricCYModel where
  name := "X_{6,4}"
  eulerChar := -156
  kappa := 2
  c2 := 32
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 10 * 3 ^ 3
  muInv_pos := by norm_num
  exponents := ![1 / 6, 1 / 4, 3 / 4, 5 / 6]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨3, by norm_num⟩

/-- Complete intersection `X_{6,6} ⊂ ℙ(1,1,2,2,3,3)` (`χ = -120, κ = 1, c₂ = 22`). -/
noncomputable def X6_6 : HypergeometricCYModel where
  name := "X_{6,6}"
  eulerChar := -120
  kappa := 1
  c2 := 22
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 8 * 3 ^ 6
  muInv_pos := by norm_num
  exponents := ![1 / 6, 1 / 6, 5 / 6, 5 / 6]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨2, by norm_num⟩

/-- Complete intersection `X_{3,2,2} ⊂ ℙ⁶` (`χ = -144, κ = 12, c₂ = 60`). -/
noncomputable def X3_2_2 : HypergeometricCYModel where
  name := "X_{3,2,2}"
  eulerChar := -144
  kappa := 12
  c2 := 60
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 4 * 3 ^ 3
  muInv_pos := by norm_num
  exponents := ![1 / 3, 1 / 2, 1 / 2, 2 / 3]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨7, by norm_num⟩

/-- Complete intersection `X_{2,2,2,2} ⊂ ℙ⁷` (`χ = -128, κ = 16, c₂ = 64`). -/
noncomputable def X2_2_2_2 : HypergeometricCYModel where
  name := "X_{2,2,2,2}"
  eulerChar := -128
  kappa := 16
  c2 := 64
  kappa_pos := by norm_num
  c2_pos := by norm_num
  muInv := 2 ^ 8
  muInv_pos := by norm_num
  exponents := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  exponents_symm := by constructor <;> norm_num
  wallIntersection := by exact isWall_of_twelve_dvd ⟨8, by norm_num⟩

/-! ### 2. Symplectic Matrices and Period Transition Matrices -/

/-- Standard block symplectic form `Σ = [[0, I₂], [-I₂, 0]]`. -/
def sigmaStd (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => -1
    | 3, 1 => -1
    | _, _ => 0

/-- Definitional unfolding of `sigmaStd`. -/
theorem sigmaStd_def (R : Type*) [Ring R] :
    sigmaStd R = Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
      | 0, 2 => 1
      | 1, 3 => 1
      | 2, 0 => -1
      | 3, 1 => -1
      | _, _ => 0 := rfl

/-- Permutation matrix swapping basis indices `2 ↔ 3`, conjugating `sigmaStd` to
`AlgebraicGeometry.cySymplecticMatrix` via `(sigmaPerm R)ᵀ * sigmaStd R * sigmaPerm R`. -/
def sigmaPerm (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 3 => 1
    | 3, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `sigmaPerm`. -/
theorem sigmaPerm_def (R : Type*) [Ring R] :
    sigmaPerm R = Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 3 => 1
      | 3, 2 => 1
      | _, _ => 0 := rfl

/-- Large-volume Gamma-class transition matrix `T^{LV}` sending Frobenius MUM periods `ϖ^{LV}`
to integral periods `(F₀, F₁, X⁰, X¹)`. -/
noncomputable def largeVolumeTransMatrix (M : HypergeometricCYModel) (zeta3 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  twoPiI ^ 3 • Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 0 => -zeta3 * (M.eulerChar : ℂ) / twoPiI ^ 3
    | 0, 1 => -(M.c2 : ℂ) / (24 * twoPiI)
    | 0, 3 => -(M.kappa : ℂ) / twoPiI ^ 3
    | 1, 0 => -(M.c2 : ℂ) / 24
    | 1, 1 => -(M.sigma : ℂ) / twoPiI
    | 1, 2 => (M.kappa : ℂ) / twoPiI ^ 2
    | 2, 0 => 1
    | 3, 1 => 1 / twoPiI
    | _, _ => 0

/-- Definitional unfolding of `largeVolumeTransMatrix`. -/
theorem largeVolumeTransMatrix_def (M : HypergeometricCYModel) (zeta3 : ℂ) :
    largeVolumeTransMatrix M zeta3 =
      let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
      twoPiI ^ 3 • Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => -zeta3 * (M.eulerChar : ℂ) / twoPiI ^ 3
        | 0, 1 => -(M.c2 : ℂ) / (24 * twoPiI)
        | 0, 3 => -(M.kappa : ℂ) / twoPiI ^ 3
        | 1, 0 => -(M.c2 : ℂ) / 24
        | 1, 1 => -(M.sigma : ℂ) / twoPiI
        | 1, 2 => (M.kappa : ℂ) / twoPiI ^ 2
        | 2, 0 => 1
        | 3, 1 => 1 / twoPiI
        | _, _ => 0 := rfl

/-- Conifold transition matrix `T^{(c)}` mapping canonical conifold periods `ϖ^{(c)}` to integral
periods `(F₀, F₁, X⁰, X¹)`. -/
noncomputable def conifoldTransMatrix (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let sk : ℂ := Real.sqrt (M.kappa : ℝ)
  let s : ℂ := (M.sigma : ℂ)
  Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
    | 0, 1 => twoPiI ^ 2 * sk
    | 1, 0 => s * wPlus - Complex.I * wMinus
    | 1, 1 => s * aPlus - Complex.I * aMinus
    | 1, 2 => -s * ePlus + Complex.I * eMinus
    | 2, 0 => -Complex.I * b
    | 2, 1 => Complex.I * c
    | 2, 2 => -Complex.I * d
    | 2, 3 => -twoPiI * sk
    | 3, 0 => wPlus
    | 3, 1 => aPlus
    | 3, 2 => -ePlus
    | _, _ => 0

/-- Definitional unfolding of `conifoldTransMatrix`. -/
theorem conifoldTransMatrix_def (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) :
    conifoldTransMatrix M aPlus aMinus b c d ePlus eMinus wPlus wMinus =
      let twoPiI : ℂ := 2 * (Real.pi : ℂ) * Complex.I
      let sk : ℂ := Real.sqrt (M.kappa : ℝ)
      let s : ℂ := (M.sigma : ℂ)
      Matrix.of fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 1 => twoPiI ^ 2 * sk
        | 1, 0 => s * wPlus - Complex.I * wMinus
        | 1, 1 => s * aPlus - Complex.I * aMinus
        | 1, 2 => -s * ePlus + Complex.I * eMinus
        | 2, 0 => -Complex.I * b
        | 2, 1 => Complex.I * c
        | 2, 2 => -Complex.I * d
        | 2, 3 => -twoPiI * sk
        | 3, 0 => wPlus
        | 3, 1 => aPlus
        | 3, 2 => -ePlus
        | _, _ => 0 := rfl

/-! ### 3. Castelnuovo Bound, 5D BPS Index, Shell Sums, and Genus-`g` Asymptotics -/

/-- Castelnuovo upper bound `g_max(d) = ⌊d² / (2κ) + d / 2 + 1⌋` on genus at degree `d`. -/
def castelnuovoMaxGenus (kappa d : ℕ) : ℕ :=
  (d * d + kappa * d) / (2 * kappa) + 1

/-- Definitional unfolding of `castelnuovoMaxGenus`. -/
theorem castelnuovoMaxGenus_def (kappa d : ℕ) :
    castelnuovoMaxGenus kappa d = (d * d + kappa * d) / (2 * kappa) + 1 := rfl

/-- Minimal PT $D_0$-brane charge `m_min(d) = -⌊d² / (2κ) + d / 2⌋ = 1 - g_max(d)`. -/
def ptMinD0Charge (kappa d : ℕ) : ℤ :=
  -(((d * d + kappa * d) / (2 * kappa) : ℕ) : ℤ)

/-- Definitional unfolding of `ptMinD0Charge`. -/
theorem ptMinD0Charge_def (kappa d : ℕ) :
    ptMinD0Charge kappa d = -(((d * d + kappa * d) / (2 * kappa) : ℕ) : ℤ) := rfl

/-- Exact identity `-m_min(d) + 1 = g_max(d)`. -/
@[simp]
theorem neg_ptMinD0Charge_add_one (kappa d : ℕ) :
    -ptMinD0Charge kappa d + 1 = (castelnuovoMaxGenus kappa d : ℤ) := by
  simp [ptMinD0Charge_def, castelnuovoMaxGenus_def]

/-- Shell binomial convolution
`S_ℓ(d, m) = ∑_{g = |m| + ℓ}^{g_max(d)} C(2(g - ℓ), g - ℓ - m) GV_d^g`
(summing over integers `g ≥ 0` with `g ≥ |m| + ℓ` and `g ≤ g_max d`). -/
def ptShellSum (l : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) : ℤ :=
  ∑ g ∈ Finset.range (gmax d + 1),
    if (Int.natAbs m : ℤ) + l ≤ (g : ℤ) then
      gv d g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - l)))
        (Int.toNat ((g : ℤ) - l - m)) : ℤ)
    else 0

/-- Definitional unfolding of `ptShellSum`. -/
theorem ptShellSum_def (l : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    ptShellSum l gmax gv d m =
      ∑ g ∈ Finset.range (gmax d + 1),
        if (Int.natAbs m : ℤ) + l ≤ (g : ℤ) then
          gv d g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - l)))
            (Int.toNat ((g : ℤ) - l - m)) : ℤ)
        else 0 := rfl

/-- 5D BPS index `Ω_{5D}(d, m) = ∑_{g = |m| - 1}^{g_max(d)} binom(2g + 2, g - m + 1) GV_d^{(g)}`. -/
def omega5D (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) : ℤ :=
  ptShellSum (-1) gmax gv d m

/-- Definitional unfolding of `omega5D`. -/
theorem omega5D_def (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    omega5D gmax gv d m = ptShellSum (-1) gmax gv d m := rfl

/-- Fixed total-spin 5D BPS index `Ω̃_{5D}(d, m) = Ω_{5D}(d, m) - Ω_{5D}(d, m + 2)`. -/
def tildeOmega5D (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) : ℤ :=
  omega5D gmax gv d m - omega5D gmax gv d (m + 2)

/-- Definitional unfolding of `tildeOmega5D`. -/
theorem tildeOmega5D_def (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    tildeOmega5D gmax gv d m = omega5D gmax gv d m - omega5D gmax gv d (m + 2) := rfl

/-- Repaired large-degree fixed-genus prefactor
`a_g = |(2g - 1) B_{2g}| / (2g)! * (𝒱 / (2π))^{2g - 2}` (fixing `\eqref{aggrowth}` at `g = 0`). -/
noncomputable def gvAsympCoeff (V : ℝ) (g : ℕ) : ℝ :=
  |((2 * (g : ℤ) - 1 : ℤ) : ℝ) * (bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ) *
    (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2)

/-- Definitional unfolding of `gvAsympCoeff`. -/
theorem gvAsympCoeff_def (V : ℝ) (g : ℕ) :
    gvAsympCoeff V g =
      |((2 * (g : ℤ) - 1 : ℤ) : ℝ) * (bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ) *
        (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2) := rfl

/-- Unrepaired literal formula `(2g - 1) |B_{2g}| / (2g)! * (𝒱 / (2π))^{2g - 2}` from
`\eqref{aggrowth}`, used solely to exhibit the `g = 0` sign error in
`README.md#formalization-notes`. -/
noncomputable def gvAsympCoeffUnrepaired (V : ℝ) (g : ℕ) : ℝ :=
  ((2 * (g : ℤ) - 1 : ℤ) : ℝ) * |(bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ) *
    (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2)

/-- Definitional unfolding of `gvAsympCoeffUnrepaired`. -/
theorem gvAsympCoeffUnrepaired_def (V : ℝ) (g : ℕ) :
    gvAsympCoeffUnrepaired V g =
      ((2 * (g : ℤ) - 1 : ℤ) : ℝ) * |(bernoulli (2 * g) : ℝ)| / ((2 * g).factorial : ℝ) *
        (V / (2 * Real.pi)) ^ (2 * (g : ℤ) - 2) := rfl

/-- Leading genus-`g` asymptotics `ν_d^{(g)} = a_g d^{2g - 3} (log d)^{2g - 2} exp(2π 𝒱 d)`. -/
noncomputable def gvLeadingAsymp (V : ℝ) (g d : ℕ) : ℝ :=
  gvAsympCoeff V g * (d : ℝ) ^ (2 * (g : ℤ) - 3) * (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2) *
    Real.exp (2 * Real.pi * V * (d : ℝ))

/-- Definitional unfolding of `gvLeadingAsymp`. -/
theorem gvLeadingAsymp_def (V : ℝ) (g d : ℕ) :
    gvLeadingAsymp V g d =
      gvAsympCoeff V g * (d : ℝ) ^ (2 * (g : ℤ) - 3) * (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2) *
        Real.exp (2 * Real.pi * V * (d : ℝ)) := rfl

/-- Higher-genus constant-map polynomial free energy `ℱ^{(g)}_{pol}` (`g ≥ 2`) in
`\eqref{Fgpol}`. -/
noncomputable def polyFreeEnergy (chi : ℤ) (g : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (g + 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ (3 * (g : ℤ) - 3) *
    (bernoulli (2 * g) : ℂ) * (bernoulli (2 * g - 2) : ℂ) /
    ((2 * (g : ℂ)) * (2 * (g : ℂ) - 2) * ((2 * g - 2).factorial : ℂ))) * ((chi : ℂ) / 2)

/-- Definitional unfolding of `polyFreeEnergy`. -/
theorem polyFreeEnergy_def (chi : ℤ) (g : ℕ) :
    polyFreeEnergy chi g =
      ((-1 : ℂ) ^ (g + 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ (3 * (g : ℤ) - 3) *
        (bernoulli (2 * g) : ℂ) * (bernoulli (2 * g - 2) : ℂ) /
        ((2 * (g : ℂ)) * (2 * (g : ℂ) - 2) * ((2 * g - 2).factorial : ℂ))) * ((chi : ℂ) / 2) :=
  rfl

/-! ### 4. Supergravity Black Holes, Black Rings, and Phase Transition Kink -/

/-- Graviphoton charge scale `w = (2 / (9κ))^{1/3}`. -/
noncomputable def bmpvScaleW (kappa : ℝ) : ℝ :=
  (2 / (9 * kappa)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `bmpvScaleW`. -/
theorem bmpvScaleW_def (kappa : ℝ) :
    bmpvScaleW kappa = (2 / (9 * kappa)) ^ (1 / 3 : ℝ) := rfl

/-- BMPV electric charge `Q = w d`. -/
noncomputable def bmpvChargeQ (kappa d : ℝ) : ℝ := bmpvScaleW kappa * d

/-- Definitional unfolding of `bmpvChargeQ`. -/
theorem bmpvChargeQ_def (kappa d : ℝ) : bmpvChargeQ kappa d = bmpvScaleW kappa * d := rfl

/-- BMPV angular momentum `J = m / 2`. -/
noncomputable def bmpvSpinJ (m : ℝ) : ℝ := m / 2

/-- Definitional unfolding of `bmpvSpinJ`. -/
theorem bmpvSpinJ_def (m : ℝ) : bmpvSpinJ m = m / 2 := rfl

/-- Dimensionless spin parameter `ω = J / Q^{3/2} = m / (2 (wd)^{3/2})`. -/
noncomputable def bmpvOmega (kappa d m : ℝ) : ℝ :=
  m / (2 * (bmpvChargeQ kappa d) ^ (3 / 2 : ℝ))

/-- Definitional unfolding of `bmpvOmega`. -/
theorem bmpvOmega_def (kappa d m : ℝ) :
    bmpvOmega kappa d m = m / (2 * (bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) := rfl

/-- Classical two-derivative BMPV entropy `S₀^{bh} = 2π √(Q³ - J²)`. -/
noncomputable def bmpvEntropy0 (kappa d m : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt ((bmpvChargeQ kappa d) ^ 3 - (bmpvSpinJ m) ^ 2)

/-- Definitional unfolding of `bmpvEntropy0`. -/
theorem bmpvEntropy0_def (kappa d m : ℝ) :
    bmpvEntropy0 kappa d m =
      2 * Real.pi * Real.sqrt ((bmpvChargeQ kappa d) ^ 3 - (bmpvSpinJ m) ^ 2) := rfl

/-- The four competing 5D supergravity four-derivative correction models `g(ω)` in
`\eqref{Sexpq}`. -/
inductive HigherDerivModel
  /-- Guica–Huang–Li–Strominger (2005): `g(ω) = 1 + ω² / 3`. -/
  | guicaHuangLiStrominger
  /-- Castro–Davis–Kraus–Larsen (2007): `g(ω) = (1 - ω²)⁻¹`. -/
  | castroDavisKrausLarsen
  /-- de Wit–Katmadas (2009): `g(ω) = 1`. -/
  | deWitKatmadas
  /-- Cassani–Ruipérez–Turetta (2024): `g(ω) = (1 - 4 ω² / 3) / (1 - ω²)`. -/
  | cassaniRuiperezTuretta
  deriving DecidableEq, Repr

/-- Higher-derivative angular-momentum correction profile `g(ω)` for each model. -/
noncomputable def bmpvCorrectionG : HigherDerivModel → ℝ → ℝ
  | .guicaHuangLiStrominger, w => 1 + w ^ 2 / 3
  | .castroDavisKrausLarsen, w => (1 - w ^ 2)⁻¹
  | .deWitKatmadas, _ => 1
  | .cassaniRuiperezTuretta, w => (1 - (4 / 3 : ℝ) * w ^ 2) / (1 - w ^ 2)

/-- Unfolding of `bmpvCorrectionG` on `guicaHuangLiStrominger`. -/
@[simp]
theorem bmpvCorrectionG_guica (w : ℝ) :
    bmpvCorrectionG .guicaHuangLiStrominger w = 1 + w ^ 2 / 3 := rfl

/-- Unfolding of `bmpvCorrectionG` on `castroDavisKrausLarsen`. -/
@[simp]
theorem bmpvCorrectionG_castro (w : ℝ) :
    bmpvCorrectionG .castroDavisKrausLarsen w = (1 - w ^ 2)⁻¹ := rfl

/-- Unfolding of `bmpvCorrectionG` on `deWitKatmadas`. -/
@[simp]
theorem bmpvCorrectionG_deWit (w : ℝ) :
    bmpvCorrectionG .deWitKatmadas w = 1 := rfl

/-- Unfolding of `bmpvCorrectionG` on `cassaniRuiperezTuretta`. -/
@[simp]
theorem bmpvCorrectionG_cassani (w : ℝ) :
    bmpvCorrectionG .cassaniRuiperezTuretta w = (1 - (4 / 3 : ℝ) * w ^ 2) / (1 - w ^ 2) := rfl

/-- Linearized higher-derivative BMPV entropy `\eqref{Sexp}`. -/
noncomputable def bmpvEntropyLin (model : HigherDerivModel) (kappa c2 d m : ℝ) : ℝ :=
  let Q := bmpvChargeQ kappa d
  let w := bmpvScaleW kappa
  let om := bmpvOmega kappa d m
  2 * Real.pi * Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) *
    (1 + 3 * w * c2 / (16 * Q) * bmpvCorrectionG model om)

/-- Definitional unfolding of `bmpvEntropyLin`. -/
theorem bmpvEntropyLin_def (model : HigherDerivModel) (kappa c2 d m : ℝ) :
    bmpvEntropyLin model kappa c2 d m =
      let Q := bmpvChargeQ kappa d
      let w := bmpvScaleW kappa
      let om := bmpvOmega kappa d m
      2 * Real.pi * Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) *
        (1 + 3 * w * c2 / (16 * Q) * bmpvCorrectionG model om) := rfl

/-- Nonlinear higher-derivative BMPV entropy `\eqref{Sbhfull}` from Cassani–Ruipérez–Turetta. -/
noncomputable def bmpvEntropyNonlin (kappa c2 d m : ℝ) : ℝ :=
  let Q := bmpvChargeQ kappa d
  let w := bmpvScaleW kappa
  let om := bmpvOmega kappa d m
  2 * Real.pi * Q ^ (3 / 2 : ℝ) *
    Real.sqrt (1 + 3 * w * c2 / (8 * Q) - (1 + w * c2 / (2 * Q)) * om ^ 2)

/-- Definitional unfolding of `bmpvEntropyNonlin`. -/
theorem bmpvEntropyNonlin_def (kappa c2 d m : ℝ) :
    bmpvEntropyNonlin kappa c2 d m =
      let Q := bmpvChargeQ kappa d
      let w := bmpvScaleW kappa
      let om := bmpvOmega kappa d m
      2 * Real.pi * Q ^ (3 / 2 : ℝ) *
        Real.sqrt (1 + 3 * w * c2 / (8 * Q) - (1 + w * c2 / (2 * Q)) * om ^ 2) := rfl

/-- Spectral-flow invariant `q̂₀ = -n - d² / (2κ r) - r d / 2 + (κ r³ + c₂ r) / 24`
for a D4-D2-D0 black ring `\eqref{Sbr}`. -/
noncomputable def blackRingQHat0 (kappa c2 r d n : ℝ) : ℝ :=
  -n - d ^ 2 / (2 * kappa * r) - r * d / 2 + (kappa * r ^ 3 + c2 * r) / 24

/-- Definitional unfolding of `blackRingQHat0`. -/
theorem blackRingQHat0_def (kappa c2 r d n : ℝ) :
    blackRingQHat0 kappa c2 r d n =
      -n - d ^ 2 / (2 * kappa * r) - r * d / 2 + (kappa * r ^ 3 + c2 * r) / 24 := rfl

/-- Classical two-derivative black ring entropy `S₀^{br} = 2π √(-(κ r³ / 6) q̂₀)`. -/
noncomputable def blackRingEntropy0 (kappa c2 r d n : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (-(kappa * r ^ 3 / 6) * blackRingQHat0 kappa c2 r d n)

/-- Definitional unfolding of `blackRingEntropy0`. -/
theorem blackRingEntropy0_def (kappa c2 r d n : ℝ) :
    blackRingEntropy0 kappa c2 r d n =
      2 * Real.pi * Real.sqrt (-(kappa * r ^ 3 / 6) * blackRingQHat0 kappa c2 r d n) := rfl

/-- Four-derivative corrected black ring entropy `S^{br} = 2π √(-(κ r³ + c₂ r) / 6 · q̂₀)`. -/
noncomputable def blackRingEntropyC2 (kappa c2 r d n : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (-((kappa * r ^ 3 + c2 * r) / 6) * blackRingQHat0 kappa c2 r d n)

/-- Definitional unfolding of `blackRingEntropyC2`. -/
theorem blackRingEntropyC2_def (kappa c2 r d n : ℝ) :
    blackRingEntropyC2 kappa c2 r d n =
      2 * Real.pi * Real.sqrt (-((kappa * r ^ 3 + c2 * r) / 6) * blackRingQHat0 kappa c2 r d n) :=
  rfl

/-- Leading static 5D entropy coefficient `b₀ = 4π / (3 √(2κ))` (`\eqref{coeff-b}`). -/
noncomputable def staticB0 (kappa : ℝ) : ℝ :=
  4 * Real.pi / (3 * Real.sqrt (2 * kappa))

/-- Definitional unfolding of `staticB0`. -/
theorem staticB0_def (kappa : ℝ) : staticB0 kappa = 4 * Real.pi / (3 * Real.sqrt (2 * kappa)) :=
  rfl

/-- Subleading static 5D entropy coefficient `b₁ = π c₂ / (4 √(2κ))` (`\eqref{coeff-b}`). -/
noncomputable def staticB1 (kappa c2 : ℝ) : ℝ :=
  Real.pi * c2 / (4 * Real.sqrt (2 * kappa))

/-- Definitional unfolding of `staticB1`. -/
theorem staticB1_def (kappa c2 : ℝ) :
    staticB1 kappa c2 = Real.pi * c2 / (4 * Real.sqrt (2 * kappa)) := rfl

/-- Exact phase-transition kink angular momentum `m_kink(d)` solving
`S^{bh}(d, -m_kink) = S^{br}(1, d, -m_kink + 2)` (`\eqref{omkink}`). -/
noncomputable def kinkChargeExact (kappa c2 d : ℝ) : ℝ :=
  (Real.sqrt
      (8 * d ^ 3 / kappa - (3 - 4 * c2 / kappa) * d ^ 2 - 3 * (kappa + 3 / 2 * c2) * d +
        (kappa + c2) * ((5 * kappa - c2) / 4 - 12 + ((kappa + c2) / 8 - 6) * c2 / d)) +
    kappa + c2) / (3 * (1 + c2 / (2 * d)))

/-- Definitional unfolding of `kinkChargeExact`. -/
theorem kinkChargeExact_def (kappa c2 d : ℝ) :
    kinkChargeExact kappa c2 d =
      (Real.sqrt
          (8 * d ^ 3 / kappa - (3 - 4 * c2 / kappa) * d ^ 2 - 3 * (kappa + 3 / 2 * c2) * d +
            (kappa + c2) * ((5 * kappa - c2) / 4 - 12 + ((kappa + c2) / 8 - 6) * c2 / d)) +
        kappa + c2) / (3 * (1 + c2 / (2 * d))) := rfl

/-- Repaired large-`d` asymptotic expansion of `ω_kink(d)`:
`1 - (3κ + 4c₂)/(16 d) + √(κ/8)(κ + c₂)/d^{3/2}` (fixing `\eqref{omkink-app}`). -/
noncomputable def kinkOmegaApprox (kappa c2 d : ℝ) : ℝ :=
  1 - (3 * kappa + 4 * c2) / (16 * d) +
    Real.sqrt (kappa / 8) * (kappa + c2) / d ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `kinkOmegaApprox`. -/
theorem kinkOmegaApprox_def (kappa c2 d : ℝ) :
    kinkOmegaApprox kappa c2 d =
      1 - (3 * kappa + 4 * c2) / (16 * d) +
        Real.sqrt (kappa / 8) * (kappa + c2) / d ^ (3 / 2 : ℝ) := rfl

/-- Unrepaired asymptotic formula from `\eqref{omkink-app}` (`DTgrowthpap_v3.tex`, §3.3.3), used to
exhibit the `1/(8d)` vs `1/(16d)` discrepancy in `README.md#formalization-notes`. -/
noncomputable def kinkOmegaApproxUnrepaired (kappa c2 d : ℝ) : ℝ :=
  1 - (3 * kappa + 4 * c2) / (8 * d) +
    Real.sqrt (kappa / 8) * (kappa + c2) / d ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `kinkOmegaApproxUnrepaired`. -/
theorem kinkOmegaApproxUnrepaired_def (kappa c2 d : ℝ) :
    kinkOmegaApproxUnrepaired kappa c2 d =
      1 - (3 * kappa + 4 * c2) / (8 * d) +
        Real.sqrt (kappa / 8) * (kappa + c2) / d ^ (3 / 2 : ℝ) := rfl

/-! ### 5. Model Projection Lemmas and MacMahon Power Coefficients -/

/-- Topological Euler characteristic of `X5`. -/
@[simp] theorem X5_eulerChar : X5.eulerChar = -200 := rfl

/-- Triple self-intersection of `X5`. -/
@[simp] theorem X5_kappa : X5.kappa = 5 := rfl

/-- Second Chern number of `X5`. -/
@[simp] theorem X5_c2 : X5.c2 = 50 := rfl

/-- Inverse conifold discriminant of `X5`. -/
@[simp] theorem X5_muInv : X5.muInv = 5 ^ 5 := rfl

/-- Local Picard–Fuchs exponents of `X5`. -/
@[simp] theorem X5_exponents : X5.exponents = ![1 / 5, 2 / 5, 3 / 5, 4 / 5] := rfl

/-- Natural-number triple intersection `X5.kappaNat = 5`. -/
@[simp] theorem X5_kappaNat : X5.kappaNat = 5 := rfl

/-- Topological Euler characteristic of `X4_2`. -/
@[simp] theorem X4_2_eulerChar : X4_2.eulerChar = -176 := rfl

/-- Triple self-intersection of `X4_2`. -/
@[simp] theorem X4_2_kappa : X4_2.kappa = 8 := rfl

/-- Second Chern number of `X4_2`. -/
@[simp] theorem X4_2_c2 : X4_2.c2 = 56 := rfl

/-- Inverse conifold discriminant of `X4_2`. -/
@[simp] theorem X4_2_muInv : X4_2.muInv = 2 ^ 10 := rfl

/-- Natural-number triple intersection `X4_2.kappaNat = 8`. -/
@[simp] theorem X4_2_kappaNat : X4_2.kappaNat = 8 := rfl

/-- Taylor coefficient `ω_χ(n) = [q^n] M(q)^χ` of the `χ`-th power of the MacMahon series
(`\eqref{3683}`). -/
noncomputable def macMahonPowerCoeff (chi : ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (((PowerSeries.macMahonUnit ℤ) ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

/-- Definitional unfolding of `macMahonPowerCoeff`. -/
theorem macMahonPowerCoeff_def (chi : ℤ) (n : ℕ) :
    macMahonPowerCoeff chi n =
      PowerSeries.coeff n
        (((PowerSeries.macMahonUnit ℤ) ^ chi : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := rfl

/-- Base-change identity `(macMahonPowerCoeff chi n : A) = [X^n] (macMahonUnit A ^ chi)` over any
commutative ring `A`. -/
theorem macMahonPowerCoeff_eq_coeff_zpow (A : Type*) [CommRing A] (chi : ℤ) (n : ℕ) :
    (macMahonPowerCoeff chi n : A) =
      PowerSeries.coeff n
        (((PowerSeries.macMahonUnit A) ^ chi : (PowerSeries A)ˣ) : PowerSeries A) := by
  rw [macMahonPowerCoeff_def]
  change (Int.castRingHom A) _ = _
  rw [← PowerSeries.coeff_map (Int.castRingHom A)]
  congr 1
  let uMap : (PowerSeries ℤ)ˣ →* (PowerSeries A)ˣ :=
    Units.map (PowerSeries.map (Int.castRingHom A) : PowerSeries ℤ →* PowerSeries A)
  have hu : uMap ((PowerSeries.macMahonUnit ℤ) ^ chi) =
      (PowerSeries.macMahonUnit A) ^ chi := by
    rw [map_zpow]
    exact congrArg (· ^ chi) (PowerSeries.map_macMahonUnit (Int.castRingHom A))
  exact congrArg Units.val hu

/-- Zeroth MacMahon power coefficient `ω_χ(0) = 1` for every `χ : ℤ`. -/
@[simp]
theorem macMahonPowerCoeff_zero (chi : ℤ) : macMahonPowerCoeff chi 0 = 1 := by
  rw [macMahonPowerCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]
  let cMap : (PowerSeries ℤ)ˣ →* ℤˣ :=
    Units.map (PowerSeries.constantCoeff : PowerSeries ℤ →+* ℤ).toMonoidHom
  have hc1 : cMap (PowerSeries.macMahonUnit ℤ) = 1 := by
    ext
    simp [cMap]
  have hcz : cMap ((PowerSeries.macMahonUnit ℤ) ^ chi) = 1 := by
    rw [map_zpow, hc1, one_zpow]
  exact congrArg Units.val hcz

/-- At `χ = 0`, `ω_0(n)` is `1` for `n = 0` and `0` otherwise. -/
@[simp]
theorem macMahonPowerCoeff_zero_chi (n : ℕ) :
    macMahonPowerCoeff 0 n = if n = 0 then 1 else 0 := by
  rw [macMahonPowerCoeff_def, zpow_zero, Units.val_one, PowerSeries.coeff_one]

/-- At `χ = 1`, `ω_1(n)` is the `n`-th coefficient of `PowerSeries.macMahonSeries ℤ`. -/
theorem macMahonPowerCoeff_one_eq (n : ℕ) :
    macMahonPowerCoeff 1 n = PowerSeries.coeff n (PowerSeries.macMahonSeries ℤ) := by
  rw [macMahonPowerCoeff_def, zpow_one, PowerSeries.val_macMahonUnit]

/-- At `χ = -1`, `ω_{-1}(n)` is the `n`-th coefficient of `(PowerSeries.macMahonUnit ℤ)⁻¹`. -/
theorem macMahonPowerCoeff_neg_one_eq (n : ℕ) :
    macMahonPowerCoeff (-1) n =
      PowerSeries.coeff n
        (((PowerSeries.macMahonUnit ℤ)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [macMahonPowerCoeff_def, zpow_neg_one]

/-- Multiplicative convolution `ω_{χ₁ + χ₂}(n) = ∑_{p + q = n} ω_{χ₁}(p) ω_{χ₂}(q)`. -/
theorem macMahonPowerCoeff_add (chi1 chi2 : ℤ) (n : ℕ) :
    macMahonPowerCoeff (chi1 + chi2) n =
      ∑ p ∈ Finset.antidiagonal n, macMahonPowerCoeff chi1 p.1 * macMahonPowerCoeff chi2 p.2 := by
  rw [macMahonPowerCoeff_def, zpow_add, Units.val_mul, PowerSeries.coeff_mul]
  rfl

/-- Concrete value `ω_1(1) = 1`. -/
@[simp]
theorem macMahonPowerCoeff_one_one : macMahonPowerCoeff 1 1 = 1 := by
  rw [macMahonPowerCoeff_one_eq, PowerSeries.coeff_one_macMahonSeries]

/-- Concrete sign-change witness `ω_{-1}(1) = -1`. -/
@[simp]
theorem macMahonPowerCoeff_neg_one_one : macMahonPowerCoeff (-1) 1 = -1 := by
  have h := macMahonPowerCoeff_add 1 (-1) 1
  rw [add_neg_cancel, macMahonPowerCoeff_zero_chi, ite_eq_right one_ne_zero] at h
  have had : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [had, Finset.sum_pair (by decide)] at h
  simp only [macMahonPowerCoeff_zero, macMahonPowerCoeff_one_one, one_mul, mul_one] at h
  omega

end Papers.arxiv_2605_19552
