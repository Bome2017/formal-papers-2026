module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Foundations, Spin Operators, and Heisenberg Model Definitions

This module defines the lattice quantum Heisenberg ferromagnet (for arbitrary dimension `d ≥ 1`,
box length `L ≥ 1`, and spin `S = twoS / 2`) and the wave-packet objects of Section 1 of
`arXiv:2610.17883v1`. Basic commutation relations, ground-state degeneracy, dispersion, and
two-spin-wave bounds live in `Papers.arxiv_2610_17883.Basic`.

## Main declarations

- `Papers.arxiv_2610_17883.Site`, `SiteSpinSpace`, `SpinChainSpace`, `spinChainTensorEquiv`:
  lattice $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$, single-site $\mathbb{C}^{2S+1}$, many-body
  Hilbert space $\mathcal{H}_\Lambda$, and canonical tensor-product equivalence
  (`\eqref{main_hilbert_space}`).
- `Papers.arxiv_2610_17883.siteSpinPlusMatrix`, `siteSpinMinusMatrix`, `siteSpinThreeMatrix`,
  `siteSpinOneMatrix`, `siteSpinTwoMatrix`: single-site spin matrices (`\eqref{CCR}`,
  `\eqref{SpmonSm}`).
- `Papers.arxiv_2610_17883.spinSiteOp`, `spinPlusAt`, `spinMinusAt`, `spinThreeAt`,
  `spinOneAt`, `spinTwoAt`, `totalSpinPlus`: site-local operators on $\mathcal{H}_\Lambda$.
- `Papers.arxiv_2610_17883.latticeGraph`, `heisenbergBondOp`, `heisenbergBondPMOp`,
  `heisenbergHam`, `heisenbergHamPM`: nearest-neighbor graph and Heisenberg Hamiltonian
  (`\eqref{def:heisenberg_ham}`, `\eqref{def:heisenberg_ham_pm}`).
- `Papers.arxiv_2610_17883.vacuumState`, `magnonDispersion`, `spinWaveOp`, `relMomentaSet`,
  `twoMagnonBasisState`, `freePairEnergy`, `wavePacketInit`, `wavePacketExact`,
  `wavePacketFree`, `wavePacketGamma`, `wavePacketTildeEPrime`, `WavePacketAssumptions`:
  ferromagnetic vacuum, dispersion, and $d=1, S=1/2$ wave-packet definitions.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 1.2 (`\eqref{main_hilbert_space}`–`\eqref{eq:2spinwaveenergy}`) and
  Section 1.3 (`\eqref{eq:initialtwomagnon}`–`\eqref{c_assumption_1}`).

## Formalization Notes

None for the definitions in this file.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-! ### 1. Lattice Geometry and Hilbert Space -/

section LatticeHilbert

/-- A lattice site in the `d`-dimensional periodic box `Λ = {0, ..., L - 1}^d ≃ (ZMod L)^d`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Single-site spin-`S` Hilbert space `ℂ^{2S + 1}` where `S = twoS / 2`. -/
abbrev SiteSpinSpace (twoS : ℕ) : Type := EuclideanSpace ℂ (Fin (twoS + 1))

/-- Basis vector `|S, m⟩` indexed by `a : Fin (twoS + 1)` representing `m = a - twoS / 2`. -/
noncomputable def siteKet (twoS : ℕ) (a : Fin (twoS + 1)) : SiteSpinSpace twoS :=
  EuclideanSpace.single a 1

theorem siteKet_def (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteKet twoS a = EuclideanSpace.single a 1 := by
  rfl

@[simp, grind =]
theorem siteKet_apply (twoS : ℕ) (a b : Fin (twoS + 1)) :
    (siteKet twoS a).ofLp b = if b = a then 1 else 0 := by
  simp [siteKet_def]

/-- Half-integer spin value `S = (twoS : ℝ) / 2`. -/
noncomputable def spinVal (twoS : ℕ) : ℝ := (twoS : ℝ) / 2

theorem spinVal_def (twoS : ℕ) : spinVal twoS = (twoS : ℝ) / 2 := by rfl

/-- Magnetic quantum number `m = (a : ℝ) - (twoS : ℝ) / 2` in `{-S, -S+1, ..., S}`. -/
noncomputable def spinMag (twoS : ℕ) (a : Fin (twoS + 1)) : ℝ :=
  (a : ℝ) - (twoS : ℝ) / 2

theorem spinMag_def (twoS : ℕ) (a : Fin (twoS + 1)) :
    spinMag twoS a = (a : ℝ) - (twoS : ℝ) / 2 := by rfl

@[simp]
theorem spinMag_zero (twoS : ℕ) : spinMag twoS 0 = -spinVal twoS := by
  simp [spinMag_def, spinVal_def]

/-- Many-body Hilbert space `ℋ_Λ = ℓ²((Site d L → Fin (twoS + 1)), ℂ)`. -/
abbrev SpinChainSpace (d L twoS : ℕ) : Type :=
  EuclideanSpace ℂ (Site d L → Fin (twoS + 1))

/-- Configuration basis ket `|σ⟩ ∈ ℋ_Λ`. -/
noncomputable def configKet {d L twoS : ℕ} [NeZero L] (σ : Site d L → Fin (twoS + 1)) :
    SpinChainSpace d L twoS :=
  EuclideanSpace.single σ 1

theorem configKet_def {d L twoS : ℕ} [NeZero L] (σ : Site d L → Fin (twoS + 1)) :
    configKet σ = EuclideanSpace.single σ 1 := by
  rfl

@[simp, grind =]
theorem configKet_apply {d L twoS : ℕ} [NeZero L] (σ τ : Site d L → Fin (twoS + 1)) :
    (configKet σ).ofLp τ = if τ = σ then 1 else 0 := by
  simp [configKet_def]

theorem inner_configKet_left {d L twoS : ℕ} [NeZero L]
    (σ : Site d L → Fin (twoS + 1)) (ψ : SpinChainSpace d L twoS) :
    ⟪configKet σ, ψ⟫_ℂ = ψ.ofLp σ := by
  rw [configKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem inner_configKet_right {d L twoS : ℕ} [NeZero L]
    (ψ : SpinChainSpace d L twoS) (σ : Site d L → Fin (twoS + 1)) :
    ⟪ψ, configKet σ⟫_ℂ = starRingEnd ℂ (ψ.ofLp σ) := by
  rw [configKet_def, EuclideanSpace.inner_single_right, one_mul]

/-- Canonical linear equivalence identifying `⨂_{x ∈ Λ} ℂ^{2S+1}` with `SpinChainSpace d L twoS`,
establishing `\eqref{main_hilbert_space}` on Mathlib's `PiTensorProduct`. -/
noncomputable def spinChainTensorEquiv (d L twoS : ℕ) [NeZero L] :
    PiTensorProduct ℂ (fun _ : Site d L ↦ SiteSpinSpace twoS) ≃ₗ[ℂ] SpinChainSpace d L twoS :=
  ((Basis.piTensorProduct (fun _ : Site d L ↦
    (EuclideanSpace.basisFun (Fin (twoS + 1)) ℂ).toBasis)).repr.trans
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Site d L → Fin (twoS + 1)))).trans
    (WithLp.linearEquiv 2 ℂ ((Site d L → Fin (twoS + 1)) → ℂ)).symm

theorem spinChainTensorEquiv_tprod_siteKet (d L twoS : ℕ) [NeZero L]
    (σ : Site d L → Fin (twoS + 1)) :
    spinChainTensorEquiv d L twoS (⨂ₜ[ℂ] x : Site d L, siteKet twoS (σ x)) = configKet σ := by
  classical
  ext τ
  change ((Basis.piTensorProduct (fun _ : Site d L ↦
    (EuclideanSpace.basisFun (Fin (twoS + 1)) ℂ).toBasis)).repr
    (⨂ₜ[ℂ] x : Site d L, siteKet twoS (σ x))) τ = (configKet σ).ofLp τ
  rw [Basis.piTensorProduct_repr_tprod_apply]
  have hsingle (x : Site d L) :
      ((EuclideanSpace.basisFun (Fin (twoS + 1)) ℂ).toBasis.repr (siteKet twoS (σ x))) (τ x) =
        if τ x = σ x then (1 : ℂ) else 0 := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, siteKet_apply]
  simp_rw [hsingle, Finset.prod_boole, configKet_apply, Finset.mem_univ, forall_true_left]
  by_cases h : τ = σ
  · subst h; simp
  · have h' : ¬ ∀ x, τ x = σ x := fun hall ↦ h (funext hall)
    simp [h, h']

end LatticeHilbert

/-! ### 2. Single-Site Spin Matrices and Operators -/

section SingleSiteSpin

/-- Raising matrix entry `√((twoS - a) * (a + 1))` from `a` to `a + 1`. -/
noncomputable def siteSpinPlusMatrix (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  Matrix.of fun b a ↦
    if b.1 = a.1 + 1 then (Real.sqrt (((twoS - a.1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ)) : ℂ) else 0

theorem siteSpinPlusMatrix_def (twoS : ℕ) :
    siteSpinPlusMatrix twoS = Matrix.of fun b a ↦
      if b.1 = a.1 + 1 then
        (Real.sqrt (((twoS - a.1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ)) : ℂ)
      else 0 := by rfl

@[simp, grind =]
theorem siteSpinPlusMatrix_apply (twoS : ℕ) (b a : Fin (twoS + 1)) :
    siteSpinPlusMatrix twoS b a =
      if b.1 = a.1 + 1 then
        (Real.sqrt (((twoS - a.1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ)) : ℂ)
      else 0 := by rfl

/-- Lowering matrix `S^- = (S^+)ᴴ`. -/
noncomputable def siteSpinMinusMatrix (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  (siteSpinPlusMatrix twoS)ᴴ

theorem siteSpinMinusMatrix_def (twoS : ℕ) :
    siteSpinMinusMatrix twoS = (siteSpinPlusMatrix twoS)ᴴ := by rfl

@[simp, grind =]
theorem siteSpinMinusMatrix_apply (twoS : ℕ) (b a : Fin (twoS + 1)) :
    siteSpinMinusMatrix twoS b a =
      if a.1 = b.1 + 1 then
        (Real.sqrt (((twoS - b.1 : ℕ) : ℝ) * ((b.1 + 1 : ℕ) : ℝ)) : ℂ)
      else 0 := by
  rw [siteSpinMinusMatrix_def, Matrix.conjTranspose_apply, siteSpinPlusMatrix_apply]
  split_ifs <;> simp

/-- `S^3` diagonal matrix with entries `m = a - twoS / 2`. -/
noncomputable def siteSpinThreeMatrix (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  Matrix.diagonal fun a ↦ (spinMag twoS a : ℂ)

theorem siteSpinThreeMatrix_def (twoS : ℕ) :
    siteSpinThreeMatrix twoS = Matrix.diagonal fun a ↦ (spinMag twoS a : ℂ) := by rfl

@[simp, grind =]
theorem siteSpinThreeMatrix_apply (twoS : ℕ) (b a : Fin (twoS + 1)) :
    siteSpinThreeMatrix twoS b a = if b = a then (spinMag twoS a : ℂ) else 0 := by
  rw [siteSpinThreeMatrix_def, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- `S^1 = (S^+ + S^-) / 2`. -/
noncomputable def siteSpinOneMatrix (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  ((2 : ℂ)⁻¹) • (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS)

theorem siteSpinOneMatrix_def (twoS : ℕ) :
    siteSpinOneMatrix twoS =
      ((2 : ℂ)⁻¹) • (siteSpinPlusMatrix twoS + siteSpinMinusMatrix twoS) := by
  rfl

/-- `S^2 = (S^+ - S^-) / (2i)`. -/
noncomputable def siteSpinTwoMatrix (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  ((2 * Complex.I)⁻¹) • (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS)

theorem siteSpinTwoMatrix_def (twoS : ℕ) :
    siteSpinTwoMatrix twoS =
      ((2 * Complex.I)⁻¹) • (siteSpinPlusMatrix twoS - siteSpinMinusMatrix twoS) := by
  rfl

theorem siteSpinPlusMatrix_eq_one_add_I_two (twoS : ℕ) :
    siteSpinPlusMatrix twoS = siteSpinOneMatrix twoS + Complex.I • siteSpinTwoMatrix twoS := by
  ext b a
  simp only [siteSpinOneMatrix_def, siteSpinTwoMatrix_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hi]
  ring

theorem siteSpinMinusMatrix_eq_one_sub_I_two (twoS : ℕ) :
    siteSpinMinusMatrix twoS = siteSpinOneMatrix twoS - Complex.I • siteSpinTwoMatrix twoS := by
  ext b a
  simp only [siteSpinOneMatrix_def, siteSpinTwoMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hi]
  ring

theorem siteSpinOneMatrix_isHermitian (twoS : ℕ) : (siteSpinOneMatrix twoS).IsHermitian := by
  rw [Matrix.IsHermitian, siteSpinOneMatrix_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, siteSpinMinusMatrix_def, Matrix.conjTranspose_conjTranspose]
  ext b a
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_inv₀, Complex.star_def,
    map_ofNat]
  rw [add_comm]

theorem siteSpinTwoMatrix_isHermitian (twoS : ℕ) : (siteSpinTwoMatrix twoS).IsHermitian := by
  rw [Matrix.IsHermitian, siteSpinTwoMatrix_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, siteSpinMinusMatrix_def, Matrix.conjTranspose_conjTranspose]
  ext b a
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_inv₀, Complex.star_def,
    map_mul, map_ofNat, Complex.conj_I]
  ring

theorem siteSpinThreeMatrix_isHermitian (twoS : ℕ) : (siteSpinThreeMatrix twoS).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext b a
  simp only [Matrix.conjTranspose_apply, siteSpinThreeMatrix_apply]
  by_cases h : b = a
  · subst h; simp
  · have h' : a ≠ b := fun hba ↦ h hba.symm
    simp [h, h']

/-- Single-site operator `S^3` on `SiteSpinSpace twoS` with `S^3 |S, m⟩ = m |S, m⟩`. -/
noncomputable def siteSpinThreeOp (twoS : ℕ) : SiteSpinSpace twoS →L[ℂ] SiteSpinSpace twoS :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (twoS + 1)) (siteSpinThreeMatrix twoS)

/-- Single-site operator `S^+` on `SiteSpinSpace twoS`. -/
noncomputable def siteSpinPlusOp (twoS : ℕ) : SiteSpinSpace twoS →L[ℂ] SiteSpinSpace twoS :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (twoS + 1)) (siteSpinPlusMatrix twoS)

/-- Single-site operator `S^-` on `SiteSpinSpace twoS`. -/
noncomputable def siteSpinMinusOp (twoS : ℕ) : SiteSpinSpace twoS →L[ℂ] SiteSpinSpace twoS :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (twoS + 1)) (siteSpinMinusMatrix twoS)

theorem siteSpinThreeOp_siteKet (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteSpinThreeOp twoS (siteKet twoS a) = (spinMag twoS a : ℂ) • siteKet twoS a := by
  ext b
  rw [siteSpinThreeOp, Matrix.toEuclideanCLM_apply_apply]
  simp only [siteSpinThreeMatrix_apply, siteKet_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]

theorem siteSpinPlusOp_siteKet (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteSpinPlusOp twoS (siteKet twoS a) =
      if h : a.1 < twoS then
        (Real.sqrt (((twoS - a.1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ)) : ℂ) •
          siteKet twoS ⟨a.1 + 1, by omega⟩
      else 0 := by
  ext b
  rw [siteSpinPlusOp, Matrix.toEuclideanCLM_apply_apply]
  simp only [siteSpinPlusMatrix_apply, siteKet_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hlt : a.1 < twoS
  · simp only [hlt, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, siteKet_apply]
    by_cases hba : b.1 = a.1 + 1
    · have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hba
      simp [hb]
    · have hb : b ≠ ⟨a.1 + 1, by omega⟩ := fun h ↦ hba (congrArg Fin.val h)
      simp [hba, hb]
  · have hzero : b.1 ≠ a.1 + 1 := by omega
    simp [hlt, hzero]

theorem siteSpinMinusOp_siteKet (twoS : ℕ) (a : Fin (twoS + 1)) :
    siteSpinMinusOp twoS (siteKet twoS a) =
      if h : 0 < a.1 then
        (Real.sqrt (((twoS - (a.1 - 1) : ℕ) : ℝ) * (((a.1 - 1) + 1 : ℕ) : ℝ)) : ℂ) •
          siteKet twoS ⟨a.1 - 1, by omega⟩
      else 0 := by
  ext b
  rw [siteSpinMinusOp, Matrix.toEuclideanCLM_apply_apply]
  simp only [siteSpinMinusMatrix_apply, siteKet_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hpos : 0 < a.1
  · simp only [hpos, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, siteKet_apply]
    by_cases hab : a.1 = b.1 + 1
    · have hsub : b.1 = a.1 - 1 := by omega
      have hb : b = ⟨a.1 - 1, by omega⟩ := Fin.ext hsub
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb h), hsub]
      simp
    · have hb : b ≠ ⟨a.1 - 1, by omega⟩ :=
        fun h ↦ hab (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      simp
  · have hzero : a.1 ≠ b.1 + 1 := by omega
    simp [hpos, hzero]

end SingleSiteSpin

/-! ### 3. Site-Local Operators and Heisenberg Ferromagnetic Hamiltonian -/

section LatticeOperators

variable {d L twoS : ℕ}

/-- Lift a single-site matrix `M` to act on site `x` and as the identity on all other sites of
`SpinChainSpace d L twoS`. -/
noncomputable def spinSiteOp [NeZero L]
    (M : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun σ ↦
        ∑ a : Fin (twoS + 1), M (σ x) a * ψ.ofLp (Function.update σ x a)
      map_add' := fun ψ φ ↦ by
        ext σ
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        ext σ
        simp [Finset.mul_sum, mul_left_comm] }

theorem spinSiteOp_def [NeZero L]
    (M : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L)
    (ψ : SpinChainSpace d L twoS) :
    spinSiteOp M x ψ = WithLp.toLp 2 fun σ ↦
      ∑ a : Fin (twoS + 1), M (σ x) a * ψ.ofLp (Function.update σ x a) := by
  rfl

@[simp, grind =]
theorem spinSiteOp_apply [NeZero L]
    (M : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L)
    (ψ : SpinChainSpace d L twoS) (σ : Site d L → Fin (twoS + 1)) :
    (spinSiteOp M x ψ).ofLp σ =
      ∑ a : Fin (twoS + 1), M (σ x) a * ψ.ofLp (Function.update σ x a) := by
  rfl

theorem spinSiteOp_configKet [NeZero L]
    (M : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L)
    (τ : Site d L → Fin (twoS + 1)) :
    spinSiteOp M x (configKet τ) =
      ∑ u : Fin (twoS + 1), M u (τ x) • configKet (Function.update τ x u) := by
  classical
  ext σ
  rw [spinSiteOp_apply, WithLp.ofLp_sum]
  simp only [configKet_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hother : ∀ y : Site d L, y ≠ x → σ y = τ y
  · have hleft : (∑ a : Fin (twoS + 1),
        M (σ x) a * (if Function.update σ x a = τ then (1 : ℂ) else 0)) = M (σ x) (τ x) := by
      rw [Finset.sum_eq_single (τ x)]
      · have hupd : Function.update σ x (τ x) = τ := by
          ext y
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, hother y hy]
        simp [hupd]
      · intro a _ ha
        have hupd : Function.update σ x a ≠ τ := fun heq ↦
          ha (by have := congrFun heq x; simpa using this)
        simp [hupd]
      · simp
    have hright : (∑ u : Fin (twoS + 1),
        M u (τ x) * (if σ = Function.update τ x u then (1 : ℂ) else 0)) = M (σ x) (τ x) := by
      rw [Finset.sum_eq_single (σ x)]
      · have hupd : σ = Function.update τ x (σ x) := by
          ext y
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy, hother y hy]
        simp [← hupd]
      · intro u _ hu
        have hupd : σ ≠ Function.update τ x u := fun heq ↦
          hu (by have := congrFun heq x; simpa using this.symm)
        simp [hupd]
      · simp
    simpa [mul_ite] using hleft.trans hright.symm
  · push Not at hother
    obtain ⟨y₀, hy₀, hneq⟩ := hother
    have hl : ∀ a : Fin (twoS + 1), Function.update σ x a ≠ τ := fun a heq ↦
      hneq (by have := congrFun heq y₀; simpa [Function.update_of_ne hy₀] using this)
    have hr : ∀ u : Fin (twoS + 1), σ ≠ Function.update τ x u := fun u heq ↦
      hneq (by have := congrFun heq y₀; simpa [Function.update_of_ne hy₀] using this)
    simp [hl, hr]

theorem spinSiteOp_mul [NeZero L]
    (A B : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    (spinSiteOp A x).comp (spinSiteOp B x) = spinSiteOp (A * B) x := by
  ext1 ψ
  ext σ
  simp only [ContinuousLinearMap.comp_apply, spinSiteOp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Function.update_idem, mul_assoc]

theorem spinSiteOp_commute [NeZero L]
    (A B : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) {x y : Site d L} (hxy : x ≠ y) :
    (spinSiteOp A x).comp (spinSiteOp B y) = (spinSiteOp B y).comp (spinSiteOp A x) := by
  ext1 ψ
  ext σ
  simp only [ContinuousLinearMap.comp_apply, spinSiteOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.update_of_ne hxy, Function.update_of_ne hxy.symm,
    Function.update_comm hxy.symm]
  ring

theorem spinSiteOp_adjoint [NeZero L]
    (M : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    ContinuousLinearMap.adjoint (spinSiteOp M x) = spinSiteOp Mᴴ x := by
  classical
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (E := SpinChainSpace d L twoS) (F := SpinChainSpace d L twoS)
    (spinSiteOp Mᴴ x) (spinSiteOp M x)).mpr fun ψ φ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, spinSiteOp_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
  let e : ((Site d L → Fin (twoS + 1)) × Fin (twoS + 1)) ≃
      ((Site d L → Fin (twoS + 1)) × Fin (twoS + 1)) :=
    { toFun := fun p ↦ (Function.update p.1 x p.2, p.1 x)
      invFun := fun p ↦ (Function.update p.1 x p.2, p.1 x)
      left_inv := fun ⟨σ, a⟩ ↦ Prod.ext (by ext y; by_cases hy : y = x <;> simp [hy]) (by simp)
      right_inv := fun ⟨σ, a⟩ ↦ Prod.ext (by ext y; by_cases hy : y = x <;> simp [hy]) (by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨σ, a⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_self,
    Function.update_eq_self]
  ring

theorem spinSiteOp_add [NeZero L]
    (A B : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    spinSiteOp (A + B) x = spinSiteOp A x + spinSiteOp B x := by
  ext1 ψ; ext σ; simp [spinSiteOp_apply, add_mul, Finset.sum_add_distrib]

theorem spinSiteOp_sub [NeZero L]
    (A B : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    spinSiteOp (A - B) x = spinSiteOp A x - spinSiteOp B x := by
  ext1 ψ; ext σ; simp [spinSiteOp_apply, sub_mul, Finset.sum_sub_distrib]

theorem spinSiteOp_smul [NeZero L]
    (c : ℂ) (A : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) (x : Site d L) :
    spinSiteOp (c • A) x = c • spinSiteOp A x := by
  ext1 ψ; ext σ; simp [spinSiteOp_apply, mul_assoc, Finset.mul_sum]

/-- Site raising operator `S^+_x`. -/
noncomputable def spinPlusAt (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  spinSiteOp (siteSpinPlusMatrix twoS) x

/-- Site lowering operator `S^-_x`. -/
noncomputable def spinMinusAt (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  spinSiteOp (siteSpinMinusMatrix twoS) x

/-- Site `S^3_x` operator. -/
noncomputable def spinThreeAt (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  spinSiteOp (siteSpinThreeMatrix twoS) x

/-- Site `S^1_x` operator. -/
noncomputable def spinOneAt (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  spinSiteOp (siteSpinOneMatrix twoS) x

/-- Site `S^2_x` operator. -/
noncomputable def spinTwoAt (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  spinSiteOp (siteSpinTwoMatrix twoS) x

/-- Total spin raising operator `S^+ = ∑_{x ∈ Λ} S^+_x`. -/
noncomputable def totalSpinPlus (d L twoS : ℕ) [NeZero L] :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  ∑ x : Site d L, spinPlusAt d L twoS x

theorem spinPlusAt_def (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinPlusAt d L twoS x = spinSiteOp (siteSpinPlusMatrix twoS) x := by rfl

theorem spinMinusAt_def (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinMinusAt d L twoS x = spinSiteOp (siteSpinMinusMatrix twoS) x := by rfl

theorem spinThreeAt_def (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinThreeAt d L twoS x = spinSiteOp (siteSpinThreeMatrix twoS) x := by rfl

theorem spinOneAt_def (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinOneAt d L twoS x = spinSiteOp (siteSpinOneMatrix twoS) x := by rfl

theorem spinTwoAt_def (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinTwoAt d L twoS x = spinSiteOp (siteSpinTwoMatrix twoS) x := by rfl

theorem totalSpinPlus_def (d L twoS : ℕ) [NeZero L] :
    totalSpinPlus d L twoS = ∑ x : Site d L, spinPlusAt d L twoS x := by rfl

theorem spinPlusAt_eq_one_add_I_two (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinPlusAt d L twoS x = spinOneAt d L twoS x + Complex.I • spinTwoAt d L twoS x := by
  simp only [spinPlusAt, spinOneAt, spinTwoAt, siteSpinPlusMatrix_eq_one_add_I_two,
    spinSiteOp_add, spinSiteOp_smul]

theorem spinMinusAt_eq_one_sub_I_two (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinMinusAt d L twoS x = spinOneAt d L twoS x - Complex.I • spinTwoAt d L twoS x := by
  simp only [spinMinusAt, spinOneAt, spinTwoAt, siteSpinMinusMatrix_eq_one_sub_I_two,
    spinSiteOp_sub, spinSiteOp_smul]

end LatticeOperators

/-! ### 4. Nearest-Neighbor Lattice Graph and Heisenberg Hamiltonian -/

section Hamiltonian

/-- Nearest-neighbor simple graph on `Λ = (ZMod L)^d`. Two sites `x, y` are adjacent iff they
differ by `±1` in exactly one coordinate. -/
def latticeGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := ∃ j : Fin d, (y = Function.update x j (x j + 1) ∨
      y = Function.update x j (x j - 1)) ∧ x ≠ y
  symm := ⟨by
    rintro x y ⟨j, hxy, hne⟩
    refine ⟨j, ?_, hne.symm⟩
    rcases hxy with rfl | rfl
    · right
      ext k; by_cases hk : k = j <;> simp [hk]
    · left
      ext k; by_cases hk : k = j <;> simp [hk]⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩

theorem latticeGraph_adj_iff (d L : ℕ) (x y : Site d L) :
    (latticeGraph d L).Adj x y ↔ ∃ j : Fin d, (y = Function.update x j (x j + 1) ∨
      y = Function.update x j (x j - 1)) ∧ x ≠ y := by
  rfl

/-- Unordered bond operator `S^2 I - S_x · S_y` on distinct sites `x ≠ y`. -/
noncomputable def heisenbergBondOp (d L twoS : ℕ) [NeZero L] (x y : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  ((spinVal twoS ^ 2 : ℂ) • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) -
    ((spinOneAt d L twoS x).comp (spinOneAt d L twoS y) +
      (spinTwoAt d L twoS x).comp (spinTwoAt d L twoS y) +
      (spinThreeAt d L twoS x).comp (spinThreeAt d L twoS y))

/-- Ladder-operator bond `S^2 - 1/2 (S^+_x S^-_y + S^-_x S^+_y) - S^3_x S^3_y`. -/
noncomputable def heisenbergBondPMOp (d L twoS : ℕ) [NeZero L] (x y : Site d L) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  ((spinVal twoS ^ 2 : ℂ) • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) -
    ((2 : ℂ)⁻¹ • ((spinPlusAt d L twoS x).comp (spinMinusAt d L twoS y) +
        (spinMinusAt d L twoS x).comp (spinPlusAt d L twoS y)) +
      (spinThreeAt d L twoS x).comp (spinThreeAt d L twoS y))

theorem heisenbergBondOp_symm (d L twoS : ℕ) [NeZero L] {x y : Site d L} (hxy : x ≠ y) :
    heisenbergBondOp d L twoS x y = heisenbergBondOp d L twoS y x := by
  simp only [heisenbergBondOp, spinOneAt, spinTwoAt, spinThreeAt]
  rw [spinSiteOp_commute _ _ hxy, spinSiteOp_commute _ _ hxy, spinSiteOp_commute _ _ hxy]

theorem heisenbergBondOp_eq_heisenbergBondPMOp (d L twoS : ℕ) [NeZero L]
    (x y : Site d L) :
    heisenbergBondOp d L twoS x y = heisenbergBondPMOp d L twoS x y := by
  simp only [heisenbergBondOp, heisenbergBondPMOp]
  congr 1
  ext1 ψ; ext σ
  simp only [spinPlusAt_eq_one_add_I_two, spinMinusAt_eq_one_sub_I_two,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem heisenbergBondPMOp_symm (d L twoS : ℕ) [NeZero L] {x y : Site d L} (hxy : x ≠ y) :
    heisenbergBondPMOp d L twoS x y = heisenbergBondPMOp d L twoS y x := by
  rw [← heisenbergBondOp_eq_heisenbergBondPMOp, heisenbergBondOp_symm d L twoS hxy,
    heisenbergBondOp_eq_heisenbergBondPMOp]

/-- Heisenberg Hamiltonian `H_Λ` summed over unordered nearest-neighbor edges
`\eqref{def:heisenberg_ham}`. -/
noncomputable def heisenbergHam (d L twoS : ℕ) [NeZero L] :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS := by
  classical
  exact ∑ e ∈ (latticeGraph d L).edgeFinset,
    Sym2.lift ⟨fun x y ↦ heisenbergBondOp d L twoS x y,
      fun x y ↦ by
        by_cases h : x = y
        · subst h; rfl
        · exact heisenbergBondOp_symm d L twoS h⟩ e

/-- Ladder-operator form of the Heisenberg Hamiltonian `\eqref{def:heisenberg_ham_pm}`. -/
noncomputable def heisenbergHamPM (d L twoS : ℕ) [NeZero L] :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS := by
  classical
  exact ∑ e ∈ (latticeGraph d L).edgeFinset,
    Sym2.lift ⟨fun x y ↦ heisenbergBondPMOp d L twoS x y,
      fun x y ↦ by
        by_cases h : x = y
        · subst h; rfl
        · exact heisenbergBondPMOp_symm d L twoS h⟩ e

theorem heisenbergBondOp_def (d L twoS : ℕ) [NeZero L] (x y : Site d L) :
    heisenbergBondOp d L twoS x y =
      ((spinVal twoS ^ 2 : ℂ) • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) -
        ((spinOneAt d L twoS x).comp (spinOneAt d L twoS y) +
          (spinTwoAt d L twoS x).comp (spinTwoAt d L twoS y) +
          (spinThreeAt d L twoS x).comp (spinThreeAt d L twoS y)) := by rfl

theorem heisenbergBondPMOp_def (d L twoS : ℕ) [NeZero L] (x y : Site d L) :
    heisenbergBondPMOp d L twoS x y =
      ((spinVal twoS ^ 2 : ℂ) • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) -
        ((2 : ℂ)⁻¹ • ((spinPlusAt d L twoS x).comp (spinMinusAt d L twoS y) +
            (spinMinusAt d L twoS x).comp (spinPlusAt d L twoS y)) +
          (spinThreeAt d L twoS x).comp (spinThreeAt d L twoS y)) := by rfl

theorem heisenbergHam_def (d L twoS : ℕ) [NeZero L]
    [Fintype ↑(latticeGraph d L).edgeSet] :
    heisenbergHam d L twoS =
      ∑ e ∈ (latticeGraph d L).edgeFinset,
        Sym2.lift ⟨fun x y ↦ heisenbergBondOp d L twoS x y,
          fun x y ↦ by
            by_cases h : x = y
            · subst h; rfl
            · exact heisenbergBondOp_symm d L twoS h⟩ e := by
  rw [heisenbergHam]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

theorem heisenbergHamPM_def (d L twoS : ℕ) [NeZero L]
    [Fintype ↑(latticeGraph d L).edgeSet] :
    heisenbergHamPM d L twoS =
      ∑ e ∈ (latticeGraph d L).edgeFinset,
        Sym2.lift ⟨fun x y ↦ heisenbergBondPMOp d L twoS x y,
          fun x y ↦ by
            by_cases h : x = y
            · subst h; rfl
            · exact heisenbergBondPMOp_symm d L twoS h⟩ e := by
  rw [heisenbergHamPM]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

theorem heisenbergHam_eq_heisenbergHamPM (d L twoS : ℕ) [NeZero L] :
    heisenbergHam d L twoS = heisenbergHamPM d L twoS := by
  classical
  simp only [heisenbergHam, heisenbergHamPM]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact heisenbergBondOp_eq_heisenbergBondPMOp d L twoS x y

theorem heisenbergHam_isSelfAdjoint (d L twoS : ℕ) [NeZero L] :
    IsSelfAdjoint (heisenbergHam d L twoS) := by
  classical
  have hbond (x y : Site d L) (hxy : x ≠ y) :
      ContinuousLinearMap.adjoint (heisenbergBondOp d L twoS x y) =
        heisenbergBondOp d L twoS x y := by
    simp only [heisenbergBondOp, map_sub, ContinuousLinearMap.adjoint_comp,
      spinOneAt, spinTwoAt, spinThreeAt, spinSiteOp_adjoint,
      (siteSpinOneMatrix_isHermitian twoS).eq, (siteSpinTwoMatrix_isHermitian twoS).eq,
      (siteSpinThreeMatrix_isHermitian twoS).eq, map_add]
    congr 1
    · rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id]
      ext1 ψ; ext σ
      simp [spinVal_def]
    · rw [spinSiteOp_commute _ _ hxy.symm, spinSiteOp_commute _ _ hxy.symm,
        spinSiteOp_commute _ _ hxy.symm]
  rw [ContinuousLinearMap.isSelfAdjoint_iff', heisenbergHam, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := (latticeGraph d L).ne_of_adj
      (SimpleGraph.mem_edgeFinset.mp he)
    exact hbond x y hxy

end Hamiltonian

/-! ### 5. Ferromagnetic Vacuum, One-Spin-Wave Dispersion, and `d = 1, S = 1/2` Wave Packets -/

section WavePackets

/-- All-spins-down vacuum state `Ω = ⨂_{x ∈ Λ} |S, -S⟩`. -/
noncomputable def vacuumState (d L twoS : ℕ) [NeZero L] : SpinChainSpace d L twoS :=
  configKet (fun _ ↦ 0)

theorem vacuumState_def (d L twoS : ℕ) [NeZero L] :
    vacuumState d L twoS = configKet (fun _ ↦ 0) := by rfl

@[simp]
theorem norm_vacuumState (d L twoS : ℕ) [NeZero L] :
    ‖vacuumState d L twoS‖ = 1 := by
  classical
  rw [vacuumState_def, configKet_def]
  have h : EuclideanSpace.single (𝕜 := ℂ) (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) (1 : ℂ) =
      PiLp.single 2 (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) (1 : ℂ) := rfl
  rw [h, PiLp.norm_single]
  simp

/-- Magnon dispersion relation `ε(k) = 2 ∑_{j=1}^d (1 - cos(2π k_j / L))`
(`\eqref{def:disprel}`). -/
noncomputable def magnonDispersion (d L : ℕ) (k : Fin d → ℤ) : ℝ :=
  2 * ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (k j : ℝ) / L))

theorem magnonDispersion_def (d L : ℕ) (k : Fin d → ℤ) :
    magnonDispersion d L k = 2 * ∑ j : Fin d, (1 - Real.cos (2 * Real.pi * (k j : ℝ) / L)) := by
  rfl

/-- Spin-wave creation operator `S^+(k) = ∑_{x ∈ Λ} e^{2π i (k · x) / L} S^+_x` (`\eqref{S^+}`). -/
noncomputable def spinWaveOp (d L twoS : ℕ) [NeZero L] (k : Fin d → ℤ) :
    SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS :=
  ∑ x : Site d L,
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ j : Fin d, (k j : ℂ) * ((x j).val : ℂ)) / L) • spinPlusAt d L twoS x

/-- Relative momentum set `𝒦_K` (`\eqref{def:K_K}`) in `ℚ` so integer and half-integer momenta
share one canonical finite set. -/
def relMomentaSet (L : ℕ) (K : ℤ) : Finset ℚ :=
  if Even L then
    if Even K then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range (L / 2))
    else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range (L / 2 - 1))
  else
    if Even K then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range ((L - 1) / 2))
    else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range ((L - 1) / 2))

/-- 1D momentum spin-wave creation operator `S^+(p)` for `p : ℚ` (integer or half-integer). -/
noncomputable def oneDimMomentumWaveOp (L twoS : ℕ) [NeZero L] (p : ℚ) :
    SpinChainSpace 1 L twoS →L[ℂ] SpinChainSpace 1 L twoS :=
  ∑ x : Site 1 L,
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * ((x 0).val : ℂ) / L) •
      spinPlusAt 1 L twoS x

/-- 1D two-spin-wave basis state `Ψ_{K,k}^0 = L⁻¹ S^+(K/2 + k) S^+(K/2 - k) Ω`
(`\eqref{eq:initialtwomagnon}`). -/
noncomputable def twoMagnonBasisState (L twoS : ℕ) [NeZero L] (K : ℤ) (k : ℚ) :
    SpinChainSpace 1 L twoS :=
  ((L : ℂ)⁻¹) •
    ((oneDimMomentumWaveOp L twoS ((K : ℚ) / 2 + k))
      ((oneDimMomentumWaveOp L twoS ((K : ℚ) / 2 - k)) (vacuumState 1 L twoS)))

/-- Non-interacting two-spin-wave energy `E_{K,k} = S (ε(K/2 + k) + ε(K/2 - k))`
(`\eqref{E_K,p}`). -/
noncomputable def freePairEnergy (L twoS : ℕ) (K : ℤ) (k : ℚ) : ℝ :=
  spinVal twoS *
    (2 * (1 - Real.cos (2 * Real.pi * (((K : ℝ) / 2 + (k : ℝ)) / L))) +
      2 * (1 - Real.cos (2 * Real.pi * (((K : ℝ) / 2 - (k : ℝ)) / L))))

theorem freePairEnergy_half_spin (L : ℕ) (K : ℤ) (k : ℚ) :
    freePairEnergy L 1 K k =
      2 * (1 - Real.cos (Real.pi * (K : ℝ) / L) * Real.cos (2 * Real.pi * (k : ℝ) / L)) := by
  simp only [freePairEnergy, spinVal_def]
  have hcos := Real.cos_add_cos
    (2 * Real.pi * (((K : ℝ) / 2 + (k : ℝ)) / L))
    (2 * Real.pi * (((K : ℝ) / 2 - (k : ℝ)) / L))
  have h1 : (2 * Real.pi * (((K : ℝ) / 2 + (k : ℝ)) / L) +
      2 * Real.pi * (((K : ℝ) / 2 - (k : ℝ)) / L)) / 2 = Real.pi * (K : ℝ) / L := by ring
  have h2 : (2 * Real.pi * (((K : ℝ) / 2 + (k : ℝ)) / L) -
      2 * Real.pi * (((K : ℝ) / 2 - (k : ℝ)) / L)) / 2 = 2 * Real.pi * (k : ℝ) / L := by ring
  rw [h1, h2] at hcos
  norm_num at *
  linarith

/-- Initial wave packet `Ψ_K^0 = ∑_{k ∈ 𝒦_K} c_{K,k} Ψ_{K,k}^0` (`\eqref{psi_K^0-intro}`). -/
noncomputable def wavePacketInit (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) :
    SpinChainSpace 1 L 1 :=
  ∑ k ∈ relMomentaSet L K, c k • twoMagnonBasisState L 1 K k

/-- Exact Heisenberg time evolution `Ψ_K^t = e^{-i t H_Λ} Ψ_K^0` (`\eqref{psi_K^t-intro}`). -/
noncomputable def wavePacketExact (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    SpinChainSpace 1 L 1 :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam 1 L 1) (wavePacketInit L K c)

/-- Free spin-wave time evolution `Ψ_K^{t,\mathrm{free}} = ∑ c_{K,k} e^{-i E_{K,k} t} Ψ_{K,k}^0`
(`\eqref{psi_K^t-intro}`). -/
noncomputable def wavePacketFree (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    SpinChainSpace 1 L 1 :=
  ∑ k ∈ relMomentaSet L K,
    (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ))) •
      twoMagnonBasisState L 1 K k

/-- `Γ_{K,k} = cos(π K / L) - cos(2π k / L)` (`\eqref{def:GammaKkE'Kk}`). -/
noncomputable def wavePacketGamma (L : ℕ) (K : ℤ) (k : ℚ) : ℝ :=
  Real.cos (Real.pi * (K : ℝ) / L) - Real.cos (2 * Real.pi * (k : ℝ) / L)

/-- `\tilde{E}'_{K,k} = 4π cos(π K / L) sin(2π k / L)` (`\eqref{def:GammaKkE'Kk}`). -/
noncomputable def wavePacketTildeEPrime (L : ℕ) (K : ℤ) (k : ℚ) : ℝ :=
  4 * Real.pi * Real.cos (Real.pi * (K : ℝ) / L) * Real.sin (2 * Real.pi * (k : ℝ) / L)

/-- Packet assumptions for Theorem 1 (`\eqref{c_assumption_1}` plus normalization `‖Ψ_K^0‖ = 1`). -/
def WavePacketAssumptions (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (ε : ℝ) : Prop :=
  ‖wavePacketInit L K c‖ = 1 ∧
    ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤ ε ^ 4 ∧
    ∑ k ∈ (relMomentaSet L K).erase 0,
      ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 ≤ ε ^ 2

theorem spinWaveOp_def (d L twoS : ℕ) [NeZero L] (k : Fin d → ℤ) :
    spinWaveOp d L twoS k =
      ∑ x : Site d L,
        Complex.exp (2 * Real.pi * Complex.I *
          (∑ j : Fin d, (k j : ℂ) * ((x j).val : ℂ)) / L) • spinPlusAt d L twoS x := by rfl

theorem relMomentaSet_def (L : ℕ) (K : ℤ) :
    relMomentaSet L K =
      if Even L then
        if Even K then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range (L / 2))
        else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range (L / 2 - 1))
      else
        if Even K then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range ((L - 1) / 2))
        else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range ((L - 1) / 2)) := by rfl

theorem oneDimMomentumWaveOp_def (L twoS : ℕ) [NeZero L] (p : ℚ) :
    oneDimMomentumWaveOp L twoS p =
      ∑ x : Site 1 L,
        Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * ((x 0).val : ℂ) / L) •
          spinPlusAt 1 L twoS x := by rfl

theorem twoMagnonBasisState_def (L twoS : ℕ) [NeZero L] (K : ℤ) (k : ℚ) :
    twoMagnonBasisState L twoS K k =
      ((L : ℂ)⁻¹) •
        ((oneDimMomentumWaveOp L twoS ((K : ℚ) / 2 + k))
          ((oneDimMomentumWaveOp L twoS ((K : ℚ) / 2 - k)) (vacuumState 1 L twoS))) := by rfl

theorem freePairEnergy_def (L twoS : ℕ) (K : ℤ) (k : ℚ) :
    freePairEnergy L twoS K k =
      spinVal twoS *
        (2 * (1 - Real.cos (2 * Real.pi * (((K : ℝ) / 2 + (k : ℝ)) / L))) +
          2 * (1 - Real.cos (2 * Real.pi * (((K : ℝ) / 2 - (k : ℝ)) / L)))) := by rfl

theorem wavePacketInit_def (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) :
    wavePacketInit L K c =
      ∑ k ∈ relMomentaSet L K, c k • twoMagnonBasisState L 1 K k := by rfl

theorem wavePacketExact_def (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    wavePacketExact L K c t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam 1 L 1)
        (wavePacketInit L K c) := by rfl

theorem wavePacketFree_def (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (t : ℝ) :
    wavePacketFree L K c t =
      ∑ k ∈ relMomentaSet L K,
        (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (t : ℂ))) •
          twoMagnonBasisState L 1 K k := by rfl

theorem wavePacketGamma_def (L : ℕ) (K : ℤ) (k : ℚ) :
    wavePacketGamma L K k =
      Real.cos (Real.pi * (K : ℝ) / L) - Real.cos (2 * Real.pi * (k : ℝ) / L) := by rfl

theorem wavePacketTildeEPrime_def (L : ℕ) (K : ℤ) (k : ℚ) :
    wavePacketTildeEPrime L K k =
      4 * Real.pi * Real.cos (Real.pi * (K : ℝ) / L) *
        Real.sin (2 * Real.pi * (k : ℝ) / L) := by rfl

theorem wavePacketAssumptions_def (L : ℕ) [NeZero L] (K : ℤ) (c : ℚ → ℂ) (ε : ℝ) :
    WavePacketAssumptions L K c ε ↔
      ‖wavePacketInit L K c‖ = 1 ∧
        ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤ ε ^ 4 ∧
        ∑ k ∈ (relMomentaSet L K).erase 0,
          ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 ≤ ε ^ 2 :=
  Iff.rfl

end WavePackets

end Papers.arxiv_2610_17883
