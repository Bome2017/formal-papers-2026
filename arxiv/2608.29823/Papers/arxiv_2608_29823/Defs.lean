/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.FieldTheory.Minpoly.Finite
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Preliminaries for Inertia-Sensitive Kreiss Bounds

Core definitions and foundational lemmas for `arXiv:2608.29823v1` (*Inertia-Sensitive Kreiss
Bounds for $J$-Selfadjoint Matrices*):

- Square-summable sequence space `Ell2` ($\ell^2(\mathbb{N}_0)$), standard orthonormal basis
  `stdBasis`, Hankel operators `IsHankelOperator`, Hankel symbol sequence `hankelSeq`, analytic
  generating function `hankelGenFun`, rank `hankelRank`, and negative/positive eigenvalue
  multiplicities `negEigenCount`, `posEigenCount`.
- Fundamental symmetries `IsFundamentalSymmetry` ($J = J^* = J^{-1}$), negative/positive inertia
  indices `negInertia`, `posInertia`, and $J$-selfadjointness `IsJSelfadjoint` ($A^* J = J A$).
- Maximal power growth `maxPowerGrowth` ($\mathcal{M}(A)$), discrete-time Kreiss constant
  `discreteKreiss` ($\mathcal{K}(A)$), and scaled discrete-time Kreiss constant
  `scaledDiscreteKreiss` ($\mathcal{K}_\gamma(A)$) valued in `ℝ≥0∞`.
- Minimal-polynomial degree `minpolyDeg` ($d(A)$), effective dimension `effectiveDim`
  ($\nu_J(A) = \min\{d(A), 2q + 1, 2(n - q) + 1\}$), and local cyclic dimension `localCyclicDim`
  ($d_u(A)$).

## Main declarations

- `Papers.arxiv_2608_29823.Ell2`, `Papers.arxiv_2608_29823.stdBasis`
- `Papers.arxiv_2608_29823.IsHankelOperator`, `Papers.arxiv_2608_29823.hankelSeq`,
  `Papers.arxiv_2608_29823.hankelGenFun`, `Papers.arxiv_2608_29823.hankelRank`,
  `Papers.arxiv_2608_29823.negEigenCount`, `Papers.arxiv_2608_29823.posEigenCount`
- `Papers.arxiv_2608_29823.IsFundamentalSymmetry`, `Papers.arxiv_2608_29823.negInertia`,
  `Papers.arxiv_2608_29823.posInertia`, `Papers.arxiv_2608_29823.IsJSelfadjoint`
- `Papers.arxiv_2608_29823.maxPowerGrowth`, `Papers.arxiv_2608_29823.discreteKreiss`,
  `Papers.arxiv_2608_29823.scaledDiscreteKreiss`
- `Papers.arxiv_2608_29823.minpolyDeg`, `Papers.arxiv_2608_29823.effectiveDim`,
  `Papers.arxiv_2608_29823.localCyclicDim`

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - Section  (lines 118–123): `exists_jSelfadjoint_not_starNormal`.
  - : `Ell2`, `stdBasis`, `IsHankelOperator`, `hankelSeq`,
    `summable_norm_sq_hankelSeq`, `summable_hankelSeq_mul_pow`,
    `isSelfAdjoint_iff_hankelSeq_real`, `hankelGenFun`, `hankelRank`, `negEigenCount`,
    `posEigenCount`.
  - : `IsFundamentalSymmetry`,
    `isFundamentalSymmetry_iff_hermitian_mul_inv`, `negInertia`, `posInertia`,
    `IsJSelfadjoint`, `isJSelfadjoint_neg`, `isJSelfadjoint_iff_exists_hermitian`.
  - : `maxPowerGrowth`, `discreteKreiss`.
  - : `minpolyDeg`, `effectiveDim`, `scaledDiscreteKreiss`.
  - : `localCyclicDim`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_29823

/-! ### Sequence Space $\ell^2(\mathbb{N}_0)$ and Hankel Operators -/

/-- The complex Hilbert space $\ell^2(\mathbb{N}_0)$ of square-summable sequences. -/
abbrev Ell2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The $j$-th standard basis vector $e_j$ of $\ell^2(\mathbb{N}_0)$. -/
noncomputable def stdBasis (j : ℕ) : Ell2 :=
  lp.single 2 j (1 : ℂ)

/-- Definitional formula for `stdBasis`. -/
theorem stdBasis_def (j : ℕ) : stdBasis j = lp.single 2 j (1 : ℂ) := rfl

@[simp]
theorem stdBasis_apply (j i : ℕ) : stdBasis j i = (Pi.single j (1 : ℂ) : ℕ → ℂ) i := by
  simp [stdBasis_def, lp.single_apply]

@[simp]
theorem norm_stdBasis (j : ℕ) : ‖stdBasis j‖ = 1 := by
  simp [stdBasis_def, lp.norm_single]

@[simp]
theorem inner_stdBasis_left (j : ℕ) (x : Ell2) : ⟪stdBasis j, x⟫_ℂ = x j := by
  rw [stdBasis_def, lp.inner_single_left]; simp

@[simp]
theorem inner_stdBasis_right (x : Ell2) (j : ℕ) : ⟪x, stdBasis j⟫_ℂ = star (x j) := by
  rw [← inner_conj_symm, inner_stdBasis_left, RCLike.star_def]

/-- The standard basis vectors `stdBasis` form an orthonormal family in $\ell^2(\mathbb{N}_0)$. -/
theorem orthonormal_stdBasis : Orthonormal ℂ stdBasis := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_stdBasis_left, stdBasis_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The Hankel symbol sequence $b_m = \langle e_m, H e_0 \rangle$ associated with an operator $H$
on $\ell^2(\mathbb{N}_0)$. -/
noncomputable def hankelSeq (H : Ell2 →L[ℂ] Ell2) (m : ℕ) : ℂ :=
  ⟪stdBasis m, H (stdBasis 0)⟫_ℂ

/-- Definitional expansion of `hankelSeq`. -/
theorem hankelSeq_def (H : Ell2 →L[ℂ] Ell2) (m : ℕ) :
    hankelSeq H m = ⟪stdBasis m, H (stdBasis 0)⟫_ℂ := rfl

@[simp]
theorem hankelSeq_apply (H : Ell2 →L[ℂ] Ell2) (m : ℕ) :
    hankelSeq H m = H (stdBasis 0) m := by
  rw [hankelSeq_def, inner_stdBasis_left]

/-- A bounded operator $H$ on $\ell^2(\mathbb{N}_0)$ is a Hankel operator if its matrix entries
in the standard basis depend only on $i + j$. -/
def IsHankelOperator (H : Ell2 →L[ℂ] Ell2) : Prop :=
  ∃ b : ℕ → ℂ, ∀ i j : ℕ, ⟪stdBasis i, H (stdBasis j)⟫_ℂ = b (i + j)

/-- Definitional expansion of `IsHankelOperator`. -/
theorem isHankelOperator_def (H : Ell2 →L[ℂ] Ell2) :
    IsHankelOperator H = ∃ b : ℕ → ℂ, ∀ i j : ℕ, ⟪stdBasis i, H (stdBasis j)⟫_ℂ = b (i + j) :=
  rfl

/-- Characterization of Hankel operators in terms of `hankelSeq`. -/
theorem isHankelOperator_iff_hankelSeq (H : Ell2 →L[ℂ] Ell2) :
    IsHankelOperator H ↔ ∀ i j : ℕ, ⟪stdBasis i, H (stdBasis j)⟫_ℂ = hankelSeq H (i + j) := by
  constructor
  · rintro ⟨b, hb⟩ i j
    have h0 : hankelSeq H (i + j) = b (i + j) := by
      simpa [hankelSeq_def] using hb (i + j) 0
    rw [hb i j, h0]
  · intro h
    exact ⟨hankelSeq H, h⟩

/-- The Hankel symbol sequence $(b_m)_{m \ge 0}$ belongs to $\ell^2(\mathbb{N}_0)$
(, `main.tex` line 184). -/
theorem summable_norm_sq_hankelSeq (H : Ell2 →L[ℂ] Ell2) :
    Summable (fun m : ℕ ↦ ‖hankelSeq H m‖ ^ 2) := by
  have hs := lp.hasSum_norm (p := 2) (by norm_num) (H (stdBasis 0))
  have hs2 : HasSum (fun m : ℕ ↦ ‖H (stdBasis 0) m‖ ^ 2) (‖H (stdBasis 0)‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using hs
  refine hs2.summable.congr fun m ↦ ?_
  rw [hankelSeq_apply]

/-- The analytic generating function series $\sum_{m \ge 0} b_m w^m$ converges absolutely at every
$w \in \mathbb{D}$ (, `main.tex` line 184). -/
theorem summable_hankelSeq_mul_pow (H : Ell2 →L[ℂ] Ell2) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ ↦ ‖hankelSeq H m * w ^ m‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖H (stdBasis 0)‖)
  rw [norm_mul, norm_pow, hankelSeq_apply]
  exact mul_le_mul_of_nonneg_right
    (lp.norm_apply_le_norm (p := 2) (by norm_num) (H (stdBasis 0)) m)
    (pow_nonneg (norm_nonneg w) m)

/-- A Hankel operator $H = [b_{i+j}]_{i,j \ge 0}$ on $\ell^2(\mathbb{N}_0)$ is selfadjoint if and
only if $b_m \in \mathbb{R}$ for every $m \ge 0$ (, `main.tex` line
186). -/
theorem isSelfAdjoint_iff_hankelSeq_real {H : Ell2 →L[ℂ] Ell2} (hH : IsHankelOperator H) :
    IsSelfAdjoint H ↔ ∀ m : ℕ, (hankelSeq H m).im = 0 := by
  have hseq := (isHankelOperator_iff_hankelSeq H).mp hH
  constructor
  · intro hsa m
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have h1 : hankelSeq H m = star (hankelSeq H m) := by
      calc hankelSeq H m = ⟪stdBasis m, H (stdBasis 0)⟫_ℂ := rfl
        _ = ⟪(H : Ell2 →ₗ[ℂ] Ell2) (stdBasis m), stdBasis 0⟫_ℂ :=
            (hsym (stdBasis m) (stdBasis 0)).symm
        _ = star ⟪stdBasis 0, H (stdBasis m)⟫_ℂ :=
            (inner_conj_symm (H (stdBasis m)) (stdBasis 0)).symm
        _ = star (hankelSeq H m) := by rw [hseq 0 m, zero_add]
    have him := congrArg Complex.im h1
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  · intro hreal
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hbasis : ∀ i j : ℕ, ⟪H (stdBasis i), stdBasis j⟫_ℂ = ⟪stdBasis i, H (stdBasis j)⟫_ℂ := by
      intro i j
      rw [← inner_conj_symm, hseq j i, hseq i j, add_comm j i]
      have hm := hreal (i + j)
      apply Complex.ext
      · simp
      · simp only [Complex.conj_im]
        linarith
    have hsx : HasSum (fun i : ℕ ↦ x i • stdBasis i) x := by
      have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
      refine hs.congr_fun fun i ↦ ?_
      rw [stdBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]
    have hsy : HasSum (fun j : ℕ ↦ y j • stdBasis j) y := by
      have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top y
      refine hs.congr_fun fun j ↦ ?_
      rw [stdBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]
    have hfin : ∀ n m : ℕ,
        ⟪(H : Ell2 →ₗ[ℂ] Ell2) (∑ i ∈ Finset.range n, x i • stdBasis i),
            ∑ j ∈ Finset.range m, y j • stdBasis j⟫_ℂ =
          ⟪∑ i ∈ Finset.range n, x i • stdBasis i,
            (H : Ell2 →ₗ[ℂ] Ell2) (∑ j ∈ Finset.range m, y j • stdBasis j)⟫_ℂ := by
      intro n m
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact hbasis i j
    have hlim_m : ∀ n : ℕ,
        ⟪(H : Ell2 →ₗ[ℂ] Ell2) (∑ i ∈ Finset.range n, x i • stdBasis i), y⟫_ℂ =
          ⟪∑ i ∈ Finset.range n, x i • stdBasis i, (H : Ell2 →ₗ[ℂ] Ell2) y⟫_ℂ := by
      intro n
      have h1 : Tendsto (fun m : ℕ ↦
          ⟪(H : Ell2 →ₗ[ℂ] Ell2) (∑ i ∈ Finset.range n, x i • stdBasis i),
            ∑ j ∈ Finset.range m, y j • stdBasis j⟫_ℂ)
          atTop (𝓝 ⟪(H : Ell2 →ₗ[ℂ] Ell2) (∑ i ∈ Finset.range n, x i • stdBasis i), y⟫_ℂ) :=
        ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hsy.tendsto_sum_nat
      have h2 : Tendsto (fun m : ℕ ↦
          ⟪∑ i ∈ Finset.range n, x i • stdBasis i,
            (H : Ell2 →ₗ[ℂ] Ell2) (∑ j ∈ Finset.range m, y j • stdBasis j)⟫_ℂ)
          atTop (𝓝 ⟪∑ i ∈ Finset.range n, x i • stdBasis i, (H : Ell2 →ₗ[ℂ] Ell2) y⟫_ℂ) :=
        ((continuous_const.inner H.continuous).continuousAt.tendsto).comp hsy.tendsto_sum_nat
      simp_rw [hfin n] at h1
      exact tendsto_nhds_unique h1 h2
    have h1 : Tendsto (fun n : ℕ ↦
        ⟪(H : Ell2 →ₗ[ℂ] Ell2) (∑ i ∈ Finset.range n, x i • stdBasis i), y⟫_ℂ)
        atTop (𝓝 ⟪(H : Ell2 →ₗ[ℂ] Ell2) x, y⟫_ℂ) :=
      ((H.continuous.inner continuous_const).continuousAt.tendsto).comp hsx.tendsto_sum_nat
    have h2 : Tendsto (fun n : ℕ ↦
        ⟪∑ i ∈ Finset.range n, x i • stdBasis i, (H : Ell2 →ₗ[ℂ] Ell2) y⟫_ℂ)
        atTop (𝓝 ⟪x, (H : Ell2 →ₗ[ℂ] Ell2) y⟫_ℂ) :=
      ((continuous_id.inner continuous_const).continuousAt.tendsto).comp hsx.tendsto_sum_nat
    simp_rw [hlim_m] at h1
    exact tendsto_nhds_unique h1 h2

/-- The analytic generating function $F_H(w) = \sum_{m \ge 0} b_m w^m$ of a Hankel operator $H$. -/
noncomputable def hankelGenFun (H : Ell2 →L[ℂ] Ell2) (w : ℂ) : ℂ :=
  ∑' m : ℕ, hankelSeq H m * w ^ m

/-- Definitional expansion of `hankelGenFun`. -/
theorem hankelGenFun_def (H : Ell2 →L[ℂ] Ell2) (w : ℂ) :
    hankelGenFun H w = ∑' m : ℕ, hankelSeq H m * w ^ m := rfl

/-- The rank of a bounded operator $H$ on $\ell^2(\mathbb{N}_0)$, defined as the complex vector
space dimension of its range. -/
noncomputable def hankelRank (H : Ell2 →L[ℂ] Ell2) : ℕ :=
  Module.finrank ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2))

/-- Definitional expansion of `hankelRank`. -/
theorem hankelRank_def (H : Ell2 →L[ℂ] Ell2) :
    hankelRank H = Module.finrank ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)) := rfl

/-- The negative inertia index $\kappa_-(H)$ of a selfadjoint operator $H$ on $\ell^2(\mathbb{N}_0)$
defined as the supremum of dimensions of finite-dimensional subspaces on which
$x \mapsto \mathrm{Re}\langle x, H x \rangle$ is negative definite. -/
noncomputable def negEigenCount (H : Ell2 →L[ℂ] Ell2) : ℕ :=
  sSup {d : ℕ | ∃ L : Submodule ℂ Ell2, FiniteDimensional ℂ L ∧ Module.finrank ℂ L = d ∧
    ∀ x ∈ L, x ≠ 0 → (⟪x, H x⟫_ℂ).re < 0}

/-- Definitional expansion of `negEigenCount`. -/
theorem negEigenCount_def (H : Ell2 →L[ℂ] Ell2) :
    negEigenCount H = sSup {d : ℕ | ∃ L : Submodule ℂ Ell2, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L = d ∧ ∀ x ∈ L, x ≠ 0 → (⟪x, H x⟫_ℂ).re < 0} := rfl

/-- The positive inertia index $\kappa_+(H)$ of a selfadjoint operator $H$ on $\ell^2(\mathbb{N}_0)$
defined as the supremum of dimensions of finite-dimensional subspaces on which
$x \mapsto \mathrm{Re}\langle x, H x \rangle$ is positive definite. -/
noncomputable def posEigenCount (H : Ell2 →L[ℂ] Ell2) : ℕ :=
  sSup {d : ℕ | ∃ L : Submodule ℂ Ell2, FiniteDimensional ℂ L ∧ Module.finrank ℂ L = d ∧
    ∀ x ∈ L, x ≠ 0 → 0 < (⟪x, H x⟫_ℂ).re}

/-- Definitional expansion of `posEigenCount`. -/
theorem posEigenCount_def (H : Ell2 →L[ℂ] Ell2) :
    posEigenCount H = sSup {d : ℕ | ∃ L : Submodule ℂ Ell2, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L = d ∧ ∀ x ∈ L, x ≠ 0 → 0 < (⟪x, H x⟫_ℂ).re} := rfl

/-! ### Fundamental Symmetries, Inertia, and $J$-Selfadjoint Matrices -/

section MatrixDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix $J \in \mathbb{C}^{\iota \times \iota}$ is a *fundamental symmetry* if
$J = J^* = J^{-1}$ (equivalently $J$ is Hermitian and $J^2 = I$). -/
def IsFundamentalSymmetry (J : Matrix ι ι ℂ) : Prop :=
  J.IsHermitian ∧ J * J = 1

/-- Definitional expansion of `IsFundamentalSymmetry`. -/
theorem isFundamentalSymmetry_def (J : Matrix ι ι ℂ) :
    IsFundamentalSymmetry J = (J.IsHermitian ∧ J * J = 1) := rfl

/-- The negative inertia index $\mathrm{ind}_-(J) = \dim \ker(J + I)$ of a matrix $J$. -/
noncomputable def negInertia (J : Matrix ι ι ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (J + 1)))

/-- Definitional expansion of `negInertia`. -/
theorem negInertia_def (J : Matrix ι ι ℂ) :
    negInertia J = Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (J + 1))) := rfl

/-- The positive inertia index $\mathrm{ind}_+(J) = \dim \ker(J - I)$ of a matrix $J$. -/
noncomputable def posInertia (J : Matrix ι ι ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (J - 1)))

/-- Definitional expansion of `posInertia`. -/
theorem posInertia_def (J : Matrix ι ι ℂ) :
    posInertia J = Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (J - 1))) := rfl

omit [DecidableEq ι] in
/-- A matrix $A \in \mathbb{C}^{\iota \times \iota}$ is *$J$-selfadjoint* if $A^* J = J A$. -/
def IsJSelfadjoint (J A : Matrix ι ι ℂ) : Prop :=
  Aᴴ * J = J * A

omit [DecidableEq ι] in
/-- Definitional expansion of `IsJSelfadjoint`. -/
theorem isJSelfadjoint_def (J A : Matrix ι ι ℂ) :
    IsJSelfadjoint J A = (Aᴴ * J = J * A) := rfl

/-- The maximal power growth $\mathcal{M}(A) := \sup_{k \ge 0} \|A^k\|_2 \in [0, \infty]$. -/
noncomputable def maxPowerGrowth (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal ‖A ^ k‖

/-- Definitional expansion of `maxPowerGrowth`. -/
theorem maxPowerGrowth_def (A : Matrix ι ι ℂ) :
    maxPowerGrowth A = ⨆ k : ℕ, ENNReal.ofReal ‖A ^ k‖ := rfl

/-- The discrete-time Kreiss constant
$\mathcal{K}(A) := \sup_{|z| > 1} (|z| - 1)\|(zI - A)^{-1}\|_2 \in [0, \infty]$. -/
noncomputable def discreteKreiss (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ z : {z : ℂ // 1 < ‖z‖}, ENNReal.ofReal ((‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)

/-- Definitional expansion of `discreteKreiss`. -/
theorem discreteKreiss_def (A : Matrix ι ι ℂ) :
    discreteKreiss A =
      ⨆ z : {z : ℂ // 1 < ‖z‖}, ENNReal.ofReal ((‖z.1‖ - 1) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖) :=
  rfl

/-- The scaled discrete-time Kreiss constant
$\mathcal{K}_\gamma(A) := \sup_{|z| > \gamma} (|z| - \gamma)\|(zI - A)^{-1}\|_2 \in [0, \infty]$. -/
noncomputable def scaledDiscreteKreiss (γ : ℝ) (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ z : {z : ℂ // γ < ‖z‖}, ENNReal.ofReal ((‖z.1‖ - γ) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖)

/-- Definitional expansion of `scaledDiscreteKreiss`. -/
theorem scaledDiscreteKreiss_def (γ : ℝ) (A : Matrix ι ι ℂ) :
    scaledDiscreteKreiss γ A =
      ⨆ z : {z : ℂ // γ < ‖z‖}, ENNReal.ofReal ((‖z.1‖ - γ) * ‖(z.1 • (1 : Matrix ι ι ℂ) - A)⁻¹‖) :=
  rfl

/-- The degree $d(A) := \deg m_A$ of the minimal polynomial of $A$ over $\mathbb{C}$. -/
noncomputable def minpolyDeg (A : Matrix ι ι ℂ) : ℕ :=
  (minpoly ℂ A).natDegree

/-- Definitional expansion of `minpolyDeg`. -/
theorem minpolyDeg_def (A : Matrix ι ι ℂ) :
    minpolyDeg A = (minpoly ℂ A).natDegree := rfl

/-- The inertia-sensitive effective dimension
$\nu_J(A) := \min\{d(A), 2q + 1, 2(n - q) + 1\}$ where $q = \mathrm{ind}_-(J)$ and
$n = |\iota|$. -/
noncomputable def effectiveDim (J A : Matrix ι ι ℂ) : ℕ :=
  min (minpolyDeg A) (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1))

/-- Definitional expansion of `effectiveDim`. -/
theorem effectiveDim_def (J A : Matrix ι ι ℂ) :
    effectiveDim J A =
      min (minpolyDeg A) (min (2 * negInertia J + 1) (2 * (Fintype.card ι - negInertia J) + 1)) :=
  rfl

/-- The local cyclic subspace dimension $d_u(A) := \dim \mathrm{span}\{u, Au, A^2u, \ldots\}$
of $A$ generated by $u \in \mathbb{C}^\iota$. -/
noncomputable def localCyclicDim (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k).toEuclideanLin u))

/-- Definitional expansion of `localCyclicDim`. -/
theorem localCyclicDim_def (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    localCyclicDim A u =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k).toEuclideanLin u)) := rfl

/-! ### Basic Properties of Fundamental Symmetries, Inertia, and Degrees -/

/-- A fundamental symmetry $J$ is Hermitian. -/
theorem isHermitian_of_isFundamentalSymmetry {J : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J) :
    J.IsHermitian := hJ.1

/-- A fundamental symmetry $J$ satisfies $J^2 = I$. -/
theorem mul_self_of_isFundamentalSymmetry {J : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J) :
    J * J = 1 := hJ.2

/-- If $J$ is a fundamental symmetry, then $-J$ is also a fundamental symmetry. -/
theorem isFundamentalSymmetry_neg {J : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J) :
    IsFundamentalSymmetry (-J) :=
  ⟨hJ.1.neg, by simp [hJ.2]⟩

/-- Every eigenvalue of a fundamental symmetry satisfies $\lambda_i^2 = 1$. -/
theorem eigenvalue_sq_eq_one_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (i : ι) :
    hJ.1.eigenvalues i ^ 2 = 1 := by
  have hHerm : J.IsHermitian := hJ.1
  have hJJ : J * J = 1 := hJ.2
  have hv := hHerm.mulVec_eigenvectorBasis i
  have hne : (⇑(hHerm.eigenvectorBasis i) : ι → ℂ) ≠ 0 := by
    intro h0
    have hnorm := hHerm.eigenvectorBasis.orthonormal.1 i
    have hzero : hHerm.eigenvectorBasis i = 0 := by
      ext k; exact congr_fun h0 k
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul2 : (J * J) *ᵥ ⇑(hHerm.eigenvectorBasis i) =
      (((hHerm.eigenvalues i : ℂ) ^ 2)) •
        ⇑(hHerm.eigenvectorBasis i) := by
    calc (J * J) *ᵥ ⇑(hHerm.eigenvectorBasis i)
      _ = J *ᵥ (J *ᵥ ⇑(hHerm.eigenvectorBasis i)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = J *ᵥ ((hHerm.eigenvalues i : ℂ) •
            ⇑(hHerm.eigenvectorBasis i)) := by rw [hv]; rfl
      _ = (hHerm.eigenvalues i : ℂ) •
            (J *ᵥ ⇑(hHerm.eigenvectorBasis i)) := Matrix.mulVec_smul J _ _
      _ = (hHerm.eigenvalues i : ℂ) •
            ((hHerm.eigenvalues i : ℂ) • ⇑(hHerm.eigenvectorBasis i)) := by
          rw [hv]; rfl
      _ = ((hHerm.eigenvalues i : ℂ) ^ 2) •
            ⇑(hHerm.eigenvectorBasis i) := by rw [sq, smul_smul]
  rw [hJJ, Matrix.one_mulVec] at hmul2
  have h1 : (((hHerm.eigenvalues i : ℂ) ^ 2 - 1)) •
      (⇑(hHerm.eigenvectorBasis i) : ι → ℂ) = 0 := by
    rw [sub_smul, one_smul, ← hmul2, sub_self]
  rcases smul_eq_zero.mp h1 with hsc | hvec
  · have hsc' : ((hHerm.eigenvalues i ^ 2 - 1 : ℝ) : ℂ) = 0 := by push_cast; exact hsc
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc')
  · exact absurd hvec hne

/-- Every eigenvalue of a fundamental symmetry belongs to $\{-1, 1\}$. -/
theorem eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (i : ι) :
    hJ.1.eigenvalues i = -1 ∨ hJ.1.eigenvalues i = 1 :=
  (sq_eq_one_iff.mp (eigenvalue_sq_eq_one_of_isFundamentalSymmetry hJ i)).symm

/-- Every fundamental symmetry has Euclidean operator norm at most $1$. -/
theorem l2_opNorm_le_one_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    ‖J‖ ≤ 1 := by
  rw [hJ.1.l2_opNorm_eq_norm_eigenvalues]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact (eigenvalue_sq_eq_one_of_isFundamentalSymmetry hJ i).le

/-- Left multiplication by a fundamental symmetry preserves the spectral norm. -/
theorem l2_opNorm_mul_left_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (B : Matrix ι ι ℂ) : ‖J * B‖ = ‖B‖ := by
  have h1 : ‖J * B‖ ≤ ‖B‖ := by
    calc ‖J * B‖ ≤ ‖J‖ * ‖B‖ := norm_mul_le J B
      _ ≤ 1 * ‖B‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_isFundamentalSymmetry hJ) (norm_nonneg B)
      _ = ‖B‖ := one_mul _
  have h2 : ‖B‖ ≤ ‖J * B‖ := by
    calc ‖B‖ = ‖J * (J * B)‖ := by rw [← Matrix.mul_assoc, hJ.2, Matrix.one_mul]
      _ ≤ ‖J‖ * ‖J * B‖ := norm_mul_le J (J * B)
      _ ≤ 1 * ‖J * B‖ := mul_le_mul_of_nonneg_right
          (l2_opNorm_le_one_of_isFundamentalSymmetry hJ) (norm_nonneg (J * B))
      _ = ‖J * B‖ := one_mul _
  exact le_antisymm h1 h2

private lemma hermitian_add_smul_inner_eq {J : Matrix ι ι ℂ} (hHerm : J.IsHermitian)
    (c : ℂ) (hc : star c = c) (u v : EuclideanSpace ℂ ι) :
    ⟪u, Matrix.toEuclideanLin (J + c • 1) v⟫_ℂ =
      ⟪Matrix.toEuclideanLin (J + c • 1) u, v⟫_ℂ := by
  have hH : (J + c • 1)ᴴ = J + c • 1 := by
    simp [Matrix.conjTranspose_add, hHerm.eq, hc]
  calc ⟪u, Matrix.toEuclideanLin (J + c • 1) v⟫_ℂ
    _ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (J + c • 1) v⟫_ℂ := rfl
    _ = ⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) (J + c • 1)).adjoint u, v⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (J + c • 1)ᴴ u, v⟫_ℂ := by
        rw [Matrix.adjoint_toEuclideanCLM]
    _ = ⟪Matrix.toEuclideanLin (J + c • 1) u, v⟫_ℂ := by
        rw [hH]; rfl

/-- For a fundamental symmetry $J$, $\mathrm{ind}_-(J)$ equals the number of negative eigenvalues
of $J$ counted with multiplicity. -/
theorem negInertia_eq_card_filter_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    negInertia J = (Finset.univ.filter fun i : ι ↦ hJ.1.eigenvalues i < 0).card := by
  have hHerm := hJ.1
  let b := hHerm.eigenvectorBasis
  have hker : LinearMap.ker (Matrix.toEuclideanLin (J + 1)) =
      Submodule.span ℂ (b '' {i : ι | hHerm.eigenvalues i < 0}) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : hHerm.eigenvalues i < 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hpos : hHerm.eigenvalues i = 1 :=
          (eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i).resolve_left (by linarith)
        have hcomp : b.repr ((Matrix.toEuclideanLin (J + 1)) x) i = 0 := by
          rw [hx, map_zero]; rfl
        have hinner : ⟪b i, Matrix.toEuclideanLin (J + 1) x⟫_ℂ = 0 := by
          rw [← b.repr_apply_apply]; exact hcomp
        have hsym := hermitian_add_smul_inner_eq hHerm 1 (by simp) (b i) x
        rw [one_smul] at hsym
        rw [hsym] at hinner
        have hbi : Matrix.toEuclideanLin (J + 1) (b i) = (2 : ℂ) • b i := by
          ext k
          have hv := congr_fun (hHerm.mulVec_eigenvectorBasis i) k
          simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
          rw [hv]
          simp only [Pi.smul_apply, hpos, one_smul, WithLp.ofLp_smul, smul_eq_mul]
          change (b i).ofLp k + (b i).ofLp k = 2 * (b i).ofLp k
          ring
        rw [hbi, inner_smul_left] at hinner
        have hcoef : b.repr x i = 0 := by
          have : (star (2 : ℂ)) * ⟪b i, x⟫_ℂ = 0 := hinner
          rw [← b.repr_apply_apply] at this
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        simp [hcoef]
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hneg : hHerm.eigenvalues i = -1 := by
        rcases eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i with h1 | h1
        · exact h1
        · exfalso
          have hlt : hHerm.eigenvalues i < 0 := hi
          linarith
      ext k
      have hv := congr_fun (hHerm.mulVec_eigenvectorBasis i) k
      simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      rw [hv]
      simp only [Pi.smul_apply, hneg, neg_smul, one_smul, WithLp.ofLp_zero, Pi.zero_apply]
      exact neg_add_cancel ((b i).ofLp k)
  rw [negInertia_def, hker]
  have hlin : LinearIndependent ℂ (fun i : {i : ι // hHerm.eigenvalues i < 0} ↦ b i.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : (b '' {i : ι | hHerm.eigenvalues i < 0}) =
      Set.range (fun i : {i : ι // hHerm.eigenvalues i < 0} ↦ b i.1) := by
    ext x; simp
  have hcard : (Finset.univ.filter fun i : ι ↦ hJ.1.eigenvalues i < 0).card =
      Fintype.card {i : ι // hHerm.eigenvalues i < 0} := by
    rw [Fintype.card_subtype]
  rw [himg, finrank_span_eq_card hlin, hcard]

/-- For a fundamental symmetry $J$, $\mathrm{ind}_+(J)$ equals the number of positive eigenvalues
of $J$ counted with multiplicity. -/
theorem posInertia_eq_card_filter_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    posInertia J = (Finset.univ.filter fun i : ι ↦ 0 < hJ.1.eigenvalues i).card := by
  have hHerm := hJ.1
  let b := hHerm.eigenvectorBasis
  have hker : LinearMap.ker (Matrix.toEuclideanLin (J - 1)) =
      Submodule.span ℂ (b '' {i : ι | 0 < hHerm.eigenvalues i}) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : 0 < hHerm.eigenvalues i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hneg : hHerm.eigenvalues i = -1 :=
          (eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i).resolve_right (by linarith)
        have hcomp : b.repr ((Matrix.toEuclideanLin (J - 1)) x) i = 0 := by
          rw [hx, map_zero]; rfl
        have hinner : ⟪b i, Matrix.toEuclideanLin (J - 1) x⟫_ℂ = 0 := by
          rw [← b.repr_apply_apply]; exact hcomp
        have hsym := hermitian_add_smul_inner_eq hHerm (-1) (by simp) (b i) x
        rw [neg_one_smul, ← sub_eq_add_neg] at hsym
        rw [hsym] at hinner
        have hbi : Matrix.toEuclideanLin (J - 1) (b i) = (-2 : ℂ) • b i := by
          ext k
          have hv := congr_fun (hHerm.mulVec_eigenvectorBasis i) k
          simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
          rw [hv]
          simp only [Pi.smul_apply, hneg, neg_smul, one_smul, WithLp.ofLp_neg, Pi.neg_apply]
          change -((b i).ofLp k) - (b i).ofLp k = -(2 * (b i).ofLp k)
          ring
        rw [hbi, inner_smul_left] at hinner
        have hcoef : b.repr x i = 0 := by
          have : (star (-2 : ℂ)) * ⟪b i, x⟫_ℂ = 0 := hinner
          rw [← b.repr_apply_apply] at this
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        simp [hcoef]
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hpos : hHerm.eigenvalues i = 1 := by
        rcases eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i with h1 | h1
        · exfalso
          have hgt : 0 < hHerm.eigenvalues i := hi
          linarith
        · exact h1
      ext k
      have hv := congr_fun (hHerm.mulVec_eigenvectorBasis i) k
      simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      rw [hv]
      simp only [Pi.smul_apply, hpos, one_smul, WithLp.ofLp_zero, Pi.zero_apply]
      exact sub_self ((b i).ofLp k)
  rw [posInertia_def, hker]
  have hlin : LinearIndependent ℂ (fun i : {i : ι // 0 < hHerm.eigenvalues i} ↦ b i.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : (b '' {i : ι | 0 < hHerm.eigenvalues i}) =
      Set.range (fun i : {i : ι // 0 < hHerm.eigenvalues i} ↦ b i.1) := by
    ext x; simp
  have hcard : (Finset.univ.filter fun i : ι ↦ 0 < hJ.1.eigenvalues i).card =
      Fintype.card {i : ι // 0 < hHerm.eigenvalues i} := by
    rw [Fintype.card_subtype]
  rw [himg, finrank_span_eq_card hlin, hcard]

/-- The positive and negative inertia indices of a fundamental symmetry sum to $|\iota|$. -/
theorem posInertia_add_negInertia_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    posInertia J + negInertia J = Fintype.card ι := by
  rw [posInertia_eq_card_filter_of_isFundamentalSymmetry hJ,
    negInertia_eq_card_filter_of_isFundamentalSymmetry hJ]
  have hcomp : (Finset.univ.filter fun i : ι ↦ hJ.1.eigenvalues i < 0) =
      (Finset.univ.filter fun i : ι ↦ 0 < hJ.1.eigenvalues i)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
    rcases eigenvalue_eq_neg_one_or_one_of_isFundamentalSymmetry hJ i with h1 | h1
    · simp [h1]
    · constructor <;> intro h <;> linarith
  rw [hcomp, Finset.card_add_card_compl]

/-- The negative inertia index of a fundamental symmetry is at most $|\iota|$. -/
theorem negInertia_le_card_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    negInertia J ≤ Fintype.card ι := by
  linarith [posInertia_add_negInertia_of_isFundamentalSymmetry hJ]

/-- For a fundamental symmetry $J$, $\mathrm{ind}_+(J) = |\iota| - \mathrm{ind}_-(J)$. -/
theorem posInertia_eq_card_sub_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) :
    posInertia J = Fintype.card ι - negInertia J := by
  have h := posInertia_add_negInertia_of_isFundamentalSymmetry hJ
  omega

/-- Negating $J$ swaps negative and positive inertia: $\mathrm{ind}_-(-J) = \mathrm{ind}_+(J)$. -/
theorem negInertia_neg (J : Matrix ι ι ℂ) :
    negInertia (-J) = posInertia J := by
  rw [negInertia_def, posInertia_def]
  have hlin : LinearMap.ker (Matrix.toEuclideanLin (-J + 1)) =
      LinearMap.ker (Matrix.toEuclideanLin (J - 1)) := by
    ext x
    have hneg : Matrix.toEuclideanLin (-J + 1) x = -Matrix.toEuclideanLin (J - 1) x := by
      ext i
      change ((-J + 1) *ᵥ x.ofLp) i = -(((J - 1) *ᵥ x.ofLp) i)
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    simp only [LinearMap.mem_ker, hneg, neg_eq_zero]
  rw [hlin]

/-- Every $J$-negative subspace $L \subseteq \mathbb{C}^\iota$ has dimension at most
$\mathrm{ind}_-(J)$. -/
theorem finrank_le_negInertia_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (L : Submodule ℂ (EuclideanSpace ℂ ι))
    (hL : ∀ x ∈ L, x ≠ 0 → (⟪x, Matrix.toEuclideanLin J x⟫_ℂ).re < 0) :
    Module.finrank ℂ L ≤ negInertia J := by
  let Vpos : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.ker (Matrix.toEuclideanLin (J - 1))
  have hdisj : Disjoint L Vpos := by
    rw [Submodule.disjoint_def]
    intro x hxL hxV
    by_contra hx0
    have hneg := hL x hxL hx0
    rw [LinearMap.mem_ker] at hxV
    have hJx : Matrix.toEuclideanLin J x = x := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) hxV
      simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        WithLp.ofLp_zero, Pi.zero_apply] at hi
      exact sub_eq_zero.mp hi
    rw [hJx, inner_self_eq_norm_sq_to_K] at hneg
    have hge : 0 ≤ ((‖x‖ : ℂ) ^ 2).re := by
      rw [sq, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_self_nonneg ‖x‖
    exact absurd hneg (not_lt.mpr hge)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L Vpos
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := L ⊔ Vpos
  have hle : Module.finrank ℂ W ≤ Fintype.card ι := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_le W
  have htot := posInertia_add_negInertia_of_isFundamentalSymmetry hJ
  rw [posInertia_def] at htot
  have hVpos : Module.finrank ℂ Vpos =
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (J - 1))) := rfl
  change Module.finrank ℂ W = Module.finrank ℂ L + Module.finrank ℂ Vpos at hsum
  omega

/-- Every $J$-positive subspace $L \subseteq \mathbb{C}^\iota$ has dimension at most
$\mathrm{ind}_+(J) = n - \mathrm{ind}_-(J)$. -/
theorem finrank_le_posInertia_of_isFundamentalSymmetry {J : Matrix ι ι ℂ}
    (hJ : IsFundamentalSymmetry J) (L : Submodule ℂ (EuclideanSpace ℂ ι))
    (hL : ∀ x ∈ L, x ≠ 0 → 0 < (⟪x, Matrix.toEuclideanLin J x⟫_ℂ).re) :
    Module.finrank ℂ L ≤ posInertia J := by
  rw [← negInertia_neg J]
  refine finrank_le_negInertia_of_isFundamentalSymmetry (isFundamentalSymmetry_neg hJ) L
    fun x hx hx0 ↦ ?_
  have hpos := hL x hx hx0
  have hneg : Matrix.toEuclideanLin (-J) x = -Matrix.toEuclideanLin J x := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [hneg, inner_neg_right, Complex.neg_re]
  linarith

/-- If $A$ is $J$-selfadjoint for a fundamental symmetry $J$, then $J A^m$ is Hermitian for
every $m \in \mathbb{N}$. -/
theorem hermitian_mul_pow_of_isJSelfadjoint {J A : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J)
    (hA : IsJSelfadjoint J A) (m : ℕ) :
    (J * A ^ m).IsHermitian := by
  rw [isJSelfadjoint_def] at hA
  induction m with
  | zero => simp [hJ.1]
  | succ m ih =>
    rw [Matrix.IsHermitian, pow_succ', ← Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul]
    calc (A ^ m)ᴴ * (Aᴴ * Jᴴ) = (A ^ m)ᴴ * (Aᴴ * J) := by rw [hJ.1.eq]
      _ = (A ^ m)ᴴ * (J * A) := by rw [hA]
      _ = ((A ^ m)ᴴ * J) * A := by rw [Matrix.mul_assoc]
      _ = (J * A ^ m) * A := by
          have h1 : (A ^ m)ᴴ * J = (J * A ^ m)ᴴ := by
            rw [Matrix.conjTranspose_mul, hJ.1.eq]
          rw [h1, ih.eq]
      _ = J * (A ^ m * A) := by rw [Matrix.mul_assoc]
      _ = J * (A * A ^ m) := by rw [← pow_succ', pow_succ]
      _ = J * A * A ^ m := by rw [Matrix.mul_assoc]

/-- If $A$ is $J$-selfadjoint for a fundamental symmetry $J$, then $\langle u, J A^m u \rangle$
is real for every $u \in \mathbb{C}^\iota$ and $m \in \mathbb{N}$. -/
theorem re_inner_mul_pow_eq_of_isJSelfadjoint {J A : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J)
    (hA : IsJSelfadjoint J A) (u : EuclideanSpace ℂ ι) (m : ℕ) :
    ((⟪u, Matrix.toEuclideanLin (J * A ^ m) u⟫_ℂ).re : ℂ) =
      ⟪u, Matrix.toEuclideanLin (J * A ^ m) u⟫_ℂ := by
  have hH := hermitian_mul_pow_of_isJSelfadjoint hJ hA m
  have hsym : ⟪u, Matrix.toEuclideanLin (J * A ^ m) u⟫_ℂ =
      star ⟪u, Matrix.toEuclideanLin (J * A ^ m) u⟫_ℂ := by
    have h1 := hermitian_add_smul_inner_eq hH 0 (by simp) u u
    simp only [zero_smul, add_zero] at h1
    exact h1.trans (inner_conj_symm _ _).symm
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hsym
    simp only [RCLike.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

/-- Equivalence $J = J^* = J^{-1}$ (with $J$ nonsingular) for a fundamental symmetry
(, `main.tex` line 190). -/
theorem isFundamentalSymmetry_iff_hermitian_mul_inv (J : Matrix ι ι ℂ) :
    IsFundamentalSymmetry J ↔ IsUnit J ∧ J.IsHermitian ∧ J = J⁻¹ := by
  constructor
  · rintro ⟨hHerm, hJJ⟩
    refine ⟨⟨⟨J, J, hJJ, hJJ⟩, rfl⟩, hHerm, (Matrix.inv_eq_right_inv hJJ).symm⟩
  · rintro ⟨hUnit, hHerm, hJinv⟩
    refine ⟨hHerm, ?_⟩
    calc J * J = J * J⁻¹ := by nth_rw 2 [hJinv]
      _ = 1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hUnit)

omit [DecidableEq ι] in
/-- If $A$ is $J$-selfadjoint, then $A$ is also $(-J)$-selfadjoint (,
`main.tex` line 193). -/
theorem isJSelfadjoint_neg {J A : Matrix ι ι ℂ} (hA : IsJSelfadjoint J A) :
    IsJSelfadjoint (-J) A := by
  rw [isJSelfadjoint_def] at hA ⊢
  rw [Matrix.mul_neg, Matrix.neg_mul, hA]

/-- For a fundamental symmetry $J$, $A$ is $J$-selfadjoint if and only if $A = J H$ for some
Hermitian matrix $H$ (, `main.tex` line 193). -/
theorem isJSelfadjoint_iff_exists_hermitian {J A : Matrix ι ι ℂ} (hJ : IsFundamentalSymmetry J) :
    IsJSelfadjoint J A ↔ ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ A = J * H := by
  constructor
  · intro hA
    refine ⟨J * A, by simpa using hermitian_mul_pow_of_isJSelfadjoint hJ hA 1, ?_⟩
    rw [← Matrix.mul_assoc, hJ.2, Matrix.one_mul]
  · rintro ⟨H, hHerm, rfl⟩
    rw [isJSelfadjoint_def, Matrix.conjTranspose_mul, hJ.1.eq, hHerm.eq, Matrix.mul_assoc, hJ.2,
      Matrix.mul_one, ← Matrix.mul_assoc, hJ.2, Matrix.one_mul]

/-- The minimal polynomial degree of $A \in \mathbb{C}^{\iota \times \iota}$ is at most
$|\iota|$. -/
theorem minpolyDeg_le_card (A : Matrix ι ι ℂ) :
    minpolyDeg A ≤ Fintype.card ι := by
  rw [minpolyDeg_def]
  have hdvd : minpoly ℂ A ∣ Matrix.charpoly A :=
    minpoly.dvd ℂ A (Matrix.aeval_self_charpoly A)
  have hle := Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic A).ne_zero
  simpa [Matrix.charpoly_natDegree_eq_dim] using hle

/-- The effective dimension $\nu_J(A)$ is at most the ambient dimension $|\iota|$. -/
theorem effectiveDim_le_card (J A : Matrix ι ι ℂ) :
    effectiveDim J A ≤ Fintype.card ι :=
  (min_le_left _ _).trans (minpolyDeg_le_card A)

/-- For every vector $u \in \mathbb{C}^\iota$, the cyclic subspace dimension $d_u(A)$ is at
most $d(A) = \deg m_A$. -/
theorem localCyclicDim_le_minpolyDeg (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    localCyclicDim A u ≤ minpolyDeg A := by
  let φ : Polynomial ℂ →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun p ↦ (Polynomial.aeval A p).toEuclideanLin u
      map_add' := fun p q ↦ by simp [map_add, LinearMap.add_apply]
      map_smul' := fun c p ↦ by simp [map_smul] }
  have hrange : Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k).toEuclideanLin u) ≤
      LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨Polynomial.X ^ k, by simp [φ]⟩
  have hfin : Module.finrank ℂ (LinearMap.range φ) ≤ (minpoly ℂ A).natDegree := by
    rcases isEmpty_or_nonempty ι with _ | _
    · have hzero : LinearMap.range φ = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨p, rfl⟩
        rw [Submodule.mem_bot]
        exact Subsingleton.elim _ _
      rw [hzero, finrank_bot]
      exact Nat.zero_le _
    · have hmonic : (minpoly ℂ A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
      have : NeZero (minpoly ℂ A) := ⟨hmonic.ne_zero⟩
      let pb := AdjoinRoot.powerBasis' hmonic
      have : Module.Finite ℂ (AdjoinRoot (minpoly ℂ A)) := pb.finite
      let I : Ideal (Polynomial ℂ) := Ideal.span ({minpoly ℂ A} : Set (Polynomial ℂ))
      have hI : I.restrictScalars ℂ ≤ LinearMap.ker φ := by
        intro p hp
        change p ∈ I at hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        rw [LinearMap.mem_ker]
        simp [φ, map_mul, minpoly.aeval]
      let ψ : AdjoinRoot (minpoly ℂ A) →ₗ[ℂ] EuclideanSpace ℂ ι :=
        Submodule.liftQ (I.restrictScalars ℂ) φ hI
      have hrange_eq : LinearMap.range φ = LinearMap.range ψ := by
        ext y
        simp only [LinearMap.mem_range, ψ]
        constructor
        · rintro ⟨p, rfl⟩; exact ⟨Submodule.Quotient.mk p, rfl⟩
        · rintro ⟨q, rfl⟩
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective (I.restrictScalars ℂ) q
          exact ⟨p, rfl⟩
      rw [hrange_eq]
      exact (LinearMap.finrank_range_le ψ).trans_eq pb.finrank
  have hle := Submodule.finrank_mono hrange
  rw [localCyclicDim_def, minpolyDeg_def]
  exact hle.trans hfin

end MatrixDefs

/-! ### Concrete Non-Normal $J$-Selfadjoint Example -/

/-- The $2 \times 2$ fundamental symmetry $J = \mathrm{diag}(1, -1)$ and $J$-selfadjoint matrix
$A = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$ from  (`main.tex`
lines 118–123), showing that $J$-selfadjointness does not imply Euclidean normality
($A^* A \ne A A^*$). -/
theorem exists_jSelfadjoint_not_starNormal :
    ∃ (J A : Matrix (Fin 2) (Fin 2) ℂ),
      IsFundamentalSymmetry J ∧ IsJSelfadjoint J A ∧ Aᴴ * A ≠ A * Aᴴ := by
  let J : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 0)
  refine ⟨J, A, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J, A, Matrix.mul_apply]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    have hval : (Aᴴ * A) 0 1 = (A * Aᴴ) 0 1 := h01
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, A,
      Matrix.of_apply] at hval
    norm_num at hval

end Papers.arxiv_2608_29823
