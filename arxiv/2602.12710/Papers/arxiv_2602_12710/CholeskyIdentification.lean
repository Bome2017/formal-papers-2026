module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_12710.GlobalVAR
public import Papers.arxiv_2602_12710.MatrixAutoregression
public import Papers.arxiv_2602_12710.Rearrangement
public import Papers.arxiv_2602_12710.SeparableWhiteNoise
public import Papers.arxiv_2602_12710.TriangularGVAR
public import TauCeti.Analysis.Matrix.LDL

import Mathlib.Order.Interval.Finset.Fin

/-!
# Reduced-Form Innovation Covariance and Cholesky Identification

This module formalizes the second-order innovation covariance and triangular Cholesky
identification theory linking Global Vector Autoregressive ($\mathrm{GVAR}$) models and multi-term
Matrix Autoregressive ($\mathrm{MAR}_j(p)$) models under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_12710.isVectorWhiteNoise_inv_mulVec_iff`,
  `Papers.arxiv_2602_12710.isVectorWhiteNoise_inv_mulVec_blockDiagRect_iff`: invertible
  transformation (`IsUnit G₀`) of centered second-order white noise and block-diagonal structural
  covariance $\Sigma_{\varobslash}$ into the reduced-form covariance
  $\mathcal{G}_0^{-1} \Sigma_{\varobslash} \mathcal{G}_0^{-\top}$.
* `Papers.arxiv_2602_12710.choleskyLowerFactor`,
  `Papers.arxiv_2602_12710.eq_choleskyLowerFactor_iff`: canonical unique lower-triangular
  positive-diagonal Cholesky factor $L L^\top = S$ constructed from Mathlib's `LDL` decomposition.
* `Papers.arxiv_2602_12710.posDef_blockDiagRect`,
  `Papers.arxiv_2602_12710.posDef_reducedFormCov_blockDiagRect`,
  `Papers.arxiv_2602_12710.IsUnitBlockLowerTriangular.isUnit`,
  `Papers.arxiv_2602_12710.IsUnitBlockLowerTriangular.inv`: positive definiteness of reduced-form
  innovation covariance and closure of unit block lower-triangular matrices under inversion.
* `Papers.arxiv_2602_12710.reindex_finProdFinEquiv_eq_choleskyLowerFactor`,
  `Papers.arxiv_2602_12710.IsUnitBlockLowerTriangular.reindex_toLex_eq_choleskyLowerFactor`,
  `Papers.arxiv_2602_12710.cholesky_block_recovery`,
  `Papers.arxiv_2602_12710.triangular_gvar_cholesky_recovery`,
  `Papers.arxiv_2602_12710.cholesky_identifies_G0_and_Sigma`: uniqueness of the lower-triangular
  positive-diagonal Cholesky factor $\mathcal{G}_0^{-1} \Sigma_{\varobslash}^{1/2}$ under
  triangular weights, exact blockwise recovery of $\Sigma_{\varobslash}$ and $\mathcal{G}_0$, and
  injective parameter identification.
* `Papers.arxiv_2602_12710.exists_joint_gvar_mar_cholesky_model`: joint non-degenerate stochastic
  witness on a nontrivial probability space with $N = 3$ regions, $M = 2$ variables, lag $p = 1$,
  and heterogeneous regional innovation covariances.

## Source correspondence

Corresponds to Kidik and Bauer, `arXiv:2602.12710v1`, `main.tex`,
Section 4 (lines 468–478).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix hiding IsBlockLowerTriangular isBlockLowerTriangular_def isBlockLowerTriangular_iff
  isBlockLowerTriangular_zero isBlockLowerTriangular_one
open MeasureTheory
open scoped Kronecker ProbabilityTheory

namespace Papers.arxiv_2602_12710

/-! ### 1. Reduced-Form Innovation Covariance -/

section ReducedFormCovariance

/-- Equivalence between structural white noise `u` with covariance `Sigma_u` and reduced-form white
noise `G₀⁻¹ *ᵥ u` with covariance `G₀⁻¹ * Sigma_u * (G₀⁻¹)ᵀ` when `IsUnit G₀`. -/
theorem isVectorWhiteNoise_inv_mulVec_iff {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    {u : ℤ → Ω → ι → ℝ} {Sigma_u : Matrix ι ι ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G₀ : Matrix ι ι ℝ} (hG0 : IsUnit G₀) :
    IsVectorWhiteNoise (fun t ω ↦ G₀⁻¹ *ᵥ u t ω) (G₀⁻¹ * Sigma_u * (G₀⁻¹)ᵀ) μ ↔
      IsVectorWhiteNoise u Sigma_u μ := by
  have hdet : IsUnit G₀.det := (Matrix.isUnit_iff_isUnit_det G₀).mp hG0
  refine ⟨fun hhat ↦ ?_, fun hu ↦ hu.mulVec G₀⁻¹⟩
  have hback := hhat.mulVec G₀
  have hproc : (fun t ω ↦ G₀ *ᵥ (G₀⁻¹ *ᵥ u t ω)) = u := by
    ext t ω i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G₀ hdet, Matrix.one_mulVec]
  have hcov : G₀ * (G₀⁻¹ * Sigma_u * (G₀⁻¹)ᵀ) * G₀ᵀ = Sigma_u := by
    calc
      G₀ * (G₀⁻¹ * Sigma_u * (G₀⁻¹)ᵀ) * G₀ᵀ
        = (G₀ * G₀⁻¹) * Sigma_u * (G₀ * G₀⁻¹)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Sigma_u := by
            rw [Matrix.mul_nonsing_inv G₀ hdet, Matrix.one_mul, Matrix.transpose_one,
              Matrix.mul_one]
  rwa [hproc, hcov] at hback

/-- Block-diagonal structural covariance equivalence: when `IsUnit G₀` and
$\mathbb{V}(u_t) = \Sigma_{\varobslash} = \mathrm{blockDiagRect}(\Omega_{\mathrm{reg}})$, the
reduced-form innovation $\mathcal{G}_0^{-1} u_t$ is centered vector white noise with covariance
$\mathcal{G}_0^{-1} \Sigma_{\varobslash} \mathcal{G}_0^{-\top}$ if and only if $u_t$ is centered
vector white noise with covariance $\Sigma_{\varobslash}$. -/
theorem isVectorWhiteNoise_inv_mulVec_blockDiagRect_iff {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {u : ℤ → Ω → n × m → ℝ} {Ωreg : n → Matrix m m ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G₀ : Matrix (n × m) (n × m) ℝ} (hG0 : IsUnit G₀) :
    IsVectorWhiteNoise (fun t ω ↦ G₀⁻¹ *ᵥ u t ω)
      (G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ) μ ↔
      IsVectorWhiteNoise u (Matrix.blockDiagRect Ωreg) μ :=
  isVectorWhiteNoise_inv_mulVec_iff hG0

end ReducedFormCovariance

/-! ### 2. Canonical Lower-Triangular Positive-Diagonal Cholesky Factor -/

section CholeskyFactor

/-- Canonical lower-triangular positive-diagonal Cholesky factor $L$ of a finite-dimensional real
positive-definite matrix $S$ satisfying $L L^\top = S$, constructed from Mathlib's `LDL`
decomposition $S = L_{\mathrm{LDL}} D L_{\mathrm{LDL}}^\top$ as
$L = L_{\mathrm{LDL}} \sqrt{D}$. -/
noncomputable def choleskyLowerFactor {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i)

/-- Definitional expansion of `choleskyLowerFactor` when `LocallyFiniteOrderBot ι` is present. -/
theorem choleskyLowerFactor_eq_ldl {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyLowerFactor hS =
      LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i) := by
  have hsub :
      LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp) =
        ‹LocallyFiniteOrderBot ι› :=
    Subsingleton.elim _ _
  dsimp only [choleskyLowerFactor]
  rw [hsub]

/-- `choleskyLowerFactor hS` is lower triangular. -/
theorem isLowerTriangular_choleskyLowerFactor {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (choleskyLowerFactor hS).IsLowerTriangular := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  exact (LDL.isLowerTriangular_lower hS).mul (Matrix.blockTriangular_diagonal _)

/-- Every diagonal entry of `choleskyLowerFactor hS` is strictly positive. -/
theorem choleskyLowerFactor_diag_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < choleskyLowerFactor hS i i := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  rw [choleskyLowerFactor, Matrix.mul_diagonal]
  simpa only [LDL.lower_apply_diag hS i, one_mul] using
    Real.sqrt_pos.mpr (LDL.diagEntries_pos hS i)

/-- Cholesky Gram identity: `choleskyLowerFactor hS * (choleskyLowerFactor hS)ᵀ = S`. -/
@[simp, grind =]
theorem choleskyLowerFactor_mul_transpose {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyLowerFactor hS * (choleskyLowerFactor hS)ᵀ = S := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  have hdsq : Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) = LDL.diag hS := by
    change Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) =
      Matrix.diagonal (LDL.diagEntries hS)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (LDL.diagEntries_pos hS i).le
  calc
    choleskyLowerFactor hS * (choleskyLowerFactor hS)ᵀ
      = LDL.lower hS *
          (Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i))) *
          (LDL.lower hS)ᵀ := by
          simp only [choleskyLowerFactor, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = S := by
          rw [hdsq]
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS

/-- **Uniqueness characterization of `choleskyLowerFactor`**: `L = choleskyLowerFactor hS` iff `L`
is lower triangular, has positive diagonal, and `L * Lᵀ = S`. -/
theorem eq_choleskyLowerFactor_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S L : Matrix ι ι ℝ} (hS : S.PosDef) :
    L = choleskyLowerFactor hS ↔
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨isLowerTriangular_choleskyLowerFactor hS, choleskyLowerFactor_diag_pos hS,
      choleskyLowerFactor_mul_transpose hS⟩
  · rintro ⟨hLtri, hLpos, hLL⟩
    exact hLtri.eq_of_mul_transpose_self_eq (isLowerTriangular_choleskyLowerFactor hS)
      hLpos (choleskyLowerFactor_diag_pos hS)
      (hLL.trans (choleskyLowerFactor_mul_transpose hS).symm)

/-- `choleskyLowerFactor hS` has positive determinant and is invertible (`IsUnit`). -/
theorem isUnit_choleskyLowerFactor {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (choleskyLowerFactor hS) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_choleskyLowerFactor hS),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyLowerFactor_diag_pos hS i).ne'

end CholeskyFactor

/-! ### 3. Block-Diagonal Positive Definiteness and Unit Block Lower-Triangular Inverses -/

section BlockCholeskyIdent

/-- A regional block-diagonal matrix `Matrix.blockDiagRect Ωreg` is positive definite whenever
every regional block `Ωreg i` is positive definite. -/
theorem posDef_blockDiagRect {n m : Type*} [Finite n] [DecidableEq n] [Finite m]
    {Ωreg : n → Matrix m m ℝ} (hΩ : ∀ i : n, (Ωreg i).PosDef) :
    (Matrix.blockDiagRect Ωreg).PosDef := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have _ : Fintype m := Fintype.ofFinite m
  let _ : LinearOrder m := Equiv.linearOrder (Fintype.equivFin m)
  let Lreg : n → Matrix m m ℝ := fun i ↦ choleskyLowerFactor (hΩ i)
  have hunit : IsUnit (Matrix.blockDiagRect Lreg) :=
    (isUnit_blockDiagRect_iff Lreg).mpr fun i ↦ isUnit_choleskyLowerFactor (hΩ i)
  have hgram :
      Matrix.blockDiagRect Lreg * (Matrix.blockDiagRect Lreg)ᵀ = Matrix.blockDiagRect Ωreg := by
    rw [Matrix.blockDiagRect_transpose, Matrix.blockDiagRect_mul]
    congr 1
    funext i
    exact choleskyLowerFactor_mul_transpose (hΩ i)
  rw [← hgram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit hunit)

/-- Whenever `IsUnit G₀` and every regional covariance `Ωreg i` is positive definite, the
reduced-form innovation covariance `G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ` is positive
definite. -/
theorem posDef_reducedFormCov_blockDiagRect {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {G₀ : Matrix (n × m) (n × m) ℝ} (hG0 : IsUnit G₀)
    {Ωreg : n → Matrix m m ℝ} (hΩ : ∀ i : n, (Ωreg i).PosDef) :
    (G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ).PosDef := by
  have hinv_unit : IsUnit G₀⁻¹ := isUnit_nonsing_inv_iff.mpr hG0
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_blockDiagRect hΩ).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hinv_unit)

private lemma one_sub_isStrictlyBlockLowerTriangular {n m R : Type*}
    [LinearOrder n] [DecidableEq m] [Ring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    IsStrictlyBlockLowerTriangular (1 - G) := by
  rw [isStrictlyBlockLowerTriangular_iff]
  intro i j v₁ v₂ hij
  rw [Matrix.sub_apply]
  rcases lt_or_eq_of_le hij with hlt | rfl
  · rw [Matrix.one_apply_ne (fun h ↦ hlt.ne (congr_arg Prod.fst h)),
      isBlockLowerTriangular_iff G |>.mp hG.isBlockLowerTriangular i j v₁ v₂ hlt, sub_zero]
  · rw [(isUnitBlockLowerTriangular_iff G |>.mp hG).2 i v₁ v₂,
      (isUnitBlockLowerTriangular_iff (1 : Matrix (n × m) (n × m) R) |>.mp
        isUnitBlockLowerTriangular_one).2 i v₁ v₂, sub_self]

/-- Every `IsUnitBlockLowerTriangular` matrix over a commutative ring is invertible (`IsUnit`). -/
theorem IsUnitBlockLowerTriangular.isUnit {n m R : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [CommRing R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    IsUnit G := by
  rw [Matrix.isUnit_iff_isUnit_det, hG.det_eq_one]
  exact isUnit_one

/-- The inverse of any `IsUnitBlockLowerTriangular` matrix is again `IsUnitBlockLowerTriangular`. -/
theorem IsUnitBlockLowerTriangular.inv {n m R : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [CommRing R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    IsUnitBlockLowerTriangular G⁻¹ := by
  let L := 1 - G
  have hL : IsStrictlyBlockLowerTriangular L := one_sub_isStrictlyBlockLowerTriangular hG
  have hnil : L ^ Fintype.card n = 0 := hL.pow_card_eq_zero
  have hG_eq : G = 1 - L := by simp [L]
  have hinv : G⁻¹ = ∑ k ∈ Finset.range (Fintype.card n), L ^ k := by
    apply Matrix.inv_eq_right_inv
    rw [hG_eq]
    have hgeom : ∀ K : ℕ, (1 - L) * (∑ k ∈ Finset.range K, L ^ k) = 1 - L ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
    rw [hgeom, hnil, sub_zero]
  rw [hinv]
  exact hL.isUnitBlockLowerTriangular_geom_sum

/-- Extracting the `(i, i)` regional block of `G * Matrix.blockDiagRect D` when
`IsUnitBlockLowerTriangular G` recovers `D i` directly. -/
@[simp, grind =]
theorem IsUnitBlockLowerTriangular.kroneckerBlock_mul_blockDiagRect_same {n m R : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G)
    (D : n → Matrix m m R) (i : n) :
    kroneckerBlock (G * Matrix.blockDiagRect D) i i = D i := by
  ext v₁ v₂
  rw [kroneckerBlock_apply, hG.mul_blockDiagRect_apply_same D i v₁ v₂]

/-! ### 4. Triangular GVAR Cholesky Factorization and Parameter Recovery -/

/-- Gram factorization `(G₀⁻¹ * Matrix.blockDiagRect Lreg) * (G₀⁻¹ * Matrix.blockDiagRect Lreg)ᵀ =
G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ` where `Lreg i = choleskyLowerFactor (hΩ i)`. -/
theorem reducedFormCov_eq_mul_transpose_cholesky {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [LinearOrder m]
    (G₀ : Matrix (n × m) (n × m) ℝ)
    {Ωreg : n → Matrix m m ℝ} (hΩ : ∀ i : n, (Ωreg i).PosDef) :
    (G₀⁻¹ * Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i))) *
        (G₀⁻¹ * Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i)))ᵀ =
      G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ := by
  calc
    (G₀⁻¹ * Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i))) *
        (G₀⁻¹ * Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i)))ᵀ
      = G₀⁻¹ * (Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i)) *
          (Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i)))ᵀ) * (G₀⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ := by
          rw [Matrix.blockDiagRect_transpose, Matrix.blockDiagRect_mul]
          congr 2; congr 1; funext i
          exact choleskyLowerFactor_mul_transpose (hΩ i)

/-- **Triangular GVAR Cholesky Factorization Theorem** (`finProdFinEquiv`): under
`IsTriangularWeight ω` and positive-definite `Ωreg`, `(G₀⁻¹ * Matrix.blockDiagRect Lreg)` reindexed
via `finProdFinEquiv` is the unique Cholesky factor of the reindexed reduced-form innovation
covariance. -/
theorem reindex_finProdFinEquiv_eq_choleskyLowerFactor {N M S : ℕ}
    (B₀ : Fin N → Matrix (Fin M) (Fin S) ℝ)
    {ω : Fin N → Fin N → ℝ} (hω : IsTriangularWeight ω)
    (tildeI : Matrix (Fin S) (Fin M) ℝ)
    {Ωreg : Fin N → Matrix (Fin M) (Fin M) ℝ} (hΩ : ∀ i : Fin N, (Ωreg i).PosDef) :
    let G₀ := structuralG0 B₀ (gvarLinkMatrix ω tildeI)
    let Lreg := fun i : Fin N ↦ choleskyLowerFactor (hΩ i)
    let hPos : ((G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ).reindex
        finProdFinEquiv finProdFinEquiv).PosDef :=
      (posDef_reducedFormCov_blockDiagRect
        (isUnit_structuralG0_of_isTriangularWeight B₀ hω tildeI) hΩ).submatrix
        finProdFinEquiv.symm.injective
    (G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex finProdFinEquiv finProdFinEquiv =
      choleskyLowerFactor hPos := by
  intro G₀ Lreg hPos
  have hGinv : IsUnitBlockLowerTriangular G₀⁻¹ :=
    isUnitBlockLowerTriangular_structuralG0_inv B₀ hω tildeI
  obtain ⟨htri, hdiag⟩ := hGinv.isLowerTriangular_and_diag_pos_reindex_finProdFinEquiv
    (fun i ↦ isLowerTriangular_choleskyLowerFactor (hΩ i))
    (fun i v ↦ choleskyLowerFactor_diag_pos (hΩ i) v)
  rw [eq_choleskyLowerFactor_iff hPos]
  refine ⟨htri, hdiag, ?_⟩
  have hmul :
      ((G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex finProdFinEquiv finProdFinEquiv) *
        ((G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex finProdFinEquiv finProdFinEquiv)ᵀ =
      ((G₀⁻¹ * Matrix.blockDiagRect Lreg) * (G₀⁻¹ * Matrix.blockDiagRect Lreg)ᵀ).reindex
        finProdFinEquiv finProdFinEquiv := by
    ext k₁ k₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact finProdFinEquiv.symm.sum_comp fun p ↦
      (G₀⁻¹ * Matrix.blockDiagRect Lreg) (finProdFinEquiv.symm k₁) p *
        (G₀⁻¹ * Matrix.blockDiagRect Lreg) (finProdFinEquiv.symm k₂) p
  rw [hmul, reducedFormCov_eq_mul_transpose_cholesky G₀ hΩ]

/-- Lexicographic (`toLex`) formulation of the triangular Cholesky factorization theorem. -/
theorem IsUnitBlockLowerTriangular.reindex_toLex_eq_choleskyLowerFactor {n m : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m]
    {G₀ : Matrix (n × m) (n × m) ℝ} (hG0 : IsUnitBlockLowerTriangular G₀)
    {Ωreg : n → Matrix m m ℝ} (hΩ : ∀ i : n, (Ωreg i).PosDef) :
    let Lreg := fun i : n ↦ choleskyLowerFactor (hΩ i)
    let hPos : ((G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ).reindex toLex toLex).PosDef :=
      (posDef_reducedFormCov_blockDiagRect hG0.isUnit hΩ).submatrix ofLex.injective
    (G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex toLex toLex = choleskyLowerFactor hPos := by
  intro Lreg hPos
  have hGinv : IsUnitBlockLowerTriangular G₀⁻¹ := hG0.inv
  have htri := hGinv.isLowerTriangular_mul_blockDiagRect_reindex_toLex
    (fun i ↦ isLowerTriangular_choleskyLowerFactor (hΩ i))
  have hdiag := hGinv.diag_pos_mul_blockDiagRect_reindex_toLex
    (fun i v ↦ choleskyLowerFactor_diag_pos (hΩ i) v)
  rw [eq_choleskyLowerFactor_iff hPos]
  refine ⟨htri, hdiag, ?_⟩
  have hmul :
      ((G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex toLex toLex) *
        ((G₀⁻¹ * Matrix.blockDiagRect Lreg).reindex toLex toLex)ᵀ =
      ((G₀⁻¹ * Matrix.blockDiagRect Lreg) * (G₀⁻¹ * Matrix.blockDiagRect Lreg)ᵀ).reindex
        toLex toLex := by
    ext x₁ x₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact ofLex.sum_comp fun p ↦
      (G₀⁻¹ * Matrix.blockDiagRect Lreg) (ofLex x₁) p *
        (G₀⁻¹ * Matrix.blockDiagRect Lreg) (ofLex x₂) p
  rw [hmul, reducedFormCov_eq_mul_transpose_cholesky G₀ hΩ]

/-- **Exact Cholesky block recovery** of $\Sigma_{\varobslash}^{1/2}$, $\Sigma_{\varobslash}$,
$\mathcal{G}_0^{-1}$, and $\mathcal{G}_0$ from $C = \mathcal{G}_0^{-1} \Sigma_{\varobslash}^{1/2}$
whenever `IsUnitBlockLowerTriangular G₀`. -/
theorem cholesky_block_recovery {n m : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m]
    {G₀ : Matrix (n × m) (n × m) ℝ} (hG0 : IsUnitBlockLowerTriangular G₀)
    {Ωreg : n → Matrix m m ℝ} (hΩ : ∀ i : n, (Ωreg i).PosDef) :
    let Lreg := fun i : n ↦ choleskyLowerFactor (hΩ i)
    let C := G₀⁻¹ * Matrix.blockDiagRect Lreg
    (∀ i : n, kroneckerBlock C i i = Lreg i) ∧
    Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i) = Matrix.blockDiagRect Lreg ∧
    (∀ i : n, kroneckerBlock C i i * (kroneckerBlock C i i)ᵀ = Ωreg i) ∧
    Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i) *
      (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))ᵀ = Matrix.blockDiagRect Ωreg ∧
    C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹ = G₀⁻¹ ∧
    (C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹)⁻¹ = G₀ := by
  intro Lreg C
  have hGinv : IsUnitBlockLowerTriangular G₀⁻¹ := hG0.inv
  have hblk : ∀ i : n, kroneckerBlock C i i = Lreg i :=
    fun i ↦ hGinv.kroneckerBlock_mul_blockDiagRect_same Lreg i
  have hfun : (fun i : n ↦ kroneckerBlock C i i) = Lreg := funext hblk
  have hunitL : IsUnit (Matrix.blockDiagRect Lreg) :=
    (isUnit_blockDiagRect_iff Lreg).mpr fun i ↦ isUnit_choleskyLowerFactor (hΩ i)
  have hdetL : IsUnit (Matrix.blockDiagRect Lreg).det := (Matrix.isUnit_iff_isUnit_det _).mp hunitL
  have hdetG : IsUnit G₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hG0.isUnit
  have hrecGinv : C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹ = G₀⁻¹ := by
    rw [hfun]
    change (G₀⁻¹ * Matrix.blockDiagRect Lreg) * (Matrix.blockDiagRect Lreg)⁻¹ = G₀⁻¹
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetL, Matrix.mul_one]
  refine ⟨hblk, by rw [hfun], fun i ↦ ?_, ?_, hrecGinv, ?_⟩
  · rw [hblk i]
    exact choleskyLowerFactor_mul_transpose (hΩ i)
  · rw [hfun, Matrix.blockDiagRect_transpose, Matrix.blockDiagRect_mul]
    congr 1; funext i
    exact choleskyLowerFactor_mul_transpose (hΩ i)
  · rw [hrecGinv, Matrix.nonsing_inv_nonsing_inv G₀ hdetG]

/-- Specialization of `cholesky_block_recovery` directly to a triangular GVAR. -/
theorem triangular_gvar_cholesky_recovery {N M S : ℕ}
    (B₀ : Fin N → Matrix (Fin M) (Fin S) ℝ)
    {ω : Fin N → Fin N → ℝ} (hω : IsTriangularWeight ω)
    (tildeI : Matrix (Fin S) (Fin M) ℝ)
    {Ωreg : Fin N → Matrix (Fin M) (Fin M) ℝ} (hΩ : ∀ i : Fin N, (Ωreg i).PosDef) :
    let G₀ := structuralG0 B₀ (gvarLinkMatrix ω tildeI)
    let Lreg := fun i : Fin N ↦ choleskyLowerFactor (hΩ i)
    let C := G₀⁻¹ * Matrix.blockDiagRect Lreg
    (∀ i : Fin N, kroneckerBlock C i i = Lreg i) ∧
    Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i) = Matrix.blockDiagRect Lreg ∧
    C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹ = G₀⁻¹ ∧
    (C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹)⁻¹ = G₀ := by
  obtain ⟨h1, h2, _, _, h5, h6⟩ :=
    cholesky_block_recovery (isUnitBlockLowerTriangular_structuralG0 B₀ hω tildeI) hΩ
  exact ⟨h1, h2, h5, h6⟩

/-- **Injective Cholesky Identification Theorem**: if `(G₁, Ω₁)` and `(G₂, Ω₂)` satisfy
`IsUnitBlockLowerTriangular` and positive-definiteness with equal reduced-form innovation
covariance `G₁⁻¹ * Matrix.blockDiagRect Ω₁ * (G₁⁻¹)ᵀ = G₂⁻¹ * Matrix.blockDiagRect Ω₂ * (G₂⁻¹)ᵀ`,
then `G₁ = G₂` and `Ω₁ = Ω₂`. -/
theorem cholesky_identifies_G0_and_Sigma {n m : Type*}
    [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m]
    {G₁ G₂ : Matrix (n × m) (n × m) ℝ}
    {Ω₁ Ω₂ : n → Matrix m m ℝ}
    (hG₁ : IsUnitBlockLowerTriangular G₁) (hG₂ : IsUnitBlockLowerTriangular G₂)
    (hΩ₁ : ∀ i : n, (Ω₁ i).PosDef) (hΩ₂ : ∀ i : n, (Ω₂ i).PosDef)
    (hcov :
      G₁⁻¹ * Matrix.blockDiagRect Ω₁ * (G₁⁻¹)ᵀ = G₂⁻¹ * Matrix.blockDiagRect Ω₂ * (G₂⁻¹)ᵀ) :
    G₁ = G₂ ∧ Ω₁ = Ω₂ := by
  let L₁ := fun i : n ↦ choleskyLowerFactor (hΩ₁ i)
  let L₂ := fun i : n ↦ choleskyLowerFactor (hΩ₂ i)
  let C₁ := G₁⁻¹ * Matrix.blockDiagRect L₁
  let C₂ := G₂⁻¹ * Matrix.blockDiagRect L₂
  have htri₁ := hG₁.inv.isLowerTriangular_mul_blockDiagRect_reindex_toLex
    (fun i ↦ isLowerTriangular_choleskyLowerFactor (hΩ₁ i))
  have htri₂ := hG₂.inv.isLowerTriangular_mul_blockDiagRect_reindex_toLex
    (fun i ↦ isLowerTriangular_choleskyLowerFactor (hΩ₂ i))
  have hpos₁ := hG₁.inv.diag_pos_mul_blockDiagRect_reindex_toLex
    (fun i v ↦ choleskyLowerFactor_diag_pos (hΩ₁ i) v)
  have hpos₂ := hG₂.inv.diag_pos_mul_blockDiagRect_reindex_toLex
    (fun i v ↦ choleskyLowerFactor_diag_pos (hΩ₂ i) v)
  have hmul_toLex : ∀ M : Matrix (n × m) (n × m) ℝ,
      (M.reindex toLex toLex) * (M.reindex toLex toLex)ᵀ = (M * Mᵀ).reindex toLex toLex := by
    intro M; ext x₁ x₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact ofLex.sum_comp fun p ↦ M (ofLex x₁) p * M (ofLex x₂) p
  have hgram_eq :
      (C₁.reindex toLex toLex) * (C₁.reindex toLex toLex)ᵀ =
        (C₂.reindex toLex toLex) * (C₂.reindex toLex toLex)ᵀ := by
    rw [hmul_toLex C₁, hmul_toLex C₂,
      reducedFormCov_eq_mul_transpose_cholesky G₁ hΩ₁,
      reducedFormCov_eq_mul_transpose_cholesky G₂ hΩ₂, hcov]
  have hC_lex : C₁.reindex toLex toLex = C₂.reindex toLex toLex :=
    htri₁.eq_of_mul_transpose_self_eq htri₂ hpos₁ hpos₂ hgram_eq
  have hC : C₁ = C₂ := by
    ext p q
    exact congr_fun (congr_fun hC_lex (toLex p)) (toLex q)
  obtain ⟨_, _, hΩrec₁, _, _, hGrec₁⟩ := cholesky_block_recovery hG₁ hΩ₁
  obtain ⟨_, _, hΩrec₂, _, _, hGrec₂⟩ := cholesky_block_recovery hG₂ hΩ₂
  have hG_eq : G₁ = G₂ := by
    rw [← hGrec₁, ← hGrec₂]
    change (C₁ * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C₁ i i))⁻¹)⁻¹ =
      (C₂ * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C₂ i i))⁻¹)⁻¹
    rw [hC]
  have hΩ_eq : Ω₁ = Ω₂ := by
    funext i
    rw [← hΩrec₁ i, ← hΩrec₂ i]
    have hblk : kroneckerBlock C₁ i i = kroneckerBlock C₂ i i :=
      congr_arg (fun M ↦ kroneckerBlock M i i) hC
    change kroneckerBlock C₁ i i * (kroneckerBlock C₁ i i)ᵀ =
      kroneckerBlock C₂ i i * (kroneckerBlock C₂ i i)ᵀ
    rw [hblk]
  exact ⟨hG_eq, hΩ_eq⟩

end BlockCholeskyIdent

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma nilpotent_reducedForm_fin3_fin2
    (B₀ A₀ B₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    {ω : Fin 3 → Fin 3 → ℝ} (hω : IsTriangularWeight ω)
    (hA₀ : ∀ i : Fin 3, (A₀ i).IsLowerTriangular ∧ ∀ v : Fin 2, A₀ i v v = 0) :
    (reducedFormLagMatrix B₀ A₀ B₁ (gvarLinkMatrix ω 1)) ^ 6 = 0 := by
  let W := gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let G₀ := structuralG0 B₀ W
  let S₁ := structuralLagMatrix A₀ B₁ W
  let Φ := reducedFormLagMatrix B₀ A₀ B₁ W
  let e : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  let Φf : Matrix (Fin 6) (Fin 6) ℝ := Φ.reindex e e
  have hGinv : IsUnitBlockLowerTriangular G₀⁻¹ :=
    isUnitBlockLowerTriangular_structuralG0_inv B₀ hω 1
  have hGtri : (G₀⁻¹.reindex e e).IsLowerTriangular :=
    (hGinv.isLowerTriangular_reindex_finProdFinEquiv).1
  have hStri : (S₁.reindex e e).IsLowerTriangular := by
    intro k₁ k₂ hk
    have hlex : toLex (e.symm k₁) < toLex (e.symm k₂) := by
      rwa [← finProdFinEquiv_lt_iff, e.apply_symm_apply, e.apply_symm_apply]
    obtain ⟨⟨i₁, v₁⟩, rfl⟩ := e.surjective k₁
    obtain ⟨⟨i₂, v₂⟩, rfl⟩ := e.surjective k₂
    simp only [e.symm_apply_apply] at hlex ⊢
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    change structuralLagMatrix A₀ B₁ W (i₁, v₁) (i₂, v₂) = 0
    rw [structuralLagMatrix_apply]
    rcases Prod.Lex.toLex_lt_toLex.mp hlex with hij | ⟨rfl, hv⟩
    · rw [blockDiagRect_apply_of_ne _ _ _ hij.ne,
        isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix B₁ hω 1 i₁ i₂ v₁ v₂ hij.le,
        add_zero]
    · rw [blockDiagRect_apply_same, (hA₀ i₁).1 hv,
        isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix B₁ hω 1 i₁ i₁ v₁ v₂ le_rfl,
        add_zero]
  have hSdiag : ∀ k : Fin 6, (S₁.reindex e e) k k = 0 := by
    intro k
    obtain ⟨⟨i, v⟩, rfl⟩ := e.surjective k
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply]
    change structuralLagMatrix A₀ B₁ W (i, v) (i, v) = 0
    rw [structuralLagMatrix_apply, blockDiagRect_apply_same, (hA₀ i).2 v,
      isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix B₁ hω 1 i i v v le_rfl,
      add_zero]
  have hΦmul : Φf = (G₀⁻¹.reindex e e) * (S₁.reindex e e) := by
    ext k₁ k₂
    simp only [Φf, Φ, reducedFormLagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mul_apply]
    exact e.symm.sum_comp fun p ↦ G₀⁻¹ (e.symm k₁) p * S₁ p (e.symm k₂)
  have hΦtri : Φf.IsLowerTriangular := by rw [hΦmul]; exact hGtri.mul hStri
  have hΦdiag : ∀ k : Fin 6, Φf k k = 0 := fun k ↦ by
    rw [hΦmul, Matrix.mul_apply_diag_of_isLowerTriangular hGtri hStri, hSdiag k, mul_zero]
  have hpow_t : (Φfᵀ) ^ 6 = 0 := by
    simpa only [Fintype.card_fin] using
      Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero (M := Φfᵀ)
        (fun i j hji ↦ by rw [Matrix.transpose_apply, hΦtri hji])
        (fun k ↦ by rw [Matrix.transpose_apply, hΦdiag k])
  have hpow_f : Φf ^ 6 = 0 := by
    rw [← Matrix.transpose_pow] at hpow_t
    simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
      congr_arg Matrix.transpose hpow_t
  let reEq := Matrix.reindexRingEquiv ℝ e
  exact reEq.injective ((map_pow reEq Φ 6).trans (hpow_f.trans (map_zero reEq).symm))

/-- **Joint Intended-Domain Non-Vacuity Theorem**: constructs a concrete `N = 3`, `M = 2`, `p = 1`
stochastic model on a nontrivial probability space `(Ω, μ)` with heterogeneous positive-definite
`Ωreg`, nonzero triangular `ω`, `G₀ ≠ 1`, joint regional/stacked GVAR and reduced-form
$\mathrm{MAR}_j(1)$ equations, reduced-form innovation white noise with positive-definite
covariance, and exact Cholesky recovery of `Ωreg` and `G₀`. -/
theorem exists_joint_gvar_mar_cholesky_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (Ωreg : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (ω : Fin 3 → Fin 3 → ℝ)
      (A : Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (Ahat : Fin 1 → Fin ((min 2 3) ^ 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Bhat : Fin 1 → Fin ((min 2 3) ^ 2) → Matrix (Fin 3) (Fin 3) ℝ)
      (U Uhat Y : ℤ → Ω → Matrix (Fin 2) (Fin 3) ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
      (∀ i : Fin 3, (Ωreg i).PosDef) ∧
      IsTriangularWeight ω ∧ ω ≠ 0 ∧
      A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ B 1 ≠ 0 ∧
      structuralG0 (B 0) (gvarLinkMatrix ω 1) ≠ 1 ∧
      IsVectorWhiteNoise (fun t ω' ↦ (U t ω').vec) (Matrix.blockDiagRect Ωreg) μ ∧
      (∀ ω' : Ω, SatisfiesRegionalGVAR A B (fun t ↦ Y t ω')
        (starVarHom ω 1 (fun t ↦ Y t ω')) (fun t ↦ U t ω')) ∧
      (∀ ω' : Ω, SatisfiesStackedGVAR A B (fun t ↦ (Y t ω').vec)
        (fun t ↦ gvarLinkMatrix ω 1 *ᵥ (Y t ω').vec) (fun t ↦ (U t ω').vec)) ∧
      (∀ ω' : Ω, SatisfiesMAR Ahat Bhat (fun t ↦ Uhat t ω') (fun t ↦ Y t ω')) ∧
      IsVectorWhiteNoise (fun t ω' ↦ (Uhat t ω').vec)
        ((structuralG0 (B 0) (gvarLinkMatrix ω 1))⁻¹ * Matrix.blockDiagRect Ωreg *
          ((structuralG0 (B 0) (gvarLinkMatrix ω 1))⁻¹)ᵀ) μ ∧
      ((structuralG0 (B 0) (gvarLinkMatrix ω 1))⁻¹ * Matrix.blockDiagRect Ωreg *
        ((structuralG0 (B 0) (gvarLinkMatrix ω 1))⁻¹)ᵀ).PosDef ∧
      (∀ hΩ : ∀ i : Fin 3, (Ωreg i).PosDef,
        let G₀ := structuralG0 (B 0) (gvarLinkMatrix ω 1)
        let C := G₀⁻¹ * Matrix.blockDiagRect (fun i ↦ choleskyLowerFactor (hΩ i))
        (∀ i : Fin 3, kroneckerBlock C i i * (kroneckerBlock C i i)ᵀ = Ωreg i) ∧
        (C * (Matrix.blockDiagRect (fun i ↦ kroneckerBlock C i i))⁻¹)⁻¹ = G₀) := by
  let Ωreg : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ ((i.1 : ℝ) + 1) • 1
  have hΩ : ∀ i : Fin 3, (Ωreg i).PosDef := fun i ↦ Matrix.PosDef.one.smul (by positivity)
  let ω : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ (j = 0 ∨ j = 1) then (1 / 2 : ℝ) else 0
  have hω : IsTriangularWeight ω := by
    rw [isTriangularWeight_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ω] at hij ⊢
  have hω_ne : ω ≠ 0 := fun h0 ↦ by have h10 := congr_fun (congr_fun h0 1) 0; simp [ω] at h10
  let N₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  have hN₂_ne : N₂ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun h 1) 0)
  have hN₂_tri : N₂.IsLowerTriangular ∧ ∀ v : Fin 2, N₂ v v = 0 := by
    refine ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      · exact absurd huv (by decide)
      · rfl
      · exact absurd huv (by decide)
      · exact absurd huv (by decide)
    · fin_cases v <;> simp [N₂]
  let A : Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ N₂
  let B : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun l _ ↦ if l = 0 then 1 else N₂
  have hA0_ne : A 0 ≠ 0 := fun h ↦ hN₂_ne (congr_fun h 0)
  have hB0_ne : B 0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congr_fun (congr_fun h 0) 0) 0)
  have hB1_ne : B 1 ≠ 0 := fun h ↦ hN₂_ne (congr_fun h 0)
  let W := gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let G₀ := structuralG0 (B 0) W
  have hG0_unit : IsUnit G₀ := isUnit_structuralG0_of_isTriangularWeight (B 0) hω 1
  have hG0_ne_one : G₀ ≠ 1 := by
    intro h1
    have hentry := congr_fun (congr_fun h1 (1, 0)) (0, 0)
    have hne : ((1 : Fin 3), (0 : Fin 2)) ≠ (0, 0) := by decide
    simp [G₀, W, B, ω, structuralG0_apply, Matrix.one_apply_ne hne] at hentry
  let Φ₀ := reducedFormLagMatrix (B 0) (A 0) (B 1) W
  have hΦ_nil : Φ₀ ^ 6 = 0 :=
    nilpotent_reducedForm_fin3_fin2 (B 0) (A 0) (B 1) hω (fun _ ↦ hN₂_tri)
  obtain ⟨Ω, mΩ, μ, u, hnontriv, hprob, hu⟩ :=
    exists_isVectorWhiteNoise (posDef_blockDiagRect hΩ).posSemidef
  let U : ℤ → Ω → Matrix (Fin 2) (Fin 3) ℝ := fun t ω' ↦ Matrix.of fun v i ↦ u t ω' (i, v)
  let Uhat : ℤ → Ω → Matrix (Fin 2) (Fin 3) ℝ :=
    fun t ω' ↦ Matrix.of fun v i ↦ (G₀⁻¹ *ᵥ (U t ω').vec) (i, v)
  have hUhat_vec : ∀ t ω', (Uhat t ω').vec = G₀⁻¹ *ᵥ (U t ω').vec := fun _ _ ↦ rfl
  let y : ℤ → Ω → Fin 3 × Fin 2 → ℝ :=
    fun t ω' ↦ ∑ k ∈ Finset.range 6, (Φ₀ ^ k) *ᵥ (Uhat (t - (k : ℕ)) ω').vec
  let Y : ℤ → Ω → Matrix (Fin 2) (Fin 3) ℝ :=
    fun t ω' ↦ Matrix.of fun v i ↦ y t ω' (i, v)
  have hY_vec : ∀ t ω', (Y t ω').vec = y t ω' := fun _ _ ↦ rfl
  have hVAR_path : ∀ ω' : Ω, SatisfiesVAR (fun _ : Fin 1 ↦ Φ₀)
      (vecProcess (fun t ↦ Uhat t ω')) (vecProcess (fun t ↦ Y t ω')) := by
    intro ω'; rw [satisfiesVAR_iff]; intro t
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_add, Finset.sum_singleton, vecProcess_def, hY_vec]
    have hdist : ∀ K : ℕ,
        Φ₀ *ᵥ (∑ k ∈ Finset.range K, (Φ₀ ^ k) *ᵥ (Uhat (t - 1 - (k : ℕ)) ω').vec) =
          ∑ k ∈ Finset.range K, (Φ₀ ^ (k + 1)) *ᵥ (Uhat (t - ((k + 1 : ℕ) : ℤ)) ω').vec := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, Matrix.mulVec_add, ih, Finset.sum_range_succ,
            Matrix.mulVec_mulVec, ← pow_succ']
          have htsub : t - 1 - (K : ℤ) = t - ((K + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [htsub]
    have hsplit : y t ω' = (Uhat t ω').vec +
        ∑ k ∈ Finset.range 5, (Φ₀ ^ (k + 1)) *ᵥ (Uhat (t - ((k + 1 : ℕ) : ℤ)) ω').vec := by
      dsimp only [y]; rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, add_comm]
    have htail :
        (∑ k ∈ Finset.range 6, (Φ₀ ^ (k + 1)) *ᵥ (Uhat (t - ((k + 1 : ℕ) : ℤ)) ω').vec) =
          ∑ k ∈ Finset.range 5, (Φ₀ ^ (k + 1)) *ᵥ (Uhat (t - ((k + 1 : ℕ) : ℤ)) ω').vec := by
      rw [Finset.sum_range_succ, hΦ_nil, Matrix.zero_mulVec, add_zero]
    rw [show Φ₀ *ᵥ y (t - 1) ω' = _ from hdist 6, htail, hsplit, add_comm]
  have hStack_path : ∀ ω' : Ω, SatisfiesStackedGVAR A B (fun t ↦ (Y t ω').vec)
      (fun t ↦ gvarLinkMatrix ω 1 *ᵥ (Y t ω').vec) (fun t ↦ (U t ω').vec) := by
    intro ω'
    rw [satisfiesStackedGVAR_eq_lags_iff_reducedForm A B W (fun t ↦ (Y t ω').vec)
      (fun t ↦ (U t ω').vec) hG0_unit]
    intro t
    have hvar := satisfiesVAR_iff.mp (hVAR_path ω') t
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, CharP.cast_eq_zero,
      zero_add, Finset.sum_singleton, vecProcess_def, hUhat_vec] at hvar ⊢
    exact hvar
  have hReg_path : ∀ ω' : Ω, SatisfiesRegionalGVAR A B (fun t ↦ Y t ω')
      (starVarHom ω 1 (fun t ↦ Y t ω')) (fun t ↦ U t ω') := fun ω' ↦ by
    rw [satisfiesRegionalGVAR_iff_stacked]
    simpa only [vec_starVarHom_eq_gvarLinkMatrix_mulVec] using hStack_path ω'
  obtain ⟨Ahat₀, Bhat₀, hΦ₀_eq⟩ := exists_eq_sum_kronecker_min_sq Φ₀
  let Ahat : Fin 1 → Fin ((min 2 3) ^ 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Ahat₀
  let Bhat : Fin 1 → Fin ((min 2 3) ^ 2) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ Bhat₀
  have hmarLag : marLagMatrix Ahat Bhat = fun _ : Fin 1 ↦ Φ₀ := by
    funext r; fin_cases r; exact (marLagMatrix_def Ahat Bhat 0).trans hΦ₀_eq.symm
  have hMAR_path : ∀ ω' : Ω, SatisfiesMAR Ahat Bhat (fun t ↦ Uhat t ω') (fun t ↦ Y t ω') := by
    intro ω'; rw [satisfiesMAR_iff_satisfiesVAR_vec, hmarLag]; exact hVAR_path ω'
  have hU_wn : IsVectorWhiteNoise (fun t ω' ↦ (U t ω').vec) (Matrix.blockDiagRect Ωreg) μ := hu
  have hUhat_wn : IsVectorWhiteNoise (fun t ω' ↦ (Uhat t ω').vec)
      (G₀⁻¹ * Matrix.blockDiagRect Ωreg * (G₀⁻¹)ᵀ) μ := by
    have hvec_uhat : (fun t ω' ↦ (Uhat t ω').vec) = fun t ω' ↦ G₀⁻¹ *ᵥ (U t ω').vec := rfl
    rw [hvec_uhat]; exact (isVectorWhiteNoise_inv_mulVec_blockDiagRect_iff hG0_unit).mpr hU_wn
  refine ⟨Ω, mΩ, μ, Ωreg, ω, A, B, Ahat, Bhat, U, Uhat, Y,
    hnontriv, hprob, hΩ, hω, hω_ne, hA0_ne, hB0_ne, hB1_ne, hG0_ne_one,
    hU_wn, hReg_path, hStack_path, hMAR_path, hUhat_wn,
    posDef_reducedFormCov_blockDiagRect hG0_unit hΩ, fun hΩ' ↦ ?_⟩
  obtain ⟨_, _, hΩrec, _, _, hGrec⟩ :=
    cholesky_block_recovery (isUnitBlockLowerTriangular_structuralG0 (B 0) hω 1) hΩ'
  exact ⟨hΩrec, hGrec⟩

end NonVacuity

end Papers.arxiv_2602_12710
