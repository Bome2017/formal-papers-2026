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

public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import Papers.arxiv_2602_12710.BlockKroneckerBounds
public import Papers.arxiv_2602_12710.GlobalVAR
public import Papers.arxiv_2602_12710.MatrixAutoregression
public import Papers.arxiv_2602_12710.Rearrangement
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Links Between Global VAR Models and Multi-Term Matrix Autoregressions

This module formalizes the model-nesting and lag-matrix hierarchy links between Global Vector
Autoregressive ($\mathrm{GVAR}$) models, multi-term Matrix Autoregressive ($\mathrm{MAR}_j(p)$)
models, and unrestricted Vector Autoregressive ($\mathrm{VAR}(p)$) models under standard Lean
axioms. (Structural identification residuals, star-residual moment orthogonality, overidentification
counts, and alternating optimization descent are formalized in
`Papers.arxiv_2602_12710.StructuralIdentification`, and reduced-form innovation covariance and
Cholesky identification are formalized in `Papers.arxiv_2602_12710.CholeskyIdentification`.)

## Main declarations

* **Model nesting and maximal-term equivalence**:
  `Papers.arxiv_2602_12710.SatisfiesMAR.satisfiesVAR_vec`,
  `Papers.arxiv_2602_12710.satisfiesVAR_vec_iff_exists_satisfiesMAR_min_card`,
  `Papers.arxiv_2602_12710.satisfiesVAR_vec_iff_exists_satisfiesMAR_min_sq`,
  `Papers.arxiv_2602_12710.reducedFormGVARInnovation`,
  `Papers.arxiv_2602_12710.satisfiesRegionalGVAR_iff_satisfiesVAR_reducedForm`,
  `Papers.arxiv_2602_12710.exists_satisfiesMAR_of_satisfiesRegionalGVAR`.
* **Structural lag block structure, $2N$-term Kronecker bound, and hierarchy**:
  `Papers.arxiv_2602_12710.kroneckerBlock_structuralLagMatrix_one_diag`,
  `Papers.arxiv_2602_12710.kroneckerBlock_structuralLagMatrix_one_offDiag`,
  `Papers.arxiv_2602_12710.blockDiagRect_eq_sum_single_kronecker`,
  `Papers.arxiv_2602_12710.exists_eq_sum_kronecker_structuralLagMatrix`,
  `Papers.arxiv_2602_12710.rank_kroneckerRearrange_structuralLagMatrix_le`,
  `Papers.arxiv_2602_12710.exists_mar_lag_not_structuralGVAR`,
  `Papers.arxiv_2602_12710.exists_var_lag_not_mar`,
  `Papers.arxiv_2602_12710.strict_intermediate_model_hierarchy`.

## Source correspondence

Corresponds to Kidik and Bauer, `arXiv:2602.12710v1`, `main.tex`:

* Section 3 (line 394) and Section 4 (lines 396–427): model nesting, maximal-term equivalence,
  reduced-form $\mathrm{GVAR}$ embedding, block entries of
  $\mathcal{A}_{j,\varobslash} + \mathcal{B}_{j,\varobslash} W$, and $2N$-term Kronecker
  decompositions (reusing the $N$-term and $(N + 1)$-term decompositions from
  `Papers.arxiv_2602_12710.BlockKroneckerBounds`).
* Section 4 (lines 485–486) and Section 5 (lines 505–508): strict intermediate model hierarchy
  between $\mathrm{GVAR}$, parsimonious $\mathrm{MAR}_j(p)$, and unrestricted $\mathrm{VAR}(p)$.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix hiding IsBlockLowerTriangular isBlockLowerTriangular_def isBlockLowerTriangular_iff
  isBlockLowerTriangular_zero isBlockLowerTriangular_one
open scoped Kronecker

namespace Papers.arxiv_2602_12710

/-! ### 1. Model Nesting: GVAR ⊆ MAR_j(p) ⊆ VAR(p) -/

section ModelNesting

/-- Inclusion $\mathrm{MAR}_j(p) \subseteq \mathrm{VAR}(p)$: every matrix time series satisfying
`SatisfiesMAR A B U Y` satisfies `SatisfiesVAR (marLagMatrix A B) (vecProcess U) (vecProcess Y)`
upon columnwise vectorization. -/
theorem SatisfiesMAR.satisfiesVAR_vec {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    {p : ℕ} {J : Fin p → ℕ}
    {A : (r : Fin p) → Fin (J r) → Matrix m m R}
    {B : (r : Fin p) → Fin (J r) → Matrix n n R}
    {U Y : ℤ → Matrix m n R}
    (h : SatisfiesMAR A B U Y) :
    SatisfiesVAR (marLagMatrix A B) (vecProcess U) (vecProcess Y) :=
  (satisfiesMAR_iff_satisfiesVAR_vec A B U Y).mp h

/-- Existential nesting form of $\mathrm{MAR}_j(p) \subseteq \mathrm{VAR}(p)$: any $\mathrm{MAR}$
process induces lag matrices `Φ = marLagMatrix A B` governing `vecProcess Y`. -/
theorem exists_satisfiesVAR_of_satisfiesMAR {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] {p : ℕ} {J : Fin p → ℕ}
    {A : (r : Fin p) → Fin (J r) → Matrix m m R}
    {B : (r : Fin p) → Fin (J r) → Matrix n n R}
    {U Y : ℤ → Matrix m n R}
    (h : SatisfiesMAR A B U Y) :
    ∃ Φ : Fin p → Matrix (n × m) (n × m) R,
      (∀ r, Φ r = marLagMatrix A B r) ∧ SatisfiesVAR Φ (vecProcess U) (vecProcess Y) :=
  ⟨marLagMatrix A B, fun _ ↦ rfl, h.satisfiesVAR_vec⟩

/-- Equivalence of unrestricted $\mathrm{VAR}(p)$ on `vecProcess Y` and $\mathrm{MAR}_j(p)$ at the
universal maximal term count `min (|m|^2) (|n|^2)` over any field `K`. -/
theorem satisfiesVAR_vec_iff_exists_satisfiesMAR_min_card {m n K : Type*}
    [Fintype m] [Fintype n] [Field K] {p : ℕ}
    (Φ : Fin p → Matrix (n × m) (n × m) K) (U Y : ℤ → Matrix m n K) :
    SatisfiesVAR Φ (vecProcess U) (vecProcess Y) ↔
      ∃ (A : Fin p → Fin (min (Fintype.card m * Fintype.card m)
            (Fintype.card n * Fintype.card n)) → Matrix m m K)
        (B : Fin p → Fin (min (Fintype.card m * Fintype.card m)
            (Fintype.card n * Fintype.card n)) → Matrix n n K),
        (∀ r, Φ r = marLagMatrix A B r) ∧ SatisfiesMAR A B U Y := by
  refine ⟨fun hVAR ↦ ?_, ?_⟩
  · have hex : ∀ r : Fin p,
        ∃ (Ar : Fin (min (Fintype.card m * Fintype.card m)
              (Fintype.card n * Fintype.card n)) → Matrix m m K)
          (Br : Fin (min (Fintype.card m * Fintype.card m)
              (Fintype.card n * Fintype.card n)) → Matrix n n K),
          Φ r = ∑ j, Br j ⊗ₖ Ar j :=
      fun r ↦ exists_eq_sum_kronecker_min_card (Φ r)
    choose A B hAB using hex
    have hΦ : ∀ r : Fin p, Φ r = marLagMatrix A B r :=
      fun r ↦ (hAB r).trans (marLagMatrix_def A B r).symm
    have hΦ_eq : Φ = marLagMatrix A B := funext hΦ
    refine ⟨A, B, hΦ, (satisfiesMAR_iff_satisfiesVAR_vec A B U Y).mpr ?_⟩
    rwa [← hΦ_eq]
  · rintro ⟨A, B, hΦ, hMAR⟩
    have hΦ_eq : Φ = marLagMatrix A B := funext hΦ
    rw [hΦ_eq]
    exact hMAR.satisfiesVAR_vec

/-- **Maximal-term equivalence $\mathrm{MAR}_j(p) = \mathrm{VAR}(p)$**: over any field `K`, an
unrestricted $\mathrm{VAR}(p)$ system with lag matrices
`Φ : Fin p → Matrix (Fin N × Fin M) (Fin N × Fin M) K` governs `vecProcess Y` if and only if `Φ`
decomposes into $(\min(M, N))^2$-term Kronecker lag matrices `marLagMatrix A B` and `Y` satisfies
`SatisfiesMAR A B U Y`. -/
theorem satisfiesVAR_vec_iff_exists_satisfiesMAR_min_sq {M N p : ℕ} {K : Type*} [Field K]
    (Φ : Fin p → Matrix (Fin N × Fin M) (Fin N × Fin M) K)
    (U Y : ℤ → Matrix (Fin M) (Fin N) K) :
    SatisfiesVAR Φ (vecProcess U) (vecProcess Y) ↔
      ∃ (A : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin M) (Fin M) K)
        (B : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin N) (Fin N) K),
        (∀ r, Φ r = marLagMatrix A B r) ∧ SatisfiesMAR A B U Y := by
  refine ⟨fun hVAR ↦ ?_, ?_⟩
  · have hex : ∀ r : Fin p,
        ∃ (Ar : Fin ((min M N) ^ 2) → Matrix (Fin M) (Fin M) K)
          (Br : Fin ((min M N) ^ 2) → Matrix (Fin N) (Fin N) K),
          Φ r = ∑ j, Br j ⊗ₖ Ar j :=
      fun r ↦ exists_eq_sum_kronecker_min_sq (Φ r)
    choose A B hAB using hex
    have hΦ : ∀ r : Fin p, Φ r = marLagMatrix A B r :=
      fun r ↦ (hAB r).trans (marLagMatrix_def A B r).symm
    have hΦ_eq : Φ = marLagMatrix A B := funext hΦ
    refine ⟨A, B, hΦ, (satisfiesMAR_iff_satisfiesVAR_vec A B U Y).mpr ?_⟩
    rwa [← hΦ_eq]
  · rintro ⟨A, B, hΦ, hMAR⟩
    have hΦ_eq : Φ = marLagMatrix A B := funext hΦ
    rw [hΦ_eq]
    exact hMAR.satisfiesVAR_vec

/-- Reduced-form matrix innovation process $\hat{U}_t \in R^{m \times n}$ whose columnwise
vectorization equals $\mathcal{G}_0^{-1} \mathrm{vec}(U_t)$. -/
noncomputable def reducedFormGVARInnovation {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R)
    (U : ℤ → Matrix m n R) (t : ℤ) : Matrix m n R :=
  Matrix.of fun v i ↦ ((structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec) (i, v)

/-- Definitional expansion of `reducedFormGVARInnovation`. -/
theorem reducedFormGVARInnovation_def {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R)
    (U : ℤ → Matrix m n R) (t : ℤ) :
    reducedFormGVARInnovation B₀ W U t =
      Matrix.of fun v i ↦ ((structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec) (i, v) :=
  rfl

/-- Entrywise evaluation of `reducedFormGVARInnovation`. -/
@[simp, grind =]
theorem reducedFormGVARInnovation_apply {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R)
    (U : ℤ → Matrix m n R) (t : ℤ) (v : m) (i : n) :
    reducedFormGVARInnovation B₀ W U t v i =
      ((structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec) (i, v) :=
  rfl

/-- Columnwise vectorization of `reducedFormGVARInnovation` recovers
`(structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec`. -/
@[simp, grind =]
theorem vec_reducedFormGVARInnovation {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R)
    (U : ℤ → Matrix m n R) (t : ℤ) :
    (reducedFormGVARInnovation B₀ W U t).vec = (structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec :=
  rfl

/-- `vecProcess` of `reducedFormGVARInnovation` equals `t ↦ (structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec`. -/
@[simp, grind =]
theorem vecProcess_reducedFormGVARInnovation {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R)
    (U : ℤ → Matrix m n R) (t : ℤ) :
    vecProcess (reducedFormGVARInnovation B₀ W U) t =
      (structuralG0 B₀ W)⁻¹ *ᵥ (U t).vec :=
  rfl

/-- When $\mathcal{G}_0$ is invertible and $q = p$, a homogeneous-weight regional $\mathrm{GVAR}$
system holds if and only if `vecProcess Y` satisfies the reduced-form $\mathrm{VAR}(p)$ system with
lag matrices `reducedFormLagMatrix (B 0) (A r) (B r.succ) (gvarLinkMatrix ω tildeI)` and
innovations `vecProcess (reducedFormGVARInnovation (B 0) (gvarLinkMatrix ω tildeI) U)`. -/
theorem satisfiesRegionalGVAR_iff_satisfiesVAR_reducedForm {n m s R : Type*} {p : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (A : Fin p → n → Matrix m m R) (B : Fin (p + 1) → n → Matrix m s R)
    (ω : n → n → R) (tildeI : Matrix s m R)
    (Y U : ℤ → Matrix m n R)
    (hG0 : IsUnit (structuralG0 (B 0) (gvarLinkMatrix ω tildeI))) :
    SatisfiesRegionalGVAR A B Y (starVarHom ω tildeI Y) U ↔
      SatisfiesVAR
        (fun r ↦ reducedFormLagMatrix (B 0) (A r) (B r.succ) (gvarLinkMatrix ω tildeI))
        (vecProcess (reducedFormGVARInnovation (B 0) (gvarLinkMatrix ω tildeI) U))
        (vecProcess Y) := by
  have hstar : (fun t ↦ (starVarHom ω tildeI Y t).vec) =
      (fun t ↦ gvarLinkMatrix ω tildeI *ᵥ (Y t).vec) :=
    funext (vec_starVarHom_eq_gvarLinkMatrix_mulVec ω tildeI Y)
  rw [satisfiesRegionalGVAR_iff_stacked, hstar,
    satisfiesStackedGVAR_eq_lags_iff_reducedForm A B (gvarLinkMatrix ω tildeI) _ _ hG0,
    satisfiesVAR_iff]
  rfl

/-- **Reduced-form $\mathrm{GVAR}$ as a special case of $\mathrm{MAR}_j(p)$**: over any field `K`
(including `ℝ`), whenever `IsUnit (structuralG0 (B 0) (gvarLinkMatrix ω tildeI))`, every process `Y`
satisfying the homogeneous-weight $\mathrm{GVAR}$ with `q = p` satisfies a reduced-form
$\mathrm{MAR}_j(p)$ model at $J_r = (\min(M, N))^2$ with innovation matrix process `Uhat` satisfying
`(Uhat t).vec = (structuralG0 (B 0) (gvarLinkMatrix ω tildeI))⁻¹ *ᵥ (U t).vec`. -/
theorem exists_satisfiesMAR_of_satisfiesRegionalGVAR {M N S p : ℕ} {K : Type*} [Field K]
    (A : Fin p → Fin N → Matrix (Fin M) (Fin M) K)
    (B : Fin (p + 1) → Fin N → Matrix (Fin M) (Fin S) K)
    (ω : Fin N → Fin N → K) (tildeI : Matrix (Fin S) (Fin M) K)
    (Y U : ℤ → Matrix (Fin M) (Fin N) K)
    (hG0 : IsUnit (structuralG0 (B 0) (gvarLinkMatrix ω tildeI)))
    (hGVAR : SatisfiesRegionalGVAR A B Y (starVarHom ω tildeI Y) U) :
    ∃ (Ahat : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin M) (Fin M) K)
      (Bhat : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin N) (Fin N) K)
      (Uhat : ℤ → Matrix (Fin M) (Fin N) K),
      (∀ t, (Uhat t).vec = (structuralG0 (B 0) (gvarLinkMatrix ω tildeI))⁻¹ *ᵥ (U t).vec) ∧
      (∀ r, marLagMatrix Ahat Bhat r =
        reducedFormLagMatrix (B 0) (A r) (B r.succ) (gvarLinkMatrix ω tildeI)) ∧
      SatisfiesMAR Ahat Bhat Uhat Y := by
  let W := gvarLinkMatrix ω tildeI
  let Uhat := reducedFormGVARInnovation (B 0) W U
  have hVAR : SatisfiesVAR
      (fun r ↦ reducedFormLagMatrix (B 0) (A r) (B r.succ) W)
      (vecProcess Uhat) (vecProcess Y) :=
    (satisfiesRegionalGVAR_iff_satisfiesVAR_reducedForm A B ω tildeI Y U hG0).mp hGVAR
  obtain ⟨Ahat, Bhat, hΦ, hMAR⟩ :=
    (satisfiesVAR_vec_iff_exists_satisfiesMAR_min_sq _ Uhat Y).mp hVAR
  exact ⟨Ahat, Bhat, Uhat, vec_reducedFormGVARInnovation (B 0) W U, fun r ↦ (hΦ r).symm, hMAR⟩

/-- Real-valued specialization of `exists_satisfiesMAR_of_satisfiesRegionalGVAR` for `s = m` and
`tildeI = 1`. -/
theorem exists_satisfiesMAR_real_of_satisfiesRegionalGVAR {M N p : ℕ}
    (A : Fin p → Fin N → Matrix (Fin M) (Fin M) ℝ)
    (B : Fin (p + 1) → Fin N → Matrix (Fin M) (Fin M) ℝ)
    (ω : Fin N → Fin N → ℝ)
    (Y U : ℤ → Matrix (Fin M) (Fin N) ℝ)
    (hG0 : IsUnit (structuralG0 (B 0) (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) ℝ))))
    (hGVAR : SatisfiesRegionalGVAR A B Y (starVarHom ω (1 : Matrix (Fin M) (Fin M) ℝ) Y) U) :
    ∃ (Ahat : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin M) (Fin M) ℝ)
      (Bhat : Fin p → Fin ((min M N) ^ 2) → Matrix (Fin N) (Fin N) ℝ)
      (Uhat : ℤ → Matrix (Fin M) (Fin N) ℝ),
      (∀ t, (Uhat t).vec =
        (structuralG0 (B 0) (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) ℝ)))⁻¹ *ᵥ (U t).vec) ∧
      (∀ r, marLagMatrix Ahat Bhat r =
        reducedFormLagMatrix (B 0) (A r) (B r.succ)
          (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) ℝ))) ∧
      SatisfiesMAR Ahat Bhat Uhat Y :=
  exists_satisfiesMAR_of_satisfiesRegionalGVAR A B ω 1 Y U hG0 hGVAR

end ModelNesting

/-! ### 2. Structural Lag Block Formula, $2N$-Term Kronecker Bound, and Strict Model Hierarchy -/

section StructuralLagAndKroneckerBound

/-- Diagonal `(i, i)` regional block of `Matrix.blockDiagRect D` equals `D i`. -/
@[simp, grind =]
theorem kroneckerBlock_blockDiagRect_same {n m s R : Type*} [DecidableEq n] [Zero R]
    (D : n → Matrix m s R) (i : n) :
    kroneckerBlock (Matrix.blockDiagRect D) i i = D i := by
  ext v w
  rw [kroneckerBlock_apply, blockDiagRect_apply_same]

/-- Off-diagonal `(i, k)` regional block (`i ≠ k`) of `Matrix.blockDiagRect D` vanishes. -/
@[simp, grind =]
theorem kroneckerBlock_blockDiagRect_of_ne {n m s R : Type*} [DecidableEq n] [Zero R]
    (D : n → Matrix m s R) {i k : n} (hik : i ≠ k) :
    kroneckerBlock (Matrix.blockDiagRect D) i k = 0 := by
  ext v w
  rw [kroneckerBlock_apply, blockDiagRect_apply_of_ne _ _ _ hik, Matrix.zero_apply]

/-- General `(i, k)` regional block formula for
`structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)`. -/
theorem kroneckerBlock_structuralLagMatrix {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (A_j : n → Matrix m m R) (B_j : n → Matrix m s R) (ω : n → n → R)
    (tildeI : Matrix s m R) (i k : n) :
    kroneckerBlock (structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)) i k =
      (if i = k then A_j i else 0) + ω i k • (B_j i * tildeI) := by
  rw [structuralLagMatrix_def, kroneckerBlock_add,
    blockDiagRect_mul_gvarLinkMatrix_kroneckerBlock]
  congr 1
  split_ifs with hik
  · subst hik
    exact kroneckerBlock_blockDiagRect_same A_j i
  · exact kroneckerBlock_blockDiagRect_of_ne A_j hik

/-- Diagonal `(i, i)` block of `structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)` equals
`A_j i` whenever `ω i i = 0`. -/
theorem kroneckerBlock_structuralLagMatrix_diag_of_eq_zero {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (A_j : n → Matrix m m R) (B_j : n → Matrix m s R) {ω : n → n → R}
    (tildeI : Matrix s m R) {i : n} (hωi : ω i i = 0) :
    kroneckerBlock (structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)) i i = A_j i := by
  rw [kroneckerBlock_structuralLagMatrix, ite_eq_left rfl, hωi, zero_smul, add_zero]

/-- Off-diagonal `(i, k)` block (`i ≠ k`) of
`structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)` equals `ω i k • (B_j i * tildeI)`. -/
theorem kroneckerBlock_structuralLagMatrix_offDiag {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (A_j : n → Matrix m m R) (B_j : n → Matrix m s R) (ω : n → n → R)
    (tildeI : Matrix s m R) {i k : n} (hik : i ≠ k) :
    kroneckerBlock (structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)) i k =
      ω i k • (B_j i * tildeI) := by
  rw [kroneckerBlock_structuralLagMatrix, ite_eq_right hik, zero_add]

/-- Diagonal `(i, i)` block of `structuralLagMatrix A_j B_j (gvarLinkMatrix ω 1)` under
`IsZeroDiagWeight ω`: equals `A_j i`. -/
@[grind =]
theorem kroneckerBlock_structuralLagMatrix_one_diag {n m R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommSemiring R]
    (A_j B_j : n → Matrix m m R) {ω : n → n → R} (hω : IsZeroDiagWeight ω) (i : n) :
    kroneckerBlock (structuralLagMatrix A_j B_j (gvarLinkMatrix ω (1 : Matrix m m R))) i i =
      A_j i :=
  kroneckerBlock_structuralLagMatrix_diag_of_eq_zero A_j B_j 1 (isZeroDiagWeight_iff ω |>.mp hω i)

/-- Off-diagonal `(i, k)` block (`i ≠ k`) of `structuralLagMatrix A_j B_j (gvarLinkMatrix ω 1)`:
equals `ω i k • B_j i`. -/
@[simp, grind =]
theorem kroneckerBlock_structuralLagMatrix_one_offDiag {n m R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommSemiring R]
    (A_j B_j : n → Matrix m m R) (ω : n → n → R) {i k : n} (hik : i ≠ k) :
    kroneckerBlock (structuralLagMatrix A_j B_j (gvarLinkMatrix ω (1 : Matrix m m R))) i k =
      ω i k • B_j i := by
  rw [kroneckerBlock_structuralLagMatrix_offDiag A_j B_j ω 1 hik, Matrix.mul_one]

/-- Explicit $N$-term Kronecker product decomposition of the regional block-diagonal matrix
`Matrix.blockDiagRect A_j`. -/
theorem blockDiagRect_eq_sum_single_kronecker {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Semiring R] (A_j : n → Matrix m s R) :
    Matrix.blockDiagRect A_j = ∑ i : n, Matrix.single i i (1 : R) ⊗ₖ A_j i := by
  ext ⟨r, v⟩ ⟨c, w⟩
  rw [Matrix.sum_apply]
  rcases eq_or_ne r c with rfl | hrc
  · rw [blockDiagRect_apply_same, Fintype.sum_eq_single r]
    · simp
    · intro i hne
      simp [hne]
  · rw [blockDiagRect_apply_of_ne _ _ _ hrc]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hri : i = r
    · subst hri
      simp [hrc]
    · simp [hri]

/-- Combined `2 * Fintype.card n`-term Kronecker product decomposition of
`structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)`. -/
theorem exists_eq_sum_kronecker_structuralLagMatrix {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [CommSemiring R]
    (A_j : n → Matrix m m R) (B_j : n → Matrix m s R) (ω : n → n → R)
    (tildeI : Matrix s m R) :
    ∃ (L_A : Fin (2 * Fintype.card n) → Matrix m m R)
      (L_B : Fin (2 * Fintype.card n) → Matrix n n R),
      structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI) =
        ∑ r : Fin (2 * Fintype.card n), L_B r ⊗ₖ L_A r := by
  classical
  have hcard : Fintype.card (Fin (2 * Fintype.card n)) = Fintype.card (n ⊕ n) := by
    rw [Fintype.card_fin, Fintype.card_sum, two_mul]
  let e : Fin (2 * Fintype.card n) ≃ n ⊕ n := Fintype.equivOfCardEq hcard
  let fA : n ⊕ n → Matrix m m R := Sum.elim A_j (fun i ↦ B_j i * tildeI)
  let fB : n ⊕ n → Matrix n n R := Sum.elim
    (fun i ↦ Matrix.single i i (1 : R))
    (fun i ↦ vecMulVec (Pi.single i (1 : R)) (ω i))
  refine ⟨fA ∘ e, fB ∘ e, ?_⟩
  rw [structuralLagMatrix_def, blockDiagRect_eq_sum_single_kronecker,
    blockDiagRect_mul_gvarLinkMatrix_eq_sum_kronecker]
  have hsum : (∑ r : Fin (2 * Fintype.card n), fB (e r) ⊗ₖ fA (e r)) =
      ∑ x : n ⊕ n, fB x ⊗ₖ fA x := e.sum_comp (fun x ↦ fB x ⊗ₖ fA x)
  rw [Function.comp_def, Function.comp_def, hsum, Fintype.sum_sum_type]
  rfl

/-- `Fin N` specialization of `exists_eq_sum_kronecker_structuralLagMatrix`: every structural lag
matrix is a sum of `2 * N` Kronecker products. -/
theorem exists_eq_sum_kronecker_structuralLagMatrix_fin {M N : ℕ} {S R : Type*}
    [Fintype S] [CommSemiring R]
    (A_j : Fin N → Matrix (Fin M) (Fin M) R)
    (B_j : Fin N → Matrix (Fin M) S R) (ω : Fin N → Fin N → R)
    (tildeI : Matrix S (Fin M) R) :
    ∃ (L_A : Fin (2 * N) → Matrix (Fin M) (Fin M) R)
      (L_B : Fin (2 * N) → Matrix (Fin N) (Fin N) R),
      structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI) =
        ∑ r : Fin (2 * N), L_B r ⊗ₖ L_A r := by
  obtain ⟨L_A, L_B, hEq⟩ := exists_eq_sum_kronecker_structuralLagMatrix A_j B_j ω tildeI
  let e : Fin (2 * N) ≃ Fin (2 * Fintype.card (Fin N)) :=
    finCongr (by rw [Fintype.card_fin])
  refine ⟨L_A ∘ e, L_B ∘ e, hEq.trans ?_⟩
  exact (e.sum_comp (fun r ↦ L_B r ⊗ₖ L_A r)).symm

/-- Over any field `K`, the Van Loan–Pitsianis rearrangement of
`structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)` has rank at most `2 * Fintype.card n`. -/
theorem rank_kroneckerRearrange_structuralLagMatrix_le {n m s K : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [Field K]
    (A_j : n → Matrix m m K) (B_j : n → Matrix m s K) (ω : n → n → K)
    (tildeI : Matrix s m K) :
    (Matrix.kroneckerRearrange K n m n m
        (structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI))).rank ≤
      2 * Fintype.card n := by
  obtain ⟨L_A, L_B, hEq⟩ := exists_eq_sum_kronecker_structuralLagMatrix A_j B_j ω tildeI
  rw [hEq]
  exact rank_kroneckerRearrange_sum_kronecker_le L_B L_A

private lemma min_sq_eq_sq_min (M N : ℕ) : min (M ^ 2) (N ^ 2) = (min M N) ^ 2 := by
  rcases le_total M N with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_left h 2)]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_left h 2)]

/-! #### Strict Intermediate Model Hierarchy -/

/-- Whenever $2 \le M$ and $3 \le N$, there exists a lag matrix over any field `K` that is
expressible as a $J$-term Kronecker sum for every $J \ge 2$ (in particular $J = 2 N$), yet is NOT
equal to `structuralLagMatrix A_j B_j (gvarLinkMatrix ω 1)` for any regional coefficients `A_j, B_j`
and regional weights `ω`. -/
theorem exists_mar_lag_not_structuralGVAR {M N J : ℕ} {K : Type*} [Field K]
    (hM : 2 ≤ M) (hN : 3 ≤ N) (hJ : 2 ≤ J) :
    ∃ Φ : Matrix (Fin N × Fin M) (Fin N × Fin M) K,
      (∃ (A : Fin J → Matrix (Fin M) (Fin M) K) (B : Fin J → Matrix (Fin N) (Fin N) K),
        Φ = ∑ r : Fin J, B r ⊗ₖ A r) ∧
      ¬ ∃ (A_j B_j : Fin N → Matrix (Fin M) (Fin M) K) (ω : Fin N → Fin N → K),
          Φ = structuralLagMatrix A_j B_j (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) K)) := by
  let r₀ : Fin N := ⟨0, by omega⟩
  let r₁ : Fin N := ⟨1, by omega⟩
  let r₂ : Fin N := ⟨2, by omega⟩
  let v₀ : Fin M := ⟨0, by omega⟩
  let v₁ : Fin M := ⟨1, by omega⟩
  let j₀ : Fin J := ⟨0, by omega⟩
  let j₁ : Fin J := ⟨1, by omega⟩
  let A : Fin J → Matrix (Fin M) (Fin M) K := fun j ↦
    if j = j₀ then Matrix.single v₀ v₀ 1
    else if j = j₁ then Matrix.single v₁ v₁ 1
    else 0
  let B : Fin J → Matrix (Fin N) (Fin N) K := fun j ↦
    if j = j₀ then Matrix.single r₀ r₁ 1
    else if j = j₁ then Matrix.single r₀ r₂ 1
    else 0
  refine ⟨∑ j : Fin J, B j ⊗ₖ A j, ⟨A, B, rfl⟩, ?_⟩
  rintro ⟨A_j, B_j, ω, hEq⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hr₀₁ : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
  have hr₀₂ : r₀ ≠ r₂ := by simp [r₀, r₂, Fin.ext_iff]
  have hr₁₂ : r₁ ≠ r₂ := by simp [r₁, r₂, Fin.ext_iff]
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hblk₁ := congr_arg (fun C ↦ kroneckerBlock C r₀ r₁) hEq
  rw [kroneckerBlock_structuralLagMatrix_one_offDiag A_j B_j ω hr₀₁] at hblk₁
  have hblk₂ := congr_arg (fun C ↦ kroneckerBlock C r₀ r₂) hEq
  rw [kroneckerBlock_structuralLagMatrix_one_offDiag A_j B_j ω hr₀₂] at hblk₂
  have heval₁₀ : kroneckerBlock (∑ j : Fin J, B j ⊗ₖ A j) r₀ r₁ v₀ v₀ = 1 := by
    rw [kroneckerBlock_apply, Matrix.sum_apply, Finset.sum_eq_single j₀]
    · simp [A, B]
    · intro j _ hne
      by_cases hj : j = j₁
      · subst hj
        simp [B, hj₀₁.symm, hr₁₂.symm]
      · simp [B, hne, hj]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  have heval₁₁ : kroneckerBlock (∑ j : Fin J, B j ⊗ₖ A j) r₀ r₁ v₁ v₁ = 0 := by
    rw [kroneckerBlock_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j = j₀
    · subst hj0
      simp [A, hv₀₁]
    · by_cases hj1 : j = j₁
      · subst hj1
        simp [B, hj₀₁.symm, hr₁₂.symm]
      · simp [B, hj0, hj1]
  have heval₂₁ : kroneckerBlock (∑ j : Fin J, B j ⊗ₖ A j) r₀ r₂ v₁ v₁ = 1 := by
    rw [kroneckerBlock_apply, Matrix.sum_apply, Finset.sum_eq_single j₁]
    · simp [A, B, hj₀₁.symm]
    · intro j _ hne
      by_cases hj : j = j₀
      · subst hj
        simp [B, hr₁₂]
      · simp [B, hj, hne]
    · exact fun h ↦ absurd (Finset.mem_univ j₁) h
  have hω₁_B₀ : ω r₀ r₁ * B_j r₀ v₀ v₀ = 1 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (congr_fun (congr_fun hblk₁ v₀) v₀).symm.trans heval₁₀
  have hω₁_B₁ : ω r₀ r₁ * B_j r₀ v₁ v₁ = 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (congr_fun (congr_fun hblk₁ v₁) v₁).symm.trans heval₁₁
  have hω₂_B₁ : ω r₀ r₂ * B_j r₀ v₁ v₁ = 1 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (congr_fun (congr_fun hblk₂ v₁) v₁).symm.trans heval₂₁
  have hω₁_ne : ω r₀ r₁ ≠ 0 := left_ne_zero_of_mul (hω₁_B₀.symm ▸ one_ne_zero)
  have hB₁_zero : B_j r₀ v₁ v₁ = 0 := (mul_eq_zero.mp hω₁_B₁).resolve_left hω₁_ne
  rw [hB₁_zero, mul_zero] at hω₂_B₁
  exact one_ne_zero hω₂_B₁.symm

/-- Whenever `J < (min M N) ^ 2` and `1 ≤ p`, there exists an unrestricted $\mathrm{VAR}(p)$ lag
matrix family `Φ` over `K` together with deterministic matrix trajectories `Y, U` satisfying
`SatisfiesVAR Φ (vecProcess U) (vecProcess Y)` that CANNOT be represented by any $\mathrm{MAR}_J(p)$
parameters `(A, B)` with `SatisfiesMAR A B U Y`. -/
theorem exists_var_not_mar_of_lt_min_sq {M N p J : ℕ} {K : Type*} [Field K]
    (hp : 1 ≤ p) (hJ : J < (min M N) ^ 2) :
    ∃ (Φ : Fin p → Matrix (Fin N × Fin M) (Fin N × Fin M) K)
      (U Y : ℤ → Matrix (Fin M) (Fin N) K),
      SatisfiesVAR Φ (vecProcess U) (vecProcess Y) ∧
      (¬ ∃ (A : Fin p → Fin J → Matrix (Fin M) (Fin M) K)
          (B : Fin p → Fin J → Matrix (Fin N) (Fin N) K),
          Φ ⟨0, hp⟩ = marLagMatrix A B ⟨0, hp⟩) ∧
      (¬ ∃ (A : Fin p → Fin J → Matrix (Fin M) (Fin M) K)
          (B : Fin p → Fin J → Matrix (Fin N) (Fin N) K),
          SatisfiesMAR A B U Y) := by
  let r₀ : Fin p := ⟨0, hp⟩
  obtain ⟨C, hC⟩ := exists_not_eq_sum_kronecker_of_lt_min_sq (K := K) hJ
  let Φ : Fin p → Matrix (Fin N × Fin M) (Fin N × Fin M) K :=
    fun r ↦ if r = r₀ then C else 0
  let d : ℕ := N * M
  let step : ℤ := (p : ℤ) + 2
  let Y : ℤ → Matrix (Fin M) (Fin N) K := fun t ↦
    if h0 : 0 ≤ t ∧ t % step = 0 ∧ t / step < (d : ℤ) then
      let k : Fin d := ⟨(t / step).toNat, by
        have hnonneg : 0 ≤ t / step := Int.ediv_nonneg h0.1 (by omega)
        omega⟩
      let idx := finProdFinEquiv.symm k
      Matrix.single idx.2 idx.1 1
    else 0
  let U : ℤ → Matrix (Fin M) (Fin N) K := fun t ↦
    Matrix.of fun v i ↦
      vecProcess Y t (i, v) -
        (∑ r : Fin p, Φ r *ᵥ vecProcess Y (t - ((r : ℕ) + 1 : ℤ))) (i, v)
  have hVAR : SatisfiesVAR Φ (vecProcess U) (vecProcess Y) := by
    rw [satisfiesVAR_iff]
    intro t
    ext ⟨i, v⟩
    simp only [U, vecProcess_apply, Pi.add_apply, Matrix.of_apply]
    ring
  have hnot_lag : ¬ ∃ (A : Fin p → Fin J → Matrix (Fin M) (Fin M) K)
      (B : Fin p → Fin J → Matrix (Fin N) (Fin N) K),
      Φ r₀ = marLagMatrix A B r₀ := by
    rintro ⟨A, B, hEq⟩
    apply hC
    refine ⟨A r₀, B r₀, ?_⟩
    simpa only [Φ, ite_eq_left rfl, marLagMatrix_def] using hEq
  have hnot_mar : ¬ ∃ (A : Fin p → Fin J → Matrix (Fin M) (Fin M) K)
      (B : Fin p → Fin J → Matrix (Fin N) (Fin N) K),
      SatisfiesMAR A B U Y := by
    rintro ⟨A, B, hMAR⟩
    apply hnot_lag
    refine ⟨A, B, ?_⟩
    have hVAR₂ := hMAR.satisfiesVAR_vec
    rw [satisfiesVAR_iff] at hVAR hVAR₂
    ext row col
    let k : Fin d := finProdFinEquiv col
    let tk : ℤ := (k.1 : ℤ) * step + 1
    have hY_prev : vecProcess Y (tk - 1) = Pi.single col 1 := by
      have htk1 : tk - 1 = (k.1 : ℤ) * step := by omega
      have hcond : 0 ≤ tk - 1 ∧ (tk - 1) % step = 0 ∧ (tk - 1) / step < (d : ℤ) := by
        rw [htk1, Int.mul_ediv_cancel _ (by omega), Int.mul_emod_left]
        exact ⟨by positivity, rfl, by exact_mod_cast k.isLt⟩
      ext p'
      rw [vecProcess_apply]
      dsimp only [Y]
      rw [dite_eq_left hcond]
      have hdiv : ((tk - 1) / step).toNat = k.1 := by
        rw [htk1, Int.mul_ediv_cancel _ (by omega)]
        exact Int.toNat_natCast k.1
      have hidx : finProdFinEquiv.symm ⟨((tk - 1) / step).toNat, by
          have hnonneg : 0 ≤ (tk - 1) / step := Int.ediv_nonneg hcond.1 (by omega)
          omega⟩ = col := by
        have hfin : (⟨((tk - 1) / step).toNat, by
            have hnonneg : 0 ≤ (tk - 1) / step := Int.ediv_nonneg hcond.1 (by omega)
            omega⟩ : Fin d) = k := Fin.ext hdiv
        rw [hfin]
        exact finProdFinEquiv.symm_apply_apply col
      rw [hidx]
      rcases p' with ⟨pi, pv⟩
      rcases col with ⟨ci, cv⟩
      by_cases hci : ci = pi <;> by_cases hcv : cv = pv
      · subst hci hcv; simp
      · simp [hcv]
      · simp [hci]
      · simp [hci]
    have hY_other : ∀ r : Fin p, r ≠ r₀ →
        vecProcess Y (tk - ((r : ℕ) + 1 : ℤ)) = 0 := by
      intro r hr
      have hr_pos : 1 ≤ (r : ℕ) := by
        rcases Nat.eq_zero_or_pos (r : ℕ) with hz | hp'
        · exact absurd (Fin.ext hz) hr
        · exact hp'
      have hr_lt : (r : ℕ) < p := r.isLt
      have hmod_ne : (tk - ((r : ℕ) + 1 : ℤ)) % step ≠ 0 := by
        have hsub : tk - ((r : ℕ) + 1 : ℤ) =
            (step - (r : ℕ)) + ((k.1 : ℤ) - 1) * step := by
          dsimp [tk, step]
          ring
        rw [hsub, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      ext ⟨pi, pv⟩
      have hnot : ¬ (0 ≤ tk - ((r : ℕ) + 1 : ℤ) ∧
          (tk - ((r : ℕ) + 1 : ℤ)) % step = 0 ∧
          (tk - ((r : ℕ) + 1 : ℤ)) / step < (d : ℤ)) :=
        fun h ↦ hmod_ne h.2.1
      rw [vecProcess_apply, Pi.zero_apply]
      dsimp only [Y]
      rw [dite_eq_right hnot, Matrix.zero_apply]
    have heq_tk : (∑ r : Fin p, Φ r *ᵥ vecProcess Y (tk - ((r : ℕ) + 1 : ℤ))) =
        ∑ r : Fin p, marLagMatrix A B r *ᵥ vecProcess Y (tk - ((r : ℕ) + 1 : ℤ)) :=
      add_right_cancel ((hVAR tk).symm.trans (hVAR₂ tk))
    have hL : (∑ r : Fin p, Φ r *ᵥ vecProcess Y (tk - ((r : ℕ) + 1 : ℤ))) =
        Φ r₀ *ᵥ Pi.single col 1 := by
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, hY_prev]
      · intro r _ hr
        rw [hY_other r hr, Matrix.mulVec_zero]
      · exact fun h ↦ absurd (Finset.mem_univ r₀) h
    have hR : (∑ r : Fin p, marLagMatrix A B r *ᵥ vecProcess Y (tk - ((r : ℕ) + 1 : ℤ))) =
        marLagMatrix A B r₀ *ᵥ Pi.single col 1 := by
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, hY_prev]
      · intro r _ hr
        rw [hY_other r hr, Matrix.mulVec_zero]
      · exact fun h ↦ absurd (Finset.mem_univ r₀) h
    rw [hL, hR] at heq_tk
    have hrow := congr_fun heq_tk row
    have h1 : ∀ (M : Matrix (Fin N × Fin M) (Fin N × Fin M) K),
        (M *ᵥ Pi.single col 1) row = M row col := fun M ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single col]
      · simp
      · intro c hc; simp [Pi.single_eq_of_ne hc]
    rwa [h1 (Φ r₀), h1 (marLagMatrix A B r₀)] at hrow
  exact ⟨Φ, U, Y, hVAR, hnot_lag, hnot_mar⟩

/-- Simplified lag-matrix separation when `J < (min M N) ^ 2`. -/
theorem exists_var_lag_not_mar {M N J : ℕ} {K : Type*} [Field K]
    (hJ : J < (min M N) ^ 2) :
    ∃ C : Matrix (Fin N × Fin M) (Fin N × Fin M) K,
      ¬ ∃ (A : Fin J → Matrix (Fin M) (Fin M) K) (B : Fin J → Matrix (Fin N) (Fin N) K),
          C = ∑ r : Fin J, B r ⊗ₖ A r :=
  exists_not_eq_sum_kronecker_of_lt_min_sq hJ

/-- **Strict intermediate model hierarchy** at $J = 2 N$: whenever $2 N < (\min(M, N))^2$,
1. every structural $\mathrm{GVAR}$ lag matrix is representable as a $2 N$-term Kronecker sum,
2. there exists a $2 N$-term Kronecker lag matrix that is NOT a structural $\mathrm{GVAR}$ lag
   matrix (`GVAR_structural ⊂neq MAR_{2N}`), and
3. there exists an unrestricted $\mathrm{VAR}$ lag matrix that is NOT a $2 N$-term Kronecker sum
   (`MAR_{2N} ⊂neq VAR`). -/
theorem strict_intermediate_model_hierarchy {M N : ℕ} {K : Type*} [Field K]
    (hMN : 2 * N < (min M N) ^ 2) :
    (∀ (A_j B_j : Fin N → Matrix (Fin M) (Fin M) K) (ω : Fin N → Fin N → K),
      ∃ (L_A : Fin (2 * N) → Matrix (Fin M) (Fin M) K)
        (L_B : Fin (2 * N) → Matrix (Fin N) (Fin N) K),
        structuralLagMatrix A_j B_j (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) K)) =
          ∑ r : Fin (2 * N), L_B r ⊗ₖ L_A r) ∧
    (∃ Φ : Matrix (Fin N × Fin M) (Fin N × Fin M) K,
      (∃ (A : Fin (2 * N) → Matrix (Fin M) (Fin M) K)
          (B : Fin (2 * N) → Matrix (Fin N) (Fin N) K),
        Φ = ∑ r : Fin (2 * N), B r ⊗ₖ A r) ∧
      ¬ ∃ (A_j B_j : Fin N → Matrix (Fin M) (Fin M) K) (ω : Fin N → Fin N → K),
          Φ = structuralLagMatrix A_j B_j (gvarLinkMatrix ω (1 : Matrix (Fin M) (Fin M) K))) ∧
    (∃ C : Matrix (Fin N × Fin M) (Fin N × Fin M) K,
      ¬ ∃ (A : Fin (2 * N) → Matrix (Fin M) (Fin M) K)
          (B : Fin (2 * N) → Matrix (Fin N) (Fin N) K),
          C = ∑ r : Fin (2 * N), B r ⊗ₖ A r) := by
  have hMN' : 2 * N < min (M ^ 2) (N ^ 2) := by rwa [min_sq_eq_sq_min]
  obtain ⟨hMsq, hNsq⟩ := lt_min_iff.mp hMN'
  have hN3 : 3 ≤ N := by nlinarith
  have hM2 : 2 ≤ M := by nlinarith
  exact ⟨fun A_j B_j ω ↦ exists_eq_sum_kronecker_structuralLagMatrix_fin A_j B_j ω 1,
    exists_mar_lag_not_structuralGVAR hM2 hN3 (by omega),
    exists_var_lag_not_mar hMN⟩

end StructuralLagAndKroneckerBound

end Papers.arxiv_2602_12710
