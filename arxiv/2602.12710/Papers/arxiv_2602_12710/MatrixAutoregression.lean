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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

/-!
# Multi-Term Matrix Autoregressive Models and Vectorized VAR Equivalence

This module formalizes the foundational matrix time series (MaTS) framework, multi-term matrix
autoregressive processes $\mathrm{MAR}_j(p)$, and their exact deterministic, sample-path, and
almost-everywhere equivalence with structured vector autoregressive processes $\mathrm{VAR}(p)$
under columnwise vectorization, proved under standard Lean axioms. (Centered vector white noise,
separable covariance $\Sigma_c \otimes \Sigma_r$, and single-term Kronecker scalar ambiguity are
formalized in `Papers.arxiv_2602_12710.SeparableWhiteNoise`.)

## Main declarations

- `Papers.arxiv_2602_12710.regionCol`, `Papers.arxiv_2602_12710.varRow`,
  `Papers.arxiv_2602_12710.vecProcess`, `Papers.arxiv_2602_12710.vecProcessFin`: regional
  column slices $Y_{t,:,i}$, variable row slices $Y_{t,v,:}$, and columnwise vectorized processes
  $y_t = \mathrm{vec}(Y_t)$ indexed by `n × m` and by `Fin (N * M)` via `finProdFinEquiv`.
- `Papers.arxiv_2602_12710.SatisfiesVAR`, `Papers.arxiv_2602_12710.marLagMatrix`,
  `Papers.arxiv_2602_12710.SatisfiesMAR`: vector autoregressive dynamics of order $p$,
  multi-term Kronecker lag matrices $\mathcal{A}_{r+1} = \sum_{j} (B_{r,j} \otimes A_{r,j})$, and
  multi-term matrix autoregressive dynamics $\mathrm{MAR}_j(p)$.
- `Papers.arxiv_2602_12710.marLagMatrix_mulVec_vec`,
  `Papers.arxiv_2602_12710.satisfiesMAR_iff_satisfiesVAR_vec`,
  `Papers.arxiv_2602_12710.forall_satisfiesMAR_iff_forall_satisfiesVAR_vec`,
  `Papers.arxiv_2602_12710.ae_satisfiesMAR_iff_ae_satisfiesVAR_vec`: exact deterministic,
  sample-path, and almost-everywhere equivalence between $\mathrm{MAR}_j(p)$ and structured
  vectorized $\mathrm{VAR}(p)$.
- `Papers.arxiv_2602_12710.mar_param_count_le_var_param_count`: parameter-count inequality
  $(M^2 + N^2)J - J^2 \le (MN)^2$ for $J \le (\min(M, N))^2$.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:Intro}`, lines 194–197: `regionCol`, `varRow`, `vecProcess`, `vecProcessFin`, and
  slice/vectorization identities.
- `\label{eq:MARjP}` and `\label{eq:vecMAR}`, lines 198–220: `SatisfiesVAR`, `marLagMatrix`,
  `SatisfiesMAR`, `marLagMatrix_mulVec_vec`, `satisfiesMAR_iff_satisfiesVAR_vec`,
  `forall_satisfiesMAR_iff_forall_satisfiesVAR_vec`, `ae_satisfiesMAR_iff_ae_satisfiesVAR_vec`, and
  `mar_param_count_le_var_param_count` (using the intended lag-$p$ subscript $A_{p,j_p}$ from line
  204 and `\label{eq:vecMAR}` in place of the display typo $A_{1,j_p}$ on line 201).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker

namespace Papers.arxiv_2602_12710

/-! ### 1. Matrix Time Series Slices and Columnwise Vectorization -/

section MatrixSlicesAndVec

variable {m n R : Type*}

/-- Regional column slice $Y_{t,:,i} \in R^m$ giving the vector of observations across variables in
`m` for region `i : n` at time `t : ℤ`. -/
def regionCol (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) : m → R :=
  fun v ↦ Y t v i

/-- Definitional equality for `regionCol`. -/
lemma regionCol_def (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionCol Y t i = fun v ↦ Y t v i :=
  rfl

/-- Entrywise evaluation of `regionCol`. -/
@[simp, grind =]
lemma regionCol_apply (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) (v : m) :
    regionCol Y t i v = Y t v i :=
  rfl

/-- `regionCol Y t i` agrees with `Matrix.col (Y t) i`. -/
lemma col_eq_regionCol (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    (Y t).col i = regionCol Y t i :=
  rfl

/-- Variable row slice $Y_{t,v,:} \in R^n$ giving the vector of observations for variable `v : m`
across all regions in `n` at time `t : ℤ`. -/
def varRow (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) : n → R :=
  fun i ↦ Y t v i

/-- Definitional equality for `varRow`. -/
lemma varRow_def (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) :
    varRow Y t v = fun i ↦ Y t v i :=
  rfl

/-- Entrywise evaluation of `varRow`. -/
@[simp, grind =]
lemma varRow_apply (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) (i : n) :
    varRow Y t v i = Y t v i :=
  rfl

/-- `varRow Y t v` agrees with `Matrix.row (Y t) v`. -/
lemma row_eq_varRow (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) :
    (Y t).row v = varRow Y t v :=
  rfl

/-- Columnwise vectorized time series $y_t = \mathrm{vec}(Y_t) : n \times m \to R$ obtained by
stacking the regional columns of $Y_t$. -/
def vecProcess (Y : ℤ → Matrix m n R) (t : ℤ) : n × m → R :=
  (Y t).vec

/-- Definitional equality for `vecProcess`. -/
lemma vecProcess_def (Y : ℤ → Matrix m n R) (t : ℤ) :
    vecProcess Y t = (Y t).vec :=
  rfl

/-- Pointwise evaluation of `vecProcess` on a pair `(i, v) : n × m`. -/
@[simp, grind =]
lemma vecProcess_apply (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) (v : m) :
    vecProcess Y t (i, v) = Y t v i :=
  rfl

/-- Evaluation of `vecProcess` on an arbitrary product index `p : n × m`. -/
lemma vecProcess_apply_prod (Y : ℤ → Matrix m n R) (t : ℤ) (p : n × m) :
    vecProcess Y t p = Y t p.2 p.1 :=
  rfl

/-- `vecProcess Y t (i, v)` agrees with the `v`-th coordinate of the `i`-th regional column
`regionCol Y t i`. -/
lemma vecProcess_eq_regionCol (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) (v : m) :
    vecProcess Y t (i, v) = regionCol Y t i v :=
  rfl

/-- `vecProcess Y t (i, v)` agrees with the `i`-th coordinate of the `v`-th variable row
`varRow Y t v`. -/
lemma vecProcess_eq_varRow (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) (v : m) :
    vecProcess Y t (i, v) = varRow Y t v i :=
  rfl

/-- Two matrix time series agree at time `t` if and only if all of their regional column slices
agree at time `t`. -/
lemma matrix_ext_iff_forall_regionCol {Y₁ Y₂ : ℤ → Matrix m n R} {t : ℤ} :
    Y₁ t = Y₂ t ↔ ∀ i : n, regionCol Y₁ t i = regionCol Y₂ t i :=
  ⟨fun h i ↦ funext fun v ↦ congr_fun (congr_fun h v) i,
    fun h ↦ Matrix.ext fun v i ↦ congr_fun (h i) v⟩

/-- Two matrix time series agree at time `t` if and only if all of their variable row slices agree
at time `t`. -/
lemma matrix_ext_iff_forall_varRow {Y₁ Y₂ : ℤ → Matrix m n R} {t : ℤ} :
    Y₁ t = Y₂ t ↔ ∀ v : m, varRow Y₁ t v = varRow Y₂ t v :=
  ⟨fun h v ↦ funext fun i ↦ congr_fun (congr_fun h v) i,
    fun h ↦ Matrix.ext fun v i ↦ congr_fun (h v) i⟩

/-- Columnwise vectorization at time `t` is injective. -/
@[simp, grind =]
lemma vecProcess_apply_inj {Y₁ Y₂ : ℤ → Matrix m n R} {t : ℤ} :
    vecProcess Y₁ t = vecProcess Y₂ t ↔ Y₁ t = Y₂ t :=
  Matrix.vec_inj

/-- Columnwise vectorization of an entire matrix time series is injective. -/
@[simp, grind =]
lemma vecProcess_inj {Y₁ Y₂ : ℤ → Matrix m n R} :
    vecProcess Y₁ = vecProcess Y₂ ↔ Y₁ = Y₂ :=
  ⟨fun h ↦ funext fun t ↦ vecProcess_apply_inj.mp (congr_fun h t), fun h ↦ h ▸ rfl⟩

/-- Vectorization of the zero matrix time series is the zero vector process. -/
@[simp, grind =]
lemma vecProcess_zero [Zero R] :
    vecProcess (0 : ℤ → Matrix m n R) = 0 :=
  rfl

/-- Regional column slice of the zero matrix time series vanishes. -/
@[simp, grind =]
lemma regionCol_zero [Zero R] (t : ℤ) (i : n) :
    regionCol (0 : ℤ → Matrix m n R) t i = 0 :=
  rfl

/-- Variable row slice of the zero matrix time series vanishes. -/
@[simp, grind =]
lemma varRow_zero [Zero R] (t : ℤ) (v : m) :
    varRow (0 : ℤ → Matrix m n R) t v = 0 :=
  rfl

/-- `vecProcess` commutes with addition of matrix time series. -/
@[simp, grind =]
lemma vecProcess_add [Add R] (Y₁ Y₂ : ℤ → Matrix m n R) :
    vecProcess (Y₁ + Y₂) = vecProcess Y₁ + vecProcess Y₂ :=
  rfl

/-- `regionCol` commutes with addition of matrix time series. -/
@[simp, grind =]
lemma regionCol_add [Add R] (Y₁ Y₂ : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionCol (Y₁ + Y₂) t i = regionCol Y₁ t i + regionCol Y₂ t i :=
  rfl

/-- `varRow` commutes with addition of matrix time series. -/
@[simp, grind =]
lemma varRow_add [Add R] (Y₁ Y₂ : ℤ → Matrix m n R) (t : ℤ) (v : m) :
    varRow (Y₁ + Y₂) t v = varRow Y₁ t v + varRow Y₂ t v :=
  rfl

/-- `vecProcess` commutes with negation of matrix time series. -/
@[simp, grind =]
lemma vecProcess_neg [Neg R] (Y : ℤ → Matrix m n R) :
    vecProcess (-Y) = -vecProcess Y :=
  rfl

/-- `vecProcess` commutes with subtraction of matrix time series. -/
@[simp, grind =]
lemma vecProcess_sub [Sub R] (Y₁ Y₂ : ℤ → Matrix m n R) :
    vecProcess (Y₁ - Y₂) = vecProcess Y₁ - vecProcess Y₂ :=
  rfl

/-- `regionCol` commutes with subtraction of matrix time series. -/
@[simp, grind =]
lemma regionCol_sub [Sub R] (Y₁ Y₂ : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionCol (Y₁ - Y₂) t i = regionCol Y₁ t i - regionCol Y₂ t i :=
  rfl

/-- `varRow` commutes with subtraction of matrix time series. -/
@[simp, grind =]
lemma varRow_sub [Sub R] (Y₁ Y₂ : ℤ → Matrix m n R) (t : ℤ) (v : m) :
    varRow (Y₁ - Y₂) t v = varRow Y₁ t v - varRow Y₂ t v :=
  rfl

/-- `vecProcess` commutes with scalar multiplication. -/
@[simp, grind =]
lemma vecProcess_smul {α : Type*} [SMul α R] (c : α) (Y : ℤ → Matrix m n R) :
    vecProcess (c • Y) = c • vecProcess Y :=
  rfl

/-- `regionCol` commutes with scalar multiplication. -/
@[simp, grind =]
lemma regionCol_smul {α : Type*} [SMul α R] (c : α) (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionCol (c • Y) t i = c • regionCol Y t i :=
  rfl

/-- `varRow` commutes with scalar multiplication. -/
@[simp, grind =]
lemma varRow_smul {α : Type*} [SMul α R] (c : α) (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) :
    varRow (c • Y) t v = c • varRow Y t v :=
  rfl

/-- Flat `Fin (N * M)`-indexed columnwise vectorization obtained from `vecProcess` via
`finProdFinEquiv : Fin N × Fin M ≃ Fin (N * M)`. -/
def vecProcessFin {M N : ℕ} (Y : ℤ → Matrix (Fin M) (Fin N) R) (t : ℤ) : Fin (N * M) → R :=
  vecProcess Y t ∘ finProdFinEquiv.symm

/-- Definitional equality for `vecProcessFin`. -/
lemma vecProcessFin_def {M N : ℕ} (Y : ℤ → Matrix (Fin M) (Fin N) R) (t : ℤ) :
    vecProcessFin Y t = vecProcess Y t ∘ finProdFinEquiv.symm :=
  rfl

/-- Pointwise evaluation of `vecProcessFin` at a flat coordinate `k : Fin (N * M)`. -/
lemma vecProcessFin_apply {M N : ℕ} (Y : ℤ → Matrix (Fin M) (Fin N) R) (t : ℤ)
    (k : Fin (N * M)) :
    vecProcessFin Y t k = vecProcess Y t (finProdFinEquiv.symm k) :=
  rfl

/-- Evaluating `vecProcessFin` at `finProdFinEquiv (i, v)` recovers entry `Y t v i` (variable `v`
in region `i` at time `t`). -/
@[simp, grind =]
lemma vecProcessFin_finProdFinEquiv {M N : ℕ} (Y : ℤ → Matrix (Fin M) (Fin N) R) (t : ℤ)
    (i : Fin N) (v : Fin M) :
    vecProcessFin Y t (finProdFinEquiv (i, v)) = Y t v i := by
  simp [vecProcessFin]

/-- Recovering `vecProcess` from `vecProcessFin` by precomposing with `finProdFinEquiv`. -/
lemma vecProcess_eq_vecProcessFin_comp {M N : ℕ} (Y : ℤ → Matrix (Fin M) (Fin N) R) (t : ℤ) :
    vecProcess Y t = vecProcessFin Y t ∘ finProdFinEquiv := by
  ext ⟨i, v⟩
  simp

/-- Flat `Fin (N * M)` vectorization of a matrix time series is injective. -/
@[simp, grind =]
lemma vecProcessFin_inj {M N : ℕ} {Y₁ Y₂ : ℤ → Matrix (Fin M) (Fin N) R} :
    vecProcessFin Y₁ = vecProcessFin Y₂ ↔ Y₁ = Y₂ := by
  refine ⟨fun h ↦ vecProcess_inj.mp ?_, fun h ↦ h ▸ rfl⟩
  ext t ⟨i, v⟩
  simpa [vecProcess_eq_vecProcessFin_comp] using congr_fun (congr_fun h t) (finProdFinEquiv (i, v))

end MatrixSlicesAndVec

/-! ### 2. Multi-Term Matrix Autoregression $\mathrm{MAR}_j(p)$ and Vectorized $\mathrm{VAR}(p)$ -/

section MARAndVAR

/-- A vector time series `y : ℤ → ι → R` satisfies a vector autoregressive model $\mathrm{VAR}(p)$
with lag coefficient matrices `Φ : Fin p → Matrix ι ι R` and innovation sequence `u : ℤ → ι → R` if
$y_t = \sum_{r=0}^{p-1} \Phi_r y_{t - (r + 1)} + u_t$ for all $t \in \mathbb{Z}$. -/
def SatisfiesVAR {ι R : Type*} [Fintype ι] [Semiring R] {p : ℕ}
    (Φ : Fin p → Matrix ι ι R) (u y : ℤ → ι → R) : Prop :=
  ∀ t : ℤ, y t = (∑ r : Fin p, Φ r *ᵥ y (t - ((r : ℕ) + 1 : ℤ))) + u t

/-- Definitional equality for `SatisfiesVAR`. -/
lemma satisfiesVAR_def {ι R : Type*} [Fintype ι] [Semiring R] {p : ℕ}
    (Φ : Fin p → Matrix ι ι R) (u y : ℤ → ι → R) :
    SatisfiesVAR Φ u y =
      (∀ t : ℤ, y t = (∑ r : Fin p, Φ r *ᵥ y (t - ((r : ℕ) + 1 : ℤ))) + u t) :=
  rfl

/-- Unfolding equivalence characterizing `SatisfiesVAR`. -/
@[simp, grind =]
lemma satisfiesVAR_iff {ι R : Type*} [Fintype ι] [Semiring R] {p : ℕ}
    {Φ : Fin p → Matrix ι ι R} {u y : ℤ → ι → R} :
    SatisfiesVAR Φ u y ↔
      ∀ t : ℤ, y t = (∑ r : Fin p, Φ r *ᵥ y (t - ((r : ℕ) + 1 : ℤ))) + u t :=
  Iff.rfl

private lemma sum_mulVec {ι m n R : Type*} [Fintype n] [Semiring R] (s : Finset ι)
    (M : ι → Matrix m n R) (x : n → R) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

/-- Reindexing a `SatisfiesVAR` system along an index equivalence `e : ι ≃ κ`. -/
theorem satisfiesVAR_reindex_iff {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R] {p : ℕ}
    (e : ι ≃ κ) (Φ : Fin p → Matrix ι ι R) (u y : ℤ → ι → R) :
    SatisfiesVAR (fun r ↦ Matrix.reindex e e (Φ r))
      (fun t ↦ u t ∘ e.symm) (fun t ↦ y t ∘ e.symm) ↔
      SatisfiesVAR Φ u y := by
  have hcomp : ∀ f : ι → R, (f ∘ e.symm) ∘ e = f := fun f ↦ by
    ext j
    simp
  simp only [satisfiesVAR_iff]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hi := congr_fun h (e i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.add_apply, Finset.sum_apply,
      Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hcomp] at hi
    simpa only [Pi.add_apply, Finset.sum_apply] using hi
  · ext k
    have hk := congr_fun h (e.symm k)
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hcomp]
    simpa only [Pi.add_apply, Finset.sum_apply] using hk

/-- Passing from a structural autoregressive equation $G_0 y_t = \sum_r \Psi_r y_{t-(r+1)} + u_t$
with invertible contemporaneous matrix $G_0 \in \mathrm{GL}_\iota(R)$ to the reduced-form
$\mathrm{VAR}(p)$ system $y_t = \sum_r (G_0^{-1} \Psi_r) y_{t-(r+1)} + G_0^{-1} u_t$. -/
theorem satisfiesVAR_of_units_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {p : ℕ} (G₀ : (Matrix ι ι R)ˣ) (Ψ : Fin p → Matrix ι ι R) (u y : ℤ → ι → R) :
    (∀ t : ℤ, (G₀ : Matrix ι ι R) *ᵥ y t =
      (∑ r : Fin p, Ψ r *ᵥ y (t - ((r : ℕ) + 1 : ℤ))) + u t) ↔
      SatisfiesVAR (fun r ↦ (↑G₀⁻¹ : Matrix ι ι R) * Ψ r)
        (fun t ↦ (↑G₀⁻¹ : Matrix ι ι R) *ᵥ u t) y := by
  have hsum : ∀ (M : Matrix ι ι R) (v : Fin p → ι → R),
      M *ᵥ ∑ r : Fin p, v r = ∑ r : Fin p, M *ᵥ v r := by
    intro M v
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [satisfiesVAR_iff]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg ((↑G₀⁻¹ : Matrix ι ι R) *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_add,
      hsum] using hmul
  · have hmul := congr_arg ((G₀ : Matrix ι ι R) *ᵥ ·) h
    simpa only [Matrix.mulVec_add, hsum, Matrix.mulVec_mulVec, ← mul_assoc, Units.mul_inv,
      Matrix.one_mul, Matrix.one_mulVec] using hmul

/-- Multi-term Kronecker lag matrix $\mathcal{A}_{r+1} = \sum_{j=1}^{J_r} (B_{r,j} \otimes A_{r,j})$
governing lag $r + 1$ of the vectorized $\mathrm{MAR}_j(p)$ representation. -/
def marLagMatrix {m n R : Type*} [Semiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) :
    Matrix (n × m) (n × m) R :=
  ∑ j : Fin (J r), B r j ⊗ₖ A r j

/-- Definitional equality for `marLagMatrix`. -/
lemma marLagMatrix_def {m n R : Type*} [Semiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) :
    marLagMatrix A B r = ∑ j : Fin (J r), B r j ⊗ₖ A r j :=
  rfl

/-- Entrywise evaluation of `marLagMatrix` on product indices. -/
@[simp, grind =]
lemma marLagMatrix_apply {m n R : Type*} [Semiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) (uv kl : n × m) :
    marLagMatrix A B r uv kl = ∑ j : Fin (J r), B r j uv.1 kl.1 * A r j uv.2 kl.2 := by
  simp [marLagMatrix, Matrix.sum_apply]

/-- Entrywise evaluation of `marLagMatrix` on explicit pair indices `(i₁, v₁)` and `(i₂, v₂)`. -/
lemma marLagMatrix_apply_mk {m n R : Type*} [Semiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p)
    (i₁ i₂ : n) (v₁ v₂ : m) :
    marLagMatrix A B r (i₁, v₁) (i₂, v₂) = ∑ j : Fin (J r), B r j i₁ i₂ * A r j v₁ v₂ :=
  marLagMatrix_apply A B r (i₁, v₁) (i₂, v₂)

/-- Action of `marLagMatrix` on a vectorized matrix `X.vec`: multiplying by
$\sum_{j} (B_{r,j} \otimes A_{r,j})$ equals vectorizing $\sum_{j} A_{r,j} X B_{r,j}^\top$. -/
@[simp, grind =]
theorem marLagMatrix_mulVec_vec {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R) (r : Fin p) (X : Matrix m n R) :
    marLagMatrix A B r *ᵥ X.vec = (∑ j : Fin (J r), A r j * X * (B r j)ᵀ).vec := by
  rw [marLagMatrix_def, sum_mulVec, Matrix.vec_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Matrix.kronecker_mulVec_vec (A r j) X (B r j)

/-- A matrix time series `Y : ℤ → Matrix m n R` satisfies the multi-term matrix autoregressive
model $\mathrm{MAR}_j(p)$ with coefficient families `A`, `B` and matrix innovation sequence `U` if
$Y_t = \sum_{r=0}^{p-1} \sum_{j=0}^{J_r - 1} A_{r,j} Y_{t - (r + 1)} B_{r,j}^\top + U_t$ for all
$t \in \mathbb{Z}$. -/
def SatisfiesMAR {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Matrix m n R) : Prop :=
  ∀ t : ℤ,
    Y t = (∑ r : Fin p, ∑ j : Fin (J r), A r j * Y (t - ((r : ℕ) + 1 : ℤ)) * (B r j)ᵀ) + U t

/-- Definitional equality for `SatisfiesMAR`. -/
lemma satisfiesMAR_def {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Matrix m n R) :
    SatisfiesMAR A B U Y =
      (∀ t : ℤ,
        Y t = (∑ r : Fin p, ∑ j : Fin (J r), A r j * Y (t - ((r : ℕ) + 1 : ℤ)) * (B r j)ᵀ) + U t) :=
  rfl

/-- Unfolding equivalence characterizing `SatisfiesMAR`. -/
@[simp, grind =]
lemma satisfiesMAR_iff {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    {p : ℕ} {J : Fin p → ℕ}
    {A : (r : Fin p) → Fin (J r) → Matrix m m R}
    {B : (r : Fin p) → Fin (J r) → Matrix n n R}
    {U Y : ℤ → Matrix m n R} :
    SatisfiesMAR A B U Y ↔
      ∀ t : ℤ,
        Y t = (∑ r : Fin p, ∑ j : Fin (J r), A r j * Y (t - ((r : ℕ) + 1 : ℤ)) * (B r j)ᵀ) + U t :=
  Iff.rfl

/-- Single-time-step equivalence between the $\mathrm{MAR}_j(p)$ matrix recursion at time `t` and
the vectorized $\mathrm{VAR}(p)$ recursion with lag matrices `marLagMatrix A B` at time `t`. -/
theorem mar_eq_iff_var_vec_eq {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Matrix m n R) (t : ℤ) :
    (Y t = (∑ r : Fin p, ∑ j : Fin (J r), A r j * Y (t - ((r : ℕ) + 1 : ℤ)) * (B r j)ᵀ) + U t) ↔
      (vecProcess Y t =
        (∑ r : Fin p, marLagMatrix A B r *ᵥ vecProcess Y (t - ((r : ℕ) + 1 : ℤ))) +
          vecProcess U t) := by
  rw [← Matrix.vec_inj, Matrix.vec_add, Matrix.vec_sum]
  simp_rw [← marLagMatrix_mulVec_vec, vecProcess_def]

/-- Exact equivalence between the multi-term matrix autoregressive model $\mathrm{MAR}_j(p)$ and
the structured vector autoregressive model $\mathrm{VAR}(p)$ for the columnwise vectorized process
`vecProcess Y` with Kronecker-sum lag matrices `marLagMatrix A B`. -/
theorem satisfiesMAR_iff_satisfiesVAR_vec {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Matrix m n R) :
    SatisfiesMAR A B U Y ↔ SatisfiesVAR (marLagMatrix A B) (vecProcess U) (vecProcess Y) := by
  simp only [satisfiesMAR_iff, satisfiesVAR_iff]
  exact forall_congr' (mar_eq_iff_var_vec_eq A B U Y)

/-- Sample-path lift of `satisfiesMAR_iff_satisfiesVAR_vec` for stochastic matrix processes `Y, U`
on a sample space `Ω`. -/
theorem forall_satisfiesMAR_iff_forall_satisfiesVAR_vec {Ω m n R : Type*}
    [Fintype m] [Fintype n] [CommSemiring R] {p : ℕ} {J : Fin p → ℕ}
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Ω → Matrix m n R) :
    (∀ ω : Ω, SatisfiesMAR A B (fun t ↦ U t ω) (fun t ↦ Y t ω)) ↔
      (∀ ω : Ω,
        SatisfiesVAR (marLagMatrix A B) (fun t ↦ (U t ω).vec) (fun t ↦ (Y t ω).vec)) :=
  forall_congr' fun ω ↦ satisfiesMAR_iff_satisfiesVAR_vec A B (fun t ↦ U t ω) (fun t ↦ Y t ω)

/-- Almost-everywhere lift of `satisfiesMAR_iff_satisfiesVAR_vec` for stochastic matrix processes
on a measure space `(Ω, μ)`. -/
theorem ae_satisfiesMAR_iff_ae_satisfiesVAR_vec {Ω m n R : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [CommSemiring R] {p : ℕ} {J : Fin p → ℕ}
    (μ : Measure Ω)
    (A : (r : Fin p) → Fin (J r) → Matrix m m R)
    (B : (r : Fin p) → Fin (J r) → Matrix n n R)
    (U Y : ℤ → Ω → Matrix m n R) :
    (∀ᵐ ω ∂μ, SatisfiesMAR A B (fun t ↦ U t ω) (fun t ↦ Y t ω)) ↔
      (∀ᵐ ω ∂μ,
        SatisfiesVAR (marLagMatrix A B) (fun t ↦ (U t ω).vec) (fun t ↦ (Y t ω).vec)) :=
  Filter.eventually_congr <| Filter.Eventually.of_forall fun ω ↦
    satisfiesMAR_iff_satisfiesVAR_vec A B (fun t ↦ U t ω) (fun t ↦ Y t ω)

/-- Whenever $0 \le J \le (\min(M, N))^2$, the single-lag identified $\mathrm{MAR}_j$ parameter
count $(M^2 + N^2) J - J^2$ does not exceed the unrestricted $\mathrm{VAR}$ lag matrix dimension
$(M N)^2$, with equality when $J = (\min(M, N))^2$. -/
theorem mar_param_count_le_var_param_count {M N J : ℕ} (hJ : J ≤ (min M N) ^ 2) :
    (M ^ 2 + N ^ 2) * J - J ^ 2 ≤ (M * N) ^ 2 := by
  have hJM : J ≤ M ^ 2 := hJ.trans (Nat.pow_le_pow_left (min_le_left M N) 2)
  have hJN : J ≤ N ^ 2 := hJ.trans (Nat.pow_le_pow_left (min_le_right M N) 2)
  have hJsq : J ^ 2 ≤ (M ^ 2 + N ^ 2) * J := by
    calc
      J ^ 2 = J * J := sq J
      _ ≤ (M ^ 2 + N ^ 2) * J := Nat.mul_le_mul_right J (hJM.trans (Nat.le_add_right _ _))
  zify [hJsq]
  have hdiff : 0 ≤ ((M : ℤ) ^ 2 - (J : ℤ)) * ((N : ℤ) ^ 2 - (J : ℤ)) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hJM)) (sub_nonneg.mpr (by exact_mod_cast hJN))
  have hfac : ((M : ℤ) * (N : ℤ)) ^ 2 - (((M : ℤ) ^ 2 + (N : ℤ) ^ 2) * (J : ℤ) - (J : ℤ) ^ 2) =
      ((M : ℤ) ^ 2 - (J : ℤ)) * ((N : ℤ) ^ 2 - (J : ℤ)) := by ring
  linarith

end MARAndVAR

end Papers.arxiv_2602_12710
