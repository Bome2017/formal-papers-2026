module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_32505.EvdPseudoGrad
public import Papers.arxiv_2609_32505.PreliminariesForward

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Reverse-Mode Differentiation of SVD in the Degenerate Case

Formalization of `\label{theorem:svd_degenerate}` and the block-form lemma
(`appendix.tex:1032-1515`) from Parkina et al., *Fast Differentiable SVD on GPU via Polar
Decomposition* (`arXiv:2609.32505`): closed-form `svdDegenerateGrad`, variational optimality,
gauge-invariant pairing, degenerate SVD curve chain rule
(`hasDerivAt_loss_along_degenerate_svd_curve`), block-form `2 × 2` inversion, and concrete
`3 × 3` witness.

## Source correspondence

* Appendix H (`appendix.tex:1032-1515`): `\label{theorem:svd_degenerate}` and block-form `Lemma`.

## Formalization notes

None.
-/

public section

open Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Degenerate SVD Mask, Closed-Form Gradient, and Variational Problem -/

section DegenerateSvdProblem

/-- Mask $G_{ij} = (2 \sigma_i)^{-1}$ when $\sigma_i = \sigma_j > 0$ and $0$ otherwise. -/
noncomputable def svdDegenerateZeroMask {n : Type*} (σ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if σ i = σ j ∧ 0 < σ i then (2 * σ i)⁻¹ else 0
theorem svdDegenerateZeroMask_def {n : Type*} (σ : n → ℝ) : svdDegenerateZeroMask σ =
    Matrix.of fun i j ↦ if σ i = σ j ∧ 0 < σ i then (2 * σ i)⁻¹ else 0 := (rfl)
@[simp, grind =] theorem svdDegenerateZeroMask_apply {n : Type*} (σ : n → ℝ) (i j : n) :
    svdDegenerateZeroMask σ i j = if σ i = σ j ∧ 0 < σ i then (2 * σ i)⁻¹ else 0 := (rfl)

/-- `svdDegenerateZeroMask σ` is symmetric. -/
@[simp] theorem isSymm_svdDegenerateZeroMask {n : Type*} (σ : n → ℝ) :
    (svdDegenerateZeroMask σ).IsSymm := by
  ext i j; by_cases h : σ i = σ j <;> [simp [h]; simp [h, Ne.symm h]]

/-- `svdDegenerateZeroMask σ` vanishes when `σ i ≠ σ j`. -/
theorem svdDegenerateZeroMask_apply_of_ne {n : Type*} {σ : n → ℝ} {i j : n} (h : σ i ≠ σ j) :
    svdDegenerateZeroMask σ i j = 0 := by rw [svdDegenerateZeroMask_apply, ite_eq_right (h ·.1)]

/-- `svdDegenerateZeroMask σ` vanishes when `σ i ≤ 0`. -/
theorem svdDegenerateZeroMask_apply_of_nonpos {n : Type*} {σ : n → ℝ} {i : n} (hi : σ i ≤ 0)
    (j : n) : svdDegenerateZeroMask σ i j = 0 := by
  rw [svdDegenerateZeroMask_apply, ite_eq_right (not_lt.mpr hi ·.2)]

/-- On equal positive singular values, `svdDegenerateZeroMask σ i j = (2 * σ i)⁻¹`. -/
theorem svdDegenerateZeroMask_apply_of_eq_pos {n : Type*} {σ : n → ℝ} {i j : n} (heq : σ i = σ j)
    (hpos : 0 < σ i) : svdDegenerateZeroMask σ i j = (2 * σ i)⁻¹ := by
  rw [svdDegenerateZeroMask_apply, ite_eq_left ⟨heq, hpos⟩]

/-- Degenerate SVD backward gradient formula
$U \bigl(F \odot ((A - A^\top) \Sigma + \Sigma (B - B^\top)) + \overline{\Sigma} +
G \odot \mathrm{skew}(A - B)\bigr) V^\top$ with $A = U^\top \overline{U}$,
$B = V^\top \overline{V}$. -/
noncomputable def svdDegenerateGrad {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) : Matrix m p ℝ :=
  let A := Uᵀ * Ubar; let B := Vᵀ * Vbar
  U * (svdGapInvMask σ ⊙ ((A - Aᵀ) * diagonal σ + diagonal σ * (B - Bᵀ)) + Sbar +
    svdDegenerateZeroMask σ ⊙ skewPart (A - B)) * Vᵀ
theorem svdDegenerateGrad_def {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) : svdDegenerateGrad U σ V Ubar Sbar Vbar =
      U * (svdGapInvMask σ ⊙ ((Uᵀ * Ubar - (Uᵀ * Ubar)ᵀ) * diagonal σ +
        diagonal σ * (Vᵀ * Vbar - (Vᵀ * Vbar)ᵀ)) + Sbar +
        svdDegenerateZeroMask σ ⊙ skewPart (Uᵀ * Ubar - Vᵀ * Vbar)) * Vᵀ := (rfl)

/-- Zero incoming sensitivities yield `0` under `svdDegenerateGrad`. -/
@[simp] theorem svdDegenerateGrad_zero {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) :
    svdDegenerateGrad U σ V 0 0 0 = 0 := by simp [svdDegenerateGrad_def]

/-- `svdDegenerateGrad` is additive in `(Ubar, Sbar, Vbar)`. -/
theorem svdDegenerateGrad_add {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ)
    (Ubar₁ Ubar₂ : Matrix m n ℝ) (Sbar₁ Sbar₂ : Matrix n n ℝ) (Vbar₁ Vbar₂ : Matrix p n ℝ) :
    svdDegenerateGrad U σ V (Ubar₁ + Ubar₂) (Sbar₁ + Sbar₂) (Vbar₁ + Vbar₂) =
      svdDegenerateGrad U σ V Ubar₁ Sbar₁ Vbar₁ +
        svdDegenerateGrad U σ V Ubar₂ Sbar₂ Vbar₂ := by
  simp only [svdDegenerateGrad_def, Matrix.mul_add, transpose_add, Matrix.add_mul,
    add_sub_add_comm, skewPart_add, hadamard_add]; abel

/-- `svdDegenerateGrad` is `ℝ`-homogeneous in `(Ubar, Sbar, Vbar)`. -/
theorem svdDegenerateGrad_smul {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) (c : ℝ)
    (Ubar : Matrix m n ℝ) (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    svdDegenerateGrad U σ V (c • Ubar) (c • Sbar) (c • Vbar) =
      c • svdDegenerateGrad U σ V Ubar Sbar Vbar := by
  simp only [svdDegenerateGrad_def, Matrix.mul_smul, transpose_smul, ← smul_sub, Matrix.smul_mul,
    skewPart_smul, ← smul_add, hadamard_smul]

/-- Reindexing singular-value columns by `e : n' ≃ n` leaves `svdDegenerateGrad` unchanged. -/
theorem svdDegenerateGrad_submatrix_right {m p n n' : Type*} [Fintype m] [Fintype p]
    [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] (e : n' ≃ n)
    (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    svdDegenerateGrad (U.submatrix id e) (σ ∘ e) (V.submatrix id e)
      (Ubar.submatrix id e) (Sbar.submatrix e e) (Vbar.submatrix id e) =
      svdDegenerateGrad U σ V Ubar Sbar Vbar := by
  rw [svdDegenerateGrad_def, svdDegenerateGrad_def,
    show (U.submatrix id e)ᵀ * Ubar.submatrix id e = (Uᵀ * Ubar).submatrix e e from
      Matrix.ext fun i j ↦ by simp [Matrix.mul_apply],
    show (V.submatrix id e)ᵀ * Vbar.submatrix id e = (Vᵀ * Vbar).submatrix e e from
      Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]]
  conv_rhs =>
    rw [← submatrix_id_id (U * _ * Vᵀ), ← submatrix_mul_equiv _ Vᵀ id e id,
      ← submatrix_mul_equiv U _ id e e, ← transpose_submatrix]
  congr 2; ext i j
  simp [hadamard_apply, svdGapInvMask_apply, mul_diagonal, diagonal_mul, skewPart_apply]

/-- Observable skew-symmetric perturbation pair `(ΩU, ΩV)` for degenerate SVD. -/
def IsDegenerateSvdObsSkew {n : Type*} (σ : n → ℝ) (ΩU ΩV : Matrix n n ℝ) : Prop :=
  ΩUᵀ = -ΩU ∧ ΩVᵀ = -ΩV ∧
    ∀ i j, σ i = σ j → (σ i = 0 → ΩU i j = 0 ∧ ΩV i j = 0) ∧ (0 < σ i → ΩU i j + ΩV i j = 0)
theorem isDegenerateSvdObsSkew_def {n : Type*} (σ : n → ℝ) (ΩU ΩV : Matrix n n ℝ) :
    IsDegenerateSvdObsSkew σ ΩU ΩV = (ΩUᵀ = -ΩU ∧ ΩVᵀ = -ΩV ∧ ∀ i j, σ i = σ j →
      (σ i = 0 → ΩU i j = 0 ∧ ΩV i j = 0) ∧ (0 < σ i → ΩU i j + ΩV i j = 0)) := (rfl)
@[simp, grind =] theorem isDegenerateSvdObsSkew_iff {n : Type*} {σ : n → ℝ}
    {ΩU ΩV : Matrix n n ℝ} : IsDegenerateSvdObsSkew σ ΩU ΩV ↔ ΩUᵀ = -ΩU ∧ ΩVᵀ = -ΩV ∧
      ∀ i j, σ i = σ j → (σ i = 0 → ΩU i j = 0 ∧ ΩV i j = 0) ∧
        (0 < σ i → ΩU i j + ΩV i j = 0) := (Iff.rfl)

/-- `(0, 0)` is an observable degenerate-SVD perturbation pair. -/
theorem isDegenerateSvdObsSkew_zero {n : Type*} (σ : n → ℝ) :
    IsDegenerateSvdObsSkew σ (0 : Matrix n n ℝ) 0 :=
  ⟨by simp, by simp, fun _ _ _ ↦ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ add_zero 0⟩⟩

/-- Skew-symmetry forces the diagonal entries of `ΩU` and `ΩV` to vanish. -/
theorem IsDegenerateSvdObsSkew.apply_self {n : Type*} {σ : n → ℝ} {ΩU ΩV : Matrix n n ℝ}
    (h : IsDegenerateSvdObsSkew σ ΩU ΩV) (i : n) : ΩU i i = 0 ∧ ΩV i i = 0 :=
  ⟨self_eq_neg.mp (congr_fun (congr_fun h.1 i) i),
    self_eq_neg.mp (congr_fun (congr_fun h.2.1 i) i)⟩

/-- Feasible candidate `G` for the degenerate SVD pseudo-gradient problem at `(U, σ, V)`. -/
def IsDegenerateSvdPseudoGradCandidate {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar Sbar Vbar G : Matrix n n ℝ) : Prop :=
  ∀ D ΩU ΩV : Matrix n n ℝ, D.IsDiag → IsDegenerateSvdObsSkew σ ΩU ΩV →
    ⟪G, U * (ΩU * diagonal σ + D - diagonal σ * ΩV) * Vᵀ⟫_ℝ =
      ⟪Ubar, U * ΩU⟫_ℝ + ⟪Sbar, D⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ
theorem isDegenerateSvdPseudoGradCandidate_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar Sbar Vbar G : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G =
      (∀ D ΩU ΩV : Matrix n n ℝ, D.IsDiag → IsDegenerateSvdObsSkew σ ΩU ΩV →
        ⟪G, U * (ΩU * diagonal σ + D - diagonal σ * ΩV) * Vᵀ⟫_ℝ =
          ⟪Ubar, U * ΩU⟫_ℝ + ⟪Sbar, D⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ) := (rfl)
@[simp, grind =] theorem isDegenerateSvdPseudoGradCandidate_iff {n : Type*} [Fintype n]
    [DecidableEq n] {U : Matrix n n ℝ} {σ : n → ℝ} {V : Matrix n n ℝ}
    {Ubar Sbar Vbar G : Matrix n n ℝ} :
    IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G ↔
      ∀ D ΩU ΩV : Matrix n n ℝ, D.IsDiag → IsDegenerateSvdObsSkew σ ΩU ΩV →
        ⟪G, U * (ΩU * diagonal σ + D - diagonal σ * ΩV) * Vᵀ⟫_ℝ =
          ⟪Ubar, U * ΩU⟫_ℝ + ⟪Sbar, D⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ := (Iff.rfl)

/-- Minimum-Frobenius-norm degenerate SVD pseudo-gradient predicate. -/
def IsDegenerateSvdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar Sbar Vbar Gstar : Matrix n n ℝ) : Prop :=
  IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Gstar ∧
    ∀ G, IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G → ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2
theorem isDegenerateSvdPseudoGrad_def {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar Sbar Vbar Gstar : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar Gstar =
      (IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Gstar ∧
        ∀ G, IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G →
          ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2) := (rfl)
@[simp, grind =] theorem isDegenerateSvdPseudoGrad_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} {σ : n → ℝ} {V : Matrix n n ℝ} {Ubar Sbar Vbar Gstar : Matrix n n ℝ} :
    IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar Gstar ↔
      IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Gstar ∧
        ∀ G, IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G →
          ‖Gstar‖ ^ 2 ≤ ‖G‖ ^ 2 := (Iff.rfl)

/-- Characterization of `IsDegenerateSvdPseudoGrad` via `IsLeast`. -/
theorem isDegenerateSvdPseudoGrad_iff_isLeast {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (σ : n → ℝ) (V : Matrix n n ℝ) (Ubar Sbar Vbar Gstar : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar Gstar ↔
      IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Gstar ∧
        IsLeast ((fun G ↦ ‖G‖ ^ 2) ''
          {G | IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G}) (‖Gstar‖ ^ 2) :=
  ⟨fun ⟨hC, hmin⟩ ↦ ⟨hC, ⟨Gstar, hC, rfl⟩, fun _ ⟨G, hG, hEq⟩ ↦ hEq ▸ hmin G hG⟩,
    fun ⟨hC, _, hlb⟩ ↦ ⟨hC, fun G hG ↦ hlb ⟨G, hG, rfl⟩⟩⟩

end DegenerateSvdProblem

/-! ### 2. Algebraic Feasibility, Pythagorean Uniqueness, and Gauge-Invariant Pairing -/

section DegenerateSvdProof

private theorem real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa using frobenius_inner_eq_trace_conjTranspose_mul A B
private theorem ortho_conj_mul {n : Type*} [Fintype n] [DecidableEq n] {U V : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    Uᵀ * (U * M * Vᵀ) * V = M := by
  simp only [Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hV, Matrix.mul_one]
  rw [← Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hU, Matrix.one_mul]
private theorem inner_conj_uv_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    (R C : Matrix n n ℝ) : ⟪U * R * Vᵀ, U * C * Vᵀ⟫_ℝ = ⟪R, C⟫_ℝ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, transpose_mul,
    transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U _, (mem_orthogonalGroup_iff' n ℝ).mp hU, Matrix.one_mul,
    trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [(mem_orthogonalGroup_iff' n ℝ).mp hV, Matrix.mul_one]
private theorem inner_skew_left_eq_skewPart {n : Type*} [Fintype n] (U Ubar : Matrix n n ℝ)
    {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) : ⟪Ubar, U * Ω⟫_ℝ = ⟪skewPart (Uᵀ * Ubar), Ω⟫_ℝ := by
  have h0 : ⟪symPart (Uᵀ * Ubar), Ω⟫_ℝ = 0 := by
    rw [← (skewPart_eq_self_iff Ω).mpr hΩ, frobenius_inner_symPart_skewPart]
  have h1 : ⟪Ubar, U * Ω⟫_ℝ = ⟪Uᵀ * Ubar, Ω⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [h1]; nth_rw 1 [← symPart_add_skewPart (Uᵀ * Ubar)]; rw [inner_add_left, h0, zero_add]
private theorem skew_entry {n : Type*} {M : Matrix n n ℝ} (hM : Mᵀ = -M) (i j : n) :
    M j i = -M i j := by simpa [transpose_apply] using congr_fun (congr_fun hM i) j
private theorem sq_sub_sq_ne_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    b ^ 2 - a ^ 2 ≠ 0 := fun h ↦ hne ((sq_eq_sq₀ ha hb).mp (sub_eq_zero.mp h).symm)
private theorem sum_double_symm {n : Type*} [Fintype n] (f : n → n → ℝ) :
    2 * ∑ i : n, ∑ j : n, f i j = ∑ i : n, ∑ j : n, (f i j + f j i) := by
  have hswap : ∑ i : n, ∑ j : n, f j i = ∑ i : n, ∑ j : n, f i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, hswap]; ring
private noncomputable def svdDegenerateMid0 {n : Type*} [Fintype n] [DecidableEq n]
    (σ : n → ℝ) (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  svdGapInvMask σ ⊙ ((A - Aᵀ) * diagonal σ + diagonal σ * (B - Bᵀ)) +
    svdDegenerateZeroMask σ ⊙ skewPart (A - B)
private theorem svdDegenerateGrad_eq_mid0 {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ) (Ubar : Matrix m n ℝ)
    (Sbar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) : svdDegenerateGrad U σ V Ubar Sbar Vbar =
      U * (svdDegenerateMid0 σ (Uᵀ * Ubar) (Vᵀ * Vbar) + Sbar) * Vᵀ := by
  rw [svdDegenerateGrad_def]; dsimp only [svdDegenerateMid0]; rw [add_right_comm]
private theorem svdDegenerateMid0_apply_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (A B : Matrix n n ℝ) {i j : n} (hne : σ i ≠ σ j) :
    svdDegenerateMid0 σ A B i j =
      (σ j ^ 2 - σ i ^ 2)⁻¹ * ((A i j - A j i) * σ j + σ i * (B i j - B j i)) := by
  simp [svdDegenerateMid0, svdGapInvMask_apply, sq_sub_sq_ne_zero_of_nonneg (hσ i) (hσ j) hne,
    hne, mul_diagonal, diagonal_mul]
private theorem svdDegenerateMid0_apply_of_eq_nonpos {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (A B : Matrix n n ℝ) {i j : n} (heq : σ i = σ j) (hni : σ i ≤ 0) :
    svdDegenerateMid0 σ A B i j = 0 := by
  simp [svdDegenerateMid0, svdGapInvMask_apply, ← heq, not_lt.mpr hni]
private theorem svdDegenerateMid0_apply_of_eq_pos {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (A B : Matrix n n ℝ) {i j : n} (heq : σ i = σ j) (hp : 0 < σ i) :
    svdDegenerateMid0 σ A B i j = (2 * σ i)⁻¹ * skewPart (A - B) i j := by
  simp only [svdDegenerateMid0, Matrix.add_apply, hadamard_apply, svdGapInvMask_apply, heq,
    sub_self, ↓reduceIte, zero_mul, zero_add, svdDegenerateZeroMask_apply_of_eq_pos heq hp]
private theorem isDegenerateSvdObsSkew_piecewise {n : Type*} (σ : n → ℝ) (fU fV g : n → n → ℝ)
    (hfU : ∀ i j, σ i ≠ σ j → fU j i = -fU i j) (hfV : ∀ i j, σ i ≠ σ j → fV j i = -fV i j)
    (hg : ∀ i j, σ i = σ j → 0 < σ i → g j i = -g i j) :
    IsDegenerateSvdObsSkew σ
      (Matrix.of fun i j ↦ if σ i ≠ σ j then fU i j else if 0 < σ i then g i j else 0)
      (Matrix.of fun i j ↦ if σ i ≠ σ j then fV i j else if 0 < σ i then -g i j else 0) := by
  have hsk (f h : n → n → ℝ) (hf : ∀ i j, σ i ≠ σ j → f j i = -f i j)
      (hh : ∀ i j, σ i = σ j → 0 < σ i → h j i = -h i j) :
      (Matrix.of fun i j ↦ if σ i ≠ σ j then f i j else if 0 < σ i then h i j else 0)ᵀ =
        -(Matrix.of fun i j ↦ if σ i ≠ σ j then f i j else if 0 < σ i then h i j else 0) := by
    ext i j; by_cases hij : σ i = σ j
    · by_cases hp : 0 < σ i <;> simp [← hij, hp, fun h ↦ hh i j hij h]
    · simp [hij, Ne.symm hij, hf i j hij]
  refine ⟨hsk fU g hfU hg, hsk fV _ hfV fun i j h hp ↦ by simp [hg i j h hp],
    fun i j heq ↦ ⟨fun hi0 ↦ by simp [← heq, hi0], fun hp ↦ by simp [← heq, hp]⟩⟩

/-- Algebraic feasibility of `svdDegenerateGrad` under `IsDegenerateSvdPseudoGradCandidate`. -/
theorem isDegenerateSvdPseudoGradCandidate_svdDegenerateGrad {n : Type*} [Fintype n]
    [DecidableEq n] {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix n n ℝ)
    {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar
      (svdDegenerateGrad U σ V Ubar Sbar Vbar) := by
  intro D ΩU ΩV hD hΩ; let A := Uᵀ * Ubar; let B := Vᵀ * Vbar
  let R := svdDegenerateMid0 σ A B + Sbar; let C := ΩU * diagonal σ + D - diagonal σ * ΩV
  rw [svdDegenerateGrad_eq_mid0, inner_conj_uv_orthogonal hU hV,
    inner_skew_left_eq_skewPart U Ubar hΩ.1, inner_skew_left_eq_skewPart V Vbar hΩ.2.1]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  simp only [frobenius_real_inner_eq_sum_mul, ← Finset.sum_add_distrib]
  rw [sum_double_symm (fun i j ↦ R i j * C i j), sum_double_symm (fun i j ↦
    skewPart A i j * ΩU i j + Sbar i j * D i j + skewPart B i j * ΩV i j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hσij : σ i = σ j
  · have heq (a b : n) (hab : σ a = σ b) : R a b * C a b =
        skewPart A a b * ΩU a b + Sbar a b * D a b + skewPart B a b * ΩV a b := by
      rcases eq_or_ne a b with rfl | hne
      · simp [R, C, svdDegenerateMid0, svdGapInvMask_apply, mul_diagonal, diagonal_mul,
          skewPart_apply, (hΩ.apply_self a).1, (hΩ.apply_self a).2]
      · by_cases hp : 0 < σ a
        · have hVeq := eq_neg_of_add_eq_zero_right ((hΩ.2.2 a b hab).2 hp)
          simp [R, C, hSbar hne, hD hne, svdDegenerateMid0_apply_of_eq_pos A B hab hp,
            mul_diagonal, diagonal_mul, skewPart_apply, hVeq, ← hab]
          field_simp [hp.ne']; ring
        · have h0 := (hΩ.2.2 a b hab).1 (le_antisymm (not_lt.mp hp) (hσ a))
          simp [R, hSbar hne, svdDegenerateMid0_apply_of_eq_nonpos A B hab (not_lt.mp hp),
            h0.1, h0.2]
    rw [heq i j hσij, heq j i hσij.symm]
  · have hij : i ≠ j := fun h ↦ hσij (congrArg σ h)
    simp only [R, Matrix.add_apply, hSbar hij, hSbar hij.symm, add_zero,
      svdDegenerateMid0_apply_of_ne hσ A B hσij,
      svdDegenerateMid0_apply_of_ne hσ A B (Ne.symm hσij),
      show σ i ^ 2 - σ j ^ 2 = -(σ j ^ 2 - σ i ^ 2) by ring, C, Matrix.sub_apply,
      Matrix.add_apply, mul_diagonal, diagonal_mul, hD hij, hD hij.symm, add_zero,
      skew_entry hΩ.1 i j, skew_entry hΩ.2.1 i j, skewPart_apply]
    field_simp [sq_sub_sq_ne_zero_of_nonneg (hσ i) (hσ j) hσij]; ring

private theorem svdDegenerateMid0_eq_obs_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (A B : Matrix n n ℝ) :
    ∃ ΩU ΩV : Matrix n n ℝ, IsDegenerateSvdObsSkew σ ΩU ΩV ∧
      ΩU * diagonal σ - diagonal σ * ΩV = svdDegenerateMid0 σ A B := by
  let R0 := svdDegenerateMid0 σ A B
  let fU (i j : n) := (σ j ^ 2 - σ i ^ 2)⁻¹ * (σ j * R0 i j + σ i * R0 j i)
  let fV (i j : n) := (σ j ^ 2 - σ i ^ 2)⁻¹ * (σ i * R0 i j + σ j * R0 j i)
  let g (i j : n) := (2 * σ i)⁻¹ * R0 i j
  have hsym (a b : ℝ) : a ^ 2 - b ^ 2 = -(b ^ 2 - a ^ 2) := by ring
  refine ⟨_, _, isDegenerateSvdObsSkew_piecewise σ fU fV g
    (fun i j _ ↦ by dsimp only [fU]; rw [hsym, inv_neg]; ring)
    (fun i j _ ↦ by dsimp only [fV]; rw [hsym, inv_neg]; ring)
    (fun i j h hp ↦ by
      simp only [g, R0, svdDegenerateMid0_apply_of_eq_pos A B h.symm (h ▸ hp),
        svdDegenerateMid0_apply_of_eq_pos A B h hp, ← h, skewPart_apply]; ring), ?_⟩
  ext i j; simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, of_apply]
  by_cases h : σ i = σ j
  · by_cases hp : 0 < σ i
    · simp [← h, hp, g]; field_simp [hp.ne']; ring
    · simp [← h, hp, svdDegenerateMid0_apply_of_eq_nonpos A B h (not_lt.mp hp)]
  · simp [h, fU, fV]; field_simp [sq_sub_sq_ne_zero_of_nonneg (hσ i) (hσ j) h]; ring

/-- Exact Frobenius norm-squared Pythagorean identity for any candidate `G`. -/
theorem frobenius_norm_sq_eq_svdDegenerateGrad_add_sub {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) {G : Matrix n n ℝ}
    (hG : IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar G) :
    ‖G‖ ^ 2 = ‖svdDegenerateGrad U σ V Ubar Sbar Vbar‖ ^ 2 +
      ‖G - svdDegenerateGrad U σ V Ubar Sbar Vbar‖ ^ 2 := by
  set Gstar := svdDegenerateGrad U σ V Ubar Sbar Vbar
  obtain ⟨ΩU, ΩV, hΩ, hR⟩ := svdDegenerateMid0_eq_obs_decomp hσ (Uᵀ * Ubar) (Vᵀ * Vbar)
  have h1 := hG Sbar ΩU ΩV hSbar hΩ
  have h2 := isDegenerateSvdPseudoGradCandidate_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar
    Sbar ΩU ΩV hSbar hΩ
  rw [add_sub_right_comm, hR, ← svdDegenerateGrad_eq_mid0] at h1 h2
  conv_lhs => rw [show G = Gstar + (G - Gstar) from (add_sub_cancel Gstar G).symm]
  rw [norm_add_sq_real, inner_sub_right, real_inner_comm G Gstar, h1, h2, sub_self]; ring

/-- `svdDegenerateGrad` solves the minimum-Frobenius-norm degenerate SVD pseudo-gradient
problem. -/
theorem isDegenerateSvdPseudoGrad_svdDegenerateGrad {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar (svdDegenerateGrad U σ V Ubar Sbar Vbar) :=
  ⟨isDegenerateSvdPseudoGradCandidate_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar, fun G hG ↦ by
    rw [frobenius_norm_sq_eq_svdDegenerateGrad_add_sub hU hV hσ Ubar hSbar Vbar hG]
    linarith [sq_nonneg ‖G - svdDegenerateGrad U σ V Ubar Sbar Vbar‖]⟩

/-- `G` is a degenerate SVD pseudo-gradient iff `G = svdDegenerateGrad U σ V Ubar Sbar Vbar`. -/
theorem isDegenerateSvdPseudoGrad_iff_eq_svdDegenerateGrad {n : Type*} [Fintype n]
    [DecidableEq n] {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix n n ℝ)
    {Sbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag) (Vbar G : Matrix n n ℝ) :
    IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar G ↔
      G = svdDegenerateGrad U σ V Ubar Sbar Vbar := by
  refine ⟨fun ⟨hC, hmin⟩ ↦ ?_,
    fun hEq ↦ hEq ▸ isDegenerateSvdPseudoGrad_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar⟩
  have hle := hmin _
    (isDegenerateSvdPseudoGradCandidate_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar)
  rw [frobenius_norm_sq_eq_svdDegenerateGrad_add_sub hU hV hσ Ubar hSbar Vbar hC] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [sq_nonneg ‖G - svdDegenerateGrad U σ V Ubar Sbar Vbar‖])))

/-- Existence and uniqueness of the degenerate SVD pseudo-gradient. -/
theorem existsUnique_isDegenerateSvdPseudoGrad {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (hV : V ∈ orthogonalGroup n ℝ)
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (Ubar : Matrix n n ℝ) {Sbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag) (Vbar : Matrix n n ℝ) :
    ∃! G : Matrix n n ℝ, IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar G :=
  ⟨_, isDegenerateSvdPseudoGrad_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar, fun _ hG ↦
    (isDegenerateSvdPseudoGrad_iff_eq_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar _).mp hG⟩

/-- Gauge-invariant loss pairing for arbitrary skew perturbations `(ΩU, ΩV)` and diagonal `D`. -/
theorem frobenius_inner_svdDegenerateGrad_eq_of_gauge_inv {n : Type*} [Fintype n]
    [DecidableEq n] {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) {Ubar Sbar Vbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag)
    (hpos : ∀ i j, σ i = σ j → 0 < σ i → skewPart (Uᵀ * Ubar + Vᵀ * Vbar) i j = 0)
    (hzero : ∀ i j, σ i = σ j → σ i = 0 →
      skewPart (Uᵀ * Ubar) i j = 0 ∧ skewPart (Vᵀ * Vbar) i j = 0)
    {D ΩU ΩV : Matrix n n ℝ} (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) :
    ⟪svdDegenerateGrad U σ V Ubar Sbar Vbar,
        U * (ΩU * diagonal σ + D - diagonal σ * ΩV) * Vᵀ⟫_ℝ =
      ⟪Ubar, U * ΩU⟫_ℝ + ⟪Sbar, D⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ := by
  let g (i j : n) := (2 : ℝ)⁻¹ * (ΩU i j - ΩV i j)
  let ΩUobs := Matrix.of fun i j ↦ if σ i ≠ σ j then ΩU i j else if 0 < σ i then g i j else 0
  let ΩVobs := Matrix.of fun i j ↦ if σ i ≠ σ j then ΩV i j else if 0 < σ i then -g i j else 0
  have hObs : IsDegenerateSvdObsSkew σ ΩUobs ΩVobs := isDegenerateSvdObsSkew_piecewise σ ΩU ΩV g
    (fun i j _ ↦ skew_entry hΩU i j) (fun i j _ ↦ skew_entry hΩV i j) fun i j _ _ ↦ by
      dsimp only [g]; rw [skew_entry hΩU, skew_entry hΩV]; ring
  have hdM : ΩUobs * diagonal σ + D - diagonal σ * ΩVobs =
      ΩU * diagonal σ + D - diagonal σ * ΩV := by
    ext i j; simp only [ΩUobs, ΩVobs, Matrix.sub_apply, Matrix.add_apply, mul_diagonal,
      diagonal_mul, of_apply]
    by_cases h : σ i = σ j
    · by_cases hp : 0 < σ i <;>
        [(simp [← h, hp, g]; ring); simp [← h, le_antisymm (not_lt.mp hp) (hσ i)]]
    · simp [h]
  have hpair : ⟪Ubar, U * ΩU⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ =
      ⟪Ubar, U * ΩUobs⟫_ℝ + ⟪Vbar, V * ΩVobs⟫_ℝ := by
    rw [inner_skew_left_eq_skewPart U Ubar hΩU, inner_skew_left_eq_skewPart V Vbar hΩV,
      inner_skew_left_eq_skewPart U Ubar hObs.1, inner_skew_left_eq_skewPart V Vbar hObs.2.1]
    simp only [frobenius_real_inner_eq_sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ΩUobs, ΩVobs]; by_cases h : σ i = σ j
    · by_cases hp : 0 < σ i
      · have hsum0 : skewPart (Uᵀ * Ubar) i j + skewPart (Vᵀ * Vbar) i j = 0 := by
          simpa only [skewPart_add, Matrix.add_apply] using hpos i j h hp
        rw [eq_neg_of_add_eq_zero_right hsum0]; simp [← h, hp, g]; ring
      · have hz := hzero i j h (le_antisymm (not_lt.mp hp) (hσ i))
        rw [hz.1, hz.2]; simp [← h, hp]
    · simp [h]
  linarith [hdM ▸ isDegenerateSvdPseudoGradCandidate_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar D
    ΩUobs ΩVobs hD hObs]

/-- Continuous-linear-functional (`frobeniusGradCLM`) corollary of
`frobenius_inner_svdDegenerateGrad_eq_of_gauge_inv`. -/
theorem frobeniusGradCLM_svdDegenerateGrad_eq_of_gauge_inv {n : Type*} [Fintype n]
    [DecidableEq n] {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hV : V ∈ orthogonalGroup n ℝ) {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) {Ubar Sbar Vbar : Matrix n n ℝ}
    (hSbar : Sbar.IsDiag)
    (hpos : ∀ i j, σ i = σ j → 0 < σ i → skewPart (Uᵀ * Ubar + Vᵀ * Vbar) i j = 0)
    (hzero : ∀ i j, σ i = σ j → σ i = 0 →
      skewPart (Uᵀ * Ubar) i j = 0 ∧ skewPart (Vᵀ * Vbar) i j = 0)
    {D ΩU ΩV : Matrix n n ℝ} (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) :
    frobeniusGradCLM (svdDegenerateGrad U σ V Ubar Sbar Vbar)
        (U * (ΩU * diagonal σ + D - diagonal σ * ΩV) * Vᵀ) =
      frobeniusGradCLM Ubar (U * ΩU) + frobeniusGradCLM Sbar D +
        frobeniusGradCLM Vbar (V * ΩV) := by
  simpa only [frobeniusGradCLM_apply] using
    frobenius_inner_svdDegenerateGrad_eq_of_gauge_inv hU hV hσ hSbar hpos hzero hD hΩU hΩV

private theorem matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    M = ∑ i : n, ∑ j : n, M i j • single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a
    (fun i _ hi ↦ by simp [Matrix.sum_apply, single, hi]) (fun h ↦ absurd (Finset.mem_univ a) h),
    Matrix.sum_apply, Finset.sum_eq_single b
    (fun j _ hj ↦ by simp [single, hj]) (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp

private theorem frobenius_inner_single_one_left {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) : ⟪single i j (1 : ℝ), M⟫_ℝ = M i j := by
  rw [frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [single, Ne.symm ha])
    (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single j
    (fun b _ hb ↦ by simp [single, Ne.symm hb]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

private theorem hasDerivAt_sq_entry {n : Type*} [Finite n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {t₀ : ℝ} (hM : HasDerivAt M M' t₀)
    (i j : n) : HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  have := Fintype.ofFinite n
  classical
  have h := (frobeniusGradCLM (single i j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t₀ hM
  convert h using 1
  · ext t; exact (frobenius_inner_single_one_left (M t) i j).symm
  · exact (frobenius_inner_single_one_left M' i j).symm

private theorem hasDerivAt_sq_of_entries {n : Type*} [Finite n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {t₀ : ℝ}
    (h : ∀ i j : n, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀) :
    HasDerivAt M M' t₀ := by
  have := Fintype.ofFinite n
  classical
  have h1 : HasDerivAt (fun t ↦ ∑ i : n, ∑ j : n, M t i j • single i j (1 : ℝ))
      (∑ i : n, ∑ j : n, M' i j • single i j (1 : ℝ)) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h i j).smul_const (single i j (1 : ℝ))
  simpa only [← matrix_eq_sum_single] using h1

private theorem hasDerivAt_sq_transpose {n : Type*} [Finite n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {t₀ : ℝ} (hM : HasDerivAt M M' t₀) :
    HasDerivAt (fun t ↦ (M t)ᵀ) M'ᵀ t₀ :=
  hasDerivAt_sq_of_entries fun i j ↦ hasDerivAt_sq_entry hM j i

private theorem hasDerivAt_sq_diagonal {n : Type*} [Finite n] [DecidableEq n]
    {σ : ℝ → n → ℝ} {σ' : n → ℝ} {t₀ : ℝ} (hσ : HasDerivAt σ σ' t₀) :
    HasDerivAt (fun t ↦ diagonal (σ t)) (diagonal σ') t₀ :=
  hasDerivAt_sq_of_entries fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simpa only [diagonal_apply_eq] using hasDerivAt_pi.mp hσ i
    · simpa only [diagonal_apply_ne _ hij] using hasDerivAt_const t₀ (0 : ℝ)

private theorem hasDerivAt_sq_mul {n : Type*} [Fintype n]
    {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ :=
  hasDerivAt_sq_of_entries fun i j ↦ by
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_sq_entry hA i k).mul (hasDerivAt_sq_entry hB k j)
    convert h using 1
    · ext t; simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- Scalar-loss chain rule along any differentiable orthogonal SVD curve
`t ↦ (U t, diagonal (σ t), V t)` at `t₀` under block gauge invariance. -/
theorem hasDerivAt_loss_along_degenerate_svd_curve {n : Type*} [Fintype n] [DecidableEq n]
    {U V A : ℝ → Matrix n n ℝ} {σ : ℝ → n → ℝ} {t₀ : ℝ} {U' V' A' : Matrix n n ℝ} {σ' : n → ℝ}
    (hU_deriv : HasDerivAt U U' t₀) (hσ_deriv : HasDerivAt σ σ' t₀)
    (hV_deriv : HasDerivAt V V' t₀) (hA_deriv : HasDerivAt A A' t₀)
    (h_svd : ∀ᶠ t in 𝓝 t₀, U t ∈ orthogonalGroup n ℝ ∧ V t ∈ orthogonalGroup n ℝ ∧
      A t = U t * diagonal (σ t) * (V t)ᵀ)
    (hσ_nonneg : ∀ i, 0 ≤ σ t₀ i)
    {Ubar Sbar Vbar : Matrix n n ℝ} (hSbar : Sbar.IsDiag)
    (hpos : ∀ i j, σ t₀ i = σ t₀ j → 0 < σ t₀ i →
      skewPart ((U t₀)ᵀ * Ubar + (V t₀)ᵀ * Vbar) i j = 0)
    (hzero : ∀ i j, σ t₀ i = σ t₀ j → σ t₀ i = 0 →
      skewPart ((U t₀)ᵀ * Ubar) i j = 0 ∧ skewPart ((V t₀)ᵀ * Vbar) i j = 0)
    {ℓ : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ → ℝ} (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Ubar).comp (ContinuousLinearMap.fst ℝ _ _) + (frobeniusGradCLM Sbar).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (frobeniusGradCLM Vbar).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) (U t₀, diagonal (σ t₀), V t₀)) :
    HasDerivAt (fun t ↦ ℓ (U t, diagonal (σ t), V t))
      ⟪svdDegenerateGrad (U t₀) (σ t₀) (V t₀) Ubar Sbar Vbar, A'⟫_ℝ t₀ := by
  obtain ⟨hU₀, hV₀, _⟩ := h_svd.self_of_nhds
  have hUUt₀ : U t₀ * (U t₀)ᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU₀
  have hVVt₀ : V t₀ * (V t₀)ᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV₀
  let ΩU : Matrix n n ℝ := (U t₀)ᵀ * U'
  let ΩV : Matrix n n ℝ := (V t₀)ᵀ * V'
  have hUT := hasDerivAt_sq_transpose hU_deriv
  have hVT := hasDerivAt_sq_transpose hV_deriv
  have hdiag := hasDerivAt_sq_diagonal hσ_deriv
  have hdU : U'ᵀ * U t₀ + (U t₀)ᵀ * U' = 0 := (hasDerivAt_sq_mul hUT hU_deriv).unique
    ((hasDerivAt_const t₀ 1).congr_of_eventuallyEq (h_svd.mono fun _ h ↦
      (mem_orthogonalGroup_iff' n ℝ).mp h.1))
  have hdV : V'ᵀ * V t₀ + (V t₀)ᵀ * V' = 0 := (hasDerivAt_sq_mul hVT hV_deriv).unique
    ((hasDerivAt_const t₀ 1).congr_of_eventuallyEq (h_svd.mono fun _ h ↦
      (mem_orthogonalGroup_iff' n ℝ).mp h.2.1))
  have hΩU : ΩUᵀ = -ΩU := eq_neg_of_add_eq_zero_left
    (by simpa only [ΩU, transpose_mul, transpose_transpose] using hdU)
  have hΩV : ΩVᵀ = -ΩV := eq_neg_of_add_eq_zero_left
    (by simpa only [ΩV, transpose_mul, transpose_transpose] using hdV)
  have hU_eq : U' = U t₀ * ΩU := by
    calc U' = (U t₀ * (U t₀)ᵀ) * U' := by rw [hUUt₀, Matrix.one_mul]
      _ = U t₀ * ΩU := by simp only [ΩU, Matrix.mul_assoc]
  have hV_eq : V' = V t₀ * ΩV := by
    calc V' = (V t₀ * (V t₀)ᵀ) * V' := by rw [hVVt₀, Matrix.one_mul]
      _ = V t₀ * ΩV := by simp only [ΩV, Matrix.mul_assoc]
  have hVT_eq : V'ᵀ = -ΩV * (V t₀)ᵀ := by
    rw [hV_eq, transpose_mul, hΩV, Matrix.neg_mul]
  have hdA_raw := hA_deriv.unique ((hasDerivAt_sq_mul (hasDerivAt_sq_mul hU_deriv hdiag)
    hVT).congr_of_eventuallyEq (h_svd.mono fun _ h ↦ h.2.2))
  have hA' : A' =
      U t₀ * (ΩU * diagonal (σ t₀) + diagonal σ' - diagonal (σ t₀) * ΩV) * (V t₀)ᵀ := by
    rw [hdA_raw, hU_eq, hVT_eq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  refine (hℓ.comp_hasDerivAt t₀ (hU_deriv.prodMk (hdiag.prodMk hV_deriv))).congr_deriv ?_
  change ⟪Ubar, U'⟫_ℝ + ⟪Sbar, diagonal σ'⟫_ℝ + ⟪Vbar, V'⟫_ℝ = _
  rw [hU_eq, hV_eq, hA']
  exact (frobenius_inner_svdDegenerateGrad_eq_of_gauge_inv hU₀ hV₀ hσ_nonneg hSbar hpos hzero
    (isDiag_diagonal σ') hΩU hΩV).symm

end DegenerateSvdProof

/-! ### 3. Block-Form Lemma and `2 × 2` Block Linear System Inversion -/

section DegenerateSvdBlockForm

/-- `(i, j)`-block slice of a block matrix indexed by `Σ i : κ, r i`. -/
def blockSlice {κ : Type*} {r : κ → Type*} (M : Matrix (Σ i, r i) (Σ i, r i) ℝ) (i j : κ) :
    Matrix (r i) (r j) ℝ := Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩
theorem blockSlice_def {κ : Type*} {r : κ → Type*} (M : Matrix (Σ i, r i) (Σ i, r i) ℝ)
    (i j : κ) : blockSlice M i j = Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩ := (rfl)
@[simp, grind =] theorem blockSlice_apply {κ : Type*} {r : κ → Type*}
    (M : Matrix (Σ i, r i) (Σ i, r i) ℝ) (i j : κ) (a : r i) (b : r j) :
    blockSlice M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := (rfl)

/-- `i`-th column block of `U : Matrix m (Σ i : κ, r i) ℝ`. -/
def colBlock {m κ : Type*} {r : κ → Type*} (U : Matrix m (Σ i, r i) ℝ) (i : κ) :
    Matrix m (r i) ℝ := Matrix.of fun x a ↦ U x ⟨i, a⟩
theorem colBlock_def {m κ : Type*} {r : κ → Type*} (U : Matrix m (Σ i, r i) ℝ) (i : κ) :
    colBlock U i = Matrix.of fun x a ↦ U x ⟨i, a⟩ := (rfl)
@[simp, grind =] theorem colBlock_apply {m κ : Type*} {r : κ → Type*} (U : Matrix m (Σ i, r i) ℝ)
    (i : κ) (x : m) (a : r i) : colBlock U i x a = U x ⟨i, a⟩ := (rfl)

/-- Assemble a matrix indexed by `Σ i : κ, r i` from a family of blocks `blk i j`. -/
def ofBlocks {κ : Type*} {r : κ → Type*} (blk : ∀ i j : κ, Matrix (r i) (r j) ℝ) :
    Matrix (Σ i, r i) (Σ i, r i) ℝ := Matrix.of fun p q ↦ blk p.1 q.1 p.2 q.2
theorem ofBlocks_def {κ : Type*} {r : κ → Type*} (blk : ∀ i j : κ, Matrix (r i) (r j) ℝ) :
    ofBlocks blk = Matrix.of fun p q ↦ blk p.1 q.1 p.2 q.2 := (rfl)
@[simp, grind =] theorem ofBlocks_apply {κ : Type*} {r : κ → Type*}
    (blk : ∀ i j : κ, Matrix (r i) (r j) ℝ) (p q : Σ i, r i) :
    ofBlocks blk p q = blk p.1 q.1 p.2 q.2 := (rfl)
@[simp] theorem blockSlice_ofBlocks {κ : Type*} {r : κ → Type*}
    (blk : ∀ i j : κ, Matrix (r i) (r j) ℝ) (i j : κ) : blockSlice (ofBlocks blk) i j = blk i j :=
  (rfl)

private theorem colBlock_transpose_mul_colBlock {m κ : Type*} [Fintype m] {r : κ → Type*}
    (U Ubar : Matrix m (Σ i, r i) ℝ) (i j : κ) :
    (colBlock U i)ᵀ * colBlock Ubar j = blockSlice (Uᵀ * Ubar) i j := by
  ext a b; simp [Matrix.mul_apply]
private theorem colBlock_bar_transpose_mul_colBlock {m κ : Type*} [Fintype m] {r : κ → Type*}
    (U Ubar : Matrix m (Σ i, r i) ℝ) (i j : κ) :
    (colBlock Ubar i)ᵀ * colBlock U j = blockSlice ((Uᵀ * Ubar)ᵀ) i j := by
  ext a b; simp [Matrix.mul_apply]
private theorem blockSlice_skewPart_diag {κ : Type*} {r : κ → Type*}
    (M : Matrix (Σ i, r i) (Σ i, r i) ℝ) (i : κ) :
    skewPart (blockSlice M i i) = blockSlice (skewPart M) i i := by ext a b; simp [skewPart_apply]

/-- Block-form middle matrix `R` from the degenerate SVD lemma (`appendix.tex:1120-1161`). -/
noncomputable def svdDegenerateBlockMatrix {m p κ : Type*} [Fintype m] [Fintype p] [DecidableEq κ]
    {r : κ → Type*} (σ : κ → ℝ) (U Ubar : Matrix m (Σ i, r i) ℝ)
    (Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ) (V Vbar : Matrix p (Σ i, r i) ℝ) :
    Matrix (Σ i, r i) (Σ i, r i) ℝ :=
  ofBlocks fun i j ↦ if hij : i = j then hij ▸ if 0 < σ i then blockSlice Sbar i i + (2 * σ i)⁻¹ •
    skewPart ((colBlock U i)ᵀ * colBlock Ubar i - (colBlock V i)ᵀ * colBlock Vbar i)
    else blockSlice Sbar i i else (σ j ^ 2 - σ i ^ 2)⁻¹ •
      (σ j • ((colBlock U i)ᵀ * colBlock Ubar j - (colBlock Ubar i)ᵀ * colBlock U j) +
        σ i • ((colBlock V i)ᵀ * colBlock Vbar j - (colBlock Vbar i)ᵀ * colBlock V j))
theorem svdDegenerateBlockMatrix_def {m p κ : Type*} [Fintype m] [Fintype p] [DecidableEq κ]
    {r : κ → Type*} (σ : κ → ℝ) (U Ubar : Matrix m (Σ i, r i) ℝ)
    (Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ) (V Vbar : Matrix p (Σ i, r i) ℝ) :
    svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar = ofBlocks fun i j ↦ if hij : i = j then
      hij ▸ if 0 < σ i then blockSlice Sbar i i + (2 * σ i)⁻¹ • skewPart
        ((colBlock U i)ᵀ * colBlock Ubar i - (colBlock V i)ᵀ * colBlock Vbar i) else
      blockSlice Sbar i i else (σ j ^ 2 - σ i ^ 2)⁻¹ •
        (σ j • ((colBlock U i)ᵀ * colBlock Ubar j - (colBlock Ubar i)ᵀ * colBlock U j) +
          σ i • ((colBlock V i)ᵀ * colBlock Vbar j - (colBlock Vbar i)ᵀ * colBlock V j)) := (rfl)

/-- Off-diagonal block `R_{ij}` (`i ≠ j`) of `svdDegenerateBlockMatrix`. -/
theorem blockSlice_svdDegenerateBlockMatrix_of_ne {m p κ : Type*} [Fintype m] [Fintype p]
    [DecidableEq κ] {r : κ → Type*} (σ : κ → ℝ) (U Ubar : Matrix m (Σ i, r i) ℝ)
    (Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ) (V Vbar : Matrix p (Σ i, r i) ℝ) {i j : κ}
    (hij : i ≠ j) : blockSlice (svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar) i j =
      (σ j ^ 2 - σ i ^ 2)⁻¹ •
        (σ j • ((colBlock U i)ᵀ * colBlock Ubar j - (colBlock Ubar i)ᵀ * colBlock U j) +
          σ i • ((colBlock V i)ᵀ * colBlock Vbar j - (colBlock Vbar i)ᵀ * colBlock V j)) := by
  rw [svdDegenerateBlockMatrix_def, blockSlice_ofBlocks, dite_eq_right hij]

/-- Diagonal block `R_{ii}` of `svdDegenerateBlockMatrix` when `0 < σ i`. -/
theorem blockSlice_svdDegenerateBlockMatrix_diag_pos {m p κ : Type*} [Fintype m] [Fintype p]
    [DecidableEq κ] {r : κ → Type*} {σ : κ → ℝ} (U Ubar : Matrix m (Σ i, r i) ℝ)
    (Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ) (V Vbar : Matrix p (Σ i, r i) ℝ) {i : κ}
    (hpos : 0 < σ i) : blockSlice (svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar) i i =
      blockSlice Sbar i i + (2 * σ i)⁻¹ •
        skewPart ((colBlock U i)ᵀ * colBlock Ubar i - (colBlock V i)ᵀ * colBlock Vbar i) := by
  rw [svdDegenerateBlockMatrix_def, blockSlice_ofBlocks, dite_eq_left rfl, ite_eq_left hpos]

/-- Diagonal block `R_{ii}` of `svdDegenerateBlockMatrix` when `σ i = 0`. -/
theorem blockSlice_svdDegenerateBlockMatrix_diag_zero {m p κ : Type*} [Fintype m] [Fintype p]
    [DecidableEq κ] {r : κ → Type*} {σ : κ → ℝ} (U Ubar : Matrix m (Σ i, r i) ℝ)
    (Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ) (V Vbar : Matrix p (Σ i, r i) ℝ) {i : κ}
    (h0 : σ i = 0) :
    blockSlice (svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar) i i = blockSlice Sbar i i := by
  rw [svdDegenerateBlockMatrix_def, blockSlice_ofBlocks, dite_eq_left rfl,
    ite_eq_right (not_lt.mpr (le_of_eq h0))]

/-- Equivalence between `U * R * Vᵀ` and `svdDegenerateGrad`. -/
theorem block_form_eq_svdDegenerateGrad {m p κ : Type*} [Fintype m] [Fintype p] [Fintype κ]
    [DecidableEq κ] {r : κ → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {σ : κ → ℝ} (hpair : Pairwise (fun i j ↦ σ i ≠ σ j)) (hσ : ∀ i, 0 ≤ σ i)
    (U Ubar : Matrix m (Σ i, r i) ℝ) {Sbar : Matrix (Σ i, r i) (Σ i, r i) ℝ}
    (hSbar : Sbar.IsDiag) (V Vbar : Matrix p (Σ i, r i) ℝ) :
    U * svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar * Vᵀ =
      svdDegenerateGrad U (fun q : Σ i, r i ↦ σ q.1) V Ubar Sbar Vbar := by
  rw [svdDegenerateGrad_def]; congr 2; ext ⟨i, a⟩ ⟨j, b⟩
  change blockSlice (svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar) i j a b = _
  by_cases hij : i = j
  · subst hij; by_cases hpos : 0 < σ i
    · rw [blockSlice_svdDegenerateBlockMatrix_diag_pos U Ubar Sbar V Vbar hpos,
        colBlock_transpose_mul_colBlock, colBlock_transpose_mul_colBlock]
      simp [svdGapInvMask_apply, svdDegenerateZeroMask_apply, hpos, skewPart_sub]
    · have h0 : σ i = 0 := le_antisymm (not_lt.mp hpos) (hσ i)
      rw [blockSlice_svdDegenerateBlockMatrix_diag_zero U Ubar Sbar V Vbar h0]
      simp [svdGapInvMask_apply, svdDegenerateZeroMask_apply, h0]
  · have hσij := hpair hij
    have hne : (⟨i, a⟩ : Σ k, r k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    rw [blockSlice_svdDegenerateBlockMatrix_of_ne σ U Ubar Sbar V Vbar hij,
      colBlock_transpose_mul_colBlock, colBlock_bar_transpose_mul_colBlock,
      colBlock_transpose_mul_colBlock, colBlock_bar_transpose_mul_colBlock]
    simp [svdGapInvMask_apply, sq_sub_sq_ne_zero_of_nonneg (hσ i) (hσ j) hσij, mul_diagonal,
      diagonal_mul, hSbar hne, svdDegenerateZeroMask_apply, hσij]; ring

/-- Block equation for `ΩU * diagonal (fun p ↦ σ p.1) + D - diagonal (fun p ↦ σ p.1) * ΩV`. -/
theorem blockSlice_commutator_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {r : κ → Type*}
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)] (σ : κ → ℝ)
    (ΩU D ΩV : Matrix (Σ i, r i) (Σ i, r i) ℝ) (i j : κ) :
    blockSlice (ΩU * diagonal (fun p : Σ i, r i ↦ σ p.1) + D -
        diagonal (fun p : Σ i, r i ↦ σ p.1) * ΩV) i j =
      σ j • blockSlice ΩU i j - σ i • blockSlice ΩV i j + blockSlice D i j := by
  ext a b; simp [mul_diagonal, diagonal_mul]; ring

/-- Off-diagonal `2 × 2` linear block system for `i ≠ j`. -/
theorem blockSlice_two_by_two_system_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    {r : κ → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)] {σ : κ → ℝ}
    {ΩU D ΩV C : Matrix (Σ i, r i) (Σ i, r i) ℝ}
    (hC : C = ΩU * diagonal (fun p : Σ i, r i ↦ σ p.1) + D -
      diagonal (fun p : Σ i, r i ↦ σ p.1) * ΩV)
    (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) {i j : κ} (hij : i ≠ j) :
    σ j • blockSlice ΩU i j - σ i • blockSlice ΩV i j = blockSlice C i j ∧
      -σ i • blockSlice ΩU i j + σ j • blockSlice ΩV i j = (blockSlice C j i)ᵀ := by
  have hDb {p q : κ} (hpq : p ≠ q) : blockSlice D p q = 0 :=
    Matrix.ext fun _ _ ↦ hD fun h ↦ hpq (congrArg Sigma.fst h)
  refine ⟨by simpa [← hC, hDb hij] using (blockSlice_commutator_eq σ ΩU D ΩV i j).symm,
    Matrix.ext fun a b ↦ ?_⟩
  have hb := congr_fun (congr_fun (blockSlice_commutator_eq σ ΩU D ΩV j i) b) a
  simp only [← hC, hDb hij.symm, Matrix.zero_apply, add_zero, blockSlice_apply, transpose_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, neg_smul, Matrix.neg_apply,
    smul_eq_mul] at hb ⊢
  rw [hb, skew_entry hΩU ⟨i, a⟩ ⟨j, b⟩, skew_entry hΩV ⟨i, a⟩ ⟨j, b⟩]; ring

/-- Exact invertibility equivalence for the `2 × 2` block linear system. -/
theorem blockSlice_two_by_two_solve_iff {α β : Type*} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a ≠ b) (X Y P Q : Matrix α β ℝ) :
    (b • X - a • Y = P ∧ -a • X + b • Y = Q) ↔
      (X = (b ^ 2 - a ^ 2)⁻¹ • (b • P + a • Q) ∧
        Y = (b ^ 2 - a ^ 2)⁻¹ • (a • P + b • Q)) := by
  have hsq := sq_sub_sq_ne_zero_of_nonneg ha hb hne
  simp only [← Matrix.ext_iff, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, ← forall_and]
  refine forall₂_congr fun _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩ <;>
    [rw [← h1, ← h2]; rw [hx, hy]] <;>
    exact ⟨by field_simp [hsq]; ring, by field_simp [hsq]; ring⟩

/-- Explicit formulas for off-diagonal blocks `(ΩU)_{ij}, (ΩV)_{ij}` (`i ≠ j`). -/
theorem blockSlice_obs_skew_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ] {r : κ → Type*}
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)] {σ : κ → ℝ}
    (hpair : Pairwise (fun i j ↦ σ i ≠ σ j)) (hσ : ∀ i, 0 ≤ σ i)
    {ΩU D ΩV C : Matrix (Σ i, r i) (Σ i, r i) ℝ}
    (hC : C = ΩU * diagonal (fun p : Σ i, r i ↦ σ p.1) + D -
      diagonal (fun p : Σ i, r i ↦ σ p.1) * ΩV)
    (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) {i j : κ} (hij : i ≠ j) :
    blockSlice ΩU i j =
        (σ j ^ 2 - σ i ^ 2)⁻¹ • (σ j • blockSlice C i j + σ i • (blockSlice C j i)ᵀ) ∧
      blockSlice ΩV i j =
        (σ j ^ 2 - σ i ^ 2)⁻¹ • (σ i • blockSlice C i j + σ j • (blockSlice C j i)ᵀ) :=
  (blockSlice_two_by_two_solve_iff (hσ i) (hσ j) (hpair hij) (blockSlice ΩU i j)
    (blockSlice ΩV i j) (blockSlice C i j) (blockSlice C j i)ᵀ).mp
    (blockSlice_two_by_two_system_of_ne hC hD hΩU hΩV hij)

/-- Diagonal-block extraction: `diagonal (diag C_{ii}) = D_{ii}`, and for `0 < σ i`,
`(σ i)⁻¹ • skewPart C_{ii} = (ΩU)_{ii} - (ΩV)_{ii}`. -/
theorem blockSlice_diag_extraction {κ : Type*} [Fintype κ] [DecidableEq κ] {r : κ → Type*}
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)] {σ : κ → ℝ}
    {ΩU D ΩV C : Matrix (Σ i, r i) (Σ i, r i) ℝ}
    (hC : C = ΩU * diagonal (fun p : Σ i, r i ↦ σ p.1) + D -
      diagonal (fun p : Σ i, r i ↦ σ p.1) * ΩV)
    (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU) (hΩV : ΩVᵀ = -ΩV) (i : κ) :
    diagonal (diag (blockSlice C i i)) = blockSlice D i i ∧
      (0 < σ i → (σ i)⁻¹ • skewPart (blockSlice C i i) =
        blockSlice ΩU i i - blockSlice ΩV i i) := by
  have hCii := blockSlice_commutator_eq σ ΩU D ΩV i i; rw [← hC] at hCii
  have hDdiag : (blockSlice D i i).IsDiag := fun {a b} hab ↦ hD fun h ↦ hab (by cases h; rfl)
  refine ⟨Matrix.ext fun a b ↦ ?_, fun hpos ↦ ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · simp [hCii, show ΩU ⟨i, a⟩ ⟨i, a⟩ = 0 from
          self_eq_neg.mp (congr_fun (congr_fun hΩU ⟨i, a⟩) ⟨i, a⟩),
        show ΩV ⟨i, a⟩ ⟨i, a⟩ = 0 from
          self_eq_neg.mp (congr_fun (congr_fun hΩV ⟨i, a⟩) ⟨i, a⟩)]
    · exact (diagonal_apply_ne _ hab).trans (hDdiag hab).symm
  · have hsk {M : Matrix (Σ i, r i) (Σ i, r i) ℝ} (hM : Mᵀ = -M) :
        skewPart (blockSlice M i i) = blockSlice M i i :=
      (skewPart_eq_self_iff _).mpr <| Matrix.ext fun a b ↦ skew_entry hM ⟨i, a⟩ ⟨i, b⟩
    rw [hCii, skewPart_add, (skewPart_eq_zero_iff _).mpr hDdiag.isSymm, add_zero, skewPart_sub,
      skewPart_smul, skewPart_smul, hsk hΩU, hsk hΩV, ← smul_sub, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]

/-- Block-form adjoint pairing (`appendix.tex:1088-1515`): under block gauge invariance,
`U * svdDegenerateBlockMatrix ... * Vᵀ` reproduces the full loss differential. -/
theorem frobenius_inner_svdDegenerateBlockMatrix_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {r : κ → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {U V : Matrix (Σ i, r i) (Σ i, r i) ℝ}
    (hU : U ∈ orthogonalGroup (Σ i, r i) ℝ) (hV : V ∈ orthogonalGroup (Σ i, r i) ℝ)
    {σ : κ → ℝ} (hpair : Pairwise (fun i j ↦ σ i ≠ σ j)) (hσ : ∀ i, 0 ≤ σ i)
    {Ubar Sbar Vbar : Matrix (Σ i, r i) (Σ i, r i) ℝ} (hSbar : Sbar.IsDiag)
    (hpos : ∀ i, 0 < σ i → skewPart (blockSlice (Uᵀ * Ubar + Vᵀ * Vbar) i i) = 0)
    (hzero : ∀ i, σ i = 0 →
      skewPart (blockSlice (Uᵀ * Ubar) i i) = 0 ∧ skewPart (blockSlice (Vᵀ * Vbar) i i) = 0)
    {D ΩU ΩV : Matrix (Σ i, r i) (Σ i, r i) ℝ} (hD : D.IsDiag) (hΩU : ΩUᵀ = -ΩU)
    (hΩV : ΩVᵀ = -ΩV) :
    ⟪U * svdDegenerateBlockMatrix σ U Ubar Sbar V Vbar * Vᵀ,
        U * (ΩU * diagonal (fun p : Σ i, r i ↦ σ p.1) + D -
          diagonal (fun p : Σ i, r i ↦ σ p.1) * ΩV) * Vᵀ⟫_ℝ =
      ⟪Ubar, U * ΩU⟫_ℝ + ⟪Sbar, D⟫_ℝ + ⟪Vbar, V * ΩV⟫_ℝ := by
  rw [block_form_eq_svdDegenerateGrad hpair hσ U Ubar hSbar V Vbar]
  refine frobenius_inner_svdDegenerateGrad_eq_of_gauge_inv hU hV (fun p ↦ hσ p.1) hSbar ?_ ?_
    hD hΩU hΩV <;> rintro ⟨i, a⟩ ⟨j, b⟩ heq h <;>
    have hij : i = j := by_contra (hpair · heq) <;> subst hij
  · simpa [← blockSlice_skewPart_diag] using congr_fun (congr_fun (hpos i h) a) b
  · exact ⟨by simpa [← blockSlice_skewPart_diag] using congr_fun (congr_fun (hzero i h).1 a) b,
      by simpa [← blockSlice_skewPart_diag] using congr_fun (congr_fun (hzero i h).2 a) b⟩

end DegenerateSvdBlockForm

/-! ### 4. Concrete `3 × 3` Degenerate-Singular-Value Witness -/

section DegenerateSvdWitness

/-- Equivalence between the `2 + 1` sigma block index type and `Fin 3`. -/
def fin2BlockEquivFin3 : (Σ i : Fin 2, Fin (if i = 0 then 2 else 1)) ≃ Fin 3 where
  toFun | ⟨⟨0, _⟩, a⟩ => a.castAdd 1 | ⟨⟨1, _⟩, b⟩ => b.natAdd 2
        | ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  invFun x := if h : x.1 < 2 then ⟨0, ⟨x.1, h⟩⟩ else ⟨1, ⟨0, by decide⟩⟩
  left_inv := by rintro ⟨⟨i, _⟩, a⟩; interval_cases i <;> fin_cases a <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
@[simp] private theorem fin2BlockEquivFin3_zero (a : Fin 2) :
    fin2BlockEquivFin3 ⟨0, a⟩ = a.castAdd 1 := (rfl)

/-- Concrete `3 × 3` degenerate-SVD witness with non-diagonal Givens orthogonal matrices `U, V`,
singular values `σ = ![4, 4, 1]`, diagonal `Sbar`, asymmetric `Ubar, Vbar` satisfying block gauge
invariance `skewPart (A₀₀ + B₀₀) = 0`, strict norm dominance, and block-form equality. -/
theorem svdDegenerate_witness_fin3 :
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, 0, -(4 / 5)], ![0, 1, 0], ![4 / 5, 0, 3 / 5]]
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 3 / 5, -(4 / 5)], ![0, 4 / 5, 3 / 5]]
    let σ : Fin 3 → ℝ := ![4, 4, 1]
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 5, 3], ![1, 2, 0], ![0, 1, 4]]
    let B₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -2, 1], ![2, 1, 3], ![1, 0, -1]]
    let Ubar : Matrix (Fin 3) (Fin 3) ℝ := U * A₀
    let Vbar : Matrix (Fin 3) (Fin 3) ℝ := V * B₀
    let Sbar : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, -1, 3]
    let Gstar : Matrix (Fin 3) (Fin 3) ℝ := svdDegenerateGrad U σ V Ubar Sbar Vbar
    let Galt : Matrix (Fin 3) (Fin 3) ℝ := Gstar + U * (single 0 1 1 + single 1 0 1) * Vᵀ
    let e := fin2BlockEquivFin3
    U ∈ orthogonalGroup (Fin 3) ℝ ∧ V ∈ orthogonalGroup (Fin 3) ℝ ∧
      ¬ U.IsDiag ∧ ¬ V.IsDiag ∧ (∀ i, 0 ≤ σ i) ∧ Sbar.IsDiag ∧
      ¬ Ubar.IsSymm ∧ ¬ Vbar.IsSymm ∧
      skewPart (blockSlice ((Uᵀ * Ubar + Vᵀ * Vbar).submatrix e e) 0 0) = 0 ∧
      skewPart (blockSlice ((Uᵀ * Ubar).submatrix e e) 0 0) ≠ 0 ∧
      skewPart (blockSlice ((Vᵀ * Vbar).submatrix e e) 0 0) ≠ 0 ∧
      IsDegenerateSvdPseudoGrad U σ V Ubar Sbar Vbar Gstar ∧
      IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Galt ∧
      ‖Gstar‖ ^ 2 < ‖Galt‖ ^ 2 ∧ Gstar ≠ U * Sbar * Vᵀ ∧
      (U.submatrix id e) * svdDegenerateBlockMatrix (![4, 1] : Fin 2 → ℝ) (U.submatrix id e)
          (Ubar.submatrix id e) (Sbar.submatrix e e) (V.submatrix id e) (Vbar.submatrix id e) *
        (V.submatrix id e)ᵀ = Gstar := by
  extract_lets U V σ A₀ B₀ Ubar Vbar Sbar Gstar Galt e
  let Δ : Matrix (Fin 3) (Fin 3) ℝ := single 0 1 1 + single 1 0 1
  have hU : U ∈ orthogonalGroup (Fin 3) ℝ := (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr <|
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hV : V ∈ orthogonalGroup (Fin 3) ℝ := (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr <|
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hA : Uᵀ * Ubar = A₀ := by simp [Ubar, ← mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hU]
  have hB : Vᵀ * Vbar = B₀ := by simp [Vbar, ← mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hV]
  have hσ : ∀ i : Fin 3, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hSbar : Sbar.IsDiag := isDiag_diagonal _
  have hPG := isDegenerateSvdPseudoGrad_svdDegenerateGrad hU hV hσ Ubar hSbar Vbar
  have hGalt : IsDegenerateSvdPseudoGradCandidate U σ V Ubar Sbar Vbar Galt := by
    intro D ΩU ΩV hD hΩ
    rw [show Galt = Gstar + U * Δ * Vᵀ from rfl, inner_add_left, hPG.1 D ΩU ΩV hD hΩ,
      add_eq_left, inner_conj_uv_orthogonal hU hV, frobenius_real_inner_eq_sum_mul]
    simp [Δ, Fin.sum_univ_three, mul_diagonal, diagonal_mul, hD (by decide : (0 : Fin 3) ≠ 1),
      hD (by decide : (1 : Fin 3) ≠ 0), σ, skew_entry hΩ.1 0 1, skew_entry hΩ.2.1 0 1]
  refine ⟨hU, hV, fun h ↦ by simpa [U] using h (by decide : (0 : Fin 3) ≠ 2),
    fun h ↦ by simpa [V] using h (by decide : (1 : Fin 3) ≠ 2), hσ, hSbar, ?_, ?_, ?_, ?_, ?_,
    hPG, hGalt, ?_, ?_, ?_⟩
  · intro h; have h01 := h.apply 0 1; dsimp [Ubar] at h01
    simp [U, A₀, Matrix.mul_apply, Fin.sum_univ_three] at h01; norm_num at h01
  · intro h; have h01 := h.apply 0 1; dsimp [Vbar] at h01
    simp [V, B₀, Matrix.mul_apply, Fin.sum_univ_three] at h01; norm_num at h01
  · rw [hA, hB]; ext a b; fin_cases a <;> fin_cases b <;> simp [e, A₀, B₀] <;> norm_num
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [hA, e, A₀] at h01; norm_num at h01
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [hB, e, B₀] at h01; norm_num at h01
  · rw [frobenius_norm_sq_eq_svdDegenerateGrad_add_sub hU hV hσ Ubar hSbar Vbar hGalt,
      show Galt - Gstar = U * Δ * Vᵀ by simp [Galt, Δ]]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (show U * Δ * Vᵀ ≠ 0 from fun h0 ↦ by
      simpa [ortho_conj_mul hU hV Δ, Δ] using congr_arg (fun M ↦ (Uᵀ * M * V) 0 1) h0))]
  · intro h0; have hm : (Uᵀ * Gstar * V) 0 1 = (Uᵀ * (U * Sbar * Vᵀ) * V) 0 1 := by rw [h0]
    simp only [Gstar, svdDegenerateGrad_eq_mid0, ortho_conj_mul hU hV, hA, hB] at hm
    simp [svdDegenerateMid0, A₀, B₀, σ, skewPart_apply] at hm; norm_num at hm
  · have hSbarb : (Sbar.submatrix e e).IsDiag := fun {p q} hpq ↦ hSbar (e.injective.ne hpq)
    rw [block_form_eq_svdDegenerateGrad
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
        (fun i ↦ by fin_cases i <;> norm_num) _ _ hSbarb _ _,
      show (fun q : Σ i : Fin 2, Fin (if i = 0 then 2 else 1) ↦ (![4, 1] : Fin 2 → ℝ) q.1) =
        σ ∘ e from funext fun ⟨⟨i, _⟩, a⟩ ↦ by interval_cases i <;> fin_cases a <;> rfl]
    exact svdDegenerateGrad_submatrix_right e U σ V Ubar Sbar Vbar

end DegenerateSvdWitness

end Papers.arxiv_2609_32505
