module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Convex Safety Filtering via Spectral Selection for Nonconvex Safe
   Sets", arXiv:2610.12324 (v1), https://arxiv.org/abs/2610.12324. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Optimization.Control.StateRollout

/-!
# Preliminaries: Spectral Inequalities, Matrix Concavity, and Safe Subset Functions

Formalizes Section II of Paredes Salazar, Usevitch, and Goel (`arXiv:2610.12324v1`):

1. **Orthonormal matrices and ascending symmetric spectrum**: `Matrix.IsOrthonormalCols`
   ($Y^\top Y = I_r$, `isOrthonormalCols_dotProduct_mulVec_self`), Weyl's additive eigenvalue
   inequality (`weyl_eigenvaluesInc_add`, Lemma 2.1), Loewner monotonicity of ordered eigenvalues
   (`eigenvaluesInc_mono_of_le`), and Cauchy interlacing / Poincaré separation
   (`cauchy_interlacing_orthonormal`, Lemma 2.2).
2. **Matrix concavity**: `IsMatrixConcave` (Definition 1), equivalence with concavity of all scalar
   quadratic forms $x \mapsto v^\top H(x) v$
   (`isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn`), preservation under precomposition
   with affine maps (`IsMatrixConcave.comp_affine`) and congruence $x \mapsto Y^\top H(x) Y$
   (`IsMatrixConcave.transpose_mul_mul`), and convexity of Loewner superlevel sets
   (`IsMatrixConcave.convex_superlevel`).
3. **Discrete-time control-affine systems and safe subset functions**: `controlAffineStep`
   (Eq. (4)), `closedLoopTrajectory` (via `Dynamics.stateRollout`), `IsForwardInvariant`
   (Definition 2), `IsSafeSubsetFunction` (Definition 3), `sdteAdmissibleSet` (Eq. (10)),
   `IsSDTEMCBF` (Definition 4), and forward invariance of safe sets under SDTE-MCBF control laws
   (`sdte_mcbf_forward_invariant`, Theorem 1).

## Main declarations

- `isOrthonormalCols_dotProduct_mulVec_self`, `weyl_eigenvaluesInc_add`,
  `eigenvaluesInc_mono_of_le`, `cauchy_interlacing_orthonormal`.
- `IsMatrixConcave`, `isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn`,
  `IsMatrixConcave.comp_affine`, `IsMatrixConcave.transpose_mul_mul`,
  `IsMatrixConcave.convex_superlevel`.
- `controlAffineStep`, `closedLoopTrajectory`, `IsForwardInvariant`,
  `isForwardInvariant_iff_forall_trajectory`, `IsSafeSubsetFunction`, `sdteAdmissibleSet`,
  `IsSDTEMCBF`, `sdte_mcbf_forward_invariant`.

## Source correspondence

- `main.tex`:
  - Lemma 2.1, Eq. (1): `weyl_eigenvaluesInc_add`
  - Lemma 2.2, Eq. (2): `cauchy_interlacing_orthonormal`
  - Definition 1: `IsMatrixConcave`, `isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn`
  - Definition 2, Eq. (4): `controlAffineStep`, `closedLoopTrajectory`, `IsForwardInvariant`,
    `isForwardInvariant_iff_forall_trajectory`
  - Definition 3, Eq. (8): `IsSafeSubsetFunction`
  - Definition 4, Eqs. (9)–(10): `sdteAdmissibleSet`, `IsSDTEMCBF`
  - Theorem 1: `sdte_mcbf_forward_invariant`
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2610_12324

/-! ### 1. Orthonormal Matrices and Spectral Inequalities -/

section SpectralPrelims

variable {p r : Type*}

/-- Right multiplication by a real matrix `Y` with orthonormal columns (`Y.IsOrthonormalCols`)
preserves Euclidean inner products. -/
theorem isOrthonormalCols_dotProduct_mulVec_self [Fintype p] [Fintype r] [DecidableEq r]
    {Y : Matrix p r ℝ} (hY : Y.IsOrthonormalCols) (w : r → ℝ) :
    (Y *ᵥ w) ⬝ᵥ (Y *ᵥ w) = w ⬝ᵥ w := by
  have hvw : Y *ᵥ w = w ᵥ* Yᵀ := by
    ext j; simp [mulVec, vecMul, dotProduct, mul_comm]
  calc (Y *ᵥ w) ⬝ᵥ (Y *ᵥ w) = (w ᵥ* Yᵀ) ⬝ᵥ (Y *ᵥ w) := by rw [hvw]
    _ = w ⬝ᵥ (Yᵀ *ᵥ (Y *ᵥ w)) := (dotProduct_mulVec w Yᵀ (Y *ᵥ w)).symm
    _ = w ⬝ᵥ ((Yᵀ * Y) *ᵥ w) := by rw [mulVec_mulVec]
    _ = w ⬝ᵥ w := by rw [isOrthonormalCols_iff.mp hY, one_mulVec]

/-- **Weyl's additive eigenvalue inequality** (Lemma 2.1, Eq. (1)): for real symmetric
matrices `A, B`, `\lambda_i(A) + \lambda_1(B) ≤ \lambda_i(A + B)` in 0-based ascending
indexing. -/
theorem weyl_eigenvaluesInc_add [Fintype p] [DecidableEq p] {A B : Matrix p p ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hn : 0 < Fintype.card p)
    (i : Fin (Fintype.card p)) :
    (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i +
        (isHermitian_iff_isSymm.mpr hB).eigenvaluesInc ⟨0, hn⟩ ≤
      (isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvaluesInc i := by
  have h0 : (⟨0, hn⟩ : Fin (Fintype.card p)) ≤ i := Nat.zero_le i.1
  simpa only [Nat.sub_zero] using
    (isHermitian_iff_isSymm.mpr hA).le_eigenvaluesInc_add
      (isHermitian_iff_isSymm.mpr hB) (isHermitian_iff_isSymm.mpr (hA.add hB)) i ⟨0, hn⟩ h0

/-- **Loewner monotonicity of ascending eigenvalues**: if `A ≤ B` for real symmetric matrices
`A, B`, then `\lambda_i(A) ≤ \lambda_i(B)` for every index `i`. -/
theorem eigenvaluesInc_mono_of_le [Fintype p] [DecidableEq p] {A B : Matrix p p ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hle : A ≤ B) (i : Fin (Fintype.card p)) :
    (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i ≤
      (isHermitian_iff_isSymm.mpr hB).eigenvaluesInc i := by
  have hpos : (B - A).PosSemidef := Matrix.le_iff.mp hle
  have hBA : (B - A).IsSymm := isHermitian_iff_isSymm.mp hpos.isHermitian
  have hn : 0 < Fintype.card p := Fin.pos i
  have hweyl := weyl_eigenvaluesInc_add hA hBA hn i
  have hnonneg : 0 ≤ (isHermitian_iff_isSymm.mpr hBA).eigenvaluesInc ⟨0, hn⟩ :=
    hpos.eigenvaluesInc_nonneg ⟨0, hn⟩
  have hsum : A + (B - A) = B := add_sub_cancel A B
  rw [IsHermitian.eigenvaluesInc_congr hsum
    (isHermitian_iff_isSymm.mpr (hA.add hBA)) (isHermitian_iff_isSymm.mpr hB)] at hweyl
  linarith

/-- **Cauchy interlacing / Poincaré separation** (Lemma 2.2, Eq. (2)): if `A` is a real symmetric
`p × p` matrix and `Y` is a `p × r` orthonormal matrix (`Yᵀ * Y = 1`), then `card r ≤ card p` and
`\lambda_i(A) ≤ \lambda_i(Yᵀ A Y) ≤ \lambda_{i + p - r}(A)` for all `i`. -/
theorem cauchy_interlacing_orthonormal [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
    {A : Matrix p p ℝ} (hA : A.IsSymm) {Y : Matrix p r ℝ} (hY : Y.IsOrthonormalCols) :
    ∃ hcard : Fintype.card r ≤ Fintype.card p, ∀ i : Fin (Fintype.card r),
      (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc (Fin.castLE hcard i) ≤
        (isHermitian_conjTranspose_mul_mul Y (isHermitian_iff_isSymm.mpr hA)).eigenvaluesInc i ∧
      (isHermitian_conjTranspose_mul_mul Y (isHermitian_iff_isSymm.mpr hA)).eigenvaluesInc i ≤
        (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc
          ⟨i.1 + (Fintype.card p - Fintype.card r), by have := i.2; omega⟩ := by
  have hY' : Yᴴ * Y = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isOrthonormalCols_iff.mp hY
  exact Interlaces.conjTranspose_mul_mul (isHermitian_iff_isSymm.mpr hA) hY'

end SpectralPrelims

/-! ### 2. Matrix Concavity -/

section MatrixConcavity

variable {E F p r : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A symmetric matrix-valued mapping `H : E → Matrix p p ℝ` is **matrix concave** (Definition 1)
if `H x` is symmetric for every `x` and `a • H x + b • H y ≤ H (a • x + b • y)` in the Loewner
order for all `x, y` and `a, b ≥ 0` with `a + b = 1`. -/
def IsMatrixConcave (H : E → Matrix p p ℝ) : Prop :=
  (∀ x, (H x).IsSymm) ∧
    ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • H x + b • H y ≤ H (a • x + b • y)

/-- Definitional characterization of `IsMatrixConcave`. -/
theorem isMatrixConcave_def (H : E → Matrix p p ℝ) :
    IsMatrixConcave H =
      ((∀ x, (H x).IsSymm) ∧
        ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • H x + b • H y ≤ H (a • x + b • y)) := rfl

theorem IsMatrixConcave.isSymm {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H) (x : E) :
    (H x).IsSymm := hH.1 x

theorem IsMatrixConcave.le_convexComb {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H)
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • H x + b • H y ≤ H (a • x + b • y) := hH.2 ha hb hab

/-- Two-parameter `[0, 1]` convex-combination form of `IsMatrixConcave`, matching
`H (θ • x + (1 - θ) • y) ≥ θ • H x + (1 - θ) • H y`. -/
theorem IsMatrixConcave.le_Icc {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (x y : E) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • H x + (1 - θ) • H y ≤ H (θ • x + (1 - θ) • y) :=
  hH.2 hθ0 (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)

/-- **Scalar quadratic-form characterization of matrix concavity** (Definition 1):
`H : E → Matrix p p ℝ` is matrix concave if and only if each `H x` is symmetric and
`x ↦ v ⬝ᵥ H x *ᵥ v` is concave on `Set.univ` for every vector `v : p → ℝ`. -/
theorem isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn [Fintype p]
    {H : E → Matrix p p ℝ} :
    IsMatrixConcave H ↔
      (∀ x, (H x).IsSymm) ∧ ∀ v : p → ℝ, ConcaveOn ℝ Set.univ (fun x ↦ v ⬝ᵥ H x *ᵥ v) := by
  refine ⟨fun ⟨hsymm, hconc⟩ ↦ ⟨hsymm, fun v ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩,
    fun ⟨hsymm, hquad⟩ ↦ ⟨hsymm, fun x y a b ha hb hab ↦ ?_⟩⟩
  · have hpsd : (H (a • x + b • y) - (a • H x + b • H y)).PosSemidef :=
      Matrix.le_iff.mp (hconc ha hb hab)
    have hnonneg : 0 ≤ v ⬝ᵥ (H (a • x + b • y) - (a • H x + b • H y)) *ᵥ v := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hnonneg ⊢
    linarith
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr
        ((hsymm (a • x + b • y)).sub ((hsymm x).smul a |>.add ((hsymm y).smul b))),
      fun v ↦ ?_⟩
    have hv := (hquad v).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hv ⊢
    linarith

/-- Precomposing a matrix concave function with an affine map `u ↦ T u + b` preserves matrix
concavity (Section II.B). -/
theorem IsMatrixConcave.comp_affine {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (T : F →ₗ[ℝ] E) (b : E) :
    IsMatrixConcave (fun u ↦ H (T u + b)) := by
  refine ⟨fun u ↦ hH.isSymm (T u + b), fun u₁ u₂ α β hα hβ hαβ ↦ ?_⟩
  have harg : T (α • u₁ + β • u₂) + b = α • (T u₁ + b) + β • (T u₂ + b) := by
    calc T (α • u₁ + β • u₂) + b
        = α • T u₁ + β • T u₂ + (α + β) • b := by rw [map_add, map_smul, map_smul, hαβ, one_smul]
      _ = α • (T u₁ + b) + β • (T u₂ + b) := by
          rw [add_smul, smul_add, smul_add]; abel
  dsimp only
  rw [harg]
  exact hH.le_convexComb hα hβ hαβ

/-- Congruence `x ↦ Yᵀ * H x * Y` preserves matrix concavity (Section II.B). -/
theorem IsMatrixConcave.transpose_mul_mul [Fintype p] [Finite r]
    {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H) (Y : Matrix p r ℝ) :
    IsMatrixConcave (fun x ↦ Yᵀ * H x * Y) := by
  have := Fintype.ofFinite r
  rw [isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn] at hH ⊢
  refine ⟨fun x ↦ ?_, fun w ↦ ?_⟩
  · change (Yᵀ * H x * Y)ᵀ = Yᵀ * H x * Y
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, (hH.1 x).eq,
      Matrix.mul_assoc]
  · have heq : (fun x ↦ w ⬝ᵥ (Yᵀ * H x * Y) *ᵥ w) =
        (fun x ↦ (Y *ᵥ w) ⬝ᵥ H x *ᵥ (Y *ᵥ w)) := by
      ext x
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [heq]
    exact hH.2 (Y *ᵥ w)

/-- Every Loewner superlevel set `{x | C ≤ H x}` of a matrix concave function `H` is convex. -/
theorem IsMatrixConcave.convex_superlevel {H : E → Matrix p p ℝ} (hH : IsMatrixConcave H)
    (C : Matrix p p ℝ) :
    Convex ℝ {x : E | C ≤ H x} := by
  intro x hx y hy a b ha hb hab
  change C ≤ H (a • x + b • y)
  have h1 : a • C ≤ a • H x := Matrix.le_iff.mpr
    (by rw [← smul_sub]; exact (Matrix.le_iff.mp hx).smul ha)
  have h2 : b • C ≤ b • H y := Matrix.le_iff.mpr
    (by rw [← smul_sub]; exact (Matrix.le_iff.mp hy).smul hb)
  calc C = (a + b) • C := by rw [hab, one_smul]
    _ = a • C + b • C := add_smul a b C
    _ ≤ a • H x + b • H y := add_le_add h1 h2
    _ ≤ H (a • x + b • y) := hH.le_convexComb ha hb hab

end MatrixConcavity

/-! ### 3. Discrete-Time Control-Affine Systems and Safe Subset Functions -/

section ControlAffineAndSDTE

open PaperLib

variable {n m q : Type*} [Fintype m]

/-- One step of the discrete-time control-affine system `x_{k+1} = f(x_k) + g(x_k) u_k`
(Eq. (4)). -/
def controlAffineStep (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  f x + (g x) *ᵥ u

/-- Definitional characterization of `controlAffineStep`. -/
theorem controlAffineStep_def (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    controlAffineStep f g x u = f x + (g x) *ᵥ u := rfl

/-- Closed-loop trajectory generated by state feedback `κ : (n → ℝ) → (m → ℝ)` from initial
state `x₀`, defined via `Dynamics.stateRollout`. -/
def closedLoopTrajectory (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (κ : (n → ℝ) → (m → ℝ)) (x₀ : n → ℝ) : ℕ → (n → ℝ) :=
  Dynamics.stateRollout (fun _ x _ ↦ controlAffineStep f g x (κ x)) x₀ (fun _ ↦ (0 : m → ℝ))

/-- Definitional expansion of `closedLoopTrajectory` in terms of `Dynamics.stateRollout`. -/
theorem closedLoopTrajectory_def (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (κ : (n → ℝ) → (m → ℝ)) (x₀ : n → ℝ) :
    closedLoopTrajectory f g κ x₀ =
      Dynamics.stateRollout (fun _ x _ ↦ controlAffineStep f g x (κ x)) x₀
        (fun _ ↦ (0 : m → ℝ)) := rfl

@[simp, grind =]
theorem closedLoopTrajectory_zero (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (κ : (n → ℝ) → (m → ℝ)) (x₀ : n → ℝ) :
    closedLoopTrajectory f g κ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem closedLoopTrajectory_succ (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (κ : (n → ℝ) → (m → ℝ)) (x₀ : n → ℝ) (k : ℕ) :
    closedLoopTrajectory f g κ x₀ (k + 1) =
      controlAffineStep f g (closedLoopTrajectory f g κ x₀ k)
        (κ (closedLoopTrajectory f g κ x₀ k)) := rfl

/-- Forward invariance (Definition 2): a set `S` is forward invariant for the
closed-loop control-affine dynamics under a control law `κ` if every trajectory starting in `S`
stays in `S` at all steps `k ≥ 0`. -/
def IsForwardInvariant (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (κ : (n → ℝ) → (m → ℝ)) (S : Set (n → ℝ)) : Prop :=
  ∀ x₀ ∈ S, ∀ k : ℕ, closedLoopTrajectory f g κ x₀ k ∈ S

/-- Equivalence between `IsForwardInvariant` and invariance for all sequences satisfying the
closed-loop one-step recurrence `x (k + 1) = f (x k) + g (x k) *ᵥ κ (x k)`. -/
theorem isForwardInvariant_iff_forall_trajectory (f : (n → ℝ) → (n → ℝ))
    (g : (n → ℝ) → Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ)) (S : Set (n → ℝ)) :
    IsForwardInvariant f g κ S ↔
      ∀ x : ℕ → (n → ℝ), x 0 ∈ S →
        (∀ k, x (k + 1) = controlAffineStep f g (x k) (κ (x k))) → ∀ k, x k ∈ S := by
  refine ⟨fun hinv x hx0 hstep k ↦ ?_, fun h x₀ hx0 k ↦
    h (closedLoopTrajectory f g κ x₀) hx0 (closedLoopTrajectory_succ f g κ x₀) k⟩
  have heq : x = closedLoopTrajectory f g κ (x 0) :=
    (Dynamics.isStateTrajectory_iff_eq_stateRollout
      (fun _ s _ ↦ controlAffineStep f g s (κ s)) (x 0) (fun _ ↦ (0 : m → ℝ)) x).mp
      ⟨rfl, hstep⟩
  rw [heq]
  exact hinv (x 0) hx0 k

/-- **Safe subset function** (Definition 3, Eq. (8)):
`Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ` is a safe subset function for `S` on `D ⊇ S` if `Φ z x`
is symmetric for all `z, x`, `{z | 0 ≤ Φ z x} ⊆ S` for all `x ∈ D`, and `0 ≤ Φ x x` for all
`x ∈ S`. -/
def IsSafeSubsetFunction (S D : Set (n → ℝ))
    (Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ) : Prop :=
  S ⊆ D ∧
    (∀ z x, (Φ z x).IsSymm) ∧
    (∀ x ∈ D, ∀ z : n → ℝ, 0 ≤ Φ z x → z ∈ S) ∧
    (∀ x ∈ S, 0 ≤ Φ x x)

/-- Admissible control input set `\mathcal{K}_Φ(x)` (Eq. (10)). -/
def sdteAdmissibleSet (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ) (γ : ℝ) (x : n → ℝ) : Set (m → ℝ) :=
  {u : m → ℝ | (1 - γ) • Φ x x ≤ Φ (controlAffineStep f g x u) x}

@[simp, grind =]
theorem mem_sdteAdmissibleSet_iff {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ} {γ : ℝ} {x : n → ℝ} {u : m → ℝ} :
    u ∈ sdteAdmissibleSet f g Φ γ x ↔ (1 - γ) • Φ x x ≤ Φ (controlAffineStep f g x u) x :=
  Iff.rfl

/-- **Subset-based discrete-time exponential matrix control barrier function (SDTE-MCBF)**
(Definition 4, Eq. (9)). -/
def IsSDTEMCBF (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (S D : Set (n → ℝ)) (Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ) : Prop :=
  IsSafeSubsetFunction S D Φ ∧
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ D, (sdteAdmissibleSet f g Φ γ x).Nonempty

/-- **Forward invariance under SDTE-MCBF control laws** (Theorem 1):
if `Φ` is a safe subset function for `S` on `D`, `0 < γ ≤ 1`, and `(x_k, u_k)` evolves via
`x_{k+1} = f(x_k) + g(x_k) u_k` with `u_k ∈ \mathcal{K}_Φ(x_k)` for all `k ≥ 0`, then `x_0 ∈ S`
implies `x_k ∈ S` for all `k ≥ 0`. -/
theorem sdte_mcbf_forward_invariant {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {S D : Set (n → ℝ)} {Φ : (n → ℝ) → (n → ℝ) → Matrix q q ℝ}
    (hΦ : IsSafeSubsetFunction S D Φ) {γ : ℝ} (hγ1 : γ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ sdteAdmissibleSet f g Φ γ (x k))
    (hx0 : x 0 ∈ S) :
    ∀ k, x k ∈ S := by
  obtain ⟨hSD, _, hsub, hdiag⟩ := hΦ
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    have hxk_nonneg : 0 ≤ Φ (x k) (x k) := hdiag (x k) ih
    have hscaled : 0 ≤ (1 - γ) • Φ (x k) (x k) :=
      Matrix.le_iff.mpr (by
        simpa only [sub_zero] using (Matrix.le_iff.mp hxk_nonneg).smul (sub_nonneg.mpr hγ1))
    have hnext : 0 ≤ Φ (x (k + 1)) (x k) := by
      rw [hstep k]
      exact hscaled.trans (hu k)
    exact hsub (x k) (hSD ih) (x (k + 1)) hnext

end ControlAffineAndSDTE

end Papers.arxiv_2610_12324
