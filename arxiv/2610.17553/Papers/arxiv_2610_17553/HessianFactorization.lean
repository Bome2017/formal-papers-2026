module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.BreakpointOptimality
public import Papers.arxiv_2610_17553.TridiagonalFactorization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hessian Block Structure, Second Derivatives, and Block `(2, 2)` SPD (Sections 3.1–3.2)

Formalization of Sections 3.1 and 3.2 (`arXiv:2610.17553v1`, lines 452–708) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Hessian reaction weight `r(x; θ) = 3 r₁(x) u_n(x)² + r₂(x)` (`hessianWeight`), weighted mass
  and stiffness blocks `M_{n+1}(b; r)` (`massMatFull`), `A_n(b; r)` (`stiffMatInt`), off-diagonal
  blocks `B(b; r)` (`crossMassInt`), `C(b; a)` (`crossJumpMat`), diagonal sensitivity `g_i(θ)`
  (`diagSensitivity`), and residual matrix `R(θ)` (`residualOffDiag`).
* Hessian blocks `H_{11}(θ)` (`hessian11`), `H_{22}(θ)` (`hessian22`), `H_{12}(θ)`
  (`hessian12`), full `(2n+1) × (2n+1)`
  Hessian `hessianFull`, block decomposition (`hessianFull_eq_blockDecomp`), and critical-point
  reduction (`hessianFull_eq_critical_of_gradB_eq_zero`).
* Second-order Fréchet derivative `hasFDerivAt_gradC_c` (with `hasFDerivAt_gradB_c` and
  `hasDerivAt_gradB_coordB` in `HessianDifferentiability`).
* Explicit tridiagonal factorizations of `hessian11` and `hessian22` (`hessian11_eq_tridiag`,
  `hessian22_eq_tridiag`) and Lemma 3.1 (`hessian22_posDef`).

## Source correspondence

`main.tex` (Sections 3.1–3.2, lines 452–708): `\label{hessianc}`,
`\label{r}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitHess :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh

private lemma iInt_nonneg {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ₀, 0 ≤ g x) :
    0 ≤ ∫ x in (0 : ℝ)..1, g x := by rw [iInt_eq]; exact integral_nonneg_of_ae hg

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma memLp_reluBasisFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    MemLp (reluBasisFull b i) ⊤ μ₀ :=
  continuous_memLp_top (by
    rw [show reluBasisFull b i = fun x ↦ FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) from
      funext (reluBasisFull_apply b i)]; fun_prop)

private lemma memLp_heavisideInt {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    MemLp (heavisideInt b i) ⊤ μ₀ := by
  have heq : heavisideInt b i = heavisideFull b i.succ :=
    funext (heavisideInt_eq_heavisideFull_succ b i)
  rw [heq]
  exact memLp_heavisideFull b i.succ

/-! ### 1. Hessian Blocks and Block Decomposition -/

/-- Hessian reaction weight `r(x; θ) = 3 r₁(x) u_n(x)² + r₂(x)`. -/
def hessianWeight {n : ℕ} (r₁ r₂ : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (x : ℝ) : ℝ :=
  3 * r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 + r₂ x
/-- Definitional unfolding of `hessianWeight`. -/
theorem hessianWeight_def {n : ℕ} (r₁ r₂ : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (x : ℝ) :
    hessianWeight r₁ r₂ α c b x =
      3 * r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 + r₂ x := by
  rfl
@[simp, grind =] theorem hessianWeight_apply {n : ℕ} (r₁ r₂ : ℝ → ℝ) (α : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (x : ℝ) :
    hessianWeight r₁ r₂ α c b x =
      3 * r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 + r₂ x := by
  rfl

/-- `(n + 1) × (n + 1)` weighted mass matrix `M_{n+1}(b; r)_{ik} = ∫₀¹ r(x) σ_i(x) σ_k(x) dx`. -/
def massMatFull {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦ ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * reluBasisFull b k x
/-- Definitional unfolding of `massMatFull`. -/
theorem massMatFull_def {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) :
    massMatFull r b =
      Matrix.of fun i k ↦ ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * reluBasisFull b k x :=
  rfl
@[simp, grind =] theorem massMatFull_apply {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ)
    (i k : Fin (n + 1)) :
    massMatFull r b i k =
      ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * reluBasisFull b k x := rfl

/-- `n × n` interior Heaviside stiffness matrix
`A_n(b; r)_{ij} = ∫₀¹ r(x) H_{i+1}(x) H_{j+1}(x) dx`. -/
def stiffMatInt {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..1, r x * heavisideInt b i x * heavisideInt b j x
/-- Definitional unfolding of `stiffMatInt`. -/
theorem stiffMatInt_def {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) :
    stiffMatInt r b =
      Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..1, r x * heavisideInt b i x * heavisideInt b j x := rfl
@[simp, grind =] theorem stiffMatInt_apply {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) (i j : Fin n) :
    stiffMatInt r b i j =
      ∫ x in (0 : ℝ)..1, r x * heavisideInt b i x * heavisideInt b j x := rfl

/-- `(n + 1) × n` cross mass matrix `B(b; r)_{ij} = ∫₀¹ r(x) σ_i(x) H_{j+1}(x) dx`. -/
def crossMassInt {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * heavisideInt b j x
/-- Definitional unfolding of `crossMassInt`. -/
theorem crossMassInt_def {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) :
    crossMassInt r b =
      Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * heavisideInt b j x := rfl
@[simp, grind =] theorem crossMassInt_apply {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ)
    (i : Fin (n + 1)) (j : Fin n) :
    crossMassInt r b i j =
      ∫ x in (0 : ℝ)..1, r x * reluBasisFull b i x * heavisideInt b j x := rfl

/-- `(n + 1) × n` jump matrix `C(b; a)_{ij} = a(b_j) H_i(b_j)` corresponding to
`∫₀¹ a(x) H_i(x) δ_{j+1}(x) dx`. -/
def crossJumpMat {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a (b j) * heavisideFull b i (b j)
/-- Definitional unfolding of `crossJumpMat`. -/
theorem crossJumpMat_def {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) :
    crossJumpMat a b = Matrix.of fun i j ↦ a (b j) * heavisideFull b i (b j) := rfl
@[simp, grind =] theorem crossJumpMat_apply {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ)
    (i : Fin (n + 1)) (j : Fin n) :
    crossJumpMat a b i j = a (b j) * heavisideFull b i (b j) := rfl

/-- Diagonal sensitivity entry `\label{gi}`:
`g_i(θ) = r̂(b_i; θ) - f(b_i) - a'(b_i) u_n'(b_i)`. -/
def diagSensitivity {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) (b i) -
    f (b i) - a' (b i) * interiorLeftRightSlope c i
/-- Definitional unfolding of `diagSensitivity`. -/
theorem diagSensitivity_def {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (i : Fin n) :
    diagSensitivity a' r₁ r₂ f α c b i =
      reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) (b i) -
        f (b i) - a' (b i) * interiorLeftRightSlope c i := rfl
@[simp, grind =] theorem diagSensitivity_apply {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (i : Fin n) :
    diagSensitivity a' r₁ r₂ f α c b i =
      reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) (b i) -
        f (b i) - a' (b i) * interiorLeftRightSlope c i := rfl

/-- `(n + 1) × n` off-diagonal residual matrix `R(θ)` with `R_{0, j} = 0` and
`R_{i+1, j} = (q_j(θ) + β) δ_{ij}`. -/
def residualOffDiag {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j.succ then breakpointResidual a r₁ r₂ f α c b j + β else 0
/-- Definitional unfolding of `residualOffDiag`. -/
theorem residualOffDiag_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    residualOffDiag a r₁ r₂ f α β c b =
      Matrix.of fun i j ↦ if i = j.succ then breakpointResidual a r₁ r₂ f α c b j + β else 0 :=
  rfl
@[simp, grind =] theorem residualOffDiag_apply {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (i : Fin (n + 1)) (j : Fin n) :
    residualOffDiag a r₁ r₂ f α β c b i j =
      if i = j.succ then breakpointResidual a r₁ r₂ f α c b j + β else 0 := rfl

/-- `(1, 1)` Hessian block `H_{11}(θ) = A_{n+1}(b; a) + M_{n+1}(b; r)`. -/
def hessian11 {n : ℕ} (a r₁ r₂ : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  stiffMatFull a b + massMatFull (hessianWeight r₁ r₂ α c b) b
/-- Definitional unfolding of `hessian11`. -/
theorem hessian11_def {n : ℕ} (a r₁ r₂ : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    hessian11 a r₁ r₂ α c b = stiffMatFull a b + massMatFull (hessianWeight r₁ r₂ α c b) b := rfl

/-- `(2, 2)` Hessian block `H_{22}(θ) = D_n(ĉ) (A_n(b; r) D_n(ĉ) + D_n(g))`. -/
def hessian22 {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j ↦ c j.succ) *
    (stiffMatInt (hessianWeight r₁ r₂ α c b) b * Matrix.diagonal (fun j ↦ c j.succ) +
      Matrix.diagonal (diagSensitivity a' r₁ r₂ f α c b))
/-- Definitional unfolding of `hessian22`. -/
theorem hessian22_def {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessian22 a' r₁ r₂ f α c b =
      Matrix.diagonal (fun j ↦ c j.succ) *
        (stiffMatInt (hessianWeight r₁ r₂ α c b) b * Matrix.diagonal (fun j ↦ c j.succ) +
          Matrix.diagonal (diagSensitivity a' r₁ r₂ f α c b)) := rfl

/-- `(1, 2)` Hessian block `H_{12}(θ) = R(θ) - (C(b; a) + B(b; r)) D_n(ĉ)`. -/
def hessian12 {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  residualOffDiag a r₁ r₂ f α β c b -
    (crossJumpMat a b + crossMassInt (hessianWeight r₁ r₂ α c b) b) *
      Matrix.diagonal (fun j ↦ c j.succ)
/-- Definitional unfolding of `hessian12`. -/
theorem hessian12_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessian12 a r₁ r₂ f α β c b =
      residualOffDiag a r₁ r₂ f α β c b -
        (crossJumpMat a b + crossMassInt (hessianWeight r₁ r₂ α c b) b) *
          Matrix.diagonal (fun j ↦ c j.succ) := rfl

/-- `(2, 1)` Hessian block `H_{21}(θ) = H_{12}(θ)ᵀ`. -/
def hessian21 {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  (hessian12 a r₁ r₂ f α β c b)ᵀ
/-- Definitional unfolding of `hessian21`. -/
theorem hessian21_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessian21 a r₁ r₂ f α β c b = (hessian12 a r₁ r₂ f α β c b)ᵀ := rfl

/-- Full `(2n + 1) × (2n + 1)` Hessian matrix `∇²_θ F(θ) = H(θ)` in block form. -/
def hessianFull {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (hessian11 a r₁ r₂ α c b) (hessian12 a r₁ r₂ f α β c b)
    (hessian21 a r₁ r₂ f α β c b) (hessian22 a' r₁ r₂ f α c b)
/-- Definitional unfolding of `hessianFull`. -/
theorem hessianFull_def {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessianFull a a' r₁ r₂ f α β c b =
      Matrix.fromBlocks (hessian11 a r₁ r₂ α c b) (hessian12 a r₁ r₂ f α β c b)
        (hessian21 a r₁ r₂ f α β c b) (hessian22 a' r₁ r₂ f α c b) := rfl

/-- Block component `H_Σ(θ)` in the Hessian block decomposition (Section 3.1). -/
def hessianSigmaBlock {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (massMatFull r b) (-crossMassInt r b)
    (-(crossMassInt r b)ᵀ) (stiffMatInt r b)
/-- Definitional unfolding of `hessianSigmaBlock`. -/
theorem hessianSigmaBlock_def {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) :
    hessianSigmaBlock r b =
      Matrix.fromBlocks (massMatFull r b) (-crossMassInt r b)
        (-(crossMassInt r b)ᵀ) (stiffMatInt r b) := rfl

/-- Block component `H_Λ(θ)` in the Hessian block decomposition (Section 3.1). -/
def hessianLambdaBlock {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (stiffMatFull a b) (-crossJumpMat a b)
    (-(crossJumpMat a b)ᵀ) 0
/-- Definitional unfolding of `hessianLambdaBlock`. -/
theorem hessianLambdaBlock_def {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) :
    hessianLambdaBlock a b =
      Matrix.fromBlocks (stiffMatFull a b) (-crossJumpMat a b)
        (-(crossJumpMat a b)ᵀ) 0 := rfl

/-- Block scaling matrix `D(ĉ) = diag(I_{n+1}, D_n(ĉ))` (Section 3.1). -/
def hessianScaleBlock {n : ℕ} (c : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.diagonal (fun j ↦ c j.succ))
/-- Definitional unfolding of `hessianScaleBlock`. -/
theorem hessianScaleBlock_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    hessianScaleBlock c =
      Matrix.fromBlocks 1 0 0 (Matrix.diagonal (fun j ↦ c j.succ)) := rfl

/-- Diagonal sensitivity block `D_0(θ) = diag(0, D_n(ĉ) D_n(g))` (Section 3.1). -/
def hessianDiag0Block {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 0 0
    (Matrix.diagonal (fun j ↦ c j.succ) *
      Matrix.diagonal (diagSensitivity a' r₁ r₂ f α c b))
/-- Definitional unfolding of `hessianDiag0Block`. -/
theorem hessianDiag0Block_def {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ) (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessianDiag0Block a' r₁ r₂ f α c b =
      Matrix.fromBlocks 0 0 0
        (Matrix.diagonal (fun j ↦ c j.succ) *
          Matrix.diagonal (diagSensitivity a' r₁ r₂ f α c b)) := rfl

/-- Symmetric residual block `R_full(θ)` (Section 3.1). -/
def hessianResBlock {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) : Matrix (Fin (n + 1) ⊕ Fin n) (Fin (n + 1) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (residualOffDiag a r₁ r₂ f α β c b)
    (residualOffDiag a r₁ r₂ f α β c b)ᵀ 0
/-- Definitional unfolding of `hessianResBlock`. -/
theorem hessianResBlock_def {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) :
    hessianResBlock a r₁ r₂ f α β c b =
      Matrix.fromBlocks 0 (residualOffDiag a r₁ r₂ f α β c b)
        (residualOffDiag a r₁ r₂ f α β c b)ᵀ 0 := rfl

/-- Exact block decomposition of `∇²_θ F(θ)` (Section 3.1, lines 564–583):
`H(θ) = R_full(θ) + D(ĉ) (H_Σ(θ) + H_Λ(θ)) D(ĉ) + D_0(θ)`. -/
theorem hessianFull_eq_blockDecomp {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ) (α β : ℝ)
    (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    hessianFull a a' r₁ r₂ f α β c b =
      hessianResBlock a r₁ r₂ f α β c b +
        hessianScaleBlock c *
          (hessianSigmaBlock (hessianWeight r₁ r₂ α c b) b + hessianLambdaBlock a b) *
          hessianScaleBlock c +
        hessianDiag0Block a' r₁ r₂ f α c b := by
  let r := hessianWeight r₁ r₂ α c b
  let Dc := Matrix.diagonal (fun j : Fin n ↦ c j.succ)
  dsimp only [hessianFull, hessianResBlock, hessianScaleBlock, hessianSigmaBlock,
    hessianLambdaBlock, hessianDiag0Block]
  rw [Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  congr 1
  · simp [hessian11_def, add_comm]
  · simp [hessian12_def, Matrix.add_mul, sub_eq_add_neg, add_comm]
  · rw [hessian21_def, hessian12_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_add, Matrix.diagonal_transpose, sub_eq_add_neg, Matrix.mul_add,
      neg_add, ← Matrix.mul_neg, ← Matrix.mul_neg]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_add]
    abel
  · simp [hessian22_def, Matrix.mul_add, Matrix.mul_assoc]

/-- At a critical point where `∇_b F(θ^*) = 0` and `c_j^* ≠ 0` for all `j = 1, ..., n`,
`R(θ^*) = 0` and `H(θ^*) = D(ĉ^*) (H_Σ(θ^*) + H_Λ(θ^*)) D(ĉ^*) + D_0(θ^*)` (Section 3.4,
lines 860–863). -/
theorem hessianFull_eq_critical_of_gradB_eq_zero {n : ℕ} (a a' r₁ r₂ f : ℝ → ℝ) (α β : ℝ)
    {c : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hgradB : gradB a r₁ r₂ f α β c b = 0) (hc : ∀ j : Fin n, c j.succ ≠ 0) :
    hessianFull a a' r₁ r₂ f α β c b =
      hessianScaleBlock c *
        (hessianSigmaBlock (hessianWeight r₁ r₂ α c b) b + hessianLambdaBlock a b) *
        hessianScaleBlock c +
      hessianDiag0Block a' r₁ r₂ f α c b := by
  have hR0 : hessianResBlock a r₁ r₂ f α β c b = 0 := by
    have hres0 : residualOffDiag a r₁ r₂ f α β c b = 0 := by
      ext i j; simp only [residualOffDiag_apply, Matrix.zero_apply]
      split_ifs with hij
      · have hj := congrFun hgradB j
        rw [gradB_apply, Pi.zero_apply, mul_eq_zero] at hj
        exact hj.resolve_left (hc j)
      · rfl
    simp [hessianResBlock, hres0]
  rw [hessianFull_eq_blockDecomp, hR0, zero_add]

/-! ### 2. Second Derivative `∇_c² F = H_{11}` -/

private lemma abs_reluBasisFull_le_of_mem_Ioo {n : ℕ} (b : Fin n → ℝ) (k : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |reluBasisFull b k x| ≤ 1 + ‖mkKnotVec b‖ := by
  have h0 : 0 ≤ reluBasisFull b k x := by
    rw [reluBasisFull_apply, FreeKnotSpline.relu_def]; exact le_max_left (0 : ℝ) _
  rw [abs_of_nonneg h0, reluBasisFull_apply, FreeKnotSpline.relu_def]
  refine max_le (add_nonneg zero_le_one (norm_nonneg _)) ?_
  have hk_le : |mkKnotVec b k.castSucc| ≤ ‖mkKnotVec b‖ := by
    simpa using norm_le_pi_norm (mkKnotVec b) k.castSucc
  linarith [hx.2, (abs_le.mp hk_le).1]

private lemma memLp_hessianWeight {n : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : MemLp r₁ ⊤ μ₀) (hr₂ : MemLp r₂ ⊤ μ₀) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    MemLp (hessianWeight r₁ r₂ α c b) ⊤ μ₀ := by
  have hu_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  have h1 : MemLp
      (fun x ↦ 3 * (r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2) +
        r₂ x) ⊤ μ₀ :=
    (memLp_top_mul (memLp_const (3 : ℝ)) (memLp_top_mul hr₁ (memLp_top_pow hu_mem 2))).add hr₂
  convert h1 using 1
  ext x; dsimp only [hessianWeight]; ring

/-- Fréchet derivative of `c ↦ gradC a r₁ r₂ f α β c b` with respect to the linear weights `c`,
yielding `hessian11`. -/
theorem hasFDerivAt_gradC_c {n : ℕ} {r₁ r₂ f : ℝ → ℝ} (a : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    HasFDerivAt (fun c' ↦ gradC a r₁ r₂ f α β c' b)
      (Matrix.toLin' (hessian11 a r₁ r₂ α c b)).toContinuousLinearMap c := by
  let uExp := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
  have hu_mem : MemLp uExp ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  let M : ℝ := 1 + ‖mkKnotVec b‖
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let K : ℝ :=
    (n + 1 : ℝ) ^ 2 * M ^ 3 * ‖hr₁.toLp r₁‖ * (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hK1_pos : 0 < K + 1 := add_pos_of_nonneg_of_pos hK_nn zero_lt_one
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds c (lt_min zero_lt_one (div_pos hε hK1_pos))] with c' hc'
  have hdist : ‖c' - c‖ < min 1 (ε / (K + 1)) := by simpa [dist_eq_norm] using hc'
  let h : Fin (n + 1) → ℝ := c' - c
  have hh1 : ‖h‖ ≤ 1 := (le_of_lt hdist).trans (min_le_left _ _)
  let wExp := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 0 h)
  have hw_eq : ∀ x, wExp x = ∑ k : Fin (n + 1), h k * reluBasisFull b k x := fun x ↦ by
    dsimp only [wExp]; rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mkCoeffVec_succ, reluBasisFull_apply]
  have hc'_eq : c' = c + h := (add_sub_cancel c c').symm
  have hsum_exp : ∀ x, FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c') x =
      uExp x + wExp x := fun x ↦ by
    have hcoeff : mkCoeffVec α c' = mkCoeffVec α c + mkCoeffVec 0 h := by
      ext k; obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ k
      · simp [mkCoeffVec_zero]
      · simp [mkCoeffVec_succ, hc'_eq]
    rw [hcoeff, FreeKnotSpline.reluExpansion_add]
  have hr_top : MemLp (hessianWeight r₁ r₂ α c b) ⊤ μ₀ := memLp_hessianWeight hr₁ hr₂ α c b
  have hcoord : ∀ i : Fin (n + 1),
      |gradC a r₁ r₂ f α β c' b i - gradC a r₁ r₂ f α β c b i -
        (Matrix.toLin' (hessian11 a r₁ r₂ α c b) h) i| ≤ K * ‖h‖ ^ 2 :=
    fun i ↦ by
    have hmass_w : (massMatFull (hessianWeight r₁ r₂ α c b) b *ᵥ h) i =
        ∫ x in (0 : ℝ)..1, hessianWeight r₁ r₂ α c b x * wExp x * reluBasisFull b i x := by
      rw [Matrix.mulVec, dotProduct]
      have h_int : ∀ k : Fin (n + 1), Integrable
          (fun x ↦ (hessianWeight r₁ r₂ α c b x * reluBasisFull b i x * reluBasisFull b k x) * h k)
          μ₀ := fun k ↦
        ((memLp_top_mul (memLp_top_mul hr_top (memLp_reluBasisFull b i))
          (memLp_reluBasisFull b k)).mul_const (h k)).integrable le_top
      simp_rw [massMatFull_apply, iInt_eq, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ ↦ h_int k]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [hw_eq x, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hw_mem : MemLp wExp ⊤ μ₀ :=
      continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
    have hi1 : IntervalIntegrable
        (fun x ↦
          reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x *
            reluBasisFull b i x) volume 0 1 := by
      have hu'_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) ⊤ μ₀ :=
        continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
      exact ii_val_mul ((memLp_top_mul hr₁ (memLp_top_pow hu'_mem 3)).add
        (memLp_top_mul hr₂ hu'_mem)) (memLp_reluBasisFull b i)
    have hi2 : IntervalIntegrable (fun x ↦ reactionHat r₁ r₂ uExp x * reluBasisFull b i x)
        volume 0 1 :=
      ii_val_mul ((memLp_top_mul hr₁ (memLp_top_pow hu_mem 3)).add
        (memLp_top_mul hr₂ hu_mem)) (memLp_reluBasisFull b i)
    have hi3 : IntervalIntegrable
        (fun x ↦ hessianWeight r₁ r₂ α c b x * wExp x * reluBasisFull b i x) volume 0 1 :=
      ii_val_mul (memLp_top_mul hr_top hw_mem) (memLp_reluBasisFull b i)
    let rem (x : ℝ) : ℝ :=
      r₁ x * (3 * uExp x * (wExp x) ^ 2 + (wExp x) ^ 3) * reluBasisFull b i x
    have hdiff_eq : gradC a r₁ r₂ f α β c' b i - gradC a r₁ r₂ f α β c b i -
        (Matrix.toLin' (hessian11 a r₁ r₂ α c b) h) i =
        ∫ x in (0 : ℝ)..1, rem x := by
      rw [Matrix.toLin'_apply, hessian11_def, Matrix.add_mulVec, Pi.add_apply,
        gradC_apply, gradC_apply, hc'_eq, Matrix.mulVec_add, Pi.add_apply, hmass_w, ← hc'_eq]
      have h_int_sub :
          (∫ x in (0 : ℝ)..1,
            reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x *
              reluBasisFull b i x) -
          (∫ x in (0 : ℝ)..1, reactionHat r₁ r₂ uExp x * reluBasisFull b i x) -
          (∫ x in (0 : ℝ)..1, hessianWeight r₁ r₂ α c b x * wExp x * reluBasisFull b i x) =
          ∫ x in (0 : ℝ)..1, rem x := by
        rw [← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [reactionHat_def, reactionHat_def]; dsimp only [rem, hessianWeight]
        rw [hsum_exp x]; ring
      linarith
    rw [hdiff_eq, iInt_eq]
    have hrem_int : Integrable rem μ₀ := by
      have h1 : MemLp (fun x ↦ r₁ x * (3 * (uExp x * wExp x ^ 2) + wExp x ^ 3) *
          reluBasisFull b i x) ⊤ μ₀ :=
        memLp_top_mul (memLp_top_mul hr₁ ((memLp_top_mul (memLp_const (3 : ℝ))
          (memLp_top_mul hu_mem (memLp_top_pow hw_mem 2))).add (memLp_top_pow hw_mem 3)))
          (memLp_reluBasisFull b i)
      convert h1.integrable le_top using 1
      ext x; dsimp only [rem]; ring
    have hae : ∀ᵐ x ∂μ₀, |rem x| ≤ K * ‖h‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        hr₁.coeFn_toLp, Lp.ae_norm_le_norm_top (hr₁.toLp r₁),
        hu_mem.coeFn_toLp, Lp.ae_norm_le_norm_top (hu_mem.toLp uExp)]
        with x hxIoo hr1x hr1le hux hule
      have hr1_le : |r₁ x| ≤ ‖hr₁.toLp r₁‖ := by simpa [hr1x, Real.norm_eq_abs] using hr1le
      have hu_le : |uExp x| ≤ ‖hu_mem.toLp uExp‖ := by simpa [hux, Real.norm_eq_abs] using hule
      have hb_le : |reluBasisFull b i x| ≤ M := abs_reluBasisFull_le_of_mem_Ioo b i hxIoo
      have hw_le : |wExp x| ≤ (n + 1 : ℝ) * M * ‖h‖ := by
        rw [hw_eq x]
        calc |∑ k : Fin (n + 1), h k * reluBasisFull b k x|
            ≤ ∑ k : Fin (n + 1), |h k * reluBasisFull b k x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin (n + 1), M * ‖h‖ := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul (abs_reluBasisFull_le_of_mem_Ioo b k hxIoo)
                (by simpa using norm_le_pi_norm h k) (abs_nonneg _) hM_pos.le
          _ = (n + 1 : ℝ) * M * ‖h‖ := by simp [Nat.cast_add]; ring
      have hpow3 : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
      dsimp only [rem]
      calc |r₁ x * (3 * uExp x * (wExp x) ^ 2 + (wExp x) ^ 3) * reluBasisFull b i x|
          = |r₁ x| * |3 * uExp x * (wExp x) ^ 2 + (wExp x) ^ 3| * |reluBasisFull b i x| := by
            simp only [abs_mul]
        _ ≤ |r₁ x| * (3 * |uExp x| * |wExp x| ^ 2 + |wExp x| ^ 3) * M := by
            gcongr
            exact (abs_add_le _ _).trans_eq (by
              simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
        _ ≤ ‖hr₁.toLp r₁‖ * (3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M * ‖h‖) ^ 2 +
              ((n + 1 : ℝ) * M * ‖h‖) ^ 3) * M := by gcongr
        _ ≤ K * ‖h‖ ^ 2 := by
            have hK3 : ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 3 * M ^ 4 * ‖h‖ ^ 3 ≤
                ‖hr₁.toLp r₁‖ * (n + 1 : ℝ) ^ 3 * M ^ 4 * ‖h‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hpow3 (by positivity)
            dsimp only [K]; nlinarith
    calc |∫ x, rem x ∂μ₀| ≤ ∫ x, |rem x| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _, K * ‖h‖ ^ 2 ∂μ₀ := integral_mono_ae hrem_int.norm (integrable_const _) hae
      _ = K * ‖h‖ ^ 2 := by simp [μ₀]
  have hnorm_le : ‖gradC a r₁ r₂ f α β c' b - gradC a r₁ r₂ f α β c b -
      (Matrix.toLin' (hessian11 a r₁ r₂ α c b)).toContinuousLinearMap (c' - c)‖ ≤
      K * ‖c' - c‖ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change |gradC a r₁ r₂ f α β c' b i - gradC a r₁ r₂ f α β c b i -
      (Matrix.toLin' (hessian11 a r₁ r₂ α c b) h) i| ≤ K * ‖h‖ ^ 2
    exact hcoord i
  have hle2 : ‖c' - c‖ ≤ ε / (K + 1) := (le_of_lt hdist).trans (min_le_right _ _)
  have hne : K + 1 ≠ 0 := ne_of_gt hK1_pos
  have hmul : K * ‖c' - c‖ ≤ (K + 1) * (ε / (K + 1)) :=
    mul_le_mul (by linarith) hle2 (norm_nonneg _) (le_of_lt hK1_pos)
  refine hnorm_le.trans ?_
  calc K * ‖c' - c‖ ^ 2 = (K * ‖c' - c‖) * ‖c' - c‖ := by ring
    _ ≤ ((K + 1) * (ε / (K + 1))) * ‖c' - c‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = ε * ‖c' - c‖ := by field_simp [hne]

/-! ### 3. Tridiagonal Hessian Factorizations and Lemma 3.1 -/

/-- Full cell step sizes `h_k = b_{k+1} - b_k` for `k = 0, ..., n`. -/
def cellStepFull {n : ℕ} (b : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  mkKnotVec b k.succ - mkKnotVec b k.castSucc
/-- Definitional unfolding of `cellStepFull`. -/
theorem cellStepFull_def {n : ℕ} (b : Fin n → ℝ) (k : Fin (n + 1)) :
    cellStepFull b k = mkKnotVec b k.succ - mkKnotVec b k.castSucc := by rfl

/-- Interior cell step sizes `h_i = b_{i+1} - b_i` for `i = 1, ..., n` (`0`-indexed `Fin n`). -/
def cellStepInt {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : ℝ := cellStepFull b i.succ
/-- Definitional unfolding of `cellStepInt`. -/
theorem cellStepInt_def {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    cellStepInt b i = cellStepFull b i.succ := by rfl

/-- Adjacent cell step size `\tilde{h}_i` (Section 3.2, line 589–593): `\tilde{h}_1 = h_1`
(`i = 0` in `Fin n`) and `\tilde{h}_i = \min\{h_{i-1}, h_i\}` (`0 < i.val`). -/
def minAdjacentStep {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then cellStepFull b i.succ
  else min (cellStepFull b i.castSucc) (cellStepFull b i.succ)
/-- Definitional unfolding of `minAdjacentStep`. -/
theorem minAdjacentStep_def {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    minAdjacentStep b i =
      if i.val = 0 then cellStepFull b i.succ
      else min (cellStepFull b i.castSucc) (cellStepFull b i.succ) := by rfl

/-- Cell diffusion integral `w_k = ∫_{b_k}^{b_{k+1}} a(x) dx` for `k = 0, ..., n`. -/
def stiffCellIntegral {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), a x
/-- Definitional unfolding of `stiffCellIntegral`. -/
theorem stiffCellIntegral_def {n : ℕ} (a : ℝ → ℝ) (b : Fin n → ℝ) (k : Fin (n + 1)) :
    stiffCellIntegral a b k = ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), a x := by rfl

/-- Cell reaction moment `s_k^m = ∫_{b_k}^{b_{k+1}} r(x) (x - b_k)^m dx` for `k = 0, ..., n`. -/
def momentCellIntegral {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) (m : ℕ) (k : Fin (n + 1)) : ℝ :=
  ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ),
    r x * (x - mkKnotVec b k.castSucc) ^ m
/-- Definitional unfolding of `momentCellIntegral`. -/
theorem momentCellIntegral_def {n : ℕ} (r : ℝ → ℝ) (b : Fin n → ℝ) (m : ℕ) (k : Fin (n + 1)) :
    momentCellIntegral r b m k =
      ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ),
        r x * (x - mkKnotVec b k.castSucc) ^ m := by rfl

private lemma integral_eq_sum_cells_full {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x =
      ∑ k : Fin (n + 1), ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), g x := by
  let k := mkKnotVec b
  have hprefix : ∀ r : Fin (n + 2),
      ∫ x in (k 0)..(k r), g x =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < r),
          ∫ x in (k m.castSucc)..(k m.succ), g x := by
    intro r; induction r using Fin.induction with
    | zero =>
      rw [intervalIntegral.integral_same]
      have hemp : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < 0) = ∅ := by ext m; simp
      rw [hemp, Finset.sum_empty]
    | succ m ih =>
      have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.succ) =
          insert m (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.castSucc)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
      have hk0 : k 0 = 0 := hb.isIntervalSubdivision.apply_zero
      have hkm1 : k m.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
         hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hkm2 : k m.succ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
         hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (a := k 0) (b := k m.castSucc) (c := k m.succ)
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hk0 ▸ le_rfl) (hk0 ▸ zero_le_one))
          (Set.mem_uIcc_of_le hkm1.1 hkm1.2)))
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hkm1.1 hkm1.2)
          (Set.mem_uIcc_of_le hkm2.1 hkm2.2)))
      rw [← hadj, ih, hfilt, Finset.sum_insert (by simp), add_comm]
  have hlast := hprefix (Fin.last (n + 1))
  dsimp only [k] at hlast
  rw [hb.isIntervalSubdivision.apply_zero, hb.isIntervalSubdivision.apply_last] at hlast
  rw [hlast]; congr 1; ext m; simp [Fin.castSucc_lt_last]

private lemma upperDiffMat_apply {n : ℕ} (b : Fin n → ℝ) (k m : Fin (n + 1)) :
    (((lowerTriOnes (n + 1) - 1) * Matrix.diagonal (cellStepFull b) *
      lowerTriOnes (n + 1)) k m) =
      if m.val < k.val then mkKnotVec b k.castSucc - mkKnotVec b m.castSucc else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∑ p : Fin (n + 1),
      ((lowerTriOnes (n + 1) - 1) * Matrix.diagonal (cellStepFull b)) k p *
        lowerTriOnes (n + 1) p m =
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ k.castSucc),
        cellStepFull b p := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ k.castSucc) Finset.univ)]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hm_le, hp_lt⟩ := (Finset.mem_filter.mp hp).2
      rw [Matrix.mul_diagonal, lowerTriOnes_sub_one_apply, lowerTriOnes_apply]
      split_ifs <;> simp_all
    · intro p _ hp_not
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hp_not
      rw [Matrix.mul_diagonal, lowerTriOnes_sub_one_apply, lowerTriOnes_apply]
      rcases hp_not with h1 | h2
      · simp [show ¬ m.val ≤ p.val from fun h ↦ h1 (Fin.castSucc_le_castSucc_iff.mpr h)]
      · simp [show ¬ p.val < k.val from fun h ↦ h2 (by rw [Fin.le_iff_val_le_val]; simp; omega)]
  rw [hsum]
  have htele : ∀ r : Fin (n + 2),
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ r),
        cellStepFull b p =
      if m.castSucc < r then mkKnotVec b r - mkKnotVec b m.castSucc else 0 := by
    intro r; induction r using Fin.induction with
    | zero =>
      have hemp : Finset.univ.filter
          (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ 0) = ∅ := by
        ext p; simp [Fin.succ_ne_zero]
      rw [hemp, Finset.sum_empty]; split_ifs with h
      · exact absurd h (Fin.not_lt_zero _)
      · rfl
    | succ q ih =>
      by_cases hmq : m.castSucc ≤ q.castSucc
      · have hfilt : Finset.univ.filter
            (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ q.succ) =
            insert q (Finset.univ.filter
              (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ q.castSucc)) := by
          ext p
          have hmq' : m.val ≤ q.val := by simpa using Fin.le_iff_val_le_val.mp hmq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          omega
        have hlt_succ : m.castSucc < q.succ := by
          rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          have hmq' : m.val ≤ q.val := by simpa using Fin.le_iff_val_le_val.mp hmq
          omega
        rw [hfilt, Finset.sum_insert (by simp), ih]
        simp only [hlt_succ, ↓reduceIte]
        split_ifs with h1
        · rw [cellStepFull_def]; ring
        · have heq : m.castSucc = q.castSucc := le_antisymm hmq (not_lt.mp h1)
          rw [heq, cellStepFull_def]; ring
      · have hemp : Finset.univ.filter
            (fun p : Fin (n + 1) ↦ m.castSucc ≤ p.castSucc ∧ p.succ ≤ q.succ) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro h1 h2
          exact hmq (h1.trans (Fin.succ_le_succ_iff.mp h2))
        have hnot_lt : ¬ m.castSucc < q.succ := by
          rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          have hmq' : ¬ m.val ≤ q.val := fun h ↦ hmq (Fin.le_iff_val_le_val.mpr h)
          omega
        rw [hemp, Finset.sum_empty]
        simp only [hnot_lt, ↓reduceIte]
  simpa only [Fin.lt_def, Fin.val_castSucc] using htele k.castSucc

private lemma heavisideFull_eq_lowerTriOnes_of_mem_Ioo {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (k m : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ)) :
    heavisideFull b m x = lowerTriOnes (n + 1) k m := by
  rw [heavisideFull_apply, lowerTriOnes_apply]
  by_cases hmk : m.val ≤ k.val
  · have hbm : mkKnotVec b m.castSucc ≤ mkKnotVec b k.castSucc :=
      hb.isIntervalSubdivision.monotone (Fin.castSucc_le_castSucc_iff.mpr hmk)
    rw [heaviside_of_pos (sub_pos.mpr (hbm.trans_lt hx.1))]; simp [hmk]
  · have hbm : mkKnotVec b k.succ ≤ mkKnotVec b m.castSucc :=
      hb.isIntervalSubdivision.monotone (by rw [Fin.le_iff_val_le_val]; simp; omega)
    rw [heaviside_of_neg (sub_neg.mpr (hx.2.trans_le hbm))]; simp [hmk]

private lemma reluBasisFull_eq_affine_of_mem_Ioo {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (k m : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ)) :
    reluBasisFull b m x =
      (((lowerTriOnes (n + 1) - 1) * Matrix.diagonal (cellStepFull b) *
        lowerTriOnes (n + 1)) k m) +
      lowerTriOnes (n + 1) k m * (x - mkKnotVec b k.castSucc) := by
  rw [reluBasisFull_apply, FreeKnotSpline.relu_def, upperDiffMat_apply, lowerTriOnes_apply]
  by_cases hmk : m.val ≤ k.val
  · have hbm : mkKnotVec b m.castSucc ≤ mkKnotVec b k.castSucc :=
      hb.isIntervalSubdivision.monotone (Fin.castSucc_le_castSucc_iff.mpr hmk)
    rw [max_eq_right (sub_nonneg.mpr (hbm.trans hx.1.le))]
    by_cases hlt : m.val < k.val
    · simp [hmk, hlt]
    · have heq : m = k := Fin.ext (by omega)
      subst heq; simp
  · have hbm : mkKnotVec b k.succ ≤ mkKnotVec b m.castSucc :=
      hb.isIntervalSubdivision.monotone (by rw [Fin.le_iff_val_le_val]; simp; omega)
    rw [max_eq_left (sub_nonpos.mpr (hx.2.le.trans hbm))]
    simp [hmk, show ¬ m.val < k.val by omega]

/-- **Explicit Tridiagonal Factorization of `H_{11}(θ)` (`main.tex:691`)**:
For any strict interior subdivision `b`,
`H_{11}(θ) = Q_{n+1}^{-T} T_{11} Q_{n+1}^{-1}` where
`Q_{n+1} = tridiagTransformMat (cellStepFull b)` and `T_{11} = tridiagT11 h w s0 s1 s2` is
symmetric tridiagonal. -/
theorem hessian11_eq_tridiag {n : ℕ} {a r₁ r₂ : ℝ → ℝ}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (α : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    let r := hessianWeight r₁ r₂ α c b
    let h := cellStepFull b
    let w := stiffCellIntegral a b
    let s0 := momentCellIntegral r b 0
    let s1 := momentCellIntegral r b 1
    let s2 := momentCellIntegral r b 2
    hessian11 a r₁ r₂ α c b =
      (tridiagTransformMat h)⁻¹ᵀ * tridiagT11 h w s0 s1 s2 * (tridiagTransformMat h)⁻¹ := by
  intro r h w s0 s1 s2
  have hh : ∀ k : Fin (n + 1), h k ≠ 0 := fun k ↦
    ne_of_gt (sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ)))
  have hr_top : MemLp r ⊤ μ₀ := memLp_hessianWeight hr₁ hr₂ α c b
  let L := lowerTriOnes (n + 1)
  let U := (L - 1) * Matrix.diagonal h * L
  have hstiff : stiffMatFull a b = Lᵀ * Matrix.diagonal w * L := by
    ext m l
    rw [stiffMatFull_apply, integral_eq_sum_cells_full hb
      (ii_val_mul (memLp_top_mul ha (memLp_heavisideFull b m)) (memLp_heavisideFull b l)),
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    dsimp only [w]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, stiffCellIntegral_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [heavisideFull_eq_lowerTriOnes_of_mem_Ioo hb k m hx,
      heavisideFull_eq_lowerTriOnes_of_mem_Ioo hb k l hx]
    dsimp only [L]; ring
  have hmass : massMatFull r b =
      Uᵀ * Matrix.diagonal s0 * U + Uᵀ * Matrix.diagonal s1 * L +
      Lᵀ * Matrix.diagonal s1 * U + Lᵀ * Matrix.diagonal s2 * L := by
    have hterm : ∀ (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ)
        (m l : Fin (n + 1)),
        (Aᵀ * Matrix.diagonal d * B) m l = ∑ k : Fin (n + 1), A k m * d k * B k l := by
      intro A B d m l; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ext m l
    rw [massMatFull_apply, integral_eq_sum_cells_full hb
      (ii_val_mul (memLp_top_mul hr_top (memLp_reluBasisFull b m)) (memLp_reluBasisFull b l))]
    simp only [Matrix.add_apply, hterm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    have hk_lo : mkKnotVec b k.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
       hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
    have hk_hi : mkKnotVec b k.succ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _),
       hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)⟩
    have hi_k : IntervalIntegrable r volume (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) :=
      (ii_Ioo (hr_top.integrable le_top)).mono_set
        (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hk_lo.1 hk_lo.2)
          (Set.mem_uIcc_of_le hk_hi.1 hk_hi.2))
    have hs0_ii : IntervalIntegrable (fun x ↦ U k m * r x * U k l) volume
        (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
      simpa only [mul_assoc] using (hi_k.const_mul (U k m)).mul_const (U k l)
    have hs1a_ii : IntervalIntegrable
        (fun x ↦ U k m * (r x * (x - mkKnotVec b k.castSucc) ^ 1) * L k l) volume
        (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
      have h1 : IntervalIntegrable (fun x ↦ r x * (x - mkKnotVec b k.castSucc) ^ 1) volume
          (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
        simpa only [pow_one] using hi_k.mul_continuousOn (by fun_prop)
      simpa only [mul_assoc] using (h1.const_mul (U k m)).mul_const (L k l)
    have hs1b_ii : IntervalIntegrable
        (fun x ↦ L k m * (r x * (x - mkKnotVec b k.castSucc) ^ 1) * U k l) volume
        (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
      have h1 : IntervalIntegrable (fun x ↦ r x * (x - mkKnotVec b k.castSucc) ^ 1) volume
          (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
        simpa only [pow_one] using hi_k.mul_continuousOn (by fun_prop)
      simpa only [mul_assoc] using (h1.const_mul (L k m)).mul_const (U k l)
    have hs2_ii : IntervalIntegrable
        (fun x ↦ L k m * (r x * (x - mkKnotVec b k.castSucc) ^ 2) * L k l) volume
        (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) := by
      have h2 : IntervalIntegrable (fun x ↦ r x * (x - mkKnotVec b k.castSucc) ^ 2) volume
          (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) :=
        hi_k.mul_continuousOn (by fun_prop)
      simpa only [mul_assoc] using (h2.const_mul (L k m)).mul_const (L k l)
    dsimp only [s0, s1, s2]
    simp only [momentCellIntegral_def, pow_zero, mul_one,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_add hs0_ii hs1a_ii,
      ← intervalIntegral.integral_add (hs0_ii.add hs1a_ii) hs1b_ii,
      ← intervalIntegral.integral_add ((hs0_ii.add hs1a_ii).add hs1b_ii) hs2_ii,
      intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [reluBasisFull_eq_affine_of_mem_Ioo hb k m hx,
      reluBasisFull_eq_affine_of_mem_Ioo hb k l hx]
    dsimp only [U, L]; simp only [pow_one]; ring
  rw [tridiagT11_def, Matrix.mul_add, Matrix.add_mul,
    inv_transpose_mul_tridiagT1_mul_inv_eq_lowerTriOnes hh s0 s1 s2,
    inv_transpose_mul_tridiagT2_mul_inv hh w, hessian11_def, hstiff, hmass]
  dsimp only [U, L]; exact add_comm _ _

/-- **Explicit Tridiagonal Factorization of `H_{22}(θ)` (`main.tex:691`)**:
For any strict interior subdivision `b`,
`H_{22}(θ) = D_n(\hat{c}) Q_n^{-T} T_{22} Q_n^{-1} D_n(\hat{c}) + D_n(\hat{c}) D_n(g)` where
`Q_n = tridiagTransformMat (cellStepInt b)` and `T_{22} = tridiagT22 h s0` is symmetric
tridiagonal. -/
theorem hessian22_eq_tridiag {n : ℕ} (a' : ℝ → ℝ) {r₁ r₂ : ℝ → ℝ} (f : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (α : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    let r := hessianWeight r₁ r₂ α c b
    let h := cellStepInt b
    let s0 := fun i : Fin n ↦ momentCellIntegral r b 0 i.succ
    let Dc := Matrix.diagonal (fun j : Fin n ↦ c j.succ)
    let Dg := Matrix.diagonal (diagSensitivity a' r₁ r₂ f α c b)
    hessian22 a' r₁ r₂ f α c b =
      Dc * ((tridiagTransformMat h)⁻¹ᵀ * tridiagT22 h s0 * (tridiagTransformMat h)⁻¹) * Dc +
        Dc * Dg := by
  intro r h s0 Dc Dg
  have hh : ∀ i : Fin n, h i ≠ 0 := fun i ↦
    ne_of_gt (sub_pos.mpr (hb.strictMono (Fin.castSucc_lt_succ)))
  have hr_top : MemLp r ⊤ μ₀ := memLp_hessianWeight hr₁ hr₂ α c b
  have hstiffInt : stiffMatInt r b = (lowerTriOnes n)ᵀ * Matrix.diagonal s0 * lowerTriOnes n := by
    ext i j
    rw [stiffMatInt_apply, integral_eq_sum_cells_full hb
      (ii_val_mul (memLp_top_mul hr_top (memLp_heavisideInt b i)) (memLp_heavisideInt b j)),
      Fin.sum_univ_succ, Matrix.mul_apply]
    have hzero : ∫ x in (mkKnotVec b (0 : Fin (n + 1)).castSucc)..
        (mkKnotVec b (0 : Fin (n + 1)).succ),
        r x * heavisideInt b i x * heavisideInt b j x = 0 := by
      have hlt0 :
          mkKnotVec b (0 : Fin (n + 1)).castSucc < mkKnotVec b (0 : Fin (n + 1)).succ :=
        hb.strictMono (Fin.castSucc_lt_succ)
      rw [intervalIntegral.integral_of_le hlt0.le, integral_Ioc_eq_integral_Ioo]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hi_eq : heavisideInt b i x = 0 := by
        rw [heavisideInt_eq_heavisideFull_succ]
        simpa [lowerTriOnes_apply] using
          heavisideFull_eq_lowerTriOnes_of_mem_Ioo hb 0 i.succ hx
      rw [hi_eq]; simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hlt : mkKnotVec b p.succ.castSucc < mkKnotVec b p.succ.succ :=
      hb.strictMono (Fin.castSucc_lt_succ)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply,
      intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    dsimp only [s0]
    rw [momentCellIntegral_def, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hi_eq : heavisideInt b i x = lowerTriOnes n p i := by
      rw [heavisideInt_eq_heavisideFull_succ,
        heavisideFull_eq_lowerTriOnes_of_mem_Ioo hb p.succ i.succ hx,
        lowerTriOnes_apply, lowerTriOnes_apply]
      simp
    have hj_eq : heavisideInt b j x = lowerTriOnes n p j := by
      rw [heavisideInt_eq_heavisideFull_succ,
        heavisideFull_eq_lowerTriOnes_of_mem_Ioo hb p.succ j.succ hx,
        lowerTriOnes_apply, lowerTriOnes_apply]
      simp
    rw [hi_eq, hj_eq]; simp only [pow_zero, mul_one]; ring
  rw [inv_transpose_mul_tridiagT22_mul_inv hh s0, hessian22_def, Matrix.mul_add, hstiffInt]
  dsimp only [Dc, Dg]; simp only [Matrix.mul_assoc]

/-- **Lemma 3.1**:
If `c_i ≠ 0` for all `i = 1, ..., n`, `r₁(x) ≥ μ₁ ≥ 0` and `r₂(x) ≥ μ₂ ≥ 0` a.e. on `(0, 1)`, and
`g_i / c_i + (3 μ₁ min_{x ∈ [b_{i-1}, b_{i+1}]} u_n(x)² + μ₂) \tilde{h}_i / 4 > 0`
for all `i = 1, ..., n`, then `H_{22}(θ)` (`hessian22`) is symmetric positive definite. -/
theorem hessian22_posDef {n : ℕ} (a' r₁ r₂ f : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hr₁_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₁ ≤ r₁ x)
    (hr₂_lb : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), μ₂ ≤ r₂ x)
    (α : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (hc : ∀ i : Fin n, c i.succ ≠ 0)
    (rHat : Fin n → ℝ)
    (hrHat_nn : ∀ i : Fin n, 0 ≤ rHat i)
    (hrHat_le : ∀ i : Fin n, ∀ x ∈ Set.Icc (mkKnotVec b i.castSucc.castSucc)
      (mkKnotVec b i.succ.succ),
      rHat i ≤ 3 * μ₁ * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 + μ₂)
    (hcond : ∀ i : Fin n,
      0 < diagSensitivity a' r₁ r₂ f α c b i / c i.succ +
        rHat i * (minAdjacentStep b i / 4)) :
    (hessian22 a' r₁ r₂ f α c b).PosDef := by
  let r := hessianWeight r₁ r₂ α c b
  have hr_top : MemLp r ⊤ μ₀ := memLp_hessianWeight hr₁ hr₂ α c b
  have hA_symm : (stiffMatInt r b).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, stiffMatInt_apply]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  refine posDef_block22_of_two_mul_step_lower_bound (fun j ↦ c j.succ)
    (diagSensitivity a' r₁ r₂ f α c b) rHat (minAdjacentStep b) (stiffMatInt r b) hA_symm hc
    hcond fun ξ ↦ ?_
  let y : Fin n → ℝ := fun i ↦ c i.succ * ξ i
  let v : ℝ → ℝ := fun x ↦ ∑ j : Fin n, y j * heavisideInt b j x
  have hv_mem : MemLp v ⊤ μ₀ := by
    have : v = ∑ j : Fin n, y j • heavisideInt b j := by ext x; simp [v, smul_eq_mul]
    rw [this]
    exact Finset.sum_induction _ (fun g ↦ MemLp g ⊤ μ₀) (fun _ _ h1 h2 ↦ h1.add h2)
      (memLp_const 0) fun j _ ↦ (memLp_heavisideInt b j).const_mul (y j)
  have hquad_eq : ξ ⬝ᵥ (Matrix.diagonal (fun j ↦ c j.succ) * stiffMatInt r b *
      Matrix.diagonal (fun j ↦ c j.succ)) *ᵥ ξ =
      ∫ x in (0 : ℝ)..1, r x * (v x) ^ 2 := by
    have h_int : ∀ i j : Fin n, Integrable
        (fun x ↦ y i * y j * (r x * heavisideInt b i x * heavisideInt b j x)) μ₀ :=
      fun i j ↦ ((memLp_top_mul (memLp_top_mul hr_top (memLp_heavisideInt b i))
        (memLp_heavisideInt b j)).const_mul (y i * y j)).integrable le_top
    have hsum_eq : ξ ⬝ᵥ (Matrix.diagonal (fun j ↦ c j.succ) * stiffMatInt r b *
        Matrix.diagonal (fun j ↦ c j.succ)) *ᵥ ξ =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x in (0 : ℝ)..1, y i * y j * (r x * heavisideInt b i x * heavisideInt b j x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs1 : (∑ j_1 : Fin n,
          (∑ m : Fin n, (if i = m then c i.succ else 0) * stiffMatInt r b m j_1) *
          if j_1 = j then c j_1.succ else 0) =
          (∑ m : Fin n, (if i = m then c i.succ else 0) * stiffMatInt r b m j) * c j.succ := by
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp
      have hs2 : (∑ m : Fin n, (if i = m then c i.succ else 0) * stiffMatInt r b m j) =
          c i.succ * stiffMatInt r b i j := by
        rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm]) (by simp)]
        simp
      rw [hs1, hs2, stiffMatInt_apply, intervalIntegral.integral_const_mul]
      dsimp only [y]; ring
    rw [hsum_eq]
    simp_rw [iInt_eq, ← integral_finsetSum _ fun j _ ↦ h_int _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [v]; rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  have hcell_val : ∀ (k : Fin (n + 1)) {x : ℝ},
      x ∈ Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) →
      v x = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), y j := by
    intro k x hx
    dsimp only [v]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k.val)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val),
        y j * heavisideInt b j x =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val), y j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlt : j.castSucc.succ ≤ k.castSucc := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
          have := (Finset.mem_filter.mp hj).2; omega
        have hbj : b j ≤ mkKnotVec b k.castSucc := by
          simpa [mkKnotVec_interior] using hb.isIntervalSubdivision.monotone hlt
        rw [heavisideInt_apply, heaviside_of_pos (sub_pos.mpr (hbj.trans_lt hx.1)), mul_one]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < k.val),
        y j * heavisideInt b j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hle : k.succ ≤ j.castSucc.succ := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
          have := (Finset.mem_filter.mp hj).2; omega
        have hbj : mkKnotVec b k.succ ≤ b j := by
          simpa [mkKnotVec_interior] using hb.isIntervalSubdivision.monotone hle
        rw [heavisideInt_apply, heaviside_of_neg (sub_neg.mpr (hx.2.trans_le hbj)), mul_zero]
    rw [h1, h2, add_zero]
  have hcell_bound : ∀ i : Fin n,
      cellStepFull b i.succ * rHat i *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j) ^ 2 ≤
      ∫ x in (mkKnotVec b i.succ.castSucc)..(mkKnotVec b i.succ.succ), r x * (v x) ^ 2 := by
    intro i
    have hlt : mkKnotVec b i.succ.castSucc < mkKnotVec b i.succ.succ :=
      hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo : Set.Ioo (mkKnotVec b i.succ.castSucc) (mkKnotVec b i.succ.succ) ⊆
        Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo
        (hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _))
        (hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _))
    have hsub_Icc : Set.Ioo (mkKnotVec b i.succ.castSucc) (mkKnotVec b i.succ.succ) ⊆
        Set.Icc (mkKnotVec b i.castSucc.castSucc) (mkKnotVec b i.succ.succ) := fun x hx ↦
      ⟨(hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ _)).trans hx.1.le, hx.2.le⟩
    have hcst : cellStepFull b i.succ * rHat i *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j) ^ 2 =
        ∫ _ in (mkKnotVec b i.succ.castSucc)..(mkKnotVec b i.succ.succ),
          rHat i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, cellStepFull_def]; ring
    rw [hcst, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae (integrableOn_const (by simp))
      (((memLp_top_mul hr_top (memLp_top_pow hv_mem 2)).integrable le_top).mono_measure
        (Measure.restrict_mono hsub_Ioo le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₁_lb,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₂_lb,
      ae_restrict_mem measurableSet_Ioo] with x h1x h2x hxIoo
    have hvx : v x = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j := by
      rw [hcell_val i.succ hxIoo]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp
    have hrx : rHat i ≤ r x := by
      refine (hrHat_le i x (hsub_Icc hxIoo)).trans ?_
      dsimp only [r, hessianWeight]
      have hsq_nn : 0 ≤ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 :=
        sq_nonneg _
      nlinarith
    rw [hvx]
    exact mul_le_mul_of_nonneg_right hrx (sq_nonneg _)
  have hcell_bound_prev : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
      cellStepFull b i.castSucc * rHat i *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2 ≤
      ∫ x in (mkKnotVec b i.castSucc.castSucc)..(mkKnotVec b i.castSucc.succ), r x * (v x) ^ 2 := by
    intro i _
    have hlt : mkKnotVec b i.castSucc.castSucc < mkKnotVec b i.castSucc.succ :=
      hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo : Set.Ioo (mkKnotVec b i.castSucc.castSucc) (mkKnotVec b i.castSucc.succ) ⊆
        Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo
        (hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _))
        (hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _))
    have hsub_Icc : Set.Ioo (mkKnotVec b i.castSucc.castSucc) (mkKnotVec b i.castSucc.succ) ⊆
        Set.Icc (mkKnotVec b i.castSucc.castSucc) (mkKnotVec b i.succ.succ) := fun x hx ↦
      ⟨hx.1.le, hx.2.le.trans (hb.isIntervalSubdivision.monotone
        (Fin.le_iff_val_le_val.mpr (by simp)))⟩
    have hcst : cellStepFull b i.castSucc * rHat i *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2 =
        ∫ _ in (mkKnotVec b i.castSucc.castSucc)..(mkKnotVec b i.castSucc.succ),
          rHat i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, cellStepFull_def]; ring
    rw [hcst, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae (integrableOn_const (by simp))
      (((memLp_top_mul hr_top (memLp_top_pow hv_mem 2)).integrable le_top).mono_measure
        (Measure.restrict_mono hsub_Ioo le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₁_lb,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₂_lb,
      ae_restrict_mem measurableSet_Ioo] with x h1x h2x hxIoo
    have hvx : v x = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j :=
      hcell_val i.castSucc hxIoo
    have hrx : rHat i ≤ r x := by
      refine (hrHat_le i x (hsub_Icc hxIoo)).trans ?_
      dsimp only [r, hessianWeight]
      have hsq_nn : 0 ≤ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 :=
        sq_nonneg _
      nlinarith
    rw [hvx]
    exact mul_le_mul_of_nonneg_right hrx (sq_nonneg _)
  have hstep_ineq := half_sum_step_sq_le (cellStepFull b)
    (fun k ↦ sub_nonneg.mpr (hb.isIntervalSubdivision.monotone (Fin.castSucc_le_succ k)))
    rHat hrHat_nn (minAdjacentStep b)
    (fun i ↦ by by_cases hi0 : i.val = 0 <;> simp [minAdjacentStep_def, hi0])
    (fun i hi ↦ by
      have hi0 : i.val ≠ 0 := Nat.ne_of_gt hi
      simp [minAdjacentStep_def, hi0]) y
  have hrv_ii : IntervalIntegrable (fun x ↦ r x * (v x) ^ 2) volume 0 1 :=
    ii_val_mul hr_top (memLp_top_pow hv_mem 2)
  have hrv_nonneg : ∀ k : Fin (n + 1),
      0 ≤ ∫ x in (mkKnotVec b k.castSucc)..(mkKnotVec b k.succ), r x * (v x) ^ 2 := fun k ↦ by
    have hlt : mkKnotVec b k.castSucc < mkKnotVec b k.succ := hb.strictMono (Fin.castSucc_lt_succ)
    have hsub_Ioo : Set.Ioo (mkKnotVec b k.castSucc) (mkKnotVec b k.succ) ⊆ Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo
        (hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _))
        (hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _))
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₁_lb,
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₂_lb] with x h1x h2x
    have hr1_nn : 0 ≤ r₁ x := hμ₁.trans h1x
    have hr2_nn : 0 ≤ r₂ x := hμ₂.trans h2x
    dsimp only [r, hessianWeight]; positivity
  have hsum1 : ∑ i : Fin n, cellStepFull b i.succ * rHat i *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, r x * (v x) ^ 2 := by
    rw [integral_eq_sum_cells_full hb hrv_ii, Fin.sum_univ_succ]
    refine le_add_of_nonneg_of_le (hrv_nonneg 0) (Finset.sum_le_sum fun i _ ↦ hcell_bound i)
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
        cellStepFull b i.castSucc * rHat i *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, r x * (v x) ^ 2 := by
    rw [integral_eq_sum_cells_full hb hrv_ii, Fin.sum_univ_castSucc]
    refine le_add_of_le_of_nonneg ?_ (hrv_nonneg (Fin.last n))
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
          cellStepFull b i.castSucc * rHat i *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
            ∫ x in (mkKnotVec b i.castSucc.castSucc)..(mkKnotVec b i.castSucc.succ),
              r x * (v x) ^ 2 := Finset.sum_le_sum hcell_bound_prev
      _ ≤ ∑ i : Fin n,
            ∫ x in (mkKnotVec b i.castSucc.castSucc)..(mkKnotVec b i.castSucc.succ),
              r x * (v x) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ ↦ hrv_nonneg i.castSucc
  dsimp only [y] at hstep_ineq hsum1 hsum2
  linarith

end Papers.arxiv_2610_17553
