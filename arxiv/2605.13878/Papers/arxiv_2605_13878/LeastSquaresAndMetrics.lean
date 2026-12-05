module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei
   Chen, "Revealing dynamics of non-autonomous complex systems from data", arXiv:2605.13878
   (v1), https://arxiv.org/abs/2605.13878. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_13878.BasisEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least-Squares Equivalence, Ridge Pseudo-Inverse Error, $\varepsilon$AIC, and Metrics

Formalization of the least-squares inference equivalence, regularized pseudo-inverse estimation,
numerical error adjusted Akaike's information criterion ($\varepsilon\mathrm{AIC}$), and
trajectory/equation error metrics from Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, and Wei Chen,
*"Revealing dynamics of non-autonomous complex systems from data"* (`arXiv:2605.13878v1`):

* **Least-squares normal equations and inferred governing equation equivalence**
  (`3paper.tex:237-245`): uniqueness of orthogonal projections onto $\mathrm{Col}(\Theta)$,
  sampled prediction equality
  $\Theta_\nu \mathbf{A}_\nu = \Theta_{\bm{\Phi}} \mathbf{A}_{\bm{\Phi}}$, and functional
  governing-equation equivalence
  $\Psi_\nu \mathbf{A}_\nu = \Psi_{\bm{\Phi}} \mathbf{A}_{\bm{\Phi}}$.
* **Regularized least-squares estimation and pseudo-inverse** (`3paper.tex:247-253`):
  equivalence of $(\Theta^\top \Theta + \alpha \mathbf{I})^{-1} \Theta^\top \dot{\mathbf{X}}$
  and $(\Theta^\top \Theta + \alpha \mathbf{I})^\dagger \Theta^\top \dot{\mathbf{X}}$ for
  $\alpha > 0$ (and $\alpha = 0$ under full column rank).
* **Grid search, normalized pseudo-inverse error $\varepsilon$, and $\varepsilon\mathrm{AIC}$**
  (`3paper.tex:254-268`): the $11 \times 12$ candidate grid, normalized Frobenius error
  $\varepsilon$, $\mathrm{AIC}$, and $\varepsilon\mathrm{AIC}$ monotonicity in $\varepsilon > 0$.
* **Performance measures $\mathrm{sMAPE}$ and $\mathrm{NED}$** (`3paper.tex:269-282`):
  non-negativity, sharp bounds, and zero-error characterization.
* **Joint non-vacuity instantiation**: concrete non-degenerate cusp-bifurcation trajectory
  satisfying all hypotheses of the Equivalence Theorem and Governing Equation Equivalence
  simultaneously.
-/

public section

namespace Papers.arxiv_2605_13878

open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance] RCLike.toStarOrderedRing

/-! ### Least-squares normal equations and inferred equation equivalence -/

/-- A coefficient matrix `A : Matrix p r ℝ` solves the ordinary least-squares normal equations for
feature matrix `Θ : Matrix m p ℝ` and target derivative matrix `Xdot : Matrix m r ℝ` if
$\Theta^\top (\dot{\mathbf{X}} - \Theta \mathbf{A}) = 0$ (`3paper.tex:239`). -/
def IsNormalEquationSol {m p r : Type*} [Fintype m] [Fintype p]
    (Θ : Matrix m p ℝ) (Xdot : Matrix m r ℝ) (A : Matrix p r ℝ) : Prop :=
  Θᵀ * (Xdot - Θ * A) = 0

theorem isNormalEquationSol_def {m p r : Type*} [Fintype m] [Fintype p]
    (Θ : Matrix m p ℝ) (Xdot : Matrix m r ℝ) (A : Matrix p r ℝ) :
    IsNormalEquationSol Θ Xdot A ↔ Θᵀ * (Xdot - Θ * A) = 0 := by
  unfold IsNormalEquationSol
  rfl

@[simp]
theorem isNormalEquationSol_iff {m p r : Type*} [Fintype m] [Fintype p]
    {Θ : Matrix m p ℝ} {Xdot : Matrix m r ℝ} {A : Matrix p r ℝ} :
    IsNormalEquationSol Θ Xdot A ↔ Θᵀ * (Xdot - Θ * A) = 0 :=
  isNormalEquationSol_def Θ Xdot A

private theorem dotProduct_self_eq_zero_real {m : Type*} [Fintype m] {w : m → ℝ}
    (hw : w ⬝ᵥ w = 0) : w = 0 := by
  ext i
  have hsum : ∑ k : m, w k ^ 2 = 0 := by
    simpa [dotProduct, sq] using hw
  have hsq : w i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (w k)).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

private theorem mulVec_dotProduct_eq_dotProduct_transpose_mulVec {m p : Type*}
    [Fintype m] [Fintype p] (M : Matrix m p ℝ) (w : p → ℝ) (z : m → ℝ) :
    (M.mulVec w) ⬝ᵥ z = w ⬝ᵥ (Mᵀ.mulVec z) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Orthogonal projection uniqueness: if `Θ₁` and `Θ₂` span the same column space and `A₁`, `A₂`
solve their respective normal equations for the same target `Xdot`, then `Θ₁ * A₁ = Θ₂ * A₂`. -/
theorem mul_eq_of_isNormalEquationSol {m p₁ p₂ r : Type*}
    [Fintype m] [Fintype p₁] [Fintype p₂]
    {Θ₁ : Matrix m p₁ ℝ} {Θ₂ : Matrix m p₂ ℝ} {Xdot : Matrix m r ℝ}
    {A₁ : Matrix p₁ r ℝ} {A₂ : Matrix p₂ r ℝ}
    (hcol : LinearMap.range Θ₁.mulVecLin = LinearMap.range Θ₂.mulVecLin)
    (hA₁ : IsNormalEquationSol Θ₁ Xdot A₁) (hA₂ : IsNormalEquationSol Θ₂ Xdot A₂) :
    Θ₁ * A₁ = Θ₂ * A₂ := by
  ext i j
  let y₁ : m → ℝ := (Θ₁ * A₁).col j
  let y₂ : m → ℝ := (Θ₂ * A₂).col j
  have hy₁_mem : y₁ ∈ LinearMap.range Θ₁.mulVecLin := by
    refine ⟨A₁.col j, ?_⟩
    ext k
    simp [y₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hy₂_mem : y₂ ∈ LinearMap.range Θ₁.mulVecLin := by
    rw [hcol]
    refine ⟨A₂.col j, ?_⟩
    ext k
    simp [y₂, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  obtain ⟨v, hv⟩ := Submodule.sub_mem _ hy₁_mem hy₂_mem
  have hv' : Θ₁.mulVec v = y₁ - y₂ := hv
  have horth₁ : ∀ w : p₁ → ℝ, (Θ₁.mulVec w) ⬝ᵥ (Xdot.col j - y₁) = 0 := by
    intro w
    have h0 : (Θ₁ᵀ * (Xdot - Θ₁ * A₁)).col j = 0 := by
      ext k
      exact congrFun (congrFun hA₁ k) j
    have hcol_eq : (Θ₁ᵀ * (Xdot - Θ₁ * A₁)).col j = Θ₁ᵀ.mulVec (Xdot.col j - y₁) := by
      ext k
      simp [y₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hcol_eq] at h0
    rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec, h0, dotProduct_zero]
  have horth₂ : ∀ w : p₁ → ℝ, (Θ₁.mulVec w) ⬝ᵥ (Xdot.col j - y₂) = 0 := by
    intro w
    have hw_mem : Θ₁.mulVec w ∈ LinearMap.range Θ₂.mulVecLin := by
      rw [← hcol]
      exact ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hw_mem
    have h0 : (Θ₂ᵀ * (Xdot - Θ₂ * A₂)).col j = 0 := by
      ext k
      exact congrFun (congrFun hA₂ k) j
    have hcol_eq : (Θ₂ᵀ * (Xdot - Θ₂ * A₂)).col j = Θ₂ᵀ.mulVec (Xdot.col j - y₂) := by
      ext k
      simp [y₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hcol_eq] at h0
    have hu' : Θ₂.mulVec u = Θ₁.mulVec w := by
      simpa [Matrix.mulVecLin_apply] using hu
    rw [← hu', mulVec_dotProduct_eq_dotProduct_transpose_mulVec, h0, dotProduct_zero]
  have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
    calc
      (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = (Θ₁.mulVec v) ⬝ᵥ ((Xdot.col j - y₂) - (Xdot.col j - y₁)) := by
        rw [hv']
        congr 1
        ext k
        simp
      _ = (Θ₁.mulVec v) ⬝ᵥ (Xdot.col j - y₂) - (Θ₁.mulVec v) ⬝ᵥ (Xdot.col j - y₁) :=
        dotProduct_sub _ _ _
      _ = 0 - 0 := by rw [horth₂ v, horth₁ v]
      _ = 0 := sub_self 0
  have hdiff0 := congrFun (dotProduct_self_eq_zero_real hdot) i
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, y₁, y₂, Matrix.col_apply] at hdiff0
  exact hdiff0

/-- **Sampled inferred equation equivalence** (`3paper.tex:241-244`): least-squares solutions
`A_ν` and `A_Φ` produce identical sample predictions $\Theta_\nu \mathbf{A}_\nu =
\Theta_{\bm{\Phi}} \mathbf{A}_{\bm{\Phi}}$. -/
theorem sampled_inferred_equation_eq {T d z n r : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) (hj₀ : ∃ j₀ : Fin n, ΔΦ j₀ ≠ 0)
    (s : Fin (T - 1) → ℝ) (k : ℕ) (hg : IsAlgIndepUpToDegree g k)
    {Xdot : Matrix (Fin T) (Fin r) ℝ}
    {AΦ : Matrix (MultiParamMonom z n k) (Fin r) ℝ}
    {Aν : Matrix (SingleParamMonom z k) (Fin r) ℝ}
    (hAΦ : IsNormalEquationSol (multiParamFeatureMatrix g X Φ₁ ΔΦ s k) Xdot AΦ)
    (hAν : IsNormalEquationSol (singleParamFeatureMatrix g X ν₁ Δν s k) Xdot Aν) :
    singleParamFeatureMatrix g X ν₁ Δν s k * Aν =
      multiParamFeatureMatrix g X Φ₁ ΔΦ s k * AΦ := by
  have hcol :=
    (equivalence_theorem_basis_functions (ν₁ := ν₁) g X Φ₁ ΔΦ hΔν hj₀ s k hg).2.1
  exact mul_eq_of_isNormalEquationSol hcol.symm hAν hAΦ

/-- Row vector $\Psi_{\bm{\Phi}}(\bm{x}, \bm{\Phi})$ of multi-parameter monomial basis functions
at state `x` and parameters `Φ` (`3paper.tex:245`). -/
noncomputable def multiParamBasisRow {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (Φ : Fin n → ℝ) : MultiParamMonom z n k → ℝ :=
  fun α => multiParamBasisFn g α x Φ

theorem multiParamBasisRow_def {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (Φ : Fin n → ℝ) :
    multiParamBasisRow (k := k) g x Φ = fun α => multiParamBasisFn g α x Φ := by
  unfold multiParamBasisRow
  rfl

@[simp]
theorem multiParamBasisRow_apply {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (Φ : Fin n → ℝ) (α : MultiParamMonom z n k) :
    multiParamBasisRow (k := k) g x Φ α = multiParamBasisFn g α x Φ :=
  congrFun (multiParamBasisRow_def (k := k) g x Φ) α

/-- Row vector $\Psi_\nu(\bm{x}, \nu)$ of single-driving-variable monomial basis functions at
state `x` and driving coordinate `ν` (`3paper.tex:245`). -/
noncomputable def singleParamBasisRow {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (ν : ℝ) : SingleParamMonom z k → ℝ :=
  fun β => singleParamBasisFn g β x ν

theorem singleParamBasisRow_def {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (ν : ℝ) :
    singleParamBasisRow (k := k) g x ν = fun β => singleParamBasisFn g β x ν := by
  unfold singleParamBasisRow
  rfl

@[simp]
theorem singleParamBasisRow_apply {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (ν : ℝ) (β : SingleParamMonom z k) :
    singleParamBasisRow (k := k) g x ν β = singleParamBasisFn g β x ν :=
  congrFun (singleParamBasisRow_def (k := k) g x ν) β

/-- **Governing functional equation equivalence** (`3paper.tex:243-244`): when `Θ_ν` has full
column rank (`Function.Injective Θ_ν.mulVec`), the least-squares coefficient matrices satisfy
$\mathbf{A}_\nu = M^\top \mathbf{A}_{\bm{\Phi}}$ and the inferred governing equations agree
identically for every state $\bm{x} \in \mathbb{R}^d$ and step coordinate $S \in \mathbb{R}$:
$\Psi_\nu(\bm{x}, \nu_1 + S\Delta\nu) \, \mathbf{A}_\nu =
\Psi_{\bm{\Phi}}(\bm{x}, \bm{\Phi}_1 + S\Delta\bm{\Phi}) \, \mathbf{A}_{\bm{\Phi}}$. -/
theorem governing_equation_equiv {T d z n r : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) (hj₀ : ∃ j₀ : Fin n, ΔΦ j₀ ≠ 0)
    (s : Fin (T - 1) → ℝ) (k : ℕ) (hg : IsAlgIndepUpToDegree g k)
    (hfull : Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec)
    {Xdot : Matrix (Fin T) (Fin r) ℝ}
    {AΦ : Matrix (MultiParamMonom z n k) (Fin r) ℝ}
    {Aν : Matrix (SingleParamMonom z k) (Fin r) ℝ}
    (hAΦ : IsNormalEquationSol (multiParamFeatureMatrix g X Φ₁ ΔΦ s k) Xdot AΦ)
    (hAν : IsNormalEquationSol (singleParamFeatureMatrix g X ν₁ Δν s k) Xdot Aν) :
    Aν = (forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν)ᵀ * AΦ ∧
      ∀ (x : Fin d → ℝ) (S : ℝ),
        singleParamBasisRow (k := k) g x (ν₁ + S * Δν) ᵥ* Aν =
          multiParamBasisRow (k := k) g x (fun j => Φ₁ j + S * ΔΦ j) ᵥ* AΦ := by
  have hsamp := sampled_inferred_equation_eq g X Φ₁ ΔΦ hΔν hj₀ s k hg hAΦ hAν
  rw [multiParamFeatureMatrix_eq_mul_transpose g X Φ₁ ΔΦ hΔν s k, Matrix.mul_assoc] at hsamp
  have hcoeff : Aν = (forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν)ᵀ * AΦ := by
    ext β q
    have hcol_eq :
        (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec (Aν.col q) =
          (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec
            (((forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν)ᵀ * AΦ).col q) := by
      ext m
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hsamp m) q
    exact congrFun (hfull hcol_eq) β
  refine ⟨hcoeff, fun x S => ?_⟩
  ext q
  rw [hcoeff]
  simp only [Matrix.vecMul, dotProduct, singleParamBasisRow_apply, multiParamBasisRow_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hbasis :
      ∀ α : MultiParamMonom z n k,
        multiParamBasisFn g α x (fun j => Φ₁ j + S * ΔΦ j) =
          ∑ β : SingleParamMonom z k,
            forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν α β *
              singleParamBasisFn g β x (ν₁ + S * Δν) := by
    intro α
    simpa [multiParamTrajFn_apply, singleParamTrajFn_apply] using
      multiParamTrajFn_eq_sum_singleParamTrajFn (ν₁ := ν₁) g Φ₁ ΔΦ hΔν α (x, S)
  simp_rw [hbasis, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun α _ => by ring

/-! ### Regularized least-squares estimation and pseudo-inverse -/

/-- Ridge-regularized Gram matrix $\Theta^\top \Theta + \alpha \mathbf{I}$ (`3paper.tex:250`). -/
noncomputable def ridgeRegMatrix {m p : Type*} [Fintype m] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) : Matrix p p ℝ :=
  Θᵀ * Θ + α • (1 : Matrix p p ℝ)

theorem ridgeRegMatrix_def {m p : Type*} [Fintype m] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) :
    ridgeRegMatrix Θ α = Θᵀ * Θ + α • (1 : Matrix p p ℝ) := by
  unfold ridgeRegMatrix
  rfl

/-- Pseudo-inverse regularized least-squares estimator
$\mathbf{A} = (\Theta^\top \Theta + \alpha \mathbf{I})^\dagger \Theta^\top \dot{\mathbf{X}}$
(`3paper.tex:252`). -/
noncomputable def ridgePinvEst {m p r : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) (Xdot : Matrix m r ℝ) : Matrix p r ℝ :=
  (ridgeRegMatrix Θ α).pinv * Θᵀ * Xdot

theorem ridgePinvEst_def {m p r : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) (Xdot : Matrix m r ℝ) :
    ridgePinvEst Θ α Xdot = (ridgeRegMatrix Θ α).pinv * Θᵀ * Xdot := by
  unfold ridgePinvEst
  rfl

/-- `ridgeRegMatrix Θ α` is symmetric for every real matrix `Θ` and scalar `α`. -/
theorem ridgeRegMatrix_isSymm {m p : Type*} [Fintype m] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) :
    (ridgeRegMatrix Θ α).IsSymm := by
  ext i j
  simp [ridgeRegMatrix_def, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- `ridgeRegMatrix Θ α` has injective column action whenever `α > 0`, or `α ≥ 0` and `Θ.mulVec`
is injective. -/
theorem ridgeRegMatrix_mulVec_injective {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hreg : 0 < α ∨ Function.Injective Θ.mulVec) :
    Function.Injective (ridgeRegMatrix Θ α).mulVec := by
  change Function.Injective (ridgeRegMatrix Θ α).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv0 : (ridgeRegMatrix Θ α).mulVec v = 0 := by
    simpa [Matrix.mulVecLin_apply] using hv
  have hdot : v ⬝ᵥ (ridgeRegMatrix Θ α).mulVec v = 0 := by
    rw [hv0, dotProduct_zero]
  have hexpand :
      v ⬝ᵥ (ridgeRegMatrix Θ α).mulVec v =
        (Θ.mulVec v) ⬝ᵥ (Θ.mulVec v) + α * (v ⬝ᵥ v) := by
    simp only [ridgeRegMatrix_def, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hexpand] at hdot
  have h1 : 0 ≤ (Θ.mulVec v) ⬝ᵥ (Θ.mulVec v) := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ => sq_nonneg (Θ.mulVec v i)
  have h2 : 0 ≤ v ⬝ᵥ v := by
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hα2 : 0 ≤ α * (v ⬝ᵥ v) := mul_nonneg hα h2
  have hterm1 : (Θ.mulVec v) ⬝ᵥ (Θ.mulVec v) = 0 := by linarith
  have hterm2 : α * (v ⬝ᵥ v) = 0 := by linarith
  rcases hreg with hpos | hinj
  · have hvsq : v ⬝ᵥ v = 0 := (mul_eq_zero.mp hterm2).resolve_left (ne_of_gt hpos)
    exact dotProduct_self_eq_zero_real hvsq
  · exact hinj (by
      rw [dotProduct_self_eq_zero_real hterm1]
      simp)

/-- When `ridgeRegMatrix Θ α` has injective column action, it is invertible (`IsUnit`) and its
Moore--Penrose pseudo-inverse equals its exact matrix inverse (`3paper.tex:250-252`). -/
theorem ridgeRegMatrix_isUnit_and_pinv_eq_inv {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hreg : 0 < α ∨ Function.Injective Θ.mulVec) :
    IsUnit (ridgeRegMatrix Θ α) ∧ (ridgeRegMatrix Θ α).pinv = (ridgeRegMatrix Θ α)⁻¹ := by
  have hunit : IsUnit (ridgeRegMatrix Θ α) :=
    (Matrix.mulVec_injective_iff_isUnit).mp (ridgeRegMatrix_mulVec_injective Θ hα hreg)
  refine ⟨hunit, ?_⟩
  exact (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr
    (Matrix.IsUnit.isMoorePenroseInverse_inv hunit)

/-- Exact agreement between the inverse form `(Θᵀ Θ + α I)⁻¹ Θᵀ Ẋ` (`3paper.tex:250`) and the
pseudo-inverse form `(Θᵀ Θ + α I)† Θᵀ Ẋ` (`3paper.tex:252`). -/
theorem ridgePinvEst_eq_inv_mul {m p r : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hreg : 0 < α ∨ Function.Injective Θ.mulVec) (Xdot : Matrix m r ℝ) :
    ridgePinvEst Θ α Xdot = (ridgeRegMatrix Θ α)⁻¹ * Θᵀ * Xdot := by
  rw [ridgePinvEst_def, (ridgeRegMatrix_isUnit_and_pinv_eq_inv Θ hα hreg).2]

/-- At `α = 0` with injective `Θ.mulVec`, `ridgePinvEst Θ 0 Xdot` solves the ordinary
least-squares normal equations `Θᵀ (Ẋ - Θ A) = 0` (`3paper.tex:239, 250`). -/
theorem ridgePinvEst_isNormalEquationSol {m p r : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) (hfull : Function.Injective Θ.mulVec) (Xdot : Matrix m r ℝ) :
    IsNormalEquationSol Θ Xdot (ridgePinvEst Θ 0 Xdot) := by
  rw [isNormalEquationSol_iff, ridgePinvEst_eq_inv_mul Θ le_rfl (Or.inr hfull) Xdot]
  have hunit := (ridgeRegMatrix_isUnit_and_pinv_eq_inv Θ le_rfl (Or.inr hfull)).1
  have hdet : IsUnit (ridgeRegMatrix Θ 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hgram : Θᵀ * Θ = ridgeRegMatrix Θ 0 := by
    simp [ridgeRegMatrix_def]
  calc
    Θᵀ * (Xdot - Θ * ((ridgeRegMatrix Θ 0)⁻¹ * Θᵀ * Xdot))
        = Θᵀ * Xdot - (Θᵀ * Θ) * (ridgeRegMatrix Θ 0)⁻¹ * Θᵀ * Xdot := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = Θᵀ * Xdot - (ridgeRegMatrix Θ 0 * (ridgeRegMatrix Θ 0)⁻¹) * Θᵀ * Xdot := by
            rw [hgram]
    _ = Θᵀ * Xdot - (1 : Matrix p p ℝ) * Θᵀ * Xdot := by
            rw [Matrix.mul_nonsing_inv _ hdet]
    _ = 0 := by simp

/-! ### Grid search, normalized pseudo-inverse error $\varepsilon$, and $\varepsilon$AIC -/

/-- Candidate initial values `ν₁ ∈ {0, ±1, ±5, ±10, ±15, ±20}` (`M = 11`, `3paper.tex:255`). -/
def gridInitCandidates : Fin 11 → ℝ :=
  ![0, 1, -1, 5, -5, 10, -10, 15, -15, 20, -20]

/-- Candidate step sizes `Δν ∈ {1e-5, 5e-5, ..., 1, 5}` (`N = 12`, `3paper.tex:255`). -/
noncomputable def gridStepCandidates : Fin 12 → ℝ :=
  ![1e-5, 5e-5, 1e-4, 5e-4, 1e-3, 5e-3, 1e-2, 5e-2, 1e-1, 5e-1, 1, 5]

/-- Every candidate step size `Δν` in `gridStepCandidates` is strictly positive (`Δν > 0`). -/
theorem gridStepCandidates_pos (j : Fin 12) : 0 < gridStepCandidates j := by
  fin_cases j <;> simp [gridStepCandidates] <;> norm_num

/-- Normalized pseudo-inverse numerical error
`ε = ‖(Θᵀ Θ + α I)(Θᵀ Θ + α I)† - I‖_F^2 / N^2` (`3paper.tex:265`), where `N = Fintype.card p`. -/
noncomputable def pinvNormalizedError {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) : ℝ :=
  let G := ridgeRegMatrix Θ α
  ‖G * G.pinv - 1‖ ^ 2 / ((Fintype.card p : ℝ) ^ 2)

/-- The normalized pseudo-inverse error `ε` is always non-negative (`ε ≥ 0`). -/
theorem pinvNormalizedError_nonneg {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) (α : ℝ) :
    0 ≤ pinvNormalizedError Θ α := by
  unfold pinvNormalizedError
  positivity

/-- Under exact arithmetic, `pinvNormalizedError Θ α = 0` whenever `ridgeRegMatrix Θ α` has
injective column action. -/
theorem pinvNormalizedError_eq_zero_of_mulVec_injective {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (Θ : Matrix m p ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hreg : 0 < α ∨ Function.Injective Θ.mulVec) :
    pinvNormalizedError Θ α = 0 := by
  obtain ⟨hunit, hpinv⟩ := ridgeRegMatrix_isUnit_and_pinv_eq_inv Θ hα hreg
  have hdet : IsUnit (ridgeRegMatrix Θ α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  unfold pinvNormalizedError
  dsimp only
  rw [hpinv, Matrix.mul_nonsing_inv _ hdet, sub_self]
  simp

/-- Classical Akaike's information criterion $\mathrm{AIC} = n \log(\mathrm{MSE}) + 2p$
(`3paper.tex:255`). -/
noncomputable def aicCriterion (n p : ℕ) (mse : ℝ) : ℝ :=
  (n : ℝ) * Real.log mse + 2 * (p : ℝ)

theorem aicCriterion_def (n p : ℕ) (mse : ℝ) :
    aicCriterion n p mse = (n : ℝ) * Real.log mse + 2 * (p : ℝ) := by
  unfold aicCriterion
  rfl

/-- Numerical error adjusted Akaike's information criterion $\varepsilon\mathrm{AIC}$
(`3paper.tex:257-262`):
`ε * n * log(MSE) + 2p` when `log(MSE) ≥ 0`, and `(1 / ε) * n * log(MSE) + 2p`
when `log(MSE) < 0`. -/
noncomputable def epsAicCriterion (eps : ℝ) (n p : ℕ) (mse : ℝ) : ℝ :=
  if 0 ≤ Real.log mse then
    eps * (n : ℝ) * Real.log mse + 2 * (p : ℝ)
  else
    (1 / eps) * (n : ℝ) * Real.log mse + 2 * (p : ℝ)

/-- At unit numerical error `ε = 1`, `εAIC` coincides with standard `AIC`. -/
theorem epsAicCriterion_one (n p : ℕ) (mse : ℝ) :
    epsAicCriterion 1 n p mse = aicCriterion n p mse := by
  unfold epsAicCriterion aicCriterion
  split_ifs <;> ring

/-- When `log(MSE) ≥ 0`, `εAIC` is monotone non-decreasing in `ε`. -/
theorem epsAicCriterion_mono_of_log_nonneg {n p : ℕ} {mse ε₁ ε₂ : ℝ}
    (hlog : 0 ≤ Real.log mse) (hε : ε₁ ≤ ε₂) :
    epsAicCriterion ε₁ n p mse ≤ epsAicCriterion ε₂ n p mse := by
  simp only [epsAicCriterion, hlog, ↓reduceIte]
  have hprod : 0 ≤ (n : ℝ) * Real.log mse := mul_nonneg (Nat.cast_nonneg n) hlog
  nlinarith

/-- When `log(MSE) < 0` and `n > 0`, `εAIC` is strictly increasing in `ε > 0`, penalizing larger
pseudo-inverse numerical error `ε`. -/
theorem epsAicCriterion_strictMono_of_log_neg {n p : ℕ} {mse ε₁ ε₂ : ℝ}
    (hlog : Real.log mse < 0) (hn : 0 < n) (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂) :
    epsAicCriterion ε₁ n p mse < epsAicCriterion ε₂ n p mse := by
  have hnot : ¬ (0 ≤ Real.log mse) := not_le.mpr hlog
  simp only [epsAicCriterion, hnot, ↓reduceIte]
  have hε₂ : 0 < ε₂ := lt_trans hε₁ hε
  have hinv : 1 / ε₂ < 1 / ε₁ := one_div_lt_one_div_of_lt hε₁ hε
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hneg : (n : ℝ) * Real.log mse < 0 := mul_neg_of_pos_of_neg hnpos hlog
  have hmul : (1 / ε₁) * ((n : ℝ) * Real.log mse) < (1 / ε₂) * ((n : ℝ) * Real.log mse) :=
    mul_lt_mul_of_neg_right hinv hneg
  linarith

/-! ### Performance measures: sMAPE and NED -/

/-- Symmetric mean absolute percentage error
$\mathrm{sMAPE} = \frac{1}{m} \sum_{i=1}^m \frac{|I_i - R_i|}{|I_i| + |R_i|}$ (`3paper.tex:274`). -/
noncomputable def smape {ι : Type*} [Fintype ι] (I R : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |I i - R i| / (|I i| + |R i|)

/-- `sMAPE` is always non-negative (`0 ≤ sMAPE`). -/
theorem smape_nonneg {ι : Type*} [Fintype ι] (I R : ι → ℝ) :
    0 ≤ smape I R := by
  unfold smape
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  positivity

/-- `sMAPE` is bounded above by `1` (`sMAPE ≤ 1`, `3paper.tex:276`). -/
theorem smape_le_one {ι : Type*} [Fintype ι] (I R : ι → ℝ) :
    smape I R ≤ 1 := by
  unfold smape
  by_cases hemp : IsEmpty ι
  · simp
  · have : Nonempty ι := not_isEmpty_iff.mp hemp
    have hterm : ∀ i : ι, |I i - R i| / (|I i| + |R i|) ≤ 1 := by
      intro i
      have hden : 0 ≤ |I i| + |R i| := by positivity
      have hnum : |I i - R i| ≤ |I i| + |R i| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (I i) (-R i)
      exact div_le_one_of_le₀ hnum hden
    have hsum : ∑ i : ι, |I i - R i| / (|I i| + |R i|) ≤ (Fintype.card ι : ℝ) := by
      calc
        ∑ i : ι, |I i - R i| / (|I i| + |R i|) ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = (Fintype.card ι : ℝ) := by simp
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, |I i - R i| / (|I i| + |R i|)
          ≤ (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hcard)

/-- `sMAPE` vanishes identically when inferred coefficients match true coefficients (`I = R`). -/
@[simp]
theorem smape_self {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    smape R R = 0 := by
  simp [smape]

/-- Normalized Euclidean distance
$\mathrm{NED} = \frac{\sqrt{\sum_{i=1}^d \sum_{t} (x_i(t) - \hat{x}_i(t))^2}}
{\sqrt{\sum_{i=1}^d \sum_{t} (x_i^2(t) + \hat{x}_i^2(t))}}$
(`3paper.tex:280`). -/
noncomputable def ned {ι τ : Type*} [Fintype ι] [Fintype τ] (x xhat : ι → τ → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ t : τ, (x i t - xhat i t) ^ 2) /
    Real.sqrt (∑ i : ι, ∑ t : τ, (x i t ^ 2 + xhat i t ^ 2))

/-- `NED` is always non-negative (`0 ≤ NED`). -/
theorem ned_nonneg {ι τ : Type*} [Fintype ι] [Fintype τ] (x xhat : ι → τ → ℝ) :
    0 ≤ ned x xhat := by
  unfold ned
  positivity

/-- `NED` vanishes identically when the predicted trajectory matches the true trajectory. -/
@[simp]
theorem ned_self {ι τ : Type*} [Fintype ι] [Fintype τ] (x : ι → τ → ℝ) :
    ned x x = 0 := by
  simp [ned]

/-- `NED` is bounded above by `√2` for all trajectories (`0 ≤ NED ≤ √2`). -/
theorem ned_le_sqrt_two {ι τ : Type*} [Fintype ι] [Fintype τ] (x xhat : ι → τ → ℝ) :
    ned x xhat ≤ Real.sqrt 2 := by
  unfold ned
  have hden_nonneg : 0 ≤ Real.sqrt (∑ i : ι, ∑ t : τ, (x i t ^ 2 + xhat i t ^ 2)) :=
    Real.sqrt_nonneg _
  have hnum_le :
      Real.sqrt (∑ i : ι, ∑ t : τ, (x i t - xhat i t) ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∑ i : ι, ∑ t : τ, (x i t ^ 2 + xhat i t ^ 2)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    nlinarith [sq_nonneg (x i t + xhat i t)]
  exact div_le_of_le_mul₀ hden_nonneg (Real.sqrt_nonneg 2) hnum_le

/-- When predicted and true trajectories have non-negative pointwise product
(`x i t * xhat i t ≥ 0`), `NED ≤ 1`. -/
theorem ned_le_one_of_nonneg_prod {ι τ : Type*} [Fintype ι] [Fintype τ] (x xhat : ι → τ → ℝ)
    (hprod : ∀ (i : ι) (t : τ), 0 ≤ x i t * xhat i t) :
    ned x xhat ≤ 1 := by
  unfold ned
  have hden_nonneg : 0 ≤ Real.sqrt (∑ i : ι, ∑ t : τ, (x i t ^ 2 + xhat i t ^ 2)) :=
    Real.sqrt_nonneg _
  have hnum_le :
      Real.sqrt (∑ i : ι, ∑ t : τ, (x i t - xhat i t) ^ 2) ≤
        Real.sqrt (∑ i : ι, ∑ t : τ, (x i t ^ 2 + xhat i t ^ 2)) := by
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
    have hpt := hprod i t
    nlinarith
  exact div_le_one_of_le₀ hnum_le hden_nonneg

/-! ### Joint non-vacuity instantiation on cusp bifurcation -/

/-- Joint non-vacuity witness on a non-degenerate 2-parameter cusp-bifurcation setup (`d = 1`,
`z = 1`, `n = 2`, `k = 1`, `T = 4`, `g 0 x = x 0`, `Φ₁ = ![1, 4]`, `ΔΦ = ![0.5, -0.25]`,
`ν₁ = 0`, `Δν = 1`, `s = ![1, 1, 1]`, `X = ![![0], ![1], ![0], ![2]]`): all standing hypotheses of
`equivalence_theorem_basis_functions` and `governing_equation_equiv`—including binary step signs,
nonzero driving and forcing increments, algebraic independence, and injective column action of
$\Theta_\nu$—hold simultaneously. -/
theorem joint_nonvacuity_cusp_inference :
    let d := 1
    let z := 1
    let n := 2
    let k := 1
    let T := 4
    let g : Fin z → (Fin d → ℝ) → ℝ := fun _ x => x 0
    let X : Fin T → Fin d → ℝ := ![ ![0], ![1], ![0], ![2] ]
    let s : Fin (T - 1) → ℝ := ![1, 1, 1]
    let Φ₁ : Fin n → ℝ := ![1, 4]
    let ΔΦ : Fin n → ℝ := ![0.5, -0.25]
    let ν₁ : ℝ := 0
    let Δν : ℝ := 1
    IsBinarySignSequence s ∧
      Δν ≠ 0 ∧
      (∃ j₀ : Fin n, ΔΦ j₀ ≠ 0) ∧
      IsAlgIndepUpToDegree g k ∧
      Module.finrank ℝ
        ↥(Submodule.span ℝ (Set.range (multiParamTrajFn (k := k) g Φ₁ ΔΦ))) = 3 ∧
      Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec ∧
      Module.finrank ℝ
        (LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin) = 3 := by
  dsimp only
  let g : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x => x 0
  let X : Fin 4 → Fin 1 → ℝ := ![ ![0], ![1], ![0], ![2] ]
  let s : Fin (4 - 1) → ℝ := ![1, 1, 1]
  let Φ₁ : Fin 2 → ℝ := ![1, 4]
  let ΔΦ : Fin 2 → ℝ := ![0.5, -0.25]
  let ν₁ : ℝ := 0
  let Δν : ℝ := 1
  have hs : IsBinarySignSequence s := by
    rw [isBinarySignSequence_iff]
    rintro ⟨_ | _ | _ | i, hi⟩ <;> simp [s]
  have hΔν : (1 : ℝ) ≠ 0 := one_ne_zero
  have hj₀ : ∃ j₀ : Fin 2, ΔΦ j₀ ≠ 0 := ⟨0, by simp [ΔΦ]; norm_num⟩
  have hg : IsAlgIndepUpToDegree g 1 := by
    rw [isAlgIndepUpToDegree_iff]
    intro p₁ p₂ hp
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    by_cases hα : α.degree ≤ 1
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hα
      have heval_form : ∀ (q : MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1) (t : ℝ),
          MvPolynomial.eval (fun _ : Fin 1 => t) q.1 =
            q.1.coeff 0 + q.1.coeff (Finsupp.single 0 1) * t := by
        intro q t
        rw [q.1.as_sum, map_sum]
        have hsub : q.1.support ⊆ {0, Finsupp.single 0 1} := by
          intro β hβ
          have hqdeg : q.1.totalDegree ≤ 1 :=
            (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 q.1).mp q.2
          have hβdeg : β.degree ≤ 1 := (MvPolynomial.le_totalDegree hβ).trans hqdeg
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hβdeg
          simp only [Finset.mem_insert, Finset.mem_singleton]
          interval_cases h0 : β 0
          · left
            refine Finsupp.ext fun i => ?_
            fin_cases i
            exact h0
          · right
            refine Finsupp.ext fun i => ?_
            fin_cases i
            simp [h0]
        rw [Finset.sum_subset hsub (fun β _ hnot => by
          simp [MvPolynomial.notMem_support_iff.mp hnot])]
        rw [Finset.sum_pair (by
          intro h01
          have := DFunLike.congr_fun h01 0
          simp at this)]
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      have hp0 : MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) p₁.1 =
          MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) p₂.1 := by
        simpa [g] using congrFun hp ![0]
      have hp1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p₁.1 =
          MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p₂.1 := by
        simpa [g] using congrFun hp ![1]
      rw [heval_form p₁ 0, heval_form p₂ 0] at hp0
      rw [heval_form p₁ 1, heval_form p₂ 1] at hp1
      interval_cases h0 : α 0
      · have hα0 : α = 0 := by
          refine Finsupp.ext fun i => ?_
          fin_cases i
          exact h0
        subst hα0
        linarith
      · have hα1 : α = Finsupp.single 0 1 := by
          refine Finsupp.ext fun i => ?_
          fin_cases i
          simp [h0]
        subst hα1
        linarith
    · rw [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree p₁.2 (Nat.not_le.mp hα),
        MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree p₂.2 (Nat.not_le.mp hα)]
  let β0 : SingleParamMonom 1 1 := ⟨0, by simp⟩
  let βx : SingleParamMonom 1 1 := ⟨Finsupp.single 0 1, by simp [Finsupp.degree_single]⟩
  let βν : SingleParamMonom 1 1 := ⟨Finsupp.single 1 1, by simp [Finsupp.degree_single]⟩
  have hcum0 : cumSignSum s 0 = 0 := by simp [cumSignSum_def]
  have hcum1 : cumSignSum s 1 = 1 := by simp [cumSignSum_def, s]
  have hcum2 : cumSignSum s 2 = 2 := by
    rw [show (2 : Fin 4) = ⟨1 + 1, by omega⟩ from rfl, cumSignSum_succ s 1 (by omega)]
    change cumSignSum s 1 + s ⟨1, by omega⟩ = 2
    rw [hcum1]
    simp [s]
    norm_num
  have hcum3 : cumSignSum s 3 = 3 := by
    rw [show (3 : Fin 4) = ⟨2 + 1, by omega⟩ from rfl, cumSignSum_succ s 2 (by omega)]
    change cumSignSum s 2 + s ⟨2, by omega⟩ = 3
    rw [hcum2]
    simp [s]
    norm_num
  have hβ_decomp : ∀ (f : SingleParamMonom 1 1 → ℝ),
      ∑ β : SingleParamMonom 1 1, f β = f β0 + f βx + f βν := by
    intro f
    have huniv : (Finset.univ : Finset (SingleParamMonom 1 1)) = {β0, βx, βν} := by
      ext β
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hdeg := β.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one] at hdeg
      have h0le : β.1 0 ≤ 1 := by omega
      have h1le : β.1 (Fin.succ 0) ≤ 1 := by omega
      interval_cases h0 : β.1 0 <;> interval_cases h1 : β.1 (Fin.succ 0)
      · left
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · exact h0
        · exact h1
      · right; right
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · simpa [βν] using h0
        · simpa [βν] using h1
      · right; left
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · simpa [βx] using h0
        · simpa [βx] using h1
      · omega
    rw [huniv]
    have h0x : β0 ≠ βx := by
      intro h
      have := DFunLike.congr_fun (congrArg Subtype.val h) 0
      simp [β0, βx] at this
    have h0ν : β0 ≠ βν := by
      intro h
      have := DFunLike.congr_fun (congrArg Subtype.val h) 1
      simp [β0, βν] at this
    have hxν : βx ≠ βν := by
      intro h
      have := DFunLike.congr_fun (congrArg Subtype.val h) 0
      simp [βx, βν] at this
    rw [Finset.sum_insert (by simp [h0x, h0ν]), Finset.sum_insert (by simp [hxν]),
      Finset.sum_singleton]
    ring
  have hfull : Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVec := by
    change Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVec v = 0 := by
      simpa [Matrix.mulVecLin_apply] using hv
    have hr0 := congrFun hv0 0
    have hr1 := congrFun hv0 1
    have hr2 := congrFun hv0 2
    have hr3 := congrFun hv0 3
    simp only [Matrix.mulVec, dotProduct, singleParamFeatureMatrix_apply,
      singleParamBasisFn_apply, auxDrivingTrajectory_def, Pi.zero_apply] at hr0 hr1 hr2 hr3
    rw [hβ_decomp] at hr0 hr1 hr2 hr3
    simp only [β0, βx, βν, MvPolynomial.eval_monomial, Finsupp.prod_zero_index,
      Finsupp.prod_single_index, pow_zero, hcum0, hcum1, hcum2, hcum3, g, X, ν₁, Δν]
      at hr0 hr1 hr2 hr3
    change 1 * 1 * v β0 + 1 * 0 ^ 1 * v βx + 1 * (0 + 0 * 1) ^ 1 * v βν = 0 at hr0
    change 1 * 1 * v β0 + 1 * 1 ^ 1 * v βx + 1 * (0 + 1 * 1) ^ 1 * v βν = 0 at hr1
    change 1 * 1 * v β0 + 1 * 0 ^ 1 * v βx + 1 * (0 + 2 * 1) ^ 1 * v βν = 0 at hr2
    change 1 * 1 * v β0 + 1 * 2 ^ 1 * v βx + 1 * (0 + 3 * 1) ^ 1 * v βν = 0 at hr3
    ext β
    have hdeg := β.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one] at hdeg
    have h0le : β.1 0 ≤ 1 := by omega
    have h1le : β.1 (Fin.succ 0) ≤ 1 := by omega
    interval_cases h0 : β.1 0 <;> interval_cases h1 : β.1 (Fin.succ 0)
    · have hβeq : β = β0 := by
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · exact h0
        · exact h1
      subst hβeq
      simp only [Pi.zero_apply]
      linarith
    · have hβeq : β = βν := by
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · simpa [βν] using h0
        · simpa [βν] using h1
      subst hβeq
      simp only [Pi.zero_apply]
      linarith
    · have hβeq : β = βx := by
        apply Subtype.ext
        refine Finsupp.ext fun i => ?_
        fin_cases i
        · simpa [βx] using h0
        · simpa [βx] using h1
      subst hβeq
      simp only [Pi.zero_apply]
      linarith
    · omega
  have hequiv := equivalence_theorem_basis_functions (ν₁ := ν₁) g X Φ₁ ΔΦ hΔν hj₀ s 1 hg
  have hchoose : (1 + 1 + 1).choose 1 = 3 := by decide
  have hspanΦ := hequiv.2.2.1.2
  have hdim := hequiv.2.2.2 hfull
  rw [hchoose] at hspanΦ hdim
  exact ⟨hs, hΔν, hj₀, hg, hspanΦ, hfull, hdim⟩

end Papers.arxiv_2605_13878
