module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2609_31086.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimization Preliminaries: Constrained NLP, KKT, LICQ, and SOSC

Optimization bridge module for Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Constrained NLP / KKT / LICQ / SOSC**: `toNLP`, `feasibleSet`, `activeSet`, `lagrangian`,
  `lagrangianHessian`, `IsKKT`, `HasLICQ`, `HasStrictComplementarity`, `criticalCone`, `HasSOSC`,
  `exists_isKKT_of_isLocalMinOn_hasLICQ`, `existsUnique_isKKT_of_isLocalMinOn_hasLICQ`,
  `HasSOSC.isStrictLocalMinOn`,
  `hasSOSC_isStrictLocalMinOn_without_strictComplementarity_witness`,
  `HasSOSC.isIsolatedLocalMinOn`, `IsKKT.unique_multipliers_of_hasLICQ`,
  `kkt_sufficient_of_convex`, `exists_unique_kkt_of_strictConvex_hasLICQ`.

## Source correspondence

From `sections/preliminaries.tex` (§2)
and supporting identities in `sections/{eq_ineq_constraints,inequality_constraints}.tex`:
Definition 2.2 (`feasibleSet`, `activeSet`, `lagrangian`, `IsKKT`, `HasLICQ`,
`HasStrictComplementarity`, `criticalCone`, `HasSOSC`, `exists_isKKT_of_isLocalMinOn_hasLICQ`,
`existsUnique_isKKT_of_isLocalMinOn_hasLICQ`, `HasSOSC.isStrictLocalMinOn`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_31086

open Filter Metric Set Topology
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 3. Constrained Nonlinear Programs and KKT / LICQ / SOSC Bridge -/

section OptimizationBridge

section NLPDefs
variable {n p m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Package `(f, h, g)` as `Optimization.NonlinearProgram` with `-g` for `g x j ≤ 0`. -/
def toNLP : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin p) (Fin m) where
  obj := f; eqCon := fun i x ↦ h x i; ineqCon := fun j x ↦ -(g x j)
theorem toNLP_def : toNLP f h g = ⟨f, fun i x ↦ h x i, fun j x ↦ -(g x j)⟩ := rfl
@[simp, grind =] theorem toNLP_obj : (toNLP f h g).obj = f := rfl
@[simp, grind =] theorem toNLP_eqCon (i : Fin p) : (toNLP f h g).eqCon i = fun x ↦ h x i := rfl
@[simp, grind =] theorem toNLP_ineqCon (j : Fin m) :
    (toNLP f h g).ineqCon j = fun x ↦ -(g x j) := rfl

/-- Feasible set `{x | h x = 0 ∧ ∀ j, g x j ≤ 0}`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x | h x = 0 ∧ ∀ j, g x j ≤ 0}
theorem feasibleSet_def : feasibleSet h g = {x | h x = 0 ∧ ∀ j, g x j ≤ 0} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet h g ↔ h x = 0 ∧ ∀ j, g x j ≤ 0 := Iff.rfl
theorem mem_feasibleSet_iff_toNLP (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet h g ↔ x ∈ (toNLP f h g).feasibleSet := by
  rw [mem_feasibleSet_iff, Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff]
  simp only [toNLP_eqCon, toNLP_ineqCon, neg_nonneg, PiLp.ext_iff, PiLp.zero_apply]
theorem isFeasible_toNLP_iff (x : EuclideanSpace ℝ (Fin n)) :
    (toNLP f h g).IsFeasible x ↔ x ∈ feasibleSet h g := by
  rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff_toNLP]

/-- Active inequality constraint indices `{j | g x j = 0}` at `x`. -/
def activeSet (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) := {j | g x j = 0}
theorem activeSet_def (x : EuclideanSpace ℝ (Fin n)) : activeSet g x = {j | g x j = 0} := rfl
@[simp, grind =] theorem mem_activeSet_iff (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    j ∈ activeSet g x ↔ g x j = 0 := Iff.rfl
theorem activeSet_eq_toNLP (x : EuclideanSpace ℝ (Fin n)) :
    activeSet g x = (toNLP f h g).activeSet x := by
  ext j; rw [mem_activeSet_iff, Optimization.NonlinearProgram.mem_activeSet_iff, toNLP_ineqCon,
    neg_eq_zero]

/-- Lagrangian `f x + ⟪lam, h x⟫ + ⟪mu, g x⟫`. -/
def lagrangian (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : ℝ := f x + ⟪lam, h x⟫ + ⟪mu, g x⟫
theorem lagrangian_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangian f h g x lam mu = f x + ⟪lam, h x⟫ + ⟪mu, g x⟫ := rfl
theorem lagrangian_eq_toNLP (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangian f h g x lam mu = (toNLP f h g).lagrangian x (-lam.ofLp) mu.ofLp := by
  rw [lagrangian_def, Optimization.NonlinearProgram.lagrangian_def]
  simp only [toNLP_obj, toNLP_eqCon, toNLP_ineqCon, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (h x i) (lam i)
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm (g x j) (mu j)

/-- Hessian matrix of the Lagrangian with respect to `x` at `(x, lam, mu)`. -/
def lagrangianHessian (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix f x +
    (∑ i : Fin p, lam i • Optimization.hessianMatrix (fun y ↦ h y i) x) +
    (∑ j : Fin m, mu j • Optimization.hessianMatrix (fun y ↦ g y j) x)
theorem lagrangianHessian_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangianHessian f h g x lam mu = Optimization.hessianMatrix f x +
      (∑ i : Fin p, lam i • Optimization.hessianMatrix (fun y ↦ h y i) x) +
      (∑ j : Fin m, mu j • Optimization.hessianMatrix (fun y ↦ g y j) x) := rfl

private lemma gradient_fun_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gradient (fun y ↦ -φ y) x = -gradient φ x := by
  simp only [gradient, show (fun y ↦ -φ y) = -φ from rfl, fderiv_neg, map_neg]

private lemma hessianMatrix_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (fun y ↦ -φ y) x = -Optimization.hessianMatrix φ x := by
  ext j k
  have hfd : (fun y ↦ fderiv ℝ (fun z ↦ -φ z) y) = -(fun y ↦ fderiv ℝ φ y) := by
    ext y v; change (fderiv ℝ (-φ) y) v = -(fderiv ℝ φ y v); rw [fderiv_neg, neg_apply]
  have hf2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ -φ z) y) x (EuclideanSpace.single j (1 : ℝ)) =
      -(fderiv ℝ (fun y ↦ fderiv ℝ φ y) x (EuclideanSpace.single j (1 : ℝ))) := by
    rw [hfd, fderiv_neg, neg_apply]
  simp only [Optimization.hessianMatrix_apply, Matrix.neg_apply, hf2, neg_apply]

/-- KKT conditions for `(x, lam, mu)` on `(f, h, g)`. -/
def IsKKT (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : Prop :=
  gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin lam +
      (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
    h x = 0 ∧ (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0)
theorem isKKT_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : IsKKT f h g x lam mu =
      (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin lam +
          (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
        h x = 0 ∧ (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0)) := rfl
@[simp, grind =] theorem isKKT_iff (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin m)) :
    IsKKT f h g x lam mu ↔
      gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin lam +
          (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
        h x = 0 ∧ (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0) := Iff.rfl

theorem isKKT_iff_toNLP (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) :
    IsKKT f h g x lam mu ↔ (toNLP f h g).IsKKTPoint x (-lam.ofLp) mu.ofLp := by
  rw [isKKT_iff, (toNLP f h g).isKKTPoint_iff_gradient x (-lam.ofLp) mu.ofLp,
    isFeasible_toNLP_iff, mem_feasibleSet_iff]
  simp only [toNLP_obj, toNLP_eqCon, toNLP_ineqCon, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib, sub_neg_eq_add, mul_neg, neg_eq_zero, gradient_fun_neg, smul_neg]
  rw [← jacobianMatrix_transpose_toEuclideanLin_eq_sum,
    ← jacobianMatrix_transpose_toEuclideanLin_eq_sum]
  exact ⟨fun ⟨hs, hx, hg, hm, hc⟩ ↦ ⟨⟨hx, hg⟩, hm, hc, by simpa [add_assoc] using hs⟩,
    fun ⟨⟨hx, hg⟩, hm, hc, hs⟩ ↦ ⟨by simpa [add_assoc] using hs, hx, hg, hm, hc⟩⟩

/-- Linear independence constraint qualification (LICQ) at `x`. -/
def HasLICQ (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : Fin p ↦ gradient (fun y ↦ h y i) x)
    (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x))
theorem hasLICQ_def (x : EuclideanSpace ℝ (Fin n)) :
    HasLICQ h g x = LinearIndependent ℝ (Sum.elim (fun i : Fin p ↦ gradient (fun y ↦ h y i) x)
      (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x)) := rfl
@[simp, grind =] theorem hasLICQ_iff (x : EuclideanSpace ℝ (Fin n)) :
    HasLICQ h g x ↔ LinearIndependent ℝ (Sum.elim (fun i : Fin p ↦ gradient (fun y ↦ h y i) x)
      (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x)) := Iff.rfl

theorem hasLICQ_iff_forall_sum_eq_zero (x : EuclideanSpace ℝ (Fin n)) :
    HasLICQ h g x ↔
      ∀ (lam : Fin p → ℝ) (mu : Fin m → ℝ), (∀ j, j ∉ activeSet g x → mu j = 0) →
        (∑ i, lam i • gradient (fun y ↦ h y i) x) +
            (∑ j, mu j • gradient (fun y ↦ g y j) x) = 0 → lam = 0 ∧ mu = 0 := by
  classical
  let _ : Fintype {j : Fin m // j ∈ activeSet g x} := Subtype.fintype _
  let _ : Fintype {j : Fin m // j ∉ activeSet g x} := Subtype.fintype _
  rw [hasLICQ_iff, Fintype.linearIndependent_iff]
  have hsum_sub : ∀ (mu : Fin m → ℝ), (∀ j, j ∉ activeSet g x → mu j = 0) →
      ∑ j : {j : Fin m // j ∈ activeSet g x}, mu j.1 • gradient (fun y ↦ g y j.1) x =
        ∑ j : Fin m, mu j • gradient (fun y ↦ g y j) x := fun mu hsupp ↦ by
    have hzero : ∑ j : {j : Fin m // j ∉ activeSet g x},
        mu j.1 • gradient (fun y ↦ g y j.1) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hsupp j.1 j.2, zero_smul]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ activeSet g x))
      (fun j ↦ mu j • gradient (fun y ↦ g y j) x), hzero, add_zero]
  constructor
  · intro hli lam mu hsupp hsum
    have hact : (∑ i, lam i • gradient (fun y ↦ h y i) x) + (∑ j : {j : Fin m //
        j ∈ activeSet g x}, mu j.1 • gradient (fun y ↦ g y j.1) x) = 0 := by rwa [hsum_sub mu hsupp]
    have hres := hli (Sum.elim lam (fun j ↦ mu j.1))
      (by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hact)
    exact ⟨funext fun i ↦ hres (Sum.inl i), funext fun j ↦
      if hj : j ∈ activeSet g x then hres (Sum.inr ⟨j, hj⟩) else hsupp j hj⟩
  · intro hzero c hc
    let mu : Fin m → ℝ := fun j ↦ if hj : j ∈ activeSet g x then c (Sum.inr ⟨j, hj⟩) else 0
    have hsupp : ∀ j, j ∉ activeSet g x → mu j = 0 := fun j hj ↦ by
      dsimp only [mu]; rw [dite_eq_right_of_eq_false (eq_false hj)]
    have hmu_eq : ∀ j : {j : Fin m // j ∈ activeSet g x}, mu j.1 = c (Sum.inr j) := fun j ↦ by
      dsimp only [mu]; rw [dite_eq_left_of_eq_true (eq_true j.2)]
    have hact : ∑ j, mu j • gradient (fun y ↦ g y j) x =
        ∑ j : {j : Fin m // j ∈ activeSet g x}, c (Sum.inr j) • gradient (fun y ↦ g y j.1) x := by
      rw [← hsum_sub mu hsupp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hmu_eq j]
    have hsum : (∑ i, c (Sum.inl i) • gradient (fun y ↦ h y i) x) +
        (∑ j, mu j • gradient (fun y ↦ g y j) x) = 0 := by
      rw [hact]; simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hc
    obtain ⟨h1, h2⟩ := hzero (fun i ↦ c (Sum.inl i)) mu hsupp hsum
    rintro (i | j)
    · exact congrFun h1 i
    · have hj := congrFun h2 j.1; rwa [hmu_eq j] at hj

theorem hasLICQ_iff_toNLP (x : EuclideanSpace ℝ (Fin n)) :
    HasLICQ h g x ↔ (toNLP f h g).HasLICQ x := by
  rw [hasLICQ_iff_forall_sum_eq_zero, (toNLP f h g).hasLICQ_iff_forall_sum_eq_zero x]
  have hact : ∀ j, j ∈ (toNLP f h g).activeSet x ↔ j ∈ activeSet g x :=
    fun j ↦ by rw [activeSet_eq_toNLP f h g x]
  constructor
  · intro hli lam mu hsupp hsum
    have hgrad := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm hsum
    simp only [map_add, map_sum, map_smul, map_zero] at hgrad
    change (∑ i, lam i • gradient (fun y ↦ h y i) x) +
        (∑ j, mu j • gradient (fun y ↦ -(g y j)) x) = 0 at hgrad
    simp only [gradient_fun_neg, smul_neg, ← neg_smul] at hgrad
    obtain ⟨h1, h2⟩ := hli lam (fun j ↦ -mu j) (fun j hj ↦ by
      simp [hsupp j ((hact j).not.mpr hj)]) hgrad
    exact ⟨h1, funext fun j ↦ neg_eq_zero.mp (congrFun h2 j)⟩
  · intro hli lam mu hsupp hsum
    have hdual := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hsum
    simp only [map_add, map_sum, map_smul, map_zero, toDual_gradient] at hdual
    have hdual' : (∑ i, lam i • fderiv ℝ ((toNLP f h g).eqCon i) x) +
        (∑ j, (-mu j) • fderiv ℝ ((toNLP f h g).ineqCon j) x) = 0 := by
      rw [← hdual]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (-mu j) • fderiv ℝ (fun y ↦ -(g y j)) x = mu j • fderiv ℝ (fun y ↦ g y j) x
      rw [show (fun y ↦ -(g y j)) = -(fun y ↦ g y j) from rfl, fderiv_neg, neg_smul, smul_neg,
        neg_neg]
    obtain ⟨h1, h2⟩ := hli lam (fun j ↦ -mu j) (fun j hj ↦ by
      simp [hsupp j (fun ha ↦ hj ((hact j).mpr ha))]) hdual'
    exact ⟨h1, funext fun j ↦ neg_eq_zero.mp (congrFun h2 j)⟩

/-- Strict complementarity at `(x, mu)`. -/
def HasStrictComplementarity (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin m)) : Prop := ∀ j, j ∈ activeSet g x → 0 < mu j
theorem hasStrictComplementarity_def (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin m)) :
    HasStrictComplementarity g x mu = (∀ j, j ∈ activeSet g x → 0 < mu j) := rfl
@[simp, grind =] theorem hasStrictComplementarity_iff (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin m)) :
    HasStrictComplementarity g x mu ↔ ∀ j, j ∈ activeSet g x → 0 < mu j := Iff.rfl
theorem hasStrictComplementarity_iff_toNLP (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin m)) :
    HasStrictComplementarity g x mu ↔ (toNLP f h g).HasStrictComplementarity x mu.ofLp := by
  rw [hasStrictComplementarity_iff, Optimization.NonlinearProgram.hasStrictComplementarity_iff,
    ← activeSet_eq_toNLP f h g x]

/-- Critical cone at `(x, mu)`. -/
def criticalCone (x : EuclideanSpace ℝ (Fin n)) (mu : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0) ∧
       (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, d⟫ = 0) ∧
       (jacobianMatrix h x).toEuclideanLin d = 0}
theorem criticalCone_def (x : EuclideanSpace ℝ (Fin n)) (mu : EuclideanSpace ℝ (Fin m)) :
    criticalCone h g x mu =
      {d | (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0) ∧
           (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, d⟫ = 0) ∧
           (jacobianMatrix h x).toEuclideanLin d = 0} := rfl
@[simp, grind =] theorem mem_criticalCone_iff (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin m)) {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ criticalCone h g x mu ↔
      (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, v⟫ ≤ 0) ∧
      (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, v⟫ = 0) ∧
      (jacobianMatrix h x).toEuclideanLin v = 0 := Iff.rfl

/-- Second-order sufficiency condition (SOSC) at `(x, lam, mu)`. -/
def HasSOSC (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ d ∈ criticalCone h g x mu, d ≠ 0 → 0 < ⟪d, (lagrangianHessian f h g x lam mu).toEuclideanLin d⟫
theorem hasSOSC_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin m)) : HasSOSC f h g x lam mu = (∀ d ∈ criticalCone h g x mu,
      d ≠ 0 → 0 < ⟪d, (lagrangianHessian f h g x lam mu).toEuclideanLin d⟫) := rfl
@[simp, grind =] theorem hasSOSC_iff (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin m)) :
    HasSOSC f h g x lam mu ↔ ∀ d ∈ criticalCone h g x mu, d ≠ 0 →
      0 < ⟪d, (lagrangianHessian f h g x lam mu).toEuclideanLin d⟫ := Iff.rfl

end NLPDefs

section NLPBridge
variable {n p m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
variable {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

theorem convex_feasibleSet_of_convex_affine
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hh : ∀ y, h y = A.toEuclideanLin y - b)
    (hg : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j)) : Convex ℝ (feasibleSet h g) := by
  intro x hx y hy a b₀ ha hb₀ hab; rw [mem_feasibleSet_iff] at hx hy ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · have hAx : A.toEuclideanLin x = b := sub_eq_zero.mp (hh x ▸ hx.1)
    have hAy : A.toEuclideanLin y = b := sub_eq_zero.mp (hh y ▸ hy.1)
    rw [hh, map_add, map_smul, map_smul, hAx, hAy, ← add_smul, hab, one_smul, sub_self]
  · calc g (a • x + b₀ • y) j ≤ a * g x j + b₀ * g y j :=
        (hg j).2 (mem_univ x) (mem_univ y) ha hb₀ hab
      _ ≤ 0 := by nlinarith [hx.2 j, hy.2 j]

theorem lagrangianHessian_eq_toNLP {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) x)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangianHessian f h g x lam mu =
      (toNLP f h g).lagrangianHessianMatrix x (-lam.ofLp) mu.ofLp := by
  have hg' : ∀ j, ContDiffAt ℝ 2 ((toNLP f h g).ineqCon j) x := fun j ↦ (hg j).neg
  rw [(toNLP f h g).lagrangianHessianMatrix_eq_sub (-lam.ofLp) mu.ofLp hf hh hg',
    lagrangianHessian_def]
  simp only [toNLP_obj, toNLP_eqCon, toNLP_ineqCon, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib, sub_neg_eq_add, hessianMatrix_neg, smul_neg]

private lemma criticalCone_eq_activeKernel_of_strict (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} {mu : EuclideanSpace ℝ (Fin m)}
    (hsc : HasStrictComplementarity g x mu) :
    criticalCone h g x mu = ((toNLP f h g).activeKernel x : Set (EuclideanSpace ℝ (Fin n))) := by
  ext d; rw [criticalCone_def, Set.mem_ofPred_eq, SetLike.mem_coe,
    Optimization.NonlinearProgram.mem_activeKernel_iff_gradient]
  simp only [toNLP_eqCon, toNLP_ineqCon, gradient_fun_neg, inner_neg_left, neg_eq_zero,
    ← activeSet_eq_toNLP f h g x]
  have hjh : (jacobianMatrix h x).toEuclideanLin d = 0 ↔
      ∀ i : Fin p, ⟪gradient (fun y ↦ h y i) x, d⟫ = 0 := by
    rw [PiLp.ext_iff]
    exact forall_congr' fun i ↦ by rw [jacobianMatrix_toEuclideanLin_apply_eq_inner]; rfl
  rw [hjh]
  exact ⟨fun ⟨_, hpos, heq⟩ ↦ ⟨heq, fun j hj ↦ hpos j hj (hsc j hj)⟩,
    fun ⟨heq, hact⟩ ↦ ⟨fun j hj h0 ↦ absurd (hsc j hj) (not_lt.mpr h0.le),
      fun j hj _ ↦ hact j hj, heq⟩⟩

theorem hasSOSC_iff_toNLP_hasSSOSC {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) x)
    (lam : EuclideanSpace ℝ (Fin p)) {mu : EuclideanSpace ℝ (Fin m)}
    (hsc : HasStrictComplementarity g x mu) :
    HasSOSC f h g x lam mu ↔ (toNLP f h g).HasSSOSC x (-lam.ofLp) mu.ofLp := by
  rw [hasSOSC_iff, Optimization.NonlinearProgram.hasSSOSC_iff]
  have hcone := criticalCone_eq_activeKernel_of_strict f h g hsc
  have hhess : ∀ d : EuclideanSpace ℝ (Fin n),
      ⟪d, (lagrangianHessian f h g x lam mu).toEuclideanLin d⟫ =
        (toNLP f h g).lagrangianSecondDeriv x (-lam.ofLp) mu.ofLp d d := fun d ↦ by
    rw [lagrangianHessian_eq_toNLP hf hh hg lam mu,
      Optimization.NonlinearProgram.lagrangianSecondDeriv_eq_dotProduct_mulVec]
    change ⟪d, WithLp.toLp 2 ((toNLP f h g).lagrangianHessianMatrix x (-lam.ofLp) mu.ofLp *ᵥ
      d.ofLp)⟫ = _; simp [PiLp.inner_apply, dotProduct, mul_comm]
  refine ⟨fun hs d hd hne ↦ ?_, fun hs d hd hne ↦ ?_⟩
  · rw [← hhess d]; exact hs d (by rw [hcone]; exact hd) hne
  · rw [hhess d]; exact hs d (by rw [← SetLike.mem_coe, ← hcone]; exact hd) hne

theorem hasSOSC_iff_toNLP_hasSSOSC_of_zero_ineq
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) x)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin 0)) :
    HasSOSC f h g x lam mu ↔ (toNLP f h g).HasSSOSC x (-lam.ofLp) mu.ofLp :=
  hasSOSC_iff_toNLP_hasSSOSC hf hh (fun j ↦ Fin.elim0 j) lam (fun j ↦ Fin.elim0 j)

private lemma toNLP_feasibleSet_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (toNLP f h g).feasibleSet = feasibleSet h g := by
  ext y; exact (mem_feasibleSet_iff_toNLP f h g y).symm

theorem exists_isKKT_of_isLocalMinOn_hasLICQ {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ feasibleSet h g) (hmin : IsLocalMinOn f (feasibleSet h g) x)
    (hf : DifferentiableAt ℝ f x) (hh : ∀ i, ContDiffAt ℝ 1 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 1 (fun y ↦ g y j) x) (hlicq : HasLICQ h g x) :
    ∃ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin m)), IsKKT f h g x lam mu := by
  have hmin' : IsLocalMinOn (toNLP f h g).obj (toNLP f h g).feasibleSet x := by
    rwa [toNLP_feasibleSet_eq f h g]
  obtain ⟨lam, mu, hkkt⟩ := (toNLP f h g).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((isFeasible_toNLP_iff f h g x).mpr hx) hmin' hf hh (fun j ↦ (hg j).neg)
    ((hasLICQ_iff_toNLP f h g x).mp hlicq)
  refine ⟨WithLp.toLp 2 (-lam), WithLp.toLp 2 mu, (isKKT_iff_toNLP f h g x _ _).mpr ?_⟩
  simpa using hkkt

theorem existsUnique_isKKT_of_isLocalMinOn_hasLICQ {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ feasibleSet h g) (hmin : IsLocalMinOn f (feasibleSet h g) x)
    (hf : DifferentiableAt ℝ f x) (hh : ∀ i, ContDiffAt ℝ 1 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 1 (fun y ↦ g y j) x) (hlicq : HasLICQ h g x) :
    ∃! z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m), IsKKT f h g x z.1 z.2 := by
  have hmin' : IsLocalMinOn (toNLP f h g).obj (toNLP f h g).feasibleSet x := by
    rwa [toNLP_feasibleSet_eq f h g]
  obtain ⟨⟨lam, mu⟩, hkkt, huniq⟩ :=
    (toNLP f h g).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      ((isFeasible_toNLP_iff f h g x).mpr hx) hmin' hf hh (fun j ↦ (hg j).neg)
      ((hasLICQ_iff_toNLP f h g x).mp hlicq)
  refine ⟨(WithLp.toLp 2 (-lam), WithLp.toLp 2 mu),
    (isKKT_iff_toNLP f h g x _ _).mpr (by simpa using hkkt), ?_⟩
  rintro ⟨lam', mu'⟩ hkkt'
  have h1 := huniq (-lam'.ofLp, mu'.ofLp) ((isKKT_iff_toNLP f h g x lam' mu').mp hkkt')
  have hlam : lam' = WithLp.toLp 2 (-lam) := by
    ext i; have := congrFun (congrArg Prod.fst h1) i; simp only [Pi.neg_apply] at this
    exact neg_eq_iff_eq_neg.mp this
  exact Prod.ext hlam (by ext j; exact congrFun (congrArg Prod.snd h1) j)

private lemma second_order_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {x : E} (hL : ContDiffAt ℝ 2 L x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |L y - L x - fderiv ℝ L x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ L) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  have hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ L z :=
    (hL.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ L) x :=
    (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ L) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ L (x + t • v) - L x - t * fderiv ℝ L x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ L (x + t • v) - fderiv ℝ L x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ L x v) (fderiv ℝ L x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ L x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1 <;>
        [ext s; skip] <;> ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (L x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = L y - L x - fderiv ℝ L x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ L (x + c • v) - fderiv ℝ L x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ L (x + c • v) - fderiv ℝ L x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_inner_grad_slope {φfun : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φfun x) (hy : Tendsto y atTop (𝓝 x)) (hne : ∀ k, y k ≠ x)
    (hd : Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) atTop (𝓝 d)) :
    Tendsto (fun k ↦ (φfun (y k) - φfun x) / ‖y k - x‖) atTop (𝓝 ⟪gradient φfun x, d⟫) := by
  have h1 : Tendsto (fun k ↦ (φfun (y k) - φfun x - fderiv ℝ φfun x (y k - x)) / ‖y k - x‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hy.eventually (Asymptotics.isLittleO_iff.1 hφ.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have ht : 0 < ‖y k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    have hNk := hN k hk; rw [Real.norm_eq_abs] at hNk
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
  rw [inner_gradient_left]
  simpa only [zero_add] using (h1.add (((fderiv ℝ φfun x).continuous.tendsto d).comp hd)).congr
    fun k ↦ by
      have ht : ‖y k - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k))
      dsimp only [Function.comp_apply]; rw [map_smul, smul_eq_mul]; field_simp [ht]; ring

theorem HasSOSC.isStrictLocalMinOn {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin p)} {mu : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) x) (hkkt : IsKKT f h g x lam mu)
    (hsosc : HasSOSC f h g x lam mu) : Optimization.IsStrictLocalMinOn f (feasibleSet h g) x := by
  rw [Optimization.isStrictLocalMinOn_iff]; refine ⟨⟨hkkt.2.1, hkkt.2.2.1⟩, ?_⟩
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ y, dist y x < 1 / (k + 1 : ℝ) ∧ y ∈ feasibleSet h g ∧ y ≠ x ∧ f y ≤ f x :=
    fun k ↦ by
      have hp : (0 : ℝ) < 1 / (k + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos k)
      obtain ⟨y, ⟨hy_f, hy_ne, hy_le⟩, hb⟩ :=
        ((hnot).and_eventually (Metric.ball_mem_nhds x hp)).exists
      exact ⟨y, Metric.mem_ball.1 hb, hy_f, hy_ne, hy_le⟩
  choose y hdist hfeas hne hle using hseq
  have hy_tend : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖y k - x‖⁻¹ • (y k - x)
  obtain ⟨d, hd_mem, φ, hφ_mono, hd_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq (x := dSeq) fun k ↦ by
      simp [dSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k)))]
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hd_mem; norm_num at hd_mem
  have hy'_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := hy_tend.comp hφ_mono.tendsto_atTop
  have hjac_h : (jacobianMatrix h x).toEuclideanLin d = 0 := by
    ext i; rw [jacobianMatrix_toEuclideanLin_apply_eq_inner]
    have hlim := tendsto_inner_grad_slope ((hh i).differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hne (φ k)) hd_tend
    have hc : (fun k ↦ (h (y (φ k)) i - h x i) / ‖y (φ k) - x‖) = fun _ ↦ 0 := by
      ext k; rw [(hfeas (φ k)).1, hkkt.2.1]; simp
    exact tendsto_nhds_unique (hc ▸ hlim) tendsto_const_nhds
  have hg_nonpos : ∀ j ∈ activeSet g x, ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0 := fun j hj ↦
    le_of_tendsto (tendsto_inner_grad_slope ((hg j).differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hne (φ k)) hd_tend) (Eventually.of_forall fun k ↦ by
        rw [(mem_activeSet_iff g x j).mp hj, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg ((hfeas (φ k)).2 j) (norm_nonneg _))
  have hf_nonpos : ⟪gradient f x, d⟫ ≤ 0 :=
    le_of_tendsto (tendsto_inner_grad_slope (hf.differentiableAt (by norm_num))
      hy'_tend (fun k ↦ hne (φ k)) hd_tend) (Eventually.of_forall fun k ↦
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle (φ k))) (norm_nonneg _))
  have hstat_d : ⟪gradient f x, d⟫ +
      ∑ j : Fin m, mu j * ⟪gradient (fun y ↦ g y j) x, d⟫ = 0 := by
    have h1 := congrArg (fun w ↦ ⟪w, d⟫) hkkt.1
    rw [inner_zero_left, inner_add_left, inner_add_left,
      inner_transpose_jacobianMatrix_toEuclideanLin, hjac_h, inner_zero_right, add_zero,
      jacobianMatrix_transpose_toEuclideanLin_eq_sum, sum_inner] at h1
    simpa only [real_inner_smul_left] using h1
  have hterms : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      mu j * ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0 := fun j _ ↦ by
    by_cases hj : j ∈ activeSet g x
    · exact mul_nonpos_of_nonneg_of_nonpos (hkkt.2.2.2.1 j) (hg_nonpos j hj)
    · have hm0 : mu j = 0 := (mul_eq_zero.mp (hkkt.2.2.2.2 j)).resolve_right hj
      rw [hm0, zero_mul]
  have hg_zero : ∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, d⟫ = 0 :=
    fun j _ hpos ↦ (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hterms).mp
      (le_antisymm (Finset.sum_nonpos hterms) (by linarith)) j (Finset.mem_univ j))).resolve_left
      hpos.ne'
  have hd_cone : d ∈ criticalCone h g x mu := ⟨fun j hj _ ↦ hg_nonpos j hj, hg_zero, hjac_h⟩
  set α : ℝ := ⟪d, (lagrangianHessian f h g x lam mu).toEuclideanLin d⟫
  have hα : 0 < α := hsosc d hd_cone hd_ne
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ lagrangian f h g z lam mu
  have hL_eq : L = fun z ↦ (toNLP f h g).lagrangian z (-lam.ofLp) mu.ofLp :=
    funext fun z ↦ lagrangian_eq_toNLP f h g z lam mu
  have hL_cd : ContDiffAt ℝ 2 L x := by
    rw [hL_eq]; exact (toNLP f h g).contDiffAt_lagrangian (-lam.ofLp) mu.ofLp hf hh
      (fun j ↦ (hg j).neg)
  have hL_d0 : fderiv ℝ L x = 0 := by
    rw [hL_eq]
    exact ((toNLP f h g).isKKTPoint_iff_fderiv_lagrangian (-lam.ofLp) mu.ofLp
      (hf.differentiableAt (by norm_num)) (fun i ↦ (hh i).differentiableAt (by norm_num))
      (fun j ↦ (hg j).neg.differentiableAt (by norm_num))).1
      ((isKKT_iff_toNLP f h g x lam mu).mp hkkt) |>.2.2.2
  have hL_quad : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ L) x v v = ⟪v, (lagrangianHessian f h g x lam mu).toEuclideanLin v⟫ :=
    fun v ↦ by
      have h1 : fderiv ℝ (fderiv ℝ L) x v v =
          (toNLP f h g).lagrangianSecondDeriv x (-lam.ofLp) mu.ofLp v v := by
        rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_apply, ← hL_eq]
      rw [h1, Optimization.NonlinearProgram.lagrangianSecondDeriv_eq_dotProduct_mulVec,
        ← lagrangianHessian_eq_toNLP hf hh hg lam mu]
      simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  have hL_x : L x = f x := by
    simp only [L, lagrangian_def, hkkt.2.1, inner_zero_right, add_zero]
    rw [PiLp.inner_apply]
    have hsum0 : ∑ j : Fin m, inner ℝ (mu j) (g x j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm, hkkt.2.2.2.2 j]
    linarith
  have hT_ev := hy'_tend.eventually (second_order_taylor_bound hL_cd (by positivity : 0 < α / 8))
  have hH_ev : ∀ᶠ k in atTop,
      α / 2 < ⟪dSeq (φ k), (lagrangianHessian f h g x lam mu).toEuclideanLin (dSeq (φ k))⟫ := by
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, (lagrangianHessian f h g x lam mu).toEuclideanLin v⟫ :=
      continuous_id.inner
        (lagrangianHessian f h g x lam mu).toEuclideanLin.toContinuousLinearMap.continuous
    exact ((hcont.tendsto d).comp hd_tend).eventually (Ioi_mem_nhds (half_lt_self hα))
  obtain ⟨k, hTk, hHk⟩ := (hT_ev.and hH_ev).exists
  rw [hL_d0, zero_apply, sub_zero, hL_quad] at hTk
  have hL_le : L (y (φ k)) ≤ L x := by
    have h1 : L (y (φ k)) ≤ f (y (φ k)) := by
      simp only [L, lagrangian_def, (hfeas (φ k)).1, inner_zero_right, add_zero]
      rw [PiLp.inner_apply]
      have hsum : ∑ j : Fin m, inner ℝ (mu j) (g (y (φ k)) j) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial]
          exact mul_nonpos_of_nonpos_of_nonneg ((hfeas (φ k)).2 j) (hkkt.2.2.2.1 j)
      linarith
    exact h1.trans ((hle (φ k)).trans_eq hL_x.symm)
  have ht : 0 < ‖y (φ k) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne (φ k)))
  have hy_eq : y (φ k) - x = ‖y (φ k) - x‖ • dSeq (φ k) := by
    simp only [dSeq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hsc : ⟪y (φ k) - x, (lagrangianHessian f h g x lam mu).toEuclideanLin (y (φ k) - x)⟫ =
      ‖y (φ k) - x‖ ^ 2 *
        ⟪dSeq (φ k), (lagrangianHessian f h g x lam mu).toEuclideanLin (dSeq (φ k))⟫ := by
    conv_lhs => rw [hy_eq, map_smul, real_inner_smul_left, real_inner_smul_right]; rw [← mul_assoc]
    rw [sq]
  rw [hsc, abs_le] at hTk
  have ht2 : 0 < ‖y (φ k) - x‖ ^ 2 := sq_pos_of_pos ht
  nlinarith [hTk.1, hL_le, hHk]

theorem hasSOSC_isStrictLocalMinOn_without_strictComplementarity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x 0]
    IsKKT f h g 0 0 0 ∧ ¬ HasStrictComplementarity g 0 0 ∧ HasSOSC f h g 0 0 0 ∧
      Optimization.IsStrictLocalMinOn f (feasibleSet h g) 0 := by
  intro f h g
  have hf_inner : ∀ y : EuclideanSpace ℝ (Fin 2), f y = ⟪y, y⟫ := fun y ↦ by
    simp only [f, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, sq]
  have hf_grad : ∀ y, gradient f y = (2 : ℝ) • y := fun y ↦ by
    have hfd : HasFDerivAt f ((innerSL ℝ y).comp (ContinuousLinearMap.id ℝ _) +
        (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ _)) y := by
      refine (((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ
        (hasFDerivAt_id (𝕜 := ℝ) y)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ hf_inner z)).congr_fderiv ?_
      ext v; simp [fderivInnerCLM_apply, real_inner_comm]
    have hgr : HasGradientAt f ((2 : ℝ) • y) y := by
      refine hfd.congr_fderiv ?_
      ext v; simp [two_smul, innerSL_apply_apply]
    exact hgr.gradient
  have hkkt : IsKKT f h g 0 0 0 := by
    rw [isKKT_iff]
    refine ⟨?_, rfl, fun j ↦ by fin_cases j; simp [g], fun _ ↦ le_rfl, fun _ ↦ by simp⟩
    simp [hf_grad, h, g, Matrix.toEuclideanLin]
  have hnsc : ¬ HasStrictComplementarity g 0 0 := fun hsc ↦ by
    have h0 := hsc 0 (by simp [activeSet, g])
    simp at h0
  have hf_cd : ContDiff ℝ 2 f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hsosc : HasSOSC f h g 0 0 0 := by
    intro d _ hd
    have hH : (lagrangianHessian f h g 0 0 0).toEuclideanLin d = (2 : ℝ) • d := by
      have hl : lagrangianHessian f h g 0 0 0 = Optimization.hessianMatrix f 0 := by
        simp [lagrangianHessian_def]
      rw [hl, hessianMatrix_toEuclideanLin_apply hf_cd.contDiffAt d,
        show gradient f = fun y ↦ (2 : ℝ) • y from funext hf_grad]
      have hfd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • y)
          ((2 : ℝ) • ContinuousLinearMap.id ℝ _) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) 0).const_smul (2 : ℝ)
      rw [hfd2.fderiv]; simp
    rw [hH, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hmin := HasSOSC.isStrictLocalMinOn hf_cd.contDiffAt (fun i ↦ Fin.elim0 i)
    (fun j ↦ by fin_cases j; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt)
    hkkt hsosc
  exact ⟨hkkt, hnsc, hsosc, hmin⟩

theorem HasSOSC.isIsolatedLocalMinOn {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin p)} {mu : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) x)
    (hg : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) x) (hlicq : HasLICQ h g x)
    (hkkt : IsKKT f h g x lam mu) (hsc : HasStrictComplementarity g x mu)
    (hsosc : HasSOSC f h g x lam mu) : Optimization.IsIsolatedLocalMinOn f (feasibleSet h g) x := by
  have hmin := (toNLP f h g).isIsolatedLocalMinOn_of_ssosc hf hh (fun j ↦ (hg j).neg)
    ((hasLICQ_iff_toNLP f h g x).mp hlicq) ((isKKT_iff_toNLP f h g x lam mu).mp hkkt)
    ((hasStrictComplementarity_iff_toNLP f h g x mu).mp hsc)
    ((hasSOSC_iff_toNLP_hasSSOSC hf hh hg lam hsc).mp hsosc)
  rwa [toNLP_feasibleSet_eq f h g] at hmin

theorem IsKKT.unique_multipliers_of_hasLICQ {x : EuclideanSpace ℝ (Fin n)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin p)} {mu₁ mu₂ : EuclideanSpace ℝ (Fin m)}
    (hkkt₁ : IsKKT f h g x lam₁ mu₁) (hkkt₂ : IsKKT f h g x lam₂ mu₂)
    (hlicq : HasLICQ h g x) : lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  obtain ⟨hlam, hmu⟩ := Optimization.NonlinearProgram.IsKKTPoint.unique_multipliers_of_hasLICQ
    ((hasLICQ_iff_toNLP f h g x).mp hlicq) ((isKKT_iff_toNLP f h g x lam₁ mu₁).mp hkkt₁)
    ((isKKT_iff_toNLP f h g x lam₂ mu₂).mp hkkt₂)
  exact ⟨WithLp.ofLp_injective 2 (neg_injective hlam), WithLp.ofLp_injective 2 hmu⟩

theorem kkt_sufficient_of_convex (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hh : ∀ y, h y = A.toEuclideanLin y - b) (hf_conv : ConvexOn ℝ Set.univ f)
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j))
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin p)}
    {muStar : EuclideanSpace ℝ (Fin m)} (hf_diff : DifferentiableAt ℝ f xStar)
    (hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f h g xStar lamStar muStar) :
    xStar ∈ feasibleSet h g ∧ IsMinOn f (feasibleSet h g) xStar := by
  obtain ⟨hstat, hxStar_eq, hxStar_ineq, hmu_nn, hcomp⟩ := (isKKT_iff f h g _ _ _).mp hkkt
  refine ⟨⟨hxStar_eq, hxStar_ineq⟩, fun x hx ↦ ?_⟩
  obtain ⟨hx_eq, hx_ineq⟩ := (mem_feasibleSet_iff h g x).mp hx
  have hjac_h : jacobianMatrix h xStar = A := by
    rw [show h = fun y ↦ A.toEuclideanLin y - b from funext hh, jacobianMatrix_linear]
  have hAx : A.toEuclideanLin (x - xStar) = 0 := by
    rw [map_sub, show A.toEuclideanLin x = b from sub_eq_zero.mp (hh x ▸ hx_eq),
      show A.toEuclideanLin xStar = b from sub_eq_zero.mp (hh xStar ▸ hxStar_eq), sub_self]
  have hlam_zero : ⟪(jacobianMatrix h xStar)ᵀ.toEuclideanLin lamStar, x - xStar⟫ = 0 := by
    rw [inner_transpose_jacobianMatrix_toEuclideanLin, hjac_h, hAx, inner_zero_right]
  have hmu_le : ⟪(jacobianMatrix g xStar)ᵀ.toEuclideanLin muStar, x - xStar⟫ ≤ 0 := by
    rw [jacobianMatrix_transpose_toEuclideanLin_eq_sum, sum_inner]
    refine Finset.sum_nonpos fun j _ ↦ ?_; rw [real_inner_smul_left]
    have hgj := (hg_conv j).add_inner_le_of_hasFDerivAt (hg_diff j).hasGradientAt.hasFDerivAt x
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      ⟪gradient (fun y ↦ g y j) xStar, x - xStar⟫ ≤ g x j - g xStar j) (hmu_nn j)
    rw [mul_sub, hcomp j, sub_zero] at hmul
    exact hmul.trans (mul_nonpos_of_nonneg_of_nonpos (hmu_nn j) (hx_ineq j))
  have hf_eq : gradient f xStar = -((jacobianMatrix h xStar)ᵀ.toEuclideanLin lamStar +
      (jacobianMatrix g xStar)ᵀ.toEuclideanLin muStar) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hstat)
  have hf_inner : 0 ≤ ⟪gradient f xStar, x - xStar⟫ := by
    rw [hf_eq, inner_neg_left, inner_add_left, hlam_zero, zero_add]; linarith
  have hconv_f := hf_conv.add_inner_le_of_hasFDerivAt hf_diff.hasGradientAt.hasFDerivAt x
  change f xStar ≤ f x; linarith

theorem isMinOn_unique_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {s : Set E} {x₁ x₂ : E} (hf : StrictConvexOn ℝ Set.univ f) (hs : Convex ℝ s)
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hm₁ : IsMinOn f s x₁) (hm₂ : IsMinOn f s x₂) : x₁ = x₂ := by
  by_contra hne
  have hmid := hs hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hlt := hf.2 (mem_univ x₁) (mem_univ x₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f x₁ = f x₂ := le_antisymm (hm₁ hx₂) (hm₂ hx₁)
  have hle : f x₁ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hm₁ hmid
  simp only [smul_eq_mul] at hlt; linarith

theorem unique_kkt_of_strictConvex_hasLICQ (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hh : ∀ y, h y = A.toEuclideanLin y - b)
    (hf_sc : StrictConvexOn ℝ Set.univ f) (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j))
    (hf_diff : ∀ y, DifferentiableAt ℝ f y) (hg_diff : ∀ j y, DifferentiableAt ℝ (fun z ↦ g z j) y)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : EuclideanSpace ℝ (Fin p)}
    {mu₁ mu₂ : EuclideanSpace ℝ (Fin m)} (hkkt₁ : IsKKT f h g x₁ lam₁ mu₁)
    (hkkt₂ : IsKKT f h g x₂ lam₂ mu₂) (hlicq : HasLICQ h g x₁) :
    x₁ = x₂ ∧ lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  obtain ⟨hx₁_mem, hm₁⟩ := kkt_sufficient_of_convex A b hh hf_sc.convexOn hg_conv
    (hf_diff x₁) (fun j ↦ hg_diff j x₁) hkkt₁
  obtain ⟨hx₂_mem, hm₂⟩ := kkt_sufficient_of_convex A b hh hf_sc.convexOn hg_conv
    (hf_diff x₂) (fun j ↦ hg_diff j x₂) hkkt₂
  have hx_eq : x₁ = x₂ := isMinOn_unique_of_strictConvexOn hf_sc
    (convex_feasibleSet_of_convex_affine A b hh hg_conv) hx₁_mem hx₂_mem hm₁ hm₂
  subst hx_eq; obtain ⟨hlam, hmu⟩ := hkkt₁.unique_multipliers_of_hasLICQ hkkt₂ hlicq
  exact ⟨rfl, hlam, hmu⟩

theorem exists_unique_kkt_of_strictConvex_hasLICQ (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hh : ∀ y, h y = A.toEuclideanLin y - b)
    (hf_sc : StrictConvexOn ℝ Set.univ f) (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j))
    (hf_diff : ∀ y, DifferentiableAt ℝ f y) (hg_diff : ∀ j y, DifferentiableAt ℝ (fun z ↦ g z j) y)
    (hex : ∃ x₀ lam₀ mu₀, IsKKT f h g x₀ lam₀ mu₀)
    (hlicq : ∀ xStar lamStar muStar, IsKKT f h g xStar lamStar muStar → HasLICQ h g xStar) :
    ∃! z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m),
      IsKKT f h g z.1 z.2.1 z.2.2 := by
  obtain ⟨x₀, lam₀, mu₀, hkkt₀⟩ := hex; refine ⟨(x₀, lam₀, mu₀), hkkt₀, ?_⟩
  rintro ⟨x₁, lam₁, mu₁⟩ hkkt₁
  obtain ⟨hx, hlam, hmu⟩ := unique_kkt_of_strictConvex_hasLICQ A b hh hf_sc hg_conv
    hf_diff hg_diff hkkt₀ hkkt₁ (hlicq x₀ lam₀ mu₀ hkkt₀)
  exact Prod.ext hx.symm (Prod.ext hlam.symm hmu.symm)

end NLPBridge
end OptimizationBridge

end
end Papers.arxiv_2609_31086
