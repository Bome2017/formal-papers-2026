module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2607_11239.Defs
public import Papers.arxiv_2607_11239.InnerAndHessian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

import all Papers.arxiv_2607_11239.InnerAndHessian

/-!
# Section 3.1 Definitions and Case-2 Refutations of Inner Convergence Claims

Formalization of Section 3.1 definitions (Assumptions 5--7, projected gradient path active sets,
tangent spaces, reduced gradients, criticality norm `h_k`, model restriction `ψ(t)`, and first
local minimizer `t_k^C`) together with a unified three-variable polyhedral CNLS counterexample
refuting the false Section 3.1 and Appendix A claims of Borie, Bastin, and Dellacherie
(`arXiv:2607.11239`), under standard Lean axioms.

## Source correspondence

- `main.tex`: Assumptions 5--7, `eq:nested_active_sets`,
  Lemmas 1--3, Theorems 1--2, and Appendix A.

## Formalization Notes

See `README.md#formalization-notes` for full Case-2 refutation records.
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2607_11239

/-! ### Section 3.1 Definitions -/

/-- Assumption 5 (`assumption:inner_iterates_compact`): `{x | φ x ≤ φ x₀} ∩ Ω` is compact and
nonempty. -/
def InnerCompactLevelSet {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsCompact ({x | φ x ≤ φ x₀} ∩ Ω) ∧ ({x | φ x ≤ φ x₀} ∩ Ω).Nonempty

@[simp] lemma innerCompactLevelSet_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} :
    InnerCompactLevelSet φ Ω x₀ ↔
      IsCompact ({x | φ x ≤ φ x₀} ∩ Ω) ∧ ({x | φ x ≤ φ x₀} ∩ Ω).Nonempty := Iff.rfl

/-- Upper gradient bound constant `κ_ubg = max(1, sup_{x ∈ X} ‖∇φ(x)‖)`. -/
noncomputable def kappaUbg {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 1 (sSup ((fun x ↦ ‖gradient φ x‖) '' ({x | φ x ≤ φ x₀} ∩ Ω)))

lemma kappaUbg_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    kappaUbg φ Ω x₀ =
      max 1 (sSup ((fun x ↦ ‖gradient φ x‖) '' ({x | φ x ≤ φ x₀} ∩ Ω))) := by
  unfold kappaUbg; rfl

/-- Cumulative Hessian norm bound `b_k = 1 + max_{0 ≤ i ≤ k} ‖H_i‖` (`assumption:model_hessian`). -/
noncomputable def hessianBoundSeq {n : ℕ} (H : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  1 + (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
    (fun i ↦ ‖(H i).toEuclideanLin.toContinuousLinearMap‖)

lemma hessianBoundSeq_def {n : ℕ} (H : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    hessianBoundSeq H k =
      1 + (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ‖(H i).toEuclideanLin.toContinuousLinearMap‖) := by
  unfold hessianBoundSeq; rfl

/-- Assumption 6 (`assumption:model_hessian`): the reciprocal series `∑ 1 / b_k` diverges. -/
def DivergentHessianBounds {n : ℕ} (H : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (hessianBoundSeq H k)⁻¹) atTop atTop

@[simp] lemma divergentHessianBounds_iff {n : ℕ} {H : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    DivergentHessianBounds H ↔
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (hessianBoundSeq H k)⁻¹) atTop atTop := Iff.rfl

/-- Assumption 7 (`assumption:hessian_norm_compared_convergence_speed`):
`b_k (φ(x_{k+1}) - φ(x_k)) → 0` as `k → ∞`. -/
def HessianNormVsDecrease {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (H : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Tendsto (fun k ↦ hessianBoundSeq H k * (φ (x (k + 1)) - φ (x k))) atTop (𝓝 0)

@[simp] lemma hessianNormVsDecrease_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {H : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    HessianNormVsDecrease φ x H ↔
      Tendsto (fun k ↦ hessianBoundSeq H k * (φ (x (k + 1)) - φ (x k))) atTop (𝓝 0) := Iff.rfl

/-- Projected gradient criticality norm `h_k = ‖s_k(1)‖` (`eq:crit_norm_projected_grad`). -/
noncomputable def projGradNorm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) : ℝ := ‖projGradPath Ω xk gk 1‖

lemma projGradNorm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) :
    projGradNorm Ω xk gk = ‖projGradPath Ω xk gk 1‖ := by unfold projGradNorm; rfl

/-- Quadratic model along the projected gradient path `ψ(t) = q_k(s_k(t))`. -/
noncomputable def projGradModel {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  stepQuadModel gk Hk (projGradPath Ω xk gk t)

lemma projGradModel_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    projGradModel Ω xk gk Hk t = stepQuadModel gk Hk (projGradPath Ω xk gk t) := by
  unfold projGradModel; rfl

/-- First local minimizer `t_k^C` of `ψ(t)` over `{t ≥ 0 | ‖s_k(t)‖_∞ ≤ Δ_k}`. -/
def IsFirstLocalMinTR {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ) (Δk tC : ℝ) : Prop :=
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖(projGradPath Ω xk gk t).ofLp‖ ≤ Δk}
  tC ∈ S ∧ IsLocalMinOn (projGradModel Ω xk gk Hk) S tC ∧
    ∀ t ∈ S, t < tC → ¬ IsLocalMinOn (projGradModel Ω xk gk Hk) S t

lemma isFirstLocalMinTR_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ) (Δk tC : ℝ) :
    IsFirstLocalMinTR Ω xk gk Hk Δk tC =
      (let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖(projGradPath Ω xk gk t).ofLp‖ ≤ Δk}
       tC ∈ S ∧ IsLocalMinOn (projGradModel Ω xk gk Hk) S tC ∧
         ∀ t ∈ S, t < tC → ¬ IsLocalMinOn (projGradModel Ω xk gk Hk) S t) := by
  unfold IsFirstLocalMinTR; rfl

/-- Trust-region-aware active bound set `A(t)` along the projected gradient path. -/
noncomputable def pathActiveBounds {n : ℕ} (l u : Fin n → EReal)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Finset (Fin n) :=
  trActiveBounds l u xk Δk (projGradPath Ω xk gk t)

lemma pathActiveBounds_def {n : ℕ} (l u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n))
    (Δk : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pathActiveBounds l u xk Δk Ω gk t = trActiveBounds l u xk Δk (projGradPath Ω xk gk t) := by
  unfold pathActiveBounds; rfl

/-- Tangent subspace `T(t)` associated with `A(t)` along the projected gradient path. -/
noncomputable def pathTangentSubspace {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  tangentSubspaceOfAct A (pathActiveBounds l u xk Δk Ω gk t)

lemma pathTangentSubspace_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pathTangentSubspace A l u xk Δk Ω gk t =
      tangentSubspaceOfAct A (pathActiveBounds l u xk Δk Ω gk t) := by
  unfold pathTangentSubspace; rfl

/-- Reduced gradient `z_k(t) = P_{T(t)}[g_k]` (`eq:reduced_gradient_proj_grad_path`). -/
noncomputable def pathReducedGrad {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  tangentActProj A (pathActiveBounds l u xk Δk Ω gk t) gk

lemma pathReducedGrad_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → EReal)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pathReducedGrad A l u xk Δk Ω gk t =
      tangentActProj A (pathActiveBounds l u xk Δk Ω gk t) gk := by
  unfold pathReducedGrad; rfl

/-! ### Unified 3-Variable Polyhedral CNLS Counterexample -/

private noncomputable def ceG0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1 / 2, -3 / 2]
private def ceA : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
private def ceLReal : Fin 3 → ℝ := ![-11, 0, -10]
private def ceUReal : Fin 3 → ℝ := ![12, 13, 0]
private def ceL : Fin 3 → EReal := fun i ↦ (ceLReal i : EReal)
private def ceU : Fin 3 → EReal := fun i ↦ (ceUReal i : EReal)
private noncomputable def ceProb : CNLSProblem 3 3 0 1 :=
  ⟨fun x ↦ x + ceG0, fun _ ↦ 0, ceA, 0, ceL, ceU⟩
private noncomputable def cePhi (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  augLagrangian ceProb.r ceProb.c x 0 1
private noncomputable def ceOmega : Set (EuclideanSpace ℝ (Fin 3)) :=
  linearPolyhedron ceProb.A ceProb.b ceProb.l ceProb.u
private noncomputable def ceX (δ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4 / 5 * δ, 1 / 5 * δ, -δ]
private noncomputable def ceG (δ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 + 4 / 5 * δ, 1 / 2 + 1 / 5 * δ, -3 / 2 - δ]
private noncomputable def ceT1 (δ : ℝ) : ℝ := 2 * δ / (5 + 2 * δ)
private noncomputable def ceT2 (δ : ℝ) : ℝ := 18 * δ / (25 + 18 * δ)
private noncomputable def ceT3 (δ : ℝ) : ℝ := 6 * δ / (5 + 6 * δ)
private noncomputable def ceYStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 4, 1 / 4, 0]

private lemma ceA_mulVec_eq (x : EuclideanSpace ℝ (Fin 3)) :
    (ceA *ᵥ x.ofLp) 0 = x 0 + x 1 + x 2 := by
  simp [ceA, mulVec, dotProduct, Fin.sum_univ_three]

private lemma ceA_mulVec_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    ceA *ᵥ x.ofLp = 0 ↔ x 0 + x 1 + x 2 = 0 :=
  ⟨fun h ↦ by simpa [ceA_mulVec_eq] using congrFun h 0,
   fun h ↦ by ext i; fin_cases i; simpa [ceA_mulVec_eq] using h⟩

private lemma ceOmega_mem_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ ceOmega ↔ x 0 + x 1 + x 2 = 0 ∧ (-11 ≤ x 0 ∧ x 0 ≤ 12) ∧
      (0 ≤ x 1 ∧ x 1 ≤ 13) ∧ (-10 ≤ x 2 ∧ x 2 ≤ 0) := by
  simp only [ceOmega, ceProb, mem_linearPolyhedron_iff, WithLp.ofLp_zero, ceA_mulVec_eq_zero_iff]
  refine ⟨fun ⟨hsum, hlu⟩ ↦ ⟨hsum,
      by simpa [ceL, ceU, ceLReal, ceUReal, ← EReal.coe_neg] using hlu 0,
      by simpa [ceL, ceU, ceLReal, ceUReal] using hlu 1,
      by simpa [ceL, ceU, ceLReal, ceUReal, ← EReal.coe_neg] using hlu 2⟩,
    fun ⟨hsum, h0, h1, h2⟩ ↦ ⟨hsum, fun i ↦ by
      fin_cases i; exacts [
        by simpa [ceL, ceU, ceLReal, ceUReal, ← EReal.coe_neg] using h0,
        by simpa [ceL, ceU, ceLReal, ceUReal] using h1,
        by simpa [ceL, ceU, ceLReal, ceUReal, ← EReal.coe_neg] using h2]⟩⟩

private lemma ceOmega_zero_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ceOmega := by
  rw [ceOmega_mem_iff]; norm_num
private lemma ceOmega_nonempty : ceOmega.Nonempty := ⟨0, ceOmega_zero_mem⟩
private lemma ceOmega_isClosed : IsClosed ceOmega := isClosed_linearPolyhedron _ _ _ _
private lemma ceOmega_convex : Convex ℝ ceOmega := convex_linearPolyhedron _ _ _ _
private lemma ceOmega_ceX_mem {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) : ceX δ ∈ ceOmega := by
  rw [ceOmega_mem_iff]; simp only [ceX, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨by ring, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩
private lemma ceOmega_ceYStar_mem : ceYStar ∈ ceOmega := by
  rw [ceOmega_mem_iff]; simp [ceYStar]; norm_num
private lemma ceG_eq (δ : ℝ) : ceX δ + ceG0 = ceG δ := by
  ext i; fin_cases i <;> simp [ceX, ceG0, ceG] <;> ring
private lemma ceYStar_eq : ceYStar = WithLp.toLp 2 ![-(1 / 4 : ℝ), 1 / 4, 0] := by
  ext i; fin_cases i <;> simp [ceYStar]; norm_num
private lemma ceProb_A_eq : ceProb.A = ceA := rfl
private lemma ceProb_l_eq : ceProb.l = ceL := rfl
private lemma ceProb_u_eq : ceProb.u = ceU := rfl
private lemma ceOmega_def_eq : linearPolyhedron ceProb.A ceProb.b ceProb.l ceProb.u = ceOmega := rfl
private lemma cePhi_def_eq :
    (fun x ↦ augLagrangian ceProb.r ceProb.c x (0 : EuclideanSpace ℝ (Fin 0)) 1) = cePhi := rfl
private lemma ceProb_functionsC2 : FunctionsC2 ceProb.r ceProb.c :=
  ⟨contDiff_id.add contDiff_const, contDiff_const⟩
private lemma ceProb_feasible : FeasibleLinearCons ceProb.A ceProb.b ceProb.l ceProb.u :=
  ceOmega_nonempty

private lemma ceProb_fullRankActive : FullRankActive ceProb.A ceProb.b ceProb.l ceProb.u := by
  intro x hx u₁ u₂ heq
  rcases ceOmega_mem_iff.mp hx with ⟨_, ⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩
  have hex : ∃ j : Fin 3, j ∉ activeBounds ceProb.l ceProb.u x := by
    by_contra hall; push Not at hall
    have h0 := mem_activeBounds_iff.mp (hall 0)
    have h1 := mem_activeBounds_iff.mp (hall 1)
    have h2 := mem_activeBounds_iff.mp (hall 2)
    simp only [ceProb, ceL, ceU, ceLReal, ceUReal, EReal.coe_eq_coe_iff, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have h1j : ∀ j : Fin 3, ceA 0 j = 1 := fun j ↦ by fin_cases j <;> simp [ceA]
  have hsum_eq : ∀ u (j : Fin 3),
      ((augmentedConstraintMatrix ceProb.A (activeBounds ceProb.l ceProb.u x))ᵀ *ᵥ u) j =
        u (Sum.inl 0) + ∑ i : {i : Fin 3 // i ∈ activeBounds ceProb.l ceProb.u x},
          (if i.1 = j then u (Sum.inr i) else 0) := fun u j ↦ by
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [transpose_apply, augmentedConstraintMatrix_inl, augmentedConstraintMatrix_inr,
      ceProb, h1j j, one_mul, ite_mul, zero_mul]
  obtain ⟨j₀, hj₀⟩ := hex
  have hinl : u₁ (Sum.inl 0) = u₂ (Sum.inl 0) := by
    have hc := congrFun heq j₀; rw [hsum_eq u₁ j₀, hsum_eq u₂ j₀] at hc
    have hz (u : Fin 1 ⊕ {i : Fin 3 // i ∈ activeBounds ceProb.l ceProb.u x} → ℝ) :
        ∑ i : {i : Fin 3 // i ∈ activeBounds ceProb.l ceProb.u x},
          (if i.1 = j₀ then u (Sum.inr i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.2) hj₀
    rw [hz u₁, hz u₂, add_zero, add_zero] at hc; exact hc
  ext r; rcases r with i | i
  · fin_cases i; exact hinl
  · have hc := congrFun heq i.1; rw [hsum_eq u₁ i.1, hsum_eq u₂ i.1, hinl] at hc
    have hsum (u : Fin 1 ⊕ {i : Fin 3 // i ∈ activeBounds ceProb.l ceProb.u x} → ℝ) :
        ∑ k : {i : Fin 3 // i ∈ activeBounds ceProb.l ceProb.u x},
          (if k.1 = i.1 then u (Sum.inr k) else 0) = u (Sum.inr i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · exact fun k _ hki ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hki
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hsum u₁, hsum u₂] at hc; linarith

private lemma ceProb_fullRowRankA : FullRowRankA ceProb.A :=
  ceProb_fullRankActive.fullRowRankA ceProb_feasible

private lemma cePhi_eq (x : EuclideanSpace ℝ (Fin 3)) :
    cePhi x = (1 / 2 : ℝ) * ‖x + ceG0‖ ^ 2 := by simp [cePhi, ceProb]

private lemma cePhi_gradient (x : EuclideanSpace ℝ (Fin 3)) : gradient cePhi x = x + ceG0 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ (x + ceG0)) (x + ceG0) := by
    refine ((hasFDerivAt_id (x + ceG0)).norm_sq.const_mul (1 / 2 : ℝ) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) _
        (x + ceG0)).congr_fderiv ?_
    ext v; simp
  have hcomp : HasFDerivAt cePhi (innerSL ℝ (x + ceG0)) x := by
    have heq : cePhi = (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘
        (fun y ↦ y + ceG0) := by ext y; exact cePhi_eq y
    rw [heq]; simpa using h1.comp x ((hasFDerivAt_id x).add_const ceG0)
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (hcomp.congr_fderiv (by ext v; simp [InnerProductSpace.toDual_apply_apply]))).gradient

private lemma cePhi_hasFDerivAt_grad (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (gradient cePhi)
      (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap x := by
  rw [show gradient cePhi = fun y ↦ y + ceG0 from funext cePhi_gradient]
  exact ((hasFDerivAt_id x).add_const ceG0).congr_fderiv (by ext v i; simp)

private lemma cePhi_continuous : Continuous cePhi := by
  rw [show cePhi = fun x ↦ (1 / 2 : ℝ) * ‖x + ceG0‖ ^ 2 from funext cePhi_eq]
  exact continuous_const.mul ((continuous_id.add continuous_const).norm.pow 2)

private lemma ceOmega_isCompact : IsCompact ceOmega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 30).of_isClosed_subset
    ceOmega_isClosed fun x hx ↦ ?_
  rcases ceOmega_mem_iff.mp hx with ⟨_, ⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 30 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

private lemma cePhi_innerCompactLevelSet {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ceOmega) :
    InnerCompactLevelSet cePhi ceOmega x₀ :=
  ⟨ceOmega_isCompact.of_isClosed_subset
    ((isClosed_le cePhi_continuous continuous_const).inter ceOmega_isClosed) Set.inter_subset_right,
    ⟨x₀, show cePhi x₀ ≤ cePhi x₀ from le_rfl, hx₀⟩⟩

private lemma cePhi_kappaUbg_eq {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ ceOmega)
    (hge : 1 ≤ ‖x₀ + ceG0‖) : kappaUbg cePhi ceOmega x₀ = ‖x₀ + ceG0‖ := by
  rw [kappaUbg_def]
  have hsup : sSup ((fun x ↦ ‖gradient cePhi x‖) '' ({x | cePhi x ≤ cePhi x₀} ∩ ceOmega)) =
      ‖x₀ + ceG0‖ := by
    have hbd : ∀ y ∈ (fun x ↦ ‖gradient cePhi x‖) '' ({x | cePhi x ≤ cePhi x₀} ∩ ceOmega),
        y ≤ ‖x₀ + ceG0‖ := by
      rintro _ ⟨x, ⟨hle, _⟩, rfl⟩
      dsimp only; rw [cePhi_gradient]; simp only [Set.mem_ofPred_eq, cePhi_eq] at hle
      nlinarith [norm_nonneg (x + ceG0), norm_nonneg (x₀ + ceG0)]
    exact le_antisymm
      (csSup_le ⟨‖gradient cePhi x₀‖, x₀, ⟨show cePhi x₀ ≤ cePhi x₀ from le_rfl, hx₀⟩, rfl⟩ hbd)
      (le_csSup ⟨‖x₀ + ceG0‖, hbd⟩
        ⟨x₀, ⟨show cePhi x₀ ≤ cePhi x₀ from le_rfl, hx₀⟩, by dsimp only; rw [cePhi_gradient]⟩)
  rw [hsup, max_eq_right hge]

private lemma ce_norm_one_matrix :
    ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) from by ext v i; simp,
    ContinuousLinearMap.norm_id]

private lemma ce_hessianBoundSeq_one (k : ℕ) :
    hessianBoundSeq (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) k = 2 := by
  rw [hessianBoundSeq_def]; simp only [Finset.sup'_const, ce_norm_one_matrix]; norm_num

private lemma ce_divergentHessianBounds_one :
    DivergentHessianBounds (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [divergentHessianBounds_iff, show (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (hessianBoundSeq (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) k)⁻¹) =
      fun N : ℕ ↦ (N : ℝ) * (2 : ℝ)⁻¹ from by ext N; simp [ce_hessianBoundSeq_one]]
  exact Filter.Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop

private lemma ce_stepQuadModel_one_eq (x s : EuclideanSpace ℝ (Fin 3)) :
    stepQuadModel (x + ceG0) (1 : Matrix (Fin 3) (Fin 3) ℝ) s = cePhi (x + s) - cePhi x := by
  rw [stepQuadModel_apply, show (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin s = s from by
      ext i; simp, cePhi_eq, cePhi_eq, show x + s + ceG0 = (x + ceG0) + s by abel,
    norm_add_sq_real, real_inner_self_eq_norm_sq]; ring

private lemma ce_norm_ofLp_sub_lt_30 {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ceOmega) (hy : y ∈ ceOmega) : ‖(y - x).ofLp‖ < 30 := by
  rcases ceOmega_mem_iff.mp hx with ⟨_, ⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩
  rcases ceOmega_mem_iff.mp hy with ⟨_, ⟨hy0l, hy0u⟩, ⟨hy1l, hy1u⟩, ⟨hy2l, hy2u⟩⟩
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 25)).mpr ?_)
    (by norm_num)
  intro i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    (simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
     constructor <;> linarith)

private lemma ce_trLowerBound_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega) (i : Fin 3) :
    trLowerBound ceL x 30 i = ((ceLReal i - x i : ℝ) : EReal) := by
  rcases ceOmega_mem_iff.mp hx with ⟨_, ⟨h0l, _⟩, ⟨h1l, _⟩, ⟨h2l, _⟩⟩
  rw [trLowerBound_apply, ceL, ← EReal.coe_sub]
  refine max_eq_right (EReal.coe_le_coe_iff.mpr ?_)
  fin_cases i <;> (simp [ceLReal]; linarith)

private lemma ce_trUpperBound_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega) (i : Fin 3) :
    trUpperBound ceU x 30 i = ((ceUReal i - x i : ℝ) : EReal) := by
  rcases ceOmega_mem_iff.mp hx with ⟨_, ⟨_, h0u⟩, ⟨_, h1u⟩, ⟨_, h2u⟩⟩
  rw [trUpperBound_apply, ceU, ← EReal.coe_sub]
  refine min_eq_right (EReal.coe_le_coe_iff.mpr ?_)
  fin_cases i <;> (simp [ceUReal]; linarith)

private lemma ce_trActiveBounds_eq {x s : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega) :
    trActiveBounds ceL ceU x 30 s = activeBounds ceL ceU (x + s) := by
  ext i
  simp only [trActiveBounds_def, mem_activeBounds_iff, ce_trLowerBound_eq hx,
    ce_trUpperBound_eq hx, ceL, ceU, PiLp.add_apply, EReal.coe_eq_coe_iff]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

private lemma ce_inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]; ring

/-! #### Exact 4-Piece Projected Gradient Path Formula -/

private lemma ce_t_order {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    0 < ceT1 δ ∧ ceT1 δ < ceT2 δ ∧ ceT2 δ < ceT3 δ ∧ ceT3 δ < 2 * δ ∧ 2 * δ ≤ 1 / 5 := by
  have hd1 : 0 < 5 + 2 * δ := by linarith
  have hd2 : 0 < 25 + 18 * δ := by linarith
  have hd3 : 0 < 5 + 6 * δ := by linarith
  refine ⟨div_pos (by linarith) hd1, ?_, ?_, ?_, by linarith⟩
  · rw [ceT1, ceT2, div_lt_div_iff₀ hd1 hd2]; nlinarith
  · rw [ceT2, ceT3, div_lt_div_iff₀ hd2 hd3]; nlinarith
  · rw [ceT3, div_lt_iff₀ hd3]; nlinarith

private lemma ce_metricProj_piece1 {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ ceT1 δ) :
    Optimization.metricProj ceOmega (ceX δ - t • ceG δ) = ceX δ - t • ceG δ := by
  have hmul : t * (5 + 2 * δ) ≤ 2 * δ := (le_div_iff₀ (by linarith)).mp ht1
  apply Optimization.metricProj_eq_self; rw [ceOmega_mem_iff]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceX, ceG, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  refine ⟨by ring, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩⟩

private lemma ce_metricProj_piece2 {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (ht1 : ceT1 δ ≤ t) (ht2 : t ≤ ceT2 δ) :
    Optimization.metricProj ceOmega (ceX δ - t • ceG δ) =
      WithLp.toLp 2 ![9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ), 0,
        -(9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ))] := by
  have hm1 : 2 * δ ≤ t * (5 + 2 * δ) := (div_le_iff₀ (by linarith)).mp ht1
  have hm2 : t * (25 + 18 * δ) ≤ 18 * δ := (le_div_iff₀ (by linarith)).mp ht2
  have ht0 : 0 ≤ t := (div_nonneg (by linarith) (by linarith)).trans ht1
  symm; rw [Optimization.eq_metricProj_iff ceOmega_nonempty ceOmega_isClosed ceOmega_convex]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [ceOmega_mem_iff]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨by ring, ⟨by nlinarith, by nlinarith⟩, ⟨le_rfl, by norm_num⟩,
      ⟨by nlinarith, by nlinarith⟩⟩
  · have hw' := ceOmega_mem_iff.mp hw; rw [ce_inner_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceX, ceG, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hid :
        (4 / 5 * δ - t * (1 + 4 / 5 * δ) - (9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ))) *
            (w 0 - (9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ))) +
          (1 / 5 * δ - t * (1 / 2 + 1 / 5 * δ) - 0) * (w 1 - 0) +
          (-δ - t * (-3 / 2 - δ) - -(9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ))) *
            (w 2 - -(9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ))) =
        (t * (5 + 2 * δ) - 2 * δ) / 20 * (w 0 + w 1 + w 2) -
          3 * ((t * (5 + 2 * δ) - 2 * δ) / 20) * w 1 := by ring
    rw [hid, hw'.1]; nlinarith

private lemma ce_metricProj_piece3 {δ t : ℝ} (h0 : 0 ≤ δ) (ht2 : ceT2 δ ≤ t) (ht3 : t ≤ ceT3 δ) :
    Optimization.metricProj ceOmega (ceX δ - t • ceG δ) = 0 := by
  have hm2 : 18 * δ ≤ t * (25 + 18 * δ) := (div_le_iff₀ (by linarith)).mp ht2
  have hm3 : t * (5 + 6 * δ) ≤ 6 * δ := (le_div_iff₀ (by linarith)).mp ht3
  symm; rw [Optimization.eq_metricProj_iff ceOmega_nonempty ceOmega_isClosed ceOmega_convex]
  refine ⟨ceOmega_zero_mem, fun w hw ↦ ?_⟩
  have hw' := ceOmega_mem_iff.mp hw; rw [ce_inner_eq]
  simp only [sub_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceX, ceG, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hid :
      (4 / 5 * δ - t * (1 + 4 / 5 * δ)) * w 0 + (1 / 5 * δ - t * (1 / 2 + 1 / 5 * δ)) * w 1 +
        (-δ - t * (-3 / 2 - δ)) * w 2 = (4 / 5 * δ - t * (1 + 4 / 5 * δ)) * (w 0 + w 1 + w 2) +
        (t * (5 + 6 * δ) - 6 * δ) / 10 * w 1 + (t * (25 + 18 * δ) - 18 * δ) / 10 * w 2 := by ring
  rw [hid, hw'.1]; nlinarith

private lemma ce_metricProj_piece4 {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (ht3 : ceT3 δ ≤ t) (ht4 : t ≤ 2) :
    Optimization.metricProj ceOmega (ceX δ - t • ceG δ) =
      WithLp.toLp 2 ![3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ),
        -(3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ)), 0] := by
  have hm3 : 6 * δ ≤ t * (5 + 6 * δ) := (div_le_iff₀ (by linarith)).mp ht3
  have ht0 : 0 ≤ t := (div_nonneg (by linarith) (by linarith)).trans ht3
  have hd_nonneg : 0 ≤ t * (3 + 2 * δ) - 2 * δ := by nlinarith
  symm; rw [Optimization.eq_metricProj_iff ceOmega_nonempty ceOmega_isClosed ceOmega_convex]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [ceOmega_mem_iff]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨by ring, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by norm_num, le_rfl⟩⟩
  · have hw' := ceOmega_mem_iff.mp hw; rw [ce_inner_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceX, ceG, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hid :
        (4 / 5 * δ - t * (1 + 4 / 5 * δ) - (3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ))) *
            (w 0 - (3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ))) +
          (1 / 5 * δ - t * (1 / 2 + 1 / 5 * δ) - -(3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ))) *
            (w 1 - -(3 / 10 * δ - t * (1 / 4 + 3 / 10 * δ))) +
          (-δ - t * (-3 / 2 - δ) - 0) * (w 2 - 0) =
        -((t * (3 + 2 * δ) - 2 * δ) / 4) * (w 0 + w 1 + w 2) +
          3 * ((t * (3 + 2 * δ) - 2 * δ) / 4) * w 2 := by ring
    rw [hid, hw'.1]; nlinarith

private lemma ce_metricProj_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) :
    Optimization.metricProj ceOmega (ceX δ - ceG δ) = ceYStar := by
  have ht3 : ceT3 δ ≤ 1 := by rw [ceT3, div_le_one (by linarith)]; linarith
  simpa only [one_smul] using (ce_metricProj_piece4 h0 h1 ht3 (by norm_num)).trans (by
    ext i; fin_cases i <;> simp [ceYStar]; ring)

private lemma ce_projGradPath_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) :
    projGradPath ceOmega (ceX δ) (ceG δ) 1 = ceYStar - ceX δ := by
  rw [projGradPath_def, one_smul, ce_metricProj_one h0 h1]

private lemma ce_projGradPath_norm_le_30 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega)
    (g : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ‖(projGradPath ceOmega x g τ).ofLp‖ ≤ 30 :=
  (ce_norm_ofLp_sub_lt_30 hx
    (Optimization.metricProj_mem ceOmega_nonempty ceOmega_isClosed ceOmega_convex _)).le

/-! #### Model Values, First Local Minimizers, and Reduced Gradients -/

private lemma ce_norm_sq_ceG (δ : ℝ) :
    ‖ceG δ‖ ^ 2 = 7 / 2 + 24 / 5 * δ + 42 / 25 * δ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, ceG, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
private lemma ce_norm_sq_projGradPath_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10) :
    projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 = 1 / 8 + 3 / 10 * δ + 42 / 25 * δ ^ 2 := by
  rw [projGradNorm_def, ce_projGradPath_one h0 h1, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, ceYStar, ceX,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring
private lemma cePhi_ceX (δ : ℝ) : cePhi (ceX δ) = 7 / 4 + 12 / 5 * δ + 21 / 25 * δ ^ 2 := by
  rw [cePhi_eq, ceG_eq, ce_norm_sq_ceG]; ring
private lemma cePhi_zero : cePhi 0 = 7 / 4 := by
  have h0 : ceX 0 = 0 := by ext i; fin_cases i <;> simp [ceX]
  rw [← h0, cePhi_ceX]; norm_num
private lemma ce_projGradModel_eq {δ t : ℝ} :
    projGradModel ceOmega (ceX δ) (ceG δ) 1 t =
      cePhi (Optimization.metricProj ceOmega (ceX δ - t • ceG δ)) - cePhi (ceX δ) := by
  rw [projGradModel_def, ← ceG_eq δ, ce_stepQuadModel_one_eq, projGradPath_def, add_sub_cancel]
private lemma ce_activeBounds_zero :
    activeBounds ceL ceU (0 : EuclideanSpace ℝ (Fin 3)) = {1, 2} := by
  ext i; simp only [mem_activeBounds_iff, ceL, ceU, EReal.coe_eq_coe_iff, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases i <;> simp [ceLReal, ceUReal]
private lemma ce_activeBounds_piece4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 11) :
    activeBounds ceL ceU (WithLp.toLp 2 ![-a, a, 0]) = {2} := by
  ext i; simp only [mem_activeBounds_iff, ceL, ceU, EReal.coe_eq_coe_iff, Finset.mem_singleton]
  fin_cases i <;> simp [ceLReal, ceUReal] <;> constructor <;> linarith
private lemma ce_tangentActProj_pair (g : EuclideanSpace ℝ (Fin 3)) :
    tangentActProj ceA ({1, 2} : Finset (Fin 3)) g = 0 := by
  have hbot : tangentSubspaceOfAct ceA ({1, 2} : Finset (Fin 3)) = ⊥ := by
    ext d; simp only [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff, Finset.mem_insert,
      Finset.mem_singleton, Submodule.mem_bot]
    refine ⟨fun ⟨hsum, hact⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : d 1 = 0 := hact 1 (Or.inl rfl); have h2 : d 2 = 0 := hact 2 (Or.inr rfl)
    ext i; fin_cases i <;> simp [h1, h2]; linarith
  have hmem := tangentActProj_mem ceA ({1, 2} : Finset (Fin 3)) g
  rwa [hbot, Submodule.mem_bot] at hmem
private lemma ce_tangentActProj_eq_of_orth {act : Finset (Fin 3)}
    {g w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tangentSubspaceOfAct ceA act)
    (horth : ∀ d ∈ tangentSubspaceOfAct ceA act, ⟪g - w, d⟫_ℝ = 0) :
    tangentActProj ceA act g = w := by
  have hz : tangentActProj ceA act (g - w) = 0 := by
    have hsq := inner_self_tangentActProj_eq_norm_sq ceA act (g - w)
    rw [horth _ (tangentActProj_mem ceA act _)] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
  calc tangentActProj ceA act g = tangentActProj ceA act (w + (g - w)) := by abel_nf
    _ = tangentActProj ceA act w + tangentActProj ceA act (g - w) := map_add _ _ _
    _ = w := by rw [tangentActProj_eq_self_of_mem hw, hz, add_zero]
private lemma ce_tangentActProj_singleton_two (δ : ℝ) :
    tangentActProj ceA ({2} : Finset (Fin 3)) (ceG δ) =
      WithLp.toLp 2 ![1 / 4 + 3 / 10 * δ, -(1 / 4 + 3 / 10 * δ), 0] := by
  apply ce_tangentActProj_eq_of_orth
  · rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff]
    refine ⟨by simp, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp⟩
  · intro d hd; rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff] at hd
    have hd2 : d 2 = 0 := hd.2 2 (Finset.mem_singleton_self 2)
    have hd0 : d 0 = -d 1 := by linarith [hd.1, hd2]
    rw [ce_inner_eq]
    simp only [PiLp.sub_apply, ceG, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hd0, hd2]; ring

/-! ### Verified Refutations of `eq:nested_active_sets` and Lemmas 1--3 -/

/-- Case-2 refutation of `eq:nested_active_sets` and Lemma 1
(`lemma:non_increasing_reduced_gradient_norm`). -/
theorem refute_eq_nested_active_sets_and_lemma1 :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ Δ t t' : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      let g₀ := gradient φ x₀
      0 < μ ∧ 0 < Δ ∧ x₀ ∈ Ω ∧ 0 < t ∧ t < t' ∧
        ‖(projGradPath Ω x₀ g₀ t).ofLp‖ ≤ Δ ∧ ‖(projGradPath Ω x₀ g₀ t').ofLp‖ ≤ Δ ∧
        FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω x₀ ∧
        ¬ (pathActiveBounds P.l P.u x₀ Δ Ω g₀ t ⊆ pathActiveBounds P.l P.u x₀ Δ Ω g₀ t') ∧
        ¬ (pathTangentSubspace P.A P.l P.u x₀ Δ Ω g₀ t' ≤
            pathTangentSubspace P.A P.l P.u x₀ Δ Ω g₀ t) ∧
        ‖pathReducedGrad P.A P.l P.u x₀ Δ Ω g₀ t‖ <
          ‖pathReducedGrad P.A P.l P.u x₀ Δ Ω g₀ t'‖ := by
  let δ : ℝ := 1 / 100; let t : ℝ := 4 / 5 * δ; let t' : ℝ := 1
  have h0 : 0 < δ := by norm_num [δ]
  have h1 : δ ≤ 1 / 10 := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0.le h1
  have hg₀ : gradient cePhi (ceX δ) = ceG δ := by rw [cePhi_gradient, ceG_eq]
  have hact_t : pathActiveBounds ceL ceU (ceX δ) 30 ceOmega (ceG δ) t = {1, 2} := by
    rw [pathActiveBounds_def, projGradPath_def,
      ce_metricProj_piece3 h0.le (by simp only [ceT2, δ, t]; norm_num)
        (by simp only [ceT3, δ, t]; norm_num),
      ce_trActiveBounds_eq hx₀, add_sub_cancel, ce_activeBounds_zero]
  have hact_t' : pathActiveBounds ceL ceU (ceX δ) 30 ceOmega (ceG δ) t' = {2} := by
    rw [pathActiveBounds_def, ce_projGradPath_one h0.le h1, ce_trActiveBounds_eq hx₀,
      add_sub_cancel, ceYStar_eq]
    exact ce_activeBounds_piece4 (a := 1 / 4) (by norm_num) (by norm_num)
  have hzt : pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t = 0 := by
    rw [pathReducedGrad_def, hact_t]; exact ce_tangentActProj_pair (ceG δ)
  have hzt' : pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t' =
      WithLp.toLp 2 ![1 / 4 + 3 / 10 * δ, -(1 / 4 + 3 / 10 * δ), 0] := by
    rw [pathReducedGrad_def, hact_t']; exact ce_tangentActProj_singleton_two δ
  refine ⟨ceProb, 0, 1, 30, t, t', ceX δ, ?_⟩
  dsimp only
  rw [ceOmega_def_eq, cePhi_def_eq, ceProb_A_eq, ceProb_l_eq, ceProb_u_eq, hg₀]
  refine ⟨one_pos, by norm_num, hx₀, by norm_num [t, δ], by norm_num [t, t', δ], ?_, ?_,
    ceProb_functionsC2, ceProb_fullRowRankA, ceProb_feasible, ceProb_fullRankActive,
    cePhi_innerCompactLevelSet hx₀, ?_, ?_, ?_⟩
  · exact ce_projGradPath_norm_le_30 hx₀ (ceG δ) t
  · exact ce_projGradPath_norm_le_30 hx₀ (ceG δ) t'
  · rw [hact_t, hact_t']; intro hsub; exact absurd (hsub (Finset.mem_insert_self 1 {2})) (by decide)
  · rw [pathTangentSubspace_def, pathTangentSubspace_def, hact_t, hact_t']; intro hle
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    have hv : v ∈ tangentSubspaceOfAct ceA ({2} : Finset (Fin 3)) := by
      rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff]
      exact ⟨by simp [v], fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp [v]⟩
    have hv' := (mem_tangentSubspaceOfAct_iff.mp (hle hv)).2 1 (by simp)
    simp [v] at hv'
  · rw [hzt, hzt', norm_zero, norm_pos_iff]; intro heq
    have h0' := congrFun (congrArg WithLp.ofLp heq) 0; simp [δ] at h0'; norm_num at h0'

/-- Case-2 refutation of Lemma 2 (`lemma:majoration_reduced_gradient_norm`). -/
theorem refute_lemma2_majoration_reduced_gradient_norm :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ Δ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      let g₀ := gradient φ x₀
      let h₀ := projGradNorm Ω x₀ g₀
      let t₁ := h₀ / (2 * kappaUbg φ Ω x₀)
      0 < μ ∧ 0 < Δ ∧ x₀ ∈ Ω ∧ 0 < h₀ ∧
        FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω x₀ ∧
        ‖pathReducedGrad P.A P.l P.u x₀ Δ Ω g₀ t₁‖ < h₀ / 2 := by
  let δ : ℝ := 1 / 10; have h0 : 0 ≤ δ := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0 (by norm_num [δ])
  have hg₀ : gradient cePhi (ceX δ) = ceG δ := by rw [cePhi_gradient, ceG_eq]
  have hgnorm_sq : ‖ceX δ + ceG0‖ ^ 2 = 39968 / 10000 := by
    rw [ceG_eq, ce_norm_sq_ceG]; norm_num [δ]
  have hkap : kappaUbg cePhi ceOmega (ceX δ) = ‖ceX δ + ceG0‖ :=
    cePhi_kappaUbg_eq hx₀ (by nlinarith [norm_nonneg (ceX δ + ceG0)])
  have hh_sq : projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 = 1718 / 10000 := by
    rw [ce_norm_sq_projGradPath_one h0 (by norm_num [δ])]; norm_num [δ]
  have hh_pos : 0 < projGradNorm ceOmega (ceX δ) (ceG δ) := by
    nlinarith [norm_nonneg (projGradPath ceOmega (ceX δ) (ceG δ) 1),
      projGradNorm_def ceOmega (ceX δ) (ceG δ)]
  let t₁ := projGradNorm ceOmega (ceX δ) (ceG δ) / (2 * kappaUbg cePhi ceOmega (ceX δ))
  have ht₁_sq : t₁ ^ 2 = 1718 / (4 * 39968) := by
    dsimp only [t₁]; rw [hkap, div_pow, mul_pow, hh_sq, hgnorm_sq]; ring
  have ht₁_nn : 0 ≤ t₁ := div_nonneg hh_pos.le (by rw [hkap]; positivity)
  have ht2_le : ceT2 δ ≤ t₁ := by
    have hsq : (ceT2 δ) ^ 2 ≤ t₁ ^ 2 := by rw [ht₁_sq]; simp only [ceT2, δ]; norm_num
    nlinarith [show (0 : ℝ) ≤ ceT2 δ by simp only [ceT2, δ]; norm_num, ht₁_nn]
  have ht₁_le : t₁ ≤ ceT3 δ := by
    have hsq : t₁ ^ 2 ≤ (ceT3 δ) ^ 2 := by rw [ht₁_sq]; simp only [ceT3, δ]; norm_num
    nlinarith [show (0 : ℝ) ≤ ceT3 δ by simp only [ceT3, δ]; norm_num]
  have hz_zero : pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t₁ = 0 := by
    rw [pathReducedGrad_def, pathActiveBounds_def, projGradPath_def,
      ce_metricProj_piece3 h0 ht2_le ht₁_le, ce_trActiveBounds_eq hx₀, add_sub_cancel,
      ce_activeBounds_zero]
    exact ce_tangentActProj_pair (ceG δ)
  refine ⟨ceProb, 0, 1, 30, ceX δ, ?_⟩
  dsimp only; rw [ceOmega_def_eq, cePhi_def_eq, ceProb_A_eq, ceProb_l_eq, ceProb_u_eq, hg₀]
  exact ⟨one_pos, by norm_num, hx₀, hh_pos, ceProb_functionsC2, ceProb_fullRowRankA,
    ceProb_feasible, ceProb_fullRankActive, cePhi_innerCompactLevelSet hx₀,
    by rw [show projGradNorm ceOmega (ceX δ) (ceG δ) / (2 * kappaUbg cePhi ceOmega (ceX δ)) = t₁
      from rfl, hz_zero, norm_zero]; linarith⟩

/-- Case-2 refutation of Lemma 3 (`lemma:bound_model_proj_grad_path`). -/
theorem refute_lemma3_bound_model_proj_grad_path :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ Δ t₃ t : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)) (H₀ : Matrix (Fin 3) (Fin 3) ℝ),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      let g₀ := gradient φ x₀
      let α := ‖pathReducedGrad P.A P.l P.u x₀ Δ Ω g₀ t₃‖
      let t₄ := min t₃ (α ^ 2 / (2 * (kappaUbg φ Ω x₀) ^ 2 *
        (‖H₀.toEuclideanLin.toContinuousLinearMap‖ + 1)))
      let ψ := projGradModel Ω x₀ g₀ H₀
      0 < μ ∧ 0 < Δ ∧ x₀ ∈ Ω ∧ H₀.IsSymm ∧ 0 < t₃ ∧ 0 < α ∧ t ∈ Set.Icc 0 t₄ ∧
        FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω x₀ ∧
        DifferentiableAt ℝ ψ t ∧
        -(α ^ 2) + t₃ * (kappaUbg φ Ω x₀) ^ 2 * ‖H₀.toEuclideanLin.toContinuousLinearMap‖ <
          deriv ψ t ∧
        -(1 / 2 : ℝ) * α ^ 2 < deriv ψ t := by
  let δ : ℝ := 1 / 1000; let t₃ : ℝ := 2 * δ; let t : ℝ := 4 / 5 * δ
  have h0 : 0 < δ := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0.le (by norm_num [δ])
  have hg₀ : gradient cePhi (ceX δ) = ceG δ := by rw [cePhi_gradient, ceG_eq]
  have hz_t₃ : pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t₃ =
      WithLp.toLp 2 ![1 / 4 + 3 / 10 * δ, -(1 / 4 + 3 / 10 * δ), 0] := by
    rw [pathReducedGrad_def, pathActiveBounds_def, projGradPath_def,
      ce_metricProj_piece4 h0.le (by norm_num [δ]) (by simp only [ceT3, δ, t₃]; norm_num)
        (by norm_num [t₃, δ]), ce_trActiveBounds_eq hx₀, add_sub_cancel]
    have heq : (WithLp.toLp 2 ![3 / 10 * δ - t₃ * (1 / 4 + 3 / 10 * δ),
        -(3 / 10 * δ - t₃ * (1 / 4 + 3 / 10 * δ)), 0] : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 ![-(1 / 5 * δ + 3 / 5 * δ ^ 2), 1 / 5 * δ + 3 / 5 * δ ^ 2, 0] := by
      ext i; fin_cases i; exacts [by simp [t₃]; ring, by simp [t₃]; ring, by simp]
    rw [heq, ce_activeBounds_piece4 (by norm_num [δ]) (by norm_num [δ])]
    exact ce_tangentActProj_singleton_two δ
  have hα_sq : ‖pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t₃‖ ^ 2 =
      2 * (1 / 4 + 3 / 10 * δ) ^ 2 := by
    rw [hz_t₃, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hα_pos : 0 < ‖pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t₃‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at hα_sq; norm_num [δ] at hα_sq
  have hgnorm_sq : ‖ceX δ + ceG0‖ ^ 2 = 7 / 2 + 24 / 5 * δ + 42 / 25 * δ ^ 2 := by
    rw [ceG_eq, ce_norm_sq_ceG]
  have hkap : kappaUbg cePhi ceOmega (ceX δ) = ‖ceX δ + ceG0‖ :=
    cePhi_kappaUbg_eq hx₀ (by nlinarith [norm_nonneg (ceX δ + ceG0), show δ = 1 / 1000 from rfl])
  have ht4_eq : min t₃ (‖pathReducedGrad ceA ceL ceU (ceX δ) 30 ceOmega (ceG δ) t₃‖ ^ 2 /
      (2 * (kappaUbg cePhi ceOmega (ceX δ)) ^ 2 *
        (‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap‖ + 1))) = t₃ := by
    refine min_eq_left ?_
    rw [hα_sq, hkap, hgnorm_sq, ce_norm_one_matrix, le_div_iff₀ (by norm_num [δ])]; norm_num [t₃, δ]
  have hconst_ev : projGradModel ceOmega (ceX δ) (ceG δ) 1 =ᶠ[𝓝 t]
      fun _ ↦ cePhi 0 - cePhi (ceX δ) := by
    filter_upwards [(isOpen_Ioo (a := ceT2 δ) (b := ceT3 δ)).mem_nhds
      (by simp only [Set.mem_Ioo, ceT2, ceT3, t, δ]; constructor <;> norm_num)] with τ hτ
    rw [ce_projGradModel_eq, ce_metricProj_piece3 h0.le hτ.1.le hτ.2.le]
  have hderiv : HasDerivAt (projGradModel ceOmega (ceX δ) (ceG δ) 1) 0 t :=
    (hasDerivAt_const t (cePhi 0 - cePhi (ceX δ))).congr_of_eventuallyEq hconst_ev
  refine ⟨ceProb, 0, 1, 30, t₃, t, ceX δ, 1, ?_⟩
  dsimp only
  rw [ceOmega_def_eq, cePhi_def_eq, ceProb_A_eq, ceProb_l_eq, ceProb_u_eq, hg₀, ht4_eq,
    hderiv.deriv]
  refine ⟨one_pos, by norm_num, hx₀, Matrix.isSymm_one, by norm_num [t₃, δ], hα_pos,
    ⟨by norm_num [t, δ], by norm_num [t, t₃, δ]⟩, ceProb_functionsC2, ceProb_fullRowRankA,
    ceProb_feasible, ceProb_fullRankActive, cePhi_innerCompactLevelSet hx₀, hderiv.differentiableAt,
    by rw [hα_sq, hkap, hgnorm_sq, ce_norm_one_matrix]; norm_num [t₃, δ],
    by rw [hα_sq]; norm_num [δ]⟩

/-! #### First Local Minimizers, Non-Vacuity, and Theorem 1 Refutation -/

private lemma ceX_zero : ceX 0 = 0 := by ext i; fin_cases i <;> simp [ceX]
private lemma ceG_zero : ceG 0 = ceG0 := by rw [← ceG_eq 0, ceX_zero, zero_add]

private lemma cePhi_ceYStar : cePhi ceYStar = 27 / 16 := by
  rw [cePhi_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.add_apply, ceYStar, ceG0,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; norm_num

private lemma ce_inner_ceYStar_grad_nonneg {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ ceOmega) :
    0 ≤ ⟪ceYStar + ceG0, w - ceYStar⟫_ℝ := by
  rcases ceOmega_mem_iff.mp hw with ⟨hsum, _, _, ⟨_, hw2u⟩⟩
  rw [ce_inner_eq]; simp only [PiLp.add_apply, PiLp.sub_apply]
  have hid : (ceYStar 0 + ceG0 0) * (w 0 - ceYStar 0) + (ceYStar 1 + ceG0 1) * (w 1 - ceYStar 1) +
      (ceYStar 2 + ceG0 2) * (w 2 - ceYStar 2) = 3 / 4 * (w 0 + w 1 + w 2) - 9 / 4 * w 2 := by
    simp only [ceYStar, ceG0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  rw [hid, hsum]; linarith

private lemma ce_projGradPath_ceYStar {t : ℝ} (ht : 0 ≤ t) :
    projGradPath ceOmega ceYStar (ceYStar + ceG0) t = 0 := by
  rw [projGradPath_def, sub_eq_zero]
  symm; rw [Optimization.eq_metricProj_iff ceOmega_nonempty ceOmega_isClosed ceOmega_convex]
  refine ⟨ceOmega_ceYStar_mem, fun w hw ↦ ?_⟩
  rw [show ceYStar - t • (ceYStar + ceG0) - ceYStar = -(t • (ceYStar + ceG0)) by abel,
    inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg ht (ce_inner_ceYStar_grad_nonneg hw)
private lemma ce_isFirstLocalMinTR_ceYStar {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsFirstLocalMinTR ceOmega ceYStar (ceYStar + ceG0) 1 Δ 0 := by
  rw [isFirstLocalMinTR_def]
  refine ⟨⟨le_rfl, by simp [ce_projGradPath_ceYStar le_rfl, hΔ]⟩, ?_,
    fun _ ⟨ht, _⟩ hlt ↦ by linarith⟩
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp [projGradModel_def, ce_projGradPath_ceYStar hτ.1, ce_projGradPath_ceYStar le_rfl]
private lemma ce_not_isLocalMinOn_of_strictAnti {f : ℝ → ℝ} {S : Set ℝ} {t tMax : ℝ}
    (hS : ∀ u ∈ Set.Icc t tMax, u ∈ S) (hlt : t < tMax)
    (hanti : ∀ u, t < u → u ≤ tMax → f u < f t) : ¬ IsLocalMinOn f S t := by
  intro hmin
  obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  let τ : ℝ := min tMax (t + ε / 2)
  have hτ_mem : τ ∈ Set.Icc t tMax := ⟨le_min hlt.le (by linarith), min_le_left _ _⟩
  have hdist : dist τ t < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_mem.1)]
    linarith [min_le_right tMax (t + ε / 2)]
  exact absurd (hle hdist (hS τ hτ_mem))
    (not_le_of_gt (hanti τ (lt_min hlt (by linarith)) hτ_mem.2))
private lemma ce_metricProj_zero_eq {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Optimization.metricProj ceOmega (0 - t • ceG0) = WithLp.toLp 2 ![-(t / 4), t / 4, 0] := by
  have ht3 : ceT3 0 ≤ t := by simp only [ceT3]; norm_num; exact ht0
  have h := ce_metricProj_piece4 le_rfl (by norm_num) ht3 ht2
  rw [ceX_zero, ceG_zero] at h; refine h.trans ?_
  ext i; fin_cases i; exacts [by simp; ring, by simp; ring, by simp]
private lemma ce_projGradModel_zero_eq {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    projGradModel ceOmega 0 ceG0 1 t = (t ^ 2 - 2 * t) / 16 := by
  rw [← ceX_zero, ← ceG_zero, ce_projGradModel_eq, ceX_zero, ceG_zero,
    ce_metricProj_zero_eq ht0 ht2, cePhi_zero, cePhi_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.add_apply, ceG0, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring
private lemma ce_isFirstLocalMinTR_zero : IsFirstLocalMinTR ceOmega 0 ceG0 1 30 1 := by
  rw [isFirstLocalMinTR_def]
  refine ⟨⟨by norm_num, ce_projGradPath_norm_le_30 ceOmega_zero_mem ceG0 1⟩, ?_, ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2)] with τ hτ _
    rw [ce_projGradModel_zero_eq hτ.1.le hτ.2.le,
      ce_projGradModel_zero_eq zero_le_one (by norm_num)]
    nlinarith [sq_nonneg (τ - 1)]
  · rintro t ⟨ht0, _⟩ hlt
    refine ce_not_isLocalMinOn_of_strictAnti (tMax := 1)
      (fun u hu ↦ ⟨ht0.trans hu.1, ce_projGradPath_norm_le_30 ceOmega_zero_mem ceG0 u⟩) hlt
      fun u htu hu1 ↦ ?_
    rw [ce_projGradModel_zero_eq (ht0.trans htu.le) (hu1.trans (by norm_num)),
      ce_projGradModel_zero_eq ht0 (hlt.le.trans (by norm_num))]
    nlinarith
private lemma ce_projGradModel_piece1 {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ ceT1 δ) :
    projGradModel ceOmega (ceX δ) (ceG δ) 1 t =
      (1 / 2 : ℝ) * (1 - t) ^ 2 * ‖ceG δ‖ ^ 2 - cePhi (ceX δ) := by
  rw [ce_projGradModel_eq, ce_metricProj_piece1 h0 h1 ht0 ht1, cePhi_eq]
  have heq : ceX δ - t • ceG δ + ceG0 = (1 - t) • ceG δ := by
    rw [sub_add_eq_add_sub, ceG_eq, sub_smul, one_smul]
  have ht_lt1 : t ≤ 1 := ht1.trans (by rw [ceT1, div_le_one (by linarith)]; linarith)
  rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]; ring
private lemma ce_projGradModel_piece2 {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 10)
    (ht1 : ceT1 δ ≤ t) (ht2 : t ≤ ceT2 δ) :
    projGradModel ceOmega (ceX δ) (ceG δ) 1 t =
      let u := 9 / 10 * δ - t * (5 / 4 + 9 / 10 * δ)
      u ^ 2 + 5 / 2 * u + 7 / 4 - cePhi (ceX δ) := by
  rw [ce_projGradModel_eq, ce_metricProj_piece2 h0 h1 ht1 ht2, cePhi_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.add_apply, ceG0, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]; ring
private lemma ce_projGradModel_strictAnti {δ a b : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ceT2 δ) :
    projGradModel ceOmega (ceX δ) (ceG δ) 1 b <
      projGradModel ceOmega (ceX δ) (ceG δ) 1 a := by
  have p1 : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ ceT1 δ →
      projGradModel ceOmega (ceX δ) (ceG δ) 1 y <
        projGradModel ceOmega (ceX δ) (ceG δ) 1 x := fun {x y} hx hxy hy ↦ by
    rw [ce_projGradModel_piece1 h0.le h1 hx (hxy.le.trans hy),
      ce_projGradModel_piece1 h0.le h1 (hx.trans hxy.le) hy]
    have hgn : 0 < ‖ceG δ‖ ^ 2 := by rw [ce_norm_sq_ceG]; nlinarith
    have hy1 : y < 1 := hy.trans_lt (by rw [ceT1, div_lt_one (by linarith)]; linarith)
    nlinarith [show (1 - y) ^ 2 < (1 - x) ^ 2 by nlinarith]
  have p2 : ∀ {x y : ℝ}, ceT1 δ ≤ x → x < y → y ≤ ceT2 δ →
      projGradModel ceOmega (ceX δ) (ceG δ) 1 y <
        projGradModel ceOmega (ceX δ) (ceG δ) 1 x := fun {x y} hx hxy hy ↦ by
    rw [ce_projGradModel_piece2 h0.le h1 hx (hxy.le.trans hy),
      ce_projGradModel_piece2 h0.le h1 (hx.trans hxy.le) hy]
    dsimp only
    have hm : y * (25 + 18 * δ) ≤ 18 * δ := (le_div_iff₀ (by linarith)).mp hy
    have hub : 0 ≤ 9 / 10 * δ - y * (5 / 4 + 9 / 10 * δ) := by linarith
    have hlt : 9 / 10 * δ - y * (5 / 4 + 9 / 10 * δ) <
        9 / 10 * δ - x * (5 / 4 + 9 / 10 * δ) := by nlinarith
    nlinarith
  rcases le_or_gt b (ceT1 δ) with hbc | hbc
  · exact p1 ha hab hbc
  · rcases le_or_gt (ceT1 δ) a with hac | hac
    · exact p2 hac hab hb
    · exact (p2 le_rfl hbc hb).trans (p1 ha hac le_rfl)
private lemma ce_isFirstLocalMinTR_ceX {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    IsFirstLocalMinTR ceOmega (ceX δ) (ceG δ) 1 30 (ceT2 δ) := by
  have hx₀ := ceOmega_ceX_mem h0.le h1; have hord := ce_t_order h0 h1
  rw [isFirstLocalMinTR_def]
  refine ⟨⟨hord.1.le.trans hord.2.1.le, ce_projGradPath_norm_le_30 hx₀ (ceG δ) (ceT2 δ)⟩, ?_, ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [(isOpen_Ioo (a := 0) (b := ceT3 δ)).mem_nhds
      ⟨by linarith [hord.1, hord.2.1], hord.2.2.1⟩] with τ hτ hτS
    rcases le_or_gt τ (ceT2 δ) with hle | hlt
    · rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · exact (ce_projGradModel_strictAnti h0 h1 hτS.1 hlt' le_rfl).le
    · rw [ce_projGradModel_eq, ce_projGradModel_eq, ce_metricProj_piece3 h0.le hlt.le hτ.2.le,
        ce_metricProj_piece3 h0.le le_rfl hord.2.2.1.le]
  · rintro t ⟨ht0, _⟩ hlt
    exact ce_not_isLocalMinOn_of_strictAnti (tMax := ceT2 δ)
      (fun u hu ↦ ⟨ht0.trans hu.1, ce_projGradPath_norm_le_30 hx₀ (ceG δ) u⟩) hlt
      fun u htu hu2 ↦ ce_projGradModel_strictAnti h0 h1 ht0 htu hu2
private lemma ce_isValidBasicTRUpdate_iff (c : TRConstants) (Δk ρk Δnext : ℝ) :
    IsValidBasicTRUpdate c Δk ρk Δnext ↔
      if c.eta2 ≤ ρk then Δk ≤ Δnext
      else if c.eta1 ≤ ρk then c.gamma2 * Δk ≤ Δnext ∧ Δnext ≤ Δk
      else c.gamma1 * Δk ≤ Δnext ∧ Δnext ≤ c.gamma2 * Δk := Iff.rfl
private noncomputable def ceConsts : TRConstants :=
  ⟨1 / 4, 3 / 4, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
private noncomputable def ceTrace1X (δ : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => ceX δ | 1 => 0 | _ + 2 => ceYStar
private noncomputable def ceTrace1S (δ : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => -ceX δ | 1 => ceYStar | _ + 2 => 0
private noncomputable def ceTrace1TC (δ : ℝ) : ℕ → ℝ
  | 0 => ceT2 δ | 1 => 1 | _ + 2 => 0
private noncomputable def ceTrace1Delta : ℕ → ℝ :=
  fun k ↦ if k ≤ 2 then 30 else 30 * (1 / 2 : ℝ) ^ (k - 2)
private lemma ceTrace1Delta_pos (k : ℕ) : 0 < ceTrace1Delta k := by
  dsimp only [ceTrace1Delta]; split_ifs <;> positivity
private lemma ceTrace1_s_feasible {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) (k : ℕ) :
    ceTrace1X δ k + ceTrace1S δ k ∈ linearPolyhedron ceProb.A ceProb.b ceProb.l ceProb.u ∧
      ‖(ceTrace1S δ k).ofLp‖ ≤ ceTrace1Delta k := by
  rw [ceOmega_def_eq]
  rcases k with _ | _ | k
  · refine ⟨by simp [ceTrace1X, ceTrace1S, ceOmega_zero_mem], ?_⟩
    simpa [ceTrace1S, ceTrace1Delta] using
      (ce_norm_ofLp_sub_lt_30 (ceOmega_ceX_mem h0.le h1) ceOmega_zero_mem).le
  · refine ⟨by simp [ceTrace1X, ceTrace1S, ceOmega_ceYStar_mem], ?_⟩
    simpa [ceTrace1S, ceTrace1Delta] using
      (ce_norm_ofLp_sub_lt_30 ceOmega_zero_mem ceOmega_ceYStar_mem).le
  · refine ⟨by simp [ceTrace1X, ceTrace1S, ceOmega_ceYStar_mem], ?_⟩
    simpa [ceTrace1S] using (ceTrace1Delta_pos (k + 2)).le
private lemma ce_trRatio_ceX {δ : ℝ} (h0 : 0 < δ) :
    trRatio cePhi (gradient cePhi (ceX δ)) 1 (ceX δ) (-ceX δ) = 1 := by
  have hq : stepQuadModel (gradient cePhi (ceX δ)) (1 : Matrix (Fin 3) (Fin 3) ℝ) (-ceX δ) =
      cePhi 0 - cePhi (ceX δ) := by rw [cePhi_gradient, ce_stepQuadModel_one_eq, add_neg_cancel]
  have hne : cePhi 0 - cePhi (ceX δ) ≠ 0 := by rw [cePhi_zero, cePhi_ceX]; nlinarith
  rw [trRatio_def, hq, add_neg_cancel, div_self hne]
private lemma ce_trRatio_zero : trRatio cePhi (gradient cePhi 0) 1 0 ceYStar = 1 := by
  have hq : stepQuadModel (gradient cePhi 0) (1 : Matrix (Fin 3) (Fin 3) ℝ) ceYStar =
      cePhi ceYStar - cePhi 0 := by rw [cePhi_gradient, ce_stepQuadModel_one_eq, zero_add]
  have hne : cePhi ceYStar - cePhi 0 ≠ 0 := by rw [cePhi_ceYStar, cePhi_zero]; norm_num
  rw [trRatio_def, hq, zero_add, div_self hne]

private noncomputable def ceTrace1 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    InnerTRTrace 3 3 0 1 ceProb cePhi ceConsts where
  x := ceTrace1X δ; Δ := ceTrace1Delta; H := fun _ ↦ 1; s := ceTrace1S δ
  sCauchy := ceTrace1S δ; κfcd := 1; κfcd_pos := one_pos; κfcd_le_one := le_rfl
  x0_mem := ceOmega_def_eq.symm ▸ ceOmega_ceX_mem h0.le h1
  Δ0_pos := by simp [ceTrace1Delta]
  H_symm _ := Matrix.isSymm_one
  s_feasible := ceTrace1_s_feasible h0 h1
  sCauchy_feasible := ceTrace1_s_feasible h0 h1
  step_decrease _ := by simp
  x_succ k := by
    rcases k with _ | _ | k
    · simp only [ceTrace1X, ceTrace1S, ceConsts, ce_trRatio_ceX h0]
      rw [ite_eq_left_iff.mpr (by norm_num), add_neg_cancel]
    · simp only [ceTrace1X, ceTrace1S, ceConsts, ce_trRatio_zero]
      rw [ite_eq_left_iff.mpr (by norm_num), zero_add]
    · have hr : trRatio cePhi (gradient cePhi ceYStar) 1 ceYStar 0 = 0 := by simp [trRatio_def]
      simp [ceTrace1X, ceTrace1S, ceConsts, hr]
  Δ_succ k := by
    rcases k with _ | _ | k
    · dsimp only [ceTrace1X, ceTrace1S]; rw [ce_trRatio_ceX h0, ce_isValidBasicTRUpdate_iff]
      simp [ceConsts, ceTrace1Delta]; norm_num
    · dsimp only [ceTrace1X, ceTrace1S]; rw [ce_trRatio_zero, ce_isValidBasicTRUpdate_iff]
      simp [ceConsts, ceTrace1Delta]; norm_num
    · have hr : trRatio cePhi (gradient cePhi ceYStar) 1 ceYStar 0 = 0 := by simp [trRatio_def]
      dsimp only [ceTrace1X, ceTrace1S]; rw [hr, ce_isValidBasicTRUpdate_iff]
      simp only [ceConsts, show ¬ ((3 / 4 : ℝ) ≤ 0) by norm_num,
        show ¬ ((1 / 4 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
      have hhalf : ceTrace1Delta (k + 3) = (1 / 2 : ℝ) * ceTrace1Delta (k + 2) := by
        rcases k with _ | k
        · simp [ceTrace1Delta]; ring
        · simp only [ceTrace1Delta, show ¬ (k + 4 ≤ 2) by omega, show ¬ (k + 3 ≤ 2) by omega,
            ↓reduceIte]; rw [show k + 4 - 2 = (k + 3 - 2) + 1 by omega, pow_succ]; ring
      rw [hhalf]; exact ⟨by linarith [(ceTrace1Delta_pos (k + 2)).le], le_rfl⟩

private lemma ceTrace1_prop {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    HessianNormVsDecrease cePhi (ceTrace1X δ) (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∀ k, IsFirstLocalMinTR ceOmega (ceTrace1X δ k) (gradient cePhi (ceTrace1X δ k)) 1
          (ceTrace1Delta k) (ceTrace1TC δ k) ∧
        ceTrace1S δ k = projGradPath ceOmega (ceTrace1X δ k) (gradient cePhi (ceTrace1X δ k))
          (ceTrace1TC δ k)) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hessianNormVsDecrease_iff]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    rcases k with _ | _ | k <;> [omega; omega; simp [ceTrace1X]]
  · rcases k with _ | _ | k
    · simpa [ceTrace1X, ceTrace1TC, ceTrace1Delta, cePhi_gradient, ceG_eq] using
        ⟨ce_isFirstLocalMinTR_ceX h0 h1, by
          rw [ceTrace1S, projGradPath_def,
            ce_metricProj_piece3 h0.le le_rfl (ce_t_order h0 h1).2.2.1.le, zero_sub]⟩
    · simpa [ceTrace1X, ceTrace1TC, ceTrace1Delta, cePhi_gradient] using
        ⟨ce_isFirstLocalMinTR_zero, by
          rw [ceTrace1S, projGradPath_def, one_smul, ← ceX_zero, ← ceG_zero,
            ce_metricProj_one le_rfl (by norm_num), ceX_zero, sub_zero]⟩
    · simpa [ceTrace1X, ceTrace1TC, cePhi_gradient] using
        ⟨ce_isFirstLocalMinTR_ceYStar (ceTrace1Delta_pos (k + 2)).le, by
          rw [ceTrace1S, ce_projGradPath_ceYStar le_rfl]⟩

/-- Joint non-vacuity of Assumptions 1--7 and the inner trust-region trace (`InnerTRTrace`,
`IsFirstLocalMinTR`) on the 3-variable polyhedral CNLS counterexample problem. -/
theorem innerAssumptions_nonvacuous :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ : ℝ)
      (consts : TRConstants)
      (tr : InnerTRTrace 3 3 0 1 P (fun x ↦ augLagrangian P.r P.c x lam μ) consts)
      (tC : ℕ → ℝ),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      0 < μ ∧ FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω (tr.x 0) ∧
        DivergentHessianBounds tr.H ∧ HessianNormVsDecrease φ tr.x tr.H ∧
        (∀ k, IsFirstLocalMinTR Ω (tr.x k) (gradient φ (tr.x k)) (tr.H k) (tr.Δ k) (tC k) ∧
          tr.sCauchy k = projGradPath Ω (tr.x k) (gradient φ (tr.x k)) (tC k)) := by
  let δ : ℝ := 1 / 100
  have h0 : 0 < δ := by norm_num [δ]
  have h1 : δ ≤ 1 / 10 := by norm_num [δ]
  have hprop := ceTrace1_prop h0 h1
  refine ⟨ceProb, 0, 1, ceConsts, ceTrace1 h0 h1, ceTrace1TC δ, ?_⟩
  dsimp only [ceTrace1]
  rw [ceOmega_def_eq, cePhi_def_eq]
  exact ⟨one_pos, ceProb_functionsC2, ceProb_fullRowRankA, ceProb_feasible, ceProb_fullRankActive,
    cePhi_innerCompactLevelSet (ceOmega_ceX_mem h0.le h1), ce_divergentHessianBounds_one,
    hprop.1, hprop.2⟩

/-- Case-2 refutation of Theorem 1 (`eq:bound_step_decrease` and
`eq:bound_successful_step_decrease`) under all standing assumptions, `InnerTRTrace`,
`IsFirstLocalMinTR`, Cauchy step `s₀ = s₀^C`, and exact Gauss--Newton / Hessian `H_k = 1`. -/
theorem refute_theorem1_step_decrease :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ : ℝ)
      (consts : TRConstants)
      (tr : InnerTRTrace 3 3 0 1 P (fun x ↦ augLagrangian P.r P.c x lam μ) consts)
      (tC : ℕ → ℝ),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      let g₀ := gradient φ (tr.x 0)
      let h₀ := projGradNorm Ω (tr.x 0) g₀
      let κmdc := tr.κfcd / (64 * (kappaUbg φ Ω (tr.x 0)) ^ 2)
      let κsdc := consts.eta1 * κmdc
      0 < μ ∧ FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω (tr.x 0) ∧
        DivergentHessianBounds tr.H ∧ HessianNormVsDecrease φ tr.x tr.H ∧
        (∀ k, IsFirstLocalMinTR Ω (tr.x k) (gradient φ (tr.x k)) (tr.H k) (tr.Δ k) (tC k) ∧
          tr.sCauchy k = projGradPath Ω (tr.x k) (gradient φ (tr.x k)) (tC k)) ∧
        (∀ k, HasFDerivAt (gradient φ) (tr.H k).toEuclideanLin.toContinuousLinearMap (tr.x k) ∧
          tr.H k = gaussNewtonMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (0 : Matrix (Fin 0) (Fin 3) ℝ) μ) ∧
        tr.s 0 = tr.sCauchy 0 ∧ 0 < h₀ ∧ consts.eta1 < trRatio φ g₀ (tr.H 0) (tr.x 0) (tr.s 0) ∧
        -(κmdc * h₀ ^ 2 * min (h₀ ^ 2 / hessianBoundSeq tr.H 0) (tr.Δ 0)) <
          stepQuadModel g₀ (tr.H 0) (tr.s 0) ∧
        φ (tr.x 0) - φ (tr.x 0 + tr.s 0) <
          κsdc * h₀ ^ 2 * min (h₀ ^ 2 / hessianBoundSeq tr.H 0) (tr.Δ 0) := by
  let δ : ℝ := 1 / 1000000; have h0 : 0 < δ := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0.le (by norm_num [δ])
  have hg₀ : gradient cePhi (ceX δ) = ceG δ := by rw [cePhi_gradient, ceG_eq]
  have hprop := ceTrace1_prop h0 (by norm_num [δ])
  have hh_sq := ce_norm_sq_projGradPath_one h0.le (by norm_num [δ])
  have hh_pos : 0 < projGradNorm ceOmega (ceX δ) (ceG δ) := by
    nlinarith [norm_nonneg (projGradPath ceOmega (ceX δ) (ceG δ) 1),
      projGradNorm_def ceOmega (ceX δ) (ceG δ)]
  have hgnorm_sq : ‖ceX δ + ceG0‖ ^ 2 = 7 / 2 + 24 / 5 * δ + 42 / 25 * δ ^ 2 := by
    rw [ceG_eq, ce_norm_sq_ceG]
  have hkap : kappaUbg cePhi ceOmega (ceX δ) = ‖ceX δ + ceG0‖ :=
    cePhi_kappaUbg_eq hx₀
      (by nlinarith [norm_nonneg (ceX δ + ceG0), show δ = 1 / 1000000 from rfl])
  have hb0 := ce_hessianBoundSeq_one 0
  have hmin_eq : min (projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 / 2) (30 : ℝ) =
      projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 / 2 := min_eq_left (by rw [hh_sq]; norm_num [δ])
  have hq0 : stepQuadModel (ceG δ) 1 (-ceX δ) = cePhi 0 - cePhi (ceX δ) := by
    rw [← ceG_eq, ce_stepQuadModel_one_eq, add_neg_cancel]
  have hrho : trRatio cePhi (ceG δ) 1 (ceX δ) (-ceX δ) = 1 := by
    simpa only [hg₀] using ce_trRatio_ceX h0
  let C : ℝ := 1 / (64 * kappaUbg cePhi ceOmega (ceX δ) ^ 2) *
    projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 *
    min (projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2 /
      hessianBoundSeq (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0) 30
  have hsdc : cePhi (ceX δ) - cePhi (ceX δ + -ceX δ) < ceConsts.eta1 * C := by
    dsimp only [C, ceConsts]
    rw [hb0, hmin_eq, add_neg_cancel, cePhi_zero, cePhi_ceX, hkap, hgnorm_sq]
    have hden : (0 : ℝ) < 512 * (7 / 2 + 24 / 5 * δ + 42 / 25 * δ ^ 2) := by norm_num [δ]
    have hmul : (7 / 4 + 12 / 5 * δ + 21 / 25 * δ ^ 2 - 7 / 4) *
        (512 * (7 / 2 + 24 / 5 * δ + 42 / 25 * δ ^ 2)) <
        (projGradNorm ceOmega (ceX δ) (ceG δ) ^ 2) ^ 2 := by rw [hh_sq]; norm_num [δ]
    nlinarith [(lt_div_iff₀ hden).mpr hmul]
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; rw [hb0, hmin_eq, hkap, hgnorm_sq, hh_sq]; norm_num [δ]
  have hmdc : -C < stepQuadModel (ceG δ) 1 (-ceX δ) := by
    have he1 : ceConsts.eta1 = 1 / 4 := rfl
    rw [hq0]; rw [add_neg_cancel, he1] at hsdc; linarith
  have hdelta0 : ceTrace1Delta 0 = 30 := by simp [ceTrace1Delta]
  have hphi_app (x) : augLagrangian ceProb.r ceProb.c x (0 : EuclideanSpace ℝ (Fin 0)) 1 =
      cePhi x := rfl
  refine ⟨ceProb, 0, 1, ceConsts, ceTrace1 h0 (by norm_num [δ]), ceTrace1TC δ, ?_⟩
  dsimp only [ceTrace1]; rw [ceOmega_def_eq, cePhi_def_eq]
  refine ⟨one_pos, ceProb_functionsC2, ceProb_fullRowRankA, ceProb_feasible, ceProb_fullRankActive,
    cePhi_innerCompactLevelSet hx₀, ce_divergentHessianBounds_one, hprop.1, hprop.2, ?_, rfl, ?_,
    ?_, ?_, ?_⟩
  · intro k; refine ⟨cePhi_hasFDerivAt_grad _, ?_⟩; ext i j; simp [gaussNewtonMatrix_def]
  · simpa only [ceTrace1X, hg₀] using hh_pos
  · simpa only [ceTrace1X, ceTrace1S, ceConsts, hg₀, hrho] using (by norm_num : (1 / 4 : ℝ) < 1)
  · rw [ceTrace1X, ceTrace1S, hdelta0, hg₀]; simpa only [C, mul_assoc, one_div] using hmdc
  · rw [ceTrace1X, ceTrace1S, hdelta0, hphi_app, hphi_app, hg₀]
    simpa only [C, mul_assoc, one_div] using hsdc

/-! #### Theorem 2 Refutation (`refute_theorem2_inner_convergence`) -/

private noncomputable def ceDelta2 (k : ℕ) : ℝ := (1 / 1024 : ℝ) / (2 : ℝ) ^ k
private lemma ceDelta2_pos (k : ℕ) : 0 < ceDelta2 k := by dsimp [ceDelta2]; positivity
private lemma ceDelta2_le (k : ℕ) : ceDelta2 k ≤ 1 / 10 :=
  le_trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) (by norm_num)
private lemma ceDelta2_succ (k : ℕ) : ceDelta2 (k + 1) = ceDelta2 k / 2 := by
  simp [ceDelta2, pow_succ]; ring
private lemma ceDelta2_tendsto : Tendsto ceDelta2 atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have heq : ceDelta2 = fun k ↦ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; simp [ceDelta2, div_eq_mul_inv, inv_pow]
  rw [heq]; simpa only [mul_zero] using h.const_mul (1 / 1024 : ℝ)

private lemma ceX_add_half_neg (δ : ℝ) : ceX δ + (1 / 2 : ℝ) • (-ceX δ) = ceX (δ / 2) := by
  ext i; fin_cases i <;> simp [ceX] <;> ring

private lemma ce_trRatio_half {δ : ℝ} (h0 : 0 < δ) :
    cePhi (ceX (δ / 2)) - cePhi (ceX δ) < 0 ∧
      trRatio cePhi (gradient cePhi (ceX δ)) 1 (ceX δ) ((1 / 2 : ℝ) • (-ceX δ)) = 1 := by
  have hlt : cePhi (ceX (δ / 2)) - cePhi (ceX δ) < 0 := by
    rw [cePhi_ceX, cePhi_ceX]; nlinarith
  have hq : stepQuadModel (gradient cePhi (ceX δ)) (1 : Matrix (Fin 3) (Fin 3) ℝ)
      ((1 / 2 : ℝ) • (-ceX δ)) = cePhi (ceX (δ / 2)) - cePhi (ceX δ) := by
    rw [cePhi_gradient, ce_stepQuadModel_one_eq, ceX_add_half_neg]
  exact ⟨hlt, by rw [trRatio_def, hq, ceX_add_half_neg, div_self hlt.ne]⟩

private noncomputable def ceTrace2 : InnerTRTrace 3 3 0 1 ceProb cePhi ceConsts where
  x k := ceX (ceDelta2 k); Δ _ := 30; H _ := 1
  s k := (1 / 2 : ℝ) • (-ceX (ceDelta2 k)); sCauchy k := -ceX (ceDelta2 k)
  κfcd := 1 / 2
  κfcd_pos := by norm_num
  κfcd_le_one := by norm_num
  x0_mem := ceOmega_def_eq.symm ▸ ceOmega_ceX_mem (ceDelta2_pos 0).le (ceDelta2_le 0)
  Δ0_pos := by norm_num
  H_symm _ := Matrix.isSymm_one
  s_feasible k := by
    have hx : ceX (ceDelta2 k) + (1 / 2 : ℝ) • (-ceX (ceDelta2 k)) = ceX (ceDelta2 (k + 1)) := by
      rw [ceX_add_half_neg, ceDelta2_succ]
    refine ⟨by rw [ceOmega_def_eq, hx]; exact ceOmega_ceX_mem (ceDelta2_pos _).le (ceDelta2_le _),
      ?_⟩
    rw [show (1 / 2 : ℝ) • (-ceX (ceDelta2 k)) = ceX (ceDelta2 (k + 1)) - ceX (ceDelta2 k) by
      rw [← hx]; abel]
    exact (ce_norm_ofLp_sub_lt_30 (ceOmega_ceX_mem (ceDelta2_pos _).le (ceDelta2_le _))
      (ceOmega_ceX_mem (ceDelta2_pos _).le (ceDelta2_le _))).le
  sCauchy_feasible k := by
    refine ⟨by rw [ceOmega_def_eq, add_neg_cancel]; exact ceOmega_zero_mem, ?_⟩
    simpa using (ce_norm_ofLp_sub_lt_30
      (ceOmega_ceX_mem (ceDelta2_pos k).le (ceDelta2_le k)) ceOmega_zero_mem).le
  step_decrease k := by
    rw [cePhi_gradient, ce_stepQuadModel_one_eq, ce_stepQuadModel_one_eq, ceX_add_half_neg,
      add_neg_cancel, cePhi_zero, cePhi_ceX, cePhi_ceX]; nlinarith [sq_nonneg (ceDelta2 k)]
  x_succ k := by
    rw [(ce_trRatio_half (ceDelta2_pos k)).2,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp [ceConsts]; norm_num : ceConsts.eta1 < 1) h,
      ceX_add_half_neg, ceDelta2_succ]
  Δ_succ k := by
    rw [(ce_trRatio_half (ceDelta2_pos k)).2, ce_isValidBasicTRUpdate_iff]
    simp [ceConsts]; norm_num

/-- Case-2 refutation of Theorem 2 (`theorem:convergence_inner_algorithm`): under all standing
assumptions 1--7, `InnerTRTrace`, `IsFirstLocalMinTR`, and exact Gauss--Newton / Hessian `H_k = 1`,
`h_k` converges to `√(1/8) > 0` instead of `0`. -/
theorem refute_theorem2_inner_convergence :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ : ℝ)
      (consts : TRConstants)
      (tr : InnerTRTrace 3 3 0 1 P (fun x ↦ augLagrangian P.r P.c x lam μ) consts)
      (tC : ℕ → ℝ),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      0 < μ ∧ FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω (tr.x 0) ∧
        DivergentHessianBounds tr.H ∧ HessianNormVsDecrease φ tr.x tr.H ∧
        (∀ k, IsFirstLocalMinTR Ω (tr.x k) (gradient φ (tr.x k)) (tr.H k) (tr.Δ k) (tC k) ∧
          tr.sCauchy k = projGradPath Ω (tr.x k) (gradient φ (tr.x k)) (tC k)) ∧
        (∀ k, HasFDerivAt (gradient φ) (tr.H k).toEuclideanLin.toContinuousLinearMap (tr.x k) ∧
          tr.H k = gaussNewtonMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
            (0 : Matrix (Fin 0) (Fin 3) ℝ) μ) ∧
        ¬ Tendsto (fun k ↦ projGradNorm Ω (tr.x k) (gradient φ (tr.x k))) atTop (𝓝 0) := by
  refine ⟨ceProb, 0, 1, ceConsts, ceTrace2, fun k ↦ ceT2 (ceDelta2 k), ?_⟩
  dsimp only [ceTrace2]; rw [ceOmega_def_eq, cePhi_def_eq]
  refine ⟨one_pos, ceProb_functionsC2, ceProb_fullRowRankA, ceProb_feasible, ceProb_fullRankActive,
    cePhi_innerCompactLevelSet (ceOmega_ceX_mem (ceDelta2_pos 0).le (ceDelta2_le 0)),
    ce_divergentHessianBounds_one, ?_, ?_, ?_, ?_⟩
  · rw [hessianNormVsDecrease_iff]
    rw [show (fun k ↦ hessianBoundSeq (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) k *
        (cePhi (ceX (ceDelta2 (k + 1))) - cePhi (ceX (ceDelta2 k)))) =
        fun k ↦ 2 * (-6 / 5 * ceDelta2 k - 63 / 100 * ceDelta2 k ^ 2) by
      ext k; rw [ce_hessianBoundSeq_one, ceDelta2_succ, cePhi_ceX, cePhi_ceX]; ring]
    simpa using (((ceDelta2_tendsto.const_mul (-6 / 5 : ℝ)).sub
      ((ceDelta2_tendsto.pow 2).const_mul (63 / 100 : ℝ))).const_mul 2)
  · intro k; rw [cePhi_gradient, ceG_eq]
    refine ⟨ce_isFirstLocalMinTR_ceX (ceDelta2_pos k) (ceDelta2_le k), ?_⟩
    rw [projGradPath_def, ce_metricProj_piece3 (ceDelta2_pos k).le le_rfl
      (ce_t_order (ceDelta2_pos k) (ceDelta2_le k)).2.2.1.le, zero_sub]
  · intro k; refine ⟨cePhi_hasFDerivAt_grad _, ?_⟩; ext i j; simp [gaussNewtonMatrix_def]
  · have heq :
        (fun k ↦ projGradNorm ceOmega (ceX (ceDelta2 k)) (gradient cePhi (ceX (ceDelta2 k)))) =
        fun k ↦ Real.sqrt (1 / 8 + 3 / 10 * ceDelta2 k + 42 / 25 * ceDelta2 k ^ 2) := by
      ext k; rw [cePhi_gradient, ceG_eq,
        ← ce_norm_sq_projGradPath_one (ceDelta2_pos k).le (ceDelta2_le k),
        Real.sqrt_sq (by rw [projGradNorm_def]; exact norm_nonneg _)]
    have hin : Tendsto (fun k ↦ 1 / 8 + 3 / 10 * ceDelta2 k + 42 / 25 * ceDelta2 k ^ 2)
        atTop (𝓝 (1 / 8 : ℝ)) := by
      simpa using ((tendsto_const_nhds.add (ceDelta2_tendsto.const_mul (3 / 10 : ℝ))).add
        ((ceDelta2_tendsto.pow 2).const_mul (42 / 25 : ℝ)))
    intro h0; rw [heq] at h0
    exact absurd (tendsto_nhds_unique ((Real.continuous_sqrt.tendsto (1 / 8 : ℝ)).comp hin) h0)
      (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

/-! #### Appendix A Cauchy Search Refutation (`refute_appendixA_cauchy_point_algo4`) -/

private lemma ce_toEuclideanLin_one (z : EuclideanSpace ℝ (Fin 3)) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin z = z := by ext i; simp
private lemma ce_cauchySlope_one (g s z : EuclideanSpace ℝ (Fin 3)) :
    cauchySlope g (1 : Matrix (Fin 3) (Fin 3) ℝ) s z = -⟪s, z⟫_ℝ - ⟪g, z⟫_ℝ :=
  show -⟪s, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin z⟫_ℝ - ⟪g, z⟫_ℝ = _ by
    rw [ce_toEuclideanLin_one]
private lemma ce_cauchyCurvature_one (z : EuclideanSpace ℝ (Fin 3)) :
    cauchyCurvature (1 : Matrix (Fin 3) (Fin 3) ℝ) z = ‖z‖ ^ 2 :=
  show ⟪z, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin z⟫_ℝ = _ by
    rw [ce_toEuclideanLin_one, real_inner_self_eq_norm_sq]
private lemma ce_cauchyDeltaMinus_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega)
    (s z : EuclideanSpace ℝ (Fin 3)) :
    cauchyDeltaMinus (trLowerBound ceL x 30) s z =
      (Finset.univ.filter fun j : Fin 3 ↦ 0 < z j).inf fun j ↦
        (((s j - (ceLReal j - x j)) / z j : ℝ) : WithTop ℝ) := by
  change (Finset.univ.filter fun j : Fin 3 ↦ 0 < z j).inf _ = _
  refine Finset.inf_congr rfl fun j _ ↦ ?_; rw [ce_trLowerBound_eq hx j]
  simp only [EReal.coe_ne_bot, EReal.coe_ne_top, or_self, ↓reduceIte, EReal.toReal_coe]
private lemma ce_cauchyDeltaPlus_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega)
    (s z : EuclideanSpace ℝ (Fin 3)) :
    cauchyDeltaPlus (trUpperBound ceU x 30) s z =
      (Finset.univ.filter fun j : Fin 3 ↦ z j < 0).inf fun j ↦
        (((s j - (ceUReal j - x j)) / z j : ℝ) : WithTop ℝ) := by
  change (Finset.univ.filter fun j : Fin 3 ↦ z j < 0).inf _ = _
  refine Finset.inf_congr rfl fun j _ ↦ ?_; rw [ce_trUpperBound_eq hx j]
  simp only [EReal.coe_ne_bot, EReal.coe_ne_top, or_self, ↓reduceIte, EReal.toReal_coe]
private lemma ce_cauchyDelta_def (sl su : Fin 3 → EReal) (s z : EuclideanSpace ℝ (Fin 3)) :
    cauchyDelta sl su s z = min (cauchyDeltaMinus sl s z) (cauchyDeltaPlus su s z) := rfl
private lemma ce_cauchyInit_def (A : Matrix (Fin 1) (Fin 3) ℝ)
    (g : EuclideanSpace ℝ (Fin 3)) (sl su : Fin 3 → EReal) :
    cauchyInit A g sl su =
      { t := 0, s := 0, act := activeBounds sl su 0,
        z := tangentActProj A (activeBounds sl su 0) g, iter := 0, found := false } := rfl
private lemma ce_cauchyStepAlgo4_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (sl su : Fin n → EReal) (st : CauchyState n) :
    cauchyStepAlgo4 A H g sl su st = if st.found then st else
      let ψ' := cauchySlope g H st.s st.z; let ψ'' := cauchyCurvature H st.z
      let i' := st.iter + 1
      if 0 < ψ' ∨ (ψ' = 0 ∧ 0 < ψ'') then { st with iter := i', found := true }
      else match cauchyDelta sl su st.s st.z with
        | ⊤ => if ψ' < 0 ∧ 0 < ψ'' then { st with
            t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z,
            iter := i', found := true }
          else { st with iter := i', found := true }
        | (δr : ℝ) => if ψ' < 0 ∧ 0 < ψ'' ∧ (-ψ' / ψ'') < δr then { st with
            t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z,
            iter := i', found := true }
          else let sNext := st.s - δr • st.z; let actNext := activeBounds sl su sNext
            { t := st.t + δr, s := sNext, act := actNext, z := tangentActProj A actNext g,
              iter := i', found := decide (actNext.card = n - m) } := rfl
private lemma ce_cauchyStepAlgo4_one_eq (g : EuclideanSpace ℝ (Fin 3)) (sl su : Fin 3 → EReal)
    (st : CauchyState 3) (hf : st.found = false) :
    cauchyStepAlgo4 ceA 1 g sl su st =
      let ψ' := -⟪st.s, st.z⟫_ℝ - ⟪g, st.z⟫_ℝ; let ψ'' := ‖st.z‖ ^ 2; let i' := st.iter + 1
      if 0 < ψ' ∨ (ψ' = 0 ∧ 0 < ψ'') then { st with iter := i', found := true }
      else match cauchyDelta sl su st.s st.z with
        | ⊤ => if ψ' < 0 ∧ 0 < ψ'' then { st with
            t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z,
            iter := i', found := true }
          else { st with iter := i', found := true }
        | (δr : ℝ) => if ψ' < 0 ∧ 0 < ψ'' ∧ (-ψ' / ψ'') < δr then { st with
            t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z,
            iter := i', found := true }
          else
            let sNext := st.s - δr • st.z; let actNext := activeBounds sl su sNext
            { t := st.t + δr, s := sNext, act := actNext, z := tangentActProj ceA actNext g,
              iter := i', found := decide (actNext.card = 2) } := by
  rw [ce_cauchyStepAlgo4_def,
    ite_eq_right_iff.mpr fun h ↦ absurd (hf.symm.trans h) Bool.false_ne_true,
    ce_cauchySlope_one, ce_cauchyCurvature_one]
private lemma ce_cauchyStepAlgo4_found {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {g : EuclideanSpace ℝ (Fin n)} {sl su : Fin n → EReal}
    {st : CauchyState n} (hf : st.found = true) :
    cauchyStepAlgo4 A H g sl su st = st := by
  rw [ce_cauchyStepAlgo4_def, ite_eq_left_iff.mpr fun h ↦ absurd hf h]
private lemma ce_cauchyPointAlgo4_eq_3 (A : Matrix (Fin 1) (Fin 3) ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (g : EuclideanSpace ℝ (Fin 3)) (sl su : Fin 3 → EReal) :
    cauchyPointAlgo4 A H g sl su =
      (cauchyStepAlgo4 A H g sl su
        (cauchyStepAlgo4 A H g sl su
          (cauchyStepAlgo4 A H g sl su (cauchyInit A g sl su)))).s := rfl
private lemma ce_activeBounds_tr {x s : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ceOmega) :
    activeBounds (trLowerBound ceL x 30) (trUpperBound ceU x 30) s =
      activeBounds ceL ceU (x + s) :=
  (trActiveBounds_def ceL ceU x 30 s).symm.trans (ce_trActiveBounds_eq hx)
private lemma ce_activeBounds_ceX {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 10) :
    activeBounds ceL ceU (ceX δ) = ∅ := by
  ext i
  simp only [mem_activeBounds_iff, ceL, ceU, EReal.coe_eq_coe_iff, Finset.notMem_empty, iff_false]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [ceX, ceLReal, ceUReal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    push Not <;> constructor <;> linarith
private lemma ce_tangentActProj_empty (δ : ℝ) :
    tangentActProj ceA (∅ : Finset (Fin 3)) (ceG δ) = ceG δ := by
  refine tangentActProj_eq_self_of_mem ?_
  rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff]
  refine ⟨?_, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  simp only [ceG, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]; ring
private lemma ce_tangentActProj_singleton_one (δ : ℝ) :
    tangentActProj ceA ({1} : Finset (Fin 3)) (ceG δ) =
      WithLp.toLp 2 ![5 / 4 + 9 / 10 * δ, 0, -(5 / 4 + 9 / 10 * δ)] := by
  apply ce_tangentActProj_eq_of_orth
  · rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff]
    refine ⟨by simp, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp⟩
  · intro d hd; rw [mem_tangentSubspaceOfAct_iff, ceA_mulVec_eq_zero_iff] at hd
    have hd1 : d 1 = 0 := hd.2 1 (Finset.mem_singleton_self 1)
    have hd0 : d 0 = -d 2 := by linarith [hd.1, hd1]
    rw [ce_inner_eq]
    simp only [PiLp.sub_apply, ceG, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hd0, hd1]; ring
private lemma ce_cauchyPointAlgo4_zero :
    cauchyPointAlgo4 ceA 1 ceG0 (trLowerBound ceL 0 30) (trUpperBound ceU 0 30) = 0 := by
  rw [ce_cauchyPointAlgo4_eq_3]
  have hst0 : cauchyInit ceA ceG0 (trLowerBound ceL 0 30) (trUpperBound ceU 0 30) =
      { t := 0, s := 0, act := {1, 2}, z := 0, iter := 0, found := false } := by
    rw [ce_cauchyInit_def, ce_activeBounds_tr ceOmega_zero_mem, add_zero, ce_activeBounds_zero,
      ce_tangentActProj_pair]
  have hdm : cauchyDeltaMinus (trLowerBound ceL 0 30) 0 (0 : EuclideanSpace ℝ (Fin 3)) = ⊤ := by
    rw [ce_cauchyDeltaMinus_eq ceOmega_zero_mem,
      show (Finset.univ.filter fun j : Fin 3 ↦ (0 : ℝ) < (0 : EuclideanSpace ℝ (Fin 3)) j) = ∅ by
        ext j; simp, Finset.inf_empty]
  have hdp : cauchyDeltaPlus (trUpperBound ceU 0 30) 0 (0 : EuclideanSpace ℝ (Fin 3)) = ⊤ := by
    rw [ce_cauchyDeltaPlus_eq ceOmega_zero_mem,
      show (Finset.univ.filter fun j : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)) j < 0) = ∅ by
        ext j; simp, Finset.inf_empty]
  have hst1 : cauchyStepAlgo4 ceA 1 ceG0 (trLowerBound ceL 0 30) (trUpperBound ceU 0 30)
      { t := 0, s := 0, act := {1, 2}, z := 0, iter := 0, found := false } =
      { t := 0, s := 0, act := {1, 2}, z := 0, iter := 1, found := true } := by
    rw [ce_cauchyStepAlgo4_one_eq _ _ _ _ rfl, ce_cauchyDelta_def]
    simp only [inner_zero_right, neg_zero, sub_self, norm_zero, sq, mul_zero, hdm, hdp, min_self]
    norm_num
  rw [hst0, hst1, ce_cauchyStepAlgo4_found (st :=
      { t := 0, s := 0, act := {1, 2}, z := 0, iter := 1, found := true }) rfl,
    ce_cauchyStepAlgo4_found rfl]
private lemma ce_cauchyPointAlgo4_ceX :
    let δ : ℝ := 1 / 100
    cauchyPointAlgo4 ceA 1 (ceG δ) (trLowerBound ceL (ceX δ) 30)
      (trUpperBound ceU (ceX δ) 30) = -ceX δ := by
  intro δ
  have h0 : 0 < δ := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0.le (by norm_num [δ])
  let sl := trLowerBound ceL (ceX δ) 30; let su := trUpperBound ceU (ceX δ) 30
  let s₁ : EuclideanSpace ℝ (Fin 3) := -((1 / 251 : ℝ) • ceG δ)
  let z₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![5 / 4 + 9 / 10 * δ, 0, -(5 / 4 + 9 / 10 * δ)]
  have hst0 : cauchyInit ceA (ceG δ) sl su =
      { t := 0, s := 0, act := ∅, z := ceG δ, iter := 0, found := false } := by
    rw [ce_cauchyInit_def, ce_activeBounds_tr hx₀, add_zero,
      ce_activeBounds_ceX h0 (by norm_num [δ]), ce_tangentActProj_empty]
  have hg2 : ‖ceG δ‖ ^ 2 = 443521 / 125000 := by rw [ce_norm_sq_ceG]; norm_num [δ]
  have hdm0 : cauchyDeltaMinus sl 0 (ceG δ) = ((1 / 251 : ℝ) : WithTop ℝ) := by
    rw [ce_cauchyDeltaMinus_eq hx₀,
      show (Finset.univ.filter fun j : Fin 3 ↦ 0 < (ceG δ) j) = {0, 1} by
        ext j; fin_cases j <;> simp [ceG, δ] <;> norm_num,
      Finset.inf_insert, Finset.inf_singleton]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    rw [show (0 - (ceLReal 0 - (ceX δ) 0)) / (ceG δ) 0 = (1376 / 126 : ℝ) by
        simp [ceX, ceG, ceLReal, δ]; norm_num,
      show (0 - (ceLReal 1 - (ceX δ) 1)) / (ceG δ) 1 = (1 / 251 : ℝ) by
        simp [ceX, ceG, ceLReal, δ]; norm_num]
    exact inf_eq_right.mpr (WithTop.coe_le_coe.mpr (by norm_num))
  have hdp0 : cauchyDeltaPlus su 0 (ceG δ) = ((1 / 151 : ℝ) : WithTop ℝ) := by
    rw [ce_cauchyDeltaPlus_eq hx₀,
      show (Finset.univ.filter fun j : Fin 3 ↦ (ceG δ) j < 0) = {2} by
        ext j; fin_cases j <;> simp [ceG, δ] <;> norm_num, Finset.inf_singleton]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    rw [show (0 - (ceUReal 2 - (ceX δ) 2)) / (ceG δ) 2 = (1 / 151 : ℝ) by
      simp [ceX, ceG, ceUReal, δ]; norm_num]
  have hact1 : activeBounds sl su s₁ = {1} := by
    rw [ce_activeBounds_tr hx₀]; ext i
    simp only [mem_activeBounds_iff, ceL, ceU, EReal.coe_eq_coe_iff, Finset.mem_singleton]
    fin_cases i <;> simp [s₁, ceX, ceG, ceLReal, ceUReal, δ] <;> norm_num
  have hst1 : cauchyStepAlgo4 ceA 1 (ceG δ) sl su
      { t := 0, s := 0, act := ∅, z := ceG δ, iter := 0, found := false } =
      { t := 1 / 251, s := s₁, act := {1}, z := z₁, iter := 1, found := false } := by
    rw [ce_cauchyStepAlgo4_one_eq _ _ _ _ rfl, ce_cauchyDelta_def]
    rw [inner_zero_left, neg_zero, zero_sub, real_inner_self_eq_norm_sq, hg2, hdm0, hdp0,
      min_eq_left (WithTop.coe_le_coe.mpr (by norm_num)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    rw [zero_add, zero_sub, hact1, ce_tangentActProj_singleton_one δ,
      show decide (({1} : Finset (Fin 3)).card = 2) = false by decide]
  have hslope1 : -⟪s₁, z₁⟫_ℝ - ⟪ceG δ, z₁⟫_ℝ = -(1585081 / 502000) := by
    rw [ce_inner_eq, ce_inner_eq]; simp [s₁, z₁, ceG, δ]; norm_num
  have hz1_sq : ‖z₁‖ ^ 2 = 1585081 / 500000 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, z₁, δ]; norm_num
  have hdm1 : cauchyDeltaMinus sl s₁ z₁ =
      (((s₁ 0 - (ceLReal 0 - (ceX δ) 0)) / z₁ 0 : ℝ) : WithTop ℝ) := by
    rw [ce_cauchyDeltaMinus_eq hx₀,
      show (Finset.univ.filter fun j : Fin 3 ↦ 0 < z₁ j) = {0} by
        ext j; fin_cases j <;> simp [z₁, δ] <;> norm_num, Finset.inf_singleton]
  have hdp1 : cauchyDeltaPlus su s₁ z₁ = ((1000 / 316009 : ℝ) : WithTop ℝ) := by
    rw [ce_cauchyDeltaPlus_eq hx₀,
      show (Finset.univ.filter fun j : Fin 3 ↦ z₁ j < 0) = {2} by
        ext j; fin_cases j <;> simp [z₁, δ] <;> norm_num, Finset.inf_singleton,
      show (s₁ 2 - (ceUReal 2 - (ceX δ) 2)) / z₁ 2 = (1000 / 316009 : ℝ) by
        simp [s₁, z₁, ceX, ceG, ceUReal, δ]; norm_num]
  have hmin1 : min (cauchyDeltaMinus sl s₁ z₁) (cauchyDeltaPlus su s₁ z₁) =
      ((1000 / 316009 : ℝ) : WithTop ℝ) := by
    rw [hdm1, hdp1]; exact min_eq_right (WithTop.coe_le_coe.mpr (by
      simp [s₁, z₁, ceX, ceG, ceLReal, δ]; norm_num))
  have hs2 : s₁ - (1000 / 316009 : ℝ) • z₁ = -ceX δ := by
    ext i; fin_cases i <;> simp [s₁, z₁, ceX, ceG, δ] <;> norm_num
  have hst2 : (cauchyStepAlgo4 ceA 1 (ceG δ) sl su
      { t := 1 / 251, s := s₁, act := {1}, z := z₁, iter := 1, found := false }) =
      { t := 1 / 251 + 1000 / 316009, s := -ceX δ, act := {1, 2},
        z := tangentActProj ceA ({1, 2} : Finset (Fin 3)) (ceG δ),
        iter := 2, found := true } := by
    rw [ce_cauchyStepAlgo4_one_eq _ _ _ _ rfl, ce_cauchyDelta_def]
    rw [hslope1, hz1_sq, hmin1, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    rw [hs2, ce_activeBounds_tr hx₀, add_neg_cancel, ce_activeBounds_zero,
      show decide (({1, 2} : Finset (Fin 3)).card = 2) = true by decide]
  rw [ce_cauchyPointAlgo4_eq_3, hst0, hst1, hst2, ce_cauchyStepAlgo4_found rfl]

/-- Case-2 refutation of Appendix A (`algo:cauchy_point`): `cauchyPointAlgo4` stops at `-x₀`
with strictly worse quadratic model value than `projGradPath Ω x₀ g₀ 1`, and at `x_* = 0` it
returns `0` despite `0 < projGradNorm Ω 0 gStar` (`¬ IsCriticalPoint P 0 0`). -/
theorem refute_appendixA_cauchy_point_algo4 :
    ∃ (P : CNLSProblem 3 3 0 1) (lam : EuclideanSpace ℝ (Fin 0)) (μ Δ : ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 3)) (H : Matrix (Fin 3) (Fin 3) ℝ),
      let φ := fun x ↦ augLagrangian P.r P.c x lam μ
      let Ω := linearPolyhedron P.A P.b P.l P.u
      let g₀ := gradient φ x₀
      let gStar := gradient φ xStar
      let s₀C := cauchyPointAlgo4 P.A H g₀ (trLowerBound P.l x₀ Δ) (trUpperBound P.u x₀ Δ)
      let sStarC :=
        cauchyPointAlgo4 P.A H gStar (trLowerBound P.l xStar Δ) (trUpperBound P.u xStar Δ)
      0 < μ ∧ 0 < Δ ∧ x₀ ∈ Ω ∧ xStar ∈ Ω ∧ H.IsSymm ∧
        FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧ InnerCompactLevelSet φ Ω x₀ ∧
        s₀C = -x₀ ∧ s₀C ≠ projGradPath Ω x₀ g₀ 1 ∧
        stepQuadModel g₀ H (projGradPath Ω x₀ g₀ 1) < stepQuadModel g₀ H s₀C ∧
        sStarC = 0 ∧ 0 < projGradNorm Ω xStar gStar ∧ ¬ IsCriticalPoint P xStar 0 := by
  let δ : ℝ := 1 / 100; have h0 : 0 < δ := by norm_num [δ]
  have hx₀ : ceX δ ∈ ceOmega := ceOmega_ceX_mem h0.le (by norm_num [δ])
  have hg₀ : gradient cePhi (ceX δ) = ceG δ := by rw [cePhi_gradient, ceG_eq]
  have hgStar : gradient cePhi 0 = ceG0 := by rw [cePhi_gradient, zero_add]
  have hp1 : projGradPath ceOmega (ceX δ) (ceG δ) 1 = ceYStar - ceX δ :=
    ce_projGradPath_one h0.le (by norm_num [δ])
  have hne : (-ceX δ : EuclideanSpace ℝ (Fin 3)) ≠ ceYStar - ceX δ := fun h ↦ by
    have hc := congrFun (congrArg WithLp.ofLp h) 0; simp [ceX, ceYStar, δ] at hc; norm_num at hc
  have hq : stepQuadModel (ceG δ) 1 (ceYStar - ceX δ) < stepQuadModel (ceG δ) 1 (-ceX δ) := by
    rw [← ceG_eq δ, ce_stepQuadModel_one_eq, ce_stepQuadModel_one_eq,
      show ceX δ + (ceYStar - ceX δ) = ceYStar by abel, add_neg_cancel, cePhi_ceYStar, cePhi_zero]
    norm_num
  have hh_star : 0 < projGradNorm ceOmega 0 ceG0 := by
    have hsq : projGradNorm ceOmega 0 ceG0 ^ 2 = 1 / 8 := by
      rw [← ceX_zero, ← ceG_zero, ce_norm_sq_projGradPath_one le_rfl (by norm_num)]; norm_num
    nlinarith [norm_nonneg (projGradPath ceOmega 0 ceG0 1), projGradNorm_def ceOmega 0 ceG0]
  have hncrit : ¬ IsCriticalPoint ceProb 0 0 := fun h ↦ by
    have hm := (isCriticalPoint_iff ceProb 0 0).mp h |>.2.2
    have hlag : (fun x ↦ lagrangian ceProb.r ceProb.c x (0 : EuclideanSpace ℝ (Fin 0))) =
        cePhi := by ext x; simp [cePhi, ceProb]
    have hproj : Optimization.metricProj ceOmega (0 - ceG0) = ceYStar := by
      rw [← ceX_zero, ← ceG_zero]; exact ce_metricProj_one le_rfl (by norm_num)
    rw [hlag, hgStar, ceOmega_def_eq, hproj] at hm
    have hc := congrFun (congrArg WithLp.ofLp hm) 0; simp [ceYStar] at hc
  refine ⟨ceProb, 0, 1, 30, ceX δ, 0, 1, ?_⟩
  dsimp only; rw [ceOmega_def_eq, cePhi_def_eq, ceProb_A_eq, ceProb_l_eq, ceProb_u_eq, hg₀, hgStar]
  exact ⟨one_pos, by norm_num, hx₀, ceOmega_zero_mem, Matrix.isSymm_one, ceProb_functionsC2,
    ceProb_fullRowRankA, ceProb_feasible, ceProb_fullRankActive, cePhi_innerCompactLevelSet hx₀,
    ce_cauchyPointAlgo4_ceX, by rw [ce_cauchyPointAlgo4_ceX, hp1]; exact hne,
    by rw [ce_cauchyPointAlgo4_ceX, hp1]; exact hq, ce_cauchyPointAlgo4_zero, hh_star, hncrit⟩

end Papers.arxiv_2607_11239
