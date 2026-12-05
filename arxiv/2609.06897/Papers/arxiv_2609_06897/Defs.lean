module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Edge Flow Network Dynamics, Impulse Evolutions, and Directed Line Carriers

This module formalizes the linear time-invariant network dynamics, edge flow outputs, single-node
impulse and impulse-train state/flow evolutions, accumulated transpose exponential operators, and
directed line adjacency matrices and path-weight products from Sections II, III, and IV of
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks" (`arXiv:2609.06897`).

## Main declarations

- Canonical unit vectors and edge flow outputs: `Papers.arxiv_2609_06897.unitVec`,
  `Papers.arxiv_2609_06897.nodalInputMatrix`, `Papers.arxiv_2609_06897.edgeFlow`,
  `Papers.arxiv_2609_06897.normEdgeFlow`, `Papers.arxiv_2609_06897.edgeFlowVec`.
- Continuous- and discrete-time LTI and single-impulse evolutions:
  `Papers.arxiv_2609_06897.contState`, `Papers.arxiv_2609_06897.hasDerivAt_contState`,
  `Papers.arxiv_2609_06897.contImpulseState`,
  `Papers.arxiv_2609_06897.hasDerivAt_contImpulseState`,
  `Papers.arxiv_2609_06897.contImpulseFlow`, `Papers.arxiv_2609_06897.contImpulseFlow_eq`,
  `Papers.arxiv_2609_06897.discState`, `Papers.arxiv_2609_06897.discImpulseInput`,
  `Papers.arxiv_2609_06897.discImpulseState`, `Papers.arxiv_2609_06897.discImpulseState_succ`,
  `Papers.arxiv_2609_06897.discImpulseFlow`, `Papers.arxiv_2609_06897.discImpulseFlow_eq`.
- Impulse-train evolutions and accumulated transpose exponential operator:
  `Papers.arxiv_2609_06897.discImpulseTrainInput`,
  `Papers.arxiv_2609_06897.discImpulseTrainState`,
  `Papers.arxiv_2609_06897.discImpulseTrainFlow`,
  `Papers.arxiv_2609_06897.contImpulseTrainState`,
  `Papers.arxiv_2609_06897.contImpulseTrainFlow`, `Papers.arxiv_2609_06897.contStepPhi`.
- Directed line network carriers:
  `Papers.arxiv_2609_06897.directedLineMatrix`, `Papers.arxiv_2609_06897.discreteLineMatrix`,
  `Papers.arxiv_2609_06897.linePathProd`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- `\label{eq-dynamics-whole}`, `\label{eq-dynamics-discrete}`:
  `contState`, `hasDerivAt_contState`, `contImpulseState`, `hasDerivAt_contImpulseState`,
  `discState`.
- `\label{eq-flow}`: `edgeFlow`, `normEdgeFlow`, `edgeFlow_eq_dotProduct`, `edgeFlowVec`.
- `\label{lem-flow-expressions}`: `contImpulseFlow_eq`, `discImpulseFlow_eq`.
- Section III-B impulse-train trajectories and `\Phi_q`: `discImpulseTrainState`,
  `discImpulseTrainState_eq_of_le`, `discImpulseTrainState_eq_of_gt`, `contImpulseTrainState`,
  `contStepPhi`.
- `\label{fig-directed-line}`, `\label{note1}`: `directedLineMatrix`, `discreteLineMatrix`,
  `linePathProd`, `linePathProd_mul_linePathProd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory
open scoped Matrix Topology Matrix.Norms.L2Operator

/-! ### Canonical unit vectors, single-node input matrix, and edge flow outputs -/

section UnitVec

variable {n : Type*} [DecidableEq n]

/-- The $k$-th canonical basis vector $\overline{e}_k \in \mathbb{R}^n$. -/
def unitVec (k : n) : n → ℝ :=
  Pi.single k 1

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (k : n) : unitVec k = Pi.single k 1 := by rfl

@[simp, grind =]
lemma unitVec_apply (k i : n) : unitVec k i = if i = k then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- Self-coordinate of `unitVec` equals `1`. -/
lemma unitVec_self (k : n) : unitVec k k = 1 := by
  simp [unitVec]

/-- Single-column input matrix $B_k \in \mathbb{R}^{n \times 1}$ representing an exogenous scalar
input injected at node $k$. -/
def nodalInputMatrix (k : n) : Matrix n (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ (Pi.single k (1 : ℝ) : n → ℝ) r

/-- Definitional unfolding of `nodalInputMatrix`. -/
theorem nodalInputMatrix_def (k : n) :
    nodalInputMatrix k = Matrix.of fun r _ ↦ (Pi.single k (1 : ℝ) : n → ℝ) r := by rfl

@[simp, grind =]
lemma nodalInputMatrix_apply (k r : n) (c : Fin 1) :
    nodalInputMatrix k r c = (Pi.single k (1 : ℝ) : n → ℝ) r := by rfl

/-- Outer-product identity $B_k B_k^\top = \overline{e}_k \overline{e}_k^\top$. -/
@[simp]
lemma nodalInputMatrix_mul_transpose (k : n) :
    nodalInputMatrix k * (nodalInputMatrix k)ᵀ =
      Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) := by
  ext r c
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

end UnitVec

section EdgeFlow

variable {n e : Type*}

/-- Directed edge flow $F_{ij}(x) = \alpha (x_i - x_j)$ on edge $i \to j$ with flow coefficient
$\alpha \in \mathbb{R}$. -/
def edgeFlow (α : ℝ) (i j : n) (x : n → ℝ) : ℝ :=
  α * (x i - x j)

/-- Definitional unfolding of `edgeFlow`. -/
theorem edgeFlow_def (α : ℝ) (i j : n) (x : n → ℝ) :
    edgeFlow α i j x = α * (x i - x j) := by rfl

/-- Normalized directed edge flow $\widetilde{F}_{ij}(x) = x_i - x_j$ on edge $i \to j$. -/
def normEdgeFlow (i j : n) (x : n → ℝ) : ℝ :=
  x i - x j

/-- Definitional unfolding of `normEdgeFlow`. -/
theorem normEdgeFlow_def (i j : n) (x : n → ℝ) :
    normEdgeFlow i j x = x i - x j := by rfl

@[simp, grind =]
lemma edgeFlow_one (i j : n) (x : n → ℝ) :
    edgeFlow 1 i j x = normEdgeFlow i j x := by
  simp [edgeFlow, normEdgeFlow]

/-- Dividing `edgeFlow α i j x` by a nonzero flow coefficient $\alpha \neq 0$ recovers
`normEdgeFlow i j x`. -/
theorem edgeFlow_div_eq_normEdgeFlow {α : ℝ} (hα : α ≠ 0) (i j : n) (x : n → ℝ) :
    edgeFlow α i j x / α = normEdgeFlow i j x := by
  rw [edgeFlow_def, normEdgeFlow_def, mul_div_cancel_left₀ _ hα]

@[simp, grind =]
lemma edgeFlow_zero (α : ℝ) (i j : n) : edgeFlow α i j 0 = 0 := by
  simp [edgeFlow]

@[simp, grind =]
lemma normEdgeFlow_zero (i j : n) : normEdgeFlow i j 0 = 0 := by
  simp [normEdgeFlow]

@[simp]
lemma edgeFlow_add (α : ℝ) (i j : n) (x y : n → ℝ) :
    edgeFlow α i j (x + y) = edgeFlow α i j x + edgeFlow α i j y := by
  simp only [edgeFlow, Pi.add_apply]; ring

@[simp]
lemma edgeFlow_smul (α : ℝ) (i j : n) (c : ℝ) (x : n → ℝ) :
    edgeFlow α i j (c • x) = c * edgeFlow α i j x := by
  simp only [edgeFlow, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
lemma edgeFlow_neg (α : ℝ) (i j : n) (x : n → ℝ) :
    edgeFlow α i j (-x) = -edgeFlow α i j x := by
  simp only [edgeFlow, Pi.neg_apply]; ring

@[simp]
lemma edgeFlow_sub (α : ℝ) (i j : n) (x y : n → ℝ) :
    edgeFlow α i j (x - y) = edgeFlow α i j x - edgeFlow α i j y := by
  simp only [edgeFlow, Pi.sub_apply]; ring

/-- Dot-product representation $F_{ij}(x) = \alpha (\overline{e}_i - \overline{e}_j) \cdot x$. -/
theorem edgeFlow_eq_dotProduct [Fintype n] [DecidableEq n] (α : ℝ) (i j : n) (x : n → ℝ) :
    edgeFlow α i j x = α * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ x) := by
  simp [edgeFlow, sub_dotProduct]

/-- Stacked network edge-flow output vector $y(x) \in \mathbb{R}^{n_e}$ whose $l$-th entry is the
flow along edge `edges l` with flow coefficient `α l`. -/
def edgeFlowVec (edges : e → n × n) (α : e → ℝ) (x : n → ℝ) : e → ℝ :=
  fun l ↦ edgeFlow (α l) (edges l).1 (edges l).2 x

/-- Definitional unfolding of `edgeFlowVec`. -/
theorem edgeFlowVec_def (edges : e → n × n) (α : e → ℝ) (x : n → ℝ) :
    edgeFlowVec edges α x = fun l ↦ edgeFlow (α l) (edges l).1 (edges l).2 x := by rfl

@[simp, grind =]
lemma edgeFlowVec_apply (edges : e → n × n) (α : e → ℝ) (x : n → ℝ) (l : e) :
    edgeFlowVec edges α x l = edgeFlow (α l) (edges l).1 (edges l).2 x := by rfl

end EdgeFlow

/-! ### Continuous-time LTI and single-impulse dynamics -/

section ContinuousImpulse

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_defs (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_
  have h := (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j 1) t)) i
  simpa [Matrix.mulVec_single_one] using h.continuousAt

/-- Continuous-time state trajectory $x(t) = e^{tA} x_0 + \int_0^t e^{(t-s)A} u(s)\,\overline{e}_k
\,\mathrm{d}s$ of $\dot{x}(t) = A x(t) + u(t)\,\overline{e}_k$ with initial state $x(0) = x_0$. -/
noncomputable def contState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    n → ℝ :=
  Matrix.linearVariationOfConstants A (fun s ↦ u s • Pi.single k 1) 0 x₀ t

/-- Definitional unfolding of `contState`. -/
theorem contState_def (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    contState A k x₀ u t =
      Matrix.linearVariationOfConstants A (fun s ↦ u s • Pi.single k 1) 0 x₀ t := by rfl

@[simp, grind =]
lemma contState_zero (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ → ℝ) :
    contState A k x₀ u 0 = x₀ :=
  Matrix.linearVariationOfConstants_self A _ 0 x₀

/-- For a continuous scalar input $u : \mathbb{R} \to \mathbb{R}$, `contState A k x₀ u` satisfies
the continuous-time nodal LTI differential equation $\dot{x}(t) = A x(t) + u(t)\,\overline{e}_k$. -/
theorem hasDerivAt_contState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) {u : ℝ → ℝ}
    (hu : Continuous u) (t : ℝ) :
    HasDerivAt (contState A k x₀ u) (A *ᵥ contState A k x₀ u t + u t • Pi.single k 1) t := by
  set g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (u s • Pi.single k 1)
  have hg_cont : Continuous g := by
    have hneg : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
      (continuous_exp_smul_defs A).comp continuous_neg
    refine continuous_pi fun i ↦ ?_
    simp only [g, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hneg)).mul
        ((continuous_apply j).comp (hu.smul continuous_const)))
  have hexp_split : ∀ r s : ℝ,
      NormedSpace.exp ((r - s) • A) = NormedSpace.exp (r • A) * NormedSpace.exp ((-s) • A) := by
    intro r s
    rw [sub_eq_add_neg, add_smul]
    exact Matrix.exp_add_of_commute (r • A) ((-s) • A)
      (((Commute.refl A).smul_left r).smul_right (-s))
  have hpull : ∀ r : ℝ, contState A k x₀ u r =
      NormedSpace.exp (r • A) *ᵥ x₀ +
        NormedSpace.exp (r • A) *ᵥ ∫ s in (0 : ℝ)..r, g s := by
    intro r
    rw [contState_def, Matrix.linearVariationOfConstants_def, sub_zero]
    congr 1
    let L : (n → ℝ) →L[ℝ] (n → ℝ) := (NormedSpace.exp (r • A)).mulVecLin.toContinuousLinearMap
    have hcomm := L.intervalIntegral_comp_comm (hg_cont.intervalIntegrable (μ := volume) 0 r)
    change (∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • A) *ᵥ (u s • Pi.single k 1)) =
      L (∫ s in (0 : ℝ)..r, g s)
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [L, g, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      hexp_split r s, Matrix.mulVec_mulVec]
  have hd0 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
    simpa only [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A x₀ t
  have hint_d : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hd_prod : HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp (r • A) *ᵥ ∫ s in (0 : ℝ)..r, g s)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ ∫ s in (0 : ℝ)..t, g s) +
        NormedSpace.exp (t • A) *ᵥ g t) t := by
    rw [hasDerivAt_pi]
    intro i
    have hi : (fun r : ℝ ↦ (NormedSpace.exp (r • A) *ᵥ ∫ s in (0 : ℝ)..r, g s) i) =
        fun r : ℝ ↦ ∑ j : n, NormedSpace.exp (r • A) i j * (∫ s in (0 : ℝ)..r, g s) j := by
      funext r; simp [Matrix.mulVec, dotProduct]
    rw [hi]
    have hsum : HasDerivAt
        (fun r : ℝ ↦ ∑ j : n, NormedSpace.exp (r • A) i j * (∫ s in (0 : ℝ)..r, g s) j)
        (∑ j : n, ((A * NormedSpace.exp (t • A)) i j * (∫ s in (0 : ℝ)..t, g s) j +
          NormedSpace.exp (t • A) i j * g t j)) t := by
      refine HasDerivAt.fun_sum (𝕜 := ℝ) fun j _ ↦ ?_
      have he_ij : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) i j)
          ((A * NormedSpace.exp (t • A)) i j) t := by
        have hcol := (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j 1) t)) i
        simpa [Matrix.mulVec_single_one] using hcol
      have hg_j : HasDerivAt (fun r : ℝ ↦ (∫ s in (0 : ℝ)..r, g s) j) (g t j) t :=
        (hasDerivAt_pi.mp hint_d) j
      exact he_ij.mul hg_j
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    change ((A * NormedSpace.exp (t • A)) *ᵥ ∫ s in (0 : ℝ)..t, g s) i +
        (NormedSpace.exp (t • A) *ᵥ g t) i = _
    rw [← Matrix.mulVec_mulVec _ A (NormedSpace.exp (t • A)), Pi.add_apply]
  have hexp_cancel : NormedSpace.exp (t • A) *ᵥ g t = u t • Pi.single k 1 := by
    have hmul : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      rw [← hexp_split t t, sub_self, zero_smul, NormedSpace.exp_zero]
    calc
      NormedSpace.exp (t • A) *ᵥ g t
          = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *ᵥ (u t • Pi.single k 1) :=
            Matrix.mulVec_mulVec _ _ _
      _ = u t • Pi.single k 1 := by rw [hmul, Matrix.one_mulVec]
  have hcomb := (hd0.fun_add hd_prod).congr_of_eventuallyEq (Filter.Eventually.of_forall hpull)
  refine hcomb.congr_deriv ?_
  rw [hpull t, Matrix.mulVec_add, hexp_cancel, add_assoc]

/-- Continuous-time state trajectory $x(t) = e^{tA}(x_0 + u\,\overline{e}_k)$ resulting from an
impulse input $u\,\delta(t)$ applied at node $k$ at $t = 0$. -/
noncomputable def contImpulseState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A) *ᵥ (x₀ + u • Pi.single k 1)

/-- Definitional unfolding of `contImpulseState`. -/
theorem contImpulseState_def (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u t : ℝ) :
    contImpulseState A k x₀ u t = NormedSpace.exp (t • A) *ᵥ (x₀ + u • Pi.single k 1) := by rfl

@[simp, grind =]
lemma contImpulseState_zero (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ) :
    contImpulseState A k x₀ u 0 = x₀ + u • Pi.single k 1 := by
  simp [contImpulseState]

/-- Post-impulse differential equation $\dot{x}(t) = A x(t)$ satisfied by `contImpulseState`. -/
theorem hasDerivAt_contImpulseState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ contImpulseState A k x₀ u s)
      (A *ᵥ contImpulseState A k x₀ u t) t := by
  simpa only [contImpulseState, Matrix.mulVec_mulVec] using
    Matrix.hasDerivAt_exp_smul_mulVec A (x₀ + u • Pi.single k 1) t

/-- Continuous-time edge flow $F_{ij}(t)\vert^k$ along $i \to j$ under a nodal impulse input
$u\,\delta(t)$ at node $k$. -/
noncomputable def contImpulseFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (u t : ℝ) : ℝ :=
  edgeFlow α i j (contImpulseState A k x₀ u t)

/-- Definitional unfolding of `contImpulseFlow`. -/
theorem contImpulseFlow_def (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u t : ℝ) :
    contImpulseFlow A α i j k x₀ u t = edgeFlow α i j (contImpulseState A k x₀ u t) := by rfl

/-- Closed-form continuous-time edge flow under an impulse input at node $k$:
$F_{ij}(t)\vert^k = \alpha (\overline{e}_i - \overline{e}_j)^\top e^{tA}
(x_0 + u\,\overline{e}_k)$. -/
theorem contImpulseFlow_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u t : ℝ) :
    contImpulseFlow A α i j k x₀ u t =
      α * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (NormedSpace.exp (t • A) *ᵥ (x₀ + u • Pi.single k 1))) := by
  rw [contImpulseFlow_def, edgeFlow_eq_dotProduct, contImpulseState_def]

/-- Linear scaling of `contImpulseFlow` in $u$ when $x_0 = 0$. -/
lemma contImpulseFlow_zero_init (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (u t : ℝ) :
    contImpulseFlow A α i j k 0 u t = u * contImpulseFlow A α i j k 0 1 t := by
  simp only [contImpulseFlow, contImpulseState, zero_add, one_smul, Matrix.mulVec_smul,
    edgeFlow_smul]

end ContinuousImpulse

/-! ### Discrete-time state recurrence and single-impulse edge flow evolution -/

section DiscreteImpulse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Discrete-time linear state recurrence $x(0) = x_0$,
$x(t + 1) = A x(t) + u(t)\,\overline{e}_k$ for an arbitrary scalar input sequence
$u : \mathbb{N} \to \mathbb{R}$ injected at node $k$. -/
def discState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℕ → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ discState A k x₀ u t + u t • Pi.single k 1

@[simp, grind =]
lemma discState_zero (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℕ → ℝ) :
    discState A k x₀ u 0 = x₀ := by rfl

@[simp, grind =]
lemma discState_succ (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℕ → ℝ) (t : ℕ) :
    discState A k x₀ u (t + 1) = A *ᵥ discState A k x₀ u t + u t • Pi.single k 1 := by rfl

/-- Discrete-time impulse sequence of magnitude $u$ applied at $t = 0$. -/
def discImpulseInput (u : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then u else 0

/-- Definitional unfolding of `discImpulseInput`. -/
theorem discImpulseInput_def (u : ℝ) (t : ℕ) :
    discImpulseInput u t = if t = 0 then u else 0 := by rfl

@[simp, grind =]
lemma discImpulseInput_zero (u : ℝ) : discImpulseInput u 0 = u := by rfl

@[simp, grind =]
lemma discImpulseInput_succ (u : ℝ) (t : ℕ) : discImpulseInput u (t + 1) = 0 := by rfl

/-- Discrete-time state trajectory under an impulse input of magnitude $u$ at node $k$ at
$t = 0$. -/
def discImpulseState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ) (t : ℕ) : n → ℝ :=
  discState A k x₀ (discImpulseInput u) t

/-- Definitional unfolding of `discImpulseState`. -/
theorem discImpulseState_def (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ) (t : ℕ) :
    discImpulseState A k x₀ u t = discState A k x₀ (discImpulseInput u) t := by rfl

@[simp, grind =]
lemma discImpulseState_zero (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ) :
    discImpulseState A k x₀ u 0 = x₀ := by rfl

/-- Closed form of `discImpulseState` at time $t + 1$:
$x(t + 1) = A^t (A x_0 + u\,\overline{e}_k)$. -/
theorem discImpulseState_succ (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (u : ℝ) (t : ℕ) :
    discImpulseState A k x₀ u (t + 1) = A ^ t *ᵥ (A *ᵥ x₀ + u • Pi.single k 1) := by
  induction t with
  | zero => simp [discImpulseState]
  | succ t ih =>
    calc
      discImpulseState A k x₀ u (t + 2)
          = A *ᵥ discImpulseState A k x₀ u (t + 1) + 0 • Pi.single k 1 := by
          simp [discImpulseState]
      _ = A *ᵥ (A ^ t *ᵥ (A *ᵥ x₀ + u • Pi.single k 1)) := by rw [ih, zero_smul, add_zero]
      _ = A ^ (t + 1) *ᵥ (A *ᵥ x₀ + u • Pi.single k 1) := by
          rw [pow_succ', Matrix.mulVec_mulVec]

/-- Discrete-time edge flow $F_{ij}(t)\vert^k$ along $i \to j$ under a nodal impulse input of
magnitude $u$ at node $k$. -/
def discImpulseFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) (t : ℕ) : ℝ :=
  edgeFlow α i j (discImpulseState A k x₀ u t)

/-- Definitional unfolding of `discImpulseFlow`. -/
theorem discImpulseFlow_def (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) (t : ℕ) :
    discImpulseFlow A α i j k x₀ u t = edgeFlow α i j (discImpulseState A k x₀ u t) := by rfl

@[simp, grind =]
lemma discImpulseFlow_zero (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ) :
    discImpulseFlow A α i j k x₀ u 0 = edgeFlow α i j x₀ := by rfl

/-- Closed-form discrete-time edge flow under an impulse input at node $k$ for $t \ge 1$:
$F_{ij}(t)\vert^k = \alpha (\overline{e}_i - \overline{e}_j)^\top A^{t - 1}
(A x_0 + u\,\overline{e}_k)$. -/
theorem discImpulseFlow_eq (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (u : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    discImpulseFlow A α i j k x₀ u t =
      α * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (A ^ (t - 1) *ᵥ (A *ᵥ x₀ + u • Pi.single k 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [discImpulseFlow_def, edgeFlow_eq_dotProduct, discImpulseState_succ]
  simp only [Nat.add_sub_cancel]

/-- Linear scaling of `discImpulseFlow` in $u$ when $x_0 = 0$. -/
lemma discImpulseFlow_zero_init (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (u : ℝ) (t : ℕ) :
    discImpulseFlow A α i j k 0 u t = u * discImpulseFlow A α i j k 0 1 t := by
  cases t with
  | zero => simp [discImpulseFlow]
  | succ m =>
    simp only [discImpulseFlow, discImpulseState_succ, Matrix.mulVec_zero, zero_add, one_smul,
      Matrix.mulVec_smul, edgeFlow_smul]

end DiscreteImpulse

/-! ### Discrete- and continuous-time impulse-train dynamics and `\Phi_q` -/

section ImpulseTrain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Discrete-time impulse-train (finite-duration step) input of magnitude $u$ active on
$t = 0, 1, \dots, N$ and zero thereafter. -/
def discImpulseTrainInput (N : ℕ) (u : ℝ) (t : ℕ) : ℝ :=
  if t ≤ N then u else 0

/-- Definitional unfolding of `discImpulseTrainInput`. -/
theorem discImpulseTrainInput_def (N : ℕ) (u : ℝ) (t : ℕ) :
    discImpulseTrainInput N u t = if t ≤ N then u else 0 := by rfl

@[simp]
lemma discImpulseTrainInput_of_le {N t : ℕ} (u : ℝ) (ht : t ≤ N) :
    discImpulseTrainInput N u t = u := by
  simp [discImpulseTrainInput, ht]

@[simp]
lemma discImpulseTrainInput_of_gt {N t : ℕ} (u : ℝ) (ht : N < t) :
    discImpulseTrainInput N u t = 0 := by
  simp [discImpulseTrainInput, not_le.mpr ht]

/-- Discrete-time state trajectory under an impulse-train input of magnitude $u$ at node $k$
active on $t = 0, 1, \dots, N$. -/
def discImpulseTrainState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ)
    (t : ℕ) : n → ℝ :=
  discState A k x₀ (discImpulseTrainInput N u) t

/-- Definitional unfolding of `discImpulseTrainState`. -/
theorem discImpulseTrainState_def (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ)
    (t : ℕ) :
    discImpulseTrainState A k x₀ N u t =
      discState A k x₀ (discImpulseTrainInput N u) t := by rfl

@[simp, grind =]
lemma discImpulseTrainState_zero (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ) :
    discImpulseTrainState A k x₀ N u 0 = x₀ := by rfl

/-- One-step recurrence of `discImpulseTrainState`. -/
@[simp, grind =]
lemma discImpulseTrainState_succ (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ)
    (t : ℕ) :
    discImpulseTrainState A k x₀ N u (t + 1) =
      A *ᵥ discImpulseTrainState A k x₀ N u t +
        (if t ≤ N then u else 0) • Pi.single k 1 := by rfl

/-- Discrete-time edge flow along $i \to j$ under an impulse-train input of magnitude $u$ at
node $k$ active on $t = 0, 1, \dots, N$. -/
def discImpulseTrainFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (N : ℕ)
    (u : ℝ) (t : ℕ) : ℝ :=
  edgeFlow α i j (discImpulseTrainState A k x₀ N u t)

/-- Definitional unfolding of `discImpulseTrainFlow`. -/
theorem discImpulseTrainFlow_def (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (N : ℕ)
    (u : ℝ) (t : ℕ) :
    discImpulseTrainFlow A α i j k x₀ N u t =
      edgeFlow α i j (discImpulseTrainState A k x₀ N u t) := by rfl

/-- Closed form of `discImpulseTrainState` during $0 \le t \le N + 1$:
$x(t) = A^t x_0 + u \sum_{p=0}^{t - 1} A^p \overline{e}_k$. -/
theorem discImpulseTrainState_eq_of_le_succ (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ)
    (u : ℝ) {t : ℕ} (ht : t ≤ N + 1) :
    discImpulseTrainState A k x₀ N u t =
      A ^ t *ᵥ x₀ + u • ∑ p ∈ Finset.range t, (A ^ p) *ᵥ Pi.single k 1 := by
  induction t with
  | zero => simp [discImpulseTrainState]
  | succ t ih =>
    have htN : t ≤ N := Nat.le_of_succ_le_succ ht
    have iht := ih (Nat.le_succ_of_le htN)
    change A *ᵥ discImpulseTrainState A k x₀ N u t +
        discImpulseTrainInput N u t • Pi.single k 1 = _
    rw [iht, discImpulseTrainInput_of_le u htN, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hshift :
        (∑ p ∈ Finset.range t, A *ᵥ ((A ^ p) *ᵥ Pi.single k 1)) + Pi.single k 1 =
          ∑ p ∈ Finset.range (t + 1), (A ^ p) *ᵥ Pi.single k 1 := by
      rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    rw [add_assoc, ← smul_add, hshift]

/-- Closed form of `discImpulseTrainState` for $t \le N$:
$x(t) = A^t x_0 + u \sum_{p=0}^{t - 1} A^p \overline{e}_k$. -/
theorem discImpulseTrainState_eq_of_le (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ)
    (u : ℝ) {t : ℕ} (htN : t ≤ N) :
    discImpulseTrainState A k x₀ N u t =
      A ^ t *ᵥ x₀ + u • ∑ p ∈ Finset.range t, (A ^ p) *ᵥ Pi.single k 1 :=
  discImpulseTrainState_eq_of_le_succ A k x₀ N u (Nat.le_succ_of_le htN)

/-- Closed form of `discImpulseTrainState` after the active input window, for $N + 1 \le t$:
$x(t) = A^t x_0 + u \sum_{p=0}^{N} A^{p + t - N - 1} \overline{e}_k$. -/
theorem discImpulseTrainState_eq_of_gt (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ)
    (u : ℝ) {t : ℕ} (ht : N + 1 ≤ t) :
    discImpulseTrainState A k x₀ N u t =
      A ^ t *ᵥ x₀ + u • ∑ p ∈ Finset.range (N + 1), (A ^ (p + t - N - 1)) *ᵥ Pi.single k 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [discImpulseTrainState_eq_of_le_succ A k x₀ N u le_rfl]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show p + (N + 1) - N - 1 = p by omega]
  | succ m hm ih =>
    have hmgt : N < m := by omega
    change A *ᵥ discImpulseTrainState A k x₀ N u m +
        discImpulseTrainInput N u m • Pi.single k 1 = _
    rw [ih, discImpulseTrainInput_of_gt u hmgt, zero_smul, add_zero, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ', show p + m - N - 1 + 1 = p + (m + 1) - N - 1 by omega]

/-- Continuous-time state trajectory under a train of $N + 1$ impulses of magnitude $u$ applied
at node $k$ at times $t_p = p \tau$ ($p = 0, 1, \dots, N$). -/
noncomputable def contImpulseTrainState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ)
    (τ u t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀ +
    u • ∑ p ∈ Finset.range (N + 1),
      if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) *ᵥ Pi.single k 1 else 0

/-- Definitional unfolding of `contImpulseTrainState`. -/
theorem contImpulseTrainState_def (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ)
    (τ u t : ℝ) :
    contImpulseTrainState A k x₀ N τ u t =
      NormedSpace.exp (t • A) *ᵥ x₀ +
        u • ∑ p ∈ Finset.range (N + 1),
          if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) *ᵥ Pi.single k 1
          else 0 := by rfl

/-- Continuous-time edge flow along $i \to j$ under a train of $N + 1$ impulses of magnitude $u$
applied at node $k$ at times $t_p = p \tau$ ($p = 0, 1, \dots, N$). -/
noncomputable def contImpulseTrainFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ)
    (N : ℕ) (τ u t : ℝ) : ℝ :=
  edgeFlow α i j (contImpulseTrainState A k x₀ N τ u t)

/-- Definitional unfolding of `contImpulseTrainFlow`. -/
theorem contImpulseTrainFlow_def (A : Matrix n n ℝ) (α : ℝ) (i j k : n) (x₀ : n → ℝ) (N : ℕ)
    (τ u t : ℝ) :
    contImpulseTrainFlow A α i j k x₀ N τ u t =
      edgeFlow α i j (contImpulseTrainState A k x₀ N τ u t) := by rfl

/-- Cumulative transpose exponential sum $\Phi_q = \sum_{p=0}^q e^{p A^\top \tau}$ for a
continuous-time impulse train with inter-impulse spacing $\tau$. -/
noncomputable def contStepPhi (A : Matrix n n ℝ) (τ : ℝ) (q : ℕ) : Matrix n n ℝ :=
  ∑ p ∈ Finset.range (q + 1), NormedSpace.exp (((p : ℝ) * τ) • Aᵀ)

/-- Definitional unfolding of `contStepPhi`. -/
theorem contStepPhi_def (A : Matrix n n ℝ) (τ : ℝ) (q : ℕ) :
    contStepPhi A τ q = ∑ p ∈ Finset.range (q + 1), NormedSpace.exp (((p : ℝ) * τ) • Aᵀ) := by rfl

/-- Transpose of `contStepPhi`: $\Phi_q^\top = \sum_{p=0}^q e^{p A \tau}$. -/
theorem transpose_contStepPhi (A : Matrix n n ℝ) (τ : ℝ) (q : ℕ) :
    (contStepPhi A τ q)ᵀ = ∑ p ∈ Finset.range (q + 1), NormedSpace.exp (((p : ℝ) * τ) • A) := by
  rw [contStepPhi_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]

end ImpulseTrain

/-! ### Directed line adjacency matrix and path-weight product -/

section DirectedLineCarriers

/-- Weighted adjacency matrix of an $n$-node directed line network with uniform self-loop weight
`c` on the diagonal and directed edge weight `w j` on each edge $j \to j + 1$. -/
def directedLineMatrix (n : ℕ) (w : ℕ → ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then c else if i.val = j.val + 1 then w j.val else 0

/-- Definitional unfolding of `directedLineMatrix`. -/
theorem directedLineMatrix_def (n : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    directedLineMatrix n w c =
      Matrix.of fun i j ↦ if i = j then c else if i.val = j.val + 1 then w j.val else 0 := by rfl

@[simp, grind =]
theorem directedLineMatrix_apply (n : ℕ) (w : ℕ → ℝ) (c : ℝ) (i j : Fin n) :
    directedLineMatrix n w c i j =
      if i = j then c else if i.val = j.val + 1 then w j.val else 0 := by rfl

/-- Weighted adjacency matrix of a discrete-time $n$-node directed line network with no self-loops
($c = 0$) and edge weight `w j` on each edge $j \to j + 1$. -/
def discreteLineMatrix (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  directedLineMatrix n w 0

/-- Definitional unfolding of `discreteLineMatrix`. -/
theorem discreteLineMatrix_def (n : ℕ) (w : ℕ → ℝ) :
    discreteLineMatrix n w = directedLineMatrix n w 0 := by rfl

@[simp, grind =]
theorem discreteLineMatrix_apply (n : ℕ) (w : ℕ → ℝ) (i j : Fin n) :
    discreteLineMatrix n w i j = if i.val = j.val + 1 then w j.val else 0 := by
  rw [discreteLineMatrix_def, directedLineMatrix_apply]
  by_cases h1 : i = j
  · subst h1; simp
  · simp [h1]

/-- Directed path weight product $\rho_{ij} = \prod_{r=i}^{j-1} w_r$ along a directed line network,
equal to $1$ whenever $j \le i$. -/
def linePathProd (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∏ r ∈ Finset.Ico i j, w r

/-- Definitional unfolding of `linePathProd`. -/
theorem linePathProd_def (w : ℕ → ℝ) (i j : ℕ) :
    linePathProd w i j = ∏ r ∈ Finset.Ico i j, w r := by rfl

@[simp, grind =]
theorem linePathProd_self (w : ℕ → ℝ) (i : ℕ) : linePathProd w i i = 1 := by
  simp [linePathProd]

/-- Whenever `j ≤ i`, the empty path product equals `1`. -/
theorem linePathProd_eq_one_of_le (w : ℕ → ℝ) {i j : ℕ} (h : j ≤ i) :
    linePathProd w i j = 1 := by
  simp [linePathProd, Finset.Ico_eq_empty_of_le h]

@[simp, grind =]
theorem linePathProd_succ_self (w : ℕ → ℝ) (i : ℕ) : linePathProd w i (i + 1) = w i := by
  simp [linePathProd]

/-- Extending a directed path by one step multiplies the path weight product by `w j`. -/
theorem linePathProd_succ (w : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    linePathProd w i (j + 1) = linePathProd w i j * w j := by
  simp [linePathProd, Finset.prod_Ico_succ_top h]

/-- Multiplicativity of the path weight product along consecutive vertices:
$\rho_{ij} = \rho_{ik} \rho_{kj}$ for $i \le k \le j$. -/
theorem linePathProd_mul_linePathProd (w : ℕ → ℝ) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    linePathProd w i j = linePathProd w i k * linePathProd w k j := by
  simpa [linePathProd] using (Finset.prod_Ico_consecutive w hik hkj).symm

/-- Peeling off the first edge from a nonempty directed path factors out `w i`. -/
theorem linePathProd_succ_left (w : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    linePathProd w i j = w i * linePathProd w (i + 1) j := by
  rw [linePathProd_mul_linePathProd w (Nat.le_succ i) h, linePathProd_succ_self]

/-- If every edge weight along $[i, j)$ is positive, then $\rho_{ij} > 0$. -/
theorem linePathProd_pos (w : ℕ → ℝ) {i j : ℕ} (hw : ∀ r ∈ Finset.Ico i j, 0 < w r) :
    0 < linePathProd w i j :=
  Finset.prod_pos hw

/-- If every edge weight along $[i, j)$ is nonzero, then $\rho_{ij} \ne 0$. -/
theorem linePathProd_ne_zero (w : ℕ → ℝ) {i j : ℕ} (hw : ∀ r ∈ Finset.Ico i j, w r ≠ 0) :
    linePathProd w i j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hw

end DirectedLineCarriers

end Papers.arxiv_2609_06897
