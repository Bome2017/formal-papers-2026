module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28591.Defs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# Neural ODEs, Euler Discretization, and Small-Ratio Critical-Point Obstructions

Formalization of Section 3 and Appendices A.1 and B.1 of `arXiv:2603.28591v1` under standard Lean
axioms.

## Main declarations

- `IsContDiffMixed`, `NeuralODEArch`, `NeuralODEArch.eval`, `NeuralODEArch.IsWellPosedOn`,
  `nodeClass`, `nonAugmentedNodeClass`, `augmentedNodeClass`: mixed `C^{i,j}` regularity, neural
  ODE architectures, and non-augmented/augmented neural ODE classes.
- `eulerDiscretize`, `prop_resnet_neuralODE_a`, `prop_resnet_neuralODE_b`,
  `canonical_prop_resnet_neuralODE_b`: explicit Euler discretization of neural ODEs and smooth
  interpolation / continuous ODE realization of constant-dimension ResNets.
- `eulerDiscretization_error`, `cor_node_resnet_error_repaired`: global `O(δ)` explicit Euler
  discretization error bound and its sharp canonical specialization.
- `node_no_critical_points`, `NeuralODEArch.contDiffOn_eval`,
  `resnet_no_critical_points_alpha_small`, `canonical_resnet_no_critical_points_alpha_small`,
  `not_hasUniversalApprox_nonAugmentedNode`, `not_hasUniversalApprox_resnet_alpha_small`,
  `not_hasUniversalApprox_canonicalResnet_alpha_small`: non-existence of critical points and
  universal-approximation obstructions for scalar non-augmented neural ODEs and small-ratio ResNets.

## Source correspondence

- `\label{def:node}` & `\label{def:node_classes}`: `IsContDiffMixed`, `NeuralODEArch`,
  `NeuralODEArch.IsWellPosedOn`, `NeuralODEArch.IsNonAugmented`, `NeuralODEArch.IsAugmented`,
  `nodeClass`, `nonAugmentedNodeClass`, `augmentedNodeClass`.
- `\label{prop:resnet_neuralODE}` (and Appendix A.1): `eulerDiscretize`,
  `prop_resnet_neuralODE_a`, `prop_resnet_neuralODE_b`, `canonical_prop_resnet_neuralODE_b`.
- `\label{th:eulerdiscretization}` & `\label{cor:node_resnet_error}` (and Appendix B.1):
  `eulerDiscretization_error`, `cor_node_resnet_error_repaired`.
- `\label{th:node_criticalpoints}`, and
  `\label{th:uniapprox}`: `node_no_critical_points`, `NeuralODEArch.contDiffOn_eval`,
  `resnet_no_critical_points_alpha_small`, `canonical_resnet_no_critical_points_alpha_small`,
  `not_hasUniversalApprox_nonAugmentedNode`, `not_hasUniversalApprox_resnet_alpha_small`,
  `not_hasUniversalApprox_canonicalResnet_alpha_small`.

## Formalization Notes

- Proposition 3.4(b): assuming only `f_RN ∈ C^{k,0}` does not
  guarantee global existence of solutions on `[0, Lδ]` (e.g. `f_RN(h, _) = h^2` blows up in finite
  time). `prop_resnet_neuralODE_b` adds the required compact-parameter global Lipschitz bound in
  `h`, which holds automatically for canonical ResNets under `(A1)`
  (`canonical_prop_resnet_neuralODE_b`).
- Corollary 3.8: differentiating `W̃ σ(W h(t) + b) + b̃` wrt `t`
  in Appendix B.1 omits the chain-rule factor `W`, yielding an extra `1 / ω_∞` in the printed
  bound; `cor_node_resnet_error_repaired` proves the sharp bound without `1 / ω_∞`.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Set Topology
open scoped ContDiff Matrix NNReal

namespace Papers.arxiv_2603_28591

/-! ### Section 3.1: Mixed Regularity and Neural ODE Architectures -/

/-- Mixed `C^{i, j}` regularity of `f : E → P → F`: `C^i` in the first variable with jointly
continuous spatial derivatives up to order `i`, `C^j` in the second variable, and jointly
continuous. -/
def IsContDiffMixed {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : ℕ) (f : E → P → F) : Prop :=
  (∀ q : P, ContDiff ℝ i (fun h ↦ f h q)) ∧ (∀ h : E, ContDiff ℝ j (fun q ↦ f h q)) ∧
    Continuous (Function.uncurry f) ∧
    ∀ r ≤ i, Continuous (fun p : E × P ↦ iteratedFDeriv ℝ r (fun z ↦ f z p.2) p.1)
lemma isContDiffMixed_def {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : ℕ) (f : E → P → F) :
    IsContDiffMixed i j f ↔
      (∀ q : P, ContDiff ℝ i (fun h ↦ f h q)) ∧ (∀ h : E, ContDiff ℝ j (fun q ↦ f h q)) ∧
        Continuous (Function.uncurry f) ∧
        ∀ r ≤ i, Continuous (fun p : E × P ↦ iteratedFDeriv ℝ r (fun z ↦ f z p.2) p.1) := Iff.rfl

/-- Mixed regularity is monotone downward in both differentiability orders. -/
theorem IsContDiffMixed.of_le {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i i' j j' : ℕ} {f : E → P → F} (hf : IsContDiffMixed i j f)
    (hi : i' ≤ i) (hj : j' ≤ j) : IsContDiffMixed i' j' f :=
  ⟨fun q ↦ (hf.1 q).of_le (by exact_mod_cast hi), fun h ↦ (hf.2.1 h).of_le (by exact_mod_cast hj),
   hf.2.2.1, fun r hr ↦ hf.2.2.2 r (hr.trans hi)⟩

/-- Any jointly `C^n` map on `E × P` has mixed regularity `IsContDiffMixed i j` for `i, j ≤ n`. -/
theorem isContDiffMixed_of_contDiff {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i j : ℕ} {n : WithTop ℕ∞} {f : E → P → F} (hf : ContDiff ℝ n (Function.uncurry f))
    (hi : (i : WithTop ℕ∞) ≤ n) (hj : (j : WithTop ℕ∞) ≤ n) : IsContDiffMixed i j f := by
  refine ⟨fun q ↦ (hf.of_le hi).comp (contDiff_id.prodMk contDiff_const),
    fun h ↦ (hf.of_le hj).comp (contDiff_const.prodMk contDiff_id), hf.continuous, fun r hr ↦ ?_⟩
  let g : P × E → F := fun q ↦ Function.uncurry f (q.2, q.1)
  have hg : ContDiff ℝ n g := hf.comp (contDiff_snd.prodMk contDiff_fst)
  exact (_root_.ContDiff.continuous_iteratedFDeriv_prod_right hg r
    (le_trans (by exact_mod_cast hr) hi)).comp continuous_swap

/-- Joint `C^1` regularity implies `IsContDiffMixed 1 1`. -/
theorem isContDiffMixed_one_one_of_contDiff {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → P → F} (hf : ContDiff ℝ 1 (Function.uncurry f)) : IsContDiffMixed 1 1 f :=
  isContDiffMixed_of_contDiff hf le_rfl le_rfl

/-- Adding a linear state term `c • h` preserves `IsContDiffMixed k 0`. -/
theorem IsContDiffMixed.const_smul_fst_add {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {f : E → P → E}
    (hf : IsContDiffMixed k 0 f) (c : ℝ) : IsContDiffMixed k 0 (fun h q ↦ c • h + f h q) := by
  refine ⟨fun q ↦ (contDiff_const.smul contDiff_id).add (hf.1 q),
    fun h ↦ contDiff_zero.mpr (continuous_const.add (hf.2.1 h).continuous),
    (continuous_const.smul continuous_fst).add hf.2.2.1, fun r hr ↦ ?_⟩
  have hlin_cd : ContDiff ℝ r (fun z : E ↦ c • z) := contDiff_const.smul contDiff_id
  have hlin_cont : Continuous (fun p : E × P ↦ iteratedFDeriv ℝ r (fun z : E ↦ c • z) p.1) :=
    (hlin_cd.continuous_iteratedFDeriv le_rfl).comp continuous_fst
  have hsum_cont := hlin_cont.add (hf.2.2.2 r hr)
  refine hsum_cont.congr fun p ↦ ?_
  have hfp : ContDiff ℝ r (fun z ↦ f z p.2) := (hf.1 p.2).of_le (by exact_mod_cast hr)
  exact (congrFun (iteratedFDeriv_add hlin_cd hfp) p.1).symm

/-- A canonical two-affine block `(h, v) ↦ (CanonicalLayer.unflatten v).eval σ h` is jointly
`C^k` whenever `σ ∈ C^k(ℝ, ℝ)`. -/
theorem contDiff_uncurry_canonicalLayer_unflatten_eval {a m c : ℕ} {k : WithTop ℕ∞}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (Function.uncurry fun (h : Fin a → ℝ)
        (v : Fin (m * a + c * m + m + c) → ℝ) ↦ (CanonicalLayer.unflatten v).eval σ h) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hW : ∀ (r : Fin m) (j : Fin a), ContDiff ℝ k
      (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        (CanonicalLayer.unflatten p.2).W r j) := fun r j ↦
    (contDiff_apply ℝ (fun _ : Fin (m * a + c * m + m + c) ↦ ℝ) _).comp contDiff_snd
  have hWt : ∀ (r : Fin m), ContDiff ℝ k
      (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        (CanonicalLayer.unflatten p.2).Wtilde i r) := fun r ↦
    (contDiff_apply ℝ (fun _ : Fin (m * a + c * m + m + c) ↦ ℝ) _).comp contDiff_snd
  have hb : ∀ (r : Fin m), ContDiff ℝ k
      (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        (CanonicalLayer.unflatten p.2).b r) := fun r ↦
    (contDiff_apply ℝ (fun _ : Fin (m * a + c * m + m + c) ↦ ℝ) _).comp contDiff_snd
  have hbt : ContDiff ℝ k
      (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        (CanonicalLayer.unflatten p.2).btilde i) :=
    (contDiff_apply ℝ (fun _ : Fin (m * a + c * m + m + c) ↦ ℝ) _).comp contDiff_snd
  have hpre : ∀ r : Fin m, ContDiff ℝ k
      (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        (CanonicalLayer.unflatten p.2).preAct p.1 r) := fun r ↦ by
    have hmul : ContDiff ℝ k (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
        ∑ j : Fin a, (CanonicalLayer.unflatten p.2).W r j * p.1 j) :=
      ContDiff.sum fun j _ ↦
        (hW r j).mul ((contDiff_apply ℝ (fun _ : Fin a ↦ ℝ) j).comp contDiff_fst)
    simpa [CanonicalLayer.preAct_apply, Matrix.mulVec, dotProduct] using hmul.add (hb r)
  have hsum : ContDiff ℝ k (fun p : (Fin a → ℝ) × (Fin (m * a + c * m + m + c) → ℝ) ↦
      ∑ r : Fin m, (CanonicalLayer.unflatten p.2).Wtilde i r *
        σ ((CanonicalLayer.unflatten p.2).preAct p.1 r)) :=
    ContDiff.sum fun r _ ↦ (hWt r).mul (hσ.comp (hpre r))
  simpa [Function.uncurry, CanonicalLayer.eval_apply, Matrix.mulVec, dotProduct,
    NeuralNetwork.multidimAct_apply] using hsum.add hbt

/-- A canonical two-affine block `(h, v) ↦ (CanonicalLayer.unflatten v).eval σ h` satisfies
`IsContDiffMixed k 0` whenever `σ ∈ C^k(ℝ, ℝ)`. -/
theorem isContDiffMixed_canonicalLayer_unflatten_eval {a m c k : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) :
    IsContDiffMixed k 0 (fun (h : Fin a → ℝ) (v : Fin (m * a + c * m + m + c) → ℝ) ↦
      (CanonicalLayer.unflatten v).eval σ h) :=
  isContDiffMixed_of_contDiff (contDiff_uncurry_canonicalLayer_unflatten_eval hσ) le_rfl (by simp)

/-- Neural ordinary differential equation (neural ODE) architecture with time horizon `T`,
input/output transformations `λ, λ̃`, nonautonomous vector field `f`, continuous parameter curve
`θ`, and trajectory map `h_a(t)`. -/
@[ext]
structure NeuralODEArch (n_in n_hid n_out p : ℕ) where
  /-- Time horizon `T` of the initial value problem. -/
  timeHorizon : ℝ
  /-- Input transformation `λ : ℝ^{n_in} → ℝ^{n_hid}`. -/
  inputMap : (Fin n_in → ℝ) → (Fin n_hid → ℝ)
  /-- Output transformation `λ̃ : ℝ^{n_hid} → ℝ^{n_out}`. -/
  outputMap : (Fin n_hid → ℝ) → (Fin n_out → ℝ)
  /-- Parameterized vector field `f : ℝ^{n_hid} → ℝ^p → ℝ^{n_hid}`. -/
  vecField : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ)
  /-- Parameter curve `θ : ℝ → ℝ^p`. -/
  paramCurve : ℝ → (Fin p → ℝ)
  /-- Solution trajectories `a ↦ (t ↦ h_a(t))`. -/
  flowAt : (Fin n_hid → ℝ) → ℝ → (Fin n_hid → ℝ)

namespace NeuralODEArch

/-- Input-output map `Φ̄(x) = λ̃(h_{λ(x)}(T))` realized by a neural ODE architecture. -/
def eval {n_in n_hid n_out p : ℕ} (node : NeuralODEArch n_in n_hid n_out p) (x : Fin n_in → ℝ) :
    Fin n_out → ℝ := node.outputMap (node.flowAt (node.inputMap x) node.timeHorizon)
lemma eval_def {n_in n_hid n_out p : ℕ} (node : NeuralODEArch n_in n_hid n_out p)
    (x : Fin n_in → ℝ) :
    node.eval x = node.outputMap (node.flowAt (node.inputMap x) node.timeHorizon) := rfl

/-- Well-posedness of a `C^k` neural ODE architecture on an input domain `X`: `1 ≤ k`,
`0 < n_hid`, `0 ≤ T`, `λ, λ̃ ∈ C^k`, `θ ∈ C^0([0, T])`, `f ∈ C^{k,0}`, and for every initial
condition `a ∈ λ(X)`, `flowAt a` solves the IVP on `[0, T]`. -/
def IsWellPosedOn {n_in n_hid n_out p : ℕ} (k : ℕ)
    (node : NeuralODEArch n_in n_hid n_out p) (X : Set (Fin n_in → ℝ)) : Prop :=
  1 ≤ k ∧ 0 < n_hid ∧ 0 ≤ node.timeHorizon ∧ ContDiff ℝ k node.inputMap ∧
    ContDiff ℝ k node.outputMap ∧ ContinuousOn node.paramCurve (Icc 0 node.timeHorizon) ∧
    IsContDiffMixed k 0 node.vecField ∧ ∀ a ∈ node.inputMap '' X,
      ContinuousOn (node.flowAt a) (Icc 0 node.timeHorizon) ∧ node.flowAt a 0 = a ∧
      ∀ t ∈ Ioo 0 node.timeHorizon,
        HasDerivAt (node.flowAt a) (node.vecField (node.flowAt a t) (node.paramCurve t)) t
lemma isWellPosedOn_def {n_in n_hid n_out p : ℕ} (k : ℕ)
    (node : NeuralODEArch n_in n_hid n_out p) (X : Set (Fin n_in → ℝ)) :
    node.IsWellPosedOn k X ↔
      1 ≤ k ∧ 0 < n_hid ∧ 0 ≤ node.timeHorizon ∧ ContDiff ℝ k node.inputMap ∧
        ContDiff ℝ k node.outputMap ∧ ContinuousOn node.paramCurve (Icc 0 node.timeHorizon) ∧
        IsContDiffMixed k 0 node.vecField ∧ ∀ a ∈ node.inputMap '' X,
          ContinuousOn (node.flowAt a) (Icc 0 node.timeHorizon) ∧ node.flowAt a 0 = a ∧
          ∀ t ∈ Ioo 0 node.timeHorizon,
            HasDerivAt (node.flowAt a) (node.vecField (node.flowAt a t) (node.paramCurve t)) t :=
  Iff.rfl

/-- Non-augmented classification (`n_hid ≤ n_in`) for a neural ODE architecture. -/
def IsNonAugmented {n_in n_hid n_out p : ℕ} (_node : NeuralODEArch n_in n_hid n_out p) : Prop :=
  n_hid ≤ n_in
@[simp, grind =] lemma isNonAugmented_iff {n_in n_hid n_out p : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} : node.IsNonAugmented ↔ n_hid ≤ n_in := Iff.rfl

/-- Augmented classification (`n_in < n_hid`) for a neural ODE architecture. -/
def IsAugmented {n_in n_hid n_out p : ℕ} (_node : NeuralODEArch n_in n_hid n_out p) : Prop :=
  n_in < n_hid
@[simp, grind =] lemma isAugmented_iff {n_in n_hid n_out p : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} : node.IsAugmented ↔ n_in < n_hid := Iff.rfl

end NeuralODEArch

/-- Class `NODE^k(X, ℝ^{n_out})` of maps realized by `C^k` well-posed neural ODEs over `[0, T]`. -/
def nodeClass (k : ℕ) (T : ℝ) {n_in : ℕ} (X : Set (Fin n_in → ℝ)) (n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
    node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval}
@[simp, grind =] lemma mem_nodeClass_iff {k : ℕ} {T : ℝ} {n_in : ℕ} {X : Set (Fin n_in → ℝ)}
    {n_out : ℕ} {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nodeClass k T X n_out ↔ ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
      node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval := Iff.rfl

/-- Class `NODE^k_N(X, ℝ^{n_out})` of non-augmented (`n_hid ≤ n_in`) `C^k` neural ODEs. -/
def nonAugmentedNodeClass (k : ℕ) (T : ℝ) {n_in : ℕ} (X : Set (Fin n_in → ℝ)) (n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
    node.IsNonAugmented ∧ node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval}
@[simp, grind =] lemma mem_nonAugmentedNodeClass_iff {k : ℕ} {T : ℝ} {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} {n_out : ℕ} {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nonAugmentedNodeClass k T X n_out ↔
      ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
        node.IsNonAugmented ∧ node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval :=
  Iff.rfl

/-- Class `NODE^k_A(X, ℝ^{n_out})` of augmented (`n_in < n_hid`) `C^k` neural ODEs. -/
def augmentedNodeClass (k : ℕ) (T : ℝ) {n_in : ℕ} (X : Set (Fin n_in → ℝ)) (n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
    node.IsAugmented ∧ node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval}
@[simp, grind =] lemma mem_augmentedNodeClass_iff {k : ℕ} {T : ℝ} {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} {n_out : ℕ} {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ augmentedNodeClass k T X n_out ↔
      ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid n_out p),
        node.IsAugmented ∧ node.timeHorizon = T ∧ node.IsWellPosedOn k X ∧ Φ = node.eval := Iff.rfl

theorem nonAugmentedNodeClass_subset_nodeClass (k : ℕ) (T : ℝ) {n_in : ℕ}
    (X : Set (Fin n_in → ℝ)) (n_out : ℕ) :
    nonAugmentedNodeClass k T X n_out ⊆ nodeClass k T X n_out := by
  rintro Φ ⟨n_hid, p, node, _, hT, hwp, rfl⟩; exact ⟨n_hid, p, node, hT, hwp, rfl⟩

theorem augmentedNodeClass_subset_nodeClass (k : ℕ) (T : ℝ) {n_in : ℕ}
    (X : Set (Fin n_in → ℝ)) (n_out : ℕ) :
    augmentedNodeClass k T X n_out ⊆ nodeClass k T X n_out := by
  rintro Φ ⟨n_hid, p, node, _, hT, hwp, rfl⟩; exact ⟨n_hid, p, node, hT, hwp, rfl⟩

/-! ### Section 3.2 & Appendix A.1: Explicit Euler Discretization and Equivalence -/

/-- Explicit Euler discretization of a neural ODE with `L` steps (`ε = 1`, `δ = T / L`,
`θ_l = θ(l δ)` for `l : Fin L`). -/
noncomputable def eulerDiscretize {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) : ResNetArch n_in n_hid n_out L where
  skipParam := 1; resParam := node.timeHorizon / L; paramDim _ := p
  inputMap := node.inputMap; outputMap := node.outputMap; resFunc _ := node.vecField
  params l := node.paramCurve (((l : ℕ) : ℝ) * (node.timeHorizon / L))
@[simp, grind =] lemma eulerDiscretize_skipParam {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) : (eulerDiscretize node L).skipParam = 1 :=
  rfl
@[simp, grind =] lemma eulerDiscretize_resParam {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) :
    (eulerDiscretize node L).resParam = node.timeHorizon / L := rfl
@[simp, grind =] lemma eulerDiscretize_inputMap {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) :
    (eulerDiscretize node L).inputMap = node.inputMap := rfl
@[simp, grind =] lemma eulerDiscretize_outputMap {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) :
    (eulerDiscretize node L).outputMap = node.outputMap := rfl
@[simp, grind =] lemma eulerDiscretize_paramDim {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) (l : Fin L) :
    (eulerDiscretize node L).paramDim l = p := rfl
@[simp, grind =] lemma eulerDiscretize_resFunc {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) (l : Fin L) :
    (eulerDiscretize node L).resFunc l = node.vecField := rfl
@[simp, grind =] lemma eulerDiscretize_params {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) (L : ℕ) (l : Fin L) :
    (eulerDiscretize node L).params l =
      node.paramCurve (((l : ℕ) : ℝ) * (node.timeHorizon / L)) := rfl

/-- Explicit Euler discretization of a well-posed `C^k` neural ODE with `T > 0` and `L ≥ 1` yields
a well-formed `C^k` ResNet with `ε = 1` and `δ = T / L`. -/
theorem prop_resnet_neuralODE_a {n_in n_hid n_out p k L : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} {X : Set (Fin n_in → ℝ)}
    (hwp : node.IsWellPosedOn k X) (hT : 0 < node.timeHorizon) (hL : 0 < L) :
    (eulerDiscretize node L).IsWellFormed k := by
  rcases hwp with ⟨_, hnhid, _, hlam, hlamT, _, hf_mixed, _⟩
  exact ⟨one_pos, div_pos hT (Nat.cast_pos.mpr hL), hnhid, hlam, hlamT, fun _ ↦ hf_mixed.1 _⟩

/-- The map `(eulerDiscretize node L).eval` lies in `resnetClass k 1 (T / L) n_in n_out`. -/
theorem eulerDiscretize_eval_mem_resnetClass {n_in n_hid n_out p k L : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} {X : Set (Fin n_in → ℝ)}
    (hwp : node.IsWellPosedOn k X) :
    (eulerDiscretize node L).eval ∈ resnetClass k 1 (node.timeHorizon / L) n_in n_out := by
  rcases hwp with ⟨_, hnhid, _, hlam, hlamT, _, hf_mixed, _⟩
  exact ⟨n_hid, L, eulerDiscretize node L, hnhid, rfl, rfl,
    ⟨hlam, hlamT, fun _ ↦ hf_mixed.1 _⟩, rfl⟩

/-- Smooth Lagrange polynomial interpolation of `θs : Fin L → Fin p → ℝ` at nodes `l * δ`. -/
private noncomputable def lagrangeParamCurve {L p : ℕ} (δ : ℝ) (θs : Fin L → Fin p → ℝ)
    (t : ℝ) : Fin p → ℝ :=
  ∑ l : Fin L, (∏ j ∈ Finset.univ.erase l,
    ((t - ((j : ℕ) : ℝ) * δ) / (((l : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ))) • θs l

private lemma contDiff_lagrangeParamCurve {L p : ℕ} (δ : ℝ) (θs : Fin L → Fin p → ℝ) :
    ContDiff ℝ ∞ (lagrangeParamCurve δ θs) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hdef : (fun t : ℝ ↦ lagrangeParamCurve δ θs t i) = fun t : ℝ ↦ ∑ l : Fin L,
      (∏ j ∈ Finset.univ.erase l, (t - ((j : ℕ) : ℝ) * δ) /
        (((l : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ)) * θs l i := by
    ext t; simp [lagrangeParamCurve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdef]
  exact ContDiff.sum fun l _ ↦
    (contDiff_prod fun j _ ↦ (contDiff_id.sub contDiff_const).div_const _).mul contDiff_const

private lemma lagrangeParamCurve_at_node {L p : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (θs : Fin L → Fin p → ℝ) (m : Fin L) :
    lagrangeParamCurve δ θs (((m : ℕ) : ℝ) * δ) = θs m := by
  rw [lagrangeParamCurve, Finset.sum_eq_single m]
  · have hprod : ∏ j ∈ Finset.univ.erase m, (((m : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ) /
        (((m : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ) = 1 :=
      Finset.prod_eq_one fun j hj ↦ div_self fun h0 ↦ by
        have : (((m : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * δ = 0 := by linarith
        rcases mul_eq_zero.mp this with hsub | h0'
        · have heq : m = j := Fin.ext (Nat.cast_injective (sub_eq_zero.mp hsub))
          exact (Finset.mem_erase.mp hj).1 heq.symm
        · exact hδ h0'
    rw [hprod, one_smul]
  · intro l _ hlm
    have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ m⟩
    have hprod : ∏ j ∈ Finset.univ.erase l, (((m : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ) /
        (((l : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ) = 0 := Finset.prod_eq_zero hm_mem (by simp)
    rw [hprod, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma continuousOn_iteratedFDeriv_add_linear {n_hid p k : ℕ} {f_RN :
    (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ)} {θ : ℝ → (Fin p → ℝ)} {T c : ℝ}
    (hf_mixed : IsContDiffMixed k 0 f_RN) (hθ_cont : ContinuousOn θ (Icc 0 T))
    (r : ℕ) (hr : r ≤ k) :
    ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦
        iteratedFDeriv ℝ r (fun h ↦ c • h + f_RN h (θ q.1)) q.2) (Icc 0 T ×ˢ univ) := by
  have hg_mixed : IsContDiffMixed k 0 (fun h v ↦ c • h + f_RN h v) :=
    hf_mixed.const_smul_fst_add c
  have hcomp : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ (q.2, θ q.1)) (Icc 0 T ×ˢ univ) :=
    continuous_snd.continuousOn.prodMk (hθ_cont.comp continuous_fst.continuousOn fun q hq ↦ hq.1)
  exact (hg_mixed.2.2.2 r hr).comp_continuousOn hcomp

/-- Under uniform compact-parameter global Lipschitz continuity of `f_RN`, any well-formed `C^k`
ResNet (`k ≥ 1`, `L ≥ 1`) with constant parameter dimension `p` and shared layer residual `f_RN`
arises as the explicit Euler discretization of a well-posed `C^k` neural ODE over `[0, L δ]`. -/
theorem prop_resnet_neuralODE_b {n_in n_hid n_out L p k : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (X : Set (Fin n_in → ℝ))
    (hk : 1 ≤ k) (hL : 0 < L) (hwf : net.IsWellFormed k)
    (hp : ∀ l : Fin L, net.paramDim l = p)
    (f_RN : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ))
    (hf_eq : ∀ (l : Fin L) (h : Fin n_hid → ℝ) (v : Fin (net.paramDim l) → ℝ),
      net.resFunc l h v = f_RN h (v ∘ Fin.cast (hp l).symm))
    (hf_mixed : IsContDiffMixed k 0 f_RN)
    (hf_lip : ∀ C : Set (Fin p → ℝ), IsCompact C →
      ∃ K : ℝ, ∀ q ∈ C, ∀ h₁ h₂ : Fin n_hid → ℝ, ‖f_RN h₁ q - f_RN h₂ q‖ ≤ K * ‖h₁ - h₂‖) :
    ∃ node : NeuralODEArch n_in n_hid n_out p,
      node.timeHorizon = (L : ℝ) * net.resParam ∧ node.inputMap = net.inputMap ∧
      node.outputMap = net.outputMap ∧
      node.vecField = (fun h q ↦ ((net.skipParam - 1) / net.resParam) • h + f_RN h q) ∧
      node.IsWellPosedOn k X ∧
      (∀ (l : Fin (L + 1)) (h₀ : Fin n_hid → ℝ),
        (eulerDiscretize node L).hiddenState l h₀ = net.hiddenState l h₀) ∧
      (eulerDiscretize node L).eval = net.eval := by
  rcases hwf with ⟨hε, hδ, hnhid, hlam, hlamT, _⟩
  let δ : ℝ := net.resParam
  let T : ℝ := (L : ℝ) * δ
  have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg L) hδ.le
  let θs : Fin L → Fin p → ℝ := fun l ↦ net.params l ∘ Fin.cast (hp l).symm
  let θ : ℝ → Fin p → ℝ := lagrangeParamCurve δ θs
  have hθ_cont : Continuous θ := (contDiff_lagrangeParamCurve δ θs).continuous
  let c : ℝ := (net.skipParam - 1) / δ
  let F_vec : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ) := fun h q ↦ c • h + f_RN h q
  let F : ℝ → (Fin n_hid → ℝ) → (Fin n_hid → ℝ) := fun t h ↦ F_vec h (θ t)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) := by
    have hF_mixed : IsContDiffMixed k 0 F_vec := hf_mixed.const_smul_fst_add c
    exact hF_mixed.2.2.1.continuousOn.comp
      (continuous_snd.continuousOn.prodMk (hθ_cont.continuousOn.comp continuous_fst.continuousOn
        fun _ _ ↦ mem_univ _)) fun _ _ ↦ mem_univ _
  obtain ⟨K₀, hK₀⟩ :=
    hf_lip (θ '' Icc 0 T) (isCompact_Icc.image_of_continuousOn hθ_cont.continuousOn)
  let K : ℝ := |c| + max K₀ 0
  have hF_lip : ∀ t ∈ Icc 0 T, ∀ h₁ h₂ : Fin n_hid → ℝ, ‖F t h₁ - F t h₂‖ ≤ K * ‖h₁ - h₂‖ := by
    intro t ht h₁ h₂
    have hdiff : F t h₁ - F t h₂ = c • (h₁ - h₂) + (f_RN h₁ (θ t) - f_RN h₂ (θ t)) := by
      simp only [F, F_vec, smul_sub]; abel
    rw [hdiff]
    have h1 : ‖c • (h₁ - h₂)‖ = |c| * ‖h₁ - h₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖f_RN h₁ (θ t) - f_RN h₂ (θ t)‖ ≤ max K₀ 0 * ‖h₁ - h₂‖ :=
      (hK₀ (θ t) ⟨t, ht, rfl⟩ h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (norm_nonneg _))
    calc ‖c • (h₁ - h₂) + (f_RN h₁ (θ t) - f_RN h₂ (θ t))‖
      _ ≤ ‖c • (h₁ - h₂)‖ + ‖f_RN h₁ (θ t) - f_RN h₂ (θ t)‖ := norm_add_le _ _
      _ ≤ |c| * ‖h₁ - h₂‖ + max K₀ 0 * ‖h₁ - h₂‖ := add_le_add h1.le h2
      _ = K * ‖h₁ - h₂‖ := by simp only [K]; ring
  let node : NeuralODEArch n_in n_hid n_out p :=
    { timeHorizon := T
      inputMap := net.inputMap
      outputMap := net.outputMap
      vecField := F_vec
      paramCurve := θ
      flowAt := fun a ↦ ODE.nonautFlow F 0 T 0 a }
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_nn⟩
  have hδ_eq : T / L = δ := by
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    simp only [T]; field_simp
  have hstate : ∀ (m : ℕ) (hm : m ≤ L) (h₀ : Fin n_hid → ℝ),
      (eulerDiscretize node L).hiddenState ⟨m, Nat.lt_succ_of_le hm⟩ h₀ =
        net.hiddenState ⟨m, Nat.lt_succ_of_le hm⟩ h₀ := by
    intro m
    induction m with
    | zero => intro _ h₀; rfl
    | succ m ih =>
      intro hm h₀
      have hmL : m < L := Nat.lt_of_succ_le hm
      let ml : Fin L := ⟨m, hmL⟩
      have ih' := ih (Nat.le_of_lt hmL) h₀
      change (eulerDiscretize node L).hiddenState ml.succ h₀ = net.hiddenState ml.succ h₀
      rw [ResNetArch.hiddenState_succ, ResNetArch.hiddenState_succ,
        show ml.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hmL)⟩ from rfl, ih']
      simp only [eulerDiscretize_skipParam, eulerDiscretize_resParam, eulerDiscretize_resFunc,
        eulerDiscretize_params]
      change 1 • net.hiddenState ml.castSucc h₀ +
          (node.timeHorizon / L) •
            (c • net.hiddenState ml.castSucc h₀ +
              f_RN (net.hiddenState ml.castSucc h₀)
                (lagrangeParamCurve δ θs ((m : ℝ) * (T / L)))) =
        net.skipParam • net.hiddenState ml.castSucc h₀ +
          net.resParam • net.resFunc ml (net.hiddenState ml.castSucc h₀) (net.params ml)
      rw [hδ_eq, lagrangeParamCurve_at_node hδ.ne' θs ml, hf_eq ml]
      dsimp only [θs]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, c, δ]
      field_simp [hδ.ne']
      ring
  refine ⟨node, rfl, rfl, rfl, rfl, ⟨hk, hnhid, hT_nn, hlam, hlamT, hθ_cont.continuousOn,
    hf_mixed.const_smul_fst_add c, fun a _ ↦ ?_⟩, fun l h₀ ↦ hstate l.val (Fin.is_le l) h₀, ?_⟩
  · refine ⟨ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip a,
      ODE.nonautFlow_init F ht₀ a, fun t ht ↦ ?_⟩
    exact ODE.hasDerivAt_nonautFlow ht₀ hF_cont hF_lip a ht
  · ext x i
    simp only [ResNetArch.eval_def, ResNetArch.hiddenAt_def, eulerDiscretize_outputMap,
      eulerDiscretize_inputMap]
    change net.outputMap ((eulerDiscretize node L).hiddenState (Fin.last L) (net.inputMap x)) i =
      net.outputMap (net.hiddenState (Fin.last L) (net.inputMap x)) i
    rw [show Fin.last L = ⟨L, Nat.lt_succ_self L⟩ from rfl, hstate L le_rfl (net.inputMap x)]

private lemma canonicalLayer_unflatten_eval_cast {a m₁ m₂ c : ℕ} (hm : m₁ = m₂)
    (σ : ℝ → ℝ) (h : Fin a → ℝ) (v : Fin (m₁ * a + c * m₁ + m₁ + c) → ℝ) :
    (CanonicalLayer.unflatten v).eval σ h =
      (CanonicalLayer.unflatten (v ∘ Fin.cast (by rw [hm]))).eval σ h := by
  subst hm; rfl

/-- Canonical `(A1)` continuous-time embedding: when `cnet` has constant intermediate width `m`
and a shared `K_σ`-Lipschitz `C^k` activation `σ`, global Lipschitz continuity holds automatically
and `cnet` is the explicit Euler discretization of a well-posed `C^k` neural ODE. -/
theorem canonical_prop_resnet_neuralODE_b {n_in n_hid n_out L m k : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (X : Set (Fin n_in → ℝ))
    (hk : 1 ≤ k) (hL : 0 < L) (hwf : cnet.IsWellFormed k)
    (hm : ∀ l : Fin L, cnet.interDim l = m) (σ : ℝ → ℝ) (hact : ∀ l : Fin L, cnet.act l = σ)
    {K_σ : ℝ} (hσ_lip : IsActLipschitz (fun _ : Unit ↦ σ) K_σ) :
    ∃ node : NeuralODEArch n_in n_hid n_out (m * n_hid + n_hid * m + m + n_hid),
      node.timeHorizon = (L : ℝ) * cnet.resParam ∧
      node.inputMap = cnet.inputMap ∧
      node.outputMap = cnet.outputMap ∧
      node.IsWellPosedOn k X ∧
      (∀ (l : Fin (L + 1)) (h₀ : Fin n_hid → ℝ),
        (eulerDiscretize node L).hiddenState l h₀ = cnet.toResNetArch.hiddenState l h₀) ∧
      (eulerDiscretize node L).eval = cnet.eval := by
  let p : ℕ := m * n_hid + n_hid * m + m + n_hid
  have hp : ∀ l : Fin L, cnet.toResNetArch.paramDim l = p := fun l ↦ by
    simp [p, hm l]
  let f_RN : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ) :=
    fun h v ↦ (CanonicalLayer.unflatten v).eval σ h
  have hσ_cd : ContDiff ℝ k σ := by
    have l0 : Fin L := ⟨0, hL⟩
    simpa [hact l0] using hwf.2.2.2.2.2 l0
  have hf_lip : ∀ C : Set (Fin p → ℝ), IsCompact C →
      ∃ K : ℝ, ∀ q ∈ C, ∀ h₁ h₂ : Fin n_hid → ℝ, ‖f_RN h₁ q - f_RN h₂ q‖ ≤ K * ‖h₁ - h₂‖ := by
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · exact ⟨0, fun q hq ↦ absurd hq (Set.notMem_empty q)⟩
    · have hcontW : Continuous fun q : Fin p → ℝ ↦
          matInfNorm (CanonicalLayer.unflatten (a := n_hid) (m := m) (c := n_hid) q).W := by
        open scoped Matrix.Norms.Operator in
        exact continuous_norm.comp <| continuous_matrix fun _ _ ↦ continuous_apply _
      have hcontWt : Continuous fun q : Fin p → ℝ ↦
          matInfNorm (CanonicalLayer.unflatten (a := n_hid) (m := m) (c := n_hid) q).Wtilde := by
        open scoped Matrix.Norms.Operator in
        exact continuous_norm.comp <| continuous_matrix fun _ _ ↦ continuous_apply _
      obtain ⟨q₁, _, hq₁⟩ := hC.exists_isMaxOn hC_ne hcontW.continuousOn
      obtain ⟨q₂, _, hq₂⟩ := hC.exists_isMaxOn hC_ne hcontWt.continuousOn
      let ω₀ := matInfNorm (CanonicalLayer.unflatten (a := n_hid) (m := m) (c := n_hid) q₁).W
      let ωt := matInfNorm (CanonicalLayer.unflatten (a := n_hid) (m := m) (c := n_hid) q₂).Wtilde
      refine ⟨ωt * K_σ * ω₀, fun q hq h₁ h₂ ↦ ?_⟩
      let θ := CanonicalLayer.unflatten (a := n_hid) (m := m) (c := n_hid) q
      have hdiff : f_RN h₁ q - f_RN h₂ q =
          θ.Wtilde *ᵥ (NeuralNetwork.multidimAct σ (θ.preAct h₁) -
            NeuralNetwork.multidimAct σ (θ.preAct h₂)) := by
        ext i
        simp only [f_RN, CanonicalLayer.eval_apply, Pi.sub_apply, Matrix.mulVec_sub]
        ring
      have hact_lip : ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
          NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ ≤ K_σ * ‖θ.preAct h₁ - θ.preAct h₂‖ := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hσ_lip.1.le (norm_nonneg _))).2 fun i ↦ ?_
        have hli := (hσ_lip.2 ()).norm_sub_le (θ.preAct h₁ i) (θ.preAct h₂ i)
        rw [Real.coe_toNNReal K_σ hσ_lip.1.le] at hli
        exact hli.trans (mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (θ.preAct h₁ - θ.preAct h₂) i) hσ_lip.1.le)
      have hpre_lip : ‖θ.preAct h₁ - θ.preAct h₂‖ ≤ ω₀ * ‖h₁ - h₂‖ := by
        have hpd : θ.preAct h₁ - θ.preAct h₂ = θ.W *ᵥ (h₁ - h₂) := by
          ext i; simp [CanonicalLayer.preAct_apply, Matrix.mulVec_sub]
        rw [hpd]
        exact (norm_mulVec_le_matInfNorm θ.W (h₁ - h₂)).trans
          (mul_le_mul_of_nonneg_right (hq₁ hq) (norm_nonneg _))
      rw [hdiff]
      calc ‖θ.Wtilde *ᵥ (NeuralNetwork.multidimAct σ (θ.preAct h₁) -
              NeuralNetwork.multidimAct σ (θ.preAct h₂))‖
        _ ≤ matInfNorm θ.Wtilde * ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
              NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ := norm_mulVec_le_matInfNorm _ _
        _ ≤ ωt * (K_σ * (ω₀ * ‖h₁ - h₂‖)) :=
            mul_le_mul (hq₂ hq) (hact_lip.trans (mul_le_mul_of_nonneg_left hpre_lip hσ_lip.1.le))
              (norm_nonneg _) (matInfNorm_nonneg _)
        _ = (ωt * K_σ * ω₀) * ‖h₁ - h₂‖ := by ring
  obtain ⟨node, hT, hin, hout, _, hwp, hst, hev⟩ :=
    prop_resnet_neuralODE_b cnet.toResNetArch X hk hL hwf.toResNetArch hp f_RN
      (fun l h v ↦ by
        change (CanonicalLayer.unflatten v).eval (cnet.act l) h =
          (CanonicalLayer.unflatten (v ∘ Fin.cast (hp l).symm)).eval σ h
        rw [hact l]
        exact canonicalLayer_unflatten_eval_cast (hm l) σ h v)
      (isContDiffMixed_canonicalLayer_unflatten_eval hσ_cd) hf_lip
  exact ⟨node, hT, hin, hout, hwp, hst, hev⟩

/-! ### Section 3.2 & Appendix B.1: Explicit Euler Discretization Error -/

private lemma integral_sub_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hh_cont : ContinuousOn h (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hh_deriv : ∀ t ∈ Ioo a b, HasDerivAt h (g t) t) :
    h b - h a = ∫ s in a..b, g s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hh_cont hh_deriv
    (hg_cont.intervalIntegrable_of_Icc hab)).symm

private lemma norm_taylor_rem_le_of_second_deriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h g : ℝ → E} {T t₀ t₁ M : ℝ}
    (h0t₀ : 0 ≤ t₀) (ht₀t₁ : t₀ < t₁) (ht₁T : t₁ ≤ T)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hh_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt h (g t) t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hM_nn : 0 ≤ M) (hd2 : ∀ t ∈ Ioo 0 T, ‖deriv (deriv h) t‖ ≤ M) :
    ‖h t₁ - h t₀ - (t₁ - t₀) • g t₀‖ ≤ M * (t₁ - t₀) ^ 2 / 2 := by
  have hsub : Icc t₀ t₁ ⊆ Icc 0 T := fun s hs ↦ ⟨h0t₀.trans hs.1, hs.2.trans ht₁T⟩
  have hint_h := integral_sub_eq_of_hasDerivAt ht₀t₁.le (hh_cont.mono hsub) (hg_cont.mono hsub)
    fun t ht ↦ hh_deriv t ⟨h0t₀.trans_lt ht.1, ht.2.trans_le ht₁T⟩
  have hint_c : (t₁ - t₀) • g t₀ = ∫ _ in t₀..t₁, g t₀ :=
    (intervalIntegral.integral_const (g t₀)).symm
  have hrem : h t₁ - h t₀ - (t₁ - t₀) • g t₀ = ∫ s in t₀..t₁, (g s - g t₀) := by
    rw [hint_h, hint_c, ← intervalIntegral.integral_sub
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc ht₀t₁.le)
      continuousOn_const.intervalIntegrable]
  have hg_lip : ∀ s ∈ Icc t₀ t₁, ‖g s - g t₀‖ ≤ M * (s - t₀) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · simp
    · let a : ℕ → ℝ := fun n ↦ t₀ + (s - t₀) / ((n : ℝ) + 3)
      let b : ℕ → ℝ := fun n ↦ s - (s - t₀) / ((n : ℝ) + 3)
      have hgap : ∀ n : ℕ, 0 < (s - t₀) / ((n : ℝ) + 3) := fun n ↦
        div_pos (sub_pos.mpr hts) (by positivity)
      have hbd : ∀ n : ℕ, ‖g (b n) - g (a n)‖ ≤ M * (s - t₀) := fun n ↦ by
        have hab_lt : a n < b n := by
          have hlt2 : (2 : ℝ) / ((n : ℝ) + 3) < 1 :=
            (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 2 < n + 3))
          have : 2 * ((s - t₀) / ((n : ℝ) + 3)) < s - t₀ := by
            rw [show 2 * ((s - t₀) / ((n : ℝ) + 3)) = (2 / ((n : ℝ) + 3)) * (s - t₀) by ring]
            exact mul_lt_of_lt_one_left (sub_pos.mpr hts) hlt2
          dsimp only [a, b]; linarith
        have ha0 : 0 < a n := by linarith [hgap n, h0t₀]
        have hbT : b n < T := by linarith [hgap n, hs.2, ht₁T]
        have hIcc_sub : Icc (a n) (b n) ⊆ Ioo 0 T :=
          fun τ hτ ↦ ⟨ha0.trans_le hτ.1, hτ.2.trans_lt hbT⟩
        have hmvt := (convex_Icc (a n) (b n)).norm_image_sub_le_of_norm_deriv_le
          (fun τ hτ ↦ hg_diff τ (hIcc_sub hτ))
          (fun τ hτ ↦ by
            have hτ_open : τ ∈ Ioo 0 T := hIcc_sub hτ
            have hev : deriv h =ᶠ[𝓝 τ] g :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ_open) fun r hr ↦
                (hh_deriv r hr).deriv
            rw [← hev.deriv_eq]
            exact hd2 τ hτ_open)
          (left_mem_Icc.mpr hab_lt.le) (right_mem_Icc.mpr hab_lt.le)
        have hnorm_ba : ‖b n - a n‖ ≤ s - t₀ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab_lt.le)]
          dsimp only [a, b]; linarith [hgap n]
        exact hmvt.trans (mul_le_mul_of_nonneg_left hnorm_ba hM_nn)
      have ha_tend : Tendsto a atTop (𝓝[Icc 0 T] t₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ ⟨by linarith [hgap n, h0t₀],
            by have : a n ≤ s := by
                 dsimp only [a]
                 have : (s - t₀) / ((n : ℝ) + 3) ≤ s - t₀ :=
                   div_le_self (sub_nonneg.mpr hts.le) (by linarith)
                 linarith
               exact this.trans (hs.2.trans ht₁T)⟩)
        have : Tendsto (fun n : ℕ ↦ t₀ + (s - t₀) * ((n : ℝ) + 3)⁻¹) atTop
            (𝓝 (t₀ + (s - t₀) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              tendsto_const_nhds).inv_tendsto_atTop)
        simpa [a, div_eq_mul_inv] using this
      have hb_tend : Tendsto b atTop (𝓝[Icc 0 T] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n ↦ ⟨by
            have : (s - t₀) / ((n : ℝ) + 3) ≤ s - t₀ :=
              div_le_self (sub_nonneg.mpr hts.le) (by linarith)
            dsimp only [b]; linarith,
            by linarith [hgap n, hs.2, ht₁T]⟩)
        have : Tendsto (fun n : ℕ ↦ s - (s - t₀) * ((n : ℝ) + 3)⁻¹) atTop
            (𝓝 (s - (s - t₀) * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              tendsto_const_nhds).inv_tendsto_atTop)
        simpa [b, div_eq_mul_inv] using this
      have hga : Tendsto (fun n ↦ g (a n)) atTop (𝓝 (g t₀)) :=
        (hg_cont t₀ (hsub ⟨le_rfl, ht₀t₁.le⟩)).tendsto.comp ha_tend
      have hgb : Tendsto (fun n ↦ g (b n)) atTop (𝓝 (g s)) :=
        (hg_cont s (hsub hs)).tendsto.comp hb_tend
      exact le_of_tendsto ((hgb.sub hga).norm) (Filter.Eventually.of_forall hbd)
  rw [hrem]
  have hint_g : IntervalIntegrable (fun s ↦ g s - g t₀) volume t₀ t₁ :=
    ((hg_cont.mono hsub).sub continuousOn_const).intervalIntegrable_of_Icc ht₀t₁.le
  have hint_rhs : IntervalIntegrable (fun s ↦ M * (s - t₀)) volume t₀ t₁ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hle_int : ‖∫ s in t₀..t₁, (g s - g t₀)‖ ≤ ∫ s in t₀..t₁, M * (s - t₀) :=
    intervalIntegral.norm_integral_le_of_norm_le ht₀t₁.le
      (Filter.Eventually.of_forall fun s hs ↦ hg_lip s ⟨hs.1.le, hs.2⟩) hint_rhs
  have heval : ∫ s in t₀..t₁, M * (s - t₀) = M * (t₁ - t₀) ^ 2 / 2 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ M * (s - t₀) ^ 2 / 2) (f' := fun s ↦ M * (s - t₀))
      (fun s _ ↦ by
        have hd1 : HasDerivAt (fun r ↦ (r - t₀) ^ 2) (2 * (s - t₀)) s := by
          simpa [pow_one] using ((hasDerivAt_id s).sub_const t₀).fun_pow 2
        have hd2 : HasDerivAt (fun r ↦ M * (r - t₀) ^ 2 / 2) (M * (2 * (s - t₀)) / 2) s :=
          (hd1.const_mul M).div_const 2
        convert hd2 using 1
        ring)
      hint_rhs (a := t₀) (b := t₁)
    simpa using this
  exact hle_int.trans_eq heval

/-- Explicit Euler discretization error bound (`O(δ)`) between a `C^1` neural ODE and its
`L`-step explicit Euler ResNet approximation. -/
theorem eulerDiscretization_error {n_in n_hid n_out p L : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} {X : Set (Fin n_in → ℝ)}
    (hwp : node.IsWellPosedOn 1 X) (hT : 0 < node.timeHorizon) (hL : 0 < L)
    (hf_cd : ContDiff ℝ 1 (Function.uncurry node.vecField))
    (hθ_cd : ContDiffOn ℝ 1 node.paramCurve (Icc 0 node.timeHorizon))
    {K_ltilde K_θ M_θ : ℝ} (hK_ltilde_nn : 0 ≤ K_ltilde)
    (h_out_lip : LipschitzWith K_ltilde.toNNReal node.outputMap)
    (hK_pos : 0 < K_θ)
    (hf_lip : ∀ t ∈ Icc 0 node.timeHorizon, ∀ h₁ h₂ : Fin n_hid → ℝ,
      ‖node.vecField h₁ (node.paramCurve t) - node.vecField h₂ (node.paramCurve t)‖ ≤
        K_θ * ‖h₁ - h₂‖)
    (hM_nn : 0 ≤ M_θ)
    (h_d2 : ∀ x ∈ X, ∀ t ∈ Ioo 0 node.timeHorizon,
      ‖deriv (deriv (node.flowAt (node.inputMap x))) t‖ ≤ M_θ) :
    supNormOn X (fun x ↦ (eulerDiscretize node L).eval x - node.eval x) ≤
      ((K_ltilde * (M_θ * (node.timeHorizon / L) / (2 * K_θ)) *
        (Real.exp (K_θ * node.timeHorizon) - 1) : ℝ) : EReal) := by
  let T := node.timeHorizon
  let δ := T / L
  have hδ_pos : 0 < δ := div_pos hT (Nat.cast_pos.mpr hL)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hrhs_nn : 0 ≤ K_ltilde * (M_θ * δ / (2 * K_θ)) * (Real.exp (K_θ * T) - 1) := by
    have hexp1 : 1 ≤ Real.exp (K_θ * T) := Real.one_le_exp (mul_pos hK_pos hT).le
    have : 0 ≤ Real.exp (K_θ * T) - 1 := sub_nonneg.mpr hexp1
    positivity
  rw [supNormOn_le_coe_iff]
  refine ⟨hrhs_nn, fun x hx ↦ ?_⟩
  let a := node.inputMap x
  let h := node.flowAt a
  let g : ℝ → Fin n_hid → ℝ := fun t ↦ node.vecField (h t) (node.paramCurve t)
  obtain ⟨hh_cont, hh0, hh_deriv⟩ := hwp.2.2.2.2.2.2.2 a ⟨x, hx, rfl⟩
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hf_cd.continuous.comp_continuousOn (hh_cont.prodMk hwp.2.2.2.2.2.1)
  have hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t := fun t ht ↦ by
    have hht : DifferentiableAt ℝ h t := (hh_deriv t ht).differentiableAt
    have hθt : DifferentiableAt ℝ node.paramCurve t :=
      (hθ_cd.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    exact (hf_cd.differentiable one_ne_zero (h t, node.paramCurve t)).comp t (hht.prodMk hθt)
  let r := 1 + δ * K_θ
  have hr_gt : 1 < r := by nlinarith
  have hr_sub : r - 1 = δ * K_θ := by ring
  let C := M_θ * δ ^ 2 / 2
  have hdisc : ∀ (m : ℕ) (hm : m ≤ L),
      ‖(eulerDiscretize node L).hiddenAt ⟨m, Nat.lt_succ_of_le hm⟩ x - h ((m : ℝ) * δ)‖ ≤
        C * (r ^ m - 1) / (r - 1) := by
    intro m
    induction m with
    | zero =>
      intro hm0
      rw [show (⟨0, Nat.lt_succ_of_le hm0⟩ : Fin (L + 1)) = 0 from rfl,
        ResNetArch.hiddenAt_zero, eulerDiscretize_inputMap, Nat.cast_zero, zero_mul,
        show h 0 = node.inputMap x from hh0, sub_self, norm_zero]
      simp
    | succ m ih =>
      intro hm
      have hmL : m < L := Nat.lt_of_succ_le hm
      let ml : Fin L := ⟨m, hmL⟩
      have ih' := ih (Nat.le_of_lt hmL)
      change ‖(eulerDiscretize node L).hiddenAt ml.succ x - h (((m + 1 : ℕ) : ℝ) * δ)‖ ≤ _
      rw [ResNetArch.hiddenAt_succ]
      have hsucc : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
      let t₀ : ℝ := (m : ℝ) * δ
      let t₁ : ℝ := t₀ + δ
      have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg m) hδ_pos.le
      have ht₀t₁ : t₀ < t₁ := by dsimp only [t₁]; linarith
      have ht₁T : t₁ ≤ T := by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
        calc t₁ = ((m + 1 : ℕ) : ℝ) * (T / L) := by dsimp only [t₀, t₁, δ]; push_cast; ring
          _ ≤ (L : ℝ) * (T / L) :=
              mul_le_mul_of_nonneg_right hm1 (div_nonneg hT.le (Nat.cast_nonneg L))
          _ = T := by field_simp
      have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀_nn, ht₀t₁.le.trans ht₁T⟩
      have hrem := norm_taylor_rem_le_of_second_deriv_bound ht₀_nn ht₀t₁ ht₁T
        hh_cont hg_cont hh_deriv hg_diff hM_nn (h_d2 x hx)
      have ht_sub : t₁ - t₀ = δ := by dsimp only [t₁]; ring
      rw [ht_sub] at hrem
      let hm_vec := (eulerDiscretize node L).hiddenAt ml.castSucc x
      have hsplit : (1 : ℝ) • hm_vec + δ • node.vecField hm_vec (node.paramCurve t₀) - h t₁ =
          (hm_vec - h t₀) + δ •
            (node.vecField hm_vec (node.paramCurve t₀) -
              node.vecField (h t₀) (node.paramCurve t₀)) -
            (h t₁ - h t₀ - δ • g t₀) := by
        simp only [g, one_smul, smul_sub]; abel
      have hnorm_split :
          ‖(1 : ℝ) • hm_vec + δ • node.vecField hm_vec (node.paramCurve t₀) - h t₁‖ ≤
          r * ‖hm_vec - h t₀‖ + C := by
        rw [hsplit]
        have h1 : ‖(hm_vec - h t₀) + δ • (node.vecField hm_vec (node.paramCurve t₀) -
              node.vecField (h t₀) (node.paramCurve t₀))‖ ≤ r * ‖hm_vec - h t₀‖ := by
          calc _ ≤ ‖hm_vec - h t₀‖ + ‖δ • (node.vecField hm_vec (node.paramCurve t₀) -
                node.vecField (h t₀) (node.paramCurve t₀))‖ := norm_add_le _ _
            _ = ‖hm_vec - h t₀‖ + δ * ‖node.vecField hm_vec (node.paramCurve t₀) -
                node.vecField (h t₀) (node.paramCurve t₀)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
            _ ≤ ‖hm_vec - h t₀‖ + δ * (K_θ * ‖hm_vec - h t₀‖) := by
                gcongr; exact hf_lip t₀ ht₀_mem hm_vec (h t₀)
            _ = r * ‖hm_vec - h t₀‖ := by dsimp only [r]; ring
        exact (norm_sub_le _ _).trans (add_le_add h1 hrem)
      have hrec : r * (C * (r ^ m - 1) / (r - 1)) + C = C * (r ^ (m + 1) - 1) / (r - 1) := by
        have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
        field_simp [hr1]; ring
      have hr_nn : 0 ≤ r := by positivity
      have hstep := hnorm_split.trans
        ((add_le_add (mul_le_mul_of_nonneg_left ih' hr_nn) le_rfl).trans_eq hrec)
      simp only [eulerDiscretize_skipParam, eulerDiscretize_resParam, eulerDiscretize_resFunc,
        eulerDiscretize_params, hsucc,
        show ml.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hmL)⟩ from rfl]
      exact hstep
  have hdiscL := hdisc L le_rfl
  have hTL : ((L : ℕ) : ℝ) * δ = T := by simp only [δ]; field_simp
  have hexp_pow : r ^ L ≤ Real.exp (K_θ * T) := by
    have h1 : r ≤ Real.exp (δ * K_θ) := by
      simpa [r, add_comm] using Real.add_one_le_exp (δ * K_θ)
    calc r ^ L ≤ (Real.exp (δ * K_θ)) ^ L := pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp ((L : ℝ) * (δ * K_θ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (K_θ * T) := by congr 1; simp only [δ]; field_simp
  have hC_div : C / (r - 1) = M_θ * δ / (2 * K_θ) := by
    rw [hr_sub]; dsimp only [C]; field_simp [hδ_pos.ne', hK_pos.ne']
  have hboundL : ‖(eulerDiscretize node L).hiddenAt (Fin.last L) x - h T‖ ≤
      M_θ * δ / (2 * K_θ) * (Real.exp (K_θ * T) - 1) := by
    have hdiscL' : ‖(eulerDiscretize node L).hiddenAt (Fin.last L) x - h T‖ ≤
        C * (r ^ L - 1) / (r - 1) := by
      simpa only [show Fin.last L = ⟨L, Nat.lt_succ_self L⟩ from rfl, hTL] using hdiscL
    refine hdiscL'.trans ?_
    rw [show C * (r ^ L - 1) / (r - 1) = (C / (r - 1)) * (r ^ L - 1) by ring, hC_div]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_pow 1) (by positivity)
  have hout := h_out_lip.norm_sub_le ((eulerDiscretize node L).hiddenAt (Fin.last L) x) (h T)
  rw [Real.coe_toNNReal K_ltilde hK_ltilde_nn] at hout
  calc ‖(eulerDiscretize node L).eval x - node.eval x‖
    _ = ‖node.outputMap ((eulerDiscretize node L).hiddenAt (Fin.last L) x) -
          node.outputMap (h T)‖ := rfl
    _ ≤ K_ltilde * ‖(eulerDiscretize node L).hiddenAt (Fin.last L) x - h T‖ := hout
    _ ≤ K_ltilde * (M_θ * δ / (2 * K_θ) * (Real.exp (K_θ * T) - 1)) :=
        mul_le_mul_of_nonneg_left hboundL hK_ltilde_nn
    _ = K_ltilde * (M_θ * δ / (2 * K_θ)) * (Real.exp (K_θ * T) - 1) := by ring

/-- Lipschitz constant `K_θ = K_σ * ω̃_∞ * ω_∞` for a canonical layer `θ.eval σ` in the
max-norm. -/
theorem canonicalLayer_eval_lipschitz {n_hid m : ℕ} {σ : ℝ → ℝ} (θ : CanonicalLayer n_hid m n_hid)
    {K_σ ωInf ωTildeInf βInf βTildeInf : ℝ} (hσ_lip : IsActLipschitz (fun _ : Unit ↦ σ) K_σ)
    (hθ_bdd : θ.BoundedInf ωInf ωTildeInf βInf βTildeInf) (h₁ h₂ : Fin n_hid → ℝ) :
    ‖θ.eval σ h₁ - θ.eval σ h₂‖ ≤ (K_σ * ωTildeInf * ωInf) * ‖h₁ - h₂‖ := by
  rcases hθ_bdd with ⟨hω, hωt, _, _, hW, hWt, _, _⟩
  have hdiff : θ.eval σ h₁ - θ.eval σ h₂ =
      θ.Wtilde *ᵥ (NeuralNetwork.multidimAct σ (θ.preAct h₁) -
        NeuralNetwork.multidimAct σ (θ.preAct h₂)) := by
    ext i; simp only [CanonicalLayer.eval_apply, Pi.sub_apply, Matrix.mulVec_sub]; ring
  have hact : ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
      NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ ≤ K_σ * ‖θ.preAct h₁ - θ.preAct h₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hσ_lip.1.le (norm_nonneg _))).2 fun i ↦ ?_
    have hli := (hσ_lip.2 ()).norm_sub_le (θ.preAct h₁ i) (θ.preAct h₂ i)
    rw [Real.coe_toNNReal K_σ hσ_lip.1.le] at hli
    exact hli.trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (θ.preAct h₁ - θ.preAct h₂) i) hσ_lip.1.le)
  have hpre : ‖θ.preAct h₁ - θ.preAct h₂‖ ≤ ωInf * ‖h₁ - h₂‖ := by
    have hpd : θ.preAct h₁ - θ.preAct h₂ = θ.W *ᵥ (h₁ - h₂) := by
      ext i; simp [CanonicalLayer.preAct_apply, Matrix.mulVec_sub]
    rw [hpd]
    exact (norm_mulVec_le_matInfNorm θ.W (h₁ - h₂)).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  rw [hdiff]
  calc ‖θ.Wtilde *ᵥ (NeuralNetwork.multidimAct σ (θ.preAct h₁) -
          NeuralNetwork.multidimAct σ (θ.preAct h₂))‖
    _ ≤ matInfNorm θ.Wtilde * ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
          NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ := norm_mulVec_le_matInfNorm _ _
    _ ≤ ωTildeInf * (K_σ * (ωInf * ‖h₁ - h₂‖)) :=
        mul_le_mul hWt (hact.trans (mul_le_mul_of_nonneg_left hpre hσ_lip.1.le))
          (norm_nonneg _) hωt
    _ = (K_σ * ωTildeInf * ωInf) * ‖h₁ - h₂‖ := by ring

/-- Uniform max-norm bound `‖θ.eval σ h‖ ≤ ω̃_∞ * S_σ + β̃_∞` under `(A2)` and `(B1)`. -/
theorem canonicalLayer_eval_norm_le {n_hid m : ℕ} {σ : ℝ → ℝ} (θ : CanonicalLayer n_hid m n_hid)
    {S_σ ωInf ωTildeInf βInf βTildeInf : ℝ} (hσ_bdd : IsActBounded (fun _ : Unit ↦ σ) S_σ)
    (hθ_bdd : θ.BoundedInf ωInf ωTildeInf βInf βTildeInf) (h : Fin n_hid → ℝ) :
    ‖θ.eval σ h‖ ≤ ωTildeInf * S_σ + βTildeInf := by
  rcases hθ_bdd with ⟨_, hωt, _, _, _, hWt, _, hbt⟩
  have hact : ‖NeuralNetwork.multidimAct σ (θ.preAct h)‖ ≤ S_σ :=
    (pi_norm_le_iff_of_nonneg hσ_bdd.1.le).2 fun i ↦
      (isActBounded_iff.mp hσ_bdd).2 () (θ.preAct h i)
  calc ‖θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h) + θ.btilde‖
    _ ≤ ‖θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h)‖ + ‖θ.btilde‖ := norm_add_le _ _
    _ ≤ matInfNorm θ.Wtilde * ‖NeuralNetwork.multidimAct σ (θ.preAct h)‖ + βTildeInf :=
        add_le_add (norm_mulVec_le_matInfNorm _ _) hbt
    _ ≤ ωTildeInf * S_σ + βTildeInf := add_le_add (mul_le_mul hWt hact (norm_nonneg _) hωt) le_rfl

/-- Sharp second-derivative bound `‖h''(t)‖ ≤ ω̃_∞ * K_σ * ω_∞ * (ω̃_∞ * S_σ + β̃_∞)` for the
autonomous canonical neural ODE `h'(t) = W̃ σ(W h(t) + b) + b̃`, retaining the inner chain-rule
factor `ω_∞`. -/
theorem norm_deriv_deriv_canonical_flow_le {n_in n_hid n_out m : ℕ}
    {node : NeuralODEArch n_in n_hid n_out (m * n_hid + n_hid * m + m + n_hid)}
    {X : Set (Fin n_in → ℝ)} (hwp : node.IsWellPosedOn 1 X)
    {σ : ℝ → ℝ} {θ₀ : CanonicalLayer n_hid m n_hid}
    (hvf : node.vecField = fun h v ↦ (CanonicalLayer.unflatten v).eval σ h)
    (hconst : ∀ t ∈ Icc 0 node.timeHorizon, node.paramCurve t = θ₀.flatten)
    (hσ : ContDiff ℝ 1 σ)
    {S_σ K_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (hσ_bdd : IsActBounded (fun _ : Unit ↦ σ) S_σ)
    (hσ_lip : IsActLipschitz (fun _ : Unit ↦ σ) K_σ)
    (hθ_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    {x : Fin n_in → ℝ} (hx : x ∈ X) {t : ℝ} (ht : t ∈ Ioo 0 node.timeHorizon) :
    ‖deriv (deriv (node.flowAt (node.inputMap x))) t‖ ≤
      ωTildeInf * K_σ * ωInf * (ωTildeInf * S_σ + βTildeInf) := by
  let h := node.flowAt (node.inputMap x)
  obtain ⟨_, _, hh_deriv⟩ := hwp.2.2.2.2.2.2.2 (node.inputMap x) ⟨x, hx, rfl⟩
  have hev : deriv h =ᶠ[𝓝 t] fun s ↦ θ₀.eval σ (h s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [(hh_deriv s hs).deriv, hvf, hconst s (Ioo_subset_Icc_self hs)]
    dsimp only
    rw [CanonicalLayer.unflatten_flatten]
  have hf_diff : HasFDerivAt (θ₀.eval σ) (fderiv ℝ (θ₀.eval σ) (h t)) (h t) :=
    ((θ₀.contDiff_eval hσ).differentiable one_ne_zero (h t)).hasFDerivAt
  have hh_t : HasDerivAt h (θ₀.eval σ (h t)) t := by
    have ht' := hh_deriv t ht
    rw [hvf, hconst t (Ioo_subset_Icc_self ht)] at ht'
    dsimp only at ht'
    rw [CanonicalLayer.unflatten_flatten] at ht'
    exact ht'
  have hcomp : HasDerivAt (fun s ↦ θ₀.eval σ (h s))
      (fderiv ℝ (θ₀.eval σ) (h t) (θ₀.eval σ (h t))) t := hf_diff.comp_hasDerivAt t hh_t
  rw [hev.deriv_eq, hcomp.deriv, ← mulVec_jacobianMatrix, θ₀.jacobianMatrix_eval hσ (h t)]
  have hv_norm : ‖θ₀.eval σ (h t)‖ ≤ ωTildeInf * S_σ + βTildeInf :=
    canonicalLayer_eval_norm_le θ₀ hσ_bdd hθ_bdd (h t)
  obtain ⟨hω, hωt, _, hbt, hW, hWt, _, _⟩ := hθ_bdd
  have hS : 0 ≤ S_σ := hσ_bdd.1.le
  have hK : 0 ≤ K_σ := hσ_lip.1.le
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ deriv σ (θ₀.preAct (h t) i)
  have hD_norm : matInfNorm D ≤ K_σ := by
    rw [matInfNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hK).2 fun i ↦ ?_
    have hsup := (isActLipschitz_iff_supNormOn_deriv_le (fun _ : Unit ↦ hσ) hσ_lip.1).mp
      hσ_lip ()
    exact (supNormOn_le_coe_iff.mp hsup).2 _ (mem_univ _)
  have hM_norm : matInfNorm (θ₀.Wtilde * D * θ₀.W) ≤ ωTildeInf * K_σ * ωInf :=
    (matInfNorm_mul_le _ _).trans <|
      mul_le_mul
        ((matInfNorm_mul_le _ _).trans (mul_le_mul hWt hD_norm (matInfNorm_nonneg _) hωt))
        hW (matInfNorm_nonneg _) (by positivity)
  exact (norm_mulVec_le_matInfNorm _ _).trans (mul_le_mul hM_norm hv_norm (norm_nonneg _)
    (by positivity))

/-- Sharp explicit Euler discretization error bound for canonical neural ODEs
`h'(t) = W̃ σ(W h(t) + b) + b̃`, canceling `ω_∞` between `M_θ` and `2 K_θ`. -/
theorem cor_node_resnet_error_repaired {n_in n_hid n_out m L : ℕ}
    {node : NeuralODEArch n_in n_hid n_out (m * n_hid + n_hid * m + m + n_hid)}
    {X : Set (Fin n_in → ℝ)} (hwp : node.IsWellPosedOn 1 X)
    (hT : 0 < node.timeHorizon) (hL : 0 < L)
    {σ : ℝ → ℝ} {θ₀ : CanonicalLayer n_hid m n_hid}
    (hvf : node.vecField = fun h v ↦ (CanonicalLayer.unflatten v).eval σ h)
    (hconst : ∀ t ∈ Icc 0 node.timeHorizon, node.paramCurve t = θ₀.flatten)
    (hσ : ContDiff ℝ 1 σ)
    {S_σ K_σ ωInf ωTildeInf βInf βTildeInf K_ltilde : ℝ}
    (hσ_bdd : IsActBounded (fun _ : Unit ↦ σ) S_σ)
    (hσ_lip : IsActLipschitz (fun _ : Unit ↦ σ) K_σ)
    (hθ_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (hK_pos : 0 < K_σ * ωTildeInf * ωInf)
    (hK_ltilde_nn : 0 ≤ K_ltilde)
    (h_out_lip : LipschitzWith K_ltilde.toNNReal node.outputMap) :
    supNormOn X (fun x ↦ (eulerDiscretize node L).eval x - node.eval x) ≤
      ((K_ltilde * ((ωTildeInf * S_σ + βTildeInf) * (node.timeHorizon / L) / 2) *
        (Real.exp (K_σ * ωTildeInf * ωInf * node.timeHorizon) - 1) : ℝ) : EReal) := by
  have hf_cd : ContDiff ℝ 1 (Function.uncurry node.vecField) := by
    rw [hvf]; exact contDiff_uncurry_canonicalLayer_unflatten_eval hσ
  have hθ_cd : ContDiffOn ℝ 1 node.paramCurve (Icc 0 node.timeHorizon) :=
    contDiffOn_const.congr fun t ht ↦ hconst t ht
  have hf_lip : ∀ t ∈ Icc 0 node.timeHorizon, ∀ h₁ h₂ : Fin n_hid → ℝ,
      ‖node.vecField h₁ (node.paramCurve t) - node.vecField h₂ (node.paramCurve t)‖ ≤
        (K_σ * ωTildeInf * ωInf) * ‖h₁ - h₂‖ := fun t ht h₁ h₂ ↦ by
    rw [hvf, hconst t ht]
    dsimp only
    rw [CanonicalLayer.unflatten_flatten]
    exact canonicalLayer_eval_lipschitz θ₀ hσ_lip hθ_bdd h₁ h₂
  have hM_nn : 0 ≤ ωTildeInf * K_σ * ωInf * (ωTildeInf * S_σ + βTildeInf) := by
    have := hθ_bdd.1; have := hθ_bdd.2.1; have := hθ_bdd.2.2.2.1
    have := hσ_bdd.1; have := hσ_lip.1; positivity
  have herr := eulerDiscretization_error hwp hT hL hf_cd hθ_cd hK_ltilde_nn h_out_lip
    hK_pos hf_lip hM_nn fun x hx t ht ↦
      norm_deriv_deriv_canonical_flow_le hwp hvf hconst hσ hσ_bdd hσ_lip hθ_bdd hx ht
  have hfrac : ωTildeInf * K_σ * ωInf * (ωTildeInf * S_σ + βTildeInf) *
        (node.timeHorizon / L) / (2 * (K_σ * ωTildeInf * ωInf)) =
      (ωTildeInf * S_σ + βTildeInf) * (node.timeHorizon / L) / 2 := by
    have hnum : ωTildeInf * K_σ * ωInf * (ωTildeInf * S_σ + βTildeInf) *
          (node.timeHorizon / L) =
        (K_σ * ωTildeInf * ωInf) * ((ωTildeInf * S_σ + βTildeInf) *
          (node.timeHorizon / L)) := by ring
    rw [hnum, mul_comm 2 (K_σ * ωTildeInf * ωInf)]
    exact mul_div_mul_left _ _ hK_pos.ne'
  rwa [hfrac] at herr

/-! ### Section 3.3: Absence of Critical Points for Neural ODEs and Small-Ratio ResNets -/

private noncomputable def radialCutoff {n : ℕ} (R : ℝ) (h : Fin n → ℝ) : ℝ :=
  Real.smoothTransition ((R + 1) ^ 2 - ∑ i : Fin n, h i ^ 2)

private lemma contDiff_radialCutoff {n : ℕ} (R : ℝ) :
    ContDiff ℝ ∞ (radialCutoff R : (Fin n → ℝ) → ℝ) :=
  Real.smoothTransition.contDiff.comp <|
    contDiff_const.sub (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ _ i).pow 2)

private lemma radialCutoff_eq_one {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {h : Fin n → ℝ}
    (hh : ∑ i : Fin n, h i ^ 2 ≤ R ^ 2) : radialCutoff R h = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

private lemma norm_sq_le_sum_sq {n : ℕ} (h : Fin n → ℝ) : ‖h‖ ^ 2 ≤ ∑ i : Fin n, h i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim h 0]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖h i‖₊)
    have hnorm : ‖h‖ = |h i₀| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀]; simp [Real.norm_eq_abs]
    rw [hnorm, sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (h i)) (Finset.mem_univ i₀)

private lemma radialCutoff_eq_zero_of_norm_gt {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {h : Fin n → ℝ}
    (hh : R + 1 < ‖h‖) : radialCutoff R h = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : (R + 1) ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith
  linarith [norm_sq_le_sum_sq h]

private lemma sum_sq_le_mul_norm_sq {n : ℕ} (h : Fin n → ℝ) :
    ∑ i : Fin n, h i ^ 2 ≤ (n : ℝ) * ‖h‖ ^ 2 := by
  calc ∑ i : Fin n, h i ^ 2
    _ ≤ ∑ _i : Fin n, ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h1 : |h i| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h i)) h1 2
    _ = (n : ℝ) * ‖h‖ ^ 2 := by simp

private lemma cutField_props {n_hid p : ℕ} {f : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ)}
    {θ : ℝ → Fin p → ℝ} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hf : IsContDiffMixed 1 0 f) (hθ : ContinuousOn θ (Icc 0 T)) :
    let F : ℝ → (Fin n_hid → ℝ) → (Fin n_hid → ℝ) := fun t h ↦ radialCutoff R h • f h (θ t)
    (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (F t)) ∧
    (∀ r : ℕ, (r : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ iteratedFDeriv ℝ r (F q.1) q.2)
        (Icc 0 T ×ˢ univ)) ∧
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc 0 T, ∀ h₁ h₂ : Fin n_hid → ℝ, ‖F t h₁ - F t h₂‖ ≤ K * ‖h₁ - h₂‖) := by
  intro F
  have hψ : ContDiff ℝ 1 (radialCutoff R : (Fin n_hid → ℝ) → ℝ) :=
    ContDiff.of_le (contDiff_radialCutoff R) (by simp)
  have hF_smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (F t) := fun t _ ↦ hψ.smul (hf.1 (θ t))
  have hprod : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ (q.2, θ q.1)) (Icc 0 T ×ˢ univ) :=
    continuous_snd.continuousOn.prodMk
      (hθ.comp continuous_fst.continuousOn fun _ (hq : _ ∈ Icc 0 T ×ˢ univ) ↦ hq.1)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ radialCutoff R q.2) (Icc 0 T ×ˢ univ) :=
      ((ContDiff.continuous hψ).comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ f q.2 (θ q.1)) (Icc 0 T ×ˢ univ) :=
      hf.2.2.1.continuousOn.comp hprod fun _ _ ↦ mem_univ _
    exact h1.smul h2
  have hF_df_cont : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ fderiv ℝ (F q.1) q.2)
      (Icc 0 T ×ˢ univ) := by
    have hEq : EqOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ fderiv ℝ (F q.1) q.2)
        (fun q : ℝ × (Fin n_hid → ℝ) ↦
          radialCutoff R q.2 • fderiv ℝ (fun z ↦ f z (θ q.1)) q.2 +
            (fderiv ℝ (radialCutoff R) q.2).smulRight (f q.2 (θ q.1)))
        (Icc 0 T ×ˢ univ) := fun q _ ↦
      fderiv_smul (hψ.differentiable one_ne_zero q.2)
        ((hf.1 (θ q.1)).differentiable one_ne_zero q.2)
    have hdf_f : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ fderiv ℝ (fun z ↦ f z (θ q.1)) q.2)
        (Icc 0 T ×ˢ univ) := by
      have h1 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦
          iteratedFDeriv ℝ 1 (fun z ↦ f z (θ q.1)) q.2) (Icc 0 T ×ˢ univ) :=
        (hf.2.2.2 1 le_rfl).comp_continuousOn hprod
      refine ((continuousMultilinearCurryFin1 ℝ (Fin n_hid → ℝ) (Fin n_hid → ℝ)).continuous
          |>.comp_continuousOn h1).congr fun q _ ↦ ?_
      ext v i
      simp [continuousMultilinearCurryFin1_apply]
    have h1 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦
        radialCutoff R q.2 • fderiv ℝ (fun z ↦ f z (θ q.1)) q.2) (Icc 0 T ×ˢ univ) :=
      ((ContDiff.continuous hψ).comp continuous_snd).continuousOn.smul hdf_f
    have h2 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦
        (fderiv ℝ (radialCutoff R) q.2).smulRight (f q.2 (θ q.1))) (Icc 0 T ×ˢ univ) := by
      let S : ((Fin n_hid → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin n_hid → ℝ) →L[ℝ]
          ((Fin n_hid → ℝ) →L[ℝ] (Fin n_hid → ℝ)) :=
        ContinuousLinearMap.smulRightL ℝ (Fin n_hid → ℝ) (Fin n_hid → ℝ)
      have hS1 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ fderiv ℝ (radialCutoff R) q.2)
          (Icc 0 T ×ˢ univ) :=
        ((ContDiff.continuous_fderiv hψ one_ne_zero).comp continuous_snd).continuousOn
      have hS2 : ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ f q.2 (θ q.1)) (Icc 0 T ×ˢ univ) :=
        hf.2.2.1.continuousOn.comp hprod fun _ _ ↦ mem_univ _
      exact S.continuous₂.comp_continuousOn (hS1.prodMk hS2)
    exact (h1.add h2).congr hEq
  have hF_iter : ∀ r : ℕ, (r : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q : ℝ × (Fin n_hid → ℝ) ↦ iteratedFDeriv ℝ r (F q.1) q.2)
        (Icc 0 T ×ˢ univ) := fun r hr ↦ by
    have hr1 : r ≤ 1 := by exact_mod_cast hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
    · refine ((continuousMultilinearCurryFin0 ℝ (Fin n_hid → ℝ) (Fin n_hid → ℝ)).symm.continuous
          |>.comp_continuousOn hF_cont).congr fun q _ ↦ ?_
      exact (congrFun iteratedFDeriv_zero_eq_comp q.2).symm
    · refine ((continuousMultilinearCurryFin1 ℝ (Fin n_hid → ℝ) (Fin n_hid → ℝ)).symm.continuous
          |>.comp_continuousOn hF_df_cont).congr fun q _ ↦ ?_
      ext v
      simp [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply]
  have hcomp : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : Fin n_hid → ℝ) (R + 2)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (R + 2))
  have hne : (Icc 0 T ×ˢ Metric.closedBall (0 : Fin n_hid → ℝ) (R + 2)).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨q₀, -, hq₀⟩ :=
    hcomp.exists_isMaxOn hne ((hF_df_cont.mono (prod_mono_right (subset_univ _))).norm)
  let K := max 0 ‖fderiv ℝ (F q₀.1) q₀.2‖
  have hK_df : ∀ t ∈ Icc 0 T, ∀ h : Fin n_hid → ℝ, ‖fderiv ℝ (F t) h‖ ≤ K := fun t ht h ↦ by
    by_cases hh : ‖h‖ ≤ R + 2
    · have hmem : (t, h) ∈ Icc 0 T ×ˢ Metric.closedBall (0 : Fin n_hid → ℝ) (R + 2) :=
        ⟨ht, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hh)⟩
      exact (hq₀ hmem).trans (le_max_right _ _)
    · push Not at hh
      have hzero : F t =ᶠ[𝓝 h] fun _ ↦ (0 : Fin n_hid → ℝ) := by
        filter_upwards [Metric.ball_mem_nhds h one_pos] with z hz
        have hnz : R + 1 < ‖z‖ := by
          have hsub : ‖h‖ - ‖z‖ ≤ ‖h - z‖ := norm_sub_norm_le h z
          have hhz : ‖h - z‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hz
          linarith
        change radialCutoff R z • f z (θ t) = 0
        rw [radialCutoff_eq_zero_of_norm_gt hR hnz, zero_smul]
      rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_left _ _
  refine ⟨hF_smooth, hF_iter, K, le_max_left 0 _, fun t ht h₁ h₂ ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hF_smooth t ht).differentiable one_ne_zero z)
    (fun z _ ↦ hK_df t ht z) (mem_univ h₂) (mem_univ h₁)

private lemma continuousOn_uncurry_radialCutoff {n_hid p : ℕ}
    {f : (Fin n_hid → ℝ) → (Fin p → ℝ) → (Fin n_hid → ℝ)} {θ : ℝ → Fin p → ℝ} {T R : ℝ}
    (hf : IsContDiffMixed 1 0 f) (hθ : ContinuousOn θ (Icc 0 T)) :
    ContinuousOn (Function.uncurry fun t h ↦ radialCutoff R h • f h (θ t)) (Icc 0 T ×ˢ univ) :=
  (((ContDiff.continuous (contDiff_radialCutoff R)).comp continuous_snd).continuousOn).smul
    (hf.2.2.1.continuousOn.comp
      (continuous_snd.continuousOn.prodMk
        (hθ.comp continuous_fst.continuousOn fun _ (hq : _ ∈ Icc 0 T ×ˢ univ) ↦ hq.1))
      fun _ _ ↦ mem_univ _)

private lemma exists_local_diffeo_flow {n_in n_hid n_out p : ℕ}
    (node : NeuralODEArch n_in n_hid n_out p) {X : Set (Fin n_in → ℝ)}
    (hX : IsOpen X) (hwp : node.IsWellPosedOn 1 X) {x₀ : Fin n_in → ℝ} (hx₀ : x₀ ∈ X) :
    ∃ (U : Set (Fin n_in → ℝ)) (Φ Ψ : (Fin n_hid → ℝ) → (Fin n_hid → ℝ)),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Ψ ∧ Ψ ∘ Φ = id ∧
        EqOn node.eval (fun y ↦ node.outputMap (Φ (node.inputMap y))) U := by
  rcases hwp with ⟨_, hnhid, hT_nn, hlam, _, hθ, hf_mixed, hsol⟩
  let T := node.timeHorizon
  let γ₀ := node.flowAt (node.inputMap x₀)
  obtain ⟨hγ₀_cont, hγ₀_init, hγ₀_deriv⟩ := hsol (node.inputMap x₀) ⟨x₀, hx₀, rfl⟩
  have hsq_cont : ContinuousOn (fun t ↦ ∑ i : Fin n_hid, γ₀ t i ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ ↦ ((continuous_apply i).comp_continuousOn hγ₀_cont).pow 2
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT_nn⟩ hsq_cont
  let B : ℝ := ∑ i : Fin n_hid, γ₀ t_max i ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let R : ℝ := Real.sqrt B + 1
  have hR_nn : 0 ≤ R := by linarith [Real.sqrt_nonneg B]
  have hγ₀_euclid : ∀ t ∈ Icc 0 T, euclidNorm (γ₀ t) ≤ R - 1 := fun t ht ↦ by
    have hsq : euclidNorm (γ₀ t) ^ 2 ≤ (R - 1) ^ 2 := by
      rw [euclidNorm_sq_eq_sum]
      calc ∑ i : Fin n_hid, γ₀ t i ^ 2 ≤ B := hmax ht
        _ = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hB_nn).symm
        _ = (R - 1) ^ 2 := by dsimp only [R]; ring
    nlinarith [euclidNorm_nonneg (γ₀ t), Real.sqrt_nonneg B]
  let F₁ : ℝ → (Fin n_hid → ℝ) → (Fin n_hid → ℝ) :=
    fun t h ↦ radialCutoff R h • node.vecField h (node.paramCurve t)
  obtain ⟨hF₁_cd, hF₁_iter, K₁, hK₁_nn, hF₁_lip⟩ := cutField_props hT_nn hR_nn hf_mixed hθ
  have hF₁_cont : ContinuousOn (Function.uncurry F₁) (Icc 0 T ×ˢ univ) :=
    continuousOn_uncurry_radialCutoff hf_mixed hθ
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_nn⟩
  have htT : T ∈ Icc 0 T := ⟨hT_nn, le_rfl⟩
  let Φ : (Fin n_hid → ℝ) → (Fin n_hid → ℝ) := fun a ↦ ODE.nonautFlow F₁ 0 T 0 a T
  let Ψ : (Fin n_hid → ℝ) → (Fin n_hid → ℝ) := fun b ↦ ODE.nonautFlow F₁ 0 T T b 0
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht0 htT hF₁_cd hF₁_iter hF₁_lip
  have hΨ_cd : ContDiff ℝ 1 Ψ :=
    ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) htT ht0 hF₁_cd hF₁_iter hF₁_lip
  have hΨΦ : Ψ ∘ Φ = id := funext fun a ↦ ODE.nonautFlow_inv ht0 htT hF₁_cont hF₁_lip a
  have hγ₀_eq : EqOn γ₀ (ODE.nonautFlow F₁ 0 T 0 (node.inputMap x₀)) (Icc 0 T) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht0 hF₁_cont hF₁_lip hγ₀_cont hγ₀_init fun t ht ↦ ?_
    have hsum_le : ∑ i : Fin n_hid, γ₀ t i ^ 2 ≤ R ^ 2 := by
      rw [← euclidNorm_sq_eq_sum]; have h1 := hγ₀_euclid t (Ioo_subset_Icc_self ht)
      nlinarith [euclidNorm_nonneg (γ₀ t)]
    simpa only [F₁, radialCutoff_eq_one hR_nn hsum_le, one_smul] using hγ₀_deriv t ht
  let M : ℝ := Real.sqrt n_hid * Real.exp (K₁ * T)
  have htend : Tendsto (fun y ↦ ‖node.inputMap y - node.inputMap x₀‖ * M) (𝓝 x₀) (𝓝 0) := by
    have h0 : Tendsto (fun y ↦ ‖node.inputMap y - node.inputMap x₀‖) (𝓝 x₀) (𝓝 0) := by
      have ht := ((ContDiff.continuous hlam).continuousAt (x := x₀)).tendsto.sub
        (tendsto_const_nhds (x := node.inputMap x₀))
      simpa using ht.norm
    simpa using h0.mul tendsto_const_nhds
  obtain ⟨U, hU_nhds, hU_open, hUx₀⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hX.mem_nhds hx₀) (htend.eventually (gt_mem_nhds one_pos)))
  refine ⟨U, Φ, Ψ, hU_open, hUx₀, hΦ_cd, hΨ_cd, hΨΦ, fun y hyU ↦ ?_⟩
  have hyX : y ∈ X := (hU_nhds hyU).1
  have hy_ball : ‖node.inputMap y - node.inputMap x₀‖ * M < 1 := (hU_nhds hyU).2
  let γ₁ := ODE.nonautFlow F₁ 0 T 0 (node.inputMap y)
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 T) :=
    ODE.continuousOn_nonautFlow ht0 hF₁_cont hF₁_lip (node.inputMap y)
  have hγ₁_in : ∀ t ∈ Icc 0 T, ∑ i : Fin n_hid, γ₁ t i ^ 2 ≤ R ^ 2 := fun t ht ↦ by
    have hdist := ODE.dist_nonautFlow_self_le ht0 ht hF₁_cont hF₁_lip
      (node.inputMap y) (node.inputMap x₀)
    rw [dist_eq_norm, dist_eq_norm, ← hγ₀_eq ht] at hdist
    have habs : |t - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    have hnorm_diff : ‖γ₁ t - γ₀ t‖ ≤ ‖node.inputMap y - node.inputMap x₀‖ * Real.exp (K₁ * T) :=
      hdist.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK₁_nn)) (norm_nonneg _))
    have heuc_diff : euclidNorm (γ₁ t - γ₀ t) ≤ Real.sqrt n_hid * ‖γ₁ t - γ₀ t‖ := by
      have hsq : euclidNorm (γ₁ t - γ₀ t) ^ 2 ≤ (Real.sqrt n_hid * ‖γ₁ t - γ₀ t‖) ^ 2 := by
        rw [euclidNorm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n_hid)]
        exact sum_sq_le_mul_norm_sq _
      nlinarith [euclidNorm_nonneg (γ₁ t - γ₀ t),
        mul_nonneg (Real.sqrt_nonneg n_hid) (norm_nonneg (γ₁ t - γ₀ t))]
    have hlt1 : euclidNorm (γ₁ t - γ₀ t) < 1 := calc
      euclidNorm (γ₁ t - γ₀ t) ≤ Real.sqrt n_hid * ‖γ₁ t - γ₀ t‖ := heuc_diff
      _ ≤ Real.sqrt n_hid * (‖node.inputMap y - node.inputMap x₀‖ * Real.exp (K₁ * T)) :=
          mul_le_mul_of_nonneg_left hnorm_diff (Real.sqrt_nonneg n_hid)
      _ = ‖node.inputMap y - node.inputMap x₀‖ * M := by dsimp only [M]; ring
      _ < 1 := hy_ball
    have heuc_le : euclidNorm (γ₁ t) ≤ R := calc
      euclidNorm (γ₁ t) = euclidNorm (γ₀ t + (γ₁ t - γ₀ t)) := by congr 1; abel
      _ ≤ euclidNorm (γ₀ t) + euclidNorm (γ₁ t - γ₀ t) := euclidNorm_add_le _ _
      _ ≤ (R - 1) + 1 := add_le_add (hγ₀_euclid t ht) hlt1.le
      _ = R := by ring
    rw [← euclidNorm_sq_eq_sum]; nlinarith [euclidNorm_nonneg (γ₁ t)]
  have hγ₁_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt γ₁ (node.vecField (γ₁ t) (node.paramCurve t)) t := fun t ht ↦ by
    have hd := ODE.hasDerivAt_nonautFlow ht0 hF₁_cont hF₁_lip (node.inputMap y) ht
    have hrc : radialCutoff R (γ₁ t) = 1 :=
      radialCutoff_eq_one hR_nn (hγ₁_in t (Ioo_subset_Icc_self ht))
    dsimp only [γ₁, F₁] at hd hrc ⊢; rwa [hrc, one_smul] at hd
  obtain ⟨hγ₂_cont, hγ₂_init, hγ₂_deriv⟩ := hsol (node.inputMap y) ⟨y, hyX, rfl⟩
  let γ₂ := node.flowAt (node.inputMap y)
  have hsq2_cont : ContinuousOn (fun t ↦ ∑ i : Fin n_hid, γ₂ t i ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ ↦ ((continuous_apply i).comp_continuousOn hγ₂_cont).pow 2
  obtain ⟨t₂, _, hmax₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT_nn⟩ hsq2_cont
  let R₂ : ℝ := max R (Real.sqrt (∑ i : Fin n_hid, γ₂ t₂ i ^ 2) + 1)
  have hR₂_nn : 0 ≤ R₂ := hR_nn.trans (le_max_left _ _)
  have hγ₁_in2 : ∀ t ∈ Icc 0 T, ∑ i : Fin n_hid, γ₁ t i ^ 2 ≤ R₂ ^ 2 := fun t ht ↦ by
    have h1 := hγ₁_in t ht; have hle : R ≤ R₂ := le_max_left _ _; nlinarith [hR_nn]
  have hγ₂_in2 : ∀ t ∈ Icc 0 T, ∑ i : Fin n_hid, γ₂ t i ^ 2 ≤ R₂ ^ 2 := fun t ht ↦ by
    have hB2_nn : 0 ≤ ∑ i : Fin n_hid, γ₂ t₂ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle : Real.sqrt (∑ i : Fin n_hid, γ₂ t₂ i ^ 2) ≤ R₂ :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    calc ∑ i : Fin n_hid, γ₂ t i ^ 2 ≤ ∑ i : Fin n_hid, γ₂ t₂ i ^ 2 := hmax₂ ht
      _ = (Real.sqrt (∑ i : Fin n_hid, γ₂ t₂ i ^ 2)) ^ 2 := (Real.sq_sqrt hB2_nn).symm
      _ ≤ R₂ ^ 2 := by nlinarith [Real.sqrt_nonneg (∑ i : Fin n_hid, γ₂ t₂ i ^ 2)]
  let F₂ : ℝ → (Fin n_hid → ℝ) → (Fin n_hid → ℝ) :=
    fun t h ↦ radialCutoff R₂ h • node.vecField h (node.paramCurve t)
  obtain ⟨_, _, _, _, hF₂_lip⟩ := cutField_props hT_nn hR₂_nn hf_mixed hθ
  have hF₂_cont : ContinuousOn (Function.uncurry F₂) (Icc 0 T ×ˢ univ) :=
    continuousOn_uncurry_radialCutoff hf_mixed hθ
  have hγ₁_eq2 : EqOn γ₁ (ODE.nonautFlow F₂ 0 T 0 (node.inputMap y)) (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivAt ht0 hF₂_cont hF₂_lip hγ₁_cont
      (ODE.nonautFlow_init F₁ ht0 (node.inputMap y)) fun t ht ↦ by
        have hrc := radialCutoff_eq_one hR₂_nn (hγ₁_in2 t (Ioo_subset_Icc_self ht))
        simpa only [F₂, hrc, one_smul] using hγ₁_deriv t ht
  have hγ₂_eq2 : EqOn γ₂ (ODE.nonautFlow F₂ 0 T 0 (node.inputMap y)) (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivAt ht0 hF₂_cont hF₂_lip hγ₂_cont hγ₂_init fun t ht ↦ by
      have hrc := radialCutoff_eq_one hR₂_nn (hγ₂_in2 t (Ioo_subset_Icc_self ht))
      simpa only [F₂, hrc, one_smul] using hγ₂_deriv t ht
  change node.outputMap (γ₂ T) = node.outputMap (Φ (node.inputMap y))
  rw [(hγ₂_eq2 htT).trans (hγ₁_eq2 htT).symm]

/-- Any `C^1` well-posed neural ODE on an open set `X` has a `C^1` input-output map on `X`. -/
theorem NeuralODEArch.contDiffOn_eval {n_in n_hid n_out p : ℕ}
    {node : NeuralODEArch n_in n_hid n_out p} {X : Set (Fin n_in → ℝ)}
    (hX : IsOpen X) (hwp : node.IsWellPosedOn 1 X) : ContDiffOn ℝ 1 node.eval X := by
  intro x₀ hx₀
  obtain ⟨U, Φ, _, hU_open, hUx₀, hΦ_cd, _, _, heval_eq⟩ := exists_local_diffeo_flow node hX hwp hx₀
  rcases hwp with ⟨_, _, _, hlam, hlamT, _, _, _⟩
  have hev : node.eval =ᶠ[𝓝 x₀] fun y ↦ node.outputMap (Φ (node.inputMap y)) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hUx₀) fun y hy ↦ heval_eq hy
  exact (((hlamT.comp (hΦ_cd.comp hlam)).contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt

/-- No critical points for scalar non-augmented `C^1` neural ODEs on an open set `X`
under `(C1)`. -/
theorem node_no_critical_points {n_in n_hid p : ℕ}
    (node : NeuralODEArch n_in n_hid 1 p) (X : Set (Fin n_in → ℝ))
    (hX : IsOpen X) (hwp : node.IsWellPosedOn 1 X)
    (hIO : HasNonSingularIO node.inputMap node.outputMap) :
    ∀ x ∈ X, inputGrad (fun y ↦ node.eval y 0) x ≠ 0 := by
  intro x₀ hx₀
  obtain ⟨U, Φ, Ψ, hU_open, hUx₀, hΦ_cd, hΨ_cd, hΨΦ, heval_eq⟩ :=
    exists_local_diffeo_flow node hX hwp hx₀
  rcases hwp with ⟨_, hnhid, _, hlam, hlamT, _, _, _⟩
  rcases hIO with ⟨hn_le, -, -, hrank_in, hrank_out⟩
  have hev_comp : (fun y ↦ node.eval y 0) =ᶠ[𝓝 x₀]
      (fun y ↦ node.outputMap (Φ (node.inputMap y)) 0) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hUx₀) fun y hy ↦ congr_fun (heval_eq hy) 0
  have hΦ_diff : DifferentiableAt ℝ Φ (node.inputMap x₀) :=
    hΦ_cd.differentiable one_ne_zero (node.inputMap x₀)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ (node.inputMap x₀)) :=
    hΨ_cd.differentiable one_ne_zero (Φ (node.inputMap x₀))
  have hlam_diff : DifferentiableAt ℝ node.inputMap x₀ := hlam.differentiable one_ne_zero x₀
  have hlamT_diff : DifferentiableAt ℝ node.outputMap (Φ (node.inputMap x₀)) :=
    hlamT.differentiable one_ne_zero (Φ (node.inputMap x₀))
  have hΦ_inj : Function.Injective (fderiv ℝ Φ (node.inputMap x₀)) := by
    have hcomp := fderiv_comp (node.inputMap x₀) hΨ_diff hΦ_diff
    rw [hΨΦ, fderiv_id] at hcomp; intro u v huv
    have h1 : ((fderiv ℝ Ψ (Φ (node.inputMap x₀))).comp (fderiv ℝ Φ (node.inputMap x₀))) u =
        ((fderiv ℝ Ψ (Φ (node.inputMap x₀))).comp (fderiv ℝ Φ (node.inputMap x₀))) v := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fderiv ℝ Ψ (Φ (node.inputMap x₀))) huv
    rw [← hcomp] at h1; simpa only [ContinuousLinearMap.id_apply] using h1
  have hC_fr : IsFullRank (jacobianMatrix Φ (node.inputMap x₀)) := by
    rw [isFullRank_iff_injective_of_ge le_rfl]
    intro u v huv
    apply hΦ_inj
    simpa [Matrix.mulVecLin_apply, mulVec_jacobianMatrix] using huv
  have hC_unit : IsUnit (jacobianMatrix Φ (node.inputMap x₀)) :=
    (isFullRank_iff_isUnit _).mp hC_fr
  let A := jacobianMatrix node.outputMap (Φ (node.inputMap x₀))
  let C := jacobianMatrix Φ (node.inputMap x₀)
  let B := jacobianMatrix node.inputMap x₀
  have hAC_fr : IsFullRank (A * C) := by
    rw [isFullRank_iff, Matrix.rank_mul_eq_left_of_isUnit_det C A
      ((Matrix.isUnit_iff_isUnit_det _).mp hC_unit), hrank_out (Φ (node.inputMap x₀)), min_comm]
  have hACB_fr : IsFullRank (A * C * B) :=
    isFullRank_mul_of_ge hn_le (Nat.succ_le_of_lt hnhid) hAC_fr
      (by rw [isFullRank_iff, min_eq_left hn_le]; exact hrank_in x₀)
  have hT_inj : Function.Injective (A * C * B)ᵀ.mulVecLin :=
    (isFullRank_iff_injective_of_ge (Nat.succ_le_of_lt (lt_of_lt_of_le hnhid hn_le))
      (A * C * B)ᵀ).mp ((isFullRank_transpose (A * C * B)).mpr hACB_fr)
  have hgrad_eq : inputGrad (fun y ↦ node.eval y 0) x₀ = (A * C * B)ᵀ *ᵥ (fun _ ↦ 1) := by
    have hderiv_eq : fderiv ℝ (fun y ↦ node.eval y 0) x₀ =
        fderiv ℝ (fun y ↦ node.outputMap (Φ (node.inputMap y)) 0) x₀ := hev_comp.fderiv_eq
    have hcomp_diff : DifferentiableAt ℝ (fun y ↦ node.outputMap (Φ (node.inputMap y)) 0) x₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt.comp x₀
        (hlamT_diff.comp x₀ (hΦ_diff.comp x₀ hlam_diff))
    have heta : (fun (y : Fin n_in → ℝ) (_ : Fin 1) ↦ node.outputMap (Φ (node.inputMap y)) 0) =
        node.outputMap ∘ (Φ ∘ node.inputMap) := by
      ext y i; fin_cases i; rfl
    calc inputGrad (fun y ↦ node.eval y 0) x₀
      _ = inputGrad (fun y ↦ node.outputMap (Φ (node.inputMap y)) 0) x₀ := by
          ext j; simp [inputGrad_apply, hderiv_eq]
      _ = (jacobianMatrix (node.outputMap ∘ (Φ ∘ node.inputMap)) x₀)ᵀ *ᵥ (fun _ ↦ 1) := by
          rw [inputGrad_eq_transpose_jacobian _ x₀ hcomp_diff, heta]
      _ = (A * C * B)ᵀ *ᵥ (fun _ ↦ 1) := by
          rw [jacobianMatrix_comp (f := node.outputMap) (g := Φ ∘ node.inputMap)
                hlamT_diff (hΦ_diff.comp x₀ hlam_diff),
              jacobianMatrix_comp hΦ_diff hlam_diff, ← Matrix.mul_assoc]
          rfl
  rw [hgrad_eq]
  intro hzero
  have h1_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h10 ↦ by
    have := congr_fun h10 0; norm_num at this
  have hzero' : (A * C * B)ᵀ.mulVecLin (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.mulVecLin_apply, hzero]
  exact h1_ne ((injective_iff_map_eq_zero _).mp hT_inj _ hzero')

/-- General non-augmented scalar ResNets with small channel ratio `α = δ / ε < 1 / K_f` have no
critical points on `X`. -/
theorem resnet_no_critical_points_alpha_small {n_in n_hid L : ℕ}
    {net : ResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : net.IsWellFormed 1) (hIO : HasNonSingularIO net.inputMap net.outputMap)
    {K_f : ℝ} (hKf : 0 < K_f)
    (hlip : ∀ l : Fin L, LipschitzWith K_f.toNNReal (fun h ↦ net.resFunc l h (net.params l)))
    (hα : net.channelRatio < 1 / K_f) :
    ∀ x ∈ X, inputGrad (fun y ↦ net.eval y 0) x ≠ 0 := by
  refine inputGrad_resnet_ne_zero hwf hIO fun l h heig ↦ ?_
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hα_pos : 0 < net.channelRatio := net.channelRatio_pos hwf.1 hwf.2.1
  have hJv : jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h *ᵥ v =
      (-(1 / net.channelRatio)) • v := by simpa using hv.apply_eq_smul
  have hnorm_lhs : ‖(-(1 / net.channelRatio)) • v‖ = (1 / net.channelRatio) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hα_pos)]
  have hnorm_rhs :
      ‖jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h *ᵥ v‖ ≤ K_f * ‖v‖ := by
    rw [mulVec_jacobianMatrix]
    have hf_le : ‖fderiv ℝ (fun z ↦ net.resFunc l z (net.params l)) h‖ ≤ K_f := by
      simpa [Real.coe_toNNReal K_f hKf.le] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (hlip l)
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hf_le (norm_nonneg v))
  rw [hJv, hnorm_lhs] at hnorm_rhs
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have hle : 1 / net.channelRatio ≤ K_f := le_of_mul_le_mul_right hnorm_rhs hv_pos
  have hlt : K_f < 1 / net.channelRatio := (lt_one_div hα_pos hKf).mp hα
  linarith

/-- Canonical non-augmented scalar ResNets with `(A1)` `K_σ`-Lipschitz activations, uniform bound
`σ_max(W_l W̃_l) ≤ ν_max`, and small channel ratio `α < 1 / (ν_max * K_σ)` have no critical points
on `X`. -/
theorem canonical_resnet_no_critical_points_alpha_small {n_in n_hid L : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : cnet.IsWellFormed 1) (hIO : HasNonSingularIO cnet.inputMap cnet.outputMap)
    {K_σ ν_max : ℝ} (hσ_lip : IsActLipschitz cnet.act K_σ) (hν : 0 < ν_max)
    (hW : ∀ l : Fin L, sigmaMax ((cnet.layerParams l).W * (cnet.layerParams l).Wtilde) ≤ ν_max)
    (hα : cnet.toResNetArch.channelRatio < 1 / (ν_max * K_σ)) :
    ∀ x ∈ X, inputGrad (fun y ↦ cnet.eval y 0) x ≠ 0 := by
  refine inputGrad_resnet_ne_zero hwf.toResNetArch hIO fun l h heig ↦ ?_
  have hα_pos : 0 < cnet.toResNetArch.channelRatio :=
    cnet.toResNetArch.channelRatio_pos hwf.1 hwf.2.1
  let μ : ℝ := -(1 / cnet.toResNetArch.channelRatio)
  have hμ_ne : μ ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hα_pos.ne')
  have hμ_unit : IsUnit μ := hμ_ne.isUnit
  let W := (cnet.layerParams l).W
  let Wtilde := (cnet.layerParams l).Wtilde
  let D : Matrix (Fin (cnet.interDim l)) (Fin (cnet.interDim l)) ℝ :=
    Matrix.diagonal fun i ↦ deriv (cnet.act l) ((cnet.layerParams l).preAct h i)
  have hJ :
      jacobianMatrix (fun z ↦ cnet.toResNetArch.resFunc l z (cnet.toResNetArch.params l)) h =
        (Wtilde * D) * W :=
    jacobianMatrix_canonicalResNet_resFunc hwf.2.2.2 l h
  let f : (Fin n_hid → ℝ) →ₗ[ℝ] (Fin (cnet.interDim l) → ℝ) := Matrix.toLin' W
  let g : (Fin (cnet.interDim l) → ℝ) →ₗ[ℝ] (Fin n_hid → ℝ) := Matrix.toLin' (Wtilde * D)
  have hgf : g ∘ₗ f = Matrix.toLin' ((Wtilde * D) * W) := (Matrix.toLin'_mul (Wtilde * D) W).symm
  have hfg : f ∘ₗ g = Matrix.toLin' ((W * Wtilde) * D) := by
    rw [← Matrix.toLin'_mul W (Wtilde * D), Matrix.mul_assoc]
  rw [hJ, ← hgf] at heig
  have heig_fg : Module.End.HasEigenvalue (f ∘ₗ g) μ := by
    rw [Module.End.hasEigenvalue_iff] at heig ⊢
    intro hbot
    apply heig
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro v hv
    have hmap : Module.End.eigenspaceCompEquiv f g hμ_unit ⟨v, hv⟩ = 0 :=
      Subtype.ext (hbot _ (Module.End.eigenspaceCompEquiv f g hμ_unit ⟨v, hv⟩).2)
    exact congrArg Subtype.val
      ((Module.End.eigenspaceCompEquiv f g hμ_unit).map_eq_zero_iff.mp hmap)
  rw [hfg] at heig_fg
  obtain ⟨w, hw⟩ := heig_fg.exists_hasEigenvector
  have hMw : ((W * Wtilde) * D) *ᵥ w = μ • w := by
    simpa only [Matrix.toLin'_apply] using hw.apply_eq_smul
  have hD_norm : matL2Norm D ≤ K_σ := by
    rw [matL2Norm_diagonal]; refine (pi_norm_le_iff_of_nonneg hσ_lip.1.le).2 fun i ↦ ?_
    exact (supNormOn_le_coe_iff.mp
      ((isActLipschitz_iff_supNormOn_deriv_le hwf.2.2.2.2.2 hσ_lip.1).mp hσ_lip l)).2 _ (mem_univ _)
  have heuc_rhs : |μ| * euclidNorm w ≤ (ν_max * K_σ) * euclidNorm w := by
    calc |μ| * euclidNorm w
      _ = euclidNorm (((W * Wtilde) * D) *ᵥ w) := by rw [hMw, euclidNorm_smul]
      _ ≤ matL2Norm ((W * Wtilde) * D) * euclidNorm w := euclidNorm_mulVec_le_matL2Norm _ _
      _ ≤ (matL2Norm (W * Wtilde) * matL2Norm D) * euclidNorm w :=
          mul_le_mul_of_nonneg_right (matL2Norm_mul_le _ _) (euclidNorm_nonneg w)
      _ ≤ (ν_max * K_σ) * euclidNorm w := mul_le_mul_of_nonneg_right
          (mul_le_mul (by simpa [sigmaMax_eq_matL2Norm] using hW l) hD_norm
            (matL2Norm_nonneg D) hν.le) (euclidNorm_nonneg w)
  have hμ_abs : |μ| = 1 / cnet.toResNetArch.channelRatio := by
    simp only [μ, abs_neg, abs_of_pos (one_div_pos.mpr hα_pos)]
  have hle : 1 / cnet.toResNetArch.channelRatio ≤ ν_max * K_σ := by
    rw [← hμ_abs]; exact le_of_mul_le_mul_right heuc_rhs (euclidNorm_pos_iff.mpr hw.2)
  linarith [(lt_one_div hα_pos (mul_pos hν hσ_lip.1)).mp hα]

/-- Any family of scalar non-augmented `C^1` well-posed neural ODE maps satisfying `(C1)` fails
universal approximation of order `k` on any nonempty open domain `X`. -/
theorem not_hasUniversalApprox_nonAugmentedNode (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (n_hid p : ℕ) (node : NeuralODEArch n_in n_hid 1 p),
      node.IsWellPosedOn 1 X ∧ HasNonSingularIO node.inputMap node.outputMap ∧ Φ = node.eval) :
    ¬ HasUniversalApprox k X S :=
  not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, node, hwp, -, rfl⟩ := hS Φ hΦ
      exact node.contDiffOn_eval hX_open hwp)
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, node, hwp, hIO, rfl⟩ := hS Φ hΦ
      exact ⟨0, node_no_critical_points node X hX_open hwp hIO⟩)

/-- Any family of scalar non-augmented `C^1` well-formed ResNet maps in the small channel-ratio
regime (`α < 1 / K_f`) fails universal approximation on any nonempty open domain `X`. -/
theorem not_hasUniversalApprox_resnet_alpha_small (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid 1 L) (K_f : ℝ),
      net.IsWellFormed 1 ∧ HasNonSingularIO net.inputMap net.outputMap ∧ 0 < K_f ∧
      (∀ l : Fin L, LipschitzWith K_f.toNNReal (fun h ↦ net.resFunc l h (net.params l))) ∧
      net.channelRatio < 1 / K_f ∧ Φ = net.eval) :
    ¬ HasUniversalApprox k X S :=
  not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, net, _, hwf, -, -, -, -, rfl⟩ := hS Φ hΦ
      exact (net.contDiff_eval hwf.isRegular).contDiffOn)
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, net, K_f, hwf, hIO, hKf, hlip, hα, rfl⟩ := hS Φ hΦ
      exact ⟨0, resnet_no_critical_points_alpha_small hwf hIO hKf hlip hα⟩)

/-- Any family of scalar non-augmented `C^1` well-formed canonical ResNet maps with
`α < 1 / (ν_max * K_σ)` fails universal approximation on any nonempty open domain `X`. -/
theorem not_hasUniversalApprox_canonicalResnet_alpha_small (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid 1 L) (K_σ ν_max : ℝ),
      cnet.IsWellFormed 1 ∧ HasNonSingularIO cnet.inputMap cnet.outputMap ∧
      IsActLipschitz cnet.act K_σ ∧ 0 < ν_max ∧
      (∀ l : Fin L, sigmaMax ((cnet.layerParams l).W * (cnet.layerParams l).Wtilde) ≤ ν_max) ∧
      cnet.toResNetArch.channelRatio < 1 / (ν_max * K_σ) ∧ Φ = cnet.eval) :
    ¬ HasUniversalApprox k X S :=
  not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, cnet, _, _, hwf, -, -, -, -, -, rfl⟩ := hS Φ hΦ
      exact (cnet.contDiff_eval hwf.2.2.2).contDiffOn)
    (fun Φ hΦ ↦ by
      obtain ⟨_, _, cnet, K_σ, ν_max, hwf, hIO, hσ, hν, hW, hα, rfl⟩ := hS Φ hΦ
      exact ⟨0, canonical_resnet_no_critical_points_alpha_small hwf hIO hσ hν hW hα⟩)

end Papers.arxiv_2603_28591
