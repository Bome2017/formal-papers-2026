module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Tong, Peng Chen, "From Sparse
   Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction", arXiv:2602.04201
   (v1), https://arxiv.org/abs/2602.04201v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Spatiotemporal Point-Sensor Observation, Delay Observability, and Reconstruction Operators

This module formalizes the mathematical setting, observation operators, delay-coordinate
observability assumptions, and continuous field-reconstruction operators of Sections 2.1 and
3.1--3.4 of Yanjie Tong and Peng Chen, *From Sparse Sensors to Continuous Fields: STRIDE for
Spatiotemporal Reconstruction* (`arXiv:2602.04201v1`).

Given a compact spatial domain $\Omega$, a Banach state space $X$ continuously embedded into
$C^0(\Omega, \mathbb{R}^{d_x})$ via $\iota : X \to_L C^0(\Omega, \mathbb{R}^{d_x})$, a parameter
set $\mathcal{P} \subseteq \mathbb{R}^{d_\mu}$, and discrete-time evolution maps
$F_{\boldsymbol{\mu}} : X \to X$ (including $\Delta t$-sampled semiflows
$F_{\boldsymbol{\mu}} = S_{\boldsymbol{\mu}}^{\Delta t}$), we equip the augmented parameter-state
space $\mathbb{R}^{d_\mu} \times X$ with the $\ell^1$ product norm
$\|(\boldsymbol{\mu}, \boldsymbol{x}) - (\boldsymbol{\mu}', \boldsymbol{x}')\| =
\|\boldsymbol{\mu} - \boldsymbol{\mu}'\| + \|\boldsymbol{x} - \boldsymbol{x}'\|_X$ via
`WithLp 1 (EuclideanSpace ℝ (Fin d_μ) × X)`. On this canonical carrier we formalize:
- the augmented invariant set $\mathcal{A}$ and its state projection $\mathcal{A}_X$;
- the linear point-sensor map $h : X \to_L \mathbb{R}^{N_s d_o}$, the isometric window-stacking
  equivalence $(\mathrm{Fin}(k+1) \to \mathbb{R}^p) \simeq_{\ell_i} \mathbb{R}^{(k+1)p}$, and the
  forward delay map $\Phi_k$ together with its trajectory-window identity;
- finite-dimensional long-term complexity (`HasFiniteDimComplexity`) and bi-Lipschitz stable delay
  observability (`StableDelayObservability`), together with compactness and box-dimension bounds on
  the state projection $\mathcal{A}_X$;
- the ground-truth end-of-window reconstruction operator $T : Y \to C^0(\Omega, \mathbb{R}^{d_x})$
  and the two-stage STRIDE encoder-decoder operator $(\boldsymbol{y}, \boldsymbol{\xi}) \mapsto
  \mathcal{F}(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))$.

## Main declarations

- `Papers.arxiv_2602_04201.AugmentedState`, `Papers.arxiv_2602_04201.augPair`:
  augmented parameter-state space with exact $\ell^1$ sum norm
  $\|\boldsymbol{\mu}\| + \|\boldsymbol{x}\|_X$.
- `Papers.arxiv_2602_04201.sampledDiscreteMap`,
  `Papers.arxiv_2602_04201.IsForwardInvariantFamily`,
  `Papers.arxiv_2602_04201.augmentedInvariantSet`,
  `Papers.arxiv_2602_04201.stateProjection`,
  `Papers.arxiv_2602_04201.endWindowState`:
  sampled semiflow map $F_{\boldsymbol{\mu}} = S_{\boldsymbol{\mu}}^{\Delta t}$, forward-invariant
  fibers $\mathcal{A}_{\boldsymbol{\mu}}$, augmented invariant set $\mathcal{A}$, state projection
  $\mathcal{A}_X$, and $k$-step evolution $G_k(\boldsymbol{\mu}, \boldsymbol{x}) =
  F_{\boldsymbol{\mu}}^k \boldsymbol{x}$.
- `Papers.arxiv_2602_04201.pointSensorMap`,
  `Papers.arxiv_2602_04201.windowStack`,
  `Papers.arxiv_2602_04201.forwardDelayMap`,
  `Papers.arxiv_2602_04201.forwardDelayMap_eq_trajectory_window`:
  linear point-sensor operator $h$, isometric window stacking, and forward delay map $\Phi_k$.
- `Papers.arxiv_2602_04201.HasFiniteDimComplexity`,
  `Papers.arxiv_2602_04201.StableDelayObservability`:
  compact finite-box-dimension complexity of $\mathcal{A}$ and bi-Lipschitz delay observability on
  $Y = \Phi_k(\mathcal{A})$.
- `Papers.arxiv_2602_04201.reconstructOp`, `Papers.arxiv_2602_04201.strideEval`:
  the continuous-field reconstruction operator $T$ and two-stage STRIDE evaluation map.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2602.04201v1`):
  Section 2.1 (`\label{sec:method}`, Eq. (1)), Section 2.2 (Eq. (3)),
  Section 3.1--3.4 (`\label{sec:theory}`, Eqs. (9)--(14)).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the latent-neighborhood
extension note on Appendix A.2.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_04201

/-! ### Augmented Parameter-State Space with Sum Norm -/

section AugmentedPairs

variable {d_μ : ℕ} {X : Type*}

/-- The augmented parameter-state carrier $\mathbb{R}^{d_\mu} \times X$ equipped with the $\ell^1$
product norm $\|(\boldsymbol{\mu}, \boldsymbol{x})\| = \|\boldsymbol{\mu}\| + \|\boldsymbol{x}\|_X$
via `WithLp 1`. -/
abbrev AugmentedState (d_μ : ℕ) (X : Type*) :=
  WithLp 1 (EuclideanSpace ℝ (Fin d_μ) × X)

/-- Constructs an augmented parameter-state pair $(\boldsymbol{\mu}, \boldsymbol{x})$ in
`AugmentedState d_μ X`. -/
def augPair (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) : AugmentedState d_μ X :=
  WithLp.toLp 1 (μ, x)

lemma augPair_def (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    augPair μ x = WithLp.toLp 1 (μ, x) := by rfl

@[simp, grind =]
lemma fst_augPair (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    (augPair μ x).fst = μ := by rfl

@[simp, grind =]
lemma snd_augPair (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    (augPair μ x).snd = x := by rfl

@[simp, grind =]
lemma augPair_fst_snd (a : AugmentedState d_μ X) :
    augPair a.fst a.snd = a := by rfl

end AugmentedPairs

section AugmentedNorm

variable {d_μ : ℕ} {X : Type*} [SeminormedAddCommGroup X]

/-- Exact $\ell^1$ sum norm formula on `AugmentedState d_μ X`:
$\|\boldsymbol{a}\| = \|\boldsymbol{a}_1\| + \|\boldsymbol{a}_2\|_X$. -/
theorem norm_augmentedState (a : AugmentedState d_μ X) :
    ‖a‖ = ‖a.fst‖ + ‖a.snd‖ := by
  simpa using WithLp.prod_norm_eq_add (p := 1) (by norm_num) a

/-- Exact $\ell^1$ difference norm formula on `AugmentedState d_μ X`:
$\|\boldsymbol{a} - \boldsymbol{a}'\|_{\mathcal{P}\times X} =
\|\boldsymbol{\mu} - \boldsymbol{\mu}'\| + \|\boldsymbol{x} - \boldsymbol{x}'\|_X$. -/
theorem norm_sub_augmentedState (a a' : AugmentedState d_μ X) :
    ‖a - a'‖ = ‖a.fst - a'.fst‖ + ‖a.snd - a'.snd‖ :=
  norm_augmentedState (a - a')

/-- Exact $\ell^1$ metric formula on `AugmentedState d_μ X`. -/
theorem dist_augmentedState (a a' : AugmentedState d_μ X) :
    dist a a' = dist a.fst a'.fst + dist a.snd a'.snd := by
  simp only [dist_eq_norm, norm_sub_augmentedState]

/-- Sum-norm formula on an explicit augmented pair `augPair μ x`. -/
theorem norm_augPair (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    ‖augPair μ x‖ = ‖μ‖ + ‖x‖ :=
  norm_augmentedState (augPair μ x)

/-- Difference sum-norm formula on two explicit augmented pairs. -/
theorem norm_augPair_sub (μ μ' : EuclideanSpace ℝ (Fin d_μ)) (x x' : X) :
    ‖augPair μ x - augPair μ' x'‖ = ‖μ - μ'‖ + ‖x - x'‖ :=
  norm_sub_augmentedState (augPair μ x) (augPair μ' x')

/-- The parameter projection $(\boldsymbol{\mu}, \boldsymbol{x}) \mapsto \boldsymbol{\mu}$ is
$1$-Lipschitz with respect to the $\ell^1$ product norm. -/
theorem lipschitzWith_fst_augmentedState :
    LipschitzWith 1 (fun a : AugmentedState d_μ X ↦ a.fst) := by
  refine LipschitzWith.of_dist_le_mul fun a a' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_augmentedState]
  exact le_add_of_nonneg_right dist_nonneg

/-- The state projection $(\boldsymbol{\mu}, \boldsymbol{x}) \mapsto \boldsymbol{x}$ is
$1$-Lipschitz with respect to the $\ell^1$ product norm. -/
theorem lipschitzWith_snd_augmentedState :
    LipschitzWith 1 (fun a : AugmentedState d_μ X ↦ a.snd) := by
  refine LipschitzWith.of_dist_le_mul fun a a' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_augmentedState]
  exact le_add_of_nonneg_left dist_nonneg

end AugmentedNorm

/-! ### Parametric Semiflow Sampling, Invariant Sets, and End-of-Window Dynamics -/

section InvariantSets

variable {d_μ : ℕ} {X : Type*}

/-- Time-$\Delta t$ discrete evolution map $F_{\boldsymbol{\mu}} := S_{\boldsymbol{\mu}}^{\Delta t}$
sampled from a continuous-time parametric semiflow $S : \mathbb{R}^{d_\mu} \to \mathbb{R} \to X \to
X$. -/
def sampledDiscreteMap (S : EuclideanSpace ℝ (Fin d_μ) → ℝ → X → X) (Δt : ℝ)
    (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) : X :=
  S μ Δt x

lemma sampledDiscreteMap_def (S : EuclideanSpace ℝ (Fin d_μ) → ℝ → X → X) (Δt : ℝ) :
    sampledDiscreteMap S Δt = fun μ x ↦ S μ Δt x := by rfl

@[simp, grind =]
lemma sampledDiscreteMap_apply (S : EuclideanSpace ℝ (Fin d_μ) → ℝ → X → X) (Δt : ℝ)
    (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    sampledDiscreteMap S Δt μ x = S μ Δt x := by rfl

/-- Iterating the $\Delta t$-sampled discrete map $k$ times agrees with evaluating the underlying
parametric semiflow at physical time $k \Delta t$. -/
theorem iterate_sampledDiscreteMap {S : EuclideanSpace ℝ (Fin d_μ) → ℝ → X → X} {Δt : ℝ}
    {μ : EuclideanSpace ℝ (Fin d_μ)} (hzero : ∀ x, S μ 0 x = x)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, S μ (s + t) x = S μ s (S μ t x))
    (hΔt : 0 ≤ Δt) (k : ℕ) (x : X) :
    (sampledDiscreteMap S Δt μ)^[k] x = S μ ((k : ℝ) * Δt) x := by
  induction k generalizing x with
  | zero =>
    simp [hzero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, sampledDiscreteMap_apply, ih]
    have hn : 0 ≤ (n : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg n) hΔt
    have hstep := hadd ((n : ℝ) * Δt) Δt hn hΔt x
    push_cast
    rw [add_one_mul]
    exact hstep.symm

/-- A family of fiber sets $\{\mathcal{A}_{\boldsymbol{\mu}}\}_{\boldsymbol{\mu} \in \mathcal{P}}$
is forward-invariant under the parametric discrete-time dynamics $F_{\boldsymbol{\mu}} : X \to X$
if $F_{\boldsymbol{\mu}}(\mathcal{A}_{\boldsymbol{\mu}}) \subseteq \mathcal{A}_{\boldsymbol{\mu}}$
for every $\boldsymbol{\mu} \in \mathcal{P}$. -/
def IsForwardInvariantFamily (P : Set (EuclideanSpace ℝ (Fin d_μ)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X)
    (A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X) : Prop :=
  ∀ μ ∈ P, MapsTo (F μ) (A_fiber μ) (A_fiber μ)

lemma isForwardInvariantFamily_def (P : Set (EuclideanSpace ℝ (Fin d_μ)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X)
    (A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X) :
    IsForwardInvariantFamily P F A_fiber =
      (∀ μ ∈ P, MapsTo (F μ) (A_fiber μ) (A_fiber μ)) := by rfl

@[simp, grind =]
lemma isForwardInvariantFamily_iff {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X} :
    IsForwardInvariantFamily P F A_fiber ↔
      ∀ μ ∈ P, ∀ x ∈ A_fiber μ, F μ x ∈ A_fiber μ := by rfl

/-- The augmented invariant set
$\mathcal{A} := \{(\boldsymbol{\mu}, \boldsymbol{x}) : \boldsymbol{\mu} \in \mathcal{P},\,
\boldsymbol{x} \in \mathcal{A}_{\boldsymbol{\mu}}\} \subseteq \mathcal{P} \times X$. -/
def augmentedInvariantSet (P : Set (EuclideanSpace ℝ (Fin d_μ)))
    (A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X) : Set (AugmentedState d_μ X) :=
  {a | a.fst ∈ P ∧ a.snd ∈ A_fiber a.fst}

lemma augmentedInvariantSet_def (P : Set (EuclideanSpace ℝ (Fin d_μ)))
    (A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X) :
    augmentedInvariantSet P A_fiber = {a | a.fst ∈ P ∧ a.snd ∈ A_fiber a.fst} := by rfl

@[simp, grind =]
lemma mem_augmentedInvariantSet_iff {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X} {a : AugmentedState d_μ X} :
    a ∈ augmentedInvariantSet P A_fiber ↔ a.fst ∈ P ∧ a.snd ∈ A_fiber a.fst := by rfl

lemma augPair_mem_augmentedInvariantSet_iff {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    {μ : EuclideanSpace ℝ (Fin d_μ)} {x : X} :
    augPair μ x ∈ augmentedInvariantSet P A_fiber ↔ μ ∈ P ∧ x ∈ A_fiber μ := by rfl

/-- The projection $\mathcal{A}_X := \{\boldsymbol{x} \in X : \exists \boldsymbol{\mu},\,
(\boldsymbol{\mu}, \boldsymbol{x}) \in \mathcal{A}\}$ of an augmented set $\mathcal{A}$ onto the
state space $X$. -/
def stateProjection (A : Set (AugmentedState d_μ X)) : Set X :=
  (fun a : AugmentedState d_μ X ↦ a.snd) '' A

lemma stateProjection_def (A : Set (AugmentedState d_μ X)) :
    stateProjection A = (fun a : AugmentedState d_μ X ↦ a.snd) '' A := by rfl

@[simp, grind =]
lemma mem_stateProjection_iff {A : Set (AugmentedState d_μ X)} {x : X} :
    x ∈ stateProjection A ↔ ∃ a ∈ A, a.snd = x := by rfl

/-- The $k$-step end-of-window state map
$G_k(\boldsymbol{\mu}, \boldsymbol{x}) := F_{\boldsymbol{\mu}}^k \boldsymbol{x}$ on the augmented
parameter-state space. -/
def endWindowState (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (a : AugmentedState d_μ X) : X :=
  (F a.fst)^[k] a.snd

lemma endWindowState_def (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ) :
    endWindowState F k = fun a : AugmentedState d_μ X ↦ (F a.fst)^[k] a.snd := by rfl

@[simp, grind =]
lemma endWindowState_apply (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (a : AugmentedState d_μ X) :
    endWindowState F k a = (F a.fst)^[k] a.snd := by rfl

lemma endWindowState_zero (F : EuclideanSpace ℝ (Fin d_μ) → X → X)
    (a : AugmentedState d_μ X) :
    endWindowState F 0 a = a.snd := by rfl

lemma endWindowState_augPair (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (μ : EuclideanSpace ℝ (Fin d_μ)) (x : X) :
    endWindowState F k (augPair μ x) = (F μ)^[k] x := by rfl

/-- Under forward invariance of $\{\mathcal{A}_{\boldsymbol{\mu}}\}_{\boldsymbol{\mu} \in
\mathcal{P}}$, iterating $F_{\boldsymbol{\mu}}^k$ preserves $\mathcal{A}$. -/
theorem IsForwardInvariantFamily.augPair_iterate_mem {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    (hinv : IsForwardInvariantFamily P F A_fiber) (k : ℕ)
    {a : AugmentedState d_μ X} (ha : a ∈ augmentedInvariantSet P A_fiber) :
    augPair a.fst (endWindowState F k a) ∈ augmentedInvariantSet P A_fiber := by
  rcases ha with ⟨hμ, hx⟩
  exact ⟨hμ, (hinv a.fst hμ).iterate k hx⟩

/-- Under forward invariance of $\{\mathcal{A}_{\boldsymbol{\mu}}\}_{\boldsymbol{\mu} \in
\mathcal{P}}$, every $k$-step evolved state $G_k(\boldsymbol{a})$ for $\boldsymbol{a} \in
\mathcal{A}$ belongs to the state projection $\mathcal{A}_X$. -/
theorem IsForwardInvariantFamily.endWindowState_mem_stateProjection
    {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    (hinv : IsForwardInvariantFamily P F A_fiber) (k : ℕ)
    {a : AugmentedState d_μ X} (ha : a ∈ augmentedInvariantSet P A_fiber) :
    endWindowState F k a ∈ stateProjection (augmentedInvariantSet P A_fiber) :=
  ⟨augPair a.fst (endWindowState F k a), hinv.augPair_iterate_mem k ha, rfl⟩

/-- Forward invariance implies `MapsTo (endWindowState F k) A (stateProjection A)` on
$\mathcal{A} = \mathrm{augmentedInvariantSet}\;\mathcal{P}\;\mathcal{A}_{\mathrm{fiber}}$. -/
theorem IsForwardInvariantFamily.mapsTo_endWindowState
    {P : Set (EuclideanSpace ℝ (Fin d_μ))}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X}
    {A_fiber : EuclideanSpace ℝ (Fin d_μ) → Set X}
    (hinv : IsForwardInvariantFamily P F A_fiber) (k : ℕ) :
    MapsTo (endWindowState F k) (augmentedInvariantSet P A_fiber)
      (stateProjection (augmentedInvariantSet P A_fiber)) :=
  fun _ ha ↦ hinv.endWindowState_mem_stateProjection k ha

end InvariantSets

/-! ### Point-Sensor Map, Isometric Window Stacking, and Forward Delay Map -/

section WindowStacking

/-- Isometric flattening of $m$ vectors in $\mathbb{R}^p$ into a single stacked Euclidean vector in
$\mathbb{R}^{m p}$ via `finProdFinEquiv`. -/
noncomputable def windowStack (m p : ℕ) :
    WithLp 2 (Fin m → EuclideanSpace ℝ (Fin p)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m * p)) where
  toFun v := WithLp.toLp 2 fun r ↦
    (v.ofLp (finProdFinEquiv.symm r).1).ofLp (finProdFinEquiv.symm r).2
  invFun w := WithLp.toLp 2 fun j ↦
    WithLp.toLp 2 fun c ↦ w.ofLp (finProdFinEquiv (j, c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext j c
    change (v.ofLp (finProdFinEquiv.symm (finProdFinEquiv (j, c))).1).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (j, c))).2 = (v.ofLp j).ofLp c
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv w := by
    ext r
    change w.ofLp (finProdFinEquiv (finProdFinEquiv.symm r)) = w.ofLp r
    rw [finProdFinEquiv.apply_symm_apply]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [← finProdFinEquiv.sum_comp]
    refine Fintype.sum_prod_type _ |>.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ‖(v.ofLp (finProdFinEquiv.symm (finProdFinEquiv (j, c))).1).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (j, c))).2‖ ^ 2 = ‖(v.ofLp j).ofLp c‖ ^ 2
    rw [finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
lemma windowStack_apply_finProdFinEquiv {m p : ℕ}
    (v : WithLp 2 (Fin m → EuclideanSpace ℝ (Fin p))) (j : Fin m) (c : Fin p) :
    (windowStack m p v).ofLp (finProdFinEquiv (j, c)) = (v.ofLp j).ofLp c := by
  change (v.ofLp (finProdFinEquiv.symm (finProdFinEquiv (j, c))).1).ofLp
    (finProdFinEquiv.symm (finProdFinEquiv (j, c))).2 = (v.ofLp j).ofLp c
  rw [finProdFinEquiv.symm_apply_apply]

/-- Squared Euclidean norm of a stacked sequence of $m$ vectors in $\mathbb{R}^p$. -/
theorem norm_sq_windowStack {m p : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin p)) :
    ‖windowStack m p (WithLp.toLp 2 v)‖ ^ 2 = ∑ j : Fin m, ‖v j‖ ^ 2 := by
  rw [(windowStack m p).norm_map, PiLp.norm_sq_eq_of_L2]

end WindowStacking

section PointEvalNoCompact

variable {Ω : Type*} [TopologicalSpace Ω]
variable {d_x : ℕ}
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise field evaluation $(\iota \boldsymbol{x})(\boldsymbol{\xi}) \in \mathbb{R}^{d_x}$ as a
continuous linear map $X \to_L \mathbb{R}^{d_x}$ at a query location $\boldsymbol{\xi} \in
\Omega$. -/
def pointEvalCLM (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))) (ξ : Ω) :
    X →L[ℝ] EuclideanSpace ℝ (Fin d_x) :=
  (ContinuousMap.evalCLM ℝ ξ).comp ι

lemma pointEvalCLM_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))) (ξ : Ω) :
    pointEvalCLM ι ξ = (ContinuousMap.evalCLM ℝ ξ).comp ι := by rfl

@[simp, grind =]
lemma pointEvalCLM_apply (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (ξ : Ω) (x : X) :
    pointEvalCLM ι ξ x = (ι x) ξ := by rfl

end PointEvalNoCompact

section ObservationAndDelay

variable {Ω : Type*} [TopologicalSpace Ω]
variable {d_μ d_x d_o N_s : ℕ}
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint continuity of $(\boldsymbol{\xi}, \boldsymbol{x}) \mapsto
(\iota \boldsymbol{x})(\boldsymbol{\xi})$ on $\Omega \times X$. -/
theorem continuous_eval_embed [CompactSpace Ω]
    (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))) :
    Continuous (fun p : Ω × X ↦ (ι p.2) p.1) :=
  continuous_eval.comp (ι.continuous.comp continuous_snd |>.prodMk continuous_fst)

/-- The linear point-sensor observation map $h : X \to_L \mathbb{R}^{N_s d_o}$ stacking the
projected sensor evaluations $(\Pi((\iota \boldsymbol{x})(\boldsymbol{\xi}^{(1)})), \dots,
\Pi((\iota \boldsymbol{x})(\boldsymbol{\xi}^{(N_s)})))$. -/
noncomputable def pointSensorMap (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)) :
    X →L[ℝ] EuclideanSpace ℝ (Fin (N_s * d_o)) :=
  (windowStack N_s d_o).toContinuousLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ
        (Fin N_s → EuclideanSpace ℝ (Fin d_o))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun s ↦ proj.comp (pointEvalCLM ι (sensors s))))

lemma pointSensorMap_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)) :
    pointSensorMap ι sensors proj =
      (windowStack N_s d_o).toContinuousLinearMap.comp
        ((WithLp.linearEquiv 2 ℝ
          (Fin N_s → EuclideanSpace ℝ (Fin d_o))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun s ↦ proj.comp (pointEvalCLM ι (sensors s)))) := by rfl

@[simp, grind =]
lemma pointSensorMap_apply_finProdFinEquiv (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (x : X) (s : Fin N_s) (c : Fin d_o) :
    (pointSensorMap ι sensors proj x).ofLp (finProdFinEquiv (s, c)) =
      (proj ((ι x) (sensors s))).ofLp c := by
  simp [pointSensorMap]

/-- Squared Euclidean norm of the point-sensor vector $h(\boldsymbol{x})$:
$\|h(\boldsymbol{x})\|^2 = \sum_{s=1}^{N_s}
\|\Pi((\iota \boldsymbol{x})(\boldsymbol{\xi}^{(s)}))\|^2$. -/
theorem norm_sq_pointSensorMap (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)) (x : X) :
    ‖pointSensorMap ι sensors proj x‖ ^ 2 =
      ∑ s : Fin N_s, ‖proj ((ι x) (sensors s))‖ ^ 2 := by
  simpa [pointSensorMap] using
    norm_sq_windowStack (fun s : Fin N_s ↦ proj ((ι x) (sensors s)))

/-- The forward delay-coordinate map
$\Phi_k(\boldsymbol{\mu}, \boldsymbol{x}) := (h(\boldsymbol{x}), h(F_{\boldsymbol{\mu}}
\boldsymbol{x}), \dots, h(F_{\boldsymbol{\mu}}^k \boldsymbol{x})) \in
\mathbb{R}^{(k+1)(N_s d_o)}$ on the augmented parameter-state space. -/
noncomputable def forwardDelayMap (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (a : AugmentedState d_μ X) :
    EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) :=
  windowStack (k + 1) (N_s * d_o)
    (WithLp.toLp 2 fun j : Fin (k + 1) ↦
      pointSensorMap ι sensors proj ((F a.fst)^[j.val] a.snd))

lemma forwardDelayMap_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ) :
    forwardDelayMap ι sensors proj F k = fun a ↦
      windowStack (k + 1) (N_s * d_o)
        (WithLp.toLp 2 fun j : Fin (k + 1) ↦
          pointSensorMap ι sensors proj ((F a.fst)^[j.val] a.snd)) := by rfl

@[simp, grind =]
lemma forwardDelayMap_apply_finProdFinEquiv (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (a : AugmentedState d_μ X) (j : Fin (k + 1)) (q : Fin (N_s * d_o)) :
    (forwardDelayMap ι sensors proj F k a).ofLp (finProdFinEquiv (j, q)) =
      (pointSensorMap ι sensors proj ((F a.fst)^[j.val] a.snd)).ofLp q := by
  simp [forwardDelayMap]

/-- Squared Euclidean norm of the difference of two delay windows:
$\|\Phi_k(\boldsymbol{a}) - \Phi_k(\boldsymbol{a}')\|^2 =
\sum_{j=0}^k \|h(F_{\boldsymbol{\mu}}^j \boldsymbol{x}) -
h(F_{\boldsymbol{\mu}'}^j \boldsymbol{x}')\|^2$. -/
theorem norm_sq_forwardDelayMap_sub (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (a a' : AugmentedState d_μ X) :
    ‖forwardDelayMap ι sensors proj F k a -
        forwardDelayMap ι sensors proj F k a'‖ ^ 2 =
      ∑ j : Fin (k + 1),
        ‖pointSensorMap ι sensors proj ((F a.fst)^[j.val] a.snd) -
          pointSensorMap ι sensors proj ((F a'.fst)^[j.val] a'.snd)‖ ^ 2 := by
  have hsub :
      forwardDelayMap ι sensors proj F k a - forwardDelayMap ι sensors proj F k a' =
        windowStack (k + 1) (N_s * d_o)
          (WithLp.toLp 2 fun j : Fin (k + 1) ↦
            pointSensorMap ι sensors proj ((F a.fst)^[j.val] a.snd) -
              pointSensorMap ι sensors proj ((F a'.fst)^[j.val] a'.snd)) := by
    unfold forwardDelayMap
    rw [← (windowStack (k + 1) (N_s * d_o)).map_sub]
    rfl
  rw [hsub, norm_sq_windowStack]

/-- Trajectory-window identity: along $\boldsymbol{x}_t = F_{\boldsymbol{\mu}}^t \boldsymbol{x}_0$
with sensor observations $\boldsymbol{y}_t = h(\boldsymbol{x}_t)$, for every $t \ge k$ the stacked
observation window $(\boldsymbol{y}_{t-k}, \dots, \boldsymbol{y}_t)$ equals
$\Phi_k(\boldsymbol{\mu}, \boldsymbol{x}_{t-k})$ and its final slot $j = k$ evaluates the
time-$t$ sensor observation $h(\boldsymbol{x}_t)$. -/
theorem forwardDelayMap_eq_trajectory_window (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (μ : EuclideanSpace ℝ (Fin d_μ)) (x₀ : X) {t : ℕ} (ht : k ≤ t) :
    windowStack (k + 1) (N_s * d_o)
        (WithLp.toLp 2 fun j : Fin (k + 1) ↦
          pointSensorMap ι sensors proj ((F μ)^[t - k + j.val] x₀)) =
      forwardDelayMap ι sensors proj F k (augPair μ ((F μ)^[t - k] x₀)) ∧
      (F μ)^[t - k + (Fin.last k).val] x₀ = (F μ)^[t] x₀ := by
  refine ⟨?_, ?_⟩
  · unfold forwardDelayMap
    congr 1
    ext j q
    simp only [fst_augPair, snd_augPair]
    rw [Nat.add_comm (t - k) j.val, Function.iterate_add_apply]
  · rw [Fin.val_last, Nat.sub_add_cancel ht]

end ObservationAndDelay

/-! ### Complexity and Delay-Observability Assumptions, Reconstruction, and STRIDE Form -/

section ComplexityAssumption

variable {d_μ : ℕ} {X : Type*} [NormedAddCommGroup X]

/-- Finite-dimensional long-term complexity: the augmented invariant set
$\mathcal{A} \subseteq \mathbb{R}^{d_\mu} \times X$ is compact and has finite upper box-counting
dimension $d_A := \overline{\dim}_{\mathrm{B}}(\mathcal{A}) < \infty$. -/
structure HasFiniteDimComplexity (A : Set (AugmentedState d_μ X)) : Prop where
  /-- Compactness of the augmented invariant set $\mathcal{A}$. -/
  isCompact : IsCompact A
  /-- Finite upper box-counting dimension $\overline{\dim}_{\mathrm{B}}(\mathcal{A}) < \infty$. -/
  hasFiniteBoxDim : Metric.HasFiniteUpperBoxDim A

/-- The real-valued upper box-counting dimension $d_A := \overline{\dim}_{\mathrm{B}}(\mathcal{A})$
of an augmented set $\mathcal{A}$. -/
noncomputable def augmentedBoxDim (A : Set (AugmentedState d_μ X)) : ℝ :=
  Metric.realUpperBoxDim A

lemma augmentedBoxDim_def (A : Set (AugmentedState d_μ X)) :
    augmentedBoxDim A = Metric.realUpperBoxDim A := by rfl

/-- Under finite-dimensional complexity of $\mathcal{A}$, its state projection $\mathcal{A}_X$ is
compact in $X$. -/
theorem HasFiniteDimComplexity.isCompact_stateProjection {A : Set (AugmentedState d_μ X)}
    (hA : HasFiniteDimComplexity A) :
    IsCompact (stateProjection A) :=
  hA.isCompact.image lipschitzWith_snd_augmentedState.continuous

/-- Under finite-dimensional complexity of $\mathcal{A}$, its state projection $\mathcal{A}_X$ has
finite upper box-counting dimension. -/
theorem HasFiniteDimComplexity.hasFiniteUpperBoxDim_stateProjection
    {A : Set (AugmentedState d_μ X)} (hA : HasFiniteDimComplexity A) :
    Metric.HasFiniteUpperBoxDim (stateProjection A) := by
  refine hA.hasFiniteBoxDim.image_of_dist_le_mul_rpow zero_le_one zero_lt_one ?_
  intro a _ a' _
  rw [Real.rpow_one, one_mul]
  simpa using lipschitzWith_snd_augmentedState.dist_le_mul a a'

/-- The $1$-Lipschitz state projection cannot increase upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(\mathcal{A}_X) \le \overline{\dim}_{\mathrm{B}}(\mathcal{A})$. -/
theorem HasFiniteDimComplexity.realUpperBoxDim_stateProjection_le
    {A : Set (AugmentedState d_μ X)} (hA : HasFiniteDimComplexity A) :
    Metric.realUpperBoxDim (stateProjection A) ≤ augmentedBoxDim A := by
  have hbound := Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow
    (f := fun a : AugmentedState d_μ X ↦ a.snd) (K := A) (L := 1) (θ := 1)
    zero_le_one zero_lt_one
    (fun a _ a' _ ↦ by
      rw [Real.rpow_one, one_mul]
      simpa using lipschitzWith_snd_augmentedState.dist_le_mul a a')
    hA.hasFiniteBoxDim
  simpa [stateProjection_def, augmentedBoxDim_def] using hbound

end ComplexityAssumption

section ObservabilityAndReconstruction

variable {Ω : Type*} [TopologicalSpace Ω]
variable {d_μ d_x d_o N_s : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The observation-window image
$Y := \Phi_k(\mathcal{A}) \subseteq \mathbb{R}^{(k+1)(N_s d_o)}$. -/
noncomputable def delayWindowSet (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) :
    Set (EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))) :=
  forwardDelayMap ι sensors proj F k '' A

lemma delayWindowSet_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X)) :
    delayWindowSet ι sensors proj F k A =
      forwardDelayMap ι sensors proj F k '' A := by rfl

@[simp, grind =]
lemma mem_delayWindowSet_iff {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))}
    {sensors : Fin N_s → Ω}
    {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ}
    {A : Set (AugmentedState d_μ X)}
    {y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))} :
    y ∈ delayWindowSet ι sensors proj F k A ↔
      ∃ a ∈ A, forwardDelayMap ι sensors proj F k a = y := by rfl

/-- Stable delay observability on $\mathcal{A}$ at lag $k$: $\Phi_k$ is injective on $\mathcal{A}$
with inverse $\Psi : \mathbb{R}^{(k+1)(N_s d_o)} \to \mathbb{R}^{d_\mu} \times X$ on
$Y := \Phi_k(\mathcal{A})$ satisfying the two-sided Lipschitz stability bounds with positive
constants $L_\Phi, L_\Psi > 0$. -/
structure StableDelayObservability (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (sensors : Fin N_s → Ω)
    (proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (A : Set (AugmentedState d_μ X))
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X)
    (L_Φ L_Ψ : ℝ) : Prop where
  /-- Positivity of the forward Lipschitz constant $L_\Phi > 0$. -/
  L_Φ_pos : 0 < L_Φ
  /-- Positivity of the inverse stability constant $L_\Psi > 0$. -/
  L_Ψ_pos : 0 < L_Ψ
  /-- Injectivity of the forward delay map $\Phi_k$ on $\mathcal{A}$. -/
  injOn : InjOn (forwardDelayMap ι sensors proj F k) A
  /-- $\Psi$ maps $Y = \Phi_k(\mathcal{A})$ into $\mathcal{A}$. -/
  mapsTo : MapsTo Ψ (delayWindowSet ι sensors proj F k A) A
  /-- Left-inverse identity $\Psi(\Phi_k(\boldsymbol{a})) = \boldsymbol{a}$ on $\mathcal{A}$. -/
  left_inv : ∀ a ∈ A, Ψ (forwardDelayMap ι sensors proj F k a) = a
  /-- Right-inverse identity $\Phi_k(\Psi(\boldsymbol{y})) = \boldsymbol{y}$ on $Y$. -/
  right_inv : ∀ y ∈ delayWindowSet ι sensors proj F k A,
    forwardDelayMap ι sensors proj F k (Ψ y) = y
  /-- Forward Lipschitz bound $\|\Phi_k(\boldsymbol{a}) - \Phi_k(\boldsymbol{a}')\| \le
  L_\Phi \|\boldsymbol{a} - \boldsymbol{a}'\|_{\mathcal{P}\times X}$ on $\mathcal{A}$. -/
  lipschitz_forward : ∀ a ∈ A, ∀ a' ∈ A,
    ‖forwardDelayMap ι sensors proj F k a -
        forwardDelayMap ι sensors proj F k a'‖ ≤ L_Φ * ‖a - a'‖
  /-- Inverse Lipschitz stability bound $\|\Psi(\boldsymbol{y}) - \Psi(\boldsymbol{y}')\| \le
  L_\Psi \|\boldsymbol{y} - \boldsymbol{y}'\|$ on $Y = \Phi_k(\mathcal{A})$. -/
  lipschitz_inverse :
    ∀ y ∈ delayWindowSet ι sensors proj F k A,
    ∀ y' ∈ delayWindowSet ι sensors proj F k A,
      ‖Ψ y - Ψ y'‖ ≤ L_Ψ * ‖y - y'‖

end ObservabilityAndReconstruction

section ReconstructAndStride

variable {Ω : Type*} [TopologicalSpace Ω]
variable {d_μ d_x d_o N_s : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The end-of-window reconstruction operator $T : \mathbb{R}^{(k+1)(N_s d_o)} \to
C^0(\Omega, \mathbb{R}^{d_x})$ defined on $Y = \Phi_k(\mathcal{A})$ by
$T(\boldsymbol{y})(\boldsymbol{\xi}) :=
(\iota(F_{\boldsymbol{\mu}}^k \boldsymbol{x}))(\boldsymbol{\xi})$
for $(\boldsymbol{\mu}, \boldsymbol{x}) = \Psi(\boldsymbol{y})$. -/
def reconstructOp (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))) :
    C(Ω, EuclideanSpace ℝ (Fin d_x)) :=
  ι (endWindowState F k (Ψ y))

lemma reconstructOp_def (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X) :
    reconstructOp ι F k Ψ = fun y ↦ ι (endWindowState F k (Ψ y)) := by rfl

@[simp, grind =]
lemma reconstructOp_apply (ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x)))
    (F : EuclideanSpace ℝ (Fin d_μ) → X → X) (k : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X)
    (y : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o)))) (ξ : Ω) :
    reconstructOp ι F k Ψ y ξ = (ι (endWindowState F k (Ψ y))) ξ := by rfl

/-- On $\mathcal{A}$, reconstructing from the observation window $\Phi_k(\boldsymbol{a})$ under
left-invertibility of $\Phi_k$ recovers the exact end-of-window continuous field
$\iota(F_{\boldsymbol{\mu}}^k \boldsymbol{x})$. -/
theorem reconstructOp_forwardDelayMap
    {ι : X →L[ℝ] C(Ω, EuclideanSpace ℝ (Fin d_x))}
    {sensors : Fin N_s → Ω}
    {proj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] EuclideanSpace ℝ (Fin d_o)}
    {F : EuclideanSpace ℝ (Fin d_μ) → X → X} {k : ℕ}
    {A : Set (AugmentedState d_μ X)}
    {Ψ : EuclideanSpace ℝ (Fin ((k + 1) * (N_s * d_o))) → AugmentedState d_μ X}
    {L_Φ L_Ψ : ℝ}
    (hobs : StableDelayObservability ι sensors proj F k A Ψ L_Φ L_Ψ)
    {a : AugmentedState d_μ X} (ha : a ∈ A) :
    reconstructOp ι F k Ψ (forwardDelayMap ι sensors proj F k a) =
      ι (endWindowState F k a) := by
  rw [reconstructOp_def]
  dsimp only
  rw [hobs.left_inv a ha]

/-- Two-stage STRIDE evaluation map $\hat{\boldsymbol{x}}(\boldsymbol{\xi}) =
\mathcal{F}(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))$ pairing a window encoder
$\mathcal{G} : W \to Z$ with a conditional spatial decoder $\mathcal{F} : \Omega' \times Z \to
V$. -/
def strideEval {W Ω' Z V : Type*} (G_enc : W → Z) (F_dec : Ω' × Z → V) (y : W) (ξ : Ω') : V :=
  F_dec (ξ, G_enc y)

lemma strideEval_def {W Ω' Z V : Type*} (G_enc : W → Z) (F_dec : Ω' × Z → V) :
    strideEval G_enc F_dec = fun y ξ ↦ F_dec (ξ, G_enc y) := by rfl

@[simp, grind =]
lemma strideEval_apply {W Ω' Z V : Type*} (G_enc : W → Z) (F_dec : Ω' × Z → V)
    (y : W) (ξ : Ω') :
    strideEval G_enc F_dec y ξ = F_dec (ξ, G_enc y) := by rfl

end ReconstructAndStride

end Papers.arxiv_2602_04201
