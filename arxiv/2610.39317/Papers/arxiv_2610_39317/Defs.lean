module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Integral
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity

/-!
# Core Definitions for Linear Hereditary Quasirandomness

Core definitions and canonical bridges for Jun Yue's paper
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».CountingMode`: Selector between injective and general homomorphism
  subgraph counts.
* `Papers.«arxiv-2610.39317».edgePairCount`: Ordered adjacent pair count `e_G(A, B)`.
* `Papers.«arxiv-2610.39317».edgeDiscrepancy`: Normalized edge discrepancy
  `\mathrm{disc}_p(G)`.
* `Papers.«arxiv-2610.39317».hereditaryCountWith`,
  `Papers.«arxiv-2610.39317».HereditaryCountPropWith`: Hereditary subgraph count `N_H(G[S])`
  and property `\mathcal{P}^*_{H,p}(\delta)`.
* `Papers.«arxiv-2610.39317».prescribedCopyCountWith`: Prescribed-set subgraph count
  `N_F(G; S_1, ..., S_s)`.
* `Papers.«arxiv-2610.39317».adjGraphon`: Adjacency graphon of a finite simple graph on the
  uniform probability space `V(G)`.
* `Papers.«arxiv-2610.39317».kernelCutNorm`, `Papers.«arxiv-2610.39317».kernelOp`,
  `Papers.«arxiv-2610.39317».kernelComp`: Cut norm, integral operator `T_K`, and composition
  `KL` for general (not necessarily symmetric) real kernels.
* `Papers.«arxiv-2610.39317».weightedHomDensity`,
  `Papers.«arxiv-2610.39317».hereditaryDefect`,
  `Papers.«arxiv-2610.39317».multilinearDefectForm`: Weighted homomorphism density `t(F, K; f)`,
  hereditary defect `\mathrm{def}_{H,p}(W)`, and symmetrized multilinear form `B_W`.
* `Papers.«arxiv-2610.39317».avgRootedOneDensity`,
  `Papers.«arxiv-2610.39317».avgRootedTwoDensity`: Averaged rooted densities `R_H(x)` and
  `M_H(x, y)`.

## Source correspondence

Definitions in Sections 1 and 2 (`eq:hereditary`, `eq:cutdual`, `eq:weightedcount`, and
Section 2.1) of `linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

/-- Counting convention for labelled subgraph copies: either injective edge-preserving maps
(`CountingMode.injective`) or all edge-preserving maps (`CountingMode.homomorphism`). -/
inductive CountingMode : Type
  | injective
  | homomorphism
  deriving DecidableEq, Repr

/-- Number of ordered adjacent pairs `(x, y) ∈ A × B` in a finite simple graph `G`. -/
noncomputable def edgePairCount {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  Nat.card {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}

theorem edgePairCount_def {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    edgePairCount G A B = Nat.card {p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2} :=
  rfl

/-- Normalized edge discrepancy `\mathrm{disc}_p(G)` of a finite simple graph `G` with
respect to density parameter `p`. -/
noncomputable def edgeDiscrepancy {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) *
    ⨆ (A : Finset V) (B : Finset V),
      |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|

theorem edgeDiscrepancy_def {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    edgeDiscrepancy G p = ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) *
      ⨆ (A : Finset V) (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| :=
  rfl

/-- Number of labelled copies `N_H(G[S])` of `H` in `S ⊆ V(G)` under the chosen `CountingMode`. -/
noncomputable def hereditaryCountWith {U V : Type*} (mode : CountingMode)
    (G : SimpleGraph V) (H : SimpleGraph U) (S : Finset V) : ℕ :=
  Nat.card {φ : H →g G // (mode = .injective → Function.Injective φ) ∧ ∀ u, φ u ∈ S}

theorem hereditaryCountWith_def {U V : Type*} (mode : CountingMode)
    (G : SimpleGraph V) (H : SimpleGraph U) (S : Finset V) :
    hereditaryCountWith mode G H S =
      Nat.card {φ : H →g G // (mode = .injective → Function.Injective φ) ∧ ∀ u, φ u ∈ S} :=
  rfl

/-- Number of labelled injective edge-preserving maps `N_H(G[S])` from `H` to `S ⊆ V(G)`. -/
noncomputable def hereditaryCount {U V : Type*} (G : SimpleGraph V) (H : SimpleGraph U)
    (S : Finset V) : ℕ :=
  hereditaryCountWith .injective G H S

theorem hereditaryCount_def {U V : Type*} (G : SimpleGraph V) (H : SimpleGraph U) (S : Finset V) :
    hereditaryCount G H S = hereditaryCountWith .injective G H S :=
  rfl

/-- Hereditary counting condition `\mathcal{P}^*_{H,p}(\delta)` parameterized by `CountingMode`. -/
def HereditaryCountPropWith {U V : Type*} [Fintype U] [Fintype V] (mode : CountingMode)
    (H : SimpleGraph U) [DecidableRel H.Adj] (p δ : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V,
    |(hereditaryCountWith mode G H S : ℝ) -
        p ^ H.edgeFinset.card * (S.card : ℝ) ^ Fintype.card U| ≤
      δ * (Fintype.card V : ℝ) ^ Fintype.card U

theorem hereditaryCountPropWith_def {U V : Type*} [Fintype U] [Fintype V]
    (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj]
    (p δ : ℝ) (G : SimpleGraph V) :
    HereditaryCountPropWith mode H p δ G ↔
      ∀ S : Finset V,
        |(hereditaryCountWith mode G H S : ℝ) -
            p ^ H.edgeFinset.card * (S.card : ℝ) ^ Fintype.card U| ≤
          δ * (Fintype.card V : ℝ) ^ Fintype.card U :=
  Iff.rfl

/-- Standard injective hereditary counting condition `\mathcal{P}^*_{H,p}(\delta)`. -/
def HereditaryCountProp {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (p δ : ℝ) (G : SimpleGraph V) : Prop :=
  HereditaryCountPropWith .injective H p δ G

theorem hereditaryCountProp_def {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (p δ : ℝ) (G : SimpleGraph V) :
    HereditaryCountProp H p δ G ↔ HereditaryCountPropWith .injective H p δ G :=
  Iff.rfl

/-- Number of labelled edge-preserving maps `N_F(G; S_1, ..., S_s)` mapping each `u ∈ V(F)`
into `S u ⊆ V(G)` under the chosen `CountingMode`. -/
noncomputable def prescribedCopyCountWith {U V : Type*} (mode : CountingMode)
    (F : SimpleGraph U) (G : SimpleGraph V) (S : U → Finset V) : ℕ :=
  Nat.card {φ : F →g G // (mode = .injective → Function.Injective φ) ∧ ∀ u, φ u ∈ S u}

theorem prescribedCopyCountWith_def {U V : Type*} (mode : CountingMode)
    (F : SimpleGraph U) (G : SimpleGraph V) (S : U → Finset V) :
    prescribedCopyCountWith mode F G S =
      Nat.card {φ : F →g G // (mode = .injective → Function.Injective φ) ∧ ∀ u, φ u ∈ S u} :=
  rfl

/-- Standard injective prescribed-set subgraph count `N_F(G; S_1, ..., S_s)`. -/
noncomputable def prescribedCopyCount {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (S : U → Finset V) : ℕ :=
  prescribedCopyCountWith .injective F G S

theorem prescribedCopyCount_def {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (S : U → Finset V) :
    prescribedCopyCount F G S = prescribedCopyCountWith .injective F G S :=
  rfl

/-- Adjacency graphon of a finite simple graph `G` on `(V, uniformOn Set.univ)`. -/
noncomputable def adjGraphon {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Graphon V (uniformOn Set.univ) :=
  Graphon.mk ⟨fun x y ↦ if G.Adj x y then 1 else 0,
    fun x y ↦ by simp [G.adj_comm], Measurable.of_discrete,
    ⟨(1 : ℝ), fun x y ↦ by split_ifs <;> simp⟩⟩
    fun x y ↦ by dsimp only; split_ifs <;> simp

@[simp]
theorem adjGraphon_apply {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    adjGraphon G x y = if G.Adj x y then 1 else 0 :=
  rfl

/-- Edge factor `K(x u, x v)` for a real kernel `K` on `Ω` and unordered pair `e : Sym2 V`.
Symmetrizes via `(K (x a) (x b) + K (x b) (x a)) / 2` so that for symmetric kernels it equals
`K (x a) (x b)`. -/
noncomputable def kernelEdgeFactor {Ω V : Type*} (K : Ω → Ω → ℝ) (x : V → Ω) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun a b ↦ (K (x a) (x b) + K (x b) (x a)) / 2, fun a b ↦ by ring⟩ e

@[simp]
theorem kernelEdgeFactor_mk {Ω V : Type*} (K : Ω → Ω → ℝ) (x : V → Ω) (a b : V) :
    kernelEdgeFactor K x s(a, b) = (K (x a) (x b) + K (x b) (x a)) / 2 :=
  rfl

theorem kernelEdgeFactor_mk_of_symm {Ω V : Type*} {K : Ω → Ω → ℝ}
    (hK : ∀ u v, K u v = K v u) (x : V → Ω) (a b : V) :
    kernelEdgeFactor K x s(a, b) = K (x a) (x b) := by
  simp [hK (x a) (x b)]

/-- Rectangular integral of a real kernel `K : Ω → Ω → ℝ` over `A × B`. -/
noncomputable def kernelRectIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (A B : Set Ω) : ℝ :=
  ∫ p in A ×ˢ B, K p.1 p.2 ∂(μ.prod μ)

theorem kernelRectIntegral_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (A B : Set Ω) :
    kernelRectIntegral μ K A B = ∫ p in A ×ˢ B, K p.1 p.2 ∂(μ.prod μ) :=
  rfl

/-- Bilinear test integral `\int u(x) v(y) K(x, y) d\mu(x) d\mu(y)`. -/
noncomputable def kernelTestIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (u v : Ω → ℝ) : ℝ :=
  ∫ p, u p.1 * v p.2 * K p.1 p.2 ∂(μ.prod μ)

theorem kernelTestIntegral_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (u v : Ω → ℝ) :
    kernelTestIntegral μ K u v = ∫ p, u p.1 * v p.2 * K p.1 p.2 ∂(μ.prod μ) :=
  rfl

/-- Cut norm `\|K\|_\square` of a real kernel `K : Ω → Ω → ℝ` over measurable rectangles. -/
noncomputable def kernelCutNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) : ℝ :=
  ⨆ (A : Set Ω) (_ : MeasurableSet A) (B : Set Ω) (_ : MeasurableSet B),
    |kernelRectIntegral μ K A B|

theorem kernelCutNorm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → Ω → ℝ) :
    kernelCutNorm μ K =
      ⨆ (A : Set Ω) (_ : MeasurableSet A) (B : Set Ω) (_ : MeasurableSet B),
        |kernelRectIntegral μ K A B| :=
  rfl

/-- Signed cut norm
`\sup_{\|u\|_\infty, \|v\|_\infty \le 1} |\int u(x) K(x,y) v(y) d\mu^2|`. -/
noncomputable def kernelCutNormSigned {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) : ℝ :=
  ⨆ (u : Ω → ℝ) (_ : Measurable u) (_ : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1)
    (v : Ω → ℝ) (_ : Measurable v) (_ : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1),
    |kernelTestIntegral μ K u v|

theorem kernelCutNormSigned_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) :
    kernelCutNormSigned μ K =
      ⨆ (u : Ω → ℝ) (_ : Measurable u) (_ : ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1)
        (v : Ω → ℝ) (_ : Measurable v) (_ : ∀ y, v y ∈ Set.Icc (-1 : ℝ) 1),
        |kernelTestIntegral μ K u v| :=
  rfl

/-- Integral operator `T_K f(x) = \int K(x, y) f(y) d\mu(y)` associated with kernel `K`. -/
noncomputable def kernelOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, K x y * f y ∂μ

theorem kernelOp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    kernelOp μ K f x = ∫ y, K x y * f y ∂μ :=
  rfl

/-- Kernel product `(KL)(x, y) = \int K(x, z) L(z, y) d\mu(z)`. -/
noncomputable def kernelComp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K L : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  ∫ z, K x z * L z y ∂μ

theorem kernelComp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K L : Ω → Ω → ℝ) (x y : Ω) :
    kernelComp μ K L x y = ∫ z, K x z * L z y ∂μ :=
  rfl

/-- Marginal map `(\mathcal{R}_x K)(x, y) = \int K(x, z) d\mu(z)`. -/
noncomputable def marginX {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (x _y : Ω) : ℝ :=
  ∫ z, K x z ∂μ

@[simp]
theorem marginX_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (x y : Ω) :
    marginX μ K x y = ∫ z, K x z ∂μ :=
  rfl

/-- Marginal map `(\mathcal{R}_y K)(x, y) = \int K(z, y) d\mu(z)`. -/
noncomputable def marginY {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (_x y : Ω) : ℝ :=
  ∫ z, K z y ∂μ

@[simp]
theorem marginY_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (x y : Ω) :
    marginY μ K x y = ∫ z, K z y ∂μ :=
  rfl

/-- Averaging map `(\mathcal{J} K)(x, y) = \int_{\Omega^2} K(z, w) d\mu(z) d\mu(w)`. -/
noncomputable def avgKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (_x _y : Ω) : ℝ :=
  ∫ p : Ω × Ω, K p.1 p.2 ∂(μ.prod μ)

@[simp]
theorem avgKernel_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω → Ω → ℝ) (x y : Ω) :
    avgKernel μ K x y = ∫ p : Ω × Ω, K p.1 p.2 ∂(μ.prod μ) :=
  rfl

/-- Weighted homomorphism density `t(F, K; \mathbf{f})` with vertex weights `f : U → Ω → ℝ`. -/
noncomputable def weightedHomDensity {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (f : U → Ω → ℝ) : ℝ :=
  ∫ x : U → Ω,
    (∏ e ∈ F.edgeFinset, kernelEdgeFactor K x e) * (∏ u : U, f u (x u))
    ∂(Measure.pi fun _ : U ↦ μ)

theorem weightedHomDensity_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (f : U → Ω → ℝ) :
    weightedHomDensity μ F K f =
      ∫ x : U → Ω,
        (∏ e ∈ F.edgeFinset, kernelEdgeFactor K x e) * (∏ u : U, f u (x u))
        ∂(Measure.pi fun _ : U ↦ μ) :=
  rfl

/-- Weighted homomorphism density `t(F, K; f)` when all vertex weights equal `f`. -/
noncomputable def weightedHomDensityConst {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  weightedHomDensity μ F K (fun _ ↦ f)

theorem weightedHomDensityConst_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (f : Ω → ℝ) :
    weightedHomDensityConst μ F K f = weightedHomDensity μ F K (fun _ ↦ f) :=
  rfl

/-- One-root density `t_v(F, K; x)` obtained by fixing `x_v = x` and integrating over
`V(F) \ {v}`. -/
noncomputable def rootedOneDensity {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (v : U) (x : Ω) : ℝ :=
  ∫ y : {u : U // u ≠ v} → Ω,
    ∏ e ∈ F.edgeFinset, kernelEdgeFactor K (fun u ↦ if h : u = v then x else y ⟨u, h⟩) e
    ∂(Measure.pi fun _ : {u : U // u ≠ v} ↦ μ)

theorem rootedOneDensity_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (v : U) (x : Ω) :
    rootedOneDensity μ F K v x =
      ∫ y : {u : U // u ≠ v} → Ω,
        ∏ e ∈ F.edgeFinset, kernelEdgeFactor K (fun u ↦ if h : u = v then x else y ⟨u, h⟩) e
        ∂(Measure.pi fun _ : {u : U // u ≠ v} ↦ μ) :=
  rfl

/-- Two-root density `t_{v,w}(F, K; x, y)` obtained by fixing `x_v = x` and `x_w = y` for
distinct `v ≠ w`. -/
noncomputable def rootedTwoDensity {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (v w : U) (x y : Ω) : ℝ :=
  ∫ z : {u : U // u ≠ v ∧ u ≠ w} → Ω,
    ∏ e ∈ F.edgeFinset,
      kernelEdgeFactor K (fun u ↦ if hv : u = v then x else if hw : u = w then y else
        z ⟨u, hv, hw⟩) e
    ∂(Measure.pi fun _ : {u : U // u ≠ v ∧ u ≠ w} ↦ μ)

theorem rootedTwoDensity_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (F : SimpleGraph U) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) (v w : U) (x y : Ω) :
    rootedTwoDensity μ F K v w x y =
      ∫ z : {u : U // u ≠ v ∧ u ≠ w} → Ω,
        ∏ e ∈ F.edgeFinset,
          kernelEdgeFactor K (fun u ↦ if hv : u = v then x else if hw : u = w then y else
            z ⟨u, hv, hw⟩) e
        ∂(Measure.pi fun _ : {u : U // u ≠ v ∧ u ≠ w} ↦ μ) :=
  rfl

/-- Averaged one-root density deviation `R_H(x) = \frac{1}{r} \sum_v t_v(H, W; x) - p^m`. -/
noncomputable def avgRootedOneDensity {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) : ℝ :=
  ((Fintype.card U : ℝ))⁻¹ * (∑ v : U, rootedOneDensity μ H W v x) - p ^ H.edgeFinset.card

theorem avgRootedOneDensity_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (x : Ω) :
    avgRootedOneDensity μ H W p x =
      ((Fintype.card U : ℝ))⁻¹ * (∑ v : U, rootedOneDensity μ H W v x) -
        p ^ H.edgeFinset.card :=
  rfl

/-- Averaged two-root density deviation
`M_H(x, y) = \frac{1}{r(r-1)} \sum_{v \ne w} t_{v,w}(H, W; x, y) - p^m`. -/
noncomputable def avgRootedTwoDensity {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) : ℝ :=
  ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ)⁻¹ *
    (∑ v : U, ∑ w : U, if v = w then 0 else rootedTwoDensity μ H W v w x y) -
    p ^ H.edgeFinset.card

theorem avgRootedTwoDensity_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (x y : Ω) :
    avgRootedTwoDensity μ H W p x y =
      ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ)⁻¹ *
        (∑ v : U, ∑ w : U, if v = w then 0 else rootedTwoDensity μ H W v w x y) -
        p ^ H.edgeFinset.card :=
  rfl

/-- Hereditary defect `\mathrm{def}_{H,p}(W)` over all `[0,1]`-valued measurable functions. -/
noncomputable def hereditaryDefect {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ (f : Ω → ℝ) (_ : Measurable f) (_ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1),
    d = |weightedHomDensityConst μ H W f -
      p ^ H.edgeFinset.card * (∫ x, f x ∂μ) ^ Fintype.card U|}

theorem hereditaryDefect_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) :
    hereditaryDefect μ H W p =
      sSup {d : ℝ | ∃ (f : Ω → ℝ) (_ : Measurable f) (_ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1),
        d = |weightedHomDensityConst μ H W f -
          p ^ H.edgeFinset.card * (∫ x, f x ∂μ) ^ Fintype.card U|} :=
  rfl

/-- Symmetrized `r`-linear defect form `B_W(f_1, ..., f_r)`. -/
noncomputable def multilinearDefectForm {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (f : U → Ω → ℝ) : ℝ :=
  ((Nat.factorial (Fintype.card U) : ℕ) : ℝ)⁻¹ *
    (∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ f (σ u))) -
    p ^ H.edgeFinset.card * ∏ u : U, ∫ x, f u x ∂μ

theorem multilinearDefectForm_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    [DecidableEq U] (μ : Measure Ω) (H : SimpleGraph U) [DecidableRel H.Adj]
    (W : Ω → Ω → ℝ) (p : ℝ) (f : U → Ω → ℝ) :
    multilinearDefectForm μ H W p f =
      ((Nat.factorial (Fintype.card U) : ℕ) : ℝ)⁻¹ *
        (∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ f (σ u))) -
        p ^ H.edgeFinset.card * ∏ u : U, ∫ x, f u x ∂μ :=
  rfl

section Bridges

/-- Any graph with at least one edge has at least two distinct vertices. -/
theorem two_le_card_of_edgeFinset_nonempty {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) :
    2 ≤ Fintype.card U := by
  classical
  obtain ⟨e, he⟩ := hH
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeFinset] at he
  have huv : u ≠ v := H.ne_of_adj he
  have hcard : ({u, v} : Finset U).card = 2 := Finset.card_pair huv
  exact hcard ▸ Finset.card_le_univ _

/-- `kernelRectIntegral` agrees with `SymmKernel.rectIntegral` on symmetric kernels. -/
theorem kernelRectIntegral_toSymmKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : SymmKernel Ω μ) (A B : Set Ω) :
    kernelRectIntegral μ K A B = K.rectIntegral μ A B := by
  rw [kernelRectIntegral_def, SymmKernel.rectIntegral_def]

/-- `kernelCutNorm` agrees with `TauCeti.DenseGraphLimits.cutNorm` on symmetric kernels. -/
theorem kernelCutNorm_toSymmKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    kernelCutNorm μ K = cutNorm μ K := by
  rw [kernelCutNorm_def, cutNorm_eq_cutNormSet, cutNormSet_def]
  simp only [kernelRectIntegral_toSymmKernel]

/-- On a symmetric kernel `W : SymmKernel Ω μ`, `kernelEdgeFactor W x e` agrees with
`SymmKernel.edgeFactor W x e`. -/
theorem kernelEdgeFactor_toSymmKernel {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : SymmKernel Ω μ) (x : V → Ω) (e : Sym2 V) :
    kernelEdgeFactor W x e = W.edgeFactor x e := by
  rcases e with ⟨a, b⟩
  rw [kernelEdgeFactor_mk_of_symm W.symm, SymmKernel.edgeFactor_mk]

/-- `weightedHomDensityConst` with unit vertex weights agrees with `homDensity` on any
`Graphon Ω μ`. -/
theorem weightedHomDensityConst_one_eq_homDensity {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (W : Graphon Ω μ) :
    weightedHomDensityConst μ F W 1 = homDensity F W := by
  rw [weightedHomDensityConst_def, weightedHomDensity_def, homDensity_def]
  congr 1
  ext x
  simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases e with ⟨a, b⟩
  rw [kernelEdgeFactor_mk_of_symm W.symm, edgeFactor_mk]

/-- On a finite vertex type `V` with the uniform probability measure, `kernelCutNorm` of the
centered adjacency kernel `adjGraphon G - p` equals `edgeDiscrepancy G p`. -/
theorem edgeDiscrepancy_eq_kernelCutNorm {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    edgeDiscrepancy G p =
      kernelCutNorm (uniformOn Set.univ) (fun x y ↦ adjGraphon G x y - p) := by
  classical
  set μ : Measure V := uniformOn Set.univ
  have hkern : ∃ K : SymmKernel V μ, ∀ x y, K x y = adjGraphon G x y - p := by
    refine ⟨⟨fun x y ↦ adjGraphon G x y - p, ?_, Measurable.of_discrete, ?_⟩, fun _ _ ↦ rfl⟩
    · intro x y
      simp [G.adj_comm]
    · refine ⟨|p| + 1, fun x y ↦ ?_⟩
      by_cases hxy : G.Adj x y
      · simp only [adjGraphon_apply, hxy, ↓reduceIte]
        calc |(1 : ℝ) - p| ≤ |(1 : ℝ)| + |p| := abs_sub _ _
          _ = |p| + 1 := by simp [add_comm]
      · simp only [adjGraphon_apply, hxy, ↓reduceIte, zero_sub, abs_neg]
        linarith
  rcases hkern with ⟨K, hK⟩
  have hKfn : (fun x y ↦ adjGraphon G x y - p) = ⇑K :=
    funext fun x ↦ funext fun y ↦ (hK x y).symm
  rw [hKfn, kernelCutNorm_toSymmKernel μ K]
  have hrect : ∀ A B : Finset V,
      K.rectIntegral μ (A : Set V) (B : Set V) =
        ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ((edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)) := by
    intro A B
    rw [K.rectIntegral_uniformOn_univ A B, div_eq_inv_mul]
    congr 1
    simp only [hK, adjGraphon_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hadj : (∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℝ) else 0) =
        (edgePairCount G A B : ℝ) := by
      rw [edgePairCount_def]
      have hcard : Nat.card {q : V × V // q.1 ∈ A ∧ q.2 ∈ B ∧ G.Adj q.1 q.2} =
          ((A ×ˢ B).filter (fun q : V × V ↦ G.Adj q.1 q.2)).card := by
        rw [Nat.card_eq_fintype_card]
        refine Fintype.card_of_subtype ((A ×ˢ B).filter fun q : V × V ↦ G.Adj q.1 q.2) fun q ↦ ?_
        simp [Finset.mem_filter, Finset.mem_product, and_assoc]
      rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    rw [hadj]
    ring
  rw [edgeDiscrepancy_def]
  have hzpow : ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
    simp [zpow_neg]
  rw [hzpow]
  have hcoeff : (0 : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ := by positivity
  rw [Real.mul_iSup_of_nonneg hcoeff (f := fun A : Finset V ↦
    ⨆ (B : Finset V), |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|)]
  apply le_antisymm
  · refine ciSup_le fun A ↦ ?_
    rw [Real.mul_iSup_of_nonneg hcoeff (f := fun B : Finset V ↦
      |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)|)]
    refine ciSup_le fun B ↦ ?_
    have hAB : ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        |(edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ)| =
        |K.rectIntegral μ (A : Set V) (B : Set V)| := by
      rw [hrect A B, abs_mul, abs_of_nonneg hcoeff]
    rw [hAB]
    exact abs_rectIntegral_le_cutNorm μ K (A : Set V) (B : Set V)
  · obtain ⟨S, T, hST⟩ := exists_cutNorm_eq_abs_rectIntegral μ K
    rw [hST]
    set A : Finset V := S.toFinite.toFinset
    set B : Finset V := T.toFinite.toFinset
    have hcoeA : (A : Set V) = S := S.toFinite.coe_toFinset
    have hcoeB : (B : Set V) = T := T.toFinite.coe_toFinset
    rw [← hcoeA, ← hcoeB, hrect A B, abs_mul, abs_of_nonneg hcoeff]
    refine le_trans ?_ (le_ciSup (f := fun A' : Finset V ↦
      ((Fintype.card V : ℝ) ^ 2)⁻¹ *
        ⨆ (B' : Finset V), |(edgePairCount G A' B' : ℝ) - p * (A'.card : ℝ) * (B'.card : ℝ)|)
      (Set.Finite.bddAbove (Set.finite_range _)) A)
    rw [Real.mul_iSup_of_nonneg hcoeff (f := fun B' : Finset V ↦
      |(edgePairCount G A B' : ℝ) - p * (A.card : ℝ) * (B'.card : ℝ)|)]
    exact le_ciSup (f := fun B' : Finset V ↦ ((Fintype.card V : ℝ) ^ 2)⁻¹ *
      |(edgePairCount G A B' : ℝ) - p * (A.card : ℝ) * (B'.card : ℝ)|)
      (Set.Finite.bddAbove (Set.finite_range _)) B

end Bridges

end Papers.arxiv_2610_39317

end
