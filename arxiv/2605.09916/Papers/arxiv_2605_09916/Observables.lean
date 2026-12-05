module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Metric Observables, Weighted Anchor Hierarchies, and Voronoi Cells

For a pseudometric or metric space $X$, this module formalizes the space $\Lambda(X)$ of
$1$-Lipschitz observables (`MetricObservable`), the exponent monotonicity inclusion
$W_q(X) \to W_p(X)$ (`wassersteinSpaceOfLE`), the anchor embedding $a \mapsto f_a$
(`distObservable`), the distributive lattice and `unitInterval` action on $\Lambda(X)$, the
weighted anchor-wedge and anchor-supremum subspaces $\Lambda_n(X)$, $\Lambda_\infty(X)$,
$\hat{\Lambda}_n(X)$, grid-anchored subspaces $\Lambda_n(X, A)$, and weighted Voronoi cells
(`weightedVoronoiCell`).

## Main declarations

- `wassersteinSpaceOfLE`, `edist_wassersteinSpaceOfLE_le`, `dist_wassersteinSpaceOfLE_le`:
  canonical inclusion $W_q(X) \to W_p(X)$ and $w_p(\mu, \nu) \le w_q(\mu, \nu)$ for $1 \le p \le q$.
- `MetricObservable`, `MetricObservable.comp`,
  `MetricObservable.isCompact_setOf_abs_apply_le`,
  `MetricObservable.isCompact_setOf_apply_eq`, `MetricObservable.not_isCompact_univ`:
  carrier $\Lambda(X)$ endowed with uniform convergence on compacts and Arzelà–Ascoli slices.
- `distObservable`, `distObservable_injective`, `continuous_distObservable`,
  `isometry_distObservable`, `iSup_abs_distObservable_sub`, `sSup_range_abs_distObservable_sub`:
  distance-to-anchor observables $f_a(x) = d(x, a)$ and isometric/topological embedding of $X$.
- `anchorWedgeObservable`, `anchorSupObservable`, `weightedVoronoiCell`,
  `weightedVoronoiCell_eq_setOf_le`, `iUnion_weightedVoronoiCell`:
  weighted anchor observables $f_a^\alpha$, $g_a^\alpha$, and weighted Voronoi decomposition.
- `observableSubspace`, `observableSubspaceTop`, `observableSubspaceENat`,
  `supObservableSubspace`, `supObservableSubspaceTop`, `supObservableSubspaceENat`,
  `gridObservableSubspace`: nested subspaces $\Lambda_n(X)$, $\Lambda_\infty(X)$,
  $\hat{\Lambda}_n(X)$, and $\Lambda_n(X, A)$.

## Source correspondence

- `\label{S:lip}`, `\label{D:wass}` (`arXiv:2605.09916`, Section 2):
  `wassersteinSpaceOfLE`, `edist_wassersteinSpaceOfLE_le`, `dist_wassersteinSpaceOfLE_le`.
- `\label{E:dist}` (`arXiv:2605.09916`, Section 2): `MetricObservable`, `distObservable`,
  `distObservable_injective`, `continuous_distObservable`, `isometry_distObservable`,
  `iSup_abs_distObservable_sub`, `sSup_range_abs_distObservable_sub`,
  `MetricObservable.isCompact_setOf_abs_apply_le`, `MetricObservable.not_isCompact_univ`.
- `\label{S:injective}`, `\label{L:min}`, `\label{E:mmin}`, `\label{E:nchain}`,
  `\label{E:samerad}`, `\label{R:alt}` (`arXiv:2605.09916`, Section 2.2):
  `MetricObservable.instDistribLattice`, `MetricObservable.instMulActionUnitInterval`,
  `anchorWedgeObservable`, `anchorSupObservable`, `weightedVoronoiCell`,
  `observableSubspace`, `observableSubspaceTop`, `observableSubspaceENat`,
  `supObservableSubspace`, `supObservableSubspaceTop`, `supObservableSubspaceENat`.
- Section 5 (`arXiv:2605.09916`): `gridObservableSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology UniformConvergence Uniformity unitInterval

section ExponentMonotonicity

variable {X : Type*} [MeasurableSpace X] {p q : ℝ≥0∞}

/-- On a finite measure space, finite $q$-moment implies finite $p$-moment whenever $p \le q$. -/
theorem hasFiniteMoment_mono_exponent [EDist X] {ν : Measure X} [IsFiniteMeasure ν]
    (h : TauCeti.HasFiniteMoment q ν) (hpq : p ≤ q) : TauCeti.HasFiniteMoment p ν := by
  obtain ⟨x, hx⟩ := TauCeti.hasFiniteMoment_def.mp h
  exact TauCeti.hasFiniteMoment_def.mpr ⟨x, hx.mono_exponent hpq⟩

variable [PseudoEMetricSpace X]

/-- Canonical inclusion $W_q(X) \to W_p(X)$ for $p \le q$, preserving `toProbabilityMeasure`. -/
noncomputable def wassersteinSpaceOfLE (hpq : p ≤ q) (μ : TauCeti.WassersteinSpace q X) :
    TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (μ : ProbabilityMeasure X)
    (hasFiniteMoment_mono_exponent (TauCeti.WassersteinSpace.hasFiniteMoment μ) hpq)

theorem wassersteinSpaceOfLE_def (hpq : p ≤ q) (μ : TauCeti.WassersteinSpace q X) :
    wassersteinSpaceOfLE hpq μ = TauCeti.WassersteinSpace.mk (μ : ProbabilityMeasure X)
      (hasFiniteMoment_mono_exponent (TauCeti.WassersteinSpace.hasFiniteMoment μ) hpq) := rfl

@[simp, grind =] theorem coe_wassersteinSpaceOfLE (hpq : p ≤ q)
    (μ : TauCeti.WassersteinSpace q X) :
    (wassersteinSpaceOfLE hpq μ : ProbabilityMeasure X) = (μ : ProbabilityMeasure X) :=
  TauCeti.WassersteinSpace.coe_mk _ _

@[simp] theorem wassersteinSpaceOfLE_refl (μ : TauCeti.WassersteinSpace p X) :
    wassersteinSpaceOfLE le_rfl μ = μ :=
  TauCeti.WassersteinSpace.ext (coe_wassersteinSpaceOfLE le_rfl μ)

@[simp] theorem wassersteinSpaceOfLE_trans {r : ℝ≥0∞} (hpq : p ≤ q) (hqr : q ≤ r)
    (μ : TauCeti.WassersteinSpace r X) :
    wassersteinSpaceOfLE hpq (wassersteinSpaceOfLE hqr μ) =
      wassersteinSpaceOfLE (hpq.trans hqr) μ :=
  TauCeti.WassersteinSpace.ext (by simp)

/-- The exponent-inclusion map $W_q(X) \to W_p(X)$ is injective. -/
theorem wassersteinSpaceOfLE_injective (hpq : p ≤ q) :
    Injective (wassersteinSpaceOfLE hpq :
      TauCeti.WassersteinSpace q X → TauCeti.WassersteinSpace p X) :=
  fun μ ν h ↦ TauCeti.WassersteinSpace.ext
    (by rw [← coe_wassersteinSpaceOfLE hpq μ, ← coe_wassersteinSpaceOfLE hpq ν, h])

end ExponentMonotonicity

section MetricMono

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  [BorelSpace X] [SecondCountableTopology X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Extended Wasserstein distance is monotone in the exponent along `wassersteinSpaceOfLE`. -/
theorem edist_wassersteinSpaceOfLE_le (hpq : p ≤ q) (μ ν : TauCeti.WassersteinSpace q X) :
    edist (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν) ≤ edist μ ν := by
  simp only [TauCeti.WassersteinSpace.edist_def, coe_wassersteinSpaceOfLE]
  exact TauCeti.wassersteinEDist_mono_exponent hpq ((μ : ProbabilityMeasure X) : Measure X)
    ((ν : ProbabilityMeasure X) : Measure X)

/-- Real-valued Wasserstein distance satisfies $w_p(\mu, \nu) \le w_q(\mu, \nu)$ for
$1 \le p \le q$. -/
theorem dist_wassersteinSpaceOfLE_le (hpq : p ≤ q) (μ ν : TauCeti.WassersteinSpace q X) :
    dist (wassersteinSpaceOfLE hpq μ) (wassersteinSpaceOfLE hpq ν) ≤ dist μ ν := by
  rw [dist_edist, dist_edist]
  have hfin : edist μ ν ≠ ∞ :=
    TauCeti.WassersteinSpace.edist_def μ ν ▸
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  exact ENNReal.toReal_mono hfin (edist_wassersteinSpaceOfLE_le hpq μ ν)

end MetricMono

/-! ### Metric observables $\Lambda(X)$ -/

/-- The space $\Lambda(X)$ of metric observables on a pseudometric space $X$, defined as the type
of $1$-Lipschitz functions $X \to \mathbb{R}$. -/
def MetricObservable (X : Type*) [PseudoMetricSpace X] : Type _ :=
  {f : C(X, ℝ) // LipschitzWith 1 f}

namespace MetricObservable

section Basic

variable {X : Type*} [PseudoMetricSpace X]

/-- Constructs a metric observable from a bundled continuous map and a $1$-Lipschitz proof. -/
def mk (f : C(X, ℝ)) (hf : LipschitzWith 1 f) : MetricObservable X := ⟨f, hf⟩

/-- Constructs a metric observable from a raw function $f \colon X \to \mathbb{R}$ and a
$1$-Lipschitz proof. -/
def ofFun (f : X → ℝ) (hf : LipschitzWith 1 f) : MetricObservable X := ⟨⟨f, hf.continuous⟩, hf⟩

/-- Underlying bundled continuous map of a metric observable. -/
def toContinuousMap (f : MetricObservable X) : C(X, ℝ) := f.1

/-- `FunLike` instance identifying a metric observable with its map $X \to \mathbb{R}$. -/
instance instFunLike : FunLike (MetricObservable X) X ℝ where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Every metric observable is a continuous map $X \to \mathbb{R}$. -/
instance instContinuousMapClass : ContinuousMapClass (MetricObservable X) X ℝ where
  map_continuous f := f.1.continuous

@[simp, grind =] theorem toContinuousMap_eq_coe (f : MetricObservable X) :
    f.toContinuousMap = (f : C(X, ℝ)) := rfl
@[simp, grind =] theorem coe_toContinuousMap (f : MetricObservable X) :
    (f.toContinuousMap : X → ℝ) = f := rfl
@[simp, grind =] theorem mk_apply (f : C(X, ℝ)) (hf : LipschitzWith 1 f) (x : X) :
    mk f hf x = f x := rfl
@[simp, grind =] theorem ofFun_apply (f : X → ℝ) (hf : LipschitzWith 1 f) (x : X) :
    ofFun f hf x = f x := rfl
@[simp] theorem coe_mk (f : C(X, ℝ)) (hf : LipschitzWith 1 f) : (mk f hf : C(X, ℝ)) = f := rfl
@[simp] theorem coe_ofFun (f : X → ℝ) (hf : LipschitzWith 1 f) :
    ((ofFun f hf : MetricObservable X) : X → ℝ) = f := rfl

/-- Two metric observables are equal when they agree pointwise on $X$. -/
@[ext] theorem ext {f g : MetricObservable X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The coercion from `MetricObservable X` to `C(X, ℝ)` is injective. -/
theorem toContinuousMap_injective : Injective (fun f : MetricObservable X ↦ (f : C(X, ℝ))) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Every metric observable is $1$-Lipschitz. -/
theorem lipschitz (f : MetricObservable X) : LipschitzWith 1 f := f.2

/-- Every metric observable is continuous. -/
protected theorem continuous (f : MetricObservable X) : Continuous f := map_continuous f

/-- Pointwise non-expansiveness $|f(x) - f(y)| \le d(x, y)$ of a metric observable. -/
theorem abs_sub_le_dist (f : MetricObservable X) (x y : X) : |f x - f y| ≤ dist x y := by
  simpa [Real.dist_eq] using f.lipschitz.dist_le_mul x y

/-- Pointwise distance bound `dist (f x) (f y) ≤ dist x y` for a metric observable. -/
theorem dist_apply_le_dist (f : MetricObservable X) (x y : X) : dist (f x) (f y) ≤ dist x y := by
  simpa using f.lipschitz.dist_le_mul x y

/-- Pointwise extended-distance bound `edist (f x) (f y) ≤ edist x y` for a metric observable. -/
theorem edist_apply_le_edist (f : MetricObservable X) (x y : X) :
    edist (f x) (f y) ≤ edist x y := by simpa using f.lipschitz.edist_le_mul x y

/-- Composition of $g \in \Lambda(\mathbb{R})$ with $f \in \Lambda(X)$ belongs to
$\Lambda(X)$. -/
def comp (g : MetricObservable ℝ) (f : MetricObservable X) : MetricObservable X :=
  ofFun (g ∘ f) (by simpa using g.lipschitz.comp f.lipschitz)

theorem comp_def (g : MetricObservable ℝ) (f : MetricObservable X) :
    comp g f = ofFun (g ∘ f) (by simpa using g.lipschitz.comp f.lipschitz) := rfl

@[simp, grind =] theorem comp_apply (g : MetricObservable ℝ) (f : MetricObservable X) (x : X) :
    comp g f x = g (f x) := rfl

/-- Constant real function as a metric observable. -/
def const (c : ℝ) : MetricObservable X :=
  ofFun (fun _ ↦ c) ((LipschitzWith.const c).weaken zero_le_one)

theorem const_def (c : ℝ) :
    const (X := X) c = ofFun (fun _ ↦ c) ((LipschitzWith.const c).weaken zero_le_one) := rfl
@[simp, grind =] theorem const_apply (c : ℝ) (x : X) : const c x = c := rfl

/-- `MetricObservable X` has a constant zero observable. -/
instance instZero : Zero (MetricObservable X) := ⟨const 0⟩
@[simp, grind =] theorem zero_apply (x : X) : (0 : MetricObservable X) x = 0 := rfl

/-- `MetricObservable X` is inhabited. -/
instance instInhabited : Inhabited (MetricObservable X) := ⟨0⟩

/-- Every metric observable is Borel measurable on an `OpensMeasurableSpace`. -/
protected theorem measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : MetricObservable X) : Measurable f := f.continuous.measurable

/-- Every metric observable is a.e. strongly measurable on an `OpensMeasurableSpace`. -/
protected theorem aestronglyMeasurable [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : MetricObservable X) (μ : Measure X) : AEStronglyMeasurable f μ :=
  f.continuous.aestronglyMeasurable

/-- The compact-open topology (uniform convergence on compact sets) on `MetricObservable X`. -/
instance instTopologicalSpace : TopologicalSpace (MetricObservable X) :=
  inferInstanceAs (TopologicalSpace {f : C(X, ℝ) // LipschitzWith 1 f})

/-- The compact-convergence uniform structure on `MetricObservable X`, induced from `C(X, ℝ)`. -/
instance instUniformSpace : UniformSpace (MetricObservable X) :=
  inferInstanceAs (UniformSpace {f : C(X, ℝ) // LipschitzWith 1 f})

/-- `MetricObservable X` is a Hausdorff topological space. -/
instance instT2Space : T2Space (MetricObservable X) :=
  inferInstanceAs (T2Space {f : C(X, ℝ) // LipschitzWith 1 f})

/-- The coercion `MetricObservable X → C(X, ℝ)` is a topological inducing map. -/
theorem isInducing_toContinuousMap :
    Topology.IsInducing (fun f : MetricObservable X ↦ (f : C(X, ℝ))) :=
  ⟨rfl⟩

/-- The coercion `MetricObservable X → C(X, ℝ)` is continuous. -/
theorem continuous_toContinuousMap : Continuous (fun f : MetricObservable X ↦ (f : C(X, ℝ))) :=
  (isInducing_toContinuousMap (X := X)).continuous

/-- Point evaluation `f ↦ f x` on `MetricObservable X` is continuous. -/
instance instContinuousEvalConst : ContinuousEvalConst (MetricObservable X) X ℝ where
  continuous_eval_const x :=
    (ContinuousEvalConst.continuous_eval_const (F := C(X, ℝ)) x).comp
      (continuous_toContinuousMap (X := X))

/-- The canonical inclusion `MetricObservable X → C(X, ℝ)` is a closed embedding. -/
theorem isClosedEmbedding_toContinuousMap :
    Topology.IsClosedEmbedding (fun f : MetricObservable X ↦ (f : C(X, ℝ))) := by
  change Topology.IsClosedEmbedding (Subtype.val : {f : C(X, ℝ) // LipschitzWith 1 f} → C(X, ℝ))
  refine ⟨@Topology.IsEmbedding.subtypeVal C(X, ℝ) _ _, ?_⟩
  rw [Subtype.range_coe_subtype]
  have heq : {g : C(X, ℝ) | LipschitzWith 1 (g : X → ℝ)} =
      ⋂ (x : X) (y : X), {g : C(X, ℝ) | dist (g x) (g y) ≤ dist x y} := by
    ext g; simp [lipschitzWith_iff_dist_le_mul]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const

/-- Convergence in `MetricObservable X` is equivalent to uniform convergence on compacts. -/
theorem tendsto_iff_forall_compact_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → MetricObservable X} {f : MetricObservable X} :
    Tendsto F l (𝓝 f) ↔ ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun i x ↦ F i x) f l K := by
  rw [(isInducing_toContinuousMap (X := X)).tendsto_nhds_iff]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

/-- **Arzelà–Ascoli compactness for bounded-anchor observables**: for $x_0 \in X$ and
$M \in \mathbb{R}$, $\{f \in \Lambda(X) \mid |f(x_0)| \le M\}$ is compact in
`MetricObservable X`. -/
theorem isCompact_setOf_abs_apply_le (x₀ : X) (M : ℝ) :
    IsCompact {f : MetricObservable X | |f x₀| ≤ M} := by
  set S : Set (MetricObservable X) := {f | |f x₀| ≤ M}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_abs.comp (continuous_eval_const x₀)) continuous_const
  let φ : S → C(X, ℝ) := fun f ↦ (f.1 : C(X, ℝ))
  have hequi : Equicontinuous (fun f : S ↦ ⇑(φ f)) :=
    (LipschitzWith.uniformEquicontinuous (fun f : S ↦ (f.1 : X → ℝ)) 1
      fun f ↦ f.1.lipschitz).equicontinuous
  have hpt : ∀ x : X, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ f : S, φ f x ∈ Q := fun x ↦ by
    refine ⟨Icc (-(dist x x₀ + |M|)) (dist x x₀ + |M|), isCompact_Icc, fun f ↦ ?_⟩
    have hfM : |f.1 x₀| ≤ |M| := f.2.trans (le_abs_self M)
    have hfx : |f.1 x| ≤ dist x x₀ + |M| := by
      linarith [abs_sub_abs_le_abs_sub (f.1 x) (f.1 x₀), f.1.abs_sub_le_dist x x₀]
    exact abs_le.mp hfx
  have hcomp_img := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt
  have hrng : range φ = (fun f : MetricObservable X ↦ (f : C(X, ℝ))) '' S := by ext g; simp [φ]
  have himg_closed : IsClosed (range φ) := hrng ▸
    (isClosedEmbedding_toContinuousMap (X := X)).isClosed_iff_image_isClosed.mp hS_closed
  exact (isInducing_toContinuousMap (X := X)).isCompact_iff.mpr
    (hrng ▸ hcomp_img.of_isClosed_subset himg_closed subset_closure)

/-- **Arzelà–Ascoli compactness for pinned observables**: $\{f \in \Lambda(X) \mid f(x_0) = c\}$
is compact in `MetricObservable X`. -/
theorem isCompact_setOf_apply_eq (x₀ : X) (c : ℝ) :
    IsCompact {f : MetricObservable X | f x₀ = c} :=
  (isCompact_setOf_abs_apply_le x₀ |c|).of_isClosed_subset
    (isClosed_eq (continuous_eval_const x₀) continuous_const)
    fun _ hf ↦ by simp only [mem_ofPred_eq] at hf ⊢; rw [hf]

/-- On any nonempty pseudometric space $X$, `Set.univ : Set (MetricObservable X)` is not compact
because it contains all constant functions $c \in \mathbb{R}$. -/
theorem not_isCompact_univ [Nonempty X] : ¬ IsCompact (univ : Set (MetricObservable X)) := by
  intro hc
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have himg : (fun f : MetricObservable X ↦ f x₀) '' univ = (univ : Set ℝ) :=
    Set.ext fun c ↦ ⟨fun _ ↦ mem_univ c, fun _ ↦ ⟨const c, mem_univ _, rfl⟩⟩
  obtain ⟨R, hR⟩ := (himg ▸ hc.image (continuous_eval_const x₀)).isBounded.subset_closedBall (0 : ℝ)
  have hmem := hR (mem_univ (max R 0 + 1))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (by linarith [le_max_right R 0])] at hmem
  linarith [le_max_left R 0]

end Basic

section CompactDomain

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact space $X$, `MetricObservable X` carries the supremum metric induced from
`C(X, ℝ)`, inducing the topology of uniform convergence on compact sets. -/
noncomputable instance instMetricSpace : MetricSpace (MetricObservable X) :=
  inferInstanceAs (MetricSpace {f : C(X, ℝ) // LipschitzWith 1 f})

@[simp] theorem dist_coe (f g : MetricObservable X) :
    dist (f : C(X, ℝ)) (g : C(X, ℝ)) = dist f g := rfl
@[simp] theorem edist_coe (f g : MetricObservable X) :
    edist (f : C(X, ℝ)) (g : C(X, ℝ)) = edist f g := rfl

/-- On a compact space $X$, the metric on `MetricObservable X` is the supremum norm distance
$\|f - g\|_\infty$ in `C(X, ℝ)`. -/
theorem dist_eq_norm (f g : MetricObservable X) :
    dist f g = ‖(f : C(X, ℝ)) - (g : C(X, ℝ))‖ := by rw [← dist_coe, dist_eq_norm_sub]

/-- On a compact space $X$, `dist f g ≤ C` ($C \ge 0$) holds iff $|f(x) - g(x)| \le C$ for all
$x \in X$. -/
theorem dist_le {f g : MetricObservable X} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x : X, |f x - g x| ≤ C := by
  rw [← dist_coe, ContinuousMap.dist_le hC]; simp [Real.dist_eq]

/-- Pointwise differences $|f(x) - g(x)|$ are bounded by `dist f g` on a compact space $X$. -/
theorem abs_sub_le_dist_of_compact (f g : MetricObservable X) (x : X) :
    |f x - g x| ≤ dist f g := by
  simpa [Real.dist_eq] using
    ContinuousMap.dist_apply_le_dist x (f := (f : C(X, ℝ))) (g := (g : C(X, ℝ)))

/-- Pointwise extended distances `edist (f x) (g x)` are bounded by `edist f g` on compact $X$. -/
theorem edist_apply_le_edist_of_compact (f g : MetricObservable X) (x : X) :
    edist (f x) (g x) ≤ edist f g := by
  rw [← edist_coe, ContinuousMap.edist_eq_iSup]
  exact le_iSup (fun y : X ↦ edist ((f : C(X, ℝ)) y) ((g : C(X, ℝ)) y)) x

end CompactDomain

section LatticeAndSMul

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise partial order on `MetricObservable X`. -/
instance instPartialOrder : PartialOrder (MetricObservable X) :=
  PartialOrder.lift (DFunLike.coe : MetricObservable X → X → ℝ) DFunLike.coe_injective
@[simp, grind =] theorem le_iff {f g : MetricObservable X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- Pointwise maximum $f \vee g$ of two metric observables is $1$-Lipschitz. -/
instance instSup : Max (MetricObservable X) where
  max f g := ofFun (fun x ↦ max (f x) (g x))
    (by simpa using LipschitzWith.max f.lipschitz g.lipschitz)

/-- Pointwise minimum $f \wedge g$ of two metric observables is $1$-Lipschitz. -/
instance instInf : Min (MetricObservable X) where
  min f g := ofFun (fun x ↦ min (f x) (g x))
    (by simpa using LipschitzWith.min f.lipschitz g.lipschitz)

@[simp, grind =] theorem sup_apply (f g : MetricObservable X) (x : X) :
    (f ⊔ g) x = max (f x) (g x) := rfl
@[simp, grind =] theorem inf_apply (f g : MetricObservable X) (x : X) :
    (f ⊓ g) x = min (f x) (g x) := rfl

/-- `MetricObservable X` forms a distributive lattice under pointwise `max` and `min`. -/
instance instDistribLattice : DistribLattice (MetricObservable X) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem finset_inf'_apply {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → MetricObservable X) (x : X) :
    s.inf' hs f x = s.inf' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hne ih => rw [Finset.inf'_cons hne, Finset.inf'_cons hne, inf_apply, ih]

@[simp, grind =] theorem finset_sup'_apply {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → MetricObservable X) (x : X) :
    s.sup' hs f x = s.sup' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hne ih => rw [Finset.sup'_cons hne, Finset.sup'_cons hne, sup_apply, ih]

/-- Pointwise scaling of a metric observable by $\alpha \in [0, 1]$ preserves the $1$-Lipschitz
condition. -/
instance instSMulUnitInterval : SMul unitInterval (MetricObservable X) where
  smul α f := ofFun (fun x ↦ (α : ℝ) * f x) <|
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (unitInterval.nonneg α),
        NNReal.coe_one, one_mul]
      exact (mul_le_mul_of_nonneg_left (f.abs_sub_le_dist x y) (unitInterval.nonneg α)).trans
        (mul_le_of_le_one_left dist_nonneg (unitInterval.le_one α))

@[simp, grind =] theorem smul_apply (α : unitInterval) (f : MetricObservable X) (x : X) :
    (α • f) x = (α : ℝ) * f x := rfl

/-- Multiplicative monoid action of `unitInterval` on `MetricObservable X`. -/
instance instMulActionUnitInterval : MulAction unitInterval (MetricObservable X) where
  one_smul f := ext fun x ↦ by simp
  mul_smul α β f := ext fun x ↦ by simp [mul_assoc]

end LatticeAndSMul
end MetricObservable

/-! ### Distance-to-anchor observables $f_a(x) = d(x, a)$ -/

section DistObservable

variable {X : Type*} [PseudoMetricSpace X]

/-- The distance-to-$a$ observable $f_a \in \Lambda(X)$ defined by $f_a(x) = d(x, a)$. -/
def distObservable (a : X) : MetricObservable X :=
  MetricObservable.ofFun (fun x ↦ dist x a) <|
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using abs_dist_sub_le x y a

theorem distObservable_def (a : X) :
    distObservable a = MetricObservable.ofFun (fun x ↦ dist x a)
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq] using abs_dist_sub_le x y a) := rfl
@[simp, grind =] theorem distObservable_apply (a x : X) : distObservable a x = dist x a := rfl

/-- For any anchors $a, b \in X$ and point $x \in X$, $|f_a(x) - f_b(x)| \le d(a, b)$. -/
theorem abs_distObservable_sub_le (a b x : X) :
    |distObservable a x - distObservable b x| ≤ dist a b := by
  rw [distObservable_apply, distObservable_apply, dist_comm x a, dist_comm x b]
  exact abs_dist_sub_le a b x

/-- The range $\{|f_a(x) - f_b(x)| \mid x \in X\}$ is bounded above by $d(a, b)$. -/
theorem bddAbove_range_abs_distObservable_sub (a b : X) :
    BddAbove (range fun x : X ↦ |distObservable a x - distObservable b x|) :=
  ⟨dist a b, by rintro _ ⟨x, rfl⟩; exact abs_distObservable_sub_le a b x⟩

/-- **Supremum identity for distance observables** (`⨆` form):
$\sup_{x \in X} |f_a(x) - f_b(x)| = d(a, b)$. -/
theorem iSup_abs_distObservable_sub (a b : X) :
    (⨆ x : X, |distObservable a x - distObservable b x|) = dist a b := by
  have : Nonempty X := ⟨a⟩
  refine le_antisymm (ciSup_le (abs_distObservable_sub_le a b)) ?_
  exact (by simp [dist_comm] : dist a b = |distObservable a b - distObservable b b|).trans_le
    (le_ciSup (bddAbove_range_abs_distObservable_sub a b) b)

/-- **Supremum identity for distance observables** (`sSup` form). -/
theorem sSup_range_abs_distObservable_sub (a b : X) :
    sSup (range fun x : X ↦ |distObservable a x - distObservable b x|) = dist a b := by
  rw [← iSup, iSup_abs_distObservable_sub]

/-- The anchor inclusion $\imath_X \colon X \to \Lambda(X)$, $a \mapsto f_a$, is continuous. -/
theorem continuous_distObservable : Continuous (distObservable : X → MetricObservable X) := by
  refine continuous_iff_continuousAt.mpr fun a₀ ↦ ?_
  rw [ContinuousAt, MetricObservable.tendsto_iff_forall_compact_tendstoUniformlyOn]
  intro K _
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds a₀ hε] with a ha x _
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_distObservable_sub_le a a₀ x).trans_lt (Metric.mem_ball.mp ha)

/-- On a compact space $X$, $a \mapsto f_a$ is an isometry into $(\Lambda(X), \|\cdot\|_\infty)$. -/
theorem isometry_distObservable [CompactSpace X] :
    Isometry (distObservable : X → MetricObservable X) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  have : Nonempty X := ⟨a⟩
  rw [← MetricObservable.dist_coe, ContinuousMap.dist_eq_iSup]
  simpa only [Real.dist_eq, ContinuousMap.coe_ofClass] using iSup_abs_distObservable_sub a b

@[simp, grind =] theorem distObservable_preimage_Iio (a : X) (r : ℝ) :
    distObservable a ⁻¹' Iio r = Metric.ball a r := by ext x; simp [Metric.mem_ball]
@[simp, grind =] theorem distObservable_preimage_Ico_zero (a : X) (r : ℝ) :
    distObservable a ⁻¹' Ico 0 r = Metric.ball a r := by ext x; simp [Metric.mem_ball, dist_nonneg]

end DistObservable

section DistObservableMetric

variable {X : Type*} [MetricSpace X]

/-- On a metric space $X$, $\imath_X \colon X \hookrightarrow \Lambda(X)$, $a \mapsto f_a$, is
injective. -/
theorem distObservable_injective : Injective (distObservable : X → MetricObservable X) := by
  intro a b hab
  exact eq_of_dist_eq_zero (by rw [← iSup_abs_distObservable_sub a b, hab]; simp)
@[simp] theorem distObservable_inj {a b : X} : distObservable a = distObservable b ↔ a = b :=
  distObservable_injective.eq_iff

end DistObservableMetric

/-! ### Weighted anchor-wedge observables, Voronoi cells, and subspaces $\Lambda_n(X)$ -/

section Subspaces

variable {X : Type*} [PseudoMetricSpace X]

/-- Weighted anchor-wedge observable
$f_a^\alpha = \alpha_0 f_{a_0} \wedge \cdots \wedge \alpha_n f_{a_n} \in \Lambda(X)$. -/
def anchorWedgeObservable {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X) :
    MetricObservable X :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ α i • distObservable (a i)

theorem anchorWedgeObservable_def {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X) :
    anchorWedgeObservable α a =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ α i • distObservable (a i) := rfl

@[simp, grind =] theorem anchorWedgeObservable_apply {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (x : X) : anchorWedgeObservable α a x =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ (α i : ℝ) * dist x (a i) := by
  simp [anchorWedgeObservable]

theorem anchorWedgeObservable_le {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X)
    (i : Fin (n + 1)) (x : X) : anchorWedgeObservable α a x ≤ (α i : ℝ) * dist x (a i) := by
  rw [anchorWedgeObservable_apply]
  exact Finset.inf'_le (fun j ↦ (α j : ℝ) * dist x (a j)) (Finset.mem_univ i)

theorem anchorWedgeObservable_nonneg {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (x : X) : 0 ≤ anchorWedgeObservable α a x := by
  rw [anchorWedgeObservable_apply, Finset.le_inf'_iff]
  exact fun i _ ↦ mul_nonneg (unitInterval.nonneg (α i)) dist_nonneg

theorem anchorWedgeObservable_apply_anchor_eq_zero {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (i : Fin (n + 1)) : anchorWedgeObservable α a (a i) = 0 :=
  le_antisymm (by simpa using anchorWedgeObservable_le α a i (a i))
    (anchorWedgeObservable_nonneg α a (a i))

@[simp] theorem smul_anchorWedgeObservable (β : unitInterval) {n : ℕ}
    (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X) :
    β • anchorWedgeObservable α a = anchorWedgeObservable (fun i ↦ β * α i) a := by
  ext x
  simp only [MetricObservable.smul_apply, anchorWedgeObservable_apply, Set.Icc.coe_mul, mul_assoc]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ (α j : ℝ) * dist x (a j))
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    exact fun j _ ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j))
      (unitInterval.nonneg β)
  · rw [hi]
    exact Finset.inf'_le (fun j : Fin (n + 1) ↦ (β : ℝ) * ((α j : ℝ) * dist x (a j)))
      (Finset.mem_univ i)

theorem anchorWedgeObservable_lt_iff {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (x : X) (r : ℝ) :
    anchorWedgeObservable α a x < r ↔ ∃ i : Fin (n + 1), (α i : ℝ) * dist x (a i) < r := by
  simp [anchorWedgeObservable_apply, Finset.inf'_lt_iff]

/-- **Equal-radius open-ball union recovery**:
$(f_a^{(1, \ldots, 1)})^{-1}((-\infty, r)) = \bigcup_{i=0}^n B(a_i, r)$. -/
theorem anchorWedgeObservable_ones_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X) (r : ℝ) :
    anchorWedgeObservable (fun _ ↦ 1) a ⁻¹' Iio r = ⋃ i : Fin (n + 1), Metric.ball (a i) r := by
  ext x; simp [Metric.mem_ball]

/-- Dual weighted anchor-supremum observable
$g_a^\alpha = \alpha_0 f_{a_0} \vee \cdots \vee \alpha_n f_{a_n} \in \Lambda(X)$. -/
def anchorSupObservable {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X) :
    MetricObservable X :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i • distObservable (a i)

theorem anchorSupObservable_def {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X) :
    anchorSupObservable α a =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ α i • distObservable (a i) := rfl

@[simp, grind =] theorem anchorSupObservable_apply {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (x : X) : anchorSupObservable α a x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (α i : ℝ) * dist x (a i) := by
  simp [anchorSupObservable]

theorem anchorSupObservable_lt_iff {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (x : X) (r : ℝ) :
    anchorSupObservable α a x < r ↔ ∀ i : Fin (n + 1), (α i : ℝ) * dist x (a i) < r := by
  simp [anchorSupObservable_apply, Finset.sup'_lt_iff]

/-- **Equal-radius open-ball intersection recovery**:
$(g_a^{(1, \ldots, 1)})^{-1}((-\infty, r)) = \bigcap_{i=0}^n B(a_i, r)$. -/
theorem anchorSupObservable_ones_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X) (r : ℝ) :
    anchorSupObservable (fun _ ↦ 1) a ⁻¹' Iio r = ⋂ i : Fin (n + 1), Metric.ball (a i) r := by
  ext x; simp [Metric.mem_ball]

/-- **Unequal-radius open-ball intersection recovery**: if $0 < r_0 \le r_i$ for all $i$, then with
$\alpha_i = r_0 / r_i$, $(g_a^\alpha)^{-1}((-\infty, r_0)) = \bigcap_{i=0}^n B(a_i, r_i)$. -/
theorem anchorSupObservable_div_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hle : ∀ i, r 0 ≤ r i) :
    anchorSupObservable (fun i ↦ ⟨r 0 / r i, div_nonneg hr0.le (hr0.trans_le (hle i)).le,
      div_le_one_of_le₀ (hle i) (hr0.trans_le (hle i)).le⟩) a ⁻¹' Iio (r 0) =
      ⋂ i : Fin (n + 1), Metric.ball (a i) (r i) := by
  ext x
  simp only [mem_preimage, mem_Iio, anchorSupObservable_lt_iff, mem_iInter, Metric.mem_ball]
  refine forall_congr' fun i ↦ ?_
  have hri : 0 < r i := hr0.trans_le (hle i)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hri, mul_lt_mul_iff_right₀ hr0]

/-- The $i$-th weighted Voronoi cell
$V_i = \{x \in X \mid \alpha_i f_{a_i}(x) = f_a^\alpha(x)\}$. -/
def weightedVoronoiCell {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X)
    (i : Fin (n + 1)) : Set X :=
  {x : X | (α i : ℝ) * dist x (a i) = anchorWedgeObservable α a x}

theorem weightedVoronoiCell_def {n : ℕ} (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X)
    (i : Fin (n + 1)) :
    weightedVoronoiCell α a i =
      {x : X | (α i : ℝ) * dist x (a i) = anchorWedgeObservable α a x} := rfl
@[simp, grind =] theorem mem_weightedVoronoiCell_iff {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (i : Fin (n + 1)) (x : X) :
    x ∈ weightedVoronoiCell α a i ↔ (α i : ℝ) * dist x (a i) = anchorWedgeObservable α a x :=
  Iff.rfl

/-- **Pairwise weighted-distance characterization of Voronoi cells**:
$V_i = \{x \in X \mid \forall j \ne i,\, \alpha_i d(x, a_i) \le \alpha_j d(x, a_j)\}$. -/
theorem weightedVoronoiCell_eq_setOf_le {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) (i : Fin (n + 1)) :
    weightedVoronoiCell α a i =
      {x : X | ∀ j : Fin (n + 1), j ≠ i → (α i : ℝ) * dist x (a i) ≤ (α j : ℝ) * dist x (a j)} := by
  ext x
  simp only [mem_weightedVoronoiCell_iff, mem_ofPred_eq]
  refine ⟨fun h j _ ↦ h ▸ anchorWedgeObservable_le α a j x, fun h ↦ ?_⟩
  refine le_antisymm ?_ (anchorWedgeObservable_le α a i x)
  rw [anchorWedgeObservable_apply, Finset.le_inf'_iff]
  intro j _
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact h j hji

/-- The weighted Voronoi cells cover $X$: $\bigcup_{i=0}^n V_i = X$. -/
theorem iUnion_weightedVoronoiCell {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) : (⋃ i : Fin (n + 1), weightedVoronoiCell α a i) = univ := by
  ext x
  simp only [mem_iUnion, mem_weightedVoronoiCell_iff, mem_univ, iff_true]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ (α j : ℝ) * dist x (a j))
  exact ⟨i, hi.symm.trans (anchorWedgeObservable_apply α a x).symm⟩

/-- The subspace $\Lambda_n(X) \subseteq \Lambda(X)$ of weighted anchor-wedge observables on at
most $n + 1$ anchor points. -/
def observableSubspace (n : ℕ) : Set (MetricObservable X) :=
  {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X), anchorWedgeObservable α a = f}

theorem observableSubspace_def (n : ℕ) :
    observableSubspace (X := X) n =
      {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X),
        anchorWedgeObservable α a = f} := rfl
@[simp, grind =] theorem mem_observableSubspace_iff {n : ℕ} {f : MetricObservable X} :
    f ∈ observableSubspace n ↔
      ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X), anchorWedgeObservable α a = f :=
  Iff.rfl
theorem anchorWedgeObservable_mem_observableSubspace {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) : anchorWedgeObservable α a ∈ observableSubspace n := ⟨α, a, rfl⟩

/-- The union observable subspace $\Lambda_\infty(X) = \bigcup_{n \in \mathbb{N}} \Lambda_n(X)$. -/
def observableSubspaceTop : Set (MetricObservable X) := ⋃ n : ℕ, observableSubspace n

theorem observableSubspaceTop_def :
    observableSubspaceTop (X := X) = ⋃ n : ℕ, observableSubspace n := rfl
@[simp, grind =] theorem mem_observableSubspaceTop_iff {f : MetricObservable X} :
    f ∈ observableSubspaceTop ↔ ∃ n : ℕ, f ∈ observableSubspace n := mem_iUnion

/-- Unified extended-integer indexing $\Lambda_n(X)$ for $n \in \mathbb{N} \cup \{\infty\}$
(`ℕ∞`). -/
def observableSubspaceENat : ℕ∞ → Set (MetricObservable X)
  | (n : ℕ) => observableSubspace n
  | ⊤ => observableSubspaceTop

theorem observableSubspaceENat_def (n : ℕ∞) :
    observableSubspaceENat (X := X) n =
      match n with | (m : ℕ) => observableSubspace m | ⊤ => observableSubspaceTop := rfl
@[simp, grind =] theorem observableSubspaceENat_coe (n : ℕ) :
    observableSubspaceENat (X := X) (n : ℕ∞) = observableSubspace n := rfl
@[simp] theorem observableSubspaceENat_zero :
    observableSubspaceENat (X := X) 0 = observableSubspace 0 := rfl
@[simp] theorem observableSubspaceENat_one :
    observableSubspaceENat (X := X) 1 = observableSubspace 1 := rfl
@[simp, grind =] theorem observableSubspaceENat_top :
    observableSubspaceENat (X := X) ⊤ = observableSubspaceTop := rfl

/-- Dual subspace $\hat{\Lambda}_n(X) \subseteq \Lambda(X)$ of weighted anchor-supremum
observables on at most $n + 1$ anchor points. -/
def supObservableSubspace (n : ℕ) : Set (MetricObservable X) :=
  {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X), anchorSupObservable α a = f}

theorem supObservableSubspace_def (n : ℕ) :
    supObservableSubspace (X := X) n =
      {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X),
        anchorSupObservable α a = f} := rfl
@[simp, grind =] theorem mem_supObservableSubspace_iff {n : ℕ} {f : MetricObservable X} :
    f ∈ supObservableSubspace n ↔
      ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X), anchorSupObservable α a = f :=
  Iff.rfl
theorem anchorSupObservable_mem_supObservableSubspace {n : ℕ} (α : Fin (n + 1) → unitInterval)
    (a : Fin (n + 1) → X) : anchorSupObservable α a ∈ supObservableSubspace n := ⟨α, a, rfl⟩

/-- The union dual subspace
$\hat{\Lambda}_\infty(X) = \bigcup_{n \in \mathbb{N}} \hat{\Lambda}_n(X)$. -/
def supObservableSubspaceTop : Set (MetricObservable X) := ⋃ n : ℕ, supObservableSubspace n

theorem supObservableSubspaceTop_def :
    supObservableSubspaceTop (X := X) = ⋃ n : ℕ, supObservableSubspace n := rfl
@[simp, grind =] theorem mem_supObservableSubspaceTop_iff {f : MetricObservable X} :
    f ∈ supObservableSubspaceTop ↔ ∃ n : ℕ, f ∈ supObservableSubspace n := mem_iUnion

/-- Unified extended-integer indexing $\hat{\Lambda}_n(X)$ for $n \in \mathbb{N} \cup \{\infty\}$
(`ℕ∞`). -/
def supObservableSubspaceENat : ℕ∞ → Set (MetricObservable X)
  | (n : ℕ) => supObservableSubspace n
  | ⊤ => supObservableSubspaceTop

@[simp, grind =] theorem supObservableSubspaceENat_coe (n : ℕ) :
    supObservableSubspaceENat (X := X) (n : ℕ∞) = supObservableSubspace n := rfl
@[simp] theorem supObservableSubspaceENat_zero :
    supObservableSubspaceENat (X := X) 0 = supObservableSubspace 0 := rfl
@[simp] theorem supObservableSubspaceENat_one :
    supObservableSubspaceENat (X := X) 1 = supObservableSubspace 1 := rfl
@[simp, grind =] theorem supObservableSubspaceENat_top :
    supObservableSubspaceENat (X := X) ⊤ = supObservableSubspaceTop := rfl

/-- Grid-anchored observable subspace
$\Lambda_n(X, A) = \{f_a^\alpha \mid a \in A^{n+1},\, \alpha \in [0, 1]^{n+1}\} \subseteq
\Lambda_n(X)$. -/
def gridObservableSubspace (A : Set X) (n : ℕ) : Set (MetricObservable X) :=
  {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X),
    (∀ i, a i ∈ A) ∧ anchorWedgeObservable α a = f}

theorem gridObservableSubspace_def (A : Set X) (n : ℕ) :
    gridObservableSubspace A n =
      {f | ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X),
        (∀ i, a i ∈ A) ∧ anchorWedgeObservable α a = f} := rfl

@[simp, grind =] theorem mem_gridObservableSubspace_iff {A : Set X} {n : ℕ}
    {f : MetricObservable X} :
    f ∈ gridObservableSubspace A n ↔
      ∃ (α : Fin (n + 1) → unitInterval) (a : Fin (n + 1) → X),
        (∀ i, a i ∈ A) ∧ anchorWedgeObservable α a = f := Iff.rfl

theorem gridObservableSubspace_subset_observableSubspace (A : Set X) (n : ℕ) :
    gridObservableSubspace A n ⊆ observableSubspace n :=
  fun _ ⟨α, a, _, hf⟩ ↦ ⟨α, a, hf⟩

theorem distObservable_mem_gridObservableSubspace_zero {A : Set X} {a : X} (ha : a ∈ A) :
    distObservable a ∈ gridObservableSubspace A 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ a, fun _ ↦ ha, by ext x; simp [Finset.univ_unique]⟩

theorem gridObservableSubspace_subset_succ (A : Set X) (n : ℕ) :
    gridObservableSubspace A n ⊆ gridObservableSubspace A (n + 1) := by
  rintro _ ⟨α, a, ha, rfl⟩
  let α' : Fin (n + 2) → unitInterval := Fin.snoc α (α 0)
  let a' : Fin (n + 2) → X := Fin.snoc a (a 0)
  refine ⟨α', a',
    fun j ↦ Fin.lastCases (by simpa [a'] using ha 0) (fun i ↦ by simpa [a'] using ha i) j,
    MetricObservable.ext fun x ↦ ?_⟩
  simp only [anchorWedgeObservable_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]; intro i _
    simpa only [α', a', Fin.snoc_castSucc] using
      Finset.inf'_le (fun j : Fin (n + 2) ↦ (α' j : ℝ) * dist x (a' j))
        (Finset.mem_univ (Fin.castSucc i))
  · rw [Finset.le_inf'_iff]; intro j _
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [α', a', Fin.snoc_last] using
        Finset.inf'_le (fun i : Fin (n + 1) ↦ (α i : ℝ) * dist x (a i)) (Finset.mem_univ 0)
    · simpa only [α', a', Fin.snoc_castSucc] using
        Finset.inf'_le (fun k : Fin (n + 1) ↦ (α k : ℝ) * dist x (a k)) (Finset.mem_univ i)

theorem gridObservableSubspace_mono (A : Set X) : Monotone (gridObservableSubspace A) :=
  monotone_nat_of_le_succ (gridObservableSubspace_subset_succ A)

/-- Every distance observable $f_a$ belongs to $\Lambda_0(X)$. -/
theorem distObservable_mem_observableSubspace_zero (a : X) :
    distObservable a ∈ observableSubspace 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ a, by ext x; simp [Finset.univ_unique]⟩

/-- Inclusion $\Lambda_n(X) \subseteq \Lambda_{n+1}(X)$ obtained by repeating the first anchor. -/
theorem observableSubspace_subset_succ (n : ℕ) :
    observableSubspace (X := X) n ⊆ observableSubspace (n + 1) := by
  rintro _ ⟨α, a, rfl⟩
  let α' : Fin (n + 2) → unitInterval := Fin.snoc α (α 0)
  let a' : Fin (n + 2) → X := Fin.snoc a (a 0)
  refine ⟨α', a', MetricObservable.ext fun x ↦ ?_⟩
  simp only [anchorWedgeObservable_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]; intro i _
    simpa only [α', a', Fin.snoc_castSucc] using
      Finset.inf'_le (fun j : Fin (n + 2) ↦ (α' j : ℝ) * dist x (a' j))
        (Finset.mem_univ (Fin.castSucc i))
  · rw [Finset.le_inf'_iff]; intro j _
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa only [α', a', Fin.snoc_last] using
        Finset.inf'_le (fun i : Fin (n + 1) ↦ (α i : ℝ) * dist x (a i)) (Finset.mem_univ 0)
    · simpa only [α', a', Fin.snoc_castSucc] using
        Finset.inf'_le (fun k : Fin (n + 1) ↦ (α k : ℝ) * dist x (a k)) (Finset.mem_univ i)

/-- The sequence of observable subspaces $n \mapsto \Lambda_n(X)$ is monotone. -/
theorem observableSubspace_mono : Monotone (observableSubspace (X := X)) :=
  monotone_nat_of_le_succ observableSubspace_subset_succ
theorem observableSubspace_subset_observableSubspaceTop (n : ℕ) :
    observableSubspace (X := X) n ⊆ observableSubspaceTop := subset_iUnion observableSubspace n

/-- Because $\Lambda_0(X) \subseteq \Lambda_1(X)$,
$\Lambda_\infty(X) = \bigcup_{n \ge 1} \Lambda_n(X)$. -/
theorem observableSubspaceTop_eq_biUnion_one_le :
    observableSubspaceTop (X := X) = ⋃ n ≥ 1, observableSubspace n := by
  ext f; simp only [observableSubspaceTop_def, mem_iUnion, exists_prop]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨1, le_rfl, observableSubspace_subset_succ 0 hn⟩
  · exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn0, hn⟩

/-- The extended hierarchy $n \mapsto \Lambda_n(X)$ (`n : ℕ∞`) is monotone. -/
theorem observableSubspaceENat_mono : Monotone (observableSubspaceENat (X := X)) := by
  intro m n hmn
  cases m with
  | top => cases n with | top => exact Subset.rfl | coe k => simp at hmn
  | coe j =>
    cases n with
    | top => exact observableSubspace_subset_observableSubspaceTop j
    | coe k => exact observableSubspace_mono (ENat.natCast_le_natCast.mp hmn)

theorem observableSubspaceENat_subset_univ (n : ℕ∞) :
    observableSubspaceENat (X := X) n ⊆ univ := subset_univ _
theorem distObservable_mem_observableSubspace (n : ℕ) (a : X) :
    distObservable a ∈ observableSubspace n :=
  observableSubspace_mono (Nat.zero_le n) (distObservable_mem_observableSubspace_zero a)
theorem distObservable_mem_observableSubspaceTop (a : X) :
    distObservable a ∈ observableSubspaceTop :=
  observableSubspace_subset_observableSubspaceTop 0 (distObservable_mem_observableSubspace_zero a)
theorem distObservable_mem_observableSubspaceENat (n : ℕ∞) (a : X) :
    distObservable a ∈ observableSubspaceENat n :=
  observableSubspaceENat_mono (bot_le : (0 : ℕ∞) ≤ n) (distObservable_mem_observableSubspace_zero a)

/-- Each subspace $\Lambda_n(X)$ is closed under scalar multiplication by `unitInterval`. -/
theorem smul_mem_observableSubspace (β : unitInterval) {n : ℕ} {f : MetricObservable X}
    (hf : f ∈ observableSubspace n) : β • f ∈ observableSubspace n := by
  obtain ⟨α, a, rfl⟩ := hf; exact ⟨fun i ↦ β * α i, a, (smul_anchorWedgeObservable β α a).symm⟩
/-- $\Lambda_\infty(X)$ is closed under scalar multiplication by `unitInterval`. -/
theorem smul_mem_observableSubspaceTop (β : unitInterval) {f : MetricObservable X}
    (hf : f ∈ observableSubspaceTop) : β • f ∈ observableSubspaceTop := by
  obtain ⟨n, hn⟩ := mem_observableSubspaceTop_iff.mp hf
  exact mem_observableSubspaceTop_iff.mpr ⟨n, smul_mem_observableSubspace β hn⟩
/-- Every $\Lambda_n(X)$ (`n : ℕ∞`) is closed under scalar multiplication by `unitInterval`. -/
theorem smul_mem_observableSubspaceENat (β : unitInterval) {n : ℕ∞} {f : MetricObservable X}
    (hf : f ∈ observableSubspaceENat n) : β • f ∈ observableSubspaceENat n := by
  cases n with
  | top => exact smul_mem_observableSubspaceTop β hf
  | coe m => exact smul_mem_observableSubspace β hf

/-- **Wedge-product grading**: if $f \in \Lambda_m(X)$ and $g \in \Lambda_k(X)$, then
$f \wedge g \in \Lambda_{m + k + 1}(X)$. -/
theorem inf_mem_observableSubspace {m k : ℕ} {f g : MetricObservable X}
    (hf : f ∈ observableSubspace m) (hg : g ∈ observableSubspace k) :
    f ⊓ g ∈ observableSubspace (m + k + 1) := by
  obtain ⟨α, a, rfl⟩ := hf; obtain ⟨β, b, rfl⟩ := hg
  let e : Fin ((m + k + 1) + 1) ≃ Fin (m + 1) ⊕ Fin (k + 1) :=
    (finCongr (by omega : (m + k + 1) + 1 = (m + 1) + (k + 1))).trans finSumFinEquiv.symm
  let γ : Fin ((m + k + 1) + 1) → unitInterval := fun i ↦ Sum.elim α β (e i)
  let c : Fin ((m + k + 1) + 1) → X := fun i ↦ Sum.elim a b (e i)
  refine ⟨γ, c, MetricObservable.ext fun x ↦ ?_⟩
  simp only [MetricObservable.inf_apply, anchorWedgeObservable_apply]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [Finset.le_inf'_iff]; intro i _
    simpa only [γ, c, e.apply_symm_apply, Sum.elim_inl] using
      Finset.inf'_le (fun r : Fin ((m + k + 1) + 1) ↦ (γ r : ℝ) * dist x (c r))
        (Finset.mem_univ (e.symm (Sum.inl i)))
  · rw [Finset.le_inf'_iff]; intro j _
    simpa only [γ, c, e.apply_symm_apply, Sum.elim_inr] using
      Finset.inf'_le (fun r : Fin ((m + k + 1) + 1) ↦ (γ r : ℝ) * dist x (c r))
        (Finset.mem_univ (e.symm (Sum.inr j)))
  · rw [Finset.le_inf'_iff]; intro r _; simp only [γ, c]
    rcases hr : e r with i | j
    · exact (min_le_left _ _).trans
        (Finset.inf'_le (fun i' : Fin (m + 1) ↦ (α i' : ℝ) * dist x (a i')) (Finset.mem_univ i))
    · exact (min_le_right _ _).trans
        (Finset.inf'_le (fun j' : Fin (k + 1) ↦ (β j' : ℝ) * dist x (b j')) (Finset.mem_univ j))

/-- $\Lambda_\infty(X)$ is closed under the wedge operation $f \wedge g$. -/
theorem inf_mem_observableSubspaceTop {f g : MetricObservable X}
    (hf : f ∈ observableSubspaceTop) (hg : g ∈ observableSubspaceTop) :
    f ⊓ g ∈ observableSubspaceTop := by
  obtain ⟨m, hm⟩ := mem_observableSubspaceTop_iff.mp hf
  obtain ⟨k, hk⟩ := mem_observableSubspaceTop_iff.mp hg
  exact mem_observableSubspaceTop_iff.mpr ⟨m + k + 1, inf_mem_observableSubspace hm hk⟩

/-- Every observable in $\Lambda_n(X)$ vanishes at some point of $X$. -/
theorem exists_apply_eq_zero_of_mem_observableSubspace {n : ℕ} {f : MetricObservable X}
    (hf : f ∈ observableSubspace n) : ∃ x : X, f x = 0 := by
  obtain ⟨α, a, rfl⟩ := hf; exact ⟨a 0, anchorWedgeObservable_apply_anchor_eq_zero α a 0⟩

/-- Every observable in $\Lambda_\infty(X)$ vanishes at some point of $X$. -/
theorem exists_apply_eq_zero_of_mem_observableSubspaceTop {f : MetricObservable X}
    (hf : f ∈ observableSubspaceTop) : ∃ x : X, f x = 0 := by
  obtain ⟨n, hn⟩ := mem_observableSubspaceTop_iff.mp hf
  exact exists_apply_eq_zero_of_mem_observableSubspace hn

end Subspaces
end Papers.arxiv_2605_09916
