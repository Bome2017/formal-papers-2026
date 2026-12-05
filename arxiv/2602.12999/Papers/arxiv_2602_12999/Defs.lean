module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999, https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.ReachEstimates
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Metric.Hadamard

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for $C^{1,\alpha}$ Submanifolds and Sets with Positive $\mu$-Reach

This module defines the geometric and analytic objects used throughout our formalization of
Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*,
arXiv:2602.12999) on top of canonical `Mathlib` and `PaperLib` carriers:

- Offsets `offsetSet`, level sets `offsetBoundary`, and double offsets `doubleOffset`;
- Smallest enclosing ball center `minBallCenter`, radius `minBallRadius`, and Lieutier's
  generalized gradient `generalizedGrad` of the distance function `Metric.infDist`;
- The $\mu$-reach `muReach` and the critical function `criticalFunction`;
- $\alpha$-Hölder maps (`IsHolderOn`, `IsLocallyHolderOn`), $C^{1,\alpha}$ maps (`IsC1AlphaOn`),
  $C^{1,\alpha}$ diffeomorphisms (`IsC1AlphaDiffeoOn`), and $C^{1,\alpha}$ embedded submanifolds
  (`IsC1AlphaSubmanifold`, `IsC1AlphaSubmanifoldIn`);
- $C^1$ submanifolds with boundary (`IsC1SubmanifoldWithBoundary`), Lipschitz submanifolds
  (`IsLipschitzSubmanifold`), tangent and normal subspaces (`tangentSubspace`, `normalSubspace`),
  the induced geodesic distance `geodesicDist`, and the sharpness family `sharpCurve`.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Offsets, smallest enclosing ball, generalized gradient, $\mu$-reach, critical function -/

section DistanceObjects

variable {n : ℕ}

/-- The $r$-offset $K^r = \{x \in \mathbb{E}^n \mid d_K(x) \le r\}$ of a subset $K$. -/
def offsetSet (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.infDist x K ≤ r}

/-- Unfolding formula for `offsetSet`. -/
lemma offsetSet_def (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    offsetSet K r = {x | Metric.infDist x K ≤ r} := by rfl

/-- Membership characterization of `offsetSet`. -/
@[simp]
lemma mem_offsetSet_iff {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ offsetSet K r ↔ Metric.infDist x K ≤ r := by rfl

/-- The level set $\partial K^d = \{x \in \mathbb{E}^n \mid d_K(x) = d\}$ used in the definition
of the critical function. -/
def offsetBoundary (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.infDist x K = d}

/-- Unfolding formula for `offsetBoundary`. -/
lemma offsetBoundary_def (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    offsetBoundary K d = {x | Metric.infDist x K = d} := by rfl

/-- Membership characterization of `offsetBoundary`. -/
@[simp]
lemma mem_offsetBoundary_iff {K : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ offsetBoundary K d ↔ Metric.infDist x K = d := by rfl

/-- The closure of the complement of the $r$-offset, $L = \overline{\mathbb{E}^n \setminus K^r}$. -/
def offsetComplClosure (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  closure (offsetSet K r)ᶜ

/-- Unfolding formula for `offsetComplClosure`. -/
lemma offsetComplClosure_def (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    offsetComplClosure K r = closure (offsetSet K r)ᶜ := by rfl

/-- The double offset $K^{r,t} = d_L^{-1}([0, t])$ where
$L = \overline{\mathbb{E}^n \setminus K^r}$. -/
def doubleOffset (K : Set (EuclideanSpace ℝ (Fin n))) (r t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  offsetSet (offsetComplClosure K r) t

/-- Unfolding formula for `doubleOffset`. -/
lemma doubleOffset_def (K : Set (EuclideanSpace ℝ (Fin n))) (r t : ℝ) :
    doubleOffset K r t = offsetSet (offsetComplClosure K r) t := by rfl

/-- The projection set $\Gamma_K(p)$ lies on the sphere of center $p$ and radius $d_K(p)$. -/
lemma metricProjSet_subset_sphere (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    Metric.metricProjSet K p ⊆ Metric.sphere p (Metric.infDist p K) := by
  intro q hq
  rw [Metric.mem_sphere, dist_comm]
  exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2

/-- The projection set $\Gamma_K(p)$ is bounded in $\mathbb{E}^n$. -/
lemma isBounded_metricProjSet (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Metric.metricProjSet K p) :=
  Metric.isBounded_sphere.subset (metricProjSet_subset_sphere K p)

/-- For a closed subset $K \subseteq \mathbb{E}^n$, the projection set $\Gamma_K(p)$ is compact. -/
lemma isCompact_metricProjSet {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsCompact (Metric.metricProjSet K p) :=
  (isCompact_closedBall p (Metric.infDist p K)).of_isClosed_subset
    (Metric.isClosed_metricProjSet hK p)
    ((metricProjSet_subset_sphere K p).trans Metric.sphere_subset_closedBall)

private lemma exists_diam_of_isCompact {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, dist q₁ q₂ = Metric.diam S := by
  obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hmax⟩ :=
    (hS.prod hS).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
  refine ⟨q₁, hq₁, q₂, hq₂, le_antisymm (Metric.dist_le_diam_of_mem hS.isBounded hq₁ hq₂) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦
    isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩

/-- For a closed nonempty subset $K \subseteq \mathbb{E}^n$, there exist two projections
$q_1, q_2 \in \Gamma_K(p)$ realizing the diameter of $\Gamma_K(p)$. -/
lemma exists_diam_metricProjSet {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    (hK : IsClosed K) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ q₁ ∈ Metric.metricProjSet K p, ∃ q₂ ∈ Metric.metricProjSet K p,
      dist q₁ q₂ = Metric.diam (Metric.metricProjSet K p) :=
  exists_diam_of_isCompact (isCompact_metricProjSet hK p)
    (Metric.metricProjSet_nonempty hK_ne hK p)

/-- The center $\Omega_K(p)$ of the smallest closed ball enclosing $\Gamma_K(p)$, defaulting to $p$
when $\Gamma_K(p)$ is empty. -/
noncomputable def minBallCenter (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : (Metric.metricProjSet K p).Nonempty then
    Metric.circumcenter h (isBounded_metricProjSet K p)
  else p

/-- Unfolding formula for `minBallCenter`. -/
lemma minBallCenter_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    minBallCenter K p = by
      classical
      exact if h : (Metric.metricProjSet K p).Nonempty then
        Metric.circumcenter h (isBounded_metricProjSet K p)
      else p := by rfl

/-- When $\Gamma_K(p)$ is nonempty, `minBallCenter K p` is its canonical circumcenter. -/
lemma minBallCenter_eq_circumcenter {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (h : (Metric.metricProjSet K p).Nonempty) :
    minBallCenter K p = Metric.circumcenter h (isBounded_metricProjSet K p) := by
  classical
  rw [minBallCenter_def]
  exact dite_eq_left h

/-- For a closed nonempty set $K$, `minBallCenter K p` is the circumcenter of $\Gamma_K(p)$. -/
lemma isCircumcenter_minBallCenter {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK : IsClosed K) (p : EuclideanSpace ℝ (Fin n)) :
    Metric.IsCircumcenter (Metric.metricProjSet K p) (minBallCenter K p) := by
  have h := Metric.metricProjSet_nonempty hK_ne hK p
  rw [minBallCenter_eq_circumcenter h]
  exact Metric.isCircumcenter_circumcenter h (isBounded_metricProjSet K p)

/-- The radius $\mathscr{R}_K(p)$ of the smallest closed ball enclosing $\Gamma_K(p)$. -/
noncomputable def minBallRadius (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.circumradius (Metric.metricProjSet K p) (minBallCenter K p)

/-- Unfolding formula for `minBallRadius`. -/
lemma minBallRadius_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    minBallRadius K p =
      Metric.circumradius (Metric.metricProjSet K p) (minBallCenter K p) := by rfl

/-- `minBallRadius K p` is always nonnegative. -/
lemma minBallRadius_nonneg (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : 0 ≤ minBallRadius K p :=
  Metric.circumradius_nonneg _ _

/-- When $\Gamma_K(p) = \{q_1, q_2\}$, the smallest enclosing ball has center
$\frac{1}{2}(q_1 + q_2)$. -/
lemma minBallCenter_pair {K : Set (EuclideanSpace ℝ (Fin n))} {p q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hpair : Metric.metricProjSet K p = {q₁, q₂}) :
    minBallCenter K p = (2⁻¹ : ℝ) • (q₁ + q₂) := by
  have hne : (Metric.metricProjSet K p).Nonempty := by rw [hpair]; exact ⟨q₁, by simp⟩
  rw [minBallCenter_eq_circumcenter hne]
  symm
  refine Metric.eq_circumcenter_of_isCircumcenter hne (isBounded_metricProjSet K p) ?_
  rw [Metric.isCircumcenter_iff, hpair]
  intro x
  set m : EuclideanSpace ℝ (Fin n) := (2⁻¹ : ℝ) • (q₁ + q₂)
  have hm₁ : dist m q₁ = dist q₁ q₂ / 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : m - q₁ = (2⁻¹ : ℝ) • (q₂ - q₁) := by
      simp only [m]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_sub_rev]
    ring
  have hm₂ : dist m q₂ = dist q₁ q₂ / 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : m - q₂ = (2⁻¹ : ℝ) • (q₁ - q₂) := by
      simp only [m]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hcm : Metric.circumradius ({q₁, q₂} : Set (EuclideanSpace ℝ (Fin n))) m ≤ dist q₁ q₂ / 2 :=
    Metric.circumradius_le ⟨q₁, by simp⟩ fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hm₁.le
      · exact hm₂.le
  have hbdd : Bornology.IsBounded ({q₁, q₂} : Set (EuclideanSpace ℝ (Fin n))) :=
    (Set.toFinite _).isBounded
  have h1 : dist x q₁ ≤ Metric.circumradius ({q₁, q₂} : Set _) x :=
    Metric.dist_le_circumradius hbdd (by simp) x
  have h2 : dist x q₂ ≤ Metric.circumradius ({q₁, q₂} : Set _) x :=
    Metric.dist_le_circumradius hbdd (by simp) x
  have htri : dist q₁ q₂ ≤ dist x q₁ + dist x q₂ := by
    simpa [dist_comm] using dist_triangle q₁ x q₂
  linarith

/-- Lieutier's generalized gradient $\nabla d_K(p) = \frac{p - \Omega_K(p)}{d_K(p)}$ of the
distance function $d_K$. -/
noncomputable def generalizedGrad (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Metric.infDist p K)⁻¹ • (p - minBallCenter K p)

/-- Unfolding formula for `generalizedGrad`. -/
lemma generalizedGrad_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    generalizedGrad K p = (Metric.infDist p K)⁻¹ • (p - minBallCenter K p) := by rfl

/-- The $\mu$-reach $\mathrm{reach}_\mu(K) \in [0, \infty]$ of a closed subset $K \subseteq
\mathbb{E}^n$: the supremum of radii $r$ such that $\|\nabla d_K(p)\| \ge \mu$ for all
$p \in K^r \setminus K$. -/
noncomputable def muReach (μ : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∀ p, p ∉ K → Metric.infEDist p K ≤ r → μ ≤ ‖generalizedGrad K p‖}

/-- Unfolding formula for `muReach`. -/
lemma muReach_def (μ : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    muReach μ K =
      sSup {r : ℝ≥0∞ | ∀ p, p ∉ K → Metric.infEDist p K ≤ r → μ ≤ ‖generalizedGrad K p‖} := by
  rfl

/-- Characterization of `r ≤ muReach μ K` via closed-offset lower bounds. -/
lemma le_muReach_of_forall {μ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ≥0∞}
    (h : ∀ p, p ∉ K → Metric.infEDist p K ≤ r → μ ≤ ‖generalizedGrad K p‖) :
    r ≤ muReach μ K :=
  le_sSup h

/-- Extracting the lower bound `μ ≤ ‖generalizedGrad K p‖` on every closed offset strictly below
`muReach μ K`. -/
lemma mu_le_norm_generalizedGrad_of_lt_muReach {μ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : ENNReal.ofReal r < muReach μ K) {p : EuclideanSpace ℝ (Fin n)}
    (hpK : p ∉ K) (hdist : Metric.infDist p K ≤ r) (hK_ne : K.Nonempty) :
    μ ≤ ‖generalizedGrad K p‖ := by
  rw [muReach_def, lt_sSup_iff] at hr
  obtain ⟨R, hR, hlt⟩ := hr
  have hinf : Metric.infEDist p K ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hK_ne)]
    exact ENNReal.ofReal_le_ofReal hdist
  exact hR p hpK (hinf.trans hlt.le)

/-- The critical function $\chi_K : [0, \infty) \to \mathbb{R}_{\ge 0}$, defined for $d > 0$ by
$\chi_K(d) = \inf_{p \in \partial K^d} \|\nabla d_K(p)\|$ and extended continuously at $0$ by
$\chi_K(0) = 1$. -/
noncomputable def criticalFunction (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) : ℝ :=
  if d = 0 then 1 else sInf ((fun p ↦ ‖generalizedGrad K p‖) '' offsetBoundary K d)

/-- Unfolding formula for `criticalFunction`. -/
lemma criticalFunction_def (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    criticalFunction K d =
      if d = 0 then 1
      else sInf ((fun p ↦ ‖generalizedGrad K p‖) '' offsetBoundary K d) := by rfl

/-- Value of the critical function at $d = 0$. -/
@[simp]
lemma criticalFunction_zero (K : Set (EuclideanSpace ℝ (Fin n))) :
    criticalFunction K 0 = 1 := by
  simp [criticalFunction_def]

/-- Formula for the critical function at $d \neq 0$. -/
lemma criticalFunction_of_ne_zero (K : Set (EuclideanSpace ℝ (Fin n))) {d : ℝ} (hd : d ≠ 0) :
    criticalFunction K d = sInf ((fun p ↦ ‖generalizedGrad K p‖) '' offsetBoundary K d) := by
  simp [criticalFunction_def, hd]

end DistanceObjects

/-! ### $\alpha$-Hölder maps, $C^{1,\alpha}$ regularity, and submanifold predicates -/

section HolderDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Quantitative $\alpha$-Hölder continuity with constant $C \ge 0$ on $X \subseteq E$. -/
def IsHolderOnWith (C α : ℝ) (f : E → F) (X : Set E) : Prop :=
  0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α

/-- Unfolding formula for `IsHolderOnWith`. -/
lemma isHolderOnWith_def (C α : ℝ) (f : E → F) (X : Set E) :
    IsHolderOnWith C α f X =
      (0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by rfl

/-- Equivalence unfolding for `IsHolderOnWith`. -/
@[simp]
lemma isHolderOnWith_iff {C α : ℝ} {f : E → F} {X : Set E} :
    IsHolderOnWith C α f X ↔
      0 ≤ C ∧ ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by rfl

/-- Definition 4.1: $f : X \subseteq E \to F$ is $\alpha$-Hölder if there exists $C > 0$ such that
$\|f(y) - f(z)\|_F \le C \|y - z\|_E^\alpha$ for all $y, z \in X$. -/
def IsHolderOn (α : ℝ) (f : E → F) (X : Set E) : Prop :=
  ∃ C > 0, ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α

/-- Unfolding formula for `IsHolderOn`. -/
lemma isHolderOn_def (α : ℝ) (f : E → F) (X : Set E) :
    IsHolderOn α f X =
      (∃ C > 0, ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by rfl

/-- Equivalence unfolding for `IsHolderOn`. -/
@[simp]
lemma isHolderOn_iff {α : ℝ} {f : E → F} {X : Set E} :
    IsHolderOn α f X ↔ ∃ C > 0, ∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by rfl

/-- Bridge from Mathlib's `HolderOnWith` to `IsHolderOnWith`. -/
lemma isHolderOnWith_of_holderOnWith {C r : ℝ≥0} {f : E → F} {X : Set E}
    (hf : HolderOnWith C r f X) :
    IsHolderOnWith (C : ℝ) (r : ℝ) f X := by
  refine ⟨C.coe_nonneg, fun x hx y hy ↦ ?_⟩
  simpa only [dist_eq_norm] using hf.dist_le_of_le hx hy le_rfl

/-- Definition 4.2: $f : U \to F$ is locally $\alpha$-Hölder on $U$ if every $x \in U$ has a
neighborhood $V \subseteq U$ on which $f$ is $\alpha$-Hölder. -/
def IsLocallyHolderOn (α : ℝ) (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsHolderOn α f V

/-- Unfolding formula for `IsLocallyHolderOn`. -/
lemma isLocallyHolderOn_def (α : ℝ) (f : E → F) (U : Set E) :
    IsLocallyHolderOn α f U = (∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsHolderOn α f V) := by rfl

/-- Equivalence unfolding for `IsLocallyHolderOn`. -/
@[simp]
lemma isLocallyHolderOn_iff {α : ℝ} {f : E → F} {U : Set E} :
    IsLocallyHolderOn α f U ↔ ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsHolderOn α f V := by rfl

end HolderDefs

section C1AlphaDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Definition 4.3: $g : U \to F$ is of class $C^{1,\alpha}$ on $U$ if $g$ is of class $C^1$ on $U$
and its Fréchet derivative $x \mapsto \mathrm{d}g_x$ is locally $\alpha$-Hölder on $U$. -/
def IsC1AlphaOn (α : ℝ) (g : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ 1 g U ∧ IsLocallyHolderOn α (fderiv ℝ g) U

/-- Unfolding formula for `IsC1AlphaOn`. -/
lemma isC1AlphaOn_def (α : ℝ) (g : E → F) (U : Set E) :
    IsC1AlphaOn α g U = (ContDiffOn ℝ 1 g U ∧ IsLocallyHolderOn α (fderiv ℝ g) U) := by rfl

/-- Equivalence unfolding for `IsC1AlphaOn`. -/
@[simp]
lemma isC1AlphaOn_iff {α : ℝ} {g : E → F} {U : Set E} :
    IsC1AlphaOn α g U ↔ ContDiffOn ℝ 1 g U ∧ IsLocallyHolderOn α (fderiv ℝ g) U := by rfl

/-- Definition 4.4: an `OpenPartialHomeomorph` $e : U \to V$ is a $C^{1,\alpha}$-diffeomorphism if
both $e$ on `e.source` and $e^{-1}$ on `e.target` are of class $C^{1,\alpha}$. -/
def IsC1AlphaDiffeoOn (α : ℝ) (e : OpenPartialHomeomorph E F) : Prop :=
  IsC1AlphaOn α e e.source ∧ IsC1AlphaOn α e.symm e.target

/-- Unfolding formula for `IsC1AlphaDiffeoOn`. -/
lemma isC1AlphaDiffeoOn_def (α : ℝ) (e : OpenPartialHomeomorph E F) :
    IsC1AlphaDiffeoOn α e =
      (IsC1AlphaOn α e e.source ∧ IsC1AlphaOn α e.symm e.target) := by rfl

/-- Equivalence unfolding for `IsC1AlphaDiffeoOn`. -/
@[simp]
lemma isC1AlphaDiffeoOn_iff {α : ℝ} {e : OpenPartialHomeomorph E F} :
    IsC1AlphaDiffeoOn α e ↔ IsC1AlphaOn α e e.source ∧ IsC1AlphaOn α e.symm e.target := by rfl

end C1AlphaDefs

section BanachSubmanifolds

/-- Definition 4.5 (Banach space version): a subset $M \subseteq E$ is a $C^{1,\alpha}$ submanifold
modeled on Banach spaces $F \times G$ if every $p \in M$ has an open neighborhood $\mathcal{U}$ and
a $C^{1,\alpha}$-diffeomorphism $\varphi : \mathcal{U} \to \mathcal{V} \times \mathcal{W}$ mapping
$M \cap \mathcal{U}$ onto $\mathcal{V} \times \{0\}$. -/
def IsC1AlphaSubmanifoldIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (M : Set E) (F G : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] : Prop :=
  ∀ p ∈ M,
    ∃ (e : OpenPartialHomeomorph E (F × G)) (V : Set F) (W : Set G),
      IsOpen V ∧ IsOpen W ∧ (0 : G) ∈ W ∧ p ∈ e.source ∧
      e.target = V ×ˢ W ∧
      (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
      IsC1AlphaDiffeoOn α e

/-- Unfolding formula for `IsC1AlphaSubmanifoldIn`. -/
lemma isC1AlphaSubmanifoldIn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (M : Set E) (F G : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    IsC1AlphaSubmanifoldIn α M F G =
      (∀ p ∈ M,
        ∃ (e : OpenPartialHomeomorph E (F × G)) (V : Set F) (W : Set G),
          IsOpen V ∧ IsOpen W ∧ (0 : G) ∈ W ∧ p ∈ e.source ∧
          e.target = V ×ˢ W ∧
          (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
          IsC1AlphaDiffeoOn α e) := by rfl

end BanachSubmanifolds

section EuclideanSubmanifolds

variable {n : ℕ}

/-- A $d$-dimensional $C^{1,\alpha}$ embedded submanifold of $\mathbb{E}^n$ without boundary
(Definition 4.5 specialized to $\mathbb{E}^n$). -/
def IsC1AlphaSubmanifold (α : ℝ) (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  d ≤ n ∧
    ∀ p ∈ M,
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
        p ∈ e.source ∧
        (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
        IsC1AlphaDiffeoOn α e

/-- Unfolding formula for `IsC1AlphaSubmanifold`. -/
lemma isC1AlphaSubmanifold_def (α : ℝ) (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1AlphaSubmanifold α d M =
      (d ≤ n ∧
        ∀ p ∈ M,
          ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
            p ∈ e.source ∧
            (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
            IsC1AlphaDiffeoOn α e) := by rfl

/-- Equivalence unfolding for `IsC1AlphaSubmanifold`. -/
@[simp]
lemma isC1AlphaSubmanifold_iff {α : ℝ} {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1AlphaSubmanifold α d M ↔
      d ≤ n ∧
        ∀ p ∈ M,
          ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
            p ∈ e.source ∧
            (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
            IsC1AlphaDiffeoOn α e := by rfl

/-- Every $C^{1,\alpha}$ submanifold of $\mathbb{E}^n$ is a canonical $C^1$ embedded submanifold
(`Manifold.IsEmbeddedSubmanifold`). -/
theorem IsC1AlphaSubmanifold.isEmbeddedSubmanifold {α : ℝ} {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hfc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - d))) = n - d := finrank_euclideanSpace_fin
  have hdn : d ≤ n := (isC1AlphaSubmanifold_iff.mp hM).1
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (F := EuclideanSpace ℝ (Fin d)) (G := EuclideanSpace ℝ (Fin (n - d)))
    hfd (by rw [hfd, hfc, hfin]; omega) ?_
  intro y hy
  obtain ⟨e, hye, hslice, ⟨he, _⟩, ⟨hesymm, _⟩⟩ := (isC1AlphaSubmanifold_iff.mp hM).2 y hy
  refine ⟨e, hye, ?_, ?_, ?_⟩
  · rw [TauCeti.isSliceChart_iff]
    intro z hz
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact hslice z hz
  · exact (contMDiffOn_iff_contDiffOn).2 he
  · exact (contMDiffOn_iff_contDiffOn).2 hesymm

/-- A $d$-dimensional $C^1$ submanifold of $\mathbb{E}^n$ with (possibly empty) boundary: every
point admits a $C^1$ ambient diffeomorphism flattening $M$ either onto the slice $\mathbb{R}^d
\times \{0\}$ or onto the half-space slice $\{x_i \ge 0\} \times \{0\}$. -/
def IsC1SubmanifoldWithBoundary (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  d ≤ n ∧
    ∀ p ∈ M,
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
        p ∈ e.source ∧
        ContDiffOn ℝ 1 e e.source ∧
        ContDiffOn ℝ 1 e.symm e.target ∧
        ((∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∨
          ∃ i : Fin d, (e p).1 i = 0 ∧
            ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0 ∧ 0 ≤ (e z).1 i)

/-- Unfolding formula for `IsC1SubmanifoldWithBoundary`. -/
lemma isC1SubmanifoldWithBoundary_def (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1SubmanifoldWithBoundary d M =
      (d ≤ n ∧
        ∀ p ∈ M,
          ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
            p ∈ e.source ∧
            ContDiffOn ℝ 1 e e.source ∧
            ContDiffOn ℝ 1 e.symm e.target ∧
            ((∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∨
              ∃ i : Fin d, (e p).1 i = 0 ∧
                ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0 ∧ 0 ≤ (e z).1 i)) := by rfl

/-- The interior points of a $C^1$ submanifold with boundary (those admitting a boundaryless slice
chart). -/
def submanifoldInterior (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ M | ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
    p ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0}

/-- The manifold boundary $\partial M$ of a $C^1$ submanifold with boundary: points of $M$ not in
`submanifoldInterior d M`. -/
def submanifoldBoundary (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  M \ submanifoldInterior d M

/-- Every $C^1$ embedded submanifold without boundary is a $C^1$ submanifold with boundary. -/
theorem isC1SubmanifoldWithBoundary_of_isEmbeddedSubmanifold {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M) :
    IsC1SubmanifoldWithBoundary d M := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hfc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - d))) = n - d := finrank_euclideanSpace_fin
  have hd : d ≤ n := hfin ▸ ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).1
  refine ⟨hd, fun p hp ↦ ?_⟩
  have hiff := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin (n - d))) hfd (by rw [hfd, hfc, hfin]; omega)).mp hM
  obtain ⟨e, hpe, hslice, he, hesymm⟩ := hiff p hp
  refine ⟨e, hpe, (contMDiffOn_iff_contDiffOn).1 he, (contMDiffOn_iff_contDiffOn).1 hesymm,
    Or.inl fun z hz ↦ ?_⟩
  have := (TauCeti.isSliceChart_iff.mp hslice) z hz
  simpa only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using this

/-- A $d$-dimensional Lipschitz submanifold of $\mathbb{E}^n$: every point admits a bi-Lipschitz
ambient slice chart flattening $M$ onto $\mathbb{R}^d \times \{0\}$. -/
def IsLipschitzSubmanifold (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  d ≤ n ∧
    ∀ p ∈ M,
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
        p ∈ e.source ∧
        (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
        (∃ C : ℝ≥0, LipschitzOnWith C e e.source) ∧
        (∃ C' : ℝ≥0, LipschitzOnWith C' e.symm e.target)

/-- Unfolding formula for `IsLipschitzSubmanifold`. -/
lemma isLipschitzSubmanifold_def (d : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    IsLipschitzSubmanifold d M =
      (d ≤ n ∧
        ∀ p ∈ M,
          ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
            p ∈ e.source ∧
            (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
            (∃ C : ℝ≥0, LipschitzOnWith C e e.source) ∧
            (∃ C' : ℝ≥0, LipschitzOnWith C' e.symm e.target)) := by rfl

/-- The intrinsic tangent subspace $T_q M \subseteq \mathbb{E}^n$ via
`Manifold.submanifoldTangentSubspace`. -/
noncomputable def tangentSubspace (M : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M q

/-- Unfolding formula for `tangentSubspace`. -/
lemma tangentSubspace_def (M : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) :
    tangentSubspace M q =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M q := by rfl

/-- The normal subspace $N_q M = (T_q M)^\perp \subseteq \mathbb{E}^n$. -/
noncomputable def normalSubspace (M : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (tangentSubspace M q)ᗮ

/-- Unfolding formula for `normalSubspace`. -/
lemma normalSubspace_def (M : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) :
    normalSubspace M q = (tangentSubspace M q)ᗮ := by rfl

/-- Membership in `normalSubspace M q` means orthogonality to every tangent vector. -/
@[simp]
lemma mem_normalSubspace_iff {M : Set (EuclideanSpace ℝ (Fin n))}
    {q v : EuclideanSpace ℝ (Fin n)} :
    v ∈ normalSubspace M q ↔ ∀ t ∈ tangentSubspace M q, ⟪t, v⟫ = 0 :=
  Submodule.mem_orthogonal _ _

/-- The intrinsic geodesic distance $d_g(x, y) \in [0, \infty]$ on $M \subseteq \mathbb{E}^n$,
defined as the infimum of arc lengths of $C^1$ curves in $M$ joining $x$ to $y$. -/
noncomputable def geodesicDist (M : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  sInf {L : ℝ≥0∞ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) ∧
    γ 0 = x ∧ γ 1 = y ∧
    L = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖)}

/-- Unfolding formula for `geodesicDist`. -/
lemma geodesicDist_def (M : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    geodesicDist M x y =
      sInf {L : ℝ≥0∞ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ M) ∧
        γ 0 = x ∧ γ 1 = y ∧
        L = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖)} := by rfl

/-- The sharpness curve family $\mathcal{C}_\alpha = \{(t, |t|^{1+\alpha}) \mid t \in \mathbb{R}\}
\subseteq \mathbb{E}^2$ from Section 5. -/
def sharpCurve (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = |p 0| ^ (1 + α)}

/-- Unfolding formula for `sharpCurve`. -/
lemma sharpCurve_def (α : ℝ) :
    sharpCurve α = {p : EuclideanSpace ℝ (Fin 2) | p 1 = |p 0| ^ (1 + α)} := by rfl

/-- Membership characterization of `sharpCurve`. -/
@[simp]
lemma mem_sharpCurve_iff {α : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sharpCurve α ↔ p 1 = |p 0| ^ (1 + α) := by rfl

end EuclideanSubmanifolds

end Papers.arxiv_2602_12999
