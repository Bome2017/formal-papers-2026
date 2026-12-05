module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2606_27191.Defs

/-!
# Horizontal/Vertical Subspaces, Grassmannian Lifts, and Parabolic/Euclidean Energies

Definitions and structural API for horizontal and vertical linear subspaces of $\mathbb{P}^n$,
dilation-invariant (homogeneous) subspaces, Grassmannian lifts `liftHorizontalProj` and
`verticalLiftProj`, compactly supported finite Borel measures $\mathcal{M}(A)$, parabolic ball
growth constants $c_s(\mu)$, parabolic and Euclidean Riesz energies $I_s(\mu)$ and $I_{E, s}(\mu)$,
and the anisotropic quartic homogeneous kernel $f_{n, s}(x, t) = (|x|^4 + t^2)^{-s/4}$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.horizontalPlane`, `Papers.arxiv_2606_27191.verticalAxis`,
  `Papers.arxiv_2606_27191.horizontalProj`, `Papers.arxiv_2606_27191.IsHorizontalSubspace`,
  `Papers.arxiv_2606_27191.IsVerticalSubspace`,
  `Papers.arxiv_2606_27191.IsParabolicHomogeneous`,
  `Papers.arxiv_2606_27191.liftHorizontalProj`,
  `Papers.arxiv_2606_27191.verticalLiftProj`: horizontal and vertical subspaces, homogeneous
  subspaces, and Grassmannian embeddings.
- `Papers.arxiv_2606_27191.IsSupportedFiniteMeasure`,
  `Papers.arxiv_2606_27191.parabolicGrowth`, `Papers.arxiv_2606_27191.parabolicKernel`,
  `Papers.arxiv_2606_27191.parabolicEnergy`, `Papers.arxiv_2606_27191.euclideanEnergy`,
  `Papers.arxiv_2606_27191.quarticKernel`, `Papers.arxiv_2606_27191.quarticKernelENNReal`:
  Frostman measure class $\mathcal{M}(A)$, growth constant $c_s(\mu)$, Riesz energies $I_s(\mu)$
  and $I_{E, s}(\mu)$, and quartic kernel $f_{n, s}$.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 2 (`\label{Preli}`, `lines 216–268`): $\mathcal{M}(A)$, $c_s(\mu)$, $k_s$, $I_s(\mu)$,
    $I_{E, s}(\mu)$, $H_n$, $G(H_n, m)$.
  - Section 4 (`\label{Projections onto homogeneous subspaces}`, `lines 372–379`): homogeneous
    subspaces and vertical lifts $V_W = W + T$.
  - Section 6 (`lines 646, 797`): quartic kernel $f_{n, s}(x, t) = (|x|^4 + t^2)^{-s/4}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Horizontal and Vertical Subspaces and Grassmannian Embeddings -/

section Subspaces

/-- The horizontal $n$-plane $H_n = \{(x, t) \in \mathbb{P}^n : t = 0\}$. -/
def horizontalPlane (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.ker (timePart (n := n)).toLinearMap

/-- Unfolding identity for `horizontalPlane`. -/
theorem horizontalPlane_def (n : ℕ) :
    horizontalPlane n = LinearMap.ker (timePart (n := n)).toLinearMap := by rfl

/-- Membership in `horizontalPlane n` is vanishing of `timePart`. -/
@[simp, grind =]
theorem mem_horizontalPlane_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ horizontalPlane n ↔ timePart p = 0 := by rfl

/-- The range of `spatialIncl` equals `horizontalPlane n`. -/
theorem range_spatialIncl_eq_horizontalPlane (n : ℕ) :
    LinearMap.range (spatialIncl (n := n)).toLinearMap = horizontalPlane n := by
  ext p
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_horizontalPlane_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; simp, fun hp ↦ ⟨spatialPart p, ?_⟩⟩
  conv_rhs => rw [← mkSpaceTime_spatialPart_timePart p, hp]
  simp [mkSpaceTime_def]

/-- The vertical $t$-axis $T = \{(0, t) : t \in \mathbb{R}\} = \mathbb{R} e^v$. -/
def verticalAxis (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  ℝ ∙ verticalUnit n

/-- Unfolding identity for `verticalAxis`. -/
theorem verticalAxis_def (n : ℕ) :
    verticalAxis n = ℝ ∙ verticalUnit n := by rfl

/-- Membership in `verticalAxis n` is vanishing of `spatialPart`. -/
@[simp, grind =]
theorem mem_verticalAxis_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ verticalAxis n ↔ spatialPart p = 0 := by
  rw [verticalAxis_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by rw [← hc, map_smul, spatialPart_verticalUnit, smul_zero], fun hp ↦ ?_⟩
  refine ⟨timePart p, ?_⟩
  conv_rhs => rw [← mkSpaceTime_spatialPart_timePart p, hp]
  simp [mkSpaceTime_def]

/-- Orthogonal projection $\pi_{H_n}(x, t) = (x, 0)$ onto `horizontalPlane n`. -/
def horizontalProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  spatialIncl.toContinuousLinearMap.comp spatialPart

/-- Unfolding identity for `horizontalProj`. -/
theorem horizontalProj_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalProj n p = spatialIncl (spatialPart p) := by rfl

/-- Coordinate formula for `horizontalProj n p`. -/
@[simp, grind =]
theorem horizontalProj_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    horizontalProj n p = mkSpaceTime (spatialPart p) 0 := by
  simp [horizontalProj_def, mkSpaceTime_def]

/-- Orthogonal projection `(horizontalPlane n).starProjection` agrees with `horizontalProj n`. -/
theorem horizontalPlane_starProjection_eq (n : ℕ) :
    (horizontalPlane n).starProjection = horizontalProj n := by
  ext p : 1
  refine (horizontalPlane n).eq_starProjection_of_mem_of_inner_eq_zero ?_ fun q hq ↦ ?_
  · simp
  · rw [mem_horizontalPlane_iff] at hq
    rw [inner_eq_spatial_add_time]
    simp [hq]

/-- Predicate characterizing horizontal subspaces $V \subseteq H_n$. -/
def IsHorizontalSubspace {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  V ≤ horizontalPlane n

/-- Unfolding identity for `IsHorizontalSubspace`. -/
theorem isHorizontalSubspace_def {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsHorizontalSubspace V = (V ≤ horizontalPlane n) := by rfl

/-- Elementwise characterization of `IsHorizontalSubspace`. -/
@[simp, grind =]
theorem isHorizontalSubspace_iff {n : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsHorizontalSubspace V ↔ ∀ p ∈ V, timePart p = 0 := by rfl

/-- Predicate characterizing vertical subspaces $V \supseteq T$. -/
def IsVerticalSubspace {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  verticalAxis n ≤ V

/-- Unfolding identity for `IsVerticalSubspace`. -/
theorem isVerticalSubspace_def {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsVerticalSubspace V = (verticalAxis n ≤ V) := by rfl

/-- `V` is vertical iff it contains `verticalUnit n`. -/
@[simp, grind =]
theorem isVerticalSubspace_iff {n : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsVerticalSubspace V ↔ verticalUnit n ∈ V := by
  rw [isVerticalSubspace_def, verticalAxis_def, Submodule.span_singleton_le_iff_mem]

/-- Predicate characterizing linear subspaces invariant under all parabolic dilations
$(x, t) \mapsto (r x, r^2 t)$ for $r > 0$. -/
def IsParabolicHomogeneous {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ p ∈ V, parabolicDilate r p ∈ V

/-- Unfolding identity for `IsParabolicHomogeneous`. -/
theorem isParabolicHomogeneous_def {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsParabolicHomogeneous V = (∀ r : ℝ, 0 < r → ∀ p ∈ V, parabolicDilate r p ∈ V) := by rfl

/-- Elementwise characterization of `IsParabolicHomogeneous`. -/
@[simp, grind =]
theorem isParabolicHomogeneous_iff {n : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsParabolicHomogeneous V ↔ ∀ r : ℝ, 0 < r → ∀ p ∈ V, parabolicDilate r p ∈ V := by rfl

private lemma adjoint_spatialPart {n : ℕ} :
    (spatialPart (n := n)).adjoint = spatialIncl.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun p ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_spatial_add_time]
  simp

/-- Lifts a rank-$m$ orthogonal projection $P \in G(\mathbb{R}^n, m)$ to the horizontal $m$-plane
projection $(x, t) \mapsto (P x, 0)$ in
`projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m`. -/
def liftHorizontalProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m :=
  ⟨spatialIncl.toContinuousLinearMap.comp (P.1.comp spatialPart), by
    refine ⟨?_, ?_, ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_spatialPart]
      have hPadj : P.1.adjoint = P.1 := P.2.1
      have hadj_incl : spatialIncl.toContinuousLinearMap.adjoint = spatialPart (n := n) := by
        rw [← adjoint_spatialPart, ContinuousLinearMap.adjoint_adjoint]
      rw [hPadj, hadj_incl, ContinuousLinearMap.comp_assoc]
    · rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
      ext p : 1
      have hPP : P.1 (P.1 (spatialPart p)) = P.1 (spatialPart p) := congr($(P.2.2.1.eq) _)
      simp [hPP]
    · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
        ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
      have hid : (spatialPart (n := n)).toLinearMap.comp
          spatialIncl.toContinuousLinearMap.toLinearMap = LinearMap.id := by
        ext x i; simp
      rw [hid, LinearMap.comp_id]
      exact P.2.2.2⟩

/-- Unfolding identity for `liftHorizontalProj`. -/
theorem liftHorizontalProj_def {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (liftHorizontalProj P).1 =
      spatialIncl.toContinuousLinearMap.comp (P.1.comp spatialPart) := by rfl

/-- Evaluation formula for `liftHorizontalProj`. -/
@[simp, grind =]
theorem liftHorizontalProj_apply {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (liftHorizontalProj P).1 p = mkSpaceTime (P.1 (spatialPart p)) 0 := by
  simp [liftHorizontalProj_def, mkSpaceTime_def]

/-- Constructs the vertical $(m + 1)$-plane projection $P_{V_W}(x, t) = (P_W x, t)$ associated with
a horizontal $m$-plane projection $P \in G(\mathbb{R}^n, m)$. -/
def verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) (m + 1) :=
  ⟨(liftHorizontalProj P).1 + ContinuousLinearMap.smulRight timePart (verticalUnit n), by
    set Q : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      ContinuousLinearMap.smulRight timePart (verticalUnit n)
    have hQ_sa : IsSelfAdjoint Q := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro p q
      simp only [Q, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        real_inner_smul_left, real_inner_smul_right, inner_verticalUnit_left,
        inner_verticalUnit_right, mul_comm]
    have hQ_idemp : IsIdempotentElem Q := by
      ext p : 1; simp [Q]
    have hPQ : (liftHorizontalProj P).1.comp Q = 0 := by
      ext p : 1; simp [Q]
    have hQP : Q.comp (liftHorizontalProj P).1 = 0 := by
      ext p : 1; simp [Q]
    have hQ_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) Q.toLinearMap = 1 := by
      have hQ_eq : Q.toLinearMap =
          (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin (n + 1))) (verticalUnit n)).comp
            (timePart (n := n)).toLinearMap := by
        ext p : 1
        simp [Q]
      have hid : (timePart (n := n)).toLinearMap.comp
          (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin (n + 1))) (verticalUnit n)) =
            LinearMap.id := by
        ext : 1
        simp
      rw [hQ_eq, LinearMap.trace_comp_comm', hid, LinearMap.trace_id]
      simp
    refine ⟨(liftHorizontalProj P).2.1.add hQ_sa, ?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, (liftHorizontalProj P).2.2.1.eq,
        hQ_idemp.eq]
      change (liftHorizontalProj P).1 + (liftHorizontalProj P).1.comp Q +
        (Q.comp (liftHorizontalProj P).1 + Q) = (liftHorizontalProj P).1 + Q
      rw [hPQ, hQP, add_zero, zero_add]
    · rw [ContinuousLinearMap.toLinearMap_add, map_add, (liftHorizontalProj P).2.2.2, hQ_tr,
        Nat.cast_add, Nat.cast_one]⟩

/-- Unfolding identity for `verticalLiftProj`. -/
theorem verticalLiftProj_def {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (verticalLiftProj P).1 =
      (liftHorizontalProj P).1 + ContinuousLinearMap.smulRight timePart (verticalUnit n) := by rfl

/-- Evaluation formula for `verticalLiftProj`. -/
@[simp, grind =]
theorem verticalLiftProj_apply {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (verticalLiftProj P).1 p = mkSpaceTime (P.1 (spatialPart p)) (timePart p) := by
  simp [verticalLiftProj_def, mkSpaceTime_def]

/-- Parabolic norm of `verticalLiftProj P p`. -/
theorem parabolicNorm_verticalLiftProj {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm ((verticalLiftProj P).1 p) = √(‖P.1 (spatialPart p)‖ ^ 2 + |timePart p|) := by
  simp

end Subspaces

/-! ### 2. Frostman Measures $\mathcal{M}(A)$, Growth Exponents, Riesz Energies, and $f_{n, s}$ -/

section Energies

/-- Membership $\mu \in \mathcal{M}(A)$: $\mu$ is a Borel measure on $\mathbb{R}^d$ whose
topological support is compact and contained in $A$, with $0 < \mu(A) < \infty$. -/
def IsSupportedFiniteMeasure {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact (Measure.support μ) ∧ Measure.support μ ⊆ A ∧ 0 < μ A ∧ μ univ < ⊤

/-- Unfolding identity for `IsSupportedFiniteMeasure`. -/
theorem isSupportedFiniteMeasure_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsSupportedFiniteMeasure A μ =
      (IsCompact (Measure.support μ) ∧ Measure.support μ ⊆ A ∧ 0 < μ A ∧ μ univ < ⊤) := by rfl

/-- Logical characterization of `IsSupportedFiniteMeasure`. -/
@[simp, grind =]
theorem isSupportedFiniteMeasure_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsSupportedFiniteMeasure A μ ↔
      IsCompact (Measure.support μ) ∧ Measure.support μ ⊆ A ∧ 0 < μ A ∧ μ univ < ⊤ := by rfl

/-- Parabolic ball-growth constant
$c_s(\mu) = \sup_{p \in \mathbb{P}^n,\, r > 0} \mu(B(p, r)) / r^s \in [0, \infty]$. -/
def parabolicGrowth {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  ⨆ (p : EuclideanSpace ℝ (Fin (n + 1))) (r : {r : ℝ // 0 < r}),
    μ (parabolicBall p r.1) / ENNReal.ofReal (r.1 ^ s)

/-- Unfolding identity for `parabolicGrowth`. -/
theorem parabolicGrowth_def {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicGrowth s μ =
      ⨆ (p : EuclideanSpace ℝ (Fin (n + 1))) (r : {r : ℝ // 0 < r}),
        μ (parabolicBall p r.1) / ENNReal.ofReal (r.1 ^ s) := by rfl

/-- Ball-measure upper bound $\mu(B(p, r)) \le c_s(\mu) r^s$ from `parabolicGrowth`. -/
theorem measure_parabolicBall_le_parabolicGrowth {n : ℕ} {s : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (p : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    μ (parabolicBall p r) ≤ parabolicGrowth s μ * ENNReal.ofReal (r ^ s) := by
  have hpos : ENNReal.ofReal (r ^ s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr s)).ne'
  refine (ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mp ?_
  rw [parabolicGrowth_def]
  exact le_iSup₂ (f := fun q (t : {t : ℝ // 0 < t}) ↦
    μ (parabolicBall q t.1) / ENNReal.ofReal (t.1 ^ s)) p ⟨r, hr⟩

/-- Extended-real parabolic Riesz kernel $k_s(p) = \|p\|^{-s} \in [0, \infty]$, taking value
$\infty$ at $p = 0$ for $s > 0$. -/
def parabolicKernel {n : ℕ} (s : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (parabolicNorm p) ^ (-s)

/-- Unfolding identity for `parabolicKernel`. -/
theorem parabolicKernel_def {n : ℕ} (s : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicKernel s p = ENNReal.ofReal (parabolicNorm p) ^ (-s) := by rfl

/-- Rewrites `parabolicKernel s (p - q)` in terms of extended distance on `ParabolicSpace n`. -/
@[simp, grind =]
theorem parabolicKernel_sub_eq_edist {n : ℕ} (s : ℝ)
    (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicKernel s (p - q) = edist (toParabolic n p) (toParabolic n q) ^ (-s) := by
  rw [parabolicKernel_def, edist_dist, dist_toParabolic]

/-- Parabolic $s$-energy $I_s(\mu) = \iint k_s(p - q)\,d\mu(p)\,d\mu(q) \in [0, \infty]$. -/
def parabolicEnergy {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ q, parabolicKernel s (p - q) ∂μ ∂μ

/-- Unfolding identity for `parabolicEnergy`. -/
theorem parabolicEnergy_def {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicEnergy s μ = ∫⁻ p, ∫⁻ q, parabolicKernel s (p - q) ∂μ ∂μ := by rfl

/-- Euclidean $s$-energy $I_{E, s}(\mu) = \iint |x - y|^{-s}\,d\mu(x)\,d\mu(y) \in [0, \infty]$. -/
def euclideanEnergy {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ

/-- Unfolding identity for `euclideanEnergy`. -/
theorem euclideanEnergy_def {d : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanEnergy s μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by rfl

/-- Real-valued anisotropic quartic homogeneous kernel
$f_{n, s}(x, t) = (|x|^4 + t^2)^{-s/4}$ on $\mathbb{R}^n \times \mathbb{R}$. -/
def quarticKernel {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (‖z.1‖ ^ 4 + z.2 ^ 2) ^ (-s / 4)

/-- Unfolding identity for `quarticKernel`. -/
theorem quarticKernel_def {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    quarticKernel s z = (‖z.1‖ ^ 4 + z.2 ^ 2) ^ (-s / 4) := by rfl

/-- Evaluation of `quarticKernel` on a pair `(x, t)`. -/
@[simp, grind =]
theorem quarticKernel_apply {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    quarticKernel s (x, t) = (‖x‖ ^ 4 + t ^ 2) ^ (-s / 4) := by rfl

/-- Extended-real anisotropic quartic homogeneous kernel
$f_{n, s}^\infty(x, t) = (\mathrm{ofReal}(|x|^4 + t^2))^{-s/4} \in [0, \infty]$, taking value
$\infty$ at $(0, 0)$ for $s > 0$. -/
def quarticKernelENNReal {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1‖ ^ 4 + z.2 ^ 2) ^ (-s / 4)

/-- Unfolding identity for `quarticKernelENNReal`. -/
theorem quarticKernelENNReal_def {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    quarticKernelENNReal s z = ENNReal.ofReal (‖z.1‖ ^ 4 + z.2 ^ 2) ^ (-s / 4) := by rfl

/-- Evaluation of `quarticKernelENNReal` on a pair `(x, t)`. -/
@[simp, grind =]
theorem quarticKernelENNReal_apply {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    quarticKernelENNReal s (x, t) = ENNReal.ofReal (‖x‖ ^ 4 + t ^ 2) ^ (-s / 4) := by rfl

end Energies

end Papers.arxiv_2606_27191
