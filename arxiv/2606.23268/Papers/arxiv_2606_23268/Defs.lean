module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Definitions and Foundational Bounds for Ulam's Segment Motion Problem

This module formalizes the core definitions and preliminary lower bounds from Section 1 and
Section 4 of Dragomir Grozev and Nikolai Nikolov, *"On Ulam's Segment Motion Problem"*
(`arXiv:2606.23268`):

1. **Unit segments and rigid motions** (`IsUnitSegment`, `trajectoryLength`, `SegmentMotion`,
   `SegmentMotion.dirVec`, `SegmentMotion.totalLength`), corresponding to the Definition in
   Section 1 (`On_Ulam_s_segment_motion_problem.tex:106-119`).
2. **Extremal angular motions** (`IsExtremalAngularMotion`), corresponding to the Definition in
   Section 3 (`On_Ulam_s_segment_motion_problem.tex:269-274`).
3. **Distance between segment lines** (`lineDist`), its characterization as the distance from
   $A_1 - A_0$ to $\mathrm{span}_{\mathbb{R}}\{B_0 - A_0, B_1 - A_1\}$, existence of a separating
   unit normal $e_z$ in dimension $d \ge 3$, and coplanarity when $h = 0$.
4. **Lower-bound functions** (`minPathLength` $\ell_{\min}$, `planarMinLength` $\ell(\theta, z)$,
   `sphericalHeightBound` $B(\theta, z)$, `sharperLowerBound` $F(\theta, h)$, and
   `angularHeightLowerBound` $G(\theta, h)$).
5. **Fundamental lower bounds**: the endpoint-displacement bound
   $L(A_0 B_0, A_1 B_1) \ge |A_0 A_1| + |B_0 B_1|$ and the angular
   lower bound $L(A_0 B_0, A_1 B_1) \ge |\theta|$ (`On_Ulam_s_segment_motion_problem.tex:150`).
-/

namespace Papers.arxiv_2606_23268

open Set MeasureTheory Metric InnerProductGeometry AffineSubspace
open scoped ENNReal NNReal RealInnerProductSpace Affine

public section

/-! ### Unit Segments and Trajectory Length -/

/-- A pair of points $(A, B)$ in $\mathbb{R}^d$ forms a unit segment if $\|B - A\| = 1$. -/
def IsUnitSegment {d : ℕ} (A B : EuclideanSpace ℝ (Fin d)) : Prop := ‖B - A‖ = 1

@[simp]
theorem isUnitSegment_iff {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)} :
    IsUnitSegment A B ↔ ‖B - A‖ = 1 := by rfl

theorem isUnitSegment_def {d : ℕ} (A B : EuclideanSpace ℝ (Fin d)) :
    IsUnitSegment A B = (‖B - A‖ = 1) := by rfl

theorem IsUnitSegment.norm_sub {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSegment A B) : ‖B - A‖ = 1 := h

theorem IsUnitSegment.dist_eq_one {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSegment A B) : dist A B = 1 := by
  rw [dist_comm, dist_eq_norm, h.norm_sub]

theorem IsUnitSegment.sub_ne_zero {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSegment A B) : B - A ≠ 0 := by
  intro h0
  have : (‖B - A‖ : ℝ) = 0 := by simp [h0]
  linarith [h.norm_sub]

theorem IsUnitSegment.ne {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSegment A B) : A ≠ B :=
  fun hab ↦ h.sub_ne_zero (sub_eq_zero.mpr hab.symm)

theorem IsUnitSegment.symm {d : ℕ} {A B : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSegment A B) : IsUnitSegment B A := by
  rw [isUnitSegment_iff, norm_sub_rev, h.norm_sub]

/-- The length $L(X)$ of a point trajectory $X : \mathbb{R} \to \mathbb{R}^d$ over $[0, 1]$,
defined as the total variation `(eVariationOn X (Icc 0 1)).toReal`. -/
noncomputable def trajectoryLength {d : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (eVariationOn X (Icc (0 : ℝ) 1)).toReal

theorem trajectoryLength_def {d : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    trajectoryLength X = (eVariationOn X (Icc (0 : ℝ) 1)).toReal := by rfl

theorem trajectoryLength_nonneg {d : ℕ} (X : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ trajectoryLength X := ENNReal.toReal_nonneg

theorem boundedVariationOn_of_lipschitzOn {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc a b)) :
    BoundedVariationOn X (Icc a b) := by
  rcases hX with ⟨K, hK⟩
  have hK' : LipschitzOnWith K X (uIcc a b) := by rwa [uIcc_of_le hab]
  simpa [uIcc_of_le hab] using hK'.absolutelyContinuousOnInterval.boundedVariationOn

theorem boundedVariationOn_of_lipschitz {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    BoundedVariationOn X (Icc (0 : ℝ) 1) :=
  boundedVariationOn_of_lipschitzOn zero_le_one hX

theorem absolutelyContinuousOnInterval_of_lipschitzOn {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc a b)) :
    AbsolutelyContinuousOnInterval X a b := by
  rcases hX with ⟨K, hK⟩
  have hK' : LipschitzOnWith K X (uIcc a b) := by rwa [uIcc_of_le hab]
  exact hK'.absolutelyContinuousOnInterval

theorem absolutelyContinuousOnInterval_of_lipschitz {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    AbsolutelyContinuousOnInterval X 0 1 :=
  absolutelyContinuousOnInterval_of_lipschitzOn zero_le_one hX

theorem continuousOn_of_lipschitz {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    ContinuousOn X (Icc (0 : ℝ) 1) := by
  rcases hX with ⟨K, hK⟩; exact hK.continuousOn

theorem norm_sub_le_trajectoryLength {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : BoundedVariationOn X (Icc (0 : ℝ) 1)) :
    ‖X 1 - X 0‖ ≤ trajectoryLength X := by
  have hed : edist (X 0) (X 1) ≤ eVariationOn X (Icc (0 : ℝ) 1) :=
    eVariationOn.edist_le X (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  rw [edist_dist, dist_comm, dist_eq_norm] at hed
  have htop : eVariationOn X (Icc (0 : ℝ) 1) ≠ ⊤ := hX
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hed

theorem trajectoryLength_eq_integral_norm_deriv {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1)) :
    trajectoryLength X = ∫ t in (0 : ℝ)..1, ‖deriv X t‖ := by
  have hac := absolutelyContinuousOnInterval_of_lipschitz hX
  have hint := hac.integral_norm_deriv_eq_eVariationOn_toReal (by norm_num : (0 : ℝ) ≤ 1)
  simpa [trajectoryLength_def, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hint.symm

private lemma eVariationOn_sub_le {d : ℕ}
    (f g : ℝ → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) :
    eVariationOn (fun t ↦ f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have htri : ‖(f (u (i + 1)) - g (u (i + 1))) - (f (u i) - g (u i))‖ ≤
            ‖f (u (i + 1)) - f (u i)‖ + ‖g (u (i + 1)) - g (u i)‖ := by
          have : (f (u (i + 1)) - g (u (i + 1))) - (f (u i) - g (u i)) =
              (f (u (i + 1)) - f (u i)) - (g (u (i + 1)) - g (u i)) := by abel
          rw [this]
          exact norm_sub_le _ _
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal htri
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-! ### Continuous Rigid Motions of a Unit Segment -/

/-- A continuous (Lipschitz-reparametrized) rigid motion of a unit segment in $\mathbb{R}^d$
transforming $A_0 B_0$ at $t = 0$ into $A_1 B_1$ at $t = 1$
(`On_Ulam_s_segment_motion_problem.tex:106-119`). -/
structure SegmentMotion {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) where
  /-- Trajectory $A(t)$ of the first endpoint on $[0, 1]$. -/
  A : ℝ → EuclideanSpace ℝ (Fin d)
  /-- Trajectory $B(t)$ of the second endpoint on $[0, 1]$. -/
  B : ℝ → EuclideanSpace ℝ (Fin d)
  /-- Initial position of the first endpoint: $A(0) = A_0$. -/
  A_zero : A 0 = A₀
  /-- Final position of the first endpoint: $A(1) = A₁$. -/
  A_one : A 1 = A₁
  /-- Initial position of the second endpoint: $B(0) = B_0$. -/
  B_zero : B 0 = B₀
  /-- Final position of the second endpoint: $B(1) = B₁$. -/
  B_one : B 1 = B₁
  /-- Rigidity of the unit segment: $\|B(t) - A(t)\| = 1$ for every $t \in [0, 1]$. -/
  unit_dist : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - A t‖ = 1
  /-- Lipschitz regularity of $A(t)$ on $[0, 1]$. -/
  lipschitz_A : ∃ K : ℝ≥0, LipschitzOnWith K A (Icc (0 : ℝ) 1)
  /-- Lipschitz regularity of $B(t)$ on $[0, 1]$. -/
  lipschitz_B : ∃ K : ℝ≥0, LipschitzOnWith K B (Icc (0 : ℝ) 1)

namespace SegmentMotion

variable {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
  (M : SegmentMotion A₀ B₀ A₁ B₁)

attribute [local simp] A_zero A_one B_zero B_one

/-- The direction vector trajectory $u(t) := B(t) - A(t)$ of the moving unit segment
(`On_Ulam_s_segment_motion_problem.tex:109`). -/
def dirVec (t : ℝ) : EuclideanSpace ℝ (Fin d) := M.B t - M.A t

theorem dirVec_apply (t : ℝ) : M.dirVec t = M.B t - M.A t := by rfl

theorem dirVec_def : M.dirVec = fun t ↦ M.B t - M.A t := by rfl

@[simp]
theorem dirVec_zero : M.dirVec 0 = B₀ - A₀ := by simp [dirVec]

@[simp]
theorem dirVec_one : M.dirVec 1 = B₁ - A₁ := by simp [dirVec]

theorem norm_dirVec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖M.dirVec t‖ = 1 :=
  M.unit_dist t ht

include M in
theorem isUnitSegment_left : IsUnitSegment A₀ B₀ := by
  rw [isUnitSegment_iff, ← M.dirVec_zero]; exact M.norm_dirVec ⟨le_rfl, zero_le_one⟩

include M in
theorem isUnitSegment_right : IsUnitSegment A₁ B₁ := by
  rw [isUnitSegment_iff, ← M.dirVec_one]; exact M.norm_dirVec ⟨zero_le_one, le_rfl⟩

theorem lipschitz_dirVec : ∃ K : ℝ≥0, LipschitzOnWith K M.dirVec (Icc (0 : ℝ) 1) := by
  rcases M.lipschitz_A with ⟨KA, hKA⟩
  rcases M.lipschitz_B with ⟨KB, hKB⟩
  refine ⟨KB + KA, ?_⟩
  intro x hx y hy
  rw [edist_dist, dist_eq_norm]
  have hA := hKA hx hy; have hB := hKB hx hy
  rw [edist_dist, dist_eq_norm] at hA hB
  have htri : ‖M.dirVec x - M.dirVec y‖ ≤ ‖M.B x - M.B y‖ + ‖M.A x - M.A y‖ := by
    have : M.dirVec x - M.dirVec y = (M.B x - M.B y) - (M.A x - M.A y) := by
      simp [dirVec]; abel
    rw [this]; exact norm_sub_le _ _
  calc ENNReal.ofReal ‖M.dirVec x - M.dirVec y‖
      ≤ ENNReal.ofReal (‖M.B x - M.B y‖ + ‖M.A x - M.A y‖) :=
        ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal ‖M.B x - M.B y‖ + ENNReal.ofReal ‖M.A x - M.A y‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ KB * edist x y + KA * edist x y := add_le_add hB hA
    _ = ↑(KB + KA) * edist x y := by push_cast; ring

theorem continuousOn_A : ContinuousOn M.A (Icc (0 : ℝ) 1) :=
  continuousOn_of_lipschitz M.lipschitz_A

theorem continuousOn_B : ContinuousOn M.B (Icc (0 : ℝ) 1) :=
  continuousOn_of_lipschitz M.lipschitz_B

theorem continuousOn_dirVec : ContinuousOn M.dirVec (Icc (0 : ℝ) 1) :=
  continuousOn_of_lipschitz M.lipschitz_dirVec

theorem boundedVariationOn_A : BoundedVariationOn M.A (Icc (0 : ℝ) 1) :=
  boundedVariationOn_of_lipschitz M.lipschitz_A

theorem boundedVariationOn_B : BoundedVariationOn M.B (Icc (0 : ℝ) 1) :=
  boundedVariationOn_of_lipschitz M.lipschitz_B

theorem boundedVariationOn_dirVec : BoundedVariationOn M.dirVec (Icc (0 : ℝ) 1) :=
  boundedVariationOn_of_lipschitz M.lipschitz_dirVec

theorem absolutelyContinuousOnInterval_A : AbsolutelyContinuousOnInterval M.A 0 1 :=
  absolutelyContinuousOnInterval_of_lipschitz M.lipschitz_A

theorem absolutelyContinuousOnInterval_B : AbsolutelyContinuousOnInterval M.B 0 1 :=
  absolutelyContinuousOnInterval_of_lipschitz M.lipschitz_B

theorem absolutelyContinuousOnInterval_dirVec : AbsolutelyContinuousOnInterval M.dirVec 0 1 :=
  absolutelyContinuousOnInterval_of_lipschitz M.lipschitz_dirVec

/-- The total endpoint trajectory length $L(A_0 B_0, A_1 B_1) := L(A) + L(B)$
(`On_Ulam_s_segment_motion_problem.tex:113`). -/
noncomputable def totalLength : ℝ := trajectoryLength M.A + trajectoryLength M.B

theorem totalLength_def : M.totalLength = trajectoryLength M.A + trajectoryLength M.B := by rfl

theorem totalLength_nonneg : 0 ≤ M.totalLength :=
  add_nonneg (trajectoryLength_nonneg M.A) (trajectoryLength_nonneg M.B)

/-- The endpoint-displacement lower bound $L(A_0 B_0, A_1 B_1) \ge |A_0 A_1| + |B_0 B_1|$
(`On_Ulam_s_segment_motion_problem.tex:125`). -/
theorem displacement_le_totalLength :
    ‖A₁ - A₀‖ + ‖B₁ - B₀‖ ≤ M.totalLength := by
  rw [totalLength_def]
  have hA := norm_sub_le_trajectoryLength M.boundedVariationOn_A
  have hB := norm_sub_le_trajectoryLength M.boundedVariationOn_B
  rw [M.A_zero, M.A_one] at hA
  rw [M.B_zero, M.B_one] at hB
  exact add_le_add hA hB

theorem totalLength_eq_integral_norm_deriv :
    M.totalLength = ∫ t in (0 : ℝ)..1, (‖deriv M.A t‖ + ‖deriv M.B t‖) := by
  rw [totalLength_def, trajectoryLength_eq_integral_norm_deriv M.lipschitz_A,
    trajectoryLength_eq_integral_norm_deriv M.lipschitz_B]
  have hA : IntervalIntegrable (fun t ↦ ‖deriv M.A t‖) volume 0 1 :=
    M.absolutelyContinuousOnInterval_A.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hB : IntervalIntegrable (fun t ↦ ‖deriv M.B t‖) volume 0 1 :=
    M.absolutelyContinuousOnInterval_B.intervalIntegrable_deriv_of_finiteDimensional.norm
  exact (intervalIntegral.integral_add hA hB).symm

theorem trajectoryLength_dirVec_le_totalLength :
    trajectoryLength M.dirVec ≤ M.totalLength := by
  rw [totalLength_def, trajectoryLength_def, trajectoryLength_def, trajectoryLength_def]
  have htopA : eVariationOn M.A (Icc (0 : ℝ) 1) ≠ ⊤ := M.boundedVariationOn_A
  have htopB : eVariationOn M.B (Icc (0 : ℝ) 1) ≠ ⊤ := M.boundedVariationOn_B
  rw [← ENNReal.toReal_add htopA htopB]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htopA, htopB⟩) ?_
  rw [add_comm (eVariationOn M.A _)]
  exact eVariationOn_sub_le M.B M.A (Icc (0 : ℝ) 1)

end SegmentMotion

/-! ### Spherical Arc-Length Lower Bound and Angular Lower Bound -/

private lemma inner_self_deriv_eq_zero_of_norm_eq_one {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hu : ∀ s ∈ Icc a b, ‖u s‖ = 1) (ht : t ∈ Ioo a b) (hd : DifferentiableAt ℝ u t) :
    ⟪u t, deriv u t⟫ = 0 := by
  have h1 : HasDerivAt (fun s ↦ ⟪u s, u s⟫) (2 * ⟪u t, deriv u t⟫) t := by
    have h := hd.hasDerivAt.inner ℝ hd.hasDerivAt
    have h' : ⟪u t, deriv u t⟫ + ⟪deriv u t, u t⟫ = 2 * ⟪u t, deriv u t⟫ := by
      rw [real_inner_comm (deriv u t) (u t)]
      ring
    rwa [h'] at h
  have hconst : (fun s ↦ ⟪u s, u s⟫) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [real_inner_self_eq_norm_sq, hu s hs, one_pow]
  have h2 : HasDerivAt (fun s ↦ ⟪u s, u s⟫) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst
  have huniq := h1.unique h2
  linarith

private lemma abs_inner_deriv_le_sqrt_mul_norm_deriv {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : ‖u₀‖ = 1)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b t : ℝ}
    (hu : ∀ s ∈ Icc a b, ‖u s‖ = 1) (ht : t ∈ Ioo a b) (hd : DifferentiableAt ℝ u t) :
    |⟪u₀, deriv u t⟫| ≤ √(1 - ⟪u₀, u t⟫ ^ 2) * ‖deriv u t‖ := by
  have horth : ⟪u t, deriv u t⟫ = 0 := inner_self_deriv_eq_zero_of_norm_eq_one hu ht hd
  have hut : ‖u t‖ = 1 := hu t (Ioo_subset_Icc_self ht)
  have hproj : ⟪u₀, deriv u t⟫ = ⟪u₀ - ⟪u₀, u t⟫ • u t, deriv u t⟫ := by
    rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
  rw [hproj]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hsq : ‖u₀ - ⟪u₀, u t⟫ • u t‖ ^ 2 = 1 - ⟪u₀, u t⟫ ^ 2 := by
    rw [norm_sub_sq_real, hu₀, one_pow, real_inner_smul_right, norm_smul, hut, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma lipschitzOnWith_arccos_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K Real.arccos (Icc (-c) c) := by
  have hpos_den : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  set Ka : ℝ≥0 := ⟨(√(1 - c ^ 2))⁻¹, inv_nonneg.mpr hpos_den.le⟩
  refine ⟨Ka, ?_⟩
  refine (convex_Icc (-c) c).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
  · intro x hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (Real.hasDerivAt_arccos hx'.1.ne' hx'.2.ne).differentiableAt
  · intro x hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (Real.hasDerivAt_arccos hx'.1.ne' hx'.2.ne).deriv, one_div, abs_neg, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    change (√(1 - x ^ 2))⁻¹ ≤ (√(1 - c ^ 2))⁻¹
    refine inv_anti₀ hpos_den (Real.sqrt_le_sqrt ?_)
    have hsq : x ^ 2 ≤ c ^ 2 := by
      rw [sq_le_sq, abs_of_pos hc0, abs_le]
      exact hx
    linarith

private lemma arccos_mul_inner_sub_le_integral_norm_deriv {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hlt : a < b)
    (hlip : ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b))
    (hunit : ∀ t ∈ Icc a b, ‖u t‖ = 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Real.arccos (c * ⟪u a, u b⟫) - Real.arccos c ≤ ∫ t in a..b, ‖deriv u t‖ := by
  have hab : a ≤ b := hlt.le
  have hua : ‖u a‖ = 1 := hunit a ⟨le_rfl, hab⟩
  have hac_u : AbsolutelyContinuousOnInterval u a b :=
    absolutelyContinuousOnInterval_of_lipschitzOn hab hlip
  have hbv_u : BoundedVariationOn u (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact boundedVariationOn_of_lipschitzOn hab hlip
  have hint_u : IntervalIntegrable (fun t ↦ ‖deriv u t‖) volume a b :=
    hac_u.intervalIntegrable_deriv_of_finiteDimensional.norm
  let s : ℝ → ℝ := fun t ↦ c * ⟪u a, u t⟫
  let g : ℝ → ℝ := Real.arccos ∘ s
  have hs_bound : ∀ t ∈ Icc a b, |s t| ≤ c := by
    intro t ht
    dsimp [s]
    rw [abs_mul, abs_of_pos hc0]
    have hin : |⟪u a, u t⟫| ≤ 1 := by
      simpa [hua, hunit t ht] using abs_real_inner_le_norm (u a) (u t)
    nlinarith
  have hs_mem : ∀ t ∈ Icc a b, s t ∈ Ioo (-1 : ℝ) 1 := by
    intro t ht
    have hb := hs_bound t ht
    rw [abs_le] at hb
    exact ⟨by linarith, by linarith⟩
  have hlip_s : ∃ Ks : ℝ≥0, LipschitzOnWith Ks s (Icc a b) := by
    rcases hlip with ⟨Ku, hKu⟩
    set cc : ℝ≥0 := ⟨c, hc0.le⟩
    refine ⟨cc * Ku, ?_⟩
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    have hxy := hKu hx hy
    rw [edist_dist, dist_eq_norm] at hxy
    have hdiff : |s x - s y| ≤ c * ‖u x - u y‖ := by
      have : s x - s y = c * ⟪u a, u x - u y⟫ := by
        dsimp [s]; rw [inner_sub_right]; ring
      rw [this, abs_mul, abs_of_pos hc0]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      simpa [hua] using abs_real_inner_le_norm (u a) (u x - u y)
    calc ENNReal.ofReal |s x - s y|
        ≤ ENNReal.ofReal (c * ‖u x - u y‖) := ENNReal.ofReal_le_ofReal hdiff
      _ = ENNReal.ofReal c * ENNReal.ofReal ‖u x - u y‖ := ENNReal.ofReal_mul hc0.le
      _ ≤ ENNReal.ofReal c * (Ku * edist x y) := by gcongr
      _ = ↑(cc * Ku) * edist x y := by
          rw [ENNReal.ofReal_eq_coe_nnreal hc0.le, ENNReal.coe_mul, mul_assoc]
          rfl
  have hlip_g : ∃ Kg : ℝ≥0, LipschitzOnWith Kg g (Icc a b) := by
    rcases hlip_s with ⟨Ks, hKs⟩
    rcases lipschitzOnWith_arccos_Icc hc0 hc1 with ⟨Ka, hKa⟩
    refine ⟨Ka * Ks, hKa.comp hKs fun t ht ↦ abs_le.mp (hs_bound t ht)⟩
  have hac_g : AbsolutelyContinuousOnInterval g a b := by
    rcases hlip_g with ⟨Kg, hKg⟩
    have hKg' : LipschitzOnWith Kg g (uIcc a b) := by rwa [uIcc_of_le hab]
    exact hKg'.absolutelyContinuousOnInterval
  have hderiv_g : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t →
      HasDerivAt g (-(1 / √(1 - (s t) ^ 2)) * (c * ⟪u a, deriv u t⟫)) t := by
    intro t ht hd
    have hst := hs_mem t (Ioo_subset_Icc_self ht)
    have hs_d : HasDerivAt s (c * ⟪u a, deriv u t⟫) t := by
      have h0 : HasDerivAt (fun τ ↦ ⟪u a, u τ⟫) ⟪u a, deriv u t⟫ t := by
        simpa using (hasDerivAt_const t (u a)).inner ℝ hd.hasDerivAt
      exact h0.const_mul c
    have ha_d : HasDerivAt Real.arccos (-(1 / √(1 - (s t) ^ 2))) (s t) :=
      Real.hasDerivAt_arccos hst.1.ne' hst.2.ne
    exact ha_d.comp t hs_d
  have hae_le : deriv g ≤ᵐ[volume.restrict (Icc a b)] fun t ↦ ‖deriv u t‖ := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hbv_u.ae_differentiableAt_of_mem_uIcc,
      (volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b] with t hdu hta htb ht_Icc
    have ht_Ioo' : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_Icc.1 hta.symm, lt_of_le_of_ne ht_Icc.2 htb⟩
    have hd := hdu (by rwa [uIcc_of_le hab])
    rw [(hderiv_g t ht_Ioo' hd).deriv]
    refine (le_abs_self _).trans ?_
    have hst := hs_mem t ht_Icc
    have hden_pos : 0 < √(1 - (s t) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hst.1, hst.2])
    have habs_eq : |-(1 / √(1 - (s t) ^ 2)) * (c * ⟪u a, deriv u t⟫)| =
        c * |⟪u a, deriv u t⟫| / √(1 - (s t) ^ 2) := by
      rw [abs_mul, abs_neg, abs_one_div, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_mul, abs_of_pos hc0]
      ring
    rw [habs_eq, div_le_iff₀ hden_pos]
    have hnum := abs_inner_deriv_le_sqrt_mul_norm_deriv hua hunit ht_Ioo' hd
    have hsq_le : c * √(1 - ⟪u a, u t⟫ ^ 2) ≤ √(1 - (s t) ^ 2) := by
      have h1 : c * √(1 - ⟪u a, u t⟫ ^ 2) = √(c ^ 2 * (1 - ⟪u a, u t⟫ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0.le]
      rw [h1]
      refine Real.sqrt_le_sqrt ?_
      have hsq1 : c ^ 2 ≤ 1 := by nlinarith
      have : (s t) ^ 2 = c ^ 2 * ⟪u a, u t⟫ ^ 2 := by dsimp [s]; ring
      rw [this]
      linarith
    calc c * |⟪u a, deriv u t⟫|
        ≤ c * (√(1 - ⟪u a, u t⟫ ^ 2) * ‖deriv u t‖) :=
          mul_le_mul_of_nonneg_left hnum hc0.le
      _ = ‖deriv u t‖ * (c * √(1 - ⟪u a, u t⟫ ^ 2)) := by ring
      _ ≤ ‖deriv u t‖ * √(1 - (s t) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (norm_nonneg _)
  have hint_g : IntervalIntegrable (deriv g) volume a b :=
    hac_g.intervalIntegrable_deriv
  have hftc : g b - g a = ∫ t in a..b, deriv g t :=
    hac_g.integral_deriv_eq_sub.symm
  have hgb : g b = Real.arccos (c * ⟪u a, u b⟫) := rfl
  have hga : g a = Real.arccos c := by
    dsimp [g, s]
    rw [real_inner_self_eq_norm_sq, hua, one_pow, mul_one]
  rw [← hgb, ← hga, hftc]
  exact intervalIntegral.integral_mono_ae_restrict hab hint_g hint_u hae_le

/-- For any Lipschitz unit-vector curve $u : [a, b] \to \mathbb{R}^d$ ($a \le b$), the unoriented
angle between $u(a)$ and $u(b)$ is bounded above by $\int_a^b \|\dot{u}(t)\|\,dt$. -/
theorem angle_le_integral_norm_deriv_of_unit {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a ≤ b)
    (hlip : ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b))
    (hunit : ∀ t ∈ Icc a b, ‖u t‖ = 1) :
    angle (u a) (u b) ≤ ∫ t in a..b, ‖deriv u t‖ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h0 : u a ≠ 0 := by
      intro h
      have := hunit a ⟨le_rfl, le_rfl⟩
      simp [h] at this
    simp [angle_self h0]
  have hua : ‖u a‖ = 1 := hunit a ⟨le_rfl, hab⟩
  have hub : ‖u b‖ = 1 := hunit b ⟨hab, le_rfl⟩
  have hcont : Continuous
      (fun ε : ℝ ↦ Real.arccos ((1 - ε) * ⟪u a, u b⟫) - Real.arccos (1 - ε)) := by
    fun_prop
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ Real.arccos ((1 - ε) * ⟪u a, u b⟫) - Real.arccos (1 - ε))
      (nhdsWithin 0 (Ioi 0))
      (nhds (Real.arccos ((1 - 0) * ⟪u a, u b⟫) - Real.arccos (1 - 0))) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Real.arccos ((1 - 0) * ⟪u a, u b⟫) - Real.arccos (1 - 0) ≤
      ∫ t in a..b, ‖deriv u t‖ := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact arccos_mul_inner_sub_le_integral_norm_deriv hlt hlip hunit
      (by linarith [hε.2]) (by linarith [hε.1])
  simpa [angle, hua, hub] using hlim

/-- The angular lower bound $L(A_0 B_0, A_1 B_1) \ge |\theta|$
(`On_Ulam_s_segment_motion_problem.tex:150`). -/
theorem SegmentMotion.angle_le_totalLength {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) :
    angle (B₀ - A₀) (B₁ - A₁) ≤ M.totalLength := by
  calc angle (B₀ - A₀) (B₁ - A₁)
      = angle (M.dirVec 0) (M.dirVec 1) := by rw [M.dirVec_zero, M.dirVec_one]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv M.dirVec t‖ :=
        angle_le_integral_norm_deriv_of_unit zero_le_one M.lipschitz_dirVec
          (fun _ ht ↦ M.norm_dirVec ht)
    _ = trajectoryLength M.dirVec :=
        (trajectoryLength_eq_integral_norm_deriv M.lipschitz_dirVec).symm
    _ ≤ M.totalLength := M.trajectoryLength_dirVec_le_totalLength

/-! ### Extremal Angular Motions -/

/-- A motion of a unit segment is an **extremal angular motion** if
$L(A_0 B_0, A_1 B_1) = |\theta|$ (`On_Ulam_s_segment_motion_problem.tex:269-274`). -/
def IsExtremalAngularMotion {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) : Prop :=
  M.totalLength = angle (B₀ - A₀) (B₁ - A₁)

@[simp]
theorem isExtremalAngularMotion_iff {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    {M : SegmentMotion A₀ B₀ A₁ B₁} :
    IsExtremalAngularMotion M ↔ M.totalLength = angle (B₀ - A₀) (B₁ - A₁) := by rfl

theorem isExtremalAngularMotion_def {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) :
    IsExtremalAngularMotion M = (M.totalLength = angle (B₀ - A₀) (B₁ - A₁)) := by rfl

/-! ### Distance Between Lines Containing Two Segments -/

/-- The distance $h \ge 0$ between the affine lines containing $A_0 B_0$ and $A_1 B_1$. -/
noncomputable def lineDist {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ p : ℝ × ℝ, dist (A₀ + p.1 • (B₀ - A₀)) (A₁ + p.2 • (B₁ - A₁))

theorem lineDist_def {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) :
    lineDist A₀ B₀ A₁ B₁ =
      ⨅ p : ℝ × ℝ, dist (A₀ + p.1 • (B₀ - A₀)) (A₁ + p.2 • (B₁ - A₁)) := by rfl

theorem lineDist_nonneg {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lineDist A₀ B₀ A₁ B₁ := by
  rw [lineDist_def]
  exact Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem lineDist_le_dist_param {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    lineDist A₀ B₀ A₁ B₁ ≤ dist (A₀ + s • (B₀ - A₀)) (A₁ + t • (B₁ - A₁)) := by
  rw [lineDist_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ (s, t)

theorem lineDist_le_dist {d : ℕ} {A₀ B₀ A₁ B₁ x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ line[ℝ, A₀, B₀]) (hy : y ∈ line[ℝ, A₁, B₁]) :
    lineDist A₀ B₀ A₁ B₁ ≤ dist x y := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨s, rfl⟩
  rcases hy with ⟨t, rfl⟩
  have hs : AffineMap.lineMap A₀ B₀ s = A₀ + s • (B₀ - A₀) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have ht : AffineMap.lineMap A₁ B₁ t = A₁ + t • (B₁ - A₁) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [hs, ht]
  exact lineDist_le_dist_param A₀ B₀ A₁ B₁ s t

theorem lineDist_le_norm_sub {d : ℕ} (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) :
    lineDist A₀ B₀ A₁ B₁ ≤ ‖A₁ - A₀‖ := by
  refine (lineDist_le_dist (left_mem_affineSpan_pair ℝ A₀ B₀)
    (left_mem_affineSpan_pair ℝ A₁ B₁)).trans_eq ?_
  rw [dist_comm, dist_eq_norm]

/-- For two lines $\ell_0 = A_0 + \mathbb{R}(B_0 - A_0)$ and $\ell_1 = A_1 + \mathbb{R}(B_1 - A_1)$,
`lineDist A₀ B₀ A₁ B₁` equals the norm of the orthogonal residual of $A_1 - A_0$ mod
$W = \mathrm{span}_{\mathbb{R}}\{B_0 - A_0, B_1 - A_1\}$. -/
theorem lineDist_eq_norm_sub_starProjection {d : ℕ}
    (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) :
    lineDist A₀ B₀ A₁ B₁ =
      ‖(A₁ - A₀) -
        (Submodule.span ℝ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))).starProjection
          (A₁ - A₀)‖ := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))
  set v : EuclideanSpace ℝ (Fin d) := A₁ - A₀
  set p : EuclideanSpace ℝ (Fin d) := W.starProjection v
  have hp_mem : p ∈ W := W.starProjection_apply_mem v
  set r : EuclideanSpace ℝ (Fin d) := v - p
  have hr_orth : ∀ u ∈ W, ⟪r, u⟫ = 0 := fun u hu ↦ W.starProjection_inner_eq_zero v u hu
  apply le_antisymm
  · have hp_span : p ∈ Submodule.span ℝ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d))) :=
      hp_mem
    rw [Submodule.mem_span_pair] at hp_span
    rcases hp_span with ⟨s, u, hsu⟩
    refine (lineDist_le_dist_param A₀ B₀ A₁ B₁ s (-u)).trans_eq ?_
    rw [dist_comm, dist_eq_norm]
    congr 1
    simp only [r, v, ← hsu]
    module
  · rw [lineDist_def]
    refine le_ciInf fun st ↦ ?_
    set w : EuclideanSpace ℝ (Fin d) := st.1 • (B₀ - A₀) - st.2 • (B₁ - A₁)
    have hw_mem : w ∈ W := by
      refine W.sub_mem (W.smul_mem st.1 ?_) (W.smul_mem st.2 ?_)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hdiff : (A₁ + st.2 • (B₁ - A₁)) - (A₀ + st.1 • (B₀ - A₀)) = r + (p - w) := by
      simp only [r, v, w]; module
    have horth : ⟪r, p - w⟫ = 0 := hr_orth (p - w) (W.sub_mem hp_mem hw_mem)
    have hsq : dist (A₀ + st.1 • (B₀ - A₀)) (A₁ + st.2 • (B₁ - A₁)) ^ 2 =
        ‖r‖ ^ 2 + ‖p - w‖ ^ 2 := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_add_sq_real, horth, mul_zero, add_zero]
    nlinarith [dist_nonneg (x := A₀ + st.1 • (B₀ - A₀)) (y := A₁ + st.2 • (B₁ - A₁)),
      norm_nonneg r, sq_nonneg ‖p - w‖]

/-- In $\mathbb{R}^d$ with $d \ge 3$, there exists a unit vector $e_z$ orthogonal to both
$B_0 - A_0$ and $B_1 - A_1$ such that
$\langle e_z, A_1 - A_0 \rangle = \mathrm{lineDist}(A_0 B_0, A_1 B_1)$. -/
theorem exists_unit_normal_lineDist {d : ℕ} (hd : 3 ≤ d)
    (A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)) :
    ∃ ez : EuclideanSpace ℝ (Fin d),
      ‖ez‖ = 1 ∧
      ⟪ez, B₀ - A₀⟫ = 0 ∧
      ⟪ez, B₁ - A₁⟫ = 0 ∧
      ⟪ez, A₁ - A₀⟫ = lineDist A₀ B₀ A₁ B₁ ∧
      ⟪ez, B₁ - B₀⟫ = lineDist A₀ B₀ A₁ B₁ := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))
  have hW_le : Module.finrank ℝ W ≤ 2 := by
    classical
    calc Module.finrank ℝ W
        ≤ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card :=
          finrank_span_le_card ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))
      _ ≤ 2 := by
          simpa using Finset.card_insert_le (B₀ - A₀) {B₁ - A₁}
  have hWorth_pos : 0 < Module.finrank ℝ Wᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  set v : EuclideanSpace ℝ (Fin d) := A₁ - A₀
  set p : EuclideanSpace ℝ (Fin d) := W.starProjection v
  have hp_mem : p ∈ W := W.starProjection_apply_mem v
  set r : EuclideanSpace ℝ (Fin d) := v - p
  have hr_orth : ∀ u ∈ W, ⟪r, u⟫ = 0 := fun u hu ↦ W.starProjection_inner_eq_zero v u hu
  have hh_eq : lineDist A₀ B₀ A₁ B₁ = ‖r‖ :=
    lineDist_eq_norm_sub_starProjection A₀ B₀ A₁ B₁
  have hu₀_mem : B₀ - A₀ ∈ W := Submodule.subset_span (by simp)
  have hu₁_mem : B₁ - A₁ ∈ W := Submodule.subset_span (by simp)
  by_cases hr0 : r = 0
  · obtain ⟨w, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hWorth_pos
    have hw_ne' : (w : EuclideanSpace ℝ (Fin d)) ≠ 0 := Subtype.coe_ne_coe.mpr hw_ne
    have hnw : 0 < ‖(w : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr hw_ne'
    have hw_orth : ∀ u ∈ W, ⟪(w : EuclideanSpace ℝ (Fin d)), u⟫ = 0 := by
      intro u hu
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp w.2 u hu
    refine ⟨‖(w : EuclideanSpace ℝ (Fin d))‖⁻¹ • (w : EuclideanSpace ℝ (Fin d)),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
    · rw [real_inner_smul_left, hw_orth _ hu₀_mem, mul_zero]
    · rw [real_inner_smul_left, hw_orth _ hu₁_mem, mul_zero]
    · have hvW : v ∈ W := by
        have : v = p := sub_eq_zero.mp hr0
        rw [this]; exact hp_mem
      rw [hh_eq, hr0, norm_zero, real_inner_smul_left, hw_orth _ hvW, mul_zero]
    · have hvW : v ∈ W := by
        have : v = p := sub_eq_zero.mp hr0
        rw [this]; exact hp_mem
      have hB : B₁ - B₀ = v + (B₁ - A₁) - (B₀ - A₀) := by simp [v]
      have hBW : B₁ - B₀ ∈ W := by rw [hB]; exact W.sub_mem (W.add_mem hvW hu₁_mem) hu₀_mem
      rw [hh_eq, hr0, norm_zero, real_inner_smul_left, hw_orth _ hBW, mul_zero]
  · have hnr : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have h1 : ⟪‖r‖⁻¹ • r, A₁ - A₀⟫ = ‖r‖ := by
      have hvp : v = r + p := by simp [r]
      change ⟪‖r‖⁻¹ • r, v⟫ = ‖r‖
      rw [hvp, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        hr_orth _ hp_mem, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hnr.ne', one_mul]
    refine ⟨‖r‖⁻¹ • r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le), inv_mul_cancel₀ hnr.ne']
    · rw [real_inner_smul_left, hr_orth _ hu₀_mem, mul_zero]
    · rw [real_inner_smul_left, hr_orth _ hu₁_mem, mul_zero]
    · rw [h1, hh_eq]
    · have hB : B₁ - B₀ = (A₁ - A₀) + (B₁ - A₁) - (B₀ - A₀) := by abel
      rw [hB, inner_sub_right, inner_add_right, h1,
        real_inner_smul_left, hr_orth _ hu₁_mem, mul_zero,
        real_inner_smul_left, hr_orth _ hu₀_mem, mul_zero, add_zero, sub_zero, hh_eq]

/-- If `lineDist A₀ B₀ A₁ B₁ = 0`, then the four endpoints $A_0, B_0, A_1, B_1$ are coplanar. -/
theorem coplanar_of_lineDist_eq_zero {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (hh : lineDist A₀ B₀ A₁ B₁ = 0) :
    Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))
  rw [lineDist_eq_norm_sub_starProjection] at hh
  have hvW : A₁ - A₀ ∈ W := by
    have heq : A₁ - A₀ = W.starProjection (A₁ - A₀) := sub_eq_zero.mp (norm_eq_zero.mp hh)
    rw [heq]
    exact W.starProjection_apply_mem (A₁ - A₀)
  rw [coplanar_iff_finrank_le_two]
  have hsub : vectorSpan ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) ≤ W := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : A₀ ∈ ({A₀, B₀, A₁, B₁} : Set _)),
      Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    simp only [mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h
    · rw [h]; simp [W.zero_mem]
    · rw [h]; change B₀ - A₀ ∈ W
      exact Submodule.subset_span (by simp)
    · rw [h]; change A₁ - A₀ ∈ W
      exact hvW
    · rw [h]; change B₁ - A₀ ∈ W
      have : B₁ - A₀ = (A₁ - A₀) + (B₁ - A₁) := by abel
      rw [this]
      exact W.add_mem hvW (Submodule.subset_span (by simp))
  have hW_le : Module.finrank ℝ W ≤ 2 := by
    classical
    calc Module.finrank ℝ W
        ≤ ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card :=
          finrank_span_le_card ({B₀ - A₀, B₁ - A₁} : Set (EuclideanSpace ℝ (Fin d)))
      _ ≤ 2 := by
          simpa using Finset.card_insert_le (B₀ - A₀) {B₁ - A₁}
  exact (Submodule.finrank_mono hsub).trans hW_le

/-! ### Sharper Lower-Bound Functions -/

/-- Minimum length $\ell_{\min}(\theta, r)$ of a curve in $\mathbb{R}^{d-1}$ joining unit vectors
at angle $\theta \in [0, \pi]$ outside the open ball of radius $r \in [0, 1]$
(`On_Ulam_s_segment_motion_problem.tex:613-623`). -/
noncomputable def minPathLength (θ r : ℝ) : ℝ :=
  if θ ≤ 2 * Real.arccos r then
    2 * Real.sin (θ / 2)
  else
    2 * √(1 - r ^ 2) + r * (θ - 2 * Real.arccos r)

theorem minPathLength_def (θ r : ℝ) :
    minPathLength θ r =
      if θ ≤ 2 * Real.arccos r then
        2 * Real.sin (θ / 2)
      else
        2 * √(1 - r ^ 2) + r * (θ - 2 * Real.arccos r) := by rfl

/-- The planar projected minimum length $\ell(\theta, z)$ for a direction curve reaching height $z$
(`On_Ulam_s_segment_motion_problem.tex:397-406`). -/
noncomputable def planarMinLength (θ z : ℝ) : ℝ :=
  if z ≤ Real.sin (|θ| / 2) then
    2 * z + √(1 - z ^ 2) * (|θ| - 2 * Real.arcsin z)
  else
    2 * Real.sin (|θ| / 2)

theorem planarMinLength_def (θ z : ℝ) :
    planarMinLength θ z =
      if z ≤ Real.sin (|θ| / 2) then
        2 * z + √(1 - z ^ 2) * (|θ| - 2 * Real.arcsin z)
      else
        2 * Real.sin (|θ| / 2) := by rfl

/-- The spherical height lower bound $B(\theta, z) := 2\arccos(\sqrt{1 - z^2}\cos(\theta/2))$
(`On_Ulam_s_segment_motion_problem.tex:425`). -/
noncomputable def sphericalHeightBound (θ z : ℝ) : ℝ :=
  2 * Real.arccos (√(1 - z ^ 2) * Real.cos (θ / 2))

theorem sphericalHeightBound_def (θ z : ℝ) :
    sphericalHeightBound θ z = 2 * Real.arccos (√(1 - z ^ 2) * Real.cos (θ / 2)) := by rfl

/-- The sharper angular-height lower bound $F(\theta, h)$ on total endpoint trajectory length
(`On_Ulam_s_segment_motion_problem.tex:389-393`). -/
noncomputable def sharperLowerBound (θ h : ℝ) : ℝ :=
  ⨅ z : Icc (0 : ℝ) 1,
    max (√(4 * (max h (z : ℝ)) ^ 2 + (planarMinLength θ z) ^ 2)) (sphericalHeightBound θ z)

theorem sharperLowerBound_def (θ h : ℝ) :
    sharperLowerBound θ h =
      ⨅ z : Icc (0 : ℝ) 1,
        max (√(4 * (max h (z : ℝ)) ^ 2 + (planarMinLength θ z) ^ 2))
          (sphericalHeightBound θ z) := by rfl

/-- The quantitative angular-height lower bound
$G(\theta, h) := \sqrt{\theta^2 + 4 h^2 \cos^2(\theta/2)}$
(`On_Ulam_s_segment_motion_problem.tex:165-168, 177`). -/
noncomputable def angularHeightLowerBound (θ h : ℝ) : ℝ :=
  √(θ ^ 2 + 4 * h ^ 2 * (Real.cos (θ / 2)) ^ 2)

theorem angularHeightLowerBound_def (θ h : ℝ) :
    angularHeightLowerBound θ h = √(θ ^ 2 + 4 * h ^ 2 * (Real.cos (θ / 2)) ^ 2) := by rfl

end

end Papers.arxiv_2606_23268
