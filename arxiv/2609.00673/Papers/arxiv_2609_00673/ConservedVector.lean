module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.DiscreteFrenet
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete General Helices and Conserved Vectors

Formalization of discrete general helices in $\mathbb{R}^3$, their spherical tangent-indicatrix
characterization, the half-turning conserved-vector ansatz, the Frenet transition and
conserved-vector formulation, and the algebraic compatibility lemma.

## Main declarations

- `Papers.«arxiv-2609.00673».HasHelicalDirection`,
  `Papers.«arxiv-2609.00673».IsDiscreteGeneralHelix`,
  `Papers.«arxiv-2609.00673».IsNonOrthogonalDiscreteGeneralHelix`:
  helical axis directions, discrete general helices, and non-orthogonal discrete general helices.
- `Papers.«arxiv-2609.00673».sphericalPlaneSection`,
  `Papers.«arxiv-2609.00673».isDiscreteGeneralHelix_iff_mem_sphericalPlaneSection`,
  `Papers.«arxiv-2609.00673».sphericalPlaneSection_eq_circle`,
  `Papers.«arxiv-2609.00673».sphericalPlaneSection_eq_singleton_of_abs_eq_one`,
  `Papers.«arxiv-2609.00673».abs_helicalConst_lt_one_of_isFrenetPolygonalCurve`:
  spherical tangent-indicatrix characterization and geometry of spherical plane sections.
- `Papers.«arxiv-2609.00673».halfTurningTan`,
  `Papers.«arxiv-2609.00673».conservedFrameVec`,
  `Papers.«arxiv-2609.00673».IsCompatibleRotationSeq`,
  `Papers.«arxiv-2609.00673».IsCompatibleBinormalCoeffs`:
  half-turning tangent $x_i = \tan(\theta_i / 2)$, conserved-vector ansatz
  $Q_i = T_i - x_i N_i + y_i B_i$, and binormal-coefficient compatibility relations.
- `Papers.«arxiv-2609.00673».conservedFrameVec_succ_eq`,
  `Papers.«arxiv-2609.00673».conservedFrameVec_succ_eq_iff`:
  Frenet transition formulas for $Q_i$.
- `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs`,
  `Papers.«arxiv-2609.00673».isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi`,
  `Papers.«arxiv-2609.00673».isCompatibleBinormalCoeffs_alternating_family`:
  conserved-vector formulation, axis recovery, uniqueness for $\phi_j \neq \pi$, and the
  one-parameter family on the alternating locus $\phi_j = \pi$.
- `Papers.«arxiv-2609.00673».finiteStepLeftQuotient`,
  `Papers.«arxiv-2609.00673».finiteStepRightQuotient`,
  `Papers.«arxiv-2609.00673».compatibleBinormalCoeff`,
  `Papers.«arxiv-2609.00673».isCompatibleRotationSeq_compatibleBinormalCoeff`:
  finite-step quotient construction and compatibility lemma.

## Source correspondence

- Section 3 (`arXiv:2609.00673`):
  - `\label{def:discrete-general-helix}`: `HasHelicalDirection`, `IsDiscreteGeneralHelix`,
    `IsNonOrthogonalDiscreteGeneralHelix`
  - `\label{prop:spherical-characterization}`: `sphericalPlaneSection`,
    `isDiscreteGeneralHelix_iff_mem_sphericalPlaneSection`, `sphericalPlaneSection_eq_circle`,
    `sphericalPlaneSection_zero_eq_greatCircle`,
    `sphericalPlaneSection_eq_singleton_of_abs_eq_one`,
    `abs_helicalConst_lt_one_of_isFrenetPolygonalCurve`
  - `\eqref{eq:x-def}`, `\eqref{eq:Qi}`: `halfTurningTan`, `conservedFrameVec`
  - `\label{lem:Q-transition}` (`\eqref{eq:Q-transition}`, `\eqref{eq:Q-compat1}`,
    `\eqref{eq:Q-compat2}`): `conservedFrameVec_succ_eq`, `conservedFrameVec_succ_eq_iff`
  - `\label{prop:conserved-vector}`:
    `isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs`,
    `isNonOrthogonalDiscreteGeneralHelix_iff_exists_const_conservedFrameVec`,
    `inner_conservedFrameVec_eq_one_of_const`, `helicalDirection_eq_smul_conservedVector`,
    `isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi`,
    `isCompatibleBinormalCoeffs_of_all_torsionAngle_eq_pi_iff`,
    `isCompatibleBinormalCoeffs_alternating_family`
  - `\label{lem:compatibility}` (`\eqref{eq:finite-step}`, `\eqref{eq:y-left}`,
    `\eqref{eq:y-right}`, `\eqref{eq:y-interior}`, `\eqref{eq:compat1}`, `\eqref{eq:compat2}`):
    `finiteStepLeftQuotient`, `finiteStepRightQuotient`, `compatibleBinormalCoeff`,
    `compatibleBinormalCoeff_zero`, `compatibleBinormalCoeff_last`,
    `compatibleBinormalCoeff_interior_left`, `compatibleBinormalCoeff_interior_right`,
    `isCompatibleRotationSeq_compatibleBinormalCoeff`

-/

@[expose] public section

open scoped EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section DiscreteGeneralHelixDefs

/-- A unit vector $U \in \mathbb{R}^3$ is a helical direction for a polygonal curve $P$ if every
unit edge tangent $T_i$ makes a constant inner product $\langle T_i, U \rangle = c$ with $U$. -/
def HasHelicalDirection {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) : Prop :=
  ‖U‖ = 1 ∧ ∃ c : ℝ, ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c

/-- Definitional unfolding of `HasHelicalDirection`. -/
lemma hasHelicalDirection_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) :
    HasHelicalDirection P U ↔ ‖U‖ = 1 ∧ ∃ c : ℝ, ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c :=
  Iff.rfl

/-- A polygonal curve $P$ is a discrete general helix if it admits a helical direction. -/
def IsDiscreteGeneralHelix {n : ℕ} (P : Fin (n + 1) → ℝ³) : Prop :=
  ∃ U : ℝ³, HasHelicalDirection P U

/-- Definitional unfolding of `IsDiscreteGeneralHelix`. -/
lemma isDiscreteGeneralHelix_def {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsDiscreteGeneralHelix P ↔ ∃ U : ℝ³, HasHelicalDirection P U :=
  Iff.rfl

/-- A polygonal curve $P$ is a discrete general helix with a non-orthogonal axis if there exist
a unit vector $U$ and a nonzero constant $c \neq 0$ such that $\langle T_i, U \rangle = c$ for
every edge index $i$. -/
def IsNonOrthogonalDiscreteGeneralHelix {n : ℕ} (P : Fin (n + 1) → ℝ³) : Prop :=
  ∃ U : ℝ³, ‖U‖ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c

/-- Definitional unfolding of `IsNonOrthogonalDiscreteGeneralHelix`. -/
lemma isNonOrthogonalDiscreteGeneralHelix_def {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      ∃ U : ℝ³, ‖U‖ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c :=
  Iff.rfl

/-- Negating a unit vector preserves the property of being a helical direction. -/
theorem hasHelicalDirection_neg {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) :
    HasHelicalDirection P (-U) ↔ HasHelicalDirection P U := by
  constructor
  · rintro ⟨hU, c, hc⟩
    refine ⟨by simpa [norm_neg] using hU, -c, fun i => ?_⟩
    simpa [inner_neg_right, neg_eq_iff_eq_neg] using hc i
  · rintro ⟨hU, c, hc⟩
    refine ⟨by simpa [norm_neg] using hU, -c, fun i => ?_⟩
    simp [inner_neg_right, hc i]

/-- Every non-orthogonal discrete general helix is a discrete general helix. -/
theorem isDiscreteGeneralHelix_of_isNonOrthogonalDiscreteGeneralHelix {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hP : IsNonOrthogonalDiscreteGeneralHelix P) :
    IsDiscreteGeneralHelix P := by
  rcases hP with ⟨U, hU, c, -, hc⟩
  exact ⟨U, hU, c, hc⟩

/-- A non-orthogonal helical direction can always be oriented so that the inner-product constant
$c$ is strictly positive. -/
theorem exists_positive_helical_direction_of_isNonOrthogonalDiscreteGeneralHelix {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hP : IsNonOrthogonalDiscreteGeneralHelix P) :
    ∃ U : ℝ³, ‖U‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c := by
  rcases hP with ⟨U, hU, c, hc0, hc⟩
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · refine ⟨-U, by simpa [norm_neg] using hU, -c, neg_pos.mpr hneg, fun i => ?_⟩
    simp [inner_neg_right, hc i]
  · exact ⟨U, hU, c, hpos, hc⟩

end DiscreteGeneralHelixDefs

section SphericalCharacterization

/-- The spherical plane section $S^2 \cap \{X \in \mathbb{R}^3 : \langle X, U \rangle = c\}$. -/
noncomputable def sphericalPlaneSection (U : ℝ³) (c : ℝ) : Set ℝ³ :=
  Metric.sphere (0 : ℝ³) 1 ∩ {X : ℝ³ | ⟪X, U⟫ = c}

/-- Definitional unfolding of `sphericalPlaneSection`. -/
lemma sphericalPlaneSection_def (U : ℝ³) (c : ℝ) :
    sphericalPlaneSection U c = Metric.sphere (0 : ℝ³) 1 ∩ {X : ℝ³ | ⟪X, U⟫ = c} :=
  rfl

/-- Membership characterization for `sphericalPlaneSection`. -/
lemma mem_sphericalPlaneSection_iff {U X : ℝ³} {c : ℝ} :
    X ∈ sphericalPlaneSection U c ↔ ‖X‖ = 1 ∧ ⟪X, U⟫ = c := by
  simp [sphericalPlaneSection_def, Set.mem_inter_iff]

/-- **Spherical tangent-indicatrix characterization**: a polygonal curve with nonzero edges is a
discrete general helix if and only if all of its unit edge tangents lie in a spherical plane
section $S^2 \cap \{X : \langle X, U \rangle = c\}$ with $\|U\| = 1$ and $c \in [-1, 1]$. -/
theorem isDiscreteGeneralHelix_iff_mem_sphericalPlaneSection {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : HasNonzeroEdges P) :
    IsDiscreteGeneralHelix P ↔
      ∃ U : ℝ³, ‖U‖ = 1 ∧ ∃ c ∈ Set.Icc (-1 : ℝ) 1,
        ∀ i : Fin n, unitEdgeTangent P i ∈ sphericalPlaneSection U c := by
  constructor
  · rintro ⟨U, hU, c, hc⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨U, hU, 0, ⟨by norm_num, by norm_num⟩, fun i => Fin.elim0 i⟩
    · have hle : |c| ≤ 1 := by
        let i0 : Fin n := ⟨0, hn⟩
        simpa [hc i0, norm_unitEdgeTangent hP i0, hU] using
          abs_real_inner_le_norm (unitEdgeTangent P i0) U
      refine ⟨U, hU, c, abs_le.mp hle, fun i => ?_⟩
      exact mem_sphericalPlaneSection_iff.mpr ⟨norm_unitEdgeTangent hP i, hc i⟩
  · rintro ⟨U, hU, c, -, hc⟩
    exact ⟨U, hU, c, fun i => (mem_sphericalPlaneSection_iff.mp (hc i)).2⟩

/-- For $\|U\| = 1$ and $c \in [-1, 1]$, the spherical plane section consists of all points $X$
in the orthogonal affine hyperplane $\{X : \langle X - cU, U \rangle = 0\}$ at Euclidean distance
$\sqrt{1 - c^2}$ from $cU$. -/
theorem sphericalPlaneSection_eq_circle {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    sphericalPlaneSection U c =
      {X : ℝ³ | ⟪X - c • U, U⟫ = 0 ∧ ‖X - c • U‖ = √(1 - c ^ 2)} := by
  have hUU : ⟪U, U⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hc2 : 0 ≤ 1 - c ^ 2 := by
    have hle : |c| ≤ 1 := abs_le.mpr hc
    have hcsq : c ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg c]
    linarith
  ext X
  simp only [Set.mem_ofPred_eq, mem_sphericalPlaneSection_iff]
  constructor
  · rintro ⟨hX, hXU⟩
    have horth : ⟪X - c • U, U⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hXU, hUU, mul_one, sub_self]
    have hsq : ‖X - c • U‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hX, one_pow]
      have hUX : ⟪U, X⟫ = c := by rw [real_inner_comm, hXU]
      rw [norm_smul, Real.norm_eq_abs, hU, mul_one, sq_abs, hUX, hXU]
      ring
    refine ⟨horth, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg (X - c • U)), hsq]
  · rintro ⟨horth, hdist⟩
    have hXU : ⟪X, U⟫ = c := by
      rw [inner_sub_left, real_inner_smul_left, hUU, mul_one, sub_eq_zero] at horth
      exact horth
    have hUX : ⟪U, X - c • U⟫ = 0 := by rw [real_inner_comm]; exact horth
    have hsq : ‖X‖ ^ 2 = 1 := by
      have hdecomp : X = (X - c • U) + c • U := (sub_add_cancel X (c • U)).symm
      rw [hdecomp, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hdist, Real.sq_sqrt hc2, hUX, horth]
      rw [norm_smul, Real.norm_eq_abs, hU, mul_one, sq_abs]
      ring
    exact ⟨by nlinarith [norm_nonneg X], hXU⟩

/-- When $c = 0$ and $\|U\| = 1$, `sphericalPlaneSection U 0` is the great circle of unit vectors
orthogonal to $U$. -/
theorem sphericalPlaneSection_zero_eq_greatCircle {U : ℝ³} (hU : ‖U‖ = 1) :
    sphericalPlaneSection U 0 = {X : ℝ³ | ⟪X, U⟫ = 0 ∧ ‖X‖ = 1} := by
  rw [sphericalPlaneSection_eq_circle hU ⟨by norm_num, by norm_num⟩]
  simp

/-- When $0 < |c| < 1$, the circle radius $\sqrt{1 - c^2}$ lies strictly in $(0, 1)$. -/
theorem smallCircle_radius_mem_Ioo {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| < 1) :
    √(1 - c ^ 2) ∈ Set.Ioo 0 1 := by
  have hc2 : c ^ 2 < 1 := by
    have : |c| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg c]) hc1
    simpa [sq_abs] using this
  have hpos : 0 < 1 - c ^ 2 := sub_pos.mpr hc2
  have hlt1 : 1 - c ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_ne_zero hc0)
  exact ⟨Real.sqrt_pos.mpr hpos, by rw [Real.sqrt_lt' one_pos, one_pow]; exact hlt1⟩

/-- Every unit vector $V$ orthogonal to $U$ yields a point $cU + \sqrt{1 - c^2}\,V$ on
`sphericalPlaneSection U c` for $c \in [-1, 1]$. -/
theorem mem_sphericalPlaneSection_add_smul {U V : ℝ³} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hVU : ⟪V, U⟫ = 0) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    c • U + √(1 - c ^ 2) • V ∈ sphericalPlaneSection U c := by
  rw [sphericalPlaneSection_eq_circle hU hc, Set.mem_ofPred_eq, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_left, hVU, mul_zero]
  · rw [norm_smul, hV, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- When $|c| = 1$ and $\|U\| = 1$, the spherical plane section collapses to the singleton
$\{cU\}$. -/
theorem sphericalPlaneSection_eq_singleton_of_abs_eq_one {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ}
    (hc : |c| = 1) : sphericalPlaneSection U c = {c • U} := by
  have hcc : c ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hc.le
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  rw [sphericalPlaneSection_eq_circle hU hcc]
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hc2, sub_self, Real.sqrt_zero, norm_eq_zero,
    sub_eq_zero]
  constructor
  · rintro ⟨-, hX⟩
    exact hX
  · rintro rfl
    exact ⟨by simp, rfl⟩

/-- Under Frenet assumptions ($n \ge 2$ and `IsFrenetPolygonalCurve P`), the case $|c| = 1$
cannot occur: every helical direction $(U, c)$ satisfies $|c| < 1$. -/
theorem abs_helicalConst_lt_one_of_isFrenetPolygonalCurve {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ}
    (hc : ∀ i : Fin n, ⟪unitEdgeTangent P i, U⟫ = c) : |c| < 1 := by
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt hn
  let i0 : Fin (n - 1) := ⟨0, hn1⟩
  have hle : |c| ≤ 1 := by
    simpa [hc (prevEdgeIdx i0), norm_unitEdgeTangent hP.hasNonzeroEdges, hU] using
      abs_real_inner_le_norm (unitEdgeTangent P (prevEdgeIdx i0)) U
  refine lt_of_le_of_ne hle ?_
  intro habs
  have hsing := sphericalPlaneSection_eq_singleton_of_abs_eq_one hU habs
  have hprev : unitEdgeTangent P (prevEdgeIdx i0) ∈ sphericalPlaneSection U c :=
    mem_sphericalPlaneSection_iff.mpr
      ⟨norm_unitEdgeTangent hP.hasNonzeroEdges _, hc (prevEdgeIdx i0)⟩
  have hcurr : unitEdgeTangent P (currEdgeIdx i0) ∈ sphericalPlaneSection U c :=
    mem_sphericalPlaneSection_iff.mpr
      ⟨norm_unitEdgeTangent hP.hasNonzeroEdges _, hc (currEdgeIdx i0)⟩
  rw [hsing, Set.mem_singleton_iff] at hprev hcurr
  exact ((isFrenetPolygonalCurve_iff_not_parallel P).mp hP).2 i0 |>.1 (hcurr.trans hprev.symm)

end SphericalCharacterization

section HalfAngleAndAnsatz

/-- The half-turning tangent $x_i = \tan(\theta_i / 2)$ at interior vertex $i$. -/
noncomputable def halfTurningTan {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) : ℝ :=
  Real.tan (turningAngle P i / 2)

/-- Definitional unfolding of `halfTurningTan`. -/
lemma halfTurningTan_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) :
    halfTurningTan P i = Real.tan (turningAngle P i / 2) :=
  rfl

/-- For a Frenet polygonal curve, $x_i = \tan(\theta_i / 2) > 0$ at every interior vertex. -/
theorem halfTurningTan_pos {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (i : Fin (n - 1)) : 0 < halfTurningTan P i := by
  have hθ := turningAngle_mem_Ioo hP i
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (div_lt_div_of_pos_right hθ.2 two_pos)

/-- Half-angle identity $\cos\theta + \tan(\theta/2)\sin\theta = 1$ for $\theta \in (0, \pi)$. -/
theorem cos_add_tan_half_mul_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Real.cos θ + Real.tan (θ / 2) * Real.sin θ = 1 := by
  have hcos : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have h2 : θ = 2 * (θ / 2) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  have htrig : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  field_simp [hcos]
  linear_combination 2 * htrig

/-- Half-angle identity $\sin\theta - \tan(\theta/2)\cos\theta = \tan(\theta/2)$ for
$\theta \in (0, \pi)$. -/
theorem sin_sub_tan_half_mul_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Real.sin θ - Real.tan (θ / 2) * Real.cos θ = Real.tan (θ / 2) := by
  have hcos : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have h2 : θ = 2 * (θ / 2) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

/-- Half-angle identity $(1 - \cos\theta)/\sin\theta = \tan(\theta/2)$ for $\theta \in (0, \pi)$. -/
theorem one_sub_cos_div_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    (1 - Real.cos θ) / Real.sin θ = Real.tan (θ / 2) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hid := cos_add_tan_half_mul_sin hθ
  field_simp [hsin]
  linarith

/-- The conserved-vector ansatz $Q_i = T_i - x_i N_i + y_i B_i$ associated with binormal
coefficients $y : \mathrm{Fin}(n - 1) \to \mathbb{R}$. -/
noncomputable def conservedFrameVec {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) : ℝ³ :=
  unitEdgeTangent P (currEdgeIdx i) - halfTurningTan P i • discreteNormal P i +
    y i • discreteBinormal P i

/-- Definitional unfolding of `conservedFrameVec`. -/
lemma conservedFrameVec_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    conservedFrameVec P y i =
      unitEdgeTangent P (currEdgeIdx i) - halfTurningTan P i • discreteNormal P i +
        y i • discreteBinormal P i :=
  rfl

/-- Inner product of $T_i$ with $Q_i$ equals $1$. -/
@[simp]
theorem inner_currEdgeTangent_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ⟪unitEdgeTangent P (currEdgeIdx i), conservedFrameVec P y i⟫ = 1 := by
  have hf := isRightHandedFrame3_discreteFrame hP i
  rw [conservedFrameVec_def, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, mul_zero, mul_zero,
    sub_zero, add_zero]

/-- Inner product of $N_i$ with $Q_i$ equals $-x_i$. -/
@[simp]
theorem inner_discreteNormal_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ⟪discreteNormal P i, conservedFrameVec P y i⟫ = -halfTurningTan P i := by
  have hf := isRightHandedFrame3_discreteFrame hP i
  rw [conservedFrameVec_def, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b, mul_one, mul_zero,
    zero_sub, add_zero]

/-- Inner product of $B_i$ with $Q_i$ equals $y_i$. -/
@[simp]
theorem inner_discreteBinormal_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ⟪discreteBinormal P i, conservedFrameVec P y i⟫ = y i := by
  have hf := isRightHandedFrame3_discreteFrame hP i
  rw [conservedFrameVec_def, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b, mul_zero, mul_one,
    sub_zero, zero_add]

/-- Inner product of the incoming tangent $T_{i-1}$ with $Q_i$ equals $1$. -/
@[simp]
theorem inner_prevEdgeTangent_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ⟪unitEdgeTangent P (prevEdgeIdx i), conservedFrameVec P y i⟫ = 1 := by
  rw [prev_unitEdgeTangent_eq hP i, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_currEdgeTangent_conservedFrameVec hP y i, inner_discreteNormal_conservedFrameVec hP y i,
    mul_one, mul_neg, sub_neg_eq_add, mul_comm (Real.sin (turningAngle P i))]
  exact cos_add_tan_half_mul_sin (turningAngle_mem_Ioo hP i)

/-- Squared Euclidean norm of $Q_i$: $\|Q_i\|^2 = 1 + x_i^2 + y_i^2$. -/
theorem norm_sq_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ‖conservedFrameVec P y i‖ ^ 2 = 1 + halfTurningTan P i ^ 2 + y i ^ 2 := by
  have hf := isRightHandedFrame3_discreteFrame hP i
  rw [← real_inner_self_eq_norm_sq, conservedFrameVec_def]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b,
    hf.inner_n_t, hf.inner_n_n, hf.inner_n_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
  ring

/-- Abstract compatibility relations for coefficients $(x_i, y_i)$ under planar rotations by
angles $\phi_j$: $-x_j = x_{j+1} \cos\phi_j - y_{j+1}\sin\phi_j$ and
$y_j = x_{j+1}\sin\phi_j + y_{j+1}\cos\phi_j$. -/
def IsCompatibleRotationSeq {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (y : Fin (n - 1) → ℝ) : Prop :=
  ∀ j : Fin (n - 2),
    -x (prevFrameIdx j) =
        x (currFrameIdx j) * Real.cos (φ j) - y (currFrameIdx j) * Real.sin (φ j) ∧
      y (prevFrameIdx j) =
        x (currFrameIdx j) * Real.sin (φ j) + y (currFrameIdx j) * Real.cos (φ j)

/-- Definitional unfolding of `IsCompatibleRotationSeq`. -/
lemma isCompatibleRotationSeq_def {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (y : Fin (n - 1) → ℝ) :
    IsCompatibleRotationSeq x φ y ↔
      ∀ j : Fin (n - 2),
        -x (prevFrameIdx j) =
            x (currFrameIdx j) * Real.cos (φ j) - y (currFrameIdx j) * Real.sin (φ j) ∧
          y (prevFrameIdx j) =
            x (currFrameIdx j) * Real.sin (φ j) + y (currFrameIdx j) * Real.cos (φ j) :=
  Iff.rfl

/-- Binormal coefficients $y$ satisfy the discrete helix compatibility equations for $P$ when
they satisfy `IsCompatibleRotationSeq (halfTurningTan P) (torsionAngle P) y`. -/
def IsCompatibleBinormalCoeffs {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ) : Prop :=
  IsCompatibleRotationSeq (halfTurningTan P) (torsionAngle P) y

/-- Definitional unfolding of `IsCompatibleBinormalCoeffs`. -/
lemma isCompatibleBinormalCoeffs_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (y : Fin (n - 1) → ℝ) :
    IsCompatibleBinormalCoeffs P y ↔
      ∀ j : Fin (n - 2),
        -halfTurningTan P (prevFrameIdx j) =
            halfTurningTan P (currFrameIdx j) * Real.cos (torsionAngle P j) -
              y (currFrameIdx j) * Real.sin (torsionAngle P j) ∧
          y (prevFrameIdx j) =
            halfTurningTan P (currFrameIdx j) * Real.sin (torsionAngle P j) +
              y (currFrameIdx j) * Real.cos (torsionAngle P j) :=
  Iff.rfl

/-- **Frenet transition for the conserved-vector ansatz**: expression of $Q_{j+1}$ in the
preceding Frenet frame $(T_j, N_j, B_j)$, valid for all torsion angles including $\phi_j = \pi$. -/
theorem conservedFrameVec_succ_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (j : Fin (n - 2)) :
    conservedFrameVec P y (currFrameIdx j) =
      unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)) +
        (halfTurningTan P (currFrameIdx j) * Real.cos (torsionAngle P j) -
            y (currFrameIdx j) * Real.sin (torsionAngle P j)) •
          discreteNormal P (prevFrameIdx j) +
        (halfTurningTan P (currFrameIdx j) * Real.sin (torsionAngle P j) +
            y (currFrameIdx j) * Real.cos (torsionAngle P j)) •
          discreteBinormal P (prevFrameIdx j) := by
  have hθ := turningAngle_mem_Ioo hP (currFrameIdx j)
  have h1 := cos_add_tan_half_mul_sin hθ
  have h2 := sin_sub_tan_half_mul_cos hθ
  change Real.cos (turningAngle P (currFrameIdx j)) +
      halfTurningTan P (currFrameIdx j) * Real.sin (turningAngle P (currFrameIdx j)) = 1 at h1
  change Real.sin (turningAngle P (currFrameIdx j)) -
      halfTurningTan P (currFrameIdx j) * Real.cos (turningAngle P (currFrameIdx j)) =
      halfTurningTan P (currFrameIdx j) at h2
  rw [conservedFrameVec_def, curr_unitEdgeTangent_succ_eq hP j, discreteNormal_succ_eq hP j,
    discreteBinormal_succ_eq hP j]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination
    (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))).ofLp k * h1 +
      (Real.cos (torsionAngle P j) * (discreteNormal P (prevFrameIdx j)).ofLp k) * h2 +
      (Real.sin (torsionAngle P j) * (discreteBinormal P (prevFrameIdx j)).ofLp k) * h2

/-- Equivalence between $Q_{j+1} = Q_j$ and the two algebraic compatibility relations at step $j$,
valid for all torsion angles including $\phi_j = \pi$. -/
theorem conservedFrameVec_succ_eq_iff {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) (j : Fin (n - 2)) :
    conservedFrameVec P y (currFrameIdx j) = conservedFrameVec P y (prevFrameIdx j) ↔
      (-halfTurningTan P (prevFrameIdx j) =
          halfTurningTan P (currFrameIdx j) * Real.cos (torsionAngle P j) -
            y (currFrameIdx j) * Real.sin (torsionAngle P j) ∧
        y (prevFrameIdx j) =
          halfTurningTan P (currFrameIdx j) * Real.sin (torsionAngle P j) +
            y (currFrameIdx j) * Real.cos (torsionAngle P j)) := by
  constructor
  · intro heq
    have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
    have hN : ⟪discreteNormal P (prevFrameIdx j), conservedFrameVec P y (currFrameIdx j)⟫ =
        ⟪discreteNormal P (prevFrameIdx j), conservedFrameVec P y (prevFrameIdx j)⟫ := by
      rw [heq]
    have hB : ⟪discreteBinormal P (prevFrameIdx j), conservedFrameVec P y (currFrameIdx j)⟫ =
        ⟪discreteBinormal P (prevFrameIdx j), conservedFrameVec P y (prevFrameIdx j)⟫ := by
      rw [heq]
    rw [conservedFrameVec_succ_eq hP y j, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b, mul_one, mul_zero,
      zero_add, add_zero, inner_discreteNormal_conservedFrameVec hP y (prevFrameIdx j)] at hN
    rw [conservedFrameVec_succ_eq hP y j, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b, mul_zero, mul_one,
      zero_add, zero_add, inner_discreteBinormal_conservedFrameVec hP y (prevFrameIdx j)] at hB
    exact ⟨hN.symm, hB.symm⟩
  · rintro ⟨h1, h2⟩
    rw [conservedFrameVec_succ_eq hP y j, conservedFrameVec_def, ← h1, ← h2, neg_smul,
      ← sub_eq_add_neg]

end HalfAngleAndAnsatz

section ConservedVectorCharacterization

private lemma conservedFrameVec_const_of_isCompatibleBinormalCoeffs {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {y : Fin (n - 1) → ℝ}
    (hy : IsCompatibleBinormalCoeffs P y) (hn1 : 0 < n - 1) (i : Fin (n - 1)) :
    conservedFrameVec P y i = conservedFrameVec P y ⟨0, hn1⟩ := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
    let j : Fin (n - 2) := ⟨m, by omega⟩
    have hj_curr : (⟨m + 1, hm⟩ : Fin (n - 1)) = currFrameIdx j := rfl
    have hj_prev : prevFrameIdx j = ⟨m, hm0⟩ := rfl
    rw [hj_curr, (conservedFrameVec_succ_eq_iff hP y j).mpr (hy j), hj_prev]
    exact ih hm0

/-- For a Frenet polygonal curve with $n \ge 2$, binormal coefficients satisfy the compatibility
relations if and only if the vector $Q_i = T_i - x_i N_i + y_i B_i$ is independent of $i$. -/
theorem isCompatibleBinormalCoeffs_iff_const_conservedFrameVec {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) (y : Fin (n - 1) → ℝ) :
    IsCompatibleBinormalCoeffs P y ↔ ∃ Q : ℝ³, ∀ i : Fin (n - 1), conservedFrameVec P y i = Q := by
  constructor
  · intro hy
    have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt hn
    exact ⟨conservedFrameVec P y ⟨0, hn1⟩,
      conservedFrameVec_const_of_isCompatibleBinormalCoeffs hP hy hn1⟩
  · rintro ⟨Q, hQ⟩ j
    exact (conservedFrameVec_succ_eq_iff hP y j).mp ((hQ (currFrameIdx j)).trans (hQ _).symm)

/-- When $Q_i = Q$ is constant across all interior frames, $\langle Q, T_k \rangle = 1$ for
every edge $k$, including $k = 0$. -/
theorem inner_conservedFrameVec_eq_one_of_const {n : ℕ} (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {y : Fin (n - 1) → ℝ} {Q : ℝ³}
    (hQ : ∀ i : Fin (n - 1), conservedFrameVec P y i = Q) (k : Fin n) :
    ⟪Q, unitEdgeTangent P k⟫ = 1 := by
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt hn
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hk_eq : k = prevEdgeIdx ⟨0, hn1⟩ := Fin.ext (by simp [hk0])
    rw [hk_eq, ← hQ ⟨0, hn1⟩, real_inner_comm]
    exact inner_prevEdgeTangent_conservedFrameVec hP y ⟨0, hn1⟩
  · have hk1 : k.1 - 1 < n - 1 := by omega
    have hk_eq : k = currEdgeIdx ⟨k.1 - 1, hk1⟩ := by ext; simp; omega
    rw [hk_eq, ← hQ ⟨k.1 - 1, hk1⟩, real_inner_comm]
    exact inner_currEdgeTangent_conservedFrameVec hP y ⟨k.1 - 1, hk1⟩

/-- A constant conserved vector $Q$ of a Frenet polygonal curve with $n \ge 2$ is nonzero. -/
theorem conservedFrameVec_ne_zero_of_const {n : ℕ} (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {y : Fin (n - 1) → ℝ} {Q : ℝ³}
    (hQ : ∀ i : Fin (n - 1), conservedFrameVec P y i = Q) : Q ≠ 0 := by
  intro h0
  have h1 := inner_conservedFrameVec_eq_one_of_const hn hP hQ ⟨0, by omega⟩
  rw [h0, inner_zero_left] at h1
  exact zero_ne_one h1

/-- Any non-orthogonal helical direction $(U, c)$ satisfies $U = c Q$, where $Q$ is the conserved
vector; hence the axis line $\mathbb{R}U$ coincides with $\mathbb{R}Q$. -/
theorem helicalDirection_eq_smul_conservedVector {n : ℕ} (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {U : ℝ³} {c : ℝ} (hc0 : c ≠ 0)
    (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) :
    let y : Fin (n - 1) → ℝ := fun i => c⁻¹ * ⟪U, discreteBinormal P i⟫
    (∀ i : Fin (n - 1), conservedFrameVec P y i = c⁻¹ • U) ∧
      ∀ {Q : ℝ³}, (∀ i : Fin (n - 1), conservedFrameVec P y i = Q) →
        U = c • Q ∧ Submodule.span ℝ {U} = Submodule.span ℝ {Q} := by
  intro y
  have hconst : ∀ i : Fin (n - 1), conservedFrameVec P y i = c⁻¹ • U := by
    intro i
    have hf := isRightHandedFrame3_discreteFrame hP i
    have hexp := hf.eq_inner_smul_add U
    have hT : ⟪unitEdgeTangent P (currEdgeIdx i), U⟫ = c := hc (currEdgeIdx i)
    have hN : ⟪discreteNormal P i, U⟫ = -c * halfTurningTan P i := by
      have hprev := hc (prevEdgeIdx i)
      rw [prev_unitEdgeTangent_eq hP i, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hT] at hprev
      have hsin : Real.sin (turningAngle P i) ≠ 0 := (sin_turningAngle_pos hP i).ne'
      have htan := one_sub_cos_div_sin (turningAngle_mem_Ioo hP i)
      change (1 - Real.cos (turningAngle P i)) / Real.sin (turningAngle P i) =
        halfTurningTan P i at htan
      rw [← htan]
      field_simp [hsin]
      linarith
    have hU_eq : U = c • conservedFrameVec P y i := by
      have hB : ⟪discreteBinormal P i, U⟫ = ⟪U, discreteBinormal P i⟫ := real_inner_comm _ _
      rw [hT, hN, hB] at hexp
      rw [conservedFrameVec_def, smul_add, smul_sub, smul_smul, smul_smul]
      have hcy : c * y i = ⟪U, discreteBinormal P i⟫ := mul_inv_cancel_left₀ hc0 _
      rw [hcy]
      simpa [neg_mul, smul_neg, sub_eq_add_neg] using hexp
    rw [hU_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨hconst, fun {Q} hQ => ?_⟩
  have hQeq : Q = c⁻¹ • U := (hQ ⟨0, Nat.sub_pos_of_lt hn⟩).symm.trans (hconst ⟨0, _⟩)
  have hUeq : U = c • Q := by rw [hQeq, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  refine ⟨hUeq, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, hUeq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton Q))
  · rw [Submodule.span_singleton_le_iff_mem, hQeq]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton U))

/-- **Conserved-vector formulation** (equivalence of (a) non-orthogonal discrete general helix and
(b) existence of compatible binormal coefficients). -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      ∃ y : Fin (n - 1) → ℝ, IsCompatibleBinormalCoeffs P y := by
  constructor
  · rintro ⟨U, -, c, hc0, hc⟩
    refine ⟨fun i => c⁻¹ * ⟪U, discreteBinormal P i⟫, ?_⟩
    rw [isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP]
    exact ⟨c⁻¹ • U, (helicalDirection_eq_smul_conservedVector hn hP hc0 hc).1⟩
  · rintro ⟨y, hy⟩
    rw [isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP] at hy
    rcases hy with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := conservedFrameVec_ne_zero_of_const hn hP hQ
    have hnorm : ‖Q‖ ≠ 0 := norm_ne_zero_iff.mpr hQne
    refine ⟨‖Q‖⁻¹ • Q, ?_, ‖Q‖⁻¹, inv_ne_zero hnorm, fun k => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
    · rw [real_inner_smul_right, real_inner_comm,
        inner_conservedFrameVec_eq_one_of_const hn hP hQ k, mul_one]

/-- **Conserved-vector formulation** (equivalence of (a) non-orthogonal discrete general helix and
(c) constancy of the Frenet-frame vector $Q_i = T_i - x_i N_i + y_i B_i$). -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_exists_const_conservedFrameVec {n : ℕ}
    (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      ∃ (y : Fin (n - 1) → ℝ) (Q : ℝ³), ∀ i : Fin (n - 1), conservedFrameVec P y i = Q := by
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn hP]
  exact exists_congr fun y => isCompatibleBinormalCoeffs_iff_const_conservedFrameVec hn hP y

/-- If a constant conserved vector $Q_i = Q$ exists, then $U = Q / \|Q\|$ is a non-orthogonal
helical direction with constant $1 / \|Q\| > 0$. -/
theorem hasHelicalDirection_normalized_conservedVector {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {y : Fin (n - 1) → ℝ} {Q : ℝ³}
    (hQ : ∀ i : Fin (n - 1), conservedFrameVec P y i = Q) :
    ‖‖Q‖⁻¹ • Q‖ = 1 ∧ 0 < ‖Q‖⁻¹ ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, ‖Q‖⁻¹ • Q⟫ = ‖Q‖⁻¹ := by
  have hQne := conservedFrameVec_ne_zero_of_const hn hP hQ
  have hnorm : 0 < ‖Q‖ := norm_pos_iff.mpr hQne
  refine ⟨?_, inv_pos.mpr hnorm, fun k => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm.ne']
  · rw [real_inner_smul_right, real_inner_comm,
      inner_conservedFrameVec_eq_one_of_const hn hP hQ k, mul_one]

private lemma compatible_diff_prev_iff_curr {n : ℕ} {x : Fin (n - 1) → ℝ} {φ : Fin (n - 2) → ℝ}
    {y y' : Fin (n - 1) → ℝ} (hy : IsCompatibleRotationSeq x φ y)
    (hy' : IsCompatibleRotationSeq x φ y') (j : Fin (n - 2)) :
    y (prevFrameIdx j) = y' (prevFrameIdx j) ↔ y (currFrameIdx j) = y' (currFrameIdx j) := by
  have h1 : (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.sin (φ j) = 0 := by
    linarith [(hy j).1, (hy' j).1]
  have h2 : y (prevFrameIdx j) - y' (prevFrameIdx j) =
      (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.cos (φ j) := by
    linarith [(hy j).2, (hy' j).2]
  constructor
  · intro hp
    have hcos : (y (currFrameIdx j) - y' (currFrameIdx j)) * Real.cos (φ j) = 0 := by
      linarith [hp, h2]
    have htrig := Real.sin_sq_add_cos_sq (φ j)
    have hsq : y (currFrameIdx j) - y' (currFrameIdx j) = 0 := by
      linear_combination -(y (currFrameIdx j) - y' (currFrameIdx j)) * htrig +
        Real.sin (φ j) * h1 + Real.cos (φ j) * hcos
    linarith
  · intro hc
    have : y (prevFrameIdx j) - y' (prevFrameIdx j) = 0 := by
      rw [hc, sub_self, zero_mul] at h2; exact h2
    linarith

/-- If at least one torsion angle $\phi_{j_0} \neq \pi$, any compatible binormal coefficient
sequence $y$ is unique. -/
theorem isCompatibleBinormalCoeffs_unique_of_torsionAngle_ne_pi {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {y y' : Fin (n - 1) → ℝ}
    (hy : IsCompatibleBinormalCoeffs P y) (hy' : IsCompatibleBinormalCoeffs P y')
    {j₀ : Fin (n - 2)} (hφ0 : torsionAngle P j₀ ≠ π) : y = y' := by
  have hsin0 : Real.sin (torsionAngle P j₀) ≠ 0 := by
    intro hs0
    have hmem := torsionAngle_mem_Ioc P j₀
    have hzero : torsionAngle P j₀ = 0 := by
      rcases lt_trichotomy (torsionAngle P j₀) 0 with hlt | heq | hgt
      · have hneg : Real.sin (-(torsionAngle P j₀)) = 0 := by rw [Real.sin_neg, hs0, neg_zero]
        have hpos : 0 < Real.sin (-(torsionAngle P j₀)) :=
          Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr hlt, by linarith [hmem.1]⟩
        linarith
      · exact heq
      · have hpos : 0 < Real.sin (torsionAngle P j₀) :=
          Real.sin_pos_of_mem_Ioo ⟨hgt, lt_of_le_of_ne hmem.2 hφ0⟩
        linarith
    have h1 := (hy j₀).1
    rw [hzero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at h1
    have hx1 := halfTurningTan_pos hP (prevFrameIdx j₀)
    have hx2 := halfTurningTan_pos hP (currFrameIdx j₀)
    linarith
  have hj0 : y (currFrameIdx j₀) = y' (currFrameIdx j₀) := by
    have hdiff : (y (currFrameIdx j₀) - y' (currFrameIdx j₀)) *
        Real.sin (torsionAngle P j₀) = 0 := by
      linarith [(hy j₀).1, (hy' j₀).1]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hsin0
  have heq_right : ∀ (k : ℕ) (hk : k < n - 1), j₀.1 + 1 ≤ k → y ⟨k, hk⟩ = y' ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ hle; omega
    | succ k ih =>
      intro hk hle
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · have hfin : (⟨k + 1, hk⟩ : Fin (n - 1)) = currFrameIdx j₀ := Fin.ext heq.symm
        rw [hfin]
        exact hj0
      · have hk0 : k < n - 1 := Nat.lt_of_succ_lt hk
        let j : Fin (n - 2) := ⟨k, by omega⟩
        have ihk := ih hk0 (by omega)
        exact ((compatible_diff_prev_iff_curr hy hy' j).mp ihk)
  have heq_left : ∀ (d : ℕ) (hk : d ≤ j₀.1 + 1),
      ∀ hlt : j₀.1 + 1 - d < n - 1, y ⟨j₀.1 + 1 - d, hlt⟩ = y' ⟨j₀.1 + 1 - d, hlt⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ hlt
      have hfin : (⟨j₀.1 + 1 - 0, hlt⟩ : Fin (n - 1)) = currFrameIdx j₀ := rfl
      rw [hfin]
      exact hj0
    | succ d ih =>
      intro hk hlt
      have hk' : d ≤ j₀.1 + 1 := Nat.le_of_succ_le hk
      have hlt' : j₀.1 + 1 - d < n - 1 := by omega
      let j : Fin (n - 2) := ⟨j₀.1 + 1 - (d + 1), by omega⟩
      have hp : prevFrameIdx j = ⟨j₀.1 + 1 - (d + 1), hlt⟩ := rfl
      have hc : currFrameIdx j = ⟨j₀.1 + 1 - d, hlt'⟩ := by ext; simp [j]; omega
      rw [← hp]
      exact (compatible_diff_prev_iff_curr hy hy' j).mpr (hc ▸ ih hk' hlt')
  ext i
  rcases le_or_gt (j₀.1 + 1) i.1 with hge | hlt
  · exact heq_right i.1 i.2 hge
  · let d := j₀.1 + 1 - i.1
    have hd : d ≤ j₀.1 + 1 := Nat.sub_le _ _
    have hlt' : j₀.1 + 1 - d < n - 1 := by omega
    have hfin : (⟨j₀.1 + 1 - d, hlt'⟩ : Fin (n - 1)) = i := by ext; dsimp [d]; omega
    rw [← hfin]
    exact heq_left d hd hlt'

/-- On the fully alternating locus ($\phi_j = \pi$ for all $j$), compatibility reduces to
$x_{j+1} = x_j$ and $y_{j+1} = -y_j$. -/
theorem isCompatibleBinormalCoeffs_of_all_torsionAngle_eq_pi_iff {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hpi : ∀ j : Fin (n - 2), torsionAngle P j = π)
    (y : Fin (n - 1) → ℝ) :
    IsCompatibleBinormalCoeffs P y ↔
      (∀ j : Fin (n - 2), halfTurningTan P (currFrameIdx j) = halfTurningTan P (prevFrameIdx j)) ∧
        (∀ j : Fin (n - 2), y (currFrameIdx j) = -y (prevFrameIdx j)) := by
  simp only [isCompatibleBinormalCoeffs_def, hpi, Real.cos_pi, Real.sin_pi, mul_neg_one,
    mul_zero, sub_zero, zero_add, neg_inj]
  constructor
  · intro h
    refine ⟨fun j => (h j).1.symm, fun j => ?_⟩
    linarith [(h j).2]
  · rintro ⟨hx, hy⟩ j
    refine ⟨(hx j).symm, ?_⟩
    linarith [hy j]

/-- On the fully alternating locus ($\phi_j = \pi$ for all $j$), any compatible sequence forces
constant turning angles $\theta_{j+1} = \theta_j$. -/
theorem turningAngle_const_of_isCompatibleBinormalCoeffs_of_all_pi {n : ℕ}
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hpi : ∀ j : Fin (n - 2), torsionAngle P j = π) {y : Fin (n - 1) → ℝ}
    (hy : IsCompatibleBinormalCoeffs P y) (j : Fin (n - 2)) :
    turningAngle P (currFrameIdx j) = turningAngle P (prevFrameIdx j) := by
  have hx := ((isCompatibleBinormalCoeffs_of_all_torsionAngle_eq_pi_iff hpi y).mp hy).1 j
  have h1 := turningAngle_mem_Ioo hP (currFrameIdx j)
  have h2 := turningAngle_mem_Ioo hP (prevFrameIdx j)
  have hinj := Real.injOn_tan
    ⟨by linarith [h1.1, Real.pi_pos], div_lt_div_of_pos_right h1.2 two_pos⟩
    ⟨by linarith [h2.1, Real.pi_pos], div_lt_div_of_pos_right h2.2 two_pos⟩ hx
  linarith

/-- On the fully alternating locus ($\phi_j = \pi$ for all $j$) when some compatible coefficient
sequence exists (so turning angles are constant), the alternating sequence
$y_i = (-1)^i t$ is compatible for every $t \in \mathbb{R}$, forming a one-parameter family. -/
theorem isCompatibleBinormalCoeffs_alternating_family {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hpi : ∀ j : Fin (n - 2), torsionAngle P j = π)
    (hx : ∀ j : Fin (n - 2),
      halfTurningTan P (currFrameIdx j) = halfTurningTan P (prevFrameIdx j))
    (t : ℝ) :
    IsCompatibleBinormalCoeffs P (fun i => (-1 : ℝ) ^ i.1 * t) := by
  rw [isCompatibleBinormalCoeffs_of_all_torsionAngle_eq_pi_iff hpi]
  refine ⟨hx, fun j => ?_⟩
  simp only [currFrameIdx_val, prevFrameIdx_val, pow_succ, mul_neg_one, neg_mul]

end ConservedVectorCharacterization

section CompatibilityLemma

/-- Left-transition finite-step quotient $(x_j + x_{j+1}\cos\phi_j)/\sin\phi_j$, giving $y_{j+1}$
from the transition at index $j$. -/
noncomputable def finiteStepLeftQuotient {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (j : Fin (n - 2)) : ℝ :=
  (x (prevFrameIdx j) + x (currFrameIdx j) * Real.cos (φ j)) / Real.sin (φ j)

/-- Definitional unfolding of `finiteStepLeftQuotient`. -/
lemma finiteStepLeftQuotient_def {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (j : Fin (n - 2)) :
    finiteStepLeftQuotient x φ j =
      (x (prevFrameIdx j) + x (currFrameIdx j) * Real.cos (φ j)) / Real.sin (φ j) :=
  rfl

/-- Right-transition finite-step quotient $(x_{j+1} + x_j\cos\phi_j)/\sin\phi_j$, giving $y_j$
from the transition at index $j$. -/
noncomputable def finiteStepRightQuotient {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (j : Fin (n - 2)) : ℝ :=
  (x (currFrameIdx j) + x (prevFrameIdx j) * Real.cos (φ j)) / Real.sin (φ j)

/-- Definitional unfolding of `finiteStepRightQuotient`. -/
lemma finiteStepRightQuotient_def {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (j : Fin (n - 2)) :
    finiteStepRightQuotient x φ j =
      (x (currFrameIdx j) + x (prevFrameIdx j) * Real.cos (φ j)) / Real.sin (φ j) :=
  rfl

/-- Explicit compatible binormal coefficient sequence $y_i$ constructed from $(x, \phi)$ via the
endpoint formulas at $i = 0$ and $i = n - 2$ and the left-transition quotient for $i \ge 1$. -/
noncomputable def compatibleBinormalCoeff {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (i : Fin (n - 1)) : ℝ :=
  if i.1 = 0 then
    if h : 0 < n - 2 then finiteStepRightQuotient x φ ⟨0, h⟩ else 0
  else
    if h : i.1 - 1 < n - 2 then finiteStepLeftQuotient x φ ⟨i.1 - 1, h⟩ else 0

/-- Left endpoint formula: $y_0 = (x_1 + x_0 \cos\phi_0)/\sin\phi_0$ when $n \ge 3$. -/
theorem compatibleBinormalCoeff_zero {n : ℕ} (hn : 3 ≤ n) (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    compatibleBinormalCoeff x φ ⟨0, by omega⟩ =
      finiteStepRightQuotient x φ ⟨0, by omega⟩ := by
  dsimp [compatibleBinormalCoeff]
  simp [show 0 < n - 2 by omega]

/-- Right endpoint formula: $y_{n-2} = (x_{n-3} + x_{n-2} \cos\phi_{n-3})/\sin\phi_{n-3}$ when
$n \ge 3$. -/
theorem compatibleBinormalCoeff_last {n : ℕ} (hn : 3 ≤ n) (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    compatibleBinormalCoeff x φ ⟨n - 2, by omega⟩ =
      finiteStepLeftQuotient x φ ⟨n - 3, by omega⟩ := by
  have hne : n - 2 ≠ 0 := by omega
  have hlt : n - 2 - 1 < n - 2 := by omega
  have hidx : (⟨n - 2 - 1, hlt⟩ : Fin (n - 2)) = ⟨n - 3, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  simp [compatibleBinormalCoeff, hne, hlt, hidx]

/-- Left interior formula: for $1 \le i \le n - 2$,
$y_i = (x_{i-1} + x_i \cos\phi_{i-1}) / \sin\phi_{i-1}$. -/
theorem compatibleBinormalCoeff_interior_left {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) (j : Fin (n - 2)) :
    compatibleBinormalCoeff x φ (currFrameIdx j) = finiteStepLeftQuotient x φ j := by
  simp only [compatibleBinormalCoeff, currFrameIdx_val, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel, j.isLt, ↓reduceDIte, Fin.eta]

/-- Right interior formula: under the finite-step compatibility condition, for every
$0 \le j \le n - 3$, $y_j = (x_{j+1} + x_j \cos\phi_j) / \sin\phi_j$. -/
theorem compatibleBinormalCoeff_interior_right {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ)
    (hcompat : ∀ k : Fin (n - 3),
      finiteStepRightQuotient x φ (rightTorsionIdx k) =
        finiteStepLeftQuotient x φ (leftTorsionIdx k))
    (j : Fin (n - 2)) :
    compatibleBinormalCoeff x φ (prevFrameIdx j) = finiteStepRightQuotient x φ j := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have h3 : 3 ≤ n := by omega
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hp_eq : prevFrameIdx j = ⟨0, by omega⟩ := Fin.ext (by simp [hj0])
    rw [hp_eq, compatibleBinormalCoeff_zero h3, hj_eq]
  · let k : Fin (n - 3) := ⟨j.1 - 1, by omega⟩
    have hk_left : leftTorsionIdx k = ⟨j.1 - 1, by omega⟩ := rfl
    have hk_right : rightTorsionIdx k = j := by ext; simp [k]; omega
    have hp_curr : prevFrameIdx j = currFrameIdx (leftTorsionIdx k) := by
      ext; simp [k]; omega
    rw [hp_curr, compatibleBinormalCoeff_interior_left, ← hcompat k, hk_right]

private lemma sin_ne_zero_of_mem_Ioc_ne_zero_ne_pi {φ : ℝ} (hmem : φ ∈ Set.Ioc (-π) π)
    (h0 : φ ≠ 0) (hpi : φ ≠ π) : Real.sin φ ≠ 0 := by
  rcases lt_trichotomy φ 0 with hlt | heq | hgt
  · have hpos : 0 < Real.sin (-φ) := Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr hlt, by linarith [hmem.1]⟩
    rw [← neg_ne_zero, ← Real.sin_neg]
    exact hpos.ne'
  · exact absurd heq h0
  · exact (Real.sin_pos_of_mem_Ioo ⟨hgt, lt_of_le_of_ne hmem.2 hpi⟩).ne'

/-- **Compatibility lemma**: under nonvanishing torsion sines and the finite-step compatibility
condition, `compatibleBinormalCoeff x φ` satisfies both compatibility equations
`IsCompatibleRotationSeq x φ (compatibleBinormalCoeff x φ)`. -/
theorem isCompatibleRotationSeq_compatibleBinormalCoeff {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} (hsin : ∀ j : Fin (n - 2), Real.sin (φ j) ≠ 0)
    (hcompat : ∀ k : Fin (n - 3),
      finiteStepRightQuotient x φ (rightTorsionIdx k) =
        finiteStepLeftQuotient x φ (leftTorsionIdx k)) :
    IsCompatibleRotationSeq x φ (compatibleBinormalCoeff x φ) := by
  intro j
  have hL := compatibleBinormalCoeff_interior_left x φ j
  have hR := compatibleBinormalCoeff_interior_right x φ hcompat j
  rw [hL, hR, finiteStepLeftQuotient_def, finiteStepRightQuotient_def]
  have hs := hsin j
  have htrig : Real.sin (φ j) ^ 2 + Real.cos (φ j) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ j)
  refine ⟨?_, ?_⟩
  · field_simp [hs]
    ring
  · field_simp [hs]
    linear_combination -x (currFrameIdx j) * htrig

/-- **Compatibility lemma** (interval form): when $\phi_j \in (-\pi, \pi] \setminus \{0, \pi\}$
for all $j$ and the finite-step compatibility condition holds, `compatibleBinormalCoeff x φ`
satisfies `IsCompatibleRotationSeq x φ (compatibleBinormalCoeff x φ)`. -/
theorem isCompatibleRotationSeq_compatibleBinormalCoeff_of_mem_Ioc {n : ℕ}
    {x : Fin (n - 1) → ℝ} {φ : Fin (n - 2) → ℝ}
    (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π ∧ φ j ≠ 0 ∧ φ j ≠ π)
    (hcompat : ∀ k : Fin (n - 3),
      finiteStepRightQuotient x φ (rightTorsionIdx k) =
        finiteStepLeftQuotient x φ (leftTorsionIdx k)) :
    IsCompatibleRotationSeq x φ (compatibleBinormalCoeff x φ) :=
  isCompatibleRotationSeq_compatibleBinormalCoeff
    (fun j => sin_ne_zero_of_mem_Ioc_ne_zero_ne_pi (hφ j).1 (hφ j).2.1 (hφ j).2.2) hcompat

end CompatibilityLemma

end Papers.arxiv_2609_00673
