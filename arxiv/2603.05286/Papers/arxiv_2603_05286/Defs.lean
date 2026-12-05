module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Kinetic Disk Covering Problem

This module defines the Euclidean plane carriers, stationary Disk Covering (DC) instances,
Kinetic Disk Covering (KDC) instances with linear trajectories, supporting-point assignments,
object-to-station extensions, piecewise-interval KDC solutions, and the Section 5 candidate-disk
integer programming (IP) formulation and nearest-neighbor heuristic from
Chek-Manh Loi, Michael Perk, Malte Hoffmann, and Sándor Fekete,
*Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power*
(`arXiv:2603.05286`, Sections 1, 2, and 5).

## Main definitions

* `Papers.arxiv_2603_05286.Point2`: the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
* `Papers.arxiv_2603_05286.MovingPoint`: an object moving along a linear trajectory
  `p(t) = (1 - t) • p₀ + t • p₁` for `t ∈ [0, 1]`.
* `Papers.arxiv_2603_05286.StaticDCInstance`, `Papers.arxiv_2603_05286.KDCInstance`:
  stationary and kinetic disk-covering problem instances.
* `Papers.arxiv_2603_05286.SupportingAssignment`, `Papers.arxiv_2603_05286.ObjectAssignment`:
  supporting-point and object-to-station assignments, together with induced radii and areas.
* `Papers.arxiv_2603_05286.PiecewiseKDCSolution`: piecewise-constant supporting-point schedules
  over `[0, 1]` with peak (`min-max`) and integral objectives.
* `Papers.arxiv_2603_05286.StaticDCInstance.IPFeasible`,
  `Papers.arxiv_2603_05286.StaticDCInstance.ipObjective`: the Section 5.2 candidate-disk
  binary integer program.

## Main results

* `Papers.arxiv_2603_05286.StaticDCInstance.candidateDisk_card`: cardinality `m · n` of the
  Section 5.2 candidate-disk family.
* `Papers.arxiv_2603_05286.StaticDCInstance.covers_of_ipFeasible` and
  `Papers.arxiv_2603_05286.StaticDCInstance.exists_ipFeasible_le_of_covers`: exact
  equivalence between the continuous stationary DC problem and the Section 5.2 IP formulation.
* `Papers.arxiv_2603_05286.StaticDCInstance.nearestNeighbor_covers`: feasibility of the
  Section 5.1 nearest-neighbor heuristic.
-/

public section

namespace Papers.arxiv_2603_05286

/-- The two-dimensional Euclidean plane `ℝ²` equipped with its standard `L²` norm. -/
abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPoint2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem mkPoint2_apply_zero (x y : ℝ) : mkPoint2 x y 0 = x := by
  rfl

@[simp] theorem mkPoint2_apply_one (x y : ℝ) : mkPoint2 x y 1 = y := by
  rfl

/-- Squared Euclidean distance between two planar points in coordinates. -/
theorem norm_sub_sq_eq (a b : Point2) :
    ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `mkPoint2 x y`. -/
theorem norm_mkPoint2_sq (x y : ℝ) :
    ‖mkPoint2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have h := norm_sub_sq_eq (mkPoint2 x y) 0
  simpa [mkPoint2_apply_zero, mkPoint2_apply_one] using h

/-- Squared Euclidean distance between `mkPoint2 x₁ y₁` and `mkPoint2 x₂ y₂`. -/
theorem norm_mkPoint2_sub_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖mkPoint2 x₁ y₁ - mkPoint2 x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  simpa [mkPoint2_apply_zero, mkPoint2_apply_one] using
    norm_sub_sq_eq (mkPoint2 x₁ y₁) (mkPoint2 x₂ y₂)

/-- An object moving at constant velocity along the straight segment from `startPt` to `endPt`
over `t ∈ [0, 1]` (`main.tex:382`). -/
@[ext] structure MovingPoint where
  /-- Position `p⁰` at time `t = 0`. -/
  startPt : Point2
  /-- Position `p¹` at time `t = 1`. -/
  endPt : Point2

namespace MovingPoint

/-- Position `p(t) = (1 - t) • p⁰ + t • p¹` of a moving object at time `t` (`main.tex:382`). -/
def pos (p : MovingPoint) (t : ℝ) : Point2 :=
  (1 - t) • p.startPt + t • p.endPt

@[simp] theorem pos_zero (p : MovingPoint) : p.pos 0 = p.startPt := by
  simp [pos]

@[simp] theorem pos_one (p : MovingPoint) : p.pos 1 = p.endPt := by
  simp [pos]

/-- Coordinate evaluation of a linear trajectory at time `t`. -/
theorem pos_apply (p : MovingPoint) (t : ℝ) (c : Fin 2) :
    p.pos t c = (1 - t) * p.startPt c + t * p.endPt c := by
  simp [pos]

/-- Velocity form `p(t) = p⁰ + t • (p¹ - p⁰)`. -/
theorem pos_eq_add_smul (p : MovingPoint) (t : ℝ) :
    p.pos t = p.startPt + t • (p.endPt - p.startPt) := by
  simp [pos, sub_smul, smul_sub]
  abel

@[fun_prop] theorem continuous_pos (p : MovingPoint) : Continuous p.pos := by
  unfold pos
  fun_prop

end MovingPoint

/-- A stationary Disk Covering (DC) instance `I = (𝒫, 𝒴)` with `n` points and `m` centers
(`main.tex:383`, Section 5). -/
@[ext] structure StaticDCInstance (n m : ℕ) where
  /-- The `n` stationary points `p₁, …, pₙ ∈ ℝ²`. -/
  points : Fin n → Point2
  /-- The `m` stationary centers `y₁, …, yₘ ∈ ℝ²`. -/
  centers : Fin m → Point2

/-- A Kinetic Disk Covering (KDC) instance `I = (𝒫, 𝒴)` with `n` linearly moving objects
and `m` stationary centers (`main.tex:337-339`, `main.tex:382-383`). -/
@[ext] structure KDCInstance (n m : ℕ) where
  /-- The `n` moving objects `p₁, …, pₙ`. -/
  points : Fin n → MovingPoint
  /-- The `m` stationary centers `y₁, …, yₘ ∈ ℝ²`. -/
  centers : Fin m → Point2

/-- The stationary DC snapshot `I(t) = (𝒫(t), 𝒴)` at time `t` (`main.tex:383`). -/
def KDCInstance.snapshot {n m : ℕ} (I : KDCInstance n m) (t : ℝ) : StaticDCInstance n m where
  points j := (I.points j).pos t
  centers := I.centers

@[simp] theorem KDCInstance.snapshot_points {n m : ℕ} (I : KDCInstance n m) (t : ℝ) (j : Fin n) :
    (I.snapshot t).points j = (I.points j).pos t := by
  rfl

@[simp] theorem KDCInstance.snapshot_centers {n m : ℕ} (I : KDCInstance n m) (t : ℝ) (i : Fin m) :
    (I.snapshot t).centers i = I.centers i := by
  rfl

/-- Sum of squared radii `∑ i, rᵢ²` of a nonnegative radius assignment. -/
def squaredRadiusSum {m : ℕ} (r : Fin m → NNReal) : ℝ :=
  ∑ i : Fin m, ((r i : ℝ) ^ 2)

/-- Total disk area `∑ i, π rᵢ²` of a nonnegative radius assignment (`main.tex:339`). -/
noncomputable def totalArea {m : ℕ} (r : Fin m → NNReal) : ℝ :=
  Real.pi * squaredRadiusSum r

theorem squaredRadiusSum_eq_sum {m : ℕ} (r : Fin m → NNReal) :
    squaredRadiusSum r = ∑ i : Fin m, ((r i : ℝ) ^ 2) := by
  rfl

theorem totalArea_eq_pi_mul {m : ℕ} (r : Fin m → NNReal) :
    totalArea r = Real.pi * squaredRadiusSum r := by
  rfl

theorem totalArea_eq_sum {m : ℕ} (r : Fin m → NNReal) :
    totalArea r = ∑ i : Fin m, Real.pi * ((r i : ℝ) ^ 2) := by
  simp [totalArea, squaredRadiusSum, Finset.mul_sum]

theorem squaredRadiusSum_nonneg {m : ℕ} (r : Fin m → NNReal) :
    0 ≤ squaredRadiusSum r := by
  unfold squaredRadiusSum
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem totalArea_nonneg {m : ℕ} (r : Fin m → NNReal) :
    0 ≤ totalArea r :=
  mul_nonneg Real.pi_pos.le (squaredRadiusSum_nonneg r)

theorem totalArea_le_iff {m : ℕ} {r₁ r₂ : Fin m → NNReal} :
    totalArea r₁ ≤ totalArea r₂ ↔ squaredRadiusSum r₁ ≤ squaredRadiusSum r₂ := by
  unfold totalArea
  exact mul_le_mul_iff_right₀ Real.pi_pos

@[gcongr] theorem squaredRadiusSum_mono {m : ℕ} {r₁ r₂ : Fin m → NNReal}
    (h : ∀ i, r₁ i ≤ r₂ i) : squaredRadiusSum r₁ ≤ squaredRadiusSum r₂ := by
  unfold squaredRadiusSum
  exact Finset.sum_le_sum fun i _ => by
    have hi : (r₁ i : ℝ) ≤ (r₂ i : ℝ) := h i
    nlinarith [NNReal.coe_nonneg (r₁ i)]

@[gcongr] theorem totalArea_mono {m : ℕ} {r₁ r₂ : Fin m → NNReal}
    (h : ∀ i, r₁ i ≤ r₂ i) : totalArea r₁ ≤ totalArea r₂ :=
  totalArea_le_iff.mpr (squaredRadiusSum_mono h)

namespace StaticDCInstance

/-- A radius assignment `r : Fin m → ℝ≥0` covers a stationary DC instance iff every point `pⱼ`
lies within distance `rᵢ` of some center `yᵢ` (`main.tex:339`, `main.tex:488`). -/
def Covers {n m : ℕ} (I : StaticDCInstance n m) (r : Fin m → NNReal) : Prop :=
  ∀ j : Fin n, ∃ i : Fin m, ‖I.centers i - I.points j‖ ≤ (r i : ℝ)

theorem covers_iff {n m : ℕ} (I : StaticDCInstance n m) (r : Fin m → NNReal) :
    I.Covers r ↔ ∀ j : Fin n, ∃ i : Fin m, ‖I.centers i - I.points j‖ ≤ (r i : ℝ) :=
  Iff.rfl

/-- Monotonicity of coverage under increasing radii. -/
theorem Covers.mono {n m : ℕ} {I : StaticDCInstance n m} {r₁ r₂ : Fin m → NNReal}
    (hcov : I.Covers r₁) (hle : ∀ i, r₁ i ≤ r₂ i) : I.Covers r₂ := by
  intro j
  obtain ⟨i, hi⟩ := hcov j
  exact ⟨i, hi.trans (by exact_mod_cast hle i)⟩

/-- A radius assignment `r` is optimal for a stationary DC instance if it covers all points and
achieves the minimum total disk area among all covering assignments (`main.tex:488`). -/
def IsOptimal {n m : ℕ} (I : StaticDCInstance n m) (r : Fin m → NNReal) : Prop :=
  I.Covers r ∧ ∀ r' : Fin m → NNReal, I.Covers r' → totalArea r ≤ totalArea r'

theorem isOptimal_iff {n m : ℕ} (I : StaticDCInstance n m) (r : Fin m → NNReal) :
    I.IsOptimal r ↔
      I.Covers r ∧ ∀ r' : Fin m → NNReal, I.Covers r' → totalArea r ≤ totalArea r' :=
  Iff.rfl

theorem isOptimal_iff_sqSum {n m : ℕ} (I : StaticDCInstance n m) (r : Fin m → NNReal) :
    I.IsOptimal r ↔
      I.Covers r ∧ ∀ r' : Fin m → NNReal, I.Covers r' →
        squaredRadiusSum r ≤ squaredRadiusSum r' := by
  simp only [IsOptimal, totalArea_le_iff]

/-- A supporting-point assignment `A : Fin m → Option (Fin n)` assigns each center `yᵢ` either
`none` (zero radius) or `some j` (radius `‖yᵢ - pⱼ‖`) (`main.tex:387-394`). -/
abbrev SupportingAssignment (n m : ℕ) : Type := Fin m → Option (Fin n)

/-- Induced radius assignment of a supporting-point assignment on a stationary instance. -/
noncomputable def supportRadius {n m : ℕ} (I : StaticDCInstance n m)
    (A : SupportingAssignment n m) (i : Fin m) : NNReal :=
  match A i with
  | none => 0
  | some j => ⟨‖I.centers i - I.points j‖, norm_nonneg _⟩

@[simp] theorem supportRadius_none {n m : ℕ} (I : StaticDCInstance n m)
    (A : SupportingAssignment n m) (i : Fin m) (h : A i = none) :
    I.supportRadius A i = 0 := by
  simp [supportRadius, h]

@[simp] theorem supportRadius_some {n m : ℕ} (I : StaticDCInstance n m)
    (A : SupportingAssignment n m) (i : Fin m) (j : Fin n) (h : A i = some j) :
    (I.supportRadius A i : ℝ) = ‖I.centers i - I.points j‖ := by
  simp [supportRadius, h]
  rfl

/-- Every covering radius assignment `r` can be tightened to a supporting-point assignment `A`
that still covers `I` with no larger radius at every center (`main.tex:387`, `main.tex:505`). -/
theorem exists_supportingAssignment_le {n m : ℕ} (I : StaticDCInstance n m)
    {r : Fin m → NNReal} (hr : I.Covers r) :
    ∃ A : SupportingAssignment n m,
      I.Covers (I.supportRadius A) ∧ ∀ i, I.supportRadius A i ≤ r i := by
  classical
  let coveredBy (i : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun j => ‖I.centers i - I.points j‖ ≤ (r i : ℝ)
  let pick (i : Fin m) (h : (coveredBy i).Nonempty) : Fin n :=
    Classical.choose
      (Finset.exists_max_image (coveredBy i) (fun j => ‖I.centers i - I.points j‖) h)
  let A : SupportingAssignment n m := fun i =>
    if h : (coveredBy i).Nonempty then some (pick i h) else none
  refine ⟨A, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hr j
    have hjmem : j ∈ coveredBy i := by simp [coveredBy, hi]
    have hne : (coveredBy i).Nonempty := ⟨j, hjmem⟩
    refine ⟨i, ?_⟩
    have hspec := Classical.choose_spec
      (Finset.exists_max_image (coveredBy i) (fun k => ‖I.centers i - I.points k‖) hne)
    have hA : A i = some (pick i hne) := by simp [A, hne]
    rw [I.supportRadius_some A i _ hA]
    exact hspec.2 j hjmem
  · intro i
    by_cases hne : (coveredBy i).Nonempty
    · have hspec := Classical.choose_spec
        (Finset.exists_max_image (coveredBy i) (fun k => ‖I.centers i - I.points k‖) hne)
      have hA : A i = some (pick i hne) := by simp [A, hne]
      have hmem : pick i hne ∈ coveredBy i := hspec.1
      simp only [coveredBy, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      change (I.supportRadius A i : ℝ) ≤ (r i : ℝ)
      rw [I.supportRadius_some A i _ hA]
      exact hmem
    · have hA : A i = none := by simp [A, hne]
      rw [I.supportRadius_none A i hA]
      exact bot_le

/-- An object-to-station assignment `σ : Fin n → Fin m` induces the tight radius assignment
where each center `yᵢ` covers exactly the objects assigned to it (`main.tex:538`). -/
noncomputable def objectRadius {n m : ℕ} (I : StaticDCInstance n m)
    (σ : Fin n → Fin m) (i : Fin m) : NNReal :=
  ((Finset.univ.filter fun j : Fin n => σ j = i).sup
    (fun j => (⟨‖I.centers i - I.points j‖, norm_nonneg _⟩ : NNReal)))

theorem objectRadius_covers {n m : ℕ} (I : StaticDCInstance n m) (σ : Fin n → Fin m) :
    I.Covers (I.objectRadius σ) := by
  intro j
  refine ⟨σ j, ?_⟩
  have hmem : j ∈ Finset.univ.filter (fun k : Fin n => σ k = σ j) := by simp
  have hle : (⟨‖I.centers (σ j) - I.points j‖, norm_nonneg _⟩ : NNReal) ≤
      I.objectRadius σ (σ j) :=
    Finset.le_sup (f := fun k => (⟨‖I.centers (σ j) - I.points k‖, norm_nonneg _⟩ : NNReal)) hmem
  exact hle

/-- Every covering radius assignment `r` is dominated by the object-to-station assignment sending
each point to a station that covers it. -/
theorem exists_objectAssignment_le {n m : ℕ} (I : StaticDCInstance n m)
    {r : Fin m → NNReal} (hr : I.Covers r) :
    ∃ σ : Fin n → Fin m, ∀ i, I.objectRadius σ i ≤ r i := by
  classical
  refine ⟨fun j => Classical.choose (hr j), fun i => ?_⟩
  unfold objectRadius
  refine Finset.sup_le fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hspec := Classical.choose_spec (hr j)
  rw [hj] at hspec
  exact hspec

/-- Whenever `m > 0` (or `n = 0`), a stationary DC instance admits an optimal solution, attained
by a supporting-point assignment (and by an object-to-station assignment). -/
theorem exists_optimal_supporting {n m : ℕ} (I : StaticDCInstance n m)
    (hcov : ∃ r : Fin m → NNReal, I.Covers r) :
    ∃ A : SupportingAssignment n m, I.IsOptimal (I.supportRadius A) := by
  classical
  let S : Finset (SupportingAssignment n m) :=
    Finset.univ.filter fun A => I.Covers (I.supportRadius A)
  obtain ⟨r₀, hr₀⟩ := hcov
  obtain ⟨A₀, hA₀, _⟩ := I.exists_supportingAssignment_le hr₀
  have hne : S.Nonempty := ⟨A₀, by simp [S, hA₀]⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image S (fun A => totalArea (I.supportRadius A)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hAmem
  refine ⟨A, hAmem, fun r' hr' => ?_⟩
  obtain ⟨A', hA'cov, hA'le⟩ := I.exists_supportingAssignment_le hr'
  have hmem' : A' ∈ S := by simp [S, hA'cov]
  exact (hAmin A' hmem').trans (totalArea_mono hA'le)

/-- Optimal stationary DC solutions are also attained by object-to-station assignments. -/
theorem exists_optimal_objectAssignment {n m : ℕ} (I : StaticDCInstance n m)
    (hcov : ∃ r : Fin m → NNReal, I.Covers r) :
    ∃ σ : Fin n → Fin m, I.IsOptimal (I.objectRadius σ) := by
  obtain ⟨A, hAopt⟩ := I.exists_optimal_supporting hcov
  obtain ⟨σ, hσle⟩ := I.exists_objectAssignment_le hAopt.1
  refine ⟨σ, I.objectRadius_covers σ, fun r' hr' => ?_⟩
  exact (totalArea_mono hσle).trans (hAopt.2 r' hr')

/-! ### Section 5.1: Nearest-Neighbor Heuristic -/

/-- A nearest station to point `pⱼ` (requiring `m > 0`, `main.tex:491-495`). -/
noncomputable def nearestCenter {n m : ℕ} (hm : 0 < m) (I : StaticDCInstance n m)
    (j : Fin n) : Fin m :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun i : Fin m => ‖I.centers i - I.points j‖)
      Finset.univ_nonempty)

theorem nearestCenter_le {n m : ℕ} (hm : 0 < m) (I : StaticDCInstance n m)
    (j : Fin n) (i : Fin m) :
    ‖I.centers (I.nearestCenter hm j) - I.points j‖ ≤ ‖I.centers i - I.points j‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun k : Fin m => ‖I.centers k - I.points j‖)
      Finset.univ_nonempty)
  exact hspec.2 i (Finset.mem_univ i)

/-- The nearest-neighbor heuristic radius assignment (`main.tex:491-495`) covers all points. -/
theorem nearestNeighbor_covers {n m : ℕ} (hm : 0 < m) (I : StaticDCInstance n m) :
    I.Covers (I.objectRadius (I.nearestCenter hm)) :=
  I.objectRadius_covers (I.nearestCenter hm)

/-! ### Section 5.2: Candidate Disks and Integer Programming Formulation -/

/-- The candidate disk set `𝒞 = Fin m × Fin n` (`main.tex:503-511`) has exact size `m * n`. -/
theorem candidateDisk_card (m n : ℕ) : Fintype.card (Fin m × Fin n) = m * n := by
  simp

/-- Point `pⱼ` is covered by candidate disk `d = (i, k)` (centered at `yᵢ` with radius
`‖yᵢ - pₖ‖`) (`main.tex:509`, `main.tex:525`). -/
def candidateCovers {n m : ℕ} (I : StaticDCInstance n m) (d : Fin m × Fin n) (j : Fin n) : Prop :=
  ‖I.centers d.1 - I.points j‖ ≤ ‖I.centers d.1 - I.points d.2‖

/-- Feasibility of a binary selection `x : Fin m × Fin n → Bool` in the Section 5.2.2 IP
formulation (`main.tex:521-528`): every point `pⱼ` is covered by at least one selected
candidate disk (`∑_{d ∈ 𝒞 : pⱼ ∈ d} x_d ≥ 1`). -/
def IPFeasible {n m : ℕ} (I : StaticDCInstance n m) (x : Fin m × Fin n → Bool) : Prop :=
  ∀ j : Fin n, ∃ d : Fin m × Fin n, x d = true ∧ I.candidateCovers d j

theorem ipFeasible_iff_sum_ge_one {n m : ℕ} (I : StaticDCInstance n m)
    (x : Fin m × Fin n → Bool) :
    I.IPFeasible x ↔
      ∀ j : Fin n,
        1 ≤ ∑ d : Fin m × Fin n,
          by classical exact if x d = true ∧ I.candidateCovers d j then (1 : ℕ) else 0 := by
  classical
  constructor
  · intro h j
    obtain ⟨d, hd⟩ := h j
    have hle :
        (if x d = true ∧ I.candidateCovers d j then (1 : ℕ) else 0) ≤
        ∑ e : Fin m × Fin n, if x e = true ∧ I.candidateCovers e j then (1 : ℕ) else 0 :=
      Finset.single_le_sum
        (f := fun e : Fin m × Fin n => if x e = true ∧ I.candidateCovers e j then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    simpa [hd] using hle
  · intro h j
    by_contra hnone
    push Not at hnone
    have hsum :
        (∑ d : Fin m × Fin n, if x d = true ∧ I.candidateCovers d j then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have : ¬ (x d = true ∧ I.candidateCovers d j) := fun ⟨hx, hc⟩ => hnone d hx hc
      simp [this]
    have hge := h j
    omega

/-- Objective value `π · ∑_{d ∈ 𝒞} r_d² x_d` of a binary candidate-disk selection
(`main.tex:523`). -/
noncomputable def ipObjective {n m : ℕ} (I : StaticDCInstance n m)
    (x : Fin m × Fin n → Bool) : ℝ :=
  Real.pi * ∑ d : Fin m × Fin n, if x d = true then ‖I.centers d.1 - I.points d.2‖ ^ 2 else 0

/-- Radius assignment induced by a binary candidate-disk selection: each center takes the maximum
radius among its selected candidate disks (or `0` if none are selected). -/
noncomputable def ipInducedRadius {n m : ℕ} (I : StaticDCInstance n m)
    (x : Fin m × Fin n → Bool) (i : Fin m) : NNReal :=
  (Finset.univ.filter fun k : Fin n => x (i, k) = true).sup
    fun k => (⟨‖I.centers i - I.points k‖, norm_nonneg _⟩ : NNReal)

/-- Every feasible IP solution yields a covering radius assignment of no greater total area
(`main.tex:521-528`). -/
theorem covers_of_ipFeasible {n m : ℕ} (I : StaticDCInstance n m)
    {x : Fin m × Fin n → Bool} (hx : I.IPFeasible x) :
    I.Covers (I.ipInducedRadius x) ∧ totalArea (I.ipInducedRadius x) ≤ I.ipObjective x := by
  constructor
  · intro j
    obtain ⟨⟨i, k⟩, hxk, hcov⟩ := hx j
    refine ⟨i, ?_⟩
    have hmem : k ∈ Finset.univ.filter (fun l : Fin n => x (i, l) = true) := by simp [hxk]
    have hle : (⟨‖I.centers i - I.points k‖, norm_nonneg _⟩ : NNReal) ≤ I.ipInducedRadius x i :=
      Finset.le_sup (f := fun l => (⟨‖I.centers i - I.points l‖, norm_nonneg _⟩ : NNReal)) hmem
    exact hcov.trans hle
  · unfold totalArea ipObjective squaredRadiusSum
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    let S := Finset.univ.filter fun k : Fin n => x (i, k) = true
    by_cases hne : S.Nonempty
    · obtain ⟨k, hkmem, hkmax⟩ :=
        Finset.exists_max_image S (fun l => ‖I.centers i - I.points l‖) hne
      have hsup_nn : I.ipInducedRadius x i ≤
          (⟨‖I.centers i - I.points k‖, norm_nonneg _⟩ : NNReal) :=
        Finset.sup_le fun l hl =>
          (show (⟨‖I.centers i - I.points l‖, norm_nonneg _⟩ : NNReal) ≤
            ⟨‖I.centers i - I.points k‖, norm_nonneg _⟩ from hkmax l hl)
      have hsup : (I.ipInducedRadius x i : ℝ) ≤ ‖I.centers i - I.points k‖ := hsup_nn
      have hsq : (I.ipInducedRadius x i : ℝ) ^ 2 ≤ ‖I.centers i - I.points k‖ ^ 2 := by
        nlinarith [NNReal.coe_nonneg (I.ipInducedRadius x i)]
      have hxk : x (i, k) = true := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
        exact hkmem
      have hterm : ‖I.centers i - I.points k‖ ^ 2 ≤
          ∑ l : Fin n, if x (i, l) = true then ‖I.centers i - I.points l‖ ^ 2 else 0 := by
        have hsingle := Finset.single_le_sum
          (f := fun l : Fin n => if x (i, l) = true then ‖I.centers i - I.points l‖ ^ 2 else 0)
          (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ k)
        simpa [hxk] using hsingle
      exact hsq.trans hterm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : I.ipInducedRadius x i = 0 := by
        change S.sup _ = 0
        rw [hne]
        rfl
      rw [hzero]
      simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

/-- Every covering radius assignment yields a feasible Section 5.2.2 IP solution of no greater
objective value (`main.tex:521-528`). -/
theorem exists_ipFeasible_le_of_covers {n m : ℕ} (I : StaticDCInstance n m)
    {r : Fin m → NNReal} (hr : I.Covers r) :
    ∃ x : Fin m × Fin n → Bool, I.IPFeasible x ∧ I.ipObjective x ≤ totalArea r := by
  classical
  obtain ⟨A, hAcov, hAle⟩ := I.exists_supportingAssignment_le hr
  let x : Fin m × Fin n → Bool :=
    fun d => decide (A d.1 = some d.2 ∨ ‖I.centers d.1 - I.points d.2‖ = 0)
  refine ⟨x, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hAcov j
    cases hAi : A i with
    | none =>
      rw [I.supportRadius_none A i hAi] at hi
      have hzero : ‖I.centers i - I.points j‖ = 0 := le_antisymm hi (norm_nonneg _)
      refine ⟨(i, j), ?_, le_rfl⟩
      simp [x, norm_eq_zero.mp hzero]
    | some k =>
      refine ⟨(i, k), ?_, ?_⟩
      · simp [x, hAi]
      · rw [I.supportRadius_some A i k hAi] at hi
        exact hi
  · refine (show I.ipObjective x ≤ totalArea (I.supportRadius A) from ?_).trans
      (totalArea_mono hAle)
    unfold ipObjective totalArea squaredRadiusSum
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    cases hAi : A i with
    | none =>
      rw [I.supportRadius_none A i hAi]
      simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
      simp only [x, hAi, reduceCtorEq, false_or, decide_eq_true_eq]
      split_ifs with h0
      · simp [h0]
      · rfl
    | some k =>
      rw [I.supportRadius_some A i k hAi]
      have hsum :
          (∑ l : Fin n, if x (i, l) = true then ‖I.centers i - I.points l‖ ^ 2 else 0) =
          ∑ l : Fin n, if l = k then ‖I.centers i - I.points l‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [x, hAi, Option.some.injEq, decide_eq_true_eq]
        by_cases hlk : l = k
        · subst hlk
          simp
        · have hne : k ≠ l := Ne.symm hlk
          simp only [hne, false_or, hlk, ↓reduceIte]
          split_ifs with h0
          · simp [h0]
          · rfl
      rw [hsum]
      simp

/-- Exact optimality equivalence between the Section 5.2.2 candidate-disk IP and continuous
stationary disk covering (`main.tex:517-528`). -/
theorem exists_covers_totalArea_le_iff_ipFeasible {n m : ℕ} (I : StaticDCInstance n m) (c : ℝ) :
    (∃ r : Fin m → NNReal, I.Covers r ∧ totalArea r ≤ c) ↔
      ∃ x : Fin m × Fin n → Bool, I.IPFeasible x ∧ I.ipObjective x ≤ c := by
  constructor
  · rintro ⟨r, hcov, hle⟩
    obtain ⟨x, hx, hobj⟩ := I.exists_ipFeasible_le_of_covers hcov
    exact ⟨x, hx, hobj.trans hle⟩
  · rintro ⟨x, hx, hobj⟩
    obtain ⟨hcov, hle⟩ := I.covers_of_ipFeasible hx
    exact ⟨I.ipInducedRadius x, hcov, hle.trans hobj⟩

end StaticDCInstance

namespace KDCInstance

/-- Radius assignment induced by a supporting-point assignment `A` at time `t`
(`main.tex:393-394`). -/
noncomputable def supportRadiusAt {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) : Fin m → NNReal :=
  (I.snapshot t).supportRadius A

/-- Total disk area of supporting-point assignment `A` at time `t`. -/
noncomputable def supportAreaAt {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) : ℝ :=
  totalArea (I.supportRadiusAt A t)

theorem supportAreaAt_eq {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) :
    I.supportAreaAt A t = totalArea (I.supportRadiusAt A t) := by
  rfl

theorem supportRadiusAt_eq {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) :
    I.supportRadiusAt A t = (I.snapshot t).supportRadius A := by
  rfl

/-- Sum of squared radii of supporting-point assignment `A` at time `t`. -/
noncomputable def supportSqSumAt {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) (t : ℝ) : ℝ :=
  squaredRadiusSum (I.supportRadiusAt A t)

/-- Total disk area of the stationary-assignment extension `σ : Fin n → Fin m` at time `t`,
where each station dynamically adjusts its supporting point to its farthest assigned object
(`main.tex:538`). -/
noncomputable def extendedRadiusAt {n m : ℕ} (I : KDCInstance n m)
    (σ : Fin n → Fin m) (t : ℝ) : Fin m → NNReal :=
  (I.snapshot t).objectRadius σ

theorem extendedRadiusAt_apply {n m : ℕ} (I : KDCInstance n m)
    (σ : Fin n → Fin m) (t : ℝ) (i : Fin m) :
    I.extendedRadiusAt σ t i =
      (Finset.univ.filter fun j : Fin n => σ j = i).sup
        (fun j => (⟨‖I.centers i - (I.points j).pos t‖, norm_nonneg _⟩ : NNReal)) := by
  rfl

/-- Total disk area of extending object-to-station assignment `σ` at time `t`. -/
noncomputable def extendedAreaAt {n m : ℕ} (I : KDCInstance n m)
    (σ : Fin n → Fin m) (t : ℝ) : ℝ :=
  totalArea (I.extendedRadiusAt σ t)

theorem extendedAreaAt_eq {n m : ℕ} (I : KDCInstance n m) (σ : Fin n → Fin m) (t : ℝ) :
    I.extendedAreaAt σ t = totalArea (I.extendedRadiusAt σ t) := by
  rfl

/-- Extending any object-to-station assignment `σ` yields a feasible cover at every time `t`
(`main.tex:538`). -/
theorem extendedRadiusAt_covers {n m : ℕ} (I : KDCInstance n m) (σ : Fin n → Fin m) (t : ℝ) :
    (I.snapshot t).Covers (I.extendedRadiusAt σ t) :=
  (I.snapshot t).objectRadius_covers σ

private theorem continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sup_nnreal {ι : Type*} (s : Finset ι) {f : ι → ℝ → NNReal}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t => s.sup (fun i => f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : ℝ => (0 : NNReal))
  | @insert a s ha ih =>
    have hstep : (fun t => (insert a s).sup fun i => f i t) =
        fun t => f a t ⊔ s.sup fun i => f i t := by
      funext t
      exact Finset.sup_insert
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `t ↦ I.supportAreaAt A t`. -/
@[fun_prop] theorem continuous_supportAreaAt {n m : ℕ} (I : KDCInstance n m)
    (A : StaticDCInstance.SupportingAssignment n m) :
    Continuous (I.supportAreaAt A) := by
  unfold supportAreaAt totalArea squaredRadiusSum supportRadiusAt StaticDCInstance.supportRadius
  refine continuous_const.mul (continuous_sum_finset Finset.univ fun i _ => ?_)
  cases A i with
  | none => exact (continuous_const : Continuous fun _ : ℝ => ((0 : NNReal) : ℝ) ^ 2)
  | some j =>
    have hpos : Continuous fun t => ‖I.centers i - (I.points j).pos t‖ :=
      (continuous_const.sub (I.points j).continuous_pos).norm
    exact hpos.pow 2

/-- Continuity of `t ↦ I.extendedAreaAt σ t`. -/
@[fun_prop] theorem continuous_extendedAreaAt {n m : ℕ} (I : KDCInstance n m)
    (σ : Fin n → Fin m) :
    Continuous (I.extendedAreaAt σ) := by
  unfold extendedAreaAt totalArea squaredRadiusSum extendedRadiusAt StaticDCInstance.objectRadius
  refine continuous_const.mul (continuous_sum_finset Finset.univ fun i _ => ?_)
  have hsup_nn : Continuous fun t =>
      (Finset.univ.filter fun j : Fin n => σ j = i).sup
        (fun j => (⟨‖I.centers i - (I.points j).pos t‖, norm_nonneg _⟩ : NNReal)) :=
    continuous_finset_sup_nnreal _ fun j _ =>
      Continuous.subtype_mk ((continuous_const.sub (I.points j).continuous_pos).norm) _
  exact (NNReal.continuous_coe.comp hsup_nn).pow 2

/-- A piecewise-constant supporting-point KDC solution over `[0, 1]` (`main.tex:389-394`):
breakpoints `0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₖ = 1` and a supporting-point assignment `Aⱼ` on each closed
subinterval `[tⱼ, tⱼ₊₁]` covering every point at every time in `[tⱼ, tⱼ₊₁]`. -/
structure PiecewiseKDCSolution {n m : ℕ} (I : KDCInstance n m) where
  /-- Number of time intervals `k ≥ 1`. -/
  numIntervals : ℕ
  /-- At least one interval spans `[0, 1]`. -/
  numIntervals_pos : 0 < numIntervals
  /-- Monotone breakpoints `t₀ ≤ t₁ ≤ ⋯ ≤ tₖ` with `t₀ = 0` and `tₖ = 1`. -/
  breakpoints : Fin (numIntervals + 1) → ℝ
  /-- Left endpoint `t₀ = 0`. -/
  start_eq_zero : breakpoints ⟨0, Nat.succ_pos _⟩ = 0
  /-- Right endpoint `tₖ = 1`. -/
  end_eq_one : breakpoints ⟨numIntervals, Nat.lt_succ_self _⟩ = 1
  /-- Breakpoints are nondecreasing. -/
  breakpoints_mono : Monotone breakpoints
  /-- Supporting-point assignment `Aⱼ` active on interval `j`. -/
  assignments : Fin numIntervals → StaticDCInstance.SupportingAssignment n m
  /-- Feasibility on every closed subinterval `[tⱼ, tⱼ₊₁]`. -/
  covers_on : ∀ (j : Fin numIntervals) (t : ℝ),
    breakpoints j.castSucc ≤ t → t ≤ breakpoints j.succ →
      (I.snapshot t).Covers (I.supportRadiusAt (assignments j) t)

/-- Peak (`min-max`) total disk area of a piecewise KDC solution across all intervals
(`main.tex:339`, `main.tex:710-711`). By convexity of each interval's quadratic cost, this equals
the maximum over interval endpoints. -/
noncomputable def PiecewiseKDCSolution.peakArea {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) : ℝ :=
  (Finset.univ : Finset (Fin S.numIntervals)).sup'
    ⟨⟨0, S.numIntervals_pos⟩, Finset.mem_univ _⟩
    fun j => max
      (I.supportAreaAt (S.assignments j) (S.breakpoints j.castSucc))
      (I.supportAreaAt (S.assignments j) (S.breakpoints j.succ))

theorem PiecewiseKDCSolution.peakArea_eq {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) :
    S.peakArea =
      (Finset.univ : Finset (Fin S.numIntervals)).sup'
        ⟨⟨0, S.numIntervals_pos⟩, Finset.mem_univ _⟩
        fun j => max
          (I.supportAreaAt (S.assignments j) (S.breakpoints j.castSucc))
          (I.supportAreaAt (S.assignments j) (S.breakpoints j.succ)) := by
  rfl

/-- Active interval index covering a time `t ∈ [0, 1]` in a piecewise KDC solution. -/
theorem PiecewiseKDCSolution.exists_interval {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ j : Fin S.numIntervals, S.breakpoints j.castSucc ≤ t ∧ t ≤ S.breakpoints j.succ := by
  have hle : ∀ r : ℕ, (hr : r ≤ S.numIntervals) →
      t ≤ S.breakpoints ⟨r, Nat.lt_succ_of_le hr⟩ →
      ∃ j : Fin S.numIntervals, S.breakpoints j.castSucc ≤ t ∧ t ≤ S.breakpoints j.succ := by
    intro r
    induction r with
    | zero =>
      intro _ h0
      rw [S.start_eq_zero] at h0
      have ht : t = 0 := le_antisymm h0 ht0
      refine ⟨⟨0, S.numIntervals_pos⟩, ?_, ?_⟩
      · rw [ht, Fin.castSucc_mk, S.start_eq_zero]
      · rw [ht]
        have hmono := S.breakpoints_mono
          (show (⟨0, Nat.succ_pos _⟩ : Fin (S.numIntervals + 1)) ≤
            (⟨0, S.numIntervals_pos⟩ : Fin S.numIntervals).succ from Fin.zero_le _)
        rw [S.start_eq_zero] at hmono
        exact hmono
    | succ r ih =>
      intro hr htr
      by_cases hprev : t ≤ S.breakpoints ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
      · exact ih (Nat.le_of_succ_le hr) hprev
      · push Not at hprev
        exact ⟨⟨r, hr⟩, hprev.le, htr⟩
  exact hle S.numIntervals le_rfl (by simpa [S.end_eq_one] using ht1)

/-- Integral total area objective `∑ j, ∫ t in tⱼ..tⱼ₊₁, area(Aⱼ, t)` of a piecewise KDC solution
(`main.tex:340`). -/
noncomputable def PiecewiseKDCSolution.integralArea {n m : ℕ} {I : KDCInstance n m}
    (S : PiecewiseKDCSolution I) : ℝ :=
  ∑ j : Fin S.numIntervals,
    ∫ t in S.breakpoints j.castSucc..S.breakpoints j.succ, I.supportAreaAt (S.assignments j) t

end KDCInstance

end Papers.arxiv_2603_05286
