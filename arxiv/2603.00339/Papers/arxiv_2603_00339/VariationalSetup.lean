module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_00339.AnalyticHelpers
public import Papers.arxiv_2603_00339.DiskTraceSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Variational Setup, Trace Constants, and Admissible Robin Weights

This module formalizes Sections 1 and 2 of *Laplace problem with an exponential nonlinear
boundary condition* by Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda (`arXiv:2603.00339`),
under standard Lean axioms.

## Main Definitions and Results

- `BoundaryPartition`, `smallDirichletPartition`, and `canonicalBoundaryPartition`: open partition
  `(Γ_D, Γ_N, Γ_R)` of the unit circle `S(0, 1)` satisfying hypothesis `(H1)`, together with a
  one-parameter family and concrete `2π/3`-arc witness.
- `DirichletSpace`: the Hilbert space `V = {v ∈ H¹(D(0, 1)) : v = 0 on Γ_D}` equipped with the
  Dirichlet gradient inner product `⟪u, v⟫_V = ∫_{D(0,1)} ∇u · ∇v`.
- `dirichletToW1pL`, `dirichletTraceH12L`, `traceOpNorm`, `dirichletTraceL2L`: continuous
  inclusion and boundary trace operators on `V`.
- `betaConst`, `eLpNorm_dirichletTrace_le`, `betaConst_le_mul_traceOpNorm`,
  `betaConst_le_lambdaConst_mul`, `betaConst_le_lambdaConstGeThree_mul`: optimal boundary trace
  embedding constants `β_p` (`p ≥ 2`) and the sharp estimate `β_p ≤ λ_p ‖τ‖`.
- `RobinBoundaryData`, `phiRVal`, `constantM0`, `constantC`, `constantLambda`,
  `AdmissibleRobinWeight`, `rhsFunctional`, `IsWeakSolutionS`: boundary data, a priori bound
  constant `M_0`, trace-adjusted constant `C`, admissibility threshold `Λ`, admissible set `Φ_ad`,
  continuous right-hand side functional `L ∈ V*`, and weak formulation of problem `(S)`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology Gradient ContDiff InnerProductSpace

namespace Papers.arxiv_2603_00339

local instance factTwoPiPosVar : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Boundary Partition `(H1)` and Unit-Circle Geometry -/

/-- An admissible open partition `(Γ_D, Γ_N, Γ_R)` of the unit circle `S(0, 1) ⊂ ℝ²` into three
pairwise disjoint relatively open subsets of positive surface measure covering `S(0, 1)` up to a
null set. -/
structure BoundaryPartition where
  /-- Dirichlet boundary part `Γ_D ⊆ S(0, 1)`. -/
  Γ_D : Set (EuclideanSpace ℝ (Fin 2))
  /-- Neumann boundary part `Γ_N ⊆ S(0, 1)`. -/
  Γ_N : Set (EuclideanSpace ℝ (Fin 2))
  /-- Robin boundary part `Γ_R ⊆ S(0, 1)`. -/
  Γ_R : Set (EuclideanSpace ℝ (Fin 2))
  /-- `Γ_D` is contained in the unit circle. -/
  sub_D : Γ_D ⊆ unitCircle
  /-- `Γ_N` is contained in the unit circle. -/
  sub_N : Γ_N ⊆ unitCircle
  /-- `Γ_R` is contained in the unit circle. -/
  sub_R : Γ_R ⊆ unitCircle
  /-- `Γ_D` is relatively open in the unit circle. -/
  isOpen_D : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' Γ_D)
  /-- `Γ_N` is relatively open in the unit circle. -/
  isOpen_N : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' Γ_N)
  /-- `Γ_R` is relatively open in the unit circle. -/
  isOpen_R : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' Γ_R)
  /-- The closures of the three parts cover the unit circle. -/
  cover : closure Γ_D ∪ closure Γ_N ∪ closure Γ_R = unitCircle
  /-- `Γ_D` and `Γ_N` are disjoint. -/
  disjoint_DN : Disjoint Γ_D Γ_N
  /-- `Γ_D` and `Γ_R` are disjoint. -/
  disjoint_DR : Disjoint Γ_D Γ_R
  /-- `Γ_N` and `Γ_R` are disjoint. -/
  disjoint_NR : Disjoint Γ_N Γ_R
  /-- The uncovered boundary set has zero surface measure. -/
  ae_cover : diskSurfaceMeasure (unitCircle \ (Γ_D ∪ Γ_N ∪ Γ_R)) = 0
  /-- `Γ_D` has positive surface measure. -/
  pos_D : 0 < diskSurfaceMeasure Γ_D
  /-- `Γ_N` has positive surface measure. -/
  pos_N : 0 < diskSurfaceMeasure Γ_N
  /-- `Γ_R` has positive surface measure. -/
  pos_R : 0 < diskSurfaceMeasure Γ_R

private lemma measurableSet_of_isOpen_unitCircle {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : S ⊆ unitCircle)
    (hopen : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S)) :
    MeasurableSet S := by
  have hemb : MeasurableEmbedding (Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) :=
    (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).isClosedEmbedding_subtypeVal
      |>.measurableEmbedding
  have himg : Subtype.val '' ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S) = S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
  rw [← himg]
  exact hemb.measurableSet_image.mpr hopen.measurableSet

/-- Measurability of the Dirichlet part `Γ_D`. -/
theorem BoundaryPartition.measurableSet_D (P : BoundaryPartition) : MeasurableSet P.Γ_D :=
  measurableSet_of_isOpen_unitCircle P.sub_D P.isOpen_D

/-- Measurability of the Neumann part `Γ_N`. -/
theorem BoundaryPartition.measurableSet_N (P : BoundaryPartition) : MeasurableSet P.Γ_N :=
  measurableSet_of_isOpen_unitCircle P.sub_N P.isOpen_N

/-- Measurability of the Robin part `Γ_R`. -/
theorem BoundaryPartition.measurableSet_R (P : BoundaryPartition) : MeasurableSet P.Γ_R :=
  measurableSet_of_isOpen_unitCircle P.sub_R P.isOpen_R

/-- Compactness of the closure `closure Γ_R`. -/
theorem BoundaryPartition.isCompact_closure_R (P : BoundaryPartition) :
    IsCompact (closure P.Γ_R) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset isClosed_closure
    (isClosed_sphere.closure_subset_iff.mpr P.sub_R)

/-- Nonemptiness of `Γ_D`. -/
theorem BoundaryPartition.nonempty_D (P : BoundaryPartition) : P.Γ_D.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ P.pos_D.ne' (by rw [h, measure_empty])

/-- Nonemptiness of `Γ_N`. -/
theorem BoundaryPartition.nonempty_N (P : BoundaryPartition) : P.Γ_N.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ P.pos_N.ne' (by rw [h, measure_empty])

/-- Nonemptiness of `Γ_R`. -/
theorem BoundaryPartition.nonempty_R (P : BoundaryPartition) : P.Γ_R.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ P.pos_R.ne' (by rw [h, measure_empty])

private lemma isOpen_preimage_unitCircle_inter {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) :
    IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' (unitCircle ∩ U)) := by
  have hpre : (Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' (unitCircle ∩ U) =
      (Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' U := by ext ⟨x, _⟩; simp
  rw [hpre]; exact hU.preimage continuous_subtype_val

private lemma diskSurfaceMeasure_pos_of_isOpen_nonempty {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : S ⊆ unitCircle)
    (hopen : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S))
    (hne : S.Nonempty) : 0 < diskSurfaceMeasure S := by
  have hmeas : MeasurableSet S := measurableSet_of_isOpen_unitCircle hsub hopen
  rw [diskSurfaceMeasure_eq_map_haarAddCircle, Measure.map_apply measurable_circleParam hmeas,
    smul_apply, smul_eq_mul]
  have hpre_open : IsOpen (circleParam ⁻¹' S) := by
    have hcomp : circleParam ⁻¹' S = TauCeti.circleSphereHomeomorph ⁻¹'
        ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S) := by
      ext t; simp only [Set.mem_preimage, circleParam_apply]
    rw [hcomp]; exact hopen.preimage TauCeti.circleSphereHomeomorph.continuous
  have hpre_ne : (circleParam ⁻¹' S).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨TauCeti.circleSphereHomeomorph.symm ⟨x, hsub hx⟩, ?_⟩
    change circleParam (TauCeti.circleSphereHomeomorph.symm ⟨x, hsub hx⟩) ∈ S
    rwa [circleParam_apply, Homeomorph.apply_symm_apply]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    (hpre_open.measure_pos _ hpre_ne).ne'

private lemma haarAddCircle_singleton (t : AddCircle (2 * Real.pi)) :
    AddCircle.haarAddCircle (T := 2 * Real.pi) ({t} : Set (AddCircle (2 * Real.pi))) = 0 := by
  by_contra hne
  let f : ℕ → AddCircle (2 * Real.pi) := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : AddCircle (2 * Real.pi))
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hmn)
    have hbd : ∀ j : ℕ, 0 < ((j : ℝ) + 2)⁻¹ ∧ ((j : ℝ) + 2)⁻¹ ≤ 1 / 2 := fun j ↦
      ⟨by positivity, by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
    have hlt : |(((n : ℝ) + 2)⁻¹ - ((m : ℝ) + 2)⁻¹)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [(hbd m).1, (hbd m).2, (hbd n).1, (hbd n).2, Real.pi_gt_three]
    have hk0 : k = 0 := by
      by_contra hk'
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
      have hge : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
      have heq : (k : ℝ) * (2 * Real.pi) = ((n : ℝ) + 2)⁻¹ - ((m : ℝ) + 2)⁻¹ := by
        simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hk
      linarith [heq ▸ hge]
    rw [hk0, zero_zsmul] at hk
    have hinv : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective (by linarith)
    exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)
  have hconst : ∀ n : ℕ, AddCircle.haarAddCircle (T := 2 * Real.pi) ({f n} : Set _) =
      AddCircle.haarAddCircle (T := 2 * Real.pi) ({t} : Set _) := fun n ↦ by
    rw [← show (· + (t - f n)) ⁻¹' ({t} : Set _) = ({f n} : Set _) by ext s; simp]
    exact (measurePreserving_add_right (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (t - f n)).measure_preimage (measurableSet_singleton t).nullMeasurableSet
  have hsum : ∑' n : ℕ, AddCircle.haarAddCircle (T := 2 * Real.pi) ({f n} : Set _) ≤ 1 := by
    rw [← measure_iUnion (fun m n hmn ↦ Set.disjoint_singleton.mpr fun h ↦ hmn (hf_inj h))
      fun _ ↦ measurableSet_singleton _]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  simp_rw [hconst] at hsum
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum
  exact absurd hsum (by simp)

private lemma diskSurfaceMeasure_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    diskSurfaceMeasure ({x} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [diskSurfaceMeasure_eq_map_haarAddCircle,
    Measure.map_apply measurable_circleParam (measurableSet_singleton x), smul_apply, smul_eq_mul]
  have hsub : (circleParam ⁻¹' ({x} : Set (EuclideanSpace ℝ (Fin 2)))).Subsingleton :=
    fun t₁ ht₁ t₂ ht₂ ↦ TauCeti.circleSphereHomeomorph.injective
      (Subtype.ext (by simpa [circleParam_apply] using ht₁.trans ht₂.symm))
  rcases hsub.eq_empty_or_singleton with hempty | ⟨t, ht⟩
  · simp [hempty]
  · rw [ht, haarAddCircle_singleton t, mul_zero]

private lemma diskSurfaceMeasure_finite {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) :
    diskSurfaceMeasure S = 0 := by
  have : NullSingletonClass diskSurfaceMeasure := ⟨diskSurfaceMeasure_singleton⟩
  exact hS.measure_zero diskSurfaceMeasure

private lemma closure_eq_unitCircle_of_ae_cover {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : U ⊆ unitCircle) (hae : diskSurfaceMeasure (unitCircle \ U) = 0) :
    closure U = unitCircle := by
  apply Set.Subset.antisymm (isClosed_sphere.closure_subset_iff.mpr hsub)
  intro x hx
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  have hpos := diskSurfaceMeasure_pos_of_isOpen_nonempty Set.inter_subset_left
    (isOpen_preimage_unitCircle_inter hV) ⟨x, hx, hxV⟩
  by_contra hempty
  have hsub_diff : unitCircle ∩ V ⊆ unitCircle \ U :=
    fun y ⟨hyC, hyV⟩ ↦ ⟨hyC, fun hyU ↦ hempty ⟨y, hyV, hyU⟩⟩
  exact hpos.ne' (measure_mono_null hsub_diff hae)

private def basePoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma mem_unitCircle_of_sq_add {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ∈ unitCircle := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))]

private lemma basePoint_mem_unitCircle : basePoint ∈ unitCircle :=
  mem_unitCircle_of_sq_add (by norm_num)

private lemma norm_sq_sub_basePoint_of_mem_unitCircle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCircle) : ‖x - basePoint‖ ^ 2 = 2 - 2 * x 0 := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hnorm_x : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq x
    rw [hx1, one_pow, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, basePoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  linarith

private lemma smallDirichletPartition_ae_cover {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 5 / 4) :
    diskSurfaceMeasure (unitCircle \
      ((unitCircle ∩ ball basePoint ε) ∪
        (unitCircle ∩ ((closedBall basePoint ε)ᶜ ∩ {x | 0 < x 1})) ∪
        (unitCircle ∩ ((closedBall basePoint ε)ᶜ ∩ {x | x 1 < 0})))) = 0 := by
  let c₀ : ℝ := 1 - ε ^ 2 / 2
  let s₀ : ℝ := Real.sqrt (1 - c₀ ^ 2)
  let pts : Set (EuclideanSpace ℝ (Fin 2)) :=
    {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![c₀, s₀],
      WithLp.toLp 2 ![c₀, -s₀]}
  refine measure_mono_null (t := pts) (fun x ⟨hx, hnot⟩ ↦ ?_)
    (diskSurfaceMeasure_finite (by simp [pts]))
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq x
    rw [mem_sphere_zero_iff_norm.mp hx, one_pow, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  by_cases hball : dist x basePoint ≤ ε
  · have hdeq : dist x basePoint = ε :=
      le_antisymm hball (not_lt.mp fun hlt ↦ hnot (Or.inl (Or.inl ⟨hx, hlt⟩)))
    have hx0 : x 0 = c₀ := by
      have h := norm_sq_sub_basePoint_of_mem_unitCircle hx
      rw [← dist_eq_norm, hdeq] at h; dsimp [c₀]; linarith
    have hx1_sq : x 1 ^ 2 = s₀ ^ 2 := by
      have hε2 : ε ^ 2 < 2 := by nlinarith
      rw [Real.sq_sqrt (by dsimp [c₀]; nlinarith [sq_nonneg ε]), ← hx0]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with h1 | h1
    · right; right; left; ext i; fin_cases i <;> simp [hx0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [hx0, h1]
  · have hx1_zero : x 1 = 0 := by
      rcases lt_trichotomy (x 1) 0 with hneg | hz | hpos
      · exact absurd (Or.inr ⟨hx, hball, hneg⟩) hnot
      · exact hz
      · exact absurd (Or.inl (Or.inr ⟨hx, hball, hpos⟩)) hnot
    rcases sq_eq_one_iff.mp (show x 0 ^ 2 = 1 by rw [hx1_zero] at hsq; linarith) with h1 | h1
    · left; ext i; fin_cases i <;> simp [h1, hx1_zero]
    · right; left; ext i; fin_cases i <;> simp [h1, hx1_zero]

private lemma vertical_not_mem_closedBall {ε s : ℝ} (hs : s ^ 2 = 1) (hε : ε < 5 / 4) :
    (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)) ∉ closedBall basePoint ε := by
  have hm : (WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)) ∈ unitCircle :=
    mem_unitCircle_of_sq_add (by linarith)
  have hsq2 : ‖(WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)) - basePoint‖ ^ 2 = 2 := by
    simpa using norm_sq_sub_basePoint_of_mem_unitCircle hm
  rw [mem_closedBall, dist_eq_norm, not_le]
  nlinarith [norm_nonneg ((WithLp.toLp 2 ![0, s] : EuclideanSpace ℝ (Fin 2)) - basePoint)]

/-- One-parameter family of boundary partitions with Dirichlet arc `S(0, 1) ∩ B((1, 0), ε)`
for `0 < ε < 5/4` (at `ε = 1`, this yields three equal `2π/3` arcs). -/
def smallDirichletPartition (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 5 / 4) :
    BoundaryPartition where
  Γ_D := unitCircle ∩ ball basePoint ε
  Γ_N := unitCircle ∩ ((closedBall basePoint ε)ᶜ ∩ {x | 0 < x 1})
  Γ_R := unitCircle ∩ ((closedBall basePoint ε)ᶜ ∩ {x | x 1 < 0})
  sub_D := Set.inter_subset_left
  sub_N := Set.inter_subset_left
  sub_R := Set.inter_subset_left
  isOpen_D := isOpen_preimage_unitCircle_inter isOpen_ball
  isOpen_N := isOpen_preimage_unitCircle_inter (isClosed_closedBall.isOpen_compl.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous))
  isOpen_R := isOpen_preimage_unitCircle_inter (isClosed_closedBall.isOpen_compl.inter
    (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const))
  cover := by
    rw [← closure_union, ← closure_union]
    exact closure_eq_unitCircle_of_ae_cover
      (Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        Set.inter_subset_left)
      (smallDirichletPartition_ae_cover hε0 hε)
  disjoint_DN := Set.disjoint_left.mpr fun _ hxD hxN ↦ hxN.2.1 (ball_subset_closedBall hxD.2)
  disjoint_DR := Set.disjoint_left.mpr fun _ hxD hxR ↦ hxR.2.1 (ball_subset_closedBall hxD.2)
  disjoint_NR := Set.disjoint_left.mpr fun x hxN hxR ↦ by
    have h1 : 0 < x 1 := hxN.2.2; have h2 : x 1 < 0 := hxR.2.2; linarith
  ae_cover := smallDirichletPartition_ae_cover hε0 hε
  pos_D := diskSurfaceMeasure_pos_of_isOpen_nonempty Set.inter_subset_left
    (isOpen_preimage_unitCircle_inter isOpen_ball) ⟨basePoint, basePoint_mem_unitCircle,
      mem_ball_self hε0⟩
  pos_N := diskSurfaceMeasure_pos_of_isOpen_nonempty Set.inter_subset_left
    (isOpen_preimage_unitCircle_inter (isClosed_closedBall.isOpen_compl.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)))
    ⟨WithLp.toLp 2 ![0, 1], mem_unitCircle_of_sq_add (by norm_num),
      vertical_not_mem_closedBall (by norm_num) hε, by simp⟩
  pos_R := diskSurfaceMeasure_pos_of_isOpen_nonempty Set.inter_subset_left
    (isOpen_preimage_unitCircle_inter (isClosed_closedBall.isOpen_compl.inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
    ⟨WithLp.toLp 2 ![0, -1], mem_unitCircle_of_sq_add (by norm_num),
      vertical_not_mem_closedBall (by norm_num) hε, by simp⟩

/-- Dirichlet arc of `smallDirichletPartition`. -/
@[simp]
theorem smallDirichletPartition_Γ_D (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 5 / 4) :
    (smallDirichletPartition ε hε0 hε).Γ_D =
      unitCircle ∩ ball (WithLp.toLp 2 ![1, 0]) ε := by
  rfl

/-- Concrete canonical boundary partition of the unit circle into three open `2π/3` arcs. -/
def canonicalBoundaryPartition : BoundaryPartition :=
  smallDirichletPartition 1 zero_lt_one (by norm_num)

/-! ### Part 2: The Hilbert Space `V = DirichletSpace P` -/

/-- The mixed-Dirichlet Sobolev space `V = {v ∈ H¹(D(0, 1)) : v = 0 on Γ_D}`, equipped with the
Dirichlet gradient inner product `⟪u, v⟫_V = ⟪∇u, ∇v⟫_{L²(D(0, 1))}`. -/
structure DirichletSpace (P : BoundaryPartition) where
  /-- Underlying element of the closed mixed-Dirichlet submodule of `W^{1,2}(D(0, 1))`. -/
  toSubmodule : TauCeti.PDE.scalarMixedDirichletSubmodule zero_lt_two
    isBoundedLipschitzDomain_unitDisk P.Γ_D

/-- Extensionality for `DirichletSpace P`. -/
@[ext]
theorem DirichletSpace.ext {P : BoundaryPartition} {u v : DirichletSpace P}
    (h : u.toSubmodule = v.toSubmodule) : u = v := by cases u; cases v; congr

instance instAddCommGroupDirichletSpace (P : BoundaryPartition) :
    AddCommGroup (DirichletSpace P) where
  add u v := ⟨u.toSubmodule + v.toSubmodule⟩
  add_assoc u v w := DirichletSpace.ext (add_assoc u.toSubmodule v.toSubmodule w.toSubmodule)
  zero := ⟨0⟩
  zero_add u := DirichletSpace.ext (zero_add u.toSubmodule)
  add_zero u := DirichletSpace.ext (add_zero u.toSubmodule)
  nsmul n u := ⟨n • u.toSubmodule⟩
  nsmul_zero u := DirichletSpace.ext (zero_smul ℕ u.toSubmodule)
  nsmul_succ n u := DirichletSpace.ext (succ_nsmul u.toSubmodule n)
  neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  sub_eq_add_neg u v := DirichletSpace.ext (sub_eq_add_neg u.toSubmodule v.toSubmodule)
  zsmul n u := ⟨n • u.toSubmodule⟩
  zsmul_zero' u := DirichletSpace.ext (SubNegMonoid.zsmul_zero' u.toSubmodule)
  zsmul_succ' n u := DirichletSpace.ext (SubNegMonoid.zsmul_succ' n u.toSubmodule)
  zsmul_neg' n u := DirichletSpace.ext (SubNegMonoid.zsmul_neg' n u.toSubmodule)
  neg_add_cancel u := DirichletSpace.ext (neg_add_cancel u.toSubmodule)
  add_comm u v := DirichletSpace.ext (add_comm u.toSubmodule v.toSubmodule)

instance instModuleDirichletSpace (P : BoundaryPartition) :
    Module ℝ (DirichletSpace P) where
  smul c u := ⟨c • u.toSubmodule⟩
  one_smul u := DirichletSpace.ext (one_smul ℝ u.toSubmodule)
  mul_smul c d u := DirichletSpace.ext (mul_smul c d u.toSubmodule)
  smul_zero c := DirichletSpace.ext (smul_zero c)
  smul_add c u v := DirichletSpace.ext (smul_add c u.toSubmodule v.toSubmodule)
  add_smul c d u := DirichletSpace.ext (add_smul c d u.toSubmodule)
  zero_smul u := DirichletSpace.ext (zero_smul ℝ u.toSubmodule)

/-- Coercion of `0 : DirichletSpace P` to the underlying submodule. -/
@[simp] theorem DirichletSpace.toSubmodule_zero (P : BoundaryPartition) :
    (0 : DirichletSpace P).toSubmodule = 0 := by rfl

/-- Coercion of addition in `DirichletSpace P` to the underlying submodule. -/
@[simp] theorem DirichletSpace.toSubmodule_add {P : BoundaryPartition} (u v : DirichletSpace P) :
    (u + v).toSubmodule = u.toSubmodule + v.toSubmodule := by rfl

/-- Coercion of negation in `DirichletSpace P` to the underlying submodule. -/
@[simp] theorem DirichletSpace.toSubmodule_neg {P : BoundaryPartition} (u : DirichletSpace P) :
    (-u).toSubmodule = -u.toSubmodule := by rfl

/-- Coercion of subtraction in `DirichletSpace P` to the underlying submodule. -/
@[simp] theorem DirichletSpace.toSubmodule_sub {P : BoundaryPartition} (u v : DirichletSpace P) :
    (u - v).toSubmodule = u.toSubmodule - v.toSubmodule := by rfl

/-- Coercion of scalar multiplication in `DirichletSpace P` to the underlying submodule. -/
@[simp] theorem DirichletSpace.toSubmodule_smul {P : BoundaryPartition} (c : ℝ)
    (u : DirichletSpace P) : (c • u).toSubmodule = c • u.toSubmodule := by rfl

private lemma exists_poincare_dirichletSpace (P : BoundaryPartition) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DirichletSpace P,
      C * ‖u.toSubmodule.1‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u.toSubmodule.1‖ ^ 2 := by
  have hconn : IsPreconnected (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitDisk_coe]; exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  obtain ⟨C, hC, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet zero_lt_two
    isBoundedLipschitzDomain_unitDisk hconn P.pos_D
  exact ⟨C, hC, fun u ↦ hpoinc u.toSubmodule.1 u.toSubmodule.2⟩

private lemma submodule_eq_zero_of_norm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Submodule ℝ E} {u : M} (h : ‖(u : E)‖ = 0) : u = 0 :=
  Subtype.ext (norm_eq_zero.mp h)

private lemma submodule_bilinear_add_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Submodule ℝ E} (a : E →L[ℝ] E →L[ℝ] ℝ) (u v w : M) :
    a (u + v : M).1 w.1 = a u.1 w.1 + a v.1 w.1 := by
  rw [Submodule.coe_add, map_add, add_apply]

private lemma submodule_bilinear_smul_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Submodule ℝ E} (a : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v : M) :
    a (c • u : M).1 v.1 = starRingEnd ℝ c * a u.1 v.1 := by
  rw [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]

/-- Exposed inner-product core on `DirichletSpace P` induced by the `L²` gradient pairing. -/
@[expose, instance_reducible]
def dirichletSpaceCore (P : BoundaryPartition) :
    InnerProductSpace.Core ℝ (DirichletSpace P) where
  inner u v := TauCeti.PDE.dirichletEnergyForm unitDisk u.toSubmodule.1 v.toSubmodule.1
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact TauCeti.PDE.dirichletEnergyForm_symm unitDisk v.toSubmodule.1 u.toSubmodule.1
  re_inner_nonneg u := by
    change 0 ≤ TauCeti.PDE.dirichletEnergyForm unitDisk u.toSubmodule.1 u.toSubmodule.1
    rw [TauCeti.PDE.dirichletEnergyForm_self]
    exact sq_nonneg _
  definite u hu := by
    change TauCeti.PDE.dirichletEnergyForm unitDisk u.toSubmodule.1 u.toSubmodule.1 = 0 at hu
    rw [TauCeti.PDE.dirichletEnergyForm_self] at hu
    obtain ⟨C, hC, hpoinc⟩ := exists_poincare_dirichletSpace P
    have hle := hpoinc u
    rw [hu] at hle
    have hsq0 : ‖u.toSubmodule.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hC
    have hnorm0 : ‖u.toSubmodule.1‖ = 0 := by
      nlinarith [sq_nonneg ‖u.toSubmodule.1‖, norm_nonneg u.toSubmodule.1]
    exact DirichletSpace.ext (submodule_eq_zero_of_norm_eq_zero hnorm0)
  add_left u v w := by
    exact submodule_bilinear_add_left (TauCeti.PDE.dirichletEnergyForm unitDisk)
      u.toSubmodule v.toSubmodule w.toSubmodule
  smul_left u v c := by
    exact submodule_bilinear_smul_left (TauCeti.PDE.dirichletEnergyForm unitDisk)
      c u.toSubmodule v.toSubmodule

instance instNormedAddCommGroupDirichletSpace (P : BoundaryPartition) :
    NormedAddCommGroup (DirichletSpace P) :=
  (dirichletSpaceCore P).toNormedAddCommGroup

instance instInnerProductSpaceDirichletSpace (P : BoundaryPartition) :
    InnerProductSpace ℝ (DirichletSpace P) :=
  InnerProductSpace.ofCore (dirichletSpaceCore P).toCore

/-- The Dirichlet inner product on `DirichletSpace P` is the `L²` inner product of gradients. -/
theorem inner_dirichletSpace_eq {P : BoundaryPartition} (u v : DirichletSpace P) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.gradient u.toSubmodule.1, TauCeti.W1p.gradient v.toSubmodule.1⟫_ℝ :=
  TauCeti.PDE.dirichletEnergyForm_apply unitDisk u.toSubmodule.1 v.toSubmodule.1

/-- Integral representation of the Dirichlet inner product on `unitDisk`. -/
theorem inner_dirichletSpace_eq_integral {P : BoundaryPartition} (u v : DirichletSpace P) :
    ⟪u, v⟫_ℝ =
      ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient u.toSubmodule.1 x, TauCeti.W1p.gradient v.toSubmodule.1 x⟫_ℝ := by
  rw [inner_dirichletSpace_eq, MeasureTheory.L2.inner_def]

/-- The Dirichlet norm on `DirichletSpace P` equals the `L²` norm of the gradient. -/
theorem norm_dirichletSpace_eq {P : BoundaryPartition} (u : DirichletSpace P) :
    ‖u‖ = ‖TauCeti.W1p.gradient u.toSubmodule.1‖ := by
  have hsq : ‖u‖ ^ 2 = ‖TauCeti.W1p.gradient u.toSubmodule.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletSpace_eq, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u, norm_nonneg (TauCeti.W1p.gradient u.toSubmodule.1)]

private lemma completeSpace_of_submodule_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Submodule ℝ E} [CompleteSpace M]
    {F : Type*} [NormedAddCommGroup F]
    (f : F → M) (g : M → F) (hfg : ∀ a, f (g a) = a)
    (hsub : ∀ x y : F, f (x - y) = f x - f y)
    {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x : F, c * ‖(f x : E)‖ ≤ ‖x‖)
    (hhi : ∀ x : F, ‖x‖ ≤ ‖(f x : E)‖) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hfc : CauchySeq (fun n ↦ f (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← hsub, ← Submodule.norm_coe]
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (hlo (u m - u n)) hd) hc.le
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hfc
  refine ⟨g a, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hd := hN n hn
  rw [dist_eq_norm, ← hfg a, ← hsub, ← Submodule.norm_coe] at hd
  exact lt_of_le_of_lt (hhi (u n - g a)) hd

instance instCompleteSpaceDirichletSpace (P : BoundaryPartition) :
    CompleteSpace (DirichletSpace P) := by
  obtain ⟨C, hC, hpoinc⟩ := exists_poincare_dirichletSpace P
  have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  refine completeSpace_of_submodule_equiv DirichletSpace.toSubmodule DirichletSpace.mk
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hsqrtC (fun x ↦ ?_) (fun x ↦ ?_)
  · have hp := hpoinc x
    rw [← norm_dirichletSpace_eq] at hp
    have hsq : (Real.sqrt C * ‖x.toSubmodule.1‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.le]; exact hp
    nlinarith [mul_nonneg hsqrtC.le (norm_nonneg x.toSubmodule.1), norm_nonneg x]
  · rw [norm_dirichletSpace_eq]
    exact TauCeti.W1p.norm_gradient_le x.toSubmodule.1

/-- Continuous linear inclusion `DirichletSpace P →L[ℝ] W^{1,2}(D(0, 1))`. -/
def dirichletToW1pL (P : BoundaryPartition) :
    DirichletSpace P →L[ℝ] TauCeti.W1p volume unitDisk 2 :=
  let h := exists_poincare_dirichletSpace P
  let C := Classical.choose h
  let hC := (Classical.choose_spec h).1
  let hpoinc := (Classical.choose_spec h).2
  let lin : DirichletSpace P →ₗ[ℝ] TauCeti.W1p volume unitDisk 2 :=
    { toFun := fun u ↦ u.toSubmodule.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  lin.mkContinuous (1 / Real.sqrt C) fun u ↦ by
    have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    have hp : C * ‖u.toSubmodule.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_dirichletSpace_eq]; exact hpoinc u
    have h1 : Real.sqrt C * ‖u.toSubmodule.1‖ ≤ ‖u‖ := by
      have hsq : (Real.sqrt C * ‖u.toSubmodule.1‖) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC.le]; exact hp
      nlinarith [mul_nonneg hsqrtC.le (norm_nonneg u.toSubmodule.1), norm_nonneg u]
    change ‖u.toSubmodule.1‖ ≤ 1 / Real.sqrt C * ‖u‖
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrtC]
    exact h1

/-- Evaluation of `dirichletToW1pL`. -/
@[simp]
theorem dirichletToW1pL_apply (P : BoundaryPartition) (u : DirichletSpace P) :
    dirichletToW1pL P u = u.toSubmodule.1 := by
  simp [dirichletToW1pL]

/-- Boundary trace operator `τ : V →L[ℝ] H^{1/2}(∂Ω)` valued in the quotient trace space. -/
def dirichletTraceH12L (P : BoundaryPartition) :
    DirichletSpace P →L[ℝ] TauCeti.PDE.BoundaryTraceSpace unitDisk :=
  (TauCeti.PDE.boundaryTraceQuotL unitDisk).comp (dirichletToW1pL P)

/-- Unapplied definitional equation for `dirichletTraceH12L`. -/
theorem dirichletTraceH12L_def (P : BoundaryPartition) :
    dirichletTraceH12L P = (TauCeti.PDE.boundaryTraceQuotL unitDisk).comp (dirichletToW1pL P) := by
  rfl

/-- Evaluation of `dirichletTraceH12L`. -/
@[simp]
theorem dirichletTraceH12L_apply (P : BoundaryPartition) (u : DirichletSpace P) :
    dirichletTraceH12L P u = TauCeti.PDE.boundaryTraceQuotL unitDisk u.toSubmodule.1 := by
  simp [dirichletTraceH12L_def]

private def opNormOfQuot {E M : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Submodule ℝ M}
    (f : E →L[ℝ] (M ⧸ S)) : ℝ := ‖f‖

private lemma le_opNormOfQuot {E M : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Submodule ℝ M}
    (f : E →L[ℝ] (M ⧸ S)) (x : E) : ‖f x‖ ≤ opNormOfQuot f * ‖x‖ :=
  f.le_opNorm x

private lemma opNormOfQuot_le_bound {E M : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {S : Submodule ℝ M}
    (f : E →L[ℝ] (M ⧸ S)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) :
    opNormOfQuot f ≤ C :=
  f.opNorm_le_bound hC h

/-- Operator norm `‖τ‖` of the boundary trace map `dirichletTraceH12L P`. -/
def traceOpNorm (P : BoundaryPartition) : ℝ :=
  opNormOfQuot (dirichletTraceH12L P)

/-- Operator-norm inequality `‖τ u‖_{H^{1/2}(∂Ω)} ≤ ‖τ‖ ‖u‖_V`. -/
theorem norm_dirichletTraceH12L_le (P : BoundaryPartition) (u : DirichletSpace P) :
    ‖dirichletTraceH12L P u‖ ≤ traceOpNorm P * ‖u‖ :=
  le_opNormOfQuot (dirichletTraceH12L P) u

/-- Operator-norm upper bound characterization for `traceOpNorm P`. -/
theorem traceOpNorm_le_bound (P : BoundaryPartition) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : DirichletSpace P, ‖dirichletTraceH12L P u‖ ≤ C * ‖u‖) :
    traceOpNorm P ≤ C :=
  opNormOfQuot_le_bound (dirichletTraceH12L P) hC h

/-- Boundary trace operator `V →L[ℝ] L²(S(0, 1), σ)`. -/
def dirichletTraceL2L (P : BoundaryPartition) :
    DirichletSpace P →L[ℝ] MeasureTheory.Lp ℝ 2 diskSurfaceMeasure :=
  diskTraceL.comp (dirichletToW1pL P)

/-- Unapplied definitional equation for `dirichletTraceL2L`. -/
theorem dirichletTraceL2L_def (P : BoundaryPartition) :
    dirichletTraceL2L P = diskTraceL.comp (dirichletToW1pL P) := by rfl

/-- Evaluation of `dirichletTraceL2L`. -/
@[simp]
theorem dirichletTraceL2L_apply (P : BoundaryPartition) (u : DirichletSpace P) :
    dirichletTraceL2L P u = diskTraceL u.toSubmodule.1 := by
  simp [dirichletTraceL2L_def]

private lemma exists_nonzero_trace_dirichletSpace (P : BoundaryPartition) :
    ∃ u : DirichletSpace P,
      0 < ‖u‖ ∧ ∀ {p : ℝ}, 2 ≤ p →
        0 < (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (ENNReal.ofReal p) diskSurfaceMeasure).toReal := by
  obtain ⟨x₁, hx₁⟩ := P.nonempty_N
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_N ⟨x₁, P.sub_N hx₁⟩ hx₁
  let bump : ContDiffBump x₁ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  obtain ⟨w, hw_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitDisk) (p := 2) isOpen_univ (bump.contDiff (n := 1)).contDiffOn
    (by rw [closure_unitDisk]; exact isCompact_closedBall 0 1) subset_closure (subset_univ _)
  have htr_ae : (diskTraceL w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] bump := by
    rw [diskTraceL_apply]
    exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
      isBoundedLipschitzDomain_unitDisk bump.continuous.continuousOn hw_val
  have hw_mem : w ∈ TauCeti.PDE.scalarMixedDirichletSubmodule zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D := by
    rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff]; refine Lp.ext ?_
    have hpart := TauCeti.PDE.partialBoundaryTraceL_ae_eq zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D w
    rw [← diskTraceL_apply] at hpart
    filter_upwards [hpart, ae_restrict_of_ae htr_ae, ae_restrict_mem P.measurableSet_D,
      Lp.coeFn_zero ℝ 2 (diskSurfaceMeasure.restrict P.Γ_D)] with x h1 h2 hxD h0
    rw [h1, h2, h0]
    exact bump.zero_of_le_dist (by
      simpa [mem_ball] using fun (hxb : x ∈ ball x₁ r) ↦ Set.disjoint_left.mp P.disjoint_DN hxD
        (hr_sub (show dist (⟨x, P.sub_D hxD⟩ : unitCircle) ⟨x₁, P.sub_N hx₁⟩ < r from hxb)))
  let u : DirichletSpace P := ⟨⟨w, hw_mem⟩⟩
  have hS_pos : 0 < diskSurfaceMeasure (unitCircle ∩ ball x₁ (r / 2)) :=
    diskSurfaceMeasure_pos_of_isOpen_nonempty Set.inter_subset_left
      (isOpen_preimage_unitCircle_inter isOpen_ball)
      ⟨x₁, P.sub_N hx₁, mem_ball_self (half_pos hr_pos)⟩
  have hLp_pos : ∀ {p : ℝ}, 2 ≤ p →
      0 < (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal := fun {p} hp ↦ by
    have hp_pos : 0 < p := by linarith
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hmem : MemLp (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure := by
      obtain ⟨_, _, hC⟩ := exists_lipschitz_trace_Lp_embedding isBoundedLipschitzDomain_unitDisk hp
      simpa only [dirichletTraceL2L_apply, diskTraceL_apply] using (hC u.toSubmodule.1).1
    have htr_u : (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
        bump := by simpa only [dirichletTraceL2L_apply] using htr_ae
    refine ENNReal.toReal_pos ?_ hmem.eLpNorm_lt_top.ne
    refine ne_of_gt ?_
    rw [eLpNorm_congr_ae htr_u,
      eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top bump.continuous.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
    refine ENNReal.rpow_pos ?_ ?_
    · calc 0 < diskSurfaceMeasure (unitCircle ∩ ball x₁ (r / 2)) := hS_pos
        _ = ∫⁻ _x in unitCircle ∩ ball x₁ (r / 2), (1 : ℝ≥0∞) ∂diskSurfaceMeasure := by
              rw [setLIntegral_const, one_mul]
        _ ≤ ∫⁻ x in unitCircle ∩ ball x₁ (r / 2), ‖bump x‖ₑ ^ p ∂diskSurfaceMeasure :=
              setLIntegral_mono' (isClosed_sphere.measurableSet.inter isOpen_ball.measurableSet)
                fun x hx ↦ by
                  rw [bump.one_of_mem_closedBall (ball_subset_closedBall hx.2), eNorm_one,
                    ENNReal.one_rpow]
        _ ≤ ∫⁻ x, ‖bump x‖ₑ ^ p ∂diskSurfaceMeasure := setLIntegral_le_lintegral _ _
    · have hne : eLpNorm (bump : EuclideanSpace ℝ (Fin 2) → ℝ) (ENNReal.ofReal p)
          diskSurfaceMeasure ≠ ⊤ := by rw [← eLpNorm_congr_ae htr_u]; exact hmem.eLpNorm_lt_top.ne
      rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top bump.continuous.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le] at hne
      intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hne; exact hne rfl
  refine ⟨u, ?_, hLp_pos⟩
  by_contra hnorm
  have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hnorm) (norm_nonneg u))
  have hpos2 := hLp_pos (le_refl 2)
  rw [hu0, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 diskSurfaceMeasure), eLpNorm_zero,
    ENNReal.toReal_zero] at hpos2
  exact lt_irrefl 0 hpos2

private lemma mem_of_mkQL_norm_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} [IsClosed (S : Set E)] {u : E} (h : ‖S.mkQL u‖ = 0) : u ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).mp (norm_eq_zero.mp h)

private lemma norm_nonneg_of_mkQL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} [IsClosed (S : Set E)] (u : E) : 0 ≤ ‖S.mkQL u‖ :=
  norm_nonneg _

/-- Positivity of the trace operator norm `traceOpNorm P > 0`. -/
theorem traceOpNorm_pos (P : BoundaryPartition) : 0 < traceOpNorm P := by
  obtain ⟨u, _, hu_Lp⟩ := exists_nonzero_trace_dirichletSpace P
  have hpos_img : 0 < ‖dirichletTraceH12L P u‖ := by
    have hnn : 0 ≤ ‖dirichletTraceH12L P u‖ := by
      simpa only [dirichletTraceH12L_apply, TauCeti.PDE.boundaryTraceQuotL_def] using
        norm_nonneg_of_mkQL (S := (TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule)
          u.toSubmodule.1
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have h0' :
        ‖(TauCeti.w1p0Submodule volume unitDisk 2).toSubmodule.mkQL u.toSubmodule.1‖ = 0 := by
      simpa only [dirichletTraceH12L_apply, TauCeti.PDE.boundaryTraceQuotL_def] using h0.symm
    have hmem0 : u.toSubmodule.1 ∈ TauCeti.w1p0Submodule volume unitDisk 2 :=
      mem_of_mkQL_norm_eq_zero h0'
    rw [TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero zero_lt_two
      isBoundedLipschitzDomain_unitDisk] at hmem0
    have hpos2 := hu_Lp (le_refl 2)
    rw [dirichletTraceL2L_apply, diskTraceL_apply, hmem0,
      eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 diskSurfaceMeasure), eLpNorm_zero,
      ENNReal.toReal_zero] at hpos2
    exact lt_irrefl 0 hpos2
  have hle := norm_dirichletTraceH12L_le P u
  by_contra hle0
  have h0 : traceOpNorm P ≤ 0 := not_lt.mp hle0
  nlinarith [norm_nonneg u]

/-! ### Part 3: Optimal Trace Constants `β_p` and `Lᵖ` Trace Estimates -/

/-- Optimal boundary trace constant
`β_p = inf {C > 0 : ∀ u ∈ V, ‖u|_{∂Ω}‖_{Lᵖ(∂Ω)} ≤ C ‖u‖_V}`. -/
def betaConst (P : BoundaryPartition) (p : ℝ) : ℝ :=
  sInf {C : ℝ | 0 < C ∧ ∀ u : DirichletSpace P,
    (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤ C * ‖u‖}

/-- Unapplied definitional equation for `betaConst`. -/
theorem betaConst_def :
    betaConst = fun P p ↦
      sInf {C : ℝ | 0 < C ∧ ∀ u : DirichletSpace P,
        (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
          (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤ C * ‖u‖} := by rfl

/-- Boundary trace of any `u ∈ DirichletSpace P` lies in `Lᵖ(S(0, 1), σ)` for every `p ≥ 2`. -/
theorem memLp_dirichletTrace (P : BoundaryPartition) {p : ℝ} (hp : 2 ≤ p)
    (u : DirichletSpace P) :
    MeasureTheory.MemLp (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure := by
  obtain ⟨_, _, hC⟩ := exists_lipschitz_trace_Lp_embedding isBoundedLipschitzDomain_unitDisk hp
  simpa only [dirichletTraceL2L_apply, diskTraceL_apply] using (hC u.toSubmodule.1).1

private lemma betaConst_set_nonempty (P : BoundaryPartition) {p : ℝ} (hp : 2 ≤ p) :
    {C : ℝ | 0 < C ∧ ∀ u : DirichletSpace P,
      (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤ C * ‖u‖}.Nonempty := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_lipschitz_trace_Lp_embedding isBoundedLipschitzDomain_unitDisk hp
  refine ⟨C₀ * (‖dirichletToW1pL P‖ + 1), by positivity, fun u ↦ ?_⟩
  have h1 : (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤ C₀ * ‖u.toSubmodule.1‖ := by
    simpa only [dirichletTraceL2L_apply, diskTraceL_apply] using (hbound u.toSubmodule.1).2.2
  have h2 : ‖u.toSubmodule.1‖ ≤ (‖dirichletToW1pL P‖ + 1) * ‖u‖ := by
    have hle := (dirichletToW1pL P).le_opNorm u
    rw [dirichletToW1pL_apply] at hle
    nlinarith [norm_nonneg u]
  calc
    (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal
        ≤ C₀ * ‖u.toSubmodule.1‖ := h1
    _ ≤ C₀ * ((‖dirichletToW1pL P‖ + 1) * ‖u‖) := by gcongr
    _ = C₀ * (‖dirichletToW1pL P‖ + 1) * ‖u‖ := by ring

/-- Positivity `0 < betaConst P p` for every `p ≥ 2`. -/
theorem betaConst_pos (P : BoundaryPartition) {p : ℝ} (hp : 2 ≤ p) : 0 < betaConst P p := by
  obtain ⟨u, hu_pos, hu_Lp⟩ := exists_nonzero_trace_dirichletSpace P
  have hratio_pos :
      0 < (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal / ‖u‖ :=
    div_pos (hu_Lp hp) hu_pos
  have hle :
      (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal / ‖u‖ ≤ betaConst P p := by
    rw [betaConst_def]
    refine le_csInf (betaConst_set_nonempty P hp) fun C ⟨_, hC⟩ ↦ ?_
    rw [div_le_iff₀ hu_pos]
    exact hC u
  exact lt_of_lt_of_le hratio_pos hle

/-- Optimal `Lᵖ(S(0, 1))` trace bound `‖u|_{∂Ω}‖_{Lᵖ(∂Ω)} ≤ β_p ‖u‖_V`. -/
theorem eLpNorm_dirichletTrace_le (P : BoundaryPartition) {p : ℝ} (hp : 2 ≤ p)
    (u : DirichletSpace P) :
    (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤ betaConst P p * ‖u‖ := by
  by_cases hu0 : ‖u‖ = 0
  · have hu : u = 0 := norm_eq_zero.mp hu0
    subst hu
    rw [map_zero, norm_zero, mul_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 diskSurfaceMeasure),
      eLpNorm_zero, ENNReal.toReal_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    rw [← div_le_iff₀ hu_pos, betaConst_def]
    refine le_csInf (betaConst_set_nonempty P hp) fun C ⟨_, hC⟩ ↦ ?_
    rw [div_le_iff₀ hu_pos]
    exact hC u

/-- Restricted `Lᵖ(S)` trace bound `‖u|_S‖_{Lᵖ(S)} ≤ β_p ‖u‖_V` for any subset `S`. -/
theorem eLpNorm_dirichletTrace_restrict_le (P : BoundaryPartition)
    (S : Set (EuclideanSpace ℝ (Fin 2))) {p : ℝ} (hp : 2 ≤ p) (u : DirichletSpace P) :
    (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) (diskSurfaceMeasure.restrict S)).toReal ≤ betaConst P p * ‖u‖ := by
  have hmem := memLp_dirichletTrace P hp u
  have hmono : eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) (diskSurfaceMeasure.restrict S) ≤
      eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  exact (ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne hmono).trans
    (eLpNorm_dirichletTrace_le P hp u)

/-- Comparison `β_p ≤ λ_p ‖τ‖` from any `H^{1/2}(∂Ω) → Lᵖ(∂Ω)` embedding constant `λ_p`. -/
theorem betaConst_le_mul_traceOpNorm (P : BoundaryPartition) {p lamP : ℝ} (_hp : 2 ≤ p)
    (hlamP : 0 < lamP)
    (hbound : ∀ u : TauCeti.W1p volume unitDisk 2,
      (MeasureTheory.eLpNorm (diskTraceL u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal ≤
        lamP * ‖TauCeti.PDE.boundaryTraceQuotL unitDisk u‖) :
    betaConst P p ≤ lamP * traceOpNorm P := by
  rw [betaConst_def]
  refine csInf_le ⟨0, fun C hC ↦ hC.1.le⟩ ⟨mul_pos hlamP (traceOpNorm_pos P), fun u ↦ ?_⟩
  calc
    (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure).toReal
        ≤ lamP * ‖dirichletTraceH12L P u‖ := by
          simpa only [dirichletTraceL2L_apply, dirichletTraceH12L_apply] using
            hbound u.toSubmodule.1
    _ ≤ lamP * (traceOpNorm P * ‖u‖) := by gcongr; exact norm_dirichletTraceH12L_le P u
    _ = lamP * traceOpNorm P * ‖u‖ := by ring

/-- Explicit `β_p ≤ λ_p ‖τ‖` comparison using `lambdaConst p` from Proposition 2.1. -/
theorem betaConst_le_lambdaConst_mul (P : BoundaryPartition) {p : ℝ} (hp : 2 ≤ p) :
    betaConst P p ≤ lambdaConst p * traceOpNorm P :=
  betaConst_le_mul_traceOpNorm P hp (lambdaConst_pos hp) fun u ↦
    (disk_trace_Lp_embedding hp u).2

/-- Simplified `β_p ≤ λ_p ‖τ‖` comparison for `p ≥ 3` using `lambdaConstGeThree p`
(Remark 2.1). -/
theorem betaConst_le_lambdaConstGeThree_mul (P : BoundaryPartition) {p : ℝ} (hp : 3 ≤ p) :
    betaConst P p ≤ lambdaConstGeThree p * traceOpNorm P :=
  betaConst_le_mul_traceOpNorm P (by linarith) (lambdaConstGeThree_pos hp) fun u ↦
    disk_trace_Lp_embedding_ge_three hp u

/-- Power bound `β_p^p ≤ 𝒞^{p-2} p^{(p-2)/2} ‖τ‖^p` for every `p ≥ 3`. -/
theorem betaConst_rpow_le_of_ge_three (P : BoundaryPartition) {p : ℝ} (hp : 3 ≤ p) :
    betaConst P p ^ p ≤
      curlyC ^ (p - 2) * p ^ ((p - 2) / 2) * traceOpNorm P ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hβ_pos : 0 < betaConst P p := betaConst_pos P (by linarith)
  have hlam_pos : 0 < lambdaConstGeThree p := lambdaConstGeThree_pos hp
  have hT_pos : 0 < traceOpNorm P := traceOpNorm_pos P
  calc
    betaConst P p ^ p ≤ (lambdaConstGeThree p * traceOpNorm P) ^ p :=
      Real.rpow_le_rpow hβ_pos.le (betaConst_le_lambdaConstGeThree_mul P hp) hp0
    _ = lambdaConstGeThree p ^ p * traceOpNorm P ^ p :=
      Real.mul_rpow hlam_pos.le hT_pos.le
    _ = curlyC ^ (p - 2) * p ^ ((p - 2) / 2) * traceOpNorm P ^ p := by
      rw [lambdaConstGeThree_rpow hp]

/-- Trace-adjusted Sobolev constant `C = 𝒞 · max(‖τ‖, ‖τ‖²)`, absorbing the true trace operator
norm `‖τ‖` into the power-series contraction threshold `Λ` (see `README.md#formalization-notes`). -/
def constantC (P : BoundaryPartition) : ℝ :=
  curlyC * max (traceOpNorm P) (traceOpNorm P ^ 2)

/-- Unapplied definitional equation for `constantC`. -/
theorem constantC_def :
    constantC = fun P ↦ curlyC * max (traceOpNorm P) (traceOpNorm P ^ 2) := by rfl

/-- Evaluation formula for `constantC`. -/
@[simp]
theorem constantC_apply (P : BoundaryPartition) :
    constantC P = curlyC * max (traceOpNorm P) (traceOpNorm P ^ 2) := by rfl

/-- Positivity `0 < constantC P`. -/
theorem constantC_pos (P : BoundaryPartition) : 0 < constantC P := by
  rw [constantC_apply]
  exact mul_pos curlyC_pos (lt_of_lt_of_le (traceOpNorm_pos P) (le_max_left _ _))

/-- Key trace-power inequality `β_{m+2}^{m+2} ≤ (m + 2)^{m/2} C^m` for all `m ≥ 2` and all
admissible partitions `P` (regardless of whether `‖τ‖ ≤ 1` or `‖τ‖ > 1`). -/
theorem betaConst_pow_add_two_le (P : BoundaryPartition) {m : ℕ} (hm : 2 ≤ m) :
    betaConst P (m + 2 : ℝ) ^ (m + 2) ≤
      ((m + 2 : ℝ) ^ ((m : ℝ) / 2)) * constantC P ^ m := by
  have hm3 : (3 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 2)
  have hT_pos : 0 < traceOpNorm P := traceOpNorm_pos P
  have hβ_pos : 0 < betaConst P (m + 2 : ℝ) := betaConst_pos P (by linarith)
  have h1 := betaConst_rpow_le_of_ge_three P hm3
  have hcast : ((m + 2 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; rfl
  have hrpow_lhs : betaConst P (m + 2 : ℝ) ^ (m + 2 : ℝ) =
      betaConst P (m + 2 : ℝ) ^ (m + 2) := by rw [← hcast, Real.rpow_natCast]
  have hrpow_C : curlyC ^ ((m + 2 : ℝ) - 2) = curlyC ^ m := by
    have heq : (m + 2 : ℝ) - 2 = (m : ℝ) := by ring
    rw [heq, Real.rpow_natCast]
  have hrpow_T : traceOpNorm P ^ (m + 2 : ℝ) = traceOpNorm P ^ (m + 2) := by
    rw [← hcast, Real.rpow_natCast]
  have hsub : ((m + 2 : ℝ) - 2) / 2 = (m : ℝ) / 2 := by ring
  rw [hrpow_lhs, hrpow_T, hrpow_C, hsub] at h1
  have hT_pow : traceOpNorm P ^ (m + 2) ≤ max (traceOpNorm P) (traceOpNorm P ^ 2) ^ m := by
    rcases le_total (traceOpNorm P) 1 with hle1 | hge1
    · have hmax : max (traceOpNorm P) (traceOpNorm P ^ 2) = traceOpNorm P :=
        max_eq_left (by nlinarith)
      rw [hmax, pow_add]
      have hsq : traceOpNorm P ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hT_pos.le m]
    · have hmax : max (traceOpNorm P) (traceOpNorm P ^ 2) = traceOpNorm P ^ 2 :=
        max_eq_right (by nlinarith)
      rw [hmax, ← pow_mul]
      exact pow_le_pow_right₀ hge1 (by omega)
  calc
    betaConst P (m + 2 : ℝ) ^ (m + 2)
        ≤ curlyC ^ m * (m + 2 : ℝ) ^ ((m : ℝ) / 2) * traceOpNorm P ^ (m + 2) := h1
    _ ≤ curlyC ^ m * (m + 2 : ℝ) ^ ((m : ℝ) / 2) *
          max (traceOpNorm P) (traceOpNorm P ^ 2) ^ m :=
          mul_le_mul_of_nonneg_left hT_pow (mul_nonneg (pow_nonneg curlyC_pos.le m) (by positivity))
    _ = ((m + 2 : ℝ) ^ ((m : ℝ) / 2)) * constantC P ^ m := by
          rw [constantC_apply, mul_pow]; ring

/-! ### Part 4: Robin Boundary Data, `M_0`, `Λ`, `Φ_ad`, Right-Hand Side `L`, and Weak Solutions -/

/-- Scoped compactness instance on `closure P.Γ_R` enabling the sup norm on
`C(closure P.Γ_R, ℝ)`. -/
scoped instance instCompactSpaceClosureR (P : BoundaryPartition) :
    CompactSpace (closure P.Γ_R) :=
  isCompact_iff_compactSpace.mp P.isCompact_closure_R

/-- Boundary data `(α, φ_N, g, φ_R)` for the exponential Robin Laplace problem `(S)`. -/
structure RobinBoundaryData (P : BoundaryPartition) where
  /-- Asymmetry exponent `α ∈ (0, 1)`. -/
  α : ℝ
  /-- Strict positivity `0 < α`. -/
  hα0 : 0 < α
  /-- Upper bound `α < 1`. -/
  hα1 : α < 1
  /-- Neumann boundary datum `ϕ ∈ L²(Γ_N)`. -/
  φ_N : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_N)
  /-- Non-vanishing hypothesis `ϕ ≠ 0`. -/
  hφ_N_ne : φ_N ≠ 0
  /-- Robin source datum `g ∈ L²(Γ_R)`. -/
  g : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_R)
  /-- Continuous Robin weight `φ ∈ C⁰(closure Γ_R)`. -/
  φ_R : C(closure P.Γ_R, ℝ)

/-- Extension by zero of the Robin weight `D.φ_R` from `closure P.Γ_R` to `ℝ²`. -/
def phiRVal (P : BoundaryPartition) (D : RobinBoundaryData P)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if hx : x ∈ closure P.Γ_R then D.φ_R ⟨x, hx⟩ else 0

/-- Evaluation of `phiRVal` inside `closure P.Γ_R`. -/
theorem phiRVal_of_mem {P : BoundaryPartition} (D : RobinBoundaryData P)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure P.Γ_R) :
    phiRVal P D x = D.φ_R ⟨x, hx⟩ := by
  classical
  simp [phiRVal, hx]

/-- Evaluation of `phiRVal` outside `closure P.Γ_R`. -/
theorem phiRVal_of_not_mem {P : BoundaryPartition} (D : RobinBoundaryData P)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure P.Γ_R) :
    phiRVal P D x = 0 := by
  classical
  simp [phiRVal, hx]

/-- Pointwise bound `|phiRVal P D x| ≤ ‖D.φ_R‖`. -/
theorem abs_phiRVal_le_norm (P : BoundaryPartition) (D : RobinBoundaryData P)
    (x : EuclideanSpace ℝ (Fin 2)) : |phiRVal P D x| ≤ ‖D.φ_R‖ := by
  by_cases hx : x ∈ closure P.Γ_R
  · rw [phiRVal_of_mem D hx]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm D.φ_R ⟨x, hx⟩
  · rw [phiRVal_of_not_mem D hx, abs_zero]; exact norm_nonneg D.φ_R

/-- Nonnegativity of `phiRVal` when `D.φ_R` is nonnegative on `closure P.Γ_R`. -/
theorem phiRVal_nonneg_of (P : BoundaryPartition) (D : RobinBoundaryData P)
    (h : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ phiRVal P D x := by
  by_cases hx : x ∈ closure P.Γ_R
  · rw [phiRVal_of_mem D hx]; exact h ⟨x, hx⟩
  · rw [phiRVal_of_not_mem D hx]

/-- Measurability of `phiRVal P D`. -/
theorem measurable_phiRVal (P : BoundaryPartition) (D : RobinBoundaryData P) :
    Measurable (phiRVal P D) := by
  classical
  intro s hs
  have hemb : MeasurableEmbedding (Subtype.val : closure P.Γ_R → EuclideanSpace ℝ (Fin 2)) :=
    (isClosed_closure (s := P.Γ_R)).isClosedEmbedding_subtypeVal.measurableEmbedding
  have hpre : phiRVal P D ⁻¹' s =
      (Subtype.val '' (D.φ_R ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (closure P.Γ_R)ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    by_cases hx : x ∈ closure P.Γ_R
    · rw [phiRVal_of_mem D hx]; split_ifs <;> simp [hx]
    · rw [phiRVal_of_not_mem D hx]; split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine (hemb.measurableSet_image.mpr (D.φ_R.continuous.measurable hs)).union ?_
  split_ifs
  · exact isClosed_closure.measurableSet.compl
  · exact MeasurableSet.empty

/-- A priori energy bound constant `M_0 = β_2 (‖ϕ‖_{L²(Γ_N)} + ‖g‖_{L²(Γ_R)})`. -/
def constantM0 (P : BoundaryPartition) (D : RobinBoundaryData P) : ℝ :=
  betaConst P 2 * (‖D.φ_N‖ + ‖D.g‖)

/-- Unapplied definitional equation for `constantM0`. -/
theorem constantM0_def : constantM0 = fun P D ↦ betaConst P 2 * (‖D.φ_N‖ + ‖D.g‖) := by rfl

/-- Evaluation formula for `constantM0`. -/
@[simp]
theorem constantM0_apply (P : BoundaryPartition) (D : RobinBoundaryData P) :
    constantM0 P D = betaConst P 2 * (‖D.φ_N‖ + ‖D.g‖) := by rfl

/-- Strict positivity `0 < constantM0 P D` (using `ϕ ≠ 0`). -/
theorem constantM0_pos (P : BoundaryPartition) (D : RobinBoundaryData P) : 0 < constantM0 P D := by
  rw [constantM0_apply]
  have hβ : 0 < betaConst P 2 := betaConst_pos P (le_refl 2)
  have hφ : 0 < ‖D.φ_N‖ := norm_pos_iff.mpr D.hφ_N_ne
  exact mul_pos hβ (by linarith [norm_nonneg D.g])

/-- Denominator `β_3³ M_0 + β_4⁴ M_0² + (C M_0)³ R(C M_0)` of the admissibility threshold `Λ`. -/
def constantLambdaDenom (P : BoundaryPartition) (D : RobinBoundaryData P) : ℝ :=
  betaConst P 3 ^ 3 * constantM0 P D + betaConst P 4 ^ 4 * constantM0 P D ^ 2 +
    (constantC P * constantM0 P D) ^ 3 * entireRReal (constantC P * constantM0 P D)

/-- Evaluation formula for `constantLambdaDenom`. -/
@[simp]
theorem constantLambdaDenom_apply (P : BoundaryPartition) (D : RobinBoundaryData P) :
    constantLambdaDenom P D =
      betaConst P 3 ^ 3 * constantM0 P D + betaConst P 4 ^ 4 * constantM0 P D ^ 2 +
        (constantC P * constantM0 P D) ^ 3 * entireRReal (constantC P * constantM0 P D) := by rfl

/-- Strict positivity `0 < constantLambdaDenom P D`. -/
theorem constantLambdaDenom_pos (P : BoundaryPartition) (D : RobinBoundaryData P) :
    0 < constantLambdaDenom P D := by
  rw [constantLambdaDenom_apply]
  have hβ3 : 0 < betaConst P 3 := betaConst_pos P (by norm_num)
  have hβ4 : 0 < betaConst P 4 := betaConst_pos P (by norm_num)
  have hM0 : 0 < constantM0 P D := constantM0_pos P D
  have hC : 0 < constantC P := constantC_pos P
  have hR : 0 < entireRReal (constantC P * constantM0 P D) := entireRReal_pos (by positivity)
  positivity

/-- Admissibility threshold `Λ = [β_3³ M_0 + β_4⁴ M_0² + (C M_0)³ R(C M_0)]⁻¹` (eq. (2.11)). -/
def constantLambda (P : BoundaryPartition) (D : RobinBoundaryData P) : ℝ :=
  (constantLambdaDenom P D)⁻¹

/-- Unapplied definitional equation for `constantLambda`. -/
theorem constantLambda_def :
    constantLambda = fun P D ↦ (constantLambdaDenom P D)⁻¹ := by rfl

/-- Evaluation formula for `constantLambda`. -/
@[simp]
theorem constantLambda_apply (P : BoundaryPartition) (D : RobinBoundaryData P) :
    constantLambda P D = (constantLambdaDenom P D)⁻¹ := by rfl

/-- Strict positivity `0 < constantLambda P D`. -/
theorem constantLambda_pos (P : BoundaryPartition) (D : RobinBoundaryData P) :
    0 < constantLambda P D :=
  inv_pos.mpr (constantLambdaDenom_pos P D)

/-- Cancellation identity `Λ · (β_3³ M_0 + β_4⁴ M_0² + (C M_0)³ R(C M_0)) = 1`. -/
theorem constantLambda_mul_denom (P : BoundaryPartition) (D : RobinBoundaryData P) :
    constantLambda P D * constantLambdaDenom P D = 1 :=
  inv_mul_cancel₀ (constantLambdaDenom_pos P D).ne'

/-- Admissibility condition `φ ∈ Φ_ad` with contraction parameter `ξ ∈ (0, 1)`:
`0 ≤ φ(x) ≤ ξ Λ` for all `x ∈ closure Γ_R` (eq. (2.10)). -/
def AdmissibleRobinWeight (P : BoundaryPartition) (D : RobinBoundaryData P) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ < 1 ∧ ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y ∧ D.φ_R y ≤ ξ * constantLambda P D

/-- Unapplied definitional equation for `AdmissibleRobinWeight`. -/
theorem admissibleRobinWeight_def :
    AdmissibleRobinWeight = fun P D ξ ↦
      0 < ξ ∧ ξ < 1 ∧ ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y ∧ D.φ_R y ≤ ξ * constantLambda P D := by
  rfl

/-- Nonnegativity of `D.φ_R` from admissibility. -/
theorem phi_R_nonneg_of_admissible {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) (y : closure P.Γ_R) : 0 ≤ D.φ_R y :=
  (hadm.2.2 y).1

/-- Nonnegativity of `phiRVal P D` from admissibility. -/
theorem phiRVal_nonneg_of_admissible {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ phiRVal P D x :=
  phiRVal_nonneg_of P D (phi_R_nonneg_of_admissible hadm) x

/-- Sup-norm bound `‖D.φ_R‖ ≤ ξ Λ` from admissibility. -/
theorem norm_phi_R_le_of_admissible {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) : ‖D.φ_R‖ ≤ ξ * constantLambda P D := by
  have hnn : 0 ≤ ξ * constantLambda P D := mul_nonneg hadm.1.le (constantLambda_pos P D).le
  rw [ContinuousMap.norm_le _ hnn]
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (hadm.2.2 y).1]
  exact (hadm.2.2 y).2

private lemma abs_integral_mul_dirichletTrace_restrict_le (P : BoundaryPartition)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict S)) (v : DirichletSpace P) :
    |∫ x, (f : EuclideanSpace ℝ (Fin 2) → ℝ) x *
        (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) x
      ∂(diskSurfaceMeasure.restrict S)| ≤ ‖f‖ * (betaConst P 2 * ‖v‖) := by
  have hv_mem : MemLp (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) 2
      (diskSurfaceMeasure.restrict S) :=
    (Lp.memLp (dirichletTraceL2L P v)).restrict S
  let vS : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict S) := hv_mem.toLp _
  have hinner :
      ∫ x, (f : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) x
        ∂(diskSurfaceMeasure.restrict S) = ⟪f, vS⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp] with x hx
    rw [hx]; simp only [RCLike.inner_apply', conj_trivial]
  rw [hinner]
  have hvS_norm : ‖vS‖ ≤ betaConst P 2 * ‖v‖ := by
    rw [Lp.norm_def]
    have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have hcongr : eLpNorm (vS : EuclideanSpace ℝ (Fin 2) → ℝ) 2 (diskSurfaceMeasure.restrict S) =
        eLpNorm (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) (ENNReal.ofReal 2)
          (diskSurfaceMeasure.restrict S) := by
      rw [h2]; exact eLpNorm_congr_ae hv_mem.coeFn_toLp
    rw [hcongr]
    exact eLpNorm_dirichletTrace_restrict_le P S (le_refl 2) v
  exact (abs_real_inner_le_norm f vS).trans (mul_le_mul_of_nonneg_left hvS_norm (norm_nonneg f))

private def boundaryPairingL (P : BoundaryPartition) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (f : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict S)) :
    StrongDual ℝ (DirichletSpace P) :=
  let lin : DirichletSpace P →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        ∫ x, (f : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) x
          ∂(diskSurfaceMeasure.restrict S)
      map_add' := fun u v ↦ by
        have hint : ∀ w : DirichletSpace P,
            Integrable (fun x ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x *
              (dirichletTraceL2L P w : EuclideanSpace ℝ (Fin 2) → ℝ) x)
              (diskSurfaceMeasure.restrict S) := fun w ↦
          (Lp.memLp f).integrable_mul ((Lp.memLp (dirichletTraceL2L P w)).restrict S)
        rw [← integral_add (hint u) (hint v)]
        refine integral_congr_ae ?_
        have hadd := Lp.coeFn_add (dirichletTraceL2L P u) (dirichletTraceL2L P v)
        rw [← map_add] at hadd
        filter_upwards [ae_restrict_of_ae hadd] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        have hsmul := Lp.coeFn_smul c (dirichletTraceL2L P v)
        rw [← map_smul] at hsmul
        filter_upwards [ae_restrict_of_ae hsmul] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
  lin.mkContinuous (‖f‖ * betaConst P 2) fun v ↦ by
    rw [Real.norm_eq_abs, mul_assoc]
    exact abs_integral_mul_dirichletTrace_restrict_le P S f v

/-- Continuous linear right-hand side functional
`L(v) = ∫_{Γ_N} ϕ v dσ + ∫_{Γ_R} g v dσ` on `DirichletSpace P`. -/
def rhsFunctional (P : BoundaryPartition) (D : RobinBoundaryData P) :
    StrongDual ℝ (DirichletSpace P) :=
  boundaryPairingL P P.Γ_N D.φ_N + boundaryPairingL P P.Γ_R D.g

/-- Evaluation formula for `rhsFunctional`. -/
@[simp]
theorem rhsFunctional_apply (P : BoundaryPartition) (D : RobinBoundaryData P)
    (v : DirichletSpace P) :
    rhsFunctional P D v =
      (∫ x, (D.φ_N x) * (dirichletTraceL2L P v x) ∂(diskSurfaceMeasure.restrict P.Γ_N)) +
      (∫ x, (D.g x) * (dirichletTraceL2L P v x) ∂(diskSurfaceMeasure.restrict P.Γ_R)) := by
  simp [rhsFunctional, boundaryPairingL]

/-- Pointwise bound `|L(v)| ≤ M_0 ‖v‖_V`. -/
theorem abs_rhsFunctional_le (P : BoundaryPartition) (D : RobinBoundaryData P)
    (v : DirichletSpace P) : |rhsFunctional P D v| ≤ constantM0 P D * ‖v‖ := by
  rw [rhsFunctional_apply]
  have h1 := abs_integral_mul_dirichletTrace_restrict_le P P.Γ_N D.φ_N v
  have h2 := abs_integral_mul_dirichletTrace_restrict_le P P.Γ_R D.g v
  calc
    |(∫ x, D.φ_N x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_N)) +
        ∫ x, D.g x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_R)|
        ≤ |∫ x, D.φ_N x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_N)| +
            |∫ x, D.g x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_R)| :=
          abs_add_le _ _
    _ ≤ ‖D.φ_N‖ * (betaConst P 2 * ‖v‖) + ‖D.g‖ * (betaConst P 2 * ‖v‖) := add_le_add h1 h2
    _ = constantM0 P D * ‖v‖ := by rw [constantM0_apply]; ring

/-- Operator-norm bound `‖L‖ ≤ M_0`. -/
theorem norm_rhsFunctional_le (P : BoundaryPartition) (D : RobinBoundaryData P) :
    ‖rhsFunctional P D‖ ≤ constantM0 P D :=
  ContinuousLinearMap.opNorm_le_bound _ (constantM0_pos P D).le fun v ↦ by
    simpa [Real.norm_eq_abs] using abs_rhsFunctional_le P D v

/-- Weak formulation of the exponential Robin Laplace problem `(S)` in `DirichletSpace P`. -/
def IsWeakSolutionS (P : BoundaryPartition) (D : RobinBoundaryData P)
    (u : DirichletSpace P) : Prop :=
  ∀ v : DirichletSpace P,
    ⟪u, v⟫_ℝ +
      ∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P u x) *
          (dirichletTraceL2L P v x)
        ∂(diskSurfaceMeasure.restrict P.Γ_R) = rhsFunctional P D v

/-- Unapplied definitional equation for `IsWeakSolutionS`. -/
theorem isWeakSolutionS_def :
    IsWeakSolutionS = fun P D u ↦
      ∀ v : DirichletSpace P,
        ⟪u, v⟫_ℝ +
          ∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P u x) *
              (dirichletTraceL2L P v x)
            ∂(diskSurfaceMeasure.restrict P.Γ_R) = rhsFunctional P D v := by rfl

/-- Equivalence rewriting the weak formulation of `(S)` via the factored nonlinearity
`expRobinFactor D.α r * r = expRobinNonlin D.α r`. -/
theorem isWeakSolutionS_iff_factor (P : BoundaryPartition) (D : RobinBoundaryData P)
    (u : DirichletSpace P) :
    IsWeakSolutionS P D u ↔
      ∀ v : DirichletSpace P,
        ⟪u, v⟫_ℝ +
          ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P u x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
            ∂(diskSurfaceMeasure.restrict P.Γ_R) = rhsFunctional P D v := by
  rw [isWeakSolutionS_def]
  refine forall_congr' fun v ↦ ?_
  have hfun :
      (fun x ↦ phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P u x) *
          (dirichletTraceL2L P v x)) =
        (fun x ↦ phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P u x) *
          (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)) := by
    ext x; rw [← expRobinFactor_mul_self]; ring
  rw [hfun]

end Papers.arxiv_2603_00339

end
