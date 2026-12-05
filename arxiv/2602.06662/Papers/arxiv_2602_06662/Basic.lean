module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Quantitative Stability of the
   Betke-Henk-Wills Conjecture", arXiv:2602.06662 (v1), https://arxiv.org/abs/2602.06662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Foundations, Successive-Minima Perturbation Bounds, and the Box Case

Core definitions and foundational results for Chao Wang,
*Quantitative Stability of the Betke-Henk-Wills Conjecture*, `arXiv:2602.06662v1`:
standard integer lattice `stdLattice d` in `EuclideanSpace ℝ (Fin d)`, lattice point enumerator
`latticePointCount`, Betke-Henk-Wills bound `bhwBound`, axis-aligned boxes `boxBody`,
condition-number-controlled Lipschitz bounds for successive minima under linear transformations,
and verification of the Betke-Henk-Wills inequality for axis-aligned boxes.

## Main declarations

* `stdLattice`: the standard lattice `ℤ^d` inside `EuclideanSpace ℝ (Fin d)`.
* `latticePointCount`: the lattice point enumerator `G(K, Λ) = |K ∩ Λ|`.
* `bhwBound`: the Betke-Henk-Wills upper bound `∏ i, ⌊2 / λ_i(K, Λ) + 1⌋₊`.
* `BetkeHenkWillsHolds` / `BetkeHenkWillsConjecture`: the Betke-Henk-Wills inequality and
  general conjecture (`conj:main`).
* `boxBody`: axis-aligned origin-symmetric boxes `∏_{i=1}^d [-α_i, α_i]`.
* `successiveMin_map_equiv_bounds`: sharp condition-number-controlled two-sided bounds on
  `λ_i(T K, Λ)` for invertible linear transformations `T` (repaired form of `lem:lipschitz`).
* `betkeHenkWills_boxBody`: proof of the Betke-Henk-Wills inequality for axis-aligned boxes
  (`thm:box`).

## Source correspondence

* Section 1 (`conj:main`, `V2.tex:91-96`): `BetkeHenkWillsHolds`, `BetkeHenkWillsConjecture`.
* Section 2 (`lem:lipschitz`, `V2.tex:123-141`): `image_subset_smul_of_ball_bounds`,
  `successiveMin_map_equiv_bounds`.
* Section 3 (`thm:box`, `V2.tex:151-173`): `boxBody`, `successiveMin_stdLattice_boxBody`,
  `latticePointCount_stdLattice_boxBody`, `betkeHenkWills_boxBody`.
-/

public section

open Module Submodule
open scoped Pointwise Topology

namespace Papers.arxiv_2602_06662

/-! ### Standard lattice `ℤ^d` in `EuclideanSpace ℝ (Fin d)` -/

/-- The standard integer lattice `ℤ^d` as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def stdLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

lemma stdLattice_def (d : ℕ) :
    stdLattice d = Submodule.span ℤ (Set.range fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- A vector in `EuclideanSpace ℝ (Fin d)` lies in `stdLattice d` iff every coordinate is an
integer. -/
theorem mem_stdLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdLattice d ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  constructor
  · intro hx
    rw [stdLattice_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro i
      by_cases hij : i = j
      · subst hij
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    | zero =>
      intro i
      exact ⟨0, by simp⟩
    | add u v _ _ ihu ihv =>
      intro i
      obtain ⟨zu, hzu⟩ := ihu i
      obtain ⟨zv, hzv⟩ := ihv i
      exact ⟨zu + zv, by simp [hzu, hzv]⟩
    | smul a u _ ihu =>
      intro i
      obtain ⟨zu, hzu⟩ := ihu i
      exact ⟨a * zu, by simp [hzu]⟩
  · intro hx
    choose z hz using hx
    have hxeq : x = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply, hz i]
    rw [hxeq, stdLattice_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical `ℤ`-linear equivalence between `Fin d → ℤ` and `stdLattice d`. -/
noncomputable def stdLatticeEquiv (d : ℕ) : (Fin d → ℤ) ≃ₗ[ℤ] stdLattice d where
  toFun z := ⟨∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  map_add' z₁ z₂ := by
    ext i
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp [mul_smul, Finset.smul_sum]
  invFun x i := ⌊(x : EuclideanSpace ℝ (Fin d)) i⌋
  left_inv z := by
    ext i
    simp [Pi.single_apply]
  right_inv x := by
    ext i
    obtain ⟨z, hz⟩ := (mem_stdLattice_iff.1 x.2) i
    simp [Pi.single_apply, ← hz]

@[simp]
lemma stdLatticeEquiv_apply_coord {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    ((stdLatticeEquiv d z : stdLattice d) : EuclideanSpace ℝ (Fin d)) i = (z i : ℝ) := by
  simp [stdLatticeEquiv, Pi.single_apply]

instance instDiscreteTopologyStdLattice (d : ℕ) : DiscreteTopology (stdLattice d) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  ext i
  obtain ⟨z, hz⟩ := (mem_stdLattice_iff.1 x.2) i
  have hnorm : |(x : EuclideanSpace ℝ (Fin d)) i| < 1 := by
    calc |(x : EuclideanSpace ℝ (Fin d)) i|
        = ‖(x : EuclideanSpace ℝ (Fin d)) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := PiLp.norm_apply_le _ i
      _ = dist x 0 := by simp
      _ < 1 := hx
  rw [← hz, ← Int.cast_abs] at hnorm
  have habs_lt : |z| < (1 : ℤ) := (Int.cast_lt (R := ℝ)).1 (by simpa using hnorm)
  have hbounds := abs_lt.1 habs_lt
  have hz0 : z = 0 := by omega
  simp [← hz, hz0]

instance instIsZLatticeStdLattice (d : ℕ) : IsZLattice ℝ (stdLattice d) where
  span_top := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) ?_
    exact Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩)

/-! ### Origin-symmetric convex bodies, lattice point enumerator, and Betke-Henk-Wills bound -/

/-- A convex body `K` is `o`-symmetric (`K ∈ 𝒦^d_0`) if `x ∈ K` implies `-x ∈ K`. -/
@[expose] def IsOriginSymmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : Prop :=
  ∀ x ∈ K, -x ∈ K

@[simp]
lemma isOriginSymmetric_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) :
    IsOriginSymmetric K ↔ ∀ x ∈ K, -x ∈ K :=
  Iff.rfl

/-- The lattice point enumerator `G(K, Λ) = |K ∩ Λ|`. -/
@[expose] noncomputable def latticePointCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) : ℕ :=
  ((K : Set E) ∩ (L : Set E)).ncard

lemma latticePointCount_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) :
    latticePointCount L K = ((K : Set E) ∩ (L : Set E)).ncard :=
  rfl

private lemma finite_inter_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (K : ConvexBody E) :
    ((K : Set E) ∩ (L : Set E)).Finite :=
  AddSubgroup.finite_inter L.toAddSubgroup K.isBounded

/-- Monotonicity of `latticePointCount` with respect to body inclusion. -/
theorem latticePointCount_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] {K₁ K₂ : ConvexBody E} (h : K₁ ≤ K₂) :
    latticePointCount L K₁ ≤ latticePointCount L K₂ :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left (L : Set E) h)
    (finite_inter_lattice L K₂)

/-- Strict monotonicity of `latticePointCount` when `K₁ ∩ L ⊂ K₂ ∩ L`. -/
theorem latticePointCount_lt_of_ssubset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] {K₁ K₂ : ConvexBody E}
    (h : ((K₁ : Set E) ∩ (L : Set E)) ⊂ ((K₂ : Set E) ∩ (L : Set E))) :
    latticePointCount L K₁ < latticePointCount L K₂ :=
  Set.ncard_lt_ncard h (finite_inter_lattice L K₂)

/-- Invariance of `latticePointCount` under a continuous linear equivalence applied to both
the lattice and the body. -/
theorem latticePointCount_map_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) (K : ConvexBody E)
    (e : E ≃L[ℝ] F) :
    latticePointCount (L.map ((e : E →ₗ[ℝ] F).restrictScalars ℤ)) (K.map (e : E →L[ℝ] F)) =
      latticePointCount L K := by
  rw [latticePointCount_def, latticePointCount_def]
  have himg : ((K.map (e : E →L[ℝ] F) : Set F) ∩
      (L.map ((e : E →ₗ[ℝ] F).restrictScalars ℤ) : Set F)) =
      (e : E → F) '' ((K : Set E) ∩ (L : Set E)) := by
    rw [ConvexBody.coe_map, Submodule.map_coe, LinearMap.coe_restrictScalars]
    exact (Set.image_inter e.injective).symm
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- The Betke-Henk-Wills upper bound `ℛ(K, Λ) = ∏_{i=1}^d ⌊2 / λ_i(K, Λ) + 1⌋₊`. -/
@[expose] noncomputable def bhwBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) : ℕ :=
  ∏ i : Fin (Module.finrank ℝ E), ⌊2 / ZLattice.successiveMin L K i + 1⌋₊

lemma bhwBound_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) :
    bhwBound L K = ∏ i : Fin (Module.finrank ℝ E), ⌊2 / ZLattice.successiveMin L K i + 1⌋₊ :=
  rfl

/-- Every factor in `bhwBound` is at least `1`, so `1 ≤ bhwBound L K`. -/
theorem one_le_bhwBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) :
    1 ≤ bhwBound L K := by
  rw [bhwBound_def]
  refine Finset.one_le_prod fun i _ ↦ ?_
  have hnonneg : 0 ≤ 2 / ZLattice.successiveMin L K i :=
    div_nonneg zero_le_two (ZLattice.successiveMin_nonneg L K i)
  exact Nat.le_floor (by norm_num; linarith)

/-- Monotonicity of `bhwBound` with respect to body inclusion (`K₁ ≤ K₂ → ℛ(K₁) ≤ ℛ(K₂)`). -/
theorem bhwBound_mono_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K₁ K₂ : ConvexBody E}
    (hK₁ : 0 ∈ interior (K₁ : Set E)) (hK₂ : 0 ∈ interior (K₂ : Set E)) (h₁₂ : K₁ ≤ K₂) :
    bhwBound L K₁ ≤ bhwBound L K₂ := by
  rw [bhwBound_def, bhwBound_def]
  refine Finset.prod_le_prod fun i _ ↦ Nat.floor_mono ?_
  have hpos : 0 < ZLattice.successiveMin L K₂ i := ZLattice.successiveMin_pos L hK₂ i
  have hle : ZLattice.successiveMin L K₂ i ≤ ZLattice.successiveMin L K₁ i :=
    ZLattice.successiveMin_antitone_body L hK₁ h₁₂ i
  linarith [div_le_div_of_nonneg_left zero_le_two hpos hle]

/-- The Betke-Henk-Wills inequality `G(K, Λ) ≤ ℛ(K, Λ)` for a specific lattice and body. -/
@[expose] def BetkeHenkWillsHolds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) : Prop :=
  latticePointCount L K ≤ bhwBound L K

@[simp]
lemma betkeHenkWillsHolds_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (K : ConvexBody E) :
    BetkeHenkWillsHolds L K ↔ latticePointCount L K ≤ bhwBound L K :=
  Iff.rfl

/-- **Betke-Henk-Wills Conjecture** (`conj:main`, `V2.tex:91-96`): for every `o`-symmetric
convex body `K` with `0 ∈ interior K` and every full-rank discrete lattice `Λ` in `ℝ^d`,
`G(K, Λ) ≤ ∏_{i=1}^d ⌊2 / λ_i(K, Λ) + 1⌋₊`. -/
@[expose] def BetkeHenkWillsConjecture (d : ℕ) : Prop :=
  ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))),
    IsOriginSymmetric K → 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) →
    BetkeHenkWillsHolds L K

@[simp]
lemma betkeHenkWillsConjecture_iff (d : ℕ) :
    BetkeHenkWillsConjecture d ↔
      ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
        (K : ConvexBody (EuclideanSpace ℝ (Fin d))),
        IsOriginSymmetric K → 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) →
        BetkeHenkWillsHolds L K :=
  Iff.rfl

/-! ### Axis-aligned boxes `K_0 = ∏_{i=1}^d [-α_i, α_i]` -/

/-- The axis-aligned box `{x ∈ ℝ^d : ∀ i, |x_i| ≤ α_i}` with positive semi-axes `α_i > 0`. -/
noncomputable def boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ α i}
  convex' := by
    intro x hx y hy a b ha hb hab i
    calc |(a • x + b • y) i|
        = |a * x i + b * y i| := by simp
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * α i + b * α i := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
            (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = (a + b) * α i := by ring
      _ = α i := by rw [hab, one_mul]
  isCompact' := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ α i} =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
          {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc (-α i) (α i)} := by
      ext x
      simp [abs_le]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_pi_infinite fun _ ↦ isCompact_Icc)
  nonempty' := ⟨0, fun i ↦ by simp [(hα i).le]⟩

@[simp]
theorem mem_boxBody_iff {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxBody α hα ↔ ∀ i, |x i| ≤ α i :=
  Iff.rfl

/-- Every axis-aligned box is `o`-symmetric. -/
theorem isOriginSymmetric_boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    IsOriginSymmetric (boxBody α hα) := by
  intro x hx
  rw [mem_boxBody_iff] at hx ⊢
  intro i
  simpa using hx i

/-- Every axis-aligned box with positive semi-axes contains `0` in its interior. -/
theorem zero_mem_interior_boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
  have heq : (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc (-α i) (α i)} := by
    ext x
    simp [abs_le]
  rw [heq, interior_iInter_of_finite]
  simp only [Set.mem_iInter]
  intro i
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
    (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hsub : {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo (-α i) (α i)} ⊆
      interior {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc (-α i) (α i)} :=
    interior_maximal (fun x hx ↦ Set.Ioo_subset_Icc_self hx) (isOpen_Ioo.preimage hcont)
  exact hsub ⟨by simp [hα i], by simp [hα i]⟩

/-- A closed Euclidean ball of radius `r ≤ min_i α_i` is contained in `boxBody α hα`. -/
theorem closedBall_subset_boxBody {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {r : ℝ} (hr : ∀ i, r ≤ α i) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [SetLike.mem_coe, mem_boxBody_iff]
  intro i
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hcoord : |x i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x i
  exact hcoord.trans (hx.trans (hr i))

/-- `boxBody α hα` is contained in the closed Euclidean ball of radius `R * √d` when `α_i ≤ R`. -/
theorem boxBody_subset_closedBall {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    {R : ℝ} (hR : 0 ≤ R) (hαR : ∀ i, α i ≤ R) :
    (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R * Real.sqrt d) := by
  intro x hx
  rw [SetLike.mem_coe, mem_boxBody_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (R * Real.sqrt d) ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, R ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i), hx i, hαR i]
      _ = (d : ℝ) * R ^ 2 := by simp
      _ = (R * Real.sqrt d) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg hR (Real.sqrt_nonneg d), hsum⟩

/-- Exact lattice point count `G(K, ℤ^d) = ∏_{i=1}^d (2 ⌊α_i⌋_+ + 1)` for a box (`thm:box`). -/
theorem latticePointCount_stdLattice_boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    latticePointCount (stdLattice d) (boxBody α hα) = ∏ i : Fin d, (2 * ⌊α i⌋₊ + 1) := by
  rw [latticePointCount_def]
  let S : Fin d → Finset ℤ := fun i ↦ Finset.Icc (-↑⌊α i⌋₊) (↑⌊α i⌋₊)
  have hbij : Set.BijOn (fun z : ∀ i : Fin d, S i ↦
        (stdLatticeEquiv d (fun i ↦ (z i : ℤ)) : EuclideanSpace ℝ (Fin d)))
      Set.univ ((boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩ (stdLattice d : Set _)) := by
    refine ⟨fun z _ ↦ ⟨?_, (stdLatticeEquiv d _).2⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_boxBody_iff]
      intro i
      simp only [stdLatticeEquiv_apply_coord]
      have hz := Finset.mem_Icc.1 (z i).2
      have hfloor : (⌊α i⌋₊ : ℝ) ≤ α i := Nat.floor_le (hα i).le
      rw [abs_le]
      constructor
      · have h1 : -((⌊α i⌋₊ : ℕ) : ℝ) ≤ ((z i : ℤ) : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).2 hz.1
        linarith
      · have h2 : ((z i : ℤ) : ℝ) ≤ (⌊α i⌋₊ : ℝ) := by exact_mod_cast hz.2
        exact h2.trans hfloor
    · intro z₁ _ z₂ _ heq
      ext i
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
      simp only [stdLatticeEquiv_apply_coord, Int.cast_inj] at hcoord
      exact hcoord
    · intro x hx
      obtain ⟨hxK, hxL⟩ := hx
      rw [SetLike.mem_coe, mem_boxBody_iff] at hxK
      choose z hz using mem_stdLattice_iff.1 hxL
      have hzS : ∀ i, z i ∈ S i := by
        intro i
        have habs : |(z i : ℝ)| ≤ α i := by simpa [hz i] using hxK i
        rw [abs_le] at habs
        rw [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · have hneg : ((-z i : ℤ) : ℝ) ≤ α i := by
            rw [Int.cast_neg]
            linarith
          rcases le_or_gt 0 (-z i) with hnonneg | hneg'
          · lift (-z i) to ℕ using hnonneg with n hn
            have hn_le : n ≤ ⌊α i⌋₊ := Nat.le_floor (by exact_mod_cast hneg)
            have : (-z i : ℤ) ≤ (⌊α i⌋₊ : ℤ) := by omega
            omega
          · have : (0 : ℤ) ≤ (⌊α i⌋₊ : ℤ) := Int.natCast_nonneg _
            omega
        · rcases le_or_gt 0 (z i) with hnonneg | hneg'
          · lift (z i) to ℕ using hnonneg with n hn
            have hn_le : n ≤ ⌊α i⌋₊ := Nat.le_floor (by exact_mod_cast habs.2)
            omega
          · have : (0 : ℤ) ≤ (⌊α i⌋₊ : ℤ) := Int.natCast_nonneg _
            omega
      refine ⟨fun i ↦ ⟨z i, hzS i⟩, Set.mem_univ _, ?_⟩
      ext i
      simp [hz i]
  rw [← hbij.image_eq, Set.ncard_image_of_injective _ (Set.injOn_univ.1 hbij.injOn),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [S, Fintype.card_coe, Int.card_Icc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  omega

/-- Exact successive minima `λ_i(K, ℤ^d) = 1 / α_i` for an axis-aligned box with
`α_0 ≥ ... ≥ α_{d-1} > 0` (`thm:box`). -/
theorem successiveMin_stdLattice_boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (i : Fin d) :
    ZLattice.successiveMin (stdLattice d) (boxBody α hα)
        (i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm) =
      1 / α i := by
  set idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm
  let v : Fin (idx + 1) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ EuclideanSpace.single ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩ (1 : ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    refine EuclideanSpace.orthonormal_single.linearIndependent.comp _ ?_
    intro a b hab
    ext
    simpa using congr_arg Fin.val hab
  have hvL : ∀ j, v j ∈ stdLattice d := fun j ↦ Submodule.subset_span ⟨_, rfl⟩
  have hvK : ∀ j, v j ∈ (1 / α i) • (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    intro j
    refine ⟨α i • v j, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_boxBody_iff]
      intro k
      by_cases hk : k = ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩
      · subst hk
        simp only [v, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
          mul_one, abs_of_pos (hα _)]
        exact hanti (Fin.le_def.2 (Nat.lt_succ_iff.1 j.2))
      · simp [v, hk, (hα k).le]
    · dsimp only
      rw [smul_smul, one_div_mul_cancel (hα i).ne', one_smul]
  refine le_antisymm
    (ZLattice.successiveMin_le (one_div_nonneg.2 (hα i).le) hv_lin hvL hvK) ?_
  rw [ZLattice.successiveMin_def]
  refine le_csInf ⟨1 / α i, one_div_nonneg.2 (hα i).le, v, hv_lin,
    fun j ↦ ⟨hvL j, hvK j⟩⟩ ?_
  rintro t ⟨ht, w, hw_lin, hwLK⟩
  by_contra hlt
  push Not at hlt
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun k : Fin i.1 ↦
      EuclideanSpace.single ⟨k.1, lt_trans k.2 i.2⟩ (1 : ℝ)) '' Set.univ)
  have hw_in_V : ∀ j : Fin (idx + 1), w j ∈ V := by
    intro j
    obtain ⟨hwjL, x, hxK, htx⟩ := hwLK j
    rw [SetLike.mem_coe, mem_boxBody_iff] at hxK
    choose z hz using mem_stdLattice_iff.1 hwjL
    have hwj_eq : w j = ∑ k : Fin d, (w j k) • EuclideanSpace.single k (1 : ℝ) := by
      ext r
      simp [Pi.single_apply]
    rw [hwj_eq]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hki : k.1 < i.1
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k.1, hki⟩, Set.mem_univ _, rfl⟩)
    · have hik : i ≤ k := Fin.le_def.2 (Nat.not_lt.1 hki)
      have hzk : z k = 0 := by
        have habs : |(z k : ℝ)| < 1 := by
          calc |(z k : ℝ)| = |w j k| := by rw [hz k]
            _ = |t * x k| := by rw [← htx, PiLp.smul_apply, smul_eq_mul]
            _ = t * |x k| := by rw [abs_mul, abs_of_nonneg ht]
            _ ≤ t * α k := mul_le_mul_of_nonneg_left (hxK k) ht
            _ ≤ t * α i := mul_le_mul_of_nonneg_left (hanti hik) ht
            _ < (1 / α i) * α i := mul_lt_mul_of_pos_right hlt (hα i)
            _ = 1 := one_div_mul_cancel (hα i).ne'
        rw [← Int.cast_abs] at habs
        have habs_lt : |z k| < (1 : ℤ) := (Int.cast_lt (R := ℝ)).1 (by simpa using habs)
        have hbounds := abs_lt.1 habs_lt
        omega
      have hwk0 : w j k = 0 := by rw [← hz k, hzk, Int.cast_zero]
      simp [hwk0]
  have hrank1 : idx + 1 ≤ Module.finrank ℝ V := by
    have hle := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hw_in_V))
    rwa [finrank_span_eq_card hw_lin, Fintype.card_fin] at hle
  have hrank2 : Module.finrank ℝ V ≤ i.1 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_image]
    exact Finset.card_image_le.trans (by simp)
  have hidx : (idx : ℕ) = i.1 := rfl
  omega

/-! ### Condition-number-controlled Lipschitz bounds for successive minima (`lem:lipschitz`) -/

/-- If `B(0, r) ⊆ K ⊆ B(0, R)` for an `o`-symmetric convex body `K`, then any continuous linear
operator `T` maps `K` into `(1 + (R / r) * ‖T - I‖) • K`. -/
theorem image_subset_smul_of_ball_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (_hsymm : IsOriginSymmetric K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball_in : Metric.closedBall (0 : E) r ⊆ (K : Set E))
    (hball_out : (K : Set E) ⊆ Metric.closedBall (0 : E) R) (T : E →L[ℝ] E) :
    (K.map T : Set E) ⊆
      (1 + (R / r) * ‖T - ContinuousLinearMap.id ℝ E‖) • (K : Set E) := by
  intro y hy
  rw [ConvexBody.coe_map] at hy
  obtain ⟨x, hxK, rfl⟩ := hy
  set c : ℝ := (R / r) * ‖T - ContinuousLinearMap.id ℝ E‖
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg (div_nonneg hR.le hr.le) (norm_nonneg _)
  by_cases hc0 : c = 0
  · have hT0 : T - ContinuousLinearMap.id ℝ E = 0 := by
      have hRr : R / r ≠ 0 := (div_pos hR hr).ne'
      have hnorm : ‖T - ContinuousLinearMap.id ℝ E‖ = 0 :=
        (mul_eq_zero.1 hc0).resolve_left hRr
      exact norm_eq_zero.1 hnorm
    have hTx : T x = x := sub_eq_zero.1 (DFunLike.congr_fun hT0 x)
    rw [hc0, add_zero, one_smul, hTx]
    exact hxK
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have h1c_pos : 0 < 1 + c := by linarith
    have hx_norm : ‖x‖ ≤ R := by
      have := hball_out hxK
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hdiff_norm : ‖T x - x‖ ≤ c * r := by
      calc ‖T x - x‖ = ‖(T - ContinuousLinearMap.id ℝ E) x‖ := by simp
        _ ≤ ‖T - ContinuousLinearMap.id ℝ E‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖T - ContinuousLinearMap.id ℝ E‖ * R :=
            mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = c * r := by simp [c]; field_simp [hr.ne']
    have hyK : (c⁻¹ • (T x - x)) ∈ (K : Set E) := by
      refine hball_in ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc_pos)]
      calc c⁻¹ * ‖T x - x‖ ≤ c⁻¹ * (c * r) :=
            mul_le_mul_of_nonneg_left hdiff_norm (inv_nonneg.2 hc_pos.le)
        _ = r := inv_mul_cancel_left₀ hc_pos.ne' r
    have hconv : ((1 / (1 + c)) • x + (c / (1 + c)) • (c⁻¹ • (T x - x))) ∈ (K : Set E) :=
      K.convex hxK hyK (by positivity) (by positivity) (by field_simp [h1c_pos.ne'])
    refine ⟨(1 / (1 + c)) • x + (c / (1 + c)) • (c⁻¹ • (T x - x)), hconv, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : (1 + c) * (1 / (1 + c)) = 1 := by field_simp [h1c_pos.ne']
    have h2 : (1 + c) * (c / (1 + c)) * c⁻¹ = 1 := by field_simp [h1c_pos.ne', hc_pos.ne']
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]

/-- Repaired Lipschitz continuity bounds for successive minima under an invertible linear
transformation `e : E ≃L[ℝ] E` (`lem:lipschitz`, `V2.tex:123-141`), incorporating the geometric
condition ratio `R / r` of `K`. -/
theorem successiveMin_map_equiv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : IsOriginSymmetric K) (hK₀ : 0 ∈ interior (K : Set E)) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hball_in : Metric.closedBall (0 : E) r ⊆ (K : Set E))
    (hball_out : (K : Set E) ⊆ Metric.closedBall (0 : E) R) (e : E ≃L[ℝ] E)
    (i : Fin (Module.finrank ℝ E)) :
    (1 + (R / r) * ‖(e : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖)⁻¹ *
        ZLattice.successiveMin L K i ≤
      ZLattice.successiveMin L (K.map (e : E →L[ℝ] E)) i ∧
    ZLattice.successiveMin L (K.map (e : E →L[ℝ] E)) i ≤
      (1 + (R / r) * ‖(e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖) *
        ZLattice.successiveMin L K i := by
  set c₁ : ℝ := 1 + (R / r) * ‖(e : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖
  set c₂ : ℝ := 1 + (R / r) * ‖(e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖
  have hc₁ : 0 < c₁ := by
    have : 0 ≤ (R / r) * ‖(e : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ :=
      mul_nonneg (div_nonneg hR.le hr.le) (norm_nonneg _)
    linarith
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ (R / r) * ‖(e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ :=
      mul_nonneg (div_nonneg hR.le hr.le) (norm_nonneg _)
    linarith
  constructor
  · have hsub : K.map (e : E →L[ℝ] E) ≤ c₁ • K := by
      intro y hy
      rw [← SetLike.mem_coe, ConvexBody.coe_smul]
      exact image_subset_smul_of_ball_bounds hsymm hr hR hball_in hball_out (e : E →L[ℝ] E) hy
    have h0e : (0 : E) ∈ interior ((K.map (e : E →L[ℝ] E) : Set E)) := by
      rw [ConvexBody.coe_map]
      have himg : ((e : E →L[ℝ] E) : E → E) '' (K : Set E) = e.toHomeomorph '' (K : Set E) := rfl
      rw [himg, ← e.toHomeomorph.image_interior]
      exact ⟨0, hK₀, map_zero e⟩
    calc c₁⁻¹ * ZLattice.successiveMin L K i
        = ZLattice.successiveMin L K i / c₁ := by rw [div_eq_inv_mul]
      _ = ZLattice.successiveMin L (c₁ • K) i := (ZLattice.successiveMin_smul L K hc₁ i).symm
      _ ≤ ZLattice.successiveMin L (K.map (e : E →L[ℝ] E)) i :=
          ZLattice.successiveMin_antitone_body L h0e hsub i
  · have hsub2 : K.map (e.symm : E →L[ℝ] E) ≤ c₂ • K := by
      intro y hy
      rw [← SetLike.mem_coe, ConvexBody.coe_smul]
      exact image_subset_smul_of_ball_bounds hsymm hr hR hball_in hball_out
        (e.symm : E →L[ℝ] E) hy
    have hsub3 : K ≤ c₂ • K.map (e : E →L[ℝ] E) := by
      intro x hxK
      have hx' : (e.symm : E →L[ℝ] E) x ∈ (c₂ • K : Set E) :=
        hsub2 (ConvexBody.mem_map.2 ⟨x, hxK, rfl⟩)
      obtain ⟨w, hwK, hweq⟩ := hx'
      rw [← SetLike.mem_coe, ConvexBody.coe_smul]
      refine ⟨(e : E →L[ℝ] E) w, ConvexBody.mem_map.2 ⟨w, hwK, rfl⟩, ?_⟩
      dsimp only at hweq ⊢
      calc c₂ • (e : E →L[ℝ] E) w = (e : E →L[ℝ] E) (c₂ • w) := (map_smul _ _ _).symm
        _ = e (e.symm x) := by rw [hweq]; rfl
        _ = x := e.apply_symm_apply x
    calc ZLattice.successiveMin L (K.map (e : E →L[ℝ] E)) i
        = c₂ * (ZLattice.successiveMin L (K.map (e : E →L[ℝ] E)) i / c₂) :=
          (mul_div_cancel₀ _ hc₂.ne').symm
      _ = c₂ * ZLattice.successiveMin L (c₂ • K.map (e : E →L[ℝ] E)) i := by
          rw [ZLattice.successiveMin_smul L _ hc₂ i]
      _ ≤ c₂ * ZLattice.successiveMin L K i :=
          mul_le_mul_of_nonneg_left (ZLattice.successiveMin_antitone_body L hK₀ hsub3 i) hc₂.le

/-! ### Baseline case: axis-aligned boxes (`thm:box`) -/

/-- For any `x ≥ 0`, `2 ⌊x⌋₊ + 1 ≤ ⌊2 x + 1⌋₊` (`V2.tex:168-171`). -/
theorem two_mul_natFloor_add_one_le {x : ℝ} (hx : 0 ≤ x) :
    2 * ⌊x⌋₊ + 1 ≤ ⌊2 * x + 1⌋₊ := by
  refine Nat.le_floor ?_
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  push_cast
  linarith

/-- **Theorem 3 (Conjecture for Boxes)** (`thm:box`, `V2.tex:151-173`): every axis-aligned box
`K = ∏_{i=1}^d [-α_i, α_i]` with `α_1 ≥ ... ≥ α_d > 0` satisfies the Betke-Henk-Wills
inequality with respect to `ℤ^d`. -/
theorem betkeHenkWills_boxBody {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hanti : Antitone α) :
    BetkeHenkWillsHolds (stdLattice d) (boxBody α hα) := by
  rw [betkeHenkWillsHolds_iff, latticePointCount_stdLattice_boxBody α hα, bhwBound_def]
  let e : Fin d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm
  rw [← e.prod_comp]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hmin : ZLattice.successiveMin (stdLattice d) (boxBody α hα) (e i) = 1 / α i :=
    successiveMin_stdLattice_boxBody α hα hanti i
  rw [hmin, one_div, div_inv_eq_mul]
  exact two_mul_natFloor_add_one_le (hα i).le

/-- When all semi-axes `α_i` are positive integers, the Betke-Henk-Wills inequality is tight:
`G(K_0, ℤ^d) = ℛ(K_0, ℤ^d)` (`V2.tex:187, 201`). -/
theorem latticePointCount_boxBody_eq_bhwBound {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hanti : Antitone α) (hint : ∀ i, ∃ n : ℕ, α i = n) :
    latticePointCount (stdLattice d) (boxBody α hα) = bhwBound (stdLattice d) (boxBody α hα) := by
  rw [latticePointCount_stdLattice_boxBody α hα, bhwBound_def]
  let e : Fin d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmin : ZLattice.successiveMin (stdLattice d) (boxBody α hα) (e i) = 1 / α i :=
    successiveMin_stdLattice_boxBody α hα hanti i
  obtain ⟨n, hn⟩ := hint i
  rw [hmin, one_div, div_inv_eq_mul, hn]
  have hfl1 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hfl2 : ⌊2 * (n : ℝ) + 1⌋₊ = 2 * n + 1 := by
    exact_mod_cast Nat.floor_natCast (2 * n + 1)
  rw [hfl1, hfl2]

end Papers.arxiv_2602_06662
