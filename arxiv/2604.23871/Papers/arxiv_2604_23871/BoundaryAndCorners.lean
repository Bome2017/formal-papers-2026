module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871v5, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Papers.arxiv_2604_23871.EuclideanRectangles

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Manifolds with Boundary and Manifolds with Corners (`arXiv:2604.23871v5`, §1.3–1.4)

Formalization of Sections 1.3 and 1.4 of Nikolaj M. Glazunov, *"On optimization on ravine
functions. Minkowski-Cohn moduli surface in Cohn parameterization"*, `arXiv:2604.23871v5`
(lines 187–234).

## Main declarations

- **Upper half-space and manifolds with boundary (§1.3)**: `upperHalfSpace`,
  `upperHalfSpace_def`, `upperHalfSpaceBoundary`, `upperHalfSpaceBoundary_def`,
  `frontier_upperHalfSpace`, `upperHalfSpaceHomeomorphEuclideanHalfSpace`,
  `isBoundaryPoint_iff_forall_chart`.
- **Convex combinations and manifolds with corners (§1.4)**: `convex_iff_forall_convexComb`,
  `cornerSpaceSet`, `cornerSpaceSet_def`, `mem_cornerSpaceSet_iff`, `CornerSpace`,
  `modelWithCornersCornerSpace`, `cornerSpaceZeroHomeomorph`, `cornerSpaceOneHomeomorph`,
  `cornerSpaceFullHomeomorph`, `closedRectangleCornerChart`, `closedRectangleChartedSpace`,
  `isManifold_closedRectangle`.

## Source correspondence

All references are to `Revine_Functions_Preprint1_v4.tex`
(`arXiv:2604.23871v5`):
- §1.3 Manifolds with boundary (lines 187–219): `upperHalfSpace`, `upperHalfSpaceBoundary`,
  `frontier_upperHalfSpace`, `upperHalfSpaceHomeomorphEuclideanHalfSpace`,
  `isBoundaryPoint_iff_forall_chart`.
- §1.4 Convex combinations and corner spaces (eq. (10), lines 221–234):
  `convex_iff_forall_convexComb`, `cornerSpaceSet`, `CornerSpace`,
  `modelWithCornersCornerSpace`, `isManifold_closedRectangle`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2604_23871

/-! ### Manifolds with Boundary (§1.3) -/

section Boundary

/-- The $m$-dimensional upper half-space $\mathbb{H}^m = \{x \in \mathbb{R}^m \mid x_m \ge 0\}$
(0-indexed at coordinate `m - 1`). -/
def upperHalfSpace (m : ℕ) [NeZero m] : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | 0 ≤ x ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩}

/-- Definitional unfolding of `upperHalfSpace`. -/
lemma upperHalfSpace_def (m : ℕ) [NeZero m] :
    upperHalfSpace m = {x : EuclideanSpace ℝ (Fin m) |
      0 ≤ x ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩} := rfl

/-- The boundary hyperplane $\partial \mathbb{H}^m = \{x \in \mathbb{R}^m \mid x_m = 0\}$. -/
def upperHalfSpaceBoundary (m : ℕ) [NeZero m] : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | x ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ = 0}

/-- Definitional unfolding of `upperHalfSpaceBoundary`. -/
lemma upperHalfSpaceBoundary_def (m : ℕ) [NeZero m] :
    upperHalfSpaceBoundary m = {x : EuclideanSpace ℝ (Fin m) |
      x ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ = 0} := rfl

/-- The topological frontier of `upperHalfSpace m` equals `upperHalfSpaceBoundary m`. -/
lemma frontier_upperHalfSpace (m : ℕ) [NeZero m] :
    frontier (upperHalfSpace m) = upperHalfSpaceBoundary m := by
  rw [upperHalfSpace_def, upperHalfSpaceBoundary_def, frontier_halfSpace]
  ext x
  simp [eq_comm]

/-- Explicit coordinate-swap homeomorphism identifying `upperHalfSpace m` with Mathlib's
`EuclideanHalfSpace m`. -/
def upperHalfSpaceHomeomorphEuclideanHalfSpace (m : ℕ) [NeZero m] :
    ↥(upperHalfSpace m) ≃ₜ EuclideanHalfSpace m :=
  let idx : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  let σ : Fin m ≃ Fin m := Equiv.swap 0 idx
  { toFun := fun x ↦ ⟨WithLp.toLp 2 fun i ↦ x.1 (σ i), by
      have hx : 0 ≤ x.1 idx := x.2
      simpa [σ] using hx⟩
    invFun := fun y ↦ ⟨WithLp.toLp 2 fun i ↦ y.1 (σ i), by
      have hy : 0 ≤ y.1 0 := y.2
      rw [upperHalfSpace_def]
      dsimp only [Set.mem_ofPred_eq, WithLp.ofLp_toLp]
      have hσ : σ idx = 0 := Equiv.swap_apply_right 0 idx
      rw [hσ]
      exact hy⟩
    left_inv := fun x ↦ by
      ext1; ext i; dsimp only [WithLp.ofLp_toLp]; simp [σ]
    right_inv := fun y ↦ by
      ext1; ext i; dsimp only [WithLp.ofLp_toLp]; simp [σ]
    continuous_toFun := Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.comp
          continuous_subtype_val)) _
    continuous_invFun := Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.comp
          continuous_subtype_val)) _ }

/-- On a smooth $m$-manifold with boundary $M$ (`IsManifold (𝓡∂ m) ∞ M`), a point $p \in M$ is a
boundary point if and only if for every chart $\varphi_i : U_i \to \mathbb{H}^m$ containing $p$,
its boundary coordinate vanishes. -/
theorem isBoundaryPoint_iff_forall_chart {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M] {p : M} :
    (𝓡∂ m).IsBoundaryPoint p ↔
      ∀ e ∈ atlas (EuclideanHalfSpace m) M, p ∈ e.source → (e p).1 0 = 0 := by
  constructor
  · intro hp e he hpe
    have hnot_int : ¬ (𝓡∂ m).IsInteriorPoint p :=
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint (I := 𝓡∂ m) p).mp hp
    by_contra hne
    have hpos : 0 < (e p).1 0 := lt_of_le_of_ne (e p).2 (Ne.symm hne)
    have hint_range : e.extend (𝓡∂ m) p ∈ interior (range (𝓡∂ m)) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    have hint_tgt : e.extend (𝓡∂ m) p ∈ interior (e.extend (𝓡∂ m)).target :=
      e.mem_interior_extend_target (e.map_source hpe) hint_range
    exact hnot_int ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ m) (n := ∞)
      (by simp) he hpe).mpr hint_tgt)
  · intro h
    have h0 := h (chartAt (EuclideanHalfSpace m) p) (chart_mem_atlas _ p) (mem_chart_source _ p)
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    exact h0.symm

end Boundary

/-! ### Convex Combinations and Manifolds with Corners (§1.4) -/

section Corners

/-- A subset $C$ of a real vector space is convex if and only if every finite convex combination of
points in $C$ lies in $C$. -/
theorem convex_iff_forall_convexComb {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} :
    Convex ℝ C ↔ ∀ (m : ℕ) (w : Fin m → ℝ) (x : Fin m → E),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, x i ∈ C) → (∑ i, w i • x i) ∈ C := by
  constructor
  · intro hC m w x hw0 hw1 hx
    exact hC.sum_mem (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ hx i)
  · intro h x hx y hy a b ha hb hab
    have h2 := h 2 ![a, b] ![x, y] (fun i ↦ by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_two, hab]) (fun i ↦ by fin_cases i <;> assumption)
    simpa [Fin.sum_univ_two] using h2

/-- The corner space $\mathbb{H}^{n, k} = \{x \in \mathbb{R}^n \mid x_i \ge 0 \text{ for }
0 \le i < k\} \subseteq \mathbb{R}^n$. -/
def cornerSpaceSet (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (i : ℕ) < k → 0 ≤ x i}

/-- Definitional unfolding of `cornerSpaceSet`. -/
lemma cornerSpaceSet_def (n k : ℕ) :
    cornerSpaceSet n k = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (i : ℕ) < k → 0 ≤ x i} :=
  rfl

/-- Membership characterization for `cornerSpaceSet`. -/
@[simp, grind =]
lemma mem_cornerSpaceSet_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cornerSpaceSet n k ↔ ∀ i : Fin n, (i : ℕ) < k → 0 ≤ x i := Iff.rfl

/-- The model subtype for $\mathbb{H}^{n, k} = [0, \infty)^k \times \mathbb{R}^{n - k}$. -/
def CornerSpace (n k : ℕ) : Type :=
  ↥(cornerSpaceSet n k)

/-- Subspace topology on `CornerSpace n k`. -/
instance instTopologicalSpaceCornerSpace (n k : ℕ) : TopologicalSpace (CornerSpace n k) :=
  instTopologicalSpaceSubtype

/-- Origin in `CornerSpace n k`. -/
instance instZeroCornerSpace (n k : ℕ) : Zero (CornerSpace n k) :=
  ⟨⟨0, fun _ _ ↦ le_rfl⟩⟩

/-- Canonical basepoint in `CornerSpace n k`. -/
instance instInhabitedCornerSpace (n k : ℕ) : Inhabited (CornerSpace n k) :=
  ⟨0⟩

/-- Extensionality for `CornerSpace`. -/
@[ext]
lemma CornerSpace.ext {n k : ℕ} {x y : CornerSpace n k} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- The model with corners `(EuclideanSpace ℝ (Fin n), CornerSpace n k)` for manifolds with
$k$-corners in dimension $n$. -/
def modelWithCornersCornerSpace (n k : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (CornerSpace n k) where
  toFun := Subtype.val
  invFun x := ⟨WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) < k then max (x i) 0 else x i,
    fun i hi ↦ by simp [hi]⟩
  source := Set.univ
  target := cornerSpaceSet n k
  map_source' x _ := x.2
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := by
    ext1; ext i
    by_cases hi : (i : ℕ) < k
    · simp [hi, max_eq_left (x.2 i hi)]
    · simp [hi]
  right_inv' x hx := by
    ext i
    by_cases hi : (i : ℕ) < k
    · simp [hi, max_eq_left (hx i hi)]
    · simp [hi]
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    change Convex ℝ (Set.range (Subtype.val : ↥(cornerSpaceSet n k) → EuclideanSpace ℝ (Fin n)))
    rw [Subtype.range_val]
    intro x hx y hy a b ha hb hab i hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
  nonempty_interior' := by
    change (interior (Set.range (Subtype.val : ↥(cornerSpaceSet n k) →
      EuclideanSpace ℝ (Fin n)))).Nonempty
    rw [Subtype.range_val]
    refine ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), mem_interior.mpr
      ⟨openRectangle (fun _ ↦ 0) (fun _ ↦ 2), fun z hz i _ ↦ ?_,
        isOpen_openRectangle _ _, mem_openRectangle_iff.mpr fun _ ↦ ⟨zero_lt_one, one_lt_two⟩⟩⟩
    exact (mem_openRectangle_iff.mp hz i).1.le
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.max continuous_const
      · simp only [hi, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)) _

/-- Identification `CornerSpace n 0 ≃ₜ EuclideanSpace ℝ (Fin n)`. -/
def cornerSpaceZeroHomeomorph (n : ℕ) :
    CornerSpace n 0 ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := Subtype.val
  invFun x := ⟨x, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

/-- Identification `CornerSpace (n + 1) 1 ≃ₜ EuclideanHalfSpace (n + 1)`. -/
def cornerSpaceOneHomeomorph (n : ℕ) :
    CornerSpace (n + 1) 1 ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun x := ⟨x.1, x.2 0 zero_lt_one⟩
  invFun y := ⟨y.1, fun i hi ↦ by
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0
    exact y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- Identification `CornerSpace n n ≃ₜ EuclideanQuadrant n`. -/
def cornerSpaceFullHomeomorph (n : ℕ) :
    CornerSpace n n ≃ₜ EuclideanQuadrant n where
  toFun x := ⟨x.1, fun i ↦ x.2 i i.isLt⟩
  invFun y := ⟨y.1, fun i _ ↦ y.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- Corner chart on a nondegenerate closed rectangle `closedRectangle a b` corresponding to orthant
sign selection `s : Fin n → Bool`. -/
def closedRectangleCornerChart {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (s : Fin n → Bool) :
    OpenPartialHomeomorph ↥(closedRectangle a b) (EuclideanQuadrant n) where
  source := {z : ↥(closedRectangle a b) | ∀ i, if s i then a i < z.1 i else z.1 i < b i}
  target := {w : EuclideanQuadrant n | ∀ i, w.1 i < b i - a i}
  toFun z := ⟨WithLp.toLp 2 fun i ↦ if s i then b i - z.1 i else z.1 i - a i, fun i ↦ by
    have hz := mem_closedRectangle_iff.mp z.2 i
    dsimp only [WithLp.ofLp_toLp]
    split_ifs <;> linarith⟩
  invFun w := ⟨WithLp.toLp 2 fun i ↦
    if s i then max (b i - w.1 i) (a i) else min (w.1 i + a i) (b i),
    mem_closedRectangle_iff.mpr fun i ↦ by
      have hw := w.2 i
      have hlt := hab i
      dsimp only [WithLp.ofLp_toLp]
      split_ifs with hs
      · exact ⟨le_max_right _ _, max_le (by linarith) hlt.le⟩
      · exact ⟨le_min (by linarith) hlt.le, min_le_right _ _⟩⟩
  map_source' z hz := fun i ↦ by
    have hz' := hz i
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hz' <;> linarith
  map_target' w hw := fun i ↦ by
    have hwi := hw i
    have hw0 := w.2 i
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with hs <;> simp only [lt_max_iff, min_lt_iff]
    · left; linarith
    · left; linarith
  left_inv' z hz := by
    ext1; ext i
    have hzc := mem_closedRectangle_iff.mp z.2 i
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with hs
    · have : a i ≤ b i - (b i - z.1 i) := by linarith
      rw [max_eq_left this]; ring
    · have : z.1 i - a i + a i ≤ b i := by linarith
      rw [min_eq_left this]; ring
  right_inv' w hw := by
    ext1; ext i
    have hwi := hw i
    have hw0 := w.2 i
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with hs
    · have : a i ≤ b i - w.1 i := by linarith
      rw [max_eq_left this]; ring
    · have : w.1 i + a i ≤ b i := by linarith
      rw [min_eq_left this]; ring
  open_source := by
    have heq : {z : ↥(closedRectangle a b) | ∀ i, if s i then a i < z.1 i else z.1 i < b i} =
        ⋂ i : Fin n, {z : ↥(closedRectangle a b) | if s i then a i < z.1 i else z.1 i < b i} := by
      ext z; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hs : s i
    · have hpre : {z : ↥(closedRectangle a b) | if s i then a i < z.1 i else z.1 i < b i} =
          ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Subtype.val) ⁻¹' Set.Ioi (a i) := by
        ext z; simp [hs]
      rw [hpre]
      exact isOpen_Ioi.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
    · have hpre : {z : ↥(closedRectangle a b) | if s i then a i < z.1 i else z.1 i < b i} =
          ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Subtype.val) ⁻¹' Set.Iio (b i) := by
        ext z; simp [hs]
      rw [hpre]
      exact isOpen_Iio.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
  open_target := by
    have hpre : {w : EuclideanQuadrant n | ∀ i, w.1 i < b i - a i} =
        ⋂ i : Fin n, ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Subtype.val) ⁻¹'
          Set.Iio (b i - a i) := by
      ext w; simp
    rw [hpre]
    exact isOpen_iInter_of_finite fun i : Fin n ↦
      isOpen_Iio.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      by_cases hs : s i
      · simp only [hs, ↓reduceIte]
        exact continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).sub
          continuous_const)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      by_cases hs : s i
      · simp only [hs, ↓reduceIte]
        exact (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          continuous_subtype_val)).max continuous_const
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).add
          continuous_const).min continuous_const)

/-- Charted space structure on any nondegenerate closed rectangle `closedRectangle a b` modeled on
`EuclideanQuadrant n`. -/
@[instance_reducible]
def closedRectangleChartedSpace {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ChartedSpace (EuclideanQuadrant n) ↥(closedRectangle a b) where
  atlas := Set.range (closedRectangleCornerChart hab)
  chartAt z := closedRectangleCornerChart hab (fun i ↦ decide (a i < z.1 i))
  mem_chart_source z i := by
    have hzc := mem_closedRectangle_iff.mp z.2 i
    dsimp only [closedRectangleCornerChart]
    by_cases hlt : a i < z.1 i
    · simp [hlt]
    · have hza : z.1 i = a i := le_antisymm (not_lt.mp hlt) hzc.1
      simpa [hlt, hza] using hab i
  chart_mem_atlas z := ⟨fun i ↦ decide (a i < z.1 i), rfl⟩

/-- Every nondegenerate closed rectangle `closedRectangle a b` (`∀ i, a i < b i`) is a $C^m$
$n$-manifold with corners (`IsManifold (𝓡c n) m`) for any smoothness class
$m : \mathbb{N}\infty\omega$. -/
theorem isManifold_closedRectangle {n : ℕ} (m : ℕ∞ω) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    let _ : ChartedSpace (EuclideanQuadrant n) ↥(closedRectangle a b) :=
      closedRectangleChartedSpace hab
    IsManifold (𝓡c n) m ↥(closedRectangle a b) := by
  let _ : ChartedSpace (EuclideanQuadrant n) ↥(closedRectangle a b) :=
    closedRectangleChartedSpace hab
  refine isManifold_of_contDiffOn _ _ _ fun e₁ e₂ he₁ he₂ ↦ ?_
  rcases he₁ with ⟨s₁, rfl⟩
  rcases he₂ with ⟨s₂, rfl⟩
  let M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w ↦
    WithLp.toLp 2 fun i ↦ if s₁ i = s₂ i then w i else (b i - a i) - w i
  have hM : ContDiff ℝ m M := by
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_contDiff_iff]
    refine contDiff_pi.mpr fun i ↦ ?_
    have hcoord : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((EuclideanSpace.equiv (Fin n) ℝ) (M x)) i) =
        fun x ↦ if s₁ i = s₂ i then x i else (b i - a i) - x i := rfl
    change ContDiff ℝ m (fun x ↦ ((EuclideanSpace.equiv (Fin n) ℝ) (M x)) i)
    rw [hcoord]
    by_cases heq : s₁ i = s₂ i
    · simp only [heq, ↓reduceIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    · simp only [heq, ↓reduceIte]
      exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine hM.contDiffOn.congr fun w hw ↦ ?_
  rcases hw with ⟨⟨hw1, hw2⟩, ⟨q, rfl⟩⟩
  simp only [Function.comp_apply, modelWithCornersEuclideanQuadrant_apply,
    modelWithCornersEuclideanQuadrant_symm_apply_of_le q.2] at hw1 hw2 ⊢
  ext i
  have hw1' : q.1 i < b i - a i := hw1 i
  have hq0 : 0 ≤ q.1 i := q.2 i
  have hLHS : ((closedRectangleCornerChart hab s₂)
      ((closedRectangleCornerChart hab s₁).symm q)).1 i =
      if s₂ i then b i - (if s₁ i then max (b i - q.1 i) (a i) else min (q.1 i + a i) (b i))
      else (if s₁ i then max (b i - q.1 i) (a i) else min (q.1 i + a i) (b i)) - a i := rfl
  change ((closedRectangleCornerChart hab s₂)
      ((closedRectangleCornerChart hab s₁).symm q)).1 i = (M q.1) i
  rw [hLHS]
  dsimp only [M, WithLp.ofLp_toLp]
  have hinv : (if s₁ i then max (b i - q.1 i) (a i) else min (q.1 i + a i) (b i)) =
      if s₁ i then b i - q.1 i else q.1 i + a i := by
    by_cases hs1 : s₁ i
    · simp [hs1, max_eq_left (by linarith : a i ≤ b i - q.1 i)]
    · simp [hs1, min_eq_left (by linarith : q.1 i + a i ≤ b i)]
  rw [hinv]
  by_cases hs1 : s₁ i <;> by_cases hs2 : s₂ i <;>
    simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring

end Corners

end Papers.arxiv_2604_23871
