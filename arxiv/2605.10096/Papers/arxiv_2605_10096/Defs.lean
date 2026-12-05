module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.BuffonNeedle
public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.Topology

/-!
# Core Definitions for Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy

Shared definitions and non-`@[expose]` API lemmas for Samuel Korsky's paper
*Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy* (`arXiv:2605.10096`):

- Finite unions of planar line segments (`IsFiniteSegmentUnion`) and the Crofton-normalized
  Buffon discrepancy (`buffonDiscrepancy`) with respect to the rigid-motion-invariant kinematic
  measure `OrientedLine.kinematicMeasure` on `OrientedLine (EuclideanSpace ℝ (Fin 2))`.
- The `n` evenly spaced unit directions `dirVec n k = (cos (π k / n), sin (π k / n))`, shifted
  parallel line families `shiftedLineFamily`, and randomly shifted Steinhaus longimeter
  `steinhausSet`.
- Chord projection endpoints `projMin`, `projMax`, half-open lattice-intersection counts
  `intersectionCount`, centered discrepancy summands `endpointErrorTerm`, and total endpoint
  error `totalEndpointError`.
- The product probability law `uniformShiftMeasure n` of `n` independent uniform shifts on `[0, 1)`.

## Main declarations

* `Papers.arxiv_2605_10096.IsFiniteSegmentUnion`
* `Papers.arxiv_2605_10096.buffonDiscrepancy`
* `Papers.arxiv_2605_10096.dirVec`
* `Papers.arxiv_2605_10096.shiftedLineFamily`
* `Papers.arxiv_2605_10096.steinhausSet`
* `Papers.arxiv_2605_10096.projMin`, `Papers.arxiv_2605_10096.projMax`
* `Papers.arxiv_2605_10096.intersectionCount`
* `Papers.arxiv_2605_10096.endpointErrorTerm`, `Papers.arxiv_2605_10096.totalEndpointError`
* `Papers.arxiv_2605_10096.uniformShiftMeasure`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 1 (Introduction, lines 43–59): `IsFiniteSegmentUnion`, `buffonDiscrepancy`.
  - Section 2 (The Randomly Shifted Construction, lines 104–200): `dirVec`,
    `shiftedLineFamily`, `steinhausSet`, `projMin`, `projMax`, `intersectionCount`,
    `endpointErrorTerm`, `totalEndpointError`, `uniformShiftMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_10096

/-! ### 1. Finite segment unions and Buffon discrepancy -/

/-- A planar subset is a finite union of closed line segments. -/
def IsFiniteSegmentUnion (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ F : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
    S = ⋃ p ∈ F, segment ℝ p.1 p.2

theorem isFiniteSegmentUnion_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFiniteSegmentUnion S ↔
      ∃ F : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        S = ⋃ p ∈ F, segment ℝ p.1 p.2 :=
  Iff.rfl

@[simp]
theorem isFiniteSegmentUnion_empty :
    IsFiniteSegmentUnion (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨∅, by simp⟩

theorem isFiniteSegmentUnion_segment (a b : EuclideanSpace ℝ (Fin 2)) :
    IsFiniteSegmentUnion (segment ℝ a b) :=
  ⟨{(a, b)}, by simp⟩

theorem IsFiniteSegmentUnion.union {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsFiniteSegmentUnion S) (hT : IsFiniteSegmentUnion T) :
    IsFiniteSegmentUnion (S ∪ T) := by
  classical
  obtain ⟨F, rfl⟩ := hS
  obtain ⟨G, rfl⟩ := hT
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
  constructor
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    · exact ⟨p, Or.inl hp, hx⟩
    · exact ⟨p, Or.inr hp, hx⟩
  · rintro ⟨p, hp | hp, hx⟩
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨p, hp, hx⟩

theorem IsFiniteSegmentUnion.biUnion {ι : Type*} (I : Finset ι)
    (S : ι → Set (EuclideanSpace ℝ (Fin 2))) (hS : ∀ i ∈ I, IsFiniteSegmentUnion (S i)) :
    IsFiniteSegmentUnion (⋃ i ∈ I, S i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hS i (Finset.mem_insert_self i I)).union
      (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))

/-- Every finite union of closed segments is compact. -/
theorem IsFiniteSegmentUnion.isCompact {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsFiniteSegmentUnion S) : IsCompact S := by
  obtain ⟨F, rfl⟩ := hS
  exact F.isCompact_biUnion fun p _ ↦ TauCeti.isCompact_segment ℝ p.1 p.2

/-- Every finite union of closed segments has finite 1-dimensional Hausdorff measure. -/
theorem IsFiniteSegmentUnion.hausdorffMeasure_one_ne_top {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsFiniteSegmentUnion S) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) S ≠ ⊤ := by
  obtain ⟨F, rfl⟩ := hS
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le F fun p ↦ segment ℝ p.1 p.2)
  refine ENNReal.sum_ne_top.mpr fun p _ ↦ ?_
  rw [MeasureTheory.hausdorffMeasure_segment]
  exact edist_ne_top p.1 p.2

/-- Crofton-normalized Buffon discrepancy `disc_Ω(S)` of a set `S ⊆ Ω` with respect to a compact
convex body `Ω ⊂ ℝ²`. Since `OrientedLine.carrier ℓ = OrientedLine.carrier ℓ.reverse` and
`OrientedLine.kinematicMeasure` is invariant under orientation reversal and rigid motions, the
essential supremum over `OrientedLine (EuclideanSpace ℝ (Fin 2))` coincides with the essential
supremum over unoriented planar lines. -/
noncomputable def buffonDiscrepancy (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  essSup (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
    |((ℓ.carrier ∩ S).ncard : ℝ) -
      (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S /
        (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))|)
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)))

theorem buffonDiscrepancy_def (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    buffonDiscrepancy Ω S =
      essSup (fun ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2)) ↦
        |((ℓ.carrier ∩ S).ncard : ℝ) -
          (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S /
            (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
            (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))|)
        (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- To bound `buffonDiscrepancy Ω S ≤ c`, it suffices to verify the pointwise discrepancy bound for
`kinematicMeasure`-almost every oriented line. -/
theorem buffonDiscrepancy_le_of_ae {Ω : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ}
    (h : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      |((ℓ.carrier ∩ S).ncard : ℝ) -
        (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S /
          (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))| ≤ c) :
    buffonDiscrepancy Ω S ≤ c := by
  rw [buffonDiscrepancy_def]
  refine essSup_le_of_ae_le c h ?_
  refine ⟨0, fun b ha ↦ ?_⟩
  have hnonneg :
      ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
        0 ≤ |((ℓ.carrier ∩ S).ncard : ℝ) -
          (2 * (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S /
            (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))) *
            (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
              (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))| :=
    Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  obtain ⟨ℓ, h1, h2⟩ := ((Filter.eventually_map.mp ha).and hnonneg).exists
  exact h2.trans h1

/-- A convex body with nonempty interior in `ℝ²` has strictly positive area. -/
theorem volume_real_pos_of_nonempty_interior {Ω : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpos : 0 < volume (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isOpen_interior.measure_pos volume hΩ
  have hlt : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := Ω.isCompact.measure_lt_top
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono interior_subset)).ne' hlt.ne

/-! ### 2. Directions, shifted line families, and Steinhaus sets -/

/-- The `k`-th unit direction `ν_k = (cos (π k / n), sin (π k / n))` for `0 ≤ k < n`. -/
noncomputable def dirVec (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  polarUnitVec (Real.pi * (k : ℝ) / n)

theorem dirVec_def (n : ℕ) (k : Fin n) :
    dirVec n k = polarUnitVec (Real.pi * (k : ℝ) / n) := by
  rfl

@[simp]
theorem dirVec_apply_zero (n : ℕ) (k : Fin n) :
    dirVec n k 0 = Real.cos (Real.pi * (k : ℝ) / n) := by
  rw [dirVec_def, polarUnitVec_apply_zero]

@[simp]
theorem dirVec_apply_one (n : ℕ) (k : Fin n) :
    dirVec n k 1 = Real.sin (Real.pi * (k : ℝ) / n) := by
  rw [dirVec_def, polarUnitVec_apply_one]

@[simp]
theorem norm_dirVec (n : ℕ) (k : Fin n) : ‖dirVec n k‖ = 1 := by
  rw [dirVec_def, norm_polarUnitVec]

theorem dirVec_mem_sphere (n : ℕ) (k : Fin n) :
    dirVec n k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- Distinct indices in `Fin n` yield linearly non-collinear unit direction vectors `ν_k`
(neither equal nor opposite), since `π k / n ∈ [0, π)`. -/
theorem dirVec_ne_and_ne_neg {n : ℕ} {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) :
    dirVec n k₁ ≠ dirVec n k₂ ∧ dirVec n k₁ ≠ -dirVec n k₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos k₁)
  set θ₁ : ℝ := Real.pi * (k₁ : ℝ) / n
  set θ₂ : ℝ := Real.pi * (k₂ : ℝ) / n
  have hθ₁_ge : 0 ≤ θ₁ := by positivity
  have hθ₂_ge : 0 ≤ θ₂ := by positivity
  have hθ₁_lt : θ₁ < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr k₁.isLt) Real.pi_pos
  have hθ₂_lt : θ₂ < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr k₂.isLt) Real.pi_pos
  have hθ_ne : θ₁ ≠ θ₂ := by
    intro h
    have hdiv : Real.pi * (k₁ : ℝ) / n = Real.pi * (k₂ : ℝ) / n := h
    have hmul : Real.pi * (k₁ : ℝ) = Real.pi * (k₂ : ℝ) :=
      (div_left_inj₀ hn_pos.ne').mp hdiv
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := (mul_right_inj' Real.pi_ne_zero).mp hmul
    exact hk (Fin.ext (by exact_mod_cast hcast))
  constructor
  · intro heq
    have hc : Real.cos θ₁ = Real.cos θ₂ := by
      simpa [dirVec_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    exact hθ_ne (Real.injOn_cos ⟨hθ₁_ge, hθ₁_lt.le⟩ ⟨hθ₂_ge, hθ₂_lt.le⟩ hc)
  · intro heq
    have hc : Real.cos θ₁ = -Real.cos θ₂ := by
      simpa [dirVec_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hs : Real.sin θ₁ = -Real.sin θ₂ := by
      simpa [dirVec_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    have hcos_pos : Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₁
    have h1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_ge hθ₁_lt.le
    have h2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₂_ge hθ₂_lt.le
    have hs0 : Real.sin θ₁ = 0 := by linarith
    have hc_abs : Real.cos θ₁ = 1 ∨ Real.cos θ₁ = -1 := by
      have hsq1 : Real.cos θ₁ ^ 2 = 1 := by
        rw [hs0] at hcos_pos
        linarith
      exact sq_eq_one_iff.mp hsq1
    rcases hc_abs with hc1 | hc1
    · have hθ₁0 : θ₁ = 0 := by
        refine Real.injOn_cos ⟨hθ₁_ge, hθ₁_lt.le⟩ (Set.left_mem_Icc.mpr Real.pi_pos.le) ?_
        simpa using hc1
      have hc2 : Real.cos θ₂ = -1 := by linarith
      have hθ₂pi : θ₂ = Real.pi := by
        refine Real.injOn_cos ⟨hθ₂_ge, hθ₂_lt.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) ?_
        simpa using hc2
      exact hθ₂_lt.ne hθ₂pi
    · have hθ₁pi : θ₁ = Real.pi := by
        refine Real.injOn_cos ⟨hθ₁_ge, hθ₁_lt.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) ?_
        simpa using hc1
      exact hθ₁_lt.ne hθ₁pi

/-- The `k`-th shifted parallel line family
`L_k = {x ∈ ℝ² | ∃ q : ℤ, ⟪x, ν_k⟫ = ε * (q + u)}`. -/
def shiftedLineFamily (n : ℕ) (ε u : ℝ) (k : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ q : ℤ, ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u)}

theorem shiftedLineFamily_def (n : ℕ) (ε u : ℝ) (k : Fin n) :
    shiftedLineFamily n ε u k = {x | ∃ q : ℤ, ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u)} := by
  rfl

theorem mem_shiftedLineFamily_iff {n : ℕ} {ε u : ℝ} {k : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shiftedLineFamily n ε u k ↔ ∃ q : ℤ, ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u) :=
  Iff.rfl

/-- The randomly shifted Steinhaus set `S_{n, ε, U} = Ω ∩ ⋃ k, L_k`. -/
def steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (ε : ℝ) (u : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω ∩ ⋃ k : Fin n, shiftedLineFamily n ε (u k) k

theorem steinhausSet_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (ε : ℝ) (u : Fin n → ℝ) :
    steinhausSet Ω n ε u = Ω ∩ ⋃ k : Fin n, shiftedLineFamily n ε (u k) k := by
  rfl

theorem mem_steinhausSet_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {ε : ℝ}
    {u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ steinhausSet Ω n ε u ↔ x ∈ Ω ∧ ∃ k : Fin n, x ∈ shiftedLineFamily n ε (u k) k := by
  simp [steinhausSet]

/-! ### 3. Chord projections, lattice intersection counts, and endpoint errors -/

/-- Lower projected coordinate `a_k(x, y) = min ⟪x, ν_k⟫ ⟪y, ν_k⟫`. -/
noncomputable def projMin (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min ⟪x, dirVec n k⟫ ⟪y, dirVec n k⟫

theorem projMin_def (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) :
    projMin n k x y = min ⟪x, dirVec n k⟫ ⟪y, dirVec n k⟫ := by
  rfl

/-- Upper projected coordinate `b_k(x, y) = max ⟪x, ν_k⟫ ⟪y, ν_k⟫`. -/
noncomputable def projMax (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max ⟪x, dirVec n k⟫ ⟪y, dirVec n k⟫

theorem projMax_def (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) :
    projMax n k x y = max ⟪x, dirVec n k⟫ ⟪y, dirVec n k⟫ := by
  rfl

theorem projMin_le_projMax (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) :
    projMin n k x y ≤ projMax n k x y :=
  min_le_max

theorem projMax_sub_projMin (n : ℕ) (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) :
    projMax n k x y - projMin n k x y = |⟪y - x, dirVec n k⟫| := by
  rw [projMax, projMin, inner_sub_left, max_sub_min_eq_abs, abs_sub_comm]

/-- Number `N_k(x, y)` of shifted lattice points `ε * (q + u)` in the half-open interval
`[a_k(x, y), b_k(x, y))`. -/
noncomputable def intersectionCount (n : ℕ) (ε u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  {q : ℤ | ε * ((q : ℝ) + u) ∈ Set.Ico (projMin n k x y) (projMax n k x y)}.ncard

theorem intersectionCount_def (n : ℕ) (ε u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    intersectionCount n ε u k x y =
      {q : ℤ | ε * ((q : ℝ) + u) ∈ Set.Ico (projMin n k x y) (projMax n k x y)}.ncard := by
  rfl

/-- Centered discrepancy summand `ξ_k(x, y) = N_k(x, y) - (b_k(x, y) - a_k(x, y)) / ε`. -/
noncomputable def endpointErrorTerm (n : ℕ) (ε u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (intersectionCount n ε u k x y : ℝ) - (projMax n k x y - projMin n k x y) / ε

theorem endpointErrorTerm_def (n : ℕ) (ε u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    endpointErrorTerm n ε u k x y =
      (intersectionCount n ε u k x y : ℝ) - (projMax n k x y - projMin n k x y) / ε := by
  rfl

/-- Total random endpoint error `Z(x, y) = ∑ k, ξ_k(x, y)`. -/
noncomputable def totalEndpointError (n : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y

theorem totalEndpointError_def (n : ℕ) (ε : ℝ) (u : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    totalEndpointError n ε u x y = ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y := by
  rfl

/-! ### 4. Product probability space of independent `Unif[0, 1)` shifts -/

/-- Product probability measure of `n` independent uniform random shifts on `(0, 1]`
(with `[0, 1)` carrying full measure `1`). -/
noncomputable def uniformShiftMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

theorem uniformShiftMeasure_def (n : ℕ) :
    uniformShiftMeasure n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1 := by
  rfl

instance instIsProbabilityMeasureUniformShiftMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformShiftMeasure n) := by
  rw [uniformShiftMeasure_def]
  infer_instance

theorem ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hIoc := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
  have hne1 : ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ≠ 1 := by
    rw [ae_iff]
    have hsing : {x : ℝ | ¬ x ≠ 1} = {1} := by ext x; simp
    rw [hsing, TauCeti.Probability.uniformMeasure_apply]
    simp
  filter_upwards [hIoc, hne1] with x hx h1
  exact ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩

theorem ae_mem_Ico_uniformShiftMeasure (n : ℕ) :
    ∀ᵐ u ∂(uniformShiftMeasure n), ∀ k : Fin n, u k ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  have mp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
  have h := mp.quasiMeasurePreserving.ae ae_mem_Ioo_uniformMeasure_zero_one
  filter_upwards [h] with u hu
  exact Set.Ioo_subset_Ico_self hu

theorem ae_fract_eq_uniformShiftMeasure (n : ℕ) :
    ∀ᵐ u ∂(uniformShiftMeasure n), ∀ k : Fin n, Int.fract (u k) = u k := by
  filter_upwards [ae_mem_Ico_uniformShiftMeasure n] with u hu k
  exact Int.fract_eq_self.mpr (hu k)

end Papers.arxiv_2605_10096
