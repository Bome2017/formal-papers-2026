module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis,
   "Ellipsoid Separation in Data-Dependent Time via Infimal Displacement Vectors",
   arXiv:2610.33902, https://arxiv.org/abs/2610.33902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Ellipsoid Separation Problem, SOCP Operators, and Product Second-Order Cones

Foundational spaces, ellipsoids, strict separability predicates, normalization conditions,
and the homogeneous second-order cone program (SOCP) operators for the ellipsoid separation
problem in Euclidean space `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2610_33902.ellipsoid`: affine-image ellipsoid `{z | ‖Ring.inverse A (z - c)‖ ≤ 1}`
  for an invertible linear operator `A` and center `c`.
- `Papers.arxiv_2610_33902.IsNormalizedData`: normalization condition bounding the operator norms
  of `A i`, `B i` and Euclidean norms of `c i`, `d i` by `1` (with equality achieved).
- `Papers.arxiv_2610_33902.StrictlySeparable`, `Papers.arxiv_2610_33902.IsStrictSeparator`,
  `Papers.arxiv_2610_33902.candidateMargin`, `Papers.arxiv_2610_33902.hullDist`: strict
  separability of two finite ellipsoid collections, candidate hyperplane `wᵀ z = (-s + t) / 2`,
  and convex-hull separation distance `δ_A`.
- `Papers.arxiv_2610_33902.PrimalVar`, `Papers.arxiv_2610_33902.DualVar`,
  `Papers.arxiv_2610_33902.prodSOCCone`, `Papers.arxiv_2610_33902.espOp`,
  `Papers.arxiv_2610_33902.espRhs`: Hilbert product spaces, product Lorentz cone `C`,
  SOCP constraint operator `A`, and right-hand side `b = (1, 1, 0)`.

## Source correspondence

From `esp.tex` (`arXiv:2610.33902`, Section  and
Section ):
- : `Papers.arxiv_2610_33902.IsNormalizedData`.
- , ,
  : `Papers.arxiv_2610_33902.PrimalVar`,
  `Papers.arxiv_2610_33902.DualVar`, `Papers.arxiv_2610_33902.prodSOCCone`,
  `Papers.arxiv_2610_33902.espOp`, `Papers.arxiv_2610_33902.espRhs`,
  `Papers.arxiv_2610_33902.ker_espOp_inter_prodSOCCone`.
- : `Papers.arxiv_2610_33902.hullDist`,
  `Papers.arxiv_2610_33902.hullDist_pos_of_strictlySeparable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2610_33902

/-! ### Ellipsoids in Euclidean space -/

section Ellipsoids

/-- The non-degenerate ellipsoid `{z : EuclideanSpace ℝ (Fin d) | ‖Ring.inverse A (z - c)‖ ≤ 1}`
with center `c` and shape operator `A`. -/
@[expose] def ellipsoid {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ‖Ring.inverse A (z - c)‖ ≤ 1}

/-- Membership characterization of `ellipsoid A c`. -/
@[simp, grind =]
theorem mem_ellipsoid_iff {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c z : EuclideanSpace ℝ (Fin d)} :
    z ∈ ellipsoid A c ↔ ‖Ring.inverse A (z - c)‖ ≤ 1 := Iff.rfl

/-- Parametric characterization of an invertible ellipsoid as the image of the closed unit ball
under `u ↦ c + A u`. -/
theorem mem_ellipsoid_iff_exists_norm_le_one {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : IsUnit A)
    {c z : EuclideanSpace ℝ (Fin d)} :
    z ∈ ellipsoid A c ↔ ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ z = c + A u := by
  rcases hA with ⟨uA, rfl⟩
  let Ainv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (uA⁻¹ : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ)
  rw [mem_ellipsoid_iff, Ring.inverse_unit]
  refine ⟨fun hz ↦ ⟨Ainv (z - c), hz, ?_⟩, ?_⟩
  · have hmul : (uA : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (Ainv (z - c)) =
        z - c :=
      congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ f (z - c))
        (Units.mul_inv uA)
    rw [hmul, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [add_sub_cancel_left]
    have hmul : Ainv ((uA : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) u) = u :=
      congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ f u)
        (Units.inv_mul uA)
    rwa [hmul]

/-- The center `c` always belongs to `ellipsoid A c`. -/
theorem center_mem_ellipsoid {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    c ∈ ellipsoid A c := by
  simp

/-- Every ellipsoid is nonempty. -/
theorem ellipsoid_nonempty {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    (ellipsoid A c).Nonempty :=
  ⟨c, center_mem_ellipsoid A c⟩

/-- Every ellipsoid is closed. -/
theorem isClosed_ellipsoid {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    IsClosed (ellipsoid A c) := by
  change IsClosed {z | ‖Ring.inverse A (z - c)‖ ≤ 1}
  exact isClosed_le (by fun_prop) continuous_const

/-- Every ellipsoid is convex. -/
theorem convex_ellipsoid {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (ellipsoid A c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_ellipsoid_iff] at hx hy ⊢
  have hlin : Ring.inverse A ((a • x + b • y) - c) =
      a • Ring.inverse A (x - c) + b • Ring.inverse A (y - c) := by
    have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc (a • x + b • y) - c
          = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    rw [hsub, map_add, map_smul, map_smul]
  rw [hlin]
  calc ‖a • Ring.inverse A (x - c) + b • Ring.inverse A (y - c)‖
      ≤ ‖a • Ring.inverse A (x - c)‖ + ‖b • Ring.inverse A (y - c)‖ := norm_add_le _ _
    _ = a * ‖Ring.inverse A (x - c)‖ + b * ‖Ring.inverse A (y - c)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- Every point `z ∈ ellipsoid A c` satisfies `‖z‖ ≤ ‖c‖ + ‖A‖` when `IsUnit A`. -/
theorem norm_le_of_mem_ellipsoid {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : IsUnit A)
    {c z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ellipsoid A c) :
    ‖z‖ ≤ ‖c‖ + ‖A‖ := by
  obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_iff_exists_norm_le_one hA).mp hz
  calc ‖c + A u‖
      ≤ ‖c‖ + ‖A u‖ := norm_add_le _ _
    _ ≤ ‖c‖ + ‖A‖ * ‖u‖ := by gcongr; exact A.le_opNorm u
    _ ≤ ‖c‖ + ‖A‖ * 1 := by gcongr
    _ = ‖c‖ + ‖A‖ := by ring

/-- Every invertible ellipsoid in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_ellipsoid {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : IsUnit A)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsCompact (ellipsoid A c) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_ellipsoid A c, isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + ‖A‖, ?_⟩⟩
  intro z hz
  exact norm_le_of_mem_ellipsoid hA hz

/-- Upper support inequality on an ellipsoid: `∀ z ∈ ellipsoid A c, inner ℝ w z ≤ r` holds
if and only if `inner ℝ c w + ‖A.adjoint w‖ ≤ r`. -/
theorem forall_inner_le_ellipsoid_iff {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : IsUnit A)
    (c w : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (∀ z ∈ ellipsoid A c, inner ℝ w z ≤ r) ↔ inner ℝ c w + ‖A.adjoint w‖ ≤ r := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · rcases eq_or_ne (A.adjoint w) 0 with hw0 | hw0
    · have hc := h c (center_mem_ellipsoid A c)
      rw [real_inner_comm] at hc
      simpa [hw0] using hc
    · have hn : 0 < ‖A.adjoint w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin d) := ‖A.adjoint w‖⁻¹ • A.adjoint w
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      have hz : c + A u ∈ ellipsoid A c :=
        (mem_ellipsoid_iff_exists_norm_le_one hA).mpr ⟨u, hu, rfl⟩
      have hle := h (c + A u) hz
      rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left] at hle
      have hself : inner ℝ (A.adjoint w) u = ‖A.adjoint w‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
        rw [inv_mul_cancel_left₀ hn.ne']
      rw [real_inner_comm c w] at hle
      linarith
  · obtain ⟨u, hu, rfl⟩ := (mem_ellipsoid_iff_exists_norm_le_one hA).mp hz
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm w c] at h
    have hcs : inner ℝ (A.adjoint w) u ≤ ‖A.adjoint w‖ := by
      calc inner ℝ (A.adjoint w) u
          ≤ ‖A.adjoint w‖ * ‖u‖ := real_inner_le_norm _ _
        _ ≤ ‖A.adjoint w‖ * 1 := by gcongr
        _ = ‖A.adjoint w‖ := mul_one _
    linarith

/-- Lower support inequality on an ellipsoid: `∀ z ∈ ellipsoid B d₀, r ≤ inner ℝ w z` holds
if and only if `r ≤ inner ℝ d₀ w - ‖B.adjoint w‖`. -/
theorem le_forall_inner_ellipsoid_iff {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hB : IsUnit B)
    (d₀ w : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (∀ z ∈ ellipsoid B d₀, r ≤ inner ℝ w z) ↔ r ≤ inner ℝ d₀ w - ‖B.adjoint w‖ := by
  have hneg := forall_inner_le_ellipsoid_iff hB d₀ (-w) (-r)
  simp only [inner_neg_left, inner_neg_right, map_neg, norm_neg, neg_le_neg_iff] at hneg
  rw [hneg]
  constructor <;> intro h <;> linarith

/-- Second-order cone polar characterization of halfspace containment `∀ z ∈ ellipsoid A c,
inner ℝ w z ≤ -s`: equivalent to `WithLp.toLp 2 (s + inner ℝ c w, A.adjoint w) ∈
(ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar`. -/
theorem forall_inner_le_neg_iff_mem_polar_soc {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : IsUnit A)
    (c w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (∀ z ∈ ellipsoid A c, inner ℝ w z ≤ -s) ↔
      WithLp.toLp 2 (s + inner ℝ c w, A.adjoint w) ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar := by
  rw [forall_inner_le_ellipsoid_iff hA, ProperCone.mem_polar_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  constructor <;> intro h <;> linarith

/-- Second-order cone polar characterization of lower halfspace containment
`∀ z ∈ ellipsoid B d₀, t ≤ inner ℝ w z`: equivalent to
`WithLp.toLp 2 (t - inner ℝ d₀ w, B.adjoint w) ∈
(ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar`. -/
theorem le_forall_inner_iff_mem_polar_soc {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hB : IsUnit B)
    (d₀ w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (∀ z ∈ ellipsoid B d₀, t ≤ inner ℝ w z) ↔
      WithLp.toLp 2 (t - inner ℝ d₀ w, B.adjoint w) ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).polar := by
  rw [le_forall_inner_ellipsoid_iff hB, ProperCone.mem_polar_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  constructor <;> intro h <;> linarith

end Ellipsoids

/-! ### Normalization, strict separability, and convex-hull separation distance -/

section SeparationAndNormalization

/-- Data normalization condition `(A)`: all centers `c i`, `d i` and shape operators `A i`, `B i`
have norm at most `1`, and at least one norm attains `1`. -/
@[expose] def IsNormalizedData {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, ‖A i‖ ≤ 1) ∧ (∀ i, ‖d₀ i‖ ≤ 1) ∧ (∀ i, ‖B i‖ ≤ 1) ∧
    ((∃ i, ‖c i‖ = 1) ∨ (∃ i, ‖A i‖ = 1) ∨ (∃ i, ‖d₀ i‖ = 1) ∨ (∃ i, ‖B i‖ = 1))

/-- Unfolding equivalence for `IsNormalizedData`. -/
@[simp, grind =]
theorem isNormalizedData_iff {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)} :
    IsNormalizedData A c B d₀ ↔
      (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, ‖A i‖ ≤ 1) ∧ (∀ i, ‖d₀ i‖ ≤ 1) ∧ (∀ i, ‖B i‖ ≤ 1) ∧
        ((∃ i, ‖c i‖ = 1) ∨ (∃ i, ‖A i‖ = 1) ∨ (∃ i, ‖d₀ i‖ = 1) ∨ (∃ i, ‖B i‖ = 1)) :=
  Iff.rfl

/-- Under `IsNormalizedData`, every point in `ellipsoid (A i) (c i)` has norm at most `2`. -/
theorem norm_le_two_of_mem_ellipsoid_left {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀) (hA : ∀ i, IsUnit (A i))
    (i : Fin j) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ellipsoid (A i) (c i)) :
    ‖z‖ ≤ 2 := by
  have h1 := norm_le_of_mem_ellipsoid (hA i) hz
  linarith [hnorm.1 i, hnorm.2.1 i]

/-- Under `IsNormalizedData`, every point in `ellipsoid (B i) (d₀ i)` has norm at most `2`. -/
theorem norm_le_two_of_mem_ellipsoid_right {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀) (hB : ∀ i, IsUnit (B i))
    (i : Fin l) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ellipsoid (B i) (d₀ i)) :
    ‖z‖ ≤ 2 := by
  have h1 := norm_le_of_mem_ellipsoid (hB i) hz
  linarith [hnorm.2.2.1 i, hnorm.2.2.2.1 i]

/-- A hyperplane `{z | inner ℝ w z = h}` strictly separates `{ellipsoid (A i) (c i)}` from
`{ellipsoid (B i) (d₀ i)}`. -/
@[expose] def IsStrictSeparator {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (h : ℝ) : Prop :=
  (∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ w z < h) ∧
    (∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), h < inner ℝ w z)

/-- Unfolding equivalence for `IsStrictSeparator`. -/
@[simp, grind =]
theorem isStrictSeparator_iff {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)} {h : ℝ} :
    IsStrictSeparator A c B d₀ w h ↔
      (∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ w z < h) ∧
        (∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), h < inner ℝ w z) := Iff.rfl

/-- Two finite collections of ellipsoids are strictly separable if there exist a normal vector `w`
and margins `s, t` with `0 < s + t` such that `inner ℝ w z ≤ -s` on every `C i` and
`t ≤ inner ℝ w z` on every `D i`. -/
@[expose] def StrictlySeparable {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (w : EuclideanSpace ℝ (Fin d)) (s t : ℝ), 0 < s + t ∧
    (∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ w z ≤ -s) ∧
    (∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), t ≤ inner ℝ w z)

/-- Unfolding equivalence for `StrictlySeparable`. -/
@[simp, grind =]
theorem strictlySeparable_iff {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)} :
    StrictlySeparable A c B d₀ ↔
      ∃ (w : EuclideanSpace ℝ (Fin d)) (s t : ℝ), 0 < s + t ∧
        (∀ i, ∀ z ∈ ellipsoid (A i) (c i), inner ℝ w z ≤ -s) ∧
        (∀ i, ∀ z ∈ ellipsoid (B i) (d₀ i), t ≤ inner ℝ w z) := Iff.rfl

/-- Strict separability implies the existence of a strict separating hyperplane. -/
theorem StrictlySeparable.exists_isStrictSeparator {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hsep : StrictlySeparable A c B d₀) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (h : ℝ), IsStrictSeparator A c B d₀ w h := by
  obtain ⟨w, s, t, hst, hC, hD⟩ := hsep
  refine ⟨w, (-s + t) / 2, fun i z hz ↦ ?_, fun i z hz ↦ ?_⟩
  · linarith [hC i z hz]
  · linarith [hD i z hz]

/-- Under `StrictlySeparable`, the convex hulls of the two ellipsoid unions are disjoint. -/
theorem convexHull_disjoint_of_strictlySeparable {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hsep : StrictlySeparable A c B d₀) :
    Disjoint (convexHull ℝ (⋃ i, ellipsoid (A i) (c i)))
      (convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i))) := by
  obtain ⟨w, h, hC, hD⟩ := hsep.exists_isStrictSeparator
  rw [Set.disjoint_left]
  intro z hzC hzD
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := innerₛₗ ℝ w
  have hge : h ≤ f z := by
    have hsub : convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i)) ⊆ {y | h ≤ f y} :=
      convexHull_min (by
        rintro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact (hD i y hi).le) ((convex_Ici h).linear_preimage f)
    exact hsub hzD
  have hlt : f z < h := by
    have hsub : convexHull ℝ (⋃ i, ellipsoid (A i) (c i)) ⊆ {y | f y < h} :=
      convexHull_min (by
        rintro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact hC i y hi) ((convex_Iio h).linear_preimage f)
    exact hsub hzC
  linarith

/-- Euclidean distance `δ_A` between the convex hulls of the two collections of ellipsoids,
realized as the point-to-set infimum distance from `0` to the Minkowski difference. -/
@[expose] def hullDist {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin d))
    (convexHull ℝ (⋃ i, ellipsoid (A i) (c i)) -
      convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i)))

/-- Defining formula for `hullDist`. -/
theorem hullDist_def {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    hullDist A c B d₀ =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin d))
        (convexHull ℝ (⋃ i, ellipsoid (A i) (c i)) -
          convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i))) := rfl

/-- `hullDist` is always nonnegative. -/
theorem hullDist_nonneg {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hullDist A c B d₀ :=
  Metric.infDist_nonneg

/-- For any `u ∈ convexHull ℝ (⋃ i, C i)` and `v ∈ convexHull ℝ (⋃ i, D i)`,
`hullDist ≤ ‖u - v‖`. -/
theorem hullDist_le_norm_sub {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ convexHull ℝ (⋃ i, ellipsoid (A i) (c i)))
    (hv : v ∈ convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i))) :
    hullDist A c B d₀ ≤ ‖u - v‖ := by
  have h := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin d)))
    (Set.sub_mem_sub hu hv)
  simpa [hullDist_def, dist_eq_norm, norm_sub_rev] using h

/-- Under `StrictlySeparable` with `0 < j` and `0 < l`, the convex-hull separation distance
`hullDist` is strictly positive. -/
theorem hullDist_pos_of_strictlySeparable {d j l : ℕ} (hj : 0 < j) (hl : 0 < l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hsep : StrictlySeparable A c B d₀) :
    0 < hullDist A c B d₀ := by
  have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨w, s, t, hst, hC, hD⟩ := hsep
  let SC := convexHull ℝ (⋃ i, ellipsoid (A i) (c i))
  let SD := convexHull ℝ (⋃ i, ellipsoid (B i) (d₀ i))
  have hneC : SC.Nonempty :=
    (Set.nonempty_iUnion.mpr ⟨Classical.arbitrary (Fin j), ellipsoid_nonempty _ _⟩).convexHull
  have hneD : SD.Nonempty :=
    (Set.nonempty_iUnion.mpr ⟨Classical.arbitrary (Fin l), ellipsoid_nonempty _ _⟩).convexHull
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := innerₛₗ ℝ w
  have hfC : ∀ u ∈ SC, inner ℝ w u ≤ -s := by
    have hsub : SC ⊆ {y | f y ≤ -s} :=
      convexHull_min (by
        rintro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact hC i y hi) ((convex_Iic (-s)).linear_preimage f)
    exact fun u hu ↦ hsub hu
  have hfD : ∀ v ∈ SD, t ≤ inner ℝ w v := by
    have hsub : SD ⊆ {y | t ≤ f y} :=
      convexHull_min (by
        rintro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact hD i y hi) ((convex_Ici t).linear_preimage f)
    exact fun v hv ↦ hsub hv
  obtain ⟨u₀, hu₀⟩ := hneC
  obtain ⟨v₀, hv₀⟩ := hneD
  have hw_pos : 0 < ‖w‖ := by
    have h1 : s + t ≤ inner ℝ w (v₀ - u₀) := by
      rw [inner_sub_right]
      linarith [hfC u₀ hu₀, hfD v₀ hv₀]
    have h2 : inner ℝ w (v₀ - u₀) ≤ ‖w‖ * ‖v₀ - u₀‖ := real_inner_le_norm _ _
    have hprod : 0 < ‖w‖ * ‖v₀ - u₀‖ := hst.trans_le (h1.trans h2)
    exact pos_of_mul_pos_left hprod (norm_nonneg _)
  have hlower : (s + t) / ‖w‖ ≤ hullDist A c B d₀ := by
    rw [hullDist_def]
    refine (Metric.le_infDist ⟨u₀ - v₀, Set.sub_mem_sub hu₀ hv₀⟩).mpr ?_
    rintro z ⟨u, hu, v, hv, rfl⟩
    dsimp only
    rw [dist_zero_left, div_le_iff₀ hw_pos, mul_comm]
    have h1 : s + t ≤ inner ℝ w (v - u) := by
      rw [inner_sub_right]
      linarith [hfC u hu, hfD v hv]
    have h2 : inner ℝ w (v - u) ≤ ‖w‖ * ‖v - u‖ := real_inner_le_norm _ _
    rw [norm_sub_rev] at h2
    exact h1.trans h2
  exact (div_pos hst hw_pos).trans_le hlower

end SeparationAndNormalization

/-! ### Primal-dual Hilbert spaces, product second-order cone, and SOCP operator -/

section SOCPOperator

/-- Primal-dual residual vector `(s, t, w) ∈ ℝ × ℝ × ℝ^d` equipped with the Euclidean `L²` norm. -/
abbrev PrimalVar (d : ℕ) := WithLp 2 (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))

/-- Dual conic variable `x = ((λ_i, p_i)_{i=1}^j, (μ_i, q_i)_{i=1}^l)` in `L²` Hilbert space. -/
abbrev DualVar (d j l : ℕ) :=
  WithLp 2 ((PiLp 2 fun _ : Fin j ↦ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ×
    (PiLp 2 fun _ : Fin l ↦ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))

/-- Candidate separating hyperplane threshold `m = (-s + t) / 2` extracted from `v = (s, t, w)`. -/
@[expose] def candidateMargin {d : ℕ} (v : PrimalVar d) : ℝ := (-v.fst + v.snd.fst) / 2

/-- Evaluation formula for `candidateMargin`. -/
@[simp, grind =]
theorem candidateMargin_apply {d : ℕ} (v : PrimalVar d) :
    candidateMargin v = (-v.fst + v.snd.fst) / 2 := rfl

/-- Right-hand side vector `b = (1, 1, 0) ∈ PrimalVar d` of the dual SOCP `A x = b`. -/
@[expose] def espRhs (d : ℕ) : PrimalVar d := WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0))

/-- First scalar component of `espRhs d`. -/
@[simp, grind =] theorem espRhs_fst (d : ℕ) : (espRhs d).fst = 1 := rfl

/-- Second scalar component of `espRhs d`. -/
@[simp, grind =] theorem espRhs_snd_fst (d : ℕ) : (espRhs d).snd.fst = 1 := rfl

/-- Spatial vector component of `espRhs d`. -/
@[simp, grind =] theorem espRhs_snd_snd (d : ℕ) : (espRhs d).snd.snd = 0 := rfl

/-- Squared norm identity `‖espRhs d‖ ^ 2 = 2`. -/
theorem norm_espRhs_sq (d : ℕ) : ‖espRhs d‖ ^ 2 = 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp [espRhs_fst, espRhs_snd_fst, espRhs_snd_snd]
  norm_num

/-- Norm identity `‖espRhs d‖ = Real.sqrt 2`. -/
theorem norm_espRhs (d : ℕ) : ‖espRhs d‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_espRhs_sq]

/-- Product of `j + l` Lorentz second-order cones `C = (C₂^{d+1})^{j+l}` inside `DualVar d j l`. -/
def prodSOCCone (d j l : ℕ) : ProperCone ℝ (DualVar d j l) where
  carrier := {x | (∀ i, x.fst i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))) ∧
    (∀ i, x.snd i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)))}
  add_mem' ha hb := ⟨fun i ↦ (ProperCone.secondOrderCone _).add_mem (ha.1 i) (hb.1 i),
    fun i ↦ (ProperCone.secondOrderCone _).add_mem (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨fun _ ↦ (ProperCone.secondOrderCone _).zero_mem,
    fun _ ↦ (ProperCone.secondOrderCone _).zero_mem⟩
  smul_mem' c _ ha := ⟨fun i ↦ (ProperCone.secondOrderCone _).smul_mem (ha.1 i) c.2,
    fun i ↦ (ProperCone.secondOrderCone _).smul_mem (ha.2 i) c.2⟩
  isClosed' := by
    let K := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))
    have h1 : IsClosed {x : DualVar d j l | ∀ i, x.fst i ∈ K} := by
      rw [show {x : DualVar d j l | ∀ i, x.fst i ∈ K} =
        ⋂ i, {x : DualVar d j l | x.fst i ∈ K} by ext x; simp]
      exact isClosed_iInter fun i ↦ K.isClosed.preimage
        ((PiLp.continuous_apply 2 _ i).comp (WithLp.fstL 2 ℝ _ _).continuous)
    have h2 : IsClosed {x : DualVar d j l | ∀ i, x.snd i ∈ K} := by
      rw [show {x : DualVar d j l | ∀ i, x.snd i ∈ K} =
        ⋂ i, {x : DualVar d j l | x.snd i ∈ K} by ext x; simp]
      exact isClosed_iInter fun i ↦ K.isClosed.preimage
        ((PiLp.continuous_apply 2 _ i).comp (WithLp.sndL 2 ℝ _ _).continuous)
    exact h1.inter h2

/-- Membership characterization for `prodSOCCone d j l`. -/
@[simp, grind =]
theorem mem_prodSOCCone_iff {d j l : ℕ} {x : DualVar d j l} :
    x ∈ prodSOCCone d j l ↔
      (∀ i, ‖(x.fst i).snd‖ ≤ (x.fst i).fst) ∧
        (∀ i, ‖(x.snd i).snd‖ ≤ (x.snd i).fst) := Iff.rfl

/-- `prodSOCCone d j l` is self-dual in the Hilbert space `DualVar d j l`. -/
theorem isSelfDual_prodSOCCone (d j l : ℕ) : (prodSOCCone d j l).IsSelfDual := by
  rw [ProperCone.isSelfDual_iff]
  ext y
  rw [ProperCone.mem_innerDual]
  simp only [SetLike.mem_coe, mem_prodSOCCone_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hy1, hy2⟩ x ⟨hx1, hx2⟩ ↦ ?_⟩
  · have hmem : (y.fst i) ∈
        ProperCone.innerDual (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
      rw [ProperCone.mem_innerDual]; intro u hu
      let x : DualVar d j l := WithLp.toLp 2 (WithLp.toLp 2 (Pi.single i u), 0)
      have hx : x ∈ prodSOCCone d j l := by
        rw [mem_prodSOCCone_iff]
        refine ⟨fun k ↦ ?_, fun _ ↦ by simp [x]⟩
        by_cases hk : k = i
        · subst hk; simpa [x] using hu
        · simp [x, hk]
      have h0 := h (x := x) hx
      change 0 ≤ inner ℝ x y at h0
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply] at h0
      simp only [x] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [ProperCone.innerDual_secondOrderCone] at hmem
  · have hmem : (y.snd i) ∈
        ProperCone.innerDual (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
      rw [ProperCone.mem_innerDual]; intro u hu
      let x : DualVar d j l := WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single i u))
      have hx : x ∈ prodSOCCone d j l := by
        rw [mem_prodSOCCone_iff]
        refine ⟨fun _ ↦ by simp [x], fun k ↦ ?_⟩
        by_cases hk : k = i
        · subst hk; simpa [x] using hu
        · simp [x, hk]
      have h0 := h (x := x) hx
      change 0 ≤ inner ℝ x y at h0
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply] at h0
      simp only [x] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [ProperCone.innerDual_secondOrderCone] at hmem
  · change 0 ≤ inner ℝ x y
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
    · have h1 : x.fst i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := hx1 i
      have h2 : y.fst i ∈
          ProperCone.innerDual (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
        rw [ProperCone.innerDual_secondOrderCone]; exact hy1 i
      exact h2 h1
    · have h1 : x.snd i ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := hx2 i
      have h2 : y.snd i ∈
          ProperCone.innerDual (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
        rw [ProperCone.innerDual_secondOrderCone]; exact hy2 i
      exact h2 h1

/-- Orthogonal projection onto `prodSOCCone d j l` acts blockwise by projecting each factor onto
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem prodSOCCone_proj_apply (d j l : ℕ) (x : DualVar d j l) :
    (prodSOCCone d j l).proj x =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (ProperCone.secondOrderCone _).proj (x.fst i)),
        WithLp.toLp 2 (fun i ↦ (ProperCone.secondOrderCone _).proj (x.snd i))) := by
  symm
  rw [ProperCone.eq_proj_iff_inner_le_zero]
  refine ⟨⟨fun i ↦ by
      simpa using (ProperCone.secondOrderCone _).proj_mem (x.fst i),
    fun i ↦ by
      simpa using (ProperCone.secondOrderCone _).proj_mem (x.snd i)⟩, fun y hy ↦ ?_⟩
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) (Finset.sum_nonpos fun i _ ↦ ?_)
  · exact ProperCone.inner_sub_proj_le_zero (hy.1 i)
  · exact ProperCone.inner_sub_proj_le_zero (hy.2 i)

/-- Dual SOCP linear constraint operator `A : DualVar d j l →L[ℝ] PrimalVar d` mapping
`((λ_i, p_i), (μ_i, q_i))` to `(∑ λ_i, ∑ μ_i, ∑ (λ_i c_i + A_i p_i) - ∑ (μ_i d_i - B_i q_i))`. -/
def espOp {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) :
    DualVar d j l →L[ℝ] PrimalVar d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2
          (∑ i : Fin j, (x.fst i).fst,
           WithLp.toLp 2
             (∑ i : Fin l, (x.snd i).fst,
              (∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)) -
                (∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd))))
      map_add' := fun x y ↦
        WithLp.ofLp_injective 2 (Prod.ext (by simp [Finset.sum_add_distrib])
          (WithLp.ofLp_injective 2 (Prod.ext (by simp [Finset.sum_add_distrib]) (by
            change (∑ i : Fin j, (((x + y).fst i).fst • c i + A i ((x + y).fst i).snd)) -
                (∑ i : Fin l, (((x + y).snd i).fst • d₀ i - B i ((x + y).snd i).snd)) =
              ((∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)) -
                (∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd))) +
              ((∑ i : Fin j, ((y.fst i).fst • c i + A i (y.fst i).snd)) -
                (∑ i : Fin l, ((y.snd i).fst • d₀ i - B i (y.snd i).snd)))
            simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, add_smul, map_add,
              Finset.sum_add_distrib]
            abel_nf
            simp only [Finset.sum_add_distrib, smul_add]
            abel))))
      map_smul' := fun r x ↦
        WithLp.ofLp_injective 2 (Prod.ext (by simp [Finset.mul_sum])
          (WithLp.ofLp_injective 2 (Prod.ext (by simp [Finset.mul_sum]) (by
            change (∑ i : Fin j, (((r • x).fst i).fst • c i + A i ((r • x).fst i).snd)) -
                (∑ i : Fin l, (((r • x).snd i).fst • d₀ i - B i ((r • x).snd i).snd)) =
              r • ((∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)) -
                (∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd)))
            simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
              mul_smul, map_smul, Finset.smul_sum, smul_sub, smul_add])))) }

/-- First scalar component of `espOp`: `(espOp A c B d₀ x).fst = ∑ i, (x.fst i).fst`. -/
@[simp, grind =]
theorem espOp_fst {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) (x : DualVar d j l) :
    (espOp A c B d₀ x).fst = ∑ i : Fin j, (x.fst i).fst := by
  change (WithLp.toLp 2 (∑ i : Fin j, (x.fst i).fst, _)).fst = _
  rw [WithLp.toLp_fst]

/-- Second scalar component of `espOp`: `(espOp A c B d₀ x).snd.fst = ∑ i, (x.snd i).fst`. -/
@[simp, grind =]
theorem espOp_snd_fst {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) (x : DualVar d j l) :
    (espOp A c B d₀ x).snd.fst = ∑ i : Fin l, (x.snd i).fst := by
  change (WithLp.toLp 2 (_, WithLp.toLp 2 (∑ i : Fin l, (x.snd i).fst, _))).snd.fst = _
  rw [WithLp.toLp_snd, WithLp.toLp_fst]

/-- Spatial component of `espOp`:
`∑ i, ((x.fst i).fst • c i + A i (x.fst i).snd) -`
`∑ i, ((x.snd i).fst • d₀ i - B i (x.snd i).snd)`. -/
@[simp, grind =]
theorem espOp_snd_snd {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) (x : DualVar d j l) :
    (espOp A c B d₀ x).snd.snd =
      (∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)) -
        (∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd)) := by
  change (WithLp.toLp 2 (_, WithLp.toLp 2 (_, _))).snd.snd = _
  rw [WithLp.toLp_snd, WithLp.toLp_snd]

private lemma dualVar_inner_eq {d j l : ℕ} (x y : DualVar d j l) :
    inner ℝ x y =
      (∑ i : Fin j, ((x.fst i).fst * (y.fst i).fst + inner ℝ (x.fst i).snd (y.fst i).snd)) +
        (∑ i : Fin l, ((x.snd i).fst * (y.snd i).fst + inner ℝ (x.snd i).snd (y.snd i).snd)) := by
  rw [WithLp.prod_inner_apply]
  congr 1
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, mul_comm]

/-- Explicit block formula for the Hilbert adjoint `(espOp A c B d₀).adjoint (s, t, w)`. -/
theorem espOp_adjoint_apply {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d)) (v : PrimalVar d) :
    (espOp A c B d₀).adjoint v =
      WithLp.toLp 2
        (WithLp.toLp 2 fun i : Fin j ↦
            WithLp.toLp 2 (v.fst + inner ℝ (c i) v.snd.snd, (A i).adjoint v.snd.snd),
         WithLp.toLp 2 fun i : Fin l ↦
            WithLp.toLp 2 (v.snd.fst - inner ℝ (d₀ i) v.snd.snd, (B i).adjoint v.snd.snd)) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    dualVar_inner_eq]
  simp only [espOp_fst, espOp_snd_fst, espOp_snd_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, conj_trivial,
    ContinuousLinearMap.adjoint_inner_right, inner_sub_left, inner_add_left,
    inner_smul_left, sum_inner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∑ i : Fin j, v.fst * (x.fst i).fst +
      (∑ i : Fin j, (x.fst i).fst * inner ℝ (c i) v.snd.snd +
        ∑ i : Fin j, inner ℝ (A i (x.fst i).snd) v.snd.snd) =
      ∑ i : Fin j, (x.fst i).fst * (v.fst + inner ℝ (c i) v.snd.snd) +
        ∑ i : Fin j, inner ℝ (A i (x.fst i).snd) v.snd.snd := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : Fin l, v.snd.fst * (x.snd i).fst -
      (∑ i : Fin l, (x.snd i).fst * inner ℝ (d₀ i) v.snd.snd -
        ∑ i : Fin l, inner ℝ (B i (x.snd i).snd) v.snd.snd) =
      ∑ i : Fin l, (x.snd i).fst * (v.snd.fst - inner ℝ (d₀ i) v.snd.snd) +
        ∑ i : Fin l, inner ℝ (B i (x.snd i).snd) v.snd.snd := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Triviality of `ker A ∩ C`: if `x ∈ prodSOCCone d j l` satisfies `espOp A c B d₀ x = 0`,
then `x = 0`. -/
theorem ker_espOp_inter_prodSOCCone {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) (hAx : espOp A c B d₀ x = 0) :
    x = 0 := by
  have hfst : ∑ i : Fin j, (x.fst i).fst = 0 := by
    have h := congrArg (fun v : PrimalVar d ↦ v.fst) hAx
    simpa using h
  have hsnd : ∑ i : Fin l, (x.snd i).fst = 0 := by
    have h := congrArg (fun v : PrimalVar d ↦ v.snd.fst) hAx
    simpa using h
  have hlam_nn : ∀ i : Fin j, 0 ≤ (x.fst i).fst := fun i ↦ (norm_nonneg _).trans (hx.1 i)
  have hmu_nn : ∀ i : Fin l, 0 ≤ (x.snd i).fst := fun i ↦ (norm_nonneg _).trans (hx.2 i)
  have hlam0 : ∀ i : Fin j, (x.fst i).fst = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hlam_nn k).mp hfst i (Finset.mem_univ i)
  have hmu0 : ∀ i : Fin l, (x.snd i).fst = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hmu_nn k).mp hsnd i (Finset.mem_univ i)
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext ?_ ?_
  · apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (hlam0 i) ?_
    have hp : ‖(x.fst i).snd‖ ≤ 0 := (hx.1 i).trans_eq (hlam0 i)
    exact norm_le_zero_iff.mp hp
  · apply (WithLp.equiv 2 _).injective
    funext i
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (hmu0 i) ?_
    have hq : ‖(x.snd i).snd‖ ≤ 0 := (hx.2 i).trans_eq (hmu0 i)
    exact norm_le_zero_iff.mp hq

/-- Coercive norm bound on `prodSOCCone d j l`: every `x ∈ prodSOCCone d j l` satisfies
`‖x‖ ^ 2 ≤ 2 * ‖espOp A c B d₀ x‖ ^ 2`. -/
theorem norm_sq_le_two_mul_norm_espOp_sq {d j l : ℕ}
    (A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : Fin j → EuclideanSpace ℝ (Fin d))
    (B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (d₀ : Fin l → EuclideanSpace ℝ (Fin d))
    {x : DualVar d j l} (hx : x ∈ prodSOCCone d j l) :
    ‖x‖ ^ 2 ≤ 2 * ‖espOp A c B d₀ x‖ ^ 2 := by
  have hlam_nn : ∀ i : Fin j, 0 ≤ (x.fst i).fst := fun i ↦ (norm_nonneg _).trans (hx.1 i)
  have hmu_nn : ∀ i : Fin l, 0 ≤ (x.snd i).fst := fun i ↦ (norm_nonneg _).trans (hx.2 i)
  have hsum_lam_sq : ∑ i : Fin j, (x.fst i).fst ^ 2 ≤ (∑ i : Fin j, (x.fst i).fst) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hlam_nn i
  have hsum_mu_sq : ∑ i : Fin l, (x.snd i).fst ^ 2 ≤ (∑ i : Fin l, (x.snd i).fst) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hmu_nn i
  have hx_sq : ‖x‖ ^ 2 =
      (∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2)) +
        (∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hAx_sq : ‖espOp A c B d₀ x‖ ^ 2 =
      (∑ i : Fin j, (x.fst i).fst) ^ 2 +
        ((∑ i : Fin l, (x.snd i).fst) ^ 2 + ‖(espOp A c B d₀ x).snd.snd‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [espOp_fst, espOp_snd_fst]
  have hp_le : ∀ i : Fin j, ‖(x.fst i).snd‖ ^ 2 ≤ (x.fst i).fst ^ 2 :=
    fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hx.1 i) 2
  have hq_le : ∀ i : Fin l, ‖(x.snd i).snd‖ ^ 2 ≤ (x.snd i).fst ^ 2 :=
    fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hx.2 i) 2
  have h1 : ∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2) ≤
      2 * ∑ i : Fin j, (x.fst i).fst ^ 2 := by
    calc ∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2)
        ≤ ∑ i : Fin j, ((x.fst i).fst ^ 2 + (x.fst i).fst ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hp_le i]
      _ = 2 * ∑ i : Fin j, (x.fst i).fst ^ 2 := by
          simp [two_mul, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2) ≤
      2 * ∑ i : Fin l, (x.snd i).fst ^ 2 := by
    calc ∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2)
        ≤ ∑ i : Fin l, ((x.snd i).fst ^ 2 + (x.snd i).fst ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hq_le i]
      _ = 2 * ∑ i : Fin l, (x.snd i).fst ^ 2 := by
          simp [two_mul, Finset.sum_add_distrib]
  have h3 := sq_nonneg ‖(espOp A c B d₀ x).snd.snd‖
  linarith

private lemma sq_sum_fin_le_card_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, f i ^ 2 := by
  let u : PiLp 2 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
  let v : PiLp 2 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 2 f
  have hcs : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have huv : inner ℝ u v = ∑ i : Fin n, f i := by
    simp [u, v, PiLp.inner_apply]
  have hu_sq : ‖u‖ ^ 2 = (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin n, f i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v]
  have hsq : |inner ℝ u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, huv, mul_pow, hu_sq, hv_sq] at hsq
  exact hsq

/-- Under `IsNormalizedData`, the operator norm of `espOp A c B d₀` satisfies
`‖espOp A c B d₀‖ ≤ Real.sqrt (3 * (j + l))`. -/
theorem norm_espOp_le {d j l : ℕ}
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)}
    (hnorm : IsNormalizedData A c B d₀) :
    ‖espOp A c B d₀‖ ≤ Real.sqrt (3 * ((j : ℝ) + (l : ℝ))) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by positivity)]
  have hx_sq : ‖x‖ ^ 2 =
      (∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2)) +
        (∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hAx_sq : ‖espOp A c B d₀ x‖ ^ 2 =
      (∑ i : Fin j, (x.fst i).fst) ^ 2 +
        ((∑ i : Fin l, (x.snd i).fst) ^ 2 + ‖(espOp A c B d₀ x).snd.snd‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [espOp_fst, espOp_snd_fst]
  have hcs1 : (∑ i : Fin j, (x.fst i).fst) ^ 2 ≤ (j : ℝ) * ∑ i : Fin j, (x.fst i).fst ^ 2 :=
    sq_sum_fin_le_card_mul_sum_sq _
  have hcs2 : (∑ i : Fin l, (x.snd i).fst) ^ 2 ≤ (l : ℝ) * ∑ i : Fin l, (x.snd i).fst ^ 2 :=
    sq_sum_fin_le_card_mul_sum_sq _
  have h3_norm : ‖(espOp A c B d₀ x).snd.snd‖ ≤
      (∑ i : Fin j, (|(x.fst i).fst| + ‖(x.fst i).snd‖)) +
        (∑ i : Fin l, (|(x.snd i).fst| + ‖(x.snd i).snd‖)) := by
    rw [espOp_snd_snd]
    calc ‖(∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)) -
            (∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd))‖
        ≤ ‖∑ i : Fin j, ((x.fst i).fst • c i + A i (x.fst i).snd)‖ +
            ‖∑ i : Fin l, ((x.snd i).fst • d₀ i - B i (x.snd i).snd)‖ := norm_sub_le _ _
      _ ≤ (∑ i : Fin j, ‖(x.fst i).fst • c i + A i (x.fst i).snd‖) +
            (∑ i : Fin l, ‖(x.snd i).fst • d₀ i - B i (x.snd i).snd‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ i : Fin j, (|(x.fst i).fst| + ‖(x.fst i).snd‖)) +
            (∑ i : Fin l, (|(x.snd i).fst| + ‖(x.snd i).snd‖)) := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
          · calc ‖(x.fst i).fst • c i + A i (x.fst i).snd‖
                ≤ ‖(x.fst i).fst • c i‖ + ‖A i (x.fst i).snd‖ := norm_add_le _ _
              _ ≤ |(x.fst i).fst| * ‖c i‖ + ‖A i‖ * ‖(x.fst i).snd‖ := by
                  rw [norm_smul, Real.norm_eq_abs]; gcongr; exact (A i).le_opNorm _
              _ ≤ |(x.fst i).fst| * 1 + 1 * ‖(x.fst i).snd‖ := by
                  gcongr
                  · exact hnorm.1 i
                  · exact hnorm.2.1 i
              _ = |(x.fst i).fst| + ‖(x.fst i).snd‖ := by ring
          · calc ‖(x.snd i).fst • d₀ i - B i (x.snd i).snd‖
                ≤ ‖(x.snd i).fst • d₀ i‖ + ‖B i (x.snd i).snd‖ := norm_sub_le _ _
              _ ≤ |(x.snd i).fst| * ‖d₀ i‖ + ‖B i‖ * ‖(x.snd i).snd‖ := by
                  rw [norm_smul, Real.norm_eq_abs]; gcongr; exact (B i).le_opNorm _
              _ ≤ |(x.snd i).fst| * 1 + 1 * ‖(x.snd i).snd‖ := by
                  gcongr
                  · exact hnorm.2.2.1 i
                  · exact hnorm.2.2.2.1 i
              _ = |(x.snd i).fst| + ‖(x.snd i).snd‖ := by ring
  let f : Fin (j + l) → ℝ := Fin.addCases
    (fun i : Fin j ↦ |(x.fst i).fst| + ‖(x.fst i).snd‖)
    (fun i : Fin l ↦ |(x.snd i).fst| + ‖(x.snd i).snd‖)
  have hf_sum : ∑ k : Fin (j + l), f k =
      (∑ i : Fin j, (|(x.fst i).fst| + ‖(x.fst i).snd‖)) +
        (∑ i : Fin l, (|(x.snd i).fst| + ‖(x.snd i).snd‖)) := by
    simp [f, Fin.sum_univ_add]
  have hf_sq_sum : ∑ k : Fin (j + l), f k ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have hsplit : ∑ k : Fin (j + l), f k ^ 2 =
        (∑ i : Fin j, (|(x.fst i).fst| + ‖(x.fst i).snd‖) ^ 2) +
          (∑ i : Fin l, (|(x.snd i).fst| + ‖(x.snd i).snd‖) ^ 2) := by
      simp [f, Fin.sum_univ_add]
    have hterm1 : ∀ i : Fin j, (|(x.fst i).fst| + ‖(x.fst i).snd‖) ^ 2 ≤
        2 * ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2) := fun i ↦ by
      have hsq : (|(x.fst i).fst| - ‖(x.fst i).snd‖) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |(x.fst i).fst| ^ 2 = (x.fst i).fst ^ 2 := sq_abs _
      linarith
    have hterm2 : ∀ i : Fin l, (|(x.snd i).fst| + ‖(x.snd i).snd‖) ^ 2 ≤
        2 * ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2) := fun i ↦ by
      have hsq : (|(x.snd i).fst| - ‖(x.snd i).snd‖) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |(x.snd i).fst| ^ 2 = (x.snd i).fst ^ 2 := sq_abs _
      linarith
    rw [hsplit, hx_sq]
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm1 i
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm2 i
    simp only [← Finset.mul_sum] at hs1 hs2
    linarith
  have h3_sq : ‖(espOp A c B d₀ x).snd.snd‖ ^ 2 ≤
      (2 * ((j : ℝ) + (l : ℝ))) * ‖x‖ ^ 2 := by
    have hsq1 : ‖(espOp A c B d₀ x).snd.snd‖ ^ 2 ≤ (∑ k : Fin (j + l), f k) ^ 2 := by
      rw [hf_sum]; exact pow_le_pow_left₀ (norm_nonneg _) h3_norm 2
    have hcs := sq_sum_fin_le_card_mul_sum_sq f
    rw [Nat.cast_add] at hcs
    have hmul : ((j : ℝ) + (l : ℝ)) * ∑ k : Fin (j + l), f k ^ 2 ≤
        ((j : ℝ) + (l : ℝ)) * (2 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hf_sq_sum (by positivity)
    have hring : ((j : ℝ) + (l : ℝ)) * (2 * ‖x‖ ^ 2) = (2 * ((j : ℝ) + (l : ℝ))) * ‖x‖ ^ 2 := by
      ring
    linarith
  have h12_le : (∑ i : Fin j, (x.fst i).fst) ^ 2 + (∑ i : Fin l, (x.snd i).fst) ^ 2 ≤
      ((j : ℝ) + (l : ℝ)) * ‖x‖ ^ 2 := by
    have hsub1 : ∑ i : Fin j, (x.fst i).fst ^ 2 ≤
        ∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    have hsub2 : ∑ i : Fin l, (x.snd i).fst ^ 2 ≤
        ∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    have hj_le : (j : ℝ) ≤ (j : ℝ) + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have hl_le : (l : ℝ) ≤ (j : ℝ) + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1 : (∑ i : Fin j, (x.fst i).fst) ^ 2 ≤
        ((j : ℝ) + (l : ℝ)) * ∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2) :=
      hcs1.trans (mul_le_mul hj_le hsub1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have h2 : (∑ i : Fin l, (x.snd i).fst) ^ 2 ≤
        ((j : ℝ) + (l : ℝ)) * ∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2) :=
      hcs2.trans (mul_le_mul hl_le hsub2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hring12 : ((j : ℝ) + (l : ℝ)) *
        (∑ i : Fin j, ((x.fst i).fst ^ 2 + ‖(x.fst i).snd‖ ^ 2) +
          ∑ i : Fin l, ((x.snd i).fst ^ 2 + ‖(x.snd i).snd‖ ^ 2)) =
        ((j : ℝ) + (l : ℝ)) * ‖x‖ ^ 2 := by rw [← hx_sq]
    linarith
  have hring : ((j : ℝ) + (l : ℝ)) * ‖x‖ ^ 2 + (2 * ((j : ℝ) + (l : ℝ))) * ‖x‖ ^ 2 =
      3 * ((j : ℝ) + (l : ℝ)) * ‖x‖ ^ 2 := by ring
  rw [hAx_sq]
  linarith

/-- When `0 < j + l`, the operator norm `‖espOp A c B d₀‖` is at least `1`,
and in particular strictly positive. -/
theorem one_le_norm_espOp {d j l : ℕ} (hjl : 0 < j + l)
    {A : Fin j → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {c : Fin j → EuclideanSpace ℝ (Fin d)}
    {B : Fin l → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {d₀ : Fin l → EuclideanSpace ℝ (Fin d)} :
    1 ≤ ‖espOp A c B d₀‖ := by
  by_cases hj : 0 < j
  · let i₀ : Fin j := ⟨0, hj⟩
    let x : DualVar d j l := WithLp.toLp 2 (WithLp.toLp 2 (Pi.single i₀ (WithLp.toLp 2 (1, 0))), 0)
    have hx_norm : ‖x‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [x]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hAx_ge : 1 ≤ ‖espOp A c B d₀ x‖ := by
      have hfst : (espOp A c B d₀ x).fst = 1 := by
        simp only [x, espOp_fst]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      calc (1 : ℝ) = |(espOp A c B d₀ x).fst| := by rw [hfst, abs_one]
        _ ≤ ‖espOp A c B d₀ x‖ := by
            simpa using WithLp.norm_fst_le ℝ (espOp A c B d₀ x)
    calc (1 : ℝ) ≤ ‖espOp A c B d₀ x‖ := hAx_ge
      _ ≤ ‖espOp A c B d₀‖ * ‖x‖ := (espOp A c B d₀).le_opNorm x
      _ = ‖espOp A c B d₀‖ := by rw [hx_norm, mul_one]
  · have hl : 0 < l := by omega
    let i₀ : Fin l := ⟨0, hl⟩
    let x : DualVar d j l := WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single i₀ (WithLp.toLp 2 (1, 0))))
    have hx_norm : ‖x‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [x]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hAx_ge : 1 ≤ ‖espOp A c B d₀ x‖ := by
      have hsnd : (espOp A c B d₀ x).snd.fst = 1 := by
        simp only [x, espOp_snd_fst]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      calc (1 : ℝ) = |(espOp A c B d₀ x).snd.fst| := by rw [hsnd, abs_one]
        _ ≤ ‖(espOp A c B d₀ x).snd‖ := by
            simpa using WithLp.norm_fst_le ℝ (espOp A c B d₀ x).snd
        _ ≤ ‖espOp A c B d₀ x‖ := WithLp.norm_snd_le ℝ (espOp A c B d₀ x)
    calc (1 : ℝ) ≤ ‖espOp A c B d₀ x‖ := hAx_ge
      _ ≤ ‖espOp A c B d₀‖ * ‖x‖ := (espOp A c B d₀).le_opNorm x
      _ = ‖espOp A c B d₀‖ := by rw [hx_norm, mul_one]

end SOCPOperator

end Papers.arxiv_2610_33902
