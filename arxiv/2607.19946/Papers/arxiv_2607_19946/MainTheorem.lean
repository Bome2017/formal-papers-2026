module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Main Theorem: Upper Bound `χ_ed(ℝ^n) ≤ n χ(ℝ^n) + 1`

This module formalizes Theorem 1 (`\label{thm:main}`, `main.tex:147-245`) of Didin and Voronov
(2026), proving that if `ℝ^n` admits a proper unit-distance coloring with `k` colors, then its
everywhere-dense unit-distance chromatic number satisfies `χ_ed(ℝ^n) ≤ n * k + 1`:

1. **Auxiliary sphere-intersection sets (`sphereFamilyInter`, `sphereTupleInter`)**: given a
   dense algebraically independent set `X ⊂ ℝ^n` partitioned into `n` dense subsets
   `X_0, ..., X_{n-1}`, `sphereFamilyInter X` is the set `A^*` of points lying on `n` unit spheres
   centered in each `X_j`.
2. **Density of `A^*` (`dense_sphereFamilyInter`, `dense_sphereTupleInter`)**: proved constructively
   via Banach's fixed-point theorem (`ContractingWith.fixedPoint`) on a small ball around each
   target point `y ∈ ℝ^n` using perturbed standard basis sphere centers `y + e_j`.
3. **Unit-distance freeness of `A^*` (`unitDistFree_sphereTupleInter`)**: proved by a
   transcendence-degree counting argument showing that two unit-distance points in `A^*` force a
   drop in `trdeg_ℚ` below `(2n - a) n`, contradicting `IndexedCoordsAlgIndep`.
4. **Main theorem (`denseUnitChromaticNumber_le_mul_add_one`,
   `denseUnitChromaticNumber_le_nat_mul_chromaticNumber_add_one`)**: combines the `n * k` modified
   color classes `A'_{i, j}` with `A^*` via `denseUnitChromaticNumber_euclidean_le_of_dense_cover`.

## Main declarations

- `Papers.arxiv_2607_19946.shiftedLayer`, `Papers.arxiv_2607_19946.sphereFamilyInter`,
  `Papers.arxiv_2607_19946.sphereTupleInter`
- `Papers.arxiv_2607_19946.dense_sphereFamilyInter`,
  `Papers.arxiv_2607_19946.dense_sphereTupleInter_of_dense`,
  `Papers.arxiv_2607_19946.unitDistFree_sphereTupleInter`,
  `Papers.arxiv_2607_19946.unitDistFree_sphereFamilyInter`
- `Papers.arxiv_2607_19946.denseUnitChromaticNumber_le_mul_add_one_of_coloring`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_le_mul_add_one`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_le_nat_mul_chromaticNumber_add_one`

## Source correspondence

- `main.tex:147-154`: `denseUnitChromaticNumber_le_mul_add_one`,
  `denseUnitChromaticNumber_le_nat_mul_chromaticNumber_add_one`.
- `main.tex:176-210`: `shiftedLayer`, `sphereFamilyInter`, `dense_sphereFamilyInter`.
- `main.tex:212-245`: `unitDistFree_sphereTupleInter`, cover construction, and partition refinement.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Shifted Color Classes and Sphere-Intersection Sets -/

section Definitions

/-- Modified color class `A' = Y ∪ (A \ ⋃_{x ∈ Y} S_1(x))` obtained by inserting a dense
unit-distance-free set `Y` and removing all points at unit distance from `Y` out of `A`. -/
def shiftedLayer {E : Type*} [MetricSpace E] (A Y : Set E) : Set E :=
  Y ∪ (A \ ⋃ x ∈ Y, unitSphereAt x)

/-- Definitional expansion of `shiftedLayer`. -/
theorem shiftedLayer_def {E : Type*} [MetricSpace E] (A Y : Set E) :
    shiftedLayer A Y = Y ∪ (A \ ⋃ x ∈ Y, unitSphereAt x) := rfl

/-- Membership characterization for `shiftedLayer`. -/
@[simp, grind =]
theorem mem_shiftedLayer_iff {E : Type*} [MetricSpace E] {A Y : Set E} {z : E} :
    z ∈ shiftedLayer A Y ↔ z ∈ Y ∨ (z ∈ A ∧ ∀ x ∈ Y, Dist.dist z x ≠ 1) := by
  simp only [shiftedLayer_def, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion,
    mem_unitSphereAt_iff, not_exists]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  constructor
  · intro h x hx hd
    exact h x hx (by rwa [_root_.dist_comm])
  · intro h x hx hd
    exact h x hx (by rwa [_root_.dist_comm])

/-- If `Y ⊆ E` is dense in `E`, then `shiftedLayer A Y` is dense in `E`. -/
theorem dense_shiftedLayer {E : Type*} [MetricSpace E] (A : Set E) {Y : Set E}
    (hY : Dense Y) : Dense (shiftedLayer A Y) :=
  hY.mono Set.subset_union_left

/-- If `A` and `Y` are both unit-distance-free in `E`, then `shiftedLayer A Y` is
unit-distance-free in `E`. -/
theorem unitDistFree_shiftedLayer {E : Type*} [MetricSpace E] {A Y : Set E}
    (hA : ∀ ⦃x y : E⦄, x ∈ A → y ∈ A → Dist.dist x y ≠ 1)
    (hY : ∀ ⦃x y : E⦄, x ∈ Y → y ∈ Y → Dist.dist x y ≠ 1)
    {u v : E} (hu : u ∈ shiftedLayer A Y) (hv : v ∈ shiftedLayer A Y) :
    Dist.dist u v ≠ 1 := by
  rw [mem_shiftedLayer_iff] at hu hv
  rcases hu with huY | ⟨huA, huN⟩ <;> rcases hv with hvY | ⟨hvA, hvN⟩
  · exact hY huY hvY
  · intro hd
    exact hvN u huY (by rwa [_root_.dist_comm])
  · exact huN v hvY
  · exact hA huA hvA

/-- The set `A^*` of points lying simultaneously on `n` unit spheres, one centered in each set of
a family `X : Fin n → Set (EuclideanSpace ℝ (Fin n))`. -/
def sphereFamilyInter {n : ℕ} (X : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ∃ x ∈ X j, y ∈ unitSphereAt x}

/-- Definitional expansion of `sphereFamilyInter`. -/
theorem sphereFamilyInter_def {n : ℕ} (X : Fin n → Set (EuclideanSpace ℝ (Fin n))) :
    sphereFamilyInter X =
      {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ∃ x ∈ X j, y ∈ unitSphereAt x} := rfl

/-- Membership characterization for `sphereFamilyInter`. -/
@[simp, grind =]
theorem mem_sphereFamilyInter_iff {n : ℕ} {X : Fin n → Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ sphereFamilyInter X ↔ ∀ j : Fin n, ∃ x ∈ X j, Dist.dist x y = 1 := Iff.rfl

/-- The set of points lying on `n` unit spheres with pairwise distinct centers in `X₀`. -/
def sphereTupleInter {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y : EuclideanSpace ℝ (Fin n) |
    ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧ ∀ j : Fin n, y ∈ unitSphereAt (x j)}

/-- Definitional expansion of `sphereTupleInter`. -/
theorem sphereTupleInter_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    sphereTupleInter X₀ =
      {y : EuclideanSpace ℝ (Fin n) |
        ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
          Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧ ∀ j : Fin n, y ∈ unitSphereAt (x j)} :=
  rfl

/-- Membership characterization for `sphereTupleInter`. -/
@[simp, grind =]
theorem mem_sphereTupleInter_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ sphereTupleInter X₀ ↔
      ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
        Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧ ∀ j : Fin n, Dist.dist (x j) y = 1 :=
  Iff.rfl

/-- When `X : Fin n → Set (EuclideanSpace ℝ (Fin n))` consists of pairwise disjoint subsets of
`X₀`, `sphereFamilyInter X ⊆ sphereTupleInter X₀`. -/
theorem sphereFamilyInter_subset_sphereTupleInter {n : ℕ}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {X : Fin n → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ j : Fin n, X j ⊆ X₀)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (X i) (X j))) :
    sphereFamilyInter X ⊆ sphereTupleInter X₀ := by
  intro y hy
  rw [mem_sphereFamilyInter_iff] at hy
  choose x hx_mem hx_dist using hy
  refine ⟨x, ?_, fun j ↦ hsub j (hx_mem j), hx_dist⟩
  intro i j hij
  by_contra hne
  exact (hdisj hne).notMem_of_mem_left (hx_mem i) (hij ▸ hx_mem j)

end Definitions

/-! ### 2. Density of `A^*` via Contraction Mapping -/

section DensityOfSphereInter

private lemma norm_sq_sub_basis_eq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ‖u - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = ‖u‖ ^ 2 - 2 * u j + 1 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  have hinner : ⟪u, e⟫_ℝ = u j := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [norm_sub_sq_real, he_norm, hinner]
  ring

private lemma sphere_inter_near_point {n : ℕ} (hn : 0 < n)
    {X : Fin n → Set (EuclideanSpace ℝ (Fin n))} (hXd : ∀ j : Fin n, Dense (X j))
    (y : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.ball y ε, w ∈ sphereFamilyInter X := by
  let r : ℝ := min (ε / 2) (1 / (8 * (n : ℝ)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_bound : 8 * (n : ℝ) * r ≤ 1 := by
    have h1 : r ≤ 1 / (8 * (n : ℝ)) := min_le_right _ _
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 8 * (n : ℝ))).mp h1
  let δ : ℝ := r / (8 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ r / 8 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [δ]
    gcongr
    linarith
  have hx_exists : ∀ j : Fin n,
      ∃ x ∈ X j, x ∈ Metric.ball (y + EuclideanSpace.single j (1 : ℝ)) δ := fun j ↦ by
    obtain ⟨x, hx_b, hx_m⟩ :=
      (hXd j).inter_open_nonempty _ Metric.isOpen_ball ⟨_, Metric.mem_ball_self hδ_pos⟩
    exact ⟨x, hx_m, hx_b⟩
  choose x hx_mem hx_ball using hx_exists
  let Δ : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ x j - (y + EuclideanSpace.single j (1 : ℝ))
  have hΔ_lt : ∀ j : Fin n, ‖Δ j‖ < δ := fun j ↦ by
    simpa [Δ, Metric.mem_ball, dist_eq_norm] using hx_ball j
  have hΔ_le : ∀ j : Fin n, ‖Δ j‖ ≤ δ := fun j ↦ (hΔ_lt j).le
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 (fun j : Fin n ↦ ‖u - Δ j‖ ^ 2 / 2 + Δ j j)
  have hG_maps : Set.MapsTo G B B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hcoord : ∀ j : Fin n, |G u j| ≤ r / (2 * (n : ℝ)) := by
      intro j
      have hud : ‖u - Δ j‖ ≤ r + δ := (norm_sub_le u (Δ j)).trans (add_le_add hu (hΔ_le j))
      have hud_nn : 0 ≤ ‖u - Δ j‖ := norm_nonneg _
      have hsq : ‖u - Δ j‖ ^ 2 ≤ (r + δ) ^ 2 := by nlinarith
      have hj_abs : |Δ j j| ≤ δ := (PiLp.norm_apply_le (Δ j) j).trans (hΔ_le j)
      have hrδ_le : r + δ ≤ 1 / (4 * (n : ℝ)) := by
        have h1 : 8 * (n : ℝ) * r ≤ 1 := hr_bound
        have h2 : r + δ ≤ 2 * r := by linarith
        have h3 : 2 * r ≤ 1 / (4 * (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
          linarith
        linarith
      have hsq_half : ‖u - Δ j‖ ^ 2 / 2 ≤ r / (4 * (n : ℝ)) := by
        have hsq2 : (r + δ) ^ 2 ≤ (2 * r) * (1 / (4 * (n : ℝ))) := by
          have h2r : r + δ ≤ 2 * r := by linarith
          have hnn : 0 ≤ r + δ := by positivity
          exact le_trans (by rw [sq]; exact mul_le_mul h2r hrδ_le hnn (by positivity)) le_rfl
        have hmul : (2 * r) * (1 / (4 * (n : ℝ))) / 2 = r / (4 * (n : ℝ)) := by ring
        linarith
      have htri : |G u j| ≤ ‖u - Δ j‖ ^ 2 / 2 + |Δ j j| := by
        change |‖u - Δ j‖ ^ 2 / 2 + Δ j j| ≤ _
        calc |‖u - Δ j‖ ^ 2 / 2 + Δ j j| ≤ |‖u - Δ j‖ ^ 2 / 2| + |Δ j j| := abs_add_le _ _
          _ = ‖u - Δ j‖ ^ 2 / 2 + |Δ j j| := by rw [abs_of_nonneg (by positivity)]
      have hsum : r / (4 * (n : ℝ)) + δ ≤ r / (2 * (n : ℝ)) := by
        have : δ = r / (8 * (n : ℝ)) := rfl
        rw [this]
        have heq : r / (4 * (n : ℝ)) + r / (8 * (n : ℝ)) = 3 * r / (8 * (n : ℝ)) := by ring
        have hle : 3 * r / (8 * (n : ℝ)) ≤ 4 * r / (8 * (n : ℝ)) := by gcongr; linarith
        have heq2 : 4 * r / (8 * (n : ℝ)) = r / (2 * (n : ℝ)) := by ring
        linarith
      linarith
    have hnorm_sq : ‖G u‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin n, ‖G u j‖ ^ 2
          ≤ ∑ _j : Fin n, (r / (2 * (n : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_le_sq, abs_abs,
              abs_of_nonneg (div_nonneg hr_pos.le (by positivity))]
            exact hcoord j
        _ = (n : ℝ) * (r / (2 * (n : ℝ))) ^ 2 := by simp
        _ = r ^ 2 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
        _ ≤ r ^ 2 := by
            have h4n : (1 : ℝ) ≤ 4 * (n : ℝ) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            exact div_le_self (by positivity) h4n
    calc ‖G u‖ = √(‖G u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (G u))).symm
      _ ≤ r := Real.sqrt_le_iff.mpr ⟨hr_pos.le, hnorm_sq⟩
  have hG_lip : LipschitzOnWith (1 / 2 : NNReal) G B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm]
    have hcoord : ∀ j : Fin n, |G u j - G v j| ≤ (r + δ) * ‖u - v‖ := fun j ↦ by
      change |(‖u - Δ j‖ ^ 2 / 2 + Δ j j) - (‖v - Δ j‖ ^ 2 / 2 + Δ j j)| ≤ _
      have hdiff :
          (‖u - Δ j‖ ^ 2 / 2 + Δ j j) - (‖v - Δ j‖ ^ 2 / 2 + Δ j j) =
            ⟪(u - Δ j) - (v - Δ j), (u - Δ j) + (v - Δ j)⟫_ℝ / 2 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm (v - Δ j) (u - Δ j)]
        ring
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : (u - Δ j) - (v - Δ j) = u - v := by abel
      rw [hsub]
      have hcs : |⟪u - v, (u - Δ j) + (v - Δ j)⟫_ℝ| ≤ ‖u - v‖ * ‖(u - Δ j) + (v - Δ j)‖ :=
        abs_real_inner_le_norm _ _
      have hsum_norm : ‖(u - Δ j) + (v - Δ j)‖ ≤ 2 * (r + δ) := by
        calc ‖(u - Δ j) + (v - Δ j)‖ ≤ ‖u - Δ j‖ + ‖v - Δ j‖ := norm_add_le _ _
          _ ≤ (‖u‖ + ‖Δ j‖) + (‖v‖ + ‖Δ j‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
          _ ≤ (r + δ) + (r + δ) := add_le_add (add_le_add hu (hΔ_le j)) (add_le_add hv (hΔ_le j))
          _ = 2 * (r + δ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg (u - v))
      linarith
    have hcoeff : r + δ ≤ 1 / (2 * (n : ℝ)) := by
      have : r + δ ≤ 2 * r := by linarith
      have : 2 * r ≤ 1 / (4 * (n : ℝ)) := by
        have := hr_bound
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
        linarith
      have : (1 : ℝ) / (4 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by gcongr; norm_num
      linarith
    have hsq : ‖G u - G v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖u - v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin n, ‖(G u - G v) j‖ ^ 2
          = ∑ j : Fin n, |G u j - G v j| ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin n, ((r + δ) * ‖u - v‖) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        _ = (n : ℝ) * (r + δ) ^ 2 * ‖u - v‖ ^ 2 := by simp [mul_pow]; ring
        _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) ^ 2 * ‖u - v‖ ^ 2 := by
            gcongr
        _ = (1 / (4 * (n : ℝ))) * ‖u - v‖ ^ 2 := by field_simp [hn_pos.ne']; ring
        _ ≤ (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            gcongr
            linarith
        _ = ((1 / 2 : ℝ) * ‖u - v‖) ^ 2 := by ring
    calc ‖G u - G v‖ = √(‖G u - G v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  -- Restrict G to B and apply ContractingWith.fixedPoint
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace ↥B := hB_closed.completeSpace_coe
  have : Nonempty ↥B := ⟨⟨0, Metric.mem_closedBall_self hr_pos.le⟩⟩
  let Gsub : ↥B → ↥B := fun u ↦ ⟨G u.1, hG_maps u.2⟩
  have hGsub_contract : ContractingWith (1 / 2 : NNReal) Gsub := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    exact (lipschitzOnWith_iff_dist_le_mul.mp hG_lip) u.1 u.2 v.1 v.2
  let uStar : ↥B := hGsub_contract.fixedPoint Gsub
  have huStar_fix : G uStar.1 = uStar.1 :=
    congrArg Subtype.val hGsub_contract.fixedPoint_isFixedPt
  have huStar_norm : ‖uStar.1‖ ≤ r := by
    simpa [B, dist_zero_right] using Metric.mem_closedBall.mp uStar.2
  refine ⟨y + uStar.1, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt huStar_norm hr_lt_eps
  · rw [mem_sphereFamilyInter_iff]
    intro j
    refine ⟨x j, hx_mem j, ?_⟩
    rw [_root_.dist_comm, dist_eq_norm]
    have hsub_eq : y + uStar.1 - x j = (uStar.1 - Δ j) - EuclideanSpace.single j (1 : ℝ) := by
      dsimp only [Δ]
      abel
    have hnorm_sq : ‖y + uStar.1 - x j‖ ^ 2 = 1 := by
      rw [hsub_eq, norm_sq_sub_basis_eq]
      have hj_eq : uStar.1 j = ‖uStar.1 - Δ j‖ ^ 2 / 2 + Δ j j := by
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) huStar_fix
        simpa [G] using hc.symm
      rw [PiLp.sub_apply]
      linarith
    have hnn : 0 ≤ ‖y + uStar.1 - x j‖ := norm_nonneg _
    nlinarith

/-- If `0 < n` and every `X j` (`j : Fin n`) is dense in `EuclideanSpace ℝ (Fin n)`, then
`sphereFamilyInter X` (`A^*`) is everywhere dense in `EuclideanSpace ℝ (Fin n)`. -/
theorem dense_sphereFamilyInter {n : ℕ} (hn : 0 < n)
    {X : Fin n → Set (EuclideanSpace ℝ (Fin n))} (hXd : ∀ j : Fin n, Dense (X j)) :
    Dense (sphereFamilyInter X) := by
  refine dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo y hyU
  obtain ⟨w, hw_ball, hw_mem⟩ := sphere_inter_near_point hn hXd y hε
  exact ⟨w, hball hw_ball, hw_mem⟩

/-- If `0 < n` and `X₀ ⊆ EuclideanSpace ℝ (Fin n)` is dense, then `sphereTupleInter X₀` is
everywhere dense in `EuclideanSpace ℝ (Fin n)` (via partitioning `X₀` into `n` disjoint dense
sets). -/
theorem dense_sphereTupleInter_of_dense {n : ℕ} (hn : 0 < n)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hXd : Dense X₀) :
    Dense (sphereTupleInter X₀) := by
  obtain ⟨X, hXsub, hXdense, hXdisj⟩ :=
    exists_partition_dense_subsets (fun _ hUo hUne ↦ isOpen_infinite_euclidean hn hUo hUne)
      hXd hn
  exact (dense_sphereFamilyInter hn hXdense).mono
    (sphereFamilyInter_subset_sphereTupleInter hXsub hXdisj)

end DensityOfSphereInter

/-! ### 3. Unit-Distance Freeness of `A^*` via Transcendence Degree -/

section UnitDistFreeSphereInter

private lemma isAlgebraic_coord_of_dist_one {n : ℕ}
    (T : Finset ℝ) (y p : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n)
    (hy : ∀ i : Fin n, y i ∈ T) (hp : ∀ i : Fin n, i ≠ i₀ → p i ∈ T)
    (hd : Dist.dist p y = 1) :
    IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₀) := by
  let K := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hyK : ∀ i : Fin n, y i ∈ K := fun i ↦ IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy i)
  have hpK : ∀ i : Fin n, i ≠ i₀ → p i ∈ K := fun i hi ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hp i hi)
  have hsq : ∑ i : Fin n, (p i - y i) ^ 2 = 1 := by
    have hnsq : ‖p - y‖ ^ 2 = 1 := by
      rw [← dist_eq_norm, hd, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq
  let s : ℝ := ∑ i ∈ Finset.univ.erase i₀, (p i - y i) ^ 2
  have hsK : s ∈ K := by
    refine K.sum_mem fun i hi ↦ K.pow_mem (K.sub_mem (hpK i (Finset.ne_of_mem_erase hi))
      (hyK i)) 2
  have heq : (p i₀ - y i₀) ^ 2 + s = 1 := by
    have := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (p i - y i) ^ 2)
      (Finset.mem_univ i₀)
    linarith
  let y₀ : K := ⟨y i₀, hyK i₀⟩
  let sK : K := ⟨s, hsK⟩
  let f : Polynomial K := (Polynomial.X - Polynomial.C y₀) ^ 2 + Polynomial.C sK - 1
  refine ⟨f, ?_, ?_⟩
  · have hdeg : ((Polynomial.X - Polynomial.C y₀) ^ 2).natDegree = 2 := by
      simp
    have hdeg_rem : (Polynomial.C sK - (1 : Polynomial K)).natDegree = 0 := by
      rw [← map_one Polynomial.C, ← map_sub, Polynomial.natDegree_C]
    have hne : f.natDegree = 2 := by
      dsimp only [f]
      rw [add_sub_assoc]
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [hdeg, hdeg_rem]; decide)).trans hdeg
    intro hf0
    rw [hf0, Polynomial.natDegree_zero] at hne
    exact absurd hne (by decide)
  · simp only [f, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    change (p i₀ - y i₀) ^ 2 + s - 1 = 0
    linarith

private lemma isAlgebraic_two_coords_of_two_dist_one {n : ℕ}
    (T : Finset ℝ) (y₁ y₂ p : EuclideanSpace ℝ (Fin n)) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (hdiff : y₁ i₁ ≠ y₂ i₁)
    (hy₁ : ∀ i : Fin n, y₁ i ∈ T) (hy₂ : ∀ i : Fin n, y₂ i ∈ T)
    (hp : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → p i ∈ T)
    (hd₁ : Dist.dist p y₁ = 1) (hd₂ : Dist.dist p y₂ = 1) :
    IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₀) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) (p i₁) := by
  let K := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hy₁K : ∀ i : Fin n, y₁ i ∈ K := fun i ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy₁ i)
  have hy₂K : ∀ i : Fin n, y₂ i ∈ K := fun i ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hy₂ i)
  have hpK : ∀ i : Fin n, i ≠ i₀ → i ≠ i₁ → p i ∈ K := fun i h0 h1 ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ) (hp i h0 h1)
  have hsq₁ : ∑ i : Fin n, (p i - y₁ i) ^ 2 = 1 := by
    have : ‖p - y₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd₁, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hsq₂ : ∑ i : Fin n, (p i - y₂ i) ^ 2 = 1 := by
    have : ‖p - y₂‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd₂, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  let S_rest : Finset (Fin n) := Finset.univ \ {i₀, i₁}
  have hpart : ∀ g : Fin n → ℝ,
      ∑ i : Fin n, g i = g i₀ + g i₁ + ∑ i ∈ S_rest, g i := fun g ↦ by
    have hmem0 : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
    have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    have hS : S_rest = (Finset.univ.erase i₀).erase i₁ := by
      ext i
      simp [S_rest, Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [← Finset.add_sum_erase _ g hmem0, ← Finset.add_sum_erase _ g hmem1, hS]
    ring
  have h1 := hpart (fun i ↦ (p i - y₁ i) ^ 2)
  have h2 := hpart (fun i ↦ (p i - y₂ i) ^ 2)
  rw [hsq₁] at h1
  rw [hsq₂] at h2
  let α : ℝ := -(y₂ i₀ - y₁ i₀) / (y₂ i₁ - y₁ i₁)
  let cRest : ℝ := ∑ i ∈ S_rest, ((p i - y₂ i) ^ 2 - (p i - y₁ i) ^ 2)
  let β : ℝ := (y₂ i₀ ^ 2 - y₁ i₀ ^ 2 + y₂ i₁ ^ 2 - y₁ i₁ ^ 2 + cRest) /
      (2 * (y₂ i₁ - y₁ i₁))
  have hden_ne : y₂ i₁ - y₁ i₁ ≠ 0 := sub_ne_zero.mpr hdiff.symm
  have hp₁_eq : p i₁ = α * p i₀ + β := by
    have hlin : (p i₀ - y₂ i₀) ^ 2 - (p i₀ - y₁ i₀) ^ 2 +
        ((p i₁ - y₂ i₁) ^ 2 - (p i₁ - y₁ i₁) ^ 2) + cRest = 0 := by
      have hc : cRest = (∑ i ∈ S_rest, (p i - y₂ i) ^ 2) - (∑ i ∈ S_rest, (p i - y₁ i) ^ 2) := by
        dsimp only [cRest]
        rw [Finset.sum_sub_distrib]
      linarith
    have hlin2 : (2 * (y₂ i₁ - y₁ i₁)) * p i₁ + 2 * (y₂ i₀ - y₁ i₀) * p i₀ -
        (y₂ i₀ ^ 2 - y₁ i₀ ^ 2 + y₂ i₁ ^ 2 - y₁ i₁ ^ 2 + cRest) = 0 := by
      linear_combination -hlin
    dsimp only [α, β]
    field_simp [hden_ne]
    linarith
  have hαK : α ∈ K := K.div_mem (K.neg_mem (K.sub_mem (hy₂K i₀) (hy₁K i₀)))
    (K.sub_mem (hy₂K i₁) (hy₁K i₁))
  have hcRestK : cRest ∈ K := by
    refine K.sum_mem fun i hi ↦ ?_
    have hi' : i ≠ i₀ ∧ i ≠ i₁ := by simpa [S_rest] using hi
    exact K.sub_mem (K.pow_mem (K.sub_mem (hpK i hi'.1 hi'.2) (hy₂K i)) 2)
      (K.pow_mem (K.sub_mem (hpK i hi'.1 hi'.2) (hy₁K i)) 2)
  have hβK : β ∈ K := by
    refine K.div_mem ?_ (K.mul_mem (K.natCast_mem 2) (K.sub_mem (hy₂K i₁) (hy₁K i₁)))
    exact K.add_mem (K.sub_mem (K.add_mem (K.sub_mem (K.pow_mem (hy₂K i₀) 2)
      (K.pow_mem (hy₁K i₀) 2)) (K.pow_mem (hy₂K i₁) 2)) (K.pow_mem (hy₁K i₁) 2)) hcRestK
  let r₁ : ℝ := ∑ i ∈ S_rest, (p i - y₁ i) ^ 2
  have hr₁K : r₁ ∈ K := by
    refine K.sum_mem fun i hi ↦ ?_
    have hi' : i ≠ i₀ ∧ i ≠ i₁ := by simpa [S_rest] using hi
    exact K.pow_mem (K.sub_mem (hpK i hi'.1 hi'.2) (hy₁K i)) 2
  let αK : K := ⟨α, hαK⟩
  let βK : K := ⟨β, hβK⟩
  let y₁₀K : K := ⟨y₁ i₀, hy₁K i₀⟩
  let y₁₁K : K := ⟨y₁ i₁, hy₁K i₁⟩
  let r₁K : K := ⟨r₁, hr₁K⟩
  let f : Polynomial K :=
    (Polynomial.X - Polynomial.C y₁₀K) ^ 2 +
      (Polynomial.C αK * Polynomial.X + Polynomial.C (βK - y₁₁K)) ^ 2 +
      Polynomial.C (r₁K - 1)
  have hf_root : Polynomial.aeval (p i₀) f = 0 := by
    simp only [f, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change (p i₀ - y₁ i₀) ^ 2 + (α * p i₀ + (β - y₁ i₁)) ^ 2 + (r₁ - 1) = 0
    have hrep : α * p i₀ + (β - y₁ i₁) = p i₁ - y₁ i₁ := by linarith [hp₁_eq]
    rw [hrep]
    linarith
  have hf_coeff2 : f.coeff 2 = 1 + αK ^ 2 := by
    have hf_eq : f = Polynomial.C (1 + αK ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (-(2 * y₁₀K) + 2 * αK * (βK - y₁₁K)) * Polynomial.X +
        Polynomial.C (y₁₀K ^ 2 + (βK - y₁₁K) ^ 2 + (r₁K - 1)) := by
      dsimp only [f]
      simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one, map_pow]
      ring
    rw [hf_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left rfl, Polynomial.coeff_C_mul_X, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      Polynomial.coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), add_zero, add_zero]
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h2 : f.coeff 2 = 0 := by rw [hf0, Polynomial.coeff_zero]
    rw [hf_coeff2] at h2
    have hreal : (1 : ℝ) + α ^ 2 = 0 := congrArg Subtype.val h2
    nlinarith [sq_nonneg α]
  have halg0 : IsAlgebraic K (p i₀) := ⟨f, hf_ne, hf_root⟩
  refine ⟨halg0, ?_⟩
  rw [hp₁_eq]
  have hα_alg : IsAlgebraic K α := (isIntegral_algebraMap (R := K) (x := αK)).isAlgebraic
  have hβ_alg : IsAlgebraic K β := (isIntegral_algebraMap (R := K) (x := βK)).isAlgebraic
  exact (hα_alg.mul halg0).add hβ_alg

private lemma trdeg_adjoin_two_step (T S₁ S₂ : Finset ℝ)
    (hS₁ : ∀ x ∈ S₁, IsAlgebraic (IntermediateField.adjoin ℚ (T : Set ℝ)) x)
    (hS₂ : ∀ x ∈ S₂, IsAlgebraic (IntermediateField.adjoin ℚ ((T ∪ S₁ : Finset ℝ) : Set ℝ)) x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((T ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)) ≤
      (T.card : Cardinal) := by
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  let K₁ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ((T ∪ S₁ : Finset ℝ) : Set ℝ)
  let K₂ : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ ((T ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)
  have hK₁_eq : K₁ = (IntermediateField.adjoin K₀ (S₁ : Set ℝ)).restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
    simp [K₁, Finset.coe_union]
  have hK₂_eq : K₂ = (IntermediateField.adjoin K₁ (S₂ : Set ℝ)).restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
    simp only [K₂, Finset.coe_union, ← Set.union_assoc]
  have halg₁ : Algebra.IsAlgebraic K₀ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) :=
    IntermediateField.isAlgebraic_adjoin fun x hx ↦
      isAlgebraic_iff_isIntegral.mp (hS₁ x (Finset.mem_coe.mp hx))
  have halg₂ : Algebra.IsAlgebraic K₁ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) :=
    IntermediateField.isAlgebraic_adjoin fun x hx ↦
      isAlgebraic_iff_isIntegral.mp (hS₂ x (Finset.mem_coe.mp hx))
  have htr₁ : Algebra.trdeg ℚ K₁ = Algebra.trdeg ℚ K₀ := by
    have h0 : Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) = 0 :=
      trdeg_eq_zero
    have hadd := trdeg_add_eq ℚ K₀ (A := IntermediateField.adjoin K₀ (S₁ : Set ℝ))
    have htrK₁ : Algebra.trdeg ℚ K₁ =
        Algebra.trdeg ℚ (IntermediateField.adjoin K₀ (S₁ : Set ℝ)) := by
      rw [hK₁_eq]; rfl
    rw [htrK₁, ← hadd, h0, add_zero]
  have htr₂ : Algebra.trdeg ℚ K₂ = Algebra.trdeg ℚ K₁ := by
    have h0 : Algebra.trdeg K₁ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) = 0 :=
      trdeg_eq_zero
    have hadd := trdeg_add_eq ℚ K₁ (A := IntermediateField.adjoin K₁ (S₂ : Set ℝ))
    have htrK₂ : Algebra.trdeg ℚ K₂ =
        Algebra.trdeg ℚ (IntermediateField.adjoin K₁ (S₂ : Set ℝ)) := by
      rw [hK₂_eq]; rfl
    rw [htrK₂, ← hadd, h0, add_zero]
  rw [htr₂, htr₁]
  have hK₀_eq : K₀ = IntermediateField.adjoin ℚ ((T ∪ (∅ : Finset ℝ) : Finset ℝ) : Set ℝ) := by
    simp [K₀]
  rw [hK₀_eq]
  exact trdeg_intermediateField_adjoin_union_le T ∅ (fun x hx ↦ absurd hx (Finset.notMem_empty x))

private lemma unitDistFree_sphereTupleInter_one {X₀ : Set (EuclideanSpace ℝ (Fin 1))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : EuclideanSpace ℝ (Fin 1)⦄,
      y₁ ∈ sphereTupleInter X₀ → y₂ ∈ sphereTupleInter X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  intro y₁ y₂ hy₁ hy₂ hd
  rw [mem_sphereTupleInter_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, _, hx₁mem, hx₁d⟩
  rcases hy₂ with ⟨x₂, _, hx₂mem, hx₂d⟩
  have hd1 : |x₁ 0 0 - y₁ 0| = 1 := by
    have h := hx₁d 0
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one] at h
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using h
  have hd2 : |x₂ 0 0 - y₂ 0| = 1 := by
    have h := hx₂d 0
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one] at h
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using h
  have hd12 : |y₁ 0 - y₂ 0| = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one] at hd
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hd
  have hq : ∃ c : ℚ, c ≠ 0 ∧ x₁ 0 0 - x₂ 0 0 = (c : ℝ) := by
    rw [abs_eq (by positivity)] at hd1 hd2 hd12
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd12 with h12 | h12
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
    · exact ⟨3, by norm_num, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-3, by norm_num, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  obtain ⟨c, hc0, hceq⟩ := hq
  have hx₁' : WithLp.ofLp (x₁ 0) ∈ WithLp.ofLp '' X₀ := ⟨x₁ 0, hx₁mem 0, rfl⟩
  have hx₂' : WithLp.ofLp (x₂ 0) ∈ WithLp.ofLp '' X₀ := ⟨x₂ 0, hx₂mem 0, rfl⟩
  let a₁ : (WithLp.ofLp '' X₀) × Fin 1 := (⟨WithLp.ofLp (x₁ 0), hx₁'⟩, (0 : Fin 1))
  let a₂ : (WithLp.ofLp '' X₀) × Fin 1 := (⟨WithLp.ofLp (x₂ 0), hx₂'⟩, (0 : Fin 1))
  let p : MvPolynomial ((WithLp.ofLp '' X₀) × Fin 1) ℚ :=
    MvPolynomial.X a₁ - MvPolynomial.X a₂ - MvPolynomial.C c
  have hp0 : MvPolynomial.aeval
      (fun q : (WithLp.ofLp '' X₀) × Fin 1 ↦ (q.1 : Fin 1 → ℝ) q.2) p = 0 := by
    simp [p, a₁, a₂, hceq]
  have hp_eq := algebraicIndependent_iff.mp hXi p hp0
  have hev : MvPolynomial.eval 0 p = 0 := by rw [hp_eq, map_zero]
  simp only [p, map_sub, MvPolynomial.eval_X, Pi.zero_apply, sub_zero, MvPolynomial.eval_C,
    zero_sub, neg_eq_zero] at hev
  exact hc0 hev

private lemma unitDistFree_sphereTupleInter_ge_two {n : ℕ} (hn2 : 2 ≤ n)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : EuclideanSpace ℝ (Fin n)⦄,
      y₁ ∈ sphereTupleInter X₀ → y₂ ∈ sphereTupleInter X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  classical
  intro y₁ y₂ hy₁ hy₂ hd12
  rw [mem_sphereTupleInter_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, hx₁inj, hx₁mem, hx₁d⟩
  rcases hy₂ with ⟨x₂, hx₂inj, hx₂mem, hx₂d⟩
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by simp [h] at hd12
  have hex_i1 : ∃ i₁ : Fin n, y₁ i₁ ≠ y₂ i₁ := by
    by_contra h
    push Not at h
    exact hy_ne (PiLp.ext h)
  obtain ⟨i₁, hi₁_diff⟩ := hex_i1
  have herase_ne : (Finset.univ.erase i₁ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
    omega
  obtain ⟨i₀, hi₀_mem⟩ := herase_ne
  have hne : i₀ ≠ i₁ := Finset.ne_of_mem_erase hi₀_mem
  let P₁ : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image x₁
  let P₂ : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image x₂
  let A : Finset (EuclideanSpace ℝ (Fin n)) := P₁ ∩ P₂
  let P : Finset (EuclideanSpace ℝ (Fin n)) := P₁ ∪ P₂
  let B : Finset (EuclideanSpace ℝ (Fin n)) := P \ A
  have hP₁_card : P₁.card = n := by
    rw [Finset.card_image_of_injective _ hx₁inj, Finset.card_fin]
  have hP₂_card : P₂.card = n := by
    rw [Finset.card_image_of_injective _ hx₂inj, Finset.card_fin]
  have hPA : A ⊆ P := Finset.inter_subset_left.trans Finset.subset_union_left
  have hP_card : P.card + A.card = 2 * n := by
    have h := Finset.card_union_add_card_inter P₁ P₂
    rw [hP₁_card, hP₂_card] at h
    exact by dsimp only [P, A]; omega
  have hB_card : B.card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hPA
  have hlin_card : 2 * A.card + B.card = 2 * n := by omega
  let T_y : Finset ℝ := (Finset.univ.image y₁) ∪ ((Finset.univ.erase i₀).image y₂)
  let T_A : Finset ℝ := A.biUnion fun p ↦ ((Finset.univ.erase i₀).erase i₁).image p
  let T_B : Finset ℝ := B.biUnion fun p ↦ (Finset.univ.erase i₀).image p
  let T_base : Finset ℝ := T_y ∪ (T_A ∪ T_B)
  have hT_y_card : T_y.card ≤ 2 * n - 1 := by
    have h1 : (Finset.univ.image y₁ : Finset ℝ).card ≤ n := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n ↦ y₁ i)
    have h2 : ((Finset.univ.erase i₀).image y₂ : Finset ℝ).card ≤ n - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have h3 := Finset.card_union_le (Finset.univ.image y₁) ((Finset.univ.erase i₀).image y₂)
    dsimp only [T_y]
    omega
  have hT_A_card : T_A.card ≤ A.card * (n - 2) := by
    have hcard_e : ((Finset.univ.erase i₀).erase i₁ : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    calc T_A.card ≤ ∑ p ∈ A, (((Finset.univ.erase i₀).erase i₁).image p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ A, (n - 2) := Finset.sum_le_sum fun p _ ↦
          Finset.card_image_le.trans (le_of_eq hcard_e)
      _ = A.card * (n - 2) := by simp
  have hT_B_card : T_B.card ≤ B.card * (n - 1) := by
    have hcard_e : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    calc T_B.card ≤ ∑ p ∈ B, ((Finset.univ.erase i₀).image p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ B, (n - 1) := Finset.sum_le_sum fun p _ ↦
          Finset.card_image_le.trans (le_of_eq hcard_e)
      _ = B.card * (n - 1) := by simp
  have hT_base_lt : T_base.card < P.card * n := by
    have hu1 : T_base.card ≤ T_y.card + (T_A.card + T_B.card) :=
      (Finset.card_union_le T_y (T_A ∪ T_B)).trans
        (Nat.add_le_add_left (Finset.card_union_le T_A T_B) _)
    have hA_mul : A.card * (n - 2) + 2 * A.card = A.card * n := by
      rw [mul_comm 2 A.card, ← mul_add, Nat.sub_add_cancel hn2]
    have hB_mul : B.card * (n - 1) + B.card = B.card * n := by
      conv_lhs => rhs; rw [← mul_one B.card]
      rw [← mul_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hP_mul : A.card * n + B.card * n = P.card * n := by
      rw [← add_mul, add_comm A.card B.card, hB_card]
    omega
  let S₁ : Finset ℝ := {y₂ i₀}
  let S₂ : Finset ℝ := (A.biUnion fun p ↦ {p i₀, p i₁}) ∪ (B.biUnion fun p ↦ {p i₀})
  have hS₁_alg : ∀ x ∈ S₁, IsAlgebraic (IntermediateField.adjoin ℚ (T_base : Set ℝ)) x := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine isAlgebraic_coord_of_dist_one T_base y₁ y₂ i₀ ?_ ?_ (by rwa [_root_.dist_comm])
    · intro i
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))
    · intro i hi
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
  have hy₁_T₁ : ∀ i : Fin n, y₁ i ∈ T_base ∪ S₁ := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hy₂_T₁ : ∀ i : Fin n, y₂ i ∈ T_base ∪ S₁ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))))
  have hS₂_alg : ∀ x ∈ S₂,
      IsAlgebraic (IntermediateField.adjoin ℚ ((T_base ∪ S₁ : Finset ℝ) : Set ℝ)) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rcases Finset.mem_biUnion.mp hxA with ⟨p, hpA, hxp⟩
      have hp1 : p ∈ P₁ := (Finset.mem_inter.mp hpA).1
      have hp2 : p ∈ P₂ := (Finset.mem_inter.mp hpA).2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, _, hj₂⟩
      have hd₁ : Dist.dist (x₁ j₁) y₁ = 1 := hx₁d j₁
      have hd₂ : Dist.dist (x₁ j₁) y₂ = 1 := by rw [← hj₂]; exact hx₂d j₂
      have hpair := isAlgebraic_two_coords_of_two_dist_one (T_base ∪ S₁) y₁ y₂ (x₁ j₁) hne
        hi₁_diff hy₁_T₁ hy₂_T₁ ?_ hd₁ hd₂
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · exact hpair.1
        · exact hpair.2
      · intro i hi0 hi1
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨x₁ j₁, hpA, Finset.mem_image_of_mem _ ?_⟩
        exact Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
    · rcases Finset.mem_biUnion.mp hxB with ⟨p, hpB, hxp⟩
      rw [Finset.mem_singleton] at hxp
      subst hxp
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hpB).1
      have hp_rest : ∀ i : Fin n, i ≠ i₀ → p i ∈ T_base ∪ S₁ := fun i hi0 ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)⟩)))
      rcases Finset.mem_union.mp hpP with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
        exact isAlgebraic_coord_of_dist_one (T_base ∪ S₁) y₁ (x₁ j) i₀ hy₁_T₁ hp_rest (hx₁d j)
      · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
        exact isAlgebraic_coord_of_dist_one (T_base ∪ S₁) y₂ (x₂ j) i₀ hy₂_T₁ hp_rest (hx₂d j)
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ((T_base ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ)) ≤
      (T_base.card : Cardinal) :=
    trdeg_adjoin_two_step T_base S₁ S₂ hS₁_alg hS₂_alg
  have hPX : ∀ p ∈ P, p ∈ X₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      exact hx₁mem j
    · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
      exact hx₂mem j
  let incl : ↥P × Fin n → ↥(WithLp.ofLp '' X₀) × Fin n :=
    fun q ↦ (⟨WithLp.ofLp q.1.1, ⟨q.1.1, hPX q.1.1 q.1.2, rfl⟩⟩, q.2)
  have hincl_inj : Function.Injective incl := by
    rintro ⟨⟨p₁, hp₁⟩, k₁⟩ ⟨⟨p₂, hp₂⟩, k₂⟩ h
    simp only [incl, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (WithLp.ofLp_injective 2 (congrArg Subtype.val h.1))) h.2
  have hP_indep : AlgebraicIndependent ℚ (fun q : ↥P × Fin n ↦ q.1.1 q.2) :=
    hXi.comp incl hincl_inj
  have hP_mem : ∀ q : ↥P × Fin n, q.1.1 q.2 ∈
      IntermediateField.adjoin ℚ ((T_base ∪ (S₁ ∪ S₂) : Finset ℝ) : Set ℝ) := by
    rintro ⟨⟨p, hp⟩, i⟩
    refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Finset.mem_coe]
    by_cases hpA : p ∈ A
    · by_cases hi0 : i = i₀
      · subst hi0
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_insert_self _ _⟩
      · by_cases hi1 : i = i₁
        · subst hi1
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_biUnion.mpr ⟨p, hpA,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          exact Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩)⟩
    · have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨hp, hpA⟩
      by_cases hi0 : i = i₀
      · subst hi0
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_singleton_self _⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)⟩
  have hcard_le := natCard_le_trdeg_of_mem_intermediateField hP_indep hP_mem
  have hnc : Nat.card (↥P × Fin n) = P.card * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  rw [hnc] at hcard_le
  have hlt : (T_base.card : Cardinal) < ((P.card * n : ℕ) : Cardinal) := by
    exact_mod_cast hT_base_lt
  exact absurd (hcard_le.trans htr_le) (not_le_of_gt hlt)

/-- If the indexed coordinates of `X₀ ⊆ EuclideanSpace ℝ (Fin n)` are algebraically independent
over `ℚ`, then `sphereTupleInter X₀` is unit-distance-free. -/
theorem unitDistFree_sphereTupleInter {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : EuclideanSpace ℝ (Fin n)⦄,
      y₁ ∈ sphereTupleInter X₀ → y₂ ∈ sphereTupleInter X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    intro y₁ y₂ _ _ hd
    obtain rfl : y₁ = y₂ := Subsingleton.elim y₁ y₂
    simp at hd
  · exact unitDistFree_sphereTupleInter_one hXi
  · exact unitDistFree_sphereTupleInter_ge_two hn2 hXi

/-- If `X : Fin n → Set (EuclideanSpace ℝ (Fin n))` consists of pairwise disjoint subsets of an
algebraically independent set `X₀`, then `sphereFamilyInter X` is unit-distance-free. -/
theorem unitDistFree_sphereFamilyInter {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀))
    {X : Fin n → Set (EuclideanSpace ℝ (Fin n))}
    (hsub : ∀ j : Fin n, X j ⊆ X₀)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (X i) (X j))) :
    ∀ ⦃y₁ y₂ : EuclideanSpace ℝ (Fin n)⦄,
      y₁ ∈ sphereFamilyInter X → y₂ ∈ sphereFamilyInter X → Dist.dist y₁ y₂ ≠ 1 :=
  fun _ _ hy₁ hy₂ ↦
    unitDistFree_sphereTupleInter hXi
      (sphereFamilyInter_subset_sphereTupleInter hsub hdisj hy₁)
      (sphereFamilyInter_subset_sphereTupleInter hsub hdisj hy₂)

/-- Any set `X₀ ⊆ EuclideanSpace ℝ (Fin n)` with indexed algebraically independent coordinates over
`ℚ` is itself unit-distance-free. -/
theorem unitDistFree_of_indexedCoordsAlgIndep {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃x₁ x₂ : EuclideanSpace ℝ (Fin n)⦄, x₁ ∈ X₀ → x₂ ∈ X₀ → Dist.dist x₁ x₂ ≠ 1 := by
  intro x₁ x₂ hx₁ hx₂ hd
  by_cases hxeq : x₁ = x₂
  · subst hxeq
    simp at hd
  have hx₁' : WithLp.ofLp x₁ ∈ WithLp.ofLp '' X₀ := ⟨x₁, hx₁, rfl⟩
  have hx₂' : WithLp.ofLp x₂ ∈ WithLp.ofLp '' X₀ := ⟨x₂, hx₂, rfl⟩
  let p : MvPolynomial ((WithLp.ofLp '' X₀) × Fin n) ℚ :=
    (∑ i : Fin n, (MvPolynomial.X (⟨WithLp.ofLp x₁, hx₁'⟩, i) -
      MvPolynomial.X (⟨WithLp.ofLp x₂, hx₂'⟩, i)) ^ 2) - 1
  have hsq : ∑ i : Fin n, (x₁ i - x₂ i) ^ 2 = 1 := by
    have hnsq : ‖x₁ - x₂‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq
  have hp0 : MvPolynomial.aeval
      (fun q : (WithLp.ofLp '' X₀) × Fin n ↦ (q.1 : Fin n → ℝ) q.2) p = 0 := by
    simp [p, hsq]
  have hp_eq := algebraicIndependent_iff.mp hXi p hp0
  have hev : MvPolynomial.eval 0 p = 0 := by rw [hp_eq, map_zero]
  simp [p] at hev

end UnitDistFreeSphereInter

/-! ### 4. Main Theorem: `χ_ed(ℝ^n) ≤ n * χ(ℝ^n) + 1` -/

section MainTheorem

/-- If `EuclideanSpace ℝ (Fin n)` admits a proper unit-distance `Fin k`-coloring, then
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ n * k + 1`. -/
theorem denseUnitChromaticNumber_le_mul_add_one_of_coloring {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → Fin k} (hc : IsProperUnitColoring c) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ n * k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, zero_add,
      denseUnitChromaticNumber_of_subsingleton, le_refl]
  obtain ⟨X₀, _, hX₀_dense, hX₀_indep⟩ := exists_countable_dense_piLp_algIndep 2 n
  obtain ⟨X, hX_sub, hX_dense, hX_disj⟩ :=
    exists_partition_dense_subsets (fun _ hUo hUne ↦ isOpen_infinite_euclidean hn hUo hUne)
      hX₀_dense hn
  have hX_free : ∀ j : Fin n, ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ X j → y ∈ X j → Dist.dist x y ≠ 1 := fun j _ _ hx hy ↦
    unitDistFree_of_indexedCoordsAlgIndep hX₀_indep (hX_sub j hx) (hX_sub j hy)
  let A : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ colorClass c i
  have hA_free : ∀ i : Fin k, ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ A i → y ∈ A i → Dist.dist x y ≠ 1 := fun i _ _ hx hy hd ↦
    hc hd (hx.trans hy.symm)
  let B : Fin (n * k + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    Fin.lastCases (sphereFamilyInter X) fun idx ↦
      let ji := finProdFinEquiv.symm idx
      shiftedLayer (A ji.2) (X ji.1)
  refine denseUnitChromaticNumber_euclidean_le_of_dense_cover hn B ?_ ?_ ?_
  · ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    by_cases hy : ∀ j : Fin n, ∃ x ∈ X j, Dist.dist x y = 1
    · exact Set.mem_iUnion.mpr ⟨Fin.last (n * k), by simpa [B] using hy⟩
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      let idx : Fin (n * k) := finProdFinEquiv (j, c y)
      refine Set.mem_iUnion.mpr ⟨idx.castSucc, ?_⟩
      simp only [B, Fin.lastCases_castSucc, idx, Equiv.symm_apply_apply, mem_shiftedLayer_iff]
      exact Or.inr ⟨rfl, fun x hx hd ↦ hj x hx (by rwa [_root_.dist_comm])⟩
  · intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simpa [B] using dense_sphereFamilyInter hn hX_dense
    · simpa [B] using dense_shiftedLayer _ (hX_dense (finProdFinEquiv.symm idx).1)
  · intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simpa [B] using unitDistFree_sphereFamilyInter hX₀_indep hX_sub hX_disj
    · simp only [B, Fin.lastCases_castSucc]
      exact fun _ _ hu hv ↦ unitDistFree_shiftedLayer
        (hA_free (finProdFinEquiv.symm idx).2) (hX_free (finProdFinEquiv.symm idx).1) hu hv

/-- Colorability version of Theorem 1: if `unitDistGraph (EuclideanSpace ℝ (Fin n))` is
`k`-colorable, then `denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ n * k + 1`. -/
theorem denseUnitChromaticNumber_le_mul_add_one {n k : ℕ}
    (hcol : (unitDistGraph (EuclideanSpace ℝ (Fin n))).Colorable k) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ n * k + 1 := by
  obtain ⟨C⟩ := hcol
  exact denseUnitChromaticNumber_le_mul_add_one_of_coloring C.isProperUnitColoring

/-- Theorem 1: for every `n : ℕ`,
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ n * χ(ℝ^n) + 1`. -/
theorem denseUnitChromaticNumber_le_nat_mul_chromaticNumber_add_one (n : ℕ) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤
      (n : ℕ∞) * (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber + 1 := by
  by_cases htop : (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber = ⊤
  · rw [htop]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_mul, zero_add]
      exact (denseUnitChromaticNumber_of_subsingleton (EuclideanSpace ℝ (Fin 0))).le
    · rw [ENat.mul_top (Nat.cast_ne_zero.mpr hn.ne')]
      exact le_top
  · obtain ⟨m, hm⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp htop
    have hcol : (unitDistGraph (EuclideanSpace ℝ (Fin n))).Colorable
        (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber.toNat :=
      SimpleGraph.colorable_chromaticNumber hm
    have hle := denseUnitChromaticNumber_le_mul_add_one hcol
    have hcoe : ((unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber.toNat : ℕ∞) =
        (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber := ENat.natCast_toNat htop
    simpa [hcoe] using hle

end MainTheorem

end Papers.arxiv_2607_19946
