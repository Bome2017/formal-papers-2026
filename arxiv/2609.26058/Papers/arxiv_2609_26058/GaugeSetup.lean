module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_26058.Defs

import TauCeti.Analysis.Convex.Gauge.Basic
import Papers.arxiv_2609_26058.PolygonCriterion
import Papers.arxiv_2609_26058.ModulusBound
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Polygonal Gauge Contraction Setup and First-Arc Radius

Geometric and analytic foundations for Section 7 (*Measuring contraction with polygons*) of
*A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `planarRotMul`, `IsAllowedPolygon`, `optimalContractionFactor`: canonical planar rotation-dilation
  `T_{ρ,θ} = ρ R_θ`, allowed `≤ N`-vertex polygons with `0 ∈ interior P`, and optimal contraction
  factor `Γ_N(T_{ρ,θ})`.
* `image_subset_smul_iff_gauge_le`: equivalence between `T '' P ⊆ γ • P` and the Minkowski gauge
  inequality `∀ x, gauge P (T x) ≤ γ * gauge P x`.
* `regularNGon`, `regularNGon_subset_karpelevicSet`, `closedBall_cos_pi_div_subset_regularNGon`,
  `cos_pi_div_le_radialMax`: inclusion of the regular `N`-gon and its incircle of radius
  `cos (π / N)` inside `karpelevicSet N`.
* `optimalContractionFactor_eq_div_radialMax`: exact formula `Γ_N(T_{ρ,θ}) = ρ / radialMax N θ`
  and attainment by an allowed polygon for `N ≥ 4`, `ρ > 0`, and `0 ≤ θ ≤ π`.
* `candidateModulus_first_arc`, `candidateModulus_pi_div`: closed form
  `candidateModulus N θ = cos (π / N) / cos (θ - π / N)` on `[0, 2π / N]` and evaluation at `π / N`.
* `no_neg_invariant_triangle_zero_mem_interior`: obstruction showing why `N ≥ 4` is needed in the
  negative real direction (no triangle with `0 ∈ interior P` satisfies `-P ⊆ P`).

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped Pointwise Topology

namespace Papers.arxiv_2609_26058

/-! ### Canonical Gauge and Contraction Definitions -/

/-- Planar rotation through angle `θ` scaled by `ρ`, realized as the `ℝ`-linear map of complex
multiplication by `ρ e^{iθ}`. -/
noncomputable def planarRotMul (ρ θ : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  Algebra.lmul ℝ ℂ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `planarRotMul`. -/
theorem planarRotMul_def (ρ θ : ℝ) :
    planarRotMul ρ θ = Algebra.lmul ℝ ℂ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rfl

/-- Evaluation of `planarRotMul` on a point in `ℂ`. -/
@[simp, grind =]
theorem planarRotMul_apply (ρ θ : ℝ) (x : ℂ) :
    planarRotMul ρ θ x = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * x := by
  simp [planarRotMul_def]

/-- An allowed convex polygon of order at most `N`: a convex polytope `P ⊆ ℂ` with nonempty
interior containing `0` and at most `N` extreme points. -/
def IsAllowedPolygon (N : ℕ) (P : Set ℂ) : Prop :=
  Convex.IsPolytope P ∧ (interior P).Nonempty ∧ (0 : ℂ) ∈ interior P ∧
    (P.extremePoints ℝ).ncard ≤ N

/-- Definitional unfolding of `IsAllowedPolygon`. -/
theorem isAllowedPolygon_def (N : ℕ) (P : Set ℂ) :
    IsAllowedPolygon N P ↔
      Convex.IsPolytope P ∧ (interior P).Nonempty ∧ (0 : ℂ) ∈ interior P ∧
        (P.extremePoints ℝ).ncard ≤ N :=
  Iff.rfl

/-- Optimal contraction factor `Γ_N(T_{ρ,θ}) = inf {γ > 0 : T_{ρ,θ} P ⊆ γ P}` over all allowed
polygons `P` with at most `N` vertices. -/
noncomputable def optimalContractionFactor (N : ℕ) (ρ θ : ℝ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ ∃ P : Set ℂ, IsAllowedPolygon N P ∧ (planarRotMul ρ θ) '' P ⊆ γ • P}

/-- Definitional unfolding of `optimalContractionFactor`. -/
theorem optimalContractionFactor_def (N : ℕ) (ρ θ : ℝ) :
    optimalContractionFactor N ρ θ =
      sInf {γ : ℝ | 0 < γ ∧ ∃ P : Set ℂ, IsAllowedPolygon N P ∧
        (planarRotMul ρ θ) '' P ⊆ γ • P} := by
  rfl

/-! ### Gauge Equivalence -/

/-- For any convex polytope `P ⊆ ℂ` containing `0` in its interior, `γ > 0`, and `ℝ`-linear map
`T : ℂ →ₗ[ℝ] ℂ`, the set inclusion `T '' P ⊆ γ • P` is equivalent to the pointwise gauge
contraction inequality `∀ x, gauge P (T x) ≤ γ * gauge P x`. -/
theorem image_subset_smul_iff_gauge_le {P : Set ℂ} (hP : Convex.IsPolytope P)
    (h0 : (0 : ℂ) ∈ interior P) {γ : ℝ} (hγ : 0 < γ) (T : ℂ →ₗ[ℝ] ℂ) :
    T '' P ⊆ γ • P ↔ ∀ x : ℂ, gauge P (T x) ≤ γ * gauge P x := by
  let K : ConvexBody ℂ := ⟨P, hP.convex, hP.isCompact, ⟨0, interior_subset h0⟩⟩
  have hK0 : (0 : ℂ) ∈ interior (K : Set ℂ) := h0
  constructor
  · intro hsub x
    by_cases hx : x = 0
    · simp [hx]
    · set r : ℝ := gauge P x
      have hr : 0 < r := (K.gauge_pos_iff hK0).mpr hx
      rcases (K.gauge_le_iff_mem_smul hK0 hr).mp le_rfl with ⟨p, hp, hxp⟩
      rcases hsub ⟨p, hp, rfl⟩ with ⟨q, hq, hq_eq⟩
      refine (K.gauge_le_iff_mem_smul hK0 (mul_pos hγ hr)).mpr ⟨q, hq, ?_⟩
      rw [← hxp, map_smul, ← hq_eq, smul_smul, mul_comm]
  · intro hle y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx_K : x ∈ (K : Set ℂ) := hx
    have hx_le : gauge P x ≤ 1 :=
      (K.gauge_le_iff_mem_smul hK0 zero_lt_one).mpr (by simpa using hx_K)
    exact (K.gauge_le_iff_mem_smul hK0 hγ).mp ((hle x).trans (by nlinarith))

/-! ### Regular `N`-gon Lower Bound -/

/-- The regular `N`-gon with vertices at the `N`-th roots of unity
`exp (2π i k / N)` for `k = 0, ..., N - 1`. -/
noncomputable def regularNGon (N : ℕ) : Set ℂ :=
  convexHull ℝ
    (Set.range fun k : Fin N ↦ Complex.exp ((2 * Real.pi * (k.1 : ℝ) / N : ℝ) * Complex.I))

/-- Definitional unfolding of `regularNGon`. -/
theorem regularNGon_def (N : ℕ) :
    regularNGon N = convexHull ℝ
      (Set.range fun k : Fin N ↦ Complex.exp ((2 * Real.pi * (k.1 : ℝ) / N : ℝ) * Complex.I)) := by
  rfl

private lemma cos_pi_div_pos {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / N) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hpos : 0 < Real.pi / N := div_pos hpi (by positivity)
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private noncomputable def rootVertex (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp ((2 * Real.pi * (k.1 : ℝ) / N : ℝ) * Complex.I)

private lemma regularNGon_eq_hull_rootVertex (N : ℕ) :
    regularNGon N = convexHull ℝ (Set.range (rootVertex N)) := by
  rw [regularNGon_def]; rfl

private lemma rootVertex_eq_pow {N : ℕ} (k : Fin N) :
    rootVertex N k = (Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I)) ^ k.1 := by
  rw [rootVertex, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma exp_two_pi_div_pow_self {N : ℕ} (hN : 1 ≤ N) :
    (Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I)) ^ N = 1 := by
  rw [← Complex.exp_nat_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (N : ℂ) * (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast; field_simp [hN0]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma rootVertex_mul_mem_range {N : ℕ} (hN : 1 ≤ N) (j k : Fin N) :
    rootVertex N j * rootVertex N k ∈ Set.range (rootVertex N) := by
  let m : Fin N := ⟨(j.1 + k.1) % N, Nat.mod_lt _ (by omega)⟩
  refine ⟨m, ?_⟩
  rw [rootVertex_eq_pow, rootVertex_eq_pow, rootVertex_eq_pow, ← pow_add]
  have hdiv : j.1 + k.1 = N * ((j.1 + k.1) / N) + m.1 := (Nat.div_add_mod (j.1 + k.1) N).symm
  rw [hdiv, pow_add, pow_mul, exp_two_pi_div_pow_self hN, one_pow, one_mul]

private lemma isPolytope_regularNGon (N : ℕ) : Convex.IsPolytope (regularNGon N) := by
  rw [regularNGon_eq_hull_rootVertex, Convex.isPolytope_iff]
  refine ⟨Finset.univ.image (rootVertex N), ?_⟩
  congr 1; ext z; simp

private lemma extremePoints_ncard_regularNGon_le (N : ℕ) :
    ((regularNGon N).extremePoints ℝ).ncard ≤ N := by
  let S : Finset ℂ := Finset.univ.image (rootVertex N)
  have hS : regularNGon N = convexHull ℝ (S : Set ℂ) := by
    rw [regularNGon_eq_hull_rootVertex]; congr 1; ext z; simp [S]
  rw [hS]
  have hle := Set.ncard_le_ncard
    (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S : Set ℂ))) S.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans (Finset.card_image_le.trans (by simp))

private lemma smul_regularNGon_subset {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ regularNGon N) :
    z • regularNGon N ⊆ regularNGon N := by
  rw [regularNGon_eq_hull_rootVertex] at hz ⊢
  have hvert : ∀ k : Fin N, z * rootVertex N k ∈ convexHull ℝ (Set.range (rootVertex N)) :=
    fun k ↦ by
      let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ (rootVertex N k)
      have himg : T '' Set.range (rootVertex N) ⊆ Set.range (rootVertex N) := by
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        simpa [T] using rootVertex_mul_mem_range hN k j
      have hsub := convexHull_mono (𝕜 := ℝ) himg
      rw [← T.image_convexHull] at hsub
      simpa [T, mul_comm] using hsub ⟨z, hz, rfl⟩
  let L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ z
  have hL_eq : z • convexHull ℝ (Set.range (rootVertex N)) =
      L '' convexHull ℝ (Set.range (rootVertex N)) := by
    ext w; simp [Set.mem_smul_set, L]
  rw [hL_eq, L.image_convexHull]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact hvert k

private lemma zero_mem_regularNGon {N : ℕ} (hN : 3 ≤ N) : (0 : ℂ) ∈ regularNGon N := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I)
  have hζ_ne_one : ζ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [ζ, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < Real.sin (2 * Real.pi / N) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    linarith
  have hsum : ∑ k : Fin N, rootVertex N k = 0 := by
    have hgeom : (ζ - 1) * ∑ k ∈ Finset.range N, ζ ^ k = 0 := by
      rw [mul_geom_sum, exp_two_pi_div_pow_self (by omega), sub_self]
    calc ∑ k : Fin N, rootVertex N k
        = ∑ k : Fin N, ζ ^ k.1 := Finset.sum_congr rfl fun k _ ↦ rootVertex_eq_pow k
      _ = ∑ k ∈ Finset.range N, ζ ^ k := Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N
      _ = 0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne_one)
  rw [regularNGon_eq_hull_rootVertex]
  have hcomb := (convex_convexHull ℝ (Set.range (rootVertex N))).sum_mem
    (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹) (z := rootVertex N)
    (fun _ _ ↦ by positivity)
    (by simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)])
    (fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩)
  rwa [← Finset.smul_sum, hsum, smul_zero] at hcomb

private lemma exp_two_pi_mul_nat_div_mem_regularNGon {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Complex.exp ((2 * Real.pi * (m : ℝ) / N : ℝ) * Complex.I) ∈ regularNGon N := by
  rw [regularNGon_eq_hull_rootVertex]
  let k : Fin N := ⟨m % N, Nat.mod_lt _ (by omega)⟩
  have heq : Complex.exp ((2 * Real.pi * (m : ℝ) / N : ℝ) * Complex.I) = rootVertex N k := by
    have h1 : Complex.exp ((2 * Real.pi * (m : ℝ) / N : ℝ) * Complex.I) =
        (Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I)) ^ m := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, rootVertex_eq_pow, (Nat.div_add_mod m N).symm, pow_add, pow_mul,
      exp_two_pi_div_pow_self hN, one_pow, one_mul]
  rw [heq]
  exact subset_convexHull ℝ _ ⟨k, rfl⟩

/-- For `3 ≤ N`, the regular `N`-gon is contained in the Karpelevič eigenvalue region
`karpelevicSet N`. -/
theorem regularNGon_subset_karpelevicSet {N : ℕ} (hN : 3 ≤ N) :
    regularNGon N ⊆ karpelevicSet N := by
  intro z hz
  rw [mem_karpelevicSet_iff_exists_polytope (by omega)]
  have h1_mem : (1 : ℂ) ∈ regularNGon N := by
    simpa using exp_two_pi_mul_nat_div_mem_regularNGon (N := N) (by omega) 0
  exact ⟨regularNGon N, ⟨1, h1_mem, 0, zero_mem_regularNGon hN, one_ne_zero⟩,
    isPolytope_regularNGon N, smul_regularNGon_subset (by omega) hz,
    extremePoints_ncard_regularNGon_le N⟩

/-- For `3 ≤ N`, the closed disk of radius `cos (π / N)` centered at `0` is contained in
`regularNGon N`. -/
theorem closedBall_cos_pi_div_subset_regularNGon {N : ℕ} (hN : 3 ≤ N) :
    Metric.closedBall (0 : ℂ) (Real.cos (Real.pi / N)) ⊆ regularNGon N := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · simpa [hz0] using zero_mem_regularNGon hN
  · set r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    set δ : ℝ := Real.pi / N
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hδ_pos : 0 < δ := by positivity
    have h2δ_lt_pi : 2 * δ < Real.pi := by
      dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hcosδ_pos : 0 < Real.cos δ := cos_pi_div_pos hN
    have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
    have hsin2δ_pos : 0 < Real.sin (2 * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) h2δ_lt_pi
    let φ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hφ_nonneg : 0 ≤ φ := by
      dsimp [φ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hz_polar : z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have hexp : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
        dsimp [φ]; split_ifs
        · rfl
        · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp, Complex.norm_mul_exp_arg_mul_I]
    set k : ℕ := ⌊φ * N / (2 * Real.pi)⌋₊
    set α : ℝ := 2 * Real.pi * (k : ℝ) / N
    set β : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / N
    have hβα : β - α = 2 * δ := by
      dsimp [α, β, δ]; push_cast; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring
    set u : ℝ := φ - α
    set v : ℝ := β - φ
    have hu_nonneg : 0 ≤ u := by
      have h1 := (le_div_iff₀ (by positivity)).mp
        (Nat.floor_le (div_nonneg (mul_nonneg hφ_nonneg (by positivity)) (by positivity)) :
          (k : ℝ) ≤ φ * N / (2 * Real.pi))
      have h2 : α ≤ φ := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hv_pos : 0 < v := by
      have h1 := (div_lt_iff₀ (by positivity)).mp
        (Nat.lt_floor_add_one (φ * N / (2 * Real.pi)))
      have h2 : φ < β := by
        dsimp [β]; rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
      linarith
    have huv : u + v = 2 * δ := by linarith [hβα]
    have hsinu_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu_nonneg (by linarith)
    have hsinv_nn : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv_pos.le (by linarith)
    set w1 : ℝ := r * Real.sin v / Real.sin (2 * δ)
    set w2 : ℝ := r * Real.sin u / Real.sin (2 * δ)
    set w0 : ℝ := 1 - w1 - w2
    have hw1_nn : 0 ≤ w1 := div_nonneg (mul_nonneg hr_pos.le hsinv_nn) hsin2δ_pos.le
    have hw2_nn : 0 ≤ w2 := div_nonneg (mul_nonneg hr_pos.le hsinu_nn) hsin2δ_pos.le
    have hsum_sin : Real.sin u + Real.sin v = 2 * Real.sin δ * Real.cos (u - δ) := by
      have h1 : Real.sin u = Real.sin (δ + (u - δ)) := congrArg Real.sin (by ring)
      have h2 : Real.sin v = Real.sin (δ - (u - δ)) := congrArg Real.sin (by linarith)
      rw [h1, h2, Real.sin_add δ (u - δ), Real.sin_sub δ (u - δ)]; ring
    have hw12_le : w1 + w2 ≤ 1 := by
      have heq : w1 + w2 = r * (Real.cos (u - δ) / Real.cos δ) := by
        dsimp [w1, w2]
        rw [← add_div, ← mul_add, add_comm (Real.sin v), hsum_sin, Real.sin_two_mul]
        field_simp [hsinδ_pos.ne', hcosδ_pos.ne']
      rw [heq]
      calc r * (Real.cos (u - δ) / Real.cos δ)
          ≤ r * (1 / Real.cos δ) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.cos_le_one _) hcosδ_pos.le) hr_pos.le
        _ = r / Real.cos δ := by ring
        _ ≤ 1 := (div_le_one hcosδ_pos).mpr hz
    let v1 : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    let v2 : ℂ := Complex.exp ((β : ℂ) * Complex.I)
    have hlin : Complex.exp ((u : ℂ) * Complex.I) =
        ((Real.sin v / Real.sin (2 * δ) : ℝ) : ℂ) +
          ((Real.sin u / Real.sin (2 * δ) : ℝ) : ℂ) *
            Complex.exp (((2 * δ : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [show v = 2 * δ - u by linarith, Real.sin_sub]
        field_simp [hsin2δ_pos.ne']; ring
      · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]
        field_simp [hsin2δ_pos.ne']
    have hcomb_eq : w0 • (0 : ℂ) + w1 • v1 + w2 • v2 = z := by
      rw [smul_zero, zero_add, hz_polar]
      have hφ_eq : Complex.exp ((φ : ℂ) * Complex.I) = v1 * Complex.exp ((u : ℂ) * Complex.I) := by
        dsimp [v1]; rw [← Complex.exp_add, ← add_mul]
        congr 2; exact_mod_cast (show φ = α + u by dsimp [u]; ring)
      have hv2_eq : v2 = v1 * Complex.exp (((2 * δ : ℝ) : ℂ) * Complex.I) := by
        dsimp [v1, v2]; rw [← Complex.exp_add, ← add_mul]
        congr 2; exact_mod_cast (show β = α + 2 * δ by linarith)
      rw [hφ_eq, hlin, hv2_eq]
      simp only [Complex.real_smul]; dsimp [w1, w2]; push_cast; ring
    have hconv : Convex ℝ (regularNGon N) := (isPolytope_regularNGon N).convex
    have h0_mem : (0 : ℂ) ∈ regularNGon N := zero_mem_regularNGon hN
    have hv1_mem : v1 ∈ regularNGon N := exp_two_pi_mul_nat_div_mem_regularNGon (by omega) k
    have hv2_mem : v2 ∈ regularNGon N := exp_two_pi_mul_nat_div_mem_regularNGon (by omega) (k + 1)
    rw [← hcomb_eq]
    by_cases h12 : w1 + w2 = 0
    · have hw10 : w1 = 0 := by linarith
      have hw20 : w2 = 0 := by linarith
      have hw01 : w0 = 1 := by linarith
      simpa [hw10, hw20, hw01] using h0_mem
    · have h12_pos : 0 < w1 + w2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hmid : (w1 / (w1 + w2)) • v1 + (w2 / (w1 + w2)) • v2 ∈ regularNGon N :=
        hconv hv1_mem hv2_mem (div_nonneg hw1_nn h12_pos.le) (div_nonneg hw2_nn h12_pos.le)
          (by field_simp [h12_pos.ne'])
      have htot := hconv h0_mem hmid (by linarith : 0 ≤ w0) h12_pos.le (by dsimp [w0]; ring)
      have hrew : w0 • (0 : ℂ) + (w1 + w2) • ((w1 / (w1 + w2)) • v1 + (w2 / (w1 + w2)) • v2) =
          w0 • (0 : ℂ) + w1 • v1 + w2 • v2 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
          mul_div_cancel₀ _ h12_pos.ne', add_assoc]
      rwa [hrew] at htot

/-- For `3 ≤ N` and any angle `θ : ℝ`, the Karpelevič boundary radius satisfies
`cos (π / N) ≤ radialMax N θ`. -/
theorem cos_pi_div_le_radialMax {N : ℕ} (hN : 3 ≤ N) (θ : ℝ) :
    Real.cos (Real.pi / N) ≤ radialMax N θ := by
  have hcos_pos : 0 < Real.cos (Real.pi / N) := cos_pi_div_pos hN
  have hz_ball : ((Real.cos (Real.pi / N) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
      Metric.closedBall (0 : ℂ) (Real.cos (Real.pi / N)) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
  exact (mem_karpelevicSet_iff_le_radialMax (by omega) hcos_pos.le θ).mp
    (regularNGon_subset_karpelevicSet hN (closedBall_cos_pi_div_subset_regularNGon hN hz_ball))

/-! ### Optimal Contraction Factor in Terms of `radialMax` -/

private lemma zero_mem_interior_regularNGon {N : ℕ} (hN : 3 ≤ N) :
    (0 : ℂ) ∈ interior (regularNGon N) :=
  mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ) (cos_pi_div_pos hN))
      (closedBall_cos_pi_div_subset_regularNGon hN))

private lemma exists_allowed_polygon_for_boundary {N : ℕ} (hN : 4 ≤ N) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    ∃ P : Set ℂ, IsAllowedPolygon N P ∧
      (((radialMax N θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • P) ⊆ P := by
  set r : ℝ := radialMax N θ
  set lam : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr_pos : 0 < r := lt_of_lt_of_le (cos_pi_div_pos (by omega))
    (cos_pi_div_le_radialMax (by omega) θ)
  have hlam_norm : ‖lam‖ = r := by
    simp [lam, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hr_pos.le]
  have hlam_mem : lam ∈ karpelevicSet N := radialMax_mul_exp_mem_karpelevicSet (by omega) θ
  have hsq_allow : IsAllowedPolygon N (regularNGon 4) :=
    ⟨isPolytope_regularNGon 4, ⟨0, zero_mem_interior_regularNGon (by omega)⟩,
      zero_mem_interior_regularNGon (by omega), (extremePoints_ncard_regularNGon_le 4).trans hN⟩
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · have hr1 : r = 1 := le_antisymm (radialMax_le_one N 0)
      ((mem_karpelevicSet_iff_le_radialMax (by omega) zero_le_one 0).mp
        (by simpa using one_mem_karpelevicSet (by omega : 1 ≤ N)))
    refine ⟨regularNGon 4, hsq_allow, ?_⟩
    have hlam1 : lam = 1 := by simp [lam, hr1]
    rw [hlam1, one_smul]
  · rcases eq_or_lt_of_le hθpi with rfl | hθ_lt_pi
    · have hneg1_mem : (-1 : ℂ) ∈ karpelevicSet N :=
        (mem_karpelevicSet_of_norm_eq_one_iff (by omega : 1 ≤ N) (by simp)).mpr
          ⟨2, by omega, by omega, by norm_num⟩
      have hr1 : r = 1 := le_antisymm (radialMax_le_one N Real.pi)
        ((mem_karpelevicSet_iff_le_radialMax (by omega) zero_le_one Real.pi).mp
          (by simpa [Complex.exp_pi_mul_I] using hneg1_mem))
      have hneg1_in_sq : (-1 : ℂ) ∈ regularNGon 4 := by
        have h := exp_two_pi_mul_nat_div_mem_regularNGon (N := 4) (by omega) 2
        have harg : ((2 * Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rwa [harg, Complex.exp_pi_mul_I] at h
      refine ⟨regularNGon 4, hsq_allow, ?_⟩
      have hlam_neg1 : lam = -1 := by simp [lam, hr1, Complex.exp_pi_mul_I]
      rw [hlam_neg1]
      exact smul_regularNGon_subset (by omega) hneg1_in_sq
    · have him : lam.im ≠ 0 := by
        have him_eq : lam.im = r * Real.sin θ := by
          simp [lam, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
        rw [him_eq]
        exact (mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)).ne'
      have hnorm_le : ‖lam‖ ≤ 1 := by rw [hlam_norm]; exact radialMax_le_one N θ
      rcases lt_or_eq_of_le hnorm_le with hlt | heq
      · obtain ⟨P, hnt, hpoly, hinv, hcard⟩ :=
          (mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ N)).mp hlam_mem
        have h0_int := zero_mem_interior_of_nonreal_polytope him (by rwa [hlam_norm]) hnorm_le
          hnt hpoly hinv
        exact ⟨P, ⟨hpoly, ⟨0, h0_int⟩, h0_int, hcard⟩, hinv⟩
      · obtain ⟨d, hd1, hdN, hd_pow⟩ :=
          (mem_karpelevicSet_of_norm_eq_one_iff (by omega : 1 ≤ N) heq).mp hlam_mem
        let S : Finset ℂ := Finset.univ.image (fun k : Fin d ↦ lam ^ k.1)
        let P : Set ℂ := convexHull ℝ (S : Set ℂ)
        have hpoly : Convex.IsPolytope P := Convex.isPolytope_iff.mpr ⟨S, rfl⟩
        have hcard : (P.extremePoints ℝ).ncard ≤ N := by
          have hle := Set.ncard_le_ncard
            (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (S : Set ℂ))) S.finite_toSet
          rw [Set.ncard_coe_finset] at hle
          exact hle.trans (Finset.card_image_le.trans (by simpa using hdN))
        have hlam_ne1 : lam ≠ 1 := fun h ↦ him (by simp [h])
        have hd2 : 2 ≤ d := by
          by_contra hlt2; have hd_eq : d = 1 := by omega
          exact hlam_ne1 (by simpa [hd_eq] using hd_pow)
        have hnt : P.Nontrivial :=
          ⟨1, subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩)),
            lam, subset_convexHull ℝ _ (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩)),
            hlam_ne1.symm⟩
        have hinv : lam • P ⊆ P := by
          let L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ lam
          have hL_eq : lam • P = L '' P := by ext w; simp [Set.mem_smul_set, L]
          rw [hL_eq, show P = convexHull ℝ (S : Set ℂ) from rfl, L.image_convexHull]
          refine convexHull_min ?_ (convex_convexHull ℝ _)
          rintro _ ⟨_, hk, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hk) with ⟨k, _, rfl⟩
          refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩))
          have hdiv : k.1 + 1 = d * ((k.1 + 1) / d) + (k.1 + 1) % d :=
            (Nat.div_add_mod (k.1 + 1) d).symm
          calc lam ^ ((k.1 + 1) % d)
              = (lam ^ d) ^ ((k.1 + 1) / d) * lam ^ ((k.1 + 1) % d) := by
                rw [hd_pow, one_pow, one_mul]
            _ = lam ^ (k.1 + 1) := by rw [← pow_mul, ← pow_add, ← hdiv]
            _ = L (lam ^ k.1) := by simp [L, pow_succ']
        have h0_int := zero_mem_interior_of_nonreal_polytope him (by rwa [hlam_norm]) hnorm_le
          hnt hpoly hinv
        exact ⟨P, ⟨hpoly, ⟨0, h0_int⟩, h0_int, hcard⟩, hinv⟩

/-- For `4 ≤ N`, `0 < ρ`, and `0 ≤ θ ≤ π`, the optimal contraction factor over allowed
`≤ N`-vertex polygons equals `ρ / radialMax N θ`, and the infimum is attained by an allowed
polygon satisfying both the set inclusion and the pointwise Minkowski gauge inequality. -/
theorem optimalContractionFactor_eq_div_radialMax {N : ℕ} (hN : 4 ≤ N) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    optimalContractionFactor N ρ θ = ρ / radialMax N θ ∧
      ∃ P : Set ℂ, IsAllowedPolygon N P ∧
        (planarRotMul ρ θ) '' P ⊆ (ρ / radialMax N θ) • P ∧
        ∀ x : ℂ, gauge P (planarRotMul ρ θ x) ≤ (ρ / radialMax N θ) * gauge P x := by
  have hr_pos : 0 < radialMax N θ := lt_of_lt_of_le (cos_pi_div_pos (by omega))
    (cos_pi_div_le_radialMax (by omega) θ)
  set γ0 : ℝ := ρ / radialMax N θ
  have hγ0_pos : 0 < γ0 := div_pos hρ hr_pos
  obtain ⟨P0, hP0_allow, hP0_inv⟩ := exists_allowed_polygon_for_boundary hN hθ0 hθpi
  have hP0_sub : (planarRotMul ρ θ) '' P0 ⊆ γ0 • P0 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((radialMax N θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * p,
      hP0_inv ⟨p, hp, rfl⟩, ?_⟩
    simp only [planarRotMul_apply, Complex.real_smul]
    dsimp [γ0]
    have hr0 : (radialMax N θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast; field_simp [hr0]
  have hP0_gauge : ∀ x : ℂ, gauge P0 (planarRotMul ρ θ x) ≤ γ0 * gauge P0 x :=
    (image_subset_smul_iff_gauge_le hP0_allow.1 hP0_allow.2.2.1 hγ0_pos (planarRotMul ρ θ)).mp
      hP0_sub
  let S : Set ℝ :=
    {γ : ℝ | 0 < γ ∧ ∃ P : Set ℂ, IsAllowedPolygon N P ∧ (planarRotMul ρ θ) '' P ⊆ γ • P}
  have hγ0_mem : γ0 ∈ S := ⟨hγ0_pos, P0, hP0_allow, hP0_sub⟩
  have hlb : ∀ γ ∈ S, γ0 ≤ γ := by
    rintro γ ⟨hγ_pos, P, hP_allow, hP_sub⟩
    have hP_nt : P.Nontrivial := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp hP_allow.2.2.1)
      refine ⟨0, interior_subset hP_allow.2.2.1, ((ε / 2 : ℝ) : ℂ), hball ?_, fun h ↦ by
        have h' : (0 : ℝ) = ε / 2 := by exact_mod_cast h
        linarith⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    set μ : ℂ := ((ρ / γ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hμ_inv : μ • P ⊆ P := by
      rintro _ ⟨p, hp, rfl⟩
      rcases hP_sub ⟨p, hp, rfl⟩ with ⟨q, hq, hq_eq⟩
      have heq : (γ : ℂ) * q = (γ : ℂ) * (μ * p) := by
        have h1 : (γ : ℂ) * q = planarRotMul ρ θ p := by simpa [Complex.real_smul] using hq_eq
        rw [h1, planarRotMul_apply]; dsimp [μ]
        have hγ0' : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
        push_cast; field_simp [hγ0']
      have hqp : μ * p = q :=
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hγ_pos.ne') heq).symm
      dsimp only
      rwa [smul_eq_mul, hqp]
    have hdiv_le : ρ / γ ≤ radialMax N θ :=
      (mem_karpelevicSet_iff_le_radialMax (by omega : 2 ≤ N)
        (div_nonneg hρ.le hγ_pos.le) θ).mp
        ((mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ N)).mpr
          ⟨P, hP_nt, hP_allow.1, hμ_inv, hP_allow.2.2.2⟩)
    dsimp [γ0]
    rw [div_le_iff₀ hr_pos]
    have hmul : ρ ≤ radialMax N θ * γ := (div_le_iff₀ hγ_pos).mp hdiv_le
    linarith
  have hopt : optimalContractionFactor N ρ θ = γ0 := by
    rw [optimalContractionFactor_def]
    exact le_antisymm (csInf_le ⟨γ0, hlb⟩ hγ0_mem) (le_csInf ⟨γ0, hγ0_mem⟩ hlb)
  exact ⟨hopt, P0, hP0_allow, hP0_sub, hP0_gauge⟩

/-! ### First-Arc Closed Form -/

private lemma inv_nat_mem_fareyPos {N : ℕ} (hN : 4 ≤ N) :
    ((1 : ℚ) / (N : ℚ)) ∈ fareyPos N := by
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hden : ((1 : ℚ) / (N : ℚ)).den = N := by
    rw [one_div]; exact Rat.inv_natCast_den_of_pos (by omega)
  rw [mem_fareyPos_iff, Rat.mem_fareyFinset]
  refine ⟨⟨⟨by positivity, (div_le_one hN0).mpr (by linarith)⟩, by omega⟩, ?_⟩
  rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith

private lemma isConsecutiveFareyPos_zero_inv_nat {N : ℕ} (hN : 4 ≤ N) :
    IsConsecutiveFareyPos N (0 : ℚ) ((1 : ℚ) / (N : ℚ)) := by
  rw [isConsecutiveFareyPos_iff_mem_fareyPos]
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨zero_mem_fareyPos (by omega), inv_nat_mem_fareyPos hN, by positivity, ?_⟩
  intro h hh ⟨h0h, hh_lt⟩
  have hden_le : (h.den : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hh).1).2
  have hden_pos : (0 : ℚ) < (h.den : ℚ) := by exact_mod_cast h.pos
  have hnum_ge1 : (1 : ℚ) ≤ (h.num : ℚ) := by exact_mod_cast (Rat.num_pos.mpr h0h)
  have h_ge : (1 : ℚ) / (N : ℚ) ≤ h := by
    rw [← Rat.num_div_den h]
    exact le_trans ((div_le_div_iff₀ hN0 hden_pos).mpr (by linarith))
      (div_le_div_of_nonneg_right hnum_ge1 hden_pos.le)
  linarith

/-- On the first Farey arc `0 ≤ θ ≤ 2π / N` for `4 ≤ N`, the candidate boundary modulus has the
closed form `cos (π / N) / cos (θ - π / N)`. -/
theorem candidateModulus_first_arc {N : ℕ} (hN : 4 ≤ N) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi / N) :
    candidateModulus N θ = Real.cos (Real.pi / N) / Real.cos (θ - Real.pi / N) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpi := Real.pi_pos
  have hcos_piN_pos : 0 < Real.cos (Real.pi / N) := cos_pi_div_pos (by omega)
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · rw [candidateModulus_eq_one_of_mem le_rfl hpi.le (zero_mem_fareyPos (by omega)) (by simp)]
    simp [Real.cos_neg, hcos_piN_pos.ne']
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
    · have h2piN_le_pi : 2 * Real.pi / N ≤ Real.pi := by rw [div_le_iff₀ hN_pos]; nlinarith
      have hrx : (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) = (2 * Real.pi / N) / (2 * Real.pi) := by
        push_cast; field_simp [hpi.ne', hN_pos.ne']
      rw [candidateModulus_eq_one_of_mem (by positivity) h2piN_le_pi
        (inv_nat_mem_fareyPos hN) hrx]
      rw [show 2 * Real.pi / N - Real.pi / N = Real.pi / N by ring, div_self hcos_piN_pos.ne']
    · have hcons := isConsecutiveFareyPos_zero_inv_nat hN
      have hf_lt : ((0 : ℚ) : ℝ) < θ / (2 * Real.pi) := by
        simpa using div_pos hθ_pos (by positivity)
      have hg_gt : θ / (2 * Real.pi) < (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
        push_cast
        rw [div_lt_div_iff₀ (by positivity) hN_pos]
        linarith [(lt_div_iff₀ hN_pos).mp hθ_lt]
      have hmod := candidateModulus_eq_of_between (by omega : 3 ≤ N) hcons hf_lt hg_gt
      have hf_den : (0 : ℚ).den = 1 := rfl
      have hg_den : ((1 : ℚ) / (N : ℚ)).den = N := by
        rw [one_div]; exact Rat.inv_natCast_den_of_pos (by omega)
      have hg_num : ((1 : ℚ) / (N : ℚ)).num = 1 := by
        rw [one_div]; exact Rat.inv_natCast_num_of_pos (by omega)
      have horient : orientFareyPair (0 : ℚ) ((1 : ℚ) / (N : ℚ)) (θ / (2 * Real.pi)) =
          (0, 1, 1, N, θ / (2 * Real.pi)) := by
        rw [orientFareyPair_of_le (by rw [hf_den, hg_den]; omega), hf_den, hg_den, hg_num]
        rfl
      rw [hmod, horient]
      dsimp only
      have hm_eq : arcM N 1 = N := by simp [arcM_def]
      have h2pi_mul : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp [hpi.ne']
      have hA_eq : arcA 1 0 (2 * Real.pi * (θ / (2 * Real.pi))) = θ := by
        rw [h2pi_mul, arcA_def]; simp
      have hB_eq : arcB (arcM N 1) N 1 (2 * Real.pi * (θ / (2 * Real.pi))) =
          2 * Real.pi / N - θ := by
        rw [h2pi_mul, hm_eq, arcB_def]; push_cast; field_simp [hN_pos.ne']
      rw [hA_eq, hB_eq, hm_eq]
      have hB_pos : 0 < 2 * Real.pi / N - θ := by linarith
      have hAB_lt : θ + (2 * Real.pi / N - θ) < Real.pi := by
        have : 2 * Real.pi / N < Real.pi := by rw [div_lt_iff₀ hN_pos]; nlinarith
        linarith
      have hcos_shift_pos : 0 < Real.cos (θ - Real.pi / N) := by
        have hpiN_lt : Real.pi / N < Real.pi / 2 := by
          rw [div_lt_div_iff₀ hN_pos (by norm_num)]; nlinarith
        have h2piN : 2 * Real.pi / N = 2 * (Real.pi / N) := by ring
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [candidateRoot_eq_iff zero_lt_one (by omega) (by omega) hθ_pos hB_pos hAB_lt
        (div_nonneg hcos_piN_pos.le hcos_shift_pos.le)]
      rw [radialEqLHS_def, div_self hN_pos.ne', Real.rpow_one, pow_one, ← mul_add]
      have hsum_sin : Real.sin θ + Real.sin (2 * Real.pi / N - θ) =
          2 * Real.sin (Real.pi / N) * Real.cos (θ - Real.pi / N) := by
        have h1 : Real.sin θ = Real.sin (Real.pi / N + (θ - Real.pi / N)) :=
          congrArg Real.sin (by ring)
        have h2 : Real.sin (2 * Real.pi / N - θ) = Real.sin (Real.pi / N - (θ - Real.pi / N)) :=
          congrArg Real.sin (by ring)
        rw [h1, h2, Real.sin_add (Real.pi / N) (θ - Real.pi / N),
          Real.sin_sub (Real.pi / N) (θ - Real.pi / N)]
        ring
      have hAB_sin : Real.sin (θ + (2 * Real.pi / N - θ)) =
          2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) := by
        rw [show θ + (2 * Real.pi / N - θ) = 2 * (Real.pi / N) by ring, Real.sin_two_mul]
      rw [hsum_sin, hAB_sin]
      have hne : Real.cos (θ - Real.pi / N) ≠ 0 := hcos_shift_pos.ne'
      calc (Real.cos (Real.pi / N) / Real.cos (θ - Real.pi / N)) *
            (2 * Real.sin (Real.pi / N) * Real.cos (θ - Real.pi / N))
          = 2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) *
              (Real.cos (θ - Real.pi / N) / Real.cos (θ - Real.pi / N)) := by ring
        _ = 2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) := by
              rw [div_self hne, mul_one]

/-- At `θ = π / N` for `4 ≤ N`, `candidateModulus N (π / N) = cos (π / N)`. -/
theorem candidateModulus_pi_div {N : ℕ} (hN : 4 ≤ N) :
    candidateModulus N (Real.pi / N) = Real.cos (Real.pi / N) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  rw [candidateModulus_first_arc hN (div_nonneg Real.pi_pos.le hN_pos.le)
    (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hN_pos.le),
    sub_self, Real.cos_zero, div_one]

/-! ### Triangle Obstruction Remark (`N ≥ 4`) -/

private lemma even_card_of_neg_invol {E : Finset ℂ}
    (hneg : ∀ x ∈ E, -x ∈ E) (hzero : (0 : ℂ) ∉ E) : Even E.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hcard]
    · have hne : x ≠ -x := fun h ↦ hzero <| by
        have h2x : (2 : ℂ) * x = 0 := by linear_combination h
        exact ((mul_eq_zero.mp h2x).resolve_left two_ne_zero) ▸ hx
      set E' : Finset ℂ := (E.erase x).erase (-x)
      have hnx_in : -x ∈ E.erase x := Finset.mem_erase.mpr ⟨hne.symm, hneg x hx⟩
      have hcard' : E'.card + 2 = E.card := by
        have h1 : E'.card + 1 = (E.erase x).card := Finset.card_erase_add_one hnx_in
        have h2 : (E.erase x).card + 1 = E.card := Finset.card_erase_add_one hx
        omega
      have hE'_neg : ∀ y ∈ E', -y ∈ E' := fun y hy ↦ by
        simp only [E', Finset.mem_erase] at hy ⊢
        exact ⟨fun h ↦ hy.2.1 (by linear_combination -h),
          fun h ↦ hy.1 (by linear_combination -h), hneg y hy.2.2⟩
      have hE'_zero : (0 : ℂ) ∉ E' := fun h ↦
        hzero (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [← hcard, ← hcard']
      exact (ih E'.card (by omega) hE'_neg hE'_zero rfl).add even_two

/-- No convex polygon `P ⊆ ℂ` with at most `3` vertices and `0 ∈ interior P` is invariant under
multiplication by `-1`. This explains why the assumption `N ≥ 4` is necessary in the negative real
direction. -/
theorem no_neg_invariant_triangle_zero_mem_interior :
    ¬ ∃ P : Set ℂ, Convex.IsPolytope P ∧ (0 : ℂ) ∈ interior P ∧
      (P.extremePoints ℝ).ncard ≤ 3 ∧ ((-1 : ℂ) • P) ⊆ P := by
  classical
  rintro ⟨P, hpoly, h0, hcard, hinv⟩
  have hneg_mem : ∀ x ∈ P, -x ∈ P := fun x hx ↦ by simpa using hinv ⟨x, hx, rfl⟩
  have hneg_ext : ∀ x ∈ P.extremePoints ℝ, -x ∈ P.extremePoints ℝ := by
    intro x hx
    refine ⟨hneg_mem x hx.1, ?_⟩
    rintro y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg_x : x ∈ openSegment ℝ (-y) (-z) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hneg_comb : a • (-y) + b • (-z) = -(a • y + b • z) := by
        rw [smul_neg, smul_neg, neg_add_rev]; abel
      rw [hneg_comb, hcomb, neg_neg]
    have hny : -y = x := hx.2 (hneg_mem y hy) (hneg_mem z hz) hseg_x
    linear_combination -hny
  have h0_not_ext : (0 : ℂ) ∉ P.extremePoints ℝ := by
    intro h0ext
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let u : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hu_mem : u ∈ P := hball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    have hseg : (0 : ℂ) ∈ openSegment ℝ u (-u) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_neg]⟩
    have hu0 : u = 0 := h0ext.2 hu_mem (hneg_mem u hu_mem) hseg
    have hε0 : ε / 2 = 0 := by exact_mod_cast (show ((ε / 2 : ℝ) : ℂ) = 0 from hu0)
    linarith
  have hfin : (P.extremePoints ℝ).Finite := by
    obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
    exact S.finite_toSet.subset (hS ▸ extremePoints_convexHull_subset)
  set E : Finset ℂ := hfin.toFinset
  have hE_card : E.card = (P.extremePoints ℝ).ncard := by
    rw [← Set.ncard_coe_finset E]; congr 1; exact hfin.coe_toFinset
  have hE_even : Even E.card := even_card_of_neg_invol
    (fun x hx ↦ hfin.mem_toFinset.mpr (hneg_ext x (hfin.mem_toFinset.mp hx)))
    (fun h ↦ h0_not_ext (hfin.mem_toFinset.mp h))
  have hP_hull : P = convexHull ℝ (P.extremePoints ℝ) := by
    have hcl := closure_convexHull_extremePoints hpoly.isCompact hpoly.convex
    rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, eq_comm] at hcl
  obtain ⟨k, hk⟩ := hE_even
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
  · have hE_empty : E = ∅ := Finset.card_eq_zero.mp (by omega)
    have hext_empty : P.extremePoints ℝ = ∅ := by
      rw [← hfin.coe_toFinset]; simpa [E] using congrArg ((↑) : Finset ℂ → Set ℂ) hE_empty
    have h0P : (0 : ℂ) ∈ P := interior_subset h0
    rw [hP_hull, hext_empty, convexHull_empty] at h0P
    exact h0P
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hnv : -v ∈ E := hfin.mem_toFinset.mpr (hneg_ext v (hfin.mem_toFinset.mp hv))
    have hv_ne0 : v ≠ 0 := fun h ↦ h0_not_ext (hfin.mem_toFinset.mp (h ▸ hv))
    have hv_ne_nv : v ≠ -v := fun h ↦
      hv_ne0 ((mul_eq_zero.mp (show (2 : ℂ) * v = 0 by linear_combination h)).resolve_left
        two_ne_zero)
    have hpair_sub : ({v, -v} : Finset ℂ) ⊆ E := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · rwa [Finset.mem_singleton.mp hx']
    have hpair_card : ({v, -v} : Finset ℂ).card = 2 := Finset.card_pair hv_ne_nv
    have hE_eq : E = {v, -v} := (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
    have hP_sub_span : P ⊆ (Submodule.span ℝ ({v} : Set ℂ) : Set ℂ) := by
      rw [hP_hull]
      refine convexHull_min ?_ (Submodule.span ℝ ({v} : Set ℂ)).convex
      intro x hx
      have hxE : x ∈ ({v, -v} : Finset ℂ) := hE_eq ▸ hfin.mem_toFinset.mpr hx
      rcases Finset.mem_insert.mp hxE with hx_eq | hx'
      · rw [hx_eq]; exact Submodule.subset_span (Set.mem_singleton v)
      · rw [Finset.mem_singleton.mp hx']
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton v))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let w : ℂ := Complex.I * v
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mul_ne_zero Complex.I_ne_zero hv_ne0)
    let t : ℝ := ε / (2 * ‖w‖)
    have ht_pos : 0 < t := by positivity
    have htw_span : t • w ∈ Submodule.span ℝ ({v} : Set ℂ) := hP_sub_span (hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; field_simp [hw_norm_pos.ne']; linarith))
    have hw_span : w ∈ Submodule.span ℝ ({v} : Set ℂ) := by
      have h := Submodule.smul_mem _ t⁻¹ htw_span
      rwa [inv_smul_smul₀ ht_pos.ne'] at h
    rcases Submodule.mem_span_singleton.mp hw_span with ⟨c, hc⟩
    have hI_eq : (c : ℂ) = Complex.I :=
      mul_right_cancel₀ hv_ne0 (by simpa [w, Complex.real_smul] using hc)
    have him := congrArg Complex.im hI_eq
    simp at him

end Papers.arxiv_2609_26058
