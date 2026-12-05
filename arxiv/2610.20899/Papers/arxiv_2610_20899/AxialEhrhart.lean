module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Papers.arxiv_2610_20899.AxialTriangleCount

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ehrhart Polynomials, Reciprocity, and Stars and Bars for Axial Triangles

This module formalizes the Ehrhart theory of axial triangles in `ℝ³`, Ehrhart–Macdonald
reciprocity for relative interiors of axial triangles, unit axial triangle binomial counts, and
weak/positive stars-and-bars identities from Aldrich, Gulbrandsen, and Keddy (`arXiv:2610.20899`)
under standard Lean axioms:

- **Axial-triangle Ehrhart theory**: `axialTriangleSet`, `affineDim_axialTriangleSet`,
  `ehrCount_axialTriangleSet_eq_denumerant`, `ehrCount_axialTriangleSet`,
  `hasEhrhartRationalSeries_axialTriangleSet`, `hStarPoly_axialTriangleSet`.
- **Relative-interior counts and Ehrhart–Macdonald reciprocity**: `axialTriangleRelIntSet`,
  `ehrCount_axialTriangleRelIntSet_eq_ncard_pos`, `ehrCount_axialTriangleRelIntSet_eq_denumerant`,
  `ehrCount_axialTriangleRelIntSet_reciprocity`, `one_sub_X_pow_mul_axialTriangleRelIntSet_series`.
- **Unit axial triangle and stars-and-bars identities**: `ehrCount_unitAxialTriangle`,
  `ehrCount_unitAxialTriangle_real`, `ehrCount_unitAxialTriangleRelInt`,
  `ehrCount_unitAxialTriangleRelInt_real`, `denumerant_ones`, `ncard_pos_sum_eq_choose`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Section 3.1:
Remark 3.3 (`L648-654`), Ehrhart–Macdonald reciprocity (`L656-668`),
Example 3.4 (`L669-678`), and stars and bars (`L679-687`).
-/

public section

namespace Papers.arxiv_2610_20899

open Set MeasureTheory EuclideanGeometry AlgebraicGeometry LatticePolytope
open PaperLib.EuclideanLattice (stdIntLattice mem_stdIntLattice_iff)
open scoped Pointwise Polynomial

private lemma one_sub_X_pow_three_mul_quad_series (A B : ℝ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 *
      PowerSeries.mk (fun t : ℕ ↦ (t : ℝ) ^ 2 * A + (t : ℝ) * B + 1) =
      ((Polynomial.C 1 + Polynomial.C (A + B - 2) * Polynomial.X +
        Polynomial.C (A - B + 1) * Polynomial.X ^ 2 : ℝ[X]) : PowerSeries ℝ) := by
  have hcub : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 =
      1 - PowerSeries.C 3 * PowerSeries.X ^ 1 + PowerSeries.C 3 * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3 := by
    simp only [map_ofNat, pow_one]; ring
  rw [hcub]
  ext q
  rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, sub_mul, add_mul, sub_mul, one_mul,
    mul_assoc, mul_assoc, map_sub, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  simp_rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rcases q with _ | _ | _ | k
  · simp
  · norm_num; ring
  · norm_num; ring
  · rw [show k + 1 + 1 + 1 = k + 3 by omega]
    simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      ↓reduceIte, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
    push_cast; ring

private lemma quad_poly_natDegree_le_two (c₀ c₁ c₂ : ℝ) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2).natDegree ≤ 2 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | norm_num

/-! ### Section 1: Ehrhart Polynomials & Ehrhart–Macdonald Reciprocity for Axial Triangles -/

/-- The axial triangle `conv {(a, 0, 0), (0, b, 0), (0, 0, c)}` embedded in `Fin 3 → ℝ`. -/
noncomputable def axialTriangleSet (a b c : ℤ) : Set (Fin 3 → ℝ) :=
  {x | WithLp.toLp 2 x ∈ axialTriangle a b c}

/-- Definitional unfolding of `axialTriangleSet`. -/
theorem axialTriangleSet_def (a b c : ℤ) :
    axialTriangleSet a b c = {x | WithLp.toLp 2 x ∈ axialTriangle a b c} := by rfl

/-- Membership equivalence between `axialTriangleSet` and `axialTriangle`. -/
theorem mem_axialTriangleSet_iff_axialTriangle {a b c : ℤ} {x : Fin 3 → ℝ} :
    x ∈ axialTriangleSet a b c ↔ WithLp.toLp 2 x ∈ axialTriangle a b c := by rfl

/-- Barycentric membership characterization for `axialTriangleSet`. -/
@[simp, grind =] theorem mem_axialTriangleSet_iff {a b c : ℤ} {x : Fin 3 → ℝ} :
    x ∈ axialTriangleSet a b c ↔
      ∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
        x 0 = t₀ * (a : ℝ) ∧ x 1 = t₁ * (b : ℝ) ∧ x 2 = t₂ * (c : ℝ) := by
  rw [mem_axialTriangleSet_iff_axialTriangle, mem_axialTriangle_iff]

/-- Every `axialTriangleSet a b c` is nonempty. -/
theorem axialTriangleSet_nonempty (a b c : ℤ) : (axialTriangleSet a b c).Nonempty :=
  ⟨![(a : ℝ), 0, 0], mem_axialTriangleSet_iff_axialTriangle.mpr <| by
    rw [axialTriangle_def]
    exact subset_convexHull ℝ _ ⟨0, by ext i; fin_cases i <;> simp⟩⟩

/-- Every `axialTriangleSet a b c` is bounded in `Fin 3 → ℝ`. -/
theorem isBounded_axialTriangleSet (a b c : ℤ) : Bornology.IsBounded (axialTriangleSet a b c) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mp
    (isCompact_axialTriangle a b c).isBounded
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)).mpr ⟨max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro i
  have hnorm : ‖WithLp.toLp 2 x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR (mem_axialTriangleSet_iff_axialTriangle.mp hx)
  exact (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans (hnorm.trans (le_max_left R 0))

/-- Every `axialTriangleSet a b c` is convex over `ℝ`. -/
theorem convex_axialTriangleSet (a b c : ℤ) : Convex ℝ (axialTriangleSet a b c) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  rw [axialTriangleSet_def]
  exact (convex_axialTriangle a b c).linear_preimage L

/-- For nonzero `a, b, c : ℤ`, `axialTriangleSet a b c` has affine dimension `2`. -/
theorem affineDim_axialTriangleSet {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    affineDim (axialTriangleSet a b c) = 2 := by
  have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0 / (a : ℝ) + v 1 / (b : ℝ) + v 2 / (c : ℝ)
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : affineDim (axialTriangleSet a b c) ≤ 2 := by
    have hsub : vectorSpan ℝ (axialTriangleSet a b c) ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
      have hx' := (mem_axialTriangle_iff_of_ne_zero ha hb hc).mp
        (mem_axialTriangleSet_iff_axialTriangle.mp hx)
      have hy' := (mem_axialTriangle_iff_of_ne_zero ha hb hc).mp
        (mem_axialTriangleSet_iff_axialTriangle.mp hy)
      change (x 0 / a + x 1 / b + x 2 / c) - (y 0 / a + y 1 / b + y 2 / c) = 0
      rw [hx'.2.2.2, hy'.2.2.2, sub_self]
    have hrange : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
      ⟨r • ![(a : ℝ), 0, 0], by simp [φ, mul_div_cancel_right₀ _ ha']⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    rw [affineDim_def]
    exact (Submodule.finrank_mono hsub).trans (by omega)
  have hge : 2 ≤ affineDim (axialTriangleSet a b c) := by
    let v0 : Fin 3 → ℝ := ![(a : ℝ), 0, 0]
    let v1 : Fin 3 → ℝ := ![0, (b : ℝ), 0]
    let v2 : Fin 3 → ℝ := ![0, 0, (c : ℝ)]
    have hv0 : v0 ∈ axialTriangleSet a b c := mem_axialTriangleSet_iff_axialTriangle.mpr <| by
      rw [axialTriangle_def]; exact subset_convexHull ℝ _ ⟨0, by ext i; fin_cases i <;> simp [v0]⟩
    have hv1 : v1 ∈ axialTriangleSet a b c := mem_axialTriangleSet_iff_axialTriangle.mpr <| by
      rw [axialTriangle_def]; exact subset_convexHull ℝ _ ⟨1, by ext i; fin_cases i <;> simp [v1]⟩
    have hv2 : v2 ∈ axialTriangleSet a b c := mem_axialTriangleSet_iff_axialTriangle.mpr <| by
      rw [axialTriangle_def]; exact subset_convexHull ℝ _ ⟨2, by ext i; fin_cases i <;> simp [v2]⟩
    let u : Fin 2 → vectorSpan ℝ (axialTriangleSet a b c) :=
      ![⟨v1 - v0, vsub_mem_vectorSpan ℝ hv1 hv0⟩, ⟨v2 - v0, vsub_mem_vectorSpan ℝ hv2 hv0⟩]
    have hu_indep : LinearIndependent ℝ u := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hf1 := congrArg (fun q : vectorSpan ℝ (axialTriangleSet a b c) ↦ (q : Fin 3 → ℝ) 1) hf
      have hf2 := congrArg (fun q : vectorSpan ℝ (axialTriangleSet a b c) ↦ (q : Fin 3 → ℝ) 2) hf
      simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, u, v0, v1, v2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, sub_zero,
        mul_zero, add_zero, zero_add] at hf1 hf2
      have h0 : f 0 = 0 := (mul_eq_zero.mp hf1).resolve_right hb'
      have h1 : f 1 = 0 := (mul_eq_zero.mp hf2).resolve_right hc'
      intro i; fin_cases i <;> assumption
    simpa [affineDim_def] using hu_indep.fintype_card_le_finrank
  exact le_antisymm hle hge

private lemma latticeSet_axialTriangleSet_eq_image {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]
    f '' latticeSet (axialTriangleSet a b c) t =
      (stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        axialTriangle (t * a) (t * b) (t * c) := by
  have ha' := Nat.mul_pos ht ha; have hb' := Nat.mul_pos ht hb; have hc' := Nat.mul_pos ht hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  intro f; ext p
  simp only [Set.mem_image, mem_latticeSet, Set.mem_smul_set,
    mem_axialTriangleSet_iff_axialTriangle, Set.mem_inter_iff, SetLike.mem_coe,
    mem_stdIntLattice_iff]
  constructor
  · rintro ⟨z, ⟨x, hx, htx⟩, rfl⟩
    refine ⟨fun i ↦ by fin_cases i; exacts [⟨z 0, by simp [f]⟩, ⟨z 1, by simp [f]⟩,
      ⟨z 2, by simp [f]⟩], ?_⟩
    rw [mem_axialTriangle_iff_nonneg ha hb hc] at hx; simp only [Nat.cast_mul] at hx
    rw [show axialTriangle ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
        axialTriangle ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ) ((t * c : ℕ) : ℤ) by
      push_cast; rfl, mem_axialTriangle_iff_nonneg ha' hb' hc']
    have h0 : (z 0 : ℝ) = (t : ℝ) * x 0 := (congrFun htx 0).symm
    have h1 : (z 1 : ℝ) = (t : ℝ) * x 1 := (congrFun htx 1).symm
    have h2 : (z 2 : ℝ) = (t : ℝ) * x 2 := (congrFun htx 2).symm
    refine ⟨by simp [f, h0, mul_nonneg ht_pos.le hx.1],
      by simp [f, h1, mul_nonneg ht_pos.le hx.2.1],
      by simp [f, h2, mul_nonneg ht_pos.le hx.2.2.1], ?_⟩
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2]
    push_cast; linear_combination (t : ℝ) ^ 3 * hx.2.2.2
  · rintro ⟨hp_int, hp_tri⟩
    obtain ⟨z0, hz0⟩ := hp_int 0; obtain ⟨z1, hz1⟩ := hp_int 1; obtain ⟨z2, hz2⟩ := hp_int 2
    let z : Fin 3 → ℤ := ![z0, z1, z2]
    have hfp : f z = p := by ext i; fin_cases i <;> simp [f, z, hz0, hz1, hz2]
    rw [← hfp, show axialTriangle ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
        axialTriangle ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ) ((t * c : ℕ) : ℤ) by
      push_cast; rfl, mem_axialTriangle_iff_nonneg ha' hb' hc'] at hp_tri
    refine ⟨z, ⟨fun i ↦ (z i : ℝ) / (t : ℝ), ?_, funext fun i ↦ mul_div_cancel₀ _ ht_pos.ne'⟩,
      hfp⟩
    rw [mem_axialTriangle_iff_nonneg ha hb hc]
    refine ⟨div_nonneg hp_tri.1 ht_pos.le, div_nonneg hp_tri.2.1 ht_pos.le,
      div_nonneg hp_tri.2.2.1 ht_pos.le, ?_⟩
    have hf0 : (f z).ofLp 0 = (z 0 : ℝ) := rfl
    have hf1 : (f z).ofLp 1 = (z 1 : ℝ) := rfl
    have hf2 : (f z).ofLp 2 = (z 2 : ℝ) := rfl
    have heq_tri := hp_tri.2.2.2; rw [hf0, hf1, hf2] at heq_tri
    have hmul : (t : ℝ) ^ 3 * (((b * c : ℕ) : ℝ) * ((z 0 : ℝ) / t) +
        ((a * c : ℕ) : ℝ) * ((z 1 : ℝ) / t) + ((a * b : ℕ) : ℝ) * ((z 2 : ℝ) / t)) =
        (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) := by
      have h3 : (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) =
          ((t * a * (t * b) * (t * c) : ℕ) : ℝ) := by push_cast; ring
      rw [h3, ← heq_tri]; push_cast; field_simp [ht_pos.ne']
    exact mul_left_cancel₀ (pow_ne_zero 3 ht_pos.ne') hmul

/-- For `0 < a, b, c : ℕ` and `1 ≤ t`, `ehrCount (axialTriangleSet a b c) t` equals the denumerant
`Nat.denumerant ![t ^ 2 * b * c, t ^ 2 * a * c, t ^ 2 * a * b] (t ^ 3 * a * b * c)`. -/
theorem ehrCount_axialTriangleSet_eq_denumerant {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    ehrCount (axialTriangleSet a b c) t =
      Nat.denumerant ![t ^ 2 * b * c, t ^ 2 * a * c, t ^ 2 * a * b] (t ^ 3 * a * b * c) := by
  let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]
  have hf_inj : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) hxy
    fin_cases i <;> exact Int.cast_injective hi
  have himg := latticeSet_axialTriangleSet_eq_image ha hb hc ht
  rw [show axialTriangle ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
      axialTriangle ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ) ((t * c : ℕ) : ℤ) by
    push_cast; rfl] at himg
  rw [ehrCount_def, ← Set.ncard_image_of_injective _ hf_inj, himg,
    ncard_axialTriangle_inter_stdIntLattice_eq_denumerant
      (Nat.mul_pos ht ha) (Nat.mul_pos ht hb) (Nat.mul_pos ht hc)]
  congr 1
  · ext i; fin_cases i <;> simp <;> ring
  · push_cast; ring

/-- Ehrhart polynomial of an axial triangle: for `0 < a, b, c : ℕ` and all `t : ℕ`,
`(ehrCount (axialTriangleSet a b c) t : ℝ)` equals
`t ^ 2 * gcd(bc, ac, ab) / 2 + t * (gcd(a, b) + gcd(a, c) + gcd(b, c)) / 2 + 1`. -/
theorem ehrCount_axialTriangleSet {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℕ) :
    (ehrCount (axialTriangleSet a b c) t : ℝ) =
      (t : ℝ) ^ 2 * (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2 +
        (t : ℝ) * ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [ehrCount_zero (axialTriangleSet_nonempty a b c)]; norm_num
  · rw [ehrCount_axialTriangleSet_eq_denumerant ha hb hc ht]
    have hden := denumerant_axial_plane (Nat.mul_pos ht ha) (Nat.mul_pos ht hb)
      (Nat.mul_pos ht hc)
    have hden' : Nat.denumerant ![t * b * (t * c), t * a * (t * c), t * a * (t * b)]
        (((t * a : ℕ) : ℤ) * (t * b : ℕ) * (t * c : ℕ)) =
        Nat.denumerant ![t ^ 2 * b * c, t ^ 2 * a * c, t ^ 2 * a * b] (t ^ 3 * a * b * c) := by
      congr 1
      · ext i; fin_cases i <;> simp <;> ring
      · push_cast; ring
    rw [hden'] at hden; rw [hden]
    have hg1 : Nat.gcd (t * b * (t * c)) (Nat.gcd (t * a * (t * c)) (t * a * (t * b))) =
        t ^ 2 * Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) := by
      rw [show t * b * (t * c) = t ^ 2 * (b * c) by ring,
        show t * a * (t * c) = t ^ 2 * (a * c) by ring,
        show t * a * (t * b) = t ^ 2 * (a * b) by ring,
        Nat.gcd_mul_left, Nat.gcd_mul_left]
    rw [hg1, Nat.gcd_mul_left t a b, Nat.gcd_mul_left t a c, Nat.gcd_mul_left t b c]
    push_cast; ring

private lemma one_sub_X_pow_mul_ehrhartSeries_axialTriangleSet {a b c : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    let A : ℝ := (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2
    let B : ℝ := ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 + 1) * ehrhartSeries (axialTriangleSet a b c) =
      ((Polynomial.C 1 + Polynomial.C (A + B - 2) * Polynomial.X +
        Polynomial.C (A - B + 1) * Polynomial.X ^ 2 : ℝ[X]) : PowerSeries ℝ) := by
  intro A B
  have hehr : ehrhartSeries (axialTriangleSet a b c) =
      PowerSeries.mk (fun t : ℕ ↦ (t : ℝ) ^ 2 * A + (t : ℝ) * B + 1) := by
    ext t
    rw [coeff_ehrhartSeries, PowerSeries.coeff_mk, ehrCount_axialTriangleSet ha hb hc t]
    dsimp [A, B]; ring
  rw [hehr]; exact one_sub_X_pow_three_mul_quad_series A B

/-- The axial triangle `axialTriangleSet a b c` has a rational Ehrhart series for all
`0 < a, b, c : ℕ`. -/
theorem hasEhrhartRationalSeries_axialTriangleSet {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : HasEhrhartRationalSeries (axialTriangleSet a b c) :=
  hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_axialTriangleSet (by omega) (by omega) (by omega))
    (quad_poly_natDegree_le_two _ _ _)
    (one_sub_X_pow_mul_ehrhartSeries_axialTriangleSet ha hb hc)

/-- Explicit intrinsic $h^*$-polynomial of `axialTriangleSet a b c` for `0 < a, b, c : ℕ`. -/
theorem hStarPoly_axialTriangleSet {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let A : ℝ := (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2
    let B : ℝ := ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2
    hStarPoly (axialTriangleSet a b c) =
      Polynomial.C 1 + Polynomial.C (A + B - 2) * Polynomial.X +
        Polynomial.C (A - B + 1) * Polynomial.X ^ 2 :=
  hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_axialTriangleSet (by omega) (by omega) (by omega))
    (quad_poly_natDegree_le_two _ _ _)
    (one_sub_X_pow_mul_ehrhartSeries_axialTriangleSet ha hb hc)

/-- The relative interior `axialTriangleRelInterior a b c` embedded in `Fin 3 → ℝ`. -/
noncomputable def axialTriangleRelIntSet (a b c : ℤ) : Set (Fin 3 → ℝ) :=
  {x | WithLp.toLp 2 x ∈ axialTriangleRelInterior a b c}

/-- Definitional unfolding of `axialTriangleRelIntSet`. -/
theorem axialTriangleRelIntSet_def (a b c : ℤ) :
    axialTriangleRelIntSet a b c =
      {x | WithLp.toLp 2 x ∈ axialTriangleRelInterior a b c} := by rfl

/-- Membership equivalence between `axialTriangleRelIntSet` and `axialTriangleRelInterior`. -/
theorem mem_axialTriangleRelIntSet_iff_relInterior {a b c : ℤ} {x : Fin 3 → ℝ} :
    x ∈ axialTriangleRelIntSet a b c ↔
      WithLp.toLp 2 x ∈ axialTriangleRelInterior a b c := by rfl

/-- Membership characterization for `axialTriangleRelIntSet`. -/
@[simp, grind =] theorem mem_axialTriangleRelIntSet_iff {a b c : ℤ} {x : Fin 3 → ℝ} :
    x ∈ axialTriangleRelIntSet a b c ↔
      (∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
        x 0 = t₀ * (a : ℝ) ∧ x 1 = t₁ * (b : ℝ) ∧ x 2 = t₂ * (c : ℝ)) ∧
      WithLp.toLp 2 x ∉ segment ℝ !₂[(a : ℝ), 0, 0] !₂[0, (b : ℝ), 0] ∧
      WithLp.toLp 2 x ∉ segment ℝ !₂[0, (b : ℝ), 0] !₂[0, 0, (c : ℝ)] ∧
      WithLp.toLp 2 x ∉ segment ℝ !₂[0, 0, (c : ℝ)] !₂[(a : ℝ), 0, 0] := by
  rw [mem_axialTriangleRelIntSet_iff_relInterior, mem_axialTriangleRelInterior_iff]

private lemma latticeSet_axialTriangleRelIntSet_eq_image {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]
    f '' latticeSet (axialTriangleRelIntSet a b c) t =
      (stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        axialTriangleRelInterior (t * a) (t * b) (t * c) := by
  have ha' := Nat.mul_pos ht ha; have hb' := Nat.mul_pos ht hb; have hc' := Nat.mul_pos ht hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  intro f; ext p
  simp only [Set.mem_image, mem_latticeSet, Set.mem_smul_set,
    mem_axialTriangleRelIntSet_iff_relInterior, Set.mem_inter_iff, SetLike.mem_coe,
    mem_stdIntLattice_iff]
  constructor
  · rintro ⟨z, ⟨x, hx, htx⟩, rfl⟩
    refine ⟨fun i ↦ by fin_cases i; exacts [⟨z 0, by simp [f]⟩, ⟨z 1, by simp [f]⟩,
      ⟨z 2, by simp [f]⟩], ?_⟩
    rw [mem_axialTriangleRelInterior_iff_pos ha hb hc,
      mem_axialTriangle_iff_nonneg ha hb hc] at hx
    simp only [Nat.cast_mul] at hx
    rw [show axialTriangleRelInterior ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
        axialTriangleRelInterior ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ)
          ((t * c : ℕ) : ℤ) by push_cast; rfl,
      mem_axialTriangleRelInterior_iff_pos ha' hb' hc',
      mem_axialTriangle_iff_nonneg ha' hb' hc']
    have h0 : (z 0 : ℝ) = (t : ℝ) * x 0 := (congrFun htx 0).symm
    have h1 : (z 1 : ℝ) = (t : ℝ) * x 1 := (congrFun htx 1).symm
    have h2 : (z 2 : ℝ) = (t : ℝ) * x 2 := (congrFun htx 2).symm
    refine ⟨⟨by simp [f, h0, mul_nonneg ht_pos.le hx.1.1],
      by simp [f, h1, mul_nonneg ht_pos.le hx.1.2.1],
      by simp [f, h2, mul_nonneg ht_pos.le hx.1.2.2.1], ?_⟩,
      by simp [f, h0, mul_pos ht_pos hx.2.1],
      by simp [f, h1, mul_pos ht_pos hx.2.2.1],
      by simp [f, h2, mul_pos ht_pos hx.2.2.2]⟩
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2]
    push_cast; linear_combination (t : ℝ) ^ 3 * hx.1.2.2.2
  · rintro ⟨hp_int, hp_int_tri⟩
    obtain ⟨z0, hz0⟩ := hp_int 0; obtain ⟨z1, hz1⟩ := hp_int 1; obtain ⟨z2, hz2⟩ := hp_int 2
    let z : Fin 3 → ℤ := ![z0, z1, z2]
    have hfp : f z = p := by ext i; fin_cases i <;> simp [f, z, hz0, hz1, hz2]
    rw [← hfp,
      show axialTriangleRelInterior ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
        axialTriangleRelInterior ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ)
          ((t * c : ℕ) : ℤ) by push_cast; rfl,
      mem_axialTriangleRelInterior_iff_pos ha' hb' hc',
      mem_axialTriangle_iff_nonneg ha' hb' hc'] at hp_int_tri
    refine ⟨z, ⟨fun i ↦ (z i : ℝ) / (t : ℝ), ?_, funext fun i ↦ mul_div_cancel₀ _ ht_pos.ne'⟩,
      hfp⟩
    rw [mem_axialTriangleRelInterior_iff_pos ha hb hc, mem_axialTriangle_iff_nonneg ha hb hc]
    refine ⟨⟨div_nonneg hp_int_tri.1.1 ht_pos.le, div_nonneg hp_int_tri.1.2.1 ht_pos.le,
      div_nonneg hp_int_tri.1.2.2.1 ht_pos.le, ?_⟩,
      div_pos hp_int_tri.2.1 ht_pos, div_pos hp_int_tri.2.2.1 ht_pos,
      div_pos hp_int_tri.2.2.2 ht_pos⟩
    have hf0 : (f z).ofLp 0 = (z 0 : ℝ) := rfl
    have hf1 : (f z).ofLp 1 = (z 1 : ℝ) := rfl
    have hf2 : (f z).ofLp 2 = (z 2 : ℝ) := rfl
    have heq_tri := hp_int_tri.1.2.2.2; rw [hf0, hf1, hf2] at heq_tri
    have hmul : (t : ℝ) ^ 3 * (((b * c : ℕ) : ℝ) * ((z 0 : ℝ) / t) +
        ((a * c : ℕ) : ℝ) * ((z 1 : ℝ) / t) + ((a * b : ℕ) : ℝ) * ((z 2 : ℝ) / t)) =
        (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) := by
      have h3 : (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) =
          ((t * a * (t * b) * (t * c) : ℕ) : ℝ) := by push_cast; ring
      rw [h3, ← heq_tri]; push_cast; field_simp [ht_pos.ne']
    exact mul_left_cancel₀ (pow_ne_zero 3 ht_pos.ne') hmul

/-- For `0 < a, b, c : ℕ` and `1 ≤ t`, `ehrCount (axialTriangleRelIntSet a b c) t` counts the
positive integer solutions to `(b * c) * x 0 + (a * c) * x 1 + (a * b) * x 2 = t * a * b * c`. -/
theorem ehrCount_axialTriangleRelIntSet_eq_ncard_pos {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    ehrCount (axialTriangleRelIntSet a b c) t =
      {x : Fin 3 → ℕ | (∀ i, 1 ≤ x i) ∧
        (b * c) * x 0 + (a * c) * x 1 + (a * b) * x 2 = t * a * b * c}.ncard := by
  let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]
  have hf_inj : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) hxy
    fin_cases i <;> exact Int.cast_injective hi
  have himg := latticeSet_axialTriangleRelIntSet_eq_image ha hb hc ht
  rw [show axialTriangleRelInterior ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
      axialTriangleRelInterior ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ)
        ((t * c : ℕ) : ℤ) by push_cast; rfl] at himg
  rw [ehrCount_def, ← Set.ncard_image_of_injective _ hf_inj, himg,
    ncard_axialTriangleRelInterior_inter_stdIntLattice_eq_denumerant
      (Nat.mul_pos ht ha) (Nat.mul_pos ht hb) (Nat.mul_pos ht hc)]
  have ht2 : (0 : ℤ) < ((t ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos ht 2
  rw [Nat.denumerant_pos_fin_three_eq, Nat.denumerant_eq_natCard, Nat.denumerant_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  have hLHS : ((t : ℤ) * b * (t * c)) * (x 0 : ℤ) + ((t : ℤ) * a * (t * c)) * (x 1 : ℤ) +
      ((t : ℤ) * a * (t * b)) * (x 2 : ℤ) =
      (t : ℤ) ^ 2 * ((b : ℤ) * c * x 0 + a * c * x 1 + a * b * x 2) := by ring
  have hRHS : (t : ℤ) * a * (t * b) * (t * c) - t * b * (t * c) - t * a * (t * c) -
      t * a * (t * b) =
      (t : ℤ) ^ 2 * ((t : ℤ) * a * b * c - b * c - a * c - a * b) := by ring
  have ht2' : (t : ℤ) ^ 2 ≠ 0 := by exact_mod_cast ht2.ne'
  rw [hLHS, hRHS, mul_right_inj' ht2']

/-- For `0 < a, b, c : ℕ` and `1 ≤ t`, `ehrCount (axialTriangleRelIntSet a b c) t` equals
`Nat.denumerant ![b * c, a * c, a * b] ((t : ℤ) * a * b * c - b * c - a * c - a * b)`. -/
theorem ehrCount_axialTriangleRelIntSet_eq_denumerant {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    ehrCount (axialTriangleRelIntSet a b c) t =
      Nat.denumerant ![b * c, a * c, a * b] ((t : ℤ) * a * b * c - b * c - a * c - a * b) := by
  rw [ehrCount_axialTriangleRelIntSet_eq_ncard_pos ha hb hc ht, Nat.denumerant_pos_fin_three_eq]
  congr 1

/-- Ehrhart--Macdonald reciprocity for axial triangles: for `0 < a, b, c : ℕ` and `1 ≤ t`,
evaluating the Ehrhart polynomial of `axialTriangleSet a b c` at `-t` equals
`ehrCount (axialTriangleRelIntSet a b c) t`. -/
theorem ehrCount_axialTriangleRelIntSet_reciprocity {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 1 ≤ t) :
    (ehrCount (axialTriangleRelIntSet a b c) t : ℝ) =
      (-(t : ℝ)) ^ 2 * (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2 +
        (-(t : ℝ)) * ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
  let f : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]
  have hf_inj : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) hxy
    fin_cases i <;> exact Int.cast_injective hi
  have himg := latticeSet_axialTriangleRelIntSet_eq_image ha hb hc ht
  rw [show axialTriangleRelInterior ((t : ℤ) * a) ((t : ℤ) * b) ((t : ℤ) * c) =
      axialTriangleRelInterior ((t * a : ℕ) : ℤ) ((t * b : ℕ) : ℤ)
        ((t * c : ℕ) : ℤ) by push_cast; rfl] at himg
  rw [ehrCount_def, ← Set.ncard_image_of_injective _ hf_inj, himg,
    ncard_axialTriangleRelInterior_inter_stdIntLattice
      (Nat.mul_pos ht ha) (Nat.mul_pos ht hb) (Nat.mul_pos ht hc)]
  have hg1 : Nat.gcd (t * b * (t * c)) (Nat.gcd (t * a * (t * c)) (t * a * (t * b))) =
      t ^ 2 * Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) := by
    rw [show t * b * (t * c) = t ^ 2 * (b * c) by ring,
      show t * a * (t * c) = t ^ 2 * (a * c) by ring,
      show t * a * (t * b) = t ^ 2 * (a * b) by ring,
      Nat.gcd_mul_left, Nat.gcd_mul_left]
  rw [hg1, Nat.gcd_mul_left t a b, Nat.gcd_mul_left t a c, Nat.gcd_mul_left t b c]
  push_cast; ring

/-- Link between relative-interior axial-triangle lattice counts and the general algebraic
Ehrhart--Macdonald reciprocity identity `LatticePolytope.one_sub_X_pow_mul_neg_eval_series`. -/
theorem one_sub_X_pow_mul_axialTriangleRelIntSet_series {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim (axialTriangleSet a b c) + 1) *
        PowerSeries.mk
          (fun t : ℕ ↦ if t = 0 then 0 else (ehrCount (axialTriangleRelIntSet a b c) t : ℝ)) =
      ((Polynomial.X * (hStarPoly (axialTriangleSet a b c)).reflect
        (affineDim (axialTriangleSet a b c)) : ℝ[X]) : PowerSeries ℝ) := by
  let A : ℝ := (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2
  let B : ℝ := ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2
  let p : ℝ[X] :=
    Polynomial.C 1 + Polynomial.C B * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
  have hdim : affineDim (axialTriangleSet a b c) = 2 :=
    affineDim_axialTriangleSet (by omega) (by omega) (by omega)
  have hp_deg : p.natDegree ≤ 2 := quad_poly_natDegree_le_two 1 B A
  have hp_ser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 + 1) *
      PowerSeries.mk (fun q : ℕ ↦ p.eval (q : ℝ)) =
      ((hStarPoly (axialTriangleSet a b c) : ℝ[X]) : PowerSeries ℝ) := by
    rw [hStarPoly_axialTriangleSet ha hb hc]
    have hfun : (fun q : ℕ ↦ p.eval (q : ℝ)) =
        fun q : ℕ ↦ (q : ℝ) ^ 2 * A + (q : ℝ) * B + 1 := funext fun q ↦ by
      simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rw [hfun]; exact one_sub_X_pow_three_mul_quad_series A B
  have hrec := one_sub_X_pow_mul_neg_eval_series hp_deg hp_ser
  have hneg : PowerSeries.mk
      (fun t : ℕ ↦ if t = 0 then 0 else (ehrCount (axialTriangleRelIntSet a b c) t : ℝ)) =
      -(PowerSeries.mk (fun q : ℕ ↦ if q = 0 then 0 else -p.eval (-(q : ℝ)))) := by
    ext t
    rw [map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte, neg_neg]
      rw [ehrCount_axialTriangleRelIntSet_reciprocity ha hb hc (Nat.pos_of_ne_zero ht)]
      simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow]
      dsimp [A, B]; ring
  rw [hdim, hneg, mul_neg, hrec, ← Polynomial.coe_neg]
  congr 1; simp only [Polynomial.smul_eq_C_mul]; norm_num

/-! ### Section 2: Unit Axial Triangle Binomial Counts and Stars and Bars -/

/-- Closed unit axial triangle lattice count:
`ehrCount (axialTriangleSet 1 1 1) t = (t + 2).choose 2` for all `t : ℕ`. -/
theorem ehrCount_unitAxialTriangle (t : ℕ) :
    ehrCount (axialTriangleSet 1 1 1) t = (t + 2).choose 2 := by
  have hr := ehrCount_axialTriangleSet Nat.one_pos Nat.one_pos Nat.one_pos t
  simp only [one_mul, Nat.gcd_self, Nat.cast_one] at hr
  have h2 : 2 * ehrCount (axialTriangleSet 1 1 1) t = (t + 2) * (t + 1) :=
    Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  have hch : 2 * (t + 2).choose 2 = (t + 2) * (t + 1) := by
    rw [Nat.choose_two_right, show t + 2 - 1 = t + 1 by omega]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (t + 1)).two_dvd)
  omega

/-- Real polynomial form of `ehrCount_unitAxialTriangle`:
`(ehrCount (axialTriangleSet 1 1 1) t : ℝ) = t ^ 2 / 2 + 3 * t / 2 + 1`. -/
theorem ehrCount_unitAxialTriangle_real (t : ℕ) :
    (ehrCount (axialTriangleSet 1 1 1) t : ℝ) = (t : ℝ) ^ 2 / 2 + 3 * (t : ℝ) / 2 + 1 := by
  have hr := ehrCount_axialTriangleSet Nat.one_pos Nat.one_pos Nat.one_pos t
  simp only [one_mul, Nat.gcd_self, Nat.cast_one] at hr; linarith

/-- Relative-interior unit axial triangle lattice count:
for `1 ≤ t`, `ehrCount (axialTriangleRelIntSet 1 1 1) t = (t - 1).choose 2`. -/
theorem ehrCount_unitAxialTriangleRelInt {t : ℕ} (ht : 1 ≤ t) :
    ehrCount (axialTriangleRelIntSet 1 1 1) t = (t - 1).choose 2 := by
  have hr := ehrCount_axialTriangleRelIntSet_reciprocity Nat.one_pos Nat.one_pos Nat.one_pos ht
  simp only [one_mul, Nat.gcd_self, Nat.cast_one] at hr
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have he0 : ehrCount (axialTriangleRelIntSet 1 1 1) 1 = 0 := by norm_num at hr; exact hr
    simp [he0]
  · have h2 : 2 * ehrCount (axialTriangleRelIntSet 1 1 1) t = (t - 1) * (t - 2) := by
      apply Nat.cast_injective (R := ℝ)
      have hsub1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub ht
      have hsub2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by exact_mod_cast Int.ofNat_sub ht2
      push_cast; rw [hsub1, hsub2]; linarith
    have hch : 2 * (t - 1).choose 2 = (t - 1) * (t - 2) := by
      rw [Nat.choose_two_right, show t - 1 - 1 = t - 2 by omega]
      exact Nat.mul_div_cancel' (by
        rw [show t - 1 = (t - 2) + 1 by omega, mul_comm]
        exact (Nat.even_mul_succ_self (t - 2)).two_dvd)
    omega

/-- Real polynomial form of `ehrCount_unitAxialTriangleRelInt`: for `1 ≤ t`,
`(ehrCount (axialTriangleRelIntSet 1 1 1) t : ℝ) = t ^ 2 / 2 - 3 * t / 2 + 1`. -/
theorem ehrCount_unitAxialTriangleRelInt_real {t : ℕ} (ht : 1 ≤ t) :
    (ehrCount (axialTriangleRelIntSet 1 1 1) t : ℝ) = (t : ℝ) ^ 2 / 2 - 3 * (t : ℝ) / 2 + 1 := by
  have hr := ehrCount_axialTriangleRelIntSet_reciprocity Nat.one_pos Nat.one_pos Nat.one_pos ht
  simp only [one_mul, Nat.gcd_self, Nat.cast_one] at hr; linarith

/-- Weak-composition stars-and-bars identity: for `1 ≤ r` and all `n : ℕ`,
`Nat.denumerant (fun _ : Fin r ↦ 1) n = (n + r - 1).choose (r - 1)`. -/
theorem denumerant_ones {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Nat.denumerant (fun _ : Fin r ↦ 1) n = (n + r - 1).choose (r - 1) := by
  set d := r - 1
  have hdr : d + 1 = r := Nat.sub_add_cancel hr
  have h1 := Nat.prod_one_sub_X_pow_mul_denumerantSeries ℤ
    (a := fun _ : Fin r ↦ 1) (fun _ ↦ Nat.one_pos)
  have hprod : (∏ _ : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ 1)) =
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1) := by
    simp [pow_one, Finset.prod_const, hdr]
  rw [hprod, Nat.denumerantSeries_def] at h1
  have h2 := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℤ) (d := d)
  let A : PowerSeries ℤ := PowerSeries.mk fun m : ℕ ↦ (Nat.denumerant (fun _ : Fin r ↦ 1) m : ℤ)
  let U : PowerSeries ℤ := PowerSeries.mk fun m ↦ ((d + m).choose d : ℤ)
  let B : PowerSeries ℤ := (1 - PowerSeries.X : PowerSeries ℤ) ^ (d + 1)
  have hAU : A = U := calc
    A = 1 * A := (one_mul A).symm
    _ = (U * B) * A := by rw [h2]
    _ = U * (B * A) := mul_assoc U B A
    _ = U * 1 := by rw [h1]
    _ = U := mul_one U
  have hcoeff := congrArg (PowerSeries.coeff n) hAU
  simp only [A, U, PowerSeries.coeff_mk] at hcoeff
  rw [Nat.cast_inj.mp hcoeff, show d + n = n + r - 1 by omega]

/-- Positive-composition stars-and-bars identity: for `1 ≤ r` and `n : ℕ`, the number of
positive integer solutions to `∑ i : Fin r, x i = n` equals `(n - 1).choose (r - 1)` when `1 ≤ n`
and `0` when `n = 0`. -/
theorem ncard_pos_sum_eq_choose {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    {x : Fin r → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n}.ncard =
      if 1 ≤ n then (n - 1).choose (r - 1) else 0 := by
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    by_cases hrn : n < r
    · have hempty : {x : Fin r → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hx, hsum⟩ ↦ by
          have hle : r ≤ ∑ i : Fin r, x i := by
            calc r = ∑ _i : Fin r, 1 := by simp
              _ ≤ ∑ i : Fin r, x i := Finset.sum_le_sum fun i _ ↦ hx i
          omega
      rw [hempty, Set.ncard_empty, Nat.choose_eq_zero_of_lt (by omega)]
    · have hr_le : r ≤ n := Nat.le_of_not_lt hrn
      let a : Fin r → ℕ := fun _ ↦ 1
      let e : {x : Fin r → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} ≃
          {y : Fin r → ℕ // ∑ i, (a i : ℤ) * (y i : ℤ) = ((n - r : ℕ) : ℤ)} :=
        { toFun := fun x ↦ ⟨fun i ↦ x.1 i - 1, by
            have hadd : (∑ i : Fin r, (x.1 i - 1)) + r = ∑ i : Fin r, x.1 i := by
              have h1 : ∀ i : Fin r, (x.1 i - 1) + 1 = x.1 i := fun i ↦ Nat.sub_add_cancel (x.2.1 i)
              calc (∑ i : Fin r, (x.1 i - 1)) + r
                  = ∑ i : Fin r, ((x.1 i - 1) + 1) := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
                        mul_one]
                _ = ∑ i : Fin r, x.1 i := Finset.sum_congr rfl fun i _ ↦ h1 i
            have hsum_nat : ∑ i : Fin r, (x.1 i - 1) = n - r := by omega
            have hcast := congrArg (Nat.cast (R := ℤ)) hsum_nat
            simpa only [a, Nat.cast_sum, Nat.cast_one, one_mul] using hcast⟩
          invFun := fun y ↦ ⟨fun i ↦ y.1 i + 1, ⟨fun _ ↦ Nat.succ_pos _, by
            have hy : ∑ i : Fin r, y.1 i = n - r :=
              Nat.cast_injective (R := ℤ)
                (by simpa only [a, Nat.cast_sum, Nat.cast_one, one_mul] using y.2)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
              hy, Nat.sub_add_cancel hr_le]⟩⟩
          left_inv := fun x ↦ Subtype.ext (funext fun i ↦ Nat.sub_add_cancel (x.2.1 i))
          right_inv := fun y ↦ Subtype.ext (funext fun i ↦ Nat.add_sub_cancel (y.1 i) 1) }
      rw [Set.ncard_ofPred, Nat.card_congr e, ← Nat.denumerant_eq_natCard a ((n - r : ℕ) : ℤ),
        denumerant_ones hr (n - r), show n - r + r - 1 = n - 1 by omega]
  · simp only [hn, ↓reduceIte]
    have hn0 : n = 0 := by omega
    subst hn0
    have hempty : {x : Fin r → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hsum⟩ ↦ by
        have h0 := hx ⟨0, hr⟩
        have hle : x ⟨0, hr⟩ ≤ ∑ i : Fin r, x i :=
          Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        omega
    rw [hempty, Set.ncard_empty]

end Papers.arxiv_2610_20899

end
