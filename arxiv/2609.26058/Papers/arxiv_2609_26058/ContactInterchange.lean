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

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import Papers.arxiv_2609_26058.Saturation
public import Papers.arxiv_2609_26058.ProjectiveHolonomy
public import Papers.arxiv_2609_26058.SideAssignment
public import Papers.arxiv_2609_26058.ContactMatrices
public import PaperLib.Geometry.Polygon.Convex.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vertex-Branch Counting and the Local Interchange Lemma

This module formalizes the contact branch-count formula and local interchange operation
(`lem:interchange`, `eq:coalescence`) from Section 2.4 of *A proof of the Karpelevič theorem via
invariant polygons* (`arXiv:2609.26058`):

* `vertexBranchCount_eq_card_pos_beta`: equivalence between `vertexBranchCount` and the number
  of strictly interior side contacts `0 < β k`.
* `interchange_lemma`: replacing vertex `poly i` by `ζ' * poly (i - κ)` when `β i > 0` and
  `β (i + 1) = 0` preserves strict positive convexity, invariance, vertex count, and half-open
  side contacts while coalescing the weights and conjugating the contact matrix.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

private lemma fin_one_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (1 : Fin N) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.val_one' (n := N), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_add_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) : a + 1 ≠ a :=
  fun h ↦ fin_one_ne_zero hN (by have := congrArg (fun x ↦ x - a) h; simpa using this)

private lemma fin_sub_one_ne {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) : a - 1 ≠ a :=
  fun h ↦ fin_one_ne_zero hN (by have := congrArg (fun x ↦ a - x) h; simpa using this)

private lemma fin_add_one_ne_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : Fin N) :
    a + 1 ≠ a - 1 := by
  intro h
  have h2 : (1 : Fin N) + 1 = 0 := by
    have := congrArg (fun x ↦ x - (a - 1)) h
    have hlhs : a + 1 - (a - 1) = (1 : Fin N) + 1 := by abel
    rwa [hlhs, sub_self] at this
  have h1v : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one' (n := N), Nat.mod_eq_of_lt (by omega)]
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_sub_one_sub_one_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : Fin N) :
    a - 1 - 1 ≠ a :=
  fun h ↦ fin_add_one_ne_sub_one hN (a - 1) (by rw [sub_add_cancel]; exact h.symm)

private lemma matrix_eq_of_mulVec_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ x : Fin N → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext r s; simpa [Matrix.mulVec_single] using congrFun (h (Pi.single s 1)) r

/-- For a strictly positively convex polygon satisfying the half-open side contact identities,
`vertexBranchCount` equals the number of indices `k` with `0 < β k`. -/
theorem vertexBranchCount_eq_card_pos_beta {N : ℕ} [NeZero N] {ζ' : ℂ} {κ : ℕ}
    {poly : Polygon ℂ N} (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    {β : Fin N → ℝ} (hβ : ∀ k : Fin N, 0 ≤ β k ∧ β k < 1)
    (hcontacts : ∀ k : Fin N,
      ζ' * poly (k - Fin.ofNat N κ) = β k • poly (k - 1) + (1 - β k) • poly k) :
    vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ) =
      (Finset.univ.filter fun k : Fin N ↦ 0 < β k).card := by
  classical
  have hn3 : 3 ≤ N := hsp.three_le
  have hpoly_info := isPolytope_hull_of_isStrictlyPosConvex hsp
  have hext_eq : (poly.hull ℝ).extremePoints ℝ = Set.range poly := by
    rw [hpoly_info.2.2.1, Polygon.vertexSet_def]
  have hne_prev : ∀ k : Fin N, poly (k - 1) ≠ poly k :=
    fun k h ↦ fin_sub_one_ne (by omega) k (hsp.injective h)
  have hmem_ext_iff : ∀ k : Fin N,
      ζ' * poly (k - Fin.ofNat N κ) ∈ (poly.hull ℝ).extremePoints ℝ ↔ β k = 0 := by
    intro k; constructor
    · intro hmem; by_contra hne0
      have hpos : 0 < β k := lt_of_le_of_ne (hβ k).1 (Ne.symm hne0)
      have hseg : ζ' * poly (k - Fin.ofNat N κ) ∈ openSegment ℝ (poly (k - 1)) (poly k) :=
        ⟨β k, 1 - β k, hpos, sub_pos.mpr (hβ k).2, by ring, (hcontacts k).symm⟩
      have h1 := (mem_extremePoints_iff_left.mp hmem).2 (poly (k - 1))
        (poly.apply_mem_hull ℝ (k - 1)) (poly k) (poly.apply_mem_hull ℝ k) hseg
      have h2 := (mem_extremePoints_iff_left.mp hmem).2 (poly k)
        (poly.apply_mem_hull ℝ k) (poly (k - 1)) (poly.apply_mem_hull ℝ (k - 1))
        ((openSegment_symm ℝ (poly (k - 1)) (poly k)).symm ▸ hseg)
      exact hne_prev k (h1.trans h2.symm)
    · intro h0
      rw [hcontacts k, h0, zero_smul, zero_add, sub_zero, one_smul, hext_eq]
      exact Set.mem_range_self k
  have hfixed : vertexFixedCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ) =
      (Finset.univ.filter fun k : Fin N ↦ β k = 0).card := by
    rw [vertexFixedCount_def]
    let f : Fin N → ℂ := fun k ↦ poly (k - Fin.ofNat N κ)
    have hf_inj : Function.Injective f := fun a b hab ↦ sub_left_inj.mp (hsp.injective hab)
    have hset : {v ∈ (poly.hull ℝ).extremePoints ℝ |
          (Algebra.lmul ℝ ℂ ζ') v ∈ (poly.hull ℝ).extremePoints ℝ} =
        f '' (Finset.univ.filter fun k : Fin N ↦ β k = 0) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, hext_eq, Set.mem_range, f]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        refine ⟨j + Fin.ofNat N κ, ?_, by rw [add_sub_cancel_right]⟩
        rw [← hmem_ext_iff (j + Fin.ofNat N κ), add_sub_cancel_right, hext_eq]; exact hj
      · rintro ⟨k, hk0, rfl⟩
        refine ⟨⟨k - Fin.ofNat N κ, rfl⟩, ?_⟩
        change ζ' * poly (k - Fin.ofNat N κ) ∈ Set.range poly
        rw [← hext_eq]; exact (hmem_ext_iff k).mpr hk0
    rw [hset, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset]
  rw [vertexBranchCount_def, hpoly_info.2.2.2, hfixed]
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin N ↦ 0 < β k)
      (Finset.univ.filter fun k : Fin N ↦ β k = 0) :=
    Finset.disjoint_filter.mpr fun k _ hpos h0 ↦ hpos.ne' h0
  have hunion : (Finset.univ.filter fun k : Fin N ↦ 0 < β k) ∪
      (Finset.univ.filter fun k : Fin N ↦ β k = 0) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_eq_of_le (hβ k).1 |>.imp id Eq.symm
  have hcompl := (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion, Finset.card_fin])
  omega

private lemma areaForm_sub_sub_affine (b c x : ℂ) :
    Complex.orientation.areaForm (b - x) (c - x) =
      Complex.orientation.areaForm b c + Complex.orientation.areaForm (c - b) x := by
  rw [LinearMap.map_sub₂, map_sub, map_sub, Complex.orientation.areaForm_apply_self, sub_zero,
    Complex.orientation.areaForm_swap x c, LinearMap.map_sub₂]
  ring

private lemma areaForm_diagonal_pos {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hsp : poly.IsStrictlyPosConvex Complex.orientation) (i k : Fin N)
    (hki1 : k ≠ i - 1) (hki : k ≠ i) (hki2 : k ≠ i + 1) :
    0 < Complex.orientation.areaForm (poly (i + 1) - poly (i - 1)) (poly k - poly (i - 1)) := by
  have hrot : ∀ m : Fin N, finRotate N m = m + 1 := fun m ↦ finRotate_apply m
  have hn3 : 3 ≤ N := hsp.three_le
  set u := poly (i - 1); set v := poly i; set w := poly (i + 1); set z := poly k
  have hD : 0 < Complex.orientation.areaForm (v - u) (w - u) := by
    have hm := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hsp.vertex_mem_openEdgeHalfPlane (i - 1) (i + 1) (fin_add_one_ne_sub_one hn3 i)
        (by rw [hrot, sub_add_cancel]; exact fin_add_one_ne (by omega) i))
    simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub, u, v, w] using hm
  have hzb : 0 < Complex.orientation.areaForm (v - u) (z - u) := by
    have hm := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hsp.vertex_mem_openEdgeHalfPlane (i - 1) k hki1 (by rw [hrot, sub_add_cancel]; exact hki))
    simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub, u, v, z] using hm
  have hzw : 0 < Complex.orientation.areaForm (w - v) (z - v) := by
    have hm := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hsp.vertex_mem_openEdgeHalfPlane i k hki (by rw [hrot]; exact hki2))
    simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub, v, w, z] using hm
  by_contra hle; rw [not_lt] at hle
  set D := Complex.orientation.areaForm (v - u) (w - u)
  set a := Complex.orientation.areaForm (z - u) (w - u) / D
  set b := Complex.orientation.areaForm (v - u) (z - u) / D
  have ha_nn : 0 ≤ a := by
    dsimp [a]; rw [Complex.orientation.areaForm_swap (z - u) (w - u)]
    exact div_nonneg (neg_nonneg.mpr hle) hD.le
  have hb_pos : 0 < b := div_pos hzb hD
  have hlin : z - u = a • (v - u) + b • (w - u) := by
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    apply mul_left_cancel₀ hDC
    have h1 : (D : ℂ) * (a • (v - u) + b • (w - u)) =
        (Complex.orientation.areaForm (z - u) (w - u) : ℂ) * (v - u) +
        (Complex.orientation.areaForm (v - u) (z - u) : ℂ) * (w - u) := by
      dsimp [a, b]; simp only [mul_add]; push_cast
      rw [← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC, ← mul_assoc (D : ℂ), mul_div_cancel₀ _ hDC]
    rw [h1]; simp only [D, Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    apply Complex.ext <;> simp <;> ring
  have hcomb_area : Complex.orientation.areaForm (w - v) (z - v) = (1 - a - b) * D := by
    have hwv : w - v = (w - u) - (v - u) := by abel
    have hzv : z - v = (a - 1) • (v - u) + b • (w - u) := by
      rw [show z - v = (z - u) - (v - u) by abel, hlin]; module
    rw [hwv, hzv, LinearMap.map_sub₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      Complex.orientation.areaForm_apply_self, Complex.orientation.areaForm_apply_self,
      Complex.orientation.areaForm_swap (w - u) (v - u)]
    simp only [D, smul_eq_mul]; ring
  have h1ab : 0 < 1 - a - b := by nlinarith [hzw, hcomb_area, hD]
  have hz_eq : z = (1 - a - b) • u + a • v + b • w := by
    rw [show z = u + (z - u) by abel, hlin]; module
  have hz_ext : z ∈ (poly.hull ℝ).extremePoints ℝ := by
    rw [hsp.extremePoints_hull]; exact poly.apply_mem_vertexSet k
  have hvw_mem : (a / (a + b)) • v + (b / (a + b)) • w ∈ poly.hull ℝ :=
    (poly.convex_hull ℝ) (poly.apply_mem_hull ℝ i) (poly.apply_mem_hull ℝ (i + 1))
      (div_nonneg ha_nn (by linarith)) (div_nonneg hb_pos.le (by linarith))
      (by field_simp [show a + b ≠ 0 by linarith])
  have hseg : z ∈ openSegment ℝ u ((a / (a + b)) • v + (b / (a + b)) • w) := by
    refine ⟨1 - a - b, a + b, h1ab, by linarith, by ring, ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (by linarith),
      mul_div_cancel₀ _ (by linarith), ← add_assoc, hz_eq]
  have hzu := (mem_extremePoints_iff_left.mp hz_ext).2 u (poly.apply_mem_hull ℝ (i - 1))
    ((a / (a + b)) • v + (b / (a + b)) • w) hvw_mem hseg
  exact hki1 (hsp.injective hzu.symm)

private lemma isStrictlyPosConvex_replace_on_prev_side {N : ℕ} [NeZero N]
    {poly : Polygon ℂ N} (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    (i : Fin N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (⟨fun k ↦ if k = i then t • poly (i - 1) + (1 - t) • poly i else poly k⟩ :
      Polygon ℂ N).IsStrictlyPosConvex Complex.orientation := by
  have hrot : ∀ m : Fin N, finRotate N m = m + 1 := fun m ↦ finRotate_apply m
  let poly' : Polygon ℂ N :=
    ⟨fun k ↦ if k = i then t • poly (i - 1) + (1 - t) • poly i else poly k⟩
  have hpoly'_i : poly' i = t • poly (i - 1) + (1 - t) • poly i := by simp [poly']
  have hpoly'_ne : ∀ k, k ≠ i → poly' k = poly k := fun k hk ↦ by simp [poly', hk]
  refine ⟨hsp.three_le, fun m k hkm hkrot ↦ ?_⟩
  rw [hrot] at hkrot
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot, vsub_eq_sub, vsub_eq_sub]
  by_cases hm_i : m = i
  · subst hm_i
    rw [hpoly'_i, hpoly'_ne (m + 1) (fin_add_one_ne (by have := hsp.three_le; omega) m),
      hpoly'_ne k hkm, areaForm_sub_sub_affine, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul,
      show Complex.orientation.areaForm (poly (m + 1)) (poly k) +
        (t * Complex.orientation.areaForm (poly k - poly (m + 1)) (poly (m - 1)) +
        (1 - t) * Complex.orientation.areaForm (poly k - poly (m + 1)) (poly m)) =
        t * (Complex.orientation.areaForm (poly (m + 1)) (poly k) +
          Complex.orientation.areaForm (poly k - poly (m + 1)) (poly (m - 1))) +
        (1 - t) * (Complex.orientation.areaForm (poly (m + 1)) (poly k) +
          Complex.orientation.areaForm (poly k - poly (m + 1)) (poly m)) by ring,
      ← areaForm_sub_sub_affine, ← areaForm_sub_sub_affine]
    have hterm2 : 0 < Complex.orientation.areaForm (poly (m + 1) - poly m) (poly k - poly m) := by
      have := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hsp.vertex_mem_openEdgeHalfPlane m k hkm (by rw [hrot]; exact hkrot))
      simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub] using this
    have hterm1 : 0 ≤ Complex.orientation.areaForm
        (poly (m + 1) - poly (m - 1)) (poly k - poly (m - 1)) := by
      by_cases hk_prev : k = m - 1
      · subst hk_prev; simp
      · exact (areaForm_diagonal_pos hsp m k hk_prev hkm hkrot).le
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht0.le hterm1) (mul_pos (sub_pos.mpr ht1) hterm2)
  · by_cases hm1_i : m + 1 = i
    · have hm_eq : m = i - 1 := eq_sub_of_add_eq hm1_i; subst hm_eq
      rw [sub_add_cancel] at hkrot ⊢
      rw [hpoly'_i, hpoly'_ne (i - 1) hm_i, hpoly'_ne k hkrot]
      have hdiff : (t • poly (i - 1) + (1 - t) • poly i) - poly (i - 1) =
          (1 - t) • (poly i - poly (i - 1)) := by module
      rw [hdiff, LinearMap.map_smul₂, smul_eq_mul]
      have hpos := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hsp.vertex_mem_openEdgeHalfPlane (i - 1) k hkm (by rw [hrot, sub_add_cancel]; exact hkrot))
      rw [Polygon.edgeVec_def, hrot, sub_add_cancel, vsub_eq_sub, vsub_eq_sub] at hpos
      exact mul_pos (sub_pos.mpr ht1) hpos
    · rw [hpoly'_ne m hm_i, hpoly'_ne (m + 1) hm1_i]
      by_cases hk_i : k = i
      · subst hk_i; rw [hpoly'_i]
        have hdiff : (t • poly (k - 1) + (1 - t) • poly k) - poly m =
            t • (poly (k - 1) - poly m) + (1 - t) • (poly k - poly m) := by module
        rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : 0 ≤ Complex.orientation.areaForm (poly (m + 1) - poly m)
            (poly (k - 1) - poly m) := by
          have := Polygon.mem_closedEdgeHalfPlane_iff.mp
            (hsp.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane m (k - 1))
          simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub] using this
        have h2 : 0 < Complex.orientation.areaForm (poly (m + 1) - poly m) (poly k - poly m) := by
          have := Polygon.mem_openEdgeHalfPlane_iff.mp
            (hsp.vertex_mem_openEdgeHalfPlane m k hkm (by rw [hrot]; exact hkrot))
          simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub] using this
        exact add_pos_of_nonneg_of_pos (mul_nonneg ht0.le h1) (mul_pos (sub_pos.mpr ht1) h2)
      · rw [hpoly'_ne k hk_i]
        have := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hsp.vertex_mem_openEdgeHalfPlane m k hkm (by rw [hrot]; exact hkrot))
        simpa [Polygon.edgeVec_def, hrot, vsub_eq_sub] using this

/-- **Local interchange lemma** (`lem:interchange`, `eq:coalescence`): when `β_i = t > 0` and
`β_{i+1} = 0`, replacing vertex `poly i` by `c_i = ζ' * poly (i - κ)` produces a strictly
positively convex `ζ'`-invariant `N`-gon `poly'` satisfying the half-open side contact identities
with coalesced weights `1 - β'_i = 1`, `1 - β'_{i+κ} = (1 - β_i)(1 - β_{i+κ})`, and `β'_j = β_j`
elsewhere, with similar contact matrices and non-increasing `vertexBranchCount`. -/
theorem interchange_lemma {N : ℕ} [NeZero N] {ζ' : ℂ} (hext : ExtremalPolygonSpec N ζ')
    {κ : ℕ} (hκ1 : 1 ≤ κ) (hκN : κ < N)
    {poly : Polygon ℂ N} (hsp : poly.IsStrictlyPosConvex Complex.orientation)
    {β : Fin N → ℝ} (hβ : ∀ k : Fin N, 0 ≤ β k ∧ β k < 1)
    (hcontacts : ∀ k : Fin N,
      ζ' * poly (k - Fin.ofNat N κ) = β k • poly (k - 1) + (1 - β k) • poly k)
    (i : Fin N) (hβi : 0 < β i) (hβi1 : β (i + 1) = 0) :
    let poly' : Polygon ℂ N :=
      ⟨fun k ↦ if k = i then ζ' * poly (i - Fin.ofNat N κ) else poly k⟩
    let β' : Fin N → ℝ := fun k ↦
      if k = i then 0
      else if k = i + Fin.ofNat N κ then 1 - (1 - β i) * (1 - β (i + Fin.ofNat N κ))
      else β k
    poly'.IsStrictlyPosConvex Complex.orientation ∧
    poly'.hull ℝ ⊆ poly.hull ℝ ∧
    (ζ' • poly.hull ℝ) ⊆ poly'.hull ℝ ∧
    (ζ' • poly'.hull ℝ) ⊆ poly'.hull ℝ ∧
    ((poly'.hull ℝ).extremePoints ℝ).ncard = N ∧
    (∀ k : Fin N, 0 ≤ β' k ∧ β' k < 1) ∧
    (∀ k : Fin N,
      ζ' * poly' (k - Fin.ofNat N κ) = β' k • poly' (k - 1) + (1 - β' k) • poly' k) ∧
    (∀ k : Fin N, ζ' * poly' (k - Fin.ofNat N κ) ∈ halfOpenSide poly' k) ∧
    (1 - β' i = 1 ∧
      1 - β' (i + Fin.ofNat N κ) = (1 - β i) * (1 - β (i + Fin.ofNat N κ)) ∧
      ∀ k : Fin N, k ≠ i → k ≠ i + Fin.ofNat N κ → 1 - β' k = 1 - β k) ∧
    shiftMat N ^ κ * contactMat β' =
      interchangeMat i (β i) * (shiftMat N ^ κ * contactMat β) * interchangeMatInv i (β i) ∧
    vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly'.hull ℝ) ≤
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ) ∧
    (0 < β (i + Fin.ofNat N κ) →
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly'.hull ℝ) <
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ)) := by
  classical
  have hn3 : 3 ≤ N := hsp.three_le
  set t : ℝ := β i
  have ht0 : 0 < t := hβi; have ht1 : t < 1 := (hβ i).2; have h1t : t ≠ 1 := ht1.ne
  let poly' : Polygon ℂ N :=
    ⟨fun k ↦ if k = i then ζ' * poly (i - Fin.ofNat N κ) else poly k⟩
  have hpoly'_eq :
      poly' = ⟨fun k ↦ if k = i then t • poly (i - 1) + (1 - t) • poly i else poly k⟩ := by
    ext k; dsimp [poly']; split_ifs; exacts [hcontacts i, rfl]
  have hsp' : poly'.IsStrictlyPosConvex Complex.orientation :=
    hpoly'_eq ▸ isStrictlyPosConvex_replace_on_prev_side hsp i ht0 ht1
  have hpoly'_info := isPolytope_hull_of_isStrictlyPosConvex hsp'
  have hsub_hull : poly'.hull ℝ ⊆ poly.hull ℝ := by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    refine convexHull_min ?_ (poly.convex_hull ℝ)
    rintro _ ⟨k, rfl⟩; rw [hpoly'_eq]; dsimp only
    split_ifs
    · exact (poly.convex_hull ℝ) (poly.apply_mem_hull ℝ (i - 1)) (poly.apply_mem_hull ℝ i)
        ht0.le (sub_nonneg.mpr ht1.le) (by ring)
    · exact poly.apply_mem_hull ℝ k
  have hne_i1 : i + 1 ≠ i := fin_add_one_ne (by omega) i
  have hTP_sub : (ζ' • poly.hull ℝ) ⊆ poly'.hull ℝ := by
    let T : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ ζ'
    have himg : ζ' • poly.hull ℝ = T '' poly.hull ℝ := by ext z; simp [Set.mem_smul_set, T]
    rw [himg, Polygon.hull_def, Polygon.vertexSet_def, T.image_convexHull]
    refine convexHull_min ?_ (poly'.convex_hull ℝ)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; change ζ' * poly m ∈ poly'.hull ℝ
    set k : Fin N := m + Fin.ofNat N κ
    rw [show m = k - Fin.ofNat N κ from (add_sub_cancel_right m (Fin.ofNat N κ)).symm]
    by_cases hki : k = i
    · rw [hki, show ζ' * poly (i - Fin.ofNat N κ) = poly' i by simp [poly']]
      exact poly'.apply_mem_hull ℝ i
    · by_cases hki1 : k = i + 1
      · rw [hki1, hcontacts (i + 1), hβi1, zero_smul, zero_add, sub_zero, one_smul,
          show poly (i + 1) = poly' (i + 1) by simp [poly', hne_i1]]
        exact poly'.apply_mem_hull ℝ (i + 1)
      · have hk1_ne : k - 1 ≠ i := fun h ↦ hki1 (eq_add_of_sub_eq h)
        rw [hcontacts k, show poly (k - 1) = poly' (k - 1) by simp [poly', hk1_ne],
          show poly k = poly' k by simp [poly', hki]]
        exact (poly'.convex_hull ℝ) (poly'.apply_mem_hull ℝ (k - 1)) (poly'.apply_mem_hull ℝ k)
          (hβ k).1 (sub_nonneg.mpr (hβ k).2.le) (by ring)
  have hinv' : (ζ' • poly'.hull ℝ) ⊆ poly'.hull ℝ := (Set.smul_set_mono hsub_hull).trans hTP_sub
  let βhat : Fin N → ℝ := fun k ↦ if k = i then 0 else β k
  let S := interchangeMat i t; let B := contactMat β; let Bhat := contactMat βhat
  have hB_fac : B = Bhat * S := by
    apply matrix_eq_of_mulVec_eq; intro x; ext r
    rw [← Matrix.mulVec_mulVec, contactMat_mulVec_real, contactMat_mulVec_real,
      interchangeMat_mulVec_real, interchangeMat_mulVec_real]
    by_cases hri : r = i
    · subst hri; simp [βhat, t]
    · by_cases hri1 : r = i + 1
      · subst hri1; simp [βhat, hne_i1, hβi1]
      · have hr1_ne : r - 1 ≠ i := fun h ↦ hri1 (eq_add_of_sub_eq h); simp [βhat, hri, hr1_ne]
  have hS_v : S.map Complex.ofReal *ᵥ poly.vertices = poly'.vertices := by
    ext r; change (S.map (algebraMap ℝ ℂ) *ᵥ poly.vertices) r = poly' r
    rw [interchangeMat_mulVec, hpoly'_eq]; dsimp only; split_ifs <;> simp [Complex.real_smul]
  let A := shiftMat N ^ κ * B; let A' := S * (shiftMat N ^ κ * Bhat)
  have hA'_sim : A' = S * A * interchangeMatInv i t := by
    calc A' = A' * 1 := (Matrix.mul_one _).symm
      _ = A' * (S * interchangeMatInv i t) := by rw [interchangeMat_mul_inv i h1t]
      _ = S * A * interchangeMatInv i t := by simp only [A', A, hB_fac, Matrix.mul_assoc]
  have hA'_eig : A'.map Complex.ofReal *ᵥ poly'.vertices = ζ' • poly'.vertices := by
    have hAv := shiftMat_mul_contactMat_mulVec hcontacts
    calc A'.map Complex.ofReal *ᵥ poly'.vertices
        = (S * (shiftMat N ^ κ * Bhat)).map (algebraMap ℝ ℂ) *ᵥ
            (S.map (algebraMap ℝ ℂ) *ᵥ poly.vertices) := by rw [← hS_v]; rfl
      _ = S.map (algebraMap ℝ ℂ) *ᵥ (A.map Complex.ofReal *ᵥ poly.vertices) := by
          have hA_eq : A = shiftMat N ^ κ * (Bhat * S) := by rw [← hB_fac]
          rw [hA_eq]
          change ((S * (shiftMat N ^ κ * Bhat)).map (algebraMap ℝ ℂ) *ᵥ
              (S.map (algebraMap ℝ ℂ) *ᵥ poly.vertices)) =
            S.map (algebraMap ℝ ℂ) *ᵥ ((shiftMat N ^ κ * (Bhat * S)).map (algebraMap ℝ ℂ) *ᵥ
              poly.vertices)
          simp only [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ζ' • poly'.vertices := by
          rw [hAv, Matrix.mulVec_smul]; exact congrArg (ζ' • ·) hS_v
  set j : Fin N := i + Fin.ofNat N κ
  have hji : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val (show Fin.ofNat N κ = 0 from by
      have := congrArg (fun x : Fin N ↦ x - i) h; simpa [j] using this)
    rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hκN] at hv; omega
  let B' := interchangeMat j t * Bhat
  have hA'_eq : A' = shiftMat N ^ κ * B' := by
    dsimp [A', B', S]
    rw [← Matrix.mul_assoc, interchangeMat_mul_shiftMat_pow i t κ, Matrix.mul_assoc]
  have hB'_v : ∀ r : Fin N, (B'.map Complex.ofReal *ᵥ poly'.vertices) r =
      ζ' * poly' (r - Fin.ofNat N κ) := fun r ↦ by
    have hr := congrFun hA'_eig (r - Fin.ofNat N κ); rw [hA'_eq] at hr
    change ((shiftMat N ^ κ * B').map (algebraMap ℝ ℂ) *ᵥ poly'.vertices) (r - Fin.ofNat N κ) =
      ζ' * poly' (r - Fin.ofNat N κ) at hr
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, shiftMat_pow_mulVec, sub_add_cancel] at hr
    exact hr
  have hB'_row_j : ∀ x : Fin N → ℂ, (B'.map Complex.ofReal *ᵥ x) j =
      (t * βhat (j - 1)) • x (j - 1 - 1) +
      (t * (1 - βhat (j - 1)) + (1 - t) * β j) • x (j - 1) +
      ((1 - t) * (1 - β j)) • x j := fun x ↦ by
    change ((interchangeMat j t * Bhat).map (algebraMap ℝ ℂ) *ᵥ x) j = _
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, interchangeMat_mulVec]
    simp only [↓reduceIte]
    have h1 : (Bhat.map (algebraMap ℝ ℂ) *ᵥ x) (j - 1) =
        algebraMap ℝ ℂ (βhat (j - 1)) * x (j - 1 - 1) +
        algebraMap ℝ ℂ (1 - βhat (j - 1)) * x (j - 1) := contactMat_mulVec βhat x (j - 1)
    have h2 : (Bhat.map (algebraMap ℝ ℂ) *ᵥ x) j =
        algebraMap ℝ ℂ (βhat j) * x (j - 1) + algebraMap ℝ ℂ (1 - βhat j) * x j :=
      contactMat_mulVec βhat x j
    rw [h1, h2, show βhat j = β j by simp [βhat, hji]]
    simp only [Complex.real_smul, Complex.coe_algebraMap]; push_cast; ring
  have hβhat_j1 : βhat (j - 1) = 0 := by
    have hsat := saturation_of_extremalPolygonSpec hext hpoly'_info.1 hpoly'_info.2.1 hinv'
      hpoly'_info.2.2.2.le
    have hfront : ζ' * poly' (j - Fin.ofNat N κ) ∈ frontier (poly'.hull ℝ) :=
      hsat.2.1 _ (by rw [hpoly'_info.2.2.1]; exact poly'.apply_mem_vertexSet _)
    have hne_j1_j : j - 1 ≠ j := fin_sub_one_ne (by omega) j
    have hne_j2_j1 : j - 1 - 1 ≠ j - 1 := fin_sub_one_ne (by omega) (j - 1)
    have hne_j2_j : j - 1 - 1 ≠ j := fin_sub_one_sub_one_ne hn3 j
    let w : Fin N → ℝ := fun k ↦
      if k = j - 1 - 1 then t * βhat (j - 1)
      else if k = j - 1 then t * (1 - βhat (j - 1)) + (1 - t) * β j
      else if k = j then (1 - t) * (1 - β j) else 0
    have hβhat_bd : 0 ≤ βhat (j - 1) ∧ βhat (j - 1) < 1 := by
      dsimp [βhat]; split_ifs; exacts [⟨le_rfl, zero_lt_one⟩, hβ (j - 1)]
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp [w]; split_ifs
      · exact mul_nonneg ht0.le hβhat_bd.1
      · exact add_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hβhat_bd.2.le))
          (mul_nonneg (sub_nonneg.mpr ht1.le) (hβ j).1)
      · exact mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr (hβ j).2.le)
      · exact le_rfl
    have hw_sum : ∑ k : Fin N, w k = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j - 1 - 1, j - 1, j} : Finset (Fin N)))
        (fun k _ hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                         simp [w, hk.1, hk.2.1, hk.2.2]),
        Finset.sum_insert (by simp [hne_j2_j1, hne_j2_j]),
        Finset.sum_insert (by simp [hne_j1_j]), Finset.sum_singleton]
      simp only [w, ↓reduceIte, hne_j2_j1.symm, hne_j2_j.symm, hne_j1_j.symm]; ring
    have hw_vec : ∑ k : Fin N, w k • poly' k = ζ' * poly' (j - Fin.ofNat N κ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j - 1 - 1, j - 1, j} : Finset (Fin N)))
        (fun k _ hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                         simp [w, hk.1, hk.2.1, hk.2.2]),
        Finset.sum_insert (by simp [hne_j2_j1, hne_j2_j]),
        Finset.sum_insert (by simp [hne_j1_j]), Finset.sum_singleton]
      simp only [w, ↓reduceIte, hne_j2_j1.symm, hne_j2_j.symm, hne_j1_j.symm]
      rw [← add_assoc, ← hB'_row_j poly'.vertices, hB'_v j]
    obtain ⟨m, -, hm_supp⟩ := face_boundary_convexComb hsp' hw_nn hw_sum (hw_vec ▸ hfront)
    have hpos_j1 : 0 < w (j - 1) := by
      simp only [w, hne_j2_j1.symm, ↓reduceIte]
      exact add_pos_of_pos_of_nonneg (mul_pos ht0 (sub_pos.mpr hβhat_bd.2))
        (mul_nonneg (sub_nonneg.mpr ht1.le) (hβ j).1)
    have hpos_j : 0 < w j := by
      simp only [w, hne_j2_j.symm, hne_j1_j.symm, ↓reduceIte]
      exact mul_pos (sub_pos.mpr ht1) (sub_pos.mpr (hβ j).2)
    have hm_j1 := hm_supp (j - 1) hpos_j1; have hm_j := hm_supp j hpos_j
    rw [finRotate_apply] at hm_j1 hm_j
    have hm_eq : m = j - 1 := by
      rcases hm_j1 with h1 | h1 <;> rcases hm_j with h2 | h2
      · exact (hne_j1_j (h1.trans h2.symm)).elim
      · exact h1.symm
      · exact (fin_add_one_ne_sub_one hn3 j (by rw [← h2] at h1; exact h1.symm)).elim
      · exact (hne_j1_j (by rw [h1, h2])).elim
    by_contra hne0
    have hpos_j2 : 0 < w (j - 1 - 1) := by
      simp only [w, ↓reduceIte]; exact mul_pos ht0 (lt_of_le_of_ne hβhat_bd.1 (Ne.symm hne0))
    have hm_j2 := hm_supp (j - 1 - 1) hpos_j2
    rw [finRotate_apply, hm_eq, sub_add_cancel] at hm_j2
    rcases hm_j2 with h1 | h1; exacts [hne_j2_j1 h1, hne_j2_j h1]
  let β' : Fin N → ℝ := fun k ↦
    if k = i then 0 else if k = j then 1 - (1 - β i) * (1 - β j) else β k
  have hB'_eq : B' = contactMat β' := by
    apply matrix_eq_of_mulVec_eq; intro x; ext r
    rw [contactMat_mulVec_real]
    change ((interchangeMat j t * Bhat) *ᵥ x) r = _
    rw [← Matrix.mulVec_mulVec, interchangeMat_mulVec_real]
    by_cases hrj : r = j
    · subst hrj; simp only [↓reduceIte, Bhat, contactMat_mulVec_real, hβhat_j1, β', hji]
      rw [show βhat j = β j by simp [βhat, hji]]; dsimp [t]; ring
    · simp only [hrj, ↓reduceIte, Bhat, contactMat_mulVec_real]
      by_cases hri : r = i; · subst hri; simp [βhat, β']
      · simp [βhat, β', hri, hrj]
  have hβ'_bd : ∀ k : Fin N, 0 ≤ β' k ∧ β' k < 1 := fun k ↦ by
    dsimp [β']; split_ifs
    · exact ⟨le_rfl, zero_lt_one⟩
    · have h1 := sub_pos.mpr ht1; have h2 := sub_pos.mpr (hβ j).2
      exact ⟨by nlinarith [(hβ i).1, (hβ j).1], by nlinarith [mul_pos h1 h2]⟩
    · exact hβ k
  have hcontacts' : ∀ k : Fin N,
      ζ' * poly' (k - Fin.ofNat N κ) = β' k • poly' (k - 1) + (1 - β' k) • poly' k := fun k ↦ by
    have hk := hB'_v k; rw [hB'_eq] at hk
    change ((contactMat β').map (algebraMap ℝ ℂ) *ᵥ poly'.vertices) k = _ at hk
    rw [contactMat_mulVec] at hk; simpa [Complex.real_smul] using hk.symm
  have hhalf' : ∀ k : Fin N, ζ' * poly' (k - Fin.ofNat N κ) ∈ halfOpenSide poly' k := fun k ↦
    (mem_halfOpenSide_iff fun h ↦ fin_sub_one_ne (by omega) k (hsp'.injective h)).mpr
      ⟨β' k, (hβ'_bd k).1, (hβ'_bd k).2, hcontacts' k⟩
  have hβ'j_pos : 0 < β' j := by
    simp only [β', hji, ↓reduceIte]; nlinarith [(hβ j).1, sub_pos.mpr (hβ j).2]
  have hfilter_eq : (Finset.univ.filter fun k : Fin N ↦ 0 < β' k) =
      insert j ((Finset.univ.filter fun k : Fin N ↦ 0 < β k).erase i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hki : k = i; · subst hki; simp [β', hji.symm]
    · by_cases hkj : k = j; · subst hkj; simp [hβ'j_pos]
      · simp [β', hki, hkj]
  have hi_mem : i ∈ Finset.univ.filter fun k : Fin N ↦ 0 < β k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hβi⟩
  have hpos_card : 1 ≤ (Finset.univ.filter fun k : Fin N ↦ 0 < β k).card :=
    Finset.card_pos.mpr ⟨i, hi_mem⟩
  have hbranch_le : vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly'.hull ℝ) ≤
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ) := by
    rw [vertexBranchCount_eq_card_pos_beta hsp' hβ'_bd hcontacts',
      vertexBranchCount_eq_card_pos_beta hsp hβ hcontacts, hfilter_eq]
    have h1 := Finset.card_insert_le j ((Finset.univ.filter fun k : Fin N ↦ 0 < β k).erase i)
    have h2 := Finset.card_erase_of_mem hi_mem; omega
  have hbranch_lt : 0 < β j →
      vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly'.hull ℝ) <
        vertexBranchCount (Algebra.lmul ℝ ℂ ζ') (poly.hull ℝ) := fun hβj ↦ by
    rw [vertexBranchCount_eq_card_pos_beta hsp' hβ'_bd hcontacts',
      vertexBranchCount_eq_card_pos_beta hsp hβ hcontacts, hfilter_eq]
    have hj_mem : j ∈ (Finset.univ.filter fun k : Fin N ↦ 0 < β k).erase i :=
      Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hβj⟩⟩
    rw [Finset.insert_eq_of_mem hj_mem, Finset.card_erase_of_mem hi_mem]; omega
  refine ⟨hsp', hsub_hull, hTP_sub, hinv', hpoly'_info.2.2.2, hβ'_bd, hcontacts', hhalf',
    ⟨by simp, by simp [hji], fun k hki hkj ↦ by simp [hki, hkj]⟩,
    ?_, hbranch_le, hbranch_lt⟩
  rw [← hB'_eq, ← hA'_eq, hA'_sim]

end Papers.arxiv_2609_26058
