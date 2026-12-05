module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.ConvexPolygon

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle Angle Bound and Convex Chain Length Estimates

Proves the elementary geometric and polygonal-chain length inequalities used throughout
`arXiv:2608.09854`:

* `dist_add_dist_le_div_sin_half_angle` (Observation `obs:triangle` / `obs:angle`):
  `|ax| + |xb| ≤ |ab| / sin(φ / 2)` when `∠ a x b ≥ φ`.
* `convexChain_length_le_triangle_sides` (Observation `obs:convex-chain` / `obs:chain-triangle`):
  a strictly convex polygonal chain from `p` to `q` inside `△ p x q` has length at most
  `|px| + |xq|`.
* `xMonotone_convexChain_length_le` (Observation `obs:short-subchains`):
  an `x`-monotone strictly convex chain in `[-bL, bL] × [-hL, hL]` starting at `z` has length
  at most `bL + |x_z| + 3hL + |y_z|`.
* `hullPath_length_le_rect_per`: every strictly convex polygonal chain in `[-bL, bL] × [-hL, hL]`
  has length at most the rectangle perimeter `4bL + 4hL`.

## Main definitions

* `IsStrictCCWChain`, `IsStrictConvexChain`, `IsXMonotone`.

## Main results

* `CCWPolygon.ccwHullPath_isStrictConvexChain`, `CCWPolygon.cwHullPath_isStrictConvexChain`.
* `dist_add_dist_le_div_sin_half_angle`, `convexChain_length_le_triangle_sides`,
  `xMonotone_convexChain_length_le`, `hullPath_length_le_rect_per`.
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Observation 1 (`obs:triangle` / `obs:angle`) -/

/-- **Observation 1 (`obs:triangle` / `obs:angle`)**: If `∠ a x b ≥ φ` with `0 < φ < π`, then
`|ax| + |xb| ≤ |ab| / sin(φ / 2)`. -/
theorem dist_add_dist_le_div_sin_half_angle (a b x : Point) {φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi) (hang : φ ≤ EuclideanGeometry.angle a x b) :
    dist a x + dist x b ≤ dist a b / Real.sin (φ / 2) := by
  have hsinφ_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [le_div_iff₀ hsinφ_pos]
  let θ := EuclideanGeometry.angle a x b
  have hθ_le : θ ≤ Real.pi := EuclideanGeometry.angle_le_pi a x b
  have hsin_le : Real.sin (φ / 2) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  set A := dist a x
  set B := dist x b
  have hA : 0 ≤ A := dist_nonneg
  have hB : 0 ≤ B := dist_nonneg
  have hcos : dist a b ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := by
    have hlaw :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle a x b
    rw [dist_comm b x] at hlaw
    dsimp only [A, B, θ]
    nlinarith [sq (dist a b), sq (dist a x), sq (dist x b)]
  have hcos_half : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have hth : 2 * (θ / 2) = θ := by ring
    rw [hth] at h2
    nlinarith
  have hsq_id : dist a b ^ 2 = (A - B) ^ 2 + 4 * A * B * Real.sin (θ / 2) ^ 2 := by
    nlinarith [hcos, hcos_half]
  have hs_le1 : Real.sin (θ / 2) ^ 2 ≤ 1 := by
    have h1 := Real.sin_le_one (θ / 2)
    have h2 := Real.neg_one_le_sin (θ / 2)
    nlinarith
  have hsq_ge : ((A + B) * Real.sin (θ / 2)) ^ 2 ≤ dist a b ^ 2 := by
    have hdiff : ((A - B) ^ 2 + 4 * A * B * Real.sin (θ / 2) ^ 2) -
        ((A + B) * Real.sin (θ / 2)) ^ 2 = (A - B) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by ring
    rw [hsq_id]
    nlinarith [sq_nonneg (A - B)]
  have hsinθ_nonneg : 0 ≤ Real.sin (θ / 2) := le_trans hsinφ_pos.le hsin_le
  have hmain : (A + B) * Real.sin (θ / 2) ≤ dist a b := by
    nlinarith [dist_nonneg (x := a) (y := b), mul_nonneg (add_nonneg hA hB) hsinθ_nonneg]
  calc (A + B) * Real.sin (φ / 2)
      ≤ (A + B) * Real.sin (θ / 2) := mul_le_mul_of_nonneg_left hsin_le (add_nonneg hA hB)
    _ ≤ dist a b := hmain

/-! ### Strict convex chains and Observation 2 (`obs:convex-chain`) -/

/-- A polygonal chain `γ` is strictly convex in the CCW sense if every ordered triple
`(γ[a], γ[b], γ[c])` with `a < b < c` has `orient > 0`. -/
def IsStrictCCWChain (γ : List Point) : Prop :=
  ∀ a b c : ℕ, (ha : a < γ.length) → (hb : b < γ.length) → (hc : c < γ.length) →
    a < b → b < c → 0 < orient γ[a] γ[b] γ[c]

/-- A polygonal chain `γ` is strictly convex if it is either strictly CCW or strictly CW. -/
def IsStrictConvexChain (γ : List Point) : Prop :=
  IsStrictCCWChain γ ∨ IsStrictCCWChain γ.reverse

/-- Reversing a strictly convex chain preserves strict convexity. -/
theorem IsStrictConvexChain.reverse {γ : List Point} (h : IsStrictConvexChain γ) :
    IsStrictConvexChain γ.reverse := by
  rcases h with h1 | h2
  · exact Or.inr (by simpa using h1)
  · exact Or.inl h2

/-- Every CCW hull path of a `CCWPolygon` is strictly CCW convex. -/
theorem CCWPolygon.ccwHullPath_isStrictCCWChain {P : Finset Point} (C : CCWPolygon P)
    (i j : Fin P.card) : IsStrictCCWChain (C.ccwHullPath i j) := by
  intro a b c ha hb hc hab hbc
  simp only [CCWPolygon.ccwHullPath_eq, List.length_map, List.length_range] at ha hb hc
  simp only [CCWPolygon.ccwHullPath_eq, List.getElem_map, List.getElem_range]
  have hd_lt : cycDist i j < P.card := cycDist_lt i j
  have ha_lt : a < P.card := by omega
  have hb_lt : b < P.card := by omega
  have hc_lt : c < P.card := by omega
  have hord : CycOrder (cycShift i a) (cycShift i b) (cycShift i c) := by
    have hda : cycDist i (cycShift i a) = a := cycDist_cycShift i ha_lt
    have hdb : cycDist i (cycShift i b) = b := cycDist_cycShift i hb_lt
    have hdc : cycDist i (cycShift i c) = c := cycDist_cycShift i hc_lt
    by_cases ha0 : a = 0
    · subst ha0
      rw [cycShift_zero, cycOrder_iff]
      omega
    · have h1 : CycOrder i (cycShift i a) (cycShift i b) :=
        (cycOrder_iff _ _ _).mpr ⟨by omega, by omega⟩
      have h2 : CycOrder i (cycShift i b) (cycShift i c) :=
        (cycOrder_iff _ _ _).mpr ⟨by omega, by omega⟩
      exact h1.tail h2
  exact C.orient_pos_pt hord

/-- Every CCW hull path is strictly convex. -/
theorem CCWPolygon.ccwHullPath_isStrictConvexChain {P : Finset Point} (C : CCWPolygon P)
    (i j : Fin P.card) : IsStrictConvexChain (C.ccwHullPath i j) :=
  Or.inl (C.ccwHullPath_isStrictCCWChain i j)

/-- Every CW hull path is strictly convex. -/
theorem CCWPolygon.cwHullPath_isStrictConvexChain {P : Finset Point} (C : CCWPolygon P)
    (i j : Fin P.card) : IsStrictConvexChain (C.cwHullPath i j) :=
  Or.inr (by
    rw [CCWPolygon.cwHullPath_eq, List.reverse_reverse]
    exact C.ccwHullPath_isStrictCCWChain j i)

private lemma isStrictCCWChain_tail {a : Point} {t : List Point}
    (h : IsStrictCCWChain (a :: t)) : IsStrictCCWChain t := by
  intro i j k hi hj hk hij hjk
  exact h (i + 1) (j + 1) (k + 1) (by simpa) (by simpa) (by simpa) (by omega) (by omega)

private lemma convexChain_length_le_triangle_sides_ccw :
    ∀ (n : ℕ) (γ : List Point) (p x q : Point),
      γ.length = n →
      IsStrictCCWChain γ →
      γ.head? = some p →
      γ.getLast? = some q →
      (∀ z ∈ γ, z ∈ convexHull ℝ ({p, x, q} : Set Point)) →
      chainLength γ ≤ dist p x + dist x q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ p x q hlen hccw hhead hlast hsub
    match γ with
    | [] => simp at hhead
    | [a] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [chainLength_singleton]; exact add_nonneg dist_nonneg dist_nonneg
    | [a, b] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      rw [chainLength_pair]
      exact dist_triangle a x b
    | a :: b :: c :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hlast_tail : (b :: c :: rest).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using hlast
      have hq_idx : (a :: b :: c :: rest)[(a :: b :: c :: rest).length - 1]'(by simp) = q := by
        have hget := List.getLast?_eq_getElem? (l := a :: b :: c :: rest)
        rw [hlast, List.getElem?_eq_getElem (by simp)] at hget
        exact Option.some.inj hget.symm
      have ho_abq : 0 < orient a b q := by
        have h := hccw 0 1 ((a :: b :: c :: rest).length - 1) (by simp) (by simp) (by simp)
          (by omega) (by simp)
        rw [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero, hq_idx] at h
        exact h
      have hb_mem : b ∈ convexHull ℝ ({a, x, q} : Set Point) := hsub b (by simp)
      have hD_pos : 0 < orient a x q := by
        by_contra hle
        push Not at hle
        have hconv : Convex ℝ {z : Point | orient a z q ≤ 0} := by
          intro u hu v hv r s hr hs hrs
          change orient a u q ≤ 0 at hu
          change orient a v q ≤ 0 at hv
          change orient a (r • u + s • v) q ≤ 0
          rw [orient_swap_bc, orient_convex_combo_right a q u v hrs]
          rw [orient_swap_bc] at hu hv
          nlinarith
        have hsub0 : ({a, x, q} : Set Point) ⊆ {z : Point | orient a z q ≤ 0} := by
          intro z hz
          simp only [mem_insert_iff, mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · simp
          · exact hle
          · simp
        have hble : orient a b q ≤ 0 := convexHull_min hsub0 hconv hb_mem
        linarith
      obtain ⟨hsum_b, hcomb_b⟩ := barycentric_eq_of_orient_pos (p := b) hD_pos
      obtain ⟨h1_b, h2_b, _⟩ := (mem_convexHull_triple_iff_orient hD_pos).mp hb_mem
      set D := orient a x q
      set α₁ := orient b x q / D
      set β₁ := orient a b q / D
      set γ₁ := orient a x b / D
      have hα₁_nn : 0 ≤ α₁ := by
        dsimp [α₁]; rw [orient_cycle]; exact div_nonneg h2_b hD_pos.le
      have hβ₁_pos : 0 < β₁ := div_pos ho_abq hD_pos
      have hγ₁_nn : 0 ≤ γ₁ := div_nonneg h1_b hD_pos.le
      have hbg_pos : 0 < β₁ + γ₁ := by linarith
      let w : Point := (β₁ / (β₁ + γ₁)) • x + (γ₁ / (β₁ + γ₁)) • q
      have hw_seg : dist x w + dist w q = dist x q := by
        have hline : w = AffineMap.lineMap x q (γ₁ / (β₁ + γ₁)) := by
          rw [AffineMap.lineMap_apply_module]
          have h1 : 1 - γ₁ / (β₁ + γ₁) = β₁ / (β₁ + γ₁) := by
            field_simp [hbg_pos.ne']; ring
          rw [h1]
        rw [hline, dist_comm x, dist_lineMap_left, dist_lineMap_right]
        have ht0 : 0 ≤ γ₁ / (β₁ + γ₁) := div_nonneg hγ₁_nn hbg_pos.le
        have ht1 : γ₁ / (β₁ + γ₁) ≤ 1 := (div_le_one hbg_pos).mpr (by linarith)
        rw [Real.norm_of_nonneg ht0, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        ring
      have hb_seg : dist a b + dist b w = dist a w := by
        have hline : b = AffineMap.lineMap a w (β₁ + γ₁) := by
          rw [AffineMap.lineMap_apply_module]
          have h1 : 1 - (β₁ + γ₁) = α₁ := by linarith [hsum_b]
          rw [h1, ← hcomb_b]
          dsimp [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_pos.ne',
            mul_div_cancel₀ _ hbg_pos.ne', add_assoc]
        rw [hline, dist_comm a, dist_lineMap_left, dist_lineMap_right]
        have hs1 : β₁ + γ₁ ≤ 1 := by linarith [hsum_b, hα₁_nn]
        rw [Real.norm_of_nonneg hbg_pos.le, Real.norm_of_nonneg (sub_nonneg.mpr hs1)]
        ring
      have htri_axw : dist a w ≤ dist a x + dist x w := dist_triangle a x w
      cases rest with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hlast_tail
        subst hlast_tail
        rw [chainLength_cons_cons, chainLength_pair]
        have htri_bwq : dist b c ≤ dist b w + dist w c := dist_triangle b w c
        linarith
      | cons d rest' =>
        have hbg1 : β₁ / (β₁ + γ₁) + γ₁ / (β₁ + γ₁) = 1 := by field_simp [hbg_pos.ne']
        have hα₁_pos : 0 < α₁ := by
          by_contra hα0
          have hαeq : α₁ = 0 := le_antisymm (not_lt.mp hα0) hα₁_nn
          have hc_mem : c ∈ convexHull ℝ ({a, x, q} : Set Point) := hsub c (by simp)
          obtain ⟨_, h2_c, _⟩ := (mem_convexHull_triple_iff_orient hD_pos).mp hc_mem
          have ho_bcq : 0 < orient b c q := by
            have h := hccw 1 2 ((a :: b :: c :: d :: rest').length - 1) (by simp) (by simp)
              (by simp) (by omega) (by simp)
            rw [hq_idx] at h
            exact h
          have hb_eq_w : b = w := by
            have : b = (β₁ + γ₁) • w := by
              rw [← hcomb_b, hαeq, zero_smul, zero_add]
              dsimp [w]
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_pos.ne',
                mul_div_cancel₀ _ hbg_pos.ne']
            have hbg_one : β₁ + γ₁ = 1 := by linarith [hsum_b, hαeq]
            rw [this, hbg_one, one_smul]
          have ho_bqc : orient b q c = (β₁ / (β₁ + γ₁)) * orient x q c := by
            rw [hb_eq_w, orient_cycle, orient_cycle x q c]
            dsimp [w]
            rw [orient_convex_combo_right q c x q hbg1, orient_self_right, mul_zero, add_zero]
          rw [orient_swap_bc] at ho_bqc
          have : 0 ≤ (β₁ / (β₁ + γ₁)) * orient x q c :=
            mul_nonneg (div_nonneg hβ₁_pos.le hbg_pos.le) h2_c
          linarith
        have hbwq_pos : 0 < orient b w q := by
          have h1 : orient b w q = (β₁ / (β₁ + γ₁)) * orient b x q := by
            rw [orient_swap_bc b q w, orient_swap_bc b q x]
            dsimp [w]
            rw [orient_convex_combo_right b q x q hbg1, orient_self_mid, mul_zero, add_zero]
            ring
          rw [h1]
          have hbxq : 0 < orient b x q := by
            have : orient b x q = α₁ * D := by dsimp [α₁]; field_simp [hD_pos.ne']
            rw [this]; exact mul_pos hα₁_pos hD_pos
          exact mul_pos (div_pos hβ₁_pos hbg_pos) hbxq
        have htail_sub : ∀ z ∈ (b :: c :: d :: rest'),
            z ∈ convexHull ℝ ({b, w, q} : Set Point) := by
          intro z hz
          rw [mem_convexHull_triple_iff_orient hbwq_pos]
          obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
          have hzk' : (a :: b :: c :: d :: rest')[k + 1]'(by
              simp only [List.length_cons] at hk ⊢; omega) = z := by
            simpa using hzk
          have hz_tri := hsub z (List.mem_cons_of_mem a hz)
          obtain ⟨_, h2_z, _⟩ := (mem_convexHull_triple_iff_orient hD_pos).mp hz_tri
          have h_abz : 0 ≤ orient a b z := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [List.getElem_cons_zero] at hzk; rw [← hzk]; simp
            · exact (hccw 0 1 (k + 1) (by simp) (by simp)
                (by simp only [List.length_cons] at hk ⊢; omega)
                (by omega) (by omega)).le.trans_eq (by rw [hzk']; rfl)
          have h_bqz : 0 ≤ orient q b z := by
            rw [orient_swap_ab, orient_swap_bc, neg_neg]
            by_cases hk0 : k = 0
            · subst hk0; simp only [List.getElem_cons_zero] at hzk; rw [← hzk]; simp
            · by_cases hklast : k + 1 = (a :: b :: c :: d :: rest').length - 1
              · have hzq : z = q := by
                  rw [← hzk']; simp only [hklast]; exact hq_idx
                rw [hzq]; simp
              · have h := hccw 1 (k + 1) ((a :: b :: c :: d :: rest').length - 1)
                  (by simp) (by simp only [List.length_cons] at hk ⊢; omega) (by simp)
                  (by omega) (by simp only [List.length_cons] at hk hklast ⊢; omega)
                rw [List.getElem_cons_succ, List.getElem_cons_zero, hzk', hq_idx] at h
                exact h.le
          refine ⟨?_, ?_, h_bqz⟩
          · have hwb : orient b w z = (α₁ / (β₁ + γ₁)) * orient a b z := by
              have hb_lin : b = α₁ • a + (β₁ + γ₁) • w := by
                rw [← hcomb_b]; dsimp [w]
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_pos.ne',
                  mul_div_cancel₀ _ hbg_pos.ne', add_assoc]
              have h1 : (β₁ + γ₁) * orient b w z = α₁ * orient a b z := by
                have hbg_eq : β₁ + γ₁ = 1 - α₁ := by linarith [hsum_b]
                have hbw0 : (β₁ + γ₁) * (w 0 - b 0) = α₁ * (b 0 - a 0) := by
                  have h := congrArg (fun p : Point ↦ p 0) hb_lin
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
                  rw [hbg_eq] at h ⊢; linarith
                have hbw1 : (β₁ + γ₁) * (w 1 - b 1) = α₁ * (b 1 - a 1) := by
                  have h := congrArg (fun p : Point ↦ p 1) hb_lin
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
                  rw [hbg_eq] at h ⊢; linarith
                simp only [orient_eq]
                calc (β₁ + γ₁) * ((w 0 - b 0) * (z 1 - b 1) - (w 1 - b 1) * (z 0 - b 0))
                    = ((β₁ + γ₁) * (w 0 - b 0)) * (z 1 - b 1) -
                        ((β₁ + γ₁) * (w 1 - b 1)) * (z 0 - b 0) := by ring
                  _ = (α₁ * (b 0 - a 0)) * (z 1 - b 1) -
                        (α₁ * (b 1 - a 1)) * (z 0 - b 0) := by rw [hbw0, hbw1]
                  _ = α₁ * ((b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0)) := by ring
              field_simp [hbg_pos.ne']
              linarith
            rw [hwb]
            exact mul_nonneg (div_nonneg hα₁_pos.le hbg_pos.le) h_abz
          · have hwq : orient w q z = (β₁ / (β₁ + γ₁)) * orient x q z := by
              rw [orient_cycle, orient_cycle x q z]
              dsimp [w]
              rw [orient_convex_combo_right q z x q hbg1, orient_self_right, mul_zero, add_zero]
            rw [hwq]
            exact mul_nonneg (div_nonneg hβ₁_pos.le hbg_pos.le) h2_z
        have hrec := ih (b :: c :: d :: rest').length (by simp [← hlen])
          (b :: c :: d :: rest') b w q rfl (isStrictCCWChain_tail hccw) rfl hlast_tail htail_sub
        rw [chainLength_cons_cons]
        linarith

/-- **Observation 2 (`obs:convex-chain` / `obs:chain-triangle`)**: If `γ` is a strictly convex
polygonal chain from `p` to `q` contained in the triangle `convexHull ℝ {p, x, q}`, then
`chainLength γ ≤ dist p x + dist x q`. -/
theorem convexChain_length_le_triangle_sides {γ : List Point} {p x q : Point}
    (hconv : IsStrictConvexChain γ) (hhead : γ.head? = some p) (hlast : γ.getLast? = some q)
    (hsub : ∀ z ∈ γ, z ∈ convexHull ℝ ({p, x, q} : Set Point)) :
    chainLength γ ≤ dist p x + dist x q := by
  rcases hconv with hccw | hcw
  · exact convexChain_length_le_triangle_sides_ccw γ.length γ p x q rfl hccw hhead hlast hsub
  · rw [← chainLength_reverse, add_comm, dist_comm p x, dist_comm x q]
    have hhead' : γ.reverse.head? = some q := by rw [List.head?_reverse]; exact hlast
    have hlast' : γ.reverse.getLast? = some p := by rw [List.getLast?_reverse]; exact hhead
    have hsub' : ∀ z ∈ γ.reverse, z ∈ convexHull ℝ ({q, x, p} : Set Point) := by
      intro z hz
      have heq : ({q, x, p} : Set Point) = {p, x, q} := by ext w; simp [or_comm, or_left_comm]
      rw [heq]; exact hsub z (List.mem_reverse.mp hz)
    exact convexChain_length_le_triangle_sides_ccw γ.reverse.length γ.reverse q x p rfl hcw
      hhead' hlast' hsub'

/-! ### Observation 5 (`obs:short-subchains`) and Rectangle Perimeter Bound -/

/-- A polygonal chain is `x`-monotone if its `x`-coordinates are weakly increasing or weakly
decreasing. -/
def IsXMonotone (γ : List Point) : Prop :=
  γ.Pairwise (fun a b ↦ a 0 ≤ b 0) ∨ γ.Pairwise (fun a b ↦ b 0 ≤ a 0)

/-- Characterization of `IsXMonotone`. -/
theorem isXMonotone_iff (γ : List Point) :
    IsXMonotone γ ↔ γ.Pairwise (fun a b ↦ a 0 ≤ b 0) ∨ γ.Pairwise (fun a b ↦ b 0 ≤ a 0) := by rfl

/-- Sum of `|xᵢ₊₁ - xᵢ|` along a list of reals. -/
private def realVar : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => |b - a| + realVar (b :: t)

private lemma realVar_map_neg (u : List ℝ) : realVar (u.map (- ·)) = realVar u := by
  match u with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp only [List.map_cons, realVar]
    have h1 : |-b - -a| = |b - a| := by
      rw [show -b - -a = -(b - a) by ring, abs_neg]
    have hrec := realVar_map_neg (b :: t)
    simp only [List.map_cons] at hrec
    rw [h1, hrec]

private lemma realVar_of_mono_inc : ∀ (l : List ℝ) (a b : ℝ),
    l.head? = some a → l.getLast? = some b → l.Pairwise (· ≤ ·) → realVar l = b - a := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x t ih =>
    intro a b hh hl hp
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; simp [realVar]
    | cons y t' =>
      rw [List.pairwise_cons] at hp
      have hxy : x ≤ y := hp.1 y List.mem_cons_self
      have hlt : (y :: t').getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
      have hrec := ih y b rfl hlt hp.2
      simp only [realVar, abs_of_nonneg (sub_nonneg.mpr hxy), hrec]
      ring

private lemma realVar_of_mono_dec : ∀ (l : List ℝ) (a b : ℝ),
    l.head? = some a → l.getLast? = some b → l.Pairwise (· ≥ ·) → realVar l = a - b := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x t ih =>
    intro a b hh hl hp
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; simp [realVar]
    | cons y t' =>
      rw [List.pairwise_cons] at hp
      have hxy : y ≤ x := hp.1 y List.mem_cons_self
      have hlt : (y :: t').getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
      have hrec := ih y b rfl hlt hp.2
      simp only [realVar, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hxy), hrec]
      ring

private lemma chainLength_le_realVar (γ : List Point) :
    chainLength γ ≤ realVar (γ.map (fun p ↦ p 0)) + realVar (γ.map (fun p ↦ p 1)) := by
  match γ with
  | [] => simp [realVar]
  | [_] => simp [realVar]
  | a :: b :: t =>
    simp only [chainLength_cons_cons, List.map_cons, realVar]
    have hd := dist_le_abs_add_abs a b
    rw [abs_sub_comm (a 0) (b 0), abs_sub_comm (a 1) (b 1)] at hd
    have ih := chainLength_le_realVar (b :: t)
    simp only [List.map_cons] at ih
    linarith

private lemma realVar_valley_aux : ∀ (u : List ℝ) (H y : ℝ),
    u.head? = some y → (∀ z ∈ u, |z| ≤ H) →
    (∀ i : ℕ, (hi : i + 2 < u.length) → u[i] ≤ u[i + 1] → u[i + 1] ≤ u[i + 2]) →
    ∃ m ∈ u, realVar u ≤ y + H - 2 * m := by
  intro u
  induction u with
  | nil => intro _ _ h; simp at h
  | cons x s ihs =>
    intro H y hy hs hvu
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    cases s with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have hxH : x ≤ H := le_of_abs_le (hs x List.mem_cons_self)
      simp [realVar]; linarith
    | cons y₁ s' =>
      by_cases hxy : x ≤ y₁
      · have hpair : (x :: y₁ :: s').Pairwise (· ≤ ·) := by
          have hstep : ∀ i : ℕ, (hi : i + 1 < (x :: y₁ :: s').length) →
              (x :: y₁ :: s')[i] ≤ (x :: y₁ :: s')[i + 1] := by
            intro i
            induction i with
            | zero => intro _; exact hxy
            | succ i ihi => intro hi; exact hvu i hi (ihi (by omega))
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
          clear hij
          induction d with
          | zero => exact hstep i hj
          | succ d ihd => exact le_trans (ihd (by omega)) (hstep (i + d + 1) hj)
        obtain ⟨yl, hyl⟩ := Option.isSome_iff_exists.mp
          (List.getLast?_isSome.mpr (List.cons_ne_nil x (y₁ :: s')))
        have hylH : yl ≤ H := le_of_abs_le (hs yl (List.mem_of_getLast? hyl))
        rw [realVar_of_mono_inc (x :: y₁ :: s') x yl rfl hyl hpair]
        refine ⟨x, List.mem_cons_self, ?_⟩
        linarith
      · obtain ⟨m, hm, hvar⟩ := ihs H y₁ rfl
          (fun z hz ↦ hs z (List.mem_cons_of_mem x hz))
          (fun i hi hle ↦ hvu (i + 1) (by simpa using hi) hle)
        refine ⟨m, List.mem_cons_of_mem x hm, ?_⟩
        simp only [realVar, abs_sub_comm y₁ x,
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]
        linarith

private lemma realVar_valley_le (l : List ℝ) (H y₀ : ℝ)
    (hh : l.head? = some y₀) (hbd : ∀ y ∈ l, |y| ≤ H)
    (hval : ∀ i : ℕ, (hi : i + 2 < l.length) → l[i] ≤ l[i + 1] → l[i + 1] ≤ l[i + 2]) :
    realVar l ≤ 3 * H + |y₀| := by
  obtain ⟨m, hm, hvar⟩ := realVar_valley_aux l H y₀ hh hbd hval
  have hm_ge : -H ≤ m := neg_le_of_abs_le (hbd m hm)
  have hy_le : y₀ ≤ |y₀| := le_abs_self y₀
  linarith

private lemma realVar_peak_le (l : List ℝ) (H y₀ : ℝ) (hh : l.head? = some y₀)
    (hbd : ∀ y ∈ l, |y| ≤ H)
    (hpeak : ∀ i : ℕ, (hi : i + 2 < l.length) → l[i + 1] ≤ l[i] → l[i + 2] ≤ l[i + 1]) :
    realVar l ≤ 3 * H + |y₀| := by
  let l' := l.map (- ·)
  rw [← realVar_map_neg l]
  have hh' : l'.head? = some (-y₀) := by simp [l', List.head?_map, hh]
  have hbd' : ∀ y ∈ l', |y| ≤ H := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    simpa [abs_neg] using hbd z hz
  have hval' : ∀ i : ℕ, (hi : i + 2 < l'.length) → l'[i] ≤ l'[i + 1] → l'[i + 1] ≤ l'[i + 2] := by
    intro i hi hle
    simp only [l', List.length_map] at hi
    simp only [l', List.getElem_map, neg_le_neg_iff] at hle ⊢
    exact hpeak i hi hle
  simpa [abs_neg] using realVar_valley_le l' H (-y₀) hh' hbd' hval'

/-- **Observation 5 (`obs:short-subchains`)**: An `x`-monotone strictly convex polygonal chain `γ`
contained in `[-bL, bL] × [-hL, hL]` (`b, h, L ≥ 0`) starting at `z` has length at most
`bL + |x_z| + 3hL + |y_z|`. -/
theorem xMonotone_convexChain_length_le {γ : List Point} {b h L : ℝ} {z : Point}
    (hconv : IsStrictConvexChain γ) (hmono : IsXMonotone γ)
    (hhead : γ.head? = some z)
    (hrect : ∀ p ∈ γ, |p 0| ≤ b * L ∧ |p 1| ≤ h * L) :
    chainLength γ ≤ b * L + |z 0| + 3 * h * L + |z 1| := by
  have hne : γ ≠ [] := by intro h; simp [h] at hhead
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  have hw_mem : w ∈ γ := List.mem_of_getLast? hw
  have hx_var : realVar (γ.map (fun p ↦ p 0)) ≤ b * L + |z 0| := by
    have hmap_head : (γ.map (fun p ↦ p 0)).head? = some (z 0) := by simp [List.head?_map, hhead]
    have hmap_last : (γ.map (fun p ↦ p 0)).getLast? = some (w 0) := by simp [List.getLast?_map, hw]
    rcases hmono with hinc | hdec
    · rw [realVar_of_mono_inc _ (z 0) (w 0) hmap_head hmap_last
        (List.pairwise_map.mpr hinc)]
      linarith [le_of_abs_le (hrect w hw_mem).1, neg_le_abs (z 0)]
    · rw [realVar_of_mono_dec _ (z 0) (w 0) hmap_head hmap_last
        (List.pairwise_map.mpr hdec)]
      linarith [neg_le_of_abs_le (hrect w hw_mem).1, le_abs_self (z 0)]
  have horient_all : (∀ i : ℕ, (hi : i + 2 < γ.length) → 0 < orient γ[i] γ[i + 1] γ[i + 2]) ∨
      (∀ i : ℕ, (hi : i + 2 < γ.length) → orient γ[i] γ[i + 1] γ[i + 2] < 0) := by
    rcases hconv with hccw | hcw
    · left
      intro i hi
      exact hccw i (i + 1) (i + 2) (by omega) (by omega) hi (by omega) (by omega)
    · right
      intro i hi
      have hrev := hcw (γ.length - 1 - (i + 2)) (γ.length - 1 - (i + 1)) (γ.length - 1 - i)
        (by simp; omega) (by simp; omega) (by simp; omega) (by omega) (by omega)
      simp only [List.getElem_reverse] at hrev
      have h1 : γ.length - 1 - (γ.length - 1 - (i + 2)) = i + 2 := by omega
      have h2 : γ.length - 1 - (γ.length - 1 - (i + 1)) = i + 1 := by omega
      have h3 : γ.length - 1 - (γ.length - 1 - i) = i := by omega
      simp only [h1, h2, h3] at hrev
      rw [orient_swap_ac] at hrev
      linarith
  have hy_var : realVar (γ.map (fun p ↦ p 1)) ≤ 3 * (h * L) + |z 1| := by
    have hmap_head : (γ.map (fun p ↦ p 1)).head? = some (z 1) := by simp [List.head?_map, hhead]
    have hmap_bd : ∀ y ∈ γ.map (fun p ↦ p 1), |y| ≤ h * L := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact (hrect p hp).2
    rcases hmono with hinc | hdec <;> rcases horient_all with hpos | hneg
    · refine realVar_valley_le _ (h * L) (z 1) hmap_head hmap_bd fun i hi hle ↦ ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at hle ⊢
      have ho := hpos i hi
      have hx1 : γ[i] 0 ≤ γ[i + 1] 0 :=
        List.pairwise_iff_getElem.mp hinc i (i + 1) (by omega) (by omega) (by omega)
      have hx2 : γ[i + 1] 0 ≤ γ[i + 2] 0 :=
        List.pairwise_iff_getElem.mp hinc (i + 1) (i + 2) (by omega) hi (by omega)
      rw [orient_eq] at ho; nlinarith
    · refine realVar_peak_le _ (h * L) (z 1) hmap_head hmap_bd fun i hi hle ↦ ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at hle ⊢
      have ho := hneg i hi
      have hx1 : γ[i] 0 ≤ γ[i + 1] 0 :=
        List.pairwise_iff_getElem.mp hinc i (i + 1) (by omega) (by omega) (by omega)
      have hx2 : γ[i + 1] 0 ≤ γ[i + 2] 0 :=
        List.pairwise_iff_getElem.mp hinc (i + 1) (i + 2) (by omega) hi (by omega)
      rw [orient_eq] at ho; nlinarith
    · refine realVar_peak_le _ (h * L) (z 1) hmap_head hmap_bd fun i hi hle ↦ ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at hle ⊢
      have ho := hpos i hi
      have hx1 : γ[i + 1] 0 ≤ γ[i] 0 :=
        List.pairwise_iff_getElem.mp hdec i (i + 1) (by omega) (by omega) (by omega)
      have hx2 : γ[i + 2] 0 ≤ γ[i + 1] 0 :=
        List.pairwise_iff_getElem.mp hdec (i + 1) (i + 2) (by omega) hi (by omega)
      rw [orient_eq] at ho; nlinarith
    · refine realVar_valley_le _ (h * L) (z 1) hmap_head hmap_bd fun i hi hle ↦ ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map] at hle ⊢
      have ho := hneg i hi
      have hx1 : γ[i + 1] 0 ≤ γ[i] 0 :=
        List.pairwise_iff_getElem.mp hdec i (i + 1) (by omega) (by omega) (by omega)
      have hx2 : γ[i + 2] 0 ≤ γ[i + 1] 0 :=
        List.pairwise_iff_getElem.mp hdec (i + 1) (i + 2) (by omega) hi (by omega)
      rw [orient_eq] at ho; nlinarith
  have hlen := chainLength_le_realVar γ
  linarith

/-- Total variation along a strictly CCW convex chain `γ` of a coordinate projection `coord`
taking values in `[-M, M]` is at most `4M`. -/
private lemma realVar_coord_strictCCW_le {γ : List Point} {M : ℝ} (hM : 0 ≤ M)
    (hccw : IsStrictCCWChain γ) (coord : Fin 2) (hbd : ∀ p ∈ γ, |p coord| ≤ M) :
    realVar (γ.map (fun p ↦ p coord)) ≤ 4 * M := by
  by_cases hlen : γ.length ≤ 1
  · match γ with
    | [] => simp [realVar]; linarith
    | [_] => simp [realVar]; linarith
    | _ :: _ :: _ => simp at hlen
  · have h2 : 2 ≤ γ.length := by omega
    let n := γ.length
    let f : Fin n → Point := fun i ↦ γ[i.val]
    have hcyc_orient : ∀ i j k : Fin n, CycOrder i j k → 0 < orient (f i) (f j) (f k) := by
      intro i j k hord
      rcases hord.lt_cases with ⟨hij, hjk⟩ | ⟨hjk, hki⟩ | ⟨hki, hij⟩
      · exact hccw i.val j.val k.val i.isLt j.isLt k.isLt hij hjk
      · rw [orient_cycle]
        exact hccw j.val k.val i.val j.isLt k.isLt i.isLt hjk hki
      · rw [orient_cycle, orient_cycle]
        exact hccw k.val i.val j.val k.isLt i.isLt j.isLt hki hij
    have hno_cross_coord : ∀ a b c d : Fin n, CycOrder a b c → CycOrder a c d →
        ¬ (f a coord < f b coord ∧ f c coord < f b coord ∧ f c coord < f d coord ∧
            f a coord < f d coord) := by
      intro a b c d habc hacd hlt
      have hcross : SegmentsCross (f a) (f c) (f b) (f d) := by
        refine segmentsCross_of_orient_signs ?_ ?_
        · have h1 := hcyc_orient a b c habc
          have h2 := hcyc_orient a c d hacd
          rw [orient_swap_bc] at h1; nlinarith
        · have h1 := hcyc_orient d a b (habc.four_cycle hacd)
          have h2 := hcyc_orient b c d (habc.tail hacd)
          rw [orient_cycle, orient_cycle] at h1
          rw [orient_swap_bc] at h2
          nlinarith
      rcases (segmentsCross_iff _ _ _ _).mp hcross with ⟨p, hp1, hp2⟩
      rw [openSegment_eq_image_lineMap] at hp1 hp2
      rcases hp1 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases hp2 with ⟨t, ⟨ht0, ht1⟩, hp⟩
      have hcoord : (1 - s) * f a coord + s * f c coord = (1 - t) * f b coord + t * f d coord := by
        have := congrArg (fun q : Point ↦ q coord) hp.symm
        simpa only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] using this
      have hL : (1 - s) * f a coord + s * f c coord ≤ max (f a coord) (f c coord) := by
        nlinarith [le_max_left (f a coord) (f c coord), le_max_right (f a coord) (f c coord)]
      have hR : min (f b coord) (f d coord) ≤ (1 - t) * f b coord + t * f d coord := by
        nlinarith [min_le_left (f b coord) (f d coord), min_le_right (f b coord) (f d coord)]
      have hsep : max (f a coord) (f c coord) < min (f b coord) (f d coord) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨hlt.1, hlt.2.2.2⟩, ⟨hlt.2.1, hlt.2.2.1⟩⟩
      linarith
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨iMin, _, hMin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ f i coord) huniv
    obtain ⟨iMax, _, hMax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ f i coord) huniv
    let g : ℕ → ℝ := fun s ↦ if h : s < n then f ⟨s, h⟩ coord else 0
    have hsum_realVar : ∀ k : ℕ,
        realVar ((List.range (k + 1)).map g) = ∑ s ∈ Finset.range k, |g (s + 1) - g s| := by
      intro k
      induction k with
      | zero => simp [realVar]
      | succ k ih =>
        have hcons : ∀ (l : List ℝ) (x : ℝ),
            realVar (l ++ [x]) = match l.getLast? with
              | none => 0
              | some y => realVar l + |x - y| := by
          intro l x
          induction l with
          | nil => simp [realVar]
          | cons a t iht =>
            cases t with
            | nil => simp [realVar]
            | cons b t' =>
              simp only [List.cons_append, realVar, List.getLast?_cons_cons] at iht ⊢
              rw [iht]
              cases hlast : (b :: t').getLast? with
              | none => simp at hlast
              | some y => simp [add_assoc]
        rw [List.range_succ, List.map_append, List.map_singleton, hcons]
        have hlast : ((List.range (k + 1)).map g).getLast? = some (g k) := by
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        rw [hlast, ih, Finset.sum_range_succ]
    have hgamma_eq : γ.map (fun p ↦ p coord) = (List.range n).map g := by
      apply List.ext_getElem (by simp [n])
      intro i hi1 hi2
      simp only [List.length_map] at hi1
      simp only [List.getElem_map, List.getElem_range, g, show i < n by omega, ↓reduceDIte, f]
    have hle_cycle : realVar (γ.map (fun p ↦ p coord)) ≤
        ∑ i : Fin n, |f (cycNext i) coord - f i coord| := by
      rw [hgamma_eq]
      have hn_eq : n = (n - 1) + 1 := by dsimp [n]; omega
      have hcast : (List.range n).map g = (List.range ((n - 1) + 1)).map g := by
        rw [← hn_eq]
      rw [hcast, hsum_realVar (n - 1)]
      have hsum_eq : (∑ i : Fin n, |f (cycNext i) coord - f i coord|) =
          (∑ s ∈ Finset.range (n - 1), |g (s + 1) - g s|) +
            |f ⟨0, by omega⟩ coord - f ⟨n - 1, by omega⟩ coord| := by
        have hlift : (∑ i : Fin n, |f (cycNext i) coord - f i coord|) =
            ∑ i : Fin n, if h : i.val < n then
              |f (cycNext ⟨i.val, h⟩) coord - f ⟨i.val, h⟩ coord| else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [hlift, Fin.sum_univ_eq_sum_range (fun s ↦ if h : s < n then
            |f (cycNext ⟨s, h⟩) coord - f ⟨s, h⟩ coord| else 0)]
        have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by rw [← hn_eq]
        rw [hrange, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hslt : s < n - 1 := Finset.mem_range.mp hs
          simp only [g, show s < n by omega, show s + 1 < n by omega, ↓reduceDIte]
          have hnext : cycNext (⟨s, show s < n by omega⟩ : Fin n) =
              (⟨s + 1, show s + 1 < n by omega⟩ : Fin n) := by
            apply Fin.ext
            rw [cycNext_val]
            exact Nat.mod_eq_of_lt (show s + 1 < n by omega)
          rw [hnext]
        · simp only [show n - 1 < n by omega, ↓reduceDIte]
          have hnext : cycNext (⟨n - 1, show n - 1 < n by omega⟩ : Fin n) =
              (⟨0, show 0 < n by omega⟩ : Fin n) := by
            apply Fin.ext
            rw [cycNext_val]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [hnext]
      rw [hsum_eq]
      linarith [abs_nonneg (f ⟨0, by omega⟩ coord - f ⟨n - 1, by omega⟩ coord)]
    have hshift_bij : (∑ i : Fin n, |f (cycNext i) coord - f i coord|) =
        ∑ s ∈ Finset.range n,
          |f (cycShift iMin (s + 1)) coord - f (cycShift iMin s) coord| := by
      let eShift : Fin n ≃ Fin n :=
        { toFun := fun i ↦ ⟨cycDist iMin i, cycDist_lt iMin i⟩
          invFun := fun j ↦ cycShift iMin j.val
          left_inv := fun i ↦ cycShift_cycDist iMin i
          right_inv := fun j ↦ Fin.ext (cycDist_cycShift iMin j.isLt) }
      have hbij : (∑ i : Fin n, |f (cycNext i) coord - f i coord|) =
          ∑ j : Fin n,
            |f (cycNext (cycShift iMin j.val)) coord - f (cycShift iMin j.val) coord| := by
        refine Fintype.sum_equiv eShift _ _ fun i ↦ ?_
        have hback : cycShift iMin (eShift i).val = i := cycShift_cycDist iMin i
        rw [hback]
      rw [hbij, Fin.sum_univ_eq_sum_range (fun s ↦
        |f (cycNext (cycShift iMin s)) coord - f (cycShift iMin s) coord|)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [cycShift_succ]
    let dMax := cycDist iMin iMax
    have hdMax_lt : dMax < n := cycDist_lt iMin iMax
    have hinc : ∀ s < dMax,
        f (cycShift iMin s) coord ≤ f (cycShift iMin (s + 1)) coord := by
      intro s hs
      by_contra hgt
      push Not at hgt
      have hs0 : 0 < s := by
        by_contra h0
        have hseq : s = 0 := by omega
        subst hseq
        rw [cycShift_zero] at hgt
        exact absurd hgt (not_lt.mpr (hMin (cycShift iMin 1) (Finset.mem_univ _)))
      have hord1 : CycOrder iMin (cycShift iMin s) (cycShift iMin (s + 1)) := by
        rw [cycOrder_iff, cycDist_cycShift iMin (by omega), cycDist_cycShift iMin (by omega)]
        omega
      have hord2 : CycOrder iMin (cycShift iMin (s + 1)) iMax := by
        by_cases hlast : s + 1 = dMax
        · exfalso
          rw [hlast, show cycShift iMin dMax = iMax from cycShift_cycDist iMin iMax] at hgt
          exact absurd hgt (not_lt.mpr (hMax (cycShift iMin s) (Finset.mem_univ _)))
        · rw [cycOrder_iff, cycDist_cycShift iMin (by omega)]
          exact ⟨by omega, by omega⟩
      have hlt_a : f iMin coord < f (cycShift iMin s) coord :=
        lt_of_le_of_lt (hMin (cycShift iMin (s + 1)) (Finset.mem_univ _)) hgt
      have hlt_d : f (cycShift iMin (s + 1)) coord < f iMax coord :=
        lt_of_lt_of_le hgt (hMax (cycShift iMin s) (Finset.mem_univ _))
      have hlt_ad : f iMin coord < f iMax coord :=
        lt_of_lt_of_le hlt_a (hMax (cycShift iMin s) (Finset.mem_univ _))
      exact hno_cross_coord iMin (cycShift iMin s) (cycShift iMin (s + 1)) iMax hord1 hord2
        ⟨hlt_a, hgt, hlt_d, hlt_ad⟩
    have hdec : ∀ s, dMax ≤ s → s < n →
        f (cycShift iMin (s + 1)) coord ≤ f (cycShift iMin s) coord := by
      intro s hsd hsn
      by_contra hgt
      push Not at hgt
      have hs_gt : dMax < s := by
        by_contra hle
        have hseq : s = dMax := by omega
        subst hseq
        rw [show cycShift iMin dMax = iMax from cycShift_cycDist iMin iMax] at hgt
        exact absurd hgt (not_lt.mpr (hMax (cycShift iMin (dMax + 1)) (Finset.mem_univ _)))
      have hs1_lt : s + 1 < n := by
        by_contra hge
        have hseq : s + 1 = n := by omega
        have hwrap : cycShift iMin (s + 1) = iMin := by
          apply Fin.ext
          rw [cycShift_val, hseq, Nat.add_mod_right, Nat.mod_eq_of_lt iMin.isLt]
        rw [hwrap] at hgt
        exact absurd hgt (not_lt.mpr (hMin (cycShift iMin s) (Finset.mem_univ _)))
      have hord1 : CycOrder iMin iMax (cycShift iMin s) := by
        rw [cycOrder_iff, cycDist_cycShift iMin (by omega)]
        have hd_pos : 0 < dMax := by
          by_contra hd0
          have heq : iMin = iMax := (cycDist_eq_zero_iff iMin iMax).mp (by omega)
          have h1 := hMin (cycShift iMin s) (Finset.mem_univ _)
          have h2 := hMax (cycShift iMin (s + 1)) (Finset.mem_univ _)
          rw [← heq] at h2; linarith
        exact ⟨hd_pos, hs_gt⟩
      have hord2 : CycOrder iMin (cycShift iMin s) (cycShift iMin (s + 1)) := by
        rw [cycOrder_iff, cycDist_cycShift iMin (by omega), cycDist_cycShift iMin hs1_lt]
        omega
      have hlt_a : f iMin coord < f (cycShift iMin (s + 1)) coord :=
        lt_of_le_of_lt (hMin (cycShift iMin s) (Finset.mem_univ _)) hgt
      have hlt_b : f (cycShift iMin s) coord < f iMax coord :=
        lt_of_lt_of_le hgt (hMax (cycShift iMin (s + 1)) (Finset.mem_univ _))
      have hlt_am : f iMin coord < f iMax coord :=
        lt_of_le_of_lt (hMin (cycShift iMin s) (Finset.mem_univ _)) hlt_b
      exact hno_cross_coord iMin iMax (cycShift iMin s) (cycShift iMin (s + 1)) hord1 hord2
        ⟨hlt_am, hlt_b, hgt, hlt_a⟩
    have hsplit : (∑ s ∈ Finset.range n,
          |f (cycShift iMin (s + 1)) coord - f (cycShift iMin s) coord|) =
        (∑ s ∈ Finset.range dMax,
          (f (cycShift iMin (s + 1)) coord - f (cycShift iMin s) coord)) +
        (∑ s ∈ Finset.Ico dMax n,
          (f (cycShift iMin s) coord - f (cycShift iMin (s + 1)) coord)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hdMax_lt.le]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (hinc s (Finset.mem_range.mp hs)))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hs
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hdec s h1 h2))]
    have htele1 : (∑ s ∈ Finset.range dMax,
          (f (cycShift iMin (s + 1)) coord - f (cycShift iMin s) coord)) =
        f iMax coord - f iMin coord := by
      rw [Finset.sum_range_sub (fun s ↦ f (cycShift iMin s) coord), cycShift_zero,
        show cycShift iMin dMax = iMax from cycShift_cycDist iMin iMax]
    have htele2 : (∑ s ∈ Finset.Ico dMax n,
          (f (cycShift iMin s) coord - f (cycShift iMin (s + 1)) coord)) =
        f iMax coord - f iMin coord := by
      have hsub := Finset.sum_Ico_sub (fun s ↦ f (cycShift iMin s) coord) hdMax_lt.le
      have hneg : (∑ s ∈ Finset.Ico dMax n,
            (f (cycShift iMin s) coord - f (cycShift iMin (s + 1)) coord)) =
          -(∑ s ∈ Finset.Ico dMax n,
            (f (cycShift iMin (s + 1)) coord - f (cycShift iMin s) coord)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hneg, hsub, show cycShift iMin dMax = iMax from cycShift_cycDist iMin iMax]
      have hwrap : cycShift iMin n = iMin := by
        apply Fin.ext
        rw [cycShift_val, Nat.add_mod_right, Nat.mod_eq_of_lt iMin.isLt]
      rw [hwrap]; ring
    have hbd_min : -M ≤ f iMin coord :=
      neg_le_of_abs_le (hbd (f iMin) (List.getElem_mem iMin.isLt))
    have hbd_max : f iMax coord ≤ M :=
      le_of_abs_le (hbd (f iMax) (List.getElem_mem iMax.isLt))
    linarith

/-- Every hull path (CCW or CW) contained in `[-bL, bL] × [-hL, hL]` has length at most the
perimeter `4bL + 4hL` of the rectangle. -/
theorem hullPath_length_le_rect_per {γ : List Point} {b h L : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hconv : IsStrictConvexChain γ)
    (hrect : ∀ p ∈ γ, |p 0| ≤ b * L ∧ |p 1| ≤ h * L) :
    chainLength γ ≤ 4 * b * L + 4 * h * L := by
  have hbL : 0 ≤ b * L := mul_nonneg hb hL
  have hhL : 0 ≤ h * L := mul_nonneg hh hL
  rcases hconv with hccw | hcw
  · have h1 := realVar_coord_strictCCW_le hbL hccw 0 (fun p hp ↦ (hrect p hp).1)
    have h2 := realVar_coord_strictCCW_le hhL hccw 1 (fun p hp ↦ (hrect p hp).2)
    have h3 := chainLength_le_realVar γ
    linarith
  · rw [← chainLength_reverse]
    have hrect' : ∀ p ∈ γ.reverse, |p 0| ≤ b * L ∧ |p 1| ≤ h * L := fun p hp ↦
      hrect p (List.mem_reverse.mp hp)
    have h1 := realVar_coord_strictCCW_le hbL hcw 0 (fun p hp ↦ (hrect' p hp).1)
    have h2 := realVar_coord_strictCCW_le hhL hcw 1 (fun p hp ↦ (hrect' p hp).2)
    have h3 := chainLength_le_realVar γ.reverse
    linarith

end Papers.arxiv_2608_09854
