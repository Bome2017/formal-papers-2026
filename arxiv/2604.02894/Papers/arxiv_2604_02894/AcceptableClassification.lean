module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.PlanarSumFree
public import Papers.arxiv_2604_02894.FishySetup
public import Papers.arxiv_2604_02894.AcceptableDefs
public import Papers.arxiv_2604_02894.AcceptableRowBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Papers.arxiv_2604_02894.FishySmallMax
import Papers.arxiv_2604_02894.AcceptableRowFour
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Classification of Acceptable Functions and Proposition 2.9

This module completes Section 4 from Christian Reiher and Sofia Zotova,
*"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`), under standard Lean axioms:

1. **Rich-row structure**: `clm_psi` ($y \in \Psi \implies 2y \notin \Psi$) and `clm_strange`
   ($\exists y \in \Psi,\, g(R_{2y}) \ge 5$).
2. **Final estimates on the normalized Figure 4.7 configuration**: `clm_1129` ($g(-1, 2) < 1.5$)
   and `clm_ersterclaim` ($g(1, 2) + g(2, 2) < 2.5$).
3. **Sharp repaired Proposition 2.9**: `prop_klein` (every acceptable function $f \colon
   \mathbb{F}_5^3 \to \mathbb{R}_{\ge 0}$ whose standard projection has support not covered by
   three parallel lines admits an affine line $L \subseteq \mathbb{F}_5^3$ with $\sum_{v \in L}
   f(v) > 3$) and its disjunctive companion `prop_klein_or_covered`.

## Source correspondence and formalization notes

- `VL-configurations.tex` (lines 2322–2718):
  `clm_psi`, `clm_strange`, `clm_1129`, `clm_ersterclaim`, `prop_klein`, `prop_klein_or_covered`.
- As shown by `acceptableCounterexample` in `AcceptableDefs.lean`, `\label{prop:klein}` requires
  `¬ CoveredByThreeParallelLines (Function.support (stdProj f))` (`README.md`,
  `## Formalization Notes`).
- At line 2710, the four green points `(-1,2,2), (0,1,-2), (1,0,-1), (2,-1,0)` lie on
  `(0, 1, -2) + ⟨(1, -1, 1)⟩` (printed as `(0, 1, 2) + ⟨(1, -1, 1)⟩`).
-/

public section

namespace Papers.arxiv_2604_02894

open Finset

section Helpers

private lemma vec2_ext {P Q : Fin 2 → ZMod 5} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i; fin_cases i; exacts [h0, h1]

private lemma vec3_ext {u v : Fin 3 → ZMod 5} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i; exacts [h0, h1, h2]

private lemma vec3_add_smul (a₀ a₁ a₂ t b₀ b₁ b₂ : ZMod 5) :
    vec3 a₀ a₁ a₂ + t • vec3 b₀ b₁ b₂ = vec3 (a₀ + t * b₀) (a₁ + t * b₁) (a₂ + t * b₂) :=
  vec3_ext (by simp) (by simp) (by simp)

private lemma univ_zmod5_eq : (Finset.univ : Finset (ZMod 5)) =
    insert (-2) (insert (-1) (insert 0 (insert 1 {2}))) := by decide

private lemma sum_zmod5_eq (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g (-2) + g (-1) + g 0 + g 1 + g 2 := by
  rw [univ_zmod5_eq, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]; ring

private lemma sum_zmod5_orbit {y : ZMod 5} (hy : y ≠ 0) (g : ZMod 5 → ℝ) :
    ∑ j : ZMod 5, g j = g 0 + g y + g (-y) + g (2 * y) + g (-(2 * y)) := by
  have hy_cases : y = -2 ∨ y = -1 ∨ y = 1 ∨ y = 2 := by
    revert y hy; decide
  rcases hy_cases with rfl | rfl | rfl | rfl <;> rw [sum_zmod5_eq]
  · rw [show -(-2 : ZMod 5) = 2 by decide, show (2 : ZMod 5) * (-2) = 1 by decide,
      show -(1 : ZMod 5) = -1 by decide]; ring
  · rw [show -(-1 : ZMod 5) = 1 by decide, show (2 : ZMod 5) * (-1) = -2 by decide,
      show -(-2 : ZMod 5) = 2 by decide]; ring
  · rw [show (2 : ZMod 5) * 1 = 2 by decide]; ring
  · rw [show (2 : ZMod 5) * 2 = -1 by decide, show -(-1 : ZMod 5) = 1 by decide]; ring

private lemma stdProj_vec2_expand (f : (Fin 3 → ZMod 5) → ℝ) (x y : ZMod 5) :
    stdProj f (vec2 x y) = f (vec3 x y (-2)) + f (vec3 x y (-1)) + f (vec3 x y 0) +
      f (vec3 x y 1) + f (vec3 x y 2) := by rw [stdProj_vec2, sum_zmod5_eq]

private lemma sum_univ_vec2_eq_rows (g : (Fin 2 → ZMod 5) → ℝ) :
    ∑ Q : Fin 2 → ZMod 5, g Q = ∑ j : ZMod 5, ∑ x : ZMod 5, g (vec2 x j) := by
  let e : ZMod 5 × ZMod 5 ≃ (Fin 2 → ZMod 5) :=
    ⟨fun p ↦ vec2 p.2 p.1, fun Q ↦ (Q 1, Q 0), fun p ↦ by ext <;> simp,
      fun Q ↦ vec2_ext (by simp) (by simp)⟩
  rw [← Fintype.sum_equiv e (fun p ↦ g (vec2 p.2 p.1)) g fun _ ↦ rfl, Fintype.sum_prod_type]

private lemma row_sum_ne_five_point_five {g : (Fin 2 → ZMod 5) → ℝ} (hg : IsFishy g)
    (j : ZMod 5) : ∑ x : ZMod 5, g (vec2 x j) ≠ 5.5 := fun h55 ↦ by
  have himg : ∑ x : ZMod 5, g (vec2 x j) =
      ∑ P ∈ (Finset.univ : Finset (ZMod 5)).image (fun x ↦ vec2 x j), g P := by
    rw [Finset.sum_image fun x₁ _ x₂ _ h ↦ by simpa using congr_fun h 0]
  exact hg.not_sum_eq_half_odd ⟨_, 11, ⟨5, by omega⟩, by rw [← himg, h55]; norm_num⟩

private lemma apply_eq_zero_of_not_mem_fiber {f : (Fin 3 → ZMod 5) → ℝ} {x y z : ZMod 5}
    (hz : z ∉ Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0) : f (vec3 x y z) = 0 := by
  by_contra hne; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)

private lemma zmod5_five_cases : ∀ z : ZMod 5, z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
  decide

private lemma one_le_ceil_of_pos {r : ℝ} (hr : 0 < r) : (1 : ℝ) ≤ (Int.ceil r : ℝ) := by
  exact_mod_cast (Int.le_ceil_iff.mpr (by norm_num; linarith) : (1 : ℤ) ≤ Int.ceil r)

private lemma two_le_ceil_of_gt_one {r : ℝ} (hr : 1 < r) : (2 : ℝ) ≤ (Int.ceil r : ℝ) := by
  exact_mod_cast (Int.le_ceil_iff.mpr (by norm_num; linarith) : (2 : ℤ) ≤ Int.ceil r)

private lemma apply_lt_five_halves {g : (Fin 2 → ZMod 5) → ℝ} (hg : IsFishy g)
    (Q : Fin 2 → ZMod 5) (hle : g Q ≤ 2.5) : g Q < 2.5 :=
  lt_of_le_of_ne hle fun heq ↦
    hg.not_sum_eq_half_odd ⟨{Q}, 5, ⟨2, rfl⟩, by rw [sum_singleton, heq]; norm_num⟩

private lemma stdProj_add_eq_zero_of_gt_five {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {P Q : Fin 2 → ZMod 5}
    (hsum : 5 < stdProj f P + stdProj f Q) : stdProj f (P + Q) = 0 := by
  have hg := hf.isFishy_stdProj
  by_contra hne
  have hP : 0 < stdProj f P := by linarith [hf.stdProj_le_three Q]
  have hQ : 0 < stdProj f Q := by linarith [hf.stdProj_le_three P]
  have hPQ : 0 < stdProj f (P + Q) := lt_of_le_of_ne (hg.nonneg _) (Ne.symm hne)
  linarith [hg.add_ceil_le hP hQ hPQ, one_le_ceil_of_pos hPQ]

private lemma stdProj_sub_eq_zero_of_gt_five {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {P Q : Fin 2 → ZMod 5}
    (hsum : 5 < stdProj f P + stdProj f Q) : stdProj f (P - Q) = 0 := by
  have hg := hf.isFishy_stdProj
  by_contra hne
  have hP : 0 < stdProj f P := by linarith [hf.stdProj_le_three Q]
  have hQ : 0 < stdProj f Q := by linarith [hf.stdProj_le_three P]
  have hPQ : 0 < stdProj f (P - Q) := lt_of_le_of_ne (hg.nonneg _) (Ne.symm hne)
  linarith [hg.sub_ceil_le hP hQ hPQ, one_le_ceil_of_pos hPQ]

private lemma four_collinear_sum_le_three {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (p w : Fin 3 → ZMod 5) (hw0 : w 0 = 1) :
    f p + f (p + (1 : ZMod 5) • w) + f (p + (2 : ZMod 5) • w) +
      f (p + (-1 : ZMod 5) • w) ≤ 3 := by
  let v₀ := p; let v₁ := p + (1 : ZMod 5) • w
  let v₂ := p + (2 : ZMod 5) • w; let v₃ := p + (-1 : ZMod 5) • w
  have hw : w ≠ 0 := fun h ↦ absurd (by simpa [h] using hw0 : (0 : ZMod 5) = 1) (by decide)
  have hle := hf.subset_span_line_sum_le_three p w hw (S := {v₀, v₁, v₂, v₃}) fun v hv ↦ by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨-1, rfl⟩]
  have hne : ∀ s t : ZMod 5, s ≠ t → p + s • w ≠ p + t • w := fun s t hst h ↦
    hst (by simpa [hw0] using congr_fun h 0)
  have d01 : v₀ ≠ v₁ := by simpa [v₀, v₁] using hne 0 1 (by decide)
  have d02 : v₀ ≠ v₂ := by simpa [v₀, v₂] using hne 0 2 (by decide)
  have d03 : v₀ ≠ v₃ := by simpa [v₀, v₃] using hne 0 (-1) (by decide)
  rw [sum_insert (by simp [d01, d02, d03]), sum_insert (by
      rw [mem_insert, mem_singleton, not_or]; exact ⟨hne 1 2 (by decide), hne 1 (-1) (by decide)⟩),
    sum_pair (hne 2 (-1) (by decide))] at hle; linarith

private lemma fiber_rowEquiv_eq_at (f : (Fin 3 → ZMod 5) → ℝ) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1)
    (x y : ZMod 5) (S T : Finset (ZMod 5))
    (hI : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (εx * x + bx * y) (cy * y) z) ≠ 0) = S)
    (hT : ∀ z : ZMod 5, εz * z + bz * y ∈ S ↔ z ∈ T) :
    (Finset.univ.filter fun z : ZMod 5 ↦
      (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec3 x y z) ≠ 0) = T := by
  ext z; rw [mem_fiber_comp_rowEquiv_iff, hI, hT]

private lemma zshift_single_iff (a : ZMod 5) :
    ∀ z : ZMod 5, 1 * z + a * 1 ∈ ({a} : Finset (ZMod 5)) ↔ z ∈ ({0} : Finset (ZMod 5)) := by
  revert a; decide

private lemma zshift_pair_iff (a : ZMod 5) : ∀ z : ZMod 5,
    1 * z + a * 1 ∈ ({a - 2, a + 2} : Finset (ZMod 5)) ↔ z ∈ ({-2, 2} : Finset (ZMod 5)) := by
  revert a; decide

end Helpers

section RichRowClaims

private lemma clm_psi_one_two {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 2))
    (h01 : 2.5 < stdProj f (vec2 0 1)) : False := by
  have h10 := hf.stdProj_one_zero_gt
  have hm10 := hf.stdProj_neg_one_zero_gt
  have hgm11 : stdProj f (vec2 (-1) 1) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 (-1) 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (-1 : ZMod 5) 0 + vec2 0 1 = vec2 (-1) 1 by
      exact vec2_ext (by simp) (by simp)] at h
  have hg11 : stdProj f (vec2 1 1) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 1 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (1 : ZMod 5) 0 + vec2 0 1 = vec2 1 1 by
      exact vec2_ext (by simp) (by simp)] at h
  have hgm1m1 : stdProj f (vec2 (-1) (-1)) = 0 := by
    have h := stdProj_sub_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 (-1) 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (-1 : ZMod 5) 0 - vec2 0 1 = vec2 (-1) (-1) by
      exact vec2_ext (by simp) (by simp)] at h
  have hg1m1 : stdProj f (vec2 1 (-1)) = 0 := by
    have h := stdProj_sub_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 1 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (1 : ZMod 5) 0 - vec2 0 1 = vec2 1 (-1) by
      exact vec2_ext (by simp) (by simp)] at h
  have hg02 : stdProj f (vec2 0 2) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 0 1) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (0 : ZMod 5) 1 + vec2 0 1 = vec2 0 2 by
      exact vec2_ext (by simp) (by decide)] at h
  have hcard3 : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 1)).card = 3 :=
    rich_row_card_eq_three hf (by decide) hr1
  have hsub3 : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 1)) ⊆ {-2, 0, 2} := by
    intro x hx; have hp := (Finset.mem_filter.mp hx).2
    rcases zmod5_five_cases x with rfl | rfl | rfl | rfl | rfl
    exacts [by simp, by linarith, by simp, by linarith, by simp]
  have heq3 : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 1)) = {-2, 0, 2} :=
    Finset.eq_of_subset_of_card_le hsub3
      (by rw [hcard3]; exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))
  have hgm21_pos : 0 < stdProj f (vec2 (-2) 1) := by
    have hm : (-2 : ZMod 5) ∈ Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 1) := by
      rw [heq3]; decide
    exact (Finset.mem_filter.mp hm).2
  have hg21_pos : 0 < stdProj f (vec2 2 1) := by
    have hm : (2 : ZMod 5) ∈ Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 1) := by
      rw [heq3]; decide
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨x₂, hx₂_gt, _, _, _, _⟩ := rich_row_exists_heavy hf (by decide : (2 : ZMod 5) ≠ 0) hr2
  have hx₂_ne0 : x₂ ≠ 0 := fun h ↦ by rw [h, hg02] at hx₂_gt; linarith
  have hx₂_nem2 : x₂ ≠ -2 := fun h ↦ by
    rw [h] at hx₂_gt
    have hz := stdProj_sub_eq_zero_of_gt_five hf
      (by linarith : 5 < stdProj f (vec2 (-2) 2) + stdProj f (vec2 0 1))
    rw [show vec2 (-2 : ZMod 5) 2 - vec2 0 1 = vec2 (-2) 1 by
      exact vec2_ext (by simp) (by decide)] at hz
    linarith
  have hx₂_ne2 : x₂ ≠ 2 := fun h ↦ by
    rw [h] at hx₂_gt
    have hz := stdProj_sub_eq_zero_of_gt_five hf
      (by linarith : 5 < stdProj f (vec2 2 2) + stdProj f (vec2 0 1))
    rw [show vec2 (2 : ZMod 5) 2 - vec2 0 1 = vec2 2 1 by
      exact vec2_ext (by simp) (by decide)] at hz
    linarith
  have hx₂_pm1 : x₂ = 1 ∨ x₂ = -1 := by
    rcases zmod5_five_cases x₂ with rfl | rfl | rfl | rfl | rfl
    exacts [absurd rfl hx₂_nem2, Or.inr rfl, absurd rfl hx₂_ne0, Or.inl rfl, absurd rfl hx₂_ne2]
  have hfinish : ∀ f' : (Fin 3 → ZMod 5) → ℝ, IsNormalizedAcceptable f' →
      (5.5 < ∑ x : ZMod 5, stdProj f' (vec2 x 1)) →
      stdProj f' (vec2 (-1) 1) = 0 → stdProj f' (vec2 1 1) = 0 →
      stdProj f' (vec2 (-1) (-1)) = 0 → stdProj f' (vec2 1 (-1)) = 0 →
      0 < stdProj f' (vec2 (-2) 1) → 0 < stdProj f' (vec2 2 1) →
      2.5 < stdProj f' (vec2 0 1) → 2.5 < stdProj f' (vec2 1 2) → False := by
    intro f' hf' hr1' hm11' h11' hm1m1' h1m1' hm21' h21' h01' h12'
    have hg' := hf'.isFishy_stdProj
    have h10' := hf'.stdProj_one_zero_gt
    have hm10' := hf'.stdProj_neg_one_zero_gt
    let C : Finset (Fin 2 → ZMod 5) := {vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 1 2}
    have hC4 : C.card = 4 := by decide
    have hle25 : ∀ Q : Fin 2 → ZMod 5, Q ∉ C → stdProj f' Q < 2.5 := fun Q hQ ↦ by
      refine apply_lt_five_halves hg' Q ?_
      by_contra hgt; push Not at hgt
      let F := Finset.univ.filter fun R : Fin 2 → ZMod 5 ↦ 2.5 < stdProj f' R
      have hsub : insert Q C ⊆ F := fun R hR ↦ by
        simp only [mem_insert, mem_singleton, C] at hR
        simp only [F, mem_filter, mem_univ, true_and]
        rcases hR with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hF4 := card_gt_five_halves_le_four_of_le_three hg'
        ((isNormalizedAcceptable_iff f').mp hf').2.1 hf'.stdProj_le_three
      have hc := (card_le_card hsub).trans hF4
      rw [card_insert_of_notMem hQ, hC4] at hc; omega
    have hg0m1_lt : stdProj f' (vec2 0 (-1)) < 2.5 := hle25 (vec2 0 (-1)) (by decide)
    have hrm2_lt : ∑ x : ZMod 5, stdProj f' (vec2 x (-2)) < 5.5 := by
      by_contra hge; push Not at hge
      have hgt : 5.5 < ∑ x : ZMod 5, stdProj f' (vec2 x (-2)) :=
        lt_of_le_of_ne hge (Ne.symm (row_sum_ne_five_point_five hg' (-2)))
      obtain ⟨x₀, hx₀, _, _, _, _⟩ := rich_row_exists_heavy hf' (by decide : (-2 : ZMod 5) ≠ 0) hgt
      have hnotC : vec2 x₀ (-2) ∉ C := by
        simp only [C, mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ (by decide : (-2 : ZMod 5) ≠ 0) (by simpa using congr_fun h 1),
          fun h ↦ (by decide : (-2 : ZMod 5) ≠ 0) (by simpa using congr_fun h 1),
          fun h ↦ (by decide : (-2 : ZMod 5) ≠ 1) (by simpa using congr_fun h 1),
          fun h ↦ (by decide : (-2 : ZMod 5) ≠ 2) (by simpa using congr_fun h 1)⟩
      linarith [hle25 (vec2 x₀ (-2)) hnotC]
    have hg2m1_eq0 : stdProj f' (vec2 2 (-1)) = 0 := by
      have h := stdProj_add_eq_zero_of_gt_five hf' (by linarith : 5 < stdProj f' (vec2 1 2) +
        stdProj f' (vec2 1 2))
      rwa [show vec2 (1 : ZMod 5) 2 + vec2 1 2 = vec2 2 (-1) by
        exact vec2_ext (by decide) (by decide)] at h
    have htriple : stdProj f' (vec2 (-2) 1) + stdProj f' (vec2 (-2) (-1)) +
        stdProj f' (vec2 1 0) ≤ 6 := by
      by_cases hz : stdProj f' (vec2 (-2) (-1)) = 0
      · linarith [hf'.stdProj_le_three (vec2 (-2) 1), hf'.stdProj_le_three (vec2 1 0)]
      · have hpos : 0 < stdProj f' (vec2 (-2) (-1)) :=
          lt_of_le_of_ne (hg'.nonneg _) (Ne.symm hz)
        have hadd : vec2 (-2 : ZMod 5) 1 + vec2 (-2) (-1) = vec2 1 0 :=
          vec2_ext (by decide) (by decide)
        have hc := hg'.add_ceil_le hm21' hpos (hadd ▸ by linarith)
        rw [hadd] at hc
        have hceil : stdProj f' (vec2 1 0) ≤ (Int.ceil (stdProj f' (vec2 1 0)) : ℝ) :=
          Int.le_ceil _
        linarith
    have h21_le2 : stdProj f' (vec2 2 1) ≤ 2 := by
      have hsum_r1 := hr1'
      rw [sum_zmod5_eq, hm11', h11'] at hsum_r1
      have hsum25 : 2.2 < stdProj f' (vec2 2 1) + stdProj f' (vec2 (2 + 1) 1) := by
        rw [show (2 : ZMod 5) + 1 = -2 by decide]; linarith [hf'.stdProj_le_three (vec2 0 1)]
      obtain ⟨a, ⟨hI2, _⟩ | ⟨hI2, _⟩⟩ := clm_2001 hf' h21'
        (by rw [show (2 : ZMod 5) + 1 = -2 by decide]; exact hm21') hsum25
      · have hle := hf'.stdProj_le_card_fiber 2 1
        rw [hI2, card_singleton, Nat.cast_one] at hle; linarith
      · have hle := hf'.stdProj_le_card_fiber 2 1; rw [hI2] at hle
        have hc2 : ({a - 2, a + 2} : Finset (ZMod 5)).card ≤ 2 := card_le_two
        have hc2r : (({a - 2, a + 2} : Finset (ZMod 5)).card : ℝ) ≤ 2 := by exact_mod_cast hc2
        linarith
    have hr_m1 : ∑ x : ZMod 5, stdProj f' (vec2 x (-1)) =
        stdProj f' (vec2 (-2) (-1)) + stdProj f' (vec2 0 (-1)) := by
      rw [sum_zmod5_eq, hm1m1', h1m1', hg2m1_eq0]; ring
    have hr_0 : ∑ x : ZMod 5, stdProj f' (vec2 x 0) =
        stdProj f' (vec2 (-1) 0) + stdProj f' (vec2 1 0) := by
      rw [sum_zmod5_eq, stdProj_row0_neg_two hf', stdProj_row0_zero hf', stdProj_row0_two hf']; ring
    have hr_1 : ∑ x : ZMod 5, stdProj f' (vec2 x 1) =
        stdProj f' (vec2 (-2) 1) + stdProj f' (vec2 0 1) + stdProj f' (vec2 2 1) := by
      rw [sum_zmod5_eq, hm11', h11']; ring
    have htot := hf'.sum_univ_ge
    rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq, hr_m1, hr_0, hr_1] at htot
    linarith [row_sum_le_six hf' 2, hf'.stdProj_le_three (vec2 (-1) 0),
      hf'.stdProj_le_three (vec2 0 1)]
  rcases hx₂_pm1 with rfl | rfl
  · exact hfinish f hf hr1 hgm11 hg11 hgm1m1 hg1m1 hgm21_pos hg21_pos h01 hx₂_gt
  · let f' := f ∘ rowEquiv (-1) 0 1 1 0 (Or.inr rfl) (by decide) (Or.inl rfl)
    have hf' := hf.comp_rowEquiv (-1) 0 1 1 0 (Or.inr rfl) (by decide) (Or.inl rfl)
    have hev : ∀ x y : ZMod 5, stdProj f' (vec2 x y) = stdProj f (vec2 (-x) y) := fun x y ↦ by
      dsimp only [f']; rw [stdProj_comp_rowEquiv]; simp
    exact hfinish f' hf' (by dsimp only [f']; rw [row_sum_comp_rowEquiv, one_mul]; exact hr1)
      (by rw [hev, neg_neg]; exact hg11) (by rw [hev]; exact hgm11)
      (by rw [hev, neg_neg]; exact hg1m1) (by rw [hev]; exact hgm1m1)
      (by rw [hev, neg_neg]; exact hg21_pos) (by rw [hev]; exact hgm21_pos)
      (by rw [hev, neg_zero]; exact h01) (by rw [hev]; exact hx₂_gt)

private lemma zm5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zm5_neg_two_ne_zero : (-2 : ZMod 5) ≠ 0 := by decide

private lemma zm5_neg_one_ne_zero : (-1 : ZMod 5) ≠ 0 := by decide

private lemma zm5_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zm5_neg_four_eq_one : (-4 : ZMod 5) = 1 := by decide

/-- If $y \in \Psi$ (i.e., $y \ne 0$ and $\sum_x g(x, y) > 5.5$), then $2y \notin \Psi$:
$\sum_{x \in \mathbb{F}_5} g(x, 2y) < 5.5$. -/
theorem clm_psi {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) {y : ZMod 5}
    (hy : y ≠ 0) (hrich : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x y)) :
    ∑ x : ZMod 5, stdProj f (vec2 x (2 * y)) < 5.5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hge; push Not at hge
  have hrich2 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x (2 * y)) :=
    lt_of_le_of_ne hge (Ne.symm (row_sum_ne_five_point_five hf.isFishy_stdProj (2 * y)))
  obtain ⟨x', hx', _, _, _, _⟩ := rich_row_exists_heavy hf hy hrich
  let f₁ := f ∘ rowEquiv 1 x' y 1 0 (Or.inl rfl) hy (Or.inl rfl)
  have hf₁ := hf.comp_rowEquiv 1 x' y 1 0 (Or.inl rfl) hy (Or.inl rfl)
  have hr1 : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 1) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_one]; exact hrich
  have hr2 : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 2) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_comm y 2]; exact hrich2
  have h01 : 2.5 < stdProj f₁ (vec2 0 1) := by
    dsimp only [f₁]; rw [stdProj_comp_rowEquiv, mul_zero, zero_add, mul_one, mul_one]; exact hx'
  exact clm_psi_one_two hf₁ hr1 hr2 h01

/-- There exists a rich row $y \in \Psi$ ($y \ne 0$ and $\sum_x g(x, y) > 5.5$) such that
$\sum_{x \in \mathbb{F}_5} g(x, 2y) \ge 5$. -/
theorem clm_strange {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    ∃ y : ZMod 5, y ≠ 0 ∧ 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x y) ∧
      5 ≤ ∑ x : ZMod 5, stdProj f (vec2 x (2 * y)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let rowSum : ZMod 5 → ℝ := fun j ↦ ∑ x : ZMod 5, stdProj f (vec2 x j)
  have hex_rich : ∃ y : ZMod 5, y ≠ 0 ∧ 5.5 < rowSum y := by
    by_contra hno; push Not at hno
    have hlt : ∀ y : ZMod 5, y ≠ 0 → rowSum y < 5.5 := fun y hy ↦
      lt_of_le_of_ne (hno y hy) (row_sum_ne_five_point_five hf.isFishy_stdProj y)
    have htot := hf.sum_univ_ge
    rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq] at htot
    linarith [row0_sum_le_six hf, hlt (-2) zm5_neg_two_ne_zero, hlt (-1) zm5_neg_one_ne_zero,
      hlt 1 zm5_one_ne_zero, hlt 2 zm5_two_ne_zero]
  obtain ⟨y, hy, hrich⟩ := hex_rich
  by_cases h2y : 5 ≤ rowSum (2 * y)
  · exact ⟨y, hy, hrich, h2y⟩
  · push Not at h2y
    have hnm2y_ne : -(2 * y) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero zm5_two_ne_zero hy)
    have hm2y_not_rich : ¬ (5.5 < rowSum (-(2 * y))) := fun h ↦ by
      have hbad := clm_psi hf hnm2y_ne h
      have h4 : (2 : ZMod 5) * -(2 * y) = y := by
        calc (2 : ZMod 5) * -(2 * y) = (-4 : ZMod 5) * y := by ring
          _ = 1 * y := by rw [zm5_neg_four_eq_one]
          _ = y := one_mul y
      rw [h4] at hbad
      linarith
    have hm2y_lt : rowSum (-(2 * y)) < 5.5 :=
      lt_of_le_of_ne (not_lt.mp hm2y_not_rich)
        (row_sum_ne_five_point_five hf.isFishy_stdProj (-(2 * y)))
    have htot := hf.sum_univ_ge
    rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_orbit hy rowSum] at htot
    refine ⟨-y, neg_ne_zero.mpr hy, ?_, ?_⟩
    · dsimp only [rowSum] at htot ⊢
      linarith [row0_sum_le_six hf, row_sum_le_six hf y]
    · rw [show (2 : ZMod 5) * (-y) = -(2 * y) by ring]
      dsimp only [rowSum] at htot ⊢
      linarith [row0_sum_le_six hf, row_sum_le_six hf y, row_sum_le_six hf (-y)]

end RichRowClaims

section NormalizedFig5

private def inS6 (v : Fin 3 → ZMod 5) : Prop :=
  v = vec3 (-2) 1 0 ∨ v = vec3 2 1 (-2) ∨ v = vec3 2 1 2 ∨
  v = vec3 (-2) (-1) (-2) ∨ v = vec3 (-2) (-1) 2 ∨ v = vec3 2 (-1) 0

private lemma row_diff_sub_zero_of_row1 {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (x₀ z₀ : ZMod 5) (h0 : 0.5 < f (vec3 x₀ 0 z₀))
    {x₁ z₁ : ZMod 5} (h1 : 0.5 < f (vec3 x₁ 1 z₁)) :
    f (vec3 (x₀ - x₁) (-1) (z₀ - z₁)) = 0 := by
  have heq : vec3 x₀ 0 z₀ - vec3 x₁ 1 z₁ = vec3 (x₀ - x₁) (-1) (z₀ - z₁) :=
    vec3_ext (by simp) (by simp) (by simp)
  exact heq ▸ hf.sub_eq_zero_of_gt_one (by linarith)

private lemma fig5_big_crosses {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1)) :
    17 < (∑ x : ZMod 5, stdProj f (vec2 x (-1))) + (∑ x : ZMod 5, stdProj f (vec2 x 0)) +
      (∑ x : ZMod 5, stdProj f (vec2 x 1)) ∧
    stdProj f (vec2 (-1) 1) = 0 ∧ stdProj f (vec2 1 1) = 0 ∧
    stdProj f (vec2 (-1) (-1)) = 0 ∧ stdProj f (vec2 1 (-1)) = 0 ∧
    stdProj f (vec2 0 2) = 0 ∧ stdProj f (vec2 0 (-2)) = 0 := by
  have h10 := hf.stdProj_one_zero_gt
  have hm10 := hf.stdProj_neg_one_zero_gt
  have htot := hf.sum_univ_ge
  rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq] at htot
  have h17 : 17 < (∑ x : ZMod 5, stdProj f (vec2 x (-1))) +
      (∑ x : ZMod 5, stdProj f (vec2 x 0)) + (∑ x : ZMod 5, stdProj f (vec2 x 1)) := by
    linarith
  have hm11 : stdProj f (vec2 (-1) 1) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 (-1) 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (-1 : ZMod 5) 0 + vec2 0 1 = vec2 (-1) 1 by
      exact vec2_ext (by simp) (by simp)] at h
  have h11 : stdProj f (vec2 1 1) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 1 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (1 : ZMod 5) 0 + vec2 0 1 = vec2 1 1 by
      exact vec2_ext (by simp) (by simp)] at h
  have hm1m1 : stdProj f (vec2 (-1) (-1)) = 0 := by
    have h := stdProj_sub_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 (-1) 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (-1 : ZMod 5) 0 - vec2 0 1 = vec2 (-1) (-1) by
      exact vec2_ext (by simp) (by simp)] at h
  have h1m1 : stdProj f (vec2 1 (-1)) = 0 := by
    have h := stdProj_sub_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 1 0) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (1 : ZMod 5) 0 - vec2 0 1 = vec2 1 (-1) by
      exact vec2_ext (by simp) (by simp)] at h
  have h02 : stdProj f (vec2 0 2) = 0 := by
    have h := stdProj_add_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 0 1) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (0 : ZMod 5) 1 + vec2 0 1 = vec2 0 2 by
      exact vec2_ext (by simp) (by decide)] at h
  have hr0_le := row0_sum_le_six hf
  have hadj1 := stdProj_adj_le_three_all hf 2 1
  rw [show (2 : ZMod 5) + 1 = -2 by decide] at hadj1
  have hadjm1 := stdProj_adj_le_three_all hf 2 (-1)
  rw [show (2 : ZMod 5) + 1 = -2 by decide] at hadjm1
  have hr1_eq : ∑ x : ZMod 5, stdProj f (vec2 x 1) =
      stdProj f (vec2 (-2) 1) + stdProj f (vec2 0 1) + stdProj f (vec2 2 1) := by
    rw [sum_zmod5_eq, hm11, h11]; ring
  have hrm1_eq : ∑ x : ZMod 5, stdProj f (vec2 x (-1)) =
      stdProj f (vec2 (-2) (-1)) + stdProj f (vec2 0 (-1)) + stdProj f (vec2 2 (-1)) := by
    rw [sum_zmod5_eq, hm1m1, h1m1]; ring
  have h0m2 : stdProj f (vec2 0 (-2)) = 0 := by
    have h := stdProj_sub_eq_zero_of_gt_five hf (by linarith : 5 < stdProj f (vec2 0 (-1)) +
      stdProj f (vec2 0 1))
    rwa [show vec2 (0 : ZMod 5) (-1) - vec2 0 1 = vec2 0 (-2) by
      exact vec2_ext (by simp) (by decide)] at h
  exact ⟨h17, hm11, h11, hm1m1, h1m1, h02, h0m2⟩

private lemma fig5_fibers_and_S6 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1))
    (hIm21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hI21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 1 z) ≠ 0) = {-2, 2}) :
    (∀ z : ZMod 5, z ≠ 0 → f (vec3 (-2) 1 z) = 0) ∧
    (∀ z : ZMod 5, z ≠ -2 → z ≠ 2 → f (vec3 2 1 z) = 0) ∧
    (∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 (-2) (-1) z) = 0) ∧
    (∀ z : ZMod 5, z ≠ 0 → f (vec3 2 (-1) z) = 0) ∧
    (0.5 < f (vec3 (-2) 1 0) ∧ 0.5 < f (vec3 2 1 (-2)) ∧ 0.5 < f (vec3 2 1 2)) ∧
    (0 < f (vec3 (-2) (-1) (-2)) ∧ 0 < f (vec3 (-2) (-1) 2) ∧ 0 < f (vec3 2 (-1) 0)) ∧
    (5 < f (vec3 (-2) 1 0) + f (vec3 2 1 (-2)) + f (vec3 2 1 2) +
      f (vec3 (-2) (-1) (-2)) + f (vec3 (-2) (-1) 2) + f (vec3 2 (-1) 0)) ∧
    (∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 (-1) 2 z) = 0) ∧
    (∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 1 (-2) z) = 0) ∧
    f (vec3 1 2 0) = 0 ∧ f (vec3 (-1) (-2) 0) = 0 := by
  obtain ⟨h17, hm11, h11, hm1m1, h1m1, _, _⟩ := fig5_big_crosses hf hr2 hrm2 hg01
  have zm21 : ∀ z : ZMod 5, z ≠ 0 → f (vec3 (-2) 1 z) = 0 := fun z hz ↦
    apply_eq_zero_of_not_mem_fiber (by rw [hIm21]; simp [hz])
  have z21 : ∀ z : ZMod 5, z ≠ -2 → z ≠ 2 → f (vec3 2 1 z) = 0 := fun z h1 h2 ↦
    apply_eq_zero_of_not_mem_fiber (by rw [hI21]; simp [h1, h2])
  have gm21_eq : stdProj f (vec2 (-2) 1) = f (vec3 (-2) 1 0) := by
    rw [stdProj_eq_sum_fiber, hIm21, sum_singleton]
  have g21_eq : stdProj f (vec2 2 1) = f (vec3 2 1 (-2)) + f (vec3 2 1 2) := by
    rw [stdProj_eq_sum_fiber, hI21, sum_pair (by decide)]
  have hr1_eq : ∑ x : ZMod 5, stdProj f (vec2 x 1) =
      f (vec3 (-2) 1 0) + stdProj f (vec2 0 1) + f (vec3 2 1 (-2)) + f (vec3 2 1 2) := by
    rw [sum_zmod5_eq, hm11, h11, gm21_eq, g21_eq]; ring
  have fm210_gt : 0.5 < f (vec3 (-2) 1 0) := by
    linarith [hf.stdProj_le_three (vec2 0 1), hf.le_one (vec3 2 1 (-2)), hf.le_one (vec3 2 1 2)]
  have f21m2_gt : 0.5 < f (vec3 2 1 (-2)) := by
    linarith [hf.stdProj_le_three (vec2 0 1), hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 2)]
  have f212_gt : 0.5 < f (vec3 2 1 2) := by
    linarith [hf.stdProj_le_three (vec2 0 1), hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 (-2))]
  have zm2m1 : ∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 (-2) (-1) z) = 0 := fun z hz ↦ by
    have h0 := hf.row0_apply_gt_half 1 z (Or.inr rfl) hz
    have h := row_diff_sub_zero_of_row1 hf 1 z h0 fm210_gt
    rwa [show (1 : ZMod 5) - (-2) = -2 by decide, sub_zero] at h
  have z2m1 : ∀ z : ZMod 5, z ≠ 0 → f (vec3 2 (-1) z) = 0 := fun z hz ↦ by
    rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl
    · have h := row_diff_sub_zero_of_row1 hf (-1) 0 (hf.row0_apply_gt_half (-1) 0 (Or.inl rfl)
        (by decide)) f212_gt
      rwa [show (-1 : ZMod 5) - 2 = 2 by decide, show (0 : ZMod 5) - 2 = -2 by decide] at h
    · have h := row_diff_sub_zero_of_row1 hf (-1) 1 (hf.row0_apply_gt_half (-1) 1 (Or.inl rfl)
        (by decide)) f212_gt
      rwa [show (-1 : ZMod 5) - 2 = 2 by decide, show (1 : ZMod 5) - 2 = -1 by decide] at h
    · exact absurd rfl hz
    · have h := row_diff_sub_zero_of_row1 hf (-1) (-1) (hf.row0_apply_gt_half (-1) (-1)
        (Or.inl rfl) (by decide)) f21m2_gt
      rwa [show (-1 : ZMod 5) - 2 = 2 by decide, show (-1 : ZMod 5) - (-2) = 1 by decide] at h
    · have h := row_diff_sub_zero_of_row1 hf (-1) 0 (hf.row0_apply_gt_half (-1) 0 (Or.inl rfl)
        (by decide)) f21m2_gt
      rwa [show (-1 : ZMod 5) - 2 = 2 by decide, show (0 : ZMod 5) - (-2) = 2 by decide] at h
  have gm2m1_eq : stdProj f (vec2 (-2) (-1)) =
      f (vec3 (-2) (-1) (-2)) + f (vec3 (-2) (-1) 2) := by
    rw [stdProj_vec2_expand, zm2m1 (-1) (by decide), zm2m1 0 (by decide), zm2m1 1 (by decide)]
    ring
  have g2m1_eq : stdProj f (vec2 2 (-1)) = f (vec3 2 (-1) 0) := by
    rw [stdProj_vec2_expand, z2m1 (-2) (by decide), z2m1 (-1) (by decide), z2m1 1 (by decide),
      z2m1 2 (by decide)]; ring
  have hrm1_eq : ∑ x : ZMod 5, stdProj f (vec2 x (-1)) = stdProj f (vec2 0 (-1)) +
      (f (vec3 (-2) (-1) (-2)) + f (vec3 (-2) (-1) 2) + f (vec3 2 (-1) 0)) := by
    rw [sum_zmod5_eq, hm1m1, h1m1, gm2m1_eq, g2m1_eq]; ring
  have hS6_gt5 : 5 < f (vec3 (-2) 1 0) + f (vec3 2 1 (-2)) + f (vec3 2 1 2) +
      f (vec3 (-2) (-1) (-2)) + f (vec3 (-2) (-1) 2) + f (vec3 2 (-1) 0) := by
    linarith [row0_sum_le_six hf, hf.stdProj_le_three (vec2 0 1), hf.stdProj_le_three (vec2 0 (-1))]
  have fm2m1m2_pos : 0 < f (vec3 (-2) (-1) (-2)) := by
    linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 (-2)), hf.le_one (vec3 2 1 2),
      hf.le_one (vec3 (-2) (-1) 2), hf.le_one (vec3 2 (-1) 0)]
  have fm2m12_pos : 0 < f (vec3 (-2) (-1) 2) := by
    linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 (-2)), hf.le_one (vec3 2 1 2),
      hf.le_one (vec3 (-2) (-1) (-2)), hf.le_one (vec3 2 (-1) 0)]
  have f2m10_pos : 0 < f (vec3 2 (-1) 0) := by
    linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 (-2)), hf.le_one (vec3 2 1 2),
      hf.le_one (vec3 (-2) (-1) (-2)), hf.le_one (vec3 (-2) (-1) 2)]
  have add_cross : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ZMod 5,
      (vec3 x₁ y₁ z₁ = vec3 (-2) 1 0 ∨ vec3 x₁ y₁ z₁ = vec3 2 1 (-2) ∨
        vec3 x₁ y₁ z₁ = vec3 2 1 2 ∨ vec3 x₁ y₁ z₁ = vec3 (-2) (-1) (-2) ∨
        vec3 x₁ y₁ z₁ = vec3 (-2) (-1) 2 ∨ vec3 x₁ y₁ z₁ = vec3 2 (-1) 0) →
      (vec3 x₂ y₂ z₂ = vec3 (-2) 1 0 ∨ vec3 x₂ y₂ z₂ = vec3 2 1 (-2) ∨
        vec3 x₂ y₂ z₂ = vec3 2 1 2 ∨ vec3 x₂ y₂ z₂ = vec3 (-2) (-1) (-2) ∨
        vec3 x₂ y₂ z₂ = vec3 (-2) (-1) 2 ∨ vec3 x₂ y₂ z₂ = vec3 2 (-1) 0) →
      vec3 x₁ y₁ z₁ ≠ vec3 x₂ y₂ z₂ →
      f (vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂) = 0 ∧ f (vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂) = 0 := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ h1 h2 hne
    have hgt1 : 1 < f (vec3 x₁ y₁ z₁) + f (vec3 x₂ y₂ z₂) := by
      rcases h1 with e1 | e1 | e1 | e1 | e1 | e1 <;>
        rcases h2 with e2 | e2 | e2 | e2 | e2 | e2 <;>
        first
          | exact absurd (e1.trans e2.symm) hne
          | (rw [e1, e2]; linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 2 1 (-2)),
              hf.le_one (vec3 2 1 2), hf.le_one (vec3 (-2) (-1) (-2)),
              hf.le_one (vec3 (-2) (-1) 2), hf.le_one (vec3 2 (-1) 0)])
    exact ⟨hf.add_eq_zero_of_gt_one hgt1, hf.sub_eq_zero_of_gt_one hgt1⟩
  have zm12 : ∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 (-1) 2 z) = 0 := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · have h := (add_cross 2 1 2 (-2) (-1) (-2) (Or.inr (Or.inr (Or.inl rfl)))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)).2
      rwa [show vec3 (2 : ZMod 5) 1 2 - vec3 (-2) (-1) (-2) = vec3 (-1) 2 (-1) by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
    · have h := (add_cross 2 1 (-2) 2 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        (by decide)).1
      rwa [show vec3 (2 : ZMod 5) 1 (-2) + vec3 2 1 2 = vec3 (-1) 2 0 by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
    · have h := (add_cross 2 1 (-2) (-2) (-1) 2 (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide)).2
      rwa [show vec3 (2 : ZMod 5) 1 (-2) - vec3 (-2) (-1) 2 = vec3 (-1) 2 1 by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
  have z1m2 : ∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f (vec3 1 (-2) z) = 0 := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · have h := (add_cross (-2) (-1) 2 2 1 (-2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (Or.inr (Or.inl rfl)) (by decide)).2
      rwa [show vec3 (-2 : ZMod 5) (-1) 2 - vec3 2 1 (-2) = vec3 1 (-2) (-1) by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
    · have h := (add_cross (-2) (-1) (-2) (-2) (-1) 2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide)).1
      rwa [show vec3 (-2 : ZMod 5) (-1) (-2) + vec3 (-2) (-1) 2 = vec3 1 (-2) 0 by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
    · have h := (add_cross (-2) (-1) (-2) 2 1 2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inl rfl))) (by decide)).2
      rwa [show vec3 (-2 : ZMod 5) (-1) (-2) - vec3 2 1 2 = vec3 1 (-2) 1 by
        exact vec3_ext (by decide) (by decide) (by decide)] at h
  have f120 : f (vec3 1 2 0) = 0 := by
    have h := (add_cross (-2) 1 0 2 (-1) 0 (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by decide)).2
    rwa [show vec3 (-2 : ZMod 5) 1 0 - vec3 2 (-1) 0 = vec3 1 2 0 by
      exact vec3_ext (by decide) (by decide) (by decide)] at h
  have fm1m20 : f (vec3 (-1) (-2) 0) = 0 := by
    have h := (add_cross 2 (-1) 0 (-2) 1 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (Or.inl rfl) (by decide)).2
    rwa [show vec3 (2 : ZMod 5) (-1) 0 - vec3 (-2) 1 0 = vec3 (-1) (-2) 0 by
      exact vec3_ext (by decide) (by decide) (by decide)] at h
  exact ⟨zm21, z21, zm2m1, z2m1, ⟨fm210_gt, f21m2_gt, f212_gt⟩,
    ⟨fm2m1m2_pos, fm2m12_pos, f2m10_pos⟩, hS6_gt5, zm12, z1m2, f120, fm1m20⟩

/-- In a normalized acceptable configuration where row $1$ is rich and the outer fibers of row $1$
have supports $\{0\}$ and $\{-2, 2\}$, we have $g(-1, 2) < 1.5$. -/
theorem clm_1129 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1))
    (hIm21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hI21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 1 z) ≠ 0) = {-2, 2}) :
    stdProj f (vec2 (-1) 2) < 1.5 := by
  obtain ⟨_, hm11, h11, hm1m1, h1m1, _, h0m2⟩ := fig5_big_crosses hf hr2 hrm2 hg01
  obtain ⟨zm21, z21, zm2m1, z2m1, _, _, _, zm12, z1m2, _, _⟩ :=
    fig5_fibers_and_S6 hf hr1 hr2 hrm2 hg01 hIm21 hI21
  have hA : f (vec3 (-1) 2 2) + f (vec3 2 1 2) + f (vec3 1 (-2) 2) + f (vec3 (-2) (-1) 2) ≤ 3 := by
    have hw : vec3 (1 : ZMod 5) (-2) 0 ≠ 0 := by decide
    have hsubA := hf.subset_span_line_sum_le_three (vec3 0 0 2) (vec3 1 (-2) 0) hw
      (S := {vec3 (-1) 2 2, vec3 2 1 2, vec3 1 (-2) 2, vec3 (-2) (-1) 2}) fun v hv ↦ by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨-1, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨2, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨1, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨-2, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hsubA
    linarith
  have hB : f (vec3 (-1) 2 (-2)) + f (vec3 2 1 (-2)) + f (vec3 1 (-2) (-2)) +
      f (vec3 (-2) (-1) (-2)) ≤ 3 := by
    have hw : vec3 (1 : ZMod 5) (-2) 0 ≠ 0 := by decide
    have hsubB := hf.subset_span_line_sum_le_three (vec3 0 0 (-2)) (vec3 1 (-2) 0) hw
      (S := {vec3 (-1) 2 (-2), vec3 2 1 (-2), vec3 1 (-2) (-2), vec3 (-2) (-1) (-2)})
      fun v hv ↦ by
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨-1, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨2, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨1, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
        · exact ⟨-2, by rw [vec3_add_smul]; exact vec3_ext (by decide) (by decide) (by decide)⟩
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hsubB
    linarith
  have gm12_eq : stdProj f (vec2 (-1) 2) = f (vec3 (-1) 2 (-2)) + f (vec3 (-1) 2 2) := by
    rw [stdProj_vec2_expand, zm12 (-1) (by decide), zm12 0 (by decide), zm12 1 (by decide)]; ring
  have g21_eq : stdProj f (vec2 2 1) = f (vec3 2 1 (-2)) + f (vec3 2 1 2) := by
    rw [stdProj_vec2_expand, z21 (-1) (by decide) (by decide), z21 0 (by decide) (by decide),
      z21 1 (by decide) (by decide)]; ring
  have gm2m1_eq : stdProj f (vec2 (-2) (-1)) =
      f (vec3 (-2) (-1) (-2)) + f (vec3 (-2) (-1) 2) := by
    rw [stdProj_vec2_expand, zm2m1 (-1) (by decide), zm2m1 0 (by decide), zm2m1 1 (by decide)]; ring
  have g1m2_eq : stdProj f (vec2 1 (-2)) = f (vec3 1 (-2) (-2)) + f (vec3 1 (-2) 2) := by
    rw [stdProj_vec2_expand, z1m2 (-1) (by decide), z1m2 0 (by decide), z1m2 1 (by decide)]; ring
  have g2m1_le1 : stdProj f (vec2 2 (-1)) ≤ 1 := by
    rw [stdProj_vec2_expand, z2m1 (-2) (by decide), z2m1 (-1) (by decide), z2m1 1 (by decide),
      z2m1 2 (by decide)]
    linarith [hf.le_one (vec3 2 (-1) 0)]
  have gm21_le1 : stdProj f (vec2 (-2) 1) ≤ 1 := by
    rw [stdProj_vec2_expand, zm21 (-2) (by decide), zm21 (-1) (by decide), zm21 1 (by decide),
      zm21 2 (by decide)]
    linarith [hf.le_one (vec3 (-2) 1 0)]
  have hadjm2 := stdProj_adj_le_three_all hf (-2) (-2)
  rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hadjm2
  have hrm2_eq : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) =
      stdProj f (vec2 (-2) (-2)) + stdProj f (vec2 (-1) (-2)) +
      stdProj f (vec2 1 (-2)) + stdProj f (vec2 2 (-2)) := by
    rw [sum_zmod5_eq, h0m2]; ring
  have hrm1_eq : ∑ x : ZMod 5, stdProj f (vec2 x (-1)) =
      stdProj f (vec2 (-2) (-1)) + stdProj f (vec2 0 (-1)) + stdProj f (vec2 2 (-1)) := by
    rw [sum_zmod5_eq, hm1m1, h1m1]; ring
  have hr1_eq : ∑ x : ZMod 5, stdProj f (vec2 x 1) =
      stdProj f (vec2 (-2) 1) + stdProj f (vec2 0 1) + stdProj f (vec2 2 1) := by
    rw [sum_zmod5_eq, hm11, h11]; ring
  have htot := hf.sum_univ_ge
  rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq] at htot
  have h2m2_ge : 5 + stdProj f (vec2 (-1) 2) - (∑ x : ZMod 5, stdProj f (vec2 x 2)) ≤
      stdProj f (vec2 2 (-2)) := by
    linarith [row0_sum_le_six hf, hf.stdProj_le_three (vec2 0 1), hf.stdProj_le_three (vec2 0 (-1))]
  by_contra hge; push Not at hge
  have hm12_gt : 1.5 < stdProj f (vec2 (-1) 2) := by
    refine lt_of_le_of_ne hge (Ne.symm fun heq ↦ hf.isFishy_stdProj.not_sum_eq_half_odd
      ⟨{vec2 (-1) 2}, 3, ⟨1, by omega⟩, by rw [sum_singleton, heq]; norm_num⟩)
  have h2m2_gt : 1 < stdProj f (vec2 2 (-2)) := by linarith
  have hdiff : vec2 (1 : ZMod 5) 0 - vec2 (-1) 2 = vec2 2 (-2) :=
    vec2_ext (by decide) (by decide)
  have hceil := hf.isFishy_stdProj.sub_ceil_le
    (by linarith [hf.stdProj_one_zero_gt] : 0 < stdProj f (vec2 1 0))
    (by linarith : 0 < stdProj f (vec2 (-1) 2))
    (hdiff ▸ by linarith : 0 < stdProj f (vec2 1 0 - vec2 (-1) 2))
  rw [hdiff] at hceil
  linarith [two_le_ceil_of_gt_one h2m2_gt, hf.stdProj_one_zero_gt]

private lemma clm_ersterclaim_aux {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1))
    (hIm21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hI21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 1 z) ≠ 0) = {-2, 2})
    (hf12 : 1.5 < stdProj f (vec2 1 2))
    (hsum_gt : 2.5 < stdProj f (vec2 1 2) + stdProj f (vec2 2 2))
    (hI22 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 2 z) ≠ 0) = {-1})
    (hI12 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 2 z) ≠ 0) = {1, 2}) : False := by
  obtain ⟨_, _, _, _, _, _, h0m2⟩ := fig5_big_crosses hf hr2 hrm2 hg01
  obtain ⟨_, _, _, _, ⟨_, f21m2_gt, f212_gt⟩, _, _, _, z1m2, _, _⟩ :=
    fig5_fibers_and_S6 hf hr1 hr2 hrm2 hg01 hIm21 hI21
  have z22 : ∀ z : ZMod 5, z ≠ -1 → f (vec3 2 2 z) = 0 := fun z hz ↦
    apply_eq_zero_of_not_mem_fiber (by rw [hI22]; simp [hz])
  have z12 : ∀ z : ZMod 5, z ≠ 1 → z ≠ 2 → f (vec3 1 2 z) = 0 := fun z h1 h2 ↦
    apply_eq_zero_of_not_mem_fiber (by rw [hI12]; simp [h1, h2])
  have g22_eq : stdProj f (vec2 2 2) = f (vec3 2 2 (-1)) := by
    rw [stdProj_eq_sum_fiber, hI22, sum_singleton]
  have g12_eq : stdProj f (vec2 1 2) = f (vec3 1 2 1) + f (vec3 1 2 2) := by
    rw [stdProj_eq_sum_fiber, hI12, sum_pair (by decide)]
  have f121_gt : 0.5 < f (vec3 1 2 1) := by
    linarith [hf.le_one (vec3 1 2 2), hf.le_one (vec3 2 2 (-1))]
  have f122_gt : 0.5 < f (vec3 1 2 2) := by
    linarith [hf.le_one (vec3 1 2 1), hf.le_one (vec3 2 2 (-1))]
  have f22m1_gt : 0.5 < f (vec3 2 2 (-1)) := by
    linarith [hf.le_one (vec3 1 2 1), hf.le_one (vec3 1 2 2)]
  have f012_0 : f (vec3 0 1 2) = 0 := by
    have heq : vec3 (2 : ZMod 5) 2 (-1) - vec3 2 1 2 = vec3 0 1 2 :=
      vec3_ext (by decide) (by decide) (by decide)
    exact heq ▸ hf.sub_eq_zero_of_gt_one (by linarith)
  have f011_0 : f (vec3 0 1 1) = 0 := by
    have heq : vec3 (2 : ZMod 5) 2 (-1) - vec3 2 1 (-2) = vec3 0 1 1 :=
      vec3_ext (by decide) (by decide) (by decide)
    exact heq ▸ hf.sub_eq_zero_of_gt_one (by linarith)
  have g01_eq : stdProj f (vec2 0 1) =
      f (vec3 0 1 (-2)) + f (vec3 0 1 (-1)) + f (vec3 0 1 0) := by
    rw [stdProj_vec2_expand, f011_0, f012_0]; ring
  have f01m2_gt : 0.5 < f (vec3 0 1 (-2)) := by
    linarith [hf.le_one (vec3 0 1 (-1)), hf.le_one (vec3 0 1 0)]
  have f01m1_gt : 0.5 < f (vec3 0 1 (-1)) := by
    linarith [hf.le_one (vec3 0 1 (-2)), hf.le_one (vec3 0 1 0)]
  have f010_gt : 0.5 < f (vec3 0 1 0) := by
    linarith [hf.le_one (vec3 0 1 (-2)), hf.le_one (vec3 0 1 (-1))]
  have z2m2 : ∀ z : ZMod 5, f (vec3 2 (-2) z) = 0 := fun z ↦ by
    rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl
    · have heq : vec3 (2 : ZMod 5) 2 (-1) + vec3 0 1 (-1) = vec3 2 (-2) (-2) :=
        vec3_ext (by decide) (by decide) (by decide)
      exact heq ▸ hf.add_eq_zero_of_gt_one (by linarith)
    · have heq : vec3 (2 : ZMod 5) 2 (-1) + vec3 0 1 0 = vec3 2 (-2) (-1) :=
        vec3_ext (by decide) (by decide) (by decide)
      exact heq ▸ hf.add_eq_zero_of_gt_one (by linarith)
    · have heq : vec3 (-1 : ZMod 5) 0 (-1) - vec3 2 2 (-1) = vec3 2 (-2) 0 :=
        vec3_ext (by decide) (by decide) (by decide)
      exact heq ▸ hf.sub_eq_zero_of_gt_one
        (by linarith [hf.row0_apply_gt_half (-1) (-1) (Or.inl rfl) (by decide)])
    · have heq : vec3 (-1 : ZMod 5) 0 0 - vec3 2 2 (-1) = vec3 2 (-2) 1 :=
        vec3_ext (by decide) (by decide) (by decide)
      exact heq ▸ hf.sub_eq_zero_of_gt_one
        (by linarith [hf.row0_apply_gt_half (-1) 0 (Or.inl rfl) (by decide)])
    · have heq : vec3 (-1 : ZMod 5) 0 1 - vec3 2 2 (-1) = vec3 2 (-2) 2 :=
        vec3_ext (by decide) (by decide) (by decide)
      exact heq ▸ hf.sub_eq_zero_of_gt_one
        (by linarith [hf.row0_apply_gt_half (-1) 1 (Or.inl rfl) (by decide)])
  have g2m2_0 : stdProj f (vec2 2 (-2)) = 0 := by
    rw [stdProj_vec2_expand, z2m2 (-2), z2m2 (-1), z2m2 0, z2m2 1, z2m2 2]; ring
  have f1m22_0 : f (vec3 1 (-2) 2) = 0 := by
    have heq : vec3 (0 : ZMod 5) 1 0 + vec3 1 2 2 = vec3 1 (-2) 2 :=
      vec3_ext (by decide) (by decide) (by decide)
    exact heq ▸ hf.add_eq_zero_of_gt_one (by linarith)
  have g1m2_le1 : stdProj f (vec2 1 (-2)) ≤ 1 := by
    rw [stdProj_vec2_expand, z1m2 (-1) (by decide), z1m2 0 (by decide), z1m2 1 (by decide), f1m22_0]
    linarith [hf.le_one (vec3 1 (-2) (-2))]
  have hadjm2 := stdProj_adj_le_three_all hf (-2) (-2)
  rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hadjm2
  have hrm2_le4 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) ≤ 4 := by
    rw [sum_zmod5_eq, h0m2, g2m2_0]; linarith
  have htot := hf.sum_univ_ge
  rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq] at htot
  linarith [row_sum_le_six hf (-1), row0_sum_le_six hf, row_sum_le_six hf 1]

/-- In a normalized acceptable configuration where row $1$ is rich and the outer fibers of row $1$
have supports $\{0\}$ and $\{-2, 2\}$, we have $g(1, 2) + g(2, 2) < 2.5$. -/
theorem clm_ersterclaim {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1))
    (hIm21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hI21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 1 z) ≠ 0) = {-2, 2}) :
    stdProj f (vec2 1 2) + stdProj f (vec2 2 2) < 2.5 := by
  obtain ⟨h17, hm11, h11, _, _, _, _⟩ := fig5_big_crosses hf hr2 hrm2 hg01
  obtain ⟨zm21, _, _, _, _, ⟨_, _, f2m10_pos⟩, _, _, _, f120_0, _⟩ :=
    fig5_fibers_and_S6 hf hr1 hr2 hrm2 hg01 hIm21 hI21
  have gm21_le1 : stdProj f (vec2 (-2) 1) ≤ 1 := by
    rw [stdProj_vec2_expand, zm21 (-2) (by decide), zm21 (-1) (by decide), zm21 1 (by decide),
      zm21 2 (by decide)]
    linarith [hf.le_one (vec3 (-2) 1 0)]
  have hr1_eq : ∑ x : ZMod 5, stdProj f (vec2 x 1) =
      stdProj f (vec2 (-2) 1) + stdProj f (vec2 0 1) + stdProj f (vec2 2 1) := by
    rw [sum_zmod5_eq, hm11, h11]; ring
  have hg01_21 : 4 < stdProj f (vec2 0 1) + stdProj f (vec2 2 1) := by
    linarith [row_sum_le_six hf (-1), row0_sum_le_six hf]
  have hg22_le1 : stdProj f (vec2 2 2) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hadd : vec2 (0 : ZMod 5) 1 + vec2 2 1 = vec2 2 2 :=
      vec2_ext (by simp) (by decide)
    have hpos01 : 0 < stdProj f (vec2 0 1) := by linarith
    have hpos21 : 0 < stdProj f (vec2 2 1) := by linarith [hf.stdProj_le_three (vec2 0 1)]
    have hc := hf.isFishy_stdProj.add_ceil_le hpos01 hpos21 (hadd ▸ by linarith)
    rw [hadd] at hc
    linarith [two_le_ceil_of_gt_one hgt]
  have hg2m1_pos : 0 < stdProj f (vec2 2 (-1)) := by
    have h := hf.nonneg (vec3 2 (-1) (-2))
    have h1 := hf.nonneg (vec3 2 (-1) (-1))
    have h2 := hf.nonneg (vec3 2 (-1) 1)
    have h3 := hf.nonneg (vec3 2 (-1) 2)
    rw [stdProj_vec2_expand]; linarith
  have hg12_lt : stdProj f (vec2 1 2) < 2.5 := by
    refine apply_lt_five_halves hf.isFishy_stdProj (vec2 1 2) ?_
    by_contra hgt; push Not at hgt
    have hadd : vec2 (1 : ZMod 5) 2 + vec2 1 2 = vec2 2 (-1) :=
      vec2_ext (by decide) (by decide)
    have hc := hf.isFishy_stdProj.add_ceil_le (by linarith) (by linarith) (hadd ▸ hg2m1_pos)
    rw [hadd] at hc
    linarith [one_le_ceil_of_pos hg2m1_pos]
  by_contra hge; push Not at hge
  have hsum_gt : 2.5 < stdProj f (vec2 1 2) + stdProj f (vec2 2 2) := by
    refine lt_of_le_of_ne hge fun heq ↦ hf.isFishy_stdProj.not_sum_eq_half_odd
      ⟨{vec2 1 2, vec2 2 2}, 5, ⟨2, rfl⟩, ?_⟩
    rw [sum_pair (by decide), ← heq]; norm_num
  have hg12_gt15 : 1.5 < stdProj f (vec2 1 2) := by linarith
  have hg22_pos : 0 < stdProj f (vec2 2 2) := by linarith
  obtain ⟨a, ⟨hI12, hI22⟩ | ⟨hI12, hI22⟩⟩ :=
    clm_2001 hf (by linarith : 0 < stdProj f (vec2 1 2))
      (by rw [show (1 : ZMod 5) + 1 = 2 by decide]; exact hg22_pos)
      (by rw [show (1 : ZMod 5) + 1 = 2 by decide]; linarith)
  · rw [show (1 : ZMod 5) + 1 = 2 by decide] at hI22
    have hc1 := hf.stdProj_le_card_fiber 1 2
    rw [hI12, card_singleton, Nat.cast_one] at hc1; linarith
  · rw [show (1 : ZMod 5) + 1 = 2 by decide] at hI22
    have ha_ne0 : a ≠ 0 := fun h0 ↦ by
      subst h0
      have g12_eq : stdProj f (vec2 1 2) = f (vec3 1 2 (-2)) + f (vec3 1 2 2) := by
        rw [stdProj_eq_sum_fiber, hI12, zero_sub, zero_add, sum_pair (by decide)]
      have hsub : f (vec3 1 2 2) + f (vec3 1 2 (-2)) ≤ 1 := by
        by_contra hlt; push Not at hlt
        have hz := hf.add_eq_zero_of_gt_one hlt
        rw [show vec3 (1 : ZMod 5) 2 2 + vec3 1 2 (-2) = vec3 2 (-1) 0 from
          vec3_ext (by decide) (by decide) (by decide)] at hz
        linarith
      linarith
    have ha_ne2 : a ≠ 2 := fun h2 ↦ by
      subst h2
      have h0_mem : (0 : ZMod 5) ∈ Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 2 z) ≠ 0 := by
        rw [hI12]; simp
      exact (Finset.mem_filter.mp h0_mem).2 f120_0
    have ha_nem2 : a ≠ -2 := fun hm2 ↦ by
      subst hm2
      have h0_mem : (0 : ZMod 5) ∈ Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 2 z) ≠ 0 := by
        rw [hI12]; simp [show (-2 : ZMod 5) + 2 = 0 by decide]
      exact (Finset.mem_filter.mp h0_mem).2 f120_0
    have ha_pm1 : a = -1 ∨ a = 1 := by
      rcases zmod5_five_cases a with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl ha_nem2, Or.inl rfl, absurd rfl ha_ne0, Or.inr rfl, absurd rfl ha_ne2]
    rcases ha_pm1 with rfl | rfl
    · rw [show ({(-1 : ZMod 5) - 2, (-1 : ZMod 5) + 2} : Finset (ZMod 5)) = {1, 2} by decide]
        at hI12
      exact clm_ersterclaim_aux hf hr1 hr2 hrm2 hg01 hIm21 hI21 hg12_gt15 hsum_gt
        hI22 hI12
    · let f' := f ∘ rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
      have hf' := hf.comp_rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
      have hsp : ∀ x y : ZMod 5, stdProj f' (vec2 x y) = stdProj f (vec2 x y) := fun x y ↦ by
        dsimp only [f']; rw [stdProj_comp_rowEquiv, one_mul, zero_mul, add_zero, one_mul]
      have hrs : ∀ y : ZMod 5,
          ∑ x : ZMod 5, stdProj f' (vec2 x y) = ∑ x : ZMod 5, stdProj f (vec2 x y) := fun y ↦ by
        dsimp only [f']; rw [row_sum_comp_rowEquiv, one_mul]
      exact clm_ersterclaim_aux hf' (hrs 1 ▸ hr1) (hrs 2 ▸ hr2) (hrs (-2) ▸ hrm2)
        (hsp 0 1 ▸ hg01)
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) (-2) 1
          {0} {0} (by simp only [one_mul, zero_mul, add_zero]; exact hIm21) (by decide))
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) 2 1
          {-2, 2} {-2, 2} (by simp only [one_mul, zero_mul, add_zero]; exact hI21) (by decide))
        (hsp 1 2 ▸ hg12_gt15) (by rw [hsp 1 2, hsp 2 2]; exact hsum_gt)
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) 2 2
          {1} {-1} (by simp only [one_mul, zero_mul, add_zero]; exact hI22) (by decide))
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) 1 2
          {(1 : ZMod 5) - 2, 1 + 2} {1, 2}
          (by simp only [one_mul, zero_mul, add_zero]; exact hI12) (by decide))

private lemma prop_klein_fig5_contradiction {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f)
    (hr1 : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hr2_ge : 5 ≤ ∑ x : ZMod 5, stdProj f (vec2 x 2))
    (hr2_lt : ∑ x : ZMod 5, stdProj f (vec2 x 2) < 5.5)
    (hrm2 : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) < 5.5)
    (hg01 : 2.5 < stdProj f (vec2 0 1))
    (hIm21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hI21 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 2 1 z) ≠ 0) = {-2, 2}) : False := by
  obtain ⟨_, hm11, h11, hm1m1, h1m1, h02, _⟩ := fig5_big_crosses hf hr2_lt hrm2 hg01
  obtain ⟨zm21, z21, _, z2m1, ⟨fm210_gt, _, _⟩, _, _, zm12, _, _, _⟩ :=
    fig5_fibers_and_S6 hf hr1 hr2_lt hrm2 hg01 hIm21 hI21
  have hm12_lt := clm_1129 hf hr1 hr2_lt hrm2 hg01 hIm21 hI21
  have hright_lt := clm_ersterclaim hf hr1 hr2_lt hrm2 hg01 hIm21 hI21
  have hr2_eq : ∑ x : ZMod 5, stdProj f (vec2 x 2) =
      stdProj f (vec2 (-2) 2) + stdProj f (vec2 (-1) 2) +
      (stdProj f (vec2 1 2) + stdProj f (vec2 2 2)) := by
    rw [sum_zmod5_eq, h02]; ring
  have hleft_gt : 2.5 < stdProj f (vec2 (-2) 2) + stdProj f (vec2 (-1) 2) := by linarith
  have hm22_gt1 : 1 < stdProj f (vec2 (-2) 2) := by linarith
  have hm12_pos : 0 < stdProj f (vec2 (-1) 2) := by
    by_contra hle; push Not at hle
    have hz : stdProj f (vec2 (-1) 2) = 0 := le_antisymm hle (hf.isFishy_stdProj.nonneg _)
    have hm22_gt25 : 2.5 < stdProj f (vec2 (-2) 2) := by linarith
    have hm21_0 := stdProj_sub_eq_zero_of_gt_five hf
      (by linarith : 5 < stdProj f (vec2 (-2) 2) + stdProj f (vec2 0 1))
    rw [show vec2 (-2 : ZMod 5) 2 - vec2 0 1 = vec2 (-2) 1 by
      exact vec2_ext (by simp) (by decide)] at hm21_0
    have hfm := hf.apply_eq_zero_of_stdProj_eq_zero hm21_0 0
    linarith
  have hm22_pos : 0 < stdProj f (vec2 (-2) 2) := by linarith
  obtain ⟨a, ⟨hIm22, hIm12⟩ | ⟨hIm22, hIm12⟩⟩ :=
    clm_2001 hf hm22_pos (by rw [show (-2 : ZMod 5) + 1 = -1 by decide]; exact hm12_pos)
      (by rw [show (-2 : ZMod 5) + 1 = -1 by decide]; linarith)
  · rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hIm12
    have hcm2 := hf.stdProj_le_card_fiber (-2) 2
    rw [hIm22, card_singleton, Nat.cast_one] at hcm2; linarith
  · rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hIm12
    have ha_mem : a ∈ ({-2, 2} : Finset (ZMod 5)) := by
      have ha_in : a ∈ Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 2 z) ≠ 0 := by
        rw [hIm12]; simp
      have ha_ne : f (vec3 (-1) 2 a) ≠ 0 := (Finset.mem_filter.mp ha_in).2
      rcases zmod5_five_cases a with rfl | rfl | rfl | rfl | rfl
      exacts [by simp, absurd (zm12 (-1) (by decide)) ha_ne,
        absurd (zm12 0 (by decide)) ha_ne, absurd (zm12 1 (by decide)) ha_ne, by simp]
    have hfinal : ∀ f' : (Fin 3 → ZMod 5) → ℝ, IsNormalizedAcceptable f' →
        stdProj f' (vec2 (-1) 1) = 0 → stdProj f' (vec2 1 1) = 0 →
        stdProj f' (vec2 (-1) (-1)) = 0 → stdProj f' (vec2 1 (-1)) = 0 →
        stdProj f' (vec2 0 2) = 0 →
        (∀ z : ZMod 5, z ≠ 0 → f' (vec3 (-2) 1 z) = 0) →
        (∀ z : ZMod 5, z ≠ -2 → z ≠ 2 → f' (vec3 2 1 z) = 0) →
        (∀ z : ZMod 5, z ≠ 0 → f' (vec3 2 (-1) z) = 0) →
        0.5 < f' (vec3 (-2) 1 0) → 2.5 < stdProj f' (vec2 0 1) →
        2.5 < stdProj f' (vec2 (-2) 2) + stdProj f' (vec2 (-1) 2) →
        ∑ x : ZMod 5, stdProj f' (vec2 x (-2)) < 5.5 →
        stdProj f' (vec2 1 2) + stdProj f' (vec2 2 2) < 2.5 →
        (Finset.univ.filter fun z : ZMod 5 ↦ f' (vec3 (-1) 2 z) ≠ 0) = {2} →
        (Finset.univ.filter fun z : ZMod 5 ↦ f' (vec3 (-2) 2 z) ≠ 0) = {-1, 0} → False := by
      intro f' hf' hm11' h11' hm1m1' h1m1' h02' zm21' z21' z2m1' fm210' hg01' hleft' hrm2'
        hright' hIm12' hIm22'
      have zm12_2 : ∀ z : ZMod 5, z ≠ 2 → f' (vec3 (-1) 2 z) = 0 := fun z hz ↦
        apply_eq_zero_of_not_mem_fiber (by rw [hIm12']; simp [hz])
      have zm22_10 : ∀ z : ZMod 5, z ≠ -1 → z ≠ 0 → f' (vec3 (-2) 2 z) = 0 := fun z h1 h2 ↦
        apply_eq_zero_of_not_mem_fiber (by rw [hIm22']; simp [h1, h2])
      have g_m22 : stdProj f' (vec2 (-2) 2) = f' (vec3 (-2) 2 (-1)) + f' (vec3 (-2) 2 0) := by
        rw [stdProj_vec2_expand, zm22_10 (-2) (by decide) (by decide),
          zm22_10 1 (by decide) (by decide), zm22_10 2 (by decide) (by decide)]; ring
      have g_m12 : stdProj f' (vec2 (-1) 2) = f' (vec3 (-1) 2 2) := by
        rw [stdProj_eq_sum_fiber, hIm12', sum_singleton]
      have fm22m1_gt : 0.5 < f' (vec3 (-2) 2 (-1)) := by
        linarith [hf'.le_one (vec3 (-2) 2 0), hf'.le_one (vec3 (-1) 2 2)]
      have fm220_gt : 0.5 < f' (vec3 (-2) 2 0) := by
        linarith [hf'.le_one (vec3 (-2) 2 (-1)), hf'.le_one (vec3 (-1) 2 2)]
      have f01m1_0 : f' (vec3 0 1 (-1)) = 0 := by
        have heq : vec3 (-2 : ZMod 5) 2 (-1) - vec3 (-2) 1 0 = vec3 0 1 (-1) :=
          vec3_ext (by decide) (by decide) (by decide)
        exact heq ▸ hf'.sub_eq_zero_of_gt_one (by linarith)
      have f010_0 : f' (vec3 0 1 0) = 0 := by
        have heq : vec3 (-2 : ZMod 5) 2 0 - vec3 (-2) 1 0 = vec3 0 1 0 :=
          vec3_ext (by decide) (by decide) (by decide)
        exact heq ▸ hf'.sub_eq_zero_of_gt_one (by linarith)
      have g01_le3 : stdProj f' (vec2 0 1) =
          f' (vec3 0 1 (-2)) + f' (vec3 0 1 1) + f' (vec3 0 1 2) := by
        rw [stdProj_vec2_expand, f01m1_0, f010_0]; ring
      have hD : f' (vec3 (-1) 2 2) + f' (vec3 0 1 (-2)) + f' (vec3 1 0 (-1)) +
          f' (vec3 2 (-1) 0) ≤ 3 := by
        have h := four_collinear_sum_le_three hf' (vec3 0 1 (-2)) (vec3 1 (-1) 1) (by simp)
        rw [vec3_add_smul, vec3_add_smul, vec3_add_smul] at h
        rw [show vec3 (0 + (1 : ZMod 5) * 1) (1 + 1 * (-1)) (-2 + 1 * 1) = vec3 1 0 (-1) from
            vec3_ext (by decide) (by decide) (by decide),
          show vec3 (0 + (2 : ZMod 5) * 1) (1 + 2 * (-1)) (-2 + 2 * 1) = vec3 2 (-1) 0 from
            vec3_ext (by decide) (by decide) (by decide),
          show vec3 (0 + (-1 : ZMod 5) * 1) (1 + (-1) * (-1)) (-2 + (-1) * 1) = vec3 (-1) 2 2
            from vec3_ext (by decide) (by decide) (by decide)] at h
        linarith
      have hr2_rem : stdProj f' (vec2 (-2) 2) +
          (stdProj f' (vec2 (-1) 2) - f' (vec3 (-1) 2 2)) + stdProj f' (vec2 0 2) +
          (stdProj f' (vec2 1 2) + stdProj f' (vec2 2 2)) < 4.5 := by
        rw [g_m22, g_m12, h02']
        linarith [hf'.le_one (vec3 (-2) 2 (-1)), hf'.le_one (vec3 (-2) 2 0)]
      have hr1_rem : stdProj f' (vec2 (-2) 1) + stdProj f' (vec2 (-1) 1) +
          (stdProj f' (vec2 0 1) - f' (vec3 0 1 (-2))) + stdProj f' (vec2 1 1) +
          stdProj f' (vec2 2 1) ≤ 5 := by
        have gm21 : stdProj f' (vec2 (-2) 1) = f' (vec3 (-2) 1 0) := by
          rw [stdProj_vec2_expand, zm21' (-2) (by decide), zm21' (-1) (by decide),
            zm21' 1 (by decide), zm21' 2 (by decide)]; ring
        have g21 : stdProj f' (vec2 2 1) = f' (vec3 2 1 (-2)) + f' (vec3 2 1 2) := by
          rw [stdProj_vec2_expand, z21' (-1) (by decide) (by decide),
            z21' 0 (by decide) (by decide), z21' 1 (by decide) (by decide)]; ring
        rw [gm21, hm11', g01_le3, h11', g21]
        linarith [hf'.le_one (vec3 (-2) 1 0), hf'.le_one (vec3 0 1 1), hf'.le_one (vec3 0 1 2),
          hf'.le_one (vec3 2 1 (-2)), hf'.le_one (vec3 2 1 2)]
      have hr0_rem : (∑ x : ZMod 5, stdProj f' (vec2 x 0)) - f' (vec3 1 0 (-1)) ≤ 5 := by
        have hI10 := ((isNormalizedAcceptable_iff f').mp hf').2.2.2.1
        have z10 : ∀ z : ZMod 5, z ≠ -1 → z ≠ 0 → z ≠ 1 → f' (vec3 1 0 z) = 0 := fun z a b c ↦
          apply_eq_zero_of_not_mem_fiber (by rw [hI10]; simp [a, b, c])
        have g10_eq : stdProj f' (vec2 1 0) =
            f' (vec3 1 0 (-1)) + f' (vec3 1 0 0) + f' (vec3 1 0 1) := by
          rw [stdProj_vec2_expand, z10 (-2) (by decide) (by decide) (by decide),
            z10 2 (by decide) (by decide) (by decide)]
          ring
        rw [sum_zmod5_eq, stdProj_row0_neg_two hf', stdProj_row0_zero hf',
          stdProj_row0_two hf', g10_eq]
        linarith [hf'.stdProj_le_three (vec2 (-1) 0), hf'.le_one (vec3 1 0 0),
          hf'.le_one (vec3 1 0 1)]
      have hrm1_rem : (∑ x : ZMod 5, stdProj f' (vec2 x (-1))) - f' (vec3 2 (-1) 0) ≤ 5 := by
        have g2m1_eq : stdProj f' (vec2 2 (-1)) = f' (vec3 2 (-1) 0) := by
          rw [stdProj_vec2_expand, z2m1' (-2) (by decide), z2m1' (-1) (by decide),
            z2m1' 1 (by decide), z2m1' 2 (by decide)]; ring
        rw [sum_zmod5_eq, hm1m1', h1m1', g2m1_eq]
        have hm2m1_le2 : stdProj f' (vec2 (-2) (-1)) ≤ 2 := by
          have zm2m1' : ∀ z ∈ ({-1, 0, 1} : Finset (ZMod 5)), f' (vec3 (-2) (-1) z) = 0 :=
            fun z hz ↦ by
              have h0 := hf'.row0_apply_gt_half 1 z (Or.inr rfl) hz
              have hz12 : (1 : ZMod 5) - (-2) = -2 := by decide
              have heq : vec3 (1 : ZMod 5) 0 z - vec3 (-2) 1 0 = vec3 (-2) (-1) z :=
                vec3_ext (by simp only [Pi.sub_apply, vec3_zero]; exact hz12)
                  (by simp only [Pi.sub_apply, vec3_one, zero_sub])
                  (by simp only [Pi.sub_apply, vec3_two, sub_zero])
              exact heq ▸ hf'.sub_eq_zero_of_gt_one (by linarith)
          rw [stdProj_vec2_expand, zm2m1' (-1) (by decide), zm2m1' 0 (by decide),
            zm2m1' 1 (by decide)]
          linarith [hf'.le_one (vec3 (-2) (-1) (-2)), hf'.le_one (vec3 (-2) (-1) 2)]
        linarith [hf'.stdProj_le_three (vec2 0 (-1))]
      have htot := hf'.sum_univ_ge
      have hrow2_sum : ∑ x : ZMod 5, stdProj f' (vec2 x 2) =
          stdProj f' (vec2 (-2) 2) + stdProj f' (vec2 (-1) 2) + stdProj f' (vec2 0 2) +
          stdProj f' (vec2 1 2) + stdProj f' (vec2 2 2) := sum_zmod5_eq _
      have hrow1_sum : ∑ x : ZMod 5, stdProj f' (vec2 x 1) =
          stdProj f' (vec2 (-2) 1) + stdProj f' (vec2 (-1) 1) + stdProj f' (vec2 0 1) +
          stdProj f' (vec2 1 1) + stdProj f' (vec2 2 1) := sum_zmod5_eq _
      rw [← sum_stdProj_eq_sum, sum_univ_vec2_eq_rows, sum_zmod5_eq, hrow2_sum, hrow1_sum] at htot
      linarith
    simp only [mem_insert, mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl
    · let f' := f ∘ rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
      have hf' := hf.comp_rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
      have hsp : ∀ x y : ZMod 5, stdProj f' (vec2 x y) = stdProj f (vec2 x y) := fun x y ↦ by
        dsimp only [f']; rw [stdProj_comp_rowEquiv, one_mul, zero_mul, add_zero, one_mul]
      have hrs : ∀ y : ZMod 5,
          ∑ x : ZMod 5, stdProj f' (vec2 x y) = ∑ x : ZMod 5, stdProj f (vec2 x y) := fun y ↦ by
        dsimp only [f']; rw [row_sum_comp_rowEquiv, one_mul]
      exact hfinal f' hf' (hsp (-1) 1 ▸ hm11) (hsp 1 1 ▸ h11) (hsp (-1) (-1) ▸ hm1m1)
        (hsp 1 (-1) ▸ h1m1) (hsp 0 2 ▸ h02)
        (fun z hz ↦ by
          simp only [f', Function.comp_apply, rowEquiv_apply, vec3_zero, vec3_one, vec3_two,
            one_mul, zero_mul, add_zero, neg_one_mul]
          exact zm21 (-z) (neg_ne_zero.mpr hz))
        (fun z h1 h2 ↦ by
          simp only [f', Function.comp_apply, rowEquiv_apply, vec3_zero, vec3_one, vec3_two,
            one_mul, zero_mul, add_zero, neg_one_mul]
          exact z21 (-z) (fun h ↦ h2 (neg_inj.mp h))
            (fun h ↦ h1 (by linear_combination -h)))
        (fun z hz ↦ by
          simp only [f', Function.comp_apply, rowEquiv_apply, vec3_zero, vec3_one, vec3_two,
            one_mul, zero_mul, add_zero, neg_one_mul]
          exact z2m1 (-z) (neg_ne_zero.mpr hz))
        (by
          simp only [f', Function.comp_apply, rowEquiv_apply, vec3_zero, vec3_one, vec3_two,
            one_mul, zero_mul, add_zero, neg_one_mul, neg_zero]
          exact fm210_gt)
        (hsp 0 1 ▸ hg01)
        (by rw [hsp (-2) 2, hsp (-1) 2]; exact hleft_gt) (hrs (-2) ▸ hrm2)
        (by rw [hsp 1 2, hsp 2 2]; exact hright_lt)
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) (-1) 2
          {-2} {2} (by simp only [one_mul, zero_mul, add_zero]; exact hIm12) (by decide))
        (fiber_rowEquiv_eq_at f 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl) (-2) 2
          {(-2 : ZMod 5) - 2, -2 + 2} {-1, 0}
          (by simp only [one_mul, zero_mul, add_zero]; exact hIm22) (by decide))
    · rw [show ({(2 : ZMod 5) - 2, 2 + 2} : Finset (ZMod 5)) = {-1, 0} by decide] at hIm22
      exact hfinal f hf hm11 h11 hm1m1 h1m1 h02 zm21 z21 z2m1 fm210_gt hg01 hleft_gt hrm2
        hright_lt hIm12 hIm22

private lemma prop_klein_normalized {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    False := by
  obtain ⟨y, hy, hrich, h2y_ge5⟩ := clm_strange hf
  obtain ⟨x', hx', _, _, hm2_pos, hp2_pos⟩ := rich_row_exists_heavy hf hy hrich
  let f₁ := f ∘ rowEquiv 1 x' y 1 0 (Or.inl rfl) hy (Or.inl rfl)
  have hf₁ := hf.comp_rowEquiv 1 x' y 1 0 (Or.inl rfl) hy (Or.inl rfl)
  have hr1₁ : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 1) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_one]; exact hrich
  have hr2_ge₁ : 5 ≤ ∑ x : ZMod 5, stdProj f₁ (vec2 x 2) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_comm y 2]; exact h2y_ge5
  have hr2_lt₁ : ∑ x : ZMod 5, stdProj f₁ (vec2 x 2) < 5.5 :=
    clm_psi hf₁ (by decide) hr1₁
  have hrm2₁ : ∑ x : ZMod 5, stdProj f₁ (vec2 x (-2)) < 5.5 := by
    by_contra hge; push Not at hge
    have hrich_m2 : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x (-2)) :=
      lt_of_le_of_ne hge (Ne.symm (row_sum_ne_five_point_five hf₁.isFishy_stdProj (-2)))
    have hbad := clm_psi hf₁ (by decide : (-2 : ZMod 5) ≠ 0) hrich_m2
    rw [show (2 : ZMod 5) * (-2) = 1 by decide] at hbad; linarith
  have hg01₁ : 2.5 < stdProj f₁ (vec2 0 1) := by
    dsimp only [f₁]; rw [stdProj_comp_rowEquiv, mul_zero, zero_add, mul_one, mul_one]; exact hx'
  have hgm21_pos : 0 < stdProj f₁ (vec2 (-2) 1) := by
    dsimp only [f₁]; rw [stdProj_comp_rowEquiv, one_mul, mul_one, mul_one,
      show (-2 : ZMod 5) + x' = x' - 2 by ring]; exact hm2_pos
  have hg21_pos : 0 < stdProj f₁ (vec2 2 1) := by
    dsimp only [f₁]; rw [stdProj_comp_rowEquiv, one_mul, mul_one, mul_one,
      show (2 : ZMod 5) + x' = x' + 2 by ring]; exact hp2_pos
  have hsum_2m2 : 2.2 < stdProj f₁ (vec2 2 1) + stdProj f₁ (vec2 (2 + 1) 1) := by
    have hr1_eq := hr1₁
    have hsp := fig5_big_crosses hf₁ hr2_lt₁ hrm2₁ hg01₁
    rw [sum_zmod5_eq, hsp.2.1, hsp.2.2.1] at hr1_eq
    rw [show (2 : ZMod 5) + 1 = -2 by decide]
    linarith [hf₁.stdProj_le_three (vec2 0 1)]
  obtain ⟨a, ⟨hI21, hIm21⟩ | ⟨hI21, hIm21⟩⟩ :=
    clm_2001 hf₁ hg21_pos (by rw [show (2 : ZMod 5) + 1 = -2 by decide]; exact hgm21_pos) hsum_2m2
  · rw [show (2 : ZMod 5) + 1 = -2 by decide] at hIm21
    let f₂ := f₁ ∘ rowEquiv (-1) 0 1 1 a (Or.inr rfl) (by decide) (Or.inl rfl)
    have hf₂ := hf₁.comp_rowEquiv (-1) 0 1 1 a (Or.inr rfl) (by decide) (Or.inl rfl)
    have hrs : ∀ j : ZMod 5,
        ∑ x : ZMod 5, stdProj f₂ (vec2 x j) = ∑ x : ZMod 5, stdProj f₁ (vec2 x j) := fun j ↦ by
      dsimp only [f₂]; rw [row_sum_comp_rowEquiv, one_mul]
    have h01₂ : 2.5 < stdProj f₂ (vec2 0 1) := by
      dsimp only [f₂]
      rw [stdProj_comp_rowEquiv, mul_zero, zero_mul, add_zero, one_mul]
      exact hg01₁
    exact prop_klein_fig5_contradiction hf₂ (hrs 1 ▸ hr1₁) (hrs 2 ▸ hr2_ge₁) (hrs 2 ▸ hr2_lt₁)
      (hrs (-2) ▸ hrm2₁) h01₂
      (fiber_rowEquiv_eq_at f₁ (-1) 0 1 1 a (Or.inr rfl) (by decide) (Or.inl rfl) (-2) 1
        {a} {0} (by rwa [show (-1 : ZMod 5) * (-2) + 0 * 1 = 2 by decide, one_mul])
        (zshift_single_iff a))
      (fiber_rowEquiv_eq_at f₁ (-1) 0 1 1 a (Or.inr rfl) (by decide) (Or.inl rfl) 2 1
        {a - 2, a + 2} {-2, 2} (by rwa [show (-1 : ZMod 5) * 2 + 0 * 1 = -2 by decide, one_mul])
        (zshift_pair_iff a))
  · rw [show (2 : ZMod 5) + 1 = -2 by decide] at hIm21
    let f₂ := f₁ ∘ rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)
    have hf₂ := hf₁.comp_rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)
    have hrs : ∀ j : ZMod 5,
        ∑ x : ZMod 5, stdProj f₂ (vec2 x j) = ∑ x : ZMod 5, stdProj f₁ (vec2 x j) := fun j ↦ by
      dsimp only [f₂]; rw [row_sum_comp_rowEquiv, one_mul]
    have h01₂ : 2.5 < stdProj f₂ (vec2 0 1) := by
      dsimp only [f₂]; rw [stdProj_comp_rowEquiv, one_mul, zero_mul, add_zero, one_mul]; exact hg01₁
    exact prop_klein_fig5_contradiction hf₂ (hrs 1 ▸ hr1₁) (hrs 2 ▸ hr2_ge₁) (hrs 2 ▸ hr2_lt₁)
      (hrs (-2) ▸ hrm2₁) h01₂
      (fiber_rowEquiv_eq_at f₁ 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl) (-2) 1
        {a} {0} (by simp only [one_mul, zero_mul, add_zero]; exact hIm21) (zshift_single_iff a))
      (fiber_rowEquiv_eq_at f₁ 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl) 2 1
        {a - 2, a + 2} {-2, 2} (by simp only [one_mul, zero_mul, add_zero]; exact hI21)
        (zshift_pair_iff a))

/-- Every acceptable function $f \colon \mathbb{F}_5^3 \to \mathbb{R}_{\ge 0}$ whose standard
projection has support not covered by three parallel lines admits an affine line
$L \subseteq \mathbb{F}_5^3$ such that $\sum_{v \in L} f(v) > 3$. -/
theorem prop_klein {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsAcceptable f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support (stdProj f))) :
    ∃ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L ∧ 3 < ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v := by
  by_contra hle; push Not at hle
  obtain ⟨f', hf'⟩ := exists_normalizedAcceptable_of_no_heavy_line hf hcov hle
  exact prop_klein_normalized hf'

/-- Disjunctive companion to `prop_klein`: for every acceptable function
$f \colon \mathbb{F}_5^3 \to \mathbb{R}_{\ge 0}$, either $\mathrm{supp}(\mathrm{stdProj}\,f)$ is
covered by three parallel lines in $\mathbb{F}_5^2$ or there exists an affine line
$L \subseteq \mathbb{F}_5^3$ with $\sum_{v \in L} f(v) > 3$. -/
theorem prop_klein_or_covered {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsAcceptable f) :
    CoveredByThreeParallelLines (Function.support (stdProj f)) ∨
      ∃ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
        IsAffineLine L ∧ 3 < ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v := by
  by_cases hcov : CoveredByThreeParallelLines (Function.support (stdProj f))
  · exact Or.inl hcov
  · exact Or.inr (prop_klein hf hcov)

end NormalizedFig5

end Papers.arxiv_2604_02894
