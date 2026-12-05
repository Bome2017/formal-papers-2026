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
public import Papers.arxiv_2604_02894.AcceptableDefs
public import Papers.arxiv_2604_02894.AcceptableRowBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2604_02894.FishySmallMax
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Row-Sum Bounds and Rich-Row Structure for Acceptable Functions

This module formalizes the Section-4 row-sum bounds (`|R_j ∩ J| ∈ {5, 2, 4}` imply `g(R_j) < 5.5`,
and `g(R_j) ≤ 6` for all `j ∈ ZMod 5`) and the structure of rich rows (`y ≠ 0`, `g(R_y) > 5.5`)
for normalized acceptable functions on `𝔽₅³`, under standard Lean axioms (`arXiv:2604.02894`).

## Source correspondence and formalization notes
- `VL-configurations.tex` (lines 1917–2335): `\label{5.5_5}`, `\eqref{eq:6}`, and the rich-row
  summary for `\Psi`.
- Line 2334: `(x, y), (x + 1, y) ∈ J` and `(x' ± 1, y) ∉ J` in `𝔽₅` give `x' = x + 3` (`x = x' + 2`,
  written `x' = x + 2` in prose), matching `\ref{fig:psia}` at line 2360.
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
private lemma sum_zmod5_shift (g : ZMod 5 → ℝ) (x₀ : ZMod 5) : ∑ x : ZMod 5, g x =
    g x₀ + (g (1 + x₀) + g (2 + x₀)) + (g ((-2) + x₀) + g ((-1) + x₀)) := by
  rw [(Fintype.sum_equiv (Equiv.addRight x₀) (fun t ↦ g (t + x₀)) g fun _ ↦ rfl).symm,
    sum_zmod5_eq, zero_add]; ring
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
private lemma zmod5_five_cases : ∀ z : ZMod 5, z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by decide
private lemma zmod5_pm2_distinct : (-2 : ZMod 5) ≠ 2 := by decide
private lemma zmod5_pair_subset_pm2_eq_zero :
    ∀ b : ZMod 5, (b - 2 = -2 ∨ b - 2 = 2) → (b + 2 = -2 ∨ b + 2 = 2) → b = 0 := by decide
private lemma zmod5_complement_neighbors :
    ∀ x' u : ZMod 5, u ≠ x' - 1 → (u ≠ x' + 1 ↔ u = x' ∨ u = x' - 2 ∨ u = x' + 2) := by decide
private lemma zmod5_adj_shifts : ∀ x' : ZMod 5, (x' + 2 + 1 = x' - 2) ∧ (x' + 2 + 2 = x' - 1) ∧
    (x' + 2 + 3 = x') ∧ (x' + 2 + 4 = x' + 1) := by decide
private lemma zmod5_pm2_sub_mem_mid : ∀ z w : ZMod 5, z ∉ ({-1, 0, 1} : Finset (ZMod 5)) →
    (w = -2 ∨ w = 2) → w - z ∈ ({-1, 0, 1} : Finset (ZMod 5)) := by decide
private lemma zshift_single_iff (a : ZMod 5) :
    ∀ z : ZMod 5, 1 * z + a ∈ ({a} : Finset (ZMod 5)) ↔ z ∈ ({0} : Finset (ZMod 5)) := by
  revert a; decide
private lemma zshift_pair_iff (a : ZMod 5) : ∀ z : ZMod 5,
    1 * z + a ∈ ({a - 2, a + 2} : Finset (ZMod 5)) ↔ z ∈ ({-2, 2} : Finset (ZMod 5)) := by
  revert a; decide
private lemma one_le_ceil_of_pos {r : ℝ} (hr : 0 < r) : (1 : ℝ) ≤ (Int.ceil r : ℝ) := by
  exact_mod_cast (Int.le_ceil_iff.mpr (by norm_num; linarith) : (1 : ℤ) ≤ Int.ceil r)
private lemma box_pair_le_one {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (x₁ y z₁ x₂ z₂ : ZMod 5) (hx : x₂ - x₁ ∈ ({-1, 1} : Finset (ZMod 5)))
    (hz : z₂ - z₁ ∈ ({-1, 0, 1} : Finset (ZMod 5))) :
    f (vec3 x₁ y z₁) + f (vec3 x₂ y z₂) ≤ 1 := by
  have h := adj_apply_add_le_one hf x₁ y z₁ (x₂ - x₁) (z₂ - z₁) hx hz
  rwa [add_sub_cancel, add_sub_cancel] at h
private lemma single_pair_fibers {f : (Fin 3 → ZMod 5) → ℝ} {x₁ x₂ : ZMod 5}
    (hI₁ : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₁ 1 z) ≠ 0) = {0})
    (hI₂ : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₂ 1 z) ≠ 0) = {-2, 2}) :
    (∀ z : ZMod 5, z ≠ 0 → f (vec3 x₁ 1 z) = 0) ∧
    (∀ z : ZMod 5, z ≠ -2 → z ≠ 2 → f (vec3 x₂ 1 z) = 0) ∧
    stdProj f (vec2 x₁ 1) = f (vec3 x₁ 1 0) ∧
    stdProj f (vec2 x₂ 1) = f (vec3 x₂ 1 (-2)) + f (vec3 x₂ 1 2) :=
  ⟨fun z hz ↦ apply_eq_zero_of_not_mem_fiber (by rw [hI₁]; simp [hz]),
    fun z h1 h2 ↦ apply_eq_zero_of_not_mem_fiber (by rw [hI₂]; simp [h1, h2]),
    by rw [stdProj_eq_sum_fiber, hI₁, sum_singleton],
    by rw [stdProj_eq_sum_fiber, hI₂, sum_pair zmod5_pm2_distinct]⟩
private lemma four_collinear_sum_le_three {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (p w : Fin 3 → ZMod 5) (hw0 : w 0 = 1) :
    f p + f (p + (1 : ZMod 5) • w) + f (p + (2 : ZMod 5) • w) +
      f (p + (3 : ZMod 5) • w) ≤ 3 := by
  let v₀ := p; let v₁ := p + (1 : ZMod 5) • w
  let v₂ := p + (2 : ZMod 5) • w; let v₃ := p + (3 : ZMod 5) • w
  have hw : w ≠ 0 := fun h ↦ absurd (by simpa [h] using hw0 : (0 : ZMod 5) = 1) (by decide)
  have hle := hf.subset_span_line_sum_le_three p w hw (S := {v₀, v₁, v₂, v₃}) fun v hv ↦ by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hne : ∀ s t : ZMod 5, s ≠ t → p + s • w ≠ p + t • w := fun s t hst h ↦
    hst (by simpa [hw0] using congr_fun h 0)
  have d01 : v₀ ≠ v₁ := by simpa [v₀, v₁] using hne 0 1 (by decide)
  have d02 : v₀ ≠ v₂ := by simpa [v₀, v₂] using hne 0 2 (by decide)
  have d03 : v₀ ≠ v₃ := by simpa [v₀, v₃] using hne 0 3 (by decide)
  rw [sum_insert (by simp [d01, d02, d03]), sum_insert (by
      rw [mem_insert, mem_singleton, not_or]; exact ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩),
    sum_pair (hne 2 3 (by decide))] at hle; linarith
private lemma adj_zero_non0_of_pm2 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (x : ZMod 5) (hm2 : 0.2 ≤ f (vec3 x 1 (-2))) (hp2 : 0.2 ≤ f (vec3 x 1 2))
    (z : ZMod 5) (hz : z ≠ 0) : f (vec3 (x + 1) 1 z) = 0 := by
  rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl
  · simpa using clm_1958 hf hm2 1 0 (by decide) (by decide)
  · have h := clm_1958 hf hm2 1 1 (by decide) (by decide)
    rwa [show (-2 : ZMod 5) + 1 = -1 by decide] at h
  · exact absurd rfl hz
  · have h := clm_1958 hf hp2 1 (-1) (by decide) (by decide)
    rwa [show (2 : ZMod 5) + (-1) = 1 by decide] at h
  · simpa using clm_1958 hf hp2 1 0 (by decide) (by decide)
private lemma stdProj_comp_zEquiv (f : (Fin 3 → ZMod 5) → ℝ) (εz bz : ZMod 5)
    (hεz : εz = 1 ∨ εz = -1) :
    stdProj (f ∘ rowEquiv 1 0 1 εz bz (Or.inl rfl) (by decide) hεz) = stdProj f := by
  ext Q; rw [show Q = vec2 (Q 0) (Q 1) from vec2_ext (by simp) (by simp),
    stdProj_comp_rowEquiv, one_mul, zero_mul, add_zero, one_mul]
private lemma stdProj_comp_xRefl (f : (Fin 3 → ZMod 5) → ℝ) (bx bz x : ZMod 5) :
    stdProj (f ∘ rowEquiv (-1) bx 1 1 bz (Or.inr rfl) (by decide) (Or.inl rfl)) (vec2 x 1) =
      stdProj f (vec2 (-x + bx) 1) := by
  rw [stdProj_comp_rowEquiv, show (-1 : ZMod 5) * x + bx * 1 = -x + bx by ring, one_mul]
private lemma fiber_rowEquiv_eq (f : (Fin 3 → ZMod 5) → ℝ) (εx bx εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hεz : εz = 1 ∨ εz = -1) (x : ZMod 5) (S T : Finset (ZMod 5))
    (hI : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (εx * x + bx) 1 z) ≠ 0) = S)
    (hT : ∀ z : ZMod 5, εz * z + bz ∈ S ↔ z ∈ T) :
    (Finset.univ.filter fun z : ZMod 5 ↦
      (f ∘ rowEquiv εx bx 1 εz bz hεx (by decide) hεz) (vec3 x 1 z) ≠ 0) = T := by
  ext z; rw [mem_fiber_comp_rowEquiv_iff, mul_one, mul_one, mul_one, hI, hT]
private lemma fiber_zshift_singleton (f : (Fin 3 → ZMod 5) → ℝ) (x a : ZMod 5)
    (hI : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x 1 z) ≠ 0) = {a}) :
    (Finset.univ.filter fun z : ZMod 5 ↦
      (f ∘ rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)) (vec3 x 1 z) ≠ 0) = {0} :=
  fiber_rowEquiv_eq f 1 0 1 a (Or.inl rfl) (Or.inl rfl) x {a} {0}
    (by rwa [one_mul, add_zero]) (zshift_single_iff a)
private lemma fiber_zshift_pair (f : (Fin 3 → ZMod 5) → ℝ) (x a : ZMod 5)
    (hI : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x 1 z) ≠ 0) = {a - 2, a + 2}) :
    (Finset.univ.filter fun z : ZMod 5 ↦
      (f ∘ rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)) (vec3 x 1 z) ≠ 0) = {-2, 2} :=
  fiber_rowEquiv_eq f 1 0 1 a (Or.inl rfl) (Or.inl rfl) x {a - 2, a + 2} {-2, 2}
    (by rwa [one_mul, add_zero]) (zshift_pair_iff a)
private lemma fiber_zneg_eq (f : (Fin 3 → ZMod 5) → ℝ) (x : ZMod 5) (S T : Finset (ZMod 5))
    (hI : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x 1 z) ≠ 0) = S)
    (hT : ∀ z : ZMod 5, (-1) * z + 0 ∈ S ↔ z ∈ T) :
    (Finset.univ.filter fun z : ZMod 5 ↦
      (f ∘ rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)) (vec3 x 1 z) ≠ 0) = T :=
  fiber_rowEquiv_eq f 1 0 (-1) 0 (Or.inl rfl) (Or.inr rfl) x S T (by rwa [one_mul, add_zero]) hT
end Helpers

section Claim55_5AndRowSix
private lemma clm_55_5_top_entry {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hpos : ∀ x : ZMod 5, 0 < stdProj f (vec2 x 1))
    (hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hI0 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 0 1 z) ≠ 0) = {0})
    (hI1 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 1 z) ≠ 0) = {-2, 2})
    (hf010 : 0.2 < f (vec3 0 1 0)) (hf11m2 : 0.2 < f (vec3 1 1 (-2)))
    (hf112 : 0.2 < f (vec3 1 1 2)) (hfm112 : 0.2 < f (vec3 (-1) 1 2)) : False := by
  obtain ⟨hz0, hz1, _, _⟩ := single_pair_fibers hI0 hI1
  have hm1_mid : ∀ z : ZMod 5, z ∈ ({-1, 0, 1} : Finset (ZMod 5)) → f (vec3 (-1) 1 z) = 0 :=
    fun z hz ↦ by simpa using clm_1958 hf (le_of_lt hf010) (-1) z (by decide) hz
  have h2_non0 : ∀ z : ZMod 5, z ≠ 0 → f (vec3 2 1 z) = 0 := fun z hz ↦ by
    have h := adj_zero_non0_of_pm2 hf 1 (le_of_lt hf11m2) (le_of_lt hf112) z hz
    rwa [show (1 : ZMod 5) + 1 = 2 by decide] at h
  have hm2_1 := clm_1958 hf (le_of_lt hfm112) (-1) (-1) (by decide) (by decide)
  rw [show (-1 : ZMod 5) + (-1) = -2 by decide, show (2 : ZMod 5) + (-1) = 1 by decide] at hm2_1
  have hm2_2 := clm_1958 hf (le_of_lt hfm112) (-1) 0 (by decide) (by decide)
  rw [show (-1 : ZMod 5) + (-1) = -2 by decide, add_zero] at hm2_2
  have hm2_m2 := clm_1958 hf (le_of_lt hfm112) (-1) 1 (by decide) (by decide)
  rw [show (-1 : ZMod 5) + (-1) = -2 by decide, show (2 : ZMod 5) + 1 = -2 by decide] at hm2_m2
  have hm2_0_lt : f (vec3 (-2) 1 0) < 0.2 := by
    by_contra hge; push Not at hge; have hg2 := hpos 2
    have h2_0 := clm_1958 hf hge (-1) 0 (by decide) (by decide)
    rw [show (-2 : ZMod 5) + (-1) = 2 by decide, add_zero] at h2_0
    rw [stdProj_vec2_expand, h2_non0 (-2) (by decide), h2_non0 (-1) (by decide), h2_0,
      h2_non0 1 (by decide), h2_non0 2 (by decide)] at hg2; linarith
  have h2_0_lt : f (vec3 2 1 0) < 0.2 := by
    by_contra hge; push Not at hge; have hgm2 := hpos (-2)
    have hm2_m1 := clm_1958 hf hge 1 (-1) (by decide) (by decide)
    have hm2_0 := clm_1958 hf hge 1 0 (by decide) (by decide)
    rw [show (2 : ZMod 5) + 1 = -2 by decide, zero_add] at hm2_m1
    rw [show (2 : ZMod 5) + 1 = -2 by decide, add_zero] at hm2_0
    rw [stdProj_vec2_expand, hm2_m2, hm2_m1, hm2_0, hm2_1, hm2_2] at hgm2; linarith
  have hrow := hgt; rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand,
    stdProj_vec2_expand, stdProj_vec2_expand, stdProj_vec2_expand, hm2_m2, hm2_1, hm2_2,
    hm1_mid (-1) (by decide), hm1_mid 0 (by decide), hm1_mid 1 (by decide), hz0 (-2) (by decide),
    hz0 (-1) (by decide), hz0 1 (by decide), hz0 2 (by decide), hz1 (-1) (by decide) (by decide),
    hz1 0 (by decide) (by decide), hz1 1 (by decide) (by decide), h2_non0 (-2) (by decide),
    h2_non0 (-1) (by decide), h2_non0 1 (by decide), h2_non0 2 (by decide)] at hrow
  linarith [box_pair_le_one hf (-1) 1 (-2) (-2) (-1) (by decide) (by decide),
    hf.le_one (vec3 (-1) 1 2), hf.le_one (vec3 0 1 0),
    hf.le_one (vec3 1 1 (-2)), hf.le_one (vec3 1 1 2)]
private lemma clm_55_5_normalized {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hpos : ∀ x : ZMod 5, 0 < stdProj f (vec2 x 1))
    (hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hsum01 : 2.2 < stdProj f (vec2 0 1) + stdProj f (vec2 1 1))
    (hI0 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 0 1 z) ≠ 0) = {0})
    (hI1 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 1 z) ≠ 0) = {-2, 2}) : False := by
  obtain ⟨_, _, hg0, hg1⟩ := single_pair_fibers hI0 hI1
  have hf010 : 0.2 < f (vec3 0 1 0) := by
    linarith [hf.le_one (vec3 1 1 (-2)), hf.le_one (vec3 1 1 2)]
  have hf11m2 : 0.2 < f (vec3 1 1 (-2)) := by
    linarith [hf.le_one (vec3 0 1 0), hf.le_one (vec3 1 1 2)]
  have hf112 : 0.2 < f (vec3 1 1 2) := by
    linarith [hf.le_one (vec3 0 1 0), hf.le_one (vec3 1 1 (-2))]
  have hm1_mid : ∀ z : ZMod 5, z ∈ ({-1, 0, 1} : Finset (ZMod 5)) → f (vec3 (-1) 1 z) = 0 :=
    fun z hz ↦ by simpa using clm_1958 hf (le_of_lt hf010) (-1) z (by decide) hz
  have h2_non0 : ∀ z : ZMod 5, z ≠ 0 → f (vec3 2 1 z) = 0 := fun z hz ↦ by
    have h := adj_zero_non0_of_pm2 hf 1 (le_of_lt hf11m2) (le_of_lt hf112) z hz
    rwa [show (1 : ZMod 5) + 1 = 2 by decide] at h
  have hm2_lt : ∀ z : ZMod 5, f (vec3 (-2) 1 z) < 0.2 := by
    intro z; by_contra hge; push Not at hge
    by_cases hmid : z ∈ ({-1, 0, 1} : Finset (ZMod 5))
    · have hnz : -z ∈ ({-1, 0, 1} : Finset (ZMod 5)) := by
        rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hmid (by decide) | decide
      have k0 := clm_1958 hf hge (-1) (-z) (by decide) hnz
      rw [show (-2 : ZMod 5) + (-1) = 2 by decide, add_neg_cancel] at k0
      have hp := hpos 2; rw [stdProj_vec2_expand, h2_non0 (-2) (by decide),
        h2_non0 (-1) (by decide), k0, h2_non0 1 (by decide), h2_non0 2 (by decide)] at hp; linarith
    · have kw : ∀ w : ZMod 5, w = -2 ∨ w = 2 → f (vec3 (-1) 1 w) = 0 := fun w hw ↦ by
        have h := clm_1958 hf hge 1 (w - z) (by decide) (zmod5_pm2_sub_mem_mid z w hmid hw)
        rwa [show (-2 : ZMod 5) + 1 = -1 by decide, add_sub_cancel] at h
      have hp := hpos (-1); rw [stdProj_vec2_expand, kw (-2) (Or.inl rfl),
        hm1_mid (-1) (by decide), hm1_mid 0 (by decide), hm1_mid 1 (by decide),
        kw 2 (Or.inr rfl)] at hp; linarith
  have hor : 0.2 < f (vec3 (-1) 1 2) ∨ 0.2 < f (vec3 (-1) 1 (-2)) := by
    by_contra h; push Not at h
    have hrow := hgt; rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand, hg0, hg1,
      stdProj_vec2_expand, hm1_mid (-1) (by decide), hm1_mid 0 (by decide), hm1_mid 1 (by decide),
      h2_non0 (-2) (by decide), h2_non0 (-1) (by decide), h2_non0 1 (by decide),
      h2_non0 2 (by decide)] at hrow
    linarith [hm2_lt (-2), hm2_lt (-1), hm2_lt 0, hm2_lt 1, hm2_lt 2, hf.le_one (vec3 0 1 0),
      hf.le_one (vec3 1 1 (-2)), hf.le_one (vec3 1 1 2), hf.le_one (vec3 2 1 0)]
  rcases hor with htop | hbot
  · exact clm_55_5_top_entry hf hpos hgt hI0 hI1 hf010 hf11m2 hf112 htop
  · let Φ := rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
    have hf' := hf.comp_rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
    have hsp := stdProj_comp_zEquiv f (-1) 0 (Or.inr rfl)
    exact clm_55_5_top_entry hf' (fun x ↦ by rw [hsp]; exact hpos x) (by rw [hsp]; exact hgt)
      (fiber_zneg_eq f 0 {0} {0} hI0 (by decide))
      (fiber_zneg_eq f 1 {-2, 2} {-2, 2} hI1 (by decide))
      (by simpa [Φ] using hf010) (by simpa [Φ] using hf112)
      (by simpa [Φ] using hf11m2) (by simpa [Φ] using hbot)

/-- If every box in row $R_j$ belongs to $\mathrm{supp}(\mathrm{stdProj}\,f)$, then
$\sum_{x \in \mathbb{F}_5} g(x, j) < 5.5$. -/
theorem clm_55_5 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {j : ZMod 5} (hpos : ∀ x : ZMod 5, 0 < stdProj f (vec2 x j)) :
    ∑ x : ZMod 5, stdProj f (vec2 x j) < 5.5 := by
  have hj : j ≠ 0 := fun h0 ↦ by have hp := hpos 0; rw [h0, stdProj_row0_zero hf] at hp; linarith
  by_contra hge; push Not at hge
  have hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x j) :=
    lt_of_le_of_ne hge (Ne.symm (row_sum_ne_five_point_five hf.isFishy_stdProj j))
  let f₁ := f ∘ rowEquiv 1 0 j 1 0 (Or.inl rfl) hj (Or.inl rfl)
  have hf₁ := hf.comp_rowEquiv 1 0 j 1 0 (Or.inl rfl) hj (Or.inl rfl)
  have hpos₁ : ∀ x : ZMod 5, 0 < stdProj f₁ (vec2 x 1) := fun x ↦ by
    dsimp only [f₁]; rw [stdProj_comp_rowEquiv]; simpa using hpos x
  have hgt₁ : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 1) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_one]; exact hgt
  have hex_x₀ : ∃ x₀ : ZMod 5, 2.2 < stdProj f₁ (vec2 x₀ 1) + stdProj f₁ (vec2 (x₀ + 1) 1) := by
    by_contra hall; push Not at hall; have hs := hgt₁; rw [sum_zmod5_eq] at hs
    have a1 := hall (-2); have a2 := hall (-1); have a3 := hall 0; have a4 := hall 1
    have a5 := hall 2; rw [show (-2 : ZMod 5) + 1 = -1 by decide] at a1
    rw [show (-1 : ZMod 5) + 1 = 0 by decide] at a2; rw [zero_add] at a3
    rw [show (1 : ZMod 5) + 1 = 2 by decide] at a4; rw [show (2 : ZMod 5) + 1 = -2 by decide] at a5
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_x₀
  let f₂ := f₁ ∘ rowEquiv 1 x₀ 1 1 0 (Or.inl rfl) (by decide) (Or.inl rfl)
  have hf₂ := hf₁.comp_rowEquiv 1 x₀ 1 1 0 (Or.inl rfl) (by decide) (Or.inl rfl)
  have hpos₂ : ∀ x : ZMod 5, 0 < stdProj f₂ (vec2 x 1) := fun x ↦ by
    dsimp only [f₂]; rw [stdProj_comp_rowEquiv]; simpa using hpos₁ (x + x₀)
  have hgt₂ : 5.5 < ∑ x : ZMod 5, stdProj f₂ (vec2 x 1) := by
    dsimp only [f₂]; rw [row_sum_comp_rowEquiv, one_mul]; exact hgt₁
  have hsum₂ : 2.2 < stdProj f₂ (vec2 0 1) + stdProj f₂ (vec2 1 1) := by
    have p0 := stdProj_comp_rowEquiv f₁ 1 x₀ 1 1 0 (Or.inl rfl) (by decide) (Or.inl rfl) 0 1
    have p1 := stdProj_comp_rowEquiv f₁ 1 x₀ 1 1 0 (Or.inl rfl) (by decide) (Or.inl rfl) 1 1
    dsimp only [f₂]; rw [p0, p1, show (1 : ZMod 5) * 0 + x₀ * 1 = x₀ by ring,
      show (1 : ZMod 5) * 1 + x₀ * 1 = x₀ + 1 by ring, one_mul]; exact hx₀
  obtain ⟨a, ⟨hI0, hI1⟩ | ⟨hI0, hI1⟩⟩ :=
    clm_2001 hf₂ (hpos₂ 0) (by rw [zero_add]; exact hpos₂ 1) (by rw [zero_add]; exact hsum₂)
  · rw [zero_add] at hI1
    have hf₃ := hf₂.comp_rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)
    have hsp := stdProj_comp_zEquiv f₂ 1 a (Or.inl rfl)
    exact clm_55_5_normalized hf₃ (fun x ↦ by rw [hsp]; exact hpos₂ x) (by rw [hsp]; exact hgt₂)
      (by rw [hsp]; exact hsum₂) (fiber_zshift_singleton f₂ 0 a hI0) (fiber_zshift_pair f₂ 1 a hI1)
  · rw [zero_add] at hI1
    have hf₃ := hf₂.comp_rowEquiv (-1) 1 1 1 a (Or.inr rfl) (by decide) (Or.inl rfl)
    exact clm_55_5_normalized hf₃ (fun x ↦ by rw [stdProj_comp_xRefl]; exact hpos₂ (-x + 1))
      (by rw [row_sum_comp_rowEquiv, one_mul]; exact hgt₂)
      (by rw [stdProj_comp_xRefl, stdProj_comp_xRefl, neg_zero, zero_add, neg_add_cancel]; linarith)
      (fiber_rowEquiv_eq f₂ (-1) 1 1 a (Or.inr rfl) (Or.inl rfl) 0 {a} {0}
        (by rwa [mul_zero, zero_add]) (zshift_single_iff a))
      (fiber_rowEquiv_eq f₂ (-1) 1 1 a (Or.inr rfl) (Or.inl rfl) 1 {a - 2, a + 2} {-2, 2}
        (by rwa [mul_one, neg_add_cancel]) (zshift_pair_iff a))

/-- Every horizontal row $R_j$ has projection sum $\sum_{x \in \mathbb{F}_5} g(x, j) \le 6$. -/
theorem row_sum_le_six {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (j : ZMod 5) : ∑ x : ZMod 5, stdProj f (vec2 x j) ≤ 6 := by
  by_cases hall : ∀ x : ZMod 5, 0 < stdProj f (vec2 x j)
  · linarith [clm_55_5 hf hall]
  · push Not at hall; obtain ⟨x₀, hx₀⟩ := hall
    have hz : stdProj f (vec2 x₀ j) = 0 := le_antisymm hx₀ (hf.isFishy_stdProj.nonneg _)
    rw [sum_zmod5_shift (fun x ↦ stdProj f (vec2 x j)) x₀, hz]
    have h1 := stdProj_adj_le_three_all hf (1 + x₀) j
    rw [show (1 : ZMod 5) + x₀ + 1 = 2 + x₀ by ring] at h1
    have h2 := stdProj_adj_le_three_all hf ((-2) + x₀) j
    rw [show (-2 : ZMod 5) + x₀ + 1 = (-1) + x₀ by ring] at h2
    linarith

/-- If $j \ne 0$ and row $R_j$ meets $\mathrm{supp}(\mathrm{stdProj}\,f)$ in exactly $2$ boxes,
then $\sum_{x \in \mathbb{F}_5} g(x, j) < 5.5$. -/
theorem clm_55_2 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) {j : ZMod 5}
    (hj : j ≠ 0)
    (hcard : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x j)).card = 2) :
    ∑ x : ZMod 5, stdProj f (vec2 x j) < 5.5 :=
  fishy_row_sum_lt_of_card_two hf.isFishy_stdProj ((isNormalizedAcceptable_iff f).mp hf).2.1
    hf.stdProj_le_three (row_sum_le_six hf) hf.stdProj_one_zero_gt
    hf.stdProj_neg_one_zero_gt hj hcard

end Claim55_5AndRowSix

section Claim55_4

private def isS0 (x z : ZMod 5) : Prop := (x = -1 ∨ x = 1) ∧ (z = -1 ∨ z = 0 ∨ z = 1)
private def isS1 (x z : ZMod 5) : Prop :=
  ((x = -2 ∨ x = 0) ∧ z = 0) ∨ ((x = -1 ∨ x = 1) ∧ (z = -2 ∨ z = 2))
private def isSm1 (x z : ZMod 5) : Prop :=
  (x = 0 ∧ z = 0) ∨ ((x = -1 ∨ x = 1) ∧ (z = -2 ∨ z = 2))
private def isRemR2 (x z : ZMod 5) : Prop :=
  (x = -1 ∧ z = 0) ∨ (x = -2 ∧ z = 2) ∨ (x = -1 ∧ z = 1) ∨
  (x = -2 ∧ z = -2) ∨ (x = -1 ∧ z = -1) ∨ (x = 0 ∧ z = 2) ∨
  (x = 1 ∧ z = 1) ∨ (x = 0 ∧ z = -2) ∨ (x = 1 ∧ z = -1)
private def isRemRm2 (x z : ZMod 5) : Prop :=
  (x = -1 ∧ z = 0) ∨ (x = 1 ∧ z = 0) ∨
  (x = -1 ∧ z = 1) ∨ (x = 0 ∧ z = 2) ∨ (x = -1 ∧ z = -1) ∨ (x = 0 ∧ z = -2) ∨
  (x = 1 ∧ z = 1) ∨ (x = 2 ∧ z = 2) ∨ (x = 1 ∧ z = -1) ∨ (x = 2 ∧ z = -2)
private instance instDecS0 (x z : ZMod 5) : Decidable (isS0 x z) := by unfold isS0; infer_instance
private instance instDecS1 (x z : ZMod 5) : Decidable (isS1 x z) := by unfold isS1; infer_instance
private instance instDecSm1 (x z : ZMod 5) : Decidable (isSm1 x z) := by
  unfold isSm1; infer_instance
private instance instDecR2 (x z : ZMod 5) : Decidable (isRemR2 x z) := by
  unfold isRemR2; infer_instance
private instance instDecRm2 (x z : ZMod 5) : Decidable (isRemRm2 x z) := by
  unfold isRemRm2; infer_instance
private lemma r2_cross_table : ∀ x z : ZMod 5, isRemR2 x z ∨
    isS1 (x - (-2)) (z - 0) ∨ isS1 (x - (-1)) (z - (-2)) ∨ isS1 (x - (-1)) (z - 2) ∨
    isS1 (x - 0) (z - 0) ∨ isS1 (x - 1) (z - (-2)) ∨ isS1 (x - 1) (z - 2) := by decide
private lemma rm1_cross_table : ∀ x z : ZMod 5, isSm1 x z ∨ (x = 2 ∧ z = 0) ∨
    isS1 ((-1) - x) ((-1) - z) ∨ isS1 ((-1) - x) (0 - z) ∨ isS1 ((-1) - x) (1 - z) ∨
    isS1 (1 - x) ((-1) - z) ∨ isS1 (1 - x) (0 - z) ∨ isS1 (1 - x) (1 - z) := by decide
private lemma rm2_cross_table : ∀ x z : ZMod 5, isRemRm2 x z ∨
    isSm1 (x - 0) (z - 0) ∨ isSm1 (x - (-1)) (z - (-2)) ∨ isSm1 (x - (-1)) (z - 2) ∨
    isSm1 (x - 1) (z - (-2)) ∨ isSm1 (x - 1) (z - 2) ∨
    isS1 ((-1) - x) ((-2) - z) ∨ isS1 (1 - x) ((-2) - z) ∨ isS1 (1 - x) (2 - z) := by decide

private lemma caseA_contradiction {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hS1_gt : ∀ x z : ZMod 5, isS1 x z → 0.5 < f (vec3 x 1 z))
    (z1 : ∀ x z : ZMod 5, ¬ isS1 x z → f (vec3 x 1 z) = 0) : False := by
  obtain ⟨_, _, _, hI10, hIm10⟩ := (isNormalizedAcceptable_iff f).mp hf
  have hS0_gt : ∀ x z : ZMod 5, isS0 x z → 0.5 < f (vec3 x 0 z) := fun x z ⟨hx, hz⟩ ↦
    hf.row0_apply_gt_half x z hx (by simp only [mem_insert, mem_singleton]; exact hz)
  have z0 : ∀ x z : ZMod 5, ¬ isS0 x z → f (vec3 x 0 z) = 0 := by
    intro x z hnot; rcases zmod5_five_cases x with rfl | rfl | rfl | rfl | rfl
    exacts [hf.apply_eq_zero_of_stdProj_eq_zero (stdProj_row0_neg_two hf) z,
      apply_eq_zero_of_not_mem_fiber (by
        rw [hIm10]; simp only [mem_insert, mem_singleton]; exact fun h ↦ hnot ⟨Or.inl rfl, h⟩),
      hf.apply_eq_zero_of_stdProj_eq_zero (stdProj_row0_zero hf) z,
      apply_eq_zero_of_not_mem_fiber (by
        rw [hI10]; simp only [mem_insert, mem_singleton]; exact fun h ↦ hnot ⟨Or.inr rfl, h⟩),
      hf.apply_eq_zero_of_stdProj_eq_zero (stdProj_row0_two hf) z]
  have z2 : ∀ x z : ZMod 5, ¬ isRemR2 x z → f (vec3 x 2 z) = 0 := by
    intro x z hnot
    have hadd : ∀ x₁ z₁ : ZMod 5, isS1 x₁ z₁ → isS1 (x - x₁) (z - z₁) → f (vec3 x 2 z) = 0 :=
      fun x₁ z₁ h1 h2 ↦ (vec3_ext (by simp) (by simp; ring) (by simp) :
        vec3 x₁ 1 z₁ + vec3 (x - x₁) 1 (z - z₁) = vec3 x 2 z) ▸
        hf.add_eq_zero_of_gt_one (by linarith [hS1_gt _ _ h1, hS1_gt _ _ h2])
    rcases r2_cross_table x z with h | h | h | h | h | h | h
    exacts [absurd h hnot, hadd (-2) 0 (by decide) h, hadd (-1) (-2) (by decide) h,
      hadd (-1) 2 (by decide) h, hadd 0 0 (by decide) h, hadd 1 (-2) (by decide) h,
      hadd 1 2 (by decide) h]
  have zm1 : ∀ x z : ZMod 5, ¬ (isSm1 x z ∨ (x = 2 ∧ z = 0)) → f (vec3 x (-1) z) = 0 := by
    intro x z hnot
    have hsub : ∀ x₀ z₀ : ZMod 5, isS0 x₀ z₀ → isS1 (x₀ - x) (z₀ - z) →
        f (vec3 x (-1) z) = 0 := fun x₀ z₀ h0 h1 ↦
      (vec3_ext (by simp) (by simp) (by simp) :
        vec3 x₀ 0 z₀ - vec3 (x₀ - x) 1 (z₀ - z) = vec3 x (-1) z) ▸
        hf.sub_eq_zero_of_gt_one (by linarith [hS0_gt _ _ h0, hS1_gt _ _ h1])
    rcases rm1_cross_table x z with h | h | h | h | h | h | h | h
    exacts [absurd (Or.inl h) hnot, absurd (Or.inr h) hnot, hsub (-1) (-1) (by decide) h,
      hsub (-1) 0 (by decide) h, hsub (-1) 1 (by decide) h, hsub 1 (-1) (by decide) h,
      hsub 1 0 (by decide) h, hsub 1 1 (by decide) h]
  have hB_le : f (vec3 (-1) 2 0) + f (vec3 0 1 0) + f (vec3 1 0 0) + f (vec3 2 (-1) 0) ≤ 3 := by
    have h := four_collinear_sum_le_three hf (vec3 (-1) 2 0) (vec3 1 (-1) 0) (by simp)
    rw [vec3_add_smul, vec3_add_smul, vec3_add_smul] at h; exact h
  have hrow_2 : ∑ x : ZMod 5, stdProj f (vec2 x 2) ≤ f (vec3 (-1) 2 0) + 4 := by
    rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand, stdProj_vec2_expand,
      stdProj_vec2_expand, stdProj_vec2_expand, z2 (-2) (-1) (by decide), z2 (-2) 0 (by decide),
      z2 (-2) 1 (by decide), z2 (-1) (-2) (by decide), z2 (-1) 2 (by decide), z2 0 (-1) (by decide),
      z2 0 0 (by decide), z2 0 1 (by decide), z2 1 (-2) (by decide), z2 1 0 (by decide),
      z2 1 2 (by decide), z2 2 (-2) (by decide), z2 2 (-1) (by decide), z2 2 0 (by decide),
      z2 2 1 (by decide), z2 2 2 (by decide)]
    linarith [box_pair_le_one hf (-2) 2 2 (-1) 1 (by decide) (by decide),
      box_pair_le_one hf (-2) 2 (-2) (-1) (-1) (by decide) (by decide),
      box_pair_le_one hf 0 2 2 1 1 (by decide) (by decide),
      box_pair_le_one hf 0 2 (-2) 1 (-1) (by decide) (by decide)]
  have hrow_1 : ∑ x : ZMod 5, stdProj f (vec2 x 1) = f (vec3 0 1 0) + (f (vec3 (-2) 1 0) +
      f (vec3 (-1) 1 (-2)) + f (vec3 (-1) 1 2) + f (vec3 1 1 (-2)) + f (vec3 1 1 2)) := by
    rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand, stdProj_vec2_expand,
      stdProj_vec2_expand, stdProj_vec2_expand, z1 (-2) (-2) (by decide), z1 (-2) (-1) (by decide),
      z1 (-2) 1 (by decide), z1 (-2) 2 (by decide), z1 (-1) (-1) (by decide), z1 (-1) 0 (by decide),
      z1 (-1) 1 (by decide), z1 0 (-2) (by decide), z1 0 (-1) (by decide), z1 0 1 (by decide),
      z1 0 2 (by decide), z1 1 (-1) (by decide), z1 1 0 (by decide), z1 1 1 (by decide),
      z1 2 (-2) (by decide), z1 2 (-1) (by decide), z1 2 0 (by decide), z1 2 1 (by decide),
      z1 2 2 (by decide)]; ring
  have hrow_0 : ∑ x : ZMod 5, stdProj f (vec2 x 0) = f (vec3 1 0 0) + (f (vec3 (-1) 0 (-1)) +
      f (vec3 (-1) 0 0) + f (vec3 (-1) 0 1) + f (vec3 1 0 (-1)) + f (vec3 1 0 1)) := by
    rw [sum_zmod5_eq, stdProj_row0_neg_two hf, stdProj_row0_zero hf, stdProj_row0_two hf,
      stdProj_vec2_expand, stdProj_vec2_expand, z0 (-1) (-2) (by decide), z0 (-1) 2 (by decide),
      z0 1 (-2) (by decide), z0 1 2 (by decide)]; ring
  have hrow_m1 : ∑ x : ZMod 5, stdProj f (vec2 x (-1)) = f (vec3 2 (-1) 0) +
      (f (vec3 (-1) (-1) (-2)) + f (vec3 (-1) (-1) 2) + f (vec3 0 (-1) 0) +
        f (vec3 1 (-1) (-2)) + f (vec3 1 (-1) 2)) := by
    rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand, stdProj_vec2_expand,
      stdProj_vec2_expand, stdProj_vec2_expand, zm1 (-2) (-2) (by decide),
      zm1 (-2) (-1) (by decide), zm1 (-2) 0 (by decide), zm1 (-2) 1 (by decide),
      zm1 (-2) 2 (by decide), zm1 (-1) (-1) (by decide), zm1 (-1) 0 (by decide),
      zm1 (-1) 1 (by decide), zm1 0 (-2) (by decide), zm1 0 (-1) (by decide), zm1 0 1 (by decide),
      zm1 0 2 (by decide), zm1 1 (-1) (by decide), zm1 1 0 (by decide), zm1 1 1 (by decide),
      zm1 2 (-2) (by decide), zm1 2 (-1) (by decide), zm1 2 1 (by decide),
      zm1 2 2 (by decide)]; ring
  have hrow_m2_le := row_sum_le_six hf (-2)
  have htot : 28 ≤ ∑ j : ZMod 5, ∑ x : ZMod 5, stdProj f (vec2 x j) := by
    rw [← sum_univ_vec2_eq_rows, sum_stdProj_eq_sum]; exact hf.sum_univ_ge
  rw [sum_zmod5_eq] at htot
  have heqs : f (vec3 (-2) 1 0) = 1 ∧ f (vec3 (-1) 0 0) = 1 ∧ f (vec3 0 (-1) 0) = 1 ∧
      f (vec3 (-1) (-1) (-2)) = 1 ∧ f (vec3 (-1) (-1) 2) = 1 ∧ f (vec3 1 (-1) (-2)) = 1 ∧
      f (vec3 1 (-1) 2) = 1 ∧ ∑ x : ZMod 5, stdProj f (vec2 x (-2)) = 6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hf.le_one (vec3 (-2) 1 0),
      hf.le_one (vec3 (-1) 1 (-2)), hf.le_one (vec3 (-1) 1 2), hf.le_one (vec3 1 1 (-2)),
      hf.le_one (vec3 1 1 2), hf.le_one (vec3 (-1) 0 (-1)), hf.le_one (vec3 (-1) 0 0),
      hf.le_one (vec3 (-1) 0 1), hf.le_one (vec3 1 0 (-1)), hf.le_one (vec3 1 0 1),
      hf.le_one (vec3 (-1) (-1) (-2)), hf.le_one (vec3 (-1) (-1) 2),
      hf.le_one (vec3 0 (-1) 0), hf.le_one (vec3 1 (-1) (-2)), hf.le_one (vec3 1 (-1) 2)]
  obtain ⟨e_m210, e_m100, e_0m10, e_m1m1m2, e_m1m12, e_1m1m2, e_1m12, hrow_m2_eq⟩ := heqs
  have hSm1_gt : ∀ x z : ZMod 5, isSm1 x z → 0.5 < f (vec3 x (-1) z) := by
    rintro x z (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> linarith
  have zm2 : ∀ x z : ZMod 5, ¬ isRemRm2 x z → f (vec3 x (-2) z) = 0 := by
    intro x z hnot
    have hadd : ∀ x₁ z₁ : ZMod 5, isSm1 x₁ z₁ → isSm1 (x - x₁) (z - z₁) →
        f (vec3 x (-2) z) = 0 := fun x₁ z₁ h1 h2 ↦
      (vec3_ext (by simp) (by simp; ring) (by simp) :
        vec3 x₁ (-1) z₁ + vec3 (x - x₁) (-1) (z - z₁) = vec3 x (-2) z) ▸
        hf.add_eq_zero_of_gt_one (by linarith [hSm1_gt _ _ h1, hSm1_gt _ _ h2])
    have hsub : ∀ x₁ z₁ : ZMod 5, isSm1 x₁ z₁ → isS1 (x₁ - x) (z₁ - z) →
        f (vec3 x (-2) z) = 0 := fun x₁ z₁ h1 h2 ↦
      (vec3_ext (by simp) (by simp; ring) (by simp) :
        vec3 x₁ (-1) z₁ - vec3 (x₁ - x) 1 (z₁ - z) = vec3 x (-2) z) ▸
        hf.sub_eq_zero_of_gt_one (by linarith [hSm1_gt _ _ h1, hS1_gt _ _ h2])
    rcases rm2_cross_table x z with h | h | h | h | h | h | h | h | h
    exacts [absurd h hnot, hadd 0 0 (by decide) h, hadd (-1) (-2) (by decide) h,
      hadd (-1) 2 (by decide) h, hadd 1 (-2) (by decide) h, hadd 1 2 (by decide) h,
      hsub (-1) (-2) (by decide) h, hsub 1 (-2) (by decide) h, hsub 1 2 (by decide) h]
  have hrow_m2_ub : ∑ x : ZMod 5, stdProj f (vec2 x (-2)) ≤
      f (vec3 (-1) (-2) 0) + f (vec3 1 (-2) 0) + 4 := by
    rw [sum_zmod5_eq, stdProj_vec2_expand, stdProj_vec2_expand, stdProj_vec2_expand,
      stdProj_vec2_expand, stdProj_vec2_expand, zm2 (-2) (-2) (by decide),
      zm2 (-2) (-1) (by decide), zm2 (-2) 0 (by decide), zm2 (-2) 1 (by decide),
      zm2 (-2) 2 (by decide), zm2 (-1) (-2) (by decide), zm2 (-1) 2 (by decide),
      zm2 0 (-1) (by decide), zm2 0 0 (by decide), zm2 0 1 (by decide), zm2 1 (-2) (by decide),
      zm2 1 2 (by decide), zm2 2 (-1) (by decide), zm2 2 0 (by decide), zm2 2 1 (by decide)]
    linarith [box_pair_le_one hf (-1) (-2) 1 0 2 (by decide) (by decide),
      box_pair_le_one hf (-1) (-2) (-1) 0 (-2) (by decide) (by decide),
      box_pair_le_one hf 1 (-2) 1 2 2 (by decide) (by decide),
      box_pair_le_one hf 1 (-2) (-1) 2 (-2) (by decide) (by decide)]
  have e_1m20 : f (vec3 1 (-2) 0) = 1 := by
    linarith [hf.le_one (vec3 (-1) (-2) 0), hf.le_one (vec3 1 (-2) 0)]
  have hC := four_collinear_sum_le_three hf (vec3 (-2) 1 0) (vec3 1 (-1) 0) (by simp)
  rw [vec3_add_smul, vec3_add_smul, vec3_add_smul] at hC
  change f (vec3 (-2) 1 0) + f (vec3 (-1) 0 0) + f (vec3 0 (-1) 0) + f (vec3 1 (-2) 0) ≤ 3 at hC
  linarith
private lemma caseA_from_left_pair {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hg2 : stdProj f (vec2 2 1) = 0) (hpos : ∀ x : ZMod 5, x ≠ 2 → 0 < stdProj f (vec2 x 1))
    (hsum_left : 2.5 < stdProj f (vec2 (-2) 1) + stdProj f (vec2 (-1) 1))
    (hsum_right : 2.5 < stdProj f (vec2 0 1) + stdProj f (vec2 1 1))
    (hIm2 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {0})
    (hIm1 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 1 z) ≠ 0) = {-2, 2}) : False := by
  obtain ⟨hzm2, hzm1, hgm2, hgm1⟩ := single_pair_fibers hIm2 hIm1
  have hfm1_m2 : 0.5 < f (vec3 (-1) 1 (-2)) := by
    linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 (-1) 1 2)]
  have hfm1_2 : 0.5 < f (vec3 (-1) 1 2) := by
    linarith [hf.le_one (vec3 (-2) 1 0), hf.le_one (vec3 (-1) 1 (-2))]
  have hz0_non0 : ∀ z : ZMod 5, z ≠ 0 → f (vec3 0 1 z) = 0 := fun z hz ↦ by
    have h := adj_zero_non0_of_pm2 hf (-1) (by linarith) (by linarith) z hz
    rwa [show (-1 : ZMod 5) + 1 = 0 by decide] at h
  have hI0 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 0 1 z) ≠ 0) = {0} := by
    have hg0_pos := hpos 0 (by decide); rw [stdProj_vec2_expand, hz0_non0 (-2) (by decide),
      hz0_non0 (-1) (by decide), hz0_non0 1 (by decide), hz0_non0 2 (by decide)] at hg0_pos
    ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hne ↦ by by_contra hz; exact hne (hz0_non0 z hz), fun h ↦ by rw [h]; linarith⟩
  obtain ⟨b, ⟨h0b, h1b⟩ | ⟨h0b, h1b⟩⟩ := clm_2001 hf (hpos 0 (by decide))
    (by rw [zero_add]; exact hpos 1 (by decide)) (by rw [zero_add]; linarith)
  · rw [zero_add] at h1b
    have hb0 : b = 0 := Finset.singleton_injective (h0b.symm.trans hI0); subst hb0
    rw [zero_sub, zero_add] at h1b; obtain ⟨_, hz1, hg0, hg1⟩ := single_pair_fibers hI0 h1b
    have hfm2_0 : 0.5 < f (vec3 (-2) 1 0) := by
      linarith [hf.le_one (vec3 (-1) 1 (-2)), hf.le_one (vec3 (-1) 1 2)]
    have hf0_0 : 0.5 < f (vec3 0 1 0) := by
      linarith [hf.le_one (vec3 1 1 (-2)), hf.le_one (vec3 1 1 2)]
    have hf1_m2 : 0.5 < f (vec3 1 1 (-2)) := by
      linarith [hf.le_one (vec3 0 1 0), hf.le_one (vec3 1 1 2)]
    have hf1_2 : 0.5 < f (vec3 1 1 2) := by
      linarith [hf.le_one (vec3 0 1 0), hf.le_one (vec3 1 1 (-2))]
    have hS1_gt : ∀ x z : ZMod 5, isS1 x z → 0.5 < f (vec3 x 1 z) := by
      rintro x z (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> assumption
    have hR1_zero : ∀ x z : ZMod 5, ¬ isS1 x z → f (vec3 x 1 z) = 0 := by
      intro x z hnot; rcases zmod5_five_cases x with rfl | rfl | rfl | rfl | rfl
      exacts [hzm2 z fun h ↦ hnot (Or.inl ⟨Or.inl rfl, h⟩),
        hzm1 z (fun h ↦ hnot (Or.inr ⟨Or.inl rfl, Or.inl h⟩))
          (fun h ↦ hnot (Or.inr ⟨Or.inl rfl, Or.inr h⟩)),
        hz0_non0 z fun h ↦ hnot (Or.inl ⟨Or.inr rfl, h⟩),
        hz1 z (fun h ↦ hnot (Or.inr ⟨Or.inr rfl, Or.inl h⟩))
          (fun h ↦ hnot (Or.inr ⟨Or.inr rfl, Or.inr h⟩)),
        hf.apply_eq_zero_of_stdProj_eq_zero hg2 z]
    exact caseA_contradiction hf hS1_gt hR1_zero
  · have hc := congr_arg Finset.card (hI0.symm.trans h0b)
    have hne : b - 2 ≠ b + 2 := by
      rcases zmod5_five_cases b with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
private lemma drittemgl_contradiction {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hg2 : stdProj f (vec2 2 1) = 0) (hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1))
    (hIm2 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-2) 1 z) ≠ 0) = {-2, 2})
    (hIm1 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 1 z) ≠ 0) = {0})
    (hI0 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 0 1 z) ≠ 0) = {2})
    (hI1 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 1 z) ≠ 0) = {0, -1}) : False := by
  have hA := four_collinear_sum_le_three hf (vec3 (-2) 1 (-2)) (vec3 1 0 2) (by simp)
  rw [vec3_add_smul, vec3_add_smul, vec3_add_smul] at hA
  change f (vec3 (-2) 1 (-2)) + f (vec3 (-1) 1 0) + f (vec3 0 1 2) + f (vec3 1 1 (-1)) ≤ 3 at hA
  obtain ⟨_, _, hgm1, hgm2⟩ := single_pair_fibers hIm1 hIm2
  have hg0 : stdProj f (vec2 0 1) = f (vec3 0 1 2) := by
    rw [stdProj_eq_sum_fiber, hI0, sum_singleton]
  have hg1 : stdProj f (vec2 1 1) = f (vec3 1 1 0) + f (vec3 1 1 (-1)) := by
    rw [stdProj_eq_sum_fiber, hI1, sum_pair (by decide)]
  have hrow := hgt; rw [sum_zmod5_eq, hgm2, hgm1, hg0, hg1, hg2] at hrow
  linarith [hf.le_one (vec3 (-2) 1 2), hf.le_one (vec3 1 1 0)]

private lemma clm_55_4_row1_normalized {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (hg2 : stdProj f (vec2 2 1) = 0) (hpos : ∀ x : ZMod 5, x ≠ 2 → 0 < stdProj f (vec2 x 1))
    (hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x 1)) : False := by
  have hsum_left : 2.5 < stdProj f (vec2 (-2) 1) + stdProj f (vec2 (-1) 1) := by
    have hrow := hgt; have hr := stdProj_adj_le_three_all hf 0 1
    rw [sum_zmod5_eq, hg2] at hrow; rw [zero_add] at hr; linarith
  have hsum_right : 2.5 < stdProj f (vec2 0 1) + stdProj f (vec2 1 1) := by
    have hrow := hgt; have hl := stdProj_adj_le_three_all hf (-2) 1
    rw [sum_zmod5_eq, hg2] at hrow; rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hl; linarith
  obtain ⟨a, hpair⟩ := clm_2001 hf (hpos (-2) (by decide))
    (by rw [show (-2 : ZMod 5) + 1 = -1 by decide]; exact hpos (-1) (by decide))
    (by rw [show (-2 : ZMod 5) + 1 = -1 by decide]; linarith)
  rw [show (-2 : ZMod 5) + 1 = -1 by decide] at hpair
  let f₁ := f ∘ rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)
  have hf₁ := hf.comp_rowEquiv 1 0 1 1 a (Or.inl rfl) (by decide) (Or.inl rfl)
  have hsp₁ : stdProj f₁ = stdProj f := stdProj_comp_zEquiv f 1 a (Or.inl rfl)
  have hg2₁ : stdProj f₁ (vec2 2 1) = 0 := hsp₁ ▸ hg2
  have hpos₁ : ∀ x : ZMod 5, x ≠ 2 → 0 < stdProj f₁ (vec2 x 1) := fun x hx ↦ hsp₁ ▸ hpos x hx
  have hgt₁ : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 1) := hsp₁ ▸ hgt
  have hsl₁ : 2.5 < stdProj f₁ (vec2 (-2) 1) + stdProj f₁ (vec2 (-1) 1) := hsp₁ ▸ hsum_left
  have hsr₁ : 2.5 < stdProj f₁ (vec2 0 1) + stdProj f₁ (vec2 1 1) := hsp₁ ▸ hsum_right
  rcases hpair with ⟨hIm2, hIm1⟩ | ⟨hIm2, hIm1⟩
  · exact caseA_from_left_pair hf₁ hg2₁ hpos₁ hsl₁ hsr₁
      (fiber_zshift_singleton f (-2) a hIm2) (fiber_zshift_pair f (-1) a hIm1)
  · have hIm2₁ := fiber_zshift_pair f (-2) a hIm2
    have hIm1₁ := fiber_zshift_singleton f (-1) a hIm1
    obtain ⟨_, _, gm1, gm2⟩ := single_pair_fibers hIm1₁ hIm2₁
    have hfm1_0 : 0.5 < f₁ (vec3 (-1) 1 0) := by
      linarith [hf₁.le_one (vec3 (-2) 1 (-2)), hf₁.le_one (vec3 (-2) 1 2)]
    have hI0_sub : (Finset.univ.filter fun z : ZMod 5 ↦ f₁ (vec3 0 1 z) ≠ 0) ⊆ {-2, 2} := by
      intro z hz; have hne := (Finset.mem_filter.mp hz).2
      have k : ∀ η ∈ ({-1, 0, 1} : Finset (ZMod 5)), f₁ (vec3 0 1 η) = 0 := fun η hη ↦ by
        have h := clm_1958 hf₁ (by linarith : 0.2 ≤ f₁ (vec3 (-1) 1 0)) 1 η (by decide) hη
        rwa [show (-1 : ZMod 5) + 1 = 0 by decide, zero_add] at h
      rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl
      exacts [by simp, absurd (k (-1) (by decide)) hne, absurd (k 0 (by decide)) hne,
        absurd (k 1 (by decide)) hne, by simp]
    obtain ⟨b, ⟨hI0₁, hI1₁⟩ | ⟨hI0₁, hI1₁⟩⟩ := clm_2001 hf₁ (hpos₁ 0 (by decide))
      (by rw [zero_add]; exact hpos₁ 1 (by decide)) (by rw [zero_add]; linarith)
    · rw [zero_add] at hI1₁
      have hb_mem : b ∈ ({-2, 2} : Finset (ZMod 5)) := hI0_sub (by rw [hI0₁]; simp)
      simp only [mem_insert, mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl
      · have hf₂ := hf₁.comp_rowEquiv 1 0 1 (-1) 0 (Or.inl rfl) (by decide) (Or.inr rfl)
        have hsp₂ := stdProj_comp_zEquiv f₁ (-1) 0 (Or.inr rfl)
        exact drittemgl_contradiction hf₂ (hsp₂ ▸ hg2₁) (hsp₂ ▸ hgt₁)
          (fiber_zneg_eq f₁ (-2) {-2, 2} {-2, 2} hIm2₁ (by decide))
          (fiber_zneg_eq f₁ (-1) {0} {0} hIm1₁ (by decide))
          (fiber_zneg_eq f₁ 0 {-2} {2} hI0₁ (by decide))
          (fiber_zneg_eq f₁ 1 {(-2 : ZMod 5) - 2, -2 + 2} {0, -1} hI1₁ (by decide))
      · rw [show ({(2 : ZMod 5) - 2, 2 + 2} : Finset (ZMod 5)) = {0, -1} by decide] at hI1₁
        exact drittemgl_contradiction hf₁ hg2₁ hgt₁ hIm2₁ hIm1₁ hI0₁ hI1₁
    · rw [zero_add] at hI1₁
      have hm2_mem : b - 2 ∈ ({-2, 2} : Finset (ZMod 5)) := hI0_sub (by rw [hI0₁]; simp)
      have hp2_mem : b + 2 ∈ ({-2, 2} : Finset (ZMod 5)) := hI0_sub (by rw [hI0₁]; simp)
      simp only [mem_insert, mem_singleton] at hm2_mem hp2_mem
      have hb0 : b = 0 := zmod5_pair_subset_pm2_eq_zero b hm2_mem hp2_mem; subst hb0
      have hf₂ := hf₁.comp_rowEquiv (-1) (-1) 1 1 0 (Or.inr rfl) (by decide) (Or.inl rfl)
      exact caseA_from_left_pair hf₂
        (by rw [stdProj_comp_xRefl, show (-2 : ZMod 5) + -1 = 2 by decide]; exact hg2₁)
        (fun x hx ↦ by rw [stdProj_comp_xRefl]; exact hpos₁ (-x + -1) (by
          rcases zmod5_five_cases x with rfl | rfl | rfl | rfl | rfl <;>
            first | decide | exact absurd rfl hx))
        (by rw [stdProj_comp_xRefl, stdProj_comp_xRefl, show -(-2 : ZMod 5) + -1 = 1 by decide,
          show -(-1 : ZMod 5) + -1 = 0 by decide]; linarith)
        (by rw [stdProj_comp_xRefl, stdProj_comp_xRefl, neg_zero, zero_add,
          show -(1 : ZMod 5) + -1 = -2 by decide]; linarith)
        (fiber_rowEquiv_eq f₁ (-1) (-1) 1 0 (Or.inr rfl) (Or.inl rfl) (-2) {0} {0}
          (by rwa [show (-1 : ZMod 5) * (-2) + -1 = 1 by decide]) (zshift_single_iff 0))
        (fiber_rowEquiv_eq f₁ (-1) (-1) 1 0 (Or.inr rfl) (Or.inl rfl) (-1) {0 - 2, 0 + 2} {-2, 2}
          (by rwa [show (-1 : ZMod 5) * (-1) + -1 = 0 by decide]) (zshift_pair_iff 0))

/-- Every horizontal row $R_j$ meeting $\mathrm{supp}(\mathrm{stdProj}\,f)$ in exactly $4$ boxes
satisfies $\sum_{x \in \mathbb{F}_5} g(x, j) < 5.5$. -/
theorem clm_55_4 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) {j : ZMod 5}
    (hcard : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x j)).card = 4) :
    ∑ x : ZMod 5, stdProj f (vec2 x j) < 5.5 := by
  have hj : j ≠ 0 := fun h0 ↦ by
    subst h0
    have hsub : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x 0)) ⊆ {-1, 1} := by
      intro x hx; have hp := (Finset.mem_filter.mp hx).2
      rcases zmod5_five_cases x with rfl | rfl | rfl | rfl | rfl
      exacts [by rw [stdProj_row0_neg_two hf] at hp; linarith, by simp,
        by rw [stdProj_row0_zero hf] at hp; linarith, by simp,
        by rw [stdProj_row0_two hf] at hp; linarith]
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  by_contra hge; push Not at hge
  have hgt : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x j) :=
    lt_of_le_of_ne hge (Ne.symm (row_sum_ne_five_point_five hf.isFishy_stdProj j))
  let f₁ := f ∘ rowEquiv 1 0 j 1 0 (Or.inl rfl) hj (Or.inl rfl)
  have hf₁ := hf.comp_rowEquiv 1 0 j 1 0 (Or.inl rfl) hj (Or.inl rfl)
  have hcard₁ : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f₁ (vec2 x 1)).card = 4 := by
    dsimp only [f₁]; rw [row_card_comp_rowEquiv, mul_one]; exact hcard
  have hgt₁ : 5.5 < ∑ x : ZMod 5, stdProj f₁ (vec2 x 1) := by
    dsimp only [f₁]; rw [row_sum_comp_rowEquiv, mul_one]; exact hgt
  let S₁ := Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f₁ (vec2 x 1)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (Finset.univ \ S₁).card = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), hcard₁]; decide)
  have hgu : stdProj f₁ (vec2 u 1) = 0 := by
    have hm : u ∈ Finset.univ \ S₁ := by rw [hu]; simp
    simp only [S₁, mem_sdiff, mem_univ, true_and, mem_filter, not_lt] at hm
    exact le_antisymm hm (hf₁.isFishy_stdProj.nonneg _)
  have hpos_ne : ∀ x : ZMod 5, x ≠ u → 0 < stdProj f₁ (vec2 x 1) := fun x hne ↦ by
    by_contra hle; refine hne (Finset.mem_singleton.mp (hu ▸ ?_))
    simp only [S₁, mem_sdiff, mem_univ, true_and, mem_filter]; exact hle
  have hf₂ := hf₁.comp_rowEquiv 1 (u - 2) 1 1 0 (Or.inl rfl) (by decide) (Or.inl rfl)
  exact clm_55_4_row1_normalized hf₂
    (by rw [stdProj_comp_rowEquiv, show (1 : ZMod 5) * 2 + (u - 2) * 1 = u by ring, one_mul]
        exact hgu)
    (fun x hx ↦ by
      rw [stdProj_comp_rowEquiv, show (1 : ZMod 5) * x + (u - 2) * 1 = x + u - 2 by ring, one_mul]
      exact hpos_ne (x + u - 2) fun h ↦ hx (by linear_combination h))
    (by rw [row_sum_comp_rowEquiv, one_mul]; exact hgt₁)

end Claim55_4

section RichRows

private lemma sum_row_eq_filter_pos {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (y : ZMod 5) : ∑ x : ZMod 5, stdProj f (vec2 x y) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x y)),
        stdProj f (vec2 x y) := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
  simp only [mem_filter, mem_univ, true_and, not_lt] at hx
  exact le_antisymm hx (hf.isFishy_stdProj.nonneg _)

/-- If $g(x', y) > 2.5$, then both horizontal neighbors $(x' - 1, y)$ and $(x' + 1, y)$ vanish
under `stdProj f`. -/
theorem stdProj_neighbors_eq_zero_of_gt_five_halves {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {x' y : ZMod 5} (hgt : 2.5 < stdProj f (vec2 x' y)) :
    stdProj f (vec2 (x' - 1) y) = 0 ∧ stdProj f (vec2 (x' + 1) y) = 0 := by
  have h10 := hf.stdProj_one_zero_gt; refine ⟨?_, ?_⟩
  · by_contra hne; have hpos := lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _) (Ne.symm hne)
    have hsub : vec2 x' y - vec2 1 0 = vec2 (x' - 1) y := vec2_ext (by simp) (by simp)
    have hc := hf.isFishy_stdProj.sub_ceil_le (by linarith) (by linarith) (hsub ▸ hpos)
    rw [hsub] at hc; linarith [one_le_ceil_of_pos hpos]
  · by_contra hne; have hpos := lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _) (Ne.symm hne)
    have hadd : vec2 x' y + vec2 1 0 = vec2 (x' + 1) y := vec2_ext (by simp) (by simp)
    have hc := hf.isFishy_stdProj.add_ceil_le (by linarith) (by linarith) (hadd ▸ hpos)
    rw [hadd] at hc; linarith [one_le_ceil_of_pos hpos]

/-- Every rich row ($y \ne 0$ with $\sum_{x \in \mathbb{F}_5} g(x, y) > 5.5$) meets
$\mathrm{supp}(\mathrm{stdProj}\,f)$ in exactly $3$ boxes. -/
theorem rich_row_card_eq_three {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {y : ZMod 5} (hy : y ≠ 0) (hrich : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x y)) :
    (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x y)).card = 3 := by
  let S := Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x y)
  have hsum_S : ∑ x : ZMod 5, stdProj f (vec2 x y) = ∑ x ∈ S, stdProj f (vec2 x y) :=
    sum_row_eq_filter_pos hf y
  have hc_le : S.card ≤ 5 := (Finset.card_le_univ S).trans_eq (by decide)
  interval_cases hc : S.card
  · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at hsum_S; linarith
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    rw [ha, Finset.sum_singleton] at hsum_S; linarith [hf.stdProj_le_three (vec2 a y)]
  · linarith [clm_55_2 hf hy hc]
  · rfl
  · linarith [clm_55_4 hf hc]
  · have hS_univ : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [hc]; decide)
    have hall : ∀ x : ZMod 5, 0 < stdProj f (vec2 x y) := fun x ↦ by
      have hx : x ∈ S := by rw [hS_univ]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    linarith [clm_55_5 hf hall]

/-- Heavy-box centered characterization of rich rows ($y \ne 0$, $g(R_y) > 5.5$): there exists
$x' \in \mathbb{F}_5$ with $g(x', y) > 2.5$, $g(x' \pm 1, y) = 0$, and $g(x' \pm 2, y) > 0$. -/
theorem rich_row_exists_heavy {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {y : ZMod 5} (hy : y ≠ 0) (hrich : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x y)) :
    ∃ x' : ZMod 5, 2.5 < stdProj f (vec2 x' y) ∧
      stdProj f (vec2 (x' - 1) y) = 0 ∧ stdProj f (vec2 (x' + 1) y) = 0 ∧
      0 < stdProj f (vec2 (x' - 2) y) ∧ 0 < stdProj f (vec2 (x' + 2) y) := by
  let S := Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x y)
  have hc3 : S.card = 3 := rich_row_card_eq_three hf hy hrich
  have hex_adj : ∃ x ∈ S, x + 1 ∈ S := by
    by_contra hno; push Not at hno
    have hdisj : Disjoint S (S.image (· + 1)) := Finset.disjoint_left.mpr fun u hu himg ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp himg; exact hno v hv hu
    have hcard_u : (S ∪ S.image (· + 1)).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S (add_left_injective 1), hc3]
    have hle5 : (S ∪ S.image (· + 1)).card ≤ 5 := (Finset.card_le_univ _).trans_eq (by decide)
    omega
  obtain ⟨x, hxS, hx1S⟩ := hex_adj
  have hx_er : x ∈ S.erase (x + 1) := Finset.mem_erase.mpr
    ⟨fun h ↦ absurd (by linear_combination h : (0 : ZMod 5) = 1) (by decide), hxS⟩
  obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp (show ((S.erase (x + 1)).erase x).card = 1 by
    rw [Finset.card_erase_of_mem hx_er, Finset.card_erase_of_mem hx1S, hc3])
  have hsum_S : ∑ u : ZMod 5, stdProj f (vec2 u y) =
      stdProj f (vec2 (x + 1) y) + stdProj f (vec2 x y) + stdProj f (vec2 x' y) := by
    rw [sum_row_eq_filter_pos hf y,
      (Finset.add_sum_erase S (fun u ↦ stdProj f (vec2 u y)) hx1S).symm,
      (Finset.add_sum_erase (S.erase (x + 1)) (fun u ↦ stdProj f (vec2 u y)) hx_er).symm,
      hx', Finset.sum_singleton]; ring
  have hx'_gt : 2.5 < stdProj f (vec2 x' y) := by linarith [stdProj_adj_le_three_all hf x y]
  obtain ⟨hzm1, hzp1⟩ := stdProj_neighbors_eq_zero_of_gt_five_halves hf hx'_gt
  have hS_sub : S ⊆ {x', x' - 2, x' + 2} := fun u hu ↦ by
    have hp := (Finset.mem_filter.mp hu).2; simp only [mem_insert, mem_singleton]
    exact (zmod5_complement_neighbors x' u (fun h ↦ by rw [h, hzm1] at hp; linarith)).mp
      fun h ↦ by rw [h, hzp1] at hp; linarith
  have hS_eq : S = {x', x' - 2, x' + 2} := Finset.eq_of_subset_of_card_le hS_sub
    (by rw [hc3]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  have hm2_in : x' - 2 ∈ S := by rw [hS_eq]; simp
  have hp2_in : x' + 2 ∈ S := by rw [hS_eq]; simp
  exact ⟨x', hx'_gt, hzm1, hzp1, (Finset.mem_filter.mp hm2_in).2, (Finset.mem_filter.mp hp2_in).2⟩

/-- Adjacent-pair centered characterization of rich rows ($y \ne 0$, $g(R_y) > 5.5$): there exists
$x \in \mathbb{F}_5$ with $g(x, y) > 0$, $g(x + 1, y) > 0$, $g(x + 2, y) = 0$,
$g(x + 3, y) > 2.5$, and $g(x + 4, y) = 0$. -/
theorem rich_row_exists_adj {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {y : ZMod 5} (hy : y ≠ 0) (hrich : 5.5 < ∑ x : ZMod 5, stdProj f (vec2 x y)) :
    ∃ x : ZMod 5, 0 < stdProj f (vec2 x y) ∧ 0 < stdProj f (vec2 (x + 1) y) ∧
      stdProj f (vec2 (x + 2) y) = 0 ∧ 2.5 < stdProj f (vec2 (x + 3) y) ∧
      stdProj f (vec2 (x + 4) y) = 0 := by
  obtain ⟨x', hx', hzm1, hzp1, hm2, hp2⟩ := rich_row_exists_heavy hf hy hrich
  obtain ⟨s1, s2, s3, s4⟩ := zmod5_adj_shifts x'
  exact ⟨x' + 2, hp2, s1.symm ▸ hm2, s2.symm ▸ hzm1, s3.symm ▸ hx', s4.symm ▸ hzp1⟩

end RichRows
end Papers.arxiv_2604_02894
