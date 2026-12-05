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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Papers.arxiv_2604_02894.FishySmallMax
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-!
# Coordinate Normalization and Vertical-Fiber Claims for Acceptable Functions

This module formalizes the Section-4 coordinate normalization, row-preserving linear automorphisms,
vertical-fiber structural claims, adjacent horizontal bounds, and row-$0$ vanishing for acceptable
functions $f \colon \mathbb{F}_5^3 \to \mathbb{R}_{\ge 0}$ whose standard projection has support
not covered by three parallel lines and whose affine line sums are at most $3$, under standard Lean
axioms, following Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces
II"* (`arXiv:2604.02894`).

## Source correspondence and formalization notes

- `VL-configurations.tex` (lines 1802–1915): `\eqref{eq:IPstern}`, `\eqref{eq:nachbarnkleinerfall}`.
- `\label{prop:klein}` (line 1886) invokes `\label{lem:314}`, which requires
  `¬ CoveredByThreeParallelLines (Function.support (stdProj f))`.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

section Prelims

private lemma vec2_ext {P Q : Fin 2 → ZMod 5} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i; fin_cases i; exacts [h0, h1]
private lemma vec3_ext {u v : Fin 3 → ZMod 5} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i; exacts [h0, h1, h2]
private lemma filter_congr_eq {p q : ZMod 5 → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ z, p z ↔ q z) : Finset.univ.filter p = Finset.univ.filter q := by
  ext z; simp only [mem_filter, mem_univ, true_and, h z]
private lemma card_filter_congr {p q : ZMod 5 → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ z, p z ↔ q z) : (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  congr_arg Finset.card (filter_congr_eq h)
private lemma univ_zmod5_eq : (Finset.univ : Finset (ZMod 5)) =
    insert (-2) (insert (-1) (insert 0 (insert 1 {2}))) := by decide
private lemma sum_zmod5_eq (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g (-2) + g (-1) + g 0 + g 1 + g 2 := by
  rw [univ_zmod5_eq, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
private lemma zmod5_five_cases :
    ∀ w : ZMod 5, w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by decide
private lemma zmod5_sq_eq_one : ∀ ε : ZMod 5, (ε = 1 ∨ ε = -1) → ε * ε = 1 := by decide
private lemma zmod5_ne_zero_of_pm1 : ∀ ε : ZMod 5, (ε = 1 ∨ ε = -1) → ε ≠ 0 := by decide
private lemma zmod5_pm2_distinct : ∀ a : ZMod 5, a - 2 ≠ a + 2 := by decide
private lemma card_mid_three : ({-1, 0, 1} : Finset (ZMod 5)).card = 3 := by decide
private lemma zmod5_neg_mem_mid_iff :
    ∀ w : ZMod 5, (-w = -1 ∨ -w = 0 ∨ -w = 1) ↔ (w = -1 ∨ w = 0 ∨ w = 1) := by decide
private lemma zmod5_neg_mem_pm2_iff :
    ∀ w : ZMod 5, (-w = -2 ∨ -w = 2) ↔ (w = -2 ∨ w = 2) := by decide
private lemma zmod5_neg_mem_pm1 :
    ∀ δ : ZMod 5, δ ∈ ({-1, 1} : Finset (ZMod 5)) → -δ ∈ ({-1, 1} : Finset (ZMod 5)) := by decide
private lemma zmod5_neg_mem_mid3 :
    ∀ η : ZMod 5, η ∈ ({-1, 0, 1} : Finset (ZMod 5)) →
      -η ∈ ({-1, 0, 1} : Finset (ZMod 5)) := by decide
private lemma zmod5_complement_pair_shear :
    ∀ u₁ u₂ z : ZMod 5, u₁ ≠ u₂ →
      (((u₁ - u₂) * z + 3 * (u₁ + u₂) ≠ u₁ ∧ (u₁ - u₂) * z + 3 * (u₁ + u₂) ≠ u₂) ↔
        (z = -1 ∨ z = 0 ∨ z = 1)) := by decide
private lemma zmod5_not_mem_mid_three :
    ∀ a z : ZMod 5, z ≠ a - 1 → z ≠ a → z ≠ a + 1 → z = a - 2 ∨ z = a + 2 := by decide
private lemma zmod5_not_pm2_iff :
    ∀ w : ZMod 5, w ≠ -2 → w ≠ 2 → w = -1 ∨ w = 0 ∨ w = 1 := by decide
private lemma zmod5_delta_eps_eta_mem :
    ∀ δ ε η : ZMod 5, (δ = -1 ∨ δ = 1) → (ε = 1 ∨ ε = -1) → (η = -1 ∨ η = 0 ∨ η = 1) →
      (δ * ε * η = -1 ∨ δ * ε * η = 0 ∨ δ * ε * η = 1) ∧
      ((δ = ε ∧ δ * ε = 1) ∨ (δ = -ε ∧ δ * ε = -1)) := by decide
private lemma one_le_ceil_of_pos {r : ℝ} (hr : 0 < r) : (1 : ℝ) ≤ (Int.ceil r : ℝ) := by
  exact_mod_cast (Int.le_ceil_iff.mpr (by norm_num; linarith) : (1 : ℤ) ≤ Int.ceil r)
private lemma three_le_ceil_of_gt_two {r : ℝ} (hr : 2 < r) : (3 : ℝ) ≤ (Int.ceil r : ℝ) := by
  exact_mod_cast (Int.le_ceil_iff.mpr (by norm_num; linarith) : (3 : ℤ) ≤ Int.ceil r)

/-- Standard projection at `(x, y)` equals the sum over its nonzero vertical fiber. -/
theorem stdProj_eq_sum_fiber (f : (Fin 3 → ZMod 5) → ℝ) (x y : ZMod 5) :
    stdProj f (vec2 x y) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0), f (vec3 x y z) := by
  rw [stdProj_vec2]
  exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by simpa using hz).symm

private lemma stdProj_le_card_fiber_of_le_one {f : (Fin 3 → ZMod 5) → ℝ}
    (hle1 : ∀ v, f v ≤ 1) (x y : ZMod 5) :
    stdProj f (vec2 x y) ≤ ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0).card : ℝ) := by
  rw [stdProj_eq_sum_fiber]
  exact (Finset.sum_le_sum fun z _ ↦ hle1 (vec3 x y z)).trans (by simp [Finset.sum_const])

private lemma le_apply_of_mem_fiber_of_le_one {f : (Fin 3 → ZMod 5) → ℝ}
    (hle1 : ∀ v, f v ≤ 1) {x y z : ZMod 5}
    (hz : z ∈ Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0) :
    stdProj f (vec2 x y) -
      (((Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0).card : ℝ) - 1) ≤
      f (vec3 x y z) := by
  let S := Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0
  have hsplit : stdProj f (vec2 x y) = f (vec3 x y z) + ∑ w ∈ S.erase z, f (vec3 x y w) := by
    rw [stdProj_eq_sum_fiber]; exact (Finset.add_sum_erase S (fun w ↦ f (vec3 x y w)) hz).symm
  have herase_le : ∑ w ∈ S.erase z, f (vec3 x y w) ≤ ((S.erase z).card : ℝ) :=
    (Finset.sum_le_sum fun w _ ↦ hle1 (vec3 x y w)).trans (by simp [Finset.sum_const])
  have hcard_er : ((S.erase z).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.one_le_card.mpr ⟨z, hz⟩), Nat.cast_one]
  dsimp only [S] at hsplit herase_le hcard_er; linarith

private lemma fiber_nonempty_of_stdProj_pos {f : (Fin 3 → ZMod 5) → ℝ}
    {x y : ZMod 5} (hpos : 0 < stdProj f (vec2 x y)) :
    1 ≤ (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0).card := by
  refine Finset.one_le_card.mpr ?_; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum := stdProj_eq_sum_fiber f x y; rw [hemp, Finset.sum_empty] at hsum; linarith

private lemma stdProj_le_three_of_line_bound {f : (Fin 3 → ZMod 5) → ℝ}
    (hline : ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3)
    (Q : Fin 2 → ZMod 5) : stdProj f Q ≤ 3 := by
  have h := hline (verticalAffineLine Q) (isAffineLine_verticalAffineLine Q)
  rwa [show ((verticalAffineLine Q : Set (Fin 3 → ZMod 5))).toFinite.toFinset =
    (verticalLine Q).toFinite.toFinset by ext v; simp, sum_verticalLine_eq_stdProj] at h

private lemma line_sum_comp_linearEquiv {f : (Fin 3 → ZMod 5) → ℝ}
    (hline : ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3)
    (Φ : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5))
    {L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5)} (hL : IsAffineLine L) :
    ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, (f ∘ Φ) v ≤ 3 := by
  let L' := L.map Φ.toAffineMap
  have hfin : (L' : Set (Fin 3 → ZMod 5)).toFinite.toFinset =
      (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset.image Φ := by
    ext w; simp only [L', Set.Finite.mem_toFinset, AffineSubspace.coe_map, mem_image,
      Set.mem_image]; rfl
  have hsum : ∑ w ∈ (L' : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f w =
      ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, (f ∘ Φ) v := by
    rw [hfin, Finset.sum_image (fun _ _ _ _ h ↦ Φ.injective h)]; rfl
  exact hsum ▸ hline L' (hL.linearEquiv Φ)

private lemma not_covered_comp_proj {g : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support g))
    (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (g ∘ φ)) := fun h ↦ hcov <| by
  have himg : φ '' Function.support (g ∘ φ) = Function.support g := by
    ext P; simp only [Set.mem_image, Function.mem_support, Function.comp_apply]
    exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ,
      fun hP ↦ ⟨φ.symm P, by simpa using hP, φ.apply_symm_apply P⟩⟩
  exact himg ▸ h.linearEquiv φ

end Prelims

section PreNormalizationClaims

private lemma clm_1958_aux {f : (Fin 3 → ZMod 5) → ℝ} {ε : ZMod 5}
    (hε : ε = 1 ∨ ε = -1) (hf : IsAcceptableWith f (vec2 ε 0))
    (hIP : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 ε 0 z) ≠ 0) = {-1, 0, 1})
    {x y z δ η : ZMod 5} (hfxyz : 0.2 ≤ f (vec3 x y z))
    (hδ : δ = -1 ∨ δ = 1) (hη : η = -1 ∨ η = 0 ∨ η = 1) :
    f (vec3 (x + δ) y (z + η)) = 0 := by
  by_contra hne
  obtain ⟨hζ_mem, hδε⟩ := zmod5_delta_eps_eta_mem δ ε η hδ hε hη
  let ζ : ZMod 5 := δ * ε * η
  have hζ_in : ζ ∈ Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 ε 0 w) ≠ 0 := by
    rw [hIP]; simp only [ζ, mem_insert, mem_singleton]; exact hζ_mem
  have hcard3 : (Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 ε 0 w) ≠ 0).card = 3 := by
    rw [hIP]; exact card_mid_three
  have hf_lb := le_apply_of_mem_fiber_of_le_one hf.le_one hζ_in
  rw [hcard3, Nat.cast_ofNat] at hf_lb
  have hpstar_gt : 2.8 < stdProj f (vec2 ε 0) := hf.stdProj_pstar_gt
  rcases hδε with ⟨hδ_eq, h1⟩ | ⟨hδ_eq, hm1⟩
  · have hadd_eq : vec3 x y z + vec3 ε 0 ζ = vec3 (x + δ) y (z + η) :=
      vec3_ext (by simp [hδ_eq]) (by simp) (by simp [ζ, h1])
    linarith [hf.add_le_one (hadd_eq.symm ▸ Function.mem_support.mpr hne)]
  · have hsub_eq : vec3 x y z - vec3 ε 0 ζ = vec3 (x + δ) y (z + η) :=
      vec3_ext (by simp [hδ_eq, sub_eq_add_neg]) (by simp) (by simp [ζ, hm1, sub_eq_add_neg])
    linarith [hf.sub_le_one (hsub_eq.symm ▸ Function.mem_support.mpr hne)]

private lemma clm_2001_aux {f : (Fin 3 → ZMod 5) → ℝ} {ε : ZMod 5}
    (hε : ε = 1 ∨ ε = -1) (hf : IsAcceptableWith f (vec2 ε 0))
    (hIP : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 ε 0 z) ≠ 0) = {-1, 0, 1})
    {x y : ZMod 5} (hxy : 0 < stdProj f (vec2 x y)) (hx1y : 0 < stdProj f (vec2 (x + 1) y))
    (hsum : 2.2 < stdProj f (vec2 x y) + stdProj f (vec2 (x + 1) y)) :
    ∃ a : ZMod 5,
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0) = {a} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (x + 1) y z) ≠ 0) = {a - 2, a + 2}) ∨
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0) = {a - 2, a + 2} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (x + 1) y z) ≠ 0) = {a}) := by
  let I₀ := Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0
  let I₁ := Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (x + 1) y z) ≠ 0
  have hI_eq : ∀ u v : ZMod 5,
      (verticalLine (vec2 u v) ∩ Function.support f).ncard =
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 u v z) ≠ 0).card := fun u v ↦
    (ncard_verticalLine_inter_support_eq f (vec2 u v)).trans
      (card_filter_congr fun z ↦ by simp only [vec2_zero, vec2_one])
  have hcard_sum : I₀.card + I₁.card = 3 := by
    rcases hε with rfl | rfl
    · have hPQ : vec2 1 0 + vec2 x y = vec2 (x + 1) y := vec2_ext (by simp [add_comm]) (by simp)
      have h3 := hf.ncard_add_eq_three hxy (hPQ ▸ hx1y) (hPQ ▸ hsum)
      rwa [hPQ, hI_eq, hI_eq] at h3
    · have hPQ : vec2 (-1) 0 + vec2 (x + 1) y = vec2 x y := vec2_ext (by simp) (by simp)
      have h3 := hf.ncard_add_eq_three hx1y (hPQ ▸ hxy) (by rw [hPQ]; linarith)
      rw [hPQ, hI_eq, hI_eq] at h3; dsimp only [I₀, I₁]; omega
  have hc0 : 1 ≤ I₀.card := fiber_nonempty_of_stdProj_pos hxy
  have hc1 : 1 ≤ I₁.card := fiber_nonempty_of_stdProj_pos hx1y
  have hstep : ∀ x₀ x₁ δ : ZMod 5, (δ = -1 ∨ δ = 1) → x₀ + δ = x₁ →
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₀ y z) ≠ 0).card = 1 →
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₁ y z) ≠ 0).card = 2 →
      2.2 < stdProj f (vec2 x₀ y) + stdProj f (vec2 x₁ y) →
      ∃ a : ZMod 5, (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₀ y z) ≠ 0) = {a} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₁ y z) ≠ 0) = {a - 2, a + 2} := by
    intro x₀ x₁ δ hδ hx_eq hc_one hc_two hsum'
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc_one
    have hg1_le2 : stdProj f (vec2 x₁ y) ≤ 2 := by
      have h := stdProj_le_card_fiber_of_le_one hf.le_one x₁ y; rwa [hc_two, Nat.cast_ofNat] at h
    have hfa_ge : 0.2 ≤ f (vec3 x₀ y a) := by
      have hfa_eq : stdProj f (vec2 x₀ y) = f (vec3 x₀ y a) := by
        rw [stdProj_eq_sum_fiber, ha, Finset.sum_singleton]
      linarith
    have hz_m1 : f (vec3 x₁ y (a - 1)) = 0 := by
      have h := clm_1958_aux hε hf hIP hfa_ge hδ (Or.inl rfl); rwa [hx_eq, ← sub_eq_add_neg] at h
    have hz_0 : f (vec3 x₁ y a) = 0 := by
      have h := clm_1958_aux hε hf hIP hfa_ge hδ (Or.inr (Or.inl rfl)); rwa [hx_eq, add_zero] at h
    have hz_p1 : f (vec3 x₁ y (a + 1)) = 0 := by
      have h := clm_1958_aux hε hf hIP hfa_ge hδ (Or.inr (Or.inr rfl)); rwa [hx_eq] at h
    have hsub : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₁ y z) ≠ 0) ⊆ {a - 2, a + 2} :=
      fun z hz ↦ by
        have hne := (Finset.mem_filter.mp hz).2
        rcases zmod5_not_mem_mid_three a z (fun h ↦ hne (h ▸ hz_m1))
          (fun h ↦ hne (h ▸ hz_0)) (fun h ↦ hne (h ▸ hz_p1)) with rfl | rfl <;> simp
    exact ⟨a, ha, Finset.eq_of_subset_of_card_le hsub (by rw [hc_two]; exact Finset.card_le_two)⟩
  rcases (show (I₀.card = 1 ∧ I₁.card = 2) ∨ (I₀.card = 2 ∧ I₁.card = 1) by omega) with
    ⟨h01, h12⟩ | ⟨h02, h11⟩
  · obtain ⟨a, ha0, ha1⟩ := hstep x (x + 1) 1 (Or.inr rfl) rfl h01 h12 hsum
    exact ⟨a, Or.inl ⟨ha0, ha1⟩⟩
  · obtain ⟨a, ha1, ha0⟩ := hstep (x + 1) x (-1) (Or.inl rfl) (by ring) h11 h02 (by linarith)
    exact ⟨a, Or.inr ⟨ha0, ha1⟩⟩

private lemma clm_1420_neg_eps {f : (Fin 3 → ZMod 5) → ℝ} {ε : ZMod 5}
    (hε : ε = 1 ∨ ε = -1) (hf : IsAcceptableWith f (vec2 ε 0))
    (hcov : ¬ CoveredByThreeParallelLines (Function.support (stdProj f)))
    (hline : ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3)
    (hIP : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 ε 0 z) ≠ 0) = {-1, 0, 1}) :
    (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-ε) 0 z) ≠ 0) = {-1, 0, 1} := by
  obtain ⟨Q, hQ_supp, hPQ_supp, hsum_gt⟩ :=
    lem_314 hf.isFishy_stdProj hcov (stdProj_le_three_of_line_bound hline)
      hf.stdProj_pstar_gt hf.stdProj_neg_pstar_gt
  have hQ_eta : vec2 (Q 0) (Q 1) = Q := vec2_ext (by simp) (by simp)
  have hPQ_eta : vec2 (ε + Q 0) (Q 1) = vec2 ε 0 + Q := vec2_ext (by simp) (by simp)
  have hQ_pos : 0 < stdProj f (vec2 (Q 0) (Q 1)) :=
    hQ_eta.symm ▸ lt_of_le_of_ne (hf.isFishy_stdProj.nonneg Q)
      (Ne.symm (Function.mem_support.mp hQ_supp))
  have hPQ_pos : 0 < stdProj f (vec2 (ε + Q 0) (Q 1)) :=
    hPQ_eta.symm ▸ lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _)
      (Ne.symm (Function.mem_support.mp hPQ_supp))
  have hsum_xy : 2.2 < stdProj f (vec2 (Q 0) (Q 1)) + stdProj f (vec2 (ε + Q 0) (Q 1)) := by
    rwa [hQ_eta, hPQ_eta]
  have hpair_struct : ∃ a : ZMod 5,
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (Q 0) (Q 1) z) ≠ 0) = {a} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (ε + Q 0) (Q 1) z) ≠ 0) = {a - 2, a + 2}) ∨
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (Q 0) (Q 1) z) ≠ 0) = {a - 2, a + 2} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (ε + Q 0) (Q 1) z) ≠ 0) = {a}) := by
    rcases hε with rfl | rfl
    · rw [show (1 : ZMod 5) + Q 0 = Q 0 + 1 by ring] at hPQ_pos hsum_xy ⊢
      exact clm_2001_aux (Or.inl rfl) hf hIP hQ_pos hPQ_pos hsum_xy
    · have hadd1 : (-1 : ZMod 5) + Q 0 + 1 = Q 0 := by ring
      obtain ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := clm_2001_aux (Or.inr rfl) hf hIP hPQ_pos
        (by rw [hadd1]; exact hQ_pos) (by rw [hadd1]; linarith)
      · rw [hadd1] at h2; exact ⟨a, Or.inr ⟨h2, h1⟩⟩
      · rw [hadd1] at h2; exact ⟨a, Or.inl ⟨h2, h1⟩⟩
  obtain ⟨a, hcase⟩ := hpair_struct
  have hpair_gt : ∀ x₁ x₂ t : ZMod 5, t = -2 ∨ t = 2 →
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₁ (Q 1) z) ≠ 0) = {a} →
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₂ (Q 1) z) ≠ 0) = {a - 2, a + 2} →
      2.2 < stdProj f (vec2 x₁ (Q 1)) + stdProj f (vec2 x₂ (Q 1)) →
      1.2 < f (vec3 x₁ (Q 1) a) + f (vec3 x₂ (Q 1) (a + t)) := by
    intro x₁ x₂ t ht hI₁ hI₂ hgt
    have hfa : stdProj f (vec2 x₁ (Q 1)) = f (vec3 x₁ (Q 1) a) := by
      rw [stdProj_eq_sum_fiber, hI₁, Finset.sum_singleton]
    have hmem : a + t ∈ Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₂ (Q 1) z) ≠ 0 := by
      rw [hI₂]; rcases ht with rfl | rfl <;> [rw [← sub_eq_add_neg]; skip] <;> simp
    have hc2 : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x₂ (Q 1) z) ≠ 0).card = 2 := by
      rw [hI₂]; exact Finset.card_pair (zmod5_pm2_distinct a)
    have hfb := le_apply_of_mem_fiber_of_le_one hf.le_one hmem
    rw [hc2, Nat.cast_ofNat] at hfb; linarith
  have hnot_pm2 : ∀ s : ZMod 5, s = -2 ∨ s = 2 → f (vec3 (-ε) 0 s) = 0 := fun s hs ↦ by
    by_contra hne
    rcases hcase with ⟨hIQ, hIQ'⟩ | ⟨hIQ, hIQ'⟩
    · have hns : -s = -2 ∨ -s = 2 := (zmod5_neg_mem_pm2_iff s).mpr hs
      have hgt := hpair_gt (Q 0) (ε + Q 0) (-s) hns hIQ hIQ' hsum_xy
      have hd : vec3 (Q 0) (Q 1) a - vec3 (ε + Q 0) (Q 1) (a + -s) = vec3 (-ε) 0 s :=
        vec3_ext (by simp) (by simp) (by simp)
      linarith [hf.sub_le_one (hd.symm ▸ Function.mem_support.mpr hne)]
    · have hgt := hpair_gt (ε + Q 0) (Q 0) s hs hIQ' hIQ (by linarith)
      have hd : vec3 (Q 0) (Q 1) (a + s) - vec3 (ε + Q 0) (Q 1) a = vec3 (-ε) 0 s :=
        vec3_ext (by simp) (by simp) (by simp)
      linarith [hf.sub_le_one (hd.symm ▸ Function.mem_support.mpr hne)]
  let Ineg := Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-ε) 0 z) ≠ 0
  have hsub : Ineg ⊆ {-1, 0, 1} := fun z hz ↦ by
    have hne := (Finset.mem_filter.mp hz).2
    rcases zmod5_not_pm2_iff z (fun h ↦ hne (h ▸ hnot_pm2 (-2) (Or.inl rfl)))
      (fun h ↦ hne (h ▸ hnot_pm2 2 (Or.inr rfl))) with rfl | rfl | rfl <;> simp
  have hneg_eq : -vec2 ε 0 = vec2 (-ε) 0 := vec2_ext (by simp) (by simp)
  have hcard_ge : 2.5 < (Ineg.card : ℝ) :=
    lt_of_lt_of_le (hneg_eq ▸ hf.stdProj_neg_pstar_gt)
      (stdProj_le_card_fiber_of_le_one hf.le_one (-ε) 0)
  have hcard3 : 3 ≤ Ineg.card := by
    by_contra hlt
    linarith [show (Ineg.card : ℝ) ≤ 2 by exact_mod_cast (show Ineg.card ≤ 2 by omega)]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_mid_three]; omega)

end PreNormalizationClaims

section NormalizedAcceptable

/-- Normalized coordinate-and-fiber predicate for an acceptable function $f \colon \mathbb{F}_5^3
\to \mathbb{R}$: $f$ is acceptable with $P_\star \in \{(1, 0), (-1, 0)\}$,
$\mathrm{supp}(\mathrm{stdProj}\,f)$ is not covered by three parallel lines, every affine line in
$\mathbb{F}_5^3$ has sum at most $3$, and $I_{1, 0} = I_{-1, 0} = \{-1, 0, 1\}$. -/
def IsNormalizedAcceptable (f : (Fin 3 → ZMod 5) → ℝ) : Prop :=
  (∃ Pstar : Fin 2 → ZMod 5,
    (Pstar = vec2 1 0 ∨ Pstar = vec2 (-1) 0) ∧ IsAcceptableWith f Pstar) ∧
  ¬ CoveredByThreeParallelLines (Function.support (stdProj f)) ∧
  (∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
    IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3) ∧
  (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 0 z) ≠ 0) = {-1, 0, 1} ∧
  (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 0 z) ≠ 0) = {-1, 0, 1}

/-- Unfolding equivalence for `IsNormalizedAcceptable`. -/
@[simp]
theorem isNormalizedAcceptable_iff (f : (Fin 3 → ZMod 5) → ℝ) :
    IsNormalizedAcceptable f ↔
      (∃ Pstar : Fin 2 → ZMod 5,
        (Pstar = vec2 1 0 ∨ Pstar = vec2 (-1) 0) ∧ IsAcceptableWith f Pstar) ∧
      ¬ CoveredByThreeParallelLines (Function.support (stdProj f)) ∧
      (∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
        IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3) ∧
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 0 z) ≠ 0) = {-1, 0, 1} ∧
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 0 z) ≠ 0) = {-1, 0, 1} := by rfl

/-- Nonnegativity of $f(v)$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.nonneg {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (v : Fin 3 → ZMod 5) : 0 ≤ f v := hf.1.choose_spec.2.nonneg v
/-- Pointwise upper bound $f(v) \le 1$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.le_one {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (v : Fin 3 → ZMod 5) : f v ≤ 1 := hf.1.choose_spec.2.le_one v
/-- Fishiness of `stdProj f` for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.isFishy_stdProj {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) : IsFishy (stdProj f) := hf.1.choose_spec.2.isFishy_stdProj
/-- Total sum $\sum_{v \in \mathbb{F}_5^3} f(v) \ge 28$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.sum_univ_ge {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) : 28 ≤ ∑ v : Fin 3 → ZMod 5, f v := by
  rw [← sum_stdProj_eq_sum]; exact hf.isFishy_stdProj.sum_univ_ge
/-- If $1 < f(u) + f(v)$, then $f(u + v) = 0$. -/
theorem IsNormalizedAcceptable.add_eq_zero_of_gt_one {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {u v : Fin 3 → ZMod 5} (hgt : 1 < f u + f v) :
    f (u + v) = 0 := by
  by_contra hne; linarith [hf.1.choose_spec.2.add_le_one (Function.mem_support.mpr hne)]
/-- If $1 < f(u) + f(v)$, then $f(u - v) = 0$. -/
theorem IsNormalizedAcceptable.sub_eq_zero_of_gt_one {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {u v : Fin 3 → ZMod 5} (hgt : 1 < f u + f v) :
    f (u - v) = 0 := by
  by_contra hne; linarith [hf.1.choose_spec.2.sub_le_one (Function.mem_support.mpr hne)]
/-- Uniform upper bound `stdProj f Q ≤ 3`. -/
theorem IsNormalizedAcceptable.stdProj_le_three {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (Q : Fin 2 → ZMod 5) : stdProj f Q ≤ 3 :=
  stdProj_le_three_of_line_bound hf.2.2.1 Q

/-- Lower bound $2.5 < g(1, 0)$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.stdProj_one_zero_gt {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) : 2.5 < stdProj f (vec2 1 0) := by
  obtain ⟨Pstar, rfl | rfl, hacc⟩ := hf.1
  · linarith [hacc.stdProj_pstar_gt]
  · exact (vec2_ext (by simp) (by simp) : -vec2 (-1 : ZMod 5) 0 = vec2 1 0) ▸
      hacc.stdProj_neg_pstar_gt
/-- Lower bound $2.5 < g(-1, 0)$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.stdProj_neg_one_zero_gt {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) : 2.5 < stdProj f (vec2 (-1) 0) := by
  obtain ⟨Pstar, rfl | rfl, hacc⟩ := hf.1
  · exact (vec2_ext (by simp) (by simp) : -vec2 (1 : ZMod 5) 0 = vec2 (-1) 0) ▸
      hacc.stdProj_neg_pstar_gt
  · linarith [hacc.stdProj_pstar_gt]
/-- Upper bound $g(x, y) \le |I_{x, y}|$ for a normalized acceptable function. -/
theorem IsNormalizedAcceptable.stdProj_le_card_fiber {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (x y : ZMod 5) :
    stdProj f (vec2 x y) ≤ ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0).card : ℝ) :=
  stdProj_le_card_fiber_of_le_one hf.le_one x y
/-- Lower bound $g(x, y) - (|I_{x, y}| - 1) \le f(x, y, z)$ for $z \in I_{x, y}$. -/
theorem IsNormalizedAcceptable.le_apply_of_mem_fiber {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {x y z : ZMod 5}
    (hz : z ∈ Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0) :
    stdProj f (vec2 x y) -
      (((Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 x y w) ≠ 0).card : ℝ) - 1) ≤
      f (vec3 x y z) := le_apply_of_mem_fiber_of_le_one hf.le_one hz

/-- Any finite subset $S \subseteq p + \langle w \rangle$ ($w \ne 0$) of a parametric affine line
in $\mathbb{F}_5^3$ satisfies $\sum_{v \in S} f(v) \le 3$. -/
theorem IsNormalizedAcceptable.subset_span_line_sum_le_three {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (p w : Fin 3 → ZMod 5) (hw : w ≠ 0)
    {S : Finset (Fin 3 → ZMod 5)} (hS : ∀ v ∈ S, ∃ t : ZMod 5, v = p + t • w) :
    ∑ v ∈ S, f v ≤ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let L := AffineSubspace.mk' p (Submodule.span (ZMod 5) {w})
  have hL : IsAffineLine L := ⟨⟨p, AffineSubspace.self_mem_mk' p _⟩, by
    rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hw⟩
  have hsub : S ⊆ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset := fun v hv ↦ by
    obtain ⟨t, rfl⟩ := hS v hv
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, AffineSubspace.mem_mk']
    simpa [vsub_eq_sub] using Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hf.nonneg v).trans (hf.2.2.1 L hL)

private noncomputable def linearEquivOfKer {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [Fintype V] (f : V →ₗ[ZMod 5] V) (hker : ∀ v, f v = 0 → v = 0) : V ≃ₗ[ZMod 5] V :=
  LinearEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun u v h ↦ sub_eq_zero.mp (hker (u - v) (by rw [map_sub, h, sub_self])), rfl⟩)

private noncomputable def planarMatEquiv (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  linearEquivOfKer
    { toFun := fun P ↦ vec2 (a * P 0 + b * P 1) (c * P 0 + d * P 1)
      map_add' := fun P Q ↦ vec2_ext (by simp; ring) (by simp; ring)
      map_smul' := fun r P ↦ vec2_ext (by simp; ring) (by simp; ring) }
    fun P hP ↦ by
      have h0 : a * P 0 + b * P 1 = 0 := by simpa using congr_fun hP 0
      have h1 : c * P 0 + d * P 1 = 0 := by simpa using congr_fun hP 1
      have hd0 : (a * d - b * c) * P 0 = 0 := by linear_combination d * h0 - b * h1
      have hd1 : (a * d - b * c) * P 1 = 0 := by linear_combination -c * h0 + a * h1
      exact vec2_ext ((mul_eq_zero.mp hd0).resolve_left hdet)
        ((mul_eq_zero.mp hd1).resolve_left hdet)

private noncomputable def fiberEquiv (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (cz bx : ZMod 5) (hcz : cz ≠ 0) : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  linearEquivOfKer
    { toFun := fun v ↦ vec3 (φ (projXY v) 0) (φ (projXY v) 1) (cz * v 2 + bx * v 0)
      map_add' := fun u v ↦ vec3_ext (by simp [map_add]) (by simp [map_add]) (by simp; ring)
      map_smul' := fun r v ↦ vec3_ext (by simp [map_smul]) (by simp [map_smul]) (by simp; ring) }
    fun v hv ↦ by
      have hp : φ (projXY v) = 0 := vec2_ext (by simpa using congr_fun hv 0)
        (by simpa using congr_fun hv 1)
      have hxy : projXY v = 0 := φ.injective (hp.trans (map_zero φ).symm)
      have hv0 : v 0 = 0 := by simpa using congr_fun hxy 0
      have hv1 : v 1 = 0 := by simpa using congr_fun hxy 1
      have hv2 : cz * v 2 + bx * v 0 = 0 := by simpa using congr_fun hv 2
      rw [hv0, mul_zero, add_zero] at hv2
      exact vec3_ext hv0 hv1 ((mul_eq_zero.mp hv2).resolve_left hcz)

/-- Coordinate normalization for acceptable functions with all affine line sums at most $3$. -/
theorem exists_normalizedAcceptable_of_no_heavy_line {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsAcceptable f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support (stdProj f)))
    (hline : ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3) :
    ∃ f' : (Fin 3 → ZMod 5) → ℝ, IsNormalizedAcceptable f' := by
  obtain ⟨P₀, hacc₀⟩ := (isAcceptable_iff f).mp hf
  have hP₀_ne0 : P₀ ≠ 0 := fun h0 ↦ by
    have hg0 : stdProj f 0 = 0 := by
      have hpos : 0 < stdProj f P₀ := by linarith [hacc₀.stdProj_pstar_gt]
      by_contra hne
      have h0pos : 0 < stdProj f (P₀ - P₀) :=
        (sub_self P₀).symm ▸ lt_of_le_of_ne (hacc₀.isFishy_stdProj.nonneg 0) (Ne.symm hne)
      linarith [hacc₀.isFishy_stdProj.sub_ceil_le hpos hpos h0pos,
        one_le_ceil_of_pos h0pos, hacc₀.stdProj_pstar_gt]
    have hp := hacc₀.stdProj_pstar_gt; rw [h0, hg0] at hp; linarith
  obtain ⟨φ₁, hφP⟩ : ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), φ (vec2 1 0) = P₀ := by
    by_cases h0 : P₀ 0 ≠ 0
    · exact ⟨planarMatEquiv (P₀ 0) 0 (P₀ 1) 1 (by simp [h0]),
        vec2_ext (by simp [planarMatEquiv, linearEquivOfKer])
          (by simp [planarMatEquiv, linearEquivOfKer])⟩
    · push Not at h0
      have h1 : P₀ 1 ≠ 0 := fun h1 ↦ hP₀_ne0 (vec2_ext (by simp [h0]) (by simp [h1]))
      exact ⟨planarMatEquiv 0 1 (P₀ 1) 0 (by simp [h1]),
        vec2_ext (by simp [planarMatEquiv, linearEquivOfKer, h0])
          (by simp [planarMatEquiv, linearEquivOfKer])⟩
  let Φ₁ := fiberEquiv φ₁ 1 0 (by decide)
  obtain ⟨hacc₁, hproj₁⟩ := hacc₀.comp_fiberLinearEquiv Φ₁ φ₁ fun v ↦
    vec2_ext (by simp [Φ₁, fiberEquiv, linearEquivOfKer])
      (by simp [Φ₁, fiberEquiv, linearEquivOfKer])
  rw [show φ₁.symm P₀ = vec2 1 0 from φ₁.injective (by rw [φ₁.apply_symm_apply, hφP])] at hacc₁
  let f₁ := f ∘ Φ₁
  have hcov₁ := hproj₁ ▸ not_covered_comp_proj hcov φ₁
  have hline₁ : ∀ L, IsAffineLine L → ∑ v ∈ (L : Set _).toFinite.toFinset, f₁ v ≤ 3 :=
    fun _ hL ↦ line_sum_comp_linearEquiv hline Φ₁ hL
  let S := Finset.univ.filter fun z : ZMod 5 ↦ f₁ (vec3 1 0 z) ≠ 0
  have hS_card : S.card = 3 :=
    (card_filter_congr (p := fun z ↦ f₁ (vec3 1 0 z) ≠ 0)
      (q := fun z ↦ f₁ (vec3 (vec2 1 0 0) (vec2 1 0 1) z) ≠ 0)
      fun z ↦ by simp only [vec2_zero, vec2_one]).trans
      ((ncard_verticalLine_inter_support_eq f₁ (vec2 1 0)).symm.trans hacc₁.ncard_pstar)
  obtain ⟨u₁, u₂, hu12, hSc_eq⟩ := Finset.card_eq_two.mp
    (show (Finset.univ \ S).card = 2 by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hS_card]; decide)
  let Φ₂ := fiberEquiv (LinearEquiv.refl (ZMod 5) (Fin 2 → ZMod 5))
    (u₁ - u₂) (3 * (u₁ + u₂)) (sub_ne_zero.mpr hu12)
  obtain ⟨hacc₂, hproj₂⟩ := hacc₁.comp_fiberLinearEquiv Φ₂ (LinearEquiv.refl _ _) fun v ↦
    vec2_ext (by simp [Φ₂, fiberEquiv, linearEquivOfKer])
      (by simp [Φ₂, fiberEquiv, linearEquivOfKer])
  change IsAcceptableWith (f₁ ∘ Φ₂) (vec2 1 0) at hacc₂
  have hcov₂ : ¬ CoveredByThreeParallelLines (Function.support (stdProj (f₁ ∘ Φ₂))) :=
    hproj₂ ▸ hcov₁
  have hline₂ : ∀ L, IsAffineLine L → ∑ v ∈ (L : Set _).toFinite.toFinset, (f₁ ∘ Φ₂) v ≤ 3 :=
    fun _ hL ↦ line_sum_comp_linearEquiv hline₁ Φ₂ hL
  have hIP₂ : (Finset.univ.filter fun z : ZMod 5 ↦ (f₁ ∘ Φ₂) (vec3 1 0 z) ≠ 0) = {-1, 0, 1} := by
    ext z
    have hev : (f₁ ∘ Φ₂) (vec3 1 0 z) = f₁ (vec3 1 0 ((u₁ - u₂) * z + 3 * (u₁ + u₂))) := by
      simp [Φ₂, fiberEquiv, linearEquivOfKer]
    simp only [mem_filter, mem_univ, true_and, hev, mem_insert, mem_singleton]
    have hnotSc : f₁ (vec3 1 0 ((u₁ - u₂) * z + 3 * (u₁ + u₂))) ≠ 0 ↔
        (u₁ - u₂) * z + 3 * (u₁ + u₂) ∉ Finset.univ \ S := by simp [S]
    rw [hnotSc, hSc_eq, mem_insert, mem_singleton, not_or]
    exact zmod5_complement_pair_shear u₁ u₂ z hu12
  exact ⟨f₁ ∘ Φ₂, ⟨vec2 1 0, Or.inl rfl, hacc₂⟩, hcov₂, hline₂, hIP₂,
    clm_1420_neg_eps (Or.inl rfl) hacc₂ hcov₂ hline₂ hIP₂⟩

/-- Row-preserving linear automorphism $(x, y, z) \mapsto (\varepsilon_x x + b_x y, c_y y,
\varepsilon_z z + b_z y)$ for $\varepsilon_x, \varepsilon_z \in \{1, -1\}$ and $c_y \ne 0$. -/
noncomputable def rowEquiv (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) :
    (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  linearEquivOfKer
    { toFun := fun v ↦ vec3 (εx * v 0 + bx * v 1) (cy * v 1) (εz * v 2 + bz * v 1)
      map_add' := fun u v ↦ vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)
      map_smul' := fun r v ↦ vec3_ext (by simp; ring) (by simp; ring) (by simp; ring) }
    fun v hv ↦ by
      have hv1 : v 1 = 0 := (mul_eq_zero.mp (by simpa using congr_fun hv 1)).resolve_left hcy
      have h0 : εx * v 0 + bx * v 1 = 0 := by simpa using congr_fun hv 0
      have h2 : εz * v 2 + bz * v 1 = 0 := by simpa using congr_fun hv 2
      rw [hv1, mul_zero, add_zero] at h0 h2
      exact vec3_ext ((mul_eq_zero.mp h0).resolve_left (zmod5_ne_zero_of_pm1 εx hεx)) hv1
        ((mul_eq_zero.mp h2).resolve_left (zmod5_ne_zero_of_pm1 εz hεz))

/-- Pointwise coordinate formula for `rowEquiv`. -/
@[simp]
theorem rowEquiv_apply (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) (v : Fin 3 → ZMod 5) :
    rowEquiv εx bx cy εz bz hεx hcy hεz v =
      vec3 (εx * v 0 + bx * v 1) (cy * v 1) (εz * v 2 + bz * v 1) := by rfl

private lemma zmod5_pm1_bijective {ε : ZMod 5} (hε : ε = 1 ∨ ε = -1) (b : ZMod 5) :
    Function.Bijective (fun x : ZMod 5 ↦ ε * x + b) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ mul_left_cancel₀ (zmod5_ne_zero_of_pm1 ε hε) (add_right_cancel h), rfl⟩

/-- Evaluation of `stdProj (f ∘ rowEquiv ...)` at `vec2 x y`. -/
theorem stdProj_comp_rowEquiv (f : (Fin 3 → ZMod 5) → ℝ) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) (x y : ZMod 5) :
    stdProj (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec2 x y) =
      stdProj f (vec2 (εx * x + bx * y) (cy * y)) := by
  rw [stdProj_vec2, stdProj_vec2]
  exact Fintype.sum_bijective _ (zmod5_pm1_bijective hεz (bz * y)) _
    (fun w ↦ f (vec3 (εx * x + bx * y) (cy * y) w)) fun z ↦ by simp

/-- Row sum of `stdProj (f ∘ rowEquiv ...)` on row `y` equals row sum of `stdProj f` on `cy * y`. -/
theorem row_sum_comp_rowEquiv (f : (Fin 3 → ZMod 5) → ℝ) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) (y : ZMod 5) :
    ∑ x : ZMod 5, stdProj (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec2 x y) =
      ∑ x : ZMod 5, stdProj f (vec2 x (cy * y)) :=
  Fintype.sum_bijective _ (zmod5_pm1_bijective hεx (bx * y)) _
    (fun x' ↦ stdProj f (vec2 x' (cy * y)))
    fun x ↦ stdProj_comp_rowEquiv f εx bx cy εz bz hεx hcy hεz x y

/-- Support size of `stdProj (f ∘ rowEquiv ...)` on row `y` equals that on `cy * y`. -/
theorem row_card_comp_rowEquiv (f : (Fin 3 → ZMod 5) → ℝ) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) (y : ZMod 5) :
    (Finset.univ.filter fun x : ZMod 5 ↦
      0 < stdProj (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec2 x y)).card =
    (Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x (cy * y))).card := by
  let S₁ := Finset.univ.filter fun x : ZMod 5 ↦
    0 < stdProj (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec2 x y)
  let S₂ := Finset.univ.filter fun x : ZMod 5 ↦ 0 < stdProj f (vec2 x (cy * y))
  have hbij := zmod5_pm1_bijective hεx (bx * y)
  have himg : S₁.image (fun x : ZMod 5 ↦ εx * x + bx * y) = S₂ := by
    ext x'; obtain ⟨x, rfl⟩ := hbij.surjective x'
    simp only [S₁, S₂, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun hx ↦ ⟨x, ?_, rfl⟩⟩
    · rw [← hbij.injective hw_eq, ← stdProj_comp_rowEquiv f εx bx cy εz bz hεx hcy hεz w y]
      exact hw
    · rwa [stdProj_comp_rowEquiv]
  change S₁.card = S₂.card; rw [← himg, Finset.card_image_of_injective _ hbij.injective]

/-- Membership in the vertical support fiber of `f ∘ rowEquiv ...` above `(x, y)`. -/
theorem mem_fiber_comp_rowEquiv_iff (f : (Fin 3 → ZMod 5) → ℝ) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) (x y z : ZMod 5) :
    z ∈ (Finset.univ.filter fun w : ZMod 5 ↦
      (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) (vec3 x y w) ≠ 0) ↔
    εz * z + bz * y ∈ (Finset.univ.filter fun w : ZMod 5 ↦
      f (vec3 (εx * x + bx * y) (cy * y) w) ≠ 0) := by simp

/-- `IsNormalizedAcceptable` is invariant under precomposition with `rowEquiv`. -/
theorem IsNormalizedAcceptable.comp_rowEquiv {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (εx bx cy εz bz : ZMod 5)
    (hεx : εx = 1 ∨ εx = -1) (hcy : cy ≠ 0) (hεz : εz = 1 ∨ εz = -1) :
    IsNormalizedAcceptable (f ∘ rowEquiv εx bx cy εz bz hεx hcy hεz) := by
  let Φ := rowEquiv εx bx cy εz bz hεx hcy hεz
  let φ := planarMatEquiv εx bx 0 cy (by rcases hεx with rfl | rfl <;> simp [hcy])
  obtain ⟨Pstar, hP_or, hacc⟩ := hf.1
  obtain ⟨hacc', hproj'⟩ := hacc.comp_fiberLinearEquiv Φ φ fun v ↦
    vec2_ext (by simp [Φ, φ, planarMatEquiv, linearEquivOfKer])
      (by simp [Φ, φ, planarMatEquiv, linearEquivOfKer])
  have hP'_or : φ.symm Pstar = vec2 1 0 ∨ φ.symm Pstar = vec2 (-1) 0 := by
    have hmap : ∀ δ : ZMod 5, φ (vec2 (εx * δ) 0) = vec2 δ 0 := fun δ ↦ by
      have hεx2 : εx * (εx * δ) = δ := by linear_combination δ * zmod5_sq_eq_one εx hεx
      exact vec2_ext (by simp [φ, planarMatEquiv, linearEquivOfKer, hεx2])
        (by simp [φ, planarMatEquiv, linearEquivOfKer])
    rcases hP_or with rfl | rfl
    · have h1 : φ.symm (vec2 1 0) = vec2 (εx * 1) 0 :=
        φ.injective (by rw [φ.apply_symm_apply, hmap 1])
      rcases hεx with rfl | rfl <;> [exact Or.inl (by simpa using h1);
        exact Or.inr (by simpa using h1)]
    · have hm1 : φ.symm (vec2 (-1) 0) = vec2 (εx * (-1)) 0 :=
        φ.injective (by rw [φ.apply_symm_apply, hmap (-1)])
      rcases hεx with rfl | rfl <;> [exact Or.inr (by simpa using hm1);
        exact Or.inl (by simpa using hm1)]
  have hfib_row0 : ∀ δ : ZMod 5, δ = 1 ∨ δ = -1 →
      (Finset.univ.filter fun z : ZMod 5 ↦ (f ∘ Φ) (vec3 δ 0 z) ≠ 0) = {-1, 0, 1} := by
    intro δ hδ
    have hbase : (Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 (εx * δ) 0 w) ≠ 0) = {-1, 0, 1} := by
      rcases hεx with rfl | rfl <;> rcases hδ with rfl | rfl <;>
        first | simpa using hf.2.2.2.1 | simpa using hf.2.2.2.2
    ext z
    rw [show Φ = rowEquiv εx bx cy εz bz hεx hcy hεz from rfl, mem_fiber_comp_rowEquiv_iff,
      show εx * δ + bx * 0 = εx * δ by ring, show cy * 0 = 0 by ring,
      show εz * z + bz * 0 = εz * z by ring, hbase]
    rcases hεz with rfl | rfl
    · simp
    · simp only [neg_one_mul, mem_insert, mem_singleton]; exact zmod5_neg_mem_mid_iff z
  exact ⟨⟨φ.symm Pstar, hP'_or, hacc'⟩, hproj' ▸ not_covered_comp_proj hf.2.1 φ,
    fun L hL ↦ line_sum_comp_linearEquiv hf.2.2.1 Φ hL,
    hfib_row0 1 (Or.inl rfl), hfib_row0 (-1) (Or.inr rfl)⟩

end NormalizedAcceptable

section ClaimsAndRowZero

/-- If $f$ is normalized acceptable, $0.2 \le f(x, y, z)$, $\delta \in \{-1, 1\}$, and
$\eta \in \{-1, 0, 1\}$, then $f(x + \delta, y, z + \eta) = 0$. -/
theorem clm_1958 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {x y z : ZMod 5} (hfxyz : 0.2 ≤ f (vec3 x y z)) (δ η : ZMod 5)
    (hδ : δ ∈ ({-1, 1} : Finset (ZMod 5))) (hη : η ∈ ({-1, 0, 1} : Finset (ZMod 5))) :
    f (vec3 (x + δ) y (z + η)) = 0 := by
  obtain ⟨Pstar, rfl | rfl, hacc⟩ := hf.1
  · exact clm_1958_aux (Or.inl rfl) hacc hf.2.2.2.1 hfxyz (by simpa using hδ) (by simpa using hη)
  · exact clm_1958_aux (Or.inr rfl) hacc hf.2.2.2.2 hfxyz (by simpa using hδ) (by simpa using hη)

/-- Any two boxes $(x, y, z)$ and $(x + \delta, y, z + \eta)$ with $\delta \in \{-1, 1\}$ and
$\eta \in \{-1, 0, 1\}$ satisfy $f(x, y, z) + f(x + \delta, y, z + \eta) \le 1$. -/
theorem adj_apply_add_le_one {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (x y z δ η : ZMod 5) (hδ : δ ∈ ({-1, 1} : Finset (ZMod 5)))
    (hη : η ∈ ({-1, 0, 1} : Finset (ZMod 5))) :
    f (vec3 x y z) + f (vec3 (x + δ) y (z + η)) ≤ 1 := by
  by_cases h1 : 0.2 ≤ f (vec3 x y z)
  · rw [clm_1958 hf h1 δ η hδ hη, add_zero]; exact hf.le_one _
  · by_cases h2 : 0.2 ≤ f (vec3 (x + δ) y (z + η))
    · have h0 := clm_1958 hf h2 (-δ) (-η) (zmod5_neg_mem_pm1 δ hδ) (zmod5_neg_mem_mid3 η hη)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h0; rw [h0, zero_add]; exact hf.le_one _
    · linarith

/-- For a normalized acceptable function $f$, if $g(x, y) > 0$, $g(x + 1, y) > 0$, and
$g(x, y) + g(x + 1, y) > 2.2$, then one of $I_{x, y}, I_{x + 1, y}$ is $\{a\}$ and the other is
$\{a - 2, a + 2\}$. -/
theorem clm_2001 {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {x y : ZMod 5} (hxy : 0 < stdProj f (vec2 x y)) (hx1y : 0 < stdProj f (vec2 (x + 1) y))
    (hsum : 2.2 < stdProj f (vec2 x y) + stdProj f (vec2 (x + 1) y)) :
    ∃ a : ZMod 5,
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0) = {a} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (x + 1) y z) ≠ 0) = {a - 2, a + 2}) ∨
      ((Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 x y z) ≠ 0) = {a - 2, a + 2} ∧
        (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (x + 1) y z) ≠ 0) = {a}) := by
  obtain ⟨Pstar, rfl | rfl, hacc⟩ := hf.1
  · exact clm_2001_aux (Or.inl rfl) hacc hf.2.2.2.1 hxy hx1y hsum
  · exact clm_2001_aux (Or.inr rfl) hacc hf.2.2.2.2 hxy hx1y hsum

/-- Symmetric vertical fiber identity $I_{1, 0} = I_{-1, 0} = \{-1, 0, 1\}$ deduced from
$I_{P_\star} = \{-1, 0, 1\}$ for $P_\star \in \{(1, 0), (-1, 0)\}$. -/
theorem clm_1420 {f : (Fin 3 → ZMod 5) → ℝ} {Pstar : Fin 2 → ZMod 5}
    (hPstar : Pstar = vec2 1 0 ∨ Pstar = vec2 (-1) 0) (hf : IsAcceptableWith f Pstar)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support (stdProj f)))
    (hline : ∀ L : AffineSubspace (ZMod 5) (Fin 3 → ZMod 5),
      IsAffineLine L → ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, f v ≤ 3)
    (hIP : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (Pstar 0) (Pstar 1) z) ≠ 0) =
      {-1, 0, 1}) :
    (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 0 z) ≠ 0) = {-1, 0, 1} ∧
      (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 0 z) ≠ 0) = {-1, 0, 1} := by
  rcases hPstar with rfl | rfl
  · have hIP' : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 1 0 z) ≠ 0) = {-1, 0, 1} :=
      (filter_congr_eq fun z ↦ by simp only [vec2_zero, vec2_one]).trans hIP
    exact ⟨hIP', clm_1420_neg_eps (Or.inl rfl) hf hcov hline hIP'⟩
  · have hIP' : (Finset.univ.filter fun z : ZMod 5 ↦ f (vec3 (-1) 0 z) ≠ 0) = {-1, 0, 1} :=
      (filter_congr_eq fun z ↦ by simp only [vec2_zero, vec2_one]).trans hIP
    have h10 := clm_1420_neg_eps (Or.inr rfl) hf hcov hline hIP'
    rw [neg_neg] at h10; exact ⟨h10, hIP'⟩

/-- All six nonzero entries in row $0$ strictly exceed $0.5$. -/
theorem IsNormalizedAcceptable.row0_apply_gt_half {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) (ε z : ZMod 5)
    (hε : ε = -1 ∨ ε = 1) (hz : z ∈ ({-1, 0, 1} : Finset (ZMod 5))) :
    0.5 < f (vec3 ε 0 z) := by
  have hfib : (Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 ε 0 w) ≠ 0) = {-1, 0, 1} := by
    rcases hε with rfl | rfl <;> [exact hf.2.2.2.2; exact hf.2.2.2.1]
  have hgt : 2.5 < stdProj f (vec2 ε 0) := by
    rcases hε with rfl | rfl <;> [exact hf.stdProj_neg_one_zero_gt; exact hf.stdProj_one_zero_gt]
  have hlb := le_apply_of_mem_fiber_of_le_one hf.le_one (hfib.symm ▸ hz)
  have hc3 : (Finset.univ.filter fun w : ZMod 5 ↦ f (vec3 ε 0 w) ≠ 0).card = 3 := by
    rw [hfib]; exact card_mid_three
  rw [hc3, Nat.cast_ofNat] at hlb; linarith

/-- Adjacent horizontal bound: if $g(x, y) > 0$ and $g(x + 1, y) > 0$, then
$g(x, y) + g(x + 1, y) \le 3$. -/
theorem stdProj_adj_le_three {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    {x y : ZMod 5} (hxy : 0 < stdProj f (vec2 x y)) (hx1y : 0 < stdProj f (vec2 (x + 1) y)) :
    stdProj f (vec2 x y) + stdProj f (vec2 (x + 1) y) ≤ 3 := by
  have hdiff : vec2 (x + 1) y - vec2 x y = vec2 1 0 := vec2_ext (by simp) (by simp)
  have h10 := hf.stdProj_one_zero_gt
  have hc := hf.isFishy_stdProj.sub_ceil_le hx1y hxy
    (hdiff ▸ by linarith : 0 < stdProj f (vec2 (x + 1) y - vec2 x y))
  rw [hdiff] at hc
  linarith [three_le_ceil_of_gt_two (by linarith : (2 : ℝ) < stdProj f (vec2 1 0))]

/-- Unconditional adjacent horizontal bound $g(x, y) + g(x + 1, y) \le 3$ for all $x, y$. -/
theorem stdProj_adj_le_three_all {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f)
    (x y : ZMod 5) : stdProj f (vec2 x y) + stdProj f (vec2 (x + 1) y) ≤ 3 := by
  by_cases hx : 0 < stdProj f (vec2 x y)
  · by_cases hx1 : 0 < stdProj f (vec2 (x + 1) y)
    · exact stdProj_adj_le_three hf hx hx1
    · linarith [hf.stdProj_le_three (vec2 x y)]
  · linarith [hf.stdProj_le_three (vec2 (x + 1) y)]
/-- Standard projection vanishes at $(0, 0)$. -/
theorem stdProj_row0_zero {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    stdProj f (vec2 0 0) = 0 := by
  by_contra hne; have hpos := lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _) (Ne.symm hne)
  have h10 := hf.stdProj_one_zero_gt
  have hdiff : vec2 (1 : ZMod 5) 0 - vec2 1 0 = vec2 0 0 := vec2_ext (by simp) (by simp)
  have hc := hf.isFishy_stdProj.sub_ceil_le (by linarith) (by linarith) (hdiff ▸ hpos)
  rw [hdiff] at hc; linarith [one_le_ceil_of_pos hpos]
/-- Standard projection vanishes at $(2, 0)$. -/
theorem stdProj_row0_two {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    stdProj f (vec2 2 0) = 0 := by
  by_contra hne; have hpos := lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _) (Ne.symm hne)
  have h10 := hf.stdProj_one_zero_gt
  have hadd : vec2 (1 : ZMod 5) 0 + vec2 1 0 = vec2 2 0 := vec2_ext (by simp; ring) (by simp)
  have hc := hf.isFishy_stdProj.add_ceil_le (by linarith) (by linarith) (hadd ▸ hpos)
  rw [hadd] at hc; linarith [one_le_ceil_of_pos hpos]
/-- Standard projection vanishes at $(-2, 0)$. -/
theorem stdProj_row0_neg_two {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    stdProj f (vec2 (-2) 0) = 0 := by
  by_contra hne; have hpos := lt_of_le_of_ne (hf.isFishy_stdProj.nonneg _) (Ne.symm hne)
  have hm10 := hf.stdProj_neg_one_zero_gt
  have hadd : vec2 (-1 : ZMod 5) 0 + vec2 (-1) 0 = vec2 (-2) 0 :=
    vec2_ext (by simp; ring) (by simp)
  have hc := hf.isFishy_stdProj.add_ceil_le (by linarith) (by linarith) (hadd ▸ hpos)
  rw [hadd] at hc; linarith [one_le_ceil_of_pos hpos]
/-- If `stdProj f (vec2 x y) = 0`, then `f (vec3 x y z) = 0` for every $z \in \mathbb{F}_5$. -/
theorem IsNormalizedAcceptable.apply_eq_zero_of_stdProj_eq_zero {f : (Fin 3 → ZMod 5) → ℝ}
    (hf : IsNormalizedAcceptable f) {x y : ZMod 5}
    (h0 : stdProj f (vec2 x y) = 0) (z : ZMod 5) : f (vec3 x y z) = 0 := by
  have hs := stdProj_vec2 f x y; rw [h0, sum_zmod5_eq] at hs
  rcases zmod5_five_cases z with rfl | rfl | rfl | rfl | rfl <;>
    linarith [hf.nonneg (vec3 x y (-2)), hf.nonneg (vec3 x y (-1)),
      hf.nonneg (vec3 x y 0), hf.nonneg (vec3 x y 1), hf.nonneg (vec3 x y 2)]
/-- Row $0$ has projection sum at most $6$. -/
theorem row0_sum_le_six {f : (Fin 3 → ZMod 5) → ℝ} (hf : IsNormalizedAcceptable f) :
    ∑ x : ZMod 5, stdProj f (vec2 x 0) ≤ 6 := by
  rw [sum_zmod5_eq, stdProj_row0_neg_two hf, stdProj_row0_zero hf, stdProj_row0_two hf]
  linarith [hf.stdProj_le_three (vec2 (-1) 0), hf.stdProj_le_three (vec2 1 0)]

end ClaimsAndRowZero

end Papers.arxiv_2604_02894
