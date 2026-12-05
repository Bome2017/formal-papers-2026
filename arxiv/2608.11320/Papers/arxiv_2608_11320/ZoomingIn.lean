module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Anqi Li, Dor Minzer, "An FKN
   Theorem for the Binary Grassmann Scheme", arXiv:2608.11320 (v1),
   https://arxiv.org/abs/2608.11320v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11320.GlobalMeasures
public import Papers.arxiv_2608_11320.Stability

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Positivity

/-!
# Zooming-In Claims, Boundary Disproofs/Repairs, and Heavy-Set Size Bounds

This module formalizes the zooming-in step and heavy-set size estimates of Section 3.3 of Yuval
Filmus, Anqi Li, and Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
`arXiv:2608.11320v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_11320.diffXEta`, `Papers.arxiv_2608_11320.diffWEta`: heavy point and
  hyperplane difference sets $\mathcal{X}_{\eta_1}(f) \setminus \mathcal{X}_{\eta_2}(f)$ and
  $\mathcal{W}_{\eta_1}(f) \setminus \mathcal{W}_{\eta_2}(f)$.
- `Papers.arxiv_2608_11320.claim_get_zoom_in_to_1_disproof`,
  `Papers.arxiv_2608_11320.zoom_in_points`: refutation and sharp repair of
  `\label{claim:get_zoom_in_to_1}`.
- `Papers.arxiv_2608_11320.claim_get_zoom_ot_to_1_disproof`,
  `Papers.arxiv_2608_11320.zoom_in_hyperplanes`: refutation and sharp repair of
  `\label{claim:get_zoom_ot_to_1}`.
- `Papers.arxiv_2608_11320.lem_most_are_close_to_1_disproof`,
  `Papers.arxiv_2608_11320.most_are_close_to_1`: refutation and sharp repair of
  `\label{lem:most_are_close_to_1}`.
- `Papers.arxiv_2608_11320.card_XEta_mul_prob_le`,
  `Papers.arxiv_2608_11320.card_WEta_mul_prob_le`,
  `Papers.arxiv_2608_11320.card_XEta_WEta_le`: heavy-set cardinality bounds.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 3.3 (`main.tex:449-546`).

## Formalization notes

See `Papers/arxiv_2608_11320/README.md` (`## Formalization Notes`) for `claim:get_zoom_in_to_1`,
`claim:get_zoom_ot_to_1`, and `lem:most_are_close_to_1` (zero-function / empty-set boundary
$f \equiv 0$, $\mathcal{X} = \emptyset$, $\mathcal{W} = \emptyset$).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section SharedHelpers

private lemma exists_pointIndicator_sum_of_mem_inclSubspace_one {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {ℓ k : ℕ} (res : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) W k)
    (hpt : ∀ y : V, res (pointIndicator (F := ZMod 2) y ℓ) ∈
      inclSubspace (F := ZMod 2) (V := W) k 1)
    {g : Space (ZMod 2) V ℓ} (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    res g ∈ inclSubspace (F := ZMod 2) (V := W) k 1 := by
  classical
  rw [mem_inclSubspace_one_iff] at hg
  obtain ⟨w, hw⟩ := hg
  have hrep : ∀ L : Grassmannian (ZMod 2) 1 V, ∃ y : V, y ≠ 0 ∧ L.submodule = ZMod 2 ∙ y := by
    intro L
    obtain ⟨y, hyL, hy0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
    exact ⟨y, hy0, (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyL))
      (by rw [finrank_span_singleton hy0, L.finrank_submodule])).symm⟩
  choose rep _ hrep_eq using hrep
  have hg_sum : g = ∑ L : Grassmannian (ZMod 2) 1 V,
      w L • pointIndicator (F := ZMod 2) (rep L) ℓ := by
    ext A
    rw [WithLp.ofLp_sum, Finset.sum_apply, hw A, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hLA : L.submodule ≤ A.submodule
    · have hyA : rep L ∈ A.submodule :=
        hLA (by rw [hrep_eq]; exact Submodule.mem_span_singleton_self _)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hLA h), pointIndicator_apply_of_mem hyA, mul_one]
    · have hyA : rep L ∉ A.submodule := fun h ↦ hLA (by
        rw [hrep_eq]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hLA), pointIndicator_apply_of_notMem hyA, mul_zero]
  rw [hg_sum, map_sum]
  refine Submodule.sum_mem _ fun L _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hpt (rep L))

private lemma pointRestrict_mem_inclSubspace_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x : V} {B : Submodule (ZMod 2) V} [Fintype B]
    (hxB : IsCompl (ZMod 2 ∙ x) B) (lift : Grassmannian (ZMod 2) (ℓ - 1) B →
      Grassmannian (ZMod 2) ℓ V)
    (hlift : ∀ L', (lift L').submodule = (ZMod 2 ∙ x) ⊔ L'.submodule.map B.subtype)
    {g : Space (ZMod 2) V ℓ} (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    (WithLp.toLp 2 fun L' ↦ g (lift L') : Space (ZMod 2) B (ℓ - 1)) ∈
      inclSubspace (F := ZMod 2) (V := B) (ℓ - 1) 1 := by
  have hℓ1 : 1 ≤ ℓ - 1 := by omega
  let res : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) B (ℓ - 1) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun L' ↦ u (lift L')
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  refine exists_pointIndicator_sum_of_mem_inclSubspace_one res (fun y ↦ ?_) hg
  let e := (ZMod 2 ∙ x).prodEquivOfIsCompl B hxB
  obtain ⟨a, b, hab⟩ : ∃ a b, e.symm y = (a, b) := ⟨(e.symm y).1, (e.symm y).2, rfl⟩
  have hy_eq : y = (a : V) + (b : V) := by
    have h := (e.apply_symm_apply y).symm; rw [hab] at h; exact h
  have hmem_iff : ∀ L' : Grassmannian (ZMod 2) (ℓ - 1) B,
      y ∈ (lift L').submodule ↔ (b : V) ∈ L'.submodule.map B.subtype := fun L' ↦ by
    rw [hlift L', hy_eq]
    refine ⟨fun h ↦ ?_, fun hb ↦
      Submodule.add_mem _ (Submodule.mem_sup_left a.2) (Submodule.mem_sup_right hb)⟩
    have hb_in : (b : V) ∈ (ZMod 2 ∙ x) ⊔ L'.submodule.map B.subtype := by
      simpa using Submodule.sub_mem _ h (Submodule.mem_sup_left a.2)
    obtain ⟨a', ha', z, hz, hbz⟩ := Submodule.mem_sup.mp hb_in
    obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hz
    have haB : a' ∈ B := by
      have : a' = (b : V) - B.subtype u := by rw [← hbz]; abel
      rw [this]; exact Submodule.sub_mem _ b.2 u.2
    rw [Submodule.disjoint_def.mp hxB.disjoint _ ha' haB, zero_add] at hbz
    rwa [← hbz]
  by_cases hb0 : b = 0
  · have h1 : res (pointIndicator (F := ZMod 2) y ℓ) = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
      ext L'
      change pointIndicator (F := ZMod 2) y ℓ (lift L') = 1
      rw [pointIndicator_apply_of_mem ((hmem_iff L').mpr (by
        rw [hb0]; exact (L'.submodule.map B.subtype).zero_mem))]
    exact h1 ▸ const_mem_inclSubspace_one hℓ1 1
  · have hpt_eq : res (pointIndicator (F := ZMod 2) y ℓ) =
        pointIndicator (F := ZMod 2) b (ℓ - 1) := by
      ext L'
      change pointIndicator (F := ZMod 2) y ℓ (lift L') = pointIndicator (F := ZMod 2) b (ℓ - 1) L'
      by_cases hbL : b ∈ L'.submodule
      · rw [pointIndicator_apply_of_mem ((hmem_iff L').mpr (Submodule.mem_map.mpr ⟨b, hbL, rfl⟩)),
          pointIndicator_apply_of_mem hbL]
      · have hyL : y ∉ (lift L').submodule := fun hy ↦ hbL (by
          obtain ⟨u, huL, hu⟩ := Submodule.mem_map.mp ((hmem_iff L').mp hy)
          exact (Subtype.ext hu : u = b) ▸ huL)
        rw [pointIndicator_apply_of_notMem hyL, pointIndicator_apply_of_notMem hbL]
    exact hpt_eq ▸ pointIndicator_mem_inclSubspace_one hb0 (ℓ - 1)

private lemma hyperplaneRestrict_mem_inclSubspace_one {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {W : Submodule (ZMod 2) V} [Fintype W]
    (lift : Grassmannian (ZMod 2) ℓ W → Grassmannian (ZMod 2) ℓ V)
    (hlift : ∀ L', (lift L').submodule = L'.submodule.map W.subtype)
    {g : Space (ZMod 2) V ℓ} (hg : g ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    (WithLp.toLp 2 fun L' ↦ g (lift L') : Space (ZMod 2) W ℓ) ∈
      inclSubspace (F := ZMod 2) (V := W) ℓ 1 := by
  let res : Space (ZMod 2) V ℓ →ₗ[ℝ] Space (ZMod 2) W ℓ :=
    { toFun := fun u ↦ WithLp.toLp 2 fun L' ↦ u (lift L')
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  refine exists_pointIndicator_sum_of_mem_inclSubspace_one res (fun y ↦ ?_) hg
  by_cases hyW : y ∈ W
  · let yW : W := ⟨y, hyW⟩
    by_cases hy0 : yW = 0
    · have h1 : res (pointIndicator (F := ZMod 2) y ℓ) = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
        ext L'
        have hy_zero : y = 0 := congrArg Subtype.val hy0
        change pointIndicator (F := ZMod 2) y ℓ (lift L') = 1
        rw [pointIndicator_apply_of_mem (hy_zero ▸ (lift L').submodule.zero_mem)]
      exact h1 ▸ const_mem_inclSubspace_one hℓ 1
    · have hpt_eq : res (pointIndicator (F := ZMod 2) y ℓ) = pointIndicator (F := ZMod 2) yW ℓ := by
        ext L'
        change pointIndicator (F := ZMod 2) y ℓ (lift L') = pointIndicator (F := ZMod 2) yW ℓ L'
        by_cases hyL : yW ∈ L'.submodule
        · rw [pointIndicator_apply_of_mem
              (by rw [hlift L']; exact Submodule.mem_map.mpr ⟨yW, hyL, rfl⟩),
            pointIndicator_apply_of_mem hyL]
        · have hy_lift : y ∉ (lift L').submodule := by
            rw [hlift L']; intro hmem
            obtain ⟨u, huL, hu⟩ := Submodule.mem_map.mp hmem
            exact hyL ((Subtype.ext hu : u = yW) ▸ huL)
          rw [pointIndicator_apply_of_notMem hy_lift, pointIndicator_apply_of_notMem hyL]
      exact hpt_eq ▸ pointIndicator_mem_inclSubspace_one hy0 ℓ
  · have h0 : res (pointIndicator (F := ZMod 2) y ℓ) = 0 := by
      ext L'
      change pointIndicator (F := ZMod 2) y ℓ (lift L') = 0
      rw [pointIndicator_apply_of_notMem]
      rw [hlift L']; intro hmem
      obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hmem; exact hyW u.2
    exact h0 ▸ Submodule.zero_mem _

private lemma exists_mem_avg_le_of_second_moment {V α : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) {ξ ε₀ ε : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (hε₀ : 0 < ε₀) (hε_def : ε = ε₀ * Real.sqrt ξ / 2)
    {f : Space (ZMod 2) V ℓ} (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hexp_pos : 0 < expect ⇑f)
    (hf_proj : l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f)
    (s : Finset α) (hs_ne : s.Nonempty) (Z : Grassmannian (ZMod 2) ℓ V → ℝ)
    (hEZ_ge : ξ * expect ⇑f ≤ expect Z)
    (hZ2 : expect (fun L ↦ Z L ^ 2) ≤ expect Z + expect Z ^ 2)
    (mu : α → ℝ)
    (havg_eq : (s.card : ℝ)⁻¹ * ∑ a ∈ s, mu a =
      (expect Z)⁻¹ * expect (fun L ↦ Z L * |f L - projLeOne ℓ f L|)) :
    ∃ a ∈ s, mu a ≤ ε₀ := by
  classical
  have hexp_le1 : expect ⇑f ≤ 1 := expect_le_one hℓn fun L ↦ by
    rcases hf_bool L with h | h <;> linarith
  have hEZ_pos : 0 < expect Z := lt_of_lt_of_le (mul_pos hξ0 hexp_pos) hEZ_ge
  let g := projLeOne ℓ f
  have hcs : expect (fun L ↦ Z L * |f L - g L|) ≤ l2Norm ⇑(f - g) * l2Norm Z := by
    have h1 := (le_abs_self _).trans (abs_expect_mul_le_l2Norm_mul_l2Norm Z (fun L ↦ |f L - g L|))
    have h2 : l2Norm (fun L ↦ |f L - g L|) = l2Norm ⇑(f - g) := by
      simp only [l2Norm_def, l2NormSq_def]
      congr 2; ext L; rw [sq_abs]; rfl
    rw [h2, mul_comm] at h1
    exact h1
  have hl2_Z : (l2Norm Z) ^ 2 ≤ expect Z + expect Z ^ 2 := by
    rw [l2Norm_sq, l2NormSq_def]; exact hZ2
  have hl2_f : (l2Norm ⇑f) ^ 2 = expect ⇑f := by
    rw [l2Norm_sq, l2NormSq_eq_expect_of_boolean hf_bool]
  have hbound_sq : ((expect Z)⁻¹ * (l2Norm ⇑(f - g) * l2Norm Z)) ^ 2 ≤ ε₀ ^ 2 := by
    have h1 : (expect Z)⁻¹ ^ 2 * (l2Norm ⇑(f - g) ^ 2 * l2Norm Z ^ 2) ≤
        (expect Z)⁻¹ ^ 2 * ((ε * l2Norm ⇑f) ^ 2 * (expect Z + expect Z ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (l2Norm_nonneg _) hf_proj 2)
        hl2_Z (sq_nonneg _) (by positivity)) (sq_nonneg _)
    have h2 : (expect Z)⁻¹ ^ 2 * ((ε * l2Norm ⇑f) ^ 2 * (expect Z + expect Z ^ 2)) =
        ε ^ 2 * (expect ⇑f / expect Z + expect ⇑f) := by
      rw [mul_pow, hl2_f]; field_simp [hEZ_pos.ne']
    have h3 : expect ⇑f / expect Z + expect ⇑f ≤ 2 / ξ := by
      have hr1 : expect ⇑f / expect Z ≤ 1 / ξ := by rw [div_le_div_iff₀ hEZ_pos hξ0]; linarith
      have hr2 : expect ⇑f ≤ 1 / ξ := hexp_le1.trans ((one_le_div hξ0).mpr hξ1.le)
      calc expect ⇑f / expect Z + expect ⇑f ≤ 1 / ξ + 1 / ξ := add_le_add hr1 hr2
        _ = 2 / ξ := by ring
    have h4 : ε ^ 2 * (2 / ξ) ≤ ε₀ ^ 2 := by
      have hsq : ε ^ 2 * (2 / ξ) = ε₀ ^ 2 / 2 := by
        rw [hε_def, div_pow, mul_pow, Real.sq_sqrt hξ0.le]; field_simp [hξ0.ne']
      linarith [sq_nonneg ε₀]
    calc ((expect Z)⁻¹ * (l2Norm ⇑(f - g) * l2Norm Z)) ^ 2
        = (expect Z)⁻¹ ^ 2 * (l2Norm ⇑(f - g) ^ 2 * l2Norm Z ^ 2) := by ring
      _ ≤ ε ^ 2 * (expect ⇑f / expect Z + expect ⇑f) := h1.trans_eq h2
      _ ≤ ε ^ 2 * (2 / ξ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ ε₀ ^ 2 := h4
  have havg_le : (s.card : ℝ)⁻¹ * ∑ a ∈ s, mu a ≤ ε₀ := by
    have hlin : (expect Z)⁻¹ * (l2Norm ⇑(f - g) * l2Norm Z) ≤ ε₀ :=
      le_of_pow_le_pow_left₀ (by decide) hε₀.le hbound_sq
    rw [havg_eq]
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hEZ_pos.le)).trans hlin
  by_contra hno
  push Not at hno
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hsum_gt : (s.card : ℝ) * ε₀ < ∑ a ∈ s, mu a := by
    calc (s.card : ℝ) * ε₀ = ∑ _a ∈ s, ε₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ s, mu a :=
          Finset.sum_lt_sum (fun a ha ↦ (hno a ha).le)
            ⟨hs_ne.choose, hs_ne.choose_spec, hno _ hs_ne.choose_spec⟩
  have havg_gt : ε₀ < (s.card : ℝ)⁻¹ * ∑ a ∈ s, mu a :=
    (lt_inv_mul_iff₀ hcard_pos).mpr hsum_gt
  linarith

private lemma card_mul_prob_le_of_second_moment {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} {f : Space (ZMod 2) V ℓ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hhalf : expect ⇑f ≤ 1 / 2) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (Z : Grassmannian (ZMod 2) ℓ V → ℝ) (hZ_nn : ∀ L, 0 ≤ Z L)
    (hlow : (1 - 2 * δ) * expect Z ≤ expect (fun L ↦ f L * Z L))
    (hZ2 : expect (fun L ↦ Z L ^ 2) ≤ expect Z + expect Z ^ 2) :
    expect Z ≤ 16 * expect ⇑f := by
  have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
  have hexp_nn : 0 ≤ expect ⇑f := expect_nonneg hf_nn
  have hEZ_nn : 0 ≤ expect Z := expect_nonneg hZ_nn
  have hcs : expect (fun L ↦ f L * Z L) ^ 2 ≤ expect ⇑f * (expect Z + expect Z ^ 2) := by
    have hcs0 := pow_le_pow_left₀ (abs_nonneg _) (abs_expect_mul_le_l2Norm_mul_l2Norm ⇑f Z) 2
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq, l2NormSq_eq_expect_of_boolean hf_bool,
      l2NormSq_def] at hcs0
    exact hcs0.trans (mul_le_mul_of_nonneg_left hZ2 hexp_nn)
  have hsq_low : ((1 - 2 * δ) * expect Z) ^ 2 ≤ expect (fun L ↦ f L * Z L) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hEZ_nn) hlow 2
  have hcomb : ((1 - 2 * δ) ^ 2 - expect ⇑f) * expect Z ^ 2 ≤ expect ⇑f * expect Z := by
    linarith [hsq_low.trans hcs]
  have hcoef : (1 / 16 : ℝ) ≤ (1 - 2 * δ) ^ 2 - expect ⇑f := by nlinarith
  by_cases hZ0 : expect Z = 0
  · rw [hZ0]; positivity
  · have hZ_pos : 0 < expect Z := lt_of_le_of_ne hEZ_nn (Ne.symm hZ0)
    have hmul_le : (1 / 16 : ℝ) * expect Z ^ 2 ≤ expect ⇑f * expect Z := by
      calc (1 / 16 : ℝ) * expect Z ^ 2 ≤ ((1 - 2 * δ) ^ 2 - expect ⇑f) * expect Z ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ ≤ expect ⇑f * expect Z := hcomb
    nlinarith

end SharedHelpers

section HeavyDifferenceSets

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Heavy point difference set $\mathcal{X}_{\eta_1}(f) \setminus \mathcal{X}_{\eta_2}(f)$. -/
def diffXEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) : Finset V :=
  @Finset.filter V (fun x ↦ x ∉ XEta f η₂) (Classical.decPred _) (XEta f η₁)

/-- Definitional unfolding of `diffXEta`. -/
theorem diffXEta_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    diffXEta f η₁ η₂ =
      @Finset.filter V (fun x ↦ x ∉ XEta f η₂) (Classical.decPred _) (XEta f η₁) := by
  rfl

/-- Membership characterization for `diffXEta`. -/
@[simp, grind =]
theorem mem_diffXEta {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η₁ η₂ : ℝ} {x : V} :
    x ∈ diffXEta f η₁ η₂ ↔ x ∈ XEta f η₁ ∧ x ∉ XEta f η₂ := by
  classical
  rw [diffXEta_def, Finset.filter_congr_decidable, Finset.mem_filter]

/-- Equivalence of `diffXEta` with `Finset.sdiff` when `[DecidableEq V]` is available. -/
theorem diffXEta_eq_sdiff [DecidableEq V] {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ)
    (η₁ η₂ : ℝ) : diffXEta f η₁ η₂ = XEta f η₁ \ XEta f η₂ := by
  ext x
  simp only [mem_diffXEta, Finset.mem_sdiff]

/-- Subset inclusion `diffXEta f η₁ η₂ ⊆ XEta f η₁`. -/
theorem diffXEta_subset {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    diffXEta f η₁ η₂ ⊆ XEta f η₁ :=
  fun _ hx ↦ (mem_diffXEta.mp hx).1

/-- Heavy hyperplane difference set
$\mathcal{W}_{\eta_1}(f) \setminus \mathcal{W}_{\eta_2}(f)$. -/
def diffWEta {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    Finset (Submodule (ZMod 2) V) :=
  @Finset.filter (Submodule (ZMod 2) V) (fun W ↦ W ∉ WEta f η₂)
    (Classical.decPred _) (WEta f η₁)

/-- Definitional unfolding of `diffWEta`. -/
theorem diffWEta_def {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    diffWEta f η₁ η₂ =
      @Finset.filter (Submodule (ZMod 2) V) (fun W ↦ W ∉ WEta f η₂)
        (Classical.decPred _) (WEta f η₁) := by
  rfl

/-- Membership characterization for `diffWEta`. -/
@[simp, grind =]
theorem mem_diffWEta {ℓ : ℕ} {f : Grassmannian (ZMod 2) ℓ V → ℝ} {η₁ η₂ : ℝ}
    {W : Submodule (ZMod 2) V} :
    W ∈ diffWEta f η₁ η₂ ↔ W ∈ WEta f η₁ ∧ W ∉ WEta f η₂ := by
  classical
  rw [diffWEta_def, Finset.filter_congr_decidable, Finset.mem_filter]

/-- Equivalence of `diffWEta` with `Finset.sdiff` when `[DecidableEq]` is available. -/
theorem diffWEta_eq_sdiff [DecidableEq (Submodule (ZMod 2) V)] {ℓ : ℕ}
    (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    diffWEta f η₁ η₂ = WEta f η₁ \ WEta f η₂ := by
  ext W
  simp only [mem_diffWEta, Finset.mem_sdiff]

/-- Subset inclusion `diffWEta f η₁ η₂ ⊆ WEta f η₁`. -/
theorem diffWEta_subset {ℓ : ℕ} (f : Grassmannian (ZMod 2) ℓ V → ℝ) (η₁ η₂ : ℝ) :
    diffWEta f η₁ η₂ ⊆ WEta f η₁ :=
  fun _ hW ↦ (mem_diffWEta.mp hW).1

end HeavyDifferenceSets

section CaseOneDisproofsAndRepairs

/-- Counterexample refuting the literal statement of Claim `claim:get_zoom_in_to_1`
(`main.tex:449-455`) at `f = 0` and `𝒳 = ∅` (all hypotheses hold, including `expect ⇑f ≤ 1/2`,
while `∃ x ∈ ∅` fails). -/
theorem claim_get_zoom_in_to_1_disproof :
    ¬ (∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {n ℓ : ℕ}, T ≤ ℓ → T ≤ n - ℓ →
        ∀ {f : Space (ZMod 2) (Fin n → ZMod 2) ℓ},
          (∀ L, f L = 0 ∨ f L = 1) → expect ⇑f ≤ 1 / 2 →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          ∀ (𝒳 : Finset (Fin n → ZMod 2)),
            𝒳 ⊆ XEta (⇑f) δ →
            (𝒳.card : ℝ) = ξ * expect ⇑f * (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ ℓ - 1)) →
            ∃ x ∈ 𝒳, 1 - δ ≤ muPoint (⇑f) x) := by
  intro h
  obtain ⟨T, ε, _, hT⟩ := h (δ := 1 / 2) (ξ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let ℓ := max T 2
  let n := 2 * ℓ
  have hex := hT (n := n) (ℓ := ℓ) (le_max_left _ _) (by omega)
    (f := (0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ)) (fun _ ↦ Or.inl rfl)
    (by
      rw [show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl, expect_zero]
      norm_num)
    (by
      rw [map_zero, sub_zero, show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl,
        l2Norm_zero, mul_zero])
    ∅ (Finset.empty_subset _)
    (by simp)
  exact absurd hex (by simp)

/-- Sharp repair of Claim `claim:get_zoom_in_to_1` (`main.tex:449-455`): adding `𝒳.Nonempty`
and replacing the exact cardinality equality with `≤`. -/
theorem zoom_in_points :
    ∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          ∀ (𝒳 : Finset V), 𝒳.Nonempty → 𝒳 ⊆ XEta (⇑f) δ →
            ξ * expect ⇑f *
                (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) / ((2 : ℝ) ^ ℓ - 1)) ≤
              (𝒳.card : ℝ) →
            ∃ x ∈ 𝒳, 1 - δ ≤ muPoint (⇑f) x := by
  classical
  intro δ ξ hδ0 _ hξ0 hξ1
  obtain ⟨ε₀, hε₀, T₀, habs⟩ := almost_constant_absolute hδ0
  let ε : ℝ := ε₀ * Real.sqrt ξ / 2
  have hε : 0 < ε := by positivity
  refine ⟨T₀ + 2, ε, hε, ?_⟩
  intro V _ _ _ ℓ hTℓ hTnℓ f hf_bool hf_proj 𝒳 h𝒳_ne h𝒳_sub h𝒳_size
  have hℓ : 2 ≤ ℓ := by omega
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := by omega
  have hX0 : ∀ x ∈ 𝒳, x ≠ 0 := fun x hx ↦ XEta_ne_zero (h𝒳_sub hx)
  by_cases hf0 : expect ⇑f = 0
  · exfalso
    obtain ⟨x, hx⟩ := h𝒳_ne
    have hzero := eq_zero_of_boolean_expect_eq_zero hℓn hf_bool hf0
    have hmu0 : muPoint (⇑f) x = 0 := by
      rw [muPoint_def]
      have hsum0 : ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
            x ∈ L.submodule), f L = 0 := Finset.sum_eq_zero fun L _ ↦ hzero L
      rw [hsum0, mul_zero]
    have hx_gt : δ < muPoint (⇑f) x := (mem_XEta.mp (h𝒳_sub hx)).2
    linarith
  · have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
    have hexp_pos : 0 < expect ⇑f := lt_of_le_of_ne (expect_nonneg hf_nn) (Ne.symm hf0)
    let p : ℝ := ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
    have hEZ : expect (zPoints (ℓ := ℓ) 𝒳) = (𝒳.card : ℝ) * p :=
      expect_zPoints (by omega) hℓn 𝒳 hX0
    have hEZ_ge : ξ * expect ⇑f ≤ expect (zPoints (ℓ := ℓ) 𝒳) := by
      rw [hEZ]
      have hmul := mul_le_mul_of_nonneg_right h𝒳_size hp_pos.le
      have hpinv : (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) / ((2 : ℝ) ^ ℓ - 1)) * p = 1 := by
        dsimp [p]; field_simp [show (2 : ℝ) ^ ℓ - 1 ≠ 0 by linarith,
          show (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 ≠ 0 by linarith]
      calc ξ * expect ⇑f = ξ * expect ⇑f * ((((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
            ((2 : ℝ) ^ ℓ - 1)) * p) := by rw [hpinv, mul_one]
        _ = ξ * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
            ((2 : ℝ) ^ ℓ - 1)) * p := by ring
        _ ≤ (𝒳.card : ℝ) * p := hmul
    have havg_eq : (𝒳.card : ℝ)⁻¹ *
        ∑ x ∈ 𝒳, muPoint (fun L ↦ |f L - projLeOne ℓ f L|) x =
        (expect (zPoints (ℓ := ℓ) 𝒳))⁻¹ *
          expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * |f L - projLeOne ℓ f L|) := by
      have hcard_ne : (𝒳.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h𝒳_ne.card_pos).ne'
      have havg_num : ∑ x ∈ 𝒳, expect (fun L ↦ |f L - projLeOne ℓ f L| *
          pointIndicator (F := ZMod 2) x ℓ L) =
          expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * |f L - projLeOne ℓ f L|) := by
        rw [← expect_sum_finset]; congr 1; ext L; rw [zPoints_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hmu_each : ∑ x ∈ 𝒳, expect (fun L ↦ |f L - projLeOne ℓ f L| *
          pointIndicator (F := ZMod 2) x ℓ L) =
          p * ∑ x ∈ 𝒳, muPoint (fun L ↦ |f L - projLeOne ℓ f L|) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx ↦
          expect_mul_pointIndicator (by omega) hℓn (fun L ↦ |f L - projLeOne ℓ f L|) (hX0 x hx)
      rw [havg_num] at hmu_each
      rw [hEZ]
      field_simp [hcard_ne, hp_pos.ne']
      linarith
    obtain ⟨x, hx𝒳, hx_le⟩ := exists_mem_avg_le_of_second_moment hℓn hξ0 hξ1 hε₀ rfl
      hf_bool hexp_pos hf_proj 𝒳 h𝒳_ne (zPoints (ℓ := ℓ) 𝒳) hEZ_ge
      (second_moment_points hℓn 𝒳 hX0) (fun x ↦ muPoint (fun L ↦ |f L - projLeOne ℓ f L|) x)
      havg_eq
    have hx0 : x ≠ 0 := hX0 x hx𝒳
    obtain ⟨B, hxB⟩ := Submodule.exists_isCompl (ZMod 2 ∙ x)
    let _ : Fintype B := Fintype.ofFinite B
    have hB_dim : Module.finrank (ZMod 2) B + 1 = Module.finrank (ZMod 2) V := by
      have hmod := Submodule.finrank_add_eq_of_isCompl hxB
      rw [finrank_span_singleton hx0] at hmod; omega
    let lift : Grassmannian (ZMod 2) (ℓ - 1) B → Grassmannian (ZMod 2) ℓ V := fun L' ↦
      ⟨(ZMod 2 ∙ x) ⊔ L'.submodule.map B.subtype, Module.Finite.of_finite, by
        have hdisj : (ZMod 2 ∙ x) ⊓ L'.submodule.map B.subtype = ⊥ := by
          rw [eq_bot_iff]; intro v hv
          obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
          obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv2
          exact Submodule.disjoint_def.mp hxB.disjoint _ hv1 u.2
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ x)
          (L'.submodule.map B.subtype)
        have hmap : Module.finrank (ZMod 2) ↥(L'.submodule.map B.subtype) = ℓ - 1 := by
          rw [← LinearEquiv.finrank_eq (L'.submodule.equivMapOfInjective B.subtype
            B.injective_subtype), L'.finrank_submodule]
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx0, hmap] at hmod; omega⟩
    have hlift_inj : Function.Injective lift := fun L₁ L₂ h ↦ by
      have h1 : L₁.submodule.map B.subtype ≤ B := fun v hv ↦ by
        obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv; exact u.2
      have h2 : L₂.submodule.map B.subtype ≤ B := fun v hv ↦ by
        obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv; exact u.2
      have hinf := congrArg (· ⊓ B) (congrArg Grassmannian.submodule h)
      change ((ZMod 2 ∙ x) ⊔ L₁.submodule.map B.subtype) ⊓ B =
          ((ZMod 2 ∙ x) ⊔ L₂.submodule.map B.subtype) ⊓ B at hinf
      rw [sup_comm (ZMod 2 ∙ x), sup_comm (ZMod 2 ∙ x),
        sup_inf_assoc_of_le (ZMod 2 ∙ x) h1, sup_inf_assoc_of_le (ZMod 2 ∙ x) h2,
        hxB.disjoint.eq_bot, sup_bot_eq, sup_bot_eq] at hinf
      exact Grassmannian.ext (Submodule.map_injective_of_injective B.injective_subtype hinf)
    have hbij : Set.BijOn lift Set.univ {L : Grassmannian (ZMod 2) ℓ V | x ∈ L.submodule} := by
      refine ⟨fun L' _ ↦ Submodule.mem_sup_left (Submodule.mem_span_singleton_self x),
        hlift_inj.injOn, fun L hL ↦ ?_⟩
      let L' : Submodule (ZMod 2) B := L.submodule.comap B.subtype
      have hL_eq : (ZMod 2 ∙ x) ⊔ L'.map B.subtype = L.submodule := by
        refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hL)
          (Submodule.map_comap_le _ _)) fun v hvL ↦ ?_
        have hv_top : v ∈ (ZMod 2 ∙ x) ⊔ B := by rw [codisjoint_iff.mp hxB.codisjoint]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv_top
        have haL : a ∈ L.submodule := (Submodule.span_singleton_le_iff_mem _ _).mpr hL ha
        exact Submodule.mem_sup.mpr ⟨a, ha, b, Submodule.mem_map.mpr
          ⟨⟨b, hb⟩, by
            change b ∈ L.submodule
            have hsub := Submodule.sub_mem _ hvL haL
            rwa [add_sub_cancel_left] at hsub, rfl⟩, rfl⟩
      have hdisj : (ZMod 2 ∙ x) ⊓ L'.map B.subtype = ⊥ := by
        rw [eq_bot_iff]; intro v hv
        obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
        obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv2
        exact Submodule.disjoint_def.mp hxB.disjoint _ hv1 u.2
      have hdim_L' : Module.finrank (ZMod 2) L' = ℓ - 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ x) (L'.map B.subtype)
        have hmap : Module.finrank (ZMod 2) ↥(L'.map B.subtype) = Module.finrank (ZMod 2) L' :=
          (LinearEquiv.finrank_eq (L'.equivMapOfInjective B.subtype B.injective_subtype)).symm
        rw [hL_eq, L.finrank_submodule, hdisj, finrank_bot, add_zero,
          finrank_span_singleton hx0, hmap] at hmod; omega
      exact ⟨⟨L', Module.Finite.of_finite, hdim_L'⟩, Set.mem_univ _, Grassmannian.ext hL_eq⟩
    let eqv := hbij.equiv lift
    let eqv' : Grassmannian (ZMod 2) (ℓ - 1) B ≃
        {L : Grassmannian (ZMod 2) ℓ V //
          L ∈ Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule} :=
      (Equiv.Set.univ _).symm.trans (eqv.trans (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
         fun h ↦ (Finset.mem_filter.mp h).2⟩))
    let fx : Space (ZMod 2) B (ℓ - 1) := WithLp.toLp 2 fun L' ↦ f (lift L')
    let gx : Space (ZMod 2) B (ℓ - 1) := WithLp.toLp 2 fun L' ↦ projLeOne ℓ f (lift L')
    have hcard_eq : Fintype.card (Grassmannian (ZMod 2) (ℓ - 1) B) =
        (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule).card := by
      rw [← Finset.card_univ, ← Fintype.card_coe (Finset.univ.filter _)]
      exact Fintype.card_congr eqv'
    have hsum_eq : ∀ u : Grassmannian (ZMod 2) ℓ V → ℝ,
        ∑ L' : Grassmannian (ZMod 2) (ℓ - 1) B, u (lift L') =
          ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦ x ∈ L.submodule), u L :=
      fun u ↦ by
        rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
        exact Fintype.sum_equiv eqv' (fun L' ↦ u (lift L')) (fun L ↦ u L.1) fun _ ↦ rfl
    have hl1_fx : l1Norm ⇑(fx - gx) ≤ ε₀ := by
      have heq : l1Norm ⇑(fx - gx) = muPoint (fun L ↦ |f L - projLeOne ℓ f L|) x := by
        rw [l1Norm_def, expect_def, muPoint_def, hcard_eq]; congr 1
        exact hsum_eq fun L ↦ |f L - projLeOne ℓ f L|
      rwa [heq]
    have hexp_fx : expect ⇑fx = muPoint (⇑f) x := by
      rw [expect_def, muPoint_def, hcard_eq]; congr 1; exact hsum_eq ⇑f
    have hdich := habs (V := B) (ℓ := ℓ - 1) (by omega) (by omega) (fun _ ↦ hf_bool _)
      (pointRestrict_mem_inclSubspace_one hℓ hxB lift (fun _ ↦ rfl) (projLeOne_mem f)) hl1_fx
    rw [hexp_fx] at hdich
    have hx_gt : δ < muPoint (⇑f) x := (mem_XEta.mp (h𝒳_sub hx𝒳)).2
    exact ⟨x, hx𝒳, hdich.resolve_left (by linarith)⟩

/-- Counterexample refuting the literal statement of Claim `claim:get_zoom_ot_to_1`
(`main.tex:486-492`) at `f = 0` and `𝒲 = ∅`. -/
theorem claim_get_zoom_ot_to_1_disproof :
    ¬ (∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {n ℓ : ℕ}, T ≤ ℓ → T ≤ n - ℓ →
        ∀ {f : Space (ZMod 2) (Fin n → ZMod 2) ℓ},
          (∀ L, f L = 0 ∨ f L = 1) → expect ⇑f ≤ 1 / 2 →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          ∀ (𝒲 : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
            𝒲 ⊆ WEta (⇑f) δ →
            (𝒲.card : ℝ) = ξ * expect ⇑f * (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ (n - ℓ) - 1)) →
            ∃ W ∈ 𝒲, 1 - δ ≤ muHyperplane (⇑f) W) := by
  intro h
  obtain ⟨T, ε, _, hT⟩ := h (δ := 1 / 2) (ξ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let ℓ := max T 2
  let n := 2 * ℓ
  have hex := hT (n := n) (ℓ := ℓ) (le_max_left _ _) (by omega)
    (f := (0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ)) (fun _ ↦ Or.inl rfl)
    (by
      rw [show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl, expect_zero]
      norm_num)
    (by
      rw [map_zero, sub_zero, show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl,
        l2Norm_zero, mul_zero])
    ∅ (Finset.empty_subset _)
    (by simp)
  exact absurd hex (by simp)

/-- Sharp repair of Claim `claim:get_zoom_ot_to_1` (`main.tex:486-492`): adding `𝒲.Nonempty`
and replacing the exact cardinality equality with `≤`. -/
theorem zoom_in_hyperplanes :
    ∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          ∀ (𝒲 : Finset (Submodule (ZMod 2) V)), 𝒲.Nonempty → 𝒲 ⊆ WEta (⇑f) δ →
            ξ * expect ⇑f *
                (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
                  ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) ≤
              (𝒲.card : ℝ) →
            ∃ W ∈ 𝒲, 1 - δ ≤ muHyperplane (⇑f) W := by
  classical
  intro δ ξ hδ0 _ hξ0 hξ1
  obtain ⟨ε₀, hε₀, T₀, habs⟩ := almost_constant_absolute hδ0
  let ε : ℝ := ε₀ * Real.sqrt ξ / 2
  have hε : 0 < ε := by positivity
  refine ⟨T₀ + 2, ε, hε, ?_⟩
  intro V _ _ _ ℓ hTℓ hTnℓ f hf_bool hf_proj 𝒲 h𝒲_ne h𝒲_sub h𝒲_size
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := by omega
  have hW_dim : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V :=
    fun W hW ↦ WEta_finrank (h𝒲_sub hW)
  by_cases hf0 : expect ⇑f = 0
  · exfalso
    obtain ⟨W, hW⟩ := h𝒲_ne
    have hzero := eq_zero_of_boolean_expect_eq_zero hℓn hf_bool hf0
    have hmu0 : muHyperplane (⇑f) W = 0 := by
      rw [muHyperplane_def]
      have hsum0 : ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦
            L.submodule ≤ W), f L = 0 := Finset.sum_eq_zero fun L _ ↦ hzero L
      rw [hsum0, mul_zero]
    have hW_gt : δ < muHyperplane (⇑f) W := (mem_WEta.mp (h𝒲_sub hW)).2
    linarith
  · have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
    have hexp_pos : 0 < expect ⇑f := lt_of_le_of_ne (expect_nonneg hf_nn) (Ne.symm hf0)
    let q : ℝ := ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
    have h2nl : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hEZ : expect (zHyperplanes (ℓ := ℓ) 𝒲) = (𝒲.card : ℝ) * q :=
      expect_zHyperplanes hℓn 𝒲 hW_dim
    have hEZ_ge : ξ * expect ⇑f ≤ expect (zHyperplanes (ℓ := ℓ) 𝒲) := by
      rw [hEZ]
      have hmul := mul_le_mul_of_nonneg_right h𝒲_size hq_pos.le
      have hqinv : (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) * q = 1 := by
        dsimp [q]; field_simp [show (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1 ≠ 0 by linarith,
          show (2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1 ≠ 0 by linarith]
      calc ξ * expect ⇑f = ξ * expect ⇑f * ((((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
            ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) * q) := by rw [hqinv, mul_one]
        _ = ξ * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
            ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) * q := by ring
        _ ≤ (𝒲.card : ℝ) * q := hmul
    have havg_eq : (𝒲.card : ℝ)⁻¹ *
        ∑ W ∈ 𝒲, muHyperplane (fun L ↦ |f L - projLeOne ℓ f L|) W =
        (expect (zHyperplanes (ℓ := ℓ) 𝒲))⁻¹ *
          expect (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * |f L - projLeOne ℓ f L|) := by
      have hcard_ne : (𝒲.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr h𝒲_ne.card_pos).ne'
      have havg_num : ∑ W ∈ 𝒲, expect (fun L ↦ |f L - projLeOne ℓ f L| *
          hyperplaneIndicator (F := ZMod 2) W ℓ L) =
          expect (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * |f L - projLeOne ℓ f L|) := by
        rw [← expect_sum_finset]; congr 1; ext L; rw [zHyperplanes_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun W _ ↦ by ring
      have hmu_each : ∑ W ∈ 𝒲, expect (fun L ↦ |f L - projLeOne ℓ f L| *
          hyperplaneIndicator (F := ZMod 2) W ℓ L) =
          q * ∑ W ∈ 𝒲, muHyperplane (fun L ↦ |f L - projLeOne ℓ f L|) W := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun W hW ↦
          expect_mul_hyperplaneIndicator hℓn (fun L ↦ |f L - projLeOne ℓ f L|) (hW_dim W hW)
      rw [havg_num] at hmu_each
      rw [hEZ]
      field_simp [hcard_ne, hq_pos.ne']
      linarith
    obtain ⟨W, hW𝒲, hW_le⟩ := exists_mem_avg_le_of_second_moment hℓn hξ0 hξ1 hε₀ rfl
      hf_bool hexp_pos hf_proj 𝒲 h𝒲_ne (zHyperplanes (ℓ := ℓ) 𝒲) hEZ_ge
      (second_moment_hyperplanes hℓn 𝒲 hW_dim)
      (fun W ↦ muHyperplane (fun L ↦ |f L - projLeOne ℓ f L|) W) havg_eq
    let _ : Fintype W := Fintype.ofFinite W
    have hW_dim' := hW_dim W hW𝒲
    let lift : Grassmannian (ZMod 2) ℓ W → Grassmannian (ZMod 2) ℓ V := fun L' ↦
      ⟨L'.submodule.map W.subtype, Module.Finite.of_finite, by
        rw [← LinearEquiv.finrank_eq (L'.submodule.equivMapOfInjective W.subtype
          W.injective_subtype), L'.finrank_submodule]⟩
    have hlift_inj : Function.Injective lift := fun L₁ L₂ h ↦ Grassmannian.ext
      (Submodule.map_injective_of_injective W.injective_subtype (congrArg Grassmannian.submodule h))
    have hbij : Set.BijOn lift Set.univ {L : Grassmannian (ZMod 2) ℓ V | L.submodule ≤ W} := by
      refine ⟨fun L' _ ↦ fun v hv ↦ ?_, hlift_inj.injOn, fun L hLW ↦ ?_⟩
      · obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hv; exact u.2
      · let L' : Submodule (ZMod 2) W := L.submodule.comap W.subtype
        have hL_eq : L'.map W.subtype = L.submodule := Submodule.map_comap_eq_of_le (by
          simpa [Submodule.range_subtype] using hLW)
        have hdim_L' : Module.finrank (ZMod 2) L' = ℓ := by
          rw [← L.finrank_submodule, ← hL_eq]
          exact LinearEquiv.finrank_eq (L'.equivMapOfInjective W.subtype W.injective_subtype)
        exact ⟨⟨L', Module.Finite.of_finite, hdim_L'⟩, Set.mem_univ _, Grassmannian.ext hL_eq⟩
    let eqv := hbij.equiv lift
    let eqv' : Grassmannian (ZMod 2) ℓ W ≃
        {L : Grassmannian (ZMod 2) ℓ V //
          L ∈ Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W} :=
      (Equiv.Set.univ _).symm.trans (eqv.trans (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
         fun h ↦ (Finset.mem_filter.mp h).2⟩))
    let fW : Space (ZMod 2) W ℓ := WithLp.toLp 2 fun L' ↦ f (lift L')
    let gW : Space (ZMod 2) W ℓ := WithLp.toLp 2 fun L' ↦ projLeOne ℓ f (lift L')
    have hcard_eq : Fintype.card (Grassmannian (ZMod 2) ℓ W) =
        (Finset.univ.filter fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W).card := by
      rw [← Finset.card_univ, ← Fintype.card_coe (Finset.univ.filter _)]
      exact Fintype.card_congr eqv'
    have hsum_eq : ∀ u : Grassmannian (ZMod 2) ℓ V → ℝ,
        ∑ L' : Grassmannian (ZMod 2) ℓ W, u (lift L') =
          ∑ L ∈ Finset.univ.filter (fun L : Grassmannian (ZMod 2) ℓ V ↦ L.submodule ≤ W), u L :=
      fun u ↦ by
        rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
        exact Fintype.sum_equiv eqv' (fun L' ↦ u (lift L')) (fun L ↦ u L.1) fun _ ↦ rfl
    have hl1_fW : l1Norm ⇑(fW - gW) ≤ ε₀ := by
      have heq : l1Norm ⇑(fW - gW) = muHyperplane (fun L ↦ |f L - projLeOne ℓ f L|) W := by
        rw [l1Norm_def, expect_def, muHyperplane_def, hcard_eq]; congr 1
        exact hsum_eq fun L ↦ |f L - projLeOne ℓ f L|
      rwa [heq]
    have hexp_fW : expect ⇑fW = muHyperplane (⇑f) W := by
      rw [expect_def, muHyperplane_def, hcard_eq]; congr 1; exact hsum_eq ⇑f
    have hdich := habs (V := W) (ℓ := ℓ) (by omega) (by omega) (fun _ ↦ hf_bool _)
      (hyperplaneRestrict_mem_inclSubspace_one (by omega) lift (fun _ ↦ rfl) (projLeOne_mem f))
      hl1_fW
    rw [hexp_fW] at hdich
    have hW_gt : δ < muHyperplane (⇑f) W := (mem_WEta.mp (h𝒲_sub hW𝒲)).2
    exact ⟨W, hW𝒲, hdich.resolve_left (by linarith)⟩

/-- Counterexample refuting the literal strict inequality of Lemma `lem:most_are_close_to_1`
(`main.tex:511-519`) at `f = 0` (`0 < 0` is false). -/
theorem lem_most_are_close_to_1_disproof :
    ¬ (∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {n ℓ : ℕ}, T ≤ ℓ → T ≤ n - ℓ →
        ∀ {f : Space (ZMod 2) (Fin n → ZMod 2) ℓ},
          (∀ L, f L = 0 ∨ f L = 1) → expect ⇑f ≤ 1 / 2 →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          (((diffXEta (⇑f) δ (1 - 2 * δ)).card : ℝ) <
              ξ * expect ⇑f * (2 : ℝ) ^ (n - ℓ) ∧
           ((diffWEta (⇑f) δ (1 - 2 * δ)).card : ℝ) <
              ξ * expect ⇑f * (2 : ℝ) ^ ℓ)) := by
  intro h
  obtain ⟨T, ε, _, hT⟩ := h (δ := 1 / 4) (ξ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let ℓ := max T 2
  let n := 2 * ℓ
  have hc := hT (n := n) (ℓ := ℓ) (le_max_left _ _) (by omega)
    (f := (0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ)) (fun _ ↦ Or.inl rfl)
    (by
      rw [show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl, expect_zero]
      norm_num)
    (by
      rw [map_zero, sub_zero, show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl,
        l2Norm_zero, mul_zero])
  have hex0 : expect ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 :=
    by rw [show ⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ) = 0 from rfl, expect_zero]
  rw [hex0, mul_zero, zero_mul] at hc
  linarith [hc.1, show (0 : ℝ) ≤
      ((diffXEta (⇑(0 : Space (ZMod 2) (Fin n → ZMod 2) ℓ)) (1 / 4)
        (1 - 2 * (1 / 4))).card : ℝ) from Nat.cast_nonneg _]

/-- Power ratio bound `(2^n - 1) / (2^k - 1) ≤ 2 * 2^(n - k)` for `1 ≤ k ≤ n`. -/
theorem pow_sub_one_div_le_two_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ k - 1) ≤ 2 * (2 : ℝ) ^ (n - k) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  rw [div_le_iff₀ hk_pos]
  have hpow : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have hle : (2 : ℝ) ^ (n - k + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow1 : (2 : ℝ) ^ (n - k + 1) = 2 * (2 : ℝ) ^ (n - k) := by rw [pow_succ']
  nlinarith

/-- Sharp repair of Lemma `lem:most_are_close_to_1` (`main.tex:511-519`): the non-strict bounds
hold for every Boolean function (including $f \equiv 0$). -/
theorem most_are_close_to_1 :
    ∀ {δ ξ : ℝ}, 0 < δ → δ < 1 → 0 < ξ → ξ < 1 →
      ∃ T : ℕ, ∃ ε > 0, ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          l2Norm ⇑(f - projLeOne ℓ f) ≤ ε * l2Norm ⇑f →
          ((diffXEta (⇑f) δ (1 - 2 * δ)).card : ℝ) ≤
              ξ * expect ⇑f * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) ∧
          ((diffWEta (⇑f) δ (1 - 2 * δ)).card : ℝ) ≤
              ξ * expect ⇑f * (2 : ℝ) ^ ℓ := by
  intro δ ξ hδ0 hδ1 hξ0 hξ1
  obtain ⟨T₁, ε₁, hε₁, hpt⟩ := zoom_in_points hδ0 hδ1 (by linarith : 0 < ξ / 2)
    (by linarith : ξ / 2 < 1)
  obtain ⟨T₂, ε₂, hε₂, hhyp⟩ := zoom_in_hyperplanes hδ0 hδ1 (by linarith : 0 < ξ / 2)
    (by linarith : ξ / 2 < 1)
  refine ⟨max (max T₁ T₂) 2, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro V _ _ _ ℓ hTℓ hTnℓ f hf_bool hf_proj
  have hℓ : 2 ≤ ℓ := le_trans (le_max_right _ _) hTℓ
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := by omega
  have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith
  have hexp_nn : 0 ≤ expect ⇑f := expect_nonneg hf_nn
  constructor
  · by_contra hgt; push Not at hgt
    let S := diffXEta (⇑f) δ (1 - 2 * δ)
    have hS_ne : S.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hgt))
    have hrat := pow_sub_one_div_le_two_pow (n := Module.finrank (ZMod 2) V) (k := ℓ)
      (by omega) hℓn
    have hS_size : (ξ / 2) * expect ⇑f *
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) / ((2 : ℝ) ^ ℓ - 1)) ≤ (S.card : ℝ) := by
      calc (ξ / 2) * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) / ((2 : ℝ) ^ ℓ - 1))
          ≤ (ξ / 2) * expect ⇑f * (2 * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = ξ * expect ⇑f * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by ring
        _ ≤ (S.card : ℝ) := hgt.le
    obtain ⟨x, hxS, hx_mu⟩ := hpt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTℓ)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTnℓ) hf_bool
      (hf_proj.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (l2Norm_nonneg _)))
      S hS_ne (diffXEta_subset _ _ _) hS_size
    have hx_not : x ∉ XEta (⇑f) (1 - 2 * δ) := (mem_diffXEta.mp hxS).2
    have hx0 : x ≠ 0 := XEta_ne_zero (diffXEta_subset _ _ _ hxS)
    have hle : muPoint (⇑f) x ≤ 1 - 2 * δ := by
      by_contra hlt; push Not at hlt; exact hx_not (mem_XEta.mpr ⟨hx0, hlt⟩)
    linarith
  · by_contra hgt; push Not at hgt
    let S := diffWEta (⇑f) δ (1 - 2 * δ)
    have hS_ne : S.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hgt))
    have hrat := pow_sub_one_div_le_two_pow (n := Module.finrank (ZMod 2) V)
      (k := Module.finrank (ZMod 2) V - ℓ) (by omega) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hℓn] at hrat
    have hS_size : (ξ / 2) * expect ⇑f *
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) ≤ (S.card : ℝ) := by
      calc (ξ / 2) * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
            ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1))
          ≤ (ξ / 2) * expect ⇑f * (2 * (2 : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = ξ * expect ⇑f * (2 : ℝ) ^ ℓ := by ring
        _ ≤ (S.card : ℝ) := hgt.le
    obtain ⟨W, hWS, hW_mu⟩ := hhyp (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTℓ)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTnℓ) hf_bool
      (hf_proj.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (l2Norm_nonneg _)))
      S hS_ne (diffWEta_subset _ _ _) hS_size
    have hW_not : W ∉ WEta (⇑f) (1 - 2 * δ) := (mem_diffWEta.mp hWS).2
    have hWdim := WEta_finrank (diffWEta_subset _ _ _ hWS)
    have hle : muHyperplane (⇑f) W ≤ 1 - 2 * δ := by
      by_contra hlt; push Not at hlt; exact hW_not (mem_WEta.mpr ⟨hWdim, hlt⟩)
    linarith

end CaseOneDisproofsAndRepairs

section TrivialSizeBounds

/-- Exact probability-scaled upper bound on $|\mathcal{X}_{1 - 2\delta}(f)|$ for `E[f] ≤ 1/2`
and `δ ≤ 1/8` (`main.tex:537-545`). -/
theorem card_XEta_mul_prob_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ Module.finrank (ZMod 2) V) {f : Space (ZMod 2) V ℓ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hhalf : expect ⇑f ≤ 1 / 2) {δ : ℝ} (hδ : δ ≤ 1 / 8) :
    ((XEta (⇑f) (1 - 2 * δ)).card : ℝ) *
        (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) ≤
      16 * expect ⇑f := by
  classical
  let 𝒳 := XEta (⇑f) (1 - 2 * δ)
  have hX0 : ∀ x ∈ 𝒳, x ≠ 0 := fun _ hx ↦ XEta_ne_zero hx
  let p : ℝ := ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
  have hEZ : expect (zPoints (ℓ := ℓ) 𝒳) = (𝒳.card : ℝ) * p := expect_zPoints hℓ hℓn 𝒳 hX0
  have hp_nn : 0 ≤ p := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hlow : (1 - 2 * δ) * expect (zPoints (ℓ := ℓ) 𝒳) ≤
      expect (fun L ↦ f L * zPoints (ℓ := ℓ) 𝒳 L) := by
    have hsum_pts : expect (fun L ↦ f L * zPoints (ℓ := ℓ) 𝒳 L) =
        ∑ x ∈ 𝒳, expect (fun L ↦ f L * pointIndicator (F := ZMod 2) x ℓ L) := by
      rw [← expect_sum_finset]; congr 1; ext L; rw [zPoints_def, Finset.mul_sum]
    have hmu_sum : expect (fun L ↦ f L * zPoints (ℓ := ℓ) 𝒳 L) = p * ∑ x ∈ 𝒳, muPoint (⇑f) x := by
      rw [hsum_pts, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ expect_mul_pointIndicator hℓ hℓn ⇑f (hX0 x hx)
    have hge : (𝒳.card : ℝ) * (1 - 2 * δ) ≤ ∑ x ∈ 𝒳, muPoint (⇑f) x := by
      calc (𝒳.card : ℝ) * (1 - 2 * δ) = ∑ _x ∈ 𝒳, (1 - 2 * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ 𝒳, muPoint (⇑f) x := Finset.sum_le_sum fun x hx ↦ (mem_XEta.mp hx).2.le
    rw [hmu_sum, hEZ]
    calc (1 - 2 * δ) * ((𝒳.card : ℝ) * p) = p * ((𝒳.card : ℝ) * (1 - 2 * δ)) := by ring
      _ ≤ p * ∑ x ∈ 𝒳, muPoint (⇑f) x := mul_le_mul_of_nonneg_left hge hp_nn
  rw [← hEZ]
  exact card_mul_prob_le_of_second_moment hf_bool hhalf hδ (zPoints (ℓ := ℓ) 𝒳)
    (fun L ↦ zPoints_nonneg 𝒳 L) hlow (second_moment_points hℓn 𝒳 hX0)

/-- Exact probability-scaled upper bound on $|\mathcal{W}_{1 - 2\delta}(f)|$ for `E[f] ≤ 1/2`
and `δ ≤ 1/8` (`main.tex:537-545`). -/
theorem card_WEta_mul_prob_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓn : ℓ < Module.finrank (ZMod 2) V) {f : Space (ZMod 2) V ℓ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hhalf : expect ⇑f ≤ 1 / 2) {δ : ℝ} (hδ : δ ≤ 1 / 8) :
    ((WEta (⇑f) (1 - 2 * δ)).card : ℝ) *
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) ≤
      16 * expect ⇑f := by
  classical
  let 𝒲 := WEta (⇑f) (1 - 2 * δ)
  have hW_dim : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V :=
    fun _ hW ↦ WEta_finrank hW
  let q : ℝ := ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
    ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
  have hEZ : expect (zHyperplanes (ℓ := ℓ) 𝒲) = (𝒲.card : ℝ) * q :=
    expect_zHyperplanes hℓn.le 𝒲 hW_dim
  have hq_nn : 0 ≤ q := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hlow : (1 - 2 * δ) * expect (zHyperplanes (ℓ := ℓ) 𝒲) ≤
      expect (fun L ↦ f L * zHyperplanes (ℓ := ℓ) 𝒲 L) := by
    have hsum_hyp : expect (fun L ↦ f L * zHyperplanes (ℓ := ℓ) 𝒲 L) =
        ∑ W ∈ 𝒲, expect (fun L ↦ f L * hyperplaneIndicator (F := ZMod 2) W ℓ L) := by
      rw [← expect_sum_finset]; congr 1; ext L; rw [zHyperplanes_def, Finset.mul_sum]
    have hmu_sum : expect (fun L ↦ f L * zHyperplanes (ℓ := ℓ) 𝒲 L) =
        q * ∑ W ∈ 𝒲, muHyperplane (⇑f) W := by
      rw [hsum_hyp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun W hW ↦ expect_mul_hyperplaneIndicator hℓn.le ⇑f (hW_dim W hW)
    have hge : (𝒲.card : ℝ) * (1 - 2 * δ) ≤ ∑ W ∈ 𝒲, muHyperplane (⇑f) W := by
      calc (𝒲.card : ℝ) * (1 - 2 * δ) = ∑ _W ∈ 𝒲, (1 - 2 * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ W ∈ 𝒲, muHyperplane (⇑f) W := Finset.sum_le_sum fun W hW ↦ (mem_WEta.mp hW).2.le
    rw [hmu_sum, hEZ]
    calc (1 - 2 * δ) * ((𝒲.card : ℝ) * q) = q * ((𝒲.card : ℝ) * (1 - 2 * δ)) := by ring
      _ ≤ q * ∑ W ∈ 𝒲, muHyperplane (⇑f) W := mul_le_mul_of_nonneg_left hge hq_nn
  rw [← hEZ]
  exact card_mul_prob_le_of_second_moment hf_bool hhalf hδ (zHyperplanes (ℓ := ℓ) 𝒲)
    (fun L ↦ zHyperplanes_nonneg 𝒲 L) hlow (second_moment_hyperplanes hℓn.le 𝒲 hW_dim)

/-- Upper bounds on heavy point and hyperplane sets (`\label{lem:trivial_upper_bound_on_sizes}`,
`main.tex:528-546`). -/
theorem card_XEta_WEta_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V) {f : Space (ZMod 2) V ℓ}
    (hf_bool : ∀ L, f L = 0 ∨ f L = 1) (hhalf : expect ⇑f ≤ 1 / 2) {δ : ℝ} (hδ : δ ≤ 1 / 8) :
    ((XEta (⇑f) (1 - 2 * δ)).card : ℝ) ≤
        32 * expect ⇑f * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) ∧
      ((WEta (⇑f) (1 - 2 * δ)).card : ℝ) ≤ 32 * expect ⇑f * (2 : ℝ) ^ ℓ := by
  have hp_pos : (0 : ℝ) < ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_pos (by linarith) (by linarith)
  have hq_pos : (0 : ℝ) < ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_pos (by linarith) (by linarith)
  have hX := card_XEta_mul_prob_le hℓ hℓn.le hf_bool hhalf hδ
  have hW := card_WEta_mul_prob_le hℓn hf_bool hhalf hδ
  have hX_div : ((XEta (⇑f) (1 - 2 * δ)).card : ℝ) ≤
      16 * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) / ((2 : ℝ) ^ ℓ - 1)) := by
    rw [← le_div_iff₀ hp_pos, div_div_eq_mul_div, mul_div_assoc] at hX
    exact hX
  have hW_div : ((WEta (⇑f) (1 - 2 * δ)).card : ℝ) ≤
      16 * expect ⇑f * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) /
        ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1)) := by
    rw [← le_div_iff₀ hq_pos, div_div_eq_mul_div, mul_div_assoc] at hW
    exact hW
  have hf_nn : 0 ≤ expect ⇑f := expect_nonneg fun L ↦ by rcases hf_bool L with h | h <;> linarith
  have hrat1 := pow_sub_one_div_le_two_pow hℓ hℓn.le
  have hrat2 := pow_sub_one_div_le_two_pow (n := Module.finrank (ZMod 2) V)
    (k := Module.finrank (ZMod 2) V - ℓ) (by omega) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hℓn.le] at hrat2
  exact ⟨hX_div.trans (by nlinarith), hW_div.trans (by nlinarith)⟩

end TrivialSizeBounds

end Papers.arxiv_2608_11320
