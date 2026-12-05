
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.IrredundantFacets

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Ridge Incidence and Restricted Tower Sum

Formalizes the restricted tower sum lemma from Section 3 (Lemma line 183) of Travis Dillon's
note *Small lattice polytopes have few vertices* (`arXiv:2606.30856`):

- **Ridge incidence (`inter_eq_of_isKFace_sub_two`, `card_facets_containing_ridge_le_two`,
  `exists_other_facet_of_ridge`)**: in a full-dimensional polytope `P ⊆ V` (`finrank ℝ V = m ≥ 2`),
  every `(m - 2)`-face (ridge) `R` contained in a facet `F` is contained in a unique second facet
  `F' ≠ F` of `P`, and `vectorSpan ℝ F ⊓ vectorSpan ℝ F' = vectorSpan ℝ R`.
- **Restricted tower sum (`sum_towers_restricted_ge`)**: if the first `r` facet normals
  `h 0, …, h (r - 1)` lie in a proper subspace of `ℝ^d`, then
  `towerCount d P ≤ d * ∑ i with r ≤ i.val, towerCount (d - 1) (F i)`.

## Main declarations

- `Papers.«arxiv-2606.30856».sum_towers_restricted_ge`

## Source correspondence

- `main.tex`:
  - Section 3 (Lemma line 183, lines 183–202): `sum_towers_restricted_ge`.
-/

@[expose] public section

open Convex Finset Module Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2606_30856

section RestrictedTowerSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma inter_eq_of_isKFace_sub_two {m : ℕ} (hm : 2 ≤ m)
    {P F₁ F₂ R : Set V} (hP : IsPolytope P) (hdim : affineDim P = m)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hFne : F₁ ≠ F₂)
    (hR : IsKFace P (m - 2) R) (hRF₁ : R ⊆ F₁) (hRF₂ : R ⊆ F₂) :
    F₁ ∩ F₂ = R := by
  refine Subset.antisymm ?_ (Set.subset_inter hRF₁ hRF₂)
  have hF₁_poly : IsPolytope F₁ := hP.of_isFace hF₁.1
  have hinter_face : IsFace F₁ (F₁ ∩ F₂) := by
    rw [Set.inter_comm]
    exact (hF₂.1.inter hF₁.1).mono hF₁.1.subset Set.inter_subset_right
  have hinter_ne : F₁ ∩ F₂ ≠ F₁ := fun heq ↦ by
    have hsub : F₁ ⊆ F₂ := Set.inter_eq_left.mp heq
    have hd1 := hF₁.2.2.2
    have hd2 := hF₂.2.2.2
    rw [hdim] at hd1 hd2
    have hlt := affineDim_lt_of_isFace_ne (hP.of_isFace hF₂.1).convex
      (hF₁.1.mono hF₂.1.subset hsub) hF₁.2.1 hFne
    omega
  have hlt1 := affineDim_lt_of_isFace_ne hF₁_poly.convex hinter_face
    (hR.2.1.mono (Set.subset_inter hRF₁ hRF₂)) hinter_ne
  have hdF₁ := hF₁.2.2.2
  rw [hdim] at hdF₁
  have hdR := hR.2.2
  by_contra hnot_sub
  have hR_ne : R ≠ F₁ ∩ F₂ := fun h ↦ hnot_sub (h ▸ Subset.rfl)
  have hlt2 := affineDim_lt_of_isFace_ne (hF₁_poly.of_isFace hinter_face).convex
    (hR.1.mono (hF₁.1.subset.trans' Set.inter_subset_left) (Set.subset_inter hRF₁ hRF₂))
    hR.2.1 hR_ne
  omega

private lemma vectorSpan_inter_eq_of_isKFace_sub_two {m : ℕ} (hm : 2 ≤ m)
    {P F₁ F₂ R : Set V} (hP : IsPolytope P) (hdim : affineDim P = m)
    (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hFne : F₁ ≠ F₂)
    (hR : IsKFace P (m - 2) R) (hRF₁ : R ⊆ F₁) (hRF₂ : R ⊆ F₂) :
    (vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ : Submodule ℝ V) = vectorSpan ℝ R := by
  refine le_antisymm ?_ (le_inf (vectorSpan_mono ℝ hRF₁) (vectorSpan_mono ℝ hRF₂))
  have hle : (vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ : Submodule ℝ V) ≤ vectorSpan ℝ F₁ := inf_le_left
  have hne_sub : (vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ : Submodule ℝ V) ≠ vectorSpan ℝ F₁ := by
    intro heq
    have hle12 : vectorSpan ℝ F₁ ≤ vectorSpan ℝ F₂ := inf_eq_left.mp heq
    obtain ⟨x₀, hx₀R⟩ := hR.2.1
    have haff1 : affineSpan ℝ F₁ = AffineSubspace.mk' x₀ (vectorSpan ℝ F₁) := by
      have h1 := (AffineSubspace.mk'_eq (subset_affineSpan ℝ F₁ (hRF₁ hx₀R))).symm
      rwa [direction_affineSpan] at h1
    have haff2 : affineSpan ℝ F₂ = AffineSubspace.mk' x₀ (vectorSpan ℝ F₂) := by
      have h2 := (AffineSubspace.mk'_eq (subset_affineSpan ℝ F₂ (hRF₂ hx₀R))).symm
      rwa [direction_affineSpan] at h2
    have haff_le : affineSpan ℝ F₁ ≤ affineSpan ℝ F₂ := by
      rw [haff1, haff2]; intro y hy
      rw [AffineSubspace.mem_mk'] at hy ⊢; exact hle12 hy
    have hF₁_le_F₂ : F₁ ⊆ F₂ := by
      intro y hyF₁
      have hyA₂ : y ∈ affineSpan ℝ F₂ := haff_le (subset_affineSpan ℝ F₁ hyF₁)
      obtain ⟨l, hl⟩ := hF₂.1 hF₂.2.1
      have hly : l y = l x₀ := AffineMap.eqOn_affineSpan
        (f := l.toAffineMap) (g := AffineMap.const ℝ V (l x₀))
        (fun z hz ↦ by
          have hz1 : z ∈ {x ∈ P | ∀ w ∈ P, l w ≤ l x} := hl ▸ hz
          have hz2 : x₀ ∈ {x ∈ P | ∀ w ∈ P, l w ≤ l x} := hl ▸ hRF₂ hx₀R
          exact le_antisymm (hz2.2 z hz1.1) (hz1.2 x₀ hz2.1)) hyA₂
      have hx₀_max : x₀ ∈ {x ∈ P | ∀ w ∈ P, l w ≤ l x} := hl ▸ hRF₂ hx₀R
      rw [hl]
      exact ⟨hF₁.1.subset hyF₁, fun w hw ↦ hly.symm ▸ hx₀_max.2 w hw⟩
    have hd1 := hF₁.2.2.2; have hd2 := hF₂.2.2.2
    rw [hdim] at hd1 hd2
    have hlt := affineDim_lt_of_isFace_ne (hP.of_isFace hF₂.1).convex
      (hF₁.1.mono hF₂.1.subset hF₁_le_F₂) hF₁.2.1 hFne
    omega
  have hfr_lt : Module.finrank ℝ (vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ : Submodule ℝ V) <
      Module.finrank ℝ (vectorSpan ℝ F₁) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne_sub)
  have hfr_ge : Module.finrank ℝ (vectorSpan ℝ R) ≤
      Module.finrank ℝ (vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ : Submodule ℝ V) :=
    Submodule.finrank_mono (le_inf (vectorSpan_mono ℝ hRF₁) (vectorSpan_mono ℝ hRF₂))
  have hdF₁ := hF₁.2.2.2
  have hdR := hR.2.2
  rw [hdim, affineDim_def] at hdF₁
  rw [affineDim_def] at hdR
  have hfrF₁ : Module.finrank ℝ (vectorSpan ℝ F₁) + 1 = m := by exact_mod_cast hdF₁
  have hfrR : Module.finrank ℝ (vectorSpan ℝ R) = m - 2 := by exact_mod_cast hdR
  exact (Submodule.eq_of_le_of_finrank_eq
    (le_inf (vectorSpan_mono ℝ hRF₁) (vectorSpan_mono ℝ hRF₂)) (by omega)).ge

private lemma card_facets_containing_ridge_le_two {m : ℕ} (hm : 2 ≤ m)
    {P R : Set V} [DecidablePred (fun F ↦ R ⊆ F)] (hP : IsPolytope P)
    (hdim : affineDim P = Module.finrank ℝ V)
    (hmV : Module.finrank ℝ V = m) (hR : IsKFace P (m - 2) R) :
    ((facetsFinset hP).filter (fun F ↦ R ⊆ F)).card ≤ 2 := by
  classical
  obtain ⟨x₀, hx₀R⟩ := hR.2.1
  obtain ⟨n, g, J, hPJ, _, _, hfac_mem, hfac_surj, hfac_inj⟩ :=
    exists_irredundant_facets hP ⟨x₀, hR.1.subset hx₀R⟩ hdim
  let JR : Finset (Fin n) := J.filter (fun j ↦ R ⊆ {x ∈ P | g j x = 0})
  have hcard_eq : ((facetsFinset hP).filter (fun F ↦ R ⊆ F)).card = JR.card := by
    refine Finset.card_bij (fun F hF ↦ Classical.choose
        (hfac_surj F (Finset.mem_filter.mp hF).1)) ?_ ?_ ?_
    · intro F hF
      have hspec := Classical.choose_spec (hfac_surj F (Finset.mem_filter.mp hF).1)
      refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
      rw [← hspec.2]
      exact (Finset.mem_filter.mp hF).2
    · intro F₁ hF₁ F₂ hF₂ heq
      have hs₁ := Classical.choose_spec (hfac_surj F₁ (Finset.mem_filter.mp hF₁).1)
      have hs₂ := Classical.choose_spec (hfac_surj F₂ (Finset.mem_filter.mp hF₂).1)
      rw [hs₁.2, hs₂.2, heq]
    · intro j hj
      obtain ⟨hjJ, hRj⟩ := Finset.mem_filter.mp hj
      refine ⟨{x ∈ P | g j x = 0}, Finset.mem_filter.mpr ⟨hfac_mem j hjJ, hRj⟩, ?_⟩
      have hs := Classical.choose_spec (hfac_surj _ (hfac_mem j hjJ))
      exact hfac_inj _ hs.1 j hjJ hs.2.symm
  rw [hcard_eq]
  by_contra hgt
  push Not at hgt
  obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  let W : Submodule ℝ V := (vectorSpan ℝ R)ᗮ
  have hfrW : Module.finrank ℝ W = 2 := by
    have hdR := hR.2.2
    rw [affineDim_def] at hdR
    have hfrR : Module.finrank ℝ (vectorSpan ℝ R) = m - 2 := by exact_mod_cast hdR
    have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ R)
    change Module.finrank ℝ (vectorSpan ℝ R) + Module.finrank ℝ W = Module.finrank ℝ V at hsum
    omega
  let resW : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun l ↦ l.domRestrict W
      map_add' := fun l₁ l₂ ↦ by ext w; simp
      map_smul' := fun a l ↦ by ext w; simp }
  let annR : Submodule ℝ (V →ₗ[ℝ] ℝ) :=
    { carrier := {l | ∀ u ∈ vectorSpan ℝ R, l u = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb u hu ↦ by simp [ha u hu, hb u hu]
      smul_mem' := fun a _ hb u hu ↦ by simp [hb u hu] }
  have hinj_ann : LinearMap.ker (resW.domRestrict annR) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨l, hl_ann⟩ hker
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hker
    rw [Submodule.mem_bot, Subtype.mk_eq_mk]
    ext v
    have hv_mem : v ∈ vectorSpan ℝ R ⊔ W := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv_mem
    have hlw : l w = 0 := LinearMap.congr_fun hker ⟨w, hw⟩
    simp [hl_ann u hu, hlw]
  have hfr_ann : Module.finrank ℝ annR ≤ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := resW.domRestrict annR)
      (LinearMap.ker_eq_bot.mp hinj_ann)
    rw [Subspace.dual_finrank_eq, hfrW] at hle
    exact hle
  have hmem_ann (j : Fin n) (hj : j ∈ JR) : (g j).contLinear.toLinearMap ∈ annR := by
    intro u hu
    have hgx₀ : g j x₀ = 0 := ((Finset.mem_filter.mp hj).2 hx₀R).2
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (fun _ hx ↦ ?_) (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hu
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    have hga : g j a = 0 := ((Finset.mem_filter.mp hj).2 ha).2
    have hgb : g j b = 0 := ((Finset.mem_filter.mp hj).2 hb).2
    change (g j).contLinear (a - b) = 0
    rw [← vsub_eq_sub, (g j).contLinear_apply_vsub a b, vsub_eq_sub, hga, hgb, sub_self]
  let vec3 : Fin 3 → annR := ![⟨_, hmem_ann j₁ hj₁⟩, ⟨_, hmem_ann j₂ hj₂⟩, ⟨_, hmem_ann j₃ hj₃⟩]
  have hnot_li : ¬ ∀ c : Fin 3 → ℝ, ∑ i, c i • vec3 i = 0 → ∀ i, c i = 0 := by
    intro hli
    have hli' : LinearIndependent ℝ ((resW.domRestrict annR) ∘ vec3) :=
      Fintype.linearIndependent_iff.mpr fun c hc ↦ hli c (by
        have hmap : (resW.domRestrict annR) (∑ i, c i • vec3 i) = 0 := by
          rw [map_sum]
          simpa [map_smul] using hc
        have hinj : Function.Injective (resW.domRestrict annR) :=
          LinearMap.ker_eq_bot.mp hinj_ann
        exact hinj (hmap.trans (map_zero _).symm))
    have hle := hli'.fintype_card_le_finrank
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, hfrW] at hle
    omega
  push Not at hnot_li
  obtain ⟨c, hcsum, k₀, hck₀⟩ := hnot_li
  have hex_pt (j : Fin n) (hj : j ∈ JR) : ∃ y ∈ {x ∈ P | g j x = 0}, y ∉ R := by
    obtain ⟨hjJ, hRj⟩ := Finset.mem_filter.mp hj
    have hFj_fac : IsFacet P {x ∈ P | g j x = 0} :=
      (mem_facetsFinset_iff hP).mp (hfac_mem j hjJ)
    by_contra hall; push Not at hall
    have heq : {x ∈ P | g j x = 0} = R := Subset.antisymm hall hRj
    have hd1 := hFj_fac.2.2.2; have hd2 := hR.2.2; rw [heq, hdim, hmV] at hd1; omega
  obtain ⟨y₁, hy₁F, hy₁R⟩ := hex_pt j₁ hj₁
  obtain ⟨y₂, hy₂F, hy₂R⟩ := hex_pt j₂ hj₂
  obtain ⟨y₃, hy₃F, hy₃R⟩ := hex_pt j₃ hj₃
  have hneg_off (ja jb : Fin n) (hja : ja ∈ JR) (hjb : jb ∈ JR) (hjab : ja ≠ jb)
      {y : V} (hyFa : y ∈ {x ∈ P | g ja x = 0}) (hyR : y ∉ R) :
      (g jb).contLinear (y - x₀) < 0 := by
    obtain ⟨hjaJ, hRja⟩ := Finset.mem_filter.mp hja
    obtain ⟨hjbJ, hRjb⟩ := Finset.mem_filter.mp hjb
    have hFa := (mem_facetsFinset_iff hP).mp (hfac_mem ja hjaJ)
    have hFb := (mem_facetsFinset_iff hP).mp (hfac_mem jb hjbJ)
    have hFne : {x ∈ P | g ja x = 0} ≠ {x ∈ P | g jb x = 0} :=
      fun h ↦ hjab (hfac_inj ja hjaJ jb hjbJ h)
    have hinter := inter_eq_of_isKFace_sub_two hm hP (hdim.trans hmV) hFa hFb hFne hR hRja hRjb
    have hnot_Fb : y ∉ {x ∈ P | g jb x = 0} := fun hyFb ↦ hyR (hinter ▸ ⟨hyFa, hyFb⟩)
    have hle0 : g jb y ≤ 0 := by rw [hPJ] at hyFa; exact hyFa.1 jb hjbJ
    have hne0 : g jb y ≠ 0 := fun h0 ↦ hnot_Fb ⟨hyFa.1, h0⟩
    have hdiff := (g jb).contLinear_apply_vsub y x₀
    have hgbx₀ : g jb x₀ = 0 := (hRjb hx₀R).2
    simp only [vsub_eq_sub, hgbx₀, sub_zero] at hdiff
    rw [hdiff]
    exact lt_of_le_of_ne hle0 hne0
  have heval (y : V) :
      c 0 * (g j₁).contLinear (y - x₀) + c 1 * (g j₂).contLinear (y - x₀) +
        c 2 * (g j₃).contLinear (y - x₀) = 0 := by
    have h0 := congrArg (fun l : annR ↦ l.1 (y - x₀)) hcsum
    simp only [Fin.sum_univ_three, vec3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Submodule.coe_add, Submodule.coe_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
      ZeroMemClass.coe_zero, LinearMap.zero_apply] at h0
    linarith
  have hg_self (j : Fin n) (hj : j ∈ JR) {y : V} (hy : y ∈ {x ∈ P | g j x = 0}) :
      (g j).contLinear (y - x₀) = 0 := by
    have hdiff := (g j).contLinear_apply_vsub y x₀
    have hgx₀ : g j x₀ = 0 := ((Finset.mem_filter.mp hj).2 hx₀R).2
    simp only [vsub_eq_sub, hy.2, hgx₀, sub_self] at hdiff
    exact hdiff
  have he1 := heval y₁; rw [hg_self j₁ hj₁ hy₁F, mul_zero, zero_add] at he1
  have he2 := heval y₂; rw [hg_self j₂ hj₂ hy₂F, mul_zero, add_zero] at he2
  have he3 := heval y₃; rw [hg_self j₃ hj₃ hy₃F, mul_zero, add_zero] at he3
  have hn21 := hneg_off j₁ j₂ hj₁ hj₂ h12 hy₁F hy₁R
  have hn31 := hneg_off j₁ j₃ hj₁ hj₃ h13 hy₁F hy₁R
  have hn12 := hneg_off j₂ j₁ hj₂ hj₁ h12.symm hy₂F hy₂R
  have hn32 := hneg_off j₂ j₃ hj₂ hj₃ h23 hy₂F hy₂R
  have hn13 := hneg_off j₃ j₁ hj₃ hj₁ h13.symm hy₃F hy₃R
  have hn23 := hneg_off j₃ j₂ hj₃ hj₂ h23.symm hy₃F hy₃R
  have hc0 : c 0 = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hc2_pos : 0 < c 2 := by nlinarith
      have hc1_pos : 0 < c 1 := by nlinarith
      nlinarith
    · have hc2_neg : c 2 < 0 := by nlinarith
      have hc1_neg : c 1 < 0 := by nlinarith
      nlinarith
  rw [hc0, zero_mul, zero_add] at he2 he3
  have hc1 : c 1 = 0 := mul_eq_zero.mp he3 |>.resolve_right hn23.ne
  have hc2 : c 2 = 0 := mul_eq_zero.mp he2 |>.resolve_right hn32.ne
  fin_cases k₀ <;> contradiction

private lemma exists_other_facet_of_ridge {P F R : Set V} (hP : IsPolytope P)
    (hdim : affineDim P = Module.finrank ℝ V) (hF : F ∈ facetsFinset hP)
    (hR : R ∈ facetsFinset (hP.of_isFace ((mem_facetsFinset_iff hP).mp hF).1)) :
    ∃ F' ∈ facetsFinset hP, F' ≠ F ∧ R ⊆ F' := by
  have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF
  obtain ⟨xF, hxFF⟩ := hF_fac.2.1
  obtain ⟨n, g, J, hPJ, _, _, hfac_mem, hfac_surj, hfac_inj⟩ :=
    exists_irredundant_facets hP ⟨xF, hF_fac.1.subset hxFF⟩ hdim
  obtain ⟨j₀, hj₀J, hFeq⟩ := hfac_surj F hF
  have hR_fac : IsFacet F R := (mem_facetsFinset_iff _).mp hR
  obtain ⟨xR, hxR_int⟩ := hR_fac.2.1.intrinsicInterior (hR_fac.1.convex (hF_fac.1.convex hP.convex))
  have hxR_R : xR ∈ R := intrinsicInterior_subset hxR_int
  have hxR_F : xR ∈ F := hR_fac.1.subset hxR_R
  obtain ⟨j₁, hj₁_erase, hgj₁xR⟩ : ∃ j₁ ∈ J.erase j₀, g j₁ xR = 0 := by
    by_contra hnone; push Not at hnone
    apply hR_fac.2.2.1
    have hxR_nhds : ∀ᶠ z in nhds xR, ∀ j ∈ J.erase j₀, g j z < 0 :=
      (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
        ContinuousAt.eventually_lt (g j).continuous.continuousAt continuousAt_const
          (lt_of_le_of_ne (by have h := hF_fac.1.subset hxR_F; rw [hPJ] at h
                              exact h j (Finset.mem_of_mem_erase hj))
            (hnone j hj))
    obtain ⟨l, hl⟩ := hR_fac.1 ⟨xR, hxR_R⟩
    have hxR_max : xR ∈ {x ∈ F | ∀ z ∈ F, l z ≤ l x} := hl ▸ hxR_R
    refine Subset.antisymm hR_fac.1.subset fun y hyF ↦ ?_
    rw [hl]; refine ⟨hyF, fun z hzF ↦ (hxR_max.2 z hzF).trans ?_⟩
    by_cases hyx : y = xR
    · exact hyx ▸ le_rfl
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hxR_nhds
      let ε : ℝ := δ / (2 * (‖xR - y‖ + 1))
      have hε : 0 < ε := div_pos hδ (by positivity)
      have hw_nhds := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul ε (xR - y),
          Real.norm_of_nonneg hε.le]
        dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (xR - y)])
      have hwF : xR + ε • (xR - y) ∈ F := by
        rw [hFeq, hPJ]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · by_cases h : j = j₀
          · subst h
            have hdiff := (g j).contLinear_apply_vsub (xR + ε • (xR - y)) xR
            have hgxR : g j xR = 0 := by rw [hFeq] at hxR_F; exact hxR_F.2
            have hgy : g j y = 0 := by rw [hFeq] at hyF; exact hyF.2
            have hlin : (g j).contLinear (xR - y) = 0 := by
              have hd := (g j).contLinear_apply_vsub xR y
              rw [vsub_eq_sub, vsub_eq_sub, hgxR, hgy, sub_zero] at hd
              exact hd
            rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, hlin, smul_zero, hgxR,
              sub_zero] at hdiff
            exact hdiff.symm.le
          · exact (hw_nhds j (Finset.mem_erase.mpr ⟨h, hj⟩)).le
        · have hdiff := (g j₀).contLinear_apply_vsub (xR + ε • (xR - y)) xR
          have hgxR : g j₀ xR = 0 := by rw [hFeq] at hxR_F; exact hxR_F.2
          have hgy : g j₀ y = 0 := by rw [hFeq] at hyF; exact hyF.2
          have hlin : (g j₀).contLinear (xR - y) = 0 := by
            have hd := (g j₀).contLinear_apply_vsub xR y
            rw [vsub_eq_sub, vsub_eq_sub, hgxR, hgy, sub_zero] at hd
            exact hd
          rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, hlin, smul_zero, hgxR,
            sub_zero] at hdiff
          exact hdiff.symm
      have hlw := hxR_max.2 (xR + ε • (xR - y)) hwF
      simp only [map_add, map_smul, map_sub, smul_eq_mul] at hlw
      nlinarith
  obtain ⟨hj₁_ne, hj₁J⟩ := Finset.mem_erase.mp hj₁_erase
  have hR_sub : R ⊆ {x ∈ P | g j₁ x = 0} := fun y hy ↦ ⟨hF_fac.1.subset (hR_fac.1.subset hy), by
    simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g j₁).toAffineMap)
      (fun z hz ↦ by
        simp only [FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
        have hzP := hF_fac.1.subset (hR_fac.1.subset hz); rw [hPJ] at hzP; exact hzP j₁ hj₁J)
      hxR_int (by simp [hgj₁xR]) hy⟩
  refine ⟨{x ∈ P | g j₁ x = 0}, hfac_mem j₁ hj₁J, fun heq ↦ ?_, hR_sub⟩
  exact hj₁_ne (hfac_inj j₁ hj₁J j₀ hj₀J (heq.trans hFeq))

private noncomputable def ridgesOfFacet {P : Set V} (hP : IsPolytope P)
    (F : Set V) : Finset (Set V) :=
  if hF : F ∈ facetsFinset hP then
    facetsFinset (hP.of_isFace ((mem_facetsFinset_iff hP).mp hF).1)
  else ∅

omit [FiniteDimensional ℝ V] in
private lemma ridgesOfFacet_eq {P F : Set V} (hP : IsPolytope P) (hF : F ∈ facetsFinset hP) :
    ridgesOfFacet hP F = facetsFinset (hP.of_isFace ((mem_facetsFinset_iff hP).mp hF).1) := by
  simp [ridgesOfFacet, hF]

private lemma towerCount_le_dim_mul_sum_facets_not_parallel :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = m →
        ∀ {P : Set V} (hP : IsPolytope P), affineDim P = m →
          ∀ {w : V} [DecidablePred (fun F : Set V ↦ w ∉ vectorSpan ℝ F)], w ≠ 0 →
            towerCount m P ≤
              m * ∑ F ∈ (facetsFinset hP).filter (fun F ↦ w ∉ vectorSpan ℝ F),
                towerCount (m - 1) F := by
  classical
  intro m hm
  induction m with
  | zero => omega
  | succ d ih =>
    intro V _ _ _ hVm P hP hdim w _ hw
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [towerCount_eq_sum_facets hP hdim]
      have hfilter : (facetsFinset hP).filter (fun F ↦ w ∉ vectorSpan ℝ F) = facetsFinset hP := by
        refine Finset.filter_true_of_mem fun F hF ↦ ?_
        have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF
        have hF0 : affineDim F = 0 := by have := hF_fac.2.2.2; omega
        rw [affineDim_def] at hF0
        have hfr0 : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by exact_mod_cast hF0
        rw [Submodule.finrank_eq_zero.mp hfr0]
        simpa using hw
      rw [hfilter]
      simp
    · simp only [Nat.add_sub_cancel]
      let Fpar := (facetsFinset hP).filter (fun F ↦ w ∈ vectorSpan ℝ F)
      let Fnot := (facetsFinset hP).filter (fun F ↦ w ∉ vectorSpan ℝ F)
      have hsplit : towerCount (d + 1) P =
          (∑ F ∈ Fpar, towerCount d F) + ∑ F ∈ Fnot, towerCount d F := by
        rw [towerCount_eq_sum_facets hP hdim]
        exact (Finset.sum_filter_add_sum_filter_not (facetsFinset hP)
          (fun F ↦ w ∈ vectorSpan ℝ F) (fun F ↦ towerCount d F)).symm
      have hF_bound : ∀ F ∈ Fpar, towerCount d F ≤
          d * ∑ R ∈ (ridgesOfFacet hP F).filter (fun R ↦ w ∉ vectorSpan ℝ R),
            towerCount (d - 1) R := by
        intro F hF
        obtain ⟨hF_mem, hwF⟩ := Finset.mem_filter.mp hF
        rw [ridgesOfFacet_eq hP hF_mem]
        have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF_mem
        have hF_poly : IsPolytope F := hP.of_isFace hF_fac.1
        have hF_dim : affineDim F = d := by have := hF_fac.2.2.2; omega
        obtain ⟨x₀, hx₀F⟩ := hF_fac.2.1
        let W : Submodule ℝ V := vectorSpan ℝ F
        have hW_fr : Module.finrank ℝ W = d := by
          rw [affineDim_def] at hF_dim
          exact_mod_cast hF_dim
        let bW₀ := stdOrthonormalBasis ℝ W
        let bW : OrthonormalBasis (Fin d) ℝ W :=
          bW₀.reindex (Fintype.equivFinOfCardEq (by simp [hW_fr]))
        let eW : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W := bW.repr.symm
        let inclL : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] V :=
          W.subtype.comp eW.toLinearEquiv.toLinearMap
        have hinclL_inj : Function.Injective inclL :=
          Subtype.coe_injective.comp eW.injective
        let inclA : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] V :=
          inclL.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) x₀
        have hinclA_apply (z : EuclideanSpace ℝ (Fin d)) : inclA z = inclL z + x₀ := rfl
        have hinclA_inj : Function.Injective inclA := fun z₁ z₂ h ↦
          hinclL_inj (add_right_cancel h)
        let projL : V →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          eW.symm.toLinearEquiv.toLinearMap.comp (Submodule.orthogonalProjectionOnto W).toLinearMap
        let projA : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
          projL.toAffineMap + AffineMap.const ℝ V (-(projL x₀))
        have hprojA_apply (y : V) : projA y = projL (y - x₀) := by
          simp [projA, sub_eq_add_neg]
        have hproj_incl (z : EuclideanSpace ℝ (Fin d)) : projA (inclA z) = z := by
          rw [hprojA_apply, hinclA_apply, add_sub_cancel_right]
          simp [projL, inclL]
        have hincl_proj {y : V} (hy : y - x₀ ∈ W) : inclA (projA y) = y := by
          rw [hprojA_apply]
          simp [projL, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - x₀, hy⟩,
            hinclA_apply, inclL]
        let F_pull : Set (EuclideanSpace ℝ (Fin d)) := inclA ⁻¹' F
        have hinclA_img : inclA '' F_pull = F := by
          rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
          intro y hyF
          have hyx₀ : y - x₀ ∈ W := by
            simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hyF hx₀F
          exact ⟨projA y, hincl_proj hyx₀⟩
        have hF_pull_poly : IsPolytope F_pull := by
          obtain ⟨SF, hSF⟩ := hF_poly
          let SF_pull : Finset (EuclideanSpace ℝ (Fin d)) := SF.preimage inclA hinclA_inj.injOn
          have hSF_pull : inclA '' (SF_pull : Set (EuclideanSpace ℝ (Fin d))) = (SF : Set V) := by
            ext y
            simp only [SF_pull, Finset.coe_preimage, Set.mem_image, Set.mem_preimage,
              Finset.mem_coe]
            refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hyS ↦ ?_⟩
            have hyF : y ∈ F := by rw [← hSF]; exact subset_convexHull ℝ _ hyS
            rw [← hinclA_img] at hyF
            obtain ⟨z, _, rfl⟩ := hyF
            exact ⟨z, hyS, rfl⟩
          refine ⟨SF_pull, ?_⟩
          apply Set.image_injective.mpr hinclA_inj
          rw [hinclA_img, ← hSF, ← hSF_pull, AffineMap.image_convexHull]
        have hdim_img : ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
            affineDim (inclA '' S) = affineDim S := by
          intro S
          have hmap : Submodule.map inclL (vectorSpan ℝ S) = vectorSpan ℝ (inclA '' S) := by
            refine le_antisymm ?_ ?_
            · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
              rintro _ ⟨a, ha, b, hb, rfl⟩
              change inclL (a -ᵥ b) ∈ vectorSpan ℝ (inclA '' S)
              rw [vsub_eq_sub]
              have hdiff : inclL (a - b) = inclA a - inclA b := by simp [hinclA_apply, map_sub]
              rw [hdiff]
              exact Submodule.subset_span ⟨inclA a, ⟨a, ha, rfl⟩, inclA b, ⟨b, hb, rfl⟩, rfl⟩
            · rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              refine ⟨a - b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
              simp [vsub_eq_sub, hinclA_apply, map_sub]
          have hfr : Module.finrank ℝ (vectorSpan ℝ (inclA '' S)) =
              Module.finrank ℝ (vectorSpan ℝ S) := by
            rw [← hmap]
            exact (Submodule.equivMapOfInjective inclL hinclL_inj (vectorSpan ℝ S)).finrank_eq.symm
          rw [affineDim_def, affineDim_def, hfr]
        have hF_pull_dim : affineDim F_pull = d := by
          have h1 := hdim_img F_pull
          rw [hinclA_img, hF_dim] at h1
          exact h1.symm
        let w_pull : EuclideanSpace ℝ (Fin d) := eW.symm ⟨w, hwF⟩
        have hw_pull_ne : w_pull ≠ 0 := fun h0 ↦ hw (by
          have h1 := congrArg eW h0
          simp only [w_pull, LinearIsometryEquiv.apply_symm_apply, map_zero,
            Subtype.ext_iff, ZeroMemClass.coe_zero] at h1
          exact h1)
        have hIH := ih hd_pos (V := EuclideanSpace ℝ (Fin d))
          finrank_euclideanSpace_fin hF_pull_poly hF_pull_dim hw_pull_ne
        have hrange_eq : (Set.range inclA : Set V) = (affineSpan ℝ F : Set V) := by
          ext y
          simp only [Set.mem_range, SetLike.mem_coe]
          refine ⟨?_, fun hyA ↦ ?_⟩
          · rintro ⟨z, rfl⟩
            have hmemW : inclL z ∈ W := by simp [inclL]
            have hzx₀ : inclA z -ᵥ x₀ ∈ (affineSpan ℝ F).direction := by
              rw [direction_affineSpan]
              simpa [vsub_eq_sub, hinclA_apply] using hmemW
            simpa [vadd_eq_add, add_comm] using
              AffineSubspace.vadd_mem_of_mem_direction hzx₀ (subset_affineSpan ℝ F hx₀F)
          · have hyx₀ : y - x₀ ∈ W := by
              have := AffineSubspace.vsub_mem_direction hyA (subset_affineSpan ℝ F hx₀F)
              rwa [direction_affineSpan, vsub_eq_sub] at this
            exact ⟨projA y, hincl_proj hyx₀⟩
        let inclCL : EuclideanSpace ℝ (Fin d) →L[ℝ] V :=
          W.subtypeL.comp eW.toContinuousLinearEquiv.toContinuousLinearMap
        let projCL : V →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          eW.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Submodule.orthogonalProjectionOnto W)
        have hisFace_iff : ∀ {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))},
            IsFace S₁ S₂ ↔ IsFace (inclA '' S₁) (inclA '' S₂) := by
          intro S₁ S₂
          refine ⟨fun hFace ⟨y, hy⟩ ↦ ?_, fun hFace ⟨z, hz⟩ ↦ ?_⟩
          · obtain ⟨z₀, hz₀, rfl⟩ := hy
            obtain ⟨l, hl⟩ := hFace ⟨z₀, hz₀⟩
            refine ⟨l.comp projCL, Subset.antisymm ?_ ?_⟩
            · rintro _ ⟨z, hz, rfl⟩
              have hz' : z ∈ {x ∈ S₁ | ∀ w ∈ S₁, l w ≤ l x} := hl ▸ hz
              refine ⟨⟨z, hz'.1, rfl⟩, ?_⟩
              rintro _ ⟨w, hw, rfl⟩
              have h1 : projCL (inclA z) = z + projL x₀ := by
                have hpi := hproj_incl z
                rw [hprojA_apply, map_sub] at hpi
                exact sub_eq_iff_eq_add.mp hpi
              have h2 : projCL (inclA w) = w + projL x₀ := by
                have hpi := hproj_incl w
                rw [hprojA_apply, map_sub] at hpi
                exact sub_eq_iff_eq_add.mp hpi
              simp only [ContinuousLinearMap.comp_apply, h1, h2, map_add]
              linarith [hz'.2 w hw]
            · rintro _ ⟨⟨z, hz, rfl⟩, hmax⟩
              refine ⟨z, ?_, rfl⟩
              rw [hl]
              refine ⟨hz, fun w hw ↦ ?_⟩
              have hm := hmax (inclA w) ⟨w, hw, rfl⟩
              have h1 : projCL (inclA z) = z + projL x₀ := by
                have hpi := hproj_incl z
                rw [hprojA_apply, map_sub] at hpi
                exact sub_eq_iff_eq_add.mp hpi
              have h2 : projCL (inclA w) = w + projL x₀ := by
                have hpi := hproj_incl w
                rw [hprojA_apply, map_sub] at hpi
                exact sub_eq_iff_eq_add.mp hpi
              simp only [ContinuousLinearMap.comp_apply, h1, h2, map_add] at hm
              linarith
          · obtain ⟨l, hl⟩ := hFace ⟨inclA z, ⟨z, hz, rfl⟩⟩
            refine ⟨l.comp inclCL, Subset.antisymm ?_ ?_⟩
            · intro w hw
              have hw' : inclA w ∈ {x ∈ inclA '' S₁ | ∀ u ∈ inclA '' S₁, l u ≤ l x} :=
                hl ▸ ⟨w, hw, rfl⟩
              rw [Set.mem_ofPred_eq] at hw'
              refine ⟨hw'.1.elim (fun u ⟨hu, hueq⟩ ↦ hinclA_inj hueq ▸ hu), fun u hu ↦ ?_⟩
              have hm := hw'.2 (inclA u) ⟨u, hu, rfl⟩
              simp only [hinclA_apply, map_add] at hm
              change l (inclL u) ≤ l (inclL w)
              linarith
            · intro w ⟨hw, hmax⟩
              have hw' : inclA w ∈ {x ∈ inclA '' S₁ | ∀ u ∈ inclA '' S₁, l u ≤ l x} := by
                rw [Set.mem_ofPred_eq]
                refine ⟨⟨w, hw, rfl⟩, ?_⟩
                rintro _ ⟨u, hu, rfl⟩
                have hm := hmax u hu
                change l (inclL u) ≤ l (inclL w) at hm
                simp only [hinclA_apply, map_add]
                linarith
              have hw'' : inclA w ∈ inclA '' S₂ := hl.symm ▸ hw'
              obtain ⟨u, hu, hueq⟩ := hw''
              exact hinclA_inj hueq ▸ hu
        have hT_img : ∀ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
            towerCount k (inclA '' S) = towerCount k S := by
          intro k S
          let φ : (Fin (k + 1) → Set (EuclideanSpace ℝ (Fin d))) →
              (Fin (k + 1) → Set V) := fun G i ↦ inclA '' G i
          have hinjφ : Function.Injective φ := fun G₁ G₂ h ↦ funext fun i ↦
            Set.image_injective.mpr hinclA_inj (congrFun h i)
          have himgφ : {H | IsTower k (inclA '' S) H} = φ '' {G | IsTower k S G} := by
            ext H
            refine ⟨fun hH ↦ ?_, ?_⟩
            · refine ⟨fun i ↦ inclA ⁻¹' H i, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, funext fun i ↦ ?_⟩
              · have hsub : H i ⊆ inclA '' S := (hH.1 i).1.subset
                have himg_i : inclA '' (inclA ⁻¹' H i) = H i := by
                  rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
                  exact hsub.trans (Set.image_subset_range _ _)
                refine ⟨hisFace_iff.mpr (himg_i.symm ▸ (hH.1 i).1), ?_, ?_⟩
                · obtain ⟨y, hy⟩ := (hH.1 i).2.1
                  rw [← himg_i] at hy; obtain ⟨z, hz, _⟩ := hy; exact ⟨z, hz⟩
                · have hd := (hH.1 i).2.2; rw [← himg_i, hdim_img] at hd; exact hd
              · have hss := hH.2 i
                refine ⟨Set.preimage_mono hss.subset, fun hsub ↦ hss.not_subset fun y hy ↦ ?_⟩
                have hyS : y ∈ inclA '' S := (hH.1 i.succ).1.subset hy
                obtain ⟨z, _, rfl⟩ := hyS
                exact hsub hy
              · dsimp only [φ]
                rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
                exact (hH.1 i).1.subset.trans (Set.image_subset_range _ _)
            · rintro ⟨G, hG, rfl⟩
              refine ⟨fun i ↦ ⟨hisFace_iff.mp (hG.1 i).1,
                (hG.1 i).2.1.image inclA, (hdim_img (G i)).trans (hG.1 i).2.2⟩, fun i ↦ ?_⟩
              have hss := hG.2 i
              refine ⟨Set.image_mono hss.subset, fun hsub ↦ hss.not_subset fun z hz ↦ ?_⟩
              obtain ⟨z', hz', heq⟩ := hsub ⟨z, hz, rfl⟩
              exact hinclA_inj heq ▸ hz'
          rw [towerCount_def, towerCount_def, himgφ, Set.ncard_image_of_injective _ hinjφ]
        have hT_eq : towerCount d F = towerCount d F_pull := by
          rw [← hinclA_img, hT_img]
        let liftR : Set (EuclideanSpace ℝ (Fin d)) → Set V := fun R' ↦ inclA '' R'
        have hliftR_inj : Function.Injective liftR := Set.image_injective.mpr hinclA_inj
        have hliftR_mem : ∀ R' ∈ (facetsFinset hF_pull_poly).filter
            (fun R' ↦ w_pull ∉ vectorSpan ℝ R'),
            liftR R' ∈ (facetsFinset hF_poly).filter (fun R ↦ w ∉ vectorSpan ℝ R) := by
          intro R' hR'
          obtain ⟨hR'_mem, hwR'⟩ := Finset.mem_filter.mp hR'
          have hR'_fac : IsFacet F_pull R' := (mem_facetsFinset_iff hF_pull_poly).mp hR'_mem
          have hR_fac : IsFacet F (liftR R') := by
            have hface_img : IsFace (inclA '' F_pull) (inclA '' R') := hisFace_iff.mp hR'_fac.1
            rw [hinclA_img] at hface_img
            refine ⟨hface_img, hR'_fac.2.1.image inclA,
              fun hEq ↦ hR'_fac.2.2.1 (hliftR_inj (hEq.trans hinclA_img.symm)), ?_⟩
            rw [hdim_img, ← hinclA_img, hdim_img]
            exact hR'_fac.2.2.2
          refine Finset.mem_filter.mpr ⟨(mem_facetsFinset_iff hF_poly).mpr hR_fac, ?_⟩
          intro hw_span
          apply hwR'
          have hmap_eq : Submodule.map inclL (vectorSpan ℝ R') = vectorSpan ℝ (liftR R') := by
            refine le_antisymm ?_ ?_
            · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
              rintro _ ⟨a, ha, b, hb, rfl⟩
              change inclL (a -ᵥ b) ∈ vectorSpan ℝ (inclA '' R')
              rw [vsub_eq_sub]
              have hdiff : inclL (a - b) = inclA a - inclA b := by simp [hinclA_apply, map_sub]
              rw [hdiff]
              exact Submodule.subset_span ⟨inclA a, ⟨a, ha, rfl⟩, inclA b, ⟨b, hb, rfl⟩, rfl⟩
            · rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              refine ⟨a - b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
              simp [vsub_eq_sub, hinclA_apply, map_sub]
          have hw_eq : inclL w_pull = w := by simp [inclL, w_pull]
          rw [← hw_eq, ← hmap_eq, Submodule.mem_map] at hw_span
          obtain ⟨u, hu, hueq⟩ := hw_span
          exact hinclL_inj hueq ▸ hu
        rw [hT_eq]
        refine hIH.trans (Nat.mul_le_mul_left d ?_)
        exact Finset.sum_le_sum_of_injOn liftR hliftR_inj.injOn
          (Finset.image_subset_iff.mpr hliftR_mem)
          (fun R' _ ↦ (hT_img (d - 1) R').ge) (fun _ _ _ ↦ Nat.zero_le _)
      let pairPar := Fpar.sigma fun F ↦ (ridgesOfFacet hP F).filter (fun R ↦ w ∉ vectorSpan ℝ R)
      let pairNot := Fnot.sigma fun F' ↦ ridgesOfFacet hP F'
      have hpair_prop : ∀ p ∈ pairPar,
          ∃ F' ∈ Fnot, F' ≠ p.1 ∧ p.2 ⊆ F' ∧ p.2 ∈ ridgesOfFacet hP F' := by
        intro ⟨F, R⟩ hp
        rw [Finset.mem_sigma] at hp
        obtain ⟨hF_par, hR_filt⟩ := hp
        obtain ⟨hF_mem, hwF⟩ := Finset.mem_filter.mp hF_par
        rw [ridgesOfFacet_eq hP hF_mem] at hR_filt
        obtain ⟨hR_mem, hwR⟩ := Finset.mem_filter.mp hR_filt
        obtain ⟨F', hF'_mem, hF'_ne, hRF'⟩ :=
          exists_other_facet_of_ridge hP (hdim.trans hVm.symm) hF_mem hR_mem
        have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF_mem
        have hF'_fac : IsFacet P F' := (mem_facetsFinset_iff hP).mp hF'_mem
        have hR_fac : IsFacet F R := (mem_facetsFinset_iff _).mp hR_mem
        have hR_kface : IsKFace P ((d + 1) - 2) R := by
          refine ⟨hF_fac.1.trans hP hR_fac.1, hR_fac.2.1, ?_⟩
          have hd1 := hF_fac.2.2.2; have hd2 := hR_fac.2.2.2
          rw [hdim] at hd1
          omega
        have hwF'_not : w ∉ vectorSpan ℝ F' := by
          intro hwF'
          have hinter := vectorSpan_inter_eq_of_isKFace_sub_two (by omega : 2 ≤ d + 1)
            hP hdim hF_fac hF'_fac hF'_ne.symm hR_kface hR_fac.1.subset hRF'
          apply hwR
          rw [← hinter]
          exact ⟨hwF, hwF'⟩
        have hR_in_F' : IsFacet F' R := by
          refine ⟨hR_kface.1.mono hF'_fac.1.subset hRF', hR_fac.2.1, fun hRF'_eq ↦ ?_, ?_⟩
          · have hd1 := hF'_fac.2.2.2; have hd2 := hR_kface.2.2
            rw [hRF'_eq] at hd2; rw [hdim] at hd1
            omega
          · have hd1 := hF'_fac.2.2.2; have hd2 := hR_kface.2.2; rw [hdim] at hd1
            omega
        refine ⟨F', Finset.mem_filter.mpr ⟨hF'_mem, hwF'_not⟩, hF'_ne, hRF', ?_⟩
        rw [ridgesOfFacet_eq hP hF'_mem]
        exact (mem_facetsFinset_iff _).mpr hR_in_F'
      let partner : Sigma (fun _ : Set V ↦ Set V) → Sigma (fun _ : Set V ↦ Set V) :=
        fun p ↦ if hp : p ∈ pairPar then ⟨Classical.choose (hpair_prop p hp), p.2⟩ else p
      have hpartner_mem : ∀ p ∈ pairPar, partner p ∈ pairNot := by
        intro p hp
        dsimp only [partner]
        rw [dite_eq_left hp, Finset.mem_sigma]
        have hs := Classical.choose_spec (hpair_prop p hp)
        exact ⟨hs.1, hs.2.2.2⟩
      have hpartner_inj : Set.InjOn partner pairPar := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [partner] at heq
        rw [dite_eq_left (Finset.mem_coe.mp hp₁), dite_eq_left (Finset.mem_coe.mp hp₂)] at heq
        obtain ⟨hF'_eq, hR_eq⟩ := Sigma.mk.inj_iff.mp heq
        have hR_eq' : p₁.2 = p₂.2 := eq_of_heq hR_eq
        rcases p₁ with ⟨F₁, R₁⟩; rcases p₂ with ⟨F₂, R₂⟩
        dsimp only at hF'_eq hR_eq'
        subst hR_eq'
        congr 1
        by_contra hF12
        have hs₁ := Classical.choose_spec (hpair_prop ⟨F₁, R₁⟩ hp₁)
        have hs₂ := Classical.choose_spec (hpair_prop ⟨F₂, R₁⟩ hp₂)
        rw [← hF'_eq] at hs₂
        set F' := Classical.choose (hpair_prop ⟨F₁, R₁⟩ hp₁)
        obtain ⟨hF₁_par, hR₁_filt⟩ := Finset.mem_sigma.mp hp₁
        obtain ⟨hF₂_par, hR₁_filt₂⟩ := Finset.mem_sigma.mp hp₂
        have hF₁_mem := (Finset.mem_filter.mp hF₁_par).1
        have hF₂_mem := (Finset.mem_filter.mp hF₂_par).1
        have hF'_mem := (Finset.mem_filter.mp hs₁.1).1
        have hF₁_fac := (mem_facetsFinset_iff hP).mp hF₁_mem
        have hF₂_fac := (mem_facetsFinset_iff hP).mp hF₂_mem
        rw [ridgesOfFacet_eq hP hF₁_mem] at hR₁_filt
        rw [ridgesOfFacet_eq hP hF₂_mem] at hR₁_filt₂
        have hR₁_fac :=
          (mem_facetsFinset_iff (hP.of_isFace hF₁_fac.1)).mp (Finset.mem_filter.mp hR₁_filt).1
        have hR₁_sub_F₂ : R₁ ⊆ F₂ :=
          ((mem_facetsFinset_iff (hP.of_isFace hF₂_fac.1)).mp
            (Finset.mem_filter.mp hR₁_filt₂).1).1.subset
        have hR₁_kface : IsKFace P ((d + 1) - 2) R₁ := by
          refine ⟨hF₁_fac.1.trans hP hR₁_fac.1, hR₁_fac.2.1, ?_⟩
          have hd1 : affineDim F₁ + 1 = d + 1 := by
            rw [← hdim]
            exact IsFacet.affineDim_add_one hF₁_fac
          have hd2 : affineDim R₁ + 1 = affineDim F₁ := IsFacet.affineDim_add_one hR₁_fac
          have hd3 : affineDim R₁ = d + 1 - 2 := by omega
          exact hd3
        let S3 : Finset (Set V) := {F₁, F₂, F'}
        have hS3_card : S3.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hs₂.2.1.symm]
          · simp [hF12, hs₁.2.1.symm]
        have hS3_sub : S3 ⊆ (facetsFinset hP).filter (fun F ↦ R₁ ⊆ F) := by
          intro G hG
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hG
          rcases hG with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hF₁_mem, hR₁_fac.1.subset⟩
          · exact Finset.mem_filter.mpr ⟨hF₂_mem, hR₁_sub_F₂⟩
          · exact Finset.mem_filter.mpr ⟨hF'_mem, hs₁.2.2.1⟩
        have hle2 := card_facets_containing_ridge_le_two (by omega : 2 ≤ d + 1)
          hP (hdim.trans hVm.symm) hVm hR₁_kface
        have hle3 := Finset.card_le_card hS3_sub
        omega
      have hpar_le : ∑ F ∈ Fpar, towerCount d F ≤ d * ∑ F' ∈ Fnot, towerCount d F' := by
        calc ∑ F ∈ Fpar, towerCount d F
            ≤ ∑ F ∈ Fpar, d * ∑ R ∈ (ridgesOfFacet hP F).filter (fun R ↦ w ∉ vectorSpan ℝ R),
                towerCount (d - 1) R :=
              Finset.sum_le_sum hF_bound
          _ = d * ∑ p ∈ pairPar, towerCount (d - 1) p.2 := by
              rw [← Finset.mul_sum, Finset.sum_sigma]
          _ ≤ d * ∑ q ∈ pairNot, towerCount (d - 1) q.2 := by
              refine Nat.mul_le_mul_left d ?_
              refine Finset.sum_le_sum_of_injOn partner hpartner_inj
                (Finset.image_subset_iff.mpr hpartner_mem) (fun p hp ↦ ?_)
                (fun _ _ _ ↦ Nat.zero_le _)
              dsimp only [partner]
              rw [dite_eq_left hp]
          _ = d * ∑ F' ∈ Fnot, towerCount d F' := by
              rw [Finset.sum_sigma]
              congr 1
              refine Finset.sum_congr rfl fun F' hF' ↦ ?_
              have hF'_mem := (Finset.mem_filter.mp hF').1
              rw [ridgesOfFacet_eq hP hF'_mem]
              have hF'_fac := (mem_facetsFinset_iff hP).mp hF'_mem
              obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
              subst hd'
              have hF'_dim : affineDim F' = d' + 1 := by
                have := hF'_fac.2.2.2
                rw [hdim] at this
                omega
              dsimp only
              exact (towerCount_eq_sum_facets (hP.of_isFace hF'_fac.1) hF'_dim).symm
      rw [hsplit]
      change ∑ F ∈ Fpar, towerCount d F + ∑ F ∈ Fnot, towerCount d F ≤
        (d + 1) * ∑ F ∈ Fnot, towerCount d F
      linarith

/-- Restricted tower sum (Section 3, Lemma line 183): if `F : Fin k → Set (ℝ^d)` enumerates the
facets of a `d`-dimensional polytope `P` (`1 ≤ d`), `h i` is a nonzero normal vector to `F i`,
and `h 0, …, h (r - 1)` lie in a proper subspace of `ℝ^d`, then
`towerCount d P ≤ d * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val),`
`towerCount (d - 1) (F i)`. -/
theorem sum_towers_restricted_ge {d k r : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsPolytope P) (hdim : affineDim P = d)
    (F : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (hF_mem : ∀ i : Fin k, F i ∈ facetsFinset hP)
    (hF_surj : ∀ G ∈ facetsFinset hP, ∃ i : Fin k, F i = G)
    (h : Fin k → EuclideanSpace ℝ (Fin d))
    (hh_ne : ∀ i : Fin k, h i ≠ 0)
    (hh_orth : ∀ (i : Fin k) (u : EuclideanSpace ℝ (Fin d)), u ∈ vectorSpan ℝ (F i) →
      ⟪h i, u⟫_ℝ = 0)
    (hr : r ≤ k)
    (hsub : Submodule.span ℝ (Set.range (fun j : Fin r ↦ h ⟨j.val, by omega⟩)) ≠ ⊤) :
    towerCount d P ≤
      d * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), towerCount (d - 1) (F i) := by
  classical
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range (fun j : Fin r ↦ h ⟨j.val, by omega⟩))
  have horth_ne : S₀ᗮ ≠ ⊥ := by
    intro hbot
    apply hsub
    have hsum := Submodule.finrank_add_finrank_orthogonal S₀
    rw [hbot, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq hsum
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ S₀ᗮ, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact horth_ne (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  have hw_orth_init : ∀ i : Fin k, i.val < r → ⟪h i, w⟫_ℝ = 0 := by
    intro i hi
    have hmem : h i ∈ S₀ := Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hmem hw_mem
  have hmain := towerCount_le_dim_mul_sum_facets_not_parallel d hd
    (V := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin
    hP hdim hw_ne
  let tailIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val)
  have hmaps : ∀ G ∈ (facetsFinset hP).filter (fun G ↦ w ∉ vectorSpan ℝ G),
      ∃ i ∈ tailIdx, F i = G := by
    intro G hG
    obtain ⟨hG_mem, hwG⟩ := Finset.mem_filter.mp hG
    obtain ⟨i, rfl⟩ := hF_surj G hG_mem
    have hinner_ne : ⟪h i, w⟫_ℝ ≠ 0 := fun h0 ↦ by
      apply hwG
      let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ h i)ᗮ
      have hspan_le : vectorSpan ℝ (F i) ≤ L := fun u hu ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        exact hh_orth i u hu
      have hfr_L : Module.finrank ℝ L + 1 = d := by
        dsimp only [L]
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ h i)
        rw [finrank_span_singleton (hh_ne i), finrank_euclideanSpace_fin] at hsum
        omega
      have hfr_F : Module.finrank ℝ (vectorSpan ℝ (F i)) = d - 1 := by
        have hfac := ((mem_facetsFinset_iff hP).mp hG_mem).2.2.2
        rw [hdim, affineDim_def] at hfac
        have hfac' : Module.finrank ℝ (vectorSpan ℝ (F i)) + 1 = d := by exact_mod_cast hfac
        omega
      have hLeq : vectorSpan ℝ (F i) = L := Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
      rw [hLeq, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      exact h0
    have hi_ge : r ≤ i.val := by
      by_contra hlt; exact hinner_ne (hw_orth_init i (by omega))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ge⟩, rfl⟩
  have hsum_le : ∑ G ∈ (facetsFinset hP).filter (fun G ↦ w ∉ vectorSpan ℝ G),
      towerCount (d - 1) G ≤ ∑ i ∈ tailIdx, towerCount (d - 1) (F i) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hemp : (facetsFinset hP).filter (fun G ↦ w ∉ vectorSpan ℝ G) = ∅ := by
        ext G; simp only [Finset.notMem_empty, iff_false]
        intro hG
        obtain ⟨i, _⟩ := hmaps G hG
        exact Fin.elim0 i
      simp [hemp]
    · let idxOf (G : Set (EuclideanSpace ℝ (Fin d))) : Fin k :=
        if hG : G ∈ (facetsFinset hP).filter (fun G ↦ w ∉ vectorSpan ℝ G) then
          Classical.choose (hmaps G hG)
        else ⟨0, Nat.pos_of_ne_zero hk0⟩
      refine Finset.sum_le_sum_of_injOn idxOf (fun G₁ hG₁ G₂ hG₂ heq ↦ ?_)
        (Finset.image_subset_iff.mpr fun G hG ↦ ?_) (fun G hG ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
      · dsimp only [idxOf] at heq
        rw [dite_eq_left (Finset.mem_coe.mp hG₁), dite_eq_left (Finset.mem_coe.mp hG₂)] at heq
        have h1 := (Classical.choose_spec (hmaps G₁ hG₁)).2
        have h2 := (Classical.choose_spec (hmaps G₂ hG₂)).2
        rw [← h1, ← h2, heq]
      · dsimp only [idxOf]; rw [dite_eq_left hG]
        exact (Classical.choose_spec (hmaps G hG)).1
      · dsimp only [idxOf]; rw [dite_eq_left hG]
        rw [(Classical.choose_spec (hmaps G hG)).2]
  exact hmain.trans (Nat.mul_le_mul_left d hsum_le)

end RestrictedTowerSum

end Papers.arxiv_2606_30856
