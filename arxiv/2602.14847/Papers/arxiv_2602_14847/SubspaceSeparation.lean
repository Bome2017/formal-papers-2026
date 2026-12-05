module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14847.Defs

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Subspace Separation and Kirchberger-Type Theorems

Formalization of `lem:separation` and `rem:separation` from *John-type decompositions for
affinely-optimal positions of convex bodies* (`arXiv:2602.14847v1`), Section 2:
- `lem_separation`, `lem_separation_one_iff_two`, `lem_separation_two_iff_three`,
  `lem_separation_one_iff_three` (`lem:separation`, L510–559);
- `lem_separation_closedHalfspaces`, `lem_separation_helly`,
  `lem_separation_affine_closedHalfspaces`, `lem_separation_affine_helly`,
  `lem_separation_affine_helly_relative`, `rem_separation_sharpness` (`rem:separation`, L564–601).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

/-! ### Auxiliary Lemmas for Subspace Separation -/

section SeparationHelpers

private lemma convexHull_strict_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : Set E} {u₁ u₂ : E} (h : ∀ x ∈ K, ∀ y ∈ L, ⟪u₁, x⟫_ℝ < ⟪u₂, y⟫_ℝ) :
    ∀ x ∈ convexHull ℝ K, ∀ y ∈ convexHull ℝ L, ⟪u₁, x⟫_ℝ < ⟪u₂, y⟫_ℝ := by
  intro x hx y hy; rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, z, hw_nn, hw_sum1, hz_sub, hw_eq⟩ := hx
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra! hle; linarith [show ∑ i : ι, w i ≤ 0 from Finset.sum_nonpos fun i _ ↦ hle i]
  have hx_lt_L : ∀ q ∈ L, ⟪u₁, x⟫_ℝ < ⟪u₂, q⟫_ℝ := fun q hq ↦ by
    rw [← hw_eq, inner_sum, ← show ∑ i : ι, w i * ⟪u₂, q⟫_ℝ = ⟪u₂, q⟫_ℝ by
      rw [← Finset.sum_mul, hw_sum1, one_mul]]
    exact Finset.sum_lt_sum (fun i _ ↦ by
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (h _ (hz_sub i) q hq).le (hw_nn i))
      ⟨i₀, Finset.mem_univ i₀, by
        rw [real_inner_smul_right]; exact mul_lt_mul_of_pos_left (h _ (hz_sub i₀) q hq) hi₀⟩
  exact convexHull_min (fun q hq ↦ hx_lt_L q hq)
    ((convex_Ioi (⟪u₁, x⟫_ℝ)).linear_preimage (innerSL ℝ u₂).toLinearMap) hy

private abbrev SepSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) : Type _ :=
  WithLp 2 (U × WithLp 2 (Uᗮ × Uᗮ))

private noncomputable def sepMapLeft {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection] :
    E →L[ℝ] SepSpace U where
  toFun x := WithLp.toLp 2
    (U.orthogonalProjectionOnto x, WithLp.toLp 2 (Uᗮ.orthogonalProjectionOnto x, 0))
  map_add' x y := WithLp.ofLp_injective _ <| Prod.ext (map_add _ x y) <|
    WithLp.ofLp_injective _ (Prod.ext (map_add _ x y) (add_zero 0).symm)
  map_smul' c x := WithLp.ofLp_injective _ <| Prod.ext (map_smul _ c x) <|
    WithLp.ofLp_injective _ (Prod.ext (map_smul _ c x) (smul_zero c).symm)
  cont := (WithLp.prod_continuous_toLp 2 _ _).comp <| U.orthogonalProjectionOnto.continuous.prodMk
    <| (WithLp.prod_continuous_toLp 2 _ _).comp
      (Uᗮ.orthogonalProjectionOnto.continuous.prodMk continuous_const)

private noncomputable def sepMapRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection] :
    E →L[ℝ] SepSpace U where
  toFun y := WithLp.toLp 2
    (U.orthogonalProjectionOnto y, WithLp.toLp 2 (0, Uᗮ.orthogonalProjectionOnto y))
  map_add' x y := WithLp.ofLp_injective _ <| Prod.ext (map_add _ x y) <|
    WithLp.ofLp_injective _ (Prod.ext (add_zero 0).symm (map_add _ x y))
  map_smul' c x := WithLp.ofLp_injective _ <| Prod.ext (map_smul _ c x) <|
    WithLp.ofLp_injective _ (Prod.ext (smul_zero c).symm (map_smul _ c x))
  cont := (WithLp.prod_continuous_toLp 2 _ _).comp <| U.orthogonalProjectionOnto.continuous.prodMk
    <| (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk Uᗮ.orthogonalProjectionOnto.continuous)

private lemma finrank_sepSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    Module.finrank ℝ (SepSpace U) + 2 = 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U := by
  have hV : Module.finrank ℝ (SepSpace U) =
      Module.finrank ℝ U + (Module.finrank ℝ Uᗮ + Module.finrank ℝ Uᗮ) := by
    rw [(WithLp.linearEquiv 2 ℝ (U × WithLp 2 (Uᗮ × Uᗮ))).finrank_eq, Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (Uᗮ × Uᗮ)).finrank_eq, Module.finrank_prod]
  have := U.finrank_add_finrank_orthogonal; omega

private lemma inner_sepMapLeft {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection]
    (z : SepSpace U) (x : E) :
    ⟪z, sepMapLeft U x⟫_ℝ = ⟪((z.fst : U) : E) + ((z.snd.fst : Uᗮ) : E), x⟫_ℝ := by
  change ⟪z, WithLp.toLp 2 (U.orthogonalProjectionOnto x,
    WithLp.toLp 2 (Uᗮ.orthogonalProjectionOnto x, 0))⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_add_left]; rfl

private lemma inner_sepMapRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection]
    (z : SepSpace U) (y : E) :
    ⟪z, sepMapRight U y⟫_ℝ = ⟪((z.fst : U) : E) + ((z.snd.snd : Uᗮ) : E), y⟫_ℝ := by
  change ⟪z, WithLp.toLp 2 (U.orthogonalProjectionOnto y,
    WithLp.toLp 2 (0, Uᗮ.orthogonalProjectionOnto y))⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_add_left]; rfl

private lemma sepMap_eq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection] (x y : E) :
    sepMapLeft U x = sepMapRight U y ↔ x = y ∧ x ∈ U := by
  constructor
  · intro h
    have hfst := congrArg (fun p : SepSpace U ↦ (p.fst : E)) h
    have hsnd := congrArg (fun p : SepSpace U ↦ WithLp.ofLp p.snd) h
    have hx0 : Uᗮ.starProjection x = 0 := by
      rw [Submodule.starProjection_apply]; exact congrArg (fun q ↦ (q.1 : E)) hsnd
    have hy0 : Uᗮ.starProjection y = 0 := by
      rw [Submodule.starProjection_apply]; exact (congrArg (fun q ↦ (q.2 : E)) hsnd).symm
    refine ⟨?_, ?_⟩
    · rw [← U.starProjection_add_starProjection_orthogonal x,
        ← U.starProjection_add_starProjection_orthogonal y, hx0, hy0, add_zero, add_zero]
      exact hfst
    · rw [← U.starProjection_add_starProjection_orthogonal x, hx0, add_zero]
      exact U.starProjection_apply_mem x
  · rintro ⟨rfl, hxU⟩
    have hx0 := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hxU
    exact WithLp.ofLp_injective _ <| Prod.ext rfl <| WithLp.ofLp_injective _ (Prod.ext hx0 hx0.symm)

private lemma sep_of_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) {K L : Set E} (f : StrongDual ℝ (SepSpace U))
    (hf : ∀ x ∈ K, ∀ y ∈ L, f (sepMapLeft U x) < f (sepMapRight U y)) :
    ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let z : SepSpace U := (InnerProductSpace.toDual ℝ (SepSpace U)).symm f
  refine ⟨z.fst, z.fst.2, z.snd.fst, z.snd.fst.2, z.snd.snd, z.snd.snd.2, fun x hx y hy ↦ ?_⟩
  rw [← inner_sepMapLeft U z x, ← inner_sepMapRight U z y,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact hf x hx y hy

end SeparationHelpers

/-! ### Subspace Separation and Kirchberger Lemma (`lem:separation`) -/

section SubspaceSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Subspace Kirchberger Separation Lemma** (`lem:separation`): for compact sets $K, L \subseteq
E$ and a linear subspace $U \subseteq E$, the following are equivalent: (i) $\mathrm{conv}(K) \cap
\mathrm{conv}(L) \cap U = \emptyset$; (ii) there exist $a \in U$ and $v, w \in U^\perp$ strictly
separating $K$ and $L$ via $\langle a + v, x \rangle < \langle a + w, y \rangle$; and (iii) the
same strict separation holds for every pair of finite subsets $K' \subseteq K$, $L' \subseteq L$
with $|K'| + |L'| \le 2(\dim E + 1) - \dim U$. -/
theorem lem_separation {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (U : Submodule ℝ E) :
    [ Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (U : Set E),
      ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ,
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U →
        ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K', ∀ y ∈ L', ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ ].TFAE := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φK := sepMapLeft U; let φL := sepMapRight U
  let K₀ : Set (SepSpace U) := φK '' K; let L₀ : Set (SepSpace U) := φL '' L
  have hK₀ : IsCompact K₀ := hK.image φK.continuous
  have hL₀ : IsCompact L₀ := hL.image φL.continuous
  tfae_have 2 → 1 := by
    rintro ⟨a, _, v, hv, w, hw, hsep⟩; rw [Set.disjoint_left]; rintro z ⟨hzK, hzL⟩ hzU
    have hlt := convexHull_strict_sep hsep z hzK z hzL
    simp only [inner_add_left, (U.mem_orthogonal' v).mp hv z hzU,
      (U.mem_orthogonal' w).mp hw z hzU, add_zero] at hlt
    exact lt_irrefl _ hlt
  tfae_have 1 → 2 := by
    intro hdisj
    have hdisj₀ : Disjoint (convexHull ℝ K₀) (convexHull ℝ L₀) := by
      rw [Set.disjoint_left]; intro q hqK hqL
      rw [show convexHull ℝ K₀ = φK '' convexHull ℝ K from
        (φK.toLinearMap.image_convexHull K).symm] at hqK
      rw [show convexHull ℝ L₀ = φL '' convexHull ℝ L from
        (φL.toLinearMap.image_convexHull L).symm] at hqL
      obtain ⟨x, hxK, hxq⟩ := hqK; obtain ⟨y, hyL, hyq⟩ := hqL
      obtain ⟨rfl, hxU⟩ := (sepMap_eq_iff U x y).mp (hxq.trans hyq.symm)
      exact Set.disjoint_left.mp hdisj ⟨hxK, hyL⟩ hxU
    obtain ⟨f, u, v, hKu, huv, hvL⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ K₀) hK₀.convexHull (convex_convexHull ℝ L₀)
      hL₀.convexHull.isClosed hdisj₀
    exact sep_of_dual U f fun x hx y hy ↦
      (hKu _ (subset_convexHull ℝ K₀ (mem_image_of_mem φK hx))).trans
        (huv.trans (hvL _ (subset_convexHull ℝ L₀ (mem_image_of_mem φL hy))))
  tfae_have 2 → 3 := fun ⟨a, haU, v, hv, w, hw, hsep⟩ _ _ hK' hL' _ ↦
    ⟨a, haU, v, hv, w, hw, fun x hx y hy ↦ hsep x (hK' hx) y (hL' hy)⟩
  tfae_have 3 → 2 := by
    intro hfin; classical
    obtain ⟨f, _, hfK, hfL⟩ := (Convex.kirchberger_strict_separation hK₀ hL₀).mpr
      fun T _ hTcard ↦ by
        have hTcard' := hTcard.trans_eq (finrank_sepSpace U)
        by_cases h_inter : ∃ q ∈ T, q ∈ K₀ ∧ q ∈ L₀
        · obtain ⟨q, _, ⟨x, hxK, hxq⟩, ⟨y, hyL, hyq⟩⟩ := h_inter
          obtain ⟨rfl, hxU⟩ := (sepMap_eq_iff U x y).mp (hxq.trans hyq.symm)
          have h2le : 2 ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U := by
            have := Submodule.finrank_le U; omega
          obtain ⟨a, _, v, hv, w, hw, hsep⟩ :=
            hfin {x} {x} (by simpa) (by simpa) (by simpa using h2le)
          have hlt := hsep x (Finset.mem_singleton_self x) x (Finset.mem_singleton_self x)
          simp only [inner_add_left, (U.mem_orthogonal' v).mp hv x hxU,
            (U.mem_orthogonal' w).mp hw x hxU, add_zero] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · push Not at h_inter
          let TK := T.filter (· ∈ K₀); let TL := T.filter (· ∈ L₀)
          have hdisj_T : Disjoint TK TL := Finset.disjoint_left.mpr fun q hqK hqL ↦
            h_inter q (Finset.mem_filter.mp hqK).1 (Finset.mem_filter.mp hqK).2
              (Finset.mem_filter.mp hqL).2
          let preK : SepSpace U → E := fun q ↦ if h : q ∈ K₀ then h.choose else 0
          let preL : SepSpace U → E := fun q ↦ if h : q ∈ L₀ then h.choose else 0
          have hsub (A : Finset (SepSpace U)) (S : Set E) (g : SepSpace U → E)
              (hg : ∀ q ∈ A, g q ∈ S) : ((A.image g : Finset E) : Set E) ⊆ S := by
            rintro _ hm; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
            exact hg q hq
          have hK'_sub := hsub TK K preK fun q hq ↦ by
            have hqK := (Finset.mem_filter.mp hq).2; simpa [preK, hqK] using hqK.choose_spec.1
          have hL'_sub := hsub TL L preL fun q hq ↦ by
            have hqL := (Finset.mem_filter.mp hq).2; simpa [preL, hqL] using hqL.choose_spec.1
          have hcard' : (TK.image preK).card + (TL.image preL).card ≤
              2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U :=
            (add_le_add Finset.card_image_le Finset.card_image_le).trans <|
              (Finset.card_union_of_disjoint hdisj_T).symm.trans_le <|
              (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ T)
                (Finset.filter_subset _ T))).trans hTcard'
          obtain ⟨a, haU, v, hv, w, hw, hsep⟩ := hfin _ _ hK'_sub hL'_sub hcard'
          let z : SepSpace U := WithLp.toLp 2 (⟨a, haU⟩, WithLp.toLp 2 (⟨v, hv⟩, ⟨w, hw⟩))
          let f : StrongDual ℝ (SepSpace U) := InnerProductSpace.toDual ℝ (SepSpace U) z
          have hfK : ∀ q ∈ (T : Set (SepSpace U)) ∩ K₀, f q = ⟪a + v, preK q⟫_ℝ := fun q hq ↦ by
            have hphi : φK (preK q) = q := by simpa [preK, hq.2] using hq.2.choose_spec.2
            calc f q = ⟪z, φK (preK q)⟫_ℝ := by rw [hphi]; rfl
              _ = _ := inner_sepMapLeft U z (preK q)
          have hfL : ∀ q ∈ (T : Set (SepSpace U)) ∩ L₀, f q = ⟪a + w, preL q⟫_ℝ := fun q hq ↦ by
            have hphi : φL (preL q) = q := by simpa [preL, hq.2] using hq.2.choose_spec.2
            calc f q = ⟪z, φL (preL q)⟫_ℝ := by rw [hphi]; rfl
              _ = _ := inner_sepMapRight U z (preL q)
          by_cases hTK_ne : TK.Nonempty
          · by_cases hTL_ne : TL.Nonempty
            · obtain ⟨p, hp, hps₁⟩ := Finset.exists_mem_eq_sup' hTK_ne f
              obtain ⟨q, hq, hqs₂⟩ := Finset.exists_mem_eq_inf' hTL_ne f
              have hs_lt : TK.sup' hTK_ne f < TL.inf' hTL_ne f := by
                rw [hps₁, hqs₂, hfK p (Finset.mem_filter.mp hp), hfL q (Finset.mem_filter.mp hq)]
                exact hsep (preK p) (Finset.mem_image_of_mem preK hp)
                  (preL q) (Finset.mem_image_of_mem preL hq)
              refine ⟨f, (TK.sup' hTK_ne f + TL.inf' hTL_ne f) / 2,
                fun r hr ↦ by linarith [Finset.le_sup' f (Finset.mem_filter.mpr hr)],
                fun r hr ↦ by linarith [Finset.inf'_le f (Finset.mem_filter.mpr hr)]⟩
            · exact ⟨0, 1, fun _ _ ↦ by simp, fun q hq ↦
                False.elim (hTL_ne ⟨q, Finset.mem_filter.mpr hq⟩)⟩
          · exact ⟨0, -1, fun p hp ↦ False.elim (hTK_ne ⟨p, Finset.mem_filter.mpr hp⟩),
              fun _ _ ↦ by simp⟩
    exact sep_of_dual U f fun x hx y hy ↦ (hfK (φK x) (mem_image_of_mem φK hx)).trans
      (hfL (φL y) (mem_image_of_mem φL hy))
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of `lem_separation`. -/
theorem lem_separation_one_iff_two {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (U : Submodule ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (U : Set E) ↔
      ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ :=
  (lem_separation hK hL U).out 1 2

/-- Equivalence `(ii) ↔ (iii)` of `lem_separation`. -/
theorem lem_separation_two_iff_three {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (U : Submodule ℝ E) :
    (∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ) ↔
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U →
        ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K', ∀ y ∈ L', ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ :=
  (lem_separation hK hL U).out 2 3

/-- Equivalence `(i) ↔ (iii)` of `lem_separation`. -/
theorem lem_separation_one_iff_three {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (U : Submodule ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (U : Set E) ↔
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U →
        ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K', ∀ y ∈ L', ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ :=
  (lem_separation hK hL U).out 1 3

end SubspaceSeparation

/-! ### Closed Halfspaces, Helly Form, and Affine Subspaces (`rem:separation`) -/

section RemarkSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sep_nonzero_left {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) (U : Submodule ℝ E) {a v w : E} (haU : a ∈ U)
    (hv : v ∈ Uᗮ) (hw : w ∈ Uᗮ) (hlt : ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ)
    (hav0 : a + v = 0) :
    ∃ a' ∈ U, ∃ v' ∈ Uᗮ, ∃ w' ∈ Uᗮ, a' + v' ≠ 0 ∧ a' + w' ≠ 0 ∧
      ∀ x ∈ K, ∀ y ∈ L, ⟪a' + v', x⟫_ℝ < ⟪a' + w', y⟫_ℝ := by
  obtain ⟨x₀, hx₀K⟩ := hKne
  obtain ⟨y₀, hy₀L, hy₀_min⟩ := hL.exists_isMinOn hLne
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  have haw_ne : a + w ≠ 0 := fun haw0 ↦ by
    have h0 := hlt x₀ hx₀K y₀ hy₀L; rw [hav0, haw0, inner_zero_left, inner_zero_left] at h0
    exact lt_irrefl 0 h0
  have ha0 : a = 0 := by
    have hmem : a ∈ U ⊓ Uᗮ :=
      ⟨haU, by rw [show a = -v from eq_neg_of_add_eq_zero_left hav0]; exact neg_mem hv⟩
    rwa [U.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hmem
  have hv0 : v = 0 := by simpa [ha0] using hav0
  have hw_ne : w ≠ 0 := by simpa [ha0] using haw_ne
  have hm_pos : 0 < ⟪w, y₀⟫_ℝ := by simpa [ha0, hv0] using hlt x₀ hx₀K y₀ hy₀L
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0 + 1; have hR'_pos : 0 < R' := by positivity
  let ε : ℝ := ⟪w, y₀⟫_ℝ / (2 * ‖w‖ * R')
  have hε_pos : 0 < ε :=
    div_pos hm_pos (mul_pos (mul_pos two_pos (norm_pos_iff.mpr hw_ne)) hR'_pos)
  refine ⟨0, U.zero_mem, ε • w, Uᗮ.smul_mem ε hw, w, hw,
    by rw [zero_add]; exact smul_ne_zero hε_pos.ne' hw_ne, by rw [zero_add]; exact hw_ne,
    fun x hx y hy ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R' := by linarith [mem_closedBall_zero_iff.mp (hR hx), le_max_left R 0]
  have hcalc : ⟪0 + ε • w, x⟫_ℝ ≤ ⟪w, y₀⟫_ℝ / 2 := by
    rw [zero_add, real_inner_smul_left]
    calc ε * ⟪w, x⟫_ℝ ≤ ε * (‖w‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm w x) hε_pos.le
      _ ≤ ε * (‖w‖ * R') := by gcongr
      _ = ⟪w, y₀⟫_ℝ / 2 := by
          dsimp [ε]; have : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw_ne).ne'; field_simp
  have hy_ge : ⟪w, y₀⟫_ℝ ≤ ⟪0 + w, y⟫_ℝ := by simpa [ha0] using hy₀_min hy
  linarith

private lemma sep_nonzero_normals {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) (U : Submodule ℝ E)
    (hsep : ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ) :
    ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ, a + v ≠ 0 ∧ a + w ≠ 0 ∧
      ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ := by
  obtain ⟨a, haU, v, hv, w, hw, hlt⟩ := hsep
  by_cases h1 : a + v = 0
  · exact sep_nonzero_left hK hL hKne hLne U haU hv hw hlt h1
  · by_cases h2 : a + w = 0
    · have hlt_rev : ∀ y ∈ L, ∀ x ∈ K, ⟪-a + -w, y⟫_ℝ < ⟪-a + -v, x⟫_ℝ := fun y hy x hx ↦ by
        simp only [← neg_add, inner_neg_left, neg_lt_neg_iff]; exact hlt x hx y hy
      obtain ⟨a', ha', w', hw', v', hv', haw', hav', hlt'⟩ := sep_nonzero_left hL hK hLne hKne U
        (neg_mem haU) (neg_mem hw) (neg_mem hv) hlt_rev (by rw [← neg_add, neg_eq_zero]; exact h2)
      refine ⟨-a', neg_mem ha', -v', neg_mem hv', -w', neg_mem hw',
        by rw [← neg_add]; exact neg_ne_zero.mpr hav',
        by rw [← neg_add]; exact neg_ne_zero.mpr haw', fun x hx y hy ↦ ?_⟩
      simp only [← neg_add, inner_neg_left, neg_lt_neg_iff]; exact hlt' y hy x hx
    · exact ⟨a, haU, v, hv, w, hw, h1, h2, hlt⟩

private lemma bounded_inner_bound {S : Set E} (hS : IsCompact S) (u : E) :
    ∃ c : ℝ, ∀ x ∈ S, ⟪u, x⟫_ℝ ≤ c := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  exact ⟨‖u‖ * max R 0, fun x hx ↦ (real_inner_le_norm u x).trans <|
    mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
      (norm_nonneg u)⟩

private lemma affine_translate_disj (K L : Set E) {A : AffineSubspace ℝ E} {p : E} (hpA : p ∈ A) :
    let t : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-p)
    (A.direction : Set E) = t '' (A : Set E) ∧
      (Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (A : Set E) ↔
        Disjoint (convexHull ℝ (t '' K) ∩ convexHull ℝ (t '' L)) (A.direction : Set E)) := by
  intro t
  have hA_img : (A.direction : Set E) = t '' (A : Set E) := by
    ext y; simp only [SetLike.mem_coe, mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add, t]
    exact ⟨fun hy ↦ ⟨p + y, (A.vsub_right_mem_direction_iff_mem hpA _).mp
        (by simpa [vsub_eq_sub] using hy), by abel⟩,
      fun ⟨x, hxA, hx⟩ ↦ by
        rw [← hx]; simpa [vsub_eq_sub, sub_eq_add_neg, add_comm] using
          (A.vsub_right_mem_direction_iff_mem hpA x).mpr hxA⟩
  have himg (S : Set E) : convexHull ℝ (t '' S) = t '' convexHull ℝ S := by
    simpa using (t.toAffineMap.image_convexHull S).symm
  refine ⟨hA_img, ?_⟩
  rw [himg K, himg L, hA_img, ← Set.image_inter t.injective, Set.disjoint_image_iff t.injective]

/-- **Closed-Halfspace Characterization** (`rem:separation`): $\mathrm{conv}(K) \cap
\mathrm{conv}(L) \cap U = \emptyset$ holds if and only if there exist closed halfspaces
$H_K = \{x : \langle u_1, x \rangle \le c_1\}$ and $H_L = \{x : \langle u_2, x \rangle \le c_2\}$
with $u_1, u_2 \ne 0$, $K \subseteq H_K$, $L \subseteq H_L$, and $H_K \cap H_L \cap U =
\emptyset$. -/
theorem lem_separation_closedHalfspaces [FiniteDimensional ℝ E] [Nontrivial E] {K L : Set E}
    (hK : IsCompact K) (hL : IsCompact L) (U : Submodule ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (U : Set E) ↔
      ∃ (u₁ u₂ : E) (c₁ c₂ : ℝ), u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        K ⊆ {x | ⟪u₁, x⟫_ℝ ≤ c₁} ∧ L ⊆ {x | ⟪u₂, x⟫_ℝ ≤ c₂} ∧
        Disjoint ({x | ⟪u₁, x⟫_ℝ ≤ c₁} ∩ {x | ⟪u₂, x⟫_ℝ ≤ c₂}) (U : Set E) := by
  refine ⟨fun hdisj ↦ ?_, fun ⟨u₁, u₂, c₁, c₂, _, _, hKH, hLH, hdisj⟩ ↦ hdisj.mono_left
    (Set.inter_subset_inter
      (convexHull_min hKH ((convex_Iic c₁).linear_preimage (innerSL ℝ u₁).toLinearMap))
      (convexHull_min hLH ((convex_Iic c₂).linear_preimage (innerSL ℝ u₂).toLinearMap)))⟩
  by_cases hKne : K.Nonempty
  · by_cases hLne : L.Nonempty
    · obtain ⟨a, _, v, hv, w, hw, hav_ne, haw_ne, hlt⟩ :=
        sep_nonzero_normals hK hL hKne hLne U ((lem_separation_one_iff_two hK hL U).mp hdisj)
      obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK.exists_isMaxOn hKne
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
      obtain ⟨y₀, hy₀L, hy₀_min⟩ := hL.exists_isMinOn hLne
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
      refine ⟨a + v, -(a + w), ⟪a + v, x₀⟫_ℝ, -⟪a + w, y₀⟫_ℝ, hav_ne, neg_ne_zero.mpr haw_ne,
        fun x hx ↦ hx₀_max hx, fun y hy ↦ ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, inner_neg_left, neg_le_neg_iff]; exact hy₀_min hy
      · rw [Set.disjoint_left]; rintro z ⟨hz₁, hz₂⟩ hzU
        have hvz := (U.mem_orthogonal' v).mp hv z hzU
        have hwz := (U.mem_orthogonal' w).mp hw z hzU
        rw [Set.mem_ofPred_eq, inner_add_left, hvz, add_zero] at hz₁
        rw [Set.mem_ofPred_eq, inner_neg_left, inner_add_left, hwz, add_zero, neg_le_neg_iff]
          at hz₂
        linarith [hlt x₀ hx₀K y₀ hy₀L]
    · rw [not_nonempty_iff_eq_empty] at hLne
      obtain ⟨u, hu⟩ := exists_ne (0 : E); obtain ⟨c₁, hc₁⟩ := bounded_inner_bound hK u
      exact ⟨u, -u, c₁, -(c₁ + 1), hu, neg_ne_zero.mpr hu, hc₁, by simp [hLne],
        Set.disjoint_left.mpr fun z ⟨hz₁, hz₂⟩ _ ↦ by
          rw [Set.mem_ofPred_eq, inner_neg_left] at hz₂; linarith [Set.mem_ofPred_eq.mp hz₁]⟩
  · rw [not_nonempty_iff_eq_empty] at hKne
    obtain ⟨u, hu⟩ := exists_ne (0 : E); obtain ⟨c₂, hc₂⟩ := bounded_inner_bound hL (-u)
    exact ⟨u, -u, -(c₂ + 1), c₂, hu, neg_ne_zero.mpr hu, by simp [hKne], hc₂,
      Set.disjoint_left.mpr fun z ⟨hz₁, hz₂⟩ _ ↦ by
        rw [Set.mem_ofPred_eq, inner_neg_left] at hz₂; linarith [Set.mem_ofPred_eq.mp hz₁]⟩

/-- **Helly-Type Subspace Separation** (`rem:separation`): $\mathrm{conv}(K) \cap \mathrm{conv}(L)
\cap U = \emptyset$ if and only if $\mathrm{conv}(K') \cap \mathrm{conv}(L') \cap U = \emptyset$
for all finite subsets $K' \subseteq K$ and $L' \subseteq L$ with $|K'| + |L'| \le 2(\dim E + 1) -
\dim U$. -/
theorem lem_separation_helly [FiniteDimensional ℝ E] {K L : Set E} (hK : IsCompact K)
    (hL : IsCompact L) (U : Submodule ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (U : Set E) ↔
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ U →
        Disjoint (convexHull ℝ (K' : Set E) ∩ convexHull ℝ (L' : Set E)) (U : Set E) := by
  rw [lem_separation_one_iff_three hK hL U]
  exact forall₅_congr fun K' L' _ _ _ ↦
    (lem_separation_one_iff_two K'.finite_toSet.isCompact L'.finite_toSet.isCompact U).symm

/-- **Affine-Subspace Closed-Halfspace Characterization** (`rem:separation`): extension of
`lem_separation_closedHalfspaces` from linear subspaces to arbitrary affine subspaces
$A \subseteq E$. -/
theorem lem_separation_affine_closedHalfspaces [FiniteDimensional ℝ E] [Nontrivial E]
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) (A : AffineSubspace ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (A : Set E) ↔
      ∃ (u₁ u₂ : E) (c₁ c₂ : ℝ), u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        K ⊆ {x | ⟪u₁, x⟫_ℝ ≤ c₁} ∧ L ⊆ {x | ⟪u₂, x⟫_ℝ ≤ c₂} ∧
        Disjoint ({x | ⟪u₁, x⟫_ℝ ≤ c₁} ∩ {x | ⟪u₂, x⟫_ℝ ≤ c₂}) (A : Set E) := by
  by_cases hAne : (A : Set E).Nonempty
  · obtain ⟨p, hpA⟩ := hAne
    let t : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-p)
    have hK₀ : IsCompact (t '' K) := hK.image (continuous_const.add continuous_id)
    have hL₀ : IsCompact (t '' L) := hL.image (continuous_const.add continuous_id)
    obtain ⟨hA_img, hdisj_equiv⟩ := affine_translate_disj K L hpA
    rw [hdisj_equiv, lem_separation_closedHalfspaces hK₀ hL₀ A.direction]
    have ht_inner (u z : E) : ⟪u, t z⟫_ℝ = ⟪u, z⟫_ℝ - ⟪u, p⟫_ℝ := by
      simp only [t, AffineEquiv.constVAdd_apply, vadd_eq_add, inner_add_right, inner_neg_right]
      ring
    have hmem_iff (u : E) (c : ℝ) (z : E) :
        t z ∈ {x | ⟪u, x⟫_ℝ ≤ c} ↔ z ∈ {x | ⟪u, x⟫_ℝ ≤ c + ⟪u, p⟫_ℝ} := by
      simp only [Set.mem_ofPred_eq, ht_inner]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    constructor
    · rintro ⟨u₁, u₂, c₁, c₂, hu₁, hu₂, hKH, hLH, hdisj⟩
      refine ⟨u₁, u₂, c₁ + ⟪u₁, p⟫_ℝ, c₂ + ⟪u₂, p⟫_ℝ, hu₁, hu₂,
        fun z hz ↦ (hmem_iff u₁ c₁ z).mp (hKH (mem_image_of_mem t hz)),
        fun z hz ↦ (hmem_iff u₂ c₂ z).mp (hLH (mem_image_of_mem t hz)),
        Set.disjoint_left.mpr fun z ⟨hz₁, hz₂⟩ hzA ↦ Set.disjoint_left.mp hdisj
          ⟨(hmem_iff u₁ c₁ z).mpr hz₁, (hmem_iff u₂ c₂ z).mpr hz₂⟩
          (hA_img ▸ mem_image_of_mem t hzA)⟩
    · rintro ⟨u₁, u₂, c₁, c₂, hu₁, hu₂, hKH, hLH, hdisj⟩
      refine ⟨u₁, u₂, c₁ - ⟪u₁, p⟫_ℝ, c₂ - ⟪u₂, p⟫_ℝ, hu₁, hu₂, ?_, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact (hmem_iff u₁ (c₁ - ⟪u₁, p⟫_ℝ) z).mpr (by simpa using hKH hz)
      · rintro _ ⟨z, hz, rfl⟩
        exact (hmem_iff u₂ (c₂ - ⟪u₂, p⟫_ℝ) z).mpr (by simpa using hLH hz)
      · rw [Set.disjoint_left]; rintro _ ⟨hz₁, hz₂⟩ hzU
        obtain ⟨x, hxA, rfl⟩ := hA_img ▸ hzU
        exact Set.disjoint_left.mp hdisj
          ⟨by simpa using (hmem_iff u₁ (c₁ - ⟪u₁, p⟫_ℝ) x).mp hz₁,
           by simpa using (hmem_iff u₂ (c₂ - ⟪u₂, p⟫_ℝ) x).mp hz₂⟩ hxA
  · rw [not_nonempty_iff_eq_empty] at hAne; rw [hAne]
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    obtain ⟨c₁, hc₁⟩ := bounded_inner_bound hK u; obtain ⟨c₂, hc₂⟩ := bounded_inner_bound hL u
    exact ⟨fun _ ↦ ⟨u, u, c₁, c₂, hu, hu, hc₁, hc₂, disjoint_bot_right⟩,
      fun _ ↦ disjoint_bot_right⟩

/-- **Affine-Subspace Helly Separation** (`rem:separation`): extension of `lem_separation_helly`
from linear subspaces to arbitrary affine subspaces $A \subseteq E$. -/
theorem lem_separation_affine_helly [FiniteDimensional ℝ E] {K L : Set E} (hK : IsCompact K)
    (hL : IsCompact L) (A : AffineSubspace ℝ E) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (A : Set E) ↔
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤ 2 * (Module.finrank ℝ E + 1) - Module.finrank ℝ A.direction →
        Disjoint (convexHull ℝ (K' : Set E) ∩ convexHull ℝ (L' : Set E)) (A : Set E) := by
  refine ⟨fun h K' L' hK' hL' _ ↦ h.mono_left
    (Set.inter_subset_inter (convexHull_mono hK') (convexHull_mono hL')), fun hfin ↦ ?_⟩
  by_cases hAne : (A : Set E).Nonempty
  · obtain ⟨p, hpA⟩ := hAne
    let t : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-p)
    let tsEmb : E ↪ E := ⟨t.symm, t.symm.injective⟩
    have hK₀ : IsCompact (t '' K) := hK.image (continuous_const.add continuous_id)
    have hL₀ : IsCompact (t '' L) := hL.image (continuous_const.add continuous_id)
    obtain ⟨hA_img, hdisj_equiv⟩ := affine_translate_disj K L hpA
    rw [hdisj_equiv, lem_separation_helly hK₀ hL₀ A.direction]
    intro K₀' L₀' hK₀' hL₀' hcard
    have hsub (S₀ : Finset E) (S : Set E) (hS₀ : (S₀ : Set E) ⊆ t '' S) :
        ((S₀.map tsEmb : Finset E) : Set E) ⊆ S := by
      rw [Finset.coe_map]; rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hyS, hyx⟩ := hS₀ hx
      simpa [tsEmb, ← hyx] using hyS
    have hdisj' := hfin (K₀'.map tsEmb) (L₀'.map tsEmb) (hsub K₀' K hK₀') (hsub L₀' L hL₀')
      (by simpa using hcard)
    have himgS (S₀ : Finset E) : (S₀ : Set E) = t '' ((S₀.map tsEmb : Finset E) : Set E) := by
      ext x
      exact ⟨fun hx ↦ ⟨t.symm x, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩),
        t.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
          obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
          have hzt : t y = z := by rw [← hzy]; exact t.apply_symm_apply z
          rwa [← hyx, hzt]⟩
    have hconv (S : Set E) : convexHull ℝ (t '' S) = t '' convexHull ℝ S := by
      simpa using (t.toAffineMap.image_convexHull S).symm
    rwa [himgS K₀', himgS L₀', hconv, hconv, ← Set.image_inter t.injective, hA_img,
      Set.disjoint_image_iff t.injective]
  · rw [not_nonempty_iff_eq_empty] at hAne; rw [hAne]; exact disjoint_bot_right

/-- **Relative Affine-Subspace Helly Separation** (`rem:separation`): when compact sets
$K, L \subseteq H$ and a nonempty affine subspace $A \le H$ lie inside an ambient affine subspace
$H \subseteq E$, disjointness of $\mathrm{conv}(K) \cap \mathrm{conv}(L)$ from $A$ is equivalent
to disjointness for all finite subsets $K' \subseteq K$, $L' \subseteq L$ with
$|K'| + |L'| \le 2(\dim H + 1) - \dim A$. -/
theorem lem_separation_affine_helly_relative [FiniteDimensional ℝ E] {K L : Set E}
    (hK : IsCompact K) (hL : IsCompact L) {A H : AffineSubspace ℝ E} (hAH : A ≤ H)
    (hA : (A : Set E).Nonempty) (hKH : K ⊆ (H : Set E)) (hLH : L ⊆ (H : Set E)) :
    Disjoint (convexHull ℝ K ∩ convexHull ℝ L) (A : Set E) ↔
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card ≤
          2 * (Module.finrank ℝ H.direction + 1) - Module.finrank ℝ A.direction →
        Disjoint (convexHull ℝ (K' : Set E) ∩ convexHull ℝ (L' : Set E)) (A : Set E) := by
  refine ⟨fun h K' L' hK' hL' _ ↦ h.mono_left
    (Set.inter_subset_inter (convexHull_mono hK') (convexHull_mono hL')), fun hfin ↦ ?_⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨p, hpA⟩ := hA; have hpH : p ∈ H := hAH hpA
  let f : H.direction →ᵃ[ℝ] E :=
    { toFun := fun w ↦ p + (w : E), linear := H.direction.subtype,
      map_vadd' := fun w v ↦ by simp [vadd_eq_add]; abel }
  have hf_apply (w : H.direction) : f w = p + (w : E) := rfl
  have hf_inj : Function.Injective f := fun _ _ hw ↦ Subtype.ext (by simpa [hf_apply] using hw)
  let g : E → H.direction := fun x ↦ H.direction.orthogonalProjectionOnto (x - p)
  have hfg_of_mem : ∀ x ∈ H, f (g x) = x := fun x hx ↦ by
    have hxp : x - p ∈ H.direction := by
      simpa [vsub_eq_sub] using (H.vsub_right_mem_direction_iff_mem hpH x).mpr hx
    calc f (g x) = p + H.direction.starProjection (x - p) := rfl
      _ = p + (x - p) := by rw [Submodule.starProjection_eq_self_iff.mpr hxp]
      _ = x := add_sub_cancel p x
  have hf_img : ∀ S : Set E, S ⊆ (H : Set E) → f '' (g '' S) = S := fun S hS ↦ by
    ext x; exact ⟨by rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩; rwa [hfg_of_mem y (hS hyS)],
      fun hxS ↦ ⟨g x, mem_image_of_mem g hxS, hfg_of_mem x (hS hxS)⟩⟩
  let K₀ := g '' K; let L₀ := g '' L
  have hfK : f '' K₀ = K := hf_img K hKH; have hfL : f '' L₀ = L := hf_img L hLH
  let U : Submodule ℝ H.direction := A.direction.comap H.direction.subtype
  have hfinU : Module.finrank ℝ U = Module.finrank ℝ A.direction :=
    ({ toFun := fun w ↦ ⟨(w.1 : E), w.2⟩, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl,
       invFun := fun w ↦ ⟨⟨w.1, AffineSubspace.direction_le hAH w.2⟩, w.2⟩,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } : U ≃ₗ[ℝ] A.direction).finrank_eq
  have hA_pre : (U : Set H.direction) = f ⁻¹' (A : Set E) := by
    ext w
    rw [SetLike.mem_coe, mem_preimage, SetLike.mem_coe, hf_apply,
      ← A.vsub_right_mem_direction_iff_mem hpA]
    simp [U, vsub_eq_sub]
  rw [← hfK, ← hfL, ← f.image_convexHull K₀, ← f.image_convexHull L₀, ← Set.image_inter hf_inj]
  refine Set.disjoint_iff.mpr ?_; rintro _ ⟨⟨w, ⟨hwK, hwL⟩, rfl⟩, hwA⟩
  have hg_cont : Continuous g :=
    H.direction.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
  have hsub_disj : Disjoint (convexHull ℝ K₀ ∩ convexHull ℝ L₀) (U : Set H.direction) := by
    rw [lem_separation_helly (hK.image hg_cont) (hL.image hg_cont) U]
    intro K₀' L₀' hK₀' hL₀' hcard
    let fEmb : H.direction ↪ E := ⟨f, hf_inj⟩
    have hdisj' := hfin (K₀'.map fEmb) (L₀'.map fEmb)
      (by rw [Finset.coe_map, ← hfK]; exact Set.image_mono hK₀')
      (by rw [Finset.coe_map, ← hfL]; exact Set.image_mono hL₀') (by simpa [← hfinU] using hcard)
    rw [Finset.coe_map, Finset.coe_map] at hdisj'
    change Disjoint (convexHull ℝ (⇑f '' ↑K₀') ∩ convexHull ℝ (⇑f '' ↑L₀')) ↑A at hdisj'
    rw [← f.image_convexHull, ← f.image_convexHull, ← Set.image_inter hf_inj] at hdisj'
    refine Set.disjoint_left.mpr fun q hq hqU ↦ ?_
    refine Set.disjoint_left.mp hdisj' (mem_image_of_mem f hq) ?_
    rwa [hA_pre, mem_preimage] at hqU
  exact Set.disjoint_left.mp hsub_disj ⟨hwK, hwL⟩ (by rwa [hA_pre, mem_preimage])

end RemarkSeparation

/-! ### Sharpness of the Subspace Kirchberger Bound (`rem:separation`) -/

section Sharpness

private lemma exists_adapted_orthonormal_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Submodule ℝ E} {d : ℕ}
    (hd : Module.finrank ℝ U = d) :
    ∃ b : Basis (Fin (Module.finrank ℝ E)) ℝ E, Orthonormal ℝ b ∧
      (∀ i : Fin (Module.finrank ℝ E), i.val < d → b i ∈ U) ∧
      (∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → b i ∈ Uᗮ) := by
  let n := Module.finrank ℝ E; have hdn : d ≤ n := hd ▸ Submodule.finrank_le U
  have hdperp : Module.finrank ℝ Uᗮ = n - d := by
    have := U.finrank_add_finrank_orthogonal; rw [hd] at this; omega
  let bU : OrthonormalBasis (Fin d) ℝ U := (stdOrthonormalBasis ℝ U).reindex (finCongr hd)
  let bUperp : OrthonormalBasis (Fin (n - d)) ℝ Uᗮ :=
    (stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hdperp)
  let e : Fin n → E := fun i ↦
    if hi : i.val < d then (bU ⟨i.val, hi⟩ : E) else (bUperp ⟨i.val - d, by omega⟩ : E)
  have he_ortho : Orthonormal ℝ e := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · by_cases hi : i.val < d
      · simp only [e, hi, ↓reduceDIte]; exact bU.orthonormal.1 ⟨i.val, hi⟩
      · simp only [e, hi, ↓reduceDIte]; exact bUperp.orthonormal.1 ⟨i.val - d, by omega⟩
    · by_cases hi : i.val < d <;> by_cases hj : j.val < d <;> simp only [e, hi, hj, ↓reduceDIte]
      · exact bU.orthonormal.2 fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      · rw [real_inner_comm]
        exact (U.mem_orthogonal' _).mp (bUperp ⟨j.val - d, by omega⟩).2 _ (bU ⟨i.val, hi⟩).2
      · exact (U.mem_orthogonal' _).mp (bUperp ⟨i.val - d, by omega⟩).2 _ (bU ⟨j.val, hj⟩).2
      · exact bUperp.orthonormal.2 fun h ↦
          hij (Fin.ext (by have := congrArg (Fin.val : Fin (n - d) → ℕ) h; dsimp at this; omega))
  let b := basisOfLinearIndependentOfCardEqFinrank' e he_ortho.linearIndependent
    (Fintype.card_fin n)
  have hb_coe : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank' e _ _
  refine ⟨b, by simpa [hb_coe] using he_ortho, fun i hi ↦ by simp [hb_coe, e, hi], fun i hi ↦ ?_⟩
  have hnot : ¬ (i.val < d) := by omega
  simp [hb_coe, e, hnot]

private lemma basis_inner_ite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : Fin n → E) (hb : Orthonormal ℝ b) (i j : Fin n) :
    ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [hb.1 i]
  · simp [hij, hb.2 hij]

private lemma inner_basis_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : Fin n → E) (hb : Orthonormal ℝ b) (c : Fin n → ℝ) (k : Fin n) :
    ⟪b k, ∑ i : Fin n, c i • b i⟫_ℝ = c k := by
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_right, basis_inner_ite b hb k k, ite_eq_left rfl, mul_one]
  · intro i _ hik
    rw [real_inner_smul_right, basis_inner_ite b hb k i, ite_eq_right hik.symm, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ k))

private lemma sharp_u_coord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (b : Fin n → E) (hb : Orthonormal ℝ b) (d : ℕ) (k : Fin n) :
    ⟪b k, (1 / (3 * (n : ℝ) - (d : ℝ))) • ∑ i : Fin n, if i.val < d then b i else 0⟫_ℝ =
      if k.val < d then 1 / (3 * (n : ℝ) - (d : ℝ)) else 0 := by
  have hsum := inner_basis_sum b hb (fun i : Fin n ↦ if i.val < d then (1 : ℝ) else 0) k
  have heq : (∑ i : Fin n, (if i.val < d then (1 : ℝ) else 0) • b i) =
      ∑ i : Fin n, if i.val < d then b i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.val < d <;> simp [hi]
  rw [real_inner_smul_right, ← heq, hsum]; by_cases hk : k.val < d <;> simp [hk]

private lemma extend_convex_weights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S' S : Finset E} (hsub : (S' : Set E) ⊆ S) {x : E} (hx : x ∈ convexHull ℝ (S' : Set E)) :
    ∃ w : E → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ ∑ y ∈ S, w y • y = x ∧
      ∀ y, y ∉ S' → w y = 0 := by
  classical
  obtain ⟨w', hw'_nn, hw'_sum1, hw'_eq⟩ := Finset.mem_convexHull'.mp hx
  let w : E → ℝ := fun y ↦ if y ∈ S' then w' y else 0
  refine ⟨w, fun y _ ↦ by by_cases hy : y ∈ S' <;> simp [w, hy, hw'_nn], ?_, ?_,
    fun y hy ↦ by simp [w, hy]⟩
  · calc ∑ y ∈ S, w y = ∑ y ∈ S', w y :=
          (Finset.sum_subset (Finset.coe_subset.mp hsub) fun y _ hy ↦ by simp [w, hy]).symm
      _ = ∑ y ∈ S', w' y := Finset.sum_congr rfl fun y hy ↦ by simp [w, hy]
      _ = 1 := hw'_sum1
  · calc ∑ y ∈ S, w y • y = ∑ y ∈ S', w y • y :=
          (Finset.sum_subset (Finset.coe_subset.mp hsub) fun y _ hy ↦ by simp [w, hy]).symm
      _ = ∑ y ∈ S', w' y • y := Finset.sum_congr rfl fun y hy ↦ by simp [w, hy]
      _ = x := hw'_eq

private lemma sharpness_witnesses {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {U : Submodule ℝ E} {d : ℕ}
    (hd : Module.finrank ℝ U = d) (b : Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (hb_ortho : Orthonormal ℝ b)
    (hb_perp : ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → b i ∈ Uᗮ) :
    let n := Module.finrank ℝ E
    let u : E := (1 / (3 * (n : ℝ) - (d : ℝ))) • ∑ i : Fin n, if i.val < d then b i else 0
    ∃ K L : Finset E, K.card = n + 1 ∧ L.card = n + 1 - d ∧
      u ∈ convexHull ℝ (K : Set E) ∧ u ∈ convexHull ℝ (L : Set E) ∧
      (∀ w : E → ℝ, (∀ x ∈ K, 0 ≤ w x) → ∑ x ∈ K, w x = 1 → ∑ x ∈ K, w x • x = u →
        ∀ x ∈ K, 0 < w x) ∧
      (∀ x ∈ U, ∀ w : E → ℝ, (∀ y ∈ L, 0 ≤ w y) → ∑ y ∈ L, w y = 1 →
        ∑ y ∈ L, w y • y = x → (∀ y ∈ L, 0 < w y) ∧ x = u) := by
  intro n u
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdn : d ≤ n := hd ▸ Submodule.finrank_le U
  have h3nd_pos : 0 < 3 * (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn; linarith
  have h3n2d_pos : 0 < 3 * (n : ℝ) - 2 * (d : ℝ) := by
    have : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn; linarith
  have half_inner (s : ℝ) (k : Fin n) : ⟪b k, s • ∑ i : Fin n, b i⟫_ℝ = s := by
    have hsum := inner_basis_sum b hb_ortho (fun _ ↦ (1 : ℝ)) k
    simp only [one_smul] at hsum; rw [real_inner_smul_right, hsum, mul_one]
  let l₀ : E := (1 / (2 * (n : ℝ))) • ∑ i : Fin n, b i
  let k₀ : E := (-(1 / (2 * (n : ℝ)))) • ∑ i : Fin n, b i
  let idxTail : Fin (n - d) → Fin n := fun j ↦ ⟨d + j.val, by omega⟩
  have hidx : Function.Injective idxTail := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxTail] at this; omega)
  let fL : Fin (n - d) ↪ E := ⟨fun j ↦ -b (idxTail j), fun _ _ h ↦
    hidx (hb_ortho.linearIndependent.injective (neg_inj.mp h))⟩
  let fb : Fin n ↪ E := ⟨b, hb_ortho.linearIndependent.injective⟩
  have hfL_apply (j : Fin (n - d)) : fL j = -b (idxTail j) := rfl
  have hfb_apply (k : Fin n) : fb k = b k := rfl
  have hl₀ : l₀ ∉ Finset.univ.map fL := fun hmem ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
    have h1 := congrArg (fun z ↦ ⟪b (idxTail j), z⟫_ℝ) hj
    rw [hfL_apply, inner_neg_right, basis_inner_ite b hb_ortho, ite_eq_left rfl, half_inner] at h1
    linarith [div_pos one_pos (mul_pos two_pos hn_pos)]
  have hk₀ : k₀ ∉ Finset.univ.map fb := fun hmem ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
    have h1 := congrArg (fun z ↦ ⟪b j, z⟫_ℝ) hj
    rw [hfb_apply, basis_inner_ite b hb_ortho, ite_eq_left rfl, half_inner] at h1
    linarith [div_pos one_pos (mul_pos two_pos hn_pos)]
  let L : Finset E := (Finset.univ.map fL).cons l₀ hl₀
  let K : Finset E := (Finset.univ.map fb).cons k₀ hk₀
  have htail_sum (k : Fin n) (c : Fin (n - d) → ℝ) : ∑ j : Fin (n - d), ⟪b k, c j • fL j⟫_ℝ =
      -(if hk : d ≤ k.val then c ⟨k.val - d, by omega⟩ else 0) := by
    have heval (j : Fin (n - d)) : ⟪b k, c j • fL j⟫_ℝ =
        -c j * (if k = idxTail j then (1 : ℝ) else 0) := by
      rw [hfL_apply, real_inner_smul_right, inner_neg_right, basis_inner_ite b hb_ortho]; ring
    simp_rw [heval]
    by_cases hk : d ≤ k.val
    · have hkq : k = idxTail ⟨k.val - d, by omega⟩ := Fin.ext (by dsimp [idxTail]; omega)
      rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val - d, by omega⟩]
      · rw [ite_eq_left hkq, mul_one]
      · exact fun j _ hj ↦ by
          rw [ite_eq_right fun h ↦ hj (hidx (hkq.symm.trans h)).symm, mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hk, neg_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right fun h ↦ by have := congrArg Fin.val h; dsimp [idxTail] at this; omega,
          mul_zero]
  have hsum_d : ∑ k : Fin n, (if k.val < d then 1 / (3 * (n : ℝ) - (d : ℝ)) else 0) =
      (d : ℝ) / (3 * (n : ℝ) - (d : ℝ)) := by
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.val < d) =
        Finset.univ.image (Fin.castLE hdn) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    have hcard_lt : (Finset.univ.filter (fun k : Fin n ↦ k.val < d)).card = d := by
      rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hdn), Finset.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one_div]
  let lam₀ : ℝ := 2 * (3 * (n : ℝ) - 2 * (d : ℝ)) / (3 * (3 * (n : ℝ) - (d : ℝ)))
  have hlam₀_pos : 0 < lam₀ :=
    div_pos (mul_pos two_pos h3n2d_pos) (mul_pos (by norm_num) h3nd_pos)
  refine ⟨K, L, by simp [K], by simp [L]; omega, ?_, ?_, ?_, ?_⟩
  · classical
    let w₀ : E → ℝ := fun x ↦ if x = k₀ then lam₀ else ∑ i : Fin n, if b i = x then
      lam₀ / (2 * (n : ℝ)) + (if i.val < d then 1 / (3 * (n : ℝ) - (d : ℝ)) else 0) else 0
    have hw₀_k₀ : w₀ k₀ = lam₀ := by simp only [w₀, ↓reduceIte]
    have hw₀_eval (k : Fin n) : w₀ (fb k) = lam₀ / (2 * (n : ℝ)) +
        (if k.val < d then 1 / (3 * (n : ℝ) - (d : ℝ)) else 0) := by
      have hne : fb k ≠ k₀ := fun h ↦ hk₀ (h ▸ Finset.mem_map_of_mem fb (Finset.mem_univ k))
      simp only [w₀, hne, ↓reduceIte]; rw [hfb_apply, Finset.sum_eq_single k]
      · simp only [↓reduceIte]
      · intro i _ hik; simp [hb_ortho.linearIndependent.injective.ne hik]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    refine Finset.mem_convexHull'.mpr ⟨w₀, fun x hx ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_cons.mp hx with rfl | hxb
      · rw [hw₀_k₀]; exact hlam₀_pos.le
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hxb; rw [hw₀_eval k]; positivity
    · rw [Finset.sum_cons, Finset.sum_map]
      change w₀ k₀ + ∑ k : Fin n, w₀ (fb k) = 1
      simp only [hw₀_k₀, hw₀_eval, Finset.sum_add_distrib, hsum_d, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      dsimp [lam₀]; field_simp [h3nd_pos.ne', hn_pos.ne']; ring
    · rw [Finset.sum_cons, Finset.sum_map]
      refine ext_inner_left_basis b fun k ↦ ?_
      change ⟪b k, w₀ k₀ • k₀ + ∑ i : Fin n, w₀ (fb i) • fb i⟫_ℝ = ⟪b k, u⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, half_inner,
        show (∑ i : Fin n, w₀ (fb i) • fb i) = ∑ i : Fin n, w₀ (fb i) • b i from rfl,
        inner_basis_sum b hb_ortho, hw₀_k₀, hw₀_eval k, sharp_u_coord b hb_ortho d k]; ring
  · classical
    let wL : E → ℝ := fun y ↦
      if y = l₀ then 2 * (n : ℝ) / (3 * (n : ℝ) - (d : ℝ)) else 1 / (3 * (n : ℝ) - (d : ℝ))
    have hwL_l₀ : wL l₀ = 2 * (n : ℝ) / (3 * (n : ℝ) - (d : ℝ)) := by simp only [wL, ↓reduceIte]
    have hwL_tail (j : Fin (n - d)) : wL (fL j) = 1 / (3 * (n : ℝ) - (d : ℝ)) := by
      have hne : fL j ≠ l₀ := fun h ↦ hl₀ (h ▸ Finset.mem_map_of_mem fL (Finset.mem_univ j))
      simp only [wL, hne, ↓reduceIte]
    refine Finset.mem_convexHull'.mpr ⟨wL, fun y _ ↦ ?_, ?_, ?_⟩
    · by_cases hy : y = l₀ <;> simp only [wL, hy, ↓reduceIte] <;> positivity
    · calc ∑ y ∈ L, wL y = wL l₀ + ∑ j : Fin (n - d), wL (fL j) := by
            rw [Finset.sum_cons, Finset.sum_map]
        _ = 2 * (n : ℝ) / (3 * (n : ℝ) - (d : ℝ)) +
              ((n - d : ℕ) : ℝ) * (1 / (3 * (n : ℝ) - (d : ℝ))) := by
            simp only [hwL_l₀, hwL_tail, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (3 * (n : ℝ) - (d : ℝ)) / (3 * (n : ℝ) - (d : ℝ)) := by rw [Nat.cast_sub hdn]; ring
        _ = 1 := div_self h3nd_pos.ne'
    · rw [Finset.sum_cons, Finset.sum_map]
      refine ext_inner_left_basis b fun k ↦ ?_
      change ⟪b k, wL l₀ • l₀ + ∑ j : Fin (n - d), wL (fL j) • fL j⟫_ℝ = ⟪b k, u⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, half_inner, inner_sum, htail_sum,
        sharp_u_coord b hb_ortho d k, hwL_l₀]; simp_rw [hwL_tail]
      by_cases hk : k.val < d
      · have hk_not : ¬ (d ≤ k.val) := by omega
        simp only [hk, ↓reduceIte, hk_not, ↓reduceDIte, neg_zero, add_zero]
        field_simp [hn_pos.ne']; dsimp only [n]; ring
      · have hk_ge : d ≤ k.val := by omega
        simp only [hk, ↓reduceIte, hk_ge, ↓reduceDIte]
        field_simp [hn_pos.ne']; dsimp only [n]; ring
  · intro w _ hw_sum1 hw_eq x hx
    rw [Finset.sum_cons, Finset.sum_map] at hw_sum1 hw_eq
    have hw_eval (k : Fin n) : w (fb k) = w k₀ / (2 * (n : ℝ)) +
        (if k.val < d then 1 / (3 * (n : ℝ) - (d : ℝ)) else 0) := by
      have h1 := congrArg (fun z ↦ ⟪b k, z⟫_ℝ) hw_eq
      change ⟪b k, w k₀ • k₀ + ∑ i : Fin n, w (fb i) • b i⟫_ℝ = ⟪b k, u⟫_ℝ at h1
      rw [inner_add_right, real_inner_smul_right, half_inner, inner_basis_sum b hb_ortho,
        sharp_u_coord b hb_ortho d k] at h1
      linear_combination h1
    have hw_k₀ : w k₀ = lam₀ := by
      have hsum : w k₀ + ∑ k : Fin n, w (fb k) = 1 := hw_sum1
      simp only [hw_eval, Finset.sum_add_distrib, hsum_d, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsum
      have hhalf : (n : ℝ) * (w k₀ / (2 * (n : ℝ))) = w k₀ / 2 := by field_simp [hn_pos.ne']
      rw [hhalf] at hsum
      calc w k₀ = (2 - 2 * ((d : ℝ) / (3 * (n : ℝ) - (d : ℝ)))) / 3 := by linarith
        _ = lam₀ := by dsimp [lam₀]; field_simp [h3nd_pos.ne']; ring
    rcases Finset.mem_cons.mp hx with rfl | hx_b
    · rwa [hw_k₀]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hx_b; rw [hw_eval k, hw_k₀]; positivity
  · intro x hxU w _ hw_sum1 hw_eq
    rw [Finset.sum_cons, Finset.sum_map] at hw_sum1 hw_eq
    have hcoord (k : Fin n) : ⟪b k, x⟫_ℝ = w l₀ / (2 * (n : ℝ)) -
        if hk : d ≤ k.val then w (fL ⟨k.val - d, by omega⟩) else 0 := by
      rw [← hw_eq, inner_add_right, real_inner_smul_right, half_inner, inner_sum, htail_sum]; ring
    have hw_tail (j : Fin (n - d)) : w (fL j) = w l₀ / (2 * (n : ℝ)) := by
      have hj_ge : d ≤ (idxTail j).val := by dsimp [idxTail]; omega
      have h0 : ⟪b (idxTail j), x⟫_ℝ = 0 := (U.mem_orthogonal' _).mp (hb_perp _ hj_ge) x hxU
      have hc := hcoord (idxTail j)
      have hj_eq : (⟨(idxTail j).val - d, by omega⟩ : Fin (n - d)) = j :=
        Fin.ext (by dsimp [idxTail]; omega)
      simp only [hj_ge, ↓reduceDIte, hj_eq, h0] at hc; linarith
    have hw_l₀ : w l₀ = 2 * (n : ℝ) / (3 * (n : ℝ) - (d : ℝ)) := by
      have hsum : w l₀ + ((n - d : ℕ) : ℝ) * (w l₀ / (2 * (n : ℝ))) = 1 := by
        simpa [hw_tail, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hw_sum1
      rw [Nat.cast_sub hdn] at hsum
      have hmul : w l₀ * (3 * (n : ℝ) - (d : ℝ)) = 2 * (n : ℝ) := by
        have h1 : w l₀ * (2 * (n : ℝ)) + ((n : ℝ) - (d : ℝ)) * w l₀ = 2 * (n : ℝ) := by
          have := congrArg (· * (2 * (n : ℝ))) hsum; field_simp [hn_pos.ne'] at this; linarith
        linarith
      exact eq_div_of_mul_eq h3nd_pos.ne' hmul
    have hw_l₀_pos : 0 < w l₀ := by rw [hw_l₀]; positivity
    refine ⟨fun y hy ↦ ?_, ext_inner_left_basis b fun k ↦ ?_⟩
    · rcases Finset.mem_cons.mp hy with rfl | hy_tail
      · exact hw_l₀_pos
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy_tail
        rw [hw_tail j]; exact div_pos hw_l₀_pos (mul_pos two_pos hn_pos)
    · rw [sharp_u_coord b hb_ortho d k]
      by_cases hk : k.val < d
      · have hk_not : ¬ (d ≤ k.val) := by omega
        rw [hcoord k, dite_eq_right hk_not, sub_zero, hw_l₀, ite_eq_left hk]
        field_simp [hn_pos.ne']; dsimp only [n]; ring
      · rw [ite_eq_right hk]; exact (U.mem_orthogonal' _).mp (hb_perp k (by omega)) x hxU

/-- **Sharpness of the Subspace Kirchberger Bound** (`rem:separation`): in any nontrivial
finite-dimensional real inner product space $E$ of dimension $n = \dim E$ and any subspace
$U \subseteq E$ of dimension $d = \dim U$, there exist finite sets $K, L \subseteq E$ with
$|K| = n + 1$ and $|L| = n + 1 - d$ such that $\mathrm{conv}(K) \cap \mathrm{conv}(L) \cap U \ne
\emptyset$ (so no subspace separation vectors exist), while every pair $K' \subseteq K$,
$L' \subseteq L$ with $|K'| + |L'| < 2(n + 1) - d$ satisfies $\mathrm{conv}(K') \cap
\mathrm{conv}(L') \cap U = \emptyset$ and admits separation vectors. -/
theorem rem_separation_sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {U : Submodule ℝ E} {d : ℕ}
    (hd : Module.finrank ℝ U = d) :
    ∃ K L : Finset E,
      K.card = Module.finrank ℝ E + 1 ∧
      L.card = Module.finrank ℝ E + 1 - d ∧
      (convexHull ℝ (K : Set E) ∩ convexHull ℝ (L : Set E) ∩ (U : Set E)).Nonempty ∧
      ¬ (∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ) ∧
      ∀ (K' L' : Finset E), (K' : Set E) ⊆ K → (L' : Set E) ⊆ L →
        K'.card + L'.card < 2 * (Module.finrank ℝ E + 1) - d →
        Disjoint (convexHull ℝ (K' : Set E) ∩ convexHull ℝ (L' : Set E)) (U : Set E) ∧
        ∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K', ∀ y ∈ L', ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ := by
  let n := Module.finrank ℝ E
  obtain ⟨b, hb_ortho, hb_U, hb_perp⟩ := exists_adapted_orthonormal_basis hd
  let u : E := (1 / (3 * (n : ℝ) - (d : ℝ))) • ∑ i : Fin n, if i.val < d then b i else 0
  have huU : u ∈ U := U.smul_mem _ (U.sum_mem fun i _ ↦ by
    by_cases hi : i.val < d <;> simp [hi, hb_U, U.zero_mem])
  obtain ⟨K, L, hK_card, hL_card, huK, huL, hK_pos, hL_unique⟩ :=
    sharpness_witnesses hd b hb_ortho hb_perp
  have hnonempty : (convexHull ℝ (K : Set E) ∩ convexHull ℝ (L : Set E) ∩ (U : Set E)).Nonempty :=
    ⟨u, ⟨huK, huL⟩, huU⟩
  have hno_sep :
      ¬ (∃ a ∈ U, ∃ v ∈ Uᗮ, ∃ w ∈ Uᗮ,
          ∀ x ∈ K, ∀ y ∈ L, ⟪a + v, x⟫_ℝ < ⟪a + w, y⟫_ℝ) := fun hsep ↦
    (Set.not_disjoint_iff.mpr hnonempty)
      ((lem_separation_one_iff_two K.finite_toSet.isCompact L.finite_toSet.isCompact U).mpr hsep)
  refine ⟨K, L, hK_card, hL_card, hnonempty, hno_sep, fun K' L' hK' hL' hcard_lt ↦ ?_⟩
  have hdisj : Disjoint (convexHull ℝ (K' : Set E) ∩ convexHull ℝ (L' : Set E)) (U : Set E) := by
    rw [Set.disjoint_left]; rintro x ⟨hxK', hxL'⟩ hxU
    obtain ⟨wL, hwL_nn, hwL_sum1, hwL_eq, hwL_out⟩ := extend_convex_weights hL' hxL'
    obtain ⟨hwL_pos, rfl⟩ := hL_unique x hxU wL hwL_nn hwL_sum1 hwL_eq
    have hL_sub_L' : L ⊆ L' := fun y hy ↦ by
      by_contra hy'; exact (hwL_pos y hy).ne' (hwL_out y hy')
    have hL_eq_card : L.card = L'.card :=
      le_antisymm (Finset.card_le_card hL_sub_L') (Finset.card_le_card (Finset.coe_subset.mp hL'))
    have hK'_lt : K'.card < K.card := by omega
    obtain ⟨z, hzK, hzK'⟩ : ∃ z ∈ K, z ∉ K' := by
      by_contra! hall; exact hK'_lt.not_ge (Finset.card_le_card hall)
    obtain ⟨wK, hwK_nn, hwK_sum1, hwK_eq, hwK_out⟩ := extend_convex_weights hK' hxK'
    exact (hK_pos wK hwK_nn hwK_sum1 hwK_eq z hzK).ne' (hwK_out z hzK')
  exact ⟨hdisj,
    (lem_separation_one_iff_two K'.finite_toSet.isCompact L'.finite_toSet.isCompact U).mp hdisj⟩

end Sharpness

end Papers.arxiv_2602_14847
