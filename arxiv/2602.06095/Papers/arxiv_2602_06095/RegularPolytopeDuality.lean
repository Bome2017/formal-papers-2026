module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.RegularPolytopeFaces

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flag-Transitive Regularity and One-Sided Polars of the 24-Cell

This module formalizes maximal flags, flag-transitive Euclidean symmetry
(`Convex.IsRegularPolytope`), and one-sided polars for `polytope24` and `polytope24Dual` in
$\mathbb{H}$ under standard Lean axioms, building on
`Papers.«arxiv-2602.06095».RegularPolytopeFaces`. Combinatorial self-duality
and 16-cell/tesseract polar duality are formalized in
`Papers.«arxiv-2602.06095».RegularPolytopePolar`.

## Main declarations

* `Papers.«arxiv-2602.06095».isFlag_polytope24_iff`: complete characterization of maximal flags of
  `polytope24`.
* `Papers.«arxiv-2602.06095».isRegularPolytope_polytope24`,
  `Papers.«arxiv-2602.06095».isRegularPolytope_polytope24Dual`: flag-transitive regularity of
  `polytope24` and `polytope24Dual`.
* `Papers.«arxiv-2602.06095».oneSidedPolar_polytope24`,
  `Papers.«arxiv-2602.06095».oneSidedPolar_polytope24Dual`: explicit one-sided polars
  $\mathrm{polytope24}^\circ = \sqrt{2}\,\mathrm{polytope24Dual}$ and
  $\mathrm{polytope24Dual}^\circ = \sqrt{2}\,\mathrm{polytope24}$.

## Source correspondence

* `4DLO_bridges.tex`, lines 105–120 and 185–190 in
  `arXiv:2602.06095v2`.
-/

public section

open Set Finset
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

/-- Every maximal chain (flag) of exposed faces of `polytope24` consists of `∅`, `{v}`,
`convexHull ℝ {v, w}`, `convexHull ℝ (T : Set ℍ)`, `convexHull ℝ (C : Set ℍ)`, and `polytope24`,
satisfying `v ∈ T ⊆ C` with `s(v, w) ∈ edges24`, `T ∈ triangles24`, and `C ∈ cells24`. -/
theorem isFlag_polytope24_iff {ℱ : Set (Set ℍ)} :
    Convex.IsFlag polytope24 ℱ ↔
      ∃ (v w : ℍ) (T C : Finset ℍ),
        v ∈ v24 ∧ s(v, w) ∈ edges24 ∧ T ∈ triangles24 ∧ C ∈ cells24 ∧
        v ∈ T ∧ w ∈ T ∧ T ⊆ C ∧
        ℱ = {∅, {v}, convexHull ℝ ({v, w} : Set ℍ), convexHull ℝ (T : Set ℍ),
          convexHull ℝ (C : Set ℍ), polytope24} := by
  classical
  constructor
  · rintro ⟨hℱ_sub, hℱ_chain, hℱ_max⟩
    have hmem_v : ∀ {K : Finset ℍ}, K ⊆ v24 → ∀ x ∈ v24, x ∈ convexHull ℝ (K : Set ℍ) ↔ x ∈ K :=
      fun hKv x hx ↦ mem_convexHull_unit_iff (fun _ hw ↦ norm_eq_one_of_mem_v24 hw) hKv hx
    have h0_mem : (∅ : Set ℍ) ∈ ℱ := by
      have heq := hℱ_max (insert ∅ ℱ) (Set.insert_subset (Convex.isFace_empty _) hℱ_sub)
        (hℱ_chain.insert fun F _ _ ↦ .inl (Set.empty_subset _)) (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _
    have h5_mem : polytope24 ∈ ℱ := by
      have heq := hℱ_max (insert polytope24 ℱ) (Set.insert_subset (Convex.isFace_self _) hℱ_sub)
        (hℱ_chain.insert fun F hF _ ↦ .inr (hℱ_sub hF).subset) (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _
    have hcard_lt_of_ne : ∀ {A B : Set ℍ}, A ∈ ℱ → B ∈ ℱ → A ≠ B →
        (v24.filter (· ∈ A)).card ≠ (v24.filter (· ∈ B)).card := by
      intro A B hA hB hne hceq
      apply hne
      rcases hℱ_chain hA hB hne with hAB | hBA
      · have hfeq := Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, hAB (Finset.mem_filter.mp hx).2⟩) hceq.ge
        rw [polytope24_def] at hℱ_sub
        rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA),
          face_eq_convexHull_filter_local v24 B (hℱ_sub hB), hfeq]
      · have hfeq := Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, hBA (Finset.mem_filter.mp hx).2⟩) hceq.le
        rw [polytope24_def] at hℱ_sub
        rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA),
          face_eq_convexHull_filter_local v24 B (hℱ_sub hB), hfeq]
    have hfilter_eq : ∀ {K : Finset ℍ}, K ⊆ v24 →
        v24.filter (· ∈ convexHull ℝ (K : Set ℍ)) = K := fun hKv ↦ by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx24, hx⟩ ↦ (hmem_v hKv x hx24).mp hx,
        fun hx ↦ ⟨hKv hx, subset_convexHull ℝ _ hx⟩⟩
    have hface_verts : ∀ F ∈ ℱ, ∃ K : Finset ℍ, K ⊆ v24 ∧ F = convexHull ℝ (K : Set ℍ) ∧
        (K = ∅ ∨ K.card = 1 ∨ (∃ p q, s(p, q) ∈ edges24 ∧ K = {p, q}) ∨
          K ∈ triangles24 ∨ K ∈ cells24 ∨ K = v24) := fun F hF ↦ by
      obtain ⟨K, hKv, hFK⟩ := isFace_polytope24_of_subset (hℱ_sub hF)
      refine ⟨K, hKv, hFK, ?_⟩
      have hK_eq : v24.filter (· ∈ F) = K := hFK ▸ hfilter_eq hKv
      rcases isFace_polytope24_iff.mp (hℱ_sub hF) with
        rfl | ⟨v, hv, rfl⟩ | ⟨p, q, he, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨C, hC, rfl⟩ | rfl
      · exact .inl (by rw [← hK_eq]; simp)
      · refine .inr (.inl ?_)
        rw [← hK_eq]
        have heq : v24.filter (· ∈ ({v} : Set ℍ)) = {v} := by
          ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hv, rfl⟩⟩
        exact (congrArg Finset.card heq).trans (Finset.card_singleton v)
      · refine .inr (.inr (.inl ⟨p, q, he, ?_⟩))
        obtain ⟨hp, hq, _⟩ := mem_edges24_iff.mp he
        have hpq24 : ({p, q} : Finset ℍ) ⊆ v24 := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exacts [hp, hq]
        rw [← hK_eq]; simpa [Finset.coe_pair] using hfilter_eq hpq24
      · refine .inr (.inr (.inr (.inl ?_)))
        rw [← hK_eq, hfilter_eq (mem_triangles24_iff.mp hT).1]; exact hT
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        have hC24 : C ⊆ v24 := by
          obtain ⟨c, _, rfl⟩ := mem_cells24_iff.mp hC
          exact fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
        rw [← hK_eq, hfilter_eq hC24]; exact hC
      · refine .inr (.inr (.inr (.inr (.inr ?_))))
        rw [← hK_eq, polytope24_def, hfilter_eq Finset.Subset.rfl]
    have hcard_F : ∀ F ∈ ℱ, (v24.filter (· ∈ F)).card ∈ ({0, 1, 2, 3, 6, 24} : Set ℕ) := by
      intro F hF
      obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts F hF
      rw [hFK, hfilter_eq hKv]
      rcases hcls with rfl | h1 | ⟨p, q, he, rfl⟩ | hT | hC | rfl
      · simp
      · simp [h1]
      · obtain ⟨hp, _, hip⟩ := mem_edges24_iff.mp he
        have hpq : p ≠ q := fun h ↦ by
          subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp] at hip
          norm_num at hip
        simp [Finset.card_pair hpq]
      · simp [(mem_triangles24_iff.mp hT).2.1]
      · obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC
        simp [← hCc, card_octahedralCell hc]
      · simp [card_v24]
    have insert_mem_of_chain : ∀ {F₀ : Set ℍ}, Convex.IsFace polytope24 F₀ →
        (∀ A ∈ ℱ, F₀ ⊆ A ∨ A ⊆ F₀) → F₀ ∈ ℱ := fun {F₀} hF₀ hcomp ↦ by
      have heq := hℱ_max (insert F₀ ℱ) (Set.insert_subset hF₀ hℱ_sub)
        (hℱ_chain.insert fun A hA _ ↦ hcomp A hA) (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _
    have h_cell_exists : ∃ C ∈ cells24, convexHull ℝ (C : Set ℍ) ∈ ℱ := by
      by_contra hnocell
      have hle3 : ∀ F ∈ ℱ, F ≠ polytope24 → (v24.filter (· ∈ F)).card ≤ 3 := by
        intro F hF hne
        have hc := hcard_F F hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with h0 | h1 | h2 | h3 | h6 | h24
        · omega
        · omega
        · omega
        · omega
        · exfalso; apply hnocell
          obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts F hF
          rw [hFK, hfilter_eq hKv] at h6
          rcases hcls with rfl | h1' | ⟨p, q, he, rfl⟩ | hT | hC | rfl
          · simp at h6
          · simp [h1'] at h6
          · obtain ⟨hp, _, hip⟩ := mem_edges24_iff.mp he
            have hpq : p ≠ q := fun h ↦ by
              subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp] at hip
              norm_num at hip
            rw [Finset.card_pair hpq] at h6; contradiction
          · rw [(mem_triangles24_iff.mp hT).2.1] at h6; contradiction
          · exact ⟨K, hC, hFK ▸ hF⟩
          · rw [card_v24] at h6; contradiction
        · exfalso; apply hne
          obtain ⟨K, hKv, hFK, _⟩ := hface_verts F hF
          rw [hFK, hfilter_eq hKv] at h24
          have : K = v24 := Finset.eq_of_subset_of_card_le hKv (by rw [h24, card_v24])
          rw [hFK, this, polytope24_def]
      have hex_max : ∃ Fₘ ∈ ℱ, Fₘ ≠ polytope24 ∧ ∀ A ∈ ℱ, A ≠ polytope24 → A ⊆ Fₘ := by
        let S_cards : Finset ℕ := (Finset.range 4).filter fun n ↦
          ∃ F ∈ ℱ, F ≠ polytope24 ∧ (v24.filter (· ∈ F)).card = n
        have h0in : 0 ∈ S_cards := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
          ∅, h0_mem, fun h ↦ by
            have := congrArg (fun S : Set ℍ ↦ (1 : ℍ) ∈ S) h
            have h1p : (1 : ℍ) ∈ polytope24 :=
              polytope24_def ▸ subset_convexHull ℝ _ ((mem_v24_iff 1).mpr (.inr one_mem_v8))
            simp [h1p] at this,
          by simp⟩
        let m := S_cards.max' ⟨0, h0in⟩
        obtain ⟨_, hm⟩ := Finset.mem_filter.mp (Finset.max'_mem S_cards ⟨0, h0in⟩)
        obtain ⟨Fₘ, hFₘ, hneₘ, hcardₘ⟩ := hm
        refine ⟨Fₘ, hFₘ, hneₘ, fun A hA hAne ↦ ?_⟩
        by_cases hAm : A = Fₘ
        · rw [hAm]
        · rcases hℱ_chain hA hFₘ hAm with hsub | hsup
          · exact hsub
          · exfalso
            have hcA := hle3 A hA hAne
            have hcA_in : (v24.filter (· ∈ A)).card ∈ S_cards :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), A, hA, hAne, rfl⟩
            have hle_m : (v24.filter (· ∈ A)).card ≤ m := Finset.le_max' S_cards _ hcA_in
            have hsub_v : (v24.filter (· ∈ Fₘ)) ⊆ (v24.filter (· ∈ A)) := fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
            have heq_v := Finset.eq_of_subset_of_card_le hsub_v (by rw [hcardₘ]; exact hle_m)
            rw [polytope24_def] at hℱ_sub
            have hAF : A = Fₘ := by
              rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA),
                face_eq_convexHull_filter_local v24 Fₘ (hℱ_sub hFₘ), heq_v]
            exact hAm hAF
      obtain ⟨Fₘ, hFₘ, hneₘ, hmaxₘ⟩ := hex_max
      have h_cell_of_Fₘ : ∃ C ∈ cells24, Fₘ ⊆ convexHull ℝ (C : Set ℍ) := by
        have hFₘ_le := hle3 Fₘ hFₘ hneₘ
        obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts Fₘ hFₘ
        rw [hFK, hfilter_eq hKv] at hFₘ_le
        rcases hcls with rfl | h1 | ⟨p, q, he, rfl⟩ | hT | hC | rfl
        · refine ⟨octahedralCell dualShift,
            mem_cells24_iff.mpr ⟨dualShift, dualShift_mem_v24Dual, rfl⟩, by simp [hFK]⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          have hv : v ∈ v24 := hKv (by simp)
          have hdv : (dualOctahedralCell v).Nonempty :=
            Finset.card_pos.mp (by rw [card_dualOctahedralCell hv]; decide)
          obtain ⟨c, hc⟩ := hdv
          obtain ⟨hc24, hip⟩ := mem_dualOctahedralCell_iff.mp hc
          refine ⟨octahedralCell c, mem_cells24_iff.mpr ⟨c, hc24, rfl⟩, ?_⟩
          rw [hFK]
          exact convexHull_mono fun x hx ↦ by
            simp only [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx
            exact Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hv, by rwa [real_inner_comm]⟩)
        · obtain ⟨hp, hq, hip⟩ := mem_edges24_iff.mp he
          let L := quatLeftMulIsometry p (norm_eq_one_of_mem_v24 hp)
          have hp_eq : p = L 1 := by simp [L, quatLeftMulIsometry_apply]
          have hq' : L.symm q ∈ vertexNeighbors24 1 := by
            have hq_symm : L.symm q = star p * q := by simp [L, quatLeftMulIsometry_symm_apply]
            refine mem_vertexNeighbors24_iff.mpr
              ⟨hq_symm ▸ mul_mem_v24 (star_mem_v24_iff.mpr hp) hq, ?_⟩
            rw [← L.inner_map_map, L.apply_symm_apply, ← hp_eq]; exact hip
          obtain ⟨hre, h1, _, _⟩ := mem_vertexNeighbors24_one_iff.mp hq'
          let s1 : ℝ := if (L.symm q).imI = 1 / 2 then 1 else -1
          have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
          let c0 : ℍ := (1 / Real.sqrt 2) • ((1 : ℝ) • quatBasis 0 + s1 • quatBasis 1)
          have hc0 : c0 ∈ v24Dual :=
            (mem_v24Dual_iff _).mpr ⟨0, 1, by decide, 1, s1, .inl rfl, hs1, rfl⟩
          have h1c0 : (1 : ℍ) ∈ octahedralCell c0 := by
            refine mem_octahedralCell_iff.mpr ⟨(mem_v24_iff 1).mpr (.inr one_mem_v8), ?_⟩
            simp [c0, real_inner_smul_right, inner_add_right, Quaternion.inner_def, qi_def]
          have hqc0 : L.symm q ∈ octahedralCell c0 := by
            refine mem_octahedralCell_iff.mpr ⟨(mem_vertexNeighbors24_iff.mp hq').1, ?_⟩
            have him : s1 * (L.symm q).imI = 1 / 2 := by
              dsimp [s1]; rcases h1 with h1' | h1' <;> simp [h1']; norm_num
            have h0q : ⟪L.symm q, quatBasis 0⟫_ℝ = 1 / 2 := by
              simpa [Quaternion.inner_def] using hre
            have h1q : ⟪L.symm q, quatBasis 1⟫_ℝ = (L.symm q).imI := by
              simp [Quaternion.inner_def, qi_def]
            simp only [c0, real_inner_smul_right, inner_add_right, h0q, h1q]
            rw [him]; ring
          let c := p * c0
          have hc : c ∈ v24Dual := mul_mem_v24Dual_of_v24_v24Dual hp hc0
          have hc_eq : c = L c0 := by simp [c, L, quatLeftMulIsometry_apply]
          refine ⟨octahedralCell c, mem_cells24_iff.mpr ⟨c, hc, rfl⟩, ?_⟩
          rw [hFK]; refine convexHull_mono fun x hx ↦ ?_
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with hx' | hx'
          · rw [hx']
            refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hp, ?_⟩)
            rw [hp_eq, hc_eq, L.inner_map_map]; exact (mem_octahedralCell_iff.mp h1c0).2
          · rw [hx']
            refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hq, ?_⟩)
            rw [← L.apply_symm_apply q, hc_eq, L.inner_map_map]
            exact (mem_octahedralCell_iff.mp hqc0).2
        · obtain ⟨hTsub, hTcard, hpairs⟩ := mem_triangles24_iff.mp hT
          obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hTcard
          have ha : a ∈ v24 := hTsub (by simp)
          have hb : b ∈ v24 := hTsub (by simp)
          have hd : d ∈ v24 := hTsub (by simp)
          let L := quatLeftMulIsometry a (norm_eq_one_of_mem_v24 ha)
          have ha_eq : a = L 1 := by simp [L, quatLeftMulIsometry_apply]
          have hb' : L.symm b ∈ vertexNeighbors24 1 := by
            have hb_symm : L.symm b = star a * b := by simp [L, quatLeftMulIsometry_symm_apply]
            refine mem_vertexNeighbors24_iff.mpr
              ⟨hb_symm ▸ mul_mem_v24 (star_mem_v24_iff.mpr ha) hb, ?_⟩
            rw [← L.inner_map_map, L.apply_symm_apply, ← ha_eq]
            exact hpairs a (by simp) b (by simp) hab
          have hd' : L.symm d ∈ vertexNeighbors24 1 := by
            have hd_symm : L.symm d = star a * d := by simp [L, quatLeftMulIsometry_symm_apply]
            refine mem_vertexNeighbors24_iff.mpr
              ⟨hd_symm ▸ mul_mem_v24 (star_mem_v24_iff.mpr ha) hd, ?_⟩
            rw [← L.inner_map_map, L.apply_symm_apply, ← ha_eq]
            exact hpairs a (by simp) d (by simp) had
          have hbd_ip : ⟪L.symm b, L.symm d⟫_ℝ = 1 / 2 := by
            rw [L.symm.inner_map_map]; exact hpairs b (by simp) d (by simp) hbd
          obtain ⟨hb0, hb1, hb2, hb3⟩ := mem_vertexNeighbors24_one_iff.mp hb'
          obtain ⟨hd0, hd1, hd2, hd3⟩ := mem_vertexNeighbors24_one_iff.mp hd'
          have him_eq : (L.symm b).imI = (L.symm d).imI ∨ (L.symm b).imJ = (L.symm d).imJ := by
            have hip : ⟪L.symm b, L.symm d⟫_ℝ = (L.symm b).re * (L.symm d).re +
                (L.symm b).imI * (L.symm d).imI + (L.symm b).imJ * (L.symm d).imJ +
                (L.symm b).imK * (L.symm d).imK := by rw [Quaternion.inner_def]; simp
            rw [hbd_ip, hb0, hd0] at hip
            by_contra hnot; push Not at hnot
            have hm1 : (L.symm b).imI * (L.symm d).imI = -1 / 4 := by
              have hne1 := hnot.1
              rcases hb1 with h | h <;> rcases hd1 with h' | h' <;> rw [h, h'] at hne1 ⊢ <;>
                first | exact absurd rfl hne1 | norm_num
            have hm2 : (L.symm b).imJ * (L.symm d).imJ = -1 / 4 := by
              have hne2 := hnot.2
              rcases hb2 with h | h <;> rcases hd2 with h' | h' <;> rw [h, h'] at hne2 ⊢ <;>
                first | exact absurd rfl hne2 | norm_num
            have hm3 : (L.symm b).imK * (L.symm d).imK ≤ 1 / 4 := by
              rcases hb3 with h | h <;> rcases hd3 with h' | h' <;>
                simp only [h, h'] <;> norm_num
            linarith
          rcases him_eq with him1 | him2
          · let s1 : ℝ := if (L.symm b).imI = 1 / 2 then 1 else -1
            have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
            let c0 : ℍ := (1 / Real.sqrt 2) • ((1 : ℝ) • quatBasis 0 + s1 • quatBasis 1)
            have hc0 : c0 ∈ v24Dual := (mem_v24Dual_iff _).mpr
              ⟨0, 1, by decide, 1, s1, .inl rfl, hs1, rfl⟩
            have hc0_ip (x : ℍ) (hx0 : x.re = 1 / 2) (hx1 : x.imI = (L.symm b).imI) :
                ⟪x, c0⟫_ℝ = 1 / Real.sqrt 2 := by
              have h0x : ⟪x, quatBasis 0⟫_ℝ = 1 / 2 := by simpa [Quaternion.inner_def] using hx0
              have h1x : ⟪x, quatBasis 1⟫_ℝ = x.imI := by simp [Quaternion.inner_def, qi_def]
              have him : s1 * x.imI = 1 / 2 := by
                rw [hx1]; dsimp [s1]; rcases hb1 with h | h <;> simp [h]; norm_num
              simp only [c0, real_inner_smul_right, inner_add_right, h0x, h1x, him]; ring
            let c := a * c0
            have hc : c ∈ v24Dual := mul_mem_v24Dual_of_v24_v24Dual ha hc0
            have hc_eq : c = L c0 := by simp [c, L, quatLeftMulIsometry_apply]
            refine ⟨octahedralCell c, mem_cells24_iff.mpr ⟨c, hc, rfl⟩, ?_⟩
            rw [hFK]; refine convexHull_mono fun y hy ↦ ?_
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hy
            rcases hy with hy' | hy' | hy'
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨ha, ?_⟩)
              rw [ha_eq, hc_eq, L.inner_map_map]
              simp [c0, real_inner_smul_right, inner_add_right, Quaternion.inner_def, qi_def]
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hb, ?_⟩)
              rw [← L.apply_symm_apply b, hc_eq, L.inner_map_map]; exact hc0_ip _ hb0 rfl
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hd, ?_⟩)
              rw [← L.apply_symm_apply d, hc_eq, L.inner_map_map]; exact hc0_ip _ hd0 him1.symm
          · let s2 : ℝ := if (L.symm b).imJ = 1 / 2 then 1 else -1
            have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
            let c0 : ℍ := (1 / Real.sqrt 2) • ((1 : ℝ) • quatBasis 0 + s2 • quatBasis 2)
            have hc0 : c0 ∈ v24Dual := (mem_v24Dual_iff _).mpr
              ⟨0, 2, by decide, 1, s2, .inl rfl, hs2, rfl⟩
            have hc0_ip (x : ℍ) (hx0 : x.re = 1 / 2) (hx2 : x.imJ = (L.symm b).imJ) :
                ⟪x, c0⟫_ℝ = 1 / Real.sqrt 2 := by
              have h0x : ⟪x, quatBasis 0⟫_ℝ = 1 / 2 := by simpa [Quaternion.inner_def] using hx0
              have h2x : ⟪x, quatBasis 2⟫_ℝ = x.imJ := by simp [Quaternion.inner_def, qj_def]
              have him : s2 * x.imJ = 1 / 2 := by
                rw [hx2]; dsimp [s2]; rcases hb2 with h | h <;> simp [h]; norm_num
              simp only [c0, real_inner_smul_right, inner_add_right, h0x, h2x, him]; ring
            let c := a * c0
            have hc : c ∈ v24Dual := mul_mem_v24Dual_of_v24_v24Dual ha hc0
            have hc_eq : c = L c0 := by simp [c, L, quatLeftMulIsometry_apply]
            refine ⟨octahedralCell c, mem_cells24_iff.mpr ⟨c, hc, rfl⟩, ?_⟩
            rw [hFK]; refine convexHull_mono fun y hy ↦ ?_
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hy
            rcases hy with hy' | hy' | hy'
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨ha, ?_⟩)
              rw [ha_eq, hc_eq, L.inner_map_map]
              simp [c0, real_inner_smul_right, inner_add_right, Quaternion.inner_def, qj_def]
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hb, ?_⟩)
              rw [← L.apply_symm_apply b, hc_eq, L.inner_map_map]; exact hc0_ip _ hb0 rfl
            · rw [hy']
              refine Finset.mem_coe.mpr (mem_octahedralCell_iff.mpr ⟨hd, ?_⟩)
              rw [← L.apply_symm_apply d, hc_eq, L.inner_map_map]; exact hc0_ip _ hd0 him2.symm
        · exact ⟨K, hC, hFK ▸ Subset.rfl⟩
        · simp [card_v24] at hFₘ_le
      obtain ⟨C, hC, hFₘC⟩ := h_cell_of_Fₘ
      have hCin : convexHull ℝ (C : Set ℍ) ∈ ℱ :=
        insert_mem_of_chain (isFace_octahedralCell_polytope24 hC) fun A hA ↦ by
          by_cases hAp : A = polytope24
          · left; subst hAp
            obtain ⟨c, _, rfl⟩ := mem_cells24_iff.mp hC
            exact polytope24_def ▸ convexHull_mono fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
          · right; exact (hmaxₘ A hA hAp).trans hFₘC
      exact hnocell ⟨C, hC, hCin⟩
    obtain ⟨C, hC, hCin⟩ := h_cell_exists
    -- Step 2: every face A ∈ ℱ with card < 6 is ⊆ conv(C); extend max such face to T ∈ triangles24.
    have hCsub24 : C ⊆ v24 := by
      obtain ⟨c, _, rfl⟩ := mem_cells24_iff.mp hC
      exact fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
    have h_le3_sub_C : ∀ A ∈ ℱ, (v24.filter (· ∈ A)).card ≤ 3 → A ⊆ convexHull ℝ (C : Set ℍ) := by
      intro A hA hcardA
      by_cases hAC : A = convexHull ℝ (C : Set ℍ)
      · rw [hAC]
      · rcases hℱ_chain hA hCin hAC with hsub | hsup
        · exact hsub
        · exfalso
          have : (v24.filter (· ∈ convexHull ℝ (C : Set ℍ))).card = 6 := by
            obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC
            rw [hfilter_eq hCsub24, ← hCc, card_octahedralCell hc]
          have hle6 : (v24.filter (· ∈ convexHull ℝ (C : Set ℍ))).card ≤
              (v24.filter (· ∈ A)).card := Finset.card_le_card fun x hx ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
          omega
    have h_tri_exists : ∃ T ∈ triangles24, T ⊆ C ∧ convexHull ℝ (T : Set ℍ) ∈ ℱ := by
      by_contra hnotri
      have hle2 : ∀ F ∈ ℱ, (v24.filter (· ∈ F)).card ≤ 3 → (v24.filter (· ∈ F)).card ≤ 2 := by
        intro F hF h3
        have hc := hcard_F F hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with h0 | h1 | h2 | h3' | h6 | h24
        · omega
        · omega
        · omega
        · exfalso; apply hnotri
          obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts F hF
          rw [hFK, hfilter_eq hKv] at h3'
          rcases hcls with rfl | h1' | ⟨p, q, he, rfl⟩ | hT | hC' | rfl
          · simp at h3'
          · simp [h1'] at h3'
          · obtain ⟨hp, _, hip⟩ := mem_edges24_iff.mp he
            have hpq : p ≠ q := fun h ↦ by
              subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp] at hip
              norm_num at hip
            rw [Finset.card_pair hpq] at h3'; contradiction
          · refine ⟨K, hT, ?_, hFK ▸ hF⟩
            have hFC : convexHull ℝ (K : Set ℍ) ⊆ convexHull ℝ (C : Set ℍ) :=
              hFK ▸ h_le3_sub_C F hF h3
            intro x hx; exact (hmem_v hCsub24 x (hKv hx)).mp (hFC (subset_convexHull ℝ _ hx))
          · obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC'
            rw [← hCc, card_octahedralCell hc] at h3'; contradiction
          · rw [card_v24] at h3'; contradiction
        · omega
        · omega
      -- Find largest Fₘ ∈ ℱ with card ≤ 2
      let S_cards : Finset ℕ := (Finset.range 3).filter fun n ↦
        ∃ F ∈ ℱ, (v24.filter (· ∈ F)).card = n
      have h0in : 0 ∈ S_cards := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        ∅, h0_mem, by simp⟩
      let m := S_cards.max' ⟨0, h0in⟩
      obtain ⟨_, Fₘ, hFₘ, hcardₘ⟩ := Finset.mem_filter.mp (Finset.max'_mem S_cards ⟨0, h0in⟩)
      have hm_le2 : m ≤ 2 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S_cards ⟨0, h0in⟩)).1
        omega
      have hmaxₘ : ∀ A ∈ ℱ, (v24.filter (· ∈ A)).card ≤ 3 → A ⊆ Fₘ := fun A hA h3 ↦ by
        by_cases hAF : A = Fₘ
        · rw [hAF]
        · rcases hℱ_chain hA hFₘ hAF with hsub | hsup
          · exact hsub
          · exfalso
            have hcA := hle2 A hA h3
            have hcA_in : (v24.filter (· ∈ A)).card ∈ S_cards :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), A, hA, rfl⟩
            have hle_m : (v24.filter (· ∈ A)).card ≤ m := Finset.le_max' S_cards _ hcA_in
            have hsub_v : v24.filter (· ∈ Fₘ) ⊆ v24.filter (· ∈ A) := fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
            have heq_v := Finset.eq_of_subset_of_card_le hsub_v (by rw [hcardₘ]; exact hle_m)
            rw [polytope24_def] at hℱ_sub
            exact hAF (by rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA),
              face_eq_convexHull_filter_local v24 Fₘ (hℱ_sub hFₘ), heq_v])
      have hFₘ_sub_C : Fₘ ⊆ convexHull ℝ (C : Set ℍ) := h_le3_sub_C Fₘ hFₘ (by omega)
      -- Now map C to octahedralCell dualShift using c ∈ v24Dual!
      obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC
      let r := dualShift * star c
      have hr : r ∈ v24 := mul_mem_v24_of_v24Dual dualShift_mem_v24Dual
        (star_mem_v24Dual_iff.mpr hc)
      let L := quatLeftMulIsometry r (norm_eq_one_of_mem_v24 hr)
      have hLc : L c = dualShift := by
        simp only [L, quatLeftMulIsometry_apply, r]
        rw [mul_assoc, Quaternion.star_mul_self, normSq_eq_one_of_mem_v24Dual hc,
          Quaternion.coe_one, mul_one]
      have hLC : C.image L = octahedralCell dualShift := by
        rw [← hCc]; ext v; simp only [Finset.mem_image, mem_octahedralCell_iff]
        constructor
        · rintro ⟨x, ⟨hx, hip⟩, rfl⟩
          refine ⟨by simpa [L] using mul_mem_v24 hr hx, ?_⟩
          rw [← hLc, L.inner_map_map, hip]
        · rintro ⟨hv, hip⟩
          refine ⟨L.symm v, ⟨by simpa [L] using mul_mem_v24 (star_mem_v24_iff.mpr hr) hv, ?_⟩,
            L.apply_symm_apply v⟩
          rw [← L.inner_map_map, L.apply_symm_apply, hLc, hip]
      -- Find a triangle T ⊆ C containing Fₘ!
      obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts Fₘ hFₘ
      have hKC : K ⊆ C := fun x hx ↦
        (hmem_v hCsub24 x (hKv hx)).mp (hFₘ_sub_C (hFK ▸ subset_convexHull ℝ _ hx))
      have h_tri_of_sub : ∃ T ∈ triangles24, K ⊆ T ∧ T ⊆ C := by
        let K' := K.image L
        have hK'_sub : K' ⊆ octahedralCell dualShift := hLC ▸ Finset.image_subset_image hKC
        let S : Finset (Fin 3 × Bool) := Finset.univ.filter fun p ↦ octAxis p ∈ K'
        have hS_img : S.image octAxis = K' := by
          ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ?_⟩
          have hx' := image_octAxis_eq_octahedralCell_dualShift.symm ▸ hK'_sub hx
          rcases Finset.mem_image.mp hx' with ⟨p, _, hpx⟩
          exact ⟨p, hpx ▸ hx, hpx⟩
        have h_oct_tri (p₀ p₁ p₂ : Fin 3 × Bool) (h01 : p₀.1 ≠ p₁.1) (h02 : p₀.1 ≠ p₂.1)
            (h12 : p₁.1 ≠ p₂.1) :
            let T' : Finset ℍ := {octAxis p₀, octAxis p₁, octAxis p₂}
            T'.image L.symm ∈ triangles24 ∧ T'.image L.symm ⊆ C := by
          intro T'
          have hT'_sub : T' ⊆ octahedralCell dualShift := fun x hx ↦ by
            simp only [T', Finset.mem_insert, Finset.mem_singleton] at hx
            rw [← image_octAxis_eq_octahedralCell_dualShift]
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hT'_24 : T' ⊆ v24 := fun x hx ↦ (mem_octahedralCell_iff.mp (hT'_sub hx)).1
          have hT_sub_C : T'.image L.symm ⊆ C := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            have hy' : y ∈ C.image L := hLC.symm ▸ hT'_sub hy
            rcases Finset.mem_image.mp hy' with ⟨z, hz, hzy⟩
            rwa [← hzy, L.symm_apply_apply]
          have hT_card : (T'.image L.symm).card = 3 := by
            rw [Finset.card_image_of_injective _ L.symm.injective]
            have hn01 : octAxis p₀ ≠ octAxis p₁ :=
              fun h ↦ h01 (congrArg Prod.fst (octAxis_injective h))
            have hn02 : octAxis p₀ ≠ octAxis p₂ :=
              fun h ↦ h02 (congrArg Prod.fst (octAxis_injective h))
            have hn12 : octAxis p₁ ≠ octAxis p₂ :=
              fun h ↦ h12 (congrArg Prod.fst (octAxis_injective h))
            rw [Finset.card_insert_of_notMem (by simp [hn01, hn02]),
              Finset.card_insert_of_notMem (by simp [hn12]), Finset.card_singleton]
          refine ⟨mem_triangles24_iff.mpr ⟨hT_sub_C.trans hCsub24, hT_card, fun x hx y hy hxy ↦ ?_⟩,
            hT_sub_C⟩
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          rw [L.symm.inner_map_map]
          have hxy' : x' ≠ y' := fun h ↦ hxy (h ▸ rfl)
          simp only [T', Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
            first | exact (hxy' rfl).elim
                  | simp [inner_octAxis, h01, h01.symm, h02, h02.symm, h12, h12.symm]
        rw [hFK, hfilter_eq hKv] at hcardₘ
        rcases hcls with rfl | h1 | ⟨p, q, he, rfl⟩ | hT | hC' | rfl
        · obtain ⟨hT', hTC'⟩ := h_oct_tri (0, false) (1, false) (2, false)
            (by decide) (by decide) (by decide)
          exact ⟨_, hT', Finset.empty_subset _, hTC'⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          have hv' : L v ∈ octahedralCell dualShift :=
            hLC ▸ Finset.mem_image_of_mem _ (hKC (by simp))
          rw [← image_octAxis_eq_octahedralCell_dualShift] at hv'
          rcases Finset.mem_image.mp hv' with ⟨⟨i, b⟩, _, hib⟩
          let j : Fin 3 := ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
          let k : Fin 3 := ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
          have hij : i ≠ j := by fin_cases i <;> decide
          have hik : i ≠ k := by fin_cases i <;> decide
          have hjk : j ≠ k := by fin_cases i <;> decide
          obtain ⟨hT', hTC'⟩ := h_oct_tri (i, b) (j, false) (k, false) hij hik hjk
          refine ⟨_, hT', Finset.singleton_subset_iff.mpr ?_, hTC'⟩
          exact Finset.mem_image.mpr ⟨octAxis (i, b), by simp, by rw [hib, L.symm_apply_apply]⟩
        · obtain ⟨hp, hq, hip⟩ := mem_edges24_iff.mp he
          have hp' : L p ∈ octahedralCell dualShift :=
            hLC ▸ Finset.mem_image_of_mem _ (hKC (by simp))
          have hq' : L q ∈ octahedralCell dualShift :=
            hLC ▸ Finset.mem_image_of_mem _ (hKC (by simp))
          rw [← image_octAxis_eq_octahedralCell_dualShift] at hp' hq'
          rcases Finset.mem_image.mp hp' with ⟨a, _, ha⟩
          rcases Finset.mem_image.mp hq' with ⟨b, _, hb⟩
          have hab_ip : ⟪octAxis a, octAxis b⟫_ℝ = 1 / 2 := by
            rw [ha, hb, L.inner_map_map]; exact hip
          have hab1 : a.1 ≠ b.1 := fun h ↦ by
            simp [inner_octAxis, h] at hab_ip
            by_cases h2 : a.2 = b.2 <;> simp [h2] at hab_ip
          let cidx : Fin 3 := ⟨3 - a.1.1 - b.1.1, by omega⟩
          have hac : a.1 ≠ cidx := fun h ↦ by
            have h1 := congrArg Fin.val h; dsimp [cidx] at h1
            have hab' : a.1.1 ≠ b.1.1 := Fin.val_ne_of_ne hab1
            omega
          have hbc : b.1 ≠ cidx := fun h ↦ by
            have h1 := congrArg Fin.val h; dsimp [cidx] at h1
            have hab' : a.1.1 ≠ b.1.1 := Fin.val_ne_of_ne hab1
            omega
          obtain ⟨hT', hTC'⟩ := h_oct_tri a b (cidx, false) hab1 hac hbc
          refine ⟨_, hT', fun x hx ↦ ?_, hTC'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_image.mpr ⟨octAxis a, by simp, by rw [ha, L.symm_apply_apply]⟩
          · exact Finset.mem_image.mpr ⟨octAxis b, by simp, by rw [hb, L.symm_apply_apply]⟩
        · rw [(mem_triangles24_iff.mp hT).2.1] at hcardₘ; omega
        · obtain ⟨c', hc', hCc'⟩ := mem_cells24_iff.mp hC'
          rw [← hCc', card_octahedralCell hc'] at hcardₘ; omega
        · rw [card_v24] at hcardₘ; omega
      obtain ⟨T, hT, hKT, hTC⟩ := h_tri_of_sub
      have hTin : convexHull ℝ (T : Set ℍ) ∈ ℱ :=
        insert_mem_of_chain (isFace_triangle_polytope24 hT) fun A hA ↦ by
          by_cases hA6 : (v24.filter (· ∈ A)).card ≤ 3
          · right; exact (hmaxₘ A hA hA6).trans (hFK ▸ convexHull_mono (Finset.coe_subset.mpr hKT))
          · left
            have hcA := hcard_F A hA
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcA
            have hAC : convexHull ℝ (C : Set ℍ) ⊆ A := by
              rcases hcA with h0 | h1 | h2 | h3 | h6 | h24
              · omega
              · omega
              · omega
              · omega
              · by_cases hAC' : A = convexHull ℝ (C : Set ℍ)
                · rw [hAC']
                · rcases hℱ_chain hCin hA (Ne.symm hAC') with hsub | hsup
                  · exact hsub
                  · exfalso; exact hcard_lt_of_ne hCin hA (Ne.symm hAC') (by
                      obtain ⟨c', hc', hCc'⟩ := mem_cells24_iff.mp hC
                      rw [hfilter_eq hCsub24, ← hCc', card_octahedralCell hc', h6])
              · obtain ⟨K', hK'v, hAK', hcls'⟩ := hface_verts A hA
                rw [hAK', hfilter_eq hK'v] at h24
                have : K' = v24 := Finset.eq_of_subset_of_card_le hK'v (by rw [h24, card_v24])
                rw [hAK', this]; exact convexHull_mono (Finset.coe_subset.mpr hCsub24)
            exact (convexHull_mono (Finset.coe_subset.mpr hTC)).trans hAC
      exact hnotri ⟨T, hT, hTC, hTin⟩
    obtain ⟨T, hT, hTC, hTin⟩ := h_tri_exists
    -- Step 3: Now we have T ∈ triangles24, C ∈ cells24, T ⊆ C, conv(T) ∈ ℱ, conv(C) ∈ ℱ!
    -- Extend inside T to find an edge {v, w} ⊆ T with conv{v, w} ∈ ℱ, then {v} ∈ ℱ!
    have hTsub24 : T ⊆ v24 := (mem_triangles24_iff.mp hT).1
    have h_le2_sub_T : ∀ A ∈ ℱ, (v24.filter (· ∈ A)).card ≤ 2 → A ⊆ convexHull ℝ (T : Set ℍ) := by
      intro A hA hcardA
      by_cases hAT : A = convexHull ℝ (T : Set ℍ)
      · rw [hAT]
      · rcases hℱ_chain hA hTin hAT with hsub | hsup
        · exact hsub
        · exfalso
          have hT3 : (v24.filter (· ∈ convexHull ℝ (T : Set ℍ))).card = 3 := by
            rw [hfilter_eq hTsub24, (mem_triangles24_iff.mp hT).2.1]
          have hle3 : (v24.filter (· ∈ convexHull ℝ (T : Set ℍ))).card ≤
              (v24.filter (· ∈ A)).card := Finset.card_le_card fun x hx ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
          omega
    have h_edge_exists : ∃ p q, s(p, q) ∈ edges24 ∧ p ∈ T ∧ q ∈ T ∧
        convexHull ℝ ({p, q} : Set ℍ) ∈ ℱ := by
      by_contra hnoedge
      -- Any face in ℱ of card ≤ 2 has card ≤ 1!
      have hle1 : ∀ F ∈ ℱ, (v24.filter (· ∈ F)).card ≤ 2 → (v24.filter (· ∈ F)).card ≤ 1 := by
        intro F hF h2
        have hc := hcard_F F hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with h0 | h1 | h2' | h3 | h6 | h24
        · omega
        · omega
        · exfalso; apply hnoedge
          obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts F hF
          rw [hFK, hfilter_eq hKv] at h2'
          rcases hcls with rfl | h1' | ⟨p, q, he, rfl⟩ | hT' | hC' | rfl
          · simp at h2'
          · simp [h1'] at h2'
          · have hsubT := h_le2_sub_T F hF h2
            have hpT : p ∈ T := (hmem_v hTsub24 p (hKv (by simp))).mp
              (hsubT (hFK ▸ subset_convexHull ℝ _ (by simp)))
            have hqT : q ∈ T := (hmem_v hTsub24 q (hKv (by simp))).mp
              (hsubT (hFK ▸ subset_convexHull ℝ _ (by simp)))
            refine ⟨p, q, he, hpT, hqT, ?_⟩
            have hF' : convexHull ℝ (↑({p, q} : Finset ℍ) : Set ℍ) ∈ ℱ := hFK ▸ hF
            convert hF' using 2; simp [Finset.coe_insert, Finset.coe_singleton]
          · rw [(mem_triangles24_iff.mp hT').2.1] at h2'; contradiction
          · obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC'
            rw [← hCc, card_octahedralCell hc] at h2'; contradiction
          · rw [card_v24] at h2'; contradiction
        · omega
        · omega
        · omega
      -- Max face in ℱ with card ≤ 1
      let S_cards : Finset ℕ := (Finset.range 2).filter fun n ↦
        ∃ F ∈ ℱ, (v24.filter (· ∈ F)).card = n
      have h0in : 0 ∈ S_cards := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        ∅, h0_mem, by simp⟩
      obtain ⟨_, Fₘ, hFₘ, hcardₘ⟩ := Finset.mem_filter.mp (Finset.max'_mem S_cards ⟨0, h0in⟩)
      have hm_le1 : S_cards.max' ⟨0, h0in⟩ ≤ 1 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S_cards ⟨0, h0in⟩)).1
        omega
      have hmaxₘ : ∀ A ∈ ℱ, (v24.filter (· ∈ A)).card ≤ 2 → A ⊆ Fₘ := fun A hA h2 ↦ by
        by_cases hAF : A = Fₘ
        · rw [hAF]
        · rcases hℱ_chain hA hFₘ hAF with hsub | hsup
          · exact hsub
          · exfalso
            have hcA := hle1 A hA h2
            have hcA_in : (v24.filter (· ∈ A)).card ∈ S_cards :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), A, hA, rfl⟩
            have hle_m := Finset.le_max' S_cards _ hcA_in
            have hsub_v : v24.filter (· ∈ Fₘ) ⊆ v24.filter (· ∈ A) := fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
            have heq_v := Finset.eq_of_subset_of_card_le hsub_v (by rw [hcardₘ]; exact hle_m)
            rw [polytope24_def] at hℱ_sub
            exact hAF (by rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA),
              face_eq_convexHull_filter_local v24 Fₘ (hℱ_sub hFₘ), heq_v])
      obtain ⟨K, hKv, hFK, hcls⟩ := hface_verts Fₘ hFₘ
      have hKT : K ⊆ T := fun x hx ↦ (hmem_v hTsub24 x (hKv hx)).mp
        (h_le2_sub_T Fₘ hFₘ (by omega) (hFK ▸ subset_convexHull ℝ _ hx))
      have h_edge_sub : ∃ p q, s(p, q) ∈ edges24 ∧ K ⊆ {p, q} ∧ ({p, q} : Finset ℍ) ⊆ T := by
        obtain ⟨_, hTcard, hpairs⟩ := mem_triangles24_iff.mp hT
        obtain ⟨a, b, d, hab, had, hbd, hTabd⟩ := Finset.card_eq_three.mp hTcard
        rw [hFK, hfilter_eq hKv] at hcardₘ
        rcases hcls with rfl | h1 | ⟨p, q, he, rfl⟩ | hT' | hC' | rfl
        · refine ⟨a, b, mem_edges24_iff.mpr ⟨hTsub24 (hTabd ▸ by simp),
            hTsub24 (hTabd ▸ by simp), hpairs a (hTabd ▸ by simp) b (hTabd ▸ by simp) hab⟩,
            Finset.empty_subset _, by
              rw [hTabd]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          have hvT : v ∈ T := hKT (by simp)
          have hTe : (T.erase v).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hvT, hTcard]; decide)
          obtain ⟨w, hw_er⟩ := hTe
          have hwT := Finset.mem_of_mem_erase hw_er
          have hvw := (Finset.ne_of_mem_erase hw_er).symm
          exact ⟨v, w, mem_edges24_iff.mpr ⟨hTsub24 hvT, hTsub24 hwT, hpairs v hvT w hwT hvw⟩,
            by simp, fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption⟩
        · obtain ⟨hp, _, hip⟩ := mem_edges24_iff.mp he
          have hpq : p ≠ q := fun h ↦ by
            subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp] at hip
            norm_num at hip
          rw [Finset.card_pair hpq] at hcardₘ; omega
        · rw [(mem_triangles24_iff.mp hT').2.1] at hcardₘ; omega
        · obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC'
          rw [← hCc, card_octahedralCell hc] at hcardₘ; omega
        · rw [card_v24] at hcardₘ; omega
      obtain ⟨p, q, he, hKpq, hpqT⟩ := h_edge_sub
      have hEin : convexHull ℝ ({p, q} : Set ℍ) ∈ ℱ :=
        insert_mem_of_chain (isFace_edge_polytope24 he) fun A hA ↦ by
          by_cases hA2 : (v24.filter (· ∈ A)).card ≤ 2
          · right
            have hsubK : convexHull ℝ (K : Set ℍ) ⊆ convexHull ℝ ({p, q} : Set ℍ) := by
              convert convexHull_mono (Finset.coe_subset.mpr hKpq) using 2
              simp [Finset.coe_insert, Finset.coe_singleton]
            exact (hmaxₘ A hA hA2).trans (hFK ▸ hsubK)
          · left
            have hcA := hcard_F A hA
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcA
            have hAT : convexHull ℝ (T : Set ℍ) ⊆ A := by
              rcases hcA with h0 | h1 | h2 | h3 | h6 | h24
              · omega
              · omega
              · omega
              · by_cases hAT' : A = convexHull ℝ (T : Set ℍ)
                · rw [hAT']
                · rcases hℱ_chain hTin hA (Ne.symm hAT') with hsub | hsup
                  · exact hsub
                  · exfalso; exact hcard_lt_of_ne hTin hA (Ne.symm hAT') (by
                      rw [hfilter_eq hTsub24, (mem_triangles24_iff.mp hT).2.1, h3])
              · rcases hℱ_chain hTin hA (fun h ↦ by
                  have := congrArg (fun S : Set ℍ ↦ (v24.filter (· ∈ S)).card) h
                  rw [hfilter_eq hTsub24, (mem_triangles24_iff.mp hT).2.1] at this; omega) with
                    hsub | hsup
                · exact hsub
                · exfalso
                  have : 6 ≤ 3 := by
                    have h1 : (v24.filter (· ∈ A)).card ≤
                        (v24.filter (· ∈ convexHull ℝ (T : Set ℍ))).card :=
                      Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
                        ⟨(Finset.mem_filter.mp hx).1, hsup (Finset.mem_filter.mp hx).2⟩
                    rw [hfilter_eq hTsub24, (mem_triangles24_iff.mp hT).2.1] at h1; omega
                  exact absurd this (by decide)
              · obtain ⟨K', hK'v, hAK', _⟩ := hface_verts A hA
                rw [hAK', hfilter_eq hK'v] at h24
                have : K' = v24 := Finset.eq_of_subset_of_card_le hK'v (by rw [h24, card_v24])
                rw [hAK', this]; exact convexHull_mono (Finset.coe_subset.mpr hTsub24)
            refine (convexHull_mono fun x hx ↦ ?_).trans hAT
            rcases hx with rfl | rfl <;> exact hpqT (by simp)
      exact hnoedge ⟨p, q, he, hpqT (by simp), hpqT (by simp), hEin⟩
    obtain ⟨p, q, he, hpT, hqT, hEin⟩ := h_edge_exists
    -- Step 4: Find vertex v ∈ {p, q} with {v} ∈ ℱ!
    obtain ⟨hp24, hq24, hip⟩ := mem_edges24_iff.mp he
    have hpq : p ≠ q := fun h ↦ by
      subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp24] at hip; norm_num at hip
    have hsub_pq : ({p, q} : Finset ℍ) ⊆ v24 := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hp24, hq24]
    have h_vert_exists : ∃ v ∈ ({p, q} : Finset ℍ), ({v} : Set ℍ) ∈ ℱ := by
      by_contra hnovert
      have hp_in : ({p} : Set ℍ) ∈ ℱ :=
        insert_mem_of_chain (isFace_vertex_polytope24 hp24) fun A hA ↦ by
        by_cases hA1 : (v24.filter (· ∈ A)).card ≤ 1
        · have hcA := hcard_F A hA
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcA
          rcases hcA with h0 | h1 | _ | _ | _ | _
          · right
            have hAe : v24.filter (· ∈ A) = ∅ := Finset.card_eq_zero.mp h0
            rw [polytope24_def] at hℱ_sub
            rw [face_eq_convexHull_filter_local v24 A (hℱ_sub hA), hAe]; simp
          · exfalso
            obtain ⟨K, hKv, hAK, hcls⟩ := hface_verts A hA
            rw [hAK, hfilter_eq hKv] at h1
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
            have hvE : A ⊆ convexHull ℝ ({p, q} : Set ℍ) := by
              by_cases hAE : A = convexHull ℝ ({p, q} : Set ℍ)
              · rw [hAE]
              · rcases hℱ_chain hA hEin hAE with hsub | hsup
                · exact hsub
                · exfalso
                  have h1' : (v24.filter (· ∈ convexHull ℝ (↑({p, q} : Finset ℍ) : Set ℍ))).card ≤
                      (v24.filter (· ∈ A)).card :=
                    Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp hx).1, hsup (by
                        have hx' := (Finset.mem_filter.mp hx).2
                        simpa [Finset.coe_insert, Finset.coe_singleton] using hx')⟩
                  rw [hfilter_eq hsub_pq, Finset.card_pair hpq, hAK, hfilter_eq hKv,
                    Finset.card_singleton] at h1'; omega
            have hv_pq : v ∈ ({p, q} : Finset ℍ) := by
              have hv_in : v ∈ convexHull ℝ ({p, q} : Set ℍ) :=
                hvE (hAK ▸ subset_convexHull ℝ _ (Finset.mem_singleton_self v))
              exact (hmem_v hsub_pq v (hKv (Finset.mem_singleton_self v))).mp (by simpa using hv_in)
            have hA' : convexHull ℝ (↑({v} : Finset ℍ) : Set ℍ) ∈ ℱ := hAK ▸ hA
            exact hnovert ⟨v, hv_pq, by simpa using hA'⟩
          · omega
          · omega
          · omega
          · omega
        · left
          have hEA : convexHull ℝ ({p, q} : Set ℍ) ⊆ A := by
            by_cases hAE : A = convexHull ℝ ({p, q} : Set ℍ)
            · rw [hAE]
            · rcases hℱ_chain hEin hA (Ne.symm hAE) with hsub | hsup
              · exact hsub
              · exfalso
                have h1' : (v24.filter (· ∈ A)).card ≤
                    (v24.filter (· ∈ convexHull ℝ (↑({p, q} : Finset ℍ) : Set ℍ))).card :=
                  Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp hx).1, by
                      have hx' := hsup (Finset.mem_filter.mp hx).2
                      simpa [Finset.coe_insert, Finset.coe_singleton] using hx'⟩
                rw [hfilter_eq hsub_pq, Finset.card_pair hpq] at h1'
                have hle2 : (v24.filter (· ∈ A)).card ≤ 2 := by convert h1'
                have hcA := hcard_F A hA
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcA
                rcases hcA with h0 | h1 | h2 | h3 | h6 | h24
                · omega
                · omega
                · exact hcard_lt_of_ne hEin hA (Ne.symm hAE) (by
                    have hfeq : v24.filter (· ∈ convexHull ℝ ({p, q} : Set ℍ)) = {p, q} := by
                      convert hfilter_eq hsub_pq using 4; simp
                    rw [hfeq, Finset.card_pair hpq, h2])
                · omega
                · omega
                · omega
          exact (Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ (by simp))).trans hEA
      exact hnovert ⟨p, by simp, hp_in⟩
    obtain ⟨v, hv_pq, hv_in⟩ := h_vert_exists
    have h_v_cases : (v = p ∧ ∃ w, w = q ∧ s(v, w) ∈ edges24 ∧ v ∈ T ∧ w ∈ T) ∨
        (v = q ∧ ∃ w, w = p ∧ s(v, w) ∈ edges24 ∧ v ∈ T ∧ w ∈ T) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_pq
      rcases hv_pq with rfl | rfl
      · exact .inl ⟨rfl, q, rfl, he, hpT, hqT⟩
      · exact .inr ⟨rfl, p, rfl, Sym2.eq_swap ▸ he, hqT, hpT⟩
    obtain ⟨w, hvw, hvT, hwT, hv24, hE_eq⟩ :
        ∃ w : ℍ, s(v, w) ∈ edges24 ∧ v ∈ T ∧ w ∈ T ∧ v ∈ v24 ∧
          convexHull ℝ ({v, w} : Set ℍ) = convexHull ℝ ({p, q} : Set ℍ) := by
      rcases h_v_cases with ⟨hvp, w, hwq, he', h1, h2⟩ | ⟨hvq, w, hwp, he', h1, h2⟩
      · subst hvp; subst hwq; exact ⟨w, he', h1, h2, hp24, rfl⟩
      · subst hvq; subst hwp; exact ⟨w, he', h1, h2, hq24, by simp [Set.pair_comm]⟩
    have hEin' : convexHull ℝ ({v, w} : Set ℍ) ∈ ℱ := hE_eq ▸ hEin
    -- Now prove ℱ equals {∅, {v}, conv{v, w}, conv(T), conv(C), polytope24}!
    refine ⟨v, w, T, C, hv24, hvw, hT, hC, hvT, hwT, hTC, ?_⟩
    have h_flag := exists_flag_extension_of_chain hv24 hvw hT hC hvT hwT hTC
    refine hℱ_max _ h_flag.1 h_flag.2.1 fun A hA ↦ ?_
    have hcA := hcard_F A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcA ⊢
    rcases hcA with h0 | h1 | h2 | h3 | h6 | h24
    · left; by_contra hne; exact hcard_lt_of_ne hA h0_mem hne (by simp [h0])
    · right; left; by_contra hne
      have h1v : (v24.filter (· ∈ ({v} : Set ℍ))).card = 1 := by
        have hfeq : v24.filter (· ∈ ({v} : Set ℍ)) = {v} := by
          simpa [Finset.coe_singleton, convexHull_singleton] using
            hfilter_eq (Finset.singleton_subset_iff.mpr hv24)
        rw [hfeq, Finset.card_singleton]
      have h_eq_card : (v24.filter (· ∈ A)).card =
          (v24.filter (· ∈ ({v} : Set ℍ))).card := by rw [h1]; convert h1v.symm
      exact hcard_lt_of_ne hA hv_in hne h_eq_card
    · right; right; left; by_contra hne
      have h2e : (v24.filter (· ∈ convexHull ℝ ({v, w} : Set ℍ))).card = 2 := by
        have hsub : ({v, w} : Finset ℍ) ⊆ v24 :=
          Finset.insert_subset hv24 (Finset.singleton_subset_iff.mpr (hTsub24 hwT))
        have hne_vw : v ≠ w := fun h ↦ by
          have hip' := (mem_edges24_iff.mp hvw).2.2
          subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hv24] at hip'
          norm_num at hip'
        have hfeq := hfilter_eq hsub
        rw [Finset.coe_insert, Finset.coe_singleton] at hfeq
        rw [hfeq, Finset.card_pair hne_vw]
      exact hcard_lt_of_ne hA hEin' hne (by omega)
    · right; right; right; left; by_contra hne
      exact hcard_lt_of_ne hA hTin hne (by
        rw [hfilter_eq hTsub24, (mem_triangles24_iff.mp hT).2.1, h3])
    · right; right; right; right; left; by_contra hne
      exact hcard_lt_of_ne hA hCin hne (by
        obtain ⟨c', hc', hCc'⟩ := mem_cells24_iff.mp hC
        rw [hfilter_eq hCsub24, ← hCc', card_octahedralCell hc', h6])
    · right; right; right; right; right; by_contra hne
      exact hcard_lt_of_ne hA h5_mem hne (by
        rw [polytope24_def, hfilter_eq (Finset.Subset.refl v24), card_v24, h24])
  · rintro ⟨v, w, T, C, hv, hvw, hT, hC, hvT, hwT, hTC, rfl⟩
    exact exists_flag_extension_of_chain hv hvw hT hC hvT hwT hTC

private lemma imagSignedPermIsometry_mem_v24Dual {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → Bool} :
    imagSignedPermIsometry σ ε dualShift = dualShift →
      ∀ (p : ℍ), p ∈ octahedralCell dualShift →
        imagSignedPermIsometry σ ε p ∈ octahedralCell dualShift := by
  intro hfix p hp
  obtain ⟨hp24, hip⟩ := mem_octahedralCell_iff.mp hp
  refine mem_octahedralCell_iff.mpr ⟨mem_v24_imagSignedPermIsometry hp24, ?_⟩
  rw [← hfix, (imagSignedPermIsometry σ ε).inner_map_map, hip]

private lemma exists_isometry_polytope24_to_canonical_flag (v w : ℍ) (T C : Finset ℍ)
    (hv : v ∈ v24) (hvw : s(v, w) ∈ edges24) (hT : T ∈ triangles24) (hC : C ∈ cells24)
    (hvT : v ∈ T) (hwT : w ∈ T) (hTC : T ⊆ C) :
    ∃ g : ℍ ≃ᵃⁱ[ℝ] ℍ, g '' polytope24 = polytope24 ∧
      g v = 1 ∧ g w = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ ∧
      g '' (T : Set ℍ) = ({1, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
        ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩} : Set ℍ) ∧
      g '' (C : Set ℍ) = (octahedralCell dualShift : Set ℍ) := by
  classical
  let L₁ := (quatLeftMulIsometry v (norm_eq_one_of_mem_v24 hv)).symm
  have hL₁_v24 : ∀ x ∈ v24, L₁ x ∈ v24 := fun x hx ↦ by
    simp only [L₁, quatLeftMulIsometry_symm_apply]
    exact mul_mem_v24 (star_mem_v24_iff.mpr hv) hx
  have hL₁_v : L₁ v = 1 := by
    simp only [L₁, quatLeftMulIsometry_symm_apply]
    rw [Quaternion.star_mul_self, normSq_eq_one_of_mem_v24 hv, Quaternion.coe_one]
  obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC
  let c₁ := star v * c
  have hc₁ : c₁ ∈ v24Dual := mul_mem_v24Dual_of_v24_v24Dual (star_mem_v24_iff.mpr hv) hc
  have hC₁_eq : C.image L₁ = octahedralCell c₁ := by
    rw [← hCc]; ext x; simp only [Finset.mem_image, mem_octahedralCell_iff]
    constructor
    · rintro ⟨y, ⟨hy, hip⟩, rfl⟩
      refine ⟨hL₁_v24 y hy, ?_⟩
      have hc₁_eq : c₁ = L₁ c := by simp [c₁, L₁]
      rw [hc₁_eq, L₁.inner_map_map, hip]
    · rintro ⟨hx, hip⟩
      refine ⟨L₁.symm x, ⟨?_, ?_⟩, L₁.apply_symm_apply x⟩
      · simpa [L₁] using mul_mem_v24 hv hx
      · rw [← L₁.inner_map_map, L₁.apply_symm_apply]
        simpa [c₁, L₁] using hip
  have h1_in_C₁ : (1 : ℍ) ∈ octahedralCell c₁ := by
    rw [← hC₁_eq]; exact Finset.mem_image.mpr ⟨v, hTC hvT, hL₁_v⟩
  have hc₁_re : c₁.re = 1 / Real.sqrt 2 := by
    simpa [Quaternion.inner_def] using (mem_octahedralCell_iff.mp h1_in_C₁).2
  have hc₁_form : ∃ (k : Fin 3) (b : Bool),
      c₁ = (1 / Real.sqrt 2) • (1 + sgnBool b • quatBasis k.succ) := by
    rcases (mem_v24Dual_iff c₁).mp hc₁ with ⟨a, b, hab, s₁, s₂, hs₁, hs₂, hc₁_def⟩
    have h0_in : a = 0 ∨ b = 0 := by
      by_contra hnot; push Not at hnot
      have ha0 : (quatBasis a).re = 0 := by fin_cases a <;> simp_all [qi_def, qj_def, qk_def]
      have hb0 : (quatBasis b).re = 0 := by fin_cases b <;> simp_all [qi_def, qj_def, qk_def]
      rw [hc₁_def] at hc₁_re
      simp [ha0, hb0] at hc₁_re
      have : (0 : ℝ) < Real.sqrt 2 := by positivity
      linarith
    have hre_one : ∀ (d : Fin 4), (quatBasis d).re = if d = 0 then 1 else 0 := by
      intro d; fin_cases d <;> simp [qi_def, qj_def, qk_def]
    rcases h0_in with rfl | rfl
    · have hs1_pos : s₁ = 1 := by
        rw [hc₁_def] at hc₁_re
        simp [hre_one, hab.symm] at hc₁_re
        rcases hs₁ with rfl | rfl; · rfl
        have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        linarith
      subst hs1_pos
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ k =>
        refine ⟨k, decide (s₂ = -1), ?_⟩; rw [hc₁_def]
        rcases hs₂ with rfl | rfl
        · simp [sgnBool_def, decide_eq_false (by norm_num : ¬((1 : ℝ) = -1))]
        · simp [sgnBool_def]
    · have hs2_pos : s₂ = 1 := by
        rw [hc₁_def] at hc₁_re
        simp [hre_one, hab] at hc₁_re
        rcases hs₂ with rfl | rfl; · rfl
        have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        linarith
      subst hs2_pos
      cases a using Fin.cases with
      | zero => exact absurd rfl hab
      | succ k =>
        refine ⟨k, decide (s₁ = -1), ?_⟩; rw [hc₁_def]
        rcases hs₁ with rfl | rfl
        · simp [sgnBool_def, decide_eq_false (by norm_num : ¬((1 : ℝ) = -1)), add_comm]
        · simp [sgnBool_def, add_comm]
  obtain ⟨k₀, b₀, hc₁_eq⟩ := hc₁_form
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 k₀
  let ε₂ : Fin 3 → Bool := fun j ↦ if j = 0 then b₀ else false
  let L₂ := imagSignedPermIsometry σ₂ ε₂
  have hL₂_1 : L₂ 1 = 1 := imagSignedPermIsometry_one σ₂ ε₂
  have hL₂_c₁ : L₂ c₁ = dualShift := by
    rw [hc₁_eq, map_smul, map_add, hL₂_1]
    have hbasis_img : L₂ (sgnBool b₀ • quatBasis k₀.succ) = qi := by
      let v₀ := sgnBool b₀ • quatBasis k₀.succ
      obtain ⟨hI, hJ, hK⟩ := coords_imagSignedPermIsometry σ₂ ε₂ v₀
      ext
      · rw [re_imagSignedPermIsometry]; fin_cases k₀ <;> simp [qi_def, qj_def, qk_def]
      · rw [hI]; fin_cases k₀ <;> cases b₀ <;>
          simp [v₀, σ₂, ε₂, sgnBool_def, qi_def, qj_def, qk_def]
      · rw [hJ]; fin_cases k₀ <;> cases b₀ <;>
          simp [v₀, σ₂, ε₂, sgnBool_def, qi_def, qj_def, qk_def, Equiv.swap_apply_of_ne_of_ne]
      · rw [hK]; fin_cases k₀ <;> cases b₀ <;>
          simp [v₀, σ₂, ε₂, sgnBool_def, qi_def, qj_def, qk_def, Equiv.swap_apply_of_ne_of_ne]
    rw [hbasis_img, dualShift_eq_smul]
  let M₀ := L₁.trans L₂
  have hM₀_v24 : ∀ x ∈ v24, M₀ x ∈ v24 := fun x hx ↦
    mem_v24_imagSignedPermIsometry (hL₁_v24 x hx)
  have hM₀_bij_v24 : (M₀ : ℍ → ℍ) '' (v24 : Set ℍ) = (v24 : Set ℍ) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hM₀_v24 x hx, fun hy ↦ ⟨M₀.symm y, ?_, M₀.apply_symm_apply y⟩⟩
    change L₁.symm (L₂.symm y) ∈ v24
    rw [symm_imagSignedPermIsometry]
    simp only [L₁, LinearIsometryEquiv.symm_symm, quatLeftMulIsometry_apply]
    exact mul_mem_v24 hv (mem_v24_imagSignedPermIsometry hy)
  have hM₀_v : M₀ v = 1 := by simp [M₀, hL₁_v, hL₂_1]
  have hM₀_C : C.image M₀ = octahedralCell dualShift := by
    have heq : C.image M₀ = (C.image L₁).image L₂ := by rw [Finset.image_image]; rfl
    rw [heq, hC₁_eq]
    ext y; simp only [Finset.mem_image, mem_octahedralCell_iff]
    constructor
    · rintro ⟨x, ⟨hx, hip⟩, rfl⟩
      exact ⟨mem_v24_imagSignedPermIsometry hx, by rw [← hL₂_c₁, L₂.inner_map_map, hip]⟩
    · rintro ⟨hy, hip⟩
      refine ⟨L₂.symm y, ⟨?_, ?_⟩, L₂.apply_symm_apply y⟩
      · rw [symm_imagSignedPermIsometry]; exact mem_v24_imagSignedPermIsometry hy
      · rw [← L₂.inner_map_map, L₂.apply_symm_apply, hL₂_c₁, hip]
  let T₂ := T.image M₀
  have hT₂_sub_oct : T₂ ⊆ octahedralCell dualShift := hM₀_C ▸ Finset.image_subset_image hTC
  have hT₂_tri : T₂ ∈ triangles24 := by
    obtain ⟨hTsub, hTcard, hpairs⟩ := mem_triangles24_iff.mp hT
    refine mem_triangles24_iff.mpr ⟨fun x hx ↦ ?_, ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact hM₀_v24 a (hTsub ha)
    · rw [Finset.card_image_of_injective _ M₀.injective, hTcard]
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rw [M₀.inner_map_map]; exact hpairs a ha b hb (fun h ↦ hxy (h ▸ rfl))
  have h1_T₂ : (1 : ℍ) ∈ T₂ := Finset.mem_image.mpr ⟨v, hvT, hM₀_v⟩
  have hw₂_T₂ : M₀ w ∈ T₂ := Finset.mem_image.mpr ⟨w, hwT, rfl⟩
  have hw₂_oct : M₀ w ∈ octahedralCell dualShift := hT₂_sub_oct hw₂_T₂
  have hw₂_ip1 : ⟪(1 : ℍ), M₀ w⟫_ℝ = 1 / 2 := by
    have hip_vw := (mem_edges24_iff.mp hvw).2.2
    rw [← hM₀_v, M₀.inner_map_map]; exact hip_vw
  obtain ⟨_, hT₂_card, hT₂_pairs⟩ := mem_triangles24_iff.mp hT₂_tri
  have hne_1w₂ : (1 : ℍ) ≠ M₀ w := fun h ↦ by
    rw [← h, real_inner_self_eq_norm_sq, norm_one] at hw₂_ip1; norm_num at hw₂_ip1
  obtain ⟨p, q, hpq, her⟩ := Finset.card_eq_two.mp
    ((Finset.card_erase_of_mem h1_T₂).trans (by rw [hT₂_card]))
  have hw₂_er : M₀ w ∈ T₂.erase 1 := Finset.mem_erase.mpr ⟨hne_1w₂.symm, hw₂_T₂⟩
  have hw₂_pq : M₀ w = p ∨ M₀ w = q := by simpa [her] using hw₂_er
  obtain ⟨z₂, hz₂_T₂, hne_1z₂, hne_w₂z₂, hT₂_eq⟩ :
      ∃ z₂ ∈ T₂, (1 : ℍ) ≠ z₂ ∧ M₀ w ≠ z₂ ∧ T₂ = {1, M₀ w, z₂} := by
    rcases hw₂_pq with rfl | rfl
    · have hq_er : q ∈ T₂.erase 1 := her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      refine ⟨q, Finset.mem_of_mem_erase hq_er, (Finset.ne_of_mem_erase hq_er).symm, hpq, ?_⟩
      rw [← Finset.insert_erase h1_T₂, her]
    · have hp_er : p ∈ T₂.erase 1 := by simp [her]
      refine ⟨p, Finset.mem_of_mem_erase hp_er, (Finset.ne_of_mem_erase hp_er).symm, hpq.symm, ?_⟩
      rw [← Finset.insert_erase h1_T₂, her, Finset.pair_comm]
  have hz₂_oct : z₂ ∈ octahedralCell dualShift := hT₂_sub_oct hz₂_T₂
  have hz₂_ip1 : ⟪(1 : ℍ), z₂⟫_ℝ = 1 / 2 := hT₂_pairs 1 h1_T₂ z₂ hz₂_T₂ hne_1z₂
  have hw₂z₂_ip : ⟪M₀ w, z₂⟫_ℝ = 1 / 2 := hT₂_pairs (M₀ w) hw₂_T₂ z₂ hz₂_T₂ hne_w₂z₂
  have h_oct_half : ∀ u ∈ octahedralCell dualShift, ⟪(1 : ℍ), u⟫_ℝ = 1 / 2 →
      u.re = 1 / 2 ∧ u.imI = 1 / 2 ∧
      (u.imJ = 1 / 2 ∨ u.imJ = -1 / 2) ∧ (u.imK = 1 / 2 ∨ u.imK = -1 / 2) := by
    intro u hu hip
    have hip' : u.re = 1 / 2 := by simpa [Quaternion.inner_def] using hip
    rcases mem_octahedralCell_dualShift_iff.mp hu with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hip'
    · simp [qi_def] at hip'
    all_goals norm_num
  obtain ⟨hw2_re, hw2_imI, hw2_imJ, hw2_imK⟩ := h_oct_half (M₀ w) hw₂_oct hw₂_ip1
  obtain ⟨hz2_re, hz2_imI, hz2_imJ, hz2_imK⟩ := h_oct_half z₂ hz₂_oct hz₂_ip1
  let bj : Bool := decide ((M₀ w).imJ = -1 / 2)
  let bk : Bool := decide ((M₀ w).imK = -1 / 2)
  let ε₃ : Fin 3 → Bool := ![false, bj, bk]
  let L₃ := imagSignedPermIsometry (Equiv.refl (Fin 3)) ε₃
  have hL₃_dual : L₃ dualShift = dualShift := by
    obtain ⟨hI, hJ, hK⟩ := coords_imagSignedPermIsometry (Equiv.refl (Fin 3)) ε₃ dualShift
    ext
    · exact re_imagSignedPermIsometry _ _ _
    · rw [hI]; simp [ε₃, dualShift_def]
    · rw [hJ]; simp [ε₃, dualShift_def]
    · rw [hK]; simp [ε₃, dualShift_def]
  have hL₃_1 : L₃ 1 = 1 := imagSignedPermIsometry_one _ _
  have hL₃_w : L₃ (M₀ w) = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
    obtain ⟨hI, hJ, hK⟩ := coords_imagSignedPermIsometry (Equiv.refl (Fin 3)) ε₃ (M₀ w)
    have hbj : (if bj then (-1 : ℝ) else 1) * (M₀ w).imJ = 1 / 2 := by
      dsimp [bj]; rcases hw2_imJ with h | h <;> simp [h] <;> norm_num
    have hbk : (if bk then (-1 : ℝ) else 1) * (M₀ w).imK = 1 / 2 := by
      dsimp [bk]; rcases hw2_imK with h | h <;> simp [h] <;> norm_num
    ext
    · exact (re_imagSignedPermIsometry _ _ _).trans hw2_re
    · rw [hI]; simp [ε₃, hw2_imI]
    · rw [hJ]; exact hbj
    · rw [hK]; exact hbk
  have hL₃_z_cases : L₃ z₂ = ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩ ∨
      L₃ z₂ = ⟨1 / 2, 1 / 2, -1 / 2, 1 / 2⟩ := by
    obtain ⟨hI_z, hJ_z, hK_z⟩ := coords_imagSignedPermIsometry (Equiv.refl (Fin 3)) ε₃ z₂
    have hbj : ∀ x : ℝ, (x = 1 / 2 ∨ x = -1 / 2) →
        (if bj then (-1 : ℝ) else 1) * x = 1 / 2 ∨
          (if bj then (-1 : ℝ) else 1) * x = -1 / 2 := by
      intro x hx; cases bj <;> rcases hx with rfl | rfl <;> simp <;> norm_num
    have hbk : ∀ x : ℝ, (x = 1 / 2 ∨ x = -1 / 2) →
        (if bk then (-1 : ℝ) else 1) * x = 1 / 2 ∨
          (if bk then (-1 : ℝ) else 1) * x = -1 / 2 := by
      intro x hx; cases bk <;> rcases hx with rfl | rfl <;> simp <;> norm_num
    have hip_z : ⟪(⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ), L₃ z₂⟫_ℝ = 1 / 2 := by
      rw [← hL₃_w, L₃.inner_map_map]; exact hw₂z₂_ip
    have hre_z : (L₃ z₂).re = 1 / 2 := (re_imagSignedPermIsometry _ _ _).trans hz2_re
    have himI_z : (L₃ z₂).imI = 1 / 2 := by rw [hI_z]; simp [ε₃, hz2_imI]
    have hj_c : (L₃ z₂).imJ = 1 / 2 ∨ (L₃ z₂).imJ = -1 / 2 := hJ_z ▸ hbj _ hz2_imJ
    have hk_c : (L₃ z₂).imK = 1 / 2 ∨ (L₃ z₂).imK = -1 / 2 := hK_z ▸ hbk _ hz2_imK
    have hip_c : (L₃ z₂).imJ + (L₃ z₂).imK = 0 := by
      simp [Quaternion.inner_def, hre_z, himI_z] at hip_z
      linarith
    rcases hj_c with hj' | hj' <;> rcases hk_c with hk' | hk'
    · linarith
    · left; ext <;> simp [hre_z, himI_z, hj', hk']
    · right; ext <;> simp [hre_z, himI_z, hj', hk']
    · linarith
  let σ₄ : Equiv.Perm (Fin 3) :=
    if L₃ z₂ = ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩ then Equiv.refl (Fin 3) else Equiv.swap 1 2
  let L₄ := imagSignedPermIsometry σ₄ (fun _ ↦ false)
  have hL₄_eval (σ : Equiv.Perm (Fin 3)) (q : ℍ) :
      imagSignedPermIsometry σ (fun _ ↦ false) q =
        ⟨q.re, ![q.imI, q.imJ, q.imK] (σ 0), ![q.imI, q.imJ, q.imK] (σ 1),
         ![q.imI, q.imJ, q.imK] (σ 2)⟩ := by
    obtain ⟨hI, hJ, hK⟩ := coords_imagSignedPermIsometry σ (fun _ ↦ false) q
    ext <;> simp [re_imagSignedPermIsometry, hI, hJ, hK]
  have hL₄_dual : L₄ dualShift = dualShift := by
    dsimp [L₄, σ₄]; split_ifs <;>
    · rw [hL₄_eval]; ext <;> simp [dualShift_def, Equiv.swap_apply_of_ne_of_ne]
  have hL₄_1 : L₄ 1 = 1 := imagSignedPermIsometry_one _ _
  have hL₄_w : L₄ ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
    dsimp [L₄, σ₄]; split_ifs <;>
    · rw [hL₄_eval]; ext <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hL₄_z : L₄ (L₃ z₂) = ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩ := by
    dsimp [L₄, σ₄]; split_ifs with h
    · rw [h, hL₄_eval]; ext <;> simp
    · rw [hL₃_z_cases.resolve_left h, hL₄_eval]; ext <;> simp [Equiv.swap_apply_of_ne_of_ne]
  let L := (M₀.trans L₃).trans L₄
  have hL_v24 : ∀ x ∈ v24, L x ∈ v24 := fun x hx ↦ by
    change L₄ (L₃ (M₀ x)) ∈ v24
    exact mem_v24_imagSignedPermIsometry (mem_v24_imagSignedPermIsometry (hM₀_v24 x hx))
  have hL_bij_v24 : (L : ℍ → ℍ) '' (v24 : Set ℍ) = (v24 : Set ℍ) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hL_v24 x hx, fun hy ↦ ⟨L.symm y, ?_, L.apply_symm_apply y⟩⟩
    change M₀.symm (L₃.symm (L₄.symm y)) ∈ v24
    have h1 : L₃.symm (L₄.symm y) ∈ v24 := by
      rw [symm_imagSignedPermIsometry, symm_imagSignedPermIsometry]
      exact mem_v24_imagSignedPermIsometry (mem_v24_imagSignedPermIsometry hy)
    change L₁.symm (L₂.symm (L₃.symm (L₄.symm y))) ∈ v24
    rw [symm_imagSignedPermIsometry]
    simp only [L₁, LinearIsometryEquiv.symm_symm, quatLeftMulIsometry_apply]
    exact mul_mem_v24 hv (mem_v24_imagSignedPermIsometry h1)
  have hL_cell : ∀ x, x ∈ octahedralCell dualShift → L₄ (L₃ x) ∈ octahedralCell dualShift :=
    fun x hx ↦ imagSignedPermIsometry_mem_v24Dual hL₄_dual _
      (imagSignedPermIsometry_mem_v24Dual hL₃_dual _ hx)
  have hL_cell_bij : C.image L = octahedralCell dualShift := by
    have heq : C.image L = ((C.image M₀).image L₃).image L₄ := by
      rw [Finset.image_image, Finset.image_image]; rfl
    rw [heq, hM₀_C]
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact hL_cell x hx
    · rw [Finset.card_image_of_injective _ L₄.injective,
        Finset.card_image_of_injective _ L₃.injective]
  have hL_v : L v = 1 := by simp [L, hM₀_v, hL₃_1, hL₄_1]
  have hL_w : L w = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
    change L₄ (L₃ (M₀ w)) = _; rw [hL₃_w]; exact hL₄_w
  have hL_T : (L : ℍ → ℍ) '' (T : Set ℍ) = ({1, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
      ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩} : Set ℍ) := by
    have heq : T.image L = (T₂.image L₃).image L₄ := by simp only [T₂, Finset.image_image]; rfl
    have hT_fin : T.image L = {1, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩} := by
      rw [heq, hT₂_eq]
      simp only [Finset.image_insert, Finset.image_singleton, hL₃_1, hL₄_1, hL₃_w, hL₄_w, hL₄_z]
    rw [← Finset.coe_image, hT_fin]; simp
  refine ⟨L.toAffineIsometryEquiv, ?_, hL_v, hL_w, hL_T, ?_⟩
  · change (L : ℍ → ℍ) '' polytope24 = polytope24
    rw [polytope24_def]
    exact (L.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull (v24 : Set ℍ)).trans
      (congrArg (convexHull ℝ) hL_bij_v24)
  · change (L : ℍ → ℍ) '' (C : Set ℍ) = (octahedralCell dualShift : Set ℍ)
    rw [← Finset.coe_image, hL_cell_bij]

/-- **Flag-transitive regularity of the vertex-down 24-cell**: `polytope24` is a regular 4-polytope
(`Convex.IsRegularPolytope polytope24`). -/
theorem isRegularPolytope_polytope24 : Convex.IsRegularPolytope polytope24 := by
  refine ⟨isPolytope_polytope24,
    ⟨1, polytope24_def ▸ subset_convexHull ℝ _ ((mem_v24_iff 1).mpr (.inr one_mem_v8))⟩, ?_⟩
  intro ℱ₁ ℱ₂ hℱ₁ hℱ₂
  obtain ⟨v₁, w₁, T₁, C₁, hv₁, hvw₁, hT₁, hC₁, hvT₁, hwT₁, hTC₁, rfl⟩ :=
    isFlag_polytope24_iff.mp hℱ₁
  obtain ⟨v₂, w₂, T₂, C₂, hv₂, hvw₂, hT₂, hC₂, hvT₂, hwT₂, hTC₂, rfl⟩ :=
    isFlag_polytope24_iff.mp hℱ₂
  obtain ⟨g₁, hg₁P, hg₁v, hg₁w, hg₁T, hg₁C⟩ :=
    exists_isometry_polytope24_to_canonical_flag v₁ w₁ T₁ C₁ hv₁ hvw₁ hT₁ hC₁ hvT₁ hwT₁ hTC₁
  obtain ⟨g₂, hg₂P, hg₂v, hg₂w, hg₂T, hg₂C⟩ :=
    exists_isometry_polytope24_to_canonical_flag v₂ w₂ T₂ C₂ hv₂ hvw₂ hT₂ hC₂ hvT₂ hwT₂ hTC₂
  let g := g₁.trans g₂.symm
  have hg_comp : ∀ S : Set ℍ, (g : ℍ → ℍ) '' S = (g₂.symm : ℍ → ℍ) '' ((g₁ : ℍ → ℍ) '' S) :=
    fun S ↦ by rw [Set.image_image]; rfl
  have hgP : g '' polytope24 = polytope24 := by
    have hg₂_symm : g₂.symm '' polytope24 = polytope24 := by nth_rw 1 [← hg₂P]; ext x; simp
    rw [hg_comp, hg₁P, hg₂_symm]
  have himg_eq : ∀ (S₁ S₂ S₀ : Set ℍ), g₁ '' S₁ = S₀ → g₂ '' S₂ = S₀ → g '' S₁ = S₂ := by
    intro S₁ S₂ S₀ h1 h2
    have h2' : g₂.symm '' S₀ = S₂ := by rw [← h2, Set.image_image]; ext x; simp
    rw [hg_comp, h1, h2']
  have himg_ch (S : Set ℍ) : (g : ℍ → ℍ) '' convexHull ℝ S = convexHull ℝ ((g : ℍ → ℍ) '' S) :=
    g.toAffineEquiv.toAffineMap.image_convexHull S
  have hgv : g '' ({v₁} : Set ℍ) = {v₂} := himg_eq _ _ {1} (by simp [hg₁v]) (by simp [hg₂v])
  have hgvw : g '' convexHull ℝ ({v₁, w₁} : Set ℍ) = convexHull ℝ ({v₂, w₂} : Set ℍ) := by
    rw [himg_ch]; exact congrArg (convexHull ℝ) (himg_eq _ _ {1, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩}
      (by ext x; simp [hg₁v, hg₁w]) (by ext x; simp [hg₂v, hg₂w]))
  have hgT : g '' convexHull ℝ (T₁ : Set ℍ) = convexHull ℝ (T₂ : Set ℍ) := by
    rw [himg_ch, himg_eq _ _ _ hg₁T hg₂T]
  have hgC : g '' convexHull ℝ (C₁ : Set ℍ) = convexHull ℝ (C₂ : Set ℍ) := by
    rw [himg_ch, himg_eq _ _ _ hg₁C hg₂C]
  refine ⟨g, hgP, ?_⟩
  ext F; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    exacts [.inl (by simp), .inr (.inl hgv), .inr (.inr (.inl hgvw)),
      .inr (.inr (.inr (.inl hgT))), .inr (.inr (.inr (.inr (.inl hgC)))),
      .inr (.inr (.inr (.inr (.inr hgP))))]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨∅, .inl rfl, by simp⟩, ⟨{v₁}, .inr (.inl rfl), hgv⟩,
      ⟨convexHull ℝ ({v₁, w₁} : Set ℍ), .inr (.inr (.inl rfl)), hgvw⟩,
      ⟨convexHull ℝ (T₁ : Set ℍ), .inr (.inr (.inr (.inl rfl))), hgT⟩,
      ⟨convexHull ℝ (C₁ : Set ℍ), .inr (.inr (.inr (.inr (.inl rfl)))), hgC⟩,
      ⟨polytope24, .inr (.inr (.inr (.inr (.inr rfl)))), hgP⟩]

/-- **Explicit one-sided polar of the 24-cell**: `polytope24° = √2 • polytope24Dual`. -/
theorem oneSidedPolar_polytope24 :
    InnerProductSpace.oneSidedPolar polytope24 = Real.sqrt 2 • polytope24Dual :=
  dualFace_of_polytope_smul (Real.sqrt_pos.mpr (by norm_num))
    (fun _ ↦ by simpa [one_div] using mem_oneSidedPolar_polytope24_iff)

/-- **Explicit one-sided polar of the dual 24-cell**: `polytope24Dual° = √2 • polytope24`. -/
theorem oneSidedPolar_polytope24Dual :
    InnerProductSpace.oneSidedPolar polytope24Dual = Real.sqrt 2 • polytope24 :=
  dualFace_of_polytope_smul (Real.sqrt_pos.mpr (by norm_num))
    (fun _ ↦ by simpa [one_div] using mem_oneSidedPolar_polytope24Dual_iff)

/-- **Regularity of the dual 24-cell**: `polytope24Dual` is a regular 4-polytope. -/
theorem isRegularPolytope_polytope24Dual : Convex.IsRegularPolytope polytope24Dual := by
  let L := quatLeftMulIsometry dualShift norm_dualShift
  have himg_v24 : (L : ℍ → ℍ) '' (v24 : Set ℍ) = (v24Dual : Set ℍ) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [L, quatLeftMulIsometry_apply]
      exact mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual hx
    · intro hy; refine ⟨star dualShift * y, mul_mem_v24_of_v24Dual
        (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hy, ?_⟩
      simp only [L, quatLeftMulIsometry_apply]
      rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]
  have himg_P : L.toAffineIsometryEquiv '' polytope24 = polytope24Dual := by
    change (L : ℍ → ℍ) '' polytope24 = polytope24Dual
    rw [polytope24_def, polytope24Dual_def, ← himg_v24]
    exact L.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  refine ⟨isPolytope_polytope24Dual,
    ⟨dualShift, polytope24Dual_def ▸ subset_convexHull ℝ _ dualShift_mem_v24Dual⟩, ?_⟩
  intro ℱ₁ ℱ₂ hℱ₁ hℱ₂
  let E := L.toAffineIsometryEquiv
  have hE_P : E.symm '' polytope24Dual = polytope24 := by
    rw [← himg_P]; ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (E.symm_apply_apply z).symm ▸ hz,
      fun hx ↦ ⟨x, hx, E.symm_apply_apply x⟩⟩
  have hface_iff : ∀ F : Set ℍ, Convex.IsFace polytope24Dual F ↔
      Convex.IsFace polytope24 (E.symm '' F) := fun F ↦ by
    constructor
    · intro hF hne
      have hne' : F.Nonempty := by
        obtain ⟨y, hy⟩ := hne; exact ⟨E y, by obtain ⟨z, hz, rfl⟩ := hy; simpa [E] using hz⟩
      obtain ⟨l, hl⟩ := hF hne'
      refine ⟨l.comp L.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
      ext x; simp only [Set.mem_image, Set.mem_ofPred, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ polytope24Dual ∧ ∀ z ∈ polytope24Dual, l z ≤ l y := by rwa [hl] at hy
        refine ⟨hE_P ▸ Set.mem_image_of_mem E.symm hy'.1, fun w hw ↦ ?_⟩
        change l (E w) ≤ l (E (E.symm y)); rw [E.apply_symm_apply y]
        exact hy'.2 (L w) (himg_P ▸ Set.mem_image_of_mem E hw)
      · rintro ⟨hx, hmax⟩
        refine ⟨L x, ?_, L.symm_apply_apply x⟩
        rw [hl]; refine ⟨himg_P ▸ Set.mem_image_of_mem E hx, fun z hz ↦ ?_⟩
        have h1 := hmax (L.symm z) (hE_P ▸ Set.mem_image_of_mem E.symm hz)
        change l (L (L.symm z)) ≤ l (L x) at h1; rwa [L.apply_symm_apply] at h1
    · intro hF hne
      obtain ⟨l, hl⟩ := hF (hne.image E.symm)
      refine ⟨l.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
      ext y; simp only [Set.mem_ofPred, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      constructor
      · intro hy
        obtain ⟨hy1, hy2⟩ := hl ▸ Set.mem_image_of_mem E.symm hy
        refine ⟨himg_P ▸ (by simpa [E] using Set.mem_image_of_mem E hy1), fun z hz ↦ ?_⟩
        exact hy2 (L.symm z) (hE_P ▸ Set.mem_image_of_mem E.symm hz)
      · rintro ⟨hy, hmax⟩
        have hy' : L.symm y ∈ E.symm '' F := by
          rw [hl]; refine ⟨hE_P ▸ Set.mem_image_of_mem E.symm hy, fun w hw ↦ ?_⟩
          simpa using hmax (L w) (himg_P ▸ Set.mem_image_of_mem E hw)
        obtain ⟨z, hz, heq⟩ := hy'
        exact L.symm.injective heq ▸ hz
  have hflag_iff : ∀ ℱ : Set (Set ℍ), Convex.IsFlag polytope24Dual ℱ ↔
      Convex.IsFlag polytope24 ((Set.image E.symm) '' ℱ) := fun ℱ ↦ by
    have hE_inv : ∀ S : Set (Set ℍ), (Set.image E) '' ((Set.image E.symm) '' S) = S :=
      fun S ↦ by rw [Set.image_image]; ext A; simp [Set.image_image]
    have hE_inv' : ∀ S : Set (Set ℍ), (Set.image E.symm) '' ((Set.image E) '' S) = S :=
      fun S ↦ by rw [Set.image_image]; ext A; simp [Set.image_image]
    constructor
    · rintro ⟨hsub, hchain, hmax⟩
      refine ⟨fun _ ⟨F, hF, h⟩ ↦ h ▸ (hface_iff F).mp (hsub hF), ?_, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
        rcases hchain hA hB (fun h ↦ hne (h ▸ rfl)) with h | h
        exacts [.inl (Set.image_mono h), .inr (Set.image_mono h)]
      · intro ℱ' hℱ'_sub hℱ'_chain hsub'
        let ℱ'' := (Set.image E) '' ℱ'
        have hℱ''_sub : ℱ'' ⊆ {F | Convex.IsFace polytope24Dual F} := by
          rintro _ ⟨A, hA, rfl⟩; change Convex.IsFace polytope24Dual (E '' A)
          rw [hface_iff]; have heq : E.symm '' (E '' A) = A := by rw [Set.image_image]; ext x; simp
          rw [heq]; exact hℱ'_sub hA
        have hℱ''_chain : IsChain (· ⊆ ·) ℱ'' := by
          rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
          rcases hℱ'_chain hA hB (fun h ↦ hne (h ▸ rfl)) with h | h
          exacts [.inl (Set.image_mono h), .inr (Set.image_mono h)]
        have hsub'' : ℱ ⊆ ℱ'' := by
          have := @Set.image_mono _ _ (Set.image E) _ _ hsub'; rwa [hE_inv] at this
        rw [hmax ℱ'' hℱ''_sub hℱ''_chain hsub'', hE_inv']
    · rintro ⟨hsub, hchain, hmax⟩
      refine ⟨fun F hF ↦ (hface_iff F).mpr (hsub (Set.mem_image_of_mem _ hF)), ?_, ?_⟩
      · intro A hA B hB hAB
        rcases hchain (Set.mem_image_of_mem _ hA) (Set.mem_image_of_mem _ hB)
          (fun h ↦ hAB (by have := congrArg (Set.image E) h; simpa [Set.image_image] using this))
          with h | h
        · exact .inl (by
            have h' : E '' (E.symm '' A) ⊆ E '' (E.symm '' B) := @Set.image_mono _ _ E _ _ h
            simpa [Set.image_image] using h')
        · exact .inr (by
            have h' : E '' (E.symm '' B) ⊆ E '' (E.symm '' A) := @Set.image_mono _ _ E _ _ h
            simpa [Set.image_image] using h')
      · intro ℱ' hℱ'_sub hℱ'_chain hsub'
        let ℱ'' := (Set.image E.symm) '' ℱ'
        have hℱ''_sub : ℱ'' ⊆ {F | Convex.IsFace polytope24 F} := by
          rintro _ ⟨A, hA, rfl⟩; exact (hface_iff A).mp (hℱ'_sub hA)
        have hℱ''_chain : IsChain (· ⊆ ·) ℱ'' := by
          rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
          rcases hℱ'_chain hA hB (fun h ↦ hne (h ▸ rfl)) with h | h
          exacts [.inl (Set.image_mono h), .inr (Set.image_mono h)]
        have heq'' :=
          hmax ℱ'' hℱ''_sub hℱ''_chain (@Set.image_mono _ _ (Set.image E.symm) _ _ hsub')
        have := congrArg (Set.image (Set.image E)) heq''
        rwa [hE_inv, hE_inv] at this
  obtain ⟨g, hgP, hgℱ⟩ := isRegularPolytope_polytope24.2.2 _ _
    ((hflag_iff ℱ₁).mp hℱ₁) ((hflag_iff ℱ₂).mp hℱ₂)
  let g' := (E.symm.trans g).trans E
  refine ⟨g', ?_, ?_⟩
  · calc g' '' polytope24Dual = E '' (g '' (E.symm '' polytope24Dual)) := by
          simp [g', Set.image_image]
      _ = polytope24Dual := by rw [hE_P, hgP, himg_P]
  · calc (Set.image g') '' ℱ₁ = (Set.image E) '' ((Set.image g) '' ((Set.image E.symm) '' ℱ₁)) := by
          rw [Set.image_image, Set.image_image]; ext A; simp [g', Set.image_image]
      _ = ℱ₂ := by rw [hgℱ, Set.image_image]; ext A; simp [Set.image_image]


end Papers.arxiv_2602_06095
