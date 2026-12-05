module

public import Papers.arxiv_2610_23478.W1EtaMap

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# The `η`-Slice `W_1[η]` and Hereditary Finite Basability (§5.3)

This module completes Proposition `lem:limit-eta-HFB` of `arXiv:2610.23478`:

1. `mkEtaEnc_sat_iff`: every marked encoding `mkEtaEnc` is equivalent modulo `W_1[η]` to the
   corresponding single-query absorption.
2. `isHereditarilyFinitelyBased_varietyW1_eta`: Dickson + Higman well-quasi-order extraction
   proving `IsHereditarilyFinitelyBasedClass W_1[η]`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

section EtaReduction

theorem mkEtaEnc_sat_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (hnc : ¬ etaCollapse u) (kind : EtaQueryKind) (m₁ m₂ : Fin n)
    (hm_ne : kind = .prod → m₁ ≠ m₂) {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2) (i₀ : Fin n) :
    SatisfiesEquation T
      (etaToEq (mkEtaEnc u hnc kind m₁ m₂ hm_ne)).2.1
      (etaToEq (mkEtaEnc u hnc kind m₁ m₂ hm_ne)).2.2 ↔
      ∀ v : Fin n → T, natLE (match kind with
        | .lin => v m₁
        | .sq => v m₁ * v m₁
        | .prod => v m₁ * v m₂
        | .cube => v i₀ * v i₀ * v i₀) (u.realize v) := by
  classical
  obtain ⟨hcomm, _, _, _, _⟩ := w1_laws_of_sat hW1
  obtain ⟨hcube_eq, _, _, _, _⟩ := eta_algebra hW1 heta
  let c := mkEtaEnc u hnc kind m₁ m₂ hm_ne
  let φ := mkEtaMap u hnc kind m₁ m₂ hm_ne
  let M := etaMarks kind m₁ m₂
  let sets := etaSets u kind m₁ m₂
  let comps := etaUnmComps u M
  let reps := etaUnmReps u M
  let repOf : Fin c.1.2.2.length → Fin n := fun k ↦
    (reps.sort (· ≤ ·))[k.1]'(by
      simpa [c, mkEtaEnc_unm, comps, etaUnmComps_def, reps] using k.isLt)
  have hcomp_k : ∀ k : Fin c.1.2.2.length,
      comps[k.1]'(by simpa [c, mkEtaEnc_unm, comps] using k.isLt) =
        (etaShore₀ u (repOf k), etaShore₁ u (repOf k)) := fun k ↦ by
    simp [comps, etaUnmComps_def, reps, repOf]
  have hrhs : ∀ (w : Fin n → T) (g : EtaSlot c.1 → T),
      (∀ s : EtaSlot c.1, s.used = true → g s = w (φ s)) →
      (etaRhsTerm c).realize (g ∘ (etaEquiv c.1).symm) = u.realize w := by
    intro w g hgw
    refine natLE_antisymm ?_ ?_
    · rw [etaRhsTerm_realize]
      have hU := (eta_realize_noncollapse_natLE_iff hW1 heta hnc w).mp (natLE_refl (u.realize w))
      refine ⟨fun s hs ↦ ?_, fun s₁ h₁ s₂ h₂ ↦ ?_, fun s₁ h₁ s₂ h₂ ↦ ?_,
        fun s₁ h₁ s₂ h₂ ↦ ?_, fun k i j ↦ ?_⟩
      · have hs_used : s.used = true := by
          simp only [etaLinSlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at hs
          rcases hs with (h1 | h2) | ⟨i, rfl⟩
          · split_ifs at h1 with hp1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
            have hkc : kind ≠ .cube := by
              dsimp only [c] at hp1
              rw [mkEtaEnc_pos1, etaPos1_def] at hp1
              split_ifs at hp1 with hk; exact hk
            rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true hkc
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            have hkp : kind = .prod := by
              dsimp only [c] at hp2
              rw [mkEtaEnc_pos2, etaPos2_def] at hp2
              split_ifs at hp2 with hk; exact not_not.mp hk
            rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hkp
          · rfl
        have hmem : φ s ∈ u.linearVars := by
          simp only [etaLinSlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at hs
          rcases hs with (h1 | h2) | ⟨i, rfl⟩
          · split_ifs at h1 with hp1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
            dsimp only [c] at hp1
            rw [mkEtaEnc_pos1, etaPos1_def] at hp1
            split_ifs at hp1 with h_1 h_2; exact h_2
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            dsimp only [c] at hp2
            rw [mkEtaEnc_pos2, etaPos2_def] at hp2
            split_ifs at hp2 with h_1 h_2; exact h_2
          · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
        rw [hgw s hs_used]; exact hU.1 (φ s) hmem
      · have hslot_loop : ∀ s, s ∈ etaLoopSlots c.1 → s.used = true ∧ φ s ∈ etaLoop u := by
          intro s hs
          simp only [etaLoopSlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at hs
          rcases hs with (h1 | h2) | ⟨i, rfl⟩
          · split_ifs at h1 with hp1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
            dsimp only [c] at hp1
            rw [mkEtaEnc_pos1, etaPos1_def] at hp1
            split_ifs at hp1 with h_1 h_2 h_3
            exact ⟨by rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true h_1, h_3⟩
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            dsimp only [c] at hp2
            rw [mkEtaEnc_pos2, etaPos2_def] at hp2
            split_ifs at hp2 with h_1 h_2 h_3
            exact ⟨by
              rw [EtaSlot.used_mark2, mkEtaEnc_kind]
              exact decide_eq_true (not_not.mp h_1), h_3⟩
          · exact ⟨rfl,
              (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1⟩
        rw [hgw s₁ (hslot_loop s₁ h₁).1, hgw s₂ (hslot_loop s₂ h₂).1]
        exact hU.2.1 _ (hslot_loop s₁ h₁).2 _ (hslot_loop s₂ h₂).2
      · have hs1 : s₁.used = true ∧ φ s₁ ∈ etaShore₀ u m₁ := by
          simp only [etaBip1ASlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at h₁
          rcases h₁ with (h1 | h2) | ⟨i, rfl⟩
          · split_ifs at h1 with hp1 <;> [rw [Finset.mem_singleton.mp h1]; simp at h1]
            dsimp only [c] at hp1
            rw [mkEtaEnc_pos1, etaPos1_def] at hp1
            split_ifs at hp1 with h_1 h_2 h_3 h_4
            exact ⟨by rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true h_1,
              etaShore₀_mem_self h_4⟩
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            dsimp only [c] at hp2
            rw [mkEtaEnc_pos2, etaPos2_def] at hp2
            split_ifs at hp2 with h_1 h_2 h_3 h_4 h_5 h_6
            exact ⟨by
              rw [EtaSlot.used_mark2, mkEtaEnc_kind]
              exact decide_eq_true (not_not.mp h_1), h_6⟩
          · have hm : φ (.bip1A i) ∈ sets.2.2.1 :=
              (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            simp only [sets, etaSets_def] at hm; split_ifs at hm
            · exact ⟨rfl, (Finset.mem_sdiff.mp hm).1⟩
            · simp at hm
        have hs2 : s₂.used = true ∧ φ s₂ ∈ etaShore₁ u m₁ := by
          simp only [etaBip1BSlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at h₂
          rcases h₂ with h2 | ⟨i, rfl⟩
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            dsimp only [c] at hp2
            rw [mkEtaEnc_pos2, etaPos2_def] at hp2
            split_ifs at hp2 with h_1 h_2 h_3 h_4 h_5 h_6 h_7
            exact ⟨by
              rw [EtaSlot.used_mark2, mkEtaEnc_kind]
              exact decide_eq_true (not_not.mp h_1), h_7⟩
          · have hm : φ (.bip1B i) ∈ sets.2.2.2.1 :=
              (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            simp only [sets, etaSets_def] at hm; split_ifs at hm
            · exact ⟨rfl, (Finset.mem_sdiff.mp hm).1⟩
            · simp at hm
        rw [hgw s₁ hs1.1, hgw s₂ hs2.1]
        exact hU.2.2 _ (etaShore₀_subset_bip u _ hs1.2) _ (etaShore₁_subset_bip u _ hs2.2)
          (etaBip_walkParity_true_of_shores hs1.2 hs2.2)
      · have hs1 : s₁.used = true ∧ φ s₁ ∈ etaShore₀ u m₂ := by
          simp only [etaBip2ASlots_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and] at h₁
          rcases h₁ with h2 | ⟨i, rfl⟩
          · split_ifs at h2 with hp2 <;> [rw [Finset.mem_singleton.mp h2]; simp at h2]
            dsimp only [c] at hp2
            rw [mkEtaEnc_pos2, etaPos2_def] at hp2
            split_ifs at hp2 with h_1 h_2 h_3 h_4 <;>
            exact ⟨by
              rw [EtaSlot.used_mark2, mkEtaEnc_kind]
              exact decide_eq_true (not_not.mp h_1), etaShore₀_mem_self h_4⟩
          · have hm : φ (.bip2A i) ∈ sets.2.2.2.2.1 :=
              (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
            simp only [sets, etaSets_def] at hm; split_ifs at hm
            · exact ⟨rfl, (Finset.mem_sdiff.mp hm).1⟩
            · simp at hm
        have hs2 : s₂.used = true ∧ φ s₂ ∈ etaShore₁ u m₂ := by
          simp only [etaBip2BSlots_def, Finset.mem_image, Finset.mem_univ, true_and] at h₂
          rcases h₂ with ⟨i, rfl⟩
          have hm : φ (.bip2B i) ∈ sets.2.2.2.2.2 :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          simp only [sets, etaSets_def] at hm; split_ifs at hm
          · exact ⟨rfl, (Finset.mem_sdiff.mp hm).1⟩
          · simp at hm
        rw [hgw s₁ hs1.1, hgw s₂ hs2.1]
        exact hU.2.2 _ (etaShore₀_subset_bip u _ hs1.2) _ (etaShore₁_subset_bip u _ hs2.2)
          (etaBip_walkParity_true_of_shores hs1.2 hs2.2)
      · have hi : φ (.unmA k i) ∈ etaShore₀ u (repOf k) := by
          have hk_lt : k.1 < comps.length := by
            have hl : c.1.2.2.length = comps.length := by
              rw [show c.1.2.2 = comps.map fun q ↦ (q.1.card, q.2.card) from
                mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne, List.length_map]
            exact hl ▸ k.isLt
          have hm : φ (.unmA k i) ∈ (comps[k.1]'hk_lt).1 :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          rwa [hcomp_k k] at hm
        have hj : φ (.unmB k j) ∈ etaShore₁ u (repOf k) := by
          have hk_lt : k.1 < comps.length := by
            have hl : c.1.2.2.length = comps.length := by
              rw [show c.1.2.2 = comps.map fun q ↦ (q.1.card, q.2.card) from
                mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne, List.length_map]
            exact hl ▸ k.isLt
          have hm : φ (.unmB k j) ∈ (comps[k.1]'hk_lt).2 :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          rwa [hcomp_k k] at hm
        rw [hgw (.unmA k i) rfl, hgw (.unmB k j) rfl]
        exact hU.2.2 _ (etaShore₀_subset_bip u _ hi) _ (etaShore₁_subset_bip u _ hj)
          (etaBip_walkParity_true_of_shores hi hj)
    · rw [eta_realize_noncollapse_natLE_iff hW1 heta hnc w]
      have hR := (etaRhsTerm_realize c g).mp (natLE_refl ((etaRhsTerm c).realize
        (g ∘ (etaEquiv c.1).symm)))
      have hlin_slot : ∀ x ∈ u.linearVars,
          ∃ s ∈ etaLinSlots c.1, s.used = true ∧ φ s = x := by
        intro x hxL
        by_cases hx1 : kind ≠ .cube ∧ x = m₁
        · refine ⟨.mark1, Finset.mem_union_left _ (Finset.mem_union_left _ ?_),
            by rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true hx1.1, hx1.2.symm⟩
          simp [c, mkEtaEnc_pos1, etaPos1_def, hx1.1, hx1.2 ▸ hxL]
        · by_cases hx2 : kind = .prod ∧ x = m₂
          · refine ⟨.mark2, Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
              by rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hx2.1, hx2.2.symm⟩
            simp [c, mkEtaEnc_pos2, etaPos2_def, hx2.1, hx2.2 ▸ hxL]
          · have hxM : x ∉ M := fun hxM ↦ by
              cases kind <;> simp [M, etaMarks_def] at hxM <;> tauto
            have hxS : x ∈ sets.1 := by
              dsimp only [sets]; rw [etaSets_def]; exact Finset.mem_sdiff.mpr ⟨hxL, hxM⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
            let i : Fin (c.1.2.1 0) := ⟨idx, by
              have hl : (sets.1.sort (· ≤ ·)).length = c.1.2.1 0 := by
                rw [Finset.length_sort]; rfl
              exact hl ▸ hidx⟩
            exact ⟨.lin i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
              rfl, hget⟩
      have hloop_slot : ∀ x ∈ etaLoop u,
          ∃ s ∈ etaLoopSlots c.1, s.used = true ∧ φ s = x := by
        intro x hxLp
        have hxL : x ∉ u.linearVars := fun hL ↦
          hnc (Or.inr ⟨x, hL, (Finset.mem_filter.mp (Finset.mem_filter.mp hxLp).1).2⟩)
        by_cases hx1 : kind ≠ .cube ∧ x = m₁
        · refine ⟨.mark1, Finset.mem_union_left _ (Finset.mem_union_left _ ?_),
            by rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true hx1.1, hx1.2.symm⟩
          simp [c, mkEtaEnc_pos1, etaPos1_def, hx1.1, hx1.2 ▸ hxL, hx1.2 ▸ hxLp]
        · by_cases hx2 : kind = .prod ∧ x = m₂
          · refine ⟨.mark2, Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
              by rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hx2.1, hx2.2.symm⟩
            simp [c, mkEtaEnc_pos2, etaPos2_def, hx2.1, hx2.2 ▸ hxL, hx2.2 ▸ hxLp]
          · have hxM : x ∉ M := fun hxM ↦ by
              cases kind <;> simp [M, etaMarks_def] at hxM <;> tauto
            have hxS : x ∈ sets.2.1 := by
              dsimp only [sets]; rw [etaSets_def]; exact Finset.mem_sdiff.mpr ⟨hxLp, hxM⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
            let i : Fin (c.1.2.1 1) := ⟨idx, by
              have hl : (sets.2.1.sort (· ≤ ·)).length = c.1.2.1 1 := by
                rw [Finset.length_sort]; rfl
              exact hl ▸ hidx⟩
            exact ⟨.loop i, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl, hget⟩
      have hb1A_slot : kind ≠ .cube → m₁ ∈ etaBipVerts u → ∀ x ∈ etaShore₀ u m₁,
          ∃ s ∈ etaBip1ASlots c.1, s.used = true ∧ φ s = x := by
        intro hkc hm1B x hx
        have hm1L : m₁ ∉ u.linearVars := fun hL ↦
          hnc (Or.inr ⟨m₁, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm1B)).2⟩)
        have hm1Lp : m₁ ∉ etaLoop u := (Finset.mem_sdiff.mp hm1B).2
        have hp1 : etaPos1 u kind m₁ = .bip1A := by
          simp [etaPos1_def, hkc, hm1L, hm1Lp, hm1B]
        by_cases hx1 : x = m₁
        · exact ⟨.mark1, Finset.mem_union_left _ (Finset.mem_union_left _
            (by simp [c, mkEtaEnc_pos1, hp1])),
            by rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true hkc, hx1.symm⟩
        · by_cases hx2 : kind = .prod ∧ x = m₂
          · have hm2B : m₂ ∈ etaBipVerts u := hx2.2 ▸ etaShore₀_subset_bip u _ hx
            have hxL : m₂ ∉ u.linearVars := fun hL ↦
              hnc (Or.inr ⟨m₂, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm2B)).2⟩)
            have hxLp : m₂ ∉ etaLoop u := (Finset.mem_sdiff.mp hm2B).2
            have hp2 : etaPos2 u kind m₁ m₂ = .bip1A := by
              simp [etaPos2_def, hx2.1, hxL, hxLp, hm2B, hm1B, hx2.2 ▸ hx]
            exact ⟨.mark2, Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [c, mkEtaEnc_pos2, hp2])),
              by rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hx2.1, hx2.2.symm⟩
          · have hxM : x ∉ M := fun hxM ↦ by
              cases kind <;> simp [M, etaMarks_def] at hxM <;> tauto
            have hxS : x ∈ sets.2.2.1 := by
              dsimp only [sets]; rw [etaSets_def]
              simp only [hp1, ↓reduceIte, Finset.mem_sdiff]
              exact ⟨hx, hxM⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
            let i : Fin (c.1.2.1 2) := ⟨idx, by
              have hl : (sets.2.2.1.sort (· ≤ ·)).length = c.1.2.1 2 := by
                rw [Finset.length_sort]; rfl
              exact hl ▸ hidx⟩
            exact ⟨.bip1A i, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl, hget⟩
      have hb1B_slot : kind ≠ .cube → m₁ ∈ etaBipVerts u → ∀ y ∈ etaShore₁ u m₁,
          ∃ s ∈ etaBip1BSlots c.1, s.used = true ∧ φ s = y := by
        intro hkc hm1B y hy
        have hym1 : y ≠ m₁ := fun h ↦
          Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm1B)
            (etaShore₀_mem_self hm1B) (h ▸ hy)
        have hm1L : m₁ ∉ u.linearVars := fun hL ↦
          hnc (Or.inr ⟨m₁, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm1B)).2⟩)
        have hm1Lp : m₁ ∉ etaLoop u := (Finset.mem_sdiff.mp hm1B).2
        have hp1 : etaPos1 u kind m₁ = .bip1A := by
          simp [etaPos1_def, hkc, hm1L, hm1Lp, hm1B]
        by_cases hy2 : kind = .prod ∧ y = m₂
        · have hm2B : m₂ ∈ etaBipVerts u := hy2.2 ▸ etaShore₁_subset_bip u _ hy
          have hyL : m₂ ∉ u.linearVars := fun hL ↦
            hnc (Or.inr ⟨m₂, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm2B)).2⟩)
          have hyLp : m₂ ∉ etaLoop u := (Finset.mem_sdiff.mp hm2B).2
          have hy0 : m₂ ∉ etaShore₀ u m₁ := fun h0 ↦
            Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm1B) h0 (hy2.2 ▸ hy)
          have hp2 : etaPos2 u kind m₁ m₂ = .bip1B := by
            simp [etaPos2_def, hy2.1, hyL, hyLp, hm2B, hm1B, hy0, hy2.2 ▸ hy]
          exact ⟨.mark2, Finset.mem_union_left _ (by simp [c, mkEtaEnc_pos2, hp2]),
            by rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hy2.1, hy2.2.symm⟩
        · have hyM : y ∉ M := fun hyM ↦ by
            cases kind <;> simp [M, etaMarks_def] at hyM <;> tauto
          have hyS : y ∈ sets.2.2.2.1 := by
            dsimp only [sets]; rw [etaSets_def]
            simp only [hp1, ↓reduceIte, Finset.mem_sdiff]
            exact ⟨hy, hyM⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hyS)
          let i : Fin (c.1.2.1 3) := ⟨idx, by
            have hl : (sets.2.2.2.1.sort (· ≤ ·)).length = c.1.2.1 3 := by
              rw [Finset.length_sort]; rfl
            exact hl ▸ hidx⟩
          exact ⟨.bip1B i, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl, hget⟩
      have hb2A_slot : kind = .prod → m₂ ∈ etaBipVerts u →
          (m₁ ∈ etaBipVerts u → m₂ ∉ etaComp u m₁) → ∀ x ∈ etaShore₀ u m₂,
          ∃ s ∈ etaBip2ASlots c.1, s.used = true ∧ φ s = x := by
        intro hkp hm2B hnot1 x hx
        have hm2L : m₂ ∉ u.linearVars := fun hL ↦
          hnc (Or.inr ⟨m₂, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm2B)).2⟩)
        have hm2Lp : m₂ ∉ etaLoop u := (Finset.mem_sdiff.mp hm2B).2
        have hp2 : etaPos2 u kind m₁ m₂ = .bip2A := by
          rw [etaPos2_def]
          simp only [hkp, ne_eq, not_true_eq_false, ↓reduceIte, hm2L, hm2Lp, hm2B]
          by_cases hm1B : m₁ ∈ etaBipVerts u
          · have hnot0 : m₂ ∉ etaShore₀ u m₁ := fun h ↦ hnot1 hm1B (Finset.mem_union_left _ h)
            have hnot1' : m₂ ∉ etaShore₁ u m₁ := fun h ↦ hnot1 hm1B (Finset.mem_union_right _ h)
            simp [hm1B, hnot0, hnot1']
          · simp [hm1B]
        by_cases hx2 : x = m₂
        · exact ⟨.mark2, Finset.mem_union_left _ (by simp [c, mkEtaEnc_pos2, hp2]),
            by rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true hkp, hx2.symm⟩
        · have hxM : x ∉ M := fun hxM ↦ by
            have hx12 : x = m₁ ∨ x = m₂ := by simpa [M, etaMarks_def, hkp] using hxM
            rcases hx12 with rfl | rfl
            · have hm1B := etaShore₀_subset_bip u _ hx
              exact hnot1 hm1B ((etaComp_eq_of_mem (Finset.mem_union_left _ hx)).1 ▸
                etaComp_mem_self hm2B)
            · exact hx2 rfl
          have hxS : x ∈ sets.2.2.2.2.1 := by
            dsimp only [sets]; rw [etaSets_def]
            simp only [hp2, ↓reduceIte, Finset.mem_sdiff]
            exact ⟨hx, hxM⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
          let i : Fin (c.1.2.1 4) := ⟨idx, by
            have hl : (sets.2.2.2.2.1.sort (· ≤ ·)).length = c.1.2.1 4 := by
              rw [Finset.length_sort]; rfl
            exact hl ▸ hidx⟩
          exact ⟨.bip2A i, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl, hget⟩
      have hb2B_slot : kind = .prod → m₂ ∈ etaBipVerts u →
          (m₁ ∈ etaBipVerts u → m₂ ∉ etaComp u m₁) → ∀ y ∈ etaShore₁ u m₂,
          ∃ s ∈ etaBip2BSlots c.1, s.used = true ∧ φ s = y := by
        intro hkp hm2B hnot1 y hy
        have hm2L : m₂ ∉ u.linearVars := fun hL ↦
          hnc (Or.inr ⟨m₂, hL, (Finset.mem_filter.mp (Finset.sdiff_subset hm2B)).2⟩)
        have hm2Lp : m₂ ∉ etaLoop u := (Finset.mem_sdiff.mp hm2B).2
        have hp2 : etaPos2 u kind m₁ m₂ = .bip2A := by
          rw [etaPos2_def]
          simp only [hkp, ne_eq, not_true_eq_false, ↓reduceIte, hm2L, hm2Lp, hm2B]
          by_cases hm1B : m₁ ∈ etaBipVerts u
          · have hnot0 : m₂ ∉ etaShore₀ u m₁ := fun h ↦ hnot1 hm1B (Finset.mem_union_left _ h)
            have hnot1' : m₂ ∉ etaShore₁ u m₁ := fun h ↦ hnot1 hm1B (Finset.mem_union_right _ h)
            simp [hm1B, hnot0, hnot1']
          · simp [hm1B]
        have hyM : y ∉ M := fun hyM ↦ by
          have hy12 : y = m₁ ∨ y = m₂ := by simpa [M, etaMarks_def, hkp] using hyM
          rcases hy12 with rfl | rfl
          · have hm1B := etaShore₁_subset_bip u _ hy
            exact hnot1 hm1B ((etaComp_eq_of_mem (Finset.mem_union_right _ hy)).1 ▸
              etaComp_mem_self hm2B)
          · exact Finset.disjoint_left.mp (etaShore₀_disjoint_etaShore₁ hm2B)
              (etaShore₀_mem_self hm2B) hy
        have hyS : y ∈ sets.2.2.2.2.2 := by
          dsimp only [sets]; rw [etaSets_def]
          simp only [hp2, ↓reduceIte, Finset.mem_sdiff]
          exact ⟨hy, hyM⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hyS)
        let i : Fin (c.1.2.1 5) := ⟨idx, by
          have hl : (sets.2.2.2.2.2.sort (· ≤ ·)).length = c.1.2.1 5 := by
            rw [Finset.length_sort]; rfl
          exact hl ▸ hidx⟩
        exact ⟨.bip2B i, by
          rw [etaBip2BSlots_def]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl, hget⟩
      refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · obtain ⟨s, hs, hus, rfl⟩ := hlin_slot x hx
        rw [← hgw s hus]; exact hR.1 s hs
      · obtain ⟨s₁, h₁, hu₁, rfl⟩ := hloop_slot x hx
        obtain ⟨s₂, h₂, hu₂, rfl⟩ := hloop_slot y hy
        rw [← hgw s₁ hu₁, ← hgw s₂ hu₂]; exact hR.2.1 s₁ h₁ s₂ h₂
      · have hyC : y ∈ etaShore₁ u x := Finset.mem_filter.mpr ⟨hy, hxy⟩
        by_cases hc1 : kind ≠ .cube ∧ m₁ ∈ etaBipVerts u ∧ x ∈ etaComp u m₁
        · obtain ⟨hkc, hm1B, hx1⟩ := hc1
          rcases (etaComp_eq_of_mem hx1).2 with ⟨hx0, _, h1⟩ | ⟨hx1', _, h0⟩
          · have hy1 : y ∈ etaShore₁ u m₁ := h1 ▸ hyC
            obtain ⟨s₁, hs₁, hu₁, rfl⟩ := hb1A_slot hkc hm1B x hx0
            obtain ⟨s₂, hs₂, hu₂, rfl⟩ := hb1B_slot hkc hm1B y hy1
            rw [← hgw s₁ hu₁, ← hgw s₂ hu₂]; exact hR.2.2.1 s₁ hs₁ s₂ hs₂
          · have hy0 : y ∈ etaShore₀ u m₁ := h0 ▸ hyC
            obtain ⟨s₁, hs₁, hu₁, rfl⟩ := hb1A_slot hkc hm1B y hy0
            obtain ⟨s₂, hs₂, hu₂, rfl⟩ := hb1B_slot hkc hm1B x hx1'
            rw [hcomm, ← hgw s₁ hu₁, ← hgw s₂ hu₂]; exact hR.2.2.1 s₁ hs₁ s₂ hs₂
        · by_cases hc2 : kind = .prod ∧ m₂ ∈ etaBipVerts u ∧
              (m₁ ∈ etaBipVerts u → m₂ ∉ etaComp u m₁) ∧ x ∈ etaComp u m₂
          · obtain ⟨hkp, hm2B, hnot1, hx2⟩ := hc2
            rcases (etaComp_eq_of_mem hx2).2 with ⟨hx0, _, h1⟩ | ⟨hx1', _, h0⟩
            · have hy1 : y ∈ etaShore₁ u m₂ := h1 ▸ hyC
              obtain ⟨s₁, hs₁, hu₁, rfl⟩ := hb2A_slot hkp hm2B hnot1 x hx0
              obtain ⟨s₂, hs₂, hu₂, rfl⟩ := hb2B_slot hkp hm2B hnot1 y hy1
              rw [← hgw s₁ hu₁, ← hgw s₂ hu₂]; exact hR.2.2.2.1 s₁ hs₁ s₂ hs₂
            · have hy0 : y ∈ etaShore₀ u m₂ := h0 ▸ hyC
              obtain ⟨s₁, hs₁, hu₁, rfl⟩ := hb2A_slot hkp hm2B hnot1 y hy0
              obtain ⟨s₂, hs₂, hu₂, rfl⟩ := hb2B_slot hkp hm2B hnot1 x hx1'
              rw [hcomm, ← hgw s₁ hu₁, ← hgw s₂ hu₂]; exact hR.2.2.2.1 s₁ hs₁ s₂ hs₂
          · let C := etaComp u x
            let rep := C.min' ⟨x, etaComp_mem_self hx⟩
            have hrep_in : rep ∈ C := Finset.min'_mem C _
            have hrep_B : rep ∈ etaBipVerts u := etaComp_subset_bip u x hrep_in
            have hC_eq : etaComp u rep = C := (etaComp_eq_of_mem hrep_in).1
            have hdisj : Disjoint (etaComp u rep) M := by
              rw [hC_eq, Finset.disjoint_left]
              intro z hzC hzM
              have hzB : z ∈ etaBipVerts u := etaComp_subset_bip u x hzC
              have hzm : (kind ≠ .cube ∧ z = m₁) ∨ (kind = .prod ∧ z = m₂) := by
                cases kind <;> simp only [M, etaMarks_def, Finset.notMem_empty,
                  Finset.mem_singleton, Finset.mem_insert] at hzM
                · exact Or.inl ⟨by decide, hzM⟩
                · exact Or.inl ⟨by decide, hzM⟩
                · exact hzM.elim (fun h ↦ Or.inl ⟨by decide, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
              rcases hzm with ⟨hkc, rfl⟩ | ⟨hkp, rfl⟩
              · exact hc1 ⟨hkc, hzB, by
                  rw [(etaComp_eq_of_mem hzC).1]; exact etaComp_mem_self hx⟩
              · apply hc2
                refine ⟨hkp, hzB, fun hm1B hm2_1 ↦ ?_, ?_⟩
                · exact hc1 ⟨by simp [hkp], hm1B, by
                    rw [← (etaComp_eq_of_mem hm2_1).1, (etaComp_eq_of_mem hzC).1]
                    exact etaComp_mem_self hx⟩
                · rw [(etaComp_eq_of_mem hzC).1]; exact etaComp_mem_self hx
            have hrep_mem : rep ∈ reps :=
              (etaUnmReps_mem_iff u M rep).mpr
                ⟨hrep_B, fun z hz ↦ Finset.min'_le C z (hC_eq ▸ hz), hdisj⟩
            obtain ⟨kidx, hkidx, hkget⟩ := List.mem_iff_getElem.mp
              ((Finset.mem_sort (· ≤ ·)).mpr hrep_mem)
            have hk_lt : kidx < c.1.2.2.length := by
              have hl : (reps.sort (· ≤ ·)).length = c.1.2.2.length := by
                rw [show c.1.2.2 = (etaUnmComps u M).map fun q ↦ (q.1.card, q.2.card) from
                    mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne,
                  etaUnmComps_def, List.length_map, List.length_map]
              exact hl ▸ hkidx
            let k : Fin c.1.2.2.length := ⟨kidx, hk_lt⟩
            have hrep_k : repOf k = rep := hkget
            have hx_rep : x ∈ etaComp u (repOf k) := by
              rw [hrep_k, hC_eq]; exact etaComp_mem_self hx
            have hk_clen : k.1 < comps.length := by
              have hl : c.1.2.2.length = comps.length := by
                rw [mkEtaEnc_unm, List.length_map]
              exact hl ▸ k.isLt
            have hpair_fst : (c.1.2.2.get k).1 = (comps[k.1]'hk_clen).1.card := by
              have hmem := list_map_getElem_eq (mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne) k.1 k.isLt
              exact (congrArg Prod.fst List.get_eq_getElem).trans (congrArg Prod.fst hmem.2)
            have hpair_snd : (c.1.2.2.get k).2 = (comps[k.1]'hk_clen).2.card := by
              have hmem := list_map_getElem_eq (mkEtaEnc_unm u hnc kind m₁ m₂ hm_ne) k.1 k.isLt
              exact (congrArg Prod.snd List.get_eq_getElem).trans (congrArg Prod.snd hmem.2)
            rcases (etaComp_eq_of_mem hx_rep).2 with ⟨hx0, _, h1⟩ | ⟨hx1', _, h0⟩
            · have hy1 : y ∈ etaShore₁ u (repOf k) := h1 ▸ hyC
              have hx0' : x ∈ (comps[k.1]'hk_clen).1 := by rw [hcomp_k k]; exact hx0
              have hy1' : y ∈ (comps[k.1]'hk_clen).2 := by rw [hcomp_k k]; exact hy1
              obtain ⟨idx₁, hi₁, hg₁⟩ := List.mem_iff_getElem.mp
                ((Finset.mem_sort (· ≤ ·)).mpr hx0')
              obtain ⟨idx₂, hi₂, hg₂⟩ := List.mem_iff_getElem.mp
                ((Finset.mem_sort (· ≤ ·)).mpr hy1')
              let i : Fin (c.1.2.2.get k).1 := ⟨idx₁,
                hpair_fst ▸ ((comps[k.1]'hk_clen).1.length_sort (· ≤ ·) ▸ hi₁)⟩
              let j : Fin (c.1.2.2.get k).2 := ⟨idx₂,
                hpair_snd ▸ ((comps[k.1]'hk_clen).2.length_sort (· ≤ ·) ▸ hi₂)⟩
              have hφ1 : φ (.unmA k i) = x := hg₁
              have hφ2 : φ (.unmB k j) = y := hg₂
              rw [← hφ1, ← hφ2, ← hgw (.unmA k i) rfl, ← hgw (.unmB k j) rfl]
              exact hR.2.2.2.2 k i j
            · have hy0 : y ∈ etaShore₀ u (repOf k) := h0 ▸ hyC
              have hy0' : y ∈ (comps[k.1]'hk_clen).1 := by rw [hcomp_k k]; exact hy0
              have hx1'' : x ∈ (comps[k.1]'hk_clen).2 := by rw [hcomp_k k]; exact hx1'
              obtain ⟨idx₁, hi₁, hg₁⟩ := List.mem_iff_getElem.mp
                ((Finset.mem_sort (· ≤ ·)).mpr hy0')
              obtain ⟨idx₂, hi₂, hg₂⟩ := List.mem_iff_getElem.mp
                ((Finset.mem_sort (· ≤ ·)).mpr hx1'')
              let i : Fin (c.1.2.2.get k).1 := ⟨idx₁,
                hpair_fst ▸ ((comps[k.1]'hk_clen).1.length_sort (· ≤ ·) ▸ hi₁)⟩
              let j : Fin (c.1.2.2.get k).2 := ⟨idx₂,
                hpair_snd ▸ ((comps[k.1]'hk_clen).2.length_sort (· ≤ ·) ▸ hi₂)⟩
              have hφ1 : φ (.unmA k i) = y := hg₁
              have hφ2 : φ (.unmB k j) = x := hg₂
              rw [hcomm, ← hφ1, ← hφ2, ← hgw (.unmA k i) rfl, ← hgw (.unmB k j) rfl]
              exact hR.2.2.2.2 k i j
  have hlhs : ∀ (w : Fin n → T) (g : EtaSlot c.1 → T),
      (∀ s : EtaSlot c.1, s.used = true → g s = w (φ s)) →
      (etaLhsTerm c.1).realize (g ∘ (etaEquiv c.1).symm) = match kind with
        | .lin => w m₁
        | .sq => w m₁ * w m₁
        | .prod => w m₁ * w m₂
        | .cube => w i₀ * w i₀ * w i₀ := by
    intro w g hgw
    have hck : c.1.1.kind = kind := rfl
    cases kind
    · have hu1 : EtaSlot.mark1.used (r := c.1) = true := by
        rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true (by decide)
      simp [etaLhsTerm_lin hck, hgw .mark1 hu1, φ, mkEtaMap_mark1]
    · have hu1 : EtaSlot.mark1.used (r := c.1) = true := by
        rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true (by decide)
      simp [etaLhsTerm_sq hck, hgw .mark1 hu1, φ, mkEtaMap_mark1]
    · have hu1 : EtaSlot.mark1.used (r := c.1) = true := by
        rw [EtaSlot.used_mark1, mkEtaEnc_kind]; exact decide_eq_true (by decide)
      have hu2 : EtaSlot.mark2.used (r := c.1) = true := by
        rw [EtaSlot.used_mark2, mkEtaEnc_kind]; exact decide_eq_true rfl
      simp [etaLhsTerm_prod hck, hgw .mark1 hu1, hgw .mark2 hu2, φ,
        mkEtaMap_mark1, mkEtaMap_mark2]
    · simp only [etaLhsTerm_cube hck, realize_powSuccTerm, Term.realize_var,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact hcube_eq _ _
  constructor
  · intro hsat w
    have hsat' := hsat (fun i ↦ w (φ ((etaEquiv c.1).symm i)))
    simp only [etaToEq_def, realize_addTerm, ← natLE_iff] at hsat'
    have hcomp : (fun i ↦ w (φ ((etaEquiv c.1).symm i))) =
        (fun s ↦ w (φ s)) ∘ (etaEquiv c.1).symm := rfl
    rw [hcomp, hlhs w (fun s ↦ w (φ s)) (fun _ _ ↦ rfl),
      hrhs w (fun s ↦ w (φ s)) (fun _ _ ↦ rfl)] at hsat'
    cases kind <;> exact hsat'
  · intro hsat v
    simp only [etaToEq_def] at v ⊢
    let g : EtaSlot c.1 → T := fun s ↦ v (etaEquiv c.1 s)
    let w : Fin n → T := fun z ↦
      if h : ∃ s : EtaSlot c.1, s.used = true ∧ φ s = z then
        g (Classical.choose h)
      else g .mark1
    have hgw : ∀ s : EtaSlot c.1, s.used = true → g s = w (φ s) := fun s hs ↦ by
      have hex : ∃ s' : EtaSlot c.1, s'.used = true ∧ φ s' = φ s := ⟨s, hs, rfl⟩
      simp only [w, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact congrArg g (mkEtaMap_injOn_used u hnc kind m₁ m₂ hm_ne _ _ hspec.1 hs hspec.2).symm
    have hv_eq : v = g ∘ (etaEquiv c.1).symm := by
      ext i; simp [g]
    rw [realize_addTerm, ← natLE_iff, hv_eq, hlhs w g hgw, hrhs w g hgw]
    have hw := hsat w
    cases kind <;> exact hw

private lemma etaMinLtMax {n : ℕ} {w : FreeSemigroup (Fin n)} (hcard : w.vars.card ≠ 1) :
    w.vars.min' w.vars_nonempty ≠ w.vars.max' w.vars_nonempty := fun heq ↦ by
  apply hcard
  rw [Finset.card_eq_one]
  refine ⟨w.vars.min' w.vars_nonempty, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.min'_mem _ _, fun z hz ↦ le_antisymm
      ((Finset.le_max' _ _ hz).trans heq.symm.le) (Finset.min'_le _ _ hz)⟩⟩

private noncomputable def etaAbsorbSet {n : ℕ} (i₀ : Fin n) (w : FreeSemigroup (Fin n))
    (u : addIdempSemiring.Term (Fin n)) : Finset EtaEnc := by
  classical
  exact if hnc : etaCollapse u then ∅
  else if w.length = 1 then
    {mkEtaEnc u hnc .lin w.head w.head (fun h ↦ by cases h)}
  else if w.length = 2 then
    if hc1 : w.vars.card = 1 then
      {mkEtaEnc u hnc .sq w.head w.head (fun h ↦ by cases h)}
    else
      {mkEtaEnc u hnc .prod (w.vars.min' w.vars_nonempty) (w.vars.max' w.vars_nonempty)
        (fun _ ↦ etaMinLtMax hc1)}
  else {mkEtaEnc u hnc .cube i₀ i₀ (fun h ↦ by cases h)}

private lemma etaAbsorbSet_valid {n : ℕ} (i₀ : Fin n) (w : FreeSemigroup (Fin n))
    (u : addIdempSemiring.Term (Fin n)) {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2)
    (hwu : SatisfiesEquation T (addTerm w.toTerm u) u) :
    ∀ c ∈ etaAbsorbSet i₀ w u, SatisfiesEquation T (etaToEq c).2.1 (etaToEq c).2.2 := by
  classical
  intro c hc
  obtain ⟨hcomm, _, _, _, _⟩ := w1_laws_of_sat hw1
  obtain ⟨hcube_eq, _, hmul3, _, _⟩ := eta_algebra hw1 heta
  have hwu_le : ∀ v : Fin n → T, natLE (FreeSemigroup.lift v w) (u.realize v) := fun v ↦ by
    have := hwu v; rwa [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at this
  dsimp only [etaAbsorbSet] at hc
  split_ifs at hc with hnc h1 h2 hc1
  · simp at hc
  · rw [Finset.mem_singleton.mp hc, mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀]
    intro v
    have hle := hwu_le v
    rwa [word_length_one_eq w h1, FreeSemigroup.lift_of] at hle
  · rw [Finset.mem_singleton.mp hc, mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀]
    intro v
    obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
    have hxw : x = w.head := by
      have := congrArg FreeSemigroup.head hxy; simpa using this.symm
    have hyw : y = w.head := by
      have hmem : y ∈ w.vars := by rw [hxy]; simp
      rw [Finset.card_eq_one] at hc1
      rcases hc1 with ⟨z, hz⟩
      have hm : w.head ∈ ({z} : Finset (Fin n)) := hz ▸ FreeSemigroup.mem_vars.mpr
        (by simp [FreeSemigroup.toList_def])
      rw [hz, Finset.mem_singleton] at hmem; rw [Finset.mem_singleton] at hm
      exact hmem.trans hm.symm
    have hle := hwu_le v
    rwa [hxy, hxw, hyw, map_mul, FreeSemigroup.lift_of] at hle
  · rw [Finset.mem_singleton.mp hc, mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀]
    intro v
    obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
    let a := w.vars.min' w.vars_nonempty
    let b := w.vars.max' w.vars_nonempty
    have hab_ne : a ≠ b := etaMinLtMax hc1
    have hw_vars : w.vars = {x, y} := by rw [hxy]; simp [FreeSemigroup.vars_mul]
    have ha_mem : a ∈ ({x, y} : Finset (Fin n)) := hw_vars ▸ Finset.min'_mem _ _
    have hb_mem : b ∈ ({x, y} : Finset (Fin n)) := hw_vars ▸ Finset.max'_mem _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
      · exact (hab_ne (ha_eq.trans hb_eq.symm)).elim
      · exact Or.inl ⟨ha_eq.symm, hb_eq.symm⟩
      · exact Or.inr ⟨hb_eq.symm, ha_eq.symm⟩
      · exact (hab_ne (ha_eq.trans hb_eq.symm)).elim
    have hle := hwu_le v
    rw [hxy, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of] at hle
    rcases hxy_ab with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩
    · rwa [hx_a, hy_b] at hle
    · rwa [hx_b, hy_a, hcomm (v b) (v a)] at hle
  · have hw3 : 3 ≤ w.length := by
      have hw1' : 1 ≤ w.length := by
        rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
      omega
    rw [Finset.mem_singleton.mp hc, mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀]
    intro v
    have hle := hwu_le v
    rwa [eta_lift_three_le hcube_eq hmul3 v hw3 (v i₀)] at hle

private lemma etaAbsorbSet_suff {n : ℕ} (i₀ : Fin n) (w : FreeSemigroup (Fin n))
    (u : addIdempSemiring.Term (Fin n)) {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (heta : SatisfiesEquation T etaEq.2.1 etaEq.2.2)
    (hS : ∀ c ∈ etaAbsorbSet i₀ w u, SatisfiesEquation T (etaToEq c).2.1 (etaToEq c).2.2) :
    SatisfiesEquation T (addTerm w.toTerm u) u := by
  classical
  obtain ⟨hcomm, _, _, _, _⟩ := w1_laws_of_sat hw1
  obtain ⟨hcube_eq, _, hmul3, htop, _⟩ := eta_algebra hw1 heta
  intro v
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff]
  by_cases hnc : etaCollapse u
  · rw [eta_realize_collapse hw1 heta hnc v i₀, natLE_iff]
    exact htop (FreeSemigroup.lift v w) (v i₀)
  · dsimp only [etaAbsorbSet] at hS
    split_ifs at hS with h1 h2 hc1
    · have hs := (mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀).mp
        (hS _ (Finset.mem_singleton_self _)) v
      rwa [word_length_one_eq w h1, FreeSemigroup.lift_of]
    · obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
      have hxw : x = w.head := by
        have := congrArg FreeSemigroup.head hxy; simpa using this.symm
      have hyw : y = w.head := by
        have hmem : y ∈ w.vars := by rw [hxy]; simp
        rw [Finset.card_eq_one] at hc1
        rcases hc1 with ⟨z, hz⟩
        have hm : w.head ∈ ({z} : Finset (Fin n)) := hz ▸ FreeSemigroup.mem_vars.mpr
          (by simp [FreeSemigroup.toList_def])
        rw [hz, Finset.mem_singleton] at hmem; rw [Finset.mem_singleton] at hm
        exact hmem.trans hm.symm
      have hs := (mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀).mp
        (hS _ (Finset.mem_singleton_self _)) v
      rwa [hxy, hxw, hyw, map_mul, FreeSemigroup.lift_of]
    · obtain ⟨x, y, hxy⟩ := word_length_two_cases w h2
      let a := w.vars.min' w.vars_nonempty
      let b := w.vars.max' w.vars_nonempty
      have hab_ne : a ≠ b := etaMinLtMax hc1
      have hw_vars : w.vars = {x, y} := by rw [hxy]; simp [FreeSemigroup.vars_mul]
      have ha_mem : a ∈ ({x, y} : Finset (Fin n)) := hw_vars ▸ Finset.min'_mem _ _
      have hb_mem : b ∈ ({x, y} : Finset (Fin n)) := hw_vars ▸ Finset.max'_mem _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
        · exact (hab_ne (ha_eq.trans hb_eq.symm)).elim
        · exact Or.inl ⟨ha_eq.symm, hb_eq.symm⟩
        · exact Or.inr ⟨hb_eq.symm, ha_eq.symm⟩
        · exact (hab_ne (ha_eq.trans hb_eq.symm)).elim
      have hs := (mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀).mp
        (hS _ (Finset.mem_singleton_self _)) v
      rw [hxy, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      rcases hxy_ab with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩
      · rw [hx_a, hy_b]; exact hs
      · rw [hx_b, hy_a, hcomm (v b) (v a)]; exact hs
    · have hw3 : 3 ≤ w.length := by
        have hw1' : 1 ≤ w.length := by
          rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
        omega
      have hs := (mkEtaEnc_sat_iff _ _ _ _ _ _ hw1 heta i₀).mp
        (hS _ (Finset.mem_singleton_self _)) v
      rwa [eta_lift_three_le hcube_eq hmul3 v hw3 (v i₀)]

private lemma eta_sat_wordSupport_absorb_of {T : Type*} [AddIdempSemiring T] {α : Type*}
    [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) (h : SatisfiesEquation T t₁ t₂) :
    (∀ w ∈ t₁.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₂) t₂) ∧
    (∀ w ∈ t₂.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₁) t₁) :=
  (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb t₁ t₂).mp h

private lemma eta_sat_of_wordSupport_absorb {T : Type*} [AddIdempSemiring T] {α : Type*}
    [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α)
    (h₁ : ∀ w ∈ t₁.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₂) t₂)
    (h₂ : ∀ w ∈ t₂.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₁) t₁) :
    SatisfiesEquation T t₁ t₂ :=
  (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb t₁ t₂).mpr ⟨h₁, h₂⟩

/-- **Proposition `lem:limit-eta-HFB`**: Every subvariety of `W_1[η]` is finitely based. -/
theorem isHereditarilyFinitelyBased_varietyW1_eta :
    IsHereditarilyFinitelyBasedClass (varietyW1With etaEq) := by
  classical
  rw [isHereditarilyFinitelyBasedClass_iff]
  intro X hXvar hXW
  have hr₀ : WellQuasiOrdered etaRel :=
    (Finite.wellQuasiOrdered (· = · : EtaState → EtaState → Prop)).prod_rel
      (wellQuasiOrdered_le.prod_rel Order.wellQuasiOrdered_dominatedSubword_le)
  let r : EtaEnc → EtaEnc → Prop := fun c₁ c₂ ↦ etaRel c₁.1 c₂.1
  have hr : WellQuasiOrdered r := hr₀.onFun Subtype.val fun _ _ h ↦ h
  refine isFinitelyBasedClass_of_wqo_absorb (finite_w1Basis.insert etaEq)
    (by simp [varietyW1With_def]) hXvar hXW hr etaToEq ?_ etaToEq_mono
  intro eq0 heqK
  obtain ⟨i₀, _⟩ := varFinset_nonempty eq0.2.1
  let S : Finset EtaEnc :=
    (eq0.2.1.wordSupport.biUnion fun w ↦ etaAbsorbSet i₀ w eq0.2.2) ∪
      (eq0.2.2.wordSupport.biUnion fun w ↦ etaAbsorbSet i₀ w eq0.2.1)
  refine ⟨S, ?_, ?_⟩
  · intro c hc A hAX
    obtain ⟨inst, hstr, hw1, heta⟩ := bundled_varietyW1With_laws A (hXW hAX)
    have hAeq := heqK A hAX
    rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq ⊢
    have hab := @eta_sat_wordSupport_absorb_of A inst _ _ eq0.2.1 eq0.2.2 hAeq
    simp only [S, Finset.mem_union, Finset.mem_biUnion] at hc
    rcases hc with ⟨w, hw, hcw⟩ | ⟨w, hw, hcw⟩
    · exact @etaAbsorbSet_valid _ i₀ w eq0.2.2 A inst hw1 heta (hab.1 w hw) c hcw
    · exact @etaAbsorbSet_valid _ i₀ w eq0.2.1 A inst hw1 heta (hab.2 w hw) c hcw
  · intro A hA hSA
    obtain ⟨instA, hstrA, hw1A, hetaA⟩ := bundled_varietyW1With_laws A hA
    have hSA' : ∀ c ∈ S,
        @SatisfiesEquation _ A (@toStructure A instA) _ (etaToEq c).2.1 (etaToEq c).2.2 :=
      fun c hc ↦ (satisfiesEquation_iff_of_toStructure_eq hstrA _ _).mp (hSA c hc)
    rw [satisfiesEquation_iff_of_toStructure_eq hstrA]
    exact @eta_sat_of_wordSupport_absorb A instA _ _ eq0.2.1 eq0.2.2
      (fun w hw ↦ @etaAbsorbSet_suff _ i₀ w eq0.2.2 A instA hw1A hetaA fun c hc ↦
        hSA' c (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw, hc⟩)))
      (fun w hw ↦ @etaAbsorbSet_suff _ i₀ w eq0.2.1 A instA hw1A hetaA fun c hc ↦
        hSA' c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hc⟩)))

end EtaReduction

end Papers.arxiv_2610_23478
