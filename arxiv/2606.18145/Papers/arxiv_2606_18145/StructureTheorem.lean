module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_18145.StructurePatching
public import CslibFrontier.Probability.PMF.Uniform

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Structure Theorem (`thm:structure`)

This file completes the proof of Theorem `thm:structure` (`main.tex:329-475`): Step 2 (rerouting
maximal segments from level `1` to `i₀`), the exact shift-expectation bounds (`eq:patchingcost`,
`eq:reroutingcost`), and Markov's inequality over uniform coarse shifts `(a, b)`.

## Main results

* `structure_rerouting_step`: Step 2 (`main.tex:434`), turning `e₁` into an `r`-light error `e₂`.
* `sum_totalPatchCost_le`, `sum_totalRerouteCost_le`: Equations `eq:patchingcost` and
  `eq:reroutingcost` (`main.tex:453, 466`).
* `structure_theorem`: Theorem `thm:structure` (`main.tex:329-335`).
-/

public section

namespace Papers.arxiv_2606_18145

open Cslib.Probability.PMF

theorem structure_rerouting_step (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) {e₀ e₁ : PauliError P.L P.q} {g' β' τ : ℕ} (hβ' : 1 ≤ β')
    (hr : β' * (τ + 4 * P.q) + 4 * P.q ≤ P.r)
    (hsyn1 : C.syndrome e₁ = C.syndrome e₀)
    (hstep1_int : ∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i),
      (errorSupport e₁ ∩
        siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)).card ≤ τ)
    (hstep1_line : ∀ (ℓ : GridLine P.toGridSpec),
      let k := lineLevel sh.a sh.b ℓ
      (∑ T ∈ Finset.univ.filter (fun T : Segment P.toGridSpec k ↦ segGridLine sh T = ℓ),
        ((errorSupport e₁ ∩ siteQubits P.q (segInterior sh T)) \ P.segPortals sh T).card) ≤
        lineCrossings sh.c sh.d ℓ e₀)
    (hreroute : HasReroutingProperty P C sh (C.syndrome e₀) g' β') :
    ∃ e₂ : PauliError P.L P.q,
      C.syndrome e₂ = C.syndrome e₀ ∧
      P.IsRLight sh e₂ ∧
      (errorWeight e₂ : ℝ) ≤ (errorWeight e₁ : ℝ) +
        totalRerouteCost P sh.c sh.d e₀ g' sh.a sh.b := by
  -- Process maximal segments level by level for `k = 1, ..., m` (`0 ≤ m ≤ P.i₀`).
  have hlevel : ∀ m ≤ P.i₀,
      ∃ e : PauliError P.L P.q,
        C.syndrome e = C.syndrome e₀ ∧
        (errorWeight e : ℝ) ≤ (errorWeight e₁ : ℝ) +
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ ≤ m),
            ((g' * P.L : ℝ) / ((2 ^ (lineLevel sh.a sh.b ℓ) : ℝ) * (P.portalBound : ℝ))) *
              (lineCrossings sh.c sh.d ℓ e₀ : ℝ) ∧
        -- (A) Every segment `T` on a line `ℓ` with `lineLevel ℓ ≤ m` has:
        --   (A1) `errorSupport e ∩ segSites sh T ⊆ P.segPortals sh T`,
        --   (A2) `|errorSupport e ∩ (segInterior sh T \ segEndPortalSites sh T)| ≤ β' * (τ + 4*q)`.
        (∀ (i : ℕ), 1 ≤ i → i ≤ P.i₀ → ∀ (T : Segment P.toGridSpec i),
          lineLevel sh.a sh.b (segGridLine sh T) ≤ m →
          errorSupport e ∩ siteQubits P.q (segSites sh T) ⊆ P.segPortals sh T ∧
          (errorSupport e ∩
            siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)).card ≤
              β' * (τ + 4 * P.q)) ∧
        -- (B) Every maximal segment `T` of level `k > m` (`lineLevel = k`) still matches `e₁`
        -- outside `segEndPortalSites sh T`!
        (∀ (k : ℕ), m < k → k ≤ P.i₀ → ∀ (T : Segment P.toGridSpec k),
          lineLevel sh.a sh.b (segGridLine sh T) = k →
          errorSupport e ∩ siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) =
            errorSupport e₁ ∩ siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)) := by
    intro m hm
    induction m with
    | zero =>
      have hfilt0 : (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦
          lineLevel sh.a sh.b ℓ ≤ 0) = ∅ := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        have := (lineLevel_mem_Icc sh.a sh.b ℓ).1; omega
      refine ⟨e₁, hsyn1, by rw [hfilt0, Finset.sum_empty, add_zero], ?_, ?_⟩
      · intro i _ _ T hle
        have := (lineLevel_mem_Icc sh.a sh.b (segGridLine sh T)).1; omega
      · intro k _ _ T _; rfl
    | succ m ih =>
      obtain ⟨eCur, hsynCur, hwtCur, hA, hB⟩ := ih (by omega)
      let kCur := m + 1
      have hk1 : 1 ≤ kCur := Nat.succ_pos m
      have hk2 : kCur ≤ P.i₀ := hm
      let MaxS : Finset (Segment P.toGridSpec kCur) :=
        Finset.univ.filter fun T ↦ lineLevel sh.a sh.b (segGridLine sh T) = kCur
      have hinner : ∀ (S : Finset (Segment P.toGridSpec kCur)), S ⊆ MaxS →
          ∃ e : PauliError P.L P.q,
            C.syndrome e = C.syndrome e₀ ∧
            (errorWeight e : ℝ) ≤ (errorWeight eCur : ℝ) +
              ∑ T ∈ S,
                ((g' * P.L : ℝ) / ((2 ^ kCur : ℝ) * (P.portalBound : ℝ))) *
                  (((errorSupport e₁ ∩ siteQubits P.q (segInterior sh T)) \
                    P.segPortals sh T).card : ℝ) ∧
            (∀ q : Qubit P.L P.q,
              (∀ T ∈ S, q ∉ siteQubits P.q (segBuffer sh T)) →
              (q ∈ errorSupport e ↔ q ∈ errorSupport eCur)) ∧
            (∀ T ∈ S,
              errorSupport e ∩ siteQubits P.q (segSites sh T) ⊆ P.segPortals sh T ∧
              (errorSupport e ∩ siteQubits P.q (segInterior sh T)).card ≤ β' * (τ + 4 * P.q)) ∧
            (∀ T ∈ MaxS, T ∉ S →
              errorSupport e ∩ siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) =
                errorSupport eCur ∩
                  siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)) := by
        intro S hSM
        classical
        induction S using Finset.induction_on with
        | empty =>
          refine ⟨eCur, hsynCur, by simp, fun _ _ ↦ Iff.rfl,
            fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ _ ↦ rfl⟩
        | @insert T₀ S hT₀NotS ihS =>
          obtain ⟨eS, hsynS, hwtS, houtS, hdoneS, hremS⟩ :=
            ihS (Finset.Subset.trans (Finset.subset_insert T₀ S) hSM)
          have hT₀Max : T₀ ∈ MaxS := hSM (Finset.mem_insert_self _ _)
          have hT₀_lvl : lineLevel sh.a sh.b (segGridLine sh T₀) = kCur :=
            (Finset.mem_filter.mp hT₀Max).2
          let A0 := siteQubits P.q (segInterior sh T₀)
          obtain ⟨e', hbuf', hsyn', hP', hcardP', hwt'⟩ := hreroute kCur hk1 hk2 T₀ eS hsynS
          obtain ⟨hsynNew, hsuppNew, hwtNew, houtNew, hinNew⟩ := replace_error_props C hsyn'
          let eNew := eS + restrictError A0 eS + e'
          have hA0_sub_buf : A0 ⊆ siteQubits P.q (segBuffer sh T₀) := fun ⟨v, b⟩ hv ↦
            (mem_siteQubits (q := P.q)).mpr
              (segInterior_subset_segBuffer sh T₀ ((mem_siteQubits (q := P.q)).mp hv))
          have hT0_eq_e1 : errorSupport eS ∩ siteQubits P.q
              (segInterior sh T₀ \ segEndPortalSites sh T₀) =
              errorSupport e₁ ∩ siteQubits P.q
                (segInterior sh T₀ \ segEndPortalSites sh T₀) := by
            rw [hremS T₀ hT₀Max hT₀NotS, hB kCur (by omega) hk2 T₀ hT₀_lvl]
          -- Non-portal qubits on `T₀^\circ` match `e₁`!
          have hnonP_eq : (errorSupport (restrictError A0 eS) \ P.segPortals sh T₀) =
              (errorSupport e₁ ∩ A0) \ P.segPortals sh T₀ := by
            rw [errorSupport_restrictError]
            ext ⟨v, b⟩
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            refine and_congr_left fun hnotP ↦ and_congr_left fun hvInt ↦ ?_
            have hnotEnd : v ∉ segEndPortalSites sh T₀ := fun hEnd ↦
              hnotP ((PortalSpec.mem_segPortals P sh T₀).mpr
                (P.segInteriorPortalSites_subset_segPortalSites sh T₀
                  (P.segEndPortalSites_subset_interiorPortals sh T₀ hEnd)))
            have hvQ : (v, b) ∈ siteQubits P.q (segInterior sh T₀ \ segEndPortalSites sh T₀) :=
              (mem_siteQubits (q := P.q)).mpr
                (Finset.mem_sdiff.mpr ⟨(mem_siteQubits (q := P.q)).mp hvInt, hnotEnd⟩)
            have h := Finset.ext_iff.mp hT0_eq_e1 (v, b)
            simpa [hvQ] using h
          -- Total weight of `eS` on `T₀^\circ` is `≤ τ + 4 * q`!
          have htot_A0 : (errorSupport eS ∩ A0).card ≤ τ + 4 * P.q := by
            have hsub : errorSupport eS ∩ A0 ⊆
                (errorSupport eS ∩ siteQubits P.q (segInterior sh T₀ \ segEndPortalSites sh T₀)) ∪
                siteQubits P.q (segEndPortalSites sh T₀) := by
              intro ⟨v, b⟩ hv
              rw [Finset.mem_inter] at hv
              by_cases hEnd : v ∈ segEndPortalSites sh T₀
              · exact Finset.mem_union_right _ ((mem_siteQubits (q := P.q)).mpr hEnd)
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                  ⟨hv.1, (mem_siteQubits (q := P.q)).mpr
                    (Finset.mem_sdiff.mpr ⟨(mem_siteQubits (q := P.q)).mp hv.2, hEnd⟩)⟩)
            calc (errorSupport eS ∩ A0).card
                ≤ (errorSupport eS ∩
                    siteQubits P.q (segInterior sh T₀ \ segEndPortalSites sh T₀)).card +
                  (siteQubits P.q (segEndPortalSites sh T₀)).card :=
                  (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              _ ≤ τ + 4 * P.q := by
                  rw [hT0_eq_e1, card_siteQubits]
                  exact Nat.add_le_add (hstep1_int kCur hk1 hk2 T₀)
                    (Nat.mul_le_mul_right P.q (card_segEndPortalSites_le sh T₀))
          have hwt_inc : (errorWeight eNew : ℝ) ≤ (errorWeight eS : ℝ) +
              ((g' * P.L : ℝ) / ((2 ^ kCur : ℝ) * (P.portalBound : ℝ))) *
                (((errorSupport e₁ ∩ A0) \ P.segPortals sh T₀).card : ℝ) := by
            rw [← hnonP_eq]
            have hwtA : errorWeight (restrictError A0 eS) = (errorSupport eS ∩ A0).card := by
              rw [← card_errorSupport, errorSupport_restrictError]
            have hwtNewR : (errorWeight eNew : ℝ) + (errorWeight (restrictError A0 eS) : ℝ) ≤
                (errorWeight eS : ℝ) + (errorWeight e' : ℝ) := by
              rw [hwtA]; exact_mod_cast hwtNew
            linarith
          refine ⟨eNew, hsynNew.trans hsynS, ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_insert hT₀NotS]
            linarith
          · intro q hqOut
            have hqNotT0 : q ∉ siteQubits P.q (segBuffer sh T₀) :=
              hqOut T₀ (Finset.mem_insert_self _ _)
            have heq := houtNew {q}
              (Finset.disjoint_singleton_left.mpr fun h ↦ hqNotT0 (hA0_sub_buf h))
              (Finset.disjoint_singleton_left.mpr fun h ↦ hqNotT0 (hbuf' h))
            have hiff1 : q ∈ errorSupport eNew ↔ q ∈ errorSupport eS := by
              simpa [eNew, A0, Finset.mem_inter] using Finset.ext_iff.mp heq q
            exact hiff1.trans (houtS q fun T hT ↦ hqOut T (Finset.mem_insert_of_mem hT))
          · intro T hT
            rw [Finset.mem_insert] at hT
            rcases hT with hEq | hTS
            · rw [hEq]
              constructor
              · intro ⟨v, b⟩ hv
                rw [Finset.mem_inter] at hv
                have hvSite := (mem_siteQubits (q := P.q)).mp hv.2
                by_cases hvInt : v ∈ segInterior sh T₀
                · have hvA0 : (v, b) ∈ A0 := (mem_siteQubits (q := P.q)).mpr hvInt
                  have hvIn : (v, b) ∈ errorSupport eNew ∩ A0 := Finset.mem_inter.mpr ⟨hv.1, hvA0⟩
                  rw [hinNew A0 Finset.Subset.rfl] at hvIn
                  exact hP' (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvIn).1, hv.2⟩)
                · obtain ⟨t, ht, rfl⟩ := (mem_segSites sh T₀).mp hvSite
                  have ht_end : t = 0 ∨ t = P.sideLen kCur := by
                    by_contra h; push Not at h
                    exact hvInt ((mem_segInterior sh T₀).mpr ⟨t, by omega, by omega, rfl⟩)
                  exact (PortalSpec.mem_segPortals P sh T₀).mpr
                    ((P.mem_segPortalSites sh T₀).mpr
                      ⟨t, ht, ⟨ht, by rcases ht_end with rfl | rfl <;> omega⟩, rfl⟩)
              · rw [hinNew A0 Finset.Subset.rfl]
                have hA0_sub_S : A0 ⊆ siteQubits P.q (segSites sh T₀) := fun ⟨v, b⟩ hv ↦
                  (mem_siteQubits (q := P.q)).mpr
                    (segInterior_subset_segSites sh T₀ ((mem_siteQubits (q := P.q)).mp hv))
                have hsplit : (errorSupport (restrictError A0 eS) \ P.segPortals sh T₀).card +
                    (errorSupport (restrictError A0 eS) ∩ P.segPortals sh T₀).card =
                    (errorSupport eS ∩ A0).card := by
                  rw [Finset.card_sdiff_add_card_inter, errorSupport_restrictError]
                calc (errorSupport e' ∩ A0).card
                    ≤ (errorSupport e' ∩ siteQubits P.q (segSites sh T₀)).card :=
                      Finset.card_le_card (Finset.inter_subset_inter_left hA0_sub_S)
                  _ ≤ β' * (errorSupport (restrictError A0 eS) \ P.segPortals sh T₀).card +
                        (errorSupport (restrictError A0 eS) ∩ P.segPortals sh T₀).card := hcardP'
                  _ ≤ β' * ((errorSupport (restrictError A0 eS) \ P.segPortals sh T₀).card +
                        (errorSupport (restrictError A0 eS) ∩ P.segPortals sh T₀).card) := by
                      have : (errorSupport (restrictError A0 eS) ∩ P.segPortals sh T₀).card ≤
                          β' * (errorSupport (restrictError A0 eS) ∩ P.segPortals sh T₀).card :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      linarith
                  _ = β' * (errorSupport eS ∩ A0).card := by rw [hsplit]
                  _ ≤ β' * (τ + 4 * P.q) := Nat.mul_le_mul_left β' htot_A0
            · have hne : T₀ ≠ T := fun h ↦ hT₀NotS (h ▸ hTS)
              have hdisjB := segBuffer_disjoint_segInterior_sameLevel sh hk1 hk2 hne
              have hdisjQ : Disjoint (siteQubits P.q (segInterior sh T))
                  (siteQubits P.q (segBuffer sh T₀)) := by
                rw [Finset.disjoint_left]
                intro ⟨v, b⟩ h1 h2
                exact Finset.disjoint_left.mp hdisjB
                  ((mem_siteQubits (q := P.q)).mp h2) ((mem_siteQubits (q := P.q)).mp h1)
              constructor
              · intro ⟨v, b⟩ hv
                rw [Finset.mem_inter] at hv
                by_cases hvInt : v ∈ segInterior sh T
                · have hv' : (v, b) ∈ errorSupport eNew ∩ siteQubits P.q (segInterior sh T) :=
                    Finset.mem_inter.mpr ⟨hv.1, (mem_siteQubits (q := P.q)).mpr hvInt⟩
                  rw [houtNew _ (hdisjQ.mono_right hA0_sub_buf) (hdisjQ.mono_right hbuf')] at hv'
                  exact (hdoneS T hTS).1 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv').1, hv.2⟩)
                · obtain ⟨t, ht, rfl⟩ :=
                    (mem_segSites sh T).mp ((mem_siteQubits (q := P.q)).mp hv.2)
                  have ht_end : t = 0 ∨ t = P.sideLen kCur := by
                    by_contra h; push Not at h
                    exact hvInt ((mem_segInterior sh T).mpr ⟨t, by omega, by omega, rfl⟩)
                  exact (PortalSpec.mem_segPortals P sh T).mpr
                    ((P.mem_segPortalSites sh T).mpr
                      ⟨t, ht, ⟨ht, by rcases ht_end with rfl | rfl <;> omega⟩, rfl⟩)
              · rw [houtNew _ (hdisjQ.mono_right hA0_sub_buf) (hdisjQ.mono_right hbuf')]
                exact (hdoneS T hTS).2
          · intro T hTMax hTNot
            have hne : T₀ ≠ T := fun h ↦ hTNot (h ▸ Finset.mem_insert_self _ _)
            have hTNotS : T ∉ S := fun h ↦ hTNot (Finset.mem_insert_of_mem h)
            have hdisjB := segBuffer_disjoint_segInterior_sameLevel sh hk1 hk2 hne
            have hdisjQ : Disjoint (siteQubits P.q (segInterior sh T \ segEndPortalSites sh T))
                (siteQubits P.q (segBuffer sh T₀)) := by
              rw [Finset.disjoint_left]
              intro ⟨v, b⟩ h1 h2
              exact Finset.disjoint_left.mp hdisjB ((mem_siteQubits (q := P.q)).mp h2)
                (Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp h1)).1
            rw [houtNew _ (hdisjQ.mono_right hA0_sub_buf) (hdisjQ.mono_right hbuf')]
            exact hremS T hTMax hTNotS
      obtain ⟨eNext, hsynNext, hwtNext, houtNext, hdoneNext, _⟩ := hinner MaxS Finset.Subset.rfl
      -- Bound the level-`kCur` sum over `MaxS` by grouping by `segGridLine sh T = ℓ`.
      have hcost_kCur :
          (∑ T ∈ MaxS,
            ((g' * P.L : ℝ) / ((2 ^ kCur : ℝ) * (P.portalBound : ℝ))) *
              (((errorSupport e₁ ∩ siteQubits P.q (segInterior sh T)) \
                P.segPortals sh T).card : ℝ)) ≤
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ = kCur),
            ((g' * P.L : ℝ) / ((2 ^ (lineLevel sh.a sh.b ℓ) : ℝ) * (P.portalBound : ℝ))) *
              (lineCrossings sh.c sh.d ℓ e₀ : ℝ) := by
        have hpart : MaxS = (Finset.univ.filter
            (fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ = kCur)).biUnion
            (fun ℓ ↦ Finset.univ.filter fun T : Segment P.toGridSpec kCur ↦
              segGridLine sh T = ℓ) := by
          ext T
          simp only [MaxS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro h; exact ⟨segGridLine sh T, h, rfl⟩
          · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
        have hpw : (Finset.univ.filter
            (fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ = kCur) :
              Set (GridLine P.toGridSpec)).PairwiseDisjoint
            (fun ℓ ↦ Finset.univ.filter fun T : Segment P.toGridSpec kCur ↦
              segGridLine sh T = ℓ) := by
          intro ℓ₁ _ ℓ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro T h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart, Finset.sum_biUnion hpw]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓk : lineLevel sh.a sh.b ℓ = kCur := (Finset.mem_filter.mp hℓ).2
        rw [hℓk, ← Finset.mul_sum]
        have hfrac_nn : (0 : ℝ) ≤ (g' * P.L : ℝ) / ((2 ^ kCur : ℝ) * (P.portalBound : ℝ)) := by
          positivity
        refine mul_le_mul_of_nonneg_left ?_ hfrac_nn
        have hnat := hstep1_line ℓ
        dsimp only at hnat
        rw [hℓk] at hnat
        exact_mod_cast hnat
      refine ⟨eNext, hsynNext, ?_, ?_, ?_⟩
      · have hdisjF : Disjoint
            (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ ≤ m)
            (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ = kCur) := by
          rw [Finset.disjoint_left]
          intro ℓ h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunF : (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦
              lineLevel sh.a sh.b ℓ ≤ m + 1) =
            (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ ≤ m) ∪
            (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦ lineLevel sh.a sh.b ℓ = kCur) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        rw [hunF, Finset.sum_union hdisjF]
        linarith
      · -- Invariant (A) for `lineLevel (segGridLine sh T) ≤ m + 1`!
        intro i hi1 hi2 T hT_lvl
        by_cases hlt : lineLevel sh.a sh.b (segGridLine sh T) ≤ m
        · -- `T` lies on a line of level `≤ m` (already rerouted earlier!).
          -- Every `T₀ ∈ MaxS` has `lineLevel = kCur = m + 1`, so distinct lines.
          have hneLine : ∀ T₀ ∈ MaxS, segGridLine sh T₀ ≠ segGridLine sh T := by
            intro T₀ hT₀ hEq
            have h1 := (Finset.mem_filter.mp hT₀).2
            rw [hEq] at h1; omega
          by_cases hik : i ≤ kCur
          · -- `i ≤ kCur`: `segBuffer sh T₀` is DISJOINT from `segSites sh T` for all `T₀ ∈ MaxS`!
            have heq_on : ∀ q ∈ siteQubits P.q (segSites sh T),
                q ∈ errorSupport eNext ↔ q ∈ errorSupport eCur := by
              intro ⟨v, b⟩ hv
              refine houtNext (v, b) fun T₀ hT₀ hvBuf ↦ ?_
              exact Finset.disjoint_left.mp
                (segBuffer_disjoint_lowerLevel_ne_line sh hi1 hik hk2 T T₀ (hneLine T₀ hT₀))
                ((mem_siteQubits (q := P.q)).mp hvBuf) ((mem_siteQubits (q := P.q)).mp hv)
            have hinter_eq : errorSupport eNext ∩ siteQubits P.q (segSites sh T) =
                errorSupport eCur ∩ siteQubits P.q (segSites sh T) := by
              ext q; simp only [Finset.mem_inter]
              exact and_congr_left (heq_on q)
            have hint_eq : errorSupport eNext ∩
                siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) =
                errorSupport eCur ∩
                  siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) := by
              ext ⟨v, b⟩; simp only [Finset.mem_inter]
              refine and_congr_left fun hv ↦ heq_on (v, b) ?_
              exact (mem_siteQubits (q := P.q)).mpr (segInterior_subset_segSites sh T
                (Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)).1)
            rw [hinter_eq, hint_eq]
            exact hA i hi1 hi2 T hlt
          · -- `i > kCur`: `T₀ ∈ MaxS` only touches `segInterior sh T` inside end-portals.
            have hki : kCur < i := by omega
            have hint_eq : errorSupport eNext ∩
                siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) =
                errorSupport eCur ∩
                  siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) := by
              ext ⟨v, b⟩; simp only [Finset.mem_inter]
              refine and_congr_left fun hv ↦ houtNext (v, b) fun T₀ hT₀ hvBuf ↦ ?_
              have hvS := Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)
              exact hvS.2 (lowerLevel_buffer_inter_segInterior_subset sh hk1 hki hi2 T T₀
                (hneLine T₀ hT₀)
                (Finset.mem_inter.mpr ⟨(mem_siteQubits (q := P.q)).mp hvBuf, hvS.1⟩))
            refine ⟨?_, by rw [hint_eq]; exact (hA i hi1 hi2 T hlt).2⟩
            intro ⟨v, b⟩ hv
            rw [Finset.mem_inter] at hv
            by_cases hvInt : v ∈ segInterior sh T
            · by_cases hvEnd : v ∈ segEndPortalSites sh T
              · exact (PortalSpec.mem_segPortals P sh T).mpr
                  (P.segInteriorPortalSites_subset_segPortalSites sh T
                    (P.segEndPortalSites_subset_interiorPortals sh T hvEnd))
              · have hvQ : (v, b) ∈ errorSupport eNext ∩
                    siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) :=
                  Finset.mem_inter.mpr ⟨hv.1, (mem_siteQubits (q := P.q)).mpr
                    (Finset.mem_sdiff.mpr ⟨hvInt, hvEnd⟩)⟩
                rw [hint_eq] at hvQ
                exact (hA i hi1 hi2 T hlt).1
                  (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvQ).1, hv.2⟩)
            · obtain ⟨t, ht, rfl⟩ :=
                    (mem_segSites sh T).mp ((mem_siteQubits (q := P.q)).mp hv.2)
              have ht_end : t = 0 ∨ t = P.sideLen i := by
                by_contra h; push Not at h
                exact hvInt ((mem_segInterior sh T).mpr ⟨t, by omega, by omega, rfl⟩)
              exact (PortalSpec.mem_segPortals P sh T).mpr
                ((P.mem_segPortalSites sh T).mpr
                  ⟨t, ht, ⟨ht, by rcases ht_end with rfl | rfl <;> omega⟩, rfl⟩)
        · -- `lineLevel (segGridLine sh T) = kCur` (`i ≥ kCur`): `T` is a subsegment of a unique
          -- maximal segment `TMax ∈ MaxS` on the SAME line!
          have hTeq : lineLevel sh.a sh.b (segGridLine sh T) = kCur := by omega
          have hki : kCur ≤ i := by
            have := lineLevel_segGridLine_le sh hi1 hi2 T; omega
          -- Construct the unique containing level-`kCur` segment `TMax ∈ MaxS`!
          have hpow_div : 2 ^ (i - kCur) ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
          have hlp_div : 2 ^ (i - kCur) ∣ T.linePos.val := by
            -- `lineLevel (segGridLine sh T) = kCur` means `2^(i₀ - kCur) ∣ lineOffset idx s_par`
            -- while `segGridLine sh T` has `lineOffset = T.linePos * 2^(i₀ - i)`.
            have hdiv := (lineLevel_le_iff sh.a sh.b (segGridLine sh T) hk1 hk2).mp (le_of_eq hTeq)
            have hlo_eq : ∀ (s : Fin (2 ^ P.i₀)),
                lineOffset ⟨(s.val + T.linePos.val * 2 ^ (P.i₀ - i)) % 2 ^ P.i₀,
                  Nat.mod_lt _ (Nat.two_pow_pos P.i₀)⟩ s =
                T.linePos.val * 2 ^ (P.i₀ - i) := by
              intro s
              rw [lineOffset_eq_mod]
              have hlt : T.linePos.val * 2 ^ (P.i₀ - i) < 2 ^ P.i₀ := by
                have hpow : 2 ^ i * 2 ^ (P.i₀ - i) = 2 ^ P.i₀ := by
                  rw [← pow_add, Nat.add_sub_of_le hi2]
                rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right T.linePos.isLt (Nat.two_pow_pos _)
              have hZ : ((((s.val + T.linePos.val * 2 ^ (P.i₀ - i)) % 2 ^ P.i₀ + 2 ^ P.i₀ - s.val :
                    ℕ) : ZMod (2 ^ P.i₀))) =
                  ((T.linePos.val * 2 ^ (P.i₀ - i) : ℕ) : ZMod (2 ^ P.i₀)) := by
                have hs := s.isLt
                have hge : s.val ≤
                    (s.val + T.linePos.val * 2 ^ (P.i₀ - i)) % 2 ^ P.i₀ + 2 ^ P.i₀ := by
                  omega
                rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add]
                simp
              have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
              rwa [Nat.mod_eq_of_lt hlt] at hmod
            have hmul_dvd : 2 ^ (P.i₀ - kCur) ∣ T.linePos.val * 2 ^ (P.i₀ - i) := by
              cases ho : T.orient
              · rw [segGridLine_of_horiz sh ho] at hdiv; dsimp only at hdiv
                rwa [hlo_eq sh.b] at hdiv
              · rw [segGridLine_of_vert sh ho] at hdiv; dsimp only at hdiv
                rwa [hlo_eq sh.a] at hdiv
            have hpow_split : 2 ^ (P.i₀ - kCur) = 2 ^ (i - kCur) * 2 ^ (P.i₀ - i) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow_split] at hmul_dvd
            exact (Nat.mul_dvd_mul_iff_right (Nat.two_pow_pos _)).mp hmul_dvd
          let TMax : Segment P.toGridSpec kCur :=
            ⟨T.orient,
             ⟨T.linePos.val / 2 ^ (i - kCur), by
               rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_of_le hki]
               exact T.linePos.isLt⟩,
             ⟨T.segPos.val / 2 ^ (i - kCur), by
               rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_of_le hki]
               exact T.segPos.isLt⟩⟩
          have hTMax_gl : segGridLine sh TMax = segGridLine sh T := by
            have hmul_lp : (T.linePos.val / 2 ^ (i - kCur)) * 2 ^ (P.i₀ - kCur) =
                T.linePos.val * 2 ^ (P.i₀ - i) := by
              have hpow_split : 2 ^ (P.i₀ - kCur) = 2 ^ (i - kCur) * 2 ^ (P.i₀ - i) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_split, ← mul_assoc, Nat.div_mul_cancel hlp_div]
            cases ho : T.orient
            · rw [segGridLine_of_horiz sh (show TMax.orient = .horiz from ho),
                segGridLine_of_horiz sh ho]; simp [TMax, hmul_lp]
            · rw [segGridLine_of_vert sh (show TMax.orient = .vert from ho),
                segGridLine_of_vert sh ho]; simp [TMax, hmul_lp]
          have hTMax_mem : TMax ∈ MaxS :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hTMax_gl, hTeq]⟩
          have hsub_sites : segSites sh T ⊆ segSites sh TMax := by
            intro v hv
            obtain ⟨t, ht, rfl⟩ := (mem_segSites sh T).mp hv
            have hpow_s : P.sideLen kCur = 2 ^ (i - kCur) * P.sideLen i := by
              rw [P.toGridSpec.sideLen_eq, P.toGridSpec.sideLen_eq]
              have : P.i₀ - kCur = (i - kCur) + (P.i₀ - i) := by omega
              rw [this, pow_add]; ring
            have hrem_lt : T.segPos.val % 2 ^ (i - kCur) < 2 ^ (i - kCur) :=
              Nat.mod_lt _ (Nat.two_pow_pos _)
            have ht'_le : (T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t ≤ P.sideLen kCur := by
              rw [hpow_s]
              have h1 : (T.segPos.val % 2 ^ (i - kCur) + 1) * P.sideLen i ≤
                  2 ^ (i - kCur) * P.sideLen i := Nat.mul_le_mul_right _ hrem_lt
              have h2 : (T.segPos.val % 2 ^ (i - kCur) + 1) * P.sideLen i =
                  (T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + P.sideLen i := by ring
              omega
            refine (mem_segSites sh TMax).mpr
              ⟨(T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t, ht'_le, ?_⟩
            have hlp_eq : TMax.linePos.val * P.sideLen kCur = T.linePos.val * P.sideLen i := by
              dsimp only [TMax]; rw [hpow_s, ← mul_assoc, Nat.div_mul_cancel hlp_div]
            have hsp_eq : TMax.segPos.val * P.sideLen kCur +
                ((T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t) =
                T.segPos.val * P.sideLen i + t := by
              dsimp only [TMax]; rw [hpow_s]
              have hdm := Nat.div_add_mod T.segPos.val (2 ^ (i - kCur))
              calc (T.segPos.val / 2 ^ (i - kCur)) * (2 ^ (i - kCur) * P.sideLen i) +
                    ((T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t)
                  = (2 ^ (i - kCur) * (T.segPos.val / 2 ^ (i - kCur)) +
                      T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t := by ring
                _ = T.segPos.val * P.sideLen i + t := by rw [hdm]
            have hTMax_o : TMax.orient = T.orient := rfl
            cases ho : T.orient
            · rw [segPoint_of_horiz sh (hTMax_o.trans ho), segPoint_of_horiz sh ho]
              refine Prod.ext (by dsimp only; congr 1; omega) (by dsimp only; congr 1; omega)
            · rw [segPoint_of_vert sh (hTMax_o.trans ho), segPoint_of_vert sh ho]
              refine Prod.ext (by dsimp only; congr 1; omega) (by dsimp only; congr 1; omega)
          have hsub_int : segInterior sh T ⊆ segInterior sh TMax := by
            intro v hv
            obtain ⟨t, ht1, ht2, rfl⟩ := (mem_segInterior sh T).mp hv
            have hpow_s : P.sideLen kCur = 2 ^ (i - kCur) * P.sideLen i := by
              rw [P.toGridSpec.sideLen_eq, P.toGridSpec.sideLen_eq]
              have : P.i₀ - kCur = (i - kCur) + (P.i₀ - i) := by omega
              rw [this, pow_add]; ring
            have hrem_lt : T.segPos.val % 2 ^ (i - kCur) < 2 ^ (i - kCur) :=
              Nat.mod_lt _ (Nat.two_pow_pos _)
            have ht'_lt : (T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t < P.sideLen kCur := by
              rw [hpow_s]
              have h1 : (T.segPos.val % 2 ^ (i - kCur) + 1) * P.sideLen i ≤
                  2 ^ (i - kCur) * P.sideLen i := Nat.mul_le_mul_right _ hrem_lt
              have h2 : (T.segPos.val % 2 ^ (i - kCur) + 1) * P.sideLen i =
                  (T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + P.sideLen i := by ring
              omega
            refine (mem_segInterior sh TMax).mpr
              ⟨(T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t, by omega, ht'_lt, ?_⟩
            have hlp_eq : TMax.linePos.val * P.sideLen kCur = T.linePos.val * P.sideLen i := by
              dsimp only [TMax]; rw [hpow_s, ← mul_assoc, Nat.div_mul_cancel hlp_div]
            have hsp_eq : TMax.segPos.val * P.sideLen kCur +
                ((T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t) =
                T.segPos.val * P.sideLen i + t := by
              dsimp only [TMax]; rw [hpow_s]
              have hdm := Nat.div_add_mod T.segPos.val (2 ^ (i - kCur))
              calc (T.segPos.val / 2 ^ (i - kCur)) * (2 ^ (i - kCur) * P.sideLen i) +
                    ((T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t)
                  = (2 ^ (i - kCur) * (T.segPos.val / 2 ^ (i - kCur)) +
                      T.segPos.val % 2 ^ (i - kCur)) * P.sideLen i + t := by ring
                _ = T.segPos.val * P.sideLen i + t := by rw [hdm]
            have hTMax_o : TMax.orient = T.orient := rfl
            cases ho : T.orient
            · rw [segPoint_of_horiz sh (hTMax_o.trans ho), segPoint_of_horiz sh ho]
              refine Prod.ext (by dsimp only; congr 1; omega) (by dsimp only; congr 1; omega)
            · rw [segPoint_of_vert sh (hTMax_o.trans ho), segPoint_of_vert sh ho]
              refine Prod.ext (by dsimp only; congr 1; omega) (by dsimp only; congr 1; omega)
          have hdoneMax := hdoneNext TMax hTMax_mem
          refine ⟨?_, ?_⟩
          · intro ⟨v, b⟩ hv
            rw [Finset.mem_inter] at hv
            have hvTMax : (v, b) ∈ errorSupport eNext ∩ siteQubits P.q (segSites sh TMax) :=
              Finset.mem_inter.mpr ⟨hv.1, (mem_siteQubits (q := P.q)).mpr
                (hsub_sites ((mem_siteQubits (q := P.q)).mp hv.2))⟩
            have hvPMax := hdoneMax.1 hvTMax
            exact (PortalSpec.mem_segPortals P sh T).mpr
              (segPortalSites_nested_of_subsegment P sh hk1 hki hi2 TMax T hsub_sites rfl
                (Finset.mem_inter.mpr
                  ⟨(PortalSpec.mem_segPortals P sh TMax).mp hvPMax,
                   (mem_siteQubits (q := P.q)).mp hv.2⟩))
          · refine (Finset.card_le_card (Finset.inter_subset_inter_left fun ⟨v, b⟩ hv ↦
              (mem_siteQubits (q := P.q)).mpr
                (hsub_int (Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)).1))).trans
              hdoneMax.2
      · -- Invariant (B) for `k > m + 1` (`lineLevel = k`)
        intro k hk_gt hk_le T hT_lvl
        have hneLine : ∀ T₀ ∈ MaxS, segGridLine sh T₀ ≠ segGridLine sh T := by
          intro T₀ hT₀ hEq
          have h1 := (Finset.mem_filter.mp hT₀).2
          rw [hEq, hT_lvl] at h1; omega
        have heq : errorSupport eNext ∩
            siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) =
            errorSupport eCur ∩
              siteQubits P.q (segInterior sh T \ segEndPortalSites sh T) := by
          ext ⟨v, b⟩; simp only [Finset.mem_inter]
          refine and_congr_left fun hv ↦ houtNext (v, b) fun T₀ hT₀ hvBuf ↦ ?_
          have hvS := Finset.mem_sdiff.mp ((mem_siteQubits (q := P.q)).mp hv)
          exact hvS.2 (lowerLevel_buffer_inter_segInterior_subset sh hk1 (by omega) hk_le T T₀
            (hneLine T₀ hT₀)
            (Finset.mem_inter.mpr ⟨(mem_siteQubits (q := P.q)).mp hvBuf, hvS.1⟩))
        rw [heq]
        exact hB k (by omega) hk_le T hT_lvl
  obtain ⟨e₂, hsyn2, hwt2, hA2, _⟩ := hlevel P.i₀ le_rfl
  refine ⟨e₂, hsyn2, ?_, ?_⟩
  · intro i hi1 hi2 T
    have hT_lvl : lineLevel sh.a sh.b (segGridLine sh T) ≤ P.i₀ :=
      (lineLevel_mem_Icc sh.a sh.b _).2
    obtain ⟨hP, hInt⟩ := hA2 i hi1 hi2 T hT_lvl
    refine ⟨hP, ?_⟩
    have hsub : errorSupport e₂ ∩ siteQubits P.q (segInterior sh T) ⊆
        (errorSupport e₂ ∩ siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)) ∪
        siteQubits P.q (segEndPortalSites sh T) := by
      intro ⟨v, b⟩ hv
      rw [Finset.mem_inter] at hv
      by_cases hEnd : v ∈ segEndPortalSites sh T
      · exact Finset.mem_union_right _ ((mem_siteQubits (q := P.q)).mpr hEnd)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hv.1, (mem_siteQubits (q := P.q)).mpr
            (Finset.mem_sdiff.mpr ⟨(mem_siteQubits (q := P.q)).mp hv.2, hEnd⟩)⟩)
    calc (errorSupport e₂ ∩ siteQubits P.q (segInterior sh T)).card
        ≤ (errorSupport e₂ ∩
            siteQubits P.q (segInterior sh T \ segEndPortalSites sh T)).card +
          (siteQubits P.q (segEndPortalSites sh T)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ β' * (τ + 4 * P.q) + 4 * P.q := by
          rw [card_siteQubits]
          exact Nat.add_le_add hInt (Nat.mul_le_mul_right P.q (card_segEndPortalSites_le sh T))
      _ ≤ P.r := hr
  · have hfilt : (Finset.univ.filter fun ℓ : GridLine P.toGridSpec ↦
        lineLevel sh.a sh.b ℓ ≤ P.i₀) = Finset.univ := by
      ext ℓ; simp [(lineLevel_mem_Icc sh.a sh.b ℓ).2]
    rw [hfilt] at hwt2
    exact hwt2

/-! ### 4. Expectation Bounds (`eq:patchingcost`, `eq:reroutingcost`) and Theorem `thm:structure` -/

/-- **Expected Patching Cost in terms of line crossings**:
`(τ - β) * ∑_{a, b} totalPatchCost(a, b) ≤ (2^i₀)^2 * (s₀ * g) * ∑_ℓ t(ℓ, e₀)`. -/
theorem sum_totalPatchCost_le_crossings (P : PortalSpec) (c d : Fin P.s₀)
    (e₀ : PauliError P.L P.q) (g : ℕ) {β τ : ℕ} (hβτ : β < τ) :
    (τ - β) * (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
        totalPatchCost P c d e₀ g β τ ab.1 ab.2) ≤
      (2 ^ P.i₀) ^ 2 * (P.s₀ * g) *
        (∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀) := by
  -- Swap sum over `(a, b)` and sum over `ℓ : GridLine`.
  have hswap : ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), totalPatchCost P c d e₀ g β τ ab.1 ab.2 =
      ∑ ℓ : GridLine P.toGridSpec,
        ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          ∑ j ∈ Finset.Icc (lineLevel ab.1 ab.2 ℓ) P.i₀,
            lineMarkedCount c d e₀ ℓ (perpCoarseShift ⟨ab.1, ab.2, c, d⟩ ℓ) β τ j *
              (g * P.sideLen j) := by
    simp only [totalPatchCost_eq_sum]; rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  have hper_line : ∀ ℓ : GridLine P.toGridSpec,
      (τ - β) * (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
        ∑ j ∈ Finset.Icc (lineLevel ab.1 ab.2 ℓ) P.i₀,
          lineMarkedCount c d e₀ ℓ (perpCoarseShift ⟨ab.1, ab.2, c, d⟩ ℓ) β τ j *
            (g * P.sideLen j)) ≤
      (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * lineCrossings c d ℓ e₀ := by
    intro ℓ
    rcases ℓ with ⟨o, u⟩
    cases o with
    | vert =>
      rw [Fintype.sum_prod_type_right]
      have hper_b : ∀ b : Fin (2 ^ P.i₀),
          (τ - β) * (∑ a : Fin (2 ^ P.i₀),
            ∑ j ∈ Finset.Icc (lineLevel a b ⟨.vert, u⟩) P.i₀,
              lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)) ≤
          2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.vert, u⟩ e₀ := by
        intro b
        have hreord :
            (∑ a : Fin (2 ^ P.i₀),
              ∑ j ∈ Finset.Icc (lineLevel a b ⟨.vert, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)) =
            ∑ j ∈ Finset.Icc 1 P.i₀,
              (Finset.univ.filter fun a : Fin (2 ^ P.i₀) ↦
                lineLevel a b ⟨.vert, u⟩ ≤ j).card *
              (lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)) := by
          have h1 : ∀ a : Fin (2 ^ P.i₀),
              (∑ j ∈ Finset.Icc (lineLevel a b ⟨.vert, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)) =
              ∑ j ∈ Finset.Icc 1 P.i₀,
                if lineLevel a b ⟨.vert, u⟩ ≤ j then
                  lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)
                else 0 := by
            intro a
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
            have := (lineLevel_mem_Icc a b ⟨.vert, u⟩).1; omega
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        rw [hreord]
        have hsimp : ∑ j ∈ Finset.Icc 1 P.i₀,
              (Finset.univ.filter fun a : Fin (2 ^ P.i₀) ↦
                lineLevel a b ⟨.vert, u⟩ ≤ j).card *
              (lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j)) =
            (2 ^ P.i₀ * (P.s₀ * g)) *
              ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [card_a_lineLevel_vert_le P.toGridSpec b u hj.1 hj.2]
          have hL := P.two_pow_mul_sideLen hj.2
          have hLeq := P.toGridSpec.L_eq
          calc 2 ^ j * (lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j))
              = (2 ^ j * P.sideLen j) * g * lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j := by ring
            _ = P.L * g * lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j := by rw [hL]
            _ = 2 ^ P.i₀ * (P.s₀ * g) * lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j := by
                rw [hLeq]; ring
        rw [hsimp]
        have hch := mul_sum_lineMarkedCount_le_crossings c d e₀ ⟨.vert, u⟩ b (le_of_lt hβτ)
        calc (τ - β) * (2 ^ P.i₀ * (P.s₀ * g) *
              ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j)
            = 2 ^ P.i₀ * (P.s₀ * g) *
                ((τ - β) * ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j) := by
              ring
          _ ≤ 2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.vert, u⟩ e₀ :=
              Nat.mul_le_mul_left _ hch
      rw [Finset.mul_sum]
      calc ∑ b : Fin (2 ^ P.i₀),
            (τ - β) * (∑ a : Fin (2 ^ P.i₀),
              ∑ j ∈ Finset.Icc (lineLevel a b ⟨.vert, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.vert, u⟩ b β τ j * (g * P.sideLen j))
          ≤ ∑ _b : Fin (2 ^ P.i₀), 2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.vert, u⟩ e₀ :=
            Finset.sum_le_sum fun b _ ↦ hper_b b
        _ = (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * lineCrossings c d ⟨.vert, u⟩ e₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    | horiz =>
      rw [Fintype.sum_prod_type]
      have hper_a : ∀ a : Fin (2 ^ P.i₀),
          (τ - β) * (∑ b : Fin (2 ^ P.i₀),
            ∑ j ∈ Finset.Icc (lineLevel a b ⟨.horiz, u⟩) P.i₀,
              lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)) ≤
          2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.horiz, u⟩ e₀ := by
        intro a
        have hreord :
            (∑ b : Fin (2 ^ P.i₀),
              ∑ j ∈ Finset.Icc (lineLevel a b ⟨.horiz, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)) =
            ∑ j ∈ Finset.Icc 1 P.i₀,
              (Finset.univ.filter fun b : Fin (2 ^ P.i₀) ↦
                lineLevel a b ⟨.horiz, u⟩ ≤ j).card *
              (lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)) := by
          have h1 : ∀ b : Fin (2 ^ P.i₀),
              (∑ j ∈ Finset.Icc (lineLevel a b ⟨.horiz, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)) =
              ∑ j ∈ Finset.Icc 1 P.i₀,
                if lineLevel a b ⟨.horiz, u⟩ ≤ j then
                  lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)
                else 0 := by
            intro b
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
            have := (lineLevel_mem_Icc a b ⟨.horiz, u⟩).1; omega
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        rw [hreord]
        have hsimp : ∑ j ∈ Finset.Icc 1 P.i₀,
              (Finset.univ.filter fun b : Fin (2 ^ P.i₀) ↦
                lineLevel a b ⟨.horiz, u⟩ ≤ j).card *
              (lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j)) =
            (2 ^ P.i₀ * (P.s₀ * g)) *
              ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [card_b_lineLevel_horiz_le P.toGridSpec a u hj.1 hj.2]
          have hL := P.two_pow_mul_sideLen hj.2
          have hLeq := P.toGridSpec.L_eq
          calc 2 ^ j * (lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j))
              = (2 ^ j * P.sideLen j) * g * lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j := by ring
            _ = P.L * g * lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j := by rw [hL]
            _ = 2 ^ P.i₀ * (P.s₀ * g) * lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j := by
                rw [hLeq]; ring
        rw [hsimp]
        have hch := mul_sum_lineMarkedCount_le_crossings c d e₀ ⟨.horiz, u⟩ a (le_of_lt hβτ)
        calc (τ - β) * (2 ^ P.i₀ * (P.s₀ * g) *
              ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j)
            = 2 ^ P.i₀ * (P.s₀ * g) *
                ((τ - β) *
                  ∑ j ∈ Finset.Icc 1 P.i₀, lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j) := by
              ring
          _ ≤ 2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.horiz, u⟩ e₀ :=
              Nat.mul_le_mul_left _ hch
      rw [Finset.mul_sum]
      calc ∑ a : Fin (2 ^ P.i₀),
            (τ - β) * (∑ b : Fin (2 ^ P.i₀),
              ∑ j ∈ Finset.Icc (lineLevel a b ⟨.horiz, u⟩) P.i₀,
                lineMarkedCount c d e₀ ⟨.horiz, u⟩ a β τ j * (g * P.sideLen j))
          ≤ ∑ _a : Fin (2 ^ P.i₀), 2 ^ P.i₀ * (P.s₀ * g) * lineCrossings c d ⟨.horiz, u⟩ e₀ :=
            Finset.sum_le_sum fun a _ ↦ hper_a a
        _ = (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * lineCrossings c d ⟨.horiz, u⟩ e₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc ∑ ℓ : GridLine P.toGridSpec,
        (τ - β) * (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          ∑ j ∈ Finset.Icc (lineLevel ab.1 ab.2 ℓ) P.i₀,
            lineMarkedCount c d e₀ ℓ (perpCoarseShift ⟨ab.1, ab.2, c, d⟩ ℓ) β τ j *
              (g * P.sideLen j))
      ≤ ∑ ℓ : GridLine P.toGridSpec,
          (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * lineCrossings c d ℓ e₀ :=
        Finset.sum_le_sum fun ℓ _ ↦ hper_line ℓ
    _ = (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * (∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀) := by
        rw [← Finset.mul_sum]

/-- **Expected Patching Cost (`main.tex:448`)**:
`∑_{a, b} totalPatchCost(a, b) ≤ (2^i₀)^2 * (2 * s₀ * g / (τ - β)) * |e₀|`. -/
theorem sum_totalPatchCost_le (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g : ℕ) {β τ : ℕ} (hβτ : β < τ) :
    ((∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), totalPatchCost P c d e₀ g β τ ab.1 ab.2 : ℕ) : ℝ) ≤
      ((2 ^ P.i₀ : ℝ) ^ 2) *
        (((2 * P.s₀ * g : ℕ) : ℝ) / ((τ - β : ℕ) : ℝ)) * (errorWeight e₀ : ℝ) := by
  have hr'_pos : (0 : ℝ) < ((τ - β : ℕ) : ℝ) := by
    have : 0 < τ - β := by omega
    exact_mod_cast this
  have hnat :
      (τ - β) * (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
        totalPatchCost P c d e₀ g β τ ab.1 ab.2) ≤
      (2 ^ P.i₀) ^ 2 * (2 * P.s₀ * g) * errorWeight e₀ := by
    calc (τ - β) * (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
            totalPatchCost P c d e₀ g β τ ab.1 ab.2)
        ≤ (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * (∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀) :=
          sum_totalPatchCost_le_crossings P c d e₀ g hβτ
      _ ≤ (2 ^ P.i₀) ^ 2 * (P.s₀ * g) * (2 * errorWeight e₀) :=
          Nat.mul_le_mul_left _ (sum_lineCrossings_le_two_mul_weight c d e₀)
      _ = (2 ^ P.i₀) ^ 2 * (2 * P.s₀ * g) * errorWeight e₀ := by ring
  have hR : ((τ - β : ℕ) : ℝ) *
      ((∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
        totalPatchCost P c d e₀ g β τ ab.1 ab.2 : ℕ) : ℝ) ≤
      ((2 ^ P.i₀ : ℝ) ^ 2) * ((2 * P.s₀ * g : ℕ) : ℝ) * (errorWeight e₀ : ℝ) := by
    exact_mod_cast hnat
  have hrhs_eq : ((2 ^ P.i₀ : ℝ) ^ 2) * (((2 * P.s₀ * g : ℕ) : ℝ) / ((τ - β : ℕ) : ℝ)) *
      (errorWeight e₀ : ℝ) =
      (((2 ^ P.i₀ : ℝ) ^ 2) * ((2 * P.s₀ * g : ℕ) : ℝ) * (errorWeight e₀ : ℝ)) /
        ((τ - β : ℕ) : ℝ) := by ring
  rw [hrhs_eq, le_div_iff₀ hr'_pos]
  linarith

/-- **Expected Rerouting Cost in terms of line crossings**:
`∑_{a, b} totalRerouteCost(a, b) ≤ (2^i₀)^2 * (s₀ * g' * i₀ / m) * ∑_ℓ t(ℓ, e₀)`. -/
theorem sum_totalRerouteCost_le_crossings (P : PortalSpec) (c d : Fin P.s₀)
    (e₀ : PauliError P.L P.q) (g' : ℕ) :
    (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), totalRerouteCost P c d e₀ g' ab.1 ab.2) ≤
      ((2 ^ P.i₀ : ℝ) ^ 2) *
        (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
          ((∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀ : ℕ) : ℝ) := by
  simp only [totalRerouteCost_eq_sum]
  rw [Finset.sum_comm]
  have hm_pos : (0 : ℝ) < (P.portalBound : ℝ) := by have := P.four_le_portalBound; positivity
  have hL_real : (P.L : ℝ) = (P.s₀ : ℝ) * (2 ^ P.i₀ : ℝ) := by
    have := P.toGridSpec.L_eq; exact_mod_cast this
  have hper_line : ∀ ℓ : GridLine P.toGridSpec,
      (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
        ((g' * P.L : ℝ) / ((2 ^ (lineLevel ab.1 ab.2 ℓ) : ℝ) * (P.portalBound : ℝ))) *
          (lineCrossings c d ℓ e₀ : ℝ)) ≤
      ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
        (lineCrossings c d ℓ e₀ : ℝ) := by
    intro ℓ
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    -- Group `(a, b)` by `i = lineLevel a b ℓ ∈ Icc 1 i₀`.
    have hgroup :
        (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          ((g' * P.L : ℝ) / ((2 ^ (lineLevel ab.1 ab.2 ℓ) : ℝ) * (P.portalBound : ℝ)))) =
        ∑ i ∈ Finset.Icc 1 P.i₀,
          ((Finset.univ.filter fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
            lineLevel ab.1 ab.2 ℓ = i).card : ℝ) *
          ((g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by
      have hpart : (Finset.univ : Finset (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀))) =
          (Finset.Icc 1 P.i₀).biUnion fun i ↦
            Finset.univ.filter fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
              lineLevel ab.1 ab.2 ℓ = i := by
        ext ab
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨lineLevel ab.1 ab.2 ℓ, lineLevel_mem_Icc ab.1 ab.2 ℓ, rfl⟩
      have hpw : (Finset.Icc 1 P.i₀ : Set ℕ).PairwiseDisjoint
          (fun i ↦ Finset.univ.filter fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
            lineLevel ab.1 ab.2 ℓ = i) := by
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hpart, Finset.sum_biUnion hpw]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcongr : ∑ ab ∈ Finset.univ.filter (fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
            lineLevel ab.1 ab.2 ℓ = i),
          ((g' * P.L : ℝ) / ((2 ^ (lineLevel ab.1 ab.2 ℓ) : ℝ) * (P.portalBound : ℝ))) =
          ∑ _ab ∈ Finset.univ.filter (fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
            lineLevel ab.1 ab.2 ℓ = i),
          ((g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) :=
        Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    calc ∑ i ∈ Finset.Icc 1 P.i₀,
          ((Finset.univ.filter fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
            lineLevel ab.1 ab.2 ℓ = i).card : ℝ) *
          ((g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)))
        ≤ ∑ i ∈ Finset.Icc 1 P.i₀,
            ((2 ^ i * 2 ^ P.i₀ : ℕ) : ℝ) *
            ((g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hnn : (0 : ℝ) ≤ (g' * P.L : ℝ) / ((2 ^ i : ℝ) * (P.portalBound : ℝ)) := by
            positivity
          refine mul_le_mul_of_nonneg_right ?_ hnn
          exact_mod_cast card_ab_lineLevel_eq_le P.toGridSpec ℓ hi.1 hi.2
      _ = ∑ _i ∈ Finset.Icc 1 P.i₀,
            ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' : ℕ) : ℝ) / (P.portalBound : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h2i_ne : (2 ^ i : ℝ) ≠ 0 := by positivity
          have hm_ne : (P.portalBound : ℝ) ≠ 0 := hm_pos.ne'
          push_cast
          rw [hL_real]
          field_simp
      _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast; ring
  calc ∑ ℓ : GridLine P.toGridSpec,
        ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          ((g' * P.L : ℝ) / ((2 ^ (lineLevel ab.1 ab.2 ℓ) : ℝ) * (P.portalBound : ℝ))) *
            (lineCrossings c d ℓ e₀ : ℝ)
      ≤ ∑ ℓ : GridLine P.toGridSpec,
          ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
            (lineCrossings c d ℓ e₀ : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hper_line ℓ
    _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
          ((∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀ : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]

/-- **Expected Rerouting Cost (`main.tex:466`, Eq. `eq:reroutingcost`)**:
`∑_{a, b} totalRerouteCost(a, b) ≤ (2^i₀)^2 * (2 * s₀ * g' * i₀ / m) * |e₀|`. -/
theorem sum_totalRerouteCost_le (P : PortalSpec) (c d : Fin P.s₀) (e₀ : PauliError P.L P.q)
    (g' : ℕ) :
    (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), totalRerouteCost P c d e₀ g' ab.1 ab.2) ≤
      ((2 ^ P.i₀ : ℝ) ^ 2) *
        (((2 * P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) * (errorWeight e₀ : ℝ) := by
  calc (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), totalRerouteCost P c d e₀ g' ab.1 ab.2)
      ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
          ((∑ ℓ : GridLine P.toGridSpec, lineCrossings c d ℓ e₀ : ℕ) : ℝ) :=
        sum_totalRerouteCost_le_crossings P c d e₀ g'
    _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
          ((2 * errorWeight e₀ : ℕ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((2 ^ P.i₀ : ℝ) ^ 2) *
            (((P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hnn
        exact_mod_cast sum_lineCrossings_le_two_mul_weight c d e₀
    _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (((2 * P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
          (errorWeight e₀ : ℝ) := by push_cast; ring

/-- **Theorem `thm:structure` (Structure Theorem, `main.tex:329-335`)**:
Let `C` be a 2D TTI code, `e₀` an error with syndrome `σ`, `ε > 0`, and `(c, d)` a fixed fine
shift. Suppose `σ` satisfies `HasPatchingProperty` (constants `g, β`) and `HasReroutingProperty`
(constants `g', β'` with `1 ≤ β'`) for all coarse shifts `(a, b)`. If the portal and lightness
parameters satisfy:
- `τ > β` with `(2 * s₀ * g : ℝ) / (τ - β) ≤ ε / 4` (and `β' * (τ + 4*q) + 4*q ≤ P.r`),
- `(2 * s₀ * g' * i₀ : ℝ) / P.portalBound ≤ ε / 4`,
then with probability at least `1/2` over a uniform coarse shift `(a, b) ∈ Fin (2^i₀) × Fin (2^i₀)`,
there exists an `r`-light error `e` with `C.syndrome e = σ` and `|e| ≤ (1 + ε) |e₀|`. -/
theorem structure_theorem (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (c d : Fin P.s₀) (e₀ : PauliError P.L P.q) {ε : ℝ} (hε : 0 < ε)
    {g β g' β' τ : ℕ} (hβ' : 1 ≤ β') (hβτ : β < τ)
    (hr : β' * (τ + 4 * P.q) + 4 * P.q ≤ P.r)
    (hpatch_eps : ((2 * P.s₀ * g : ℕ) : ℝ) / ((τ - β : ℕ) : ℝ) ≤ ε / 4)
    (hreroute_eps : ((2 * P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ) ≤ ε / 4)
    (hpatch : ∀ a b : Fin (2 ^ P.i₀),
      HasPatchingProperty P C ⟨a, b, c, d⟩ (C.syndrome e₀) g β)
    (hreroute : ∀ a b : Fin (2 ^ P.i₀),
      HasReroutingProperty P C ⟨a, b, c, d⟩ (C.syndrome e₀) g' β') :
    let good : Set (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀)) :=
      {ab | ∃ e : PauliError P.L P.q,
        P.IsRLight ⟨ab.1, ab.2, c, d⟩ e ∧
        C.syndrome e = C.syndrome e₀ ∧
        (errorWeight e : ℝ) ≤ (1 + ε) * (errorWeight e₀ : ℝ)}
    (1 / 2 : ℝ) ≤
      ((uniformOfFintype (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀))).toOuterMeasure good).toReal := by
  classical
  intro good
  have hne : Nonempty (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀)) :=
    ⟨(⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcardU : (Fintype.card (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀)) : ℝ) = (2 ^ P.i₀ : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [hcardU]
  have hN_pos : (0 : ℝ) < (2 ^ P.i₀ : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hN_pos]
  -- Case 1: `errorWeight e₀ = 0`, then `e₀ = 0` is already `r`-light for EVERY `(a, b)`!
  by_cases he0 : errorWeight e₀ = 0
  · have hzero : e₀ = 0 := by
      funext q
      by_contra hq
      have hpos : 0 < (errorSupport e₀).card := Finset.card_pos.mpr ⟨q, (mem_errorSupport).mpr hq⟩
      rw [card_errorSupport] at hpos; omega
    have hall : (Finset.univ.filter (· ∈ good)) = Finset.univ := by
      ext ab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good]
      exact ⟨0, P.isRLight_zero _, by rw [hzero], by simp [he0]⟩
    rw [hall, Finset.card_univ, hcardU]
    linarith
  · -- Case 2: `errorWeight e₀ > 0`. Apply Markov's inequality to `cost(a, b) ≥ 0`!
    have he0_pos : (0 : ℝ) < (errorWeight e₀ : ℝ) := by
      have : 0 < errorWeight e₀ := Nat.pos_of_ne_zero he0
      exact_mod_cast this
    let cost : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) → ℝ := fun ab ↦
      (totalPatchCost P c d e₀ g β τ ab.1 ab.2 : ℝ) +
      totalRerouteCost P c d e₀ g' ab.1 ab.2
    have hcost_nn : ∀ ab, 0 ≤ cost ab := fun ab ↦
      add_nonneg (Nat.cast_nonneg _) (totalRerouteCost_nonneg P c d e₀ g' ab.1 ab.2)
    have hcost_good : ∀ ab, cost ab ≤ ε * (errorWeight e₀ : ℝ) → ab ∈ good := by
      intro ab hle
      obtain ⟨e₁, hsyn1, hwt1, hstep1_int, hstep1_line⟩ :=
        structure_patching_step P C ⟨ab.1, ab.2, c, d⟩ (le_of_lt hβτ) (hpatch ab.1 ab.2)
      obtain ⟨e₂, hsyn2, hlight2, hwt2⟩ :=
        structure_rerouting_step P C ⟨ab.1, ab.2, c, d⟩ hβ' hr hsyn1 hstep1_int hstep1_line
          (hreroute ab.1 ab.2)
      refine ⟨e₂, hlight2, hsyn2, ?_⟩
      have hwt1R : (errorWeight e₁ : ℝ) ≤ (errorWeight e₀ : ℝ) +
          (totalPatchCost P c d e₀ g β τ ab.1 ab.2 : ℝ) := by exact_mod_cast hwt1
      linarith
    have hsum_cost : (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), cost ab) ≤
        ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 2) * (errorWeight e₀ : ℝ) := by
      have hp := sum_totalPatchCost_le P c d e₀ g hβτ
      have hr_sum := sum_totalRerouteCost_le P c d e₀ g'
      have hp' : ((∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
            totalPatchCost P c d e₀ g β τ ab.1 ab.2 : ℕ) : ℝ) ≤
          ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 4) * (errorWeight e₀ : ℝ) := by
        refine hp.trans ?_
        have h1 : ((2 ^ P.i₀ : ℝ) ^ 2) * (((2 * P.s₀ * g : ℕ) : ℝ) / ((τ - β : ℕ) : ℝ)) ≤
            ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 4) := mul_le_mul_of_nonneg_left hpatch_eps (le_of_lt hN_pos)
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt he0_pos)
      have hr' : (∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
            totalRerouteCost P c d e₀ g' ab.1 ab.2) ≤
          ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 4) * (errorWeight e₀ : ℝ) := by
        refine hr_sum.trans ?_
        have h1 : ((2 ^ P.i₀ : ℝ) ^ 2) *
              (((2 * P.s₀ * g' * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) ≤
            ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 4) :=
          mul_le_mul_of_nonneg_left hreroute_eps (le_of_lt hN_pos)
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt he0_pos)
      simp only [cost, Finset.sum_add_distrib, ← Nat.cast_sum]
      linarith
    let badFin := Finset.univ.filter fun ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀) ↦
      ε * (errorWeight e₀ : ℝ) < cost ab
    have hbad_le : (badFin.card : ℝ) * (ε * (errorWeight e₀ : ℝ)) ≤
        ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 2) * (errorWeight e₀ : ℝ) := by
      calc (badFin.card : ℝ) * (ε * (errorWeight e₀ : ℝ))
          = ∑ _ab ∈ badFin, (ε * (errorWeight e₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ab ∈ badFin, cost ab :=
            Finset.sum_le_sum fun ab hab ↦ le_of_lt (Finset.mem_filter.mp hab).2
        _ ≤ ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀), cost ab :=
            Finset.sum_le_univ_sum_of_nonneg hcost_nn
        _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (ε / 2) * (errorWeight e₀ : ℝ) := hsum_cost
    have hbad_half : (badFin.card : ℝ) ≤ (1 / 2 : ℝ) * ((2 ^ P.i₀ : ℝ) ^ 2) := by
      have hpos : 0 < ε * (errorWeight e₀ : ℝ) := mul_pos hε he0_pos
      nlinarith
    have hgood_sub : badFinᶜ ⊆ Finset.univ.filter (· ∈ good) := by
      intro ab hab
      simp only [Finset.mem_compl, badFin, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcost_good ab hab⟩
    have hcompl_card : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) = (2 ^ P.i₀ : ℝ) ^ 2 := by
      have hnat : badFinᶜ.card + badFin.card = Fintype.card (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀)) := by
        rw [add_comm]; exact Finset.card_add_card_compl badFin
      have hR : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) =
          (Fintype.card (Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀)) : ℝ) := by exact_mod_cast hnat
      rwa [hcardU] at hR
    have hcard_le : (badFinᶜ.card : ℝ) ≤ ((Finset.univ.filter (· ∈ good)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hgood_sub
    linarith

end Papers.arxiv_2606_18145
