module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.UpperBound3Components
import Mathlib.Tactic.Linarith

/-!
# Length-3 Upper Bound: Local Subgraph Covers Around Connectors (Lemmas 5.8–5.10)

This file formalizes Lemmas 5.8, 5.9, and 5.10 of Chukhin, Kulikov, Mihajlin, and Smal
(`arXiv:2608.20018`, Section 5.4):
* Isolated-in-`ℳ` loops (`D.IsMIsoLoop`, `D.mIsoLoopsAt P`) and local subgraph edge sets
  `D.localEdges P`.
* **Lemma 5.8 (`lem:isolated-loop-charging`)**: positions adjacent to an isolated-in-`ℳ` loop on a
  connector are transitions not visited by any bundle.
* **Lemma 5.9 (`lem:connector-budget`)**: `|B_P| + λ_P ≤ δ_P + 1` for every connector `P`, and
  `λ_P ≤ δ_P` for every closed connector `P`.
* **Lemma 5.10 (`lem:local-connector-cover`)**: the local subgraph `𝒟_P` around each connector `P`
  has trail cover number at most `2 δ_P + 2` if `P` is open and at most `2 δ_P` if `P` is closed.

## Main definitions

* `ThreeGreedyDecomp.IsMIsoLoop`, `mIsoLoopsAt`, `localEdges`: isolated-in-`ℳ` loops and the edge
  set of the local subgraph `𝒟_P = D.M.restrict (D.localEdges P)`.

## Main results

* `isolated_loop_charging`: Lemma 5.8 (`lem:isolated-loop-charging`).
* `connector_budget`: Lemma 5.9 (`lem:connector-budget`).
* `local_connector_cover`: Lemma 5.10 (`lem:local-connector-cover`).

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 5.4.
-/

namespace Papers.arxiv_2608_20018

public section

variable {α : Type*} [DecidableEq α] {S : Finset (List α)} {g : List α}

/-! ### Isolated-in-`ℳ` loops, Lemma 5.8, and Lemma 5.9 -/

/-- A loop `L ∈ D.loops` is isolated in `ℳ` if no other edge of `D.C` is incident to `D.M.src L`. -/
def ThreeGreedyDecomp.IsMIsoLoop (D : ThreeGreedyDecomp S g) (L : List (List α)) : Prop :=
  L ∈ D.loops ∧ ∀ e ∈ D.C, e ≠ L → D.M.src e ≠ D.M.src L ∧ D.M.tgt e ≠ D.M.src L

theorem ThreeGreedyDecomp.isMIsoLoop_iff (D : ThreeGreedyDecomp S g) {L : List (List α)} :
    D.IsMIsoLoop L ↔
      L ∈ D.loops ∧ ∀ e ∈ D.C, e ≠ L → D.M.src e ≠ D.M.src L ∧ D.M.tgt e ≠ D.M.src L := Iff.rfl

/-- Isolated-in-`ℳ` loops assigned to connector `P` (cardinality is `λ_P`). -/
noncomputable def ThreeGreedyDecomp.mIsoLoopsAt (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset (List (List α)) := by
  classical
  exact (D.assignedLoopsAt P).filter D.IsMIsoLoop

theorem ThreeGreedyDecomp.mem_mIsoLoopsAt_iff (D : ThreeGreedyDecomp S g)
    {P L : List (List α)} :
    L ∈ D.mIsoLoopsAt P ↔ L ∈ D.assignedLoopsAt P ∧ D.IsMIsoLoop L := by
  classical simp [ThreeGreedyDecomp.mIsoLoopsAt]

/-- **Lemma 5.8 (`lem:isolated-loop-charging`)**: if `L = [[a, a, a]] ∈ D.mIsoLoopsAt P` is
assigned to position `i` (`0 < i < P.length`) on connector `P`, then `b = a_{i-1} ≠ a`,
`c = a_{i+2} ≠ a`, and no bundle `p ∈ D.allBundles` visits `[b, a]` or `[a, c]`. -/
theorem isolated_loop_charging (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.connectors) {L : List (List α)}
    (hL : L ∈ D.mIsoLoopsAt P) {a : α} (hLa : L = [[a, a, a]]) :
    let i := (D.assignTarget L).2
    let b := trailLetter D.a₀ P (i - 1)
    let c := trailLetter D.a₀ P (i + 2)
    0 < i ∧ i < P.length ∧
      trailVertex D.a₀ P i = [a, a] ∧
      b ≠ a ∧ c ≠ a ∧
      ∀ p ∈ D.allBundles, [b, a] ∉ D.bundleVertices p ∧ [a, c] ∉ D.bundleVertices p := by
  classical
  obtain ⟨hLass, hLmiso⟩ := D.mem_mIsoLoopsAt_iff.mp hL
  obtain ⟨hLni, hLP⟩ := D.mem_assignedLoopsAt_iff.mp hLass
  have hspec := D.assignTarget_spec hLni
  have hPC : P ∈ D.C := (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  have hPtr := D.isTrail_of_mem_C hPC
  have hLC : L ∈ D.C := (D.mem_loops_iff.mp hLmiso.1).1
  have hLneP : L ≠ P := fun heq ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
    (D.mem_connectors_iff.mp hP).1 (heq ▸ hLmiso.1)
  have hi_pos : 0 < (D.assignTarget L).2 := hspec.2.1
  have hi_lt : (D.assignTarget L).2 < P.length := hLP ▸ hspec.2.2.1
  have hvL : trailVertex D.a₀ L 0 = [a, a] := by
    rw [hLa]; exact trailVertex_singleton_triple hS (hLa ▸ D.isTrail_of_mem_C hLC)
  have hvi : trailVertex D.a₀ P (D.assignTarget L).2 = [a, a] := by
    rw [← hLP, hspec.2.2.2, hvL]
  have hai : trailLetter D.a₀ P (D.assignTarget L).2 = a ∧
      trailLetter D.a₀ P ((D.assignTarget L).2 + 1) = a := by
    have h := hvi; rw [trailVertex_eq] at h
    simpa only [List.cons.injEq, and_true] using h
  set i := (D.assignTarget L).2
  have hcov := (deBruijnSubgraph 3 S).isTrailCover_iff.mp
    ((deBruijnSubgraph 3 S).isMaximalTrailCover_iff.mp D.maxTrailCover).1
  have hdisjLP := hcov.2.1 L hLC P hPC hLneP
  have hba : trailLetter D.a₀ P (i - 1) ≠ a := by
    intro heq
    have htri := trail_getElem_eq_letters (a₀ := D.a₀) hS hPtr (i := i - 1) (by omega)
    have hsub1 : i - 1 + 1 = i := by omega
    have hsub2 : i - 1 + 2 = i + 1 := by omega
    rw [hsub1, hsub2, heq, hai.1, hai.2] at htri
    exact hdisjLP (by simp [hLa]) (htri ▸ List.getElem_mem (by omega : i - 1 < P.length))
  have hac : trailLetter D.a₀ P (i + 2) ≠ a := by
    intro heq
    have htri := trail_getElem_eq_letters (a₀ := D.a₀) hS hPtr (i := i) hi_lt
    rw [hai.1, hai.2, heq] at htri
    exact hdisjLP (by simp [hLa]) (htri ▸ List.getElem_mem hi_lt)
  have hMsrcL : D.M.src L = a := by simp [hLa]
  have hno_bundle : ∀ p ∈ D.allBundles,
      [trailLetter D.a₀ P (i - 1), a] ∉ D.bundleVertices p ∧
        [a, trailLetter D.a₀ P (i + 2)] ∉ D.bundleVertices p := by
    intro p hp
    obtain ⟨hp_card, _⟩ := (D.mem_allBundles_iff hS).mp hp
    obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hp_card
    have ha_not_in : a ∉ ({x, y} : Finset α) := by
      intro ha_mem
      obtain ⟨Q, hQb⟩ := ((D.mem_allBundles_iff hS).mp hp).2
      have hQC : Q ∈ D.C := (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hQb).1).1
      have hQneL : Q ≠ L := fun heq ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
        (D.mem_bundle_iff.mp hQb).1 (heq ▸ hLmiso.1)
      have hQnot := hLmiso.2 Q hQC hQneL
      rw [hMsrcL] at hQnot
      rcases (D.bundle_card_le_two (a := x) (b := y) hS).2 Q hQb with
          ⟨_, hs, ht⟩ | ⟨_, hs, ht⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem <;>
        rcases ha_mem with rfl | rfl
      · exact hQnot.1 hs
      · exact hQnot.2 ht
      · exact hQnot.2 ht
      · exact hQnot.1 hs
    have hnot_v : ∀ u v, (u = a ∨ v = a) → [u, v] ∉ D.bundleVertices {x, y} := by
      intro u v huv hmem
      obtain ⟨Q, hQb, hvQ⟩ := D.mem_bundleVertices_iff.mp hmem
      obtain ⟨hQc, hQcl, hQδ, _⟩ := D.mem_bundle_iff.mp hQb
      have hvs := zero_delta_vertex_structure hS D hQc hQcl hQδ
      have hpair : ({trailLetter D.a₀ Q 0, trailLetter D.a₀ Q 1} : Finset α) = {x, y} :=
        (zero_delta_shape hS D hQc hQcl hQδ).2.2.2.symm.trans (D.mem_bundle_iff.mp hQb).2.2.2
      have hm0 : trailLetter D.a₀ Q 0 ∈ ({x, y} : Finset α) := hpair ▸ Finset.mem_insert_self _ _
      have hm1 : trailLetter D.a₀ Q 1 ∈ ({x, y} : Finset α) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases hvs.2.2.2.1 _ hvQ with h | h | h | h <;>
        simp only [List.cons.injEq, and_true] at h <;>
        rcases huv with rfl | rfl
      · exact ha_not_in (h.1 ▸ hm0)
      · exact ha_not_in (h.2 ▸ hm1)
      · exact ha_not_in (h.1 ▸ hm1)
      · exact ha_not_in (h.2 ▸ hm0)
      · exact ha_not_in (h.1 ▸ hm0)
      · exact ha_not_in (h.2 ▸ hm0)
      · exact ha_not_in (h.1 ▸ hm1)
      · exact ha_not_in (h.2 ▸ hm1)
    exact ⟨hnot_v _ _ (Or.inr rfl), hnot_v _ _ (Or.inl rfl)⟩
  exact ⟨hi_pos, hi_lt, hvi, hba, hac, hno_bundle⟩

/-- **Lemma 5.9 (`lem:connector-budget`)**: every connector `P` satisfies
`|B_P| + λ_P ≤ δ_P + 1`, and if `P` is closed then `λ_P ≤ δ_P`. -/
theorem connector_budget (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.connectors) :
    (D.bundlePosAt P).card + (D.mIsoLoopsAt P).card ≤ D.budget P + 1 ∧
      ((deBruijnSubgraph 3 S).IsClosedTrail P → (D.mIsoLoopsAt P).card ≤ D.budget P) := by
  classical
  set G := deBruijnSubgraph 3 S
  have hPC : P ∈ D.C := (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  have hPtr := D.isTrail_of_mem_C hPC
  let jMap : List (List α) → ℕ := fun L ↦ (D.assignTarget L).2 + 1
  have hj_inj : Set.InjOn jMap (D.mIsoLoopsAt P : Set (List (List α))) := by
    intro L₁ h1 L₂ h2 heq
    dsimp only [jMap] at heq
    obtain ⟨h1ni, h1P⟩ := D.mem_assignedLoopsAt_iff.mp (D.mem_mIsoLoopsAt_iff.mp h1).1
    obtain ⟨h2ni, h2P⟩ := D.mem_assignedLoopsAt_iff.mp (D.mem_mIsoLoopsAt_iff.mp h2).1
    exact D.assignTarget_injOn hS h1ni h2ni (Prod.ext (h1P.trans h2P.symm) (by omega))
  have hj_props : ∀ L ∈ D.mIsoLoopsAt P,
      jMap L ≤ P.length ∧
      jMap L ∉ D.usedPos P ∧
      jMap L ∉ D.bundlePosAt P ∧
      (G.IsClosedTrail P → jMap L < P.length) := by
    intro L hL
    obtain ⟨_, hLmiso⟩ := D.mem_mIsoLoopsAt_iff.mp hL
    obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
      (D.mem_loops_iff.mp hLmiso.1).1)).mp (D.mem_loops_iff.mp hLmiso.1).2
    have hch := isolated_loop_charging hS D hP hL ha
    have hai : trailLetter D.a₀ P (D.assignTarget L).2 = a ∧
        trailLetter D.a₀ P ((D.assignTarget L).2 + 1) = a := by
      have h := hch.2.2.1; rw [trailVertex_eq] at h
      simpa only [List.cons.injEq, and_true] using h
    have hj_tr : trailLetter D.a₀ P (jMap L) ≠ trailLetter D.a₀ P (jMap L + 1) := by
      dsimp only [jMap]
      rw [hai.2]; exact hch.2.2.2.2.1.symm
    refine ⟨by dsimp only [jMap]; omega, fun hu ↦ hj_tr (D.usedPos_constant hS hu), ?_, ?_⟩
    · intro hb
      obtain ⟨p, hp, hpeq⟩ := D.mem_bundlePosAt_iff.mp hb
      obtain ⟨hpall, ht, hne, htargetP⟩ := D.mem_internalBundlesAt_iff.mp hp
      have hspec := D.internalTarget_spec ht hne
      have hv_ac : trailVertex D.a₀ P (jMap L) =
          [a, trailLetter D.a₀ P ((D.assignTarget L).2 + 2)] := by
        rw [trailVertex_eq]; dsimp only [jMap]; rw [hai.2]
      have hv_in : [a, trailLetter D.a₀ P ((D.assignTarget L).2 + 2)] ∈ D.bundleVertices p := by
        rw [← hv_ac, ← hpeq, ← htargetP]; exact hspec.2.2.2
      exact (hch.2.2.2.2.2 p hpall).2 hv_in
    · intro hcl
      by_contra hge
      have hjeq : (D.assignTarget L).2 + 1 = P.length := by dsimp only [jMap] at hge; omega
      have hsrcP : D.M.src P = a := by
        rw [D.M_src_eq_letter hS hPtr, (isClosedTrail_letters hS hPtr hcl).1, ← hjeq]
        exact hai.2
      have hLneP : P ≠ L := fun heq ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
        (D.mem_connectors_iff.mp hP).1 (heq ▸ hLmiso.1)
      have hMsrcL : D.M.src L = a := by simp [ha]
      exact (hLmiso.2 P hPC hLneP).1 (hsrcP.trans hMsrcL.symm)
  have hmain : (D.bundlePosAt P).card + (D.mIsoLoopsAt P).card ≤ D.budget P + 1 := by
    let J := (D.mIsoLoopsAt P).image jMap
    have hJcard : J.card = (D.mIsoLoopsAt P).card := Finset.card_image_of_injOn hj_inj
    have hdisj : Disjoint (D.bundlePosAt P) J := by
      rw [Finset.disjoint_right]
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      exact (hj_props L hL).2.2.1
    by_cases hopen : G.IsOpenTrail P
    · have hsub : D.bundlePosAt P ∪ (J.erase P.length) ⊆ D.freePos P := by
        intro x hx
        rcases Finset.mem_union.mp hx with hb | hj
        · exact D.bundlePosAt_subset_freePos hS hP hb
        · obtain ⟨hneL, hjJ⟩ := Finset.mem_erase.mp hj
          obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hjJ
          have hp := hj_props L hL
          rw [D.mem_freePos_iff]
          exact ⟨by dsimp only [jMap]; omega, by omega, hp.2.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (hdisj.mono_right (Finset.erase_subset _ _))] at hcard
      have her := Finset.pred_card_le_card_erase (s := J) (a := P.length)
      have hbud := D.budget_of_isOpenTrail hopen
      omega
    · have hcl : G.IsClosedTrail P := by
        by_contra hnc
        exact hopen ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mpr hnc)
      have hsub : D.bundlePosAt P ∪ J ⊆ D.freePos P := by
        intro x hx
        rcases Finset.mem_union.mp hx with hb | hj
        · exact D.bundlePosAt_subset_freePos hS hP hb
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hj
          have hp := hj_props L hL
          rw [D.mem_freePos_iff]
          exact ⟨by dsimp only [jMap]; omega, hp.2.2.2 hcl, hp.2.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have hbud := D.budget_of_not_isOpenTrail hopen
      have hge1 := D.one_le_card_freePos_of_closed hS (D.mem_connectors_iff.mp hP).1 hcl
      omega
  refine ⟨hmain, fun hcl ↦ ?_⟩
  have hnot_open : ¬ G.IsOpenTrail P :=
    fun ho ↦ ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mp ho) hcl
  have hlen : 1 < P.length := by
    rcases (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).2 with ho | hgt
    · exact absurd ho hnot_open
    · exact hgt
  have h2 := two_le_card_transitions_of_closed hS (a₀ := D.a₀) hPtr hcl hlen
  have her_ne : ((transitions D.a₀ P).erase 0).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := transitions D.a₀ P) (a := 0)
    omega
  set t₀ := ((transitions D.a₀ P).erase 0).min' her_ne
  have ht₀_mem : t₀ ∈ (transitions D.a₀ P).erase 0 := Finset.min'_mem _ her_ne
  have ht₀_free : t₀ ∈ D.freePos P := D.transitions_erase_zero_subset_freePos hS P ht₀_mem
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ht₀_mem)
  have ht₀_lt : t₀ < P.length := (mem_transitions_iff.mp (Finset.mem_of_mem_erase ht₀_mem)).1
  have ht₀_letter : trailLetter D.a₀ P t₀ = trailLetter D.a₀ P 1 := by
    have hconst : ∀ j, 1 ≤ j → j ≤ t₀ → trailLetter D.a₀ P j = trailLetter D.a₀ P 1 := by
      intro j h1 hle
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hk_not : k ∉ (transitions D.a₀ P).erase 0 := fun hm ↦ by
            have := Finset.min'_le _ k hm; omega
          have heq : trailLetter D.a₀ P k = trailLetter D.a₀ P (k + 1) := by
            by_contra hne
            exact hk_not (Finset.mem_erase.mpr ⟨hk0, mem_transitions_iff.mpr ⟨by omega, hne⟩⟩)
          rw [← heq]; exact ih (by omega) (by omega)
    exact hconst t₀ ht₀_pos le_rfl
  let J := (D.mIsoLoopsAt P).image jMap
  have ht₀_notJ : t₀ ∉ J := by
    intro hmem
    obtain ⟨L, hL, hjeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨_, hLmiso⟩ := D.mem_mIsoLoopsAt_iff.mp hL
    obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
      (D.mem_loops_iff.mp hLmiso.1).1)).mp (D.mem_loops_iff.mp hLmiso.1).2
    have hch := isolated_loop_charging hS D hP hL ha
    have hai : trailLetter D.a₀ P ((D.assignTarget L).2 + 1) = a := by
      have h := hch.2.2.1; rw [trailVertex_eq] at h
      exact (List.cons.injEq .. |>.mp (List.cons.injEq .. |>.mp h).2).1
    have htgtP : D.M.tgt P = a := by
      rw [D.M_tgt_of_closed hS hPtr hcl, ← ht₀_letter, ← hjeq]; exact hai
    have hLneP : P ≠ L := fun heq ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
      (D.mem_connectors_iff.mp hP).1 (heq ▸ hLmiso.1)
    have hMsrcL : D.M.src L = a := by simp [ha]
    exact (hLmiso.2 P hPC hLneP).2 (htgtP.trans hMsrcL.symm)
  have hsub : insert t₀ J ⊆ D.freePos P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hj
    · exact ht₀_free
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hj
      have hp := hj_props L hL
      rw [D.mem_freePos_iff]
      exact ⟨by dsimp only [jMap]; omega, hp.2.2.2 hcl, hp.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem ht₀_notJ, Finset.card_image_of_injOn hj_inj] at hcard
  have hbud := D.budget_of_not_isOpenTrail hnot_open
  omega

/-! ### Local subgraph `𝒟_P` and Lemma 5.10 (`lem:local-connector-cover`) -/

/-- The edge set in `D.M` of the local subgraph `𝒟_P` associated with connector `P`. -/
noncomputable def ThreeGreedyDecomp.localEdges (D : ThreeGreedyDecomp S g)
    (P : List (List α)) : Finset (List (List α)) :=
  {P} ∪
    (D.endpointBundlesAt P).biUnion (fun p ↦ D.bundle p ∪ D.bundleLoops p) ∪
    (D.internalBundlesAt P).biUnion (fun p ↦ D.bundle p ∪ D.bundleLoops p) ∪
    D.mIsoLoopsAt P

theorem ThreeGreedyDecomp.mem_localEdges_iff (D : ThreeGreedyDecomp S g)
    {P e : List (List α)} :
    e ∈ D.localEdges P ↔
      e = P ∨
      (∃ p ∈ D.endpointBundlesAt P, e ∈ D.bundle p ∪ D.bundleLoops p) ∨
      (∃ p ∈ D.internalBundlesAt P, e ∈ D.bundle p ∪ D.bundleLoops p) ∨
      e ∈ D.mIsoLoopsAt P := by
  simp only [ThreeGreedyDecomp.localEdges, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_biUnion, or_assoc]

theorem ThreeGreedyDecomp.localEdges_subset_C (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.connectors) : D.localEdges P ⊆ D.C := by
  intro e he
  rcases D.mem_localEdges_iff.mp he with rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h
  · exact (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  · rcases Finset.mem_union.mp h with hb | hl
    · exact (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hb).1).1
    · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp hl
      exact (D.mem_loops_iff.mp (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)).1
  · rcases Finset.mem_union.mp h with hb | hl
    · exact (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hb).1).1
    · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp hl
      exact (D.mem_loops_iff.mp (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)).1
  · exact (D.mem_loops_iff.mp (D.mem_mIsoLoopsAt_iff.mp h).2.1).1

/-- Trivial local cover bound: `τ(𝒟_P) ≤ 1 + |B_P| + λ_P`. -/
private theorem local_trivial_cover_le (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.connectors) :
    (D.M.restrict (D.localEdges P)).trailCoverNum ≤
      1 + (D.bundlePosAt P).card + (D.mIsoLoopsAt P).card := by
  classical
  set H := D.M.restrict (D.localEdges P)
  have toH : ∀ T, D.M.IsTrail T → (∀ e ∈ T, e ∈ D.localEdges P) → H.IsTrail T := fun T hT hsub ↦ by
    obtain ⟨hne, hnd, _, hch⟩ := D.M.isTrail_iff.mp hT
    exact H.isTrail_iff.mpr ⟨hne, hnd, by simpa [H] using hsub, by simpa [H] using hch⟩
  obtain ⟨T₀, hT₀_tr, hT₀_fin⟩ := D.connector_with_endpointBundles_single_M_trail hS hP
  have hT₀_sub : ∀ e ∈ T₀, e ∈ D.localEdges P := fun e he ↦ by
    have h1 := hT₀_fin ▸ List.mem_toFinset.mpr he
    rw [D.mem_localEdges_iff]
    rcases Finset.mem_union.mp h1 with hP' | hEnd
    · exact Or.inl (Finset.mem_singleton.mp hP')
    · obtain ⟨p, hp, heB⟩ := Finset.mem_biUnion.mp hEnd
      exact Or.inr (Or.inl ⟨p, hp, heB⟩)
  let pickTrail : Finset α → List (List (List α)) := fun p ↦
    if h : p ∈ D.internalBundlesAt P then
      have hp := (D.mem_internalBundlesAt_iff.mp h).1
      have hcard := ((D.mem_allBundles_iff hS).mp hp).1
      let a := Classical.choose (Finset.card_eq_two.mp hcard)
      have ha := Classical.choose_spec (Finset.card_eq_two.mp hcard)
      let b := Classical.choose ha
      have hb := Classical.choose_spec ha
      Classical.choose (D.bundle_exists_single_M_trail hS hb.1
        (hb.2 ▸ ((D.mem_allBundles_iff hS).mp hp).2))
    else []
  have hpick_spec : ∀ p ∈ D.internalBundlesAt P,
      D.M.IsTrail (pickTrail p) ∧
        (pickTrail p).toFinset = D.bundle p ∪ D.bundleLoops p := by
    intro p hp
    simp only [pickTrail, hp, ↓reduceDIte]
    set hp_all := (D.mem_internalBundlesAt_iff.mp hp).1
    set hcard := ((D.mem_allBundles_iff hS).mp hp_all).1
    set a := Classical.choose (Finset.card_eq_two.mp hcard)
    set ha := Classical.choose_spec (Finset.card_eq_two.mp hcard)
    set b := Classical.choose ha
    set hb := Classical.choose_spec ha
    have hsp := Classical.choose_spec (D.bundle_exists_single_M_trail hS hb.1
      (hb.2 ▸ ((D.mem_allBundles_iff hS).mp hp_all).2))
    exact ⟨hsp.1, by rw [hsp.2.1, ← hb.2]⟩
  have hnot_miso : ∀ p, ∀ e ∈ D.bundle p ∪ D.bundleLoops p, e ∉ D.mIsoLoopsAt P := by
    intro p e he hmiso
    obtain ⟨hLass, hLm⟩ := D.mem_mIsoLoopsAt_iff.mp hmiso
    rcases Finset.mem_union.mp he with hb | hl
    · exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_bundle_iff.mp hb).1 hLm.1
    · obtain ⟨R, hRb, hLR⟩ := D.mem_bundleLoops_iff.mp hl
      have hPR : P = R :=
        (D.mem_assignedLoopsAt_iff.mp hLass).2.symm.trans (D.mem_assignedLoopsAt_iff.mp hLR).2
      subst hPR
      rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
      · exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
          ((deBruijnSubgraph 3 S).isTrail_iff.mp
            (D.isTrail_of_mem_C (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hRb).1).1)).1).mp
          ho (D.mem_bundle_iff.mp hRb).2.1
      · have := (D.mem_bundle_iff.mp hRb).2.2.1; omega
  have hT₀_disj : ∀ e ∈ T₀,
      (∀ p ∈ D.internalBundlesAt P, e ∉ D.bundle p ∪ D.bundleLoops p) ∧
      e ∉ D.mIsoLoopsAt P := by
    intro e he0
    have he0' := hT₀_fin ▸ List.mem_toFinset.mpr he0
    rcases Finset.mem_union.mp he0' with heP | heEnd
    · rw [Finset.mem_singleton] at heP; subst heP
      refine ⟨fun p _ hpP ↦ ?_, fun hm ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
        (D.mem_connectors_iff.mp hP).1 (D.mem_mIsoLoopsAt_iff.mp hm).2.1⟩
      rcases Finset.mem_union.mp hpP with hb | hl
      · rcases (D.mem_connectors_iff.mp hP).2 with ho | hpos
        · exact ((deBruijnSubgraph 3 S).isOpenTrail_iff_not_isClosedTrail
            ((deBruijnSubgraph 3 S).isTrail_iff.mp
              (D.isTrail_of_mem_C (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hb).1).1)).1).mp
            ho (D.mem_bundle_iff.mp hb).2.1
        · have := (D.mem_bundle_iff.mp hb).2.2.1; omega
      · obtain ⟨_, _, hL⟩ := D.mem_bundleLoops_iff.mp hl
        exact Finset.disjoint_left.mp D.disjoint_cStar_loops (D.mem_connectors_iff.mp hP).1
          (D.nonIsoLoops_subset_loops (D.mem_assignedLoopsAt_iff.mp hL).1)
    · obtain ⟨p₁, hp₁, he₁⟩ := Finset.mem_biUnion.mp heEnd
      refine ⟨fun p₂ hp₂ he₂ ↦ ?_, hnot_miso p₁ e he₁⟩
      have hp_ne : p₁ ≠ p₂ := fun heq ↦
        (D.mem_internalBundlesAt_iff.mp hp₂).2.2.1 (heq ▸ (D.mem_endpointBundlesAt_iff.mp hp₁).2.1)
      exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hp_ne) he₁ he₂
  let T_int := (D.internalBundlesAt P).image pickTrail
  let T_loops := (D.mIsoLoopsAt P).image fun L ↦ [L]
  let Cov : Finset (List (List (List α))) := insert T₀ (T_int ∪ T_loops)
  have hcov : H.IsTrailCover Cov := by
    rw [H.isTrailCover_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact toH Q hT₀_tr hT₀_sub
      · rcases Finset.mem_union.mp hQ' with hQi | hQl
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQi
          obtain ⟨htr, hfin⟩ := hpick_spec p hp
          exact toH _ htr fun e he ↦ D.mem_localEdges_iff.mpr
            (Or.inr (Or.inr (Or.inl ⟨p, hp, hfin ▸ List.mem_toFinset.mpr he⟩)))
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hQl
          exact H.isTrail_singleton (by
            rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff]
            exact Or.inr (Or.inr (Or.inr hL)))
    · intro Q₁ hQ₁ Q₂ hQ₂ hne e he₁ he₂
      rcases Finset.mem_insert.mp hQ₁ with rfl | hQ₁' <;>
        rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂'
      · exact hne rfl
      · rcases Finset.mem_union.mp hQ₂' with h2i | h2l
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2i
          exact (hT₀_disj e he₁).1 p hp ((hpick_spec p hp).2 ▸ List.mem_toFinset.mpr he₂)
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h2l
          rw [List.mem_singleton] at he₂; subst he₂
          exact (hT₀_disj e he₁).2 hL
      · rcases Finset.mem_union.mp hQ₁' with h1i | h1l
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1i
          exact (hT₀_disj e he₂).1 p hp ((hpick_spec p hp).2 ▸ List.mem_toFinset.mpr he₁)
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h1l
          rw [List.mem_singleton] at he₁; subst he₁
          exact (hT₀_disj e he₂).2 hL
      · rcases Finset.mem_union.mp hQ₁' with h1i | h1l <;>
          rcases Finset.mem_union.mp hQ₂' with h2i | h2l
        · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1i
          obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h2i
          have hpne : p₁ ≠ p₂ := fun heq ↦ hne (heq ▸ rfl)
          exact Finset.disjoint_left.mp (D.disjoint_bundle_union_loops hpne)
            ((hpick_spec p₁ hp₁).2 ▸ List.mem_toFinset.mpr he₁)
            ((hpick_spec p₂ hp₂).2 ▸ List.mem_toFinset.mpr he₂)
        · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1i
          obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h2l
          rw [List.mem_singleton] at he₂; subst he₂
          exact hnot_miso p₁ e ((hpick_spec p₁ hp₁).2 ▸ List.mem_toFinset.mpr he₁) hL
        · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h1l
          obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h2i
          rw [List.mem_singleton] at he₁; subst he₁
          exact hnot_miso p₂ e ((hpick_spec p₂ hp₂).2 ▸ List.mem_toFinset.mpr he₂) hL
        · obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp h1l
          obtain ⟨L₂, _, rfl⟩ := Finset.mem_image.mp h2l
          simp only [List.mem_singleton] at he₁ he₂
          exact hne (by rw [← he₁, ← he₂])
    · intro e he
      rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff] at he
      rcases he with rfl | ⟨p, hp, heB⟩ | ⟨p, hp, heB⟩ | hL
      · exact ⟨T₀, Finset.mem_insert_self _ _,
          List.mem_toFinset.mp (hT₀_fin ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _))⟩
      · exact ⟨T₀, Finset.mem_insert_self _ _,
          List.mem_toFinset.mp (hT₀_fin ▸ Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp, heB⟩))⟩
      · exact ⟨pickTrail p, Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, hp, rfl⟩)),
          List.mem_toFinset.mp ((hpick_spec p hp).2 ▸ heB)⟩
      · exact ⟨[e], Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e, hL, rfl⟩)), List.mem_singleton_self e⟩
  have h1 : Cov.card ≤ (T_int ∪ T_loops).card + 1 := Finset.card_insert_le T₀ (T_int ∪ T_loops)
  have h2 : (T_int ∪ T_loops).card ≤ T_int.card + T_loops.card :=
    Finset.card_union_le T_int T_loops
  have h3 : T_int.card ≤ (D.internalBundlesAt P).card := Finset.card_image_le
  have h4 : T_loops.card ≤ (D.mIsoLoopsAt P).card := Finset.card_image_le
  have h5 : H.trailCoverNum ≤ Cov.card := H.trailCoverNum_le_card hcov
  rw [D.card_bundlePosAt hS P]
  omega

/-- **Lemma 5.10 (`lem:local-connector-cover`)**: the local subgraph `𝒟_P = D.M.restrict
(D.localEdges P)` has trail cover number at most `2 * D.budget P + 2` if `P` is open, and at most
`2 * D.budget P` if `P` is closed. -/
theorem local_connector_cover (hS : IsKInstance 3 S) (D : ThreeGreedyDecomp S g)
    {P : List (List α)} (hP : P ∈ D.connectors) :
    ((deBruijnSubgraph 3 S).IsOpenTrail P →
      (D.M.restrict (D.localEdges P)).trailCoverNum ≤ 2 * D.budget P + 2) ∧
    ((deBruijnSubgraph 3 S).IsClosedTrail P →
      (D.M.restrict (D.localEdges P)).trailCoverNum ≤ 2 * D.budget P) := by
  classical
  set G := deBruijnSubgraph 3 S
  set H := D.M.restrict (D.localEdges P)
  have htriv : H.trailCoverNum ≤ 1 + (D.bundlePosAt P).card + (D.mIsoLoopsAt P).card :=
    local_trivial_cover_le hS D hP
  have hcb := connector_budget hS D hP
  refine ⟨fun _ ↦ by omega, fun hcl ↦ ?_⟩
  have hPC : P ∈ D.C := (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).1
  have hPtr := D.isTrail_of_mem_C hPC
  have hopen : ¬ G.IsOpenTrail P :=
    fun ho ↦ ((G.isOpenTrail_iff_not_isClosedTrail (G.isTrail_iff.mp hPtr).1).mp ho) hcl
  have hδ_pos : 0 < D.budget P := (D.mem_connectors_iff.mp hP).2.resolve_left hopen
  by_cases hδ2 : 2 ≤ D.budget P
  · omega
  · have hδ1 : D.budget P = 1 := by omega
    have hfree2 : (D.freePos P).card = 2 := by
      have hbud := D.budget_of_not_isOpenTrail hopen; omega
    have hlam_le1 : (D.mIsoLoopsAt P).card ≤ 1 := by have := hcb.2 hcl; omega
    by_cases hlam1 : (D.mIsoLoopsAt P).card = 1
    · obtain ⟨L, hLeq⟩ := Finset.card_eq_one.mp hlam1
      have hL : L ∈ D.mIsoLoopsAt P := hLeq ▸ Finset.mem_singleton_self L
      obtain ⟨_, hLmiso⟩ := D.mem_mIsoLoopsAt_iff.mp hL
      obtain ⟨a, ha⟩ := (isLoop_iff_exists_triple hS (D.isTrail_of_mem_C
        (D.mem_loops_iff.mp hLmiso.1).1)).mp (D.mem_loops_iff.mp hLmiso.1).2
      have hch := isolated_loop_charging hS D hP hL ha
      set i := (D.assignTarget L).2
      have hai : trailLetter D.a₀ P i = a ∧ trailLetter D.a₀ P (i + 1) = a := by
        have h := hch.2.2.1; rw [trailVertex_eq] at h
        simpa only [List.cons.injEq, and_true] using h
      have hLneP : P ≠ L := fun heq ↦ Finset.disjoint_left.mp D.disjoint_cStar_loops
        (D.mem_connectors_iff.mp hP).1 (heq ▸ hLmiso.1)
      have hMsrcL : D.M.src L = a := by simp [ha]
      have hsrcP_ne : trailLetter D.a₀ P 0 ≠ a := by
        rw [← D.M_src_eq_letter hS hPtr, ← hMsrcL]; exact (hLmiso.2 P hPC hLneP).1
      have htgtP_ne : trailLetter D.a₀ P 1 ≠ a := by
        rw [← D.M_tgt_of_closed hS hPtr hcl, ← hMsrcL]; exact (hLmiso.2 P hPC hLneP).2
      have hi_gt1 : 1 < i := by
        by_contra hle; exact htgtP_ne ((show i = 1 by omega) ▸ hai.1)
      have hi1_lt : i + 1 < P.length := by
        by_contra hge
        exact hsrcP_ne ((isClosedTrail_letters hS hPtr hcl).1.trans
          ((show i + 1 = P.length by omega) ▸ hai.2))
      have him1_free : i - 1 ∈ D.freePos P := by
        rw [D.mem_freePos_iff]
        refine ⟨by omega, by omega, fun hu ↦ ?_⟩
        have hc := D.usedPos_constant hS hu
        rw [show i - 1 + 1 = i by omega, hai.1] at hc
        exact hch.2.2.2.1 hc
      have hip1_free : i + 1 ∈ D.freePos P := by
        rw [D.mem_freePos_iff]
        refine ⟨by omega, hi1_lt, fun hu ↦ ?_⟩
        have hc := D.usedPos_constant hS hu
        rw [hai.2] at hc
        exact hch.2.2.2.2.1 hc.symm
      have hfree_eq : D.freePos P = {i - 1, i + 1} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
          rw [Finset.card_pair (by omega : i - 1 ≠ i + 1), hfree2])).symm
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact him1_free
        · rw [Finset.mem_singleton.mp hx']; exact hip1_free
      have hB_empty : D.bundlePosAt P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hjf : j ∈ ({i - 1, i + 1} : Finset ℕ) :=
          hfree_eq ▸ D.bundlePosAt_subset_freePos hS hP hj
        obtain ⟨p, hp, hjeq⟩ := D.mem_bundlePosAt_iff.mp hj
        obtain ⟨hpall, ht, hne, htargetP⟩ := D.mem_internalBundlesAt_iff.mp hp
        have hvB := (D.internalTarget_spec ht hne).2.2.2
        rw [htargetP, hjeq] at hvB
        rcases Finset.mem_insert.mp hjf with rfl | hj2
        · have hveq : trailVertex D.a₀ P (i - 1) = [trailLetter D.a₀ P (i - 1), a] := by
            rw [trailVertex_eq, show i - 1 + 1 = i by omega, hai.1]
          exact (hch.2.2.2.2.2 p hpall).1 (hveq ▸ hvB)
        · rw [Finset.mem_singleton] at hj2; subst hj2
          have hveq : trailVertex D.a₀ P (i + 1) = [a, trailLetter D.a₀ P (i + 2)] := by
            rw [trailVertex_eq, hai.2]
          exact (hch.2.2.2.2.2 p hpall).2 (hveq ▸ hvB)
      rw [hB_empty, Finset.card_empty, hlam1] at htriv
      omega
    · have hlam0 : (D.mIsoLoopsAt P).card = 0 := by omega
      by_cases hB1 : (D.bundlePosAt P).card ≤ 1
      · omega
      · have hB2 : (D.bundlePosAt P).card = 2 := by
          have := Finset.card_le_card (D.bundlePosAt_subset_freePos hS hP); omega
        have hB_eq_free : D.bundlePosAt P = D.freePos P :=
          Finset.eq_of_subset_of_card_le (D.bundlePosAt_subset_freePos hS hP) (by omega)
        have hlen : 1 < P.length := by
          rcases (D.mem_cStar_iff.mp (D.mem_connectors_iff.mp hP).1).2 with ho | hgt
          · exact absurd ho hopen
          · exact hgt
        have htr_ge2 := two_le_card_transitions_of_closed hS (a₀ := D.a₀) hPtr hcl hlen
        have htr_sub : (transitions D.a₀ P).erase 0 ⊆ D.bundlePosAt P := by
          rw [hB_eq_free]; exact D.transitions_erase_zero_subset_freePos hS P
        have her_le2 : ((transitions D.a₀ P).erase 0).card ≤ 2 := by
          have := Finset.card_le_card htr_sub; omega
        have hcl_l := isClosedTrail_letters (a₀ := D.a₀) hS hPtr hcl
        have hbundle_pair_of_ne : ∀ p ∈ D.allBundles, ∀ u v : α, u ≠ v →
            [u, v] ∈ D.bundleVertices p → p = {u, v} ∧ [v, u] ∈ D.bundleVertices p := by
          intro p _ u v huv hmem
          obtain ⟨Q, hQb, hvQ⟩ := D.mem_bundleVertices_iff.mp hmem
          obtain ⟨hQc, hQcl, hQδ, hQlet⟩ := D.mem_bundle_iff.mp hQb
          have hvs := zero_delta_vertex_structure hS D hQc hQcl hQδ
          have hlet := (zero_delta_shape hS D hQc hQcl hQδ).2.2.2
          have hp01 : p = {trailLetter D.a₀ Q 0, trailLetter D.a₀ Q 1} := hQlet.symm.trans hlet
          rcases hvs.2.2.2.1 _ hvQ with h | h | h | h <;>
            simp only [List.cons.injEq, and_true] at h
          · exact ⟨by rw [hp01, h.1, h.2], D.mem_bundleVertices_iff.mpr ⟨Q, hQb, by
              rw [h.1, h.2]; exact hvs.2.2.1⟩⟩
          · exact ⟨by rw [hp01, h.1, h.2, Finset.pair_comm],
              D.mem_bundleVertices_iff.mpr ⟨Q, hQb, by rw [h.1, h.2]; exact hvs.2.1⟩⟩
          · exact absurd (h.1.trans h.2.symm) huv
          · exact absurd (h.1.trans h.2.symm) huv
        have htr_eq3 : (transitions D.a₀ P).card = 3 ∧ 0 ∈ transitions D.a₀ P := by
          have htr_le3 : (transitions D.a₀ P).card ≤ 3 := by
            have := Finset.pred_card_le_card_erase (s := transitions D.a₀ P) (a := 0); omega
          by_cases h0 : 0 ∈ transitions D.a₀ P
          · by_cases her2 : ((transitions D.a₀ P).erase 0).card = 2
            · rw [Finset.card_erase_of_mem h0] at her2; exact ⟨by omega, h0⟩
            · exfalso
              have hcard_er : ((transitions D.a₀ P).erase 0).card = (transitions D.a₀ P).card - 1 :=
                Finset.card_erase_of_mem h0
              have her1 : ((transitions D.a₀ P).erase 0).card = 1 := by omega
              obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp her1
              have ht_er : t ∈ (transitions D.a₀ P).erase 0 := ht_eq ▸ Finset.mem_singleton_self t
              have ht_pos : 0 < t := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ht_er)
              have ht_lt : t < P.length :=
                (mem_transitions_iff.mp (Finset.mem_of_mem_erase ht_er)).1
              have hno_other : ∀ j < P.length, j ≠ 0 → j ≠ t →
                  trailLetter D.a₀ P j = trailLetter D.a₀ P (j + 1) := fun j hj hj0 hjt ↦ by
                by_contra hne
                have hm : j ∈ (transitions D.a₀ P).erase 0 :=
                  Finset.mem_erase.mpr ⟨hj0, mem_transitions_iff.mpr ⟨hj, hne⟩⟩
                exact hjt (Finset.mem_singleton.mp (ht_eq ▸ hm))
              have hat : trailLetter D.a₀ P t = trailLetter D.a₀ P 1 := by
                have hl : ∀ j, 1 ≤ j → j ≤ t → trailLetter D.a₀ P j = trailLetter D.a₀ P 1 := by
                  intro j h1 hle; induction j with
                  | zero => omega
                  | succ k ih =>
                    by_cases hk0 : k = 0
                    · subst hk0; rfl
                    · rw [← hno_other k (by omega) hk0 (by omega)]; exact ih (by omega) (by omega)
                exact hl t ht_pos le_rfl
              have hat1 : trailLetter D.a₀ P (t + 1) = trailLetter D.a₀ P 0 := by
                have hr : ∀ k, t + 1 + k ≤ P.length →
                    trailLetter D.a₀ P (P.length - k) = trailLetter D.a₀ P 0 := by
                  intro k; induction k with
                  | zero => intro _; simp [hcl_l.1]
                  | succ m ih =>
                    intro hm
                    rw [hno_other (P.length - (m + 1)) (by omega) (by omega) (by omega),
                      show P.length - (m + 1) + 1 = P.length - m by omega]
                    exact ih (by omega)
                have := hr (P.length - (t + 1)) (by omega)
                rwa [show P.length - (P.length - (t + 1)) = t + 1 by omega] at this
              obtain ⟨p, hp, hteq⟩ := D.mem_bundlePosAt_iff.mp (htr_sub ht_er)
              obtain ⟨hpall, htouch, hnot_end, htargetP⟩ := D.mem_internalBundlesAt_iff.mp hp
              have hvB := (D.internalTarget_spec htouch hnot_end).2.2.2
              rw [htargetP, hteq] at hvB
              have hvt : trailVertex D.a₀ P t = [trailLetter D.a₀ P 1, trailLetter D.a₀ P 0] := by
                rw [trailVertex_eq, hat, hat1]
              have hne10 : trailLetter D.a₀ P 1 ≠ trailLetter D.a₀ P 0 :=
                (mem_transitions_iff.mp h0).2.symm
              have hv0B : trailVertex D.a₀ P 0 ∈ D.bundleVertices p := by
                rw [trailVertex_eq]; exact (hbundle_pair_of_ne p hpall _ _ hne10 (hvt ▸ hvB)).2
              exact hnot_end (D.isEndpointBundle_iff.mpr ⟨P, hP, Or.inl hv0B⟩)
          · exfalso
            have her_eq : (transitions D.a₀ P).erase 0 = transitions D.a₀ P :=
              Finset.erase_eq_of_notMem h0
            have htr_le2 : (transitions D.a₀ P).card ≤ 2 := her_eq ▸ her_le2
            have htr2 : (transitions D.a₀ P).card = 2 := by omega
            obtain ⟨t₁, t₂, hne12, hteq⟩ := Finset.card_eq_two.mp htr2
            wlog hlt12 : t₁ < t₂ generalizing t₁ t₂
            · exact this t₂ t₁ hne12.symm (by rw [hteq, Finset.pair_comm]) (by omega)
            have ht1_mem := mem_transitions_iff.mp (hteq ▸ Finset.mem_insert_self t₁ {t₂})
            have ht2_mem := mem_transitions_iff.mp
              (hteq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))
            have ht1_pos : 0 < t₁ := by
              by_contra hz; exact h0 (by rw [show (0 : ℕ) = t₁ by omega, hteq]; simp)
            have hno_other : ∀ j < P.length, j ≠ t₁ → j ≠ t₂ →
                trailLetter D.a₀ P j = trailLetter D.a₀ P (j + 1) := fun j hj h1 h2 ↦ by
              by_contra hne
              have hm : j ∈ ({t₁, t₂} : Finset ℕ) :=
                hteq ▸ mem_transitions_iff.mpr ⟨hj, hne⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.elim h1 h2
            have hrun1 : ∀ j, j ≤ t₁ → trailLetter D.a₀ P j = trailLetter D.a₀ P 0 := by
              intro j hle; induction j with
              | zero => rfl
              | succ k ih =>
                rw [← hno_other k (by omega) (by omega) (by omega)]; exact ih (by omega)
            have hrun2 : ∀ j, t₁ + 1 ≤ j → j ≤ t₂ →
                trailLetter D.a₀ P j = trailLetter D.a₀ P (t₁ + 1) := by
              intro j h1 h2; induction j with
              | zero => omega
              | succ k ih =>
                by_cases hk : k = t₁
                · subst hk; rfl
                · rw [← hno_other k (by omega) hk (by omega)]; exact ih (by omega) (by omega)
            have hrun3 : ∀ k, t₂ + 1 + k ≤ P.length →
                trailLetter D.a₀ P (P.length - k) = trailLetter D.a₀ P 0 := by
              intro k; induction k with
              | zero => intro _; simp [hcl_l.1]
              | succ m ih =>
                intro hm
                rw [hno_other (P.length - (m + 1)) (by omega) (by omega) (by omega),
                  show P.length - (m + 1) + 1 = P.length - m by omega]
                exact ih (by omega)
            have hat1 : trailLetter D.a₀ P t₁ = trailLetter D.a₀ P 0 := hrun1 t₁ le_rfl
            have hat2 : trailLetter D.a₀ P t₂ = trailLetter D.a₀ P (t₁ + 1) :=
              hrun2 t₂ (by omega) le_rfl
            have hat2' : trailLetter D.a₀ P (t₂ + 1) = trailLetter D.a₀ P 0 := by
              have := hrun3 (P.length - (t₂ + 1)) (by omega)
              rwa [show P.length - (P.length - (t₂ + 1)) = t₂ + 1 by omega] at this
            obtain ⟨p₁, hp₁, h1eq⟩ := D.mem_bundlePosAt_iff.mp
              (htr_sub (her_eq ▸ hteq ▸ Finset.mem_insert_self t₁ {t₂}))
            obtain ⟨p₂, hp₂, h2eq⟩ := D.mem_bundlePosAt_iff.mp
              (htr_sub (her_eq ▸ hteq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)))
            obtain ⟨hp1_all, h1t, h1ne, h1P⟩ := D.mem_internalBundlesAt_iff.mp hp₁
            obtain ⟨hp2_all, h2t, h2ne, h2P⟩ := D.mem_internalBundlesAt_iff.mp hp₂
            have hv1 := (D.internalTarget_spec h1t h1ne).2.2.2
            have hv2 := (D.internalTarget_spec h2t h2ne).2.2.2
            rw [h1P, h1eq] at hv1; rw [h2P, h2eq] at hv2
            have hne_ab : trailLetter D.a₀ P 0 ≠ trailLetter D.a₀ P (t₁ + 1) := hat1 ▸ ht1_mem.2
            have hp1_eq : p₁ = {trailLetter D.a₀ P 0, trailLetter D.a₀ P (t₁ + 1)} :=
              (hbundle_pair_of_ne p₁ hp1_all _ _ hne_ab
                (by rw [trailVertex_eq, hat1] at hv1; exact hv1)).1
            have hp2_eq : p₂ = {trailLetter D.a₀ P 0, trailLetter D.a₀ P (t₁ + 1)} := by
              rw [Finset.pair_comm]
              exact (hbundle_pair_of_ne p₂ hp2_all _ _ hne_ab.symm
                (by rw [trailVertex_eq, hat2, hat2'] at hv2; exact hv2)).1
            exact hne12 (h1eq.symm.trans ((hp1_eq.trans hp2_eq.symm) ▸ h2eq))
        -- Now `|transitions| = 3`, `0 ∈ transitions`, `{s₁, s₂} = transitions.erase 0 = B_P`
        have her2 : ((transitions D.a₀ P).erase 0).card = 2 := by
          rw [Finset.card_erase_of_mem htr_eq3.2, htr_eq3.1]
        have her_eq_B : (transitions D.a₀ P).erase 0 = D.bundlePosAt P :=
          Finset.eq_of_subset_of_card_le htr_sub (by omega)
        obtain ⟨t₁, t₂, hne12, ht12_eq⟩ := Finset.card_eq_two.mp her2
        have ht12_ord : ∃ s₁ s₂, 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < P.length ∧
            (transitions D.a₀ P).erase 0 = {s₁, s₂} := by
          have h1 := ht12_eq ▸ Finset.mem_insert_self t₁ {t₂}
          have h2 := ht12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)
          have h1pos : 0 < t₁ := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase h1)
          have h2pos : 0 < t₂ := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase h2)
          have h1lt : t₁ < P.length := (mem_transitions_iff.mp (Finset.mem_of_mem_erase h1)).1
          have h2lt : t₂ < P.length := (mem_transitions_iff.mp (Finset.mem_of_mem_erase h2)).1
          by_cases hlt : t₁ < t₂
          · exact ⟨t₁, t₂, h1pos, hlt, h2lt, ht12_eq⟩
          · exact ⟨t₂, t₁, h2pos, by omega, h1lt, by rw [ht12_eq, Finset.pair_comm]⟩
        obtain ⟨s₁, s₂, hs1_pos, hs12, hs2_lt, hs_eq⟩ := ht12_ord
        have hs1_mem := mem_transitions_iff.mp
          (Finset.mem_of_mem_erase (hs_eq ▸ Finset.mem_insert_self s₁ {s₂}))
        have hs2_mem := mem_transitions_iff.mp (Finset.mem_of_mem_erase
          (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)))
        have hno_other : ∀ j < P.length, j ≠ 0 → j ≠ s₁ → j ≠ s₂ →
            trailLetter D.a₀ P j = trailLetter D.a₀ P (j + 1) := fun j hj h0 h1 h2 ↦ by
          by_contra hne
          have hm : j ∈ ({s₁, s₂} : Finset ℕ) := hs_eq ▸
            Finset.mem_erase.mpr ⟨h0, mem_transitions_iff.mpr ⟨hj, hne⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim h1 h2
        set x := trailLetter D.a₀ P 0
        set y := trailLetter D.a₀ P 1
        set z := trailLetter D.a₀ P (s₁ + 1)
        have hrun1 : ∀ j, 1 ≤ j → j ≤ s₁ → trailLetter D.a₀ P j = y := by
          intro j h1 hle; induction j with
          | zero => omega
          | succ k ih =>
            by_cases hk0 : k = 0
            · subst hk0; rfl
            · rw [← hno_other k (by omega) hk0 (by omega) (by omega)]
              exact ih (by omega) (by omega)
        have hrun2 : ∀ j, s₁ + 1 ≤ j → j ≤ s₂ → trailLetter D.a₀ P j = z := by
          intro j h1 hle; induction j with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = s₁
            · subst hk; rfl
            · rw [← hno_other k (by omega) (by omega) hk (by omega)]; exact ih (by omega) (by omega)
        have hrun3 : ∀ k, s₂ + 1 + k ≤ P.length → trailLetter D.a₀ P (P.length - k) = x := by
          intro k; induction k with
          | zero => intro _; simp [x, hcl_l.1]
          | succ m ih =>
            intro hm
            rw [hno_other (P.length - (m + 1)) (by omega) (by omega) (by omega) (by omega),
              show P.length - (m + 1) + 1 = P.length - m by omega]
            exact ih (by omega)
        have hxy : x ≠ y := (mem_transitions_iff.mp htr_eq3.2).2
        have hyz : y ≠ z := (hrun1 s₁ hs1_pos le_rfl) ▸ hs1_mem.2
        have hs2_1 : trailLetter D.a₀ P (s₂ + 1) = x := by
          have := hrun3 (P.length - (s₂ + 1)) (by omega)
          rwa [show P.length - (P.length - (s₂ + 1)) = s₂ + 1 by omega] at this
        have hzx : z ≠ x := by
          rw [← hrun2 s₂ (by omega) le_rfl, ← hs2_1]; exact hs2_mem.2
        have hint_eq : D.internalBundlesAt P = {{y, z}, {z, x}} := by
          obtain ⟨p₁, hp₁, h1eq⟩ := D.mem_bundlePosAt_iff.mp
            (her_eq_B ▸ hs_eq ▸ Finset.mem_insert_self s₁ {s₂})
          obtain ⟨p₂, hp₂, h2eq⟩ := D.mem_bundlePosAt_iff.mp
            (her_eq_B ▸ hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))
          obtain ⟨hp1_all, h1t, h1ne, h1P⟩ := D.mem_internalBundlesAt_iff.mp hp₁
          obtain ⟨hp2_all, h2t, h2ne, h2P⟩ := D.mem_internalBundlesAt_iff.mp hp₂
          have hv1 := (D.internalTarget_spec h1t h1ne).2.2.2
          have hv2 := (D.internalTarget_spec h2t h2ne).2.2.2
          rw [h1P, h1eq] at hv1; rw [h2P, h2eq] at hv2
          have hp1_eq : p₁ = {y, z} := (hbundle_pair_of_ne p₁ hp1_all y z hyz (by
            rw [trailVertex_eq, hrun1 s₁ hs1_pos le_rfl] at hv1; exact hv1)).1
          have hp2_eq : p₂ = {z, x} := (hbundle_pair_of_ne p₂ hp2_all z x hzx (by
            rw [trailVertex_eq, hrun2 s₂ (by omega) le_rfl, hs2_1] at hv2; exact hv2)).1
          have hcard_int : (D.internalBundlesAt P).card = 2 := by
            rw [← D.card_bundlePosAt hS P, hB2]
          have hne_yz_zx : ({y, z} : Finset α) ≠ {z, x} := by
            intro h
            have hy_in : y ∈ ({z, x} : Finset α) := h ▸ Finset.mem_insert_self y {z}
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            exact hy_in.elim hyz hxy.symm
          refine (Finset.eq_of_subset_of_card_le (fun q hq ↦ ?_) (by
            rw [Finset.card_pair hne_yz_zx, hcard_int])).symm
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact hp1_eq ▸ hp₁
          · rw [Finset.mem_singleton.mp hq2]; exact hp2_eq ▸ hp₂
        have hend_sub : D.endpointBundlesAt P ⊆ {{x, y}} := by
          intro q hq
          obtain ⟨hq_all, hq_end, hq_own⟩ := D.mem_endpointBundlesAt_iff.mp hq
          have hspec := D.endpointOwner_spec hq_end
          rw [hq_own] at hspec
          have hcl_v := (isClosedTrail_iff_trailVertex (a₀ := D.a₀) hS hPtr).mp hcl
          have hv0 : trailVertex D.a₀ P 0 ∈ D.bundleVertices q := by
            rcases hspec.2 with h0 | hL
            · exact h0
            · rwa [hcl_v]
          rw [trailVertex_eq] at hv0
          exact Finset.mem_singleton.mpr (hbundle_pair_of_ne q hq_all x y hxy hv0).1
        have hlam_empty : D.mIsoLoopsAt P = ∅ := Finset.card_eq_zero.mp hlam0
        have hH_edges_sub : ∀ e ∈ H.edges,
            e = P ∨
            e ∈ D.bundle {x, y} ∪ D.bundleLoops {x, y} ∨
            e ∈ D.bundle {y, z} ∪ D.bundleLoops {y, z} ∨
            e ∈ D.bundle {z, x} ∪ D.bundleLoops {z, x} := by
          intro e he
          rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff] at he
          rcases he with rfl | ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩ | hm
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp (hend_sub hq)] at heq
            exact Or.inr (Or.inl heq)
          · rw [hint_eq] at hq
            rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact Or.inr (Or.inr (Or.inl heq))
            · rw [Finset.mem_singleton.mp hq2] at heq
              exact Or.inr (Or.inr (Or.inr heq))
          · exact absurd (hlam_empty ▸ hm) (Finset.notMem_empty e)
        have hH_src : ∀ e, H.src e = D.M.src e := fun _ ↦ by simp [H]
        have hH_tgt : ∀ e, H.tgt e = D.M.tgt e := fun _ ↦ by simp [H]
        have hP_st : H.src P = x ∧ H.tgt P = y := by
          rw [hH_src, hH_tgt]
          exact ⟨D.M_src_eq_letter hS hPtr, D.M_tgt_of_closed hS hPtr hcl⟩
        have hpair_mem : ∀ u v : α, u ∈ ({x, y, z} : Finset α) → v ∈ ({x, y, z} : Finset α) →
            ∀ e ∈ D.bundle {u, v} ∪ D.bundleLoops {u, v},
              H.src e ∈ ({x, y, z} : Finset α) ∧ H.tgt e ∈ ({x, y, z} : Finset α) := by
          intro u v hu hv e he
          rw [hH_src, hH_tgt]
          rcases Finset.mem_union.mp he with hb | hl
          · rcases (D.bundle_card_le_two (a := u) (b := v) hS).2 e hb with
                ⟨_, hs, ht⟩ | ⟨_, hs, ht⟩
            · exact ⟨hs.symm ▸ hu, ht.symm ▸ hv⟩
            · exact ⟨hs.symm ▸ hv, ht.symm ▸ hu⟩
          · rcases D.bundleLoops_subset hS e hl with rfl | rfl
            · exact ⟨by simpa using hu, by simpa using hu⟩
            · exact ⟨by simpa using hv, by simpa using hv⟩
        have hP_H : P ∈ H.edges := by
          rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff]; exact Or.inl rfl
        have hyz_all : ({y, z} : Finset α) ∈ D.allBundles :=
          (D.mem_internalBundlesAt_iff.mp (hint_eq ▸ Finset.mem_insert_self {y, z} {{z, x}})).1
        have hzx_all : ({z, x} : Finset α) ∈ D.allBundles :=
          (D.mem_internalBundlesAt_iff.mp
            (hint_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self {z, x}))).1
        obtain ⟨Qyz, hQyz⟩ := ((D.mem_allBundles_iff hS).mp hyz_all).2
        obtain ⟨Qzx, hQzx⟩ := ((D.mem_allBundles_iff hS).mp hzx_all).2
        have hQyz_H : Qyz ∈ H.edges := by
          rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff]
          exact Or.inr (Or.inr (Or.inl ⟨{y, z}, hint_eq ▸ Finset.mem_insert_self _ _,
            Finset.mem_union_left _ hQyz⟩))
        have hQzx_H : Qzx ∈ H.edges := by
          rw [FinMultidigraph.restrict_edges, D.mem_localEdges_iff]
          exact Or.inr (Or.inr (Or.inl ⟨{z, x},
            hint_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_union_left _ hQzx⟩))
        have hr_xy : H.WeakReach x y := by
          rw [← hP_st.1, ← hP_st.2]; exact H.weakReach_src_tgt hP_H
        have hr_yz : H.WeakReach y z := by
          rcases (D.bundle_card_le_two (a := y) (b := z) hS).2 Qyz hQyz with
              ⟨_, hs, ht⟩ | ⟨_, hs, ht⟩
          · rw [← hH_src] at hs; rw [← hH_tgt] at ht
            rw [← hs, ← ht]; exact H.weakReach_src_tgt hQyz_H
          · rw [← hH_src] at hs; rw [← hH_tgt] at ht
            rw [← hs, ← ht]; exact H.weakReach_symm (H.weakReach_src_tgt hQyz_H)
        have hr_zx : H.WeakReach z x := by
          rcases (D.bundle_card_le_two (a := z) (b := x) hS).2 Qzx hQzx with
              ⟨_, hs, ht⟩ | ⟨_, hs, ht⟩
          · rw [← hH_src] at hs; rw [← hH_tgt] at ht
            rw [← hs, ← ht]; exact H.weakReach_src_tgt hQzx_H
          · rw [← hH_src] at hs; rw [← hH_tgt] at ht
            rw [← hs, ← ht]; exact H.weakReach_symm (H.weakReach_src_tgt hQzx_H)
        have hH_verts : H.vertices = {x, y, z} := by
          ext v
          constructor
          · intro hv
            obtain ⟨e, he, hst⟩ := H.mem_vertices_iff.mp hv
            rcases hH_edges_sub e he with rfl | h1 | h2 | h3
            · rcases hst with rfl | rfl
              · rw [hP_st.1]; simp
              · rw [hP_st.2]; simp
            · have hm := hpair_mem x y (by simp) (by simp) e h1
              exact hst.elim (fun h ↦ h ▸ hm.1) (fun h ↦ h ▸ hm.2)
            · have hm := hpair_mem y z (by simp) (by simp) e h2
              exact hst.elim (fun h ↦ h ▸ hm.1) (fun h ↦ h ▸ hm.2)
            · have hm := hpair_mem z x (by simp) (by simp) e h3
              exact hst.elim (fun h ↦ h ▸ hm.1) (fun h ↦ h ▸ hm.2)
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact hP_st.1 ▸ H.src_mem_vertices hP_H
            · exact hP_st.2 ▸ H.tgt_mem_vertices hP_H
            · rcases (D.bundle_card_le_two (a := y) (b := z) hS).2 Qyz hQyz with
                ⟨_, _, ht⟩ | ⟨_, hs, _⟩
              · rw [← hH_tgt] at ht; exact ht ▸ H.tgt_mem_vertices hQyz_H
              · rw [← hH_src] at hs; exact hs ▸ H.src_mem_vertices hQyz_H
        have hH_wconn : H.IsWeaklyConnected := by
          rw [H.isWeaklyConnected_iff, hH_verts]
          refine ⟨⟨x, by simp⟩, fun u hu v hv ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact H.weakReach_refl _
          · exact hr_xy
          · exact H.weakReach_symm hr_zx
          · exact H.weakReach_symm hr_xy
          · exact H.weakReach_refl _
          · exact hr_yz
          · exact hr_zx
          · exact H.weakReach_symm hr_yz
          · exact H.weakReach_refl _
        let dirEdges : α → α → Finset (List (List α)) :=
          fun u v ↦ H.edges.filter fun e ↦ H.src e = u ∧ H.tgt e = v
        have hdir_le1 : ∀ u v : α, u ≠ v → (dirEdges u v).card ≤ 1 := by
          intro u v huv
          rw [Finset.card_le_one]
          intro e₁ h1 e₂ h2
          obtain ⟨he₁, hs₁, ht₁⟩ := Finset.mem_filter.mp h1
          obtain ⟨he₂, hs₂, ht₂⟩ := Finset.mem_filter.mp h2
          have hroot_bundle : ∀ a' b' e, e ∈ D.bundle {a', b'} ∪ D.bundleLoops {a', b'} →
              H.src e = u → H.tgt e = v →
              trailVertex D.a₀ e 0 = [u, v] ∧ (deBruijnSubgraph 3 S).IsClosedTrail e ∧ e ∈ D.C := by
            intro a' b' e he hs ht
            rw [hH_src] at hs; rw [hH_tgt] at ht
            rcases Finset.mem_union.mp he with hb | hl
            · have hcl' := (D.mem_bundle_iff.mp hb).2.1
              have hC' := (D.mem_cStar_iff.mp (D.mem_bundle_iff.mp hb).1).1
              rcases (D.bundle_card_le_two (a := a') (b := b') hS).2 e hb with
                ⟨hr, hs', ht'⟩ | ⟨hr, hs', ht'⟩
              · exact ⟨by rw [hr, hs'.symm.trans hs, ht'.symm.trans ht], hcl', hC'⟩
              · exact ⟨by rw [hr, hs'.symm.trans hs, ht'.symm.trans ht], hcl', hC'⟩
            · exfalso
              rcases D.bundleLoops_subset hS e hl with rfl | rfl
              · have hu : a' = u := by simpa using hs
                have hv : a' = v := by simpa using ht
                exact huv (hu.symm.trans hv)
              · have hu : b' = u := by simpa using hs
                have hv : b' = v := by simpa using ht
                exact huv (hu.symm.trans hv)
          have hroot_uv : ∀ e ∈ H.edges, H.src e = u → H.tgt e = v →
              trailVertex D.a₀ e 0 = [u, v] ∧ (deBruijnSubgraph 3 S).IsClosedTrail e ∧ e ∈ D.C := by
            intro e he hs ht
            rcases hH_edges_sub e he with rfl | h1' | h2' | h3'
            · exact ⟨by rw [trailVertex_eq, hs.symm.trans hP_st.1, ht.symm.trans hP_st.2],
                hcl, hPC⟩
            · exact hroot_bundle x y e h1' hs ht
            · exact hroot_bundle y z e h2' hs ht
            · exact hroot_bundle z x e h3' hs ht
          obtain ⟨hr₁, hcl₁, hC₁⟩ := hroot_uv e₁ he₁ hs₁ ht₁
          obtain ⟨hr₂, _, hC₂⟩ := hroot_uv e₂ he₂ hs₂ ht₂
          exact D.root_injOn_closed hS hC₁ hC₂ hcl₁ (hr₁.trans hr₂.symm)
        have hout_eq : ∀ u ∈ ({x, y, z} : Finset α),
            H.outDeg u = (dirEdges u x).card + (dirEdges u y).card + (dirEdges u z).card := by
          intro u _
          rw [H.outDeg_eq_card_filter]
          have hpart : (H.edges.filter fun e ↦ H.src e = u) =
              dirEdges u x ∪ dirEdges u y ∪ dirEdges u z := by
            ext e
            simp only [dirEdges, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨he, hsu⟩
              have ht : H.tgt e ∈ ({x, y, z} : Finset α) := hH_verts ▸ H.tgt_mem_vertices he
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with h | h | h
              · exact Or.inl (Or.inl ⟨he, hsu, h⟩)
              · exact Or.inl (Or.inr ⟨he, hsu, h⟩)
              · exact Or.inr ⟨he, hsu, h⟩
            · rintro ((⟨he, hsu, _⟩ | ⟨he, hsu, _⟩) | ⟨he, hsu, _⟩) <;> exact ⟨he, hsu⟩
          have hd_xy : Disjoint (dirEdges u x) (dirEdges u y) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact hxy ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
          have hd_z : Disjoint (dirEdges u x ∪ dirEdges u y) (dirEdges u z) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact hzx.symm
                ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
            · exact hyz ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
          rw [hpart, Finset.card_union_of_disjoint hd_z, Finset.card_union_of_disjoint hd_xy]
        have hin_eq : ∀ v ∈ ({x, y, z} : Finset α),
            H.inDeg v = (dirEdges x v).card + (dirEdges y v).card + (dirEdges z v).card := by
          intro v _
          rw [H.inDeg_eq_card_filter]
          have hpart : (H.edges.filter fun e ↦ H.tgt e = v) =
              dirEdges x v ∪ dirEdges y v ∪ dirEdges z v := by
            ext e
            simp only [dirEdges, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨he, htv⟩
              have hs : H.src e ∈ ({x, y, z} : Finset α) := hH_verts ▸ H.src_mem_vertices he
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with h | h | h
              · exact Or.inl (Or.inl ⟨he, h, htv⟩)
              · exact Or.inl (Or.inr ⟨he, h, htv⟩)
              · exact Or.inr ⟨he, h, htv⟩
            · rintro ((⟨he, _, htv⟩ | ⟨he, _, htv⟩) | ⟨he, _, htv⟩) <;> exact ⟨he, htv⟩
          have hd_xy : Disjoint (dirEdges x v) (dirEdges y v) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact hxy ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
          have hd_z : Disjoint (dirEdges x v ∪ dirEdges y v) (dirEdges z v) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases Finset.mem_union.mp h1 with h1 | h1
            · exact hzx.symm
                ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
            · exact hyz ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
          rw [hpart, Finset.card_union_of_disjoint hd_z, Finset.card_union_of_disjoint hd_xy]
        have hpos_le2 : H.posImbalance ≤ 2 := by
          rw [H.posImbalance_eq_sum, hH_verts]
          rw [Finset.sum_insert (by simp [hxy, hzx.symm]),
            Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
          rw [hout_eq x (by simp), hin_eq x (by simp),
            hout_eq y (by simp), hin_eq y (by simp),
            hout_eq z (by simp), hin_eq z (by simp)]
          have h1 := hdir_le1 x y hxy
          have h2 := hdir_le1 y x hxy.symm
          have h3 := hdir_le1 y z hyz
          have h4 := hdir_le1 z y hyz.symm
          have h5 := hdir_le1 z x hzx
          have h6 := hdir_le1 x z hzx.symm
          omega
        rw [H.trailCoverNum_of_isWeaklyConnected hH_wconn ⟨P, hP_H⟩]
        omega

end

end Papers.arxiv_2608_20018
