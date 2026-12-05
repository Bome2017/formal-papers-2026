module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonglei Chen, Yan Cao, "Decomposing
   multigraphs into two Class I subgraphs with prescribed maximum degrees", arXiv:2610.21097,
   https://arxiv.org/abs/2610.21097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21097.MinimumColorClass

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Blocker Elimination and Main Decomposition Theorem

This module completes the proof of the main multigraph edge-decomposition theorem and Cao et al.'s
conjecture via Kempe-chain blocker elimination, together with concrete intended-domain
non-vacuity witnesses, under standard Lean axioms.

## Main declarations

1. **Blocker elimination setup and Kempe-chain elimination**:
   - `Papers.arxiv_2610_21097.lastColor_mem_missingColors_of_maxIncidenceCount`
   - `Papers.arxiv_2610_21097.blocker_sdiff_card_le`
   - `Papers.arxiv_2610_21097.exists_mem_missingColors_sdiff_of_inter_nonempty`
   - `Papers.arxiv_2610_21097.exists_blockerFree_coloring`

2. **Main theorem and Cao et al.'s conjecture**:
   - `Papers.arxiv_2610_21097.mainTheorem_le`
   - `Papers.arxiv_2610_21097.mainTheorem`
   - `Papers.arxiv_2610_21097.cao_conjecture`

3. **Concrete intended-domain non-vacuity witnesses**:
   - `Papers.arxiv_2610_21097.witness_mainTheorem_fatTriangle_three_three`
   - `Papers.arxiv_2610_21097.witness_mainTheorem_fatTriangle_two_four`
   - `Papers.arxiv_2610_21097.witness_mainTheorem_banana_k_zero`

## Source correspondence

Corresponds to `conjecture_4_1_26_10_14.tex` (`arXiv:2610.21097`):
- Section 2:
  `lastColor_mem_missingColors_of_maxIncidenceCount`, `blocker_sdiff_card_le`, and
  `exists_mem_missingColors_sdiff_of_inter_nonempty`.
- Section 2: `exists_blockerFree_coloring`.
- Section 3: `mainTheorem_le` and `mainTheorem`.
- Section 1: `cao_conjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set
open scoped Graph

namespace Papers.arxiv_2610_21097

/-! ### 1. Blocker Setup and Elimination -/

section BlockerElimination

private lemma exists_inc_of_notMem_missingColors {α β : Type*} {G : Graph α β} {r : ℕ}
    {θ : G.EdgeColoring (Fin r)} {v : α} {c : Fin r} (hc : c ∉ missingColors G θ v) :
    ∃ e : E(G), G.Inc e v ∧ θ e = c := by
  rw [mem_missingColors, not_forall] at hc
  obtain ⟨e, he⟩ := hc
  rw [not_imp, not_ne_iff] at he
  exact ⟨e, he⟩

/-- In a minimal counterexample coloring `φ`, every maximum-degree vertex `z` misses the last
color `lastColor (G.maxIncidenceCount + k) hr`. -/
theorem lastColor_mem_missingColors_of_maxIncidenceCount {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hq : 0 < q) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hqΔ : q ≤ G.maxIncidenceCount) (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {z : α} (hz : G.incidenceCount z = G.maxIncidenceCount) :
    lastColor (G.maxIncidenceCount + k) hr ∈ missingColors G φ z := by
  by_contra hnot
  obtain ⟨e, hez, hcol⟩ := exists_inc_of_notMem_missingColors hnot
  have he : e ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr) :=
    (mem_colorClassFinset G φ _ e).mpr hcol
  have hle := incidenceCount_le_sub_one_of_mem_minClass G hk hpq hpq_le hno hr φ hmin he hez
  omega

/-- Blocker counting inequality: for any admissible coloring `θ` agreeing with `φ` on the last
color class and on missing colors at `u` and `v` while missing the last color at `z`, the number
of colors missing at `v` but present at `z` exceeds the number of common missing colors of `u`
and `z` by at least `2`. -/
theorem blocker_sdiff_card_le {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hq : 0 < q) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hqΔ : q ≤ G.maxIncidenceCount) (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {u v z : α} (hlink : G.IsLink e₀ u v) (hz : G.incidenceCount z = G.maxIncidenceCount)
    (θ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hθ_class : colorClassFinset G θ (lastColor (G.maxIncidenceCount + k) hr) =
      colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    (hθ_u : missingColors G θ u = missingColors G φ u)
    (hθ_v : missingColors G θ v = missingColors G φ v)
    (hθ_z : lastColor (G.maxIncidenceCount + k) hr ∈ missingColors G θ z) :
    (missingColors G φ u ∩ missingColors G θ z).card + 2 ≤
      (missingColors G φ v \ missingColors G θ z).card := by
  classical
  let r := G.maxIncidenceCount + k
  let last := lastColor r hr
  let A := missingColors G φ u
  let B := missingColors G φ v
  let Z := missingColors G θ z
  have hcard_θ : (colorClassFinset G θ last).card = (colorClassFinset G φ last).card := by
    rw [hθ_class]
  have he₀_θ : e₀ ∈ colorClassFinset G θ last := hθ_class ▸ he₀
  obtain ⟨hdisj_θ, _, _⟩ := minClass_rigidity G hr hmin hcard_θ he₀_θ hlink
  have hdisj_uv : Disjoint A B := by
    dsimp only [A, B]
    rw [← hθ_u, ← hθ_v]
    exact hdisj_θ
  have hθe₀ : θ e₀ = last := (mem_colorClassFinset G θ _ e₀).mp he₀_θ
  have hlast_u : last ∉ A := by
    dsimp only [A]
    rw [← hθ_u, mem_missingColors, not_forall]
    exact ⟨e₀, fun h ↦ h hlink.inc_left hθe₀⟩
  have hlast_v : last ∉ B := by
    dsimp only [B]
    rw [← hθ_v, mem_missingColors, not_forall]
    exact ⟨e₀, fun h ↦ h hlink.inc_right hθe₀⟩
  have hsub : (A ∩ Z) ∪ (B ∩ Z) ⊆ Z.erase last := by
    intro c hc
    rw [Finset.mem_erase, ne_eq]
    rcases Finset.mem_union.mp hc with hcA | hcB
    · obtain ⟨hcA', hcZ⟩ := Finset.mem_inter.mp hcA
      exact ⟨fun h ↦ hlast_u (h ▸ hcA'), hcZ⟩
    · obtain ⟨hcB', hcZ⟩ := Finset.mem_inter.mp hcB
      exact ⟨fun h ↦ hlast_v (h ▸ hcB'), hcZ⟩
  have hdisj_AZ_BZ : Disjoint (A ∩ Z) (B ∩ Z) :=
    hdisj_uv.mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard_union : (A ∩ Z).card + (B ∩ Z).card ≤ Z.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_AZ_BZ, ← Finset.card_erase_of_mem hθ_z]
    exact Finset.card_le_card hsub
  have hv_deg : G.incidenceCount v ≤ q - 1 :=
    incidenceCount_le_sub_one_of_mem_minClass G hk hpq hpq_le hno hr φ hmin he₀ hlink.inc_right
  have hsum_v : B.card + G.incidenceCount v = r :=
    card_missingColors_add_incidenceCount G φ v
  have hsum_z : Z.card + G.incidenceCount z = r :=
    card_missingColors_add_incidenceCount G θ z
  have hsdiff_add : (B \ Z).card + (B ∩ Z).card = B.card :=
    Finset.card_sdiff_add_card_inter B Z
  dsimp only [A, B, Z, r] at hcard_union hsum_v hsum_z hsdiff_add ⊢
  omega

/-- If an admissible coloring `θ` shares at least one missing color between `u` and `z`, then
there is a color missing at `v` under `φ` that is present at `z` under `θ`. -/
theorem exists_mem_missingColors_sdiff_of_inter_nonempty {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hq : 0 < q) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hqΔ : q ≤ G.maxIncidenceCount) (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {u v z : α} (hlink : G.IsLink e₀ u v) (hz : G.incidenceCount z = G.maxIncidenceCount)
    (θ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hθ_class : colorClassFinset G θ (lastColor (G.maxIncidenceCount + k) hr) =
      colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    (hθ_u : missingColors G θ u = missingColors G φ u)
    (hθ_v : missingColors G θ v = missingColors G φ v)
    (hθ_z : lastColor (G.maxIncidenceCount + k) hr ∈ missingColors G θ z)
    (hne : (missingColors G φ u ∩ missingColors G θ z).Nonempty) :
    (missingColors G φ v \ missingColors G θ z).Nonempty := by
  have hle := blocker_sdiff_card_le G hk hq hpq hpq_le hqΔ hno hr φ hmin he₀ hlink hz θ
    hθ_class hθ_u hθ_v hθ_z
  have hpos : 0 < (missingColors G φ u ∩ missingColors G θ z).card := Finset.card_pos.mpr hne
  exact Finset.card_pos.mp (by omega)

/-- Blocker elimination: starting from a minimal counterexample coloring `φ` with `e₀` of the last
color linking `u` and `v`, and a maximum-degree vertex `z`, repeated Kempe swaps at `z` eliminate
all common missing colors between `u` and `z` while preserving the last color class and missing
colors at `u` and `v`. -/
theorem exists_blockerFree_coloring {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hq : 0 < q) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hqΔ : q ≤ G.maxIncidenceCount) (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {u v z : α} (hlink : G.IsLink e₀ u v) (hz : G.incidenceCount z = G.maxIncidenceCount) :
    ∃ ψ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)),
      colorClassFinset G ψ (lastColor (G.maxIncidenceCount + k) hr) =
        colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr) ∧
      missingColors G ψ u = missingColors G φ u ∧
      missingColors G ψ v = missingColors G φ v ∧
      lastColor (G.maxIncidenceCount + k) hr ∈ missingColors G ψ z ∧
      Disjoint (missingColors G φ u) (missingColors G ψ z) := by
  classical
  let r := G.maxIncidenceCount + k
  let last := lastColor r hr
  let A := missingColors G φ u
  let B := missingColors G φ v
  let Admissible : G.EdgeColoring (Fin r) → Prop := fun θ ↦
    colorClassFinset G θ last = colorClassFinset G φ last ∧
      missingColors G θ u = A ∧ missingColors G θ v = B ∧ last ∈ missingColors G θ z
  have hstep : ∀ n : ℕ, ∀ θ : G.EdgeColoring (Fin r),
      Admissible θ → (A ∩ missingColors G θ z).card = n →
      ∃ ψ : G.EdgeColoring (Fin r), Admissible ψ ∧ Disjoint A (missingColors G ψ z) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro θ hθ hcard
      rcases Finset.eq_empty_or_nonempty (A ∩ missingColors G θ z) with hempty | hne
      · exact ⟨θ, hθ, Finset.disjoint_iff_inter_eq_empty.mpr hempty⟩
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨haA, haZ⟩ := Finset.mem_inter.mp ha
        obtain ⟨b, hb⟩ := exists_mem_missingColors_sdiff_of_inter_nonempty G hk hq hpq hpq_le hqΔ
          hno hr φ hmin he₀ hlink hz θ hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2 ⟨a, ha⟩
        obtain ⟨hbB, hbZ⟩ := Finset.mem_sdiff.mp hb
        have hcard_θ : (colorClassFinset G θ last).card = (colorClassFinset G φ last).card := by
          rw [hθ.1]
        have he₀_θ : e₀ ∈ colorClassFinset G θ last := hθ.1 ▸ he₀
        obtain ⟨hdisj_θ, _, hreach_θ⟩ := minClass_rigidity G hr hmin hcard_θ he₀_θ hlink
        have ha_θu : a ∈ missingColors G θ u := hθ.2.1 ▸ haA
        have hb_θv : b ∈ missingColors G θ v := hθ.2.2.1 ▸ hbB
        have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_θ ha_θu (h ▸ hb_θv)
        have huv_ne : u ≠ v := hlink.ne
        have hreach_uv : (G.colorPairSubgraph θ a b).Reachable u v :=
          hreach_θ a ha_θu b hb_θv
        have hzu : z ≠ u := by
          rintro rfl
          have hu_deg := incidenceCount_le_sub_one_of_mem_minClass G hk hpq hpq_le hno hr φ
            hmin he₀ hlink.inc_left
          omega
        have hzv : z ≠ v := fun h ↦ hbZ (h ▸ hb_θv)
        have hnreach_vz : ¬ (G.colorPairSubgraph θ a b).Reachable z v := by
          intro hzv_reach
          have hvu_reach : (G.colorPairSubgraph θ b a).Reachable v u := by
            rw [G.colorPairSubgraph_comm]
            exact hreach_uv.symm
          have hvz_reach : (G.colorPairSubgraph θ b a).Reachable v z := by
            rw [G.colorPairSubgraph_comm]
            exact hzv_reach.symm
          exact θ.not_reachable_of_missing hab.symm huv_ne.symm hvu_reach
            ((mem_missingColors G θ v b).mp hb_θv) hzv hzu
            ((mem_missingColors G θ z a).mp haZ) ((mem_missingColors G θ u a).mp ha_θu)
            hvz_reach
        have hnreach_uz : ¬ (G.colorPairSubgraph θ a b).Reachable z u :=
          fun hzu_reach ↦ hnreach_vz (hzu_reach.trans hreach_uv)
        let θ' := θ.kempeSwapComponent a b z
        have hθe₀ : θ e₀ = last := (mem_colorClassFinset G θ _ e₀).mp he₀_θ
        have ha_last : a ≠ last :=
          fun h ↦ (mem_missingColors G θ u a).mp ha_θu e₀ hlink.inc_left (hθe₀.trans h.symm)
        have hb_last : b ≠ last :=
          fun h ↦ (mem_missingColors G θ v b).mp hb_θv e₀ hlink.inc_right (hθe₀.trans h.symm)
        have hθ'_class : colorClassFinset G θ' last = colorClassFinset G φ last := by
          rw [← hθ.1]
          ext e
          simp only [mem_colorClassFinset]
          exact Set.ext_iff.mp
            (θ.kempeSwapComponent_colorClass_eq_of_ne a b z ha_last.symm hb_last.symm) e
        have hθ'_u : missingColors G θ' u = A := by
          rw [← hθ.2.1]
          ext c
          simp only [mem_missingColors]
          exact θ.kempeSwapComponent_missing_of_not_reachable a b hnreach_uz c
        have hθ'_v : missingColors G θ' v = B := by
          rw [← hθ.2.2.1]
          ext c
          simp only [mem_missingColors]
          exact θ.kempeSwapComponent_missing_of_not_reachable a b hnreach_vz c
        have hθ'_z : last ∈ missingColors G θ' z := by
          rw [mem_missingColors,
            θ.kempeSwapComponent_missing_of_ne a b z z ha_last.symm hb_last.symm]
          exact (mem_missingColors G θ z last).mp hθ.2.2.2
        have hθ' : Admissible θ' := ⟨hθ'_class, hθ'_u, hθ'_v, hθ'_z⟩
        obtain ⟨eb, heb, hθeb⟩ := exists_inc_of_notMem_missingColors hbZ
        have hzV : z ∈ V(G) := heb.vertex_mem
        have hθ'eb : θ' eb = a :=
          θ.kempeSwapComponent_apply_of_inc_reachable_right a b heb
            (Graph.Reachable.refl hzV) hθeb
        have ha_not_θ' : a ∉ missingColors G θ' z := by
          rw [mem_missingColors, not_forall]
          exact ⟨eb, fun h ↦ h heb hθ'eb⟩
        have hsub : A ∩ missingColors G θ' z ⊆ (A ∩ missingColors G θ z).erase a := by
          intro c hc
          obtain ⟨hcA, hcθ'⟩ := Finset.mem_inter.mp hc
          have hca : c ≠ a := fun h ↦ ha_not_θ' (h ▸ hcθ')
          have hcb : c ≠ b := fun h ↦
            Finset.disjoint_left.mp hdisj_θ (hθ.2.1 ▸ hcA) (h ▸ hb_θv)
          have hcθ : c ∈ missingColors G θ z := by
            rw [mem_missingColors, ← θ.kempeSwapComponent_missing_of_ne a b z z hca hcb]
            exact (mem_missingColors G θ' z c).mp hcθ'
          exact Finset.mem_erase.mpr ⟨hca, Finset.mem_inter.mpr ⟨hcA, hcθ⟩⟩
        have hcard_lt : (A ∩ missingColors G θ' z).card < n := by
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha, hcard] at hle
          have hpos : 0 < (A ∩ missingColors G θ z).card := Finset.card_pos.mpr ⟨a, ha⟩
          omega
        exact ih (A ∩ missingColors G θ' z).card hcard_lt θ' hθ' rfl
  have hφ_last : last ∈ missingColors G φ z :=
    lastColor_mem_missingColors_of_maxIncidenceCount G hk hq hpq hpq_le hqΔ hno hr φ hmin hz
  have hφ : Admissible φ := ⟨rfl, rfl, rfl, hφ_last⟩
  obtain ⟨ψ, hψ, hdisj⟩ := hstep (A ∩ missingColors G φ z).card φ hφ rfl
  exact ⟨ψ, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2, hdisj⟩

end BlockerElimination

/-! ### 2. Main Theorem and Cao et al.'s Conjecture -/

section MainTheorem

private lemma reindex_decomp {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {r p q : ℕ} (hr : p + q = r)
    (θ : G.EdgeColoring (Fin r)) {x y : α}
    (hdisj : Disjoint (missingColors G θ x) (missingColors G θ y))
    (hx : p ≤ G.incidenceCount x) (hy : q ≤ G.incidenceCount y) :
    HasClassOneDecomp G p q := by
  let equiv := finCongr hr.symm
  let ψ : G.EdgeColoring (Fin (p + q)) := G.lineGraph.recolorOfEquiv equiv θ
  have hdisj' : Disjoint (missingColors G ψ x) (missingColors G ψ y) := by
    rw [Finset.disjoint_left]
    intro c hcx hcy
    rw [mem_missingColors] at hcx hcy
    have hcx' : equiv.symm c ∈ missingColors G θ x := by
      rw [mem_missingColors]
      intro e hex hcol
      exact hcx e hex (by simp [ψ, equiv, hcol])
    have hcy' : equiv.symm c ∈ missingColors G θ y := by
      rw [mem_missingColors]
      intro e hey hcol
      exact hcy e hey (by simp [ψ, equiv, hcol])
    exact Finset.disjoint_left.mp hdisj hcx' hcy'
  exact exists_classOne_decomp_of_disjoint_missingColors G ψ hdisj' hx hy

/-- Ordered case (`p ≤ q`) of the main decomposition theorem: every finite loopless multigraph `G`
with `χ'(G) = Δ(G) + k`, `p, q > 0`, `p + q = Δ(G) + k`, and `p ≤ q ≤ Δ(G)` admits a Class I
spanning decomposition with maximum degrees `(p, q)`. -/
theorem mainTheorem_le
    {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless]
    {k p q : ℕ}
    (hχ : G.lineGraph.chromaticNumber = ((G.maxIncidenceCount + k : ℕ) : ℕ∞))
    (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = G.maxIncidenceCount + k)
    (hpq_le : p ≤ q) (hqΔ : q ≤ G.maxIncidenceCount) :
    HasClassOneDecomp G p q := by
  classical
  by_cases hk0 : k = 0
  · subst k
    rw [add_zero] at hχ hpq
    exact exists_classOne_decomp_of_chi_eq_maxIncidenceCount G hχ hp hq hpq
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_contra hno
    have hr : 0 < G.maxIncidenceCount + k := by omega
    obtain ⟨φ, hmin⟩ := exists_isMinLastColorClass G hr hχ
    obtain ⟨e₀, he₀⟩ := colorClassFinset_nonempty_of_chromaticNumber G hr hχ
    obtain ⟨u₀, v₀, hlink₀⟩ := G.exists_isLink_of_mem_edgeSet e₀.2
    have hneV : V(G).Nonempty := ⟨u₀, hlink₀.left_mem⟩
    obtain ⟨z, _, hz'⟩ := (hneV.image G.incidenceCount).csSup_mem
      ((Set.finite_coe_iff.mp ‹Finite V(G)›).image G.incidenceCount)
    have hz : G.incidenceCount z = G.maxIncidenceCount := hz'.trans G.maxIncidenceCount_def.symm
    obtain ⟨u, v, hlink, huv⟩ :
        ∃ u v : α, G.IsLink e₀ u v ∧ G.incidenceCount u ≤ G.incidenceCount v :=
      (le_total (G.incidenceCount u₀) (G.incidenceCount v₀)).elim
        (fun h ↦ ⟨u₀, v₀, hlink₀, h⟩) (fun h ↦ ⟨v₀, u₀, hlink₀.symm, h⟩)
    have hu_ge : p + 2 ≤ G.incidenceCount u :=
      (incidenceCount_bounds_of_mem_minClass G hk hpq hpq_le hno hr φ hmin he₀ hlink huv).1
    obtain ⟨ψ, _, hψ_u, _, _, hψ_disj⟩ :=
      exists_blockerFree_coloring G hk hq hpq hpq_le hqΔ hno hr φ hmin he₀ hlink hz
    have hdisj_uz : Disjoint (missingColors G ψ u) (missingColors G ψ z) := hψ_u ▸ hψ_disj
    exact hno (reindex_decomp G hpq ψ hdisj_uz (by omega) (by omega))

/-- **Main Theorem**: every finite loopless multigraph `G` with `χ'(G) = Δ(G) + k`, positive
integers `p, q` satisfying `p + q = Δ(G) + k` and `p, q ≤ Δ(G)`, admits an edge decomposition
`E(G) = E(H_p) ∪ E(H_q)` into two edge-disjoint spanning Class I subgraphs with `Δ(H_p) = p` and
`Δ(H_q) = q`. -/
theorem mainTheorem
    {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless]
    {k p q : ℕ}
    (hχ : G.lineGraph.chromaticNumber = ((G.maxIncidenceCount + k : ℕ) : ℕ∞))
    (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = G.maxIncidenceCount + k)
    (hpΔ : p ≤ G.maxIncidenceCount) (hqΔ : q ≤ G.maxIncidenceCount) :
    HasClassOneDecomp G p q := by
  rcases le_total p q with hpq_le | hqp_le
  · exact mainTheorem_le G hχ hp hq hpq hpq_le hqΔ
  · exact (hasClassOneDecomp_comm G p q).mpr
      (mainTheorem_le G hχ hq hp (add_comm p q ▸ hpq) hqp_le hpΔ)

/-- **Conjecture of Cao et al.**: every finite loopless multigraph `G` with `χ'(G) = Δ(G) + k` and
positive integers `p, q ≤ Δ(G)` summing to `Δ(G) + k` decomposes into two edge-disjoint Class I
subgraphs `H₁, H₂ ≤ G` with `Δ(H₁) = p` and `Δ(H₂) = q`. -/
theorem cao_conjecture
    {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless]
    {k p q : ℕ}
    (hχ : G.lineGraph.chromaticNumber = ((G.maxIncidenceCount + k : ℕ) : ℕ∞))
    (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = G.maxIncidenceCount + k)
    (hpΔ : p ≤ G.maxIncidenceCount) (hqΔ : q ≤ G.maxIncidenceCount) :
    ∃ H₁ H₂ : Graph α β,
      H₁ ≤ G ∧ H₂ ≤ G ∧
      Disjoint E(H₁) E(H₂) ∧ E(H₁) ∪ E(H₂) = E(G) ∧
      H₁.IsClassOne ∧ H₂.IsClassOne ∧
      H₁.maxIncidenceCount = p ∧ H₂.maxIncidenceCount = q := by
  obtain ⟨H₁, H₂, h1s, h2s, hdisj, hunion, hc1, hc2, hd1, hd2⟩ :=
    mainTheorem G hχ hp hq hpq hpΔ hqΔ
  exact ⟨H₁, H₂, h1s.le, h2s.le, hdisj, hunion, hc1, hc2, hd1, hd2⟩

end MainTheorem

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness on the Class II multigraph `Graph.fatTriangle` (`Δ = 4`, `χ' = 6`, `k = 2`)
with balanced target degrees `p = 3` and `q = 3`. -/
theorem witness_mainTheorem_fatTriangle_three_three :
    HasClassOneDecomp Graph.fatTriangle 3 3 := by
  have hχ : Graph.fatTriangle.lineGraph.chromaticNumber =
      ((Graph.fatTriangle.maxIncidenceCount + 2 : ℕ) : ℕ∞) := by
    rw [Graph.chromaticNumber_lineGraph_fatTriangle, Graph.fatTriangle_shannon_sharp.1]
    decide
  have hpq : 3 + 3 = Graph.fatTriangle.maxIncidenceCount + 2 := by
    rw [Graph.fatTriangle_shannon_sharp.1]
  have hpΔ : 3 ≤ Graph.fatTriangle.maxIncidenceCount := by
    rw [Graph.fatTriangle_shannon_sharp.1]
    decide
  exact mainTheorem Graph.fatTriangle hχ (by decide) (by decide) hpq hpΔ hpΔ

/-- Non-vacuity witness on the Class II multigraph `Graph.fatTriangle` (`Δ = 4`, `χ' = 6`, `k = 2`)
with unbalanced target degrees `p = 2` and `q = 4`. -/
theorem witness_mainTheorem_fatTriangle_two_four :
    HasClassOneDecomp Graph.fatTriangle 2 4 := by
  have hχ : Graph.fatTriangle.lineGraph.chromaticNumber =
      ((Graph.fatTriangle.maxIncidenceCount + 2 : ℕ) : ℕ∞) := by
    rw [Graph.chromaticNumber_lineGraph_fatTriangle, Graph.fatTriangle_shannon_sharp.1]
    decide
  have hpq : 2 + 4 = Graph.fatTriangle.maxIncidenceCount + 2 := by
    rw [Graph.fatTriangle_shannon_sharp.1]
  have hpΔ : 2 ≤ Graph.fatTriangle.maxIncidenceCount := by
    rw [Graph.fatTriangle_shannon_sharp.1]
    decide
  have hqΔ : 4 ≤ Graph.fatTriangle.maxIncidenceCount := by
    rw [Graph.fatTriangle_shannon_sharp.1]
  exact mainTheorem Graph.fatTriangle hχ (by decide) (by decide) hpq hpΔ hqΔ

/-- Non-vacuity witness on a `k = 0` Class I multigraph (the 2-vertex dipole with 2 parallel
edges, `Δ = 2`, `χ' = 2`) with target degrees `p = 1` and `q = 1`. -/
theorem witness_mainTheorem_banana_k_zero :
    let G : Graph (Fin 2) (Fin 2 × Fin 2) :=
      (Graph.banana 0 1 Set.univ).restrict {e : Fin 2 × Fin 2 | e.1 = 0}
    HasClassOneDecomp G 1 1 := by
  dsimp only
  let G : Graph (Fin 2) (Fin 2 × Fin 2) :=
    (Graph.banana 0 1 Set.univ).restrict {e : Fin 2 × Fin 2 | e.1 = 0}
  have : G.Loopless := ⟨fun e x hx ↦ by simp [G] at hx⟩
  obtain ⟨hmax, hc1⟩ := Graph.isClassOne_banana_fin_two
  change G.maxIncidenceCount = 2 at hmax
  change G.IsClassOne at hc1
  have hχ : G.lineGraph.chromaticNumber = ((G.maxIncidenceCount + 0 : ℕ) : ℕ∞) := by
    simpa [Graph.isClassOne_iff] using hc1
  have hpq : 1 + 1 = G.maxIncidenceCount + 0 := by rw [hmax]
  have hpΔ : 1 ≤ G.maxIncidenceCount := by rw [hmax]; decide
  exact mainTheorem G hχ (by decide) (by decide) hpq hpΔ hpΔ

end NonVacuityWitnesses

end Papers.arxiv_2610_21097
