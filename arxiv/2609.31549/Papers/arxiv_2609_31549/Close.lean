module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.RetreatTermination

/-!
# Stage 3 Switch Insertion, Invariant Lemma `(Z1)`–`(Z4)`, and Proper `2`-Coloring

Formalizes Stage 3 of the shift-chain `2`-coloring algorithm (`posOneEdges`, `closeNext`,
`closeSwitches`, `closeColoring`, `closeActiveEdge`, `closeActiveWall`), proves all four
invariants `(Z1)`–`(Z4)` of `\label{lem:inv_23_close}`, establishes termination `t₂^* ≤ n - 1`
(`t₂^* < n` when `1 ≤ n`), and proves `finalColoring hH` is a proper `2`-coloring.

## Main declarations

- **Stage 3 definitions and active step**: `posOneEdges`, `closeNext`, `closeSwitches`,
  `closeColoring`, `closeActiveEdge`, `closeActiveWall`.
- **Stage 3 invariants `(Z1)`–`(Z4)` and termination (`t₂^* < n`)**:
  `closeColoring_isWellSpread_three`, `monochromaticEdges_closeColoring_ssubset`,
  `isPosEdge_one_and_lt_of_mem_mono_close`, `exists_retreatFinalWall_of_mem_closeSwitches`,
  `closeStepCount`, `closeStepCount_le`, `closeStepCount_lt`.
- **Terminal coloring and proper `2`-coloring**: `finalInsertedSwitches`, `finalColoring`,
  `monochromaticEdges_finalColoring_eq_empty`, `isProperColoring_finalColoring`.

## Source correspondence

Coverage of `main.tex`:
- Stage 3 switch insertion:
  `posOneEdges`, `closeNext`, `closeSwitches`, `closeColoring`, `closeActiveEdge`,
  `closeActiveWall`.
- Stage 3 invariant lemma `(Z1)`–`(Z4)`, termination `t₂^* < n`, and proper `2`-coloring
  (`\label{lem:inv_23_close}`, `\label{cond:inv_close_3blocks}`–
  `\label{cond:inv_close_new_structure}`): `closeColoring_isWellSpread_three`,
  `monochromaticEdges_closeColoring_ssubset`, `isPosEdge_one_and_lt_of_mem_mono_close`,
  `exists_retreatFinalWall_of_mem_closeSwitches`, `closeStepCount`, `closeStepCount_lt`,
  `isProperColoring_finalColoring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31549

open TauCeti (UniformHypergraph)
open scoped Finset

/-! ### Stage 3 definitions: `(2, 3)`-edges, switch insertion step, and active edge/wall -/

section Stage3Defs

variable {n : ℕ} (H : UniformHypergraph 4 (Fin n))

/-- The finset of hyperedges of `H` that are `(2, 3)`-edges (`p = 1`) under `c`. -/
@[expose]
def posOneEdges (c : Fin n → Bool) : Finset (Finset (Fin n)) := H.edges.filter (IsPosEdge H c 1)

lemma posOneEdges_def (c : Fin n → Bool) :
    posOneEdges H c = H.edges.filter (IsPosEdge H c 1) := rfl

@[simp, grind =]
theorem mem_posOneEdges_iff {H : UniformHypergraph 4 (Fin n)} {c : Fin n → Bool}
    {e : Finset (Fin n)} : e ∈ posOneEdges H c ↔ IsPosEdge H c 1 e := by
  rw [posOneEdges_def, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_edges, h⟩⟩

theorem posOneEdges_subset_edges (c : Fin n → Bool) : posOneEdges H c ⊆ H.edges :=
  Finset.filter_subset _ _

variable (hH : UniformChain.IsShiftChain H)

/-- One-step Stage 3 update: inserts `e₂⁺` immediately after the
third vertex of the `<_E`-minimal `(2, 3)`-edge `e`, or leaves `Z` unchanged if none exists. -/
@[expose]
noncomputable def closeNext (Z : Finset (Wall n)) : Finset (Wall n) :=
  let c := coloringOfSwitches (retreatFinalSwitches hH ∪ Z)
  let E23 := posOneEdges H c
  if hne : E23.Nonempty then
    let e := hH.minEdge E23 (posOneEdges_subset_edges H c) hne
    let he := (mem_posOneEdges_iff.mp (hH.minEdge_mem E23 _ hne)).1
    Z ∪ {wallAfter (e.orderEmbOfFin (H.edge_card e he) 2)}
  else Z

lemma closeNext_def (Z : Finset (Wall n)) :
    closeNext H hH Z =
      let c := coloringOfSwitches (retreatFinalSwitches hH ∪ Z)
      let E23 := posOneEdges H c
      if hne : E23.Nonempty then
        let e := hH.minEdge E23 (posOneEdges_subset_edges H c) hne
        let he := (mem_posOneEdges_iff.mp (hH.minEdge_mem E23 _ hne)).1
        Z ∪ {wallAfter (e.orderEmbOfFin (H.edge_card e he) 2)}
      else Z := rfl

/-- Stage 3 inserted switch finset `Z(t)`, starting from `Z(0) = ∅`. -/
@[expose]
noncomputable def closeSwitches : ℕ → Finset (Wall n)
  | 0 => ∅
  | t + 1 => closeNext H hH (closeSwitches t)

/-- Stage 3 two-coloring `\hat{c}_t = coloringOfSwitches (retreatFinalSwitches hH ∪ Z(t))`. -/
@[expose]
noncomputable def closeColoring (t : ℕ) : Fin n → Bool :=
  coloringOfSwitches (retreatFinalSwitches hH ∪ closeSwitches H hH t)

@[simp]
theorem closeSwitches_zero : closeSwitches H hH 0 = ∅ := rfl

theorem closeSwitches_succ (t : ℕ) :
    closeSwitches H hH (t + 1) = closeNext H hH (closeSwitches H hH t) := rfl

lemma closeColoring_def (t : ℕ) :
    closeColoring H hH t =
      coloringOfSwitches (retreatFinalSwitches hH ∪ closeSwitches H hH t) := rfl

@[simp]
theorem closeColoring_zero : closeColoring H hH 0 = retreatFinalColoring hH := by
  rw [closeColoring_def, closeSwitches_zero, Finset.union_empty]; rfl

/-- Minimal `(2, 3)`-edge `e(t)` in `closeColoring H hH t` when `(2, 3)`-edges remain. -/
@[expose]
noncomputable def closeActiveEdge (t : ℕ)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) : Finset (Fin n) :=
  hH.minEdge (posOneEdges H (closeColoring H hH t)) (posOneEdges_subset_edges H _) hne

lemma closeActiveEdge_def (t : ℕ) (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeActiveEdge H hH t hne =
      hH.minEdge (posOneEdges H (closeColoring H hH t)) (posOneEdges_subset_edges H _) hne := rfl

theorem closeActiveEdge_mem_posOneEdges (t : ℕ)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeActiveEdge H hH t hne ∈ posOneEdges H (closeColoring H hH t) := hH.minEdge_mem _ _ hne

theorem closeActiveEdge_isPosEdge (t : ℕ)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    IsPosEdge H (closeColoring H hH t) 1 (closeActiveEdge H hH t hne) :=
  mem_posOneEdges_iff.mp (closeActiveEdge_mem_posOneEdges H hH t hne)

theorem closeActiveEdge_mem_edges (t : ℕ)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeActiveEdge H hH t hne ∈ H.edges := (closeActiveEdge_isPosEdge H hH t hne).mem_edges

@[simp]
theorem card_closeActiveEdge (t : ℕ) (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    #(closeActiveEdge H hH t hne) = 4 := H.edge_card _ (closeActiveEdge_mem_edges H hH t hne)

theorem closeActiveEdge_le (t : ℕ) (hne : (posOneEdges H (closeColoring H hH t)).Nonempty)
    {f : Finset (Fin n)} (hf : f ∈ posOneEdges H (closeColoring H hH t)) :
    UniformChain.EdgeLe (closeActiveEdge H hH t hne) f
      (card_closeActiveEdge H hH t hne) (H.edge_card f (posOneEdges_subset_edges H _ hf)) :=
  hH.minEdge_le _ _ hne hf

/-- Newly inserted wall `\hat{z}(t) = e(t)₂⁺` at active Stage 3 step `t`. -/
@[expose]
noncomputable def closeActiveWall (t : ℕ)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) : Wall n :=
  wallAfter ((closeActiveEdge H hH t hne).orderEmbOfFin (card_closeActiveEdge H hH t hne) 2)

lemma closeActiveWall_def (t : ℕ) (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeActiveWall H hH t hne = wallAfter ((closeActiveEdge H hH t hne).orderEmbOfFin
      (card_closeActiveEdge H hH t hne) 2) := rfl

theorem closeSwitches_succ_of_eq_empty {t : ℕ}
    (hemp : posOneEdges H (closeColoring H hH t) = ∅) :
    closeSwitches H hH (t + 1) = closeSwitches H hH t :=
  dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hemp)

theorem closeSwitches_succ_of_nonempty {t : ℕ}
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeSwitches H hH (t + 1) = insert (closeActiveWall H hH t hne) (closeSwitches H hH t) := by
  rw [closeSwitches_succ, closeNext_def]
  change (if h : (posOneEdges H (closeColoring H hH t)).Nonempty then _ else _) = _
  rw [dite_eq_left hne, Finset.union_singleton]; rfl

theorem closeColoring_succ_of_eq_empty {t : ℕ}
    (hemp : posOneEdges H (closeColoring H hH t) = ∅) :
    closeColoring H hH (t + 1) = closeColoring H hH t := by
  rw [closeColoring_def, closeSwitches_succ_of_eq_empty H hH hemp, ← closeColoring_def]

theorem closeSwitches_subset_succ (t : ℕ) :
    closeSwitches H hH t ⊆ closeSwitches H hH (t + 1) := by
  by_cases hne : (posOneEdges H (closeColoring H hH t)).Nonempty
  · rw [closeSwitches_succ_of_nonempty H hH hne]; exact Finset.subset_insert _ _
  · rw [closeSwitches_succ_of_eq_empty H hH (Finset.not_nonempty_iff_eq_empty.mp hne)]

theorem closeSwitches_mono : Monotone (closeSwitches H hH) :=
  monotone_nat_of_le_succ (closeSwitches_subset_succ H hH)

end Stage3Defs

/-! ### Stage 3 invariant induction (`(Z1)`–`(Z4)`) -/

section Stage3Invariants

variable {n : ℕ} {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H)

private def Z3Prop (t : ℕ) : Prop :=
  ∀ {f : Finset (Fin n)}, f ∈ monochromaticEdges H (closeColoring H hH t) →
    IsPosEdge H (closeColoring H hH t) 1 f ∧ ∀ z ∈ closeSwitches H hH t, WallLtEdge z f

private def Z4Prop (t : ℕ) : Prop :=
  ∀ {z : Wall n}, z ∈ closeSwitches H hH t →
    ∃ j : ℕ, (1 ≤ j ∧ j ≤ greedyStepCount (by decide) hH) ∧
      ∃ v : Fin n, retreatFinalWall hH j = wallBefore v ∧
        z = wallAfter v ∧ z ≤ greedyWall (by decide) hH j

private lemma mem_edgeSwitches_close (t : ℕ) (f : Finset (Fin n)) (x : Wall n) :
    x ∈ edgeSwitches (closeColoring H hH t) f ↔
      (x ∈ retreatFinalSwitches hH ∨ x ∈ closeSwitches H hH t) ∧ EdgeContainsWall f x := by
  rw [closeColoring_def, edgeSwitches_coloringOfSwitches, Finset.mem_filter, Finset.mem_union]

private lemma edgeSwitches_close_subset_succ (t : ℕ) (f : Finset (Fin n)) :
    edgeSwitches (closeColoring H hH t) f ⊆
      edgeSwitches (closeColoring H hH (t + 1)) f := fun x hx ↦ by
  rw [mem_edgeSwitches_close] at hx ⊢
  exact ⟨hx.1.imp id fun h ↦ closeSwitches_subset_succ H hH t h, hx.2⟩

private lemma edgeSwitches_close_succ_eq_of_not {t : ℕ}
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) {f : Finset (Fin n)}
    (hnot : ¬ EdgeContainsWall f (closeActiveWall H hH t hne)) :
    edgeSwitches (closeColoring H hH (t + 1)) f = edgeSwitches (closeColoring H hH t) f := by
  ext x
  simp only [mem_edgeSwitches_close, closeSwitches_succ_of_nonempty H hH hne, Finset.mem_insert]
  exact ⟨fun ⟨hx, hc⟩ ↦ ⟨hx.elim Or.inl fun h ↦
      Or.inr (h.resolve_left fun hxeq ↦ hnot (hxeq ▸ hc)), hc⟩,
    fun ⟨hx, hc⟩ ↦ ⟨hx.elim Or.inl fun h ↦ Or.inr (Or.inr h), hc⟩⟩

private lemma mem_retreatFinalSwitches_of_le {m : ℕ} (hm1 : 1 ≤ m)
    (hms : m ≤ greedyStepCount (by decide) hH) :
    retreatFinalWall hH m ∈ retreatFinalSwitches hH :=
  mem_retreatSwitches_iff.mpr ⟨m, ⟨hm1, hms⟩, rfl⟩

private lemma not_edgeContainsWall_of_pair {t m : ℕ} {f : Finset (Fin n)} {u z : Wall n}
    (hp : edgeSwitches (closeColoring H hH (t + 1)) f = {u, z})
    (hm1 : 1 ≤ m) (hms : m ≤ greedyStepCount (by decide) hH)
    (hne1 : retreatFinalWall hH m ≠ u) (hne2 : retreatFinalWall hH m ≠ z) :
    ¬ EdgeContainsWall f (retreatFinalWall hH m) := fun hc ↦ by
  have hmem := (mem_edgeSwitches_close hH (t + 1) f _).mpr
    ⟨Or.inl (mem_retreatFinalSwitches_of_le hH hm1 hms), hc⟩
  rw [hp] at hmem; simp [hne1, hne2] at hmem

private lemma not_edgeContainsWall_retreat_pair {e : Finset (Fin n)} {u z : Wall n}
    (hp : edgeSwitches (retreatFinalColoring hH) e = {u, z}) {m : ℕ}
    (hm1 : 1 ≤ m) (hms : m ≤ greedyStepCount (by decide) hH)
    (hne1 : retreatFinalWall hH m ≠ u) (hne2 : retreatFinalWall hH m ≠ z) :
    ¬ EdgeContainsWall e (retreatFinalWall hH m) := fun hc ↦ by
  have hmem : retreatFinalWall hH m ∈ ({u, z} : Finset (Wall n)) := by
    rw [← hp, retreatFinalColoring_def, retreatColoring_def, edgeSwitches_coloringOfSwitches]
    exact Finset.mem_filter.mpr ⟨mem_retreatFinalSwitches_of_le hH hm1 hms, hc⟩
  simp [hne1, hne2] at hmem

private lemma not_edgeContainsWall_lt_of_left'' {f : Finset (Fin n)} (hc4 : #f = 4) {w : Wall n}
    (hn : ¬ EdgeContainsWall f w) (h3 : WallLtVertex w (f.orderEmbOfFin hc4 3)) :
    WallLtVertex w (f.orderEmbOfFin hc4 0) := by
  rcases (not_edgeContainsWall_iff (Finset.card_pos.mp (by rw [hc4]; decide))).mp hn with h | h
  · exact (wallLtEdge_iff_four hc4).mp h
  · exact absurd (((edgeLtWall_iff_four hc4).mp h).lt_of_wallLtVertex h3) (lt_irrefl _)

private lemma not_edgeContainsWall_gt_of_right'' {f : Finset (Fin n)} (hc4 : #f = 4) {w : Wall n}
    (hn : ¬ EdgeContainsWall f w) (h0 : VertexLtWall (f.orderEmbOfFin hc4 0) w) :
    VertexLtWall (f.orderEmbOfFin hc4 3) w := by
  rcases (not_edgeContainsWall_iff (Finset.card_pos.mp (by rw [hc4]; decide))).mp hn with h | h
  · exact absurd ((wallLtEdge_iff_four hc4).mp h) (not_wallLtVertex.mpr h0)
  · exact (edgeLtWall_iff_four hc4).mp h

private theorem closeActive_spec {t : ℕ} (hz3 : Z3Prop hH t)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    let e := closeActiveEdge H hH t hne
    let he := card_closeActiveEdge H hH t hne
    let zHat := closeActiveWall H hH t hne
    ∃ i : ℕ, (2 ≤ i ∧ i ≤ greedyStepCount (by decide) hH) ∧
      WallLtVertex (retreatFinalWall hH (i - 2)) (e.orderEmbOfFin he 0) ∧
      VertexLtWall (e.orderEmbOfFin he 1) (retreatFinalWall hH (i - 1)) ∧
      retreatFinalWall hH (i - 1) < retreatFinalWall hH i ∧
      WallLtVertex (retreatFinalWall hH i) (e.orderEmbOfFin he 2) ∧
      VertexLtWall (e.orderEmbOfFin he 2) zHat ∧
      WallLtVertex zHat (e.orderEmbOfFin he 3) ∧
      VertexLtWall (e.orderEmbOfFin he 3) (retreatFinalWall hH (i + 1)) ∧
      wallBefore (e.orderEmbOfFin he 2) = retreatFinalWall hH i ∧
      zHat ≤ greedyWall (by decide) hH i ∧
      ∃ (g : Finset (Fin n)) (hg : g ∈ H.edges),
        zHat = wallAfter (g.orderEmbOfFin (H.edge_card g hg) 2) ∧
        WallLtVertex (retreatFinalWall hH (i + 1)) (g.orderEmbOfFin (H.edge_card g hg) 3) := by
  let e := closeActiveEdge H hH t hne
  let zHat := closeActiveWall H hH t hne
  let he_card := card_closeActiveEdge H hH t hne
  have he_pos := closeActiveEdge_isPosEdge H hH t hne
  have he_lt_z := (hz3 he_pos.mem_monochromaticEdges).2
  have hsw_eq :
      edgeSwitches (closeColoring H hH t) e = edgeSwitches (retreatFinalColoring hH) e := by
    ext x; rw [mem_edgeSwitches_close, retreatFinalColoring_def, retreatColoring_def,
      edgeSwitches_coloringOfSwitches, Finset.mem_filter]
    exact ⟨fun ⟨hx, hce⟩ ↦ ⟨hx.elim id fun hxz ↦ absurd hce (he_lt_z x hxz).not_edgeContainsWall,
      hce⟩, fun ⟨hx, hce⟩ ↦ ⟨Or.inl hx, hce⟩⟩
  have he_ret : IsPosEdge H (retreatFinalColoring hH) 1 e :=
    isPosEdge_iff_switchCount_eq_two.mpr ⟨he_pos.mem_edges,
      by rw [switchCount_def, ← hsw_eq, ← switchCount_def, he_pos.switchCount_eq_two],
      fun x hx ↦ he_pos.hasPosition_of_mem (by rw [hsw_eq]; exact hx)⟩
  obtain ⟨a, ⟨ha1, has, ha_sw⟩, -⟩ := existsUnique_pair_switchCount_retreat_eq_two
    hH (retreatStepCount hH) he_ret.switchCount_eq_two
  let i := a + 1
  have hi2 : 2 ≤ i := by omega
  have his : i ≤ greedyStepCount (by decide) hH := has
  have hi_sw : edgeSwitches (retreatFinalColoring hH) e =
      {retreatFinalWall hH (i - 1), retreatFinalWall hH i} := ha_sw
  have hp_i1 := he_ret.hasPosition_of_mem (hi_sw ▸ Finset.mem_insert_self _ _)
  have hp_i := he_ret.hasPosition_of_mem
    (hi_sw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hf2_eq, hyi_lt_xi, g, hg, hyg, hwg⟩ :=
    isPosEdge_one_retreatFinal_spec hH he_ret hi2 his hi_sw
  have hg2_eq : g.orderEmbOfFin (H.edge_card g hg) 2 = e.orderEmbOfFin he_card 2 :=
    wallBefore_inj.mp (hyg.symm.trans hf2_eq.symm)
  have hz_le_xi : zHat ≤ greedyWall (by decide) hH i := by
    rw [Wall.le_iff_val_val]; have hval1 := Wall.lt_iff_val_val.mp hyi_lt_xi
    rw [← hf2_eq, val_wallBefore_val] at hval1
    change (wallAfter (e.orderEmbOfFin he_card 2)).val.val ≤ (greedyWall (by decide) hH i).val.val
    rw [val_wallAfter_val]; omega
  have hlt_ret {u v : ℕ} (huv : u < v) (hvs : v ≤ greedyStepCount (by decide) hH) :=
    retreatWall_lt_of_le_stepCount hH (retreatStepCount hH) huv hvs
  refine ⟨i, ⟨hi2, his⟩, ?_, hp_i1.1, hlt_ret (by omega) his, hp_i.2,
    vertexLtWall_wallAfter _, ?_, ?_, hf2_eq, hz_le_xi, g, hg, by rw [hg2_eq]; rfl, hwg⟩
  · rcases Nat.lt_or_eq_of_le hi2 with hi3 | _
    · exact not_edgeContainsWall_lt_of_left'' he_card
        (not_edgeContainsWall_retreat_pair hH hi_sw (by omega) (by omega)
          (ne_of_lt (hlt_ret (by omega) (by omega))) (ne_of_lt (hlt_ret (by omega) his)))
        ((hp_i1.2.trans_le ((e.orderEmbOfFin he_card).monotone
          (by decide : (2 : Fin 4) ≤ 3))).of_le_left (hlt_ret (by omega : i - 2 < i - 1)
          (by omega)).le)
    · rw [show i - 2 = 0 by omega, retreatFinalWall_def, retreatWall_zero_idx]
      exact wallLtVertex_bot _
  · rw [closeActiveWall_def, wallLtVertex_def, val_wallAfter_val]
    exact Nat.succ_le_of_lt (((closeActiveEdge H hH t hne).orderEmbOfFin
      (card_closeActiveEdge H hH t hne)).strictMono (by decide : (2 : Fin 4) < 3))
  · rcases Nat.lt_or_eq_of_le his with his_lt | his_eq
    · exact not_edgeContainsWall_gt_of_right'' he_card
        (not_edgeContainsWall_retreat_pair hH hi_sw (by omega) his_lt
          (ne_of_gt (hlt_ret (by omega) his_lt)) (ne_of_gt (hlt_ret (Nat.lt_succ_self i) his_lt)))
        (((edgeContainsWall_iff_four he_card).mp hp_i.edgeContainsWall).1.trans_le
          (hlt_ret (Nat.lt_succ_self i) his_lt).le)
    · rw [his_eq, retreatFinalWall_def, retreatWall_gt_stepCount H hH _ (Nat.lt_succ_self _)]
      exact vertexLtWall_top _

private lemma close_step_z1 {t : ℕ} (hz1 : IsWellSpread H (closeColoring H hH t) 3)
    (hz3 : Z3Prop hH t) (hz4 : Z4Prop hH t)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    IsWellSpread H (closeColoring H hH (t + 1)) 3 := by
  let e := closeActiveEdge H hH t hne
  let zHat := closeActiveWall H hH t hne
  obtain ⟨i, ⟨hi2, his⟩, _, he1_yi1, _, hyi_e2, he2_z, _, _, _, _, _⟩ :=
    closeActive_spec hH hz3 hne
  rw [isWellSpread_def]; intro f hf
  let hf_card := H.edge_card f hf
  refine ⟨(hz1 f hf).1.trans (Finset.card_le_card (edgeSwitches_close_subset_succ hH t f)), ?_⟩
  by_contra hgt; rw [not_le] at hgt
  have hsub_ins : edgeSwitches (closeColoring H hH (t + 1)) f ⊆
      insert zHat (edgeSwitches (closeColoring H hH t) f) := fun x hx ↦ by
    rw [mem_edgeSwitches_close, closeSwitches_succ_of_nonempty H hH hne, Finset.mem_insert] at hx
    rcases hx.1 with hxY | rfl | hxZ
    · exact Finset.mem_insert_of_mem ((mem_edgeSwitches_close hH t f x).mpr ⟨Or.inl hxY, hx.2⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((mem_edgeSwitches_close hH t f x).mpr ⟨Or.inr hxZ, hx.2⟩)
  have hle3 := (hz1 f hf).2; rw [switchCount_def] at hle3 hgt
  have hzHat_mem : zHat ∈ edgeSwitches (closeColoring H hH (t + 1)) f := by
    by_contra hnot
    have hsub' : edgeSwitches (closeColoring H hH (t + 1)) f ⊆
        edgeSwitches (closeColoring H hH t) f := fun x hx ↦
      (Finset.mem_insert.mp (hsub_ins hx)).resolve_left fun hxeq ↦ hnot (hxeq ▸ hx)
    have := (Finset.card_le_card hsub').trans hle3; omega
  have hcard_t : #(edgeSwitches (closeColoring H hH t) f) = 3 := by
    have := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _); omega
  have hsub_union : edgeSwitches (closeColoring H hH t) f ⊆
      edgeSwitches (retreatFinalColoring hH) f ∪
        (closeSwitches H hH t).filter (EdgeContainsWall f) := fun x hx ↦ by
    rw [mem_edgeSwitches_close] at hx
    rcases hx.1 with hxY | hxZ
    · rw [retreatFinalColoring_def, retreatColoring_def, edgeSwitches_coloringOfSwitches]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxY, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxZ, hx.2⟩)
  have hy_le2 := (retreatFinalColoring_isWellSpread_two hH f hf).2; rw [switchCount_def] at hy_le2
  have hz_pos : 0 < #((closeSwitches H hH t).filter (EdgeContainsWall f)) := by
    have := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _); omega
  obtain ⟨z, hz_filt⟩ := Finset.card_pos.mp hz_pos
  obtain ⟨hzZ, hzf⟩ := Finset.mem_filter.mp hz_filt
  obtain ⟨j, _, v, hyj_v, rfl, hzxj⟩ := hz4 hzZ
  have hz_lt_e0 := ((hz3 (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges).2
    _ hzZ).2 _ (e.orderEmbOfFin_mem (card_closeActiveEdge H hH t hne) 0)
  have hyj_lt_yi1 : retreatFinalWall hH j < retreatFinalWall hH (i - 1) :=
    (hyj_v ▸ wallBefore_lt_wallAfter v).trans (hz_lt_e0.lt_of_vertexLtWall
      (he1_yi1.of_le_left ((e.orderEmbOfFin _).monotone (by decide : (0 : Fin 4) ≤ 1))))
  have hji2 : j ≤ i - 2 := by
    by_contra hnot
    exact not_lt_of_ge (retreatWall_mono hH (retreatStepCount hH) (by omega : i - 1 ≤ j))
      hyj_lt_yi1
  have hf0_lt_xi2 := ((edgeContainsWall_iff_four hf_card).mp hzf).1.trans_le
    (hzxj.trans (greedyWall_mono (by decide) hH hji2))
  have hxi1_lt_zHat := (greedyWall_lt_retreatFinalWall_le hH (by omega) his).1.trans
    (hyi_e2.lt_of_vertexLtWall he2_z)
  have hzHat_f3 :=
    ((edgeContainsWall_iff_four hf_card).mp (mem_edgeSwitches_iff.mp hzHat_mem).2).2
  exact ne_of_lt (hxi1_lt_zHat.trans_le (wallLtVertex_iff_le_wallBefore.mp hzHat_f3))
    (greedyWall_eq_wallBefore_three hH hf (by omega : 1 ≤ i - 1) (by omega)
      (by rw [show (i - 1) - 1 = i - 2 by omega]; exact hf0_lt_xi2)
      (hzHat_f3.of_le_left hxi1_lt_zHat.le))

private lemma close_step_mono_ssubset {t : ℕ}
    (hz1' : IsWellSpread H (closeColoring H hH (t + 1)) 3) (hz3 : Z3Prop hH t)
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    monochromaticEdges H (closeColoring H hH (t + 1)) ⊂
      monochromaticEdges H (closeColoring H hH t) := by
  let e := closeActiveEdge H hH t hne
  let zHat := closeActiveWall H hH t hne
  let he_card := card_closeActiveEdge H hH t hne
  obtain ⟨i, ⟨hi2, his⟩, _, he1_yi1, hyi1_yi, hyi_e2, he2_z, hz_e3, he3_yi1,
    hf2_eq, hz_le_xi, g, hg, hg_z, hwg⟩ := closeActive_spec hH hz3 hne
  have he_nmono : e ∉ monochromaticEdges H (closeColoring H hH (t + 1)) := by
    intro hmem
    have heven := ((isMonochromatic_iff_forall_even_posSwitches
      (closeColoring H hH (t + 1)) he_card).mp (mem_monochromaticEdges_iff.mp hmem).2) 2
    have hpos2 : posSwitches (closeColoring H hH (t + 1)) e he_card 2 = {zHat} := by
      rw [closeColoring_def, closeSwitches_succ_of_nonempty H hH hne,
        posSwitches_coloringOfSwitches]
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hpx⟩ ↦ ?_, fun hxeq ↦ ⟨Or.inr (Or.inl hxeq),
        hxeq ▸ hasPosition_wallAfter_castSucc he_card 2⟩⟩
      rcases hx with hxY | rfl | hxZ
      · exact absurd ((closeActiveEdge_isPosEdge H hH t hne).hasPosition_of_mem
          ((mem_edgeSwitches_close hH t e x).mpr ⟨Or.inl hxY, hpx.edgeContainsWall⟩))
          (fun hp1 ↦ absurd (hpx.eq_of_hasPosition hp1) (by decide))
      · rfl
      · exact absurd ((hz3 (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges).2
          x hxZ) hpx.edgeContainsWall.not_wallLtEdge
    rw [hpos2, Finset.card_singleton] at heven; exact absurd heven (by decide)
  refine ⟨fun f hf ↦ ?_, fun hsub ↦ he_nmono
    (hsub (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges)⟩
  by_contra hnot_t
  obtain ⟨p, hfp, -⟩ := existsUnique_isPosEdge_of_isWellSpread_three hz1' hf
  let hf_card := H.edge_card f hfp.mem_edges
  have hzHat_mem : zHat ∈ edgeSwitches (closeColoring H hH (t + 1)) f := by
    by_contra hnot_z
    have hnot_c : ¬ EdgeContainsWall f zHat := fun hc ↦ hnot_z (by
      rw [mem_edgeSwitches_close, closeSwitches_succ_of_nonempty H hH hne]
      exact ⟨Or.inr (Finset.mem_insert_self _ _), hc⟩)
    exact hnot_t (isPosEdge_iff_switchCount_eq_two.mpr ⟨hfp.mem_edges,
      by rw [switchCount_def, ← edgeSwitches_close_succ_eq_of_not hH hne hnot_c,
        ← switchCount_def, hfp.switchCount_eq_two],
      fun x hx ↦ hfp.hasPosition_of_mem (by
        rw [edgeSwitches_close_succ_eq_of_not hH hne hnot_c]; exact hx)⟩).mem_monochromaticEdges
  obtain ⟨w₁, w₂, hw_ne, hpair⟩ := Finset.card_eq_two.mp
    (by rw [← switchCount_def]; exact hfp.switchCount_eq_two)
  obtain ⟨u, hu_mem, hu_ne, hu_pair⟩ : ∃ u ∈ edgeSwitches (closeColoring H hH (t + 1)) f,
      u ≠ zHat ∧ edgeSwitches (closeColoring H hH (t + 1)) f = {u, zHat} := by
    rcases Finset.mem_insert.mp (hpair ▸ hzHat_mem) with rfl | hmem2
    · exact ⟨w₂, hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hw_ne.symm, hpair.trans (Finset.pair_comm _ _)⟩
    · rw [Finset.mem_singleton] at hmem2; subst hmem2
      exact ⟨w₁, hpair ▸ Finset.mem_insert_self _ _, hw_ne, hpair⟩
  have hp_u := hfp.hasPosition_of_mem hu_mem
  have hp_z := hfp.hasPosition_of_mem hzHat_mem
  have hu_in : u ∈ retreatFinalSwitches hH ∪ closeSwitches H hH t := by
    rw [mem_edgeSwitches_close, closeSwitches_succ_of_nonempty H hH hne,
      Finset.mem_insert] at hu_mem
    exact Finset.mem_union.mpr (hu_mem.1.imp id fun h ↦ h.resolve_left hu_ne)
  have hyi_lt_z : retreatFinalWall hH i < zHat := hyi_e2.lt_of_vertexLtWall he2_z
  have hz_lt_yi1 : zHat < retreatFinalWall hH (i + 1) := hz_e3.lt_of_vertexLtWall he3_yi1
  have hu_not_Z : u ∉ closeSwitches H hH t := fun huZ ↦ by
    have hu_lt_e0 := ((hz3 (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges).2
      u huZ).2 _ (e.orderEmbOfFin_mem he_card 0)
    have hu_lt_yi1 := WallLtVertex.lt_of_vertexLtWall hu_lt_e0
      (he1_yi1.of_le_left ((e.orderEmbOfFin he_card).monotone (by decide : (0 : Fin 4) ≤ 1)))
    exact not_edgeContainsWall_of_pair hH hu_pair (by omega) his
      (ne_of_lt (hu_lt_yi1.trans hyi1_yi)).symm (ne_of_lt hyi_lt_z)
      (edgeContainsWall_of_le_of_le hp_u.edgeContainsWall hp_z.edgeContainsWall
        (hu_lt_yi1.trans hyi1_yi).le hyi_lt_z.le)
  obtain ⟨k, ⟨_, hks⟩, rfl⟩ := mem_retreatSwitches_iff.mp
    ((Finset.mem_union.mp hu_in).resolve_right hu_not_Z)
  have hk_cases : k = i ∨ k = i + 1 := by
    by_contra hnot_k
    rcases lt_or_gt_of_ne (fun h : k = i ↦ hnot_k (Or.inl h)) with hlt | hgt
    · have hyk_le := retreatWall_mono hH (retreatStepCount hH) (by omega : k ≤ i - 1)
      exact not_edgeContainsWall_of_pair hH hu_pair (by omega) his
        (ne_of_lt (hyk_le.trans_lt hyi1_yi)).symm (ne_of_lt hyi_lt_z)
        (edgeContainsWall_of_le_of_le hp_u.edgeContainsWall hp_z.edgeContainsWall
          (hyk_le.trans hyi1_yi.le) hyi_lt_z.le)
    · have hyi1_lt := retreatWall_lt_of_le_stepCount hH (retreatStepCount hH)
        (by omega : i + 1 < k) hks
      exact not_edgeContainsWall_of_pair hH hu_pair (by omega) (by omega)
        (ne_of_gt hyi1_lt).symm (ne_of_gt hz_lt_yi1)
        (edgeContainsWall_of_le_of_le hp_z.edgeContainsWall hp_u.edgeContainsWall
          hz_lt_yi1.le hyi1_lt.le)
  rcases hk_cases with hki | hki1
  · rw [hki] at hu_pair
    have hnot2 : p ≠ 2 := fun hp2 ↦ by
      subst hp2
      have hf0_le_e0 := UniformChain.EdgeLe.orderEmbOfFin_le
        (hH.edgeLt_of_orderEmbOfFin_lt hfp.mem_edges (closeActiveEdge_mem_edges H hH t hne)
          (hp_u.1.lt_of_wallLtVertex (hki ▸ hyi_e2))).edgeLe 0
      exact not_edgeContainsWall_of_pair hH hu_pair (by omega) (by omega)
        (ne_of_lt hyi1_yi) (ne_of_lt (hyi1_yi.trans hyi_lt_z))
        ((edgeContainsWall_iff_four hf_card).mpr ⟨he1_yi1.of_le_left (hf0_le_e0.trans
          ((e.orderEmbOfFin he_card).monotone (by decide : (0 : Fin 4) ≤ 1))),
          (hki ▸ hp_u.2).of_le_left hyi1_yi.le⟩)
    have hz_f2 : WallLtVertex (closeActiveWall H hH t hne) (f.orderEmbOfFin hf_card 2) :=
      hp_z.2.trans_le ((f.orderEmbOfFin hf_card).monotone (by fin_cases p <;> simp_all))
    have hg2_lt_f2 : g.orderEmbOfFin (H.edge_card g hg) 2 < f.orderEmbOfFin hf_card 2 := by
      rw [hg_z, ← lt_wallAfter_iff_wallLtVertex, wallAfter_lt_wallAfter] at hz_f2; exact hz_f2
    have his1 : i + 1 ≤ greedyStepCount (by decide) hH := by
      by_contra hgt_s
      rw [retreatFinalWall_def, retreatWall_gt_stepCount H hH _ (by omega)] at hwg
      exact not_wallLtVertex.mpr (vertexLtWall_top _) hwg
    have hf0_yi1 : VertexLtWall (f.orderEmbOfFin hf_card 0) (retreatFinalWall hH (i + 1)) := by
      have h0p := Fin.le_def.mp ((f.orderEmbOfFin hf_card).monotone (Fin.zero_le p.castSucc))
      have hu1 := hki ▸ hp_u.1; rw [vertexLtWall_def] at hu1
      have hmono := Wall.le_iff_val_val.mp
        (retreatWall_mono hH (retreatStepCount hH) (by omega : i ≤ i + 1))
      rw [retreatFinalWall_def, vertexLtWall_def]; omega
    exact not_edgeContainsWall_of_pair hH hu_pair (by omega) his1
      (ne_of_gt (hyi_lt_z.trans hz_lt_yi1)) (ne_of_gt hz_lt_yi1)
      ((edgeContainsWall_iff_four hf_card).mpr ⟨hf0_yi1, hwg.trans_le
        (UniformChain.EdgeLe.orderEmbOfFin_le
          (hH.edgeLt_of_orderEmbOfFin_lt hg hfp.mem_edges hg2_lt_f2).edgeLe 3)⟩)
  · rw [hki1] at hu_pair
    have hyi_not_f := not_edgeContainsWall_of_pair hH hu_pair (by omega) his
      (ne_of_lt (hyi_lt_z.trans hz_lt_yi1)) (ne_of_lt hyi_lt_z)
    have hp_z4 := (edgeContainsWall_iff_four hf_card).mp hp_z.edgeContainsWall
    have hf0_eq_e2 : f.orderEmbOfFin hf_card 0 = e.orderEmbOfFin he_card 2 := by
      refine le_antisymm ?_ (by
        rw [← wallBefore_le_wallBefore, hf2_eq]
        exact not_edgeContainsWall_lt_of_left'' hf_card hyi_not_f
          (hp_z4.2.of_le_left hyi_lt_z.le))
      have hz_f0 : VertexLtWall (f.orderEmbOfFin hf_card 0) (closeActiveWall H hH t hne) :=
        hp_z4.1
      rwa [closeActiveWall_def, vertexLtWall_iff_wallAfter_le, wallAfter_le_wallAfter] at hz_f0
    have hp0 : p = 0 := hp_z.eq_of_hasPosition (by
      dsimp only [zHat]; rw [closeActiveWall_def, ← hf0_eq_e2]
      exact hasPosition_wallAfter_castSucc hf_card 0)
    subst hp0
    have hf0_lt_xi : VertexLtWall (f.orderEmbOfFin hf_card 0) (greedyWall (by decide) hH i) := by
      rw [hf0_eq_e2]; exact (vertexLtWall_wallAfter (e.orderEmbOfFin he_card 2)).trans_le hz_le_xi
    exact not_vertexLtWall.mpr (hki1 ▸ hp_u.2)
      (vertexLtWall_one_retreatFinalWall_succ hH hfp.mem_edges (by omega) his hf0_lt_xi)

private lemma close_step_z3 {t : ℕ} (hz1' : IsWellSpread H (closeColoring H hH (t + 1)) 3)
    (hz3 : Z3Prop hH t) (hne : (posOneEdges H (closeColoring H hH t)).Nonempty)
    (hsub_mono : monochromaticEdges H (closeColoring H hH (t + 1)) ⊆
      monochromaticEdges H (closeColoring H hH t)) : Z3Prop hH (t + 1) := by
  intro f hf1
  obtain ⟨hf_pos, hf_lt⟩ := hz3 (hsub_mono hf1)
  let e := closeActiveEdge H hH t hne
  let zHat := closeActiveWall H hH t hne
  let hf_card := H.edge_card f hf_pos.mem_edges
  obtain ⟨i, _, _, _, _, hyi_e2, he2_z, hz_e3, he3_yi1, _, _, _, _, _, _⟩ :=
    closeActive_spec hH hz3 hne
  have hzHat_not_t : zHat ∉ retreatFinalSwitches hH ∪ closeSwitches H hH t := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun hY ↦ ?_, fun hZ ↦ ?_⟩
    · obtain ⟨k, _, hyk⟩ := mem_retreatSwitches_iff.mp hY
      rw [← retreatFinalWall_def] at hyk; dsimp only [zHat] at hyk
      rcases le_or_gt k i with hki | hik
      · exact not_lt_of_ge (hyk ▸ retreatWall_mono hH (retreatStepCount hH) hki)
          (hyi_e2.lt_of_vertexLtWall he2_z)
      · exact not_lt_of_ge (hyk ▸ retreatWall_mono hH (retreatStepCount hH) hik)
          (hz_e3.lt_of_vertexLtWall he3_yi1)
    · exact lt_irrefl _ (he2_z.lt_of_wallLtVertex (((hz3
        (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges).2 zHat hZ).2 _
          (e.orderEmbOfFin_mem (card_closeActiveEdge H hH t hne) 2)))
  have hzHat_not_f : ¬ EdgeContainsWall f zHat := fun hc ↦ by
    obtain ⟨p', hp', -⟩ := existsUnique_isPosEdge_of_isWellSpread_three hz1' hf1
    have hz_mem : zHat ∈ edgeSwitches (closeColoring H hH (t + 1)) f := by
      rw [mem_edgeSwitches_close, closeSwitches_succ_of_nonempty H hH hne]
      exact ⟨Or.inr (Finset.mem_insert_self _ _), hc⟩
    have hz_not_mem : zHat ∉ edgeSwitches (closeColoring H hH t) f := fun h ↦ by
      rw [mem_edgeSwitches_close] at h; exact hzHat_not_t (Finset.mem_union.mpr h.1)
    have hcard_ge := Finset.card_le_card
      (Finset.insert_subset hz_mem (edgeSwitches_close_subset_succ hH t f))
    rw [Finset.card_insert_of_notMem hz_not_mem] at hcard_ge
    have h1 := hp'.switchCount_eq_two; have h2 := hf_pos.switchCount_eq_two
    rw [switchCount_def] at h1 h2; omega
  have hsw_eq := edgeSwitches_close_succ_eq_of_not hH hne hzHat_not_f
  refine ⟨isPosEdge_iff_switchCount_eq_two.mpr ⟨hf_pos.mem_edges,
    by rw [switchCount_def, hsw_eq, ← switchCount_def, hf_pos.switchCount_eq_two],
    fun x hx ↦ hf_pos.hasPosition_of_mem (hsw_eq ▸ hx)⟩, fun z hz ↦ ?_⟩
  rw [closeSwitches_succ_of_nonempty H hH hne, Finset.mem_insert] at hz
  rcases hz with rfl | hz
  · exact (wallLtEdge_iff_four hf_card).mpr (not_edgeContainsWall_lt_of_left'' hf_card hzHat_not_f
      (WallLtVertex.trans_le hz_e3
        ((closeActiveEdge_le H hH t hne (mem_posOneEdges_iff.mpr hf_pos)).orderEmbOfFin_le 3)))
  · exact hf_lt z hz

private lemma close_invariants_z1_z3_z4 (t : ℕ) :
    IsWellSpread H (closeColoring H hH t) 3 ∧ Z3Prop hH t ∧ Z4Prop hH t := by
  induction t with
  | zero =>
    refine ⟨?_, fun hf ↦ ?_, fun hz ↦ (Finset.notMem_empty _ (closeSwitches_zero H hH ▸ hz)).elim⟩
    · rw [closeColoring_zero]; exact (retreatFinalColoring_isWellSpread_two hH).mono (by decide)
    · rw [closeColoring_zero] at hf; rw [closeColoring_zero, closeSwitches_zero]
      exact ⟨isPosEdge_one_of_mem_mono_retreatFinal hH hf,
        fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
  | succ t ih =>
    rcases ih with ⟨hz1, hz3, hz4⟩
    by_cases hne : (posOneEdges H (closeColoring H hH t)).Nonempty
    · have hz1' := close_step_z1 hH hz1 hz3 hz4 hne
      have hssub := close_step_mono_ssubset hH hz1' hz3 hne
      refine ⟨hz1', close_step_z3 hH hz1' hz3 hne hssub.le, fun hz ↦ ?_⟩
      rw [closeSwitches_succ_of_nonempty H hH hne, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · obtain ⟨i, ⟨hi2, his⟩, _, _, _, _, _, _, _, hf2_eq, hz_le_xi, _, _, _, _⟩ :=
          closeActive_spec hH hz3 hne
        exact ⟨i, ⟨by omega, his⟩,
          (closeActiveEdge H hH t hne).orderEmbOfFin (card_closeActiveEdge H hH t hne) 2,
          hf2_eq.symm, rfl, hz_le_xi⟩
      · exact hz4 hz
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have hw := closeSwitches_succ_of_eq_empty H hH hemp
      have hc := closeColoring_succ_of_eq_empty H hH hemp
      exact ⟨hc ▸ hz1, fun hf ↦ by rw [hc, hw]; exact hz3 (hc ▸ hf), fun hz ↦ hz4 (hw ▸ hz)⟩

end Stage3Invariants

/-! ### Stage 3 invariants `(Z1)`–`(Z4)`, termination (`t₂^* < n`), and proper `2`-coloring -/

section Stage3Exports

variable {n : ℕ} {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H)

/-- **Stage 3 invariant `(Z1)`.** `closeColoring H hH t` is `3`-well-spread for every `t`. -/
theorem closeColoring_isWellSpread_three (t : ℕ) :
    IsWellSpread H (closeColoring H hH t) 3 := (close_invariants_z1_z3_z4 hH t).1

/-- **Stage 3 invariant `(Z3)`.** Every monochromatic edge `f` in `closeColoring H hH t` is a
`(2, 3)`-edge (`p = 1`) satisfying `z < f` for all `z ∈ closeSwitches H hH t`. -/
theorem isPosEdge_one_and_lt_of_mem_mono_close (t : ℕ) {f : Finset (Fin n)}
    (hf : f ∈ monochromaticEdges H (closeColoring H hH t)) :
    IsPosEdge H (closeColoring H hH t) 1 f ∧ ∀ z ∈ closeSwitches H hH t, WallLtEdge z f :=
  (close_invariants_z1_z3_z4 hH t).2.1 hf
theorem isPosEdge_one_of_mem_mono_close (t : ℕ) {f : Finset (Fin n)}
    (hf : f ∈ monochromaticEdges H (closeColoring H hH t)) :
    IsPosEdge H (closeColoring H hH t) 1 f := (isPosEdge_one_and_lt_of_mem_mono_close hH t hf).1
theorem wallLtEdge_of_mem_mono_close (t : ℕ) {f : Finset (Fin n)}
    (hf : f ∈ monochromaticEdges H (closeColoring H hH t)) {z : Wall n}
    (hz : z ∈ closeSwitches H hH t) : WallLtEdge z f :=
  (isPosEdge_one_and_lt_of_mem_mono_close hH t hf).2 z hz

/-- **Stage 3 invariant `(Z4)`.** Every inserted switch `z ∈ closeSwitches H hH t` satisfies
`y_j = v⁻` and `z = v⁺ ≤ x_j` for some `1 ≤ j ≤ s` and `v : Fin n`. -/
theorem exists_retreatFinalWall_of_mem_closeSwitches (t : ℕ) {z : Wall n}
    (hz : z ∈ closeSwitches H hH t) :
    ∃ j : ℕ, (1 ≤ j ∧ j ≤ greedyStepCount (by decide) hH) ∧
      ∃ v : Fin n, retreatFinalWall hH j = wallBefore v ∧
        z = wallAfter v ∧ z ≤ greedyWall (by decide) hH j :=
  (close_invariants_z1_z3_z4 hH t).2.2 hz
theorem isInterior_of_mem_closeSwitches (t : ℕ) {z : Wall n}
    (hz : z ∈ closeSwitches H hH t) : z.IsInterior := by
  obtain ⟨j, ⟨hj1, hjs⟩, v, _, rfl, hzxj⟩ := exists_retreatFinalWall_of_mem_closeSwitches hH t hz
  exact ⟨bot_lt_wallAfter v, hzxj.trans_lt (isInterior_greedyWall (by decide) hH hj1 hjs).2⟩

@[simp]
theorem switchesOfColoring_closeColoring (t : ℕ) :
    switchesOfColoring (closeColoring H hH t) =
      retreatFinalSwitches hH ∪ closeSwitches H hH t :=
  switchesOfColoring_coloringOfSwitches_of_isInterior fun _ hx ↦
    (Finset.mem_union.mp hx).elim
      (fun hxY ↦ let ⟨_, ⟨hj1, hjs⟩, hj⟩ := mem_retreatSwitches_iff.mp hxY
        hj ▸ isInterior_retreatWall hH _ hj1 hjs)
      (isInterior_of_mem_closeSwitches hH t)

theorem closeActiveWall_notMem {t : ℕ} (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    closeActiveWall H hH t hne ∉ closeSwitches H hH t := fun hmem ↦
  lt_irrefl _ ((vertexLtWall_wallAfter _).lt_of_wallLtVertex
    ((wallLtEdge_of_mem_mono_close hH t
      (closeActiveEdge_isPosEdge H hH t hne).mem_monochromaticEdges hmem).2 _
      ((closeActiveEdge H hH t hne).orderEmbOfFin_mem (card_closeActiveEdge H hH t hne) 2)))

theorem card_closeSwitches_succ_of_nonempty {t : ℕ}
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty) :
    #(closeSwitches H hH (t + 1)) = #(closeSwitches H hH t) + 1 := by
  rw [closeSwitches_succ_of_nonempty H hH hne,
    Finset.card_insert_of_notMem (closeActiveWall_notMem hH hne)]

private lemma card_closeSwitches_add_of_nonempty :
    ∀ (k t : ℕ), (posOneEdges H (closeColoring H hH (t + k))).Nonempty →
      #(closeSwitches H hH (t + k + 1)) = #(closeSwitches H hH t) + (k + 1)
  | 0, t, hne => by simp only [Nat.add_zero]; exact card_closeSwitches_succ_of_nonempty hH hne
  | k + 1, t, hne => by
    have h1 : (posOneEdges H (closeColoring H hH (t + k + 1))).Nonempty := by
      rwa [Nat.add_assoc]
    have hne_tk : (posOneEdges H (closeColoring H hH (t + k))).Nonempty := by
      by_contra hnot
      exact hnot ((closeColoring_succ_of_eq_empty H hH
        (Finset.not_nonempty_iff_eq_empty.mp hnot)) ▸ h1)
    simp only [← Nat.add_assoc, card_closeSwitches_succ_of_nonempty hH h1,
      card_closeSwitches_add_of_nonempty k t hne_tk]

/-- For every `t ≥ n - 1`, no `(2, 3)`-edges remain in `closeColoring H hH t`. -/
theorem posOneEdges_eq_empty_of_le {t : ℕ} (ht : n - 1 ≤ t) :
    posOneEdges H (closeColoring H hH t) = ∅ := by
  by_contra hemp; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hne : (posOneEdges H (closeColoring H hH (0 + (n - 1 + d)))).Nonempty := by
    rw [Nat.zero_add]; exact Finset.nonempty_iff_ne_empty.mpr hemp
  have hcard := card_closeSwitches_add_of_nonempty hH (n - 1 + d) 0 hne
  rw [closeSwitches_zero, Finset.card_empty, Nat.zero_add, Nat.zero_add] at hcard
  have hle := (Finset.card_le_card (fun z hz ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isInterior_of_mem_closeSwitches hH _ hz⟩ :
      closeSwitches H hH (n - 1 + d + 1) ⊆ _)).trans_eq (card_filter_isInterior n); omega

/-- Stage 3 terminates within `n - 1` steps: there exists `t ≤ n - 1` with no `(2, 3)`-edges. -/
theorem exists_posOneEdges_closeColoring_eq_empty :
    ∃ t, posOneEdges H (closeColoring H hH t) = ∅ := ⟨n - 1, posOneEdges_eq_empty_of_le hH le_rfl⟩

/-- Stage 3 termination step count `t₂^*`: the least `t : ℕ` at which `\hat{c}_t` has no
`(2, 3)`-edges. -/
@[expose]
noncomputable def closeStepCount : ℕ := Nat.find (exists_posOneEdges_closeColoring_eq_empty hH)

lemma closeStepCount_def :
    closeStepCount hH = Nat.find (exists_posOneEdges_closeColoring_eq_empty hH) := rfl
theorem closeStepCount_le : closeStepCount hH ≤ n - 1 :=
  Nat.find_min' _ (posOneEdges_eq_empty_of_le hH le_rfl)
/-- **Stage 3 termination bound.** When `1 ≤ n`, `t₂^* < n`. -/
theorem closeStepCount_lt (hn : 1 ≤ n) : closeStepCount hH < n :=
  lt_of_le_of_lt (closeStepCount_le hH) (by omega)
theorem posOneEdges_closeStepCount_eq_empty :
    posOneEdges H (closeColoring H hH (closeStepCount hH)) = ∅ :=
  Nat.find_spec (exists_posOneEdges_closeColoring_eq_empty hH)

private lemma closeSwitches_eq_closeStepCount_add :
    ∀ d : ℕ, closeSwitches H hH (closeStepCount hH + d) = closeSwitches H hH (closeStepCount hH)
  | 0 => rfl
  | d + 1 => by
    have h := closeSwitches_eq_closeStepCount_add d
    have hc : posOneEdges H (closeColoring H hH (closeStepCount hH + d)) = ∅ := by
      rw [closeColoring_def, h]; exact posOneEdges_closeStepCount_eq_empty hH
    rw [← Nat.add_assoc, closeSwitches_succ_of_eq_empty H hH hc, h]

theorem closeSwitches_eq_of_closeStepCount_le {t : ℕ} (ht : closeStepCount hH ≤ t) :
    closeSwitches H hH t = closeSwitches H hH (closeStepCount hH) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; exact closeSwitches_eq_closeStepCount_add hH d
theorem posOneEdges_closeColoring_eq_empty_iff {t : ℕ} :
    posOneEdges H (closeColoring H hH t) = ∅ ↔ closeStepCount hH ≤ t :=
  ⟨fun h ↦ Nat.find_min' _ h, fun hle ↦ by
    rw [closeColoring_def, closeSwitches_eq_of_closeStepCount_le hH hle, ← closeColoring_def]
    exact posOneEdges_closeStepCount_eq_empty hH⟩
theorem posOneEdges_closeColoring_nonempty_iff {t : ℕ} :
    (posOneEdges H (closeColoring H hH t)).Nonempty ↔ t < closeStepCount hH := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, posOneEdges_closeColoring_eq_empty_iff hH, not_le]

/-- **Stage 3 invariant `(Z2)`.** For `1 ≤ t ≤ t₂^*`,
`M(\hat{c}_t) \subsetneq M(\hat{c}_{t - 1})`. -/
theorem monochromaticEdges_closeColoring_ssubset {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ closeStepCount hH) :
    monochromaticEdges H (closeColoring H hH t) ⊂
      monochromaticEdges H (closeColoring H hH (t - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hne := (posOneEdges_closeColoring_nonempty_iff hH).mpr (by omega : k < closeStepCount hH)
  have ⟨_, hz3, _⟩ := close_invariants_z1_z3_z4 hH k
  simpa using close_step_mono_ssubset hH (closeColoring_isWellSpread_three hH (k + 1)) hz3 hne

/-! ### Terminal Stage 3 switches `Z`, coloring `c = c_{Y ∪ Z}`, and proper `2`-coloring -/

/-- Terminal Stage 3 inserted switch finset `Z = Z(t₂^*)`. -/
@[expose]
noncomputable def finalInsertedSwitches : Finset (Wall n) :=
  closeSwitches H hH (closeStepCount hH)

/-- Final `2`-coloring `c = c_{Y ∪ Z} = \hat{c}_{t₂^*}` produced by the three-stage algorithm. -/
@[expose]
noncomputable def finalColoring : Fin n → Bool := closeColoring H hH (closeStepCount hH)

lemma finalInsertedSwitches_def :
    finalInsertedSwitches hH = closeSwitches H hH (closeStepCount hH) := rfl
lemma finalColoring_def : finalColoring hH = closeColoring H hH (closeStepCount hH) := rfl

/-- The terminal coloring `finalColoring hH` induces no monochromatic hyperedges (`M(c) = ∅`). -/
theorem monochromaticEdges_finalColoring_eq_empty :
    monochromaticEdges H (finalColoring hH) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
  have hf1 := mem_posOneEdges_iff.mpr (isPosEdge_one_of_mem_mono_close hH (closeStepCount hH) hf)
  rw [posOneEdges_closeStepCount_eq_empty hH] at hf1
  exact Finset.notMem_empty f hf1

/-- **Correctness of the three-stage algorithm.** For every finite
`4`-shift-chain `H : TauCeti.UniformHypergraph 4 (Fin n)`, `finalColoring hH` is a proper
`2`-coloring of `H.toHypergraph`. -/
theorem isProperColoring_finalColoring : H.toHypergraph.IsProperColoring (finalColoring hH) :=
  isProperColoring_iff_monochromaticEdges_eq_empty.mpr
    (monochromaticEdges_finalColoring_eq_empty hH)

end Stage3Exports

end Papers.arxiv_2609_31549
