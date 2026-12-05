module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, Michal Opler, Vincent
   Vatter, "Linear clique-width and modular decomposition", arXiv:2602.22089,
   https://arxiv.org/abs/2602.22089. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22089.SinkActiveSimulation

/-!
# Sink-Augmented Linear Clique-Width Lower Bounds Under Sums and Joins

This module proves the two inductive lower-bound reductions used in Section 2
of Robert Brignall, Michal Opler, and Vincent Vatter,
*Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

1. `not_hasLinearCliqueWidth_sum_of_not_hasSinkLcw`: if `H` is connected and
   `¬ HasSinkLcw H k` (`k ≥ 2`), then `¬ (H ⊕g H).HasLinearCliqueWidth k`.
2. `not_hasSinkLcw_join_triple`: if `H` is connected and `¬ HasSinkLcw H k` (`k ≥ 2`), then
   `¬ HasSinkLcw ((⊤ : SimpleGraph Unit).join ((H ⊕g H) ⊕g H)) (k + 1)`.

## Main declarations

* `Papers.arxiv_2602_22089.not_hasLinearCliqueWidth_sum_of_not_hasSinkLcw`
* `Papers.arxiv_2602_22089.not_hasSinkLcw_join_triple`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 2, unboundedness of linear clique-width on quasi-threshold graphs.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Common label-separation and connectivity helpers -/

private theorem exists_boundary_edge_of_connected {V : Type*} {H : SimpleGraph V}
    (hH : H.Connected) {f : V → ℕ} {bound : ℕ} {u₀ w₀ : V}
    (hu₀ : f u₀ < bound) (hw₀ : bound ≤ f w₀) :
    ∃ u w : V, H.Adj u w ∧ f u < bound ∧ bound ≤ f w := by
  obtain ⟨p⟩ := hH.preconnected u₀ w₀
  let S : Set V := {x | f x < bound}
  obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart S hu₀ (Nat.not_lt.mpr hw₀)
  exact ⟨d.fst, d.snd, d.adj, hdfst, Nat.le_of_not_lt hdsnd⟩

private theorem card_le_sub_one_of_notMem {m : ℕ} (S : Finset (Fin m)) {c : Fin m} (hc : c ∉ S) :
    S.card ≤ m - 1 := by
  have hsub : S ⊆ Finset.univ.erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hc (h ▸ hx), Finset.mem_univ x⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at h1
  exact h1

private theorem card_le_sub_two_of_notMem {m : ℕ} (S : Finset (Fin m)) {c₁ c₂ : Fin m}
    (hne : c₁ ≠ c₂) (hc₁ : c₁ ∉ S) (hc₂ : c₂ ∉ S) : S.card ≤ m - 2 := by
  have hsub : S ⊆ (Finset.univ.erase c₁).erase c₂ := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hc₂ (h ▸ hx),
      Finset.mem_erase.mpr ⟨fun h ↦ hc₁ (h ▸ hx), Finset.mem_univ x⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ, Fintype.card_fin] at h1
  exact h1

private theorem adj_foldl_of_same_labels_any {m : ℕ} {s : LcwState m} (hs : s.IsWellFormed)
    (sfx : List (LcwOp m)) {u u' v : ℕ} {c : Fin m}
    (hnou : ¬ s.adj u v) (hno : ¬ s.adj u' v) (hfin : (sfx.foldl LcwState.step s).adj u v)
    (hu : s.label u = some c) (hu' : s.label u' = some c) :
    (sfx.foldl LcwState.step s).adj u' v := by
  induction sfx generalizing s c with
  | nil => exact (hnou hfin).elim
  | cons op rest ih =>
      cases op with
      | intro l =>
          have hneu : u ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hu; cases hu
          have hneu' : u' ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hu'; cases hu'
          exact ih (hs.step _) (c := c)
            (show ¬ (s.step (.intro l)).adj u v from hnou)
            (show ¬ (s.step (.intro l)).adj u' v from hno) hfin
            (by simp [Function.update_of_ne hneu, hu]) (by simp [Function.update_of_ne hneu', hu'])
      | relabel a b hne =>
          refine ih (hs.step (.relabel a b hne)) (c := if c = a then b else c)
            (show ¬ (s.step (.relabel a b hne)).adj u v from hnou)
            (show ¬ (s.step (.relabel a b hne)).adj u' v from hno) hfin ?_ ?_ <;>
            · simp only [LcwState.step_relabel]; by_cases hca : c = a <;> simp [hu, hu', hca]
      | join a b hne =>
          by_cases hstep : (s.step (.join a b hne)).adj u v
          · simp only [LcwState.step_join, hu, Option.some.injEq] at hstep
            rcases hstep with h | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
            · exact (hnou h).elim
            · exact adj_of_foldl _ rest (by simp [LcwState.step_join, hu', hv])
            · exact adj_of_foldl _ rest (by simp [LcwState.step_join, hu', hv])
          · exact ih (hs.step _) hstep
              (fun h ↦ by
                simp only [LcwState.step_join, hu', Option.some.injEq] at h
                rcases h with h | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
                · exact hno h
                · exact hstep (by simp [LcwState.step_join, hu, hv])
                · exact hstep (by simp [LcwState.step_join, hu, hv]))
              hfin hu hu'

private theorem ne_label_of_adj_diff {m : ℕ} {s : LcwState m} (hs : s.IsWellFormed)
    (sfx : List (LcwOp m)) {u u' v : ℕ} {c c' : Fin m}
    (hv : s.size ≤ v) (hu : s.label u = some c) (hu' : s.label u' = some c')
    (hadj : (sfx.foldl LcwState.step s).adj u v)
    (hno : ¬ (sfx.foldl LcwState.step s).adj u' v) : c ≠ c' := by
  rintro rfl
  have hnou : ¬ s.adj u v := fun h ↦ by have := (hs.2.2.2 _ _ h).2; omega
  have hnou' : ¬ s.adj u' v := fun h ↦ by have := (hs.2.2.2 _ _ h).2; omega
  exact hno (adj_foldl_of_same_labels_any hs sfx hnou hnou' hadj hu hu')

/-! ### Disjoint-union lower bound (`H ⊕g H`) -/

private theorem not_hasLinearCliqueWidth_sum_ordered {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hnotH : ¬ HasSinkLcw H k) (ops : List (LcwOp k))
    (iso : lcwGraph ops ≃g (H ⊕g H))
    (hord :
      let H₀ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inl v)).1
      let H₁ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr v)).1
      ∀ (ne₀ : H₀.Nonempty) (ne₁ : H₁.Nonempty), H₀.max' ne₀ < H₁.max' ne₁) : False := by
  classical
  rcases Nat.exists_eq_add_of_le' hk with ⟨d, rfl⟩
  let s₀ := LcwState.empty (d + 2)
  let s_fin := LcwState.run ops
  have hs_fin : s_fin.IsWellFormed := LcwState.isWellFormed_run ops
  let H₀ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inl v)).1
  let H₁ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr v)).1
  have hH₀_ne : H₀.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨(iso.symm (.inl v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hH₁_ne : H₁.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨(iso.symm (.inr v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hdisj : Disjoint H₀ H₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hx0
    obtain ⟨v₁, _, heq⟩ := Finset.mem_image.mp hx1
    have := iso.symm.injective (Fin.ext heq)
    cases this
  have hmax_lt : H₀.max' hH₀_ne < H₁.max' hH₁_ne := hord hH₀_ne hH₁_ne
  have hmin_ne : H₀.min' hH₀_ne ≠ H₁.min' hH₁_ne := fun h ↦
    Finset.disjoint_left.mp hdisj (Finset.min'_mem H₀ hH₀_ne) (h ▸ Finset.min'_mem H₁ hH₁_ne)
  have hno_edge : ∀ u ∈ H₀, ∀ w ∈ H₁, ¬ s_fin.adj u w := by
    intro u hu w hw hadj
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hw
    have h1 : (lcwGraph ops).Adj (iso.symm (.inl v₀)) (iso.symm (.inr v₁)) := hadj
    rw [iso.symm.map_rel_iff] at h1
    simp at h1
  have hiso₀ : Nonempty (inducedStateGraph s_fin hs_fin H₀ ≃g H) := by
    let toF : ↥H₀ → V := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
    have htoF_spec : ∀ u : ↥H₀, (iso.symm (.inl (toF u))).1 = u.1 := fun u ↦
      (Classical.choose_spec (Finset.mem_image.mp u.2)).2
    refine ⟨{
      toFun := toF
      invFun := fun v ↦ ⟨(iso.symm (.inl v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (htoF_spec u)
      right_inv := fun v ↦ by
        have h1 := htoF_spec ⟨(iso.symm (.inl v)).1,
          Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
        have h2 : iso.symm (.inl (toF _)) = iso.symm (.inl v) := Fin.ext h1
        exact Sum.inl.inj (iso.symm.injective h2)
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (toF a) (toF b) ↔ s_fin.adj a.1 b.1
        have ha : (⟨a.1, htoF_spec a ▸ (iso.symm (.inl (toF a))).2⟩ : Fin s_fin.size) =
            iso.symm (.inl (toF a)) := Fin.ext (htoF_spec a).symm
        have hb : (⟨b.1, htoF_spec b ▸ (iso.symm (.inl (toF b))).2⟩ : Fin s_fin.size) =
            iso.symm (.inl (toF b)) := Fin.ext (htoF_spec b).symm
        have h1 : (lcwGraph ops).Adj (iso.symm (.inl (toF a))) (iso.symm (.inl (toF b))) ↔
            H.Adj (toF a) (toF b) := by
          rw [iso.symm.map_rel_iff]; simp
        rw [← h1, lcwGraph_adj, ← ha, ← hb] }⟩
  have hiso₁ : Nonempty (inducedStateGraph s_fin hs_fin H₁ ≃g H) := by
    let toF : ↥H₁ → V := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
    have htoF_spec : ∀ u : ↥H₁, (iso.symm (.inr (toF u))).1 = u.1 := fun u ↦
      (Classical.choose_spec (Finset.mem_image.mp u.2)).2
    refine ⟨{
      toFun := toF
      invFun := fun v ↦ ⟨(iso.symm (.inr v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (htoF_spec u)
      right_inv := fun v ↦ by
        have h1 := htoF_spec ⟨(iso.symm (.inr v)).1,
          Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
        have h2 : iso.symm (.inr (toF _)) = iso.symm (.inr v) := Fin.ext h1
        exact Sum.inr.inj (iso.symm.injective h2)
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (toF a) (toF b) ↔ s_fin.adj a.1 b.1
        have ha : (⟨a.1, htoF_spec a ▸ (iso.symm (.inr (toF a))).2⟩ : Fin s_fin.size) =
            iso.symm (.inr (toF a)) := Fin.ext (htoF_spec a).symm
        have hb : (⟨b.1, htoF_spec b ▸ (iso.symm (.inr (toF b))).2⟩ : Fin s_fin.size) =
            iso.symm (.inr (toF b)) := Fin.ext (htoF_spec b).symm
        have h1 : (lcwGraph ops).Adj (iso.symm (.inr (toF a))) (iso.symm (.inr (toF b))) ↔
            H.Adj (toF a) (toF b) := by
          rw [iso.symm.map_rel_iff]; simp
        rw [← h1, lcwGraph_adj, ← ha, ← hb] }⟩
  obtain ⟨e₀⟩ := hiso₀
  obtain ⟨e₁⟩ := hiso₁
  rcases lt_or_gt_of_ne hmin_ne with hmin01 | hmin10
  · let limit := H₁.max' hH₁_ne + 1
    have hfin_sz : limit ≤ s_fin.size := by
      have hmem : H₁.max' hH₁_ne ∈ H₁ := Finset.max'_mem H₁ hH₁_ne
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      have hlt := (iso.symm (.inr v)).2
      dsimp only [limit, s_fin] at *; omega
    have hB : ∀ b ∈ H₁, s₀.size ≤ b ∧ b < limit := fun b hb ↦
      ⟨Nat.zero_le b, Nat.lt_succ_of_le (Finset.le_max' H₁ b hb)⟩
    have hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
        let s := pfx'.foldl LcwState.step s₀
        ((activeLabels s H₁).filter fun c ↦
          ¬ ∃ t ∈ H₀, t < s.size ∧ s.label t = some c).card ≤ (d + 2) - 1 := by
      intro pfx' sfx' hpfx
      let s := pfx'.foldl LcwState.step s₀
      by_cases hsz : s.size ≤ H₁.min' hH₁_ne
      · have hemp : activeLabels s H₁ = ∅ := by
          ext c; simp only [mem_activeLabels, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro u hu hult _
          have := Finset.min'_le H₁ u hu
          omega
        dsimp only; rw [hemp]; simp
      · have hmin0_lt : H₀.min' hH₀_ne < s.size := by omega
        have hs_lbl : ∀ u < s.size, (s.label u).isSome :=
          label_isSome_foldl_lt (fun _ h ↦ by dsimp only [s₀] at h; simp at h) pfx'
        obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hs_lbl (H₀.min' hH₀_ne) hmin0_lt)
        refine card_le_sub_one_of_notMem _ (c := c₀) (fun hmem ↦ ?_)
        simp only [Finset.mem_filter, not_exists, not_and] at hmem
        exact hmem.2 (H₀.min' hH₀_ne) (Finset.min'_mem H₀ hH₀_ne) hmin0_lt hc₀
    have hsink_ind : HasSinkLcw (inducedStateGraph s_fin hs_fin H₁) (d + 2) :=
      hasSinkLcw_of_active_bound (LcwState.isWellFormed_empty (d + 2)) (fun _ h ↦ by simp at h)
        limit (Nat.zero_le limit) ops hfin_sz H₁ hB (fun _ ↦ H₀)
        (fun _ _ _ ↦ Finset.Subset.refl _) hno_edge hcard
    exact hnotH ((Iso.hasSinkLcw_iff e₁ (d + 2)).mp hsink_ind)
  · let limit := H₀.max' hH₀_ne + 1
    have hfin_sz : limit ≤ s_fin.size := by
      have hmem : H₁.max' hH₁_ne ∈ H₁ := Finset.max'_mem H₁ hH₁_ne
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      have hlt := (iso.symm (.inr v)).2
      dsimp only [limit, s_fin] at *; omega
    have hB : ∀ b ∈ H₀, s₀.size ≤ b ∧ b < limit := fun b hb ↦
      ⟨Nat.zero_le b, Nat.lt_succ_of_le (Finset.le_max' H₀ b hb)⟩
    have hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
        (activeLabels (pfx'.foldl LcwState.step s₀) H₀).card ≤ (d + 2) - 1 := by
      intro pfx' sfx' hpfx
      let s := pfx'.foldl LcwState.step s₀
      by_cases hsz : s.size ≤ H₀.min' hH₀_ne
      · have hemp : activeLabels s H₀ = ∅ := by
          ext c; simp only [mem_activeLabels, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro u hu hult _
          have := Finset.min'_le H₀ u hu
          omega
        rw [hemp]; simp
      · have hmin1_lt : H₁.min' hH₁_ne < s.size := by omega
        have hs_wf : s.IsWellFormed :=
          LcwState.isWellFormed_foldl (LcwState.isWellFormed_empty (d + 2)) pfx'
        have hs_lbl : ∀ u < s.size, (s.label u).isSome :=
          label_isSome_foldl_lt (fun _ h ↦ by dsimp only [s₀] at h; simp at h) pfx'
        have hsz_le_max1 : s.size ≤ H₁.max' hH₁_ne := by
          have hsz_take : ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size = limit :=
            size_foldl_takeUntilSize limit s₀ ops (by dsimp only [s₀]; simp) hfin_sz
          have hle_take : s.size ≤ ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size := by
            rw [hpfx, List.foldl_append]
            exact size_le_foldl s sfx'
          have hle_lim : s.size ≤ limit := le_trans hle_take (le_of_eq hsz_take)
          dsimp only [limit] at hle_lim; omega
        obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp (Finset.min'_mem H₁ hH₁_ne)
        obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.mp (Finset.max'_mem H₁ hH₁_ne)
        obtain ⟨v', w', hadj_vw, hu'_lt, hw'_ge⟩ := exists_boundary_edge_of_connected hH
          (f := fun v ↦ (iso.symm (.inr v)).1) (bound := s.size) (u₀ := v₁) (w₀ := v₂)
          (by omega) (by omega)
        let u := (iso.symm (.inr v')).1
        let w := (iso.symm (.inr w')).1
        have hw_mem : w ∈ H₁ := Finset.mem_image.mpr ⟨w', Finset.mem_univ w', rfl⟩
        obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (hs_lbl u hu'_lt)
        refine card_le_sub_one_of_notMem _ (c := c₁) (fun hmem ↦ ?_)
        obtain ⟨b₀, hb₀, _, hb₀_lbl⟩ := mem_activeLabels.mp hmem
        have hadj_uw : s_fin.adj u w := by
          have h1 : (lcwGraph ops).Adj (iso.symm (.inr v')) (iso.symm (.inr w')) :=
            iso.symm.map_rel_iff.mpr (by simp [hadj_vw])
          exact h1
        have hno_bw : ¬ s_fin.adj b₀ w := hno_edge b₀ hb₀ w hw_mem
        let rem := sfx' ++ dropUntilSize limit s₀ ops
        have hrem : rem.foldl LcwState.step s = s_fin := by
          dsimp only [s_fin, s, rem]
          rw [← List.foldl_append, ← List.append_assoc, ← hpfx,
            takeUntilSize_append_dropUntilSize]
          rfl
        rw [← hrem] at hadj_uw hno_bw
        exact ne_label_of_adj_diff hs_wf rem hw'_ge hc₁ hb₀_lbl hadj_uw hno_bw rfl
    have hlcw₀ : (inducedStateGraph s_fin hs_fin H₀).HasLinearCliqueWidth ((d + 2) - 1) :=
      hasLinearCliqueWidth_of_prefix_avoiding (LcwState.isWellFormed_empty (d + 2))
        (fun _ h ↦ by simp at h) limit (Nat.zero_le limit) ops hfin_sz H₀ hB hcard
    have hsink₀ : HasSinkLcw (inducedStateGraph s_fin hs_fin H₀) (d + 2) :=
      HasLinearCliqueWidth.hasSinkLcw_succ hlcw₀
    exact hnotH ((Iso.hasSinkLcw_iff e₀ (d + 2)).mp hsink₀)

/-- If `H` is connected and `¬ HasSinkLcw H k` (`k ≥ 2`), then `H ⊕g H` cannot have linear
clique-width at most `k`. -/
theorem not_hasLinearCliqueWidth_sum_of_not_hasSinkLcw {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.Connected) {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hnotH : ¬ HasSinkLcw H k) : ¬ (H ⊕g H).HasLinearCliqueWidth k := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rintro ⟨ops, ⟨iso⟩⟩
  let H₀ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inl v)).1
  let H₁ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr v)).1
  have hH₀_ne : H₀.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨(iso.symm (.inl v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hH₁_ne : H₁.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨(iso.symm (.inr v)).1, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hne_max : H₀.max' hH₀_ne ≠ H₁.max' hH₁_ne := by
    intro heq
    obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp (Finset.max'_mem H₀ hH₀_ne)
    obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp (Finset.max'_mem H₁ hH₁_ne)
    have : iso.symm (.inl v₀) = iso.symm (.inr v₁) := Fin.ext (hv₀.trans (heq.trans hv₁.symm))
    cases iso.symm.injective this
  rcases lt_or_gt_of_ne hne_max with hlt | hgt
  · exact not_hasLinearCliqueWidth_sum_ordered hH hk hnotH ops iso (fun _ _ ↦ hlt)
  · let iso' : lcwGraph ops ≃g (H ⊕g H) := iso.trans (SimpleGraph.Iso.sumComm (G := H) (H := H))
    exact not_hasLinearCliqueWidth_sum_ordered hH hk hnotH ops iso' (fun _ _ ↦ hgt)

/-! ### Apex-join-of-three-copies lower bound (`K_1 ⋆ (H ⊕g H ⊕g H)`) -/

private theorem not_hasSinkLcw_join_triple_ordered {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hnotH : ¬ HasSinkLcw H k) (ops : List (LcwOp (k + 1)))
    (iso : lcwFromSinkGraph ops ≃g
      ((⊥ : SimpleGraph Unit) ⊕g ((⊤ : SimpleGraph Unit).join ((H ⊕g H) ⊕g H))))
    (hiso0 : iso ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState (k + 1)) ops)⟩ =
      .inl ())
    (hord :
      let A₀ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inl v))))).1
      let A₁ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inr v))))).1
      let A₂ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inr v)))).1
      ∀ (ne₀ : A₀.Nonempty) (ne₁ : A₁.Nonempty) (ne₂ : A₂.Nonempty),
        A₀.max' ne₀ < A₁.max' ne₁ ∧ A₁.max' ne₁ < A₂.max' ne₂) : False := by
  classical
  let s₀ := sinkState (k + 1)
  let s_fin := ops.foldl LcwState.step s₀
  have hs_fin : s_fin.IsWellFormed :=
    LcwState.isWellFormed_foldl (isWellFormed_sinkState (k + 1)) ops
  let r : ℕ := (iso.symm (.inr (.inl ()))).1
  let A₀ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inl v))))).1
  let A₁ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inr v))))).1
  let A₂ : Finset ℕ := Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inr v)))).1
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hA₁_ne : A₁.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hA₂_ne : A₂.Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  obtain ⟨hmax01, hmax12⟩ := hord hA₀_ne hA₁_ne hA₂_ne
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hreq : iso.symm (.inr (.inl ())) =
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩ :=
      Fin.ext (show r = 0 by omega)
    have := congrArg iso hreq
    simp [hiso0] at this
  have hA₀_pos : ∀ a ∈ A₀, 1 ≤ a := by
    intro a ha; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    by_contra h0
    have heq : iso.symm (.inr (.inr (.inl (.inl v)))) =
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩ :=
      Fin.ext (show (iso.symm (.inr (.inr (.inl (.inl v))))).1 = 0 by omega)
    have := congrArg iso heq; simp [hiso0] at this
  have hA₁_pos : ∀ a ∈ A₁, 1 ≤ a := by
    intro a ha; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    by_contra h0
    have heq : iso.symm (.inr (.inr (.inl (.inr v)))) =
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩ :=
      Fin.ext (show (iso.symm (.inr (.inr (.inl (.inr v))))).1 = 0 by omega)
    have := congrArg iso heq; simp [hiso0] at this
  have hno_0r : ¬ s_fin.adj 0 r := by
    intro h
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩
        (iso.symm (.inr (.inl ()))) := h
    rw [← iso.map_rel_iff, hiso0] at h1; simp at h1
  have hno_0A₀ : ∀ a ∈ A₀, ¬ s_fin.adj 0 a := by
    intro a ha h; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩
        (iso.symm (.inr (.inr (.inl (.inl v))))) := h
    rw [← iso.map_rel_iff, hiso0] at h1; simp at h1
  have hno_0A₁ : ∀ a ∈ A₁, ¬ s_fin.adj 0 a := by
    intro a ha h; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩
        (iso.symm (.inr (.inr (.inl (.inr v))))) := h
    rw [← iso.map_rel_iff, hiso0] at h1; simp at h1
  have hadj_rA₀ : ∀ a ∈ A₀, s_fin.adj a r := by
    intro a ha; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact iso.symm.map_rel_iff.mpr (by simp)
  have hadj_rA₁ : ∀ a ∈ A₁, s_fin.adj a r := by
    intro a ha; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact iso.symm.map_rel_iff.mpr (by simp)
  have hno_A₀A₁ : ∀ a₀ ∈ A₀, ∀ a₁ ∈ A₁, ¬ s_fin.adj a₀ a₁ := by
    intro a₀ ha₀ a₁ ha₁ h
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp ha₀
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp ha₁
    have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inl v₀)))))
        (iso.symm (.inr (.inr (.inl (.inr v₁))))) := h
    rw [iso.symm.map_rel_iff] at h1; simp at h1
  have hr_ne_max1 : r ≠ A₁.max' hA₁_ne := by
    intro heq
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.max'_mem A₁ hA₁_ne)
    have : iso.symm (.inr (.inl ())) = iso.symm (.inr (.inr (.inl (.inr v)))) :=
      Fin.ext (heq.trans hv.symm)
    cases iso.symm.injective this
  have hiso₀ : Nonempty (inducedStateGraph s_fin hs_fin A₀ ≃g H) := by
    let toF : ↥A₀ → V := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
    have hspec : ∀ u : ↥A₀, (iso.symm (.inr (.inr (.inl (.inl (toF u)))))).1 = u.1 := fun u ↦
      (Classical.choose_spec (Finset.mem_image.mp u.2)).2
    refine ⟨{
      toFun := toF
      invFun := fun v ↦ ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (hspec u)
      right_inv := fun v ↦ by
        have h1 : iso.symm (.inr (.inr (.inl (.inl (toF _))))) =
            iso.symm (.inr (.inr (.inl (.inl v)))) :=
          Fin.ext (hspec ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩)
        exact Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (iso.symm.injective h1))))
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (toF a) (toF b) ↔ s_fin.adj a.1 b.1
        have ha : (⟨a.1, hspec a ▸ (iso.symm (.inr (.inr (.inl (.inl (toF a)))))).2⟩ :
            Fin s_fin.size) = iso.symm (.inr (.inr (.inl (.inl (toF a))))) :=
          Fin.ext (hspec a).symm
        have hb : (⟨b.1, hspec b ▸ (iso.symm (.inr (.inr (.inl (.inl (toF b)))))).2⟩ :
            Fin s_fin.size) = iso.symm (.inr (.inr (.inl (.inl (toF b))))) :=
          Fin.ext (hspec b).symm
        have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inl (toF a))))))
            (iso.symm (.inr (.inr (.inl (.inl (toF b)))))) ↔ H.Adj (toF a) (toF b) := by
          rw [iso.symm.map_rel_iff]; simp
        rw [← h1, lcwFromSinkGraph_adj, ← ha, ← hb] }⟩
  have hiso₁ : Nonempty (inducedStateGraph s_fin hs_fin A₁ ≃g H) := by
    let toF : ↥A₁ → V := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
    have hspec : ∀ u : ↥A₁, (iso.symm (.inr (.inr (.inl (.inr (toF u)))))).1 = u.1 := fun u ↦
      (Classical.choose_spec (Finset.mem_image.mp u.2)).2
    refine ⟨{
      toFun := toF
      invFun := fun v ↦ ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (hspec u)
      right_inv := fun v ↦ by
        have h1 : iso.symm (.inr (.inr (.inl (.inr (toF _))))) =
            iso.symm (.inr (.inr (.inl (.inr v)))) :=
          Fin.ext (hspec ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩)
        exact Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (iso.symm.injective h1))))
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (toF a) (toF b) ↔ s_fin.adj a.1 b.1
        have ha : (⟨a.1, hspec a ▸ (iso.symm (.inr (.inr (.inl (.inr (toF a)))))).2⟩ :
            Fin s_fin.size) = iso.symm (.inr (.inr (.inl (.inr (toF a))))) :=
          Fin.ext (hspec a).symm
        have hb : (⟨b.1, hspec b ▸ (iso.symm (.inr (.inr (.inl (.inr (toF b)))))).2⟩ :
            Fin s_fin.size) = iso.symm (.inr (.inr (.inl (.inr (toF b))))) :=
          Fin.ext (hspec b).symm
        have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inr (toF a))))))
            (iso.symm (.inr (.inr (.inl (.inr (toF b)))))) ↔ H.Adj (toF a) (toF b) := by
          rw [iso.symm.map_rel_iff]; simp
        rw [← h1, lcwFromSinkGraph_adj, ← ha, ← hb] }⟩
  obtain ⟨e₀⟩ := hiso₀
  obtain ⟨e₁⟩ := hiso₁
  have hno_0A₂ : ∀ a ∈ A₂, ¬ s_fin.adj 0 a := by
    intro a ha h; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ ops)⟩
        (iso.symm (.inr (.inr (.inr v)))) := h
    rw [← iso.map_rel_iff, hiso0] at h1; simp at h1
  have hadj_rA₂ : ∀ a ∈ A₂, s_fin.adj r a := by
    intro a ha; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact iso.symm.map_rel_iff.mpr (by simp)
  have hno_A₀A₂ : ∀ a₀ ∈ A₀, ∀ a₂ ∈ A₂, ¬ s_fin.adj a₀ a₂ := by
    intro a₀ ha₀ a₂ ha₂ h
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp ha₀
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp ha₂
    have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inl v₀)))))
        (iso.symm (.inr (.inr (.inr v₂)))) := h
    rw [iso.symm.map_rel_iff] at h1; simp at h1
  have hno_A₁A₂ : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ¬ s_fin.adj a₁ a₂ := by
    intro a₁ ha₁ a₂ ha₂ h
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp ha₂
    have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inr v₁)))))
        (iso.symm (.inr (.inr (.inr v₂)))) := h
    rw [iso.symm.map_rel_iff] at h1; simp at h1
  let u₂ := A₂.max' hA₂_ne
  have hu₂_mem : u₂ ∈ A₂ := Finset.max'_mem A₂ hA₂_ne
  rcases lt_or_gt_of_ne hr_ne_max1 with hr_lt | hr_gt
  · have hmin_ne : A₀.min' hA₀_ne ≠ A₁.min' hA₁_ne := fun h ↦
      hno_A₀A₁ (A₀.min' hA₀_ne) (Finset.min'_mem A₀ hA₀_ne) (A₁.min' hA₁_ne)
        (Finset.min'_mem A₁ hA₁_ne) (by
          exfalso
          obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp (Finset.min'_mem A₀ hA₀_ne)
          obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp (Finset.min'_mem A₁ hA₁_ne)
          have : iso.symm (.inr (.inr (.inl (.inl v₀)))) =
              iso.symm (.inr (.inr (.inl (.inr v₁)))) := Fin.ext (hv₀.trans (h.trans hv₁.symm))
          cases iso.symm.injective this)
    rcases lt_or_gt_of_ne hmin_ne with hmin01 | hmin10
    · let limit := A₁.max' hA₁_ne + 1
      have hfin_sz : limit ≤ s_fin.size := by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hu₂_mem
        have hlt := (iso.symm (.inr (.inr (.inr v)))).2
        dsimp only [limit, s_fin, s₀, A₀, A₁, A₂, u₂] at *; omega
      let T : ℕ → Finset ℕ := fun sz ↦ if r < sz then insert 0 A₀ else A₀
      have hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂ := by
        intro sz₁ sz₂ h12; dsimp only [T]
        split_ifs with h1 h2 h2
        · exact Finset.Subset.refl _
        · omega
        · exact Finset.subset_insert 0 A₀
        · exact Finset.Subset.refl _
      have hno_tb : ∀ t ∈ T limit, ∀ b ∈ A₁, ¬ s_fin.adj t b := by
        intro t ht b hb
        dsimp only [T] at ht
        split_ifs at ht
        · rcases Finset.mem_insert.mp ht with rfl | ht0
          · exact hno_0A₁ b hb
          · exact hno_A₀A₁ t ht0 b hb
        · exact hno_A₀A₁ t ht b hb
      have hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
          let s := pfx'.foldl LcwState.step s₀
          ((activeLabels s A₁).filter fun c ↦
            ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c).card ≤ k - 1 := by
        intro pfx' sfx' hpfx
        let s := pfx'.foldl LcwState.step s₀
        by_cases hsz : s.size ≤ A₁.min' hA₁_ne
        · have hemp : activeLabels s A₁ = ∅ := by
            ext c; simp only [mem_activeLabels, Finset.notMem_empty, iff_false, not_exists, not_and]
            intro u hu hult _
            have := Finset.min'_le A₁ u hu
            omega
          dsimp only; rw [hemp]; simp
        · have hmin0_lt : A₀.min' hA₀_ne < s.size := by omega
          have hs_wf : s.IsWellFormed :=
            LcwState.isWellFormed_foldl (isWellFormed_sinkState (k + 1)) pfx'
          have hs_lbl : ∀ u < s.size, (s.label u).isSome :=
            label_isSome_foldl_lt
              (fun u h ↦ by
                dsimp only [s₀] at h; rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
              pfx'
          let a₀ := A₀.min' hA₀_ne
          have ha₀_mem : a₀ ∈ A₀ := Finset.min'_mem A₀ hA₀_ne
          have h0_lt : 0 < s.size := lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ pfx')
          obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hs_lbl 0 h0_lt)
          obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp (hs_lbl a₀ hmin0_lt)
          let rem := sfx' ++ dropUntilSize limit s₀ ops
          have hrem : rem.foldl LcwState.step s = s_fin := by
            dsimp only [s_fin, s, rem]
            rw [← List.foldl_append, ← List.append_assoc, ← hpfx,
              takeUntilSize_append_dropUntilSize]
          have hsz_le_lim : s.size ≤ limit := by
            have hsz_take :
                ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size = limit :=
              size_foldl_takeUntilSize limit s₀ ops
                (by dsimp only [s₀, limit]; rw [sinkState_size]; omega) hfin_sz
            have hle_take :
                s.size ≤ ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size := by
              rw [hpfx, List.foldl_append]
              exact size_le_foldl s sfx'
            rwa [hsz_take] at hle_take
          have hu₂_ge : s.size ≤ u₂ := by
            dsimp only [limit, u₂, A₁, A₂] at hsz_le_lim hmax12 ⊢; omega
          by_cases hrsz : r < s.size
          · obtain ⟨cr, hcr⟩ := Option.isSome_iff_exists.mp (hs_lbl r hrsz)
            have hne_ra : cr ≠ ca := by
              have hadj_ru₂ : (rem.foldl LcwState.step s).adj r u₂ := hrem ▸ hadj_rA₂ u₂ hu₂_mem
              have hno_au₂ : ¬ (rem.foldl LcwState.step s).adj a₀ u₂ :=
                hrem ▸ hno_A₀A₂ a₀ ha₀_mem u₂ hu₂_mem
              exact ne_label_of_adj_diff hs_wf rem hu₂_ge hcr hca hadj_ru₂ hno_au₂
            have hca_not : ca ∉ ((activeLabels s A₁).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro _
              have ha₀_T : a₀ ∈ T s.size := by
                dsimp only [T]
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrsz h)]
                exact Finset.mem_insert_of_mem ha₀_mem
              exact ⟨a₀, ha₀_T, hmin0_lt, hca⟩
            have hcr_not : cr ∉ ((activeLabels s A₁).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro hmem1
              obtain ⟨b₁, hb₁, _, hb₁_lbl⟩ := mem_activeLabels.mp hmem1
              have hadj_ru₂ : (rem.foldl LcwState.step s).adj r u₂ := hrem ▸ hadj_rA₂ u₂ hu₂_mem
              have hno_bu₂ : ¬ (rem.foldl LcwState.step s).adj b₁ u₂ :=
                hrem ▸ hno_A₁A₂ b₁ hb₁ u₂ hu₂_mem
              exact False.elim
                (ne_label_of_adj_diff hs_wf rem hu₂_ge hcr hb₁_lbl hadj_ru₂ hno_bu₂ rfl)
            have hle := card_le_sub_two_of_notMem _ hne_ra hcr_not hca_not
            dsimp only [s] at hle ⊢; omega
          · have hr_ge_sz : s.size ≤ r := Nat.le_of_not_lt hrsz
            have hne_c : c₀ ≠ ca := by
              have hadj_ar : (rem.foldl LcwState.step s).adj a₀ r := hrem ▸ hadj_rA₀ a₀ ha₀_mem
              have hno_0r' : ¬ (rem.foldl LcwState.step s).adj 0 r := hrem ▸ hno_0r
              exact (ne_label_of_adj_diff hs_wf rem hr_ge_sz hca hc₀ hadj_ar hno_0r').symm
            have hca_not : ca ∉ ((activeLabels s A₁).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro _
              have ha₀_T : a₀ ∈ T s.size := by
                dsimp only [T]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrsz)]
                exact ha₀_mem
              exact ⟨a₀, ha₀_T, hmin0_lt, hca⟩
            have hc₀_not : c₀ ∉ ((activeLabels s A₁).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro hmem1
              obtain ⟨b₁, hb₁, _, hb₁_lbl⟩ := mem_activeLabels.mp hmem1
              have hadj_br : (rem.foldl LcwState.step s).adj b₁ r := hrem ▸ hadj_rA₁ b₁ hb₁
              have hno_0r' : ¬ (rem.foldl LcwState.step s).adj 0 r := hrem ▸ hno_0r
              exact False.elim
                (ne_label_of_adj_diff hs_wf rem hr_ge_sz hb₁_lbl hc₀ hadj_br hno_0r' rfl)
            have hle := card_le_sub_two_of_notMem _ hne_c hc₀_not hca_not
            dsimp only [s] at hle ⊢; omega
      have hsink₁ : HasSinkLcw (inducedStateGraph s_fin hs_fin A₁) k :=
        hasSinkLcw_of_active_bound (isWellFormed_sinkState (k + 1))
          (fun u h ↦ by rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
          limit (by dsimp only [limit]; rw [sinkState_size]; omega) ops hfin_sz
          A₁ (fun b hb ↦ ⟨hA₁_pos b hb, Nat.lt_succ_of_le (Finset.le_max' A₁ b hb)⟩)
          T hT_mono hno_tb hcard
      exact hnotH ((Iso.hasSinkLcw_iff e₁ k).mp hsink₁)
    · let limit := A₀.max' hA₀_ne + 1
      have hfin_sz : limit ≤ s_fin.size := by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hu₂_mem
        have hlt := (iso.symm (.inr (.inr (.inr v)))).2
        dsimp only [limit, s_fin, s₀, A₀, A₁, A₂, u₂] at *; omega
      let T : ℕ → Finset ℕ := fun sz ↦ if r < sz then {0} else ∅
      have hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂ := by
        intro sz₁ sz₂ h12; dsimp only [T]
        split_ifs with h1 h2 h2
        · exact Finset.Subset.refl _
        · omega
        · exact Finset.empty_subset _
        · exact Finset.Subset.refl _
      have hno_tb : ∀ t ∈ T limit, ∀ b ∈ A₀, ¬ s_fin.adj t b := by
        intro t ht b hb
        dsimp only [T] at ht
        split_ifs at ht
        · rw [Finset.mem_singleton] at ht; subst ht; exact hno_0A₀ b hb
        · simp at ht
      have hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
          let s := pfx'.foldl LcwState.step s₀
          ((activeLabels s A₀).filter fun c ↦
            ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c).card ≤ k - 1 := by
        intro pfx' sfx' hpfx
        let s := pfx'.foldl LcwState.step s₀
        by_cases hsz : s.size ≤ A₀.min' hA₀_ne
        · have hemp : activeLabels s A₀ = ∅ := by
            ext c; simp only [mem_activeLabels, Finset.notMem_empty, iff_false, not_exists, not_and]
            intro u hu hult _
            have := Finset.min'_le A₀ u hu
            omega
          dsimp only; rw [hemp]; simp
        · have hmin1_lt : A₁.min' hA₁_ne < s.size := by omega
          have hs_wf : s.IsWellFormed :=
            LcwState.isWellFormed_foldl (isWellFormed_sinkState (k + 1)) pfx'
          have hs_lbl : ∀ u < s.size, (s.label u).isSome :=
            label_isSome_foldl_lt
              (fun u h ↦ by
                dsimp only [s₀] at h; rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
              pfx'
          have h0_lt : 0 < s.size := lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ pfx')
          obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hs_lbl 0 h0_lt)
          let rem := sfx' ++ dropUntilSize limit s₀ ops
          have hrem : rem.foldl LcwState.step s = s_fin := by
            dsimp only [s_fin, s, rem]
            rw [← List.foldl_append, ← List.append_assoc, ← hpfx,
              takeUntilSize_append_dropUntilSize]
          have hsz_le_lim : s.size ≤ limit := by
            have hsz_take :
                ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size = limit :=
              size_foldl_takeUntilSize limit s₀ ops
                (by dsimp only [s₀, limit]; rw [sinkState_size]; omega) hfin_sz
            have hle_take :
                s.size ≤ ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size := by
              rw [hpfx, List.foldl_append]
              exact size_le_foldl s sfx'
            rwa [hsz_take] at hle_take
          have hsz_le_max1 : s.size ≤ A₁.max' hA₁_ne := by
            dsimp only [limit, A₀, A₁] at hsz_le_lim hmax01 ⊢; omega
          have hu₂_ge : s.size ≤ u₂ := by
            dsimp only [u₂, A₁, A₂] at hsz_le_max1 hmax12 ⊢; omega
          obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp (Finset.min'_mem A₁ hA₁_ne)
          obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.mp (Finset.max'_mem A₁ hA₁_ne)
          obtain ⟨v', w', hadj_vw, hu'_lt, hw'_ge⟩ := exists_boundary_edge_of_connected hH
            (f := fun v ↦ (iso.symm (.inr (.inr (.inl (.inr v))))).1) (bound := s.size)
            (u₀ := v₁) (w₀ := v₂) (by omega) (by omega)
          let u₁ := (iso.symm (.inr (.inr (.inl (.inr v'))))).1
          let w := (iso.symm (.inr (.inr (.inl (.inr w'))))).1
          have hu₁_mem : u₁ ∈ A₁ := Finset.mem_image.mpr ⟨v', Finset.mem_univ v', rfl⟩
          have hw_mem : w ∈ A₁ := Finset.mem_image.mpr ⟨w', Finset.mem_univ w', rfl⟩
          obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp (hs_lbl u₁ hu'_lt)
          have hca_not : ca ∉ ((activeLabels s A₀).filter fun c ↦
              ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
            rw [Finset.mem_filter]; push Not
            intro hmem1
            obtain ⟨b₀, hb₀, _, hb₀_lbl⟩ := mem_activeLabels.mp hmem1
            have hadj_aw : (rem.foldl LcwState.step s).adj u₁ w := by
              rw [hrem]
              have h1 : (lcwFromSinkGraph ops).Adj (iso.symm (.inr (.inr (.inl (.inr v')))))
                  (iso.symm (.inr (.inr (.inl (.inr w'))))) :=
                iso.symm.map_rel_iff.mpr (by simp [hadj_vw])
              exact h1
            have hno_bw : ¬ (rem.foldl LcwState.step s).adj b₀ w := hrem ▸ hno_A₀A₁ b₀ hb₀ w hw_mem
            exact False.elim (ne_label_of_adj_diff hs_wf rem hw'_ge hca hb₀_lbl hadj_aw hno_bw rfl)
          by_cases hrsz : r < s.size
          · obtain ⟨cr, hcr⟩ := Option.isSome_iff_exists.mp (hs_lbl r hrsz)
            have hne_ra : cr ≠ ca := by
              have hadj_ru₂ : (rem.foldl LcwState.step s).adj r u₂ := hrem ▸ hadj_rA₂ u₂ hu₂_mem
              have hno_u₁u₂ : ¬ (rem.foldl LcwState.step s).adj u₁ u₂ :=
                hrem ▸ hno_A₁A₂ u₁ hu₁_mem u₂ hu₂_mem
              exact ne_label_of_adj_diff hs_wf rem hu₂_ge hcr hca hadj_ru₂ hno_u₁u₂
            have hcr_not : cr ∉ ((activeLabels s A₀).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro hmem1
              obtain ⟨b₀, hb₀, _, hb₀_lbl⟩ := mem_activeLabels.mp hmem1
              have hadj_ru₂ : (rem.foldl LcwState.step s).adj r u₂ := hrem ▸ hadj_rA₂ u₂ hu₂_mem
              have hno_bu₂ : ¬ (rem.foldl LcwState.step s).adj b₀ u₂ :=
                hrem ▸ hno_A₀A₂ b₀ hb₀ u₂ hu₂_mem
              exact False.elim
                (ne_label_of_adj_diff hs_wf rem hu₂_ge hcr hb₀_lbl hadj_ru₂ hno_bu₂ rfl)
            have hle := card_le_sub_two_of_notMem _ hne_ra hcr_not hca_not
            dsimp only [s] at hle ⊢; omega
          · have hr_ge : s.size ≤ r := Nat.le_of_not_lt hrsz
            have hne_c : c₀ ≠ ca := by
              have hadj_ar : (rem.foldl LcwState.step s).adj u₁ r := hrem ▸ hadj_rA₁ u₁ hu₁_mem
              have hno_0r' : ¬ (rem.foldl LcwState.step s).adj 0 r := hrem ▸ hno_0r
              exact (ne_label_of_adj_diff hs_wf rem hr_ge hca hc₀ hadj_ar hno_0r').symm
            have hc₀_not : c₀ ∉ ((activeLabels s A₀).filter fun c ↦
                ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c) := by
              rw [Finset.mem_filter]; push Not
              intro hmem1
              obtain ⟨b₀, hb₀, _, hb₀_lbl⟩ := mem_activeLabels.mp hmem1
              have hadj_br : (rem.foldl LcwState.step s).adj b₀ r := hrem ▸ hadj_rA₀ b₀ hb₀
              have hno_0r' : ¬ (rem.foldl LcwState.step s).adj 0 r := hrem ▸ hno_0r
              exact False.elim
                (ne_label_of_adj_diff hs_wf rem hr_ge hb₀_lbl hc₀ hadj_br hno_0r' rfl)
            have hle := card_le_sub_two_of_notMem _ hne_c hc₀_not hca_not
            dsimp only [s] at hle ⊢; omega
      have hsink₀ : HasSinkLcw (inducedStateGraph s_fin hs_fin A₀) k :=
        hasSinkLcw_of_active_bound (isWellFormed_sinkState (k + 1))
          (fun u h ↦ by rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
          limit (by dsimp only [limit]; rw [sinkState_size]; omega) ops hfin_sz
          A₀ (fun b hb ↦ ⟨hA₀_pos b hb, Nat.lt_succ_of_le (Finset.le_max' A₀ b hb)⟩)
          T hT_mono hno_tb hcard
      exact hnotH ((Iso.hasSinkLcw_iff e₀ k).mp hsink₀)
  · let limit := r
    let B := A₀ ∪ A₁
    have hfin_sz : limit ≤ s_fin.size := Nat.le_of_lt (iso.symm (.inr (.inl ()))).2
    have hB : ∀ b ∈ B, s₀.size ≤ b ∧ b < limit := by
      intro b hb
      rcases Finset.mem_union.mp hb with hb0 | hb1
      · exact ⟨hA₀_pos b hb0, lt_trans (lt_of_le_of_lt (Finset.le_max' A₀ b hb0) hmax01) hr_gt⟩
      · exact ⟨hA₁_pos b hb1, lt_of_le_of_lt (Finset.le_max' A₁ b hb1) hr_gt⟩
    have hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
        (activeLabels (pfx'.foldl LcwState.step s₀) B).card ≤ k := by
      intro pfx' sfx' hpfx
      let s := pfx'.foldl LcwState.step s₀
      have hs_wf : s.IsWellFormed :=
        LcwState.isWellFormed_foldl (isWellFormed_sinkState (k + 1)) pfx'
      have hs_lbl : ∀ u < s.size, (s.label u).isSome :=
        label_isSome_foldl_lt
          (fun u h ↦ by
            dsimp only [s₀] at h; rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
          pfx'
      have h0_lt : 0 < s.size := lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl s₀ pfx')
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hs_lbl 0 h0_lt)
      refine card_le_sub_one_of_notMem _ (c := c₀) (fun hmem ↦ ?_)
      obtain ⟨b, hb, _, hb_lbl⟩ := mem_activeLabels.mp hmem
      let rem := sfx' ++ dropUntilSize limit s₀ ops
      have hrem : rem.foldl LcwState.step s = s_fin := by
        dsimp only [s_fin, s, rem]
        rw [← List.foldl_append, ← List.append_assoc, ← hpfx,
          takeUntilSize_append_dropUntilSize]
      have hadj_br : (rem.foldl LcwState.step s).adj b r := by
        rw [hrem]
        rcases Finset.mem_union.mp hb with hb0 | hb1
        · exact hadj_rA₀ b hb0
        · exact hadj_rA₁ b hb1
      have hno_0r' : ¬ (rem.foldl LcwState.step s).adj 0 r := hrem ▸ hno_0r
      have hr_ge : s.size ≤ r := by
        have hsz_take : ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size = limit :=
          size_foldl_takeUntilSize limit s₀ ops
            (by dsimp only [s₀, limit]; rw [sinkState_size]; exact hr_pos) hfin_sz
        have hle_take : s.size ≤ ((takeUntilSize limit s₀ ops).foldl LcwState.step s₀).size := by
          rw [hpfx, List.foldl_append]
          exact size_le_foldl s sfx'
        rwa [hsz_take] at hle_take
      exact ne_label_of_adj_diff hs_wf rem hr_ge hb_lbl hc₀ hadj_br hno_0r' rfl
    have hisoB : Nonempty (inducedStateGraph s_fin hs_fin B ≃g (H ⊕g H)) := by
      let toS : ↥B → V ⊕ V := fun u ↦
        if hu0 : u.1 ∈ A₀ then .inl (e₀ ⟨u.1, hu0⟩)
        else .inr (e₁ ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu0⟩)
      have hinj : Injective toS := by
        intro u v huv
        dsimp only [toS] at huv
        by_cases hu0 : u.1 ∈ A₀ <;> by_cases hv0 : v.1 ∈ A₀
        · simp only [dite_eq_left_of_eq_true (eq_true hu0),
            dite_eq_left_of_eq_true (eq_true hv0)] at huv
          have hsub : (⟨u.1, hu0⟩ : ↥A₀) = ⟨v.1, hv0⟩ := e₀.injective (Sum.inl.inj huv)
          exact Subtype.ext (congrArg (Subtype.val : ↥A₀ → ℕ) hsub)
        · simp only [dite_eq_left_of_eq_true (eq_true hu0),
            dite_eq_right_of_eq_false (eq_false hv0)] at huv
          cases huv
        · simp only [dite_eq_right_of_eq_false (eq_false hu0),
            dite_eq_left_of_eq_true (eq_true hv0)] at huv
          cases huv
        · simp only [dite_eq_right_of_eq_false (eq_false hu0),
            dite_eq_right_of_eq_false (eq_false hv0)] at huv
          have hsub : (⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu0⟩ : ↥A₁) =
              ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv0⟩ := e₁.injective (Sum.inr.inj huv)
          exact Subtype.ext (congrArg (Subtype.val : ↥A₁ → ℕ) hsub)
      have hsurj : Surjective toS := by
        rintro (v | v)
        · let u₀ := e₀.symm v
          refine ⟨⟨u₀.1, Finset.mem_union_left _ u₀.2⟩, ?_⟩
          dsimp only [toS]; rw [dite_eq_left u₀.2]; simp [u₀]
        · let u₁ := e₁.symm v
          have hu₁_not : u₁.1 ∉ A₀ := fun h0 ↦
            hno_A₀A₁ u₁.1 h0 u₁.1 u₁.2 (by
              obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h0
              obtain ⟨w', _, hw'⟩ := Finset.mem_image.mp u₁.2
              have : iso.symm (.inr (.inr (.inl (.inl w)))) =
                  iso.symm (.inr (.inr (.inl (.inr w')))) := Fin.ext (hw.trans hw'.symm)
              cases iso.symm.injective this)
          refine ⟨⟨u₁.1, Finset.mem_union_right _ u₁.2⟩, ?_⟩
          dsimp only [toS]; rw [dite_eq_right hu₁_not]; simp [u₁]
      let eqB := Equiv.ofBijective toS ⟨hinj, hsurj⟩
      refine ⟨{
        toFun := eqB
        invFun := eqB.symm
        left_inv := eqB.left_inv
        right_inv := eqB.right_inv
        map_rel_iff' := fun {u v} ↦ by
          change (H ⊕g H).Adj (toS u) (toS v) ↔ s_fin.adj u.1 v.1
          dsimp only [toS]
          split_ifs with hu0 hv0 hv0
          · exact e₀.map_rel_iff
          · simp [hno_A₀A₁ u.1 hu0 v.1 ((Finset.mem_union.mp v.2).resolve_left hv0)]
          · simp only [sum_adj, false_iff]
            exact fun h ↦ hno_A₀A₁ v.1 hv0 u.1 ((Finset.mem_union.mp u.2).resolve_left hu0)
              (hs_fin.1.symm _ _ h)
          · exact e₁.map_rel_iff }⟩
    obtain ⟨eB⟩ := hisoB
    have hlcwB : (inducedStateGraph s_fin hs_fin B).HasLinearCliqueWidth k :=
      hasLinearCliqueWidth_of_prefix_avoiding (isWellFormed_sinkState (k + 1))
        (fun u h ↦ by rw [sinkState_size, Nat.lt_one_iff] at h; subst h; rfl)
        limit (by rw [sinkState_size]; exact hr_pos) ops hfin_sz B hB hcard
    exact not_hasLinearCliqueWidth_sum_of_not_hasSinkLcw hH hk hnotH
      ((eB.hasLinearCliqueWidth_iff k).mp hlcwB)

/-- If `H` is connected and `¬ HasSinkLcw H k` (`k ≥ 2`), then
`K_1 ⋆ ((H ⊕g H) ⊕g H)` does not satisfy `HasSinkLcw` with `k + 1` labels. -/
theorem not_hasSinkLcw_join_triple {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.Connected) {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hnotH : ¬ HasSinkLcw H k) :
    ¬ HasSinkLcw ((⊤ : SimpleGraph Unit).join ((H ⊕g H) ⊕g H)) (k + 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rintro ⟨ops, iso, hiso0⟩
  let A : Fin 3 → Finset ℕ
    | 0 => Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inl v))))).1
    | 1 => Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inl (.inr v))))).1
    | 2 => Finset.univ.image fun v : V ↦ (iso.symm (.inr (.inr (.inr v)))).1
  have hAne : ∀ i : Fin 3, (A i).Nonempty := by
    obtain ⟨v⟩ := hH.nonempty
    intro i; fin_cases i <;>
      exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hmax_ne : ∀ i j : Fin 3, i ≠ j → (A i).max' (hAne i) ≠ (A j).max' (hAne j) := by
    intro i j hij heq
    have hmi : (A i).max' (hAne i) ∈ A i := Finset.max'_mem (A i) (hAne i)
    have hmj : (A j).max' (hAne j) ∈ A j := Finset.max'_mem (A j) (hAne j)
    rw [heq] at hmi
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      dsimp only [A] at hmi hmj
      obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp hmi
      obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.mp hmj
      have hfin : iso.symm _ = iso.symm _ := Fin.ext (hv₁.trans hv₂.symm)
      cases iso.symm.injective hfin
  let m0 := (A 0).max' (hAne 0)
  let m1 := (A 1).max' (hAne 1)
  let m2 := (A 2).max' (hAne 2)
  have h01 : m0 ≠ m1 := hmax_ne 0 1 (by decide)
  have h02 : m0 ≠ m2 := hmax_ne 0 2 (by decide)
  have h12 : m1 ≠ m2 := hmax_ne 1 2 (by decide)
  let perm3 : (V ⊕ V) ⊕ V ≃ (V ⊕ V) ⊕ V :=
    if m0 < m1 then
      if m1 < m2 then Equiv.refl _
      else if m0 < m2 then
        { toFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inl v)) (fun v ↦ .inr v))
            (fun v ↦ .inl (.inr v))
          invFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inl v)) (fun v ↦ .inr v))
            (fun v ↦ .inl (.inr v))
          left_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl
          right_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl }
      else
        { toFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inr v)) (fun v ↦ .inr v))
            (fun v ↦ .inl (.inl v))
          invFun := Sum.elim (Sum.elim (fun v ↦ .inr v) (fun v ↦ .inl (.inl v)))
            (fun v ↦ .inl (.inr v))
          left_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl
          right_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl }
    else
      if m0 < m2 then
        { toFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inr v)) (fun v ↦ .inl (.inl v)))
            (fun v ↦ .inr v)
          invFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inr v)) (fun v ↦ .inl (.inl v)))
            (fun v ↦ .inr v)
          left_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl
          right_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl }
      else if m1 < m2 then
        { toFun := Sum.elim (Sum.elim (fun v ↦ .inr v) (fun v ↦ .inl (.inl v)))
            (fun v ↦ .inl (.inr v))
          invFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inr v)) (fun v ↦ .inr v))
            (fun v ↦ .inl (.inl v))
          left_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl
          right_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl }
      else
        { toFun := Sum.elim (Sum.elim (fun v ↦ .inr v) (fun v ↦ .inl (.inr v)))
            (fun v ↦ .inl (.inl v))
          invFun := Sum.elim (Sum.elim (fun v ↦ .inr v) (fun v ↦ .inl (.inr v)))
            (fun v ↦ .inl (.inl v))
          left_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl
          right_inv := fun x ↦ by rcases x with (v | v) | v <;> rfl }
  let gPerm : ((H ⊕g H) ⊕g H) ≃g ((H ⊕g H) ⊕g H) :=
    { toFun := perm3
      invFun := perm3.symm
      left_inv := perm3.left_inv
      right_inv := perm3.right_inv
      map_rel_iff' := fun {x y} ↦ by
        dsimp only [perm3]
        split_ifs <;> rcases x with (v | v) | v <;> rcases y with (w | w) | w <;> simp }
  let iso' : lcwFromSinkGraph ops ≃g
      ((⊥ : SimpleGraph Unit) ⊕g ((⊤ : SimpleGraph Unit).join ((H ⊕g H) ⊕g H))) :=
    iso.trans
      { toEquiv := (Equiv.refl Unit).sumCongr ((Equiv.refl Unit).sumCongr perm3)
        map_rel_iff' := fun {x y} ↦ by
          rcases x with ⟨⟩ | (⟨⟩ | x') <;> rcases y with ⟨⟩ | (⟨⟩ | y')
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp
          · simp only [sum_adj_inr, join_adj_inr, Equiv.sumCongr_apply, Sum.map_inr]
            exact gPerm.map_rel_iff }
  refine not_hasSinkLcw_join_triple_ordered hH hk hnotH ops iso' (by simp [iso', hiso0]) ?_
  intro ne₀ ne₁ ne₂
  have heq_sets :
      (Finset.univ.image (fun v : V ↦ (iso'.symm (.inr (.inr (.inl (.inl v))))).1)) =
        (if m0 < m1 then if m1 < m2 then A 0 else if m0 < m2 then A 0 else A 2
         else if m0 < m2 then A 1 else if m1 < m2 then A 1 else A 2) ∧
      (Finset.univ.image (fun v : V ↦ (iso'.symm (.inr (.inr (.inl (.inr v))))).1)) =
        (if m0 < m1 then if m1 < m2 then A 1 else if m0 < m2 then A 2 else A 0
         else if m0 < m2 then A 0 else if m1 < m2 then A 2 else A 1) ∧
      (Finset.univ.image (fun v : V ↦ (iso'.symm (.inr (.inr (.inr v)))).1)) =
        (if m0 < m1 then if m1 < m2 then A 2 else if m0 < m2 then A 1 else A 1
         else if m0 < m2 then A 2 else if m1 < m2 then A 0 else A 0) := by
    dsimp only [iso', perm3]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> ext u <;> simp [A]
  rcases heq_sets with ⟨hS0, hS1, hS2⟩
  split_ifs at hS0 hS1 hS2 with h1 h2 h3 h4 h5
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨h1, h2⟩
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨h3, by omega⟩
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨by omega, h1⟩
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨by omega, h4⟩
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨h5, by omega⟩
  · dsimp only [ne₀, ne₁, ne₂]; rw [hS0, hS1, hS2]; intro _ _ _; exact ⟨by omega, by omega⟩

end Papers.arxiv_2602_22089
