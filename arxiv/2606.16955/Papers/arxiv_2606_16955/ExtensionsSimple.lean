module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.SubgraphHelpers

/-!
# Simple Extensions of Conform Systems (`fact:simple-ext`)

Extending an `n`-conform `F`-system by a single copy `F'` intersecting in at most one vertex or
in one shared edge preserves `n`-conformity (Fact 3.2 of `arXiv:2606.16955`).

* `isConform_simple_ext` (`fact:simple-ext`): extending `(B, ℬ)` by `φ'` when
  `|(range φ') ∩ B.verts| ≤ 1` or `(range φ') ∩ B.verts ∈ E(F') ∩ E(B)` preserves `n`-conformity.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

section SimpleExt

variable {W V : Type*} [LinearOrder W] [LinearOrder V]

omit [LinearOrder W] [LinearOrder V] in
private lemma simpleExt_cliqueNum_le {B F' : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} [Finite B.verts] [Finite F'.verts]
    (hinter_no : ∀ u v : V, u ∈ B.verts \ F'.verts → v ∈ F'.verts \ B.verts →
      ¬ (B ⊔ F').Adj u v)
    (hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ F').Adj u v → B.Adj u v)
    (hindF' : ∀ u v : V, u ∈ F'.verts → v ∈ F'.verts → (B ⊔ F').Adj u v → F'.Adj u v)
    (hωB : B.coe.cliqueNum = F.cliqueNum) (hωF' : F'.coe.cliqueNum = F.cliqueNum) :
    (B ⊔ F').coe.cliqueNum ≤ F.cliqueNum := by
  classical
  have : Finite (B ⊔ F').verts := by
    change Finite ↑(B.verts ∪ F'.verts)
    exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
      (Set.finite_coe_iff.mp ‹_›))
  obtain ⟨t, ht⟩ := (B ⊔ F').coe.exists_isNClique_cliqueNum
  rw [← ht.card_eq]
  by_cases hsubB : ∀ v ∈ t, v.1 ∈ B.verts
  · let t' : Finset B.verts := t.attach.map
      ⟨fun v : { x : (B ⊔ F').verts // x ∈ t } => ⟨v.1.1, hsubB v.1 v.2⟩, fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : B.verts => (x : V)) h))⟩
    have hclq : B.coe.IsClique (t' : Set B.verts) := by
      intro x hx y hy hne
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨⟨vx, hvx⟩, _, rfl⟩ := hx
      obtain ⟨⟨vy, hvy⟩, _, rfl⟩ := hy
      have hvne : vx ≠ vy := fun h => hne (Subtype.ext (congrArg (fun z : (B ⊔ F').verts =>
        (z : V)) h))
      exact hindB vx.1 vy.1 (hsubB vx hvx) (hsubB vy hvy) (ht.isClique hvx hvy hvne)
    have hcard : t'.card = t.card := by simp [t']
    exact hcard ▸ hωB ▸ hclq.card_le_cliqueNum
  · push Not at hsubB
    obtain ⟨u, hu, huB⟩ := hsubB
    have hsubF' : ∀ v ∈ t, v.1 ∈ F'.verts := by
      intro v hv
      have huF' : u.1 ∈ F'.verts := u.2.resolve_left huB
      by_contra hvF'
      have hvB : v.1 ∈ B.verts := v.2.resolve_right hvF'
      have hvne : v ≠ u := fun h => hvF' (h ▸ huF')
      exact hinter_no v.1 u.1 ⟨hvB, hvF'⟩ ⟨huF', huB⟩ (ht.isClique hv hu hvne)
    let t' : Finset F'.verts := t.attach.map
      ⟨fun v : { x : (B ⊔ F').verts // x ∈ t } => ⟨v.1.1, hsubF' v.1 v.2⟩, fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : F'.verts => (x : V)) h))⟩
    have hclq : F'.coe.IsClique (t' : Set F'.verts) := by
      intro x hx y hy hne
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨⟨vx, hvx⟩, _, rfl⟩ := hx
      obtain ⟨⟨vy, hvy⟩, _, rfl⟩ := hy
      have hvne : vx ≠ vy := fun h => hne (Subtype.ext (congrArg (fun z : (B ⊔ F').verts =>
        (z : V)) h))
      exact hindF' vx.1 vy.1 (hsubF' vx hvx) (hsubF' vy hvy) (ht.isClique hvx hvy hvne)
    have hcard : t'.card = t.card := by simp [t']
    exact hcard ▸ hωF' ▸ hclq.card_le_cliqueNum

private lemma mem_support_endpoints_of_length_le_one {α : Type*} {G : SimpleGraph α}
    {a b : α} (w : G.Walk a b) (hw : w.length ≤ 1) {z : α} (hz : z ∈ w.support) :
    z = a ∨ z = b := by
  cases w with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz
  | cons _ q =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      exact hz
    | cons _ _ => simp at hw

/-- Fact 3.2 (`fact:simple-ext`): extending an `n`-conform `F`-system `(B, ℬ)` by a copy
`φ'` satisfying `|V(F') ∩ V(B)| ≤ 1` or `V(F') ∩ V(B) ∈ E(F') ∩ E(B)` produces an
`n`-conform `F`-system. -/
theorem isConform_simple_ext {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {ℬ : Set (W ↪o V)} {φ' : W ↪o V} {n : ℕ}
    [Finite W] [Finite B.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hinter : (Set.range φ' ∩ B.verts).Subsingleton ∨
      ∃ u v : V, B.Adj u v ∧ (copySubgraph F φ').Adj u v ∧
        Set.range φ' ∩ B.verts = {u, v}) :
    (∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ copySubgraph F φ') F φ) ∧
      IsConform F (B ⊔ copySubgraph F φ').coe
        (copySet (B ⊔ copySubgraph F φ') F (insert φ' ℬ)) n := by
  classical
  let F' := copySubgraph F φ'
  have hind_agree : ∀ u v : V, u ∈ B.verts → v ∈ B.verts →
      u ∈ F'.verts → v ∈ F'.verts → (B.Adj u v ↔ F'.Adj u v) := by
    intro u v huB hvB huF hvF
    rcases hinter with hs | ⟨a, b, habB, habF, heq⟩
    · have heq_uv : u = v := hs ⟨huF, huB⟩ ⟨hvF, hvB⟩
      subst heq_uv
      simp [B.loopless.irrefl, F'.loopless.irrefl]
    · have hu_ab : u ∈ ({a, b} : Set V) := heq ▸ ⟨huF, huB⟩
      have hv_ab : v ∈ ({a, b} : Set V) := heq ▸ ⟨hvF, hvB⟩
      rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
      · simp [B.loopless.irrefl, F'.loopless.irrefl]
      · exact iff_of_true habB habF
      · exact iff_of_true habB.symm habF.symm
      · simp [B.loopless.irrefl, F'.loopless.irrefl]
  have hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ F').Adj u v → B.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with h1 | h2
    · exact h1
    · exact (hind_agree u v hu hv h2.fst_mem h2.snd_mem).mpr h2
  have hindF' : ∀ u v : V, u ∈ F'.verts → v ∈ F'.verts → (B ⊔ F').Adj u v → F'.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with h1 | h2
    · exact (hind_agree u v h1.fst_mem h1.snd_mem hu hv).mp h1
    · exact h2
  have hIndExt : ∀ φ ∈ insert φ' ℬ, IsIndCopyIn (B ⊔ F') F φ := by
    rintro φ (rfl | hφ)
    · refine ⟨fun w => Or.inr (Set.mem_range_self w), fun u v => ?_⟩
      exact ⟨fun h => (copySubgraph_adj_apply F φ u v).mp
        (hindF' (φ u) (φ v) (Set.mem_range_self u) (Set.mem_range_self v) h),
        fun h => Or.inr ((copySubgraph_adj_apply F φ u v).mpr h)⟩
    · refine ⟨fun w => Or.inl ((hB φ hφ).mem_verts w), fun u v => ?_⟩
      exact ⟨fun h => ((hB φ hφ).map_adj_iff u v).mp
        (hindB (φ u) (φ v) ((hB φ hφ).mem_verts u) ((hB φ hφ).mem_verts v) h),
        fun h => Or.inl (((hB φ hφ).map_adj_iff u v).mpr h)⟩
  have hinter_no : ∀ u v : V, u ∈ B.verts \ F'.verts → v ∈ F'.verts \ B.verts →
      ¬ (B ⊔ F').Adj u v := by
    rintro u v ⟨_, hu2⟩ ⟨_, hv1⟩ (h1 | h2)
    · exact hv1 h1.snd_mem
    · exact hu2 h2.fst_mem
  have hcleanB : ∀ φ₁ ∈ ℬ, ∀ φ₂ ∈ ℬ, φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ₁) (Set.range φ₂) :=
    fun φ₁ h1 φ₂ h2 h12 => hasCleanIntersection_spanningCoe_of_le le_sup_left
      (hasCleanIntersection_spanningCoe_of_conform hB hconf h1 h2 h12)
  have hclean_cross : ∀ φ ∈ ℬ,
      HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ) (Set.range φ') := by
    intro φ hφ
    have hsub : Set.range φ ∩ Set.range φ' ⊆ Set.range φ' ∩ B.verts := by
      intro z ⟨hz1, hz2⟩
      exact ⟨hz2, (hB φ hφ).range_subset hz1⟩
    rcases hinter with hs | ⟨u, v, _, habF, heq⟩
    · exact Or.inl fun x hx y hy => hs (hsub hx) (hsub hy)
    · have hclean_top : HasCleanIntersection (B ⊔ F').spanningCoe (Set.range φ') B.verts :=
        Or.inr ⟨u, v, Or.inr habF, heq⟩
      exact hasCleanIntersection_of_inter_subset hsub hclean_top
  refine ⟨hIndExt, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (i) Clean intersections
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_copySet_iff] at hf₁ hf₂
    have hneφ : f₁.valOrderEmbedding ≠ f₂.valOrderEmbedding :=
      fun h => hne (OrderedIndCopy.valOrderEmbedding_injective h)
    rw [hasCleanIntersection_coe_iff, ← f₁.range_valOrderEmbedding, ← f₂.range_valOrderEmbedding]
    rcases hf₁ with h1 | h1 <;> rcases hf₂ with h2 | h2
    · exact (hneφ (h1.trans h2.symm)).elim
    · rw [h1]; exact (hclean_cross _ h2).symm
    · rw [h2]; exact hclean_cross _ h1
    · exact hcleanB _ h1 _ h2 hneφ
  · -- (ii) Clique number
    have : Finite (B ⊔ F').verts := by
      change Finite ↑(B.verts ∪ F'.verts)
      exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
        (Set.finite_coe_iff.mp (finite_copySubgraph_verts F φ')))
    refine le_antisymm
      (simpleExt_cliqueNum_le hinter_no hindB hindF' hconf.cliqueNum_eq
        (copySubgraph_cliqueNum F φ'))
      (cliqueNum_le_of_hom
        (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding.toHom)
  · -- (iii) Odd girth
    rw [le_eoddGirth]
    intro a W₀ _ hW₀_odd
    suffices hrec : ∀ m : ℕ, ∀ (a : (B ⊔ F').verts) (w : (B ⊔ F').coe.Walk a a),
        w.length = m → Odd w.length → min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m by
      exact hrec W₀.length a W₀ rfl hW₀_odd
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a w hm hodd
      by_cases hallB : ∀ z ∈ w.support, z.1 ∈ B.verts
      · obtain ⟨w₁, hw₁len, _⟩ := walkPullSubgraph w (hallB a (Walk.start_mem_support _))
          (hallB a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindB w hallB)
        have hw₁_odd : Odd w₁.length := by simpa [hw₁len] using hodd
        exact hconf.eoddGirth_ge.trans ((Walk.eoddGirth_le_length_of_odd hw₁_odd).trans
          (ENat.natCast_le_natCast.mpr (by omega)))
      · by_cases hallF' : ∀ z ∈ w.support, z.1 ∈ F'.verts
        · obtain ⟨w₂, hw₂len, _⟩ := walkPullSubgraph w (hallF' a (Walk.start_mem_support _))
            (hallF' a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindF' w hallF')
          have hw₂_odd : Odd w₂.length := by simpa [hw₂len] using hodd
          have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
            rw [copySubgraph_eoddGirth]
            exact min_le_left _ _
          exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hw₂_odd).trans
            (ENat.natCast_le_natCast.mpr (by omega)))
        · push Not at hallB hallF'
          obtain ⟨v₀, hv₀_supp, hv₀_notB⟩ := hallB
          obtain ⟨u₀, hu₀_supp, hu₀_notF'⟩ := hallF'
          let w₁ := w.rotate u₀ hu₀_supp
          have hw₁_len : w₁.length = m := by simp [w₁, hm]
          have hw₁_odd : Odd w₁.length := by simpa [w₁] using hodd
          have hv₀_w₁ : v₀ ∈ w₁.support := (Walk.mem_support_rotate_iff w u₀ hu₀_supp).mpr hv₀_supp
          have hu₀_B : u₀.1 ∈ B.verts := u₀.2.resolve_right hu₀_notF'
          let S : Set (B ⊔ F').verts := { z | z.1 ∈ B.verts }
          obtain ⟨b, c, hbB, hcB, pL, E, pR, hw₁_eq, hE_len, hv₀_E,
              b₁, c₁, h₁, q₁, q₂, h₂, hE_eq, hq₁, hq₂⟩ :=
            extractExcursion S w₁ hu₀_B hu₀_B hv₀_w₁ hv₀_notB
          have hE_ge2 : 2 ≤ E.length := hE_eq ▸ hE_len
          rw [hE_eq] at hv₀_E
          have hEx := excursion_darts_in_right_of_sup (B₁ := B) (B₂ := F') (b := b) (c := c)
            (w₀ := v₀) (b₁ := b₁) (c₁ := c₁) (h₁ := h₁) (q₁ := q₁) (q₂ := q₂) (h₂ := h₂) hq₁ hq₂
          have hE_darts : ∀ d ∈ E.darts, F'.Adj d.fst.1 d.snd.1 := by
            rw [hE_eq]; exact hEx.2.2
          obtain ⟨E₂, hE₂len, _⟩ := walkPullSubgraph E hEx.1 hEx.2.1 hE_darts
          let w_rem := pR.append pL
          have hw_rem_sum : E.length + w_rem.length = m := by
            have := congrArg Walk.length hw₁_eq
            simp only [Walk.length_append, hw₁_len] at this
            simp only [w_rem, Walk.length_append]
            omega
          have hu₀_rem : u₀ ∈ w_rem.support := by simp [w_rem, Walk.mem_support_append_iff]
          have hw_rem_ge2 : 2 ≤ w_rem.length := by
            by_contra hlt
            have hle1 : w_rem.length ≤ 1 := by omega
            rcases mem_support_endpoints_of_length_le_one w_rem hle1 hu₀_rem with rfl | rfl
            · exact hu₀_notF' hEx.2.1
            · exact hu₀_notF' hEx.1
          by_cases hbc : b = c
          · by_cases hE_odd : Odd E.length
            · let E₂' : F'.coe.Walk ⟨b.1, hEx.1⟩ ⟨b.1, hEx.1⟩ :=
                E₂.copy rfl (Subtype.ext (congrArg Subtype.val hbc).symm)
              have hE₂'_len : E₂'.length = E.length := (Walk.length_copy E₂ _ _).trans hE₂len
              have hE₂'_odd : Odd E₂'.length := hE₂'_len ▸ hE_odd
              have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
                rw [copySubgraph_eoddGirth]; exact min_le_left _ _
              exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hE₂'_odd).trans
                (ENat.natCast_le_natCast.mpr (by omega)))
            · rw [Nat.not_odd_iff_even] at hE_odd
              have hrem_odd : Odd w_rem.length := by
                by_contra hne
                rw [Nat.not_odd_iff_even] at hne
                exact (Nat.not_even_iff_odd.mpr (hw_rem_sum ▸ (hm ▸ hodd))) (hE_odd.add hne)
              let w_rem' := w_rem.copy rfl hbc
              have hrem'_len : w_rem'.length = w_rem.length := Walk.length_copy w_rem _ _
              have hrem_lt : w_rem'.length < m := by omega
              have hrem'_odd : Odd w_rem'.length := hrem'_len ▸ hrem_odd
              exact (ih w_rem'.length hrem_lt c w_rem' rfl hrem'_odd).trans
                (ENat.natCast_le_natCast.mpr hrem_lt.le)
          · have hF'_adj : F'.Adj b.1 c.1 := by
              rcases hinter with hs | ⟨u, v, _, huvF, heq⟩
              · exact absurd (Subtype.ext (hs ⟨hEx.1, hbB⟩ ⟨hEx.2.1, hcB⟩)) hbc
              · have hb_uv : b.1 ∈ ({u, v} : Set V) := heq ▸ ⟨hEx.1, hbB⟩
                have hc_uv : c.1 ∈ ({u, v} : Set V) := heq ▸ ⟨hEx.2.1, hcB⟩
                rcases hb_uv with hb1 | hb1 <;> rcases hc_uv with hc1 | hc1
                · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
                · exact hb1 ▸ hc1 ▸ huvF
                · exact hb1 ▸ hc1 ▸ huvF.symm
                · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
            by_cases hE_odd : Odd E.length
            · have hE_ge3 : 3 ≤ E.length := by
                obtain ⟨k, hk⟩ := hE_odd
                omega
              let e_bc : (B ⊔ F').coe.Adj b c := Or.inr hF'_adj
              let w' := e_bc.toWalk.append w_rem
              have hw'_len : w'.length < m := by
                have hlen : w'.length = w_rem.length + 1 := by simp [w']
                omega
              have hw'_odd : Odd w'.length := by
                have hlen : w'.length = w_rem.length + 1 := by simp [w']
                have hm_odd : Odd (E.length + w_rem.length) := hw_rem_sum ▸ (hm ▸ hodd)
                rw [Nat.odd_iff] at hm_odd hE_odd ⊢
                omega
              exact (ih w'.length hw'_len b w' rfl hw'_odd).trans
                (ENat.natCast_le_natCast.mpr hw'_len.le)
            · rw [Nat.not_odd_iff_even] at hE_odd
              let E_closed : F'.coe.Walk ⟨b.1, hEx.1⟩ ⟨b.1, hEx.1⟩ := E₂.concat hF'_adj.symm
              have hEc_len_eq : E_closed.length = E.length + 1 :=
                (Walk.length_concat E₂ _).trans (congrArg (· + 1) hE₂len)
              have hEc_odd : Odd E_closed.length := hEc_len_eq ▸ hE_odd.add_one
              have hEc_len : E_closed.length ≤ m := by omega
              have hF'_og : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ F'.coe.eoddGirth := by
                rw [copySubgraph_eoddGirth]; exact min_le_left _ _
              exact hF'_og.trans ((Walk.eoddGirth_le_length_of_odd hEc_odd).trans
                (ENat.natCast_le_natCast.mpr hEc_len))
  · -- (iv) n-inducedness
    intro f hf
    rw [mem_copySet_iff] at hf
    let φ := f.valOrderEmbedding
    rcases hf with hφ | hφ
    · have hEq : f = (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective hφ
      rw [hEq]
      intro x y _ p hp ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x y : W⦄
          (p : (B ⊔ F').coe.Walk ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy x)
            ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy y)),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy) → F.edist x y < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x y p hplen ⟨v, hv_supp, hv_range⟩
        have hv_notF' : v.1 ∉ F'.verts := by
          rintro ⟨a, ha⟩
          have ha' : ((hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy a : V) = v.1 := ha
          exact hv_range ⟨a, Subtype.ext ha'⟩
        let S : Set (B ⊔ F').verts := { z | z.1 ∈ F'.verts }
        obtain ⟨b, c, hbF', hcF', pL, E, pR, hp_eq, hE_len, _,
            b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩ :=
          extractExcursion S p (Set.mem_range_self x) (Set.mem_range_self y) hv_supp hv_notF'
        have hb₁B : b₁.1 ∉ F'.verts := hq₁ b₁ (Walk.start_mem_support _)
        have hc₁B : c₁.1 ∉ F'.verts := hq₂ c₁ (Walk.end_mem_support _)
        have hheadB : B.Adj b.1 b₁.1 := by
          rcases h₁ with hadj1 | hadj2
          · exact hadj1
          · exact (hb₁B hadj2.snd_mem).elim
        have hlastB : B.Adj c₁.1 c.1 := by
          rcases h₂ with hadj1 | hadj2
          · exact hadj1
          · exact (hc₁B hadj2.fst_mem).elim
        have hlen_eq : pL.length +
            ((Walk.cons h₁ q₁).append (q₂.concat h₂)).length + pR.length = p.length := by
          have hlen := congrArg Walk.length hp_eq
          simp only [Walk.length_append, Walk.length_cons, Walk.length_concat] at hlen ⊢
          omega
        by_cases hbc : b = c
        · let p' := pL.append (pR.copy hbc.symm rfl)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + pR.length := by
              simp [p', Walk.length_append, Walk.length_copy]
            omega
          by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding hsub').trans_lt
              (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
        · have hadj : (B ⊔ F').coe.Adj b c := by
            rcases hinter with hs | ⟨u, v', huvB, _, heq⟩
            · exact absurd (Subtype.ext (hs ⟨hbF', hheadB.fst_mem⟩ ⟨hcF', hlastB.snd_mem⟩)) hbc
            · have hb_uv : b.1 ∈ ({u, v'} : Set V) := heq ▸ ⟨hbF', hheadB.fst_mem⟩
              have hc_uv : c.1 ∈ ({u, v'} : Set V) := heq ▸ ⟨hcF', hlastB.snd_mem⟩
              rcases hb_uv with hb1 | hb1 <;> rcases hc_uv with hc1 | hc1
              · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
              · exact Or.inl (hb1 ▸ hc1 ▸ huvB)
              · exact Or.inl (hb1 ▸ hc1 ▸ huvB.symm)
              · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
          let p' := pL.append (hadj.toWalk.append pR)
          have hp'_lt : p'.length < k := by
            have hp'_eq : p'.length = pL.length + 1 + pR.length := by
              simp [p', Walk.length_append]
              omega
            omega
          by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy
          · exact (edist_le_length_of_support_subset_range
              (hIndExt φ' (Set.mem_insert φ' ℬ)).toOrderedIndCopy.toGraphEmbedding hsub').trans_lt
              (ENat.natCast_lt_natCast.mpr hp'_lt)
          · push Not at hsub'
            exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
              (ENat.natCast_lt_natCast.mpr hp'_lt)
    · have hEq : f = (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective rfl
      rw [hEq]
      let fB := (hB φ hφ).toOrderedIndCopy
      have hind_fB : IsNInduced fB.toGraphEmbedding n :=
        hconf.nInduced fB ((hB φ hφ).toOrderedIndCopy_mem_copySet hφ)
      intro x y _ p hp ⟨v, hv_supp, hv_range⟩ hplen
      suffices hrec : ∀ k ≤ n, ∀ ⦃x y : W⦄
          (p : (B ⊔ F').coe.Walk ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy x)
            ((hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy y)),
          p.length = k → (∃ v ∈ p.support, v ∉ Set.range
            (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy) → F.edist x y < k by
        exact hrec p.length hplen p rfl ⟨v, hv_supp, hv_range⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkn x y p hplen ⟨v, hv_supp, hv_range⟩
        by_cases hallB : ∀ z ∈ p.support, z.1 ∈ B.verts
        · obtain ⟨pB, hpBlen, hpBsupp⟩ := walkPullSubgraph p ((hB φ hφ).mem_verts x)
            ((hB φ hφ).mem_verts y) (darts_adj_in_of_induced hindB p hallB)
          let pB' : B.coe.Walk (fB x) (fB y) := pB.copy rfl rfl
          have hvB : ∃ w ∈ pB'.support, w ∉ Set.range fB := by
            obtain ⟨hvB, hvmem⟩ := (hpBsupp v.1).mpr ⟨v.2, hv_supp⟩
            refine ⟨⟨v.1, hvB⟩, hvmem, ?_⟩
            rintro ⟨a, ha⟩
            have ha' : (fB a : V) = v.1 := congrArg Subtype.val ha
            exact hv_range ⟨a, Subtype.ext ha'⟩
          have hpB'_len : pB'.length = k := (Walk.length_copy pB _ _).trans (hpBlen.trans hplen)
          have hlt := (isNInduced_iff_walk fB.toGraphEmbedding n).mp hind_fB pB' hvB
            (hpB'_len.symm ▸ hkn)
          exact hpB'_len ▸ hlt
        · push Not at hallB
          obtain ⟨w₀, hw₀_supp, hw₀_notB⟩ := hallB
          let S : Set (B ⊔ F').verts := { z | z.1 ∈ B.verts }
          obtain ⟨b, c, hbB, hcB, pL, E, pR, hp_eq, hE_len, _,
              b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩ :=
            extractExcursion S p ((hB φ hφ).mem_verts x) ((hB φ hφ).mem_verts y) hw₀_supp hw₀_notB
          have hEx := excursion_darts_in_right_of_sup (B₁ := B) (B₂ := F') (b := b) (c := c)
            (w₀ := w₀) (b₁ := b₁) (c₁ := c₁) (h₁ := h₁) (q₁ := q₁) (q₂ := q₂) (h₂ := h₂) hq₁ hq₂
          have hlen_eq : pL.length +
              ((Walk.cons h₁ q₁).append (q₂.concat h₂)).length + pR.length = p.length := by
            have hlen := congrArg Walk.length hp_eq
            simp only [Walk.length_append, Walk.length_cons, Walk.length_concat] at hlen ⊢
            omega
          by_cases hbc : b = c
          · let p' := pL.append (pR.copy hbc.symm rfl)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + pR.length := by
                simp [p', Walk.length_append, Walk.length_copy]
              omega
            by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)
          · have hadj : (B ⊔ F').coe.Adj b c := by
              rcases hinter with hs | ⟨u, v', huvB, _, heq⟩
              · exact absurd (Subtype.ext (hs ⟨hEx.1, hbB⟩ ⟨hEx.2.1, hcB⟩)) hbc
              · have hb_uv : b.1 ∈ ({u, v'} : Set V) := heq ▸ ⟨hEx.1, hbB⟩
                have hc_uv : c.1 ∈ ({u, v'} : Set V) := heq ▸ ⟨hEx.2.1, hcB⟩
                rcases hb_uv with hb1 | hb1 <;> rcases hc_uv with hc1 | hc1
                · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
                · exact Or.inl (hb1 ▸ hc1 ▸ huvB)
                · exact Or.inl (hb1 ▸ hc1 ▸ huvB.symm)
                · exact (hbc (Subtype.ext (hb1.trans hc1.symm))).elim
            let p' := pL.append (hadj.toWalk.append pR)
            have hp'_lt : p'.length < k := by
              have hp'_eq : p'.length = pL.length + 1 + pR.length := by
                simp [p', Walk.length_append]
                omega
              omega
            by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy
            · exact (edist_le_length_of_support_subset_range
                (hIndExt φ (Set.mem_insert_of_mem φ' hφ)).toOrderedIndCopy.toGraphEmbedding
                hsub').trans_lt (ENat.natCast_lt_natCast.mpr hp'_lt)
            · push Not at hsub'
              exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
                (ENat.natCast_lt_natCast.mpr hp'_lt)

end SimpleExt

end Papers.arxiv_2606_16955
