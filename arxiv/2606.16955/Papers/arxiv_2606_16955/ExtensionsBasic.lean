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
# Union of Conform Systems (`lem:union-conform`)

Conformity preservation under uniting `n`-conform `F`-systems over a shared copy `φ₀` from
Section 3.1 of `arXiv:2606.16955`:

* `isConform_union` (`lem:union-conform`): uniting two `n`-conform systems intersecting in a
  single shared copy preserves `n`-conformity.
* `isConform_biSup`: iterated union over a nonempty `Finset` of `n`-conform systems sharing a
  common copy `φ₀`.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

section UnionConform

variable {W V : Type*} [LinearOrder W] [LinearOrder V]

private theorem isIndCopyIn_union_of_inter {B B' : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {ℬ ℬ' : Set (W ↪o V)}
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ) (hB' : ∀ φ ∈ ℬ', IsIndCopyIn B' F φ)
    {φ₀ : W ↪o V} (hφ₀ : φ₀ ∈ ℬ) (hφ₀' : φ₀ ∈ ℬ')
    (hinter : B ⊓ B' = copySubgraph F φ₀) :
    ∀ φ ∈ ℬ ∪ ℬ', IsIndCopyIn (B ⊔ B') F φ := by
  have hind_inter : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → B'.Adj u v → B.Adj u v := by
    intro u v hu hv hadj'
    have hu' : u ∈ (B ⊓ B').verts := ⟨hu, hadj'.fst_mem⟩
    have hv' : v ∈ (B ⊓ B').verts := ⟨hv, hadj'.snd_mem⟩
    rw [hinter, copySubgraph_verts] at hu' hv'
    obtain ⟨a, rfl⟩ := hu'
    obtain ⟨b, rfl⟩ := hv'
    exact ((hB φ₀ hφ₀).map_adj_iff a b).mpr (((hB' φ₀ hφ₀').map_adj_iff a b).mp hadj')
  have hind_inter' : ∀ u v : V, u ∈ B'.verts → v ∈ B'.verts → B.Adj u v → B'.Adj u v := by
    intro u v hu hv hadj
    have hu' : u ∈ (B ⊓ B').verts := ⟨hadj.fst_mem, hu⟩
    have hv' : v ∈ (B ⊓ B').verts := ⟨hadj.snd_mem, hv⟩
    rw [hinter, copySubgraph_verts] at hu' hv'
    obtain ⟨a, rfl⟩ := hu'
    obtain ⟨b, rfl⟩ := hv'
    exact ((hB' φ₀ hφ₀').map_adj_iff a b).mpr (((hB φ₀ hφ₀).map_adj_iff a b).mp hadj)
  rintro φ (hφ | hφ)
  · refine ⟨fun w => Or.inl ((hB φ hφ).mem_verts w), fun u v => ?_⟩
    rw [Subgraph.sup_adj]
    exact ⟨fun h => ((hB φ hφ).map_adj_iff u v).mp (h.elim id (fun h' =>
      hind_inter (φ u) (φ v) ((hB φ hφ).mem_verts u) ((hB φ hφ).mem_verts v) h')),
      fun h => Or.inl (((hB φ hφ).map_adj_iff u v).mpr h)⟩
  · refine ⟨fun w => Or.inr ((hB' φ hφ).mem_verts w), fun u v => ?_⟩
    rw [Subgraph.sup_adj]
    exact ⟨fun h => ((hB' φ hφ).map_adj_iff u v).mp (h.elim (fun h1 =>
      hind_inter' (φ u) (φ v) ((hB' φ hφ).mem_verts u) ((hB' φ hφ).mem_verts v) h1) id),
      fun h => Or.inr (((hB' φ hφ).map_adj_iff u v).mpr h)⟩

omit [LinearOrder W] [LinearOrder V] in
private theorem union_cliqueNum_le {B B' : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} [Finite B.verts] [Finite B'.verts]
    (hinter_verts : ∀ u v : V, u ∈ B.verts \ B'.verts → v ∈ B'.verts \ B.verts →
      ¬ (B ⊔ B').Adj u v)
    (hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ B').Adj u v → B.Adj u v)
    (hindB' : ∀ u v : V, u ∈ B'.verts → v ∈ B'.verts → (B ⊔ B').Adj u v → B'.Adj u v)
    (hωB : B.coe.cliqueNum = F.cliqueNum) (hωB' : B'.coe.cliqueNum = F.cliqueNum) :
    (B ⊔ B').coe.cliqueNum ≤ F.cliqueNum := by
  classical
  have : Finite (B ⊔ B').verts := by
    change Finite ↑(B.verts ∪ B'.verts)
    exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
      (Set.finite_coe_iff.mp ‹_›))
  obtain ⟨t, ht⟩ := (B ⊔ B').coe.exists_isNClique_cliqueNum
  rw [← ht.card_eq]
  by_cases hsubB : ∀ v ∈ t, v.1 ∈ B.verts
  · let t' : Finset B.verts := t.attach.map
      ⟨fun v : { x : (B ⊔ B').verts // x ∈ t } => ⟨v.1.1, hsubB v.1 v.2⟩, fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : B.verts => (x : V)) h))⟩
    have hclq : B.coe.IsClique (t' : Set B.verts) := by
      intro x hx y hy hne
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨⟨vx, hvx⟩, _, rfl⟩ := hx
      obtain ⟨⟨vy, hvy⟩, _, rfl⟩ := hy
      have hvne : vx ≠ vy := fun h => hne (Subtype.ext (congrArg (fun z : (B ⊔ B').verts =>
        (z : V)) h))
      exact hindB vx.1 vy.1 (hsubB vx hvx) (hsubB vy hvy) (ht.isClique hvx hvy hvne)
    have hcard : t'.card = t.card := by simp [t']
    exact hcard ▸ hωB ▸ hclq.card_le_cliqueNum
  · push Not at hsubB
    obtain ⟨u, hu, huB⟩ := hsubB
    have hsubB' : ∀ v ∈ t, v.1 ∈ B'.verts := by
      intro v hv
      have huB' : u.1 ∈ B'.verts := u.2.resolve_left huB
      by_contra hvB'
      have hvB : v.1 ∈ B.verts := v.2.resolve_right hvB'
      have hvne : v ≠ u := fun h => hvB' (h ▸ huB')
      exact hinter_verts v.1 u.1 ⟨hvB, hvB'⟩ ⟨huB', huB⟩ (ht.isClique hv hu hvne)
    let t' : Finset B'.verts := t.attach.map
      ⟨fun v : { x : (B ⊔ B').verts // x ∈ t } => ⟨v.1.1, hsubB' v.1 v.2⟩, fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : B'.verts => (x : V)) h))⟩
    have hclq : B'.coe.IsClique (t' : Set B'.verts) := by
      intro x hx y hy hne
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨⟨vx, hvx⟩, _, rfl⟩ := hx
      obtain ⟨⟨vy, hvy⟩, _, rfl⟩ := hy
      have hvne : vx ≠ vy := fun h => hne (Subtype.ext (congrArg (fun z : (B ⊔ B').verts =>
        (z : V)) h))
      exact hindB' vx.1 vy.1 (hsubB' vx hvx) (hsubB' vy hvy) (ht.isClique hvx hvy hvne)
    have hcard : t'.card = t.card := by simp [t']
    exact hcard ▸ hωB' ▸ hclq.card_le_cliqueNum

private theorem union_eoddGirth_step {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {φ₀ : W ↪o V} {n m : ℕ}
    (hφ₀_1 : IsIndCopyIn B₁ F φ₀)
    (hφ₀_ind1 : IsNInduced hφ₀_1.toOrderedIndCopy.toGraphEmbedding n)
    (hinter_verts : (B₁ ⊓ B₂).verts = Set.range φ₀)
    (hog₁ : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ B₁.coe.eoddGirth)
    (hsup_eq : ∀ k < m, ∀ (a : (B₁ ⊔ B₂).verts) (w : (B₁ ⊔ B₂).coe.Walk a a),
      w.length = k → Odd w.length → min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ w.length)
    {x₁ x₂ u₀ : (B₁ ⊔ B₂).verts}
    (P : (B₁ ⊔ B₂).coe.Walk x₁ x₂) (Q : (B₁ ⊔ B₂).coe.Walk x₂ x₁)
    (hx₁ : x₁.1 ∈ B₁.verts ∩ B₂.verts) (hx₂ : x₂.1 ∈ B₁.verts ∩ B₂.verts)
    (hP_darts : ∀ d ∈ P.darts, B₁.Adj d.fst.1 d.snd.1)
    (hP_len2 : 2 ≤ P.length) (hu₀ : u₀ ∈ P.support) (hu₀_not : u₀.1 ∉ B₂.verts)
    (hPQ_len : 2 * P.length ≤ P.length + Q.length)
    (hm : P.length + Q.length = m) (hodd : Odd (P.length + Q.length)) :
    min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ m := by
  have hm_odd : m % 2 = 1 := Nat.odd_iff.mp (hm ▸ hodd)
  by_cases hn_le : n ≤ P.length
  · have hge : 2 * n + 1 ≤ m := by omega
    exact le_trans (min_le_right _ _) (ENat.natCast_le_natCast.mpr hge)
  · have hP_lt : P.length < n := Nat.lt_of_not_le hn_le
    obtain ⟨P₁, hP₁len, hP₁supp⟩ := walkPullSubgraph P hx₁.1 hx₂.1 hP_darts
    by_cases hx_eq : x₁ = x₂
    · have hQ_lt : Q.length < m := by omega
      by_cases hP_odd : Odd P.length
      · have hle : B₁.coe.eoddGirth ≤ P₁.length := by
          let P₁' : B₁.coe.Walk ⟨x₁.1, hx₁.1⟩ ⟨x₁.1, hx₁.1⟩ :=
            P₁.copy rfl (Subtype.ext (congrArg Subtype.val hx_eq).symm)
          have hP₁'_odd : Odd P₁'.length := by simpa [P₁', hP₁len] using hP_odd
          simpa [P₁', hP₁len] using Walk.eoddGirth_le_length_of_odd hP₁'_odd
        exact hog₁.trans (hle.trans (ENat.natCast_le_natCast.mpr (by omega)))
      · have hQ_odd : Odd Q.length := by
          rw [Nat.not_odd_iff_even] at hP_odd
          by_contra hne
          rw [Nat.not_odd_iff_even] at hne
          exact (Nat.not_even_iff_odd.mpr hodd) (hP_odd.add hne)
        let Q' : (B₁ ⊔ B₂).coe.Walk x₂ x₂ := Q.copy rfl hx_eq
        have hQ'_len : Q'.length = Q.length := Walk.length_copy _ _ _
        have hQ'_odd : Odd Q'.length := by simpa [hQ'_len] using hQ_odd
        exact (hsup_eq Q'.length (by omega) x₂ Q' rfl hQ'_odd).trans
          (ENat.natCast_le_natCast.mpr (by omega))
    · have hx₁_r : x₁.1 ∈ Set.range φ₀ := hinter_verts ▸ hx₁
      have hx₂_r : x₂.1 ∈ Set.range φ₀ := hinter_verts ▸ hx₂
      obtain ⟨a₁, ha₁⟩ := hx₁_r
      obtain ⟨a₂, ha₂⟩ := hx₂_r
      let P₁φ : B₁.coe.Walk (hφ₀_1.toOrderedIndCopy a₁) (hφ₀_1.toOrderedIndCopy a₂) :=
        P₁.copy (Subtype.ext ha₁.symm) (Subtype.ext ha₂.symm)
      have hu₀_mem : ∃ w ∈ P₁φ.support, w ∉ Set.range hφ₀_1.toOrderedIndCopy := by
        obtain ⟨hu₀₁, hu₀P⟩ := (hP₁supp u₀.1).mpr ⟨u₀.2, hu₀⟩
        refine ⟨⟨u₀.1, hu₀₁⟩, by simpa [P₁φ] using hu₀P, ?_⟩
        rintro ⟨a, ha⟩
        have hu₀_r : u₀.1 ∈ Set.range φ₀ := ⟨a, by simpa using congrArg Subtype.val ha⟩
        rw [← hinter_verts] at hu₀_r
        exact hu₀_not hu₀_r.2
      have hdist_lt : F.edist a₁ a₂ < P₁φ.length :=
        (isNInduced_iff_walk hφ₀_1.toOrderedIndCopy.toGraphEmbedding n).mp hφ₀_ind1
          P₁φ hu₀_mem (by simpa [P₁φ, hP₁len] using hP_lt.le)
      have hne_top : F.edist a₁ a₂ ≠ ⊤ := ne_top_of_lt hdist_lt
      obtain ⟨qF, hqF⟩ := exists_walk_of_edist_ne_top hne_top
      have hqF_lt : qF.length < P.length :=
        Nat.cast_lt (α := ℕ∞).mp (by simpa [hqF, P₁φ, hP₁len] using hdist_lt)
      let emb₁ : F →g B₁.coe := hφ₀_1.toOrderedIndCopy.toGraphEmbedding.toHom
      let embS : F →g (B₁ ⊔ B₂).coe :=
        (Subgraph.inclusion (le_sup_left : B₁ ≤ B₁ ⊔ B₂)).comp emb₁
      let Q₁ : B₁.coe.Walk ⟨x₁.1, hx₁.1⟩ ⟨x₂.1, hx₂.1⟩ :=
        (qF.map emb₁).copy (Subtype.ext ha₁) (Subtype.ext ha₂)
      let Qs : (B₁ ⊔ B₂).coe.Walk x₁ x₂ :=
        (qF.map embS).copy (Subtype.ext ha₁) (Subtype.ext ha₂)
      have hQ₁_len : Q₁.length = qF.length := by simp [Q₁]
      have hQs_len : Qs.length = qF.length := by simp [Qs]
      by_cases hpar : Qs.length % 2 = P.length % 2
      · let W' := Qs.append Q
        have hW'_len : W'.length < m := by
          simp only [W', Walk.length_append, hQs_len]
          omega
        have hW'_odd : Odd W'.length := by
          rw [Nat.odd_iff]
          simp only [W', Walk.length_append]
          omega
        exact (hsup_eq W'.length hW'_len x₁ W' rfl hW'_odd).trans
          (ENat.natCast_le_natCast.mpr hW'_len.le)
      · let W_in : B₁.coe.Walk ⟨x₁.1, hx₁.1⟩ ⟨x₁.1, hx₁.1⟩ := P₁.append Q₁.reverse
        have hW_odd : Odd W_in.length := by
          rw [Nat.odd_iff]
          simp only [W_in, Walk.length_append, Walk.length_reverse, hP₁len, hQ₁_len]
          rw [hQs_len] at hpar
          omega
        have hW_len : W_in.length ≤ m := by
          simp only [W_in, Walk.length_append, Walk.length_reverse, hP₁len, hQ₁_len]
          omega
        exact hog₁.trans ((Walk.eoddGirth_le_length_of_odd hW_odd).trans
          (ENat.natCast_le_natCast.mpr hW_len))

private theorem union_nInduced_left {B B' : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {ℬ ℬ' : Set (W ↪o V)} {n : ℕ}
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ) (hB' : ∀ φ ∈ ℬ', IsIndCopyIn B' F φ)
    (hB_sup : ∀ φ ∈ ℬ ∪ ℬ', IsIndCopyIn (B ⊔ B') F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hconf' : IsConform F B'.coe (copySet B' F ℬ') n)
    {φ₀ : W ↪o V} (hφ₀' : φ₀ ∈ ℬ')
    (hinter_verts : (B ⊓ B').verts = Set.range φ₀)
    (hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ B').Adj u v → B.Adj u v)
    {φ : W ↪o V} (hφ : φ ∈ ℬ) :
    IsNInduced (hB_sup φ (Or.inl hφ)).toOrderedIndCopy.toGraphEmbedding n := by
  classical
  let f := (hB_sup φ (Or.inl hφ)).toOrderedIndCopy
  let fB := (hB φ hφ).toOrderedIndCopy
  let f₀B' := (hB' φ₀ hφ₀').toOrderedIndCopy
  have hind_fB : IsNInduced fB.toGraphEmbedding n :=
    hconf.nInduced fB ((hB φ hφ).toOrderedIndCopy_mem_copySet hφ)
  have hind_f₀B' : IsNInduced f₀B'.toGraphEmbedding n :=
    hconf'.nInduced f₀B' ((hB' φ₀ hφ₀').toOrderedIndCopy_mem_copySet hφ₀')
  rw [isNInduced_iff_walk]
  suffices hrec : ∀ k ≤ n, ∀ ⦃x y : W⦄ (p : (B ⊔ B').coe.Walk (f x) (f y)),
      p.length = k → (∃ v ∈ p.support, v ∉ Set.range f) → F.edist x y < k by
    intro x y p hv hlen
    exact hrec p.length hlen p rfl hv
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
      let S : Set (B ⊔ B').verts := { z | z.1 ∈ B.verts }
      obtain ⟨b, c, hbB, hcB, pL, E, pR, hp_eq, hE_len, hw₀_E,
          b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩ :=
        extractExcursion S p ((hB φ hφ).mem_verts x) ((hB φ hφ).mem_verts y) hw₀_supp hw₀_notB
      have hEx := excursion_darts_in_right_of_sup (B₁ := B) (B₂ := B') (b := b) (c := c)
        (w₀ := w₀) (b₁ := b₁) (c₁ := c₁) (h₁ := h₁) (q₁ := q₁) (q₂ := q₂) (h₂ := h₂) hq₁ hq₂
      have hb_inter : b.1 ∈ (B ⊓ B').verts := ⟨hbB, hEx.1⟩
      have hc_inter : c.1 ∈ (B ⊓ B').verts := ⟨hcB, hEx.2.1⟩
      rw [hinter_verts] at hb_inter hc_inter
      obtain ⟨a₁, ha₁⟩ := hb_inter
      obtain ⟨a₂, ha₂⟩ := hc_inter
      obtain ⟨E', hE'len, hE'supp⟩ := walkPullSubgraph _ hEx.1 hEx.2.1 hEx.2.2
      let E'φ : B'.coe.Walk (f₀B' a₁) (f₀B' a₂) :=
        E'.copy (Subtype.ext ha₁.symm) (Subtype.ext ha₂.symm)
      have hE_eq_sum : E'.length = (Walk.cons h₁ q₁).length + (q₂.concat h₂).length := by
        simpa only [Walk.length_append] using hE'len
      have hE_le_k : E'.length ≤ n := by
        have hlen := congrArg Walk.length hp_eq
        simp only [Walk.length_append] at hlen
        omega
      have hw₀_notin : ∃ w ∈ E'φ.support, w ∉ Set.range f₀B' := by
        obtain ⟨hw₀B', hw₀mem⟩ := (hE'supp w₀.1).mpr ⟨w₀.2, hw₀_E⟩
        refine ⟨⟨w₀.1, hw₀B'⟩, by simpa [E'φ] using hw₀mem, ?_⟩
        rintro ⟨a, ha⟩
        have ha' : (f₀B' a : V) = w₀.1 := congrArg Subtype.val ha
        have hw₀_r : w₀.1 ∈ Set.range φ₀ := ⟨a, ha'⟩
        rw [← hinter_verts] at hw₀_r
        exact hw₀_notB hw₀_r.1
      have hE'φ_len : E'φ.length = E'.length := Walk.length_copy _ _ _
      have hdist_lt : F.edist a₁ a₂ < E'φ.length :=
        (isNInduced_iff_walk f₀B'.toGraphEmbedding n).mp hind_f₀B' E'φ hw₀_notin
          (hE'φ_len.symm ▸ hE_le_k)
      obtain ⟨qF, hqF⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hdist_lt)
      let embS : F →g (B ⊔ B').coe :=
        (Subgraph.inclusion (le_sup_right : B' ≤ B ⊔ B')).comp f₀B'.toGraphEmbedding.toHom
      let Q : (B ⊔ B').coe.Walk b c :=
        (qF.map embS).copy (Subtype.ext ha₁) (Subtype.ext ha₂)
      have hQ_lt : Q.length < (Walk.cons h₁ q₁).length + (q₂.concat h₂).length := by
        have hQ_len_eq : Q.length = qF.length := by simp [Q]
        rw [hE'φ_len, hE_eq_sum, ← hqF] at hdist_lt
        exact Nat.cast_lt (α := ℕ∞).mp (hQ_len_eq.symm ▸ hdist_lt)
      let p' : (B ⊔ B').coe.Walk (f x) (f y) := pL.append (Q.append pR)
      have hp'_lt : p'.length < k := by
        have hlen := congrArg Walk.length hp_eq
        simp only [Walk.length_append] at hlen
        have hlen_eq' : p'.length = pL.length + Q.length + pR.length := by
          simp [p', Walk.length_append, Nat.add_assoc]
        omega
      by_cases hsub' : ∀ z ∈ p'.support, z ∈ Set.range f
      · exact (edist_le_length_of_support_subset_range f.toGraphEmbedding hsub').trans_lt
          (ENat.natCast_lt_natCast.mpr hp'_lt)
      · push Not at hsub'
        exact (ih p'.length hp'_lt (hp'_lt.le.trans hkn) p' rfl hsub').trans
          (ENat.natCast_lt_natCast.mpr hp'_lt)

omit [LinearOrder V] in
private lemma excursion_darts_in_left_of_sup {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)}
    {b c w₀ b₁ c₁ : (B₁ ⊔ B₂).verts}
    {h₁ : (B₁ ⊔ B₂).coe.Adj b b₁} {q₁ : (B₁ ⊔ B₂).coe.Walk b₁ w₀}
    {q₂ : (B₁ ⊔ B₂).coe.Walk w₀ c₁} {h₂ : (B₁ ⊔ B₂).coe.Adj c₁ c}
    (hq₁ : ∀ z ∈ q₁.support, z.1 ∉ B₂.verts)
    (hq₂ : ∀ z ∈ q₂.support, z.1 ∉ B₂.verts) :
    b.1 ∈ B₁.verts ∧ c.1 ∈ B₁.verts ∧
      ∀ d ∈ ((Walk.cons h₁ q₁).append (q₂.concat h₂)).darts, B₁.Adj d.fst.1 d.snd.1 := by
  have hb₁ : b₁.1 ∉ B₂.verts := hq₁ b₁ (Walk.start_mem_support _)
  have hc₁ : c₁.1 ∉ B₂.verts := hq₂ c₁ (Walk.end_mem_support _)
  have hhead : B₁.Adj b.1 b₁.1 := by
    rcases h₁ with hadj1 | hadj2
    · exact hadj1
    · exact (hb₁ hadj2.snd_mem).elim
  have hlast : B₁.Adj c₁.1 c.1 := by
    rcases h₂ with hadj1 | hadj2
    · exact hadj1
    · exact (hc₁ hadj2.fst_mem).elim
  refine ⟨hhead.fst_mem, hlast.snd_mem, ?_⟩
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  rcases hd with hd1 | hd2
  · rw [Walk.darts_cons, List.mem_cons] at hd1
    rcases hd1 with rfl | hdq1
    · exact hhead
    · have hnotin := hq₁ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₁ hdq1)
      rcases d.adj with hadj1 | hadj2
      · exact hadj1
      · exact (hnotin hadj2.fst_mem).elim
  · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd2
    rcases hd2 with hdq2 | rfl
    · have hnotin := hq₂ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₂ hdq2)
      rcases d.adj with hadj1 | hadj2
      · exact hadj1
      · exact (hnotin hadj2.fst_mem).elim
    · exact hlast

/-- Lemma 3.1 (`lem:union-conform`): the union `(B ⊔ B', ℬ ∪ ℬ')` of two `n`-conform
`F`-systems satisfying `B ⊓ B' = copySubgraph F φ₀` with `φ₀ ∈ ℬ ∩ ℬ'` is `n`-conform. -/
theorem isConform_union {B B' : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {ℬ ℬ' : Set (W ↪o V)} {n : ℕ}
    [Finite B.verts] [Finite B'.verts]
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ) (hB' : ∀ φ ∈ ℬ', IsIndCopyIn B' F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n)
    (hconf' : IsConform F B'.coe (copySet B' F ℬ') n)
    {φ₀ : W ↪o V} (hφ₀ : φ₀ ∈ ℬ) (hφ₀' : φ₀ ∈ ℬ')
    (hinter : B ⊓ B' = copySubgraph F φ₀) :
    (∀ φ ∈ ℬ ∪ ℬ', IsIndCopyIn (B ⊔ B') F φ) ∧
      IsConform F (B ⊔ B').coe (copySet (B ⊔ B') F (ℬ ∪ ℬ')) n := by
  classical
  have hIndUnion := isIndCopyIn_union_of_inter hB hB' hφ₀ hφ₀' hinter
  have hinter_verts : (B ⊓ B').verts = Set.range φ₀ := by rw [hinter, copySubgraph_verts]
  have hindB : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → (B ⊔ B').Adj u v → B.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with h1 | h2
    · exact h1
    · have hu' : u ∈ Set.range φ₀ := hinter_verts ▸ ⟨hu, h2.fst_mem⟩
      have hv' : v ∈ Set.range φ₀ := hinter_verts ▸ ⟨hv, h2.snd_mem⟩
      obtain ⟨a, rfl⟩ := hu'
      obtain ⟨b, rfl⟩ := hv'
      exact ((hB φ₀ hφ₀).map_adj_iff a b).mpr (((hB' φ₀ hφ₀').map_adj_iff a b).mp h2)
  have hindB' : ∀ u v : V, u ∈ B'.verts → v ∈ B'.verts → (B ⊔ B').Adj u v → B'.Adj u v := by
    intro u v hu hv hadj
    rcases hadj with h1 | h2
    · have hu' : u ∈ Set.range φ₀ := hinter_verts ▸ ⟨h1.fst_mem, hu⟩
      have hv' : v ∈ Set.range φ₀ := hinter_verts ▸ ⟨h1.snd_mem, hv⟩
      obtain ⟨a, rfl⟩ := hu'
      obtain ⟨b, rfl⟩ := hv'
      exact ((hB' φ₀ hφ₀').map_adj_iff a b).mpr (((hB φ₀ hφ₀).map_adj_iff a b).mp h1)
    · exact h2
  have hinter_no : ∀ u v : V, u ∈ B.verts \ B'.verts → v ∈ B'.verts \ B.verts →
      ¬ (B ⊔ B').Adj u v := by
    rintro u v ⟨_, hu2⟩ ⟨_, hv1⟩ (h1 | h2)
    · exact hv1 h1.snd_mem
    · exact hu2 h2.fst_mem
  have hcleanB : ∀ φ₁ ∈ ℬ, ∀ φ₂ ∈ ℬ, φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ B').spanningCoe (Set.range φ₁) (Set.range φ₂) :=
    fun φ₁ h1 φ₂ h2 h12 => hasCleanIntersection_spanningCoe_of_le le_sup_left
      (hasCleanIntersection_spanningCoe_of_conform hB hconf h1 h2 h12)
  have hcleanB' : ∀ φ₁ ∈ ℬ', ∀ φ₂ ∈ ℬ', φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ B').spanningCoe (Set.range φ₁) (Set.range φ₂) :=
    fun φ₁ h1 φ₂ h2 h12 => hasCleanIntersection_spanningCoe_of_le le_sup_right
      (hasCleanIntersection_spanningCoe_of_conform hB' hconf' h1 h2 h12)
  have hclean_cross : ∀ φ₁ ∈ ℬ, ∀ φ₂ ∈ ℬ', φ₁ ≠ φ₂ →
      HasCleanIntersection (B ⊔ B').spanningCoe (Set.range φ₁) (Set.range φ₂) := by
    intro φ₁ h1 φ₂ h2 h12
    by_cases h10 : φ₁ = φ₀
    · rw [h10] at h12 ⊢
      exact hcleanB' φ₀ hφ₀' φ₂ h2 h12
    · have hsub : Set.range φ₁ ∩ Set.range φ₂ ⊆ Set.range φ₁ ∩ Set.range φ₀ := by
        intro z ⟨hz1, hz2⟩
        refine ⟨hz1, ?_⟩
        rw [← hinter_verts]
        exact ⟨(hB φ₁ h1).range_subset hz1, (hB' φ₂ h2).range_subset hz2⟩
      exact hasCleanIntersection_of_inter_subset hsub (hcleanB φ₁ h1 φ₀ hφ₀ h10)
  refine ⟨hIndUnion, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (i) Clean intersections
    intro f₁ hf₁ f₂ hf₂ hne
    rw [mem_copySet_iff] at hf₁ hf₂
    have hneφ : f₁.valOrderEmbedding ≠ f₂.valOrderEmbedding :=
      fun h => hne (OrderedIndCopy.valOrderEmbedding_injective h)
    rw [hasCleanIntersection_coe_iff, ← f₁.range_valOrderEmbedding, ← f₂.range_valOrderEmbedding]
    rcases hf₁ with h1 | h1 <;> rcases hf₂ with h2 | h2
    · exact hcleanB _ h1 _ h2 hneφ
    · exact hclean_cross _ h1 _ h2 hneφ
    · exact (hclean_cross _ h2 _ h1 hneφ.symm).symm
    · exact hcleanB' _ h1 _ h2 hneφ
  · -- (ii) Clique number
    have : Finite W := Finite.of_injective
      (fun w : W => (⟨φ₀ w, (hB φ₀ hφ₀).mem_verts w⟩ : B.verts))
      (fun _ _ h => φ₀.injective (congrArg Subtype.val h))
    have : Finite (B ⊔ B').verts := by
      change Finite ↑(B.verts ∪ B'.verts)
      exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp ‹_›)
        (Set.finite_coe_iff.mp ‹_›))
    refine le_antisymm
      (union_cliqueNum_le hinter_no hindB hindB' hconf.cliqueNum_eq hconf'.cliqueNum_eq)
      (cliqueNum_le_of_hom (hIndUnion φ₀ (Or.inl hφ₀)).toOrderedIndCopy.toGraphEmbedding.toHom)
  · -- (iii) Odd girth
    rw [le_eoddGirth]
    intro a W₀ _ hW₀_odd
    suffices hrec : ∀ m : ℕ, ∀ (a : (B ⊔ B').verts) (w : (B ⊔ B').coe.Walk a a),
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
      · by_cases hallB' : ∀ z ∈ w.support, z.1 ∈ B'.verts
        · obtain ⟨w₂, hw₂len, _⟩ := walkPullSubgraph w (hallB' a (Walk.start_mem_support _))
            (hallB' a (Walk.end_mem_support _)) (darts_adj_in_of_induced hindB' w hallB')
          have hw₂_odd : Odd w₂.length := by simpa [hw₂len] using hodd
          exact hconf'.eoddGirth_ge.trans ((Walk.eoddGirth_le_length_of_odd hw₂_odd).trans
            (ENat.natCast_le_natCast.mpr (by omega)))
        · push Not at hallB hallB'
          obtain ⟨v₀, hv₀_supp, hv₀_notB⟩ := hallB
          obtain ⟨u₀, hu₀_supp, hu₀_notB'⟩ := hallB'
          let w₁ := w.rotate v₀ hv₀_supp
          have hw₁_len : w₁.length = m := by simp [w₁, hm]
          have hw₁_odd : Odd w₁.length := by simpa [w₁] using hodd
          have hu₀_w₁ : u₀ ∈ w₁.support := (Walk.mem_support_rotate_iff w v₀ hv₀_supp).mpr hu₀_supp
          have hv₀_B' : v₀.1 ∈ B'.verts := v₀.2.resolve_left hv₀_notB
          let S₁ : Set (B ⊔ B').verts := { z | z.1 ∈ B'.verts }
          obtain ⟨b₁, c₁, hb₁B', hc₁B', pL₁, E₁, pR₁, hw₁_eq, hE₁_len, hu₀_E₁,
              b₁', c₁', h₁₁, q₁₁, q₁₂, h₁₂, hE₁_eq, hq₁₁, hq₁₂⟩ :=
            extractExcursion S₁ w₁ hv₀_B' hv₀_B' hu₀_w₁ hu₀_notB'
          rw [hE₁_eq] at hE₁_len hu₀_E₁
          have hEx₁ := excursion_darts_in_left_of_sup (B₁ := B) (B₂ := B') (b := b₁) (c := c₁)
            (w₀ := u₀) (b₁ := b₁') (c₁ := c₁') (h₁ := h₁₁) (q₁ := q₁₁) (q₂ := q₁₂) (h₂ := h₁₂)
            hq₁₁ hq₁₂
          have hE₁_darts : ∀ d ∈ E₁.darts, B.Adj d.fst.1 d.snd.1 := by
            rw [hE₁_eq]; exact hEx₁.2.2
          have hb₁_inter : b₁.1 ∈ B.verts ∩ B'.verts := ⟨hEx₁.1, hb₁B'⟩
          have hc₁_inter : c₁.1 ∈ B.verts ∩ B'.verts := ⟨hEx₁.2.1, hc₁B'⟩
          let E_rem : (B ⊔ B').coe.Walk c₁ b₁ := pR₁.append pL₁
          have hrem_sum : E₁.length + E_rem.length = m := by
            have := congrArg Walk.length hw₁_eq
            simp only [Walk.length_append, hw₁_len, hE₁_eq] at this
            simp only [E_rem, Walk.length_append, hE₁_eq]
            omega
          have hv₀_rem : v₀ ∈ E_rem.support := by simp [E_rem, Walk.mem_support_append_iff]
          let S₂ : Set (B ⊔ B').verts := { z | z.1 ∈ B.verts }
          obtain ⟨b₂, c₂, hb₂B, hc₂B, aL, E₂, aR, hrem_eq, hE₂_len, hv₀_E₂,
              b₂', c₂', h₂₁, q₂₁, q₂₂, h₂₂, hE₂_eq, hq₂₁, hq₂₂⟩ :=
            extractExcursion S₂ E_rem hc₁_inter.1 hb₁_inter.1 hv₀_rem hv₀_notB
          rw [hE₂_eq] at hE₂_len hv₀_E₂
          have hEx₂ := excursion_darts_in_right_of_sup (B₁ := B) (B₂ := B') (b := b₂) (c := c₂)
            (w₀ := v₀) (b₁ := b₂') (c₁ := c₂') (h₁ := h₂₁) (q₁ := q₂₁) (q₂ := q₂₂) (h₂ := h₂₂)
            hq₂₁ hq₂₂
          have hE₂_darts : ∀ d ∈ E₂.darts, B'.Adj d.fst.1 d.snd.1 := by
            rw [hE₂_eq]; exact hEx₂.2.2
          have hb₂_inter : b₂.1 ∈ B.verts ∩ B'.verts := ⟨hb₂B, hEx₂.1⟩
          have hc₂_inter : c₂.1 ∈ B.verts ∩ B'.verts := ⟨hc₂B, hEx₂.2.1⟩
          have hE₂_le_rem : E₂.length ≤ E_rem.length := by
            have := congrArg Walk.length hrem_eq
            simp only [Walk.length_append] at this
            omega
          by_cases hlen_cmp : E₁.length ≤ E₂.length
          · exact union_eoddGirth_step (hB φ₀ hφ₀)
              (hconf.nInduced _ ((hB φ₀ hφ₀).toOrderedIndCopy_mem_copySet hφ₀))
              hinter_verts hconf.eoddGirth_ge
              (fun k hk a w hwk hodd => hwk ▸ ih k hk a w hwk hodd)
              E₁ E_rem hb₁_inter hc₁_inter hE₁_darts
              (by simpa [hE₁_eq] using hE₁_len) (by rw [hE₁_eq]; exact hu₀_E₁) hu₀_notB'
              (by omega) hrem_sum (by simpa [hrem_sum, hw₁_len] using hw₁_odd)
          · have hE₂_lt : E₂.length < E₁.length := Nat.lt_of_not_le hlen_cmp
            let Q₂ : (B ⊔ B').coe.Walk c₂ b₂ := aR.append (E₁.append aL)
            have hQ₂_sum : E₂.length + Q₂.length = m := by
              have := congrArg Walk.length hrem_eq
              simp only [Walk.length_append] at this
              simp only [Q₂, Walk.length_append]
              omega
            have hQ₂_ge : E₁.length ≤ Q₂.length := by
              simp only [Q₂, Walk.length_append]
              omega
            have hsup_eq' : ∀ k < m, ∀ (a : (B' ⊔ B).verts) (w : (B' ⊔ B).coe.Walk a a),
                w.length = k → Odd w.length →
                  min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ w.length := by
              intro k hk a_ w_ hwk hw_odd
              let eIso : (B' ⊔ B).coe ≃g (B ⊔ B').coe :=
                { toFun := fun x => ⟨x.1, sup_comm B' B ▸ x.2⟩
                  invFun := fun x => ⟨x.1, sup_comm B B' ▸ x.2⟩
                  map_rel_iff' := by simp [Subgraph.sup_adj, or_comm] }
              have hw'_len : (w_.map eIso.toHom).length = k := by simp [hwk]
              have hw'_odd : Odd (w_.map eIso.toHom).length := by simpa using hw_odd
              simpa [hw'_len, hwk] using ih k hk (eIso a_) (w_.map eIso.toHom) hw'_len hw'_odd
            let isoSwap : (B ⊔ B').coe ≃g (B' ⊔ B).coe :=
              { toFun := fun x => ⟨x.1, sup_comm B B' ▸ x.2⟩
                invFun := fun x => ⟨x.1, sup_comm B' B ▸ x.2⟩
                map_rel_iff' := by simp [Subgraph.sup_adj, or_comm] }
            let E₂' := E₂.map isoSwap.toHom
            let Q₂' := Q₂.map isoSwap.toHom
            have hv₀_E₂' : isoSwap v₀ ∈ E₂'.support :=
              Walk.support_map isoSwap.toHom E₂ ▸
                List.mem_map_of_mem (by rw [hE₂_eq]; exact hv₀_E₂)
            exact union_eoddGirth_step (hB' φ₀ hφ₀')
              (hconf'.nInduced _ ((hB' φ₀ hφ₀').toOrderedIndCopy_mem_copySet hφ₀'))
              (by simpa [inf_comm] using hinter_verts) hconf'.eoddGirth_ge hsup_eq'
              E₂' Q₂' ⟨hb₂_inter.2, hb₂_inter.1⟩ ⟨hc₂_inter.2, hc₂_inter.1⟩
              (fun d hd => by
                obtain ⟨d₀, hd₀, rfl⟩ := by
                  simpa [E₂', Walk.darts_map] using hd
                exact hE₂_darts d₀ hd₀)
              (by simpa [E₂', hE₂_eq] using hE₂_len) hv₀_E₂' hv₀_notB
              (by simp only [E₂', Q₂', Walk.length_map]; omega)
              (by simp only [E₂', Q₂', Walk.length_map]; exact hQ₂_sum)
              (by simp only [E₂', Q₂', Walk.length_map]; exact hQ₂_sum ▸ (hm ▸ hodd))
  · -- (iv) n-inducedness
    intro f hf
    rw [mem_copySet_iff] at hf
    let φ := f.valOrderEmbedding
    rcases hf with hφ | hφ
    · have hEq : f = (hIndUnion φ (Or.inl hφ)).toOrderedIndCopy :=
        OrderedIndCopy.valOrderEmbedding_injective rfl
      rw [hEq]
      exact union_nInduced_left hB hB' hIndUnion hconf hconf' hφ₀' hinter_verts hindB hφ
    · have hB'_ind : ∀ φ₁ ∈ ℬ', IsIndCopyIn (B' ⊔ B) F φ₁ := fun φ₁ h₁ =>
        { mem_verts := fun w => sup_comm B B' ▸ (hIndUnion φ₁ (Or.inr h₁)).mem_verts w
          map_adj_iff := fun u v => by
            simpa [Subgraph.sup_adj, or_comm] using
              (hIndUnion φ₁ (Or.inr h₁)).map_adj_iff u v }
      let isoSwap : (B' ⊔ B).coe ≃g (B ⊔ B').coe :=
        { toFun := fun x => ⟨x.1, sup_comm B' B ▸ x.2⟩
          invFun := fun x => ⟨x.1, sup_comm B B' ▸ x.2⟩
          map_rel_iff' := by simp [Subgraph.sup_adj, or_comm] }
      have hindB'_swap : ∀ u v : V, u ∈ B'.verts → v ∈ B'.verts →
          (B' ⊔ B).Adj u v → B'.Adj u v := fun u v hu hv hadj =>
        hindB' u v hu hv (by simpa [Subgraph.sup_adj, or_comm] using hadj)
      have hres := union_nInduced_left hB' hB
        (fun ψ hψ => hψ.elim (fun h1 => hB'_ind ψ h1) (fun h2 =>
          { mem_verts := fun w => sup_comm B B' ▸ (hIndUnion ψ (Or.inl h2)).mem_verts w
            map_adj_iff := fun u v => by
              simpa [Subgraph.sup_adj, or_comm] using
                (hIndUnion ψ (Or.inl h2)).map_adj_iff u v }))
        hconf' hconf hφ₀ (by simpa [inf_comm] using hinter_verts) hindB'_swap hφ
      intro x y hne p hp ⟨v, hv_supp, hv_range⟩ hplen
      let p' := p.map isoSwap.symm.toHom
      have hp'_path : p'.IsPath := hp.map isoSwap.symm.injective
      have hv_supp' : isoSwap.symm v ∈ p'.support :=
        Walk.support_map isoSwap.symm.toHom p ▸ List.mem_map_of_mem hv_supp
      have hv_notin' : isoSwap.symm v ∉ Set.range
          (fun w => isoSwap.symm (f w)) := by
        rintro ⟨a, ha⟩
        exact hv_range ⟨a, isoSwap.symm.injective ha⟩
      have hf_eq : isoSwap.symm.toEmbedding.comp f.toGraphEmbedding =
          (hB'_ind φ hφ).toOrderedIndCopy.toGraphEmbedding := by
        ext a
        rfl
      have hp'_len : p'.length = p.length := Walk.length_map isoSwap.symm.toHom p
      have hres' := hres hne p' hp'_path (by
        refine ⟨isoSwap.symm v, hv_supp', ?_⟩
        rintro ⟨a, ha⟩
        apply hv_notin'
        exact ⟨a, Subtype.ext (congrArg Subtype.val ha)⟩) (hp'_len.symm ▸ hplen)
      exact hp'_len ▸ hres'

/-- Iterated version of `lem:union-conform` over a nonempty `Finset` of `n`-conform systems
whose pairwise intersections all equal a shared copy `copySubgraph F φ₀`. -/
theorem isConform_biSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Bs : ι → Subgraph (⊤ : SimpleGraph V)) (ℬs : ι → Set (W ↪o V))
    (F : SimpleGraph W) (φ₀ : W ↪o V) (n : ℕ)
    (hfin : ∀ i ∈ s, Finite (Bs i).verts)
    (hB : ∀ i ∈ s, ∀ φ ∈ ℬs i, IsIndCopyIn (Bs i) F φ)
    (hconf : ∀ i ∈ s, IsConform F (Bs i).coe (copySet (Bs i) F (ℬs i)) n)
    (hφ₀ : ∀ i ∈ s, φ₀ ∈ ℬs i)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Bs i ⊓ Bs j = copySubgraph F φ₀) :
    Finite (⨆ i ∈ s, Bs i).verts ∧
      (∀ φ ∈ ⋃ i ∈ s, ℬs i, IsIndCopyIn (⨆ i ∈ s, Bs i) F φ) ∧
      IsConform F (⨆ i ∈ s, Bs i).coe
        (copySet (⨆ i ∈ s, Bs i) F (⋃ i ∈ s, ℬs i)) n := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hBi : (⨆ i ∈ ({a} : Finset ι), Bs i) = Bs a := by simp
    have hℬi : (⋃ i ∈ ({a} : Finset ι), ℬs i) = ℬs a := by simp
    rw [hBi, hℬi]
    exact ⟨hfin a (Finset.mem_singleton_self a),
      hB a (Finset.mem_singleton_self a),
      hconf a (Finset.mem_singleton_self a)⟩
  | cons a t ha ht ih =>
    have hsub_t : ∀ i ∈ t, i ∈ Finset.cons a t ha := fun i hi => Finset.mem_cons_of_mem hi
    obtain ⟨hfin_t, hB_t, hconf_t⟩ := ih
      (fun i hi => hfin i (hsub_t i hi))
      (fun i hi => hB i (hsub_t i hi))
      (fun i hi => hconf i (hsub_t i hi))
      (fun i hi => hφ₀ i (hsub_t i hi))
      (fun i hi j hj hij => hinter i (hsub_t i hi) j (hsub_t j hj) hij)
    have ha_mem : a ∈ Finset.cons a t ha := Finset.mem_cons_self a t
    let Ba := Bs a
    let Bt := ⨆ i ∈ t, Bs i
    let ℬa := ℬs a
    let ℬt := ⋃ i ∈ t, ℬs i
    have hBa_fin : Finite Ba.verts := hfin a ha_mem
    have hSup_eq : (⨆ i ∈ Finset.cons a t ha, Bs i) = Ba ⊔ Bt := by
      ext u v
      · simp [Ba, Bt]
      · simp [Ba, Bt]
    have hℬ_eq : (⋃ i ∈ Finset.cons a t ha, ℬs i) = ℬa ∪ ℬt := by
      ext φ
      simp [ℬa, ℬt]
    have hφ₀_t : φ₀ ∈ ℬt := by
      obtain ⟨j, hj⟩ := ht
      exact Set.mem_biUnion hj (hφ₀ j (hsub_t j hj))
    have hinter_at : Ba ⊓ Bt = copySubgraph F φ₀ := by
      obtain ⟨j₀, hj₀⟩ := ht
      have hne_aj : a ≠ j₀ := fun h => ha (h ▸ hj₀)
      have hij₀ := hinter a ha_mem j₀ (hsub_t j₀ hj₀) hne_aj
      ext u v
      · simp only [Subgraph.verts_inf, Set.mem_inter_iff, Bt, Subgraph.verts_iSup,
          Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hu_a, j, hj, hu_j⟩
          have hne_aj' : a ≠ j := fun h => ha (h ▸ hj)
          have hmem : u ∈ (Bs a ⊓ Bs j).verts := ⟨hu_a, hu_j⟩
          rwa [hinter a ha_mem j (hsub_t j hj) hne_aj'] at hmem
        · intro hu_c
          have hmem : u ∈ (Bs a ⊓ Bs j₀).verts := by rwa [hij₀]
          exact ⟨hmem.1, j₀, hj₀, hmem.2⟩
      · simp only [Subgraph.inf_adj, Bt, Subgraph.iSup_adj]
        constructor
        · rintro ⟨hadj_a, j, hj, hadj_j⟩
          have hne_aj' : a ≠ j := fun h => ha (h ▸ hj)
          have hadj : (Bs a ⊓ Bs j).Adj u v := ⟨hadj_a, hadj_j⟩
          rwa [hinter a ha_mem j (hsub_t j hj) hne_aj'] at hadj
        · intro hadj_c
          have hadj : (Bs a ⊓ Bs j₀).Adj u v := by rwa [hij₀]
          exact ⟨hadj.1, j₀, hj₀, hadj.2⟩
    have hunion := isConform_union (hB a ha_mem) hB_t (hconf a ha_mem) hconf_t
      (hφ₀ a ha_mem) hφ₀_t hinter_at
    rw [hSup_eq, hℬ_eq]
    have hfin_union : Finite (Ba ⊔ Bt).verts := by
      change Finite ↑(Ba.verts ∪ Bt.verts)
      exact Set.Finite.to_subtype (Set.Finite.union (Set.finite_coe_iff.mp hBa_fin)
        (Set.finite_coe_iff.mp hfin_t))
    exact ⟨hfin_union, hunion.1, hunion.2⟩

end UnionConform

end Papers.arxiv_2606_16955
