module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23428.EdgeIdealCloneMatching
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Clone-Graph Construction and Gallai–Edmonds Decomposition (`arXiv:2604.23428`)

Constructs the clone graph `cloneGraph G α` and twin-extended graph `twinGraph G α v`, and uses
the Gallai–Edmonds structure theorem to prove that every connected component of `G[α.support]` is
non-bipartite and that the component sizes satisfy `∑ i, Nat.card i ≤ 3 * (t - 1)` under a
monomial colon witness `(G.edgeIdeal k ^ t).colon {monomial α 1} = idealOfVars` (*Associated
primes of powers of closed neighborhood ideals and diameters of graphs*, `arXiv:2604.23428`,
Ha Thi Thu Hien and Thanh Vu). Every ingredient is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `not_isBipartite_component_of_edgeIdeal_colon`
- `sum_card_components_le_of_edgeIdeal_colon`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2 (clone-graph matching
  equivalence and Gallai–Edmonds component analysis for Theorem 2.7).
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Clone Graph and Twin-Extended Graph -/

private lemma finsupp_sum_apply' {V ι : Type*} (f : ι → V →₀ ℕ) (S : Finset ι) (u : V) :
    (∑ x ∈ S, f x) u = ∑ x ∈ S, f x u := map_sum (Finsupp.applyAddHom u) f S

private lemma X_mul_monomial_eq {V k : Type*} [CommSemiring k] (u : V) (α : V →₀ ℕ) :
    MvPolynomial.X u * MvPolynomial.monomial α (1 : k) =
      MvPolynomial.monomial (Finsupp.single u 1 + α) (1 : k) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma pos_of_notMem_pow {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} {t : ℕ}
    (hx : x ∉ I ^ t) : 1 ≤ t :=
  Nat.pos_of_ne_zero fun h ↦ hx (by simp [h, Ideal.one_eq_top])

private abbrev CloneVert {V : Type*} (α : V →₀ ℕ) := Σ u : α.support, Fin (α u.1)
private def cloneProj {V : Type*} (α : V →₀ ℕ) (x : CloneVert α) : V := x.1.1
private def cloneGraph {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ) :
    SimpleGraph (CloneVert α) := G.comap (cloneProj α)
private def twinProj {V : Type*} (α : V →₀ ℕ) (v : V) : CloneVert α ⊕ Unit → V
  | .inl x => x.1.1 | .inr () => v
private def twinGraph {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ) (v : V) :
    SimpleGraph (CloneVert α ⊕ Unit) := G.comap (twinProj α v)

private lemma weightOf_cloneProj_univ {V : Type*} (α : V →₀ ℕ) :
    weightOf (cloneProj α) (Finset.univ : Finset (CloneVert α)) = α := by
  classical
  ext v; rw [weightOf_def, finsupp_sum_apply', Fintype.sum_sigma]; dsimp only [cloneProj]
  by_cases hv : v ∈ α.support
  · rw [Finset.sum_eq_single (⟨v, hv⟩ : α.support) (fun u _ huv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finsupp.single_eq_of_ne (fun h ↦ huv (Subtype.ext h.symm)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hv]; exact Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hv (h ▸ u.2))

private lemma weightOf_twinProj_univ {V : Type*} (α : V →₀ ℕ) (v : V) :
    weightOf (twinProj α v) (Finset.univ : Finset (CloneVert α ⊕ Unit)) =
      Finsupp.single v 1 + α := by
  classical
  ext w; have hc := congrArg (fun (g : V →₀ ℕ) ↦ g w) (weightOf_cloneProj_univ α)
  simp only [weightOf_def, finsupp_sum_apply', cloneProj] at hc ⊢
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]; simp only [twinProj]
  rw [hc, Finsupp.add_apply, add_comm]

/-! ### 2. Connected-Component Decomposition and Gallai–Edmonds Analysis -/

private noncomputable def compVerts {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) : Finset (CloneVert α) := by
  classical exact Finset.univ.filter fun x : CloneVert α ↦
    (G.induce (α.support : Set V)).connectedComponentMk ⟨x.1.1, Finset.mem_coe.mpr x.1.2⟩ = i

private lemma mem_compVerts_iff {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) (x : CloneVert α) :
    x ∈ compVerts G α i ↔ (G.induce (α.support : Set V)).connectedComponentMk
      ⟨x.1.1, Finset.mem_coe.mpr x.1.2⟩ = i := by classical simp [compVerts]

private lemma compVerts_disjoint {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ)
    {i j : (G.induce (α.support : Set V)).ConnectedComponent} (hij : i ≠ j) :
    Disjoint (compVerts G α i) (compVerts G α j) := Finset.disjoint_left.mpr fun x hxi hxj ↦
  hij ((mem_compVerts_iff G α i x).mp hxi |>.symm.trans ((mem_compVerts_iff G α j x).mp hxj))

private lemma compVerts_no_cross_adj {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ)
    {i j : (G.induce (α.support : Set V)).ConnectedComponent} (hij : i ≠ j)
    {x y : CloneVert α} (hx : x ∈ compVerts G α i) (hy : y ∈ compVerts G α j) :
    ¬ (cloneGraph G α).Adj x y := fun hadj ↦ hij <| by
  rw [← (mem_compVerts_iff G α i x).mp hx, ← (mem_compVerts_iff G α j y).mp hy]
  exact ConnectedComponent.connectedComponentMk_eq_of_adj (show (G.induce
    (α.support : Set V)).Adj ⟨x.1.1, _⟩ ⟨y.1.1, _⟩ from hadj)

private lemma cloneGraph_maxMatchedOn_partition {V : Type*} (G : SimpleGraph V) (α : V →₀ ℕ)
    [Fintype (G.induce (α.support : Set V)).ConnectedComponent] :
    (cloneGraph G α).maxMatchedOn Finset.univ =
      ∑ i, (cloneGraph G α).maxMatchedOn (compVerts G α i) := by
  classical
  exact maxMatchedOn_partition _ _ Finset.univ (compVerts G α)
    (fun _ _ _ _ hne ↦ compVerts_disjoint G α hne) (by ext x; simp [mem_compVerts_iff])
    (fun _ _ _ _ hne _ hx _ hy ↦ compVerts_no_cross_adj G α hne hx hy)

private lemma twinProj_mem_comp {V : Type*} {G : SimpleGraph V} {α : V →₀ ℕ}
    [DecidableEq (CloneVert α ⊕ Unit)]
    {i : (G.induce (α.support : Set V)).ConnectedComponent} {v : V} (hv : v ∈ α.support)
    (hvc : (G.induce (α.support : Set V)).connectedComponentMk ⟨v, Finset.mem_coe.mpr hv⟩ = i)
    {z : CloneVert α ⊕ Unit} (hz : z ∈ insert (.inr ()) ((compVerts G α i).image .inl)) :
    ∃ hzs : twinProj α v z ∈ α.support,
      (G.induce (α.support : Set V)).connectedComponentMk
        ⟨twinProj α v z, Finset.mem_coe.mpr hzs⟩ = i := by
  classical
  rcases Finset.mem_insert.mp hz with rfl | hz'; · exact ⟨hv, hvc⟩
  obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp hz'
  exact ⟨x.1.2, (mem_compVerts_iff G α i x).mp hxW⟩

private lemma cloneGraph_maxMatchedOn_univ_eq {V k : Type*} [Field k] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t) :
    (cloneGraph G α).maxMatchedOn Finset.univ = 2 * (t - 1) := by
  classical
  have h1t := pos_of_notMem_pow hnot
  have hle : (cloneGraph G α).maxMatchedOn Finset.univ ≤ 2 * (t - 1) := by
    obtain ⟨m, hm, _⟩ := (cloneGraph G α).exists_isMatchOn_maxMatchedOn Finset.univ
    obtain ⟨r, _⟩ := SimpleGraph.even_maxMatchedOn (cloneGraph G α) Finset.univ
    have hmem : MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ r := weightOf_cloneProj_univ α ▸
      (monomial_weightOf_mem_edgeIdeal_pow_iff (cloneProj α) Finset.univ r).mpr ⟨m, hm, by omega⟩
    have hrt : r < t := by_contra fun hge ↦ hnot (Ideal.pow_le_pow_right (not_lt.mp hge) hmem)
    omega
  have hge : 2 * (t - 1) ≤ (cloneGraph G α).maxMatchedOn Finset.univ := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨m', hm', hcard'⟩ := (monomial_weightOf_mem_edgeIdeal_pow_iff (twinProj α v₀)
      Finset.univ t).mp
      (by rw [weightOf_twinProj_univ, ← X_mul_monomial_eq (k := k)]; exact hcolon v₀)
    have htwin_ge : 2 * t ≤ (twinGraph G α v₀).maxMatchedOn Finset.univ :=
      hcard' ▸ SimpleGraph.matchedOn_le_maxMatchedOn hm'
    have hdel := maxMatchedOn_le_erase_add_two (twinGraph G α v₀) Finset.univ (.inr ())
    let emb : cloneGraph G α ↪g twinGraph G α v₀ := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
    have hmap : (Finset.univ : Finset (CloneVert α)).map emb.toEmbedding =
        (Finset.univ : Finset (CloneVert α ⊕ Unit)).erase (.inr ()) := by
      ext z; cases z with | inl x => simp [emb] | inr u => cases u; simp [emb]
    have hpull := hmap ▸ maxMatchedOn_map_embedding_le emb Finset.univ
    omega
  exact le_antisymm hle hge

private lemma cloneGraph_twin_comp_maxMatchedOn {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ} [DecidableEq (CloneVert α ⊕ Unit)]
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) {v : V} (hv_supp : v ∈ α.support)
    (hv_comp : (G.induce (α.support : Set V)).connectedComponentMk
      ⟨v, Finset.mem_coe.mpr hv_supp⟩ = i) :
    (twinGraph G α v).maxMatchedOn
        (insert (Sum.inr () : CloneVert α ⊕ Unit) ((compVerts G α i).image .inl)) =
      (cloneGraph G α).maxMatchedOn (compVerts G α i) + 2 := by
  classical
  let _ : Fintype (G.induce (α.support : Set V)).ConnectedComponent := Fintype.ofFinite _
  let H := cloneGraph G α; let W_i := compVerts G α i; let H_v := twinGraph G α v
  have _ : Nonempty V := ⟨v⟩; have h1t := pos_of_notMem_pow hnot
  let S_i_ext : Finset (CloneVert α ⊕ Unit) := insert (.inr ()) (W_i.image .inl)
  let S_rest : Finset (CloneVert α ⊕ Unit) := (Finset.univ \ W_i).image .inl
  have hdisj_sr : Disjoint S_i_ext S_rest := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨y, hyW, hy_eq⟩ := Finset.mem_image.mp hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hz1'; · cases hy_eq
    obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp hz1'
    exact (Finset.mem_sdiff.mp hyW).2 ((Sum.inl.inj hy_eq) ▸ hxW)
  have hnocross_sr : ∀ a ∈ S_i_ext, ∀ b ∈ S_rest, ¬ H_v.Adj a b := fun a ha b hb hadj ↦ by
    obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ha_supp, ha_c⟩ := twinProj_mem_comp hv_supp hv_comp ha
    have heq := ConnectedComponent.connectedComponentMk_eq_of_adj (show (G.induce
      (α.support : Set V)).Adj ⟨twinProj α v a, Finset.mem_coe.mpr ha_supp⟩
      ⟨y.1.1, Finset.mem_coe.mpr y.1.2⟩ from hadj)
    rw [ha_c] at heq; exact (Finset.mem_sdiff.mp hyW).2 ((mem_compVerts_iff G α i y).mpr heq.symm)
  have huniv_le : H_v.maxMatchedOn Finset.univ ≤
      H_v.maxMatchedOn S_i_ext + H_v.maxMatchedOn S_rest := by
    let P : Bool → Finset (CloneVert α ⊕ Unit) := fun b ↦ if b then S_i_ext else S_rest
    have hp := maxMatchedOn_partition H_v Finset.univ Finset.univ P
      (fun b₁ _ b₂ _ hne ↦ by cases b₁ <;> cases b₂ <;>
        first | exact absurd rfl hne | exact hdisj_sr | exact hdisj_sr.symm)
      (by ext z; cases z with
        | inl x => by_cases hx : x ∈ W_i <;> simp [P, S_i_ext, S_rest, hx]
        | inr u => cases u; simp [P, S_i_ext])
      fun b₁ _ b₂ _ hne a ha b hb hadj ↦ by
        cases b₁ <;> cases b₂ <;> simp only [P, ↓reduceIte, Bool.false_eq_true] at ha hb
        exacts [absurd rfl hne, hnocross_sr b hb a ha hadj.symm, hnocross_sr a ha b hb hadj,
          absurd rfl hne]
    simpa [P, Fintype.sum_bool] using le_of_eq hp
  let emb : H ↪g H_v := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  have hrest_le : H_v.maxMatchedOn S_rest ≤ H.maxMatchedOn (Finset.univ \ W_i) :=
    (show (Finset.univ \ W_i).map emb.toEmbedding = S_rest by ext z; simp [S_rest, emb]) ▸
      maxMatchedOn_map_embedding_le emb _
  have hW_rest : H.maxMatchedOn (Finset.univ \ W_i) =
      ∑ j ∈ Finset.univ.erase i, H.maxMatchedOn (compVerts G α j) :=
    maxMatchedOn_partition H _ _ (compVerts G α) (fun _ _ _ _ ↦ compVerts_disjoint G α) (by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, true_and, W_i, mem_compVerts_iff]
      exact ⟨fun ⟨_, hj, hxj⟩ hxi ↦ hj (hxj.symm.trans hxi), fun hxi ↦ ⟨_, hxi, rfl⟩⟩)
      (fun _ _ _ _ hne _ hx _ hy ↦ compVerts_no_cross_adj G α hne hx hy)
  obtain ⟨m_full, hm_full, hcard_full⟩ := (monomial_weightOf_mem_edgeIdeal_pow_iff (twinProj α v)
    Finset.univ t).mp
    (by rw [weightOf_twinProj_univ, ← X_mul_monomial_eq (k := k)]; exact hcolon v)
  have htwin_ge : 2 * t ≤ H_v.maxMatchedOn Finset.univ :=
    hcard_full ▸ SimpleGraph.matchedOn_le_maxMatchedOn hm_full
  have hsum_erase : H.maxMatchedOn W_i + H.maxMatchedOn (Finset.univ \ W_i) = 2 * (t - 1) := by
    rw [hW_rest, ← cloneGraph_maxMatchedOn_univ_eq hnot hcolon, cloneGraph_maxMatchedOn_partition,
      Finset.add_sum_erase Finset.univ (fun j ↦ H.maxMatchedOn (compVerts G α j))
        (Finset.mem_univ i)]
  have hge_i : H.maxMatchedOn W_i + 2 ≤ H_v.maxMatchedOn S_i_ext := by omega
  have hdel := maxMatchedOn_le_erase_add_two H_v S_i_ext (.inr ())
  have hpull := (show S_i_ext.erase (.inr ()) = W_i.map emb.toEmbedding by
    ext z; cases z with
    | inl x => simp [S_i_ext, emb] | inr u => cases u; simp [S_i_ext, emb]) ▸
    maxMatchedOn_map_embedding_le emb W_i
  have hle_i : H_v.maxMatchedOn S_i_ext ≤ H.maxMatchedOn W_i + 2 := by omega
  exact le_antisymm hle_i hge_i

private lemma cloneGraph_gallaiEdmondsComps_ge_three {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) :
    ∀ K ∈ (cloneGraph G α).gallaiEdmondsComps (compVerts G α i), 3 ≤ K.card := by
  classical
  let H := cloneGraph G α; let W_i := compVerts G α i
  obtain ⟨hodd, hstruc⟩ := H.gallai_edmonds_structure W_i
  have hprops := H.gallaiEdmondsComps_props W_i; intro K hK; by_contra! hlt
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp (show K.card = 1 by
    rcases hodd K hK with ⟨r, _⟩; have := Finset.card_pos.mpr (hprops.1 K hK).1; omega)
  have hdD : d ∈ H.gallaiEdmondsD W_i := (hprops.1 {d} hK).2.1 (Finset.mem_singleton_self d)
  have hdW : d ∈ W_i := H.gallaiEdmondsD_subset W_i hdD
  let v := d.1.1; let S_i_ext : Finset (CloneVert α ⊕ Unit) := insert (.inr ()) (W_i.image .inl)
  obtain ⟨m', hm', hcard'⟩ := (twinGraph G α v).exists_isMatchOn_maxMatchedOn S_i_ext
  let A := H.gallaiEdmondsA W_i; let D := H.gallaiEdmondsD W_i
  let Comps := H.gallaiEdmondsComps W_i; let Uset := S_i_ext.filter fun z ↦ m' z = none
  let Eset := S_i_ext.filter fun z ↦ ∃ a ∈ A, m' z = some (.inl a); let Bad := Uset ∪ Eset
  have hunm_eq : Uset.card + A.card + 1 = Comps.card := by
    have h1 := SimpleGraph.matchedOn_add_unmatchedOn S_i_ext m'
    have h2 : W_i.card + A.card = H.maxMatchedOn W_i + Comps.card := hstruc
    have h3 : SimpleGraph.matchedOn S_i_ext m' = H.maxMatchedOn W_i + 2 := hcard'.trans
      (cloneGraph_twin_comp_maxMatchedOn hnot hcolon i d.1.2 ((mem_compVerts_iff G α i d).mp hdW))
    have hU : Uset.card = SimpleGraph.unmatchedOn S_i_ext m' := rfl
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective] at h1; omega
  have hE_le : Eset.card ≤ A.card := Finset.card_le_card_of_injOn
    (fun z ↦ match m' z with | some (.inl a) => a | _ => d)
    (fun _ hz ↦ by obtain ⟨_, _, haA, hza⟩ := Finset.mem_filter.mp hz; simpa [hza] using haA)
    fun z₁ hz₁ z₂ hz₂ heq ↦ by
      obtain ⟨_, a₁, _, h₁⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, a₂, _, h₂⟩ := Finset.mem_filter.mp hz₂; simp only [h₁, h₂] at heq; subst heq
      exact Option.some.inj ((hm'.2 z₁ (.inl a₁) h₁).symm.trans (hm'.2 z₂ (.inl a₁) h₂))
  have hBad_le : Bad.card ≤ Comps.card - 1 := (Finset.card_union_le Uset Eset).trans (by omega)
  have go_v : ∀ {z}, z ∈ S_i_ext → twinProj α v z = v → z ∈ Bad := fun {z} hzS hpi ↦ by
    cases hmz : m' z with
    | none => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS, hmz⟩)
    | some y => cases y with
      | inr u => cases u; exact absurd hpi (G.ne_of_adj (hm'.1 z (.inr ()) hmz).2.2)
      | inl w =>
        have hadj : H.Adj d w := show G.Adj v w.1.1 from hpi ▸ (hm'.1 z (.inl w) hmz).2.2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS, w,
          SimpleGraph.mem_gallaiEdmondsA.mpr ⟨by simpa [S_i_ext] using (hm'.1 _ _ hmz).2.1,
            fun hwD ↦ H.ne_of_adj hadj (Finset.mem_singleton.mp (hprops.2.1 {d} hK d
              (Finset.mem_singleton_self d) w hwD hadj)).symm, d, hdD, hadj⟩, hmz⟩)
  have hinl_Bad : Sum.inl d ∈ Bad :=
    go_v (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hdW)) rfl
  have hinr_Bad : Sum.inr () ∈ Bad := go_v (Finset.mem_insert_self _ _) rfl
  have hK'_Bad : ∀ K' ∈ Comps.erase {d}, ∃ x ∈ K', Sum.inl x ∈ Bad := fun K' hK' ↦ by
    have hK'C := Finset.mem_of_mem_erase hK'; have hK'ne : K' ≠ {d} := (Finset.mem_erase.mp hK').1
    by_contra! hno
    have hm'_stay : ∀ x ∈ K', ∃ y ∈ K', m' (.inl x) = some (.inl y) := fun x hxK' ↦ by
      have hxD : x ∈ D := (hprops.1 K' hK'C).2.1 hxK'
      have hxS : Sum.inl x ∈ S_i_ext :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (H.gallaiEdmondsD_subset W_i hxD))
      cases hmx : m' (.inl x) with
      | none => exact False.elim (hno x hxK' (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxS, hmx⟩)))
      | some z => cases z with
        | inr u => cases u; exact False.elim (Finset.disjoint_left.mp (hprops.2.2.1 hK hK'C
            hK'ne.symm) (Finset.mem_singleton_self d) (hprops.2.1 K' hK'C x hxK' d hdD
              (hm'.1 (.inl x) (.inr ()) hmx).2.2))
        | inl y =>
          have hyD : y ∈ D := by_contra fun hy_not_D ↦ hno x hxK' (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hxS, y, SimpleGraph.mem_gallaiEdmondsA.mpr
              ⟨by simpa [S_i_ext] using (hm'.1 _ _ hmx).2.1, hy_not_D, x, hxD,
                (hm'.1 (.inl x) (.inl y) hmx).2.2⟩, hmx⟩))
          exact ⟨y, hprops.2.1 K' hK'C x hxK' y hyD (hm'.1 (.inl x) (.inl y) hmx).2.2, rfl⟩
    let mK' : CloneVert α → Option (CloneVert α) := fun x ↦
      if x ∈ K' then match m' (.inl x) with | some (.inl y) => some y | _ => none else none
    have hmK' : H.IsMatchOn K' mK' := by
      refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
        (by_cases ha : a ∈ K'; swap; · simp [mK', ha] at hab) <;>
        obtain ⟨y, hyK', hmy⟩ := hm'_stay a ha <;> simp only [mK', ha, ↓reduceIte, hmy] at hab <;>
        cases hab
      exacts [⟨ha, hyK', (hm'.1 (.inl a) (.inl b) hmy).2.2⟩,
        by simp only [mK', hyK', ↓reduceIte, hm'.2 (.inl a) (.inl b) hmy]]
    have hmeq : SimpleGraph.matchedOn K' mK' = K'.card := by
      rw [SimpleGraph.matchedOn_def, Finset.filter_true_of_mem fun x hx ↦ by
        obtain ⟨_, _, hmy⟩ := hm'_stay x hx; simp [mK', hx, hmy]]
    obtain ⟨r, _⟩ := hodd K' hK'C; obtain ⟨q, _⟩ := hmeq ▸ SimpleGraph.even_matchedOn hmK'
    omega
  have hBad'_le : (Comps.erase {d}).card ≤ ((Bad.erase (.inl d)).erase (.inr ())).card := by
    rw [← (Comps.erase {d}).card_attach]
    refine Finset.card_le_card_of_injOn (fun K' ↦ .inl (hK'_Bad K'.1 K'.2).choose)
      (fun K' _ ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr
        ⟨fun hxd ↦ Finset.disjoint_left.mp (hprops.2.2.1 hK (Finset.mem_of_mem_erase K'.2)
          (Finset.mem_erase.mp K'.2).1.symm) (Finset.mem_singleton_self d)
          (by have := (hK'_Bad K'.1 K'.2).choose_spec.1; rwa [Sum.inl.inj hxd] at this),
          (hK'_Bad K'.1 K'.2).choose_spec.2⟩⟩))
      fun K₁ _ K₂ _ heq ↦ Subtype.ext (by_contra fun hne ↦ Finset.disjoint_left.mp
        (hprops.2.2.1 (Finset.mem_of_mem_erase K₁.2) (Finset.mem_of_mem_erase K₂.2) hne)
        (hK'_Bad K₁.1 K₁.2).choose_spec.1
        ((Sum.inl.inj heq) ▸ (hK'_Bad K₂.1 K₂.2).choose_spec.1))
  have h1 := Finset.card_erase_add_one hinl_Bad
  have h2 := Finset.card_erase_add_one
    (Finset.mem_erase.mpr ⟨(by simp : (Sum.inr () : CloneVert α ⊕ Unit) ≠ .inl d), hinr_Bad⟩)
  have h3 : (Comps.erase {d}).card = Comps.card - 1 := Finset.card_erase_of_mem hK; omega

private lemma cloneComponentCore {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) :
    2 ≤ (cloneGraph G α).maxMatchedOn (compVerts G α i) ∧ ¬ i.toSimpleGraph.IsBipartite ∧
      (compVerts G α i).card ≤ 3 * ((cloneGraph G α).maxMatchedOn (compVerts G α i) / 2) := by
  classical
  let H := cloneGraph G α; let W_i := compVerts G α i; obtain ⟨u₀, hu₀_rep⟩ := i.exists_rep
  have htwin_u₀ : (twinGraph G α u₀.1).maxMatchedOn (insert (.inr ()) (W_i.image .inl)) =
      H.maxMatchedOn W_i + 2 :=
    cloneGraph_twin_comp_maxMatchedOn hnot hcolon i (Finset.mem_coe.mp u₀.2) hu₀_rep
  have h2_le_W_i : 2 ≤ H.maxMatchedOn W_i := by
    obtain ⟨m', hm', hcard'⟩ :=
      (twinGraph G α u₀.1).exists_isMatchOn_maxMatchedOn (insert (.inr ()) (W_i.image .inl))
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (by omega : 0 < SimpleGraph.matchedOn (insert (.inr ()) (W_i.image .inl)) m')
    obtain ⟨b, hab⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp ha).2
    obtain ⟨ha_s, ha_c⟩ :=
      twinProj_mem_comp (Finset.mem_coe.mp u₀.2) hu₀_rep (Finset.mem_filter.mp ha).1
    obtain ⟨hb_s, hb_c⟩ := twinProj_mem_comp (Finset.mem_coe.mp u₀.2) hu₀_rep (hm'.1 a b hab).2.1
    let mkV : ∀ {u}, u ∈ α.support → CloneVert α := fun hu ↦
      ⟨⟨_, hu⟩, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)⟩⟩
    let x := mkV ha_s; let y := mkV hb_s
    have hxW : x ∈ W_i := (mem_compVerts_iff G α i x).mpr ha_c
    have hyW : y ∈ W_i := (mem_compVerts_iff G α i y).mpr hb_c
    have hadj : H.Adj x y := (hm'.1 a b hab).2.2
    have hne : x ≠ y := H.ne_of_adj hadj
    let m : CloneVert α → Option (CloneVert α) := fun z ↦
      if z = x then some y else if z = y then some x else none
    have hm : H.IsMatchOn W_i m := by
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩ <;>
        (simp only [m] at huv ⊢; split_ifs at huv with h1 h2)
      exacts [by cases huv; exact ⟨h1 ▸ hxW, hyW, h1 ▸ hadj⟩,
        by cases huv; exact ⟨h2 ▸ hyW, hxW, h2 ▸ hadj.symm⟩,
        by cases huv; simp [hne.symm, h1], by cases huv; simp [h2]]
    have hcard : SimpleGraph.matchedOn W_i m = 2 := by
      rw [SimpleGraph.matchedOn_def]
      have hfilt : W_i.filter (fun z ↦ (m z).isSome) = {x, y} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, m]
        by_cases hzx : z = x; · subst hzx; simp [hxW]
        by_cases hzy : z = y; · subst hzy; simp [hyW, hne.symm]
        simp [hzx, hzy]
      rw [hfilt, Finset.card_pair hne]
    exact hcard ▸ SimpleGraph.matchedOn_le_maxMatchedOn hm
  obtain ⟨_, hstruc⟩ := H.gallai_edmonds_structure W_i
  have hmax_le_W_i : H.maxMatchedOn W_i + 2 ≤ W_i.card + 1 := by
    rw [← htwin_u₀]; refine (SimpleGraph.maxMatchedOn_le_card _ _).trans_eq ?_
    simp [Finset.card_image_of_injective _ Sum.inl_injective]
  have hno_card_one := cloneGraph_gallaiEdmondsComps_ge_three hnot hcolon i
  have hnb : ¬ i.toSimpleGraph.IsBipartite := fun ⟨c⟩ ↦ by
    obtain ⟨K, hK⟩ := show (H.gallaiEdmondsComps W_i).Nonempty by rw [← Finset.card_pos]; omega
    let φ : (H.induce (W_i : Set (CloneVert α))) →g i.toSimpleGraph := ⟨fun x ↦
      ⟨⟨x.1.1.1, Finset.mem_coe.mpr x.1.1.2⟩, (ConnectedComponent.mem_supp_iff i _).mpr
        ((mem_compVerts_iff G α i x.1).mp x.2)⟩, fun h ↦ h⟩
    have := bipartite_gallaiEdmondsComps_card_eq_one ⟨c.comp φ⟩ hK
    have := hno_card_one K hK; omega
  have hW_bound : W_i.card ≤ 3 * (H.maxMatchedOn W_i / 2) := by
    obtain ⟨_, _, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props W_i
    have hDcard : 3 * (H.gallaiEdmondsComps W_i).card ≤ (H.gallaiEdmondsD W_i).card := by
      rw [← hCun, Finset.card_biUnion (fun _ hK₁ _ hK₂ hne ↦ hCdisj hK₁ hK₂ hne)]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
        Finset.sum_le_sum fun K hK ↦ hno_card_one K hK
    have hDA_le : (H.gallaiEdmondsD W_i).card + (H.gallaiEdmondsA W_i).card ≤ W_i.card := by
      rw [← Finset.card_union_of_disjoint (H.disjoint_gallaiEdmondsD_gallaiEdmondsA W_i)]
      exact Finset.card_le_card
        (Finset.union_subset (H.gallaiEdmondsD_subset W_i) (H.gallaiEdmondsA_subset W_i))
    obtain ⟨m_i, _⟩ := SimpleGraph.even_maxMatchedOn H W_i; omega
  exact ⟨h2_le_W_i, hnb, hW_bound⟩

/-- Under a monomial colon witness `(G.edgeIdeal k ^ t).colon {monomial α 1} = idealOfVars`,
every connected component of `G[α.support]` is non-bipartite. -/
theorem not_isBipartite_component_of_edgeIdeal_colon {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t)
    (i : (G.induce (α.support : Set V)).ConnectedComponent) :
    ¬ i.toSimpleGraph.IsBipartite :=
  (cloneComponentCore hnot hcolon i).2.1

/-- Under a monomial colon witness `(G.edgeIdeal k ^ t).colon {monomial α 1} = idealOfVars`,
the connected components of `G[α.support]` satisfy `∑ i, Nat.card i ≤ 3 * (t - 1)` and there
are at most `t - 1` components. -/
theorem sum_card_components_le_of_edgeIdeal_colon {V k : Type*} [Field k]
    {G : SimpleGraph V} {t : ℕ} {α : V →₀ ℕ}
    [Fintype (G.induce (α.support : Set V)).ConnectedComponent]
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t)
    (hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t) :
    (∑ i : (G.induce (α.support : Set V)).ConnectedComponent, Nat.card i) ≤ 3 * (t - 1) ∧
      Fintype.card (G.induce (α.support : Set V)).ConnectedComponent ≤ t - 1 := by
  classical
  have h1t := pos_of_notMem_pow hnot; by_cases hV : Nonempty V
  · let H := cloneGraph G α
    have hm_sum : (∑ i : (G.induce (α.support : Set V)).ConnectedComponent,
        H.maxMatchedOn (compVerts G α i) / 2) = t - 1 := by
      have hcongr : (∑ i : (G.induce (α.support : Set V)).ConnectedComponent,
          2 * (H.maxMatchedOn (compVerts G α i) / 2)) =
          ∑ i, H.maxMatchedOn (compVerts G α i) := Finset.sum_congr rfl fun i _ ↦ by
        obtain ⟨r, _⟩ := SimpleGraph.even_maxMatchedOn H (compVerts G α i); omega
      have hmul : 2 * (∑ i, H.maxMatchedOn (compVerts G α i) / 2) = 2 * (t - 1) := by
        rw [Finset.mul_sum, hcongr, ← cloneGraph_maxMatchedOn_partition G α,
          cloneGraph_maxMatchedOn_univ_eq hnot hcolon]
      omega
    have hcomp_card : ∀ i : (G.induce (α.support : Set V)).ConnectedComponent,
        Nat.card i ≤ (compVerts G α i).card := fun i ↦ by
      have : Fintype i := Fintype.ofFinite i
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (compVerts G α i)]
      exact Fintype.card_le_of_injective (fun u ↦ ⟨⟨⟨u.1.1, Finset.mem_coe.mp u.1.2⟩,
        ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp u.1.2))⟩⟩,
        (mem_compVerts_iff G α i _).mpr ((ConnectedComponent.mem_supp_iff i u.1).mp u.2)⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1.1) h))
    have hsum1 : (∑ _i : (G.induce (α.support : Set V)).ConnectedComponent, 1) ≤
        ∑ i, H.maxMatchedOn (compVerts G α i) / 2 := Finset.sum_le_sum fun i _ ↦ by
      have h2 : 2 ≤ H.maxMatchedOn (compVerts G α i) :=
        (cloneComponentCore hnot hcolon i).1
      omega
    refine ⟨(Finset.sum_le_sum fun i _ ↦ (hcomp_card i).trans
      (cloneComponentCore hnot hcolon i).2.2).trans (by rw [← Finset.mul_sum, hm_sum]), ?_⟩
    simpa using hsum1.trans hm_sum.le
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (G.induce (α.support : Set V)).ConnectedComponent := ConnectedComponent.isEmpty
    simp [Fintype.card_eq_zero]

end Papers.arxiv_2604_23428

end
