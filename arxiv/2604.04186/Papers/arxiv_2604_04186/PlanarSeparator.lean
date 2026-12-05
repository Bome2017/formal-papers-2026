module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Papers.arxiv_2604_04186.PlanarTriangulation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.Dart
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Combinatorial Weighted Fundamental-Cycle Separator for Planar Graphs (Lipton–Tarjan)

Proves the weighted fundamental-cycle planar separator theorem (`exists_tree_path_separator`):
given any finite connected Wagner-planar simple graph `G`, a spanning tree `T ≤ G`, and
nonnegative integer vertex weights `w : V → ℕ`, there exist vertices `x, y : V` and a simple path
`p : T.Walk x y` in `T` such that every connected component `C` of `G \ p.support` has total
weight `3 * setWeight w (Subtype.val '' C.supp) ≤ 2 * ∑ v, w v`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

section SetWeight

variable {V : Type*}

/-- Total integer weight of a vertex subset `S : Set V` under `w : V → ℕ`. -/
noncomputable def setWeight [Fintype V] (w : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ v : V, if v ∈ S then w v else 0

lemma setWeight_eq_sum_finset [Fintype V] (w : V → ℕ) (S : Finset V) :
    setWeight w (S : Set V) = ∑ v ∈ S, w v := by
  classical
  unfold setWeight
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun v hv ↦ by simp [hv]
  · intro v _ hv; simp [hv]

lemma setWeight_mono [Fintype V] (w : V → ℕ) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    setWeight w S₁ ≤ setWeight w S₂ := by
  classical
  unfold setWeight
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv1 : v ∈ S₁
  · simp [hv1, h hv1]
  · simp [hv1]

lemma setWeight_union_le [Fintype V] (w : V → ℕ) (S₁ S₂ : Set V) :
    setWeight w (S₁ ∪ S₂) ≤ setWeight w S₁ + setWeight w S₂ := by
  classical
  unfold setWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;> simp [h1, h2]

lemma setWeight_add_compl [Fintype V] (w : V → ℕ) (S : Set V) :
    setWeight w S + setWeight w Sᶜ = ∑ v : V, w v := by
  classical
  unfold setWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : v ∈ S <;> simp [h]

lemma setWeight_const_one [Fintype V] (S : Set V) :
    setWeight (fun _ : V ↦ 1) S = S.ncard := by
  classical
  unfold setWeight
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite _)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1; ext v; simp

end SetWeight

section DualCotreeSeparator

variable {V : Type*}

/-- Face quotient type of a planar map `M`. -/
private abbrev TriFace {V : Type*} {H : SimpleGraph V} (M : SimpleGraph.PlanarMap H) :=
  Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)

/-- Face containing a dart `d` in `M`. -/
private def triFaceOf {V : Type*} {H : SimpleGraph V} (M : SimpleGraph.PlanarMap H)
    (d : H.Dart) : TriFace M :=
  Quotient.mk _ d

/-- Weighted fundamental-cycle separator for a `2`-connected triangulation `(H, M)` on `|V| ≥ 4`
vertices with spanning tree `T ≤ H`. -/
private theorem exists_tree_path_separator_triangulation [Fintype V] {H T : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    (hcard4 : 4 ≤ Fintype.card V)
    (hTle : T ≤ H) (hT : T.IsTree) (w : V → ℕ) :
    ∃ (x y : V) (p : T.Walk x y), p.IsPath ∧
      ∀ C : (H.induce {z : V | z ∉ p.support}).ConnectedComponent,
        3 * setWeight w ((Subtype.val : {z : V // z ∉ p.support} → V) '' C.supp) ≤
          2 * ∑ v : V, w v := by
  classical
  have : Finite H.Dart := M.finite_dart
  have : Finite (TriFace M) := Finite.of_surjective (Quotient.mk _) Quot.exists_rep
  have : Fintype (TriFace M) := Fintype.ofFinite (TriFace M)
  have hface_eq : ∀ d₁ d₂ : H.Dart, triFaceOf M d₁ = triFaceOf M d₂ ↔ M.SameFace d₁ d₂ :=
    fun _ _ ↦ Quotient.eq
  have hface_ne_symm : ∀ d : H.Dart, triFaceOf M d ≠ triFaceOf M d.symm := fun d h ↦
    planarMap_not_sameFace_symm h2 M d ((hface_eq d d.symm).mp h).symm
  have hface_rot : ∀ d : H.Dart, triFaceOf M (M.rot d) = triFaceOf M d.symm := by
    intro d
    rw [hface_eq]
    have : M.facePerm d.symm = M.rot d := by simp [SimpleGraph.PlanarMap.facePerm_apply]
    rw [← this]
    exact M.sameFace_symm ⟨1, by simp⟩
  -- Dual co-tree graph `dualGraph` on `TriFace M` using non-tree edges `E(H) \ E(T)`.
  let dualGraph : SimpleGraph (TriFace M) :=
    { Adj := fun f₁ f₂ ↦ ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧
        triFaceOf M d = f₁ ∧ triFaceOf M d.symm = f₂
      symm := ⟨fun _ _ ⟨d, hnt, h1, h2'⟩ ↦
        ⟨d.symm, fun h ↦ hnt h.symm, h2', by simpa using h1⟩⟩
      loopless := ⟨fun _ ⟨d, _, h1, h2'⟩ ↦ hface_ne_symm d (h1.trans h2'.symm)⟩ }
  -- Boundary subgraph `bdy S` of any face subset `S ⊆ TriFace M`.
  let bdy (S : Finset (TriFace M)) : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ h : H.Adj u v,
        ¬ (triFaceOf M ⟨(u, v), h⟩ ∈ S ↔ triFaceOf M ⟨(v, u), h.symm⟩ ∈ S)
      symm := ⟨fun _ _ ⟨h, hne⟩ ↦ ⟨h.symm, fun hiff ↦ hne hiff.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ H.loopless.irrefl u h⟩ }
  -- Every vertex has even neighborhood size in `bdy S`.
  have hbdy_even : ∀ (S : Finset (TriFace M)) (v : V), Even ((bdy S).neighborSet v).ncard := by
    intro S v
    let ρv : Equiv.Perm {d : H.Dart // d.fst = v} := M.rot.subtypePerm fun d ↦ by rw [M.rot_fst]
    let Pv : {d : H.Dart // d.fst = v} → Prop := fun d ↦ triFaceOf M d.1 ∈ S
    have hev := even_card_perm_xor ρv Pv
    have hcard_eq : (Finset.univ.filter fun d : {d : H.Dart // d.fst = v} ↦
          ¬ (Pv d ↔ Pv (ρv d))).card = ((bdy S).neighborSet v).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      refine Finset.card_bij (fun d _ ↦ d.1.snd) ?_ ?_ ?_
      · rintro ⟨d, rfl⟩ hd
        have hxor := (Finset.mem_filter.mp hd).2
        rw [(Set.toFinite _).mem_toFinset, SimpleGraph.mem_neighborSet]
        refine ⟨d.adj, ?_⟩
        have hd_eq : (⟨(d.fst, d.snd), d.adj⟩ : H.Dart) = d := by
          apply SimpleGraph.Dart.ext; rfl
        have hds_eq : (⟨(d.snd, d.fst), d.adj.symm⟩ : H.Dart) = d.symm := by
          apply SimpleGraph.Dart.ext; rfl
        rw [hd_eq, hds_eq]
        change ¬ (triFaceOf M d ∈ S ↔ triFaceOf M (M.rot d) ∈ S) at hxor
        rwa [hface_rot] at hxor
      · intro d₁ _ d₂ _ heq
        apply Subtype.ext; apply SimpleGraph.Dart.ext
        exact Prod.ext (d₁.2.trans d₂.2.symm) heq
      · intro u hu
        rw [(Set.toFinite _).mem_toFinset, SimpleGraph.mem_neighborSet] at hu
        rcases hu with ⟨hadj, hxor⟩
        let d : {d : H.Dart // d.fst = v} := ⟨⟨(v, u), hadj⟩, rfl⟩
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change ¬ (triFaceOf M d.1 ∈ S ↔ triFaceOf M (M.rot d.1) ∈ S)
        rw [hface_rot]
        exact hxor
    rwa [← hcard_eq]
  -- Any nonempty proper face set `S` has a boundary edge.
  have hbdy_nonempty : ∀ (S : Finset (TriFace M)), S.Nonempty → S ≠ Finset.univ →
      ∃ u v : V, (bdy S).Adj u v := by
    intro S hSne hSne_univ
    by_contra hno
    push Not at hno
    have hsym_iff : ∀ d : H.Dart, triFaceOf M d ∈ S ↔ triFaceOf M d.symm ∈ S := by
      intro d
      by_contra hne
      exact hno d.fst d.snd ⟨d.adj, hne⟩
    have hrot_iff : ∀ d : H.Dart, triFaceOf M (M.rot d) ∈ S ↔ triFaceOf M d ∈ S := fun d ↦ by
      rw [hface_rot]; exact (hsym_iff d).symm
    have hsame_v : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst →
        (triFaceOf M d₁ ∈ S ↔ triFaceOf M d₂ ∈ S) := by
      intro d₁ d₂ hfst
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d₁ d₂ hfst
      rw [← hk]
      exact (perm_zpow_prop_iff M.rot (fun d ↦ triFaceOf M d ∈ S) hrot_iff d₁ k).symm
    obtain ⟨f₁, hf₁⟩ := hSne
    have hex_out : ∃ f₂ : TriFace M, f₂ ∉ S := by
      by_contra hall; push Not at hall
      exact hSne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨f₂, hf₂⟩ := hex_out
    obtain ⟨d₁, hd₁⟩ := Quotient.exists_rep f₁
    obtain ⟨d₂, hd₂⟩ := Quotient.exists_rep f₂
    have h1 : triFaceOf M d₁ ∈ S := by unfold triFaceOf; rw [hd₁]; exact hf₁
    have h2' : triFaceOf M d₂ ∉ S := by unfold triFaceOf; rw [hd₂]; exact hf₂
    obtain ⟨w⟩ := (h2.connected (by norm_num)).preconnected d₁.fst d₂.fst
    have hwalk_in : ∀ {a b : V} (q : H.Walk a b),
        (∃ d : H.Dart, d.fst = a ∧ triFaceOf M d ∈ S) →
        ∀ d' : H.Dart, d'.fst = b → triFaceOf M d' ∈ S := by
      intro a b q
      induction q with
      | nil =>
        rintro ⟨d, hd, hS⟩ d' hd'
        exact (hsame_v d d' (hd.trans hd'.symm)).mp hS
      | @cons a b c hab q' ih =>
        rintro ⟨d, hd, hS⟩ d' hd'
        let e : H.Dart := ⟨(a, b), hab⟩
        have heS : triFaceOf M e ∈ S := (hsame_v d e hd).mp hS
        have hesS : triFaceOf M e.symm ∈ S := (hsym_iff e).mp heS
        exact ih ⟨e.symm, rfl, hesS⟩ d' hd'
    exact h2' (hwalk_in w ⟨d₁, rfl, h1⟩ d₂ rfl)
  -- `dualGraph` is connected.
  have hdual_conn : dualGraph.Connected := by
    have : Nonempty (TriFace M) := by
      obtain ⟨v₀⟩ := h2.nonempty
      have hdeg0 : 2 ≤ H.degree v₀ := h2.two_le_degree_of_two v₀
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset v₀).card)
      exact ⟨triFaceOf M ⟨(v₀, w₀), (SimpleGraph.mem_neighborFinset H v₀ w₀).mp hw₀⟩⟩
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    by_contra hnot_reach
    let S : Finset (TriFace M) := Finset.univ.filter fun f ↦ dualGraph.Reachable f₁ f
    have hSne : S.Nonempty := ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩⟩
    have hSne_univ : S ≠ Finset.univ := fun heq ↦ by
      have hf2 : f₂ ∈ S := heq ▸ Finset.mem_univ f₂
      exact hnot_reach (Finset.mem_filter.mp hf2).2
    have hbdy_le_T : bdy S ≤ T := by
      intro u v ⟨hadj, hxor⟩
      by_contra hnt
      let d : H.Dart := ⟨(u, v), hadj⟩
      have hdual_adj : dualGraph.Adj (triFaceOf M d) (triFaceOf M d.symm) := ⟨d, hnt, rfl, rfl⟩
      have hiff : triFaceOf M d ∈ S ↔ triFaceOf M d.symm ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.trans hdual_adj.reachable, fun h ↦ h.trans hdual_adj.symm.reachable⟩
      exact hxor hiff
    have hbdy_acyc : (bdy S).IsAcyclic := fun _ c hc ↦
      hT.isAcyclic _ (hc.map (f := SimpleGraph.Hom.ofLE hbdy_le_T) Function.injective_id)
    have hbdy_bot : bdy S = ⊥ := acyclic_eq_bot_of_even_ncard (bdy S) hbdy_acyc (hbdy_even S)
    obtain ⟨u, v, huv⟩ := hbdy_nonempty S hSne hSne_univ
    rw [hbdy_bot] at huv
    exact huv
  -- Edge count of `dualGraph` via Euler's formula.
  have hdual_edges : dualGraph.edgeFinset.card + 1 = Fintype.card (TriFace M) := by
    have hmap_ex : ∀ e ∈ H.edgeFinset \ T.edgeFinset,
        ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧ s(d.fst, d.snd) = e := by
      intro e he
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact ⟨⟨(u, v), he.1⟩, he.2, rfl⟩
    choose dartOf hdart_nt hdart_eq using hmap_ex
    have hcard_bij : (H.edgeFinset \ T.edgeFinset).card = dualGraph.edgeFinset.card := by
      refine Finset.card_bij
        (fun e he ↦ s(triFaceOf M (dartOf e he), triFaceOf M (dartOf e he).symm)) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨dartOf e he, hdart_nt e he, rfl, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have hd := dart_eq_of_sameFace_and_symm h2 M htri hcard4
            ((hface_eq _ _).mp h1) ((hface_eq _ _).mp h2')
          rw [← hdart_eq e₁ he₁, ← hdart_eq e₂ he₂, hd]
        · have hd := dart_eq_of_sameFace_and_symm h2 M htri hcard4
            ((hface_eq _ _).mp h1) (by simpa using (hface_eq _ _).mp h2')
          rw [← hdart_eq e₁ he₁, ← hdart_eq e₂ he₂, hd]
          exact Sym2.eq_swap
      · intro ef hef
        rw [SimpleGraph.mem_edgeFinset] at hef
        induction ef using Sym2.ind with
        | _ f₁ f₂ =>
          rcases hef with ⟨d, hnt, rfl, rfl⟩
          let e := s(d.fst, d.snd)
          have he : e ∈ H.edgeFinset \ T.edgeFinset := by
            rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨d.adj, hnt⟩
          refine ⟨e, he, ?_⟩
          have hd_eq : s((dartOf e he).fst, (dartOf e he).snd) = s(d.fst, d.snd) := hdart_eq e he
          rw [Sym2.eq_iff] at hd_eq
          rcases hd_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have : dartOf e he = d := by apply SimpleGraph.Dart.ext; exact Prod.ext ha hb
            rw [this]
          · have : dartOf e he = d.symm := by apply SimpleGraph.Dart.ext; exact Prod.ext ha hb
            rw [this, SimpleGraph.Dart.symm_symm, Sym2.eq_swap]
    have hT_sub : T.edgeFinset ⊆ H.edgeFinset := fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hTle he
    have hsdiff_card : (H.edgeFinset \ T.edgeFinset).card + T.edgeFinset.card = H.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hT_sub
    have hT_card : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hV_orb : TauCeti.orbitCount M.rot = Fintype.card V := by
      refine M.orbitCount_rot_eq_card fun v ↦ ?_
      have hdeg := h2.two_le_degree_of_two v
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset v).card)
      exact ⟨w₀, (SimpleGraph.mem_neighborFinset H v w₀).mp hw₀⟩
    have hD_card : Nat.card H.Dart = 2 * H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, card_dart_eq_twice_edgeFinset H]
    have hE_orb : TauCeti.orbitCount H.dartSymmPerm = H.edgeFinset.card := by
      have hpm := H.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
      rw [hD_card] at hpm
      omega
    have hF_orb : TauCeti.orbitCount (H.dartSymmPerm * M.rot) = Fintype.card (TriFace M) := by
      rw [TauCeti.orbitCount_mul_comm, ← M.facePerm_def, TauCeti.orbitCount_def,
        Nat.card_eq_fintype_card]
    have heuler := M.euler_eq_two
    rw [hV_orb, hE_orb, hF_orb, hD_card] at heuler
    omega
  have hdual_tree : dualGraph.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hdual_conn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hce : Fintype.card dualGraph.edgeSet = dualGraph.edgeFinset.card :=
      (Set.toFinset_card dualGraph.edgeSet).symm
    rw [hce]
    exact hdual_edges
  -- Face partition induced by deleting dual edge `s(triFaceOf M d, triFaceOf M d.symm)`.
  let faceSide (d : H.Dart) : Finset (TriFace M) :=
    Finset.univ.filter fun f ↦
      (dualGraph.deleteEdges {s(triFaceOf M d, triFaceOf M d.symm)}).Reachable (triFaceOf M d) f
  have hfaceSide_compl : ∀ (d : H.Dart), ¬ T.Adj d.fst d.snd →
      ∀ f : TriFace M, f ∈ faceSide d ↔ f ∉ faceSide d.symm := by
    intro d hnt f
    have hadj_d : dualGraph.Adj (triFaceOf M d) (triFaceOf M d.symm) := ⟨d, hnt, rfl, rfl⟩
    let Gdel := dualGraph.deleteEdges {s(triFaceOf M d, triFaceOf M d.symm)}
    have hnot_cross : ¬ Gdel.Reachable (triFaceOf M d) (triFaceOf M d.symm) := by
      rintro ⟨q⟩
      let hq' : dualGraph.Walk (triFaceOf M d) (triFaceOf M d.symm) :=
        q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      let hp := hq'.toPath
      have hedge_path : (SimpleGraph.Walk.cons hadj_d .nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hface_ne_symm d])
      have huniq := (hdual_tree.existsUnique_path (triFaceOf M d) (triFaceOf M d.symm)).unique
        hp.2 hedge_path
      have he_mem : s(triFaceOf M d, triFaceOf M d.symm) ∈ hq'.edges := by
        have h1 : s(triFaceOf M d, triFaceOf M d.symm) ∈ hp.1.edges := by rw [huniq]; simp
        exact SimpleGraph.Walk.edges_toPath_subset_edges hq' h1
      have hmap_e : hq'.edges = q.edges := by
        simp [hq']
      rw [hmap_e] at he_mem
      have hsub := q.edges_subset_edgeSet he_mem
      rw [SimpleGraph.edgeSet_deleteEdges] at hsub
      exact hsub.2 (Set.mem_singleton _)
    have hsym_eq :
        dualGraph.deleteEdges {s(triFaceOf M d.symm, triFaceOf M d.symm.symm)} = Gdel := by
      simp [Gdel, Sym2.eq_swap]
    simp only [faceSide, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
    constructor
    · intro h1 h2'; exact hnot_cross (h1.trans h2'.symm)
    · intro hnot
      obtain ⟨p, hp, _⟩ := hdual_tree.existsUnique_path (triFaceOf M d) f
      by_cases hedge : s(triFaceOf M d, triFaceOf M d.symm) ∈ p.edges
      · exfalso
        have hmem_s : triFaceOf M d.symm ∈ p.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges p (by rwa [Sym2.eq_swap] at hedge)
        let q := p.dropUntil (triFaceOf M d.symm) hmem_s
        have hq_no : s(triFaceOf M d, triFaceOf M d.symm) ∉ q.edges := by
          intro hqmem
          have htake := p.take_spec hmem_s
          have hnd : p.edges.Nodup := hp.edges_nodup
          rw [← htake, SimpleGraph.Walk.edges_append, List.nodup_append] at hnd
          have hpt : (p.takeUntil (triFaceOf M d.symm) hmem_s).IsPath := hp.takeUntil hmem_s
          have hedge_path : (SimpleGraph.Walk.cons hadj_d .nil).IsPath :=
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hface_ne_symm d])
          have heq_t :=
            (hdual_tree.existsUnique_path (triFaceOf M d) (triFaceOf M d.symm)).unique
              hpt hedge_path
          have hmem_t : s(triFaceOf M d, triFaceOf M d.symm) ∈
              (p.takeUntil (triFaceOf M d.symm) hmem_s).edges := by
            rw [heq_t]; simp
          exact hnd.2.2 _ hmem_t _ hqmem rfl
        have hq_del : Gdel.Reachable (triFaceOf M d.symm) f := by
          refine ⟨q.transfer Gdel fun e he ↦ ?_⟩
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨q.edges_subset_edgeSet he, fun hsing ↦ hq_no (hsing ▸ he)⟩
        exact hnot hq_del
      · refine ⟨p.transfer Gdel fun e he ↦ ?_⟩
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨p.edges_subset_edgeSet he, fun hsing ↦ hedge (hsing ▸ he)⟩
  -- Fundamental cycle theorem: every edge of `bdy (faceSide d)` lies on `P_T(d.fst, d.snd)`.
  have hbdy_eq_cycle : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      let p := (hT.existsUnique_path d.fst d.snd).choose
      ∀ a b : V, (bdy (faceSide d)).Adj a b → a ∈ p.support ∧ b ∈ p.support := by
    intro d hnt p
    have hp : p.IsPath := (hT.existsUnique_path d.fst d.snd).choose_spec.1
    let Bdel : SimpleGraph V := (bdy (faceSide d)).deleteEdges {s(d.fst, d.snd)}
    have hBdel_le_T : Bdel ≤ T := by
      intro a b hab
      rw [SimpleGraph.deleteEdges_adj] at hab
      rcases hab with ⟨⟨hadj, hxor⟩, hne_e⟩
      by_contra hnt_ab
      let e : H.Dart := ⟨(a, b), hadj⟩
      have hdual_ab : dualGraph.Adj (triFaceOf M e) (triFaceOf M e.symm) := ⟨e, hnt_ab, rfl, rfl⟩
      have hne_dual :
          s(triFaceOf M e, triFaceOf M e.symm) ≠ s(triFaceOf M d, triFaceOf M d.symm) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have hd := dart_eq_of_sameFace_and_symm h2 M htri hcard4
            ((hface_eq _ _).mp h1) ((hface_eq _ _).mp h2')
          have h1' : a = d.fst := congrArg (fun x : H.Dart ↦ x.fst) hd
          have h2'' : b = d.snd := congrArg (fun x : H.Dart ↦ x.snd) hd
          exact hne_e (Set.mem_singleton_iff.mpr (by rw [h1', h2'']))
        · have hd := dart_eq_of_sameFace_and_symm h2 M htri hcard4
            ((hface_eq _ _).mp h1) (by simpa using (hface_eq _ _).mp h2')
          have h1' : a = d.snd := congrArg (fun x : H.Dart ↦ x.fst) hd
          have h2'' : b = d.fst := congrArg (fun x : H.Dart ↦ x.snd) hd
          exact hne_e (Set.mem_singleton_iff.mpr (by rw [h1', h2'', Sym2.eq_swap]))
      have hdel_adj : (dualGraph.deleteEdges {s(triFaceOf M d, triFaceOf M d.symm)}).Adj
          (triFaceOf M e) (triFaceOf M e.symm) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hdual_ab, fun h ↦ hne_dual (Set.mem_singleton_iff.mp h)⟩
      have hiff : triFaceOf M e ∈ faceSide d ↔ triFaceOf M e.symm ∈ faceSide d := by
        simp only [faceSide, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.trans hdel_adj.reachable, fun h ↦ h.trans hdel_adj.symm.reachable⟩
      exact hxor hiff
    have hd_in_bdy : (bdy (faceSide d)).Adj d.fst d.snd := by
      refine ⟨d.adj, ?_⟩
      have h1 : triFaceOf M d ∈ faceSide d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
      have h2' : triFaceOf M d.symm ∉ faceSide d := fun hmem ↦
        (hfaceSide_compl d hnt (triFaceOf M d.symm)).mp hmem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩)
      have hdeq : (⟨(d.fst, d.snd), d.adj⟩ : H.Dart) = d := by
        apply SimpleGraph.Dart.ext; rfl
      have hdseq : (⟨(d.snd, d.fst), d.adj.symm⟩ : H.Dart) = d.symm := by
        apply SimpleGraph.Dart.ext; rfl
      rw [hdeq, hdseq]
      intro hiff; exact h2' (hiff.mp h1)
    let Δ : SimpleGraph V :=
      { Adj := fun u v ↦ (Bdel.Adj u v ∧ ¬ (walkGraph p).Adj u v) ∨
          ((walkGraph p).Adj u v ∧ ¬ Bdel.Adj u v)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · exact Or.inl ⟨h1.symm, fun h' ↦ h2' h'.symm⟩
          · exact Or.inr ⟨h1.symm, fun h' ↦ h2' h'.symm⟩⟩
        loopless := ⟨fun u h ↦ h.elim (fun h' ↦ Bdel.loopless.irrefl u h'.1)
          (fun h' ↦ (walkGraph p).loopless.irrefl u h'.1)⟩ }
    have hΔ_le_T : Δ ≤ T := fun _ _ huv ↦ huv.elim (fun h ↦ hBdel_le_T h.1)
      (fun h ↦ p.edges_subset_edgeSet ((walkGraph_adj_iff p).mp h.1))
    have hΔ_even : ∀ x : V, Even (Δ.neighborSet x).ncard := by
      have hz2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
      intro x
      rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, ncard_symmDiff_zmod2 Bdel (walkGraph p) x,
        walkGraph_ncard_zmod2 p hp.isTrail x]
      have hBdel_deg : ((Bdel.neighborSet x).ncard : ZMod 2) =
          (if x = d.fst then (1 : ZMod 2) else 0) + (if x = d.snd then (1 : ZMod 2) else 0) := by
        have hb0 : (((bdy (faceSide d)).neighborSet x).ncard : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (hbdy_even (faceSide d) x))
        have hne_d : d.fst ≠ d.snd := d.adj.ne
        have hcast_one : ∀ a b : ℕ, a = b + 1 → (a : ZMod 2) = 0 → (b : ZMod 2) = 1 := by
          intro a b hab ha0
          have h1 : (b : ZMod 2) + 1 = 0 := by
            have := congrArg (Nat.cast (R := ZMod 2)) hab
            push_cast at this; rw [← this, ha0]
          calc (b : ZMod 2) = (b : ZMod 2) + (1 + 1) := by rw [hz2, add_zero]
            _ = ((b : ZMod 2) + 1) + 1 := by ring
            _ = 1 := by rw [h1, zero_add]
        by_cases hx1 : x = d.fst
        · subst hx1
          have hset_eq : (bdy (faceSide d)).neighborSet d.fst =
              insert d.snd (Bdel.neighborSet d.fst) := by
            ext y
            simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Bdel,
              SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            constructor
            · intro hxy
              by_cases hy : y = d.snd
              · exact Or.inl hy
              · refine Or.inr ⟨hxy, fun heq ↦ ?_⟩
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hy h
                · exact hne_d h
            · rintro (rfl | ⟨hxy, _⟩)
              · exact hd_in_bdy
              · exact hxy
          have hnot_mem : d.snd ∉ Bdel.neighborSet d.fst := by
            simp [SimpleGraph.mem_neighborSet, Bdel, SimpleGraph.deleteEdges_adj]
          have hc : ((bdy (faceSide d)).neighborSet d.fst).ncard =
              (Bdel.neighborSet d.fst).ncard + 1 := by
            rw [hset_eq, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)]
          simp only [↓reduceIte, hne_d, add_zero]
          exact hcast_one _ _ hc hb0
        · by_cases hx2 : x = d.snd
          · subst hx2
            have hset_eq : (bdy (faceSide d)).neighborSet d.snd =
                insert d.fst (Bdel.neighborSet d.snd) := by
              ext y
              simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Bdel,
                SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              constructor
              · intro hxy
                by_cases hy : y = d.fst
                · exact Or.inl hy
                · refine Or.inr ⟨hxy, fun heq ↦ ?_⟩
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                  · exact hne_d h.symm
                  · exact hy h
              · rintro (rfl | ⟨hxy, _⟩)
                · exact hd_in_bdy.symm
                · exact hxy
            have hnot_mem : d.fst ∉ Bdel.neighborSet d.snd := by
              simp [SimpleGraph.mem_neighborSet, Bdel, SimpleGraph.deleteEdges_adj, Sym2.eq_swap]
            have hc : ((bdy (faceSide d)).neighborSet d.snd).ncard =
                (Bdel.neighborSet d.snd).ncard + 1 := by
              rw [hset_eq, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)]
            simp only [hx1, ↓reduceIte, zero_add]
            exact hcast_one _ _ hc hb0
          · have hset_eq : Bdel.neighborSet x = (bdy (faceSide d)).neighborSet x := by
              ext y
              simp only [SimpleGraph.mem_neighborSet, Bdel, SimpleGraph.deleteEdges_adj,
                Set.mem_singleton_iff, and_iff_left_iff_imp]
              intro _ heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩
              · exact hx1 h
              · exact hx2 h
            simp only [hx1, hx2, ↓reduceIte, add_zero, hset_eq]
            exact hb0
      rw [hBdel_deg]
      exact hz2 _
    have hΔ_acyc : Δ.IsAcyclic := fun _ c hc ↦
      hT.isAcyclic _ (hc.map (f := SimpleGraph.Hom.ofLE hΔ_le_T) Function.injective_id)
    have hΔ_bot : Δ = ⊥ := acyclic_eq_bot_of_even_ncard Δ hΔ_acyc hΔ_even
    intro a b hab
    by_cases he : s(a, b) = s(d.fst, d.snd)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p.start_mem_support, p.end_mem_support⟩
      · exact ⟨p.end_mem_support, p.start_mem_support⟩
    · have hBdel_ab : Bdel.Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun h ↦ he (Set.mem_singleton_iff.mp h)⟩
      have hwalk_ab : (walkGraph p).Adj a b := by
        by_contra hnot
        have hΔab : Δ.Adj a b := Or.inl ⟨hBdel_ab, hnot⟩
        rw [hΔ_bot] at hΔab
        exact hΔab
      have hmem_e : s(a, b) ∈ p.edges := (walkGraph_adj_iff p).mp hwalk_ab
      exact ⟨SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem_e,
        SimpleGraph.Walk.snd_mem_support_of_mem_edges p hmem_e⟩
  -- Define `vertSide d` and its total weight `sideWt d`.
  let vertSide (d : H.Dart) : Finset V :=
    Finset.univ.filter fun v ↦
      v ∉ (hT.existsUnique_path d.fst d.snd).choose.support ∧
      ∀ e : H.Dart, e.fst = v → triFaceOf M e ∈ faceSide d
  let sideWt (d : H.Dart) : ℕ := ∑ v ∈ vertSide d, w v
  -- Separation property of `vertSide d` and `vertSide d.symm`.
  have hsep : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      let p := (hT.existsUnique_path d.fst d.snd).choose
      Disjoint (vertSide d) (vertSide d.symm) ∧
      (∀ v : V, v ∉ p.support → v ∈ vertSide d ∨ v ∈ vertSide d.symm) ∧
      (∀ u ∈ vertSide d, ∀ v ∈ vertSide d.symm, ¬ H.Adj u v) := by
    intro d hnt p
    have hpsym_sup : (hT.existsUnique_path d.snd d.fst).choose.support = p.support.reverse := by
      have hp : p.IsPath := (hT.existsUnique_path d.fst d.snd).choose_spec.1
      have hrev_eq : (hT.existsUnique_path d.snd d.fst).choose = p.reverse :=
        (hT.existsUnique_path d.snd d.fst).unique
          (hT.existsUnique_path d.snd d.fst).choose_spec.1 hp.reverse
      rw [hrev_eq, SimpleGraph.Walk.support_reverse]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hdeg := h2.two_le_degree_of_two v
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset v).card)
      let e : H.Dart := ⟨(v, w₀), (SimpleGraph.mem_neighborFinset H v w₀).mp hw₀⟩
      have h1 := (Finset.mem_filter.mp hv1).2.2 e rfl
      have h2' := (Finset.mem_filter.mp hv2).2.2 e rfl
      exact (hfaceSide_compl d hnt (triFaceOf M e)).mp h1 h2'
    · intro v hv_not
      let ρv : Equiv.Perm {e : H.Dart // e.fst = v} := M.rot.subtypePerm fun e ↦ by rw [M.rot_fst]
      have hstep : ∀ e : {e : H.Dart // e.fst = v},
          (triFaceOf M (ρv e).1 ∈ faceSide d ↔ triFaceOf M e.1 ∈ faceSide d) := by
        intro e
        change triFaceOf M (M.rot e.1) ∈ faceSide d ↔ triFaceOf M e.1 ∈ faceSide d
        rw [hface_rot]
        by_contra hne
        have hbdy_e : (bdy (faceSide d)).Adj e.1.fst e.1.snd :=
          ⟨e.1.adj, fun hiff ↦ hne hiff.symm⟩
        exact hv_not (e.2 ▸ (hbdy_eq_cycle d hnt e.1.fst e.1.snd hbdy_e).1)
      have hconst : ∀ e₁ e₂ : {e : H.Dart // e.fst = v},
          (triFaceOf M e₁.1 ∈ faceSide d ↔ triFaceOf M e₂.1 ∈ faceSide d) := by
        intro e₁ e₂
        obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e₁.1 e₂.1 (e₁.2.trans e₂.2.symm)
        have hpow_coe : ∀ m : ℤ, ((ρv ^ m) e₁).1 = (M.rot ^ m) e₁.1 := fun m ↦
          Int.induction_on m (by simp)
            (fun n ih ↦ by
              have h1 : ((ρv ^ (n + 1 : ℤ)) e₁).1 = (ρv ((ρv ^ (n : ℤ)) e₁)).1 := by
                rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              have h2' : (M.rot ^ (n + 1 : ℤ)) e₁.1 = M.rot ((M.rot ^ (n : ℤ)) e₁.1) := by
                rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rw [h1, h2']; exact congrArg M.rot ih)
            (fun n ih ↦ by
              have h1 : ((ρv ^ (-(n : ℤ) - 1)) e₁).1 = (ρv⁻¹ ((ρv ^ (-(n : ℤ))) e₁)).1 := by
                rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
              have h2' : (M.rot ^ (-(n : ℤ) - 1)) e₁.1 = M.rot⁻¹ ((M.rot ^ (-(n : ℤ))) e₁.1) := by
                rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
              rw [h1, h2']
              exact M.rot.injective (by
                have hcoe : M.rot (ρv⁻¹ ((ρv ^ (-(n : ℤ))) e₁)).1 =
                    (ρv (ρv⁻¹ ((ρv ^ (-(n : ℤ))) e₁))).1 := rfl
                rw [hcoe, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
                  ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ih]))
        have heq : (ρv ^ k) e₁ = e₂ := Subtype.ext ((hpow_coe k).trans hk)
        rw [← heq]
        exact (perm_zpow_prop_iff ρv (fun e : {e : H.Dart // e.fst = v} ↦
          triFaceOf M e.1 ∈ faceSide d) hstep e₁ k).symm
      have hdeg := h2.two_le_degree_of_two v
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset v).card)
      let e₀ : {e : H.Dart // e.fst = v} :=
        ⟨⟨(v, w₀), (SimpleGraph.mem_neighborFinset H v w₀).mp hw₀⟩, rfl⟩
      by_cases h0 : triFaceOf M e₀.1 ∈ faceSide d
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not, fun e he ↦
          (hconst e₀ ⟨e, he⟩).mp h0⟩
      · right
        have hv_not' : v ∉ (hT.existsUnique_path d.snd d.fst).choose.support := by
          rw [hpsym_sup, List.mem_reverse]; exact hv_not
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not', fun e he ↦
          by_contra fun hnot ↦
            h0 ((hconst e₀ ⟨e, he⟩).mpr ((hfaceSide_compl d hnt (triFaceOf M e)).mpr hnot))⟩
    · intro u hu v hv huv
      let e : H.Dart := ⟨(u, v), huv⟩
      have h1 : triFaceOf M e ∈ faceSide d := (Finset.mem_filter.mp hu).2.2 e rfl
      have h2' : triFaceOf M e.symm ∈ faceSide d.symm := (Finset.mem_filter.mp hv).2.2 e.symm rfl
      have h2'' : triFaceOf M e.symm ∉ faceSide d := fun h ↦
        (hfaceSide_compl d hnt (triFaceOf M e.symm)).mp h h2'
      have hbdy_e : (bdy (faceSide d)).Adj u v := ⟨huv, fun hiff ↦ h2'' (hiff.mp h1)⟩
      exact (Finset.mem_filter.mp hu).2.1 (hbdy_eq_cycle d hnt u v hbdy_e).1
  -- Orient every edge of `dualGraph` toward the strictly heavier side, breaking ties by `eFace`.
  let eFace : TriFace M ≃ Fin (Fintype.card (TriFace M)) := Fintype.equivFin (TriFace M)
  let dir (f₁ f₂ : TriFace M) : Prop :=
    ∃ d : H.Dart, ¬ T.Adj d.fst d.snd ∧ triFaceOf M d = f₁ ∧ triFaceOf M d.symm = f₂ ∧
      (sideWt d < sideWt d.symm ∨ (sideWt d = sideWt d.symm ∧ eFace f₁ < eFace f₂))
  have hdir_sub : ∀ {f₁ f₂ : TriFace M}, dir f₁ f₂ → dualGraph.Adj f₁ f₂ := by
    rintro f₁ f₂ ⟨d, hnt, h1, h2', _⟩; exact ⟨d, hnt, h1, h2'⟩
  have hdir_asym : ∀ {f₁ f₂ : TriFace M}, dir f₁ f₂ → ¬ dir f₂ f₁ := by
    rintro f₁ f₂ ⟨d₁, hnt₁, h1, h2', hlt₁⟩ ⟨d₂, _, h3, h4, hlt₂⟩
    have hd_eq : d₁.symm = d₂ := dart_eq_of_sameFace_and_symm h2 M htri hcard4
      ((hface_eq _ _).mp (h2'.trans h3.symm))
      ((hface_eq _ _).mp (by simpa using h1.trans h4.symm))
    subst hd_eq
    have hss : sideWt d₁.symm.symm = sideWt d₁ := by simp [sideWt]
    rw [hss] at hlt₂
    rcases hlt₁ with h | ⟨heq, hlt⟩ <;> rcases hlt₂ with h' | ⟨_, hlt'⟩
    · omega
    · omega
    · omega
    · exact lt_asymm hlt hlt'
  obtain ⟨f₀, hf₀_sink⟩ := exists_sink_of_tree hdual_tree dir hdir_sub hdir_asym
  let N₀ : Finset (TriFace M) := dualGraph.neighborFinset f₀
  have hN₀_card : N₀.card ≤ 3 := by
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f₀
    let S₃ : Finset (TriFace M) :=
      {triFaceOf M d₀.symm, triFaceOf M (M.facePerm d₀).symm,
        triFaceOf M ((M.facePerm ^ 2) d₀).symm}
    have hsub : N₀ ⊆ S₃ := by
      intro f hf
      rw [SimpleGraph.mem_neighborFinset] at hf
      rcases hf with ⟨d, _, hfd, rfl⟩
      have hsame : M.SameFace d₀ d := (hface_eq d₀ d).mp (hd₀.trans hfd.symm)
      obtain ⟨k, hk⟩ := hsame
      rcases perm_zpow_mod_three M.facePerm (htri d₀) k with h0 | h1 | h2'
      · rw [← hk, h0]; simp [S₃]
      · rw [← hk, h1]; simp [S₃]
      · rw [← hk, h2']; simp [S₃]
    calc N₀.card ≤ S₃.card := Finset.card_le_card hsub
      _ ≤ ({triFaceOf M (M.facePerm d₀).symm,
            triFaceOf M ((M.facePerm ^ 2) d₀).symm} : Finset (TriFace M)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({triFaceOf M ((M.facePerm ^ 2) d₀).symm} : Finset (TriFace M)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hN₀_ne : N₀.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f₀
    have hne_f : triFaceOf M d₀.symm ≠ f₀ := by
      rw [← hd₀]; exact (hface_ne_symm d₀).symm
    obtain ⟨q⟩ := hdual_conn.preconnected f₀ (triFaceOf M d₀.symm)
    cases q with
    | nil => exact (hne_f rfl).elim
    | @cons _ f' _ hadj _ => exact ⟨f', (SimpleGraph.mem_neighborFinset dualGraph f₀ f').mpr hadj⟩
  have hpick : ∀ f ∈ N₀, ∃ d : H.Dart,
      ¬ T.Adj d.fst d.snd ∧ triFaceOf M d = f₀ ∧ triFaceOf M d.symm = f :=
    fun f hf ↦ (SimpleGraph.mem_neighborFinset dualGraph f₀ f).mp hf
  choose dOf hdOf_nt hdOf_f0 hdOf_f using hpick
  -- Every vertex `v : V` lies outside `vertSide (dOf f hf)` for some `f ∈ N₀`.
  have hcov_compl : ∀ v : V, ∃ (f : TriFace M) (hf : f ∈ N₀), v ∉ vertSide (dOf f hf) := by
    intro v
    have hdeg := h2.two_le_degree_of_two v
    have hcard_dv : 2 ≤ Fintype.card {e : H.Dart // e.fst = v} := by
      rw [Fintype.card_congr (H.dartFstEquivNeighborSet v), SimpleGraph.card_neighborSet_eq_degree]
      exact hdeg
    obtain ⟨e₁, e₂, hne_e⟩ := Fintype.one_lt_card_iff.mp
      (by omega : 1 < Fintype.card {e : H.Dart // e.fst = v})
    have hne_f : triFaceOf M e₁.1 ≠ triFaceOf M e₂.1 := fun heq ↦
      hne_e (Subtype.ext (M.eq_of_sameFace_of_fst_eq h2 ((hface_eq _ _).mp heq)
        (e₁.2.trans e₂.2.symm)))
    obtain ⟨e_v, he_v_fst, he_v_ne⟩ : ∃ e : H.Dart, e.fst = v ∧ triFaceOf M e ≠ f₀ := by
      by_cases h1 : triFaceOf M e₁.1 = f₀
      · exact ⟨e₂.1, e₂.2, fun h2' ↦ hne_f (h1.trans h2'.symm)⟩
      · exact ⟨e₁.1, e₁.2, h1⟩
    obtain ⟨q, hq_path, _⟩ := hdual_tree.existsUnique_path f₀ (triFaceOf M e_v)
    cases q with
    | nil => exact (he_v_ne rfl).elim
    | @cons _ f₁ _ hadj₁ q' =>
      have hf₁ : f₁ ∈ N₀ := (SimpleGraph.mem_neighborFinset dualGraph f₀ f₁).mpr hadj₁
      refine ⟨f₁, hf₁, ?_⟩
      have hq'_no : s(f₀, f₁) ∉ q'.edges := by
        have hnd := hq_path.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hreach_symm : (dualGraph.deleteEdges
            {s(triFaceOf M (dOf f₁ hf₁), triFaceOf M (dOf f₁ hf₁).symm)}).Reachable
          (triFaceOf M (dOf f₁ hf₁).symm) (triFaceOf M e_v) := by
        rw [hdOf_f0 f₁ hf₁, hdOf_f f₁ hf₁]
        refine ⟨q'.transfer _ fun e he ↦ ?_⟩
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨q'.edges_subset_edgeSet he, fun hsing ↦ hq'_no (hsing ▸ he)⟩
      have hmem_s : triFaceOf M e_v ∈ faceSide (dOf f₁ hf₁).symm := by
        simp only [faceSide, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [SimpleGraph.Dart.symm_symm, Sym2.eq_swap] using hreach_symm
      have hnot_s : triFaceOf M e_v ∉ faceSide (dOf f₁ hf₁) := fun hmem ↦
        (hfaceSide_compl (dOf f₁ hf₁) (hdOf_nt f₁ hf₁) (triFaceOf M e_v)).mp hmem hmem_s
      intro hv_in
      exact hnot_s ((Finset.mem_filter.mp hv_in).2.2 e_v he_v_fst)
  let W := ∑ v : V, w v
  have hex_good : ∃ (f : TriFace M) (hf : f ∈ N₀), 3 * sideWt (dOf f hf) ≤ 2 * W := by
    by_contra hall
    push Not at hall
    have hsum_compl : W ≤ ∑ f ∈ N₀.attach, ∑ v ∈ Finset.univ \ vertSide (dOf f.1 f.2), w v := by
      calc W = ∑ v : V, w v := rfl
        _ ≤ ∑ v : V, ∑ f ∈ N₀.attach,
              if v ∈ Finset.univ \ vertSide (dOf f.1 f.2) then w v else 0 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            obtain ⟨f, hf, hnot⟩ := hcov_compl v
            have hmem : v ∈ Finset.univ \ vertSide (dOf f hf) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            have hle := Finset.single_le_sum (s := N₀.attach)
              (f := fun g : {x // x ∈ N₀} ↦
                if v ∈ Finset.univ \ vertSide (dOf g.1 g.2) then w v else 0)
              (fun _ _ ↦ by split_ifs <;> omega) (Finset.mem_attach N₀ ⟨f, hf⟩)
            simpa [hmem] using hle
        _ = ∑ f ∈ N₀.attach, ∑ v : V,
              if v ∈ Finset.univ \ vertSide (dOf f.1 f.2) then w v else 0 := Finset.sum_comm
        _ = ∑ f ∈ N₀.attach, ∑ v ∈ Finset.univ \ vertSide (dOf f.1 f.2), w v := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext v; simp
    have hlt_each : ∀ f ∈ N₀.attach,
        3 * (∑ v ∈ Finset.univ \ vertSide (dOf f.1 f.2), w v) < W := by
      intro f _
      have hpart : (∑ v ∈ Finset.univ \ vertSide (dOf f.1 f.2), w v) + sideWt (dOf f.1 f.2) = W :=
        Finset.sum_sdiff (Finset.subset_univ _)
      have hbig := hall f.1 f.2
      omega
    have hstrict : ∑ f ∈ N₀.attach, 3 * (∑ v ∈ Finset.univ \ vertSide (dOf f.1 f.2), w v) <
        ∑ _f ∈ N₀.attach, W :=
      Finset.sum_lt_sum_of_nonempty (by simpa using hN₀_ne) hlt_each
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_attach, smul_eq_mul] at hstrict
    have h3W : N₀.card * W ≤ 3 * W := Nat.mul_le_mul_right W hN₀_card
    omega
  obtain ⟨f_star, hf_star, hgood_f0⟩ := hex_good
  let d := dOf f_star hf_star
  have hd_nt : ¬ T.Adj d.fst d.snd := hdOf_nt f_star hf_star
  have hsink_le : sideWt d.symm ≤ sideWt d := by
    by_contra hlt; push Not at hlt
    exact hf₀_sink f_star ⟨d, hd_nt, hdOf_f0 f_star hf_star, hdOf_f f_star hf_star, Or.inl hlt⟩
  obtain ⟨hdisj, hpart, hno_edge⟩ := hsep d hd_nt
  have hsum_sides : sideWt d + sideWt d.symm ≤ W := by
    dsimp only [sideWt, W]
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hgood_symm : 3 * sideWt d.symm ≤ 2 * W := by omega
  let p := (hT.existsUnique_path d.fst d.snd).choose
  have hp : p.IsPath := (hT.existsUnique_path d.fst d.snd).choose_spec.1
  refine ⟨d.fst, d.snd, p, hp, fun C ↦ ?_⟩
  obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.exists_rep
  have hstay_side : ∀ {a b : {z : V // z ∉ p.support}},
      (H.induce {z : V | z ∉ p.support}).Reachable a b →
      (a.1 ∈ vertSide d → b.1 ∈ vertSide d) ∧ (a.1 ∈ vertSide d.symm → b.1 ∈ vertSide d.symm) := by
    intro a b hr
    obtain ⟨q⟩ := hr
    induction q with
    | nil => exact ⟨id, id⟩
    | @cons x y z hxy q' ih =>
      have hadj : H.Adj x.1 y.1 := hxy
      constructor
      · intro hx
        rcases hpart y.1 y.2 with hy | hy
        · exact ih.1 hy
        · exact (hno_edge x.1 hx y.1 hy hadj).elim
      · intro hx
        rcases hpart y.1 y.2 with hy | hy
        · exact (hno_edge y.1 hy x.1 hx hadj.symm).elim
        · exact ih.2 hy
  rcases hpart v₀ hv₀ with hv₀_in | hv₀_out
  · have hsub : (Subtype.val : {z : V // z ∉ p.support} → V) '' C.supp ⊆ (vertSide d : Set V) := by
      rintro v ⟨⟨v', hv'⟩, hmem, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
      exact (hstay_side (SimpleGraph.ConnectedComponent.eq.mp (hv₀C.trans hmem.symm))).1 hv₀_in
    have hle := (setWeight_mono w hsub).trans (le_of_eq (setWeight_eq_sum_finset w (vertSide d)))
    dsimp only [sideWt, W, d] at hgood_f0 hle ⊢
    omega
  · have hsub : (Subtype.val : {z : V // z ∉ p.support} → V) '' C.supp ⊆
        (vertSide d.symm : Set V) := by
      rintro v ⟨⟨v', hv'⟩, hmem, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
      exact (hstay_side (SimpleGraph.ConnectedComponent.eq.mp (hv₀C.trans hmem.symm))).2 hv₀_out
    have hle := (setWeight_mono w hsub).trans
      (le_of_eq (setWeight_eq_sum_finset w (vertSide d.symm)))
    dsimp only [sideWt, W, d] at hgood_symm hle ⊢
    omega

end DualCotreeSeparator

/-- **Weighted Fundamental-Cycle Planar Separator Theorem (Lipton–Tarjan 1979)**:
Given any finite connected Wagner-planar simple graph `G`, a spanning tree `T ≤ G`, and
nonnegative integer vertex weights `w : V → ℕ`, there exist vertices `x, y : V` and a simple path
`p : T.Walk x y` in `T` such that every connected component `C` of `G \ p.support` has total
weight at most `(2/3) · ∑ v, w v`. -/
theorem exists_tree_path_separator {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hP : G.IsWagnerPlanar) (hTle : T ≤ G) (hT : T.IsTree) (w : V → ℕ) :
    ∃ (x y : V) (p : T.Walk x y), p.IsPath ∧
      ∀ C : (G.induce {z : V | z ∉ p.support}).ConnectedComponent,
        3 * setWeight w ((Subtype.val : {z : V // z ∉ p.support} → V) '' C.supp) ≤
          2 * ∑ v : V, w v := by
  classical
  suffices h : ∀ (m : ℕ) {W : Type _} [Fintype W] {G' T' : SimpleGraph W},
      Fintype.card W ≤ m → G'.IsWagnerPlanar → T' ≤ G' → T'.IsTree → ∀ w' : W → ℕ,
      ∃ (x y : W) (p : T'.Walk x y), p.IsPath ∧
        ∀ C : (G'.induce {z : W | z ∉ p.support}).ConnectedComponent,
          3 * setWeight w' ((Subtype.val : {z : W // z ∉ p.support} → W) '' C.supp) ≤
            2 * ∑ v : W, w' v from
    h (Fintype.card V) le_rfl hP hTle hT w
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ G' T' hcard hPW hTle' hT' w'
    -- Base case: `|W| ≤ 3`. Every tree on `≤ 3` vertices has a simple path covering all of `W`.
    by_cases hle3 : Fintype.card W ≤ 3
    · have hex_full : ∃ (x y : W) (p : T'.Walk x y), p.IsPath ∧ ∀ v : W, v ∈ p.support := by
        obtain ⟨v₀⟩ := hT'.connected.nonempty
        by_cases hc1 : Fintype.card W = 1
        · refine ⟨v₀, v₀, .nil, SimpleGraph.Walk.IsPath.nil, fun v ↦ ?_⟩
          have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          simp [Subsingleton.elim v v₀]
        · by_cases hc2 : Fintype.card W = 2
          · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card W)
            obtain ⟨p, hp, _⟩ := hT'.existsUnique_path a b
            refine ⟨a, b, p, hp, fun v ↦ ?_⟩
            have hcard_ab : ({a, b} : Finset W).card = 2 := Finset.card_pair hab
            have huniv_eq : ({a, b} : Finset W) = Finset.univ :=
              Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                (by rw [Finset.card_univ]; omega)
            have hv : v ∈ ({a, b} : Finset W) := huniv_eq ▸ Finset.mem_univ v
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact p.start_mem_support
            · exact p.end_mem_support
          · have hc3 : Fintype.card W = 3 := by
              have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩
              omega
            have hsum_deg : ∑ v : W, T'.degree v = 4 := by
              have h1 := T'.sum_degrees_eq_twice_card_edges
              have h2 := hT'.card_edgeFinset
              omega
            have hex_b : ∃ b : W, 2 ≤ T'.degree b := by
              by_contra hall
              push Not at hall
              have hle : ∑ v : W, T'.degree v ≤ 3 := by
                calc ∑ v : W, T'.degree v ≤ ∑ _v : W, 1 :=
                      Finset.sum_le_sum fun v _ ↦ by have := hall v; omega
                  _ = Fintype.card W := by simp
                  _ = 3 := hc3
              omega
            obtain ⟨b, hb⟩ := hex_b
            have hnf : 2 ≤ (T'.neighborFinset b).card := by
              rwa [SimpleGraph.card_neighborFinset_eq_degree]
            obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp
              (by omega : 1 < (T'.neighborFinset b).card)
            have hab : T'.Adj a b := ((SimpleGraph.mem_neighborFinset T' b a).mp ha).symm
            have hbc : T'.Adj b c := (SimpleGraph.mem_neighborFinset T' b c).mp hc
            let p : T'.Walk a c := .cons hab (.cons hbc .nil)
            have hp : p.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨hab.ne, hac⟩, hbc.ne⟩
            refine ⟨a, c, p, hp, fun v ↦ ?_⟩
            have h3 : ({a, b, c} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
              simp [hab.ne, hac]
            have huniv_eq : ({a, b, c} : Finset W) = Finset.univ :=
              Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                (by rw [Finset.card_univ]; omega)
            have hv : v ∈ ({a, b, c} : Finset W) := huniv_eq ▸ Finset.mem_univ v
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> simp [p]
      obtain ⟨x, y, p, hp, hfull⟩ := hex_full
      refine ⟨x, y, p, hp, fun C ↦ ?_⟩
      obtain ⟨⟨v, hv⟩, _⟩ := C.exists_rep
      exact (hv (hfull v)).elim
    · push Not at hle3
      have hcard4 : 4 ≤ Fintype.card W := hle3
      have : Nonempty W := hT'.connected.nonempty
      have hG'_conn : G'.Connected :=
        ⟨fun u v ↦ (hT'.connected.preconnected u v).mono hTle'⟩
      by_cases h2 : G'.IsVertexConnected 2
      · obtain ⟨H, M, hGH, h2H, htri⟩ := exists_planarMap_triangulation h2 hPW
        obtain ⟨x, y, p, hp, hsepH⟩ :=
          exists_tree_path_separator_triangulation h2H M htri hcard4 (hTle'.trans hGH) hT' w'
        refine ⟨x, y, p, hp, fun C ↦ ?_⟩
        obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.exists_rep
        let CH := (H.induce {z : W | z ∉ p.support}).connectedComponentMk ⟨v₀, hv₀⟩
        have hsub : (Subtype.val : {z : W // z ∉ p.support} → W) '' C.supp ⊆
            (Subtype.val : {z : W // z ∉ p.support} → W) '' CH.supp := by
          rintro v ⟨⟨v', hv'⟩, hmem, rfl⟩
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
          have hreachG : (G'.induce {z : W | z ∉ p.support}).Reachable ⟨v', hv'⟩ ⟨v₀, hv₀⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp (hmem.trans hv₀C.symm)
          have hreachH : (H.induce {z : W | z ∉ p.support}).Reachable ⟨v', hv'⟩ ⟨v₀, hv₀⟩ :=
            hreachG.mono fun _ _ h ↦ hGH h
          exact ⟨⟨v', hv'⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff CH _).mpr
            (SimpleGraph.ConnectedComponent.eq.mpr hreachH), rfl⟩
        have hle := setWeight_mono w' hsub
        have hboundH := hsepH CH
        omega
      · -- Cut-vertex reduction.
        rw [SimpleGraph.isVertexConnected_two_iff] at h2
        have h3card : 3 ≤ ENat.card W := by
          rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 3 ≤ Fintype.card W)
        have hex_cut : ∃ z : W, G'.IsCutVertex z := by
          by_contra hno; push Not at hno
          exact h2 ⟨h3card, hG'_conn, hno⟩
        obtain ⟨z, hz_cut⟩ := hex_cut
        let Gz := G'.induce ({z}ᶜ : Set W)
        let Wtot := ∑ v : W, w' v
        by_cases hgood_z : ∀ C : Gz.ConnectedComponent,
            3 * setWeight w' ((Subtype.val : ↥({z}ᶜ : Set W) → W) '' C.supp) ≤ 2 * Wtot
        · refine ⟨z, z, .nil, SimpleGraph.Walk.IsPath.nil, fun C ↦ ?_⟩
          let iso :
              G'.induce {x : W | x ∉ (SimpleGraph.Walk.nil (G := T') (u := z)).support} ≃g Gz :=
            { toEquiv := Equiv.subtypeEquivRight fun x ↦ by simp
              map_rel_iff' := Iff.rfl }
          obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.exists_rep
          let Cz := Gz.connectedComponentMk (iso ⟨v₀, hv₀⟩)
          have hsub : (Subtype.val : _ → W) '' C.supp ⊆
              (Subtype.val : ↥({z}ᶜ : Set W) → W) '' Cz.supp := by
            rintro v ⟨⟨v', hv'⟩, hmem, rfl⟩
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
            have hr := (SimpleGraph.ConnectedComponent.eq.mp (hmem.trans hv₀C.symm)).map iso.toHom
            exact ⟨iso ⟨v', hv'⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff Cz _).mpr
              (SimpleGraph.ConnectedComponent.eq.mpr hr), rfl⟩
          have hle := setWeight_mono w' hsub
          have hb := hgood_z Cz
          omega
        · push Not at hgood_z
          obtain ⟨C₁, hC₁_big⟩ := hgood_z
          have hex_out : ∃ w_out : W, ∃ hw_out : w_out ∈ ({z}ᶜ : Set W),
              Gz.connectedComponentMk ⟨w_out, hw_out⟩ ≠ C₁ := by
            rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hz_cut
            obtain ⟨a, b, haz, hbz, _, hall⟩ := hz_cut
            have haz' : a ∈ ({z}ᶜ : Set W) := haz
            have hbz' : b ∈ ({z}ᶜ : Set W) := hbz
            have hnot_ab :
                Gz.connectedComponentMk ⟨a, haz'⟩ ≠ Gz.connectedComponentMk ⟨b, hbz'⟩ := by
              intro heq
              obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
              have hz_in :
                  z ∈ (q.map (SimpleGraph.Embedding.induce ({z}ᶜ : Set W)).toHom).support :=
                hall (q.map (SimpleGraph.Embedding.induce ({z}ᶜ : Set W)).toHom)
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hz_in
              obtain ⟨x, _, hxz⟩ := hz_in
              exact x.2 hxz
            by_cases ha1 : Gz.connectedComponentMk ⟨a, haz'⟩ = C₁
            · exact ⟨b, hbz', fun hb1 ↦ hnot_ab (ha1.trans hb1.symm)⟩
            · exact ⟨a, haz', ha1⟩
          obtain ⟨w_out, hw_out, hw_out_ne⟩ := hex_out
          let V₁ : Set W := insert z ((Subtype.val : ↥({z}ᶜ : Set W) → W) '' C₁.supp)
          have hw_out_not : w_out ∉ V₁ := by
            rintro (h | ⟨⟨x, hx⟩, hxC, rfl⟩)
            · exact hw_out h
            · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxC
              exact hw_out_ne hxC
          have hcard_lt : Fintype.card V₁ < Fintype.card W := by
            have hss : V₁.toFinset ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
              have : w_out ∈ V₁.toFinset := heq ▸ Finset.mem_univ w_out
              exact hw_out_not (Set.mem_toFinset.mp this)
            calc Fintype.card V₁ = V₁.toFinset.card := (Set.toFinset_card V₁).symm
              _ < (Finset.univ : Finset W).card := Finset.card_lt_card hss
              _ = Fintype.card W := rfl
          have hno_cross : ∀ u v : W, u ∈ V₁ → u ≠ z → v ∉ V₁ → ¬ G'.Adj u v := by
            intro u v hu huz hv huv
            have hvz : v ≠ z := fun h ↦ hv (Or.inl h)
            rcases hu with rfl | ⟨⟨u', hu'⟩, huC, rfl⟩
            · exact huz rfl
            · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC
              have hadj_z : Gz.Adj ⟨u', hu'⟩ ⟨v, hvz⟩ := huv
              have hvC : Gz.connectedComponentMk ⟨v, hvz⟩ = C₁ :=
                (SimpleGraph.ConnectedComponent.eq.mpr hadj_z.reachable.symm).trans huC
              exact hv (Or.inr ⟨⟨v, hvz⟩,
                (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mpr hvC, rfl⟩)
          let G₁ : SimpleGraph V₁ := G'.induce V₁
          let T₁ : SimpleGraph V₁ := T'.induce V₁
          have hT₁_le : T₁ ≤ G₁ := fun _ _ h ↦ hTle' h
          have hT₁_tree : T₁.IsTree := by
            refine ⟨?_, ?_⟩
            · have : Nonempty V₁ := ⟨⟨z, Or.inl rfl⟩⟩
              refine ⟨fun a b ↦ ?_⟩
              obtain ⟨q, hq_path, _⟩ := hT'.existsUnique_path a.1 b.1
              have hq_stay : ∀ x ∈ q.support, x ∈ V₁ := by
                intro x hx
                by_contra hx_out
                have hcross : ∀ {r s : W} (w : T'.Walk r s), r ∈ V₁ → s ∉ V₁ → z ∈ w.support := by
                  intro r s w
                  induction w with
                  | nil => intro hr hs; exact (hs hr).elim
                  | @cons r₁ r₂ r₃ h12 w' ihw =>
                    intro hr₁ hr₃
                    by_cases hr1z : r₁ = z
                    · subst hr1z; exact SimpleGraph.Walk.start_mem_support _
                    · have hr2 : r₂ ∈ V₁ := by
                        by_contra hr2_out
                        exact hno_cross r₁ r₂ hr₁ hr1z hr2_out (hTle' h12)
                      exact List.mem_cons_of_mem _ (ihw hr2 hr₃)
                have hz_pref : z ∈ (q.takeUntil x hx).support :=
                  hcross (q.takeUntil x hx) a.2 hx_out
                have hz_suff : z ∈ (q.dropUntil x hx).support := by
                  have hrev := hcross (q.dropUntil x hx).reverse b.2 hx_out
                  rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
                have htake := q.take_spec hx
                have hnd : q.support.Nodup := hq_path.support_nodup
                rw [← htake, SimpleGraph.Walk.support_append] at hnd
                have hxz : x ≠ z := fun h ↦ hx_out (Or.inl h)
                have hz_tail : z ∈ (q.dropUntil x hx).support.tail := by
                  cases hs : (q.dropUntil x hx).support with
                  | nil => simp [hs] at hz_suff
                  | cons hd tl =>
                    have hhd : hd = x := by
                      have h := SimpleGraph.Walk.head_support (q.dropUntil x hx)
                      simp only [hs, List.head_cons] at h
                      exact h
                    rw [hs] at hz_suff
                    rcases List.mem_cons.mp hz_suff with rfl | htl
                    · exact (hxz hhd.symm).elim
                    · exact htl
                rw [List.nodup_append] at hnd
                exact hnd.2.2 z hz_pref z hz_tail rfl
              exact ⟨q.induce V₁ hq_stay⟩
            · intro a c hc
              let emb := SimpleGraph.Embedding.induce (G := T') V₁
              exact hT'.isAcyclic _ (SimpleGraph.Walk.IsCycle.map (f := emb.toHom) emb.injective hc)
          have hP₁ : G₁.IsWagnerPlanar :=
            hPW.of_isMinor (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective
              fun _ _ h ↦ h)
          let outWt : ℕ := setWeight w' V₁ᶜ
          let w₁ : V₁ → ℕ := fun u ↦ if u.1 = z then w' z + outWt else w' u.1
          have hsetWeight_V1 : ∀ S : Set V₁,
              setWeight w' (Subtype.val '' S) = setWeight (fun u : V₁ ↦ w' u.1) S := by
            intro S
            unfold setWeight
            have h1 : (∑ v : W, if v ∈ Subtype.val '' S then w' v else 0) =
                (Finset.univ.filter fun v : W ↦ v ∈ Subtype.val '' S).sum w' :=
              (Finset.sum_filter _ _).symm
            have h2' : (∑ u : V₁, if u ∈ S then w' u.1 else 0) =
                (Finset.univ.filter fun u : V₁ ↦ u ∈ S).sum (fun u ↦ w' u.1) :=
              (Finset.sum_filter _ _).symm
            rw [h1, h2']
            symm
            refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_filter] at hu ⊢
              exact ⟨Finset.mem_univ _, ⟨u, hu.2, rfl⟩⟩
            · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
            · intro v hv
              rw [Finset.mem_filter] at hv
              rcases hv.2 with ⟨u, huS, rfl⟩
              exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, rfl⟩
            · intro _ _; rfl
          have hW₁_eq : ∑ u : V₁, w₁ u = Wtot := by
            have hadd : ∑ u : V₁, w₁ u = (∑ u : V₁, w' u.1) + outWt := by
              have h1 : ∑ u : V₁, w₁ u = ∑ u : V₁, (w' u.1 + if u.1 = z then outWt else 0) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases hu : u.1 = z <;> simp [w₁, hu]
              rw [h1, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single (⟨z, Or.inl rfl⟩ : V₁)]
              · simp
              · intro u _ hne
                have : u.1 ≠ z := fun h ↦ hne (Subtype.ext h)
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hV1 : ∑ u : V₁, w' u.1 = setWeight w' V₁ := by
              have := hsetWeight_V1 Set.univ
              rw [Set.image_univ, Subtype.range_coe] at this
              rw [this]
              unfold setWeight; simp
            rw [hadd, hV1]
            exact setWeight_add_compl w' V₁
          have hout_small : 3 * outWt ≤ 2 * Wtot := by
            have hsub_C1 : (Subtype.val : ↥({z}ᶜ : Set W) → W) '' C₁.supp ⊆ V₁ :=
              Set.subset_insert z _
            have hle := setWeight_mono w' hsub_C1
            have htot := setWeight_add_compl w' V₁
            dsimp only [outWt, Wtot] at htot ⊢
            omega
          obtain ⟨x₁, y₁, p₁, hp₁, hsep₁⟩ :=
            ih (Fintype.card V₁) (by omega) le_rfl hP₁ hT₁_le hT₁_tree w₁
          let p := p₁.map (SimpleGraph.Embedding.induce (G := T') V₁).toHom
          have hp : p.IsPath := hp₁.map (SimpleGraph.Embedding.induce (G := T') V₁).injective
          have hmem_p : ∀ v : W, v ∈ p.support ↔ ∃ hv : v ∈ V₁, (⟨v, hv⟩ : V₁) ∈ p₁.support := by
            intro v
            simp only [p, SimpleGraph.Walk.support_map, List.mem_map]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
            · rintro ⟨hv, hu⟩; exact ⟨⟨v, hv⟩, hu, rfl⟩
          refine ⟨_, _, p, hp, fun C ↦ ?_⟩
          let SC : Set W := (Subtype.val : {x : W // x ∉ p.support} → W) '' C.supp
          by_cases hCz : z ∈ SC
          · rcases hCz with ⟨⟨z', hz_not⟩, hzC, hz_eq⟩
            dsimp only at hz_eq
            subst z'
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hzC
            have hz1_not : (⟨z, Or.inl rfl⟩ : V₁) ∉ p₁.support := fun h ↦
              hz_not ((hmem_p z).mpr ⟨Or.inl rfl, h⟩)
            let C₁z := (G₁.induce {u : V₁ | u ∉ p₁.support}).connectedComponentMk
              ⟨⟨z, Or.inl rfl⟩, hz1_not⟩
            let S₁z : Set V₁ := (Subtype.val : {u : V₁ // u ∉ p₁.support} → V₁) '' C₁z.supp
            have hSC_sub : SC ⊆ (Subtype.val '' S₁z) ∪ V₁ᶜ := by
              intro v hv
              by_cases hv1 : v ∈ V₁
              · left
                rcases hv with ⟨⟨v', hv'⟩, hvC, rfl⟩
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
                obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp (hvC.trans hzC.symm)
                have hreach_z : ∀ {a b : {x : W // x ∉ p.support}}
                    (w : (G'.induce {x : W | x ∉ p.support}).Walk a b),
                    b = ⟨z, hz_not⟩ →
                    ∀ ha1 : a.1 ∈ V₁,
                      (G₁.induce {u : V₁ | u ∉ p₁.support}).Reachable
                        ⟨⟨a.1, ha1⟩, fun h ↦ a.2 ((hmem_p a.1).mpr ⟨ha1, h⟩)⟩
                        ⟨⟨z, Or.inl rfl⟩, hz1_not⟩ := by
                  intro a b w
                  induction w with
                  | nil =>
                    intro hb ha1
                    subst hb
                    exact .refl _
                  | @cons a₁ a₂ a₃ h12 w' ihw =>
                    intro hb ha1
                    by_cases ha1z : a₁.1 = z
                    · have : (⟨⟨a₁.1, ha1⟩, fun h ↦ a₁.2 ((hmem_p a₁.1).mpr ⟨ha1, h⟩)⟩ :
                          {u : V₁ // u ∉ p₁.support}) = ⟨⟨z, Or.inl rfl⟩, hz1_not⟩ :=
                        Subtype.ext (Subtype.ext ha1z)
                      rw [this]
                    · have ha2 : a₂.1 ∈ V₁ := by
                        by_contra ha2_out
                        exact hno_cross a₁.1 a₂.1 ha1 ha1z ha2_out h12
                      have hstep : (G₁.induce {u : V₁ | u ∉ p₁.support}).Adj
                          ⟨⟨a₁.1, ha1⟩, fun h ↦ a₁.2 ((hmem_p a₁.1).mpr ⟨ha1, h⟩)⟩
                          ⟨⟨a₂.1, ha2⟩, fun h ↦ a₂.2 ((hmem_p a₂.1).mpr ⟨ha2, h⟩)⟩ := h12
                      exact hstep.reachable.trans (ihw hb ha2)
                refine ⟨⟨v', hv1⟩,
                  ⟨⟨⟨v', hv1⟩, fun h ↦ hv' ((hmem_p v').mpr ⟨hv1, h⟩)⟩, ?_, rfl⟩, rfl⟩
                exact (SimpleGraph.ConnectedComponent.mem_supp_iff C₁z _).mpr
                  (SimpleGraph.ConnectedComponent.eq.mpr (hreach_z q rfl hv1))
              · exact Or.inr hv1
            have hz_in_S1z : (⟨z, Or.inl rfl⟩ : V₁) ∈ S₁z :=
              ⟨⟨⟨z, Or.inl rfl⟩, hz1_not⟩,
                (SimpleGraph.ConnectedComponent.mem_supp_iff C₁z _).mpr rfl, rfl⟩
            have hw1_S1z : setWeight w₁ S₁z = setWeight (fun u : V₁ ↦ w' u.1) S₁z + outWt := by
              have h1 : setWeight w₁ S₁z =
                  ∑ u : V₁, ((if u ∈ S₁z then w' u.1 else 0) +
                    if u = ⟨z, Or.inl rfl⟩ then outWt else 0) := by
                unfold setWeight
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases huz : u = ⟨z, Or.inl rfl⟩
                · subst huz; simp [w₁, hz_in_S1z]
                · have hne : u.1 ≠ z := fun h ↦ huz (Subtype.ext h)
                  by_cases huS : u ∈ S₁z <;> simp [w₁, huz, hne, huS]
              have h2 : (∑ u : V₁, if u ∈ S₁z then w' u.1 else 0) =
                  setWeight (fun u : V₁ ↦ w' u.1) S₁z := by
                unfold setWeight
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases huS : u ∈ S₁z <;> simp [huS]
              have h3 : (∑ u : V₁, if u = (⟨z, Or.inl rfl⟩ : V₁) then outWt else 0) = outWt := by
                rw [Finset.sum_eq_single (⟨z, Or.inl rfl⟩ : V₁)]
                · simp
                · intro u _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [h1, Finset.sum_add_distrib, h2, h3]
            have hle_SC : setWeight w' SC ≤ setWeight w₁ S₁z := by
              calc setWeight w' SC
                  ≤ setWeight w' ((Subtype.val '' S₁z) ∪ V₁ᶜ) := setWeight_mono w' hSC_sub
                _ ≤ setWeight w' (Subtype.val '' S₁z) + outWt := setWeight_union_le w' _ _
                _ = setWeight (fun u : V₁ ↦ w' u.1) S₁z + outWt := by rw [hsetWeight_V1]
                _ = setWeight w₁ S₁z := hw1_S1z.symm
            have hbound : 3 * setWeight w₁ S₁z ≤ 2 * Wtot := hW₁_eq ▸ hsep₁ C₁z
            exact le_trans (Nat.mul_le_mul_left 3 hle_SC) hbound
          · -- `z ∉ SC`: either `SC ⊆ V₁` or `SC ⊆ V₁ᶜ`.
            obtain ⟨⟨v₀, hv₀⟩, hv₀C⟩ := C.exists_rep
            have hstay_no_z : ∀ {a b : {x : W // x ∉ p.support}},
                (G'.induce {x : W | x ∉ p.support}).Reachable a b →
                (G'.induce {x : W | x ∉ p.support}).connectedComponentMk a = C →
                (a.1 ∈ V₁ ↔ b.1 ∈ V₁) := by
              intro a b hr haC
              obtain ⟨q⟩ := hr
              induction q with
              | nil => exact Iff.rfl
              | @cons a₁ a₂ a₃ h12 q' ihq =>
                have ha1z : a₁.1 ≠ z := fun h ↦ hCz ⟨a₁,
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C a₁).mpr haC, h⟩
                have ha2C : (G'.induce {x : W | x ∉ p.support}).connectedComponentMk a₂ = C :=
                  (SimpleGraph.ConnectedComponent.eq.mpr h12.reachable.symm).trans haC
                have ha2z : a₂.1 ≠ z := fun h ↦ hCz ⟨a₂,
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C a₂).mpr ha2C, h⟩
                have hiff12 : a₁.1 ∈ V₁ ↔ a₂.1 ∈ V₁ := by
                  constructor
                  · intro h1; by_contra h2'; exact hno_cross a₁.1 a₂.1 h1 ha1z h2' h12
                  · intro h2'; by_contra h1; exact hno_cross a₂.1 a₁.1 h2' ha2z h1 h12.symm
                exact hiff12.trans (ihq ha2C)
            by_cases hv₀_in : v₀ ∈ V₁
            · have hv₀1_not : (⟨v₀, hv₀_in⟩ : V₁) ∉ p₁.support := fun h ↦
                hv₀ ((hmem_p v₀).mpr ⟨hv₀_in, h⟩)
              let C₁' := (G₁.induce {u : V₁ | u ∉ p₁.support}).connectedComponentMk
                ⟨⟨v₀, hv₀_in⟩, hv₀1_not⟩
              let S₁' : Set V₁ := (Subtype.val : {u : V₁ // u ∉ p₁.support} → V₁) '' C₁'.supp
              have hSC_sub : SC ⊆ Subtype.val '' S₁' := by
                rintro v ⟨⟨v', hv'⟩, hvC, rfl⟩
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
                obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp (hv₀C.trans hvC.symm)
                have hq_in : ∀ x ∈ q.support, x.1 ∈ V₁ := fun x hx ↦
                  (hstay_no_z (q.takeUntil x hx).reachable hv₀C).mp hv₀_in
                have hv1 : v' ∈ V₁ := hq_in ⟨v', hv'⟩ q.end_mem_support
                have hlift : ∀ {a b : {x : W // x ∉ p.support}}
                    (w : (G'.induce {x : W | x ∉ p.support}).Walk a b),
                    (∀ x ∈ w.support, x.1 ∈ V₁) →
                    ∀ (ha : a.1 ∈ V₁) (hb : b.1 ∈ V₁),
                      (G₁.induce {u : V₁ | u ∉ p₁.support}).Reachable
                        ⟨⟨a.1, ha⟩, fun h ↦ a.2 ((hmem_p a.1).mpr ⟨ha, h⟩)⟩
                        ⟨⟨b.1, hb⟩, fun h ↦ b.2 ((hmem_p b.1).mpr ⟨hb, h⟩)⟩ := by
                  intro a b w
                  induction w with
                  | nil => intro _ _ _; exact .refl _
                  | @cons a₁ a₂ a₃ h12 w' ihw =>
                    intro hsup ha₁ ha₃
                    have ha₂ : a₂.1 ∈ V₁ := hsup a₂ (List.mem_cons_of_mem _ w'.start_mem_support)
                    have hstep : (G₁.induce {u : V₁ | u ∉ p₁.support}).Adj
                        ⟨⟨a₁.1, ha₁⟩, fun h ↦ a₁.2 ((hmem_p a₁.1).mpr ⟨ha₁, h⟩)⟩
                        ⟨⟨a₂.1, ha₂⟩, fun h ↦ a₂.2 ((hmem_p a₂.1).mpr ⟨ha₂, h⟩)⟩ := h12
                    exact hstep.reachable.trans
                      (ihw (fun x hx ↦ hsup x (List.mem_cons_of_mem _ hx)) ha₂ ha₃)
                have hr1 := hlift q hq_in hv₀_in hv1
                refine ⟨⟨v', hv1⟩,
                  ⟨⟨⟨v', hv1⟩, fun h ↦ hv' ((hmem_p v').mpr ⟨hv1, h⟩)⟩, ?_, rfl⟩, rfl⟩
                exact (SimpleGraph.ConnectedComponent.mem_supp_iff C₁' _).mpr
                  (SimpleGraph.ConnectedComponent.eq.mpr hr1.symm)
              have hle_SC : setWeight w' SC ≤ setWeight w₁ S₁' := by
                calc setWeight w' SC
                    ≤ setWeight w' (Subtype.val '' S₁') := setWeight_mono w' hSC_sub
                  _ = setWeight (fun u : V₁ ↦ w' u.1) S₁' := hsetWeight_V1 S₁'
                  _ ≤ setWeight w₁ S₁' := by
                      unfold setWeight
                      refine Finset.sum_le_sum fun u _ ↦ ?_
                      by_cases hu : u ∈ S₁'
                      · simp only [hu, ↓reduceIte, w₁]
                        split_ifs with hz_eq
                        · rw [hz_eq]; omega
                        · omega
                      · simp [hu]
              have hbound : 3 * setWeight w₁ S₁' ≤ 2 * Wtot := hW₁_eq ▸ hsep₁ C₁'
              exact le_trans (Nat.mul_le_mul_left 3 hle_SC) hbound
            · have hSC_sub : SC ⊆ V₁ᶜ := by
                rintro v ⟨⟨v', hv'⟩, hvC, rfl⟩ hv1
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
                exact hv₀_in ((hstay_no_z (SimpleGraph.ConnectedComponent.eq.mp
                  (hv₀C.trans hvC.symm)) hv₀C).mpr hv1)
              exact le_trans (Nat.mul_le_mul_left 3 (setWeight_mono w' hSC_sub)) hout_small

end Papers.arxiv_2604_04186
