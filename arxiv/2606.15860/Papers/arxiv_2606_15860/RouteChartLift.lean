module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Mizuno, "New lower bounds for the
   degree/diameter problem via interaction with a browser-accessible LLM", arXiv:2606.15860
   (v1), https://arxiv.org/abs/2606.15860v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2606_15860.Defs

import all Papers.arxiv_2606_15860.Defs
import PaperLib.Combinatorics.GraphFactor.Petersen
import PaperLib.Combinatorics.SimpleGraph.Eulerian

/-!
# Route-Chart Lift Principle and Petersen Labelings (`arXiv:2606.15860v1`)

This module formalizes Section 2.3 and Appendix A (`\S A.3`–`\S A.4`) of Ryosuke Mizuno, *New
lower bounds for the degree/diameter problem via interaction with a browser-accessible LLM*
(`arXiv:2606.15860v1`), under standard Lean axioms:

- **Reduced words and Petersen inverse-consistent labelings** (`\S A.3`): every nonbacktracking
  walk in an inverse-consistently labeled simple graph induces a reduced word
  (`isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk`), and every finite `2r`-regular simple
  graph admits an inverse-consistent labeling over any symmetric alphabet of cardinality `2r` via
  Petersen's `2`-factor theorem and Veblen's cycle decomposition
  (`nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul`,
  `nonempty_inverseConsistentLabeling_fourSymbolAlphabet`).
- **Orientation independence and ring transport** (`\S A.4`): equivalence between multigraph and
  simple-graph lift adjacency (`routeChartLiftMultigraph_adj_iff`) and invariance of route-chart
  universality under ring isomorphisms (`RouteChart.IsUniversal.mapRingEquiv`).
- **Properties of universal route-chart lifts**: nonvanishing control vectors
  `RouteChart.IsUniversal.b_ne_zero`, multigraph simplicity `routeChartLiftMultigraph_simple`,
  `ρq`-regularity `routeChartLift_isRegularOfDegree`, inductive affine fiber trajectories
  `wordTrajectory_eq` and `exists_walk_routeChartLift_of_walk`, connectivity and diameter bound
  `routeChartLift_connected`, `routeChartLift_ediam_le`, and `routeChartLift_diam_le`, and vertex
  count `card_routeChartLift_verts`.
- **Permutation-voltage formulation and route-chart lift principle** (`\S A.4` Remark and
  `\label{prop:lift}`): affine fiber permutations `chartStepPerm` satisfying
  `(chartStepPerm chart t lam).symm = chartStepPerm chart (α.inv t) (-lam)`, and the main
  route-chart lift principle `routeChartLift_principle`.

## Main declarations

- `Papers.arxiv_2606_15860.isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk`
- `Papers.arxiv_2606_15860.nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul`
- `Papers.arxiv_2606_15860.nonempty_inverseConsistentLabeling_fourSymbolAlphabet`
- `Papers.arxiv_2606_15860.RouteChart.IsUniversal.mapRingEquiv`
- `Papers.arxiv_2606_15860.routeChartLiftMultigraph_adj_iff`
- `Papers.arxiv_2606_15860.routeChartLiftMultigraph_simple`
- `Papers.arxiv_2606_15860.routeChartLift_isRegularOfDegree`
- `Papers.arxiv_2606_15860.wordTrajectory_eq`
- `Papers.arxiv_2606_15860.routeChartLift_connected`
- `Papers.arxiv_2606_15860.routeChartLift_diam_le`
- `Papers.arxiv_2606_15860.chartStepPerm`
- `Papers.arxiv_2606_15860.routeChartLift_principle`

## Source correspondence

- `paper.tex:1282-1290`: `isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk`.
- `paper.tex:1291-1298`: `nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul`,
  `nonempty_inverseConsistentLabeling_fourSymbolAlphabet`.
- `paper.tex:1362-1384`: `routeChartLift_adj_of_adj_iff`, `routeChartLiftMultigraph_adj_iff`.
- `paper.tex:1386-1448`: `RouteChart.IsUniversal.b_ne_zero`,
  `routeChartLiftMultigraph_simple`, `routeChartLiftNeighborEquiv`,
  `routeChartLift_isRegularOfDegree`, `wordTrajectory_eq`, `exists_walk_routeChartLift_of_walk`,
  `routeChartLift_connected`, `routeChartLift_ediam_le`, `routeChartLift_diam_le`,
  `card_routeChartLift_verts`.
- `paper.tex:1450-1465` (Remark): `chartStepPerm`, `chartStepPerm_symm`,
  `routeChartLift_adj_iff_chartStepPerm`.
- `paper.tex:410-423`: `routeChartLift_principle`,
  `exists_routeChartLift_of_isRegularOfDegree_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15860

open scoped Graph Matrix

/-! ### 1. Reduced Walk Words and Petersen Inverse-Consistent Labelings (`\S A.3`) -/

section PetersenLabeling

/-- Along any nonbacktracking walk `p` in a simple graph `C` equipped with an inverse-consistent
labeling `ℓ`, the sequence of traversed dart labels `walkWord ℓ p` is a reduced word. -/
theorem isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    (ℓ : InverseConsistentLabeling C α) {u v : V} {p : C.Walk u v}
    (hnb : IsNonbacktrackingSimpleWalk p) :
    IsReducedWord α (walkWord ℓ p) := by
  induction p with
  | nil =>
    rw [isReducedWord_iff]
    intro i
    exact i.elim0
  | @cons u w v h₁ q ih =>
    cases q with
    | nil =>
      rw [isReducedWord_iff]
      intro i hi
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hi
      omega
    | @cons w x v h₂ r =>
      obtain ⟨hne, hnb'⟩ := (isNonbacktrackingSimpleWalk_cons_cons h₁ h₂ r).mp hnb
      have ih' := ih hnb'
      rw [isReducedWord_iff] at ih' ⊢
      rintro ⟨_ | j, hj⟩ hi
      · simp only [walkWord_apply, SimpleGraph.Walk.darts_cons, List.getElem_cons_zero,
          List.getElem_cons_succ]
        intro heq
        have hsymm : ℓ.label ⟨(w, u), h₁.symm⟩ = α.inv (ℓ.label ⟨(u, w), h₁⟩) :=
          ℓ.label_symm ⟨(u, w), h₁⟩
        have hinj := (ℓ.bijective_out w).1
        have hwx_eq : (⟨x, h₂⟩ : C.neighborSet w) = ⟨u, h₁.symm⟩ :=
          hinj (heq.trans hsymm.symm)
        have hxu : x = u := congrArg Subtype.val hwx_eq
        subst hxu
        exact hne Sym2.eq_swap
      · simp only [SimpleGraph.Walk.length_cons] at hj hi
        have hprev := ih' ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hi)
        simpa only [walkWord_apply, SimpleGraph.Walk.darts_cons, List.getElem_cons_succ]
          using hprev

private def orbitSetoid {S : Type*} (α : SymmetricAlphabet S) : Setoid S where
  r s t := s = t ∨ s = α.inv t
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by
      rintro s t (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (α.inv_inv t).symm
    trans := by
      rintro s t u (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (α.inv_inv u)
  }

private lemma exists_orbit_equiv {S : Type*} [Fintype S] (α : SymmetricAlphabet S) {r : ℕ}
    (hcard : Fintype.card S = 2 * r) :
    ∃ e : Fin r × Bool ≃ S, ∀ (i : Fin r) (b : Bool), e (i, !b) = α.inv (e (i, b)) := by
  classical
  let Q := Quotient (orbitSetoid α)
  let f : Q × Bool → S := fun p ↦ if p.2 then α.inv p.1.out else p.1.out
  have hmk : ∀ (q : Q) (b : Bool), Quotient.mk (orbitSetoid α) (f (q, b)) = q := by
    intro q b
    cases b
    · exact Quotient.out_eq q
    · exact (Quotient.sound (Or.inr rfl)).trans (Quotient.out_eq q)
  have hinj : Function.Injective f := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ hf
    have hq : q₁ = q₂ := by rw [← hmk q₁ b₁, ← hmk q₂ b₂, hf]
    subst hq
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (α.inv_ne q₁.out hf.symm)
    · exact False.elim (α.inv_ne q₁.out hf)
    · rfl
  have hsurj : Function.Surjective f := by
    intro s
    let q : Q := Quotient.mk (orbitSetoid α) s
    rcases Quotient.exact (Quotient.out_eq q) with hout | hout
    · exact ⟨(q, false), hout⟩
    · refine ⟨(q, true), ?_⟩
      change α.inv (Quotient.out q) = s
      rw [hout, α.inv_inv]
  let eQ : Q × Bool ≃ S := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hcardQ : Fintype.card Q = r := by
    have hprod : Fintype.card (Q × Bool) = Fintype.card S := Fintype.card_congr eQ
    rw [Fintype.card_prod, Fintype.card_bool, hcard] at hprod
    omega
  let eFin : Fin r ≃ Q := (Fintype.equivFinOfCardEq hcardQ).symm
  refine ⟨(eFin.prodCongr (Equiv.refl Bool)).trans eQ, fun i b ↦ ?_⟩
  cases b
  · rfl
  · exact (α.inv_inv _).symm

private lemma map_darts_edge_eq_edges {V : Type*} {F : SimpleGraph V} {a b : V}
    (p : F.Walk a b) :
    p.darts.map SimpleGraph.Dart.edge = p.edges := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [ih]

private lemma countP_darts_fst_add_ite {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    {a b : V} (p : F.Walk a b) (v : V) :
    p.darts.countP (fun d ↦ decide (d.fst = v)) + (if decide (b = v) then 1 else 0) =
      p.darts.countP (fun d ↦ decide (d.snd = v)) + (if decide (a = v) then 1 else 0) := by
  induction p with
  | nil => rfl
  | @cons a w b h q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.countP_cons]
    omega

private lemma countP_darts_fst_eq_snd {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    {u : V} (p : F.Walk u u) (v : V) :
    p.darts.countP (fun d ↦ decide (d.fst = v)) =
      p.darts.countP (fun d ↦ decide (d.snd = v)) := by
  have h := countP_darts_fst_add_ite p v
  omega

private lemma exists_two_factor_orientation {V : Type*} [Finite V] (F : SimpleGraph V)
    (hF : ∀ v : V, (F.neighborSet v).encard = 2) :
    ∃ dir : F.Dart → Bool,
      (∀ d : F.Dart, dir d.symm = !(dir d)) ∧
        ∀ (u : V) (b : Bool), ∃ w : F.neighborSet u, dir ⟨(u, w.1), w.2⟩ = b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, F.degree v = 2 := by
    intro v
    have henc := hF v
    rw [F.encard_neighborSet v] at henc
    exact Nat.cast_injective henc
  have heven : ∀ v : V, Even (F.degree v) := fun v ↦ ⟨1, by rw [hdeg v]⟩
  obtain ⟨k, u, c, hcyc, hdisj, hunion⟩ :=
    SimpleGraph.forall_even_degree_iff_hasCycleDecomposition.mp heven
  have hnodup : ∀ j : Fin k, (c j).darts.Nodup := by
    intro j
    have he : ((c j).darts.map SimpleGraph.Dart.edge).Nodup := by
      rw [map_darts_edge_eq_edges]
      exact (hcyc j).isTrail.edges_nodup
    exact he.of_map SimpleGraph.Dart.edge
  let isFwd : F.Dart → Prop := fun d ↦ ∃ j : Fin k, d ∈ (c j).darts
  have hnot_both : ∀ d : F.Dart, ¬ (isFwd d ∧ isFwd d.symm) := by
    rintro d ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
    have he₁ : d.edge ∈ (c j₁).edgeSet := by
      rw [SimpleGraph.Walk.mem_edgeSet, ← map_darts_edge_eq_edges]
      exact List.mem_map_of_mem hj₁
    have he₂ : d.edge ∈ (c j₂).edgeSet := by
      rw [← SimpleGraph.Dart.edge_symm, SimpleGraph.Walk.mem_edgeSet,
        ← map_darts_edge_eq_edges]
      exact List.mem_map_of_mem hj₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) he₁ he₂
    subst hj_eq
    have hinj := (List.nodup_map_iff_inj_on (hnodup j₁)).mp (by
      rw [map_darts_edge_eq_edges]
      exact (hcyc j₁).isTrail.edges_nodup)
    exact d.symm_ne (hinj d.symm hj₂ d hj₁ d.edge_symm)
  have hor_fwd : ∀ d : F.Dart, isFwd d ∨ isFwd d.symm := by
    intro d
    have hmem : d.edge ∈ ⋃ j, (c j).edgeSet := by
      rw [hunion]
      exact d.edge_mem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    rw [SimpleGraph.Walk.mem_edgeSet, ← map_darts_edge_eq_edges, List.mem_map] at hj
    obtain ⟨d', hd', hedge⟩ := hj
    rcases (SimpleGraph.dart_edge_eq_iff d' d).mp hedge with rfl | rfl
    · exact Or.inl ⟨j, hd'⟩
    · exact Or.inr ⟨j, hd'⟩
  let dir : F.Dart → Bool := fun d ↦ decide (isFwd d)
  have hdir_symm : ∀ d : F.Dart, dir d.symm = !(dir d) := by
    intro d
    by_cases h : isFwd d
    · have hns : ¬ isFwd d.symm := fun hs ↦ hnot_both d ⟨h, hs⟩
      simp [dir, h, hns]
    · have hs : isFwd d.symm := (hor_fwd d).resolve_left h
      simp [dir, h, hs]
  refine ⟨dir, hdir_symm, fun v b ↦ ?_⟩
  let A : Fin k → Finset F.Dart :=
    fun j ↦ ((c j).darts.filter (fun d ↦ decide (d.fst = v))).toFinset
  let B : Fin k → Finset F.Dart :=
    fun j ↦ ((c j).darts.filter (fun d ↦ decide (d.snd = v))).toFinset
  have hdisj_darts : ∀ ⦃j₁ j₂ : Fin k⦄, j₁ ≠ j₂ →
      Disjoint (c j₁).darts.toFinset (c j₂).darts.toFinset := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ ?_
    rw [List.mem_toFinset] at hd₁ hd₂
    exact Set.disjoint_left.mp (hdisj hne)
      (SimpleGraph.Walk.mem_edgeSet.mpr
        (by rw [← map_darts_edge_eq_edges]; exact List.mem_map_of_mem hd₁))
      (SimpleGraph.Walk.mem_edgeSet.mpr
        (by rw [← map_darts_edge_eq_edges]; exact List.mem_map_of_mem hd₂))
  have hsubA : ∀ j : Fin k, A j ⊆ (c j).darts.toFinset := by
    intro j d hd
    simp only [A, List.mem_toFinset, List.mem_filter] at hd ⊢
    exact hd.1
  have hsubB : ∀ j : Fin k, B j ⊆ (c j).darts.toFinset := by
    intro j d hd
    simp only [B, List.mem_toFinset, List.mem_filter] at hd ⊢
    exact hd.1
  have hpairA : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A :=
    fun j₁ _ j₂ _ hne ↦ (hdisj_darts hne).mono (hsubA j₁) (hsubA j₂)
  have hpairB : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) B :=
    fun j₁ _ j₂ _ hne ↦ (hdisj_darts hne).mono (hsubB j₁) (hsubB j₂)
  have hcardAB : ∀ j : Fin k, (A j).card = (B j).card := by
    intro j
    have hA : (A j).card = (c j).darts.countP (fun d ↦ decide (d.fst = v)) := by
      rw [List.toFinset_card_of_nodup ((hnodup j).filter _), List.countP_eq_length_filter]
    have hB : (B j).card = (c j).darts.countP (fun d ↦ decide (d.snd = v)) := by
      rw [List.toFinset_card_of_nodup ((hnodup j).filter _), List.countP_eq_length_filter]
    rw [hA, hB, countP_darts_fst_eq_snd]
  let outSet : Finset F.Dart := Finset.univ.filter (fun d : F.Dart ↦ d.fst = v)
  have hout_card : outSet.card = 2 := by
    rw [← hdeg v, ← F.card_neighborFinset_eq_degree v]
    symm
    refine Finset.card_bij (fun w hw ↦ ⟨(v, w), (F.mem_neighborFinset v w).mp hw⟩)
      (fun w hw ↦ by simp [outSet]) (fun w₁ _ w₂ _ h ↦ ?_) (fun d hd ↦ ?_)
    · exact congrArg (fun d : F.Dart ↦ d.snd) h
    · simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases d with ⟨⟨x, y⟩, hadj⟩
      dsimp only at hd
      subst hd
      exact ⟨y, (F.mem_neighborFinset x y).mpr hadj, rfl⟩
  have hbiA : Finset.univ.biUnion A = outSet.filter (fun d ↦ dir d = true) := by
    ext d
    simp only [A, outSet, dir, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq, isFwd]
    tauto
  have hbiB_card : (Finset.univ.biUnion B).card =
      (outSet.filter (fun d ↦ dir d = false)).card := by
    refine Finset.card_bij (fun d _ ↦ d.symm) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_)
      (fun d hd ↦ ?_)
    · simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq] at hd
      obtain ⟨j, hdj, hsnd⟩ := hd
      simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.Dart.fst_symm,
        hdir_symm, Bool.not_eq_false', dir, decide_eq_true_eq]
      exact ⟨hsnd, j, hdj⟩
    · exact SimpleGraph.Dart.symm_involutive.injective h
    · simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      obtain ⟨hfst, hfalse⟩ := hd
      have hsymm_true : dir d.symm = true := by rw [hdir_symm, hfalse]; rfl
      simp only [dir, decide_eq_true_eq, isFwd] at hsymm_true
      obtain ⟨j, hj⟩ := hsymm_true
      refine ⟨d.symm, ?_, d.symm_symm⟩
      simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨j, hj, hfst⟩
  have heq_cards : (outSet.filter (fun d ↦ dir d = true)).card =
      (outSet.filter (fun d ↦ dir d = false)).card := by
    rw [← hbiA, ← hbiB_card, Finset.card_biUnion hpairA, Finset.card_biUnion hpairB]
    exact Finset.sum_congr rfl fun j _ ↦ hcardAB j
  have hsum_cards : (outSet.filter (fun d ↦ dir d = true)).card +
      (outSet.filter (fun d ↦ dir d = false)).card = 2 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := outSet)
      (p := fun d : F.Dart ↦ dir d = true)
    simpa only [Bool.not_eq_true, hout_card] using hpart
  have hpos : 0 < (outSet.filter (fun d ↦ dir d = b)).card := by
    cases b <;> omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  rcases d with ⟨⟨x, y⟩, hadj⟩
  dsimp only at hd
  rcases hd with ⟨rfl, hdb⟩
  exact ⟨⟨y, hadj⟩, hdb⟩

/-- Every finite `2r`-regular simple graph admits an inverse-consistent dart labeling over any
finite symmetric alphabet of cardinality `2r`, constructed by decomposing the graph into `r`
spanning `2`-factors via Petersen's `2`-factor theorem and orienting each cycle factor via
Veblen's theorem. -/
theorem nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul
    {V S : Type*} [Fintype V] {C : SimpleGraph V} [DecidableRel C.Adj]
    {α : SymmetricAlphabet S} [Fintype S] {r : ℕ}
    (hreg : C.IsRegularOfDegree (2 * r)) (hcard : Fintype.card S = 2 * r) :
    Nonempty (InverseConsistentLabeling C α) := by
  classical
  obtain ⟨e, he_inv⟩ := exists_orbit_equiv α hcard
  obtain ⟨F, hfac, hdisj, hsup⟩ :=
    SimpleGraph.isKFactorable_iff.mp (SimpleGraph.isKFactorable_two_of_isRegularOfDegree hreg)
  have hex_orient : ∀ i : Fin r, ∃ dir : (F i).Dart → Bool,
      (∀ d : (F i).Dart, dir d.symm = !(dir d)) ∧
        ∀ (u : V) (b : Bool), ∃ w : (F i).neighborSet u, dir ⟨(u, w.1), w.2⟩ = b :=
    fun i ↦ exists_two_factor_orientation (F i) (hfac i).2
  choose dir hdir_symm hdir_surj using hex_orient
  have hex_idx : ∀ d : C.Dart, ∃ i : Fin r, (F i).Adj d.fst d.snd := by
    intro d
    have hadj : (⨆ i, F i).Adj d.fst d.snd := by rw [hsup]; exact d.adj
    rwa [SimpleGraph.iSup_adj] at hadj
  have huniq_idx : ∀ {u v : V} {i j : Fin r}, (F i).Adj u v → (F j).Adj u v → i = j := by
    intro u v i j hi hj
    by_contra hne
    have hbot : (F i ⊓ F j) = ⊥ := disjoint_iff.mp (hdisj hne)
    have hadj_inf : (F i ⊓ F j).Adj u v := ⟨hi, hj⟩
    rw [hbot] at hadj_inf
    exact hadj_inf
  have hcongr_symm : ∀ (p : V × V) (i j : Fin r) (h₁ : (F i).Adj p.swap.1 p.swap.2)
      (h₂ : (F j).Adj p.1 p.2), i = j →
        e (i, dir i ⟨p.swap, h₁⟩) = α.inv (e (j, dir j ⟨p, h₂⟩)) := by
    rintro p i _ h₁ h₂ rfl
    have hd : (⟨p.swap, h₁⟩ : (F i).Dart) = (⟨p, h₂⟩ : (F i).Dart).symm := rfl
    rw [hd, hdir_symm i ⟨p, h₂⟩, he_inv]
  have hcongr_eq : ∀ (p : V × V) (i j : Fin r) (h₁ : (F i).Adj p.1 p.2)
      (h₂ : (F j).Adj p.1 p.2), i = j →
        e (i, dir i ⟨p, h₁⟩) = e (j, dir j ⟨p, h₂⟩) := by
    rintro p i _ h₁ h₂ rfl
    rfl
  let idxOf : C.Dart → Fin r := fun d ↦ Classical.choose (hex_idx d)
  have hidxOf_adj : ∀ d : C.Dart, (F (idxOf d)).Adj d.fst d.snd :=
    fun d ↦ Classical.choose_spec (hex_idx d)
  let lbl : C.Dart → S := fun d ↦
    e (idxOf d, dir (idxOf d) ⟨d.toProd, hidxOf_adj d⟩)
  refine ⟨{
    label := lbl
    label_symm := fun d ↦
      hcongr_symm d.toProd (idxOf d.symm) (idxOf d) (hidxOf_adj d.symm) (hidxOf_adj d)
        (huniq_idx (hidxOf_adj d.symm) (hidxOf_adj d).symm)
    bijective_out := fun u ↦ by
      have hcard_eq : Fintype.card (C.neighborSet u) = Fintype.card S := by
        rw [C.card_neighborSet_eq_degree, hreg u, hcard]
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun s ↦ ?_, hcard_eq⟩
      obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective s
      obtain ⟨w, hw⟩ := hdir_surj i u b
      let d : C.Dart := ⟨(u, w.1), (hfac i).1 w.2⟩
      refine ⟨⟨w.1, (hfac i).1 w.2⟩, ?_⟩
      dsimp only [lbl]
      rw [hcongr_eq (u, w.1) (idxOf d) i (hidxOf_adj d) w.2 (huniq_idx (hidxOf_adj d) w.2), hw]
  }⟩

/-- Every finite `4`-regular simple graph admits an inverse-consistent dart labeling over the
four-symbol symmetric alphabet `fourSymbolAlphabet`. -/
theorem nonempty_inverseConsistentLabeling_fourSymbolAlphabet
    {V : Type*} [Fintype V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (hreg : C.IsRegularOfDegree 4) :
    Nonempty (InverseConsistentLabeling C fourSymbolAlphabet) :=
  nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul (r := 2) hreg (by simp)

end PetersenLabeling

/-! ### 2. Orientation Independence, Ring Transport, and Universal Lift Properties (`\S A.4`) -/

section RouteChartLiftProperties

/-- Every route-chart lift multigraph is loopless because the base graph `C` is a simple graph. -/
instance instLooplessRouteChartLiftMultigraph
    {V S : Type*} (C : SimpleGraph V) (α : SymmetricAlphabet S)
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) :
    (routeChartLiftMultigraph C α ℓ chart).Loopless where
  not_isLoopAt e p h := by
    change (routeChartLiftMultigraph C α ℓ chart).IsLink e p p at h
    rw [isLink_routeChartLiftMultigraph_iff] at h
    revert h
    refine Quotient.inductionOn e fun ⟨d, x, lam⟩ h ↦ ?_
    change (RouteChartLiftEdge.mk ℓ chart d x lam).ends = s(p, p) at h
    rw [RouteChartLiftEdge.ends_mk] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact d.fst_ne_snd (congrArg Prod.fst (h₁.trans h₂.symm))
    · exact d.fst_ne_snd (congrArg Prod.fst (h₁.trans h₂.symm))

/-- Along a fixed adjacency `huv : C.Adj u v`, vertices `(u, x)` and `(v, y)` are adjacent in
`routeChartLift C α ℓ chart` if and only if `y` is obtained from `x` by a single affine step along
`ℓ.label ⟨(u, v), huv⟩`. -/
theorem routeChartLift_adj_of_adj_iff
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    {u v : V} (huv : C.Adj u v) (x y : Fin s → Fq) :
    (routeChartLift C α ℓ chart).Adj (u, x) (v, y) ↔
      ∃ lam : Fq, y = chartStep chart (ℓ.label ⟨(u, v), huv⟩) lam x := by
  rw [routeChartLift_adj_iff]
  exact ⟨fun ⟨_, lam, hy⟩ ↦ ⟨lam, hy⟩, fun ⟨lam, hy⟩ ↦ ⟨huv, lam, hy⟩⟩

/-- Orientation-independence of the edge-adding rule: the multigraph lift
`routeChartLiftMultigraph` and the simple-graph lift `routeChartLift` have the exact same
adjacency relation on `V × (Fin s → Fq)`. -/
theorem routeChartLiftMultigraph_adj_iff
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (p q : V × (Fin s → Fq)) :
    (routeChartLiftMultigraph C α ℓ chart).Adj p q ↔
      (routeChartLift C α ℓ chart).Adj p q := by
  constructor
  · rintro ⟨e, he⟩
    rw [isLink_routeChartLiftMultigraph_iff] at he
    revert he
    refine Quotient.inductionOn e fun ⟨d, x, lam⟩ he ↦ ?_
    change (RouteChartLiftEdge.mk ℓ chart d x lam).ends = s(p, q) at he
    rw [RouteChartLiftEdge.ends_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [routeChartLift_adj_iff]
      exact ⟨d.adj, lam, rfl⟩
    · refine (routeChartLift C α ℓ chart).adj_symm ?_
      rw [routeChartLift_adj_iff]
      exact ⟨d.adj, lam, rfl⟩
  · rintro h
    rcases p with ⟨u, x⟩
    rcases q with ⟨v, y⟩
    rw [routeChartLift_adj_iff] at h
    dsimp only at h
    obtain ⟨huv, lam, rfl⟩ := h
    refine ⟨RouteChartLiftEdge.mk ℓ chart ⟨(u, v), huv⟩ x lam, ?_⟩
    rw [isLink_routeChartLiftMultigraph_iff, RouteChartLiftEdge.ends_mk]

private lemma list_prod_map_ringHom {n : ℕ} {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) (L : List (Matrix (Fin n) (Fin n) R₁)) :
    (L.map (fun M ↦ M.map f)).prod = L.prod.map f := by
  induction L with
  | nil =>
    ext i j
    simp [Matrix.one_apply]
  | cons M rest ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul]

/-- Naturality of `wordMatrix` under a ring isomorphism `e : F₁ ≃+* F₂`. -/
theorem wordMatrix_mapRingEquiv
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) (w : Fin s → S) :
    wordMatrix (chart.mapRingEquiv e) w = (wordMatrix chart w).map e := by
  rw [wordMatrix_def, wordMatrix_def]
  have hmap : ((List.finRange s).reverse.map
      fun idx ↦ (((chart.mapRingEquiv e).A (w idx)).1 : Matrix (Fin s) (Fin s) F₂)) =
    (((List.finRange s).reverse.map
      fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) F₁)).map
      fun M ↦ M.map e.toRingHom) := by
    rw [List.map_map]
    refine List.map_congr_left fun idx _ ↦ ?_
    exact RouteChart.mapRingEquiv_A_coe e chart (w idx)
  rw [hmap, list_prod_map_ringHom]
  rfl

/-- Naturality of `controllabilityColumnMatrix` under a ring isomorphism `e : F₁ ≃+* F₂`. -/
theorem controllabilityColumnMatrix_mapRingEquiv
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) (w : Fin s → S) (j : Fin s) :
    controllabilityColumnMatrix (chart.mapRingEquiv e) w j =
      (controllabilityColumnMatrix chart w j).map e := by
  rw [controllabilityColumnMatrix_def, controllabilityColumnMatrix_def]
  have hmap : ((((List.finRange s).drop (j.val + 1)).reverse.map
      fun idx ↦ (((chart.mapRingEquiv e).A (w idx)).1 : Matrix (Fin s) (Fin s) F₂))) =
    ((((List.finRange s).drop (j.val + 1)).reverse.map
      fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) F₁)).map
      fun M ↦ M.map e.toRingHom) := by
    rw [List.map_map]
    refine List.map_congr_left fun idx _ ↦ ?_
    exact RouteChart.mapRingEquiv_A_coe e chart (w idx)
  rw [hmap, list_prod_map_ringHom]
  rfl

/-- Naturality of `controllabilityMatrix` under a ring isomorphism `e : F₁ ≃+* F₂`. -/
theorem controllabilityMatrix_mapRingEquiv
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂] (e : F₁ ≃+* F₂)
    (chart : RouteChart α s F₁) (w : Fin s → S) :
    controllabilityMatrix (chart.mapRingEquiv e) w =
      (controllabilityMatrix chart w).map e := by
  ext r j
  simp only [controllabilityMatrix_apply, controllabilityColumnMatrix_mapRingEquiv,
    Matrix.map_apply, Matrix.mulVec, dotProduct, RouteChart.mapRingEquiv_b, map_sum, map_mul]

/-- Universality of a route chart transports along any ring isomorphism `e : F₁ ≃+* F₂`. -/
theorem RouteChart.IsUniversal.mapRingEquiv
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂]
    {chart : RouteChart α s F₁} (hchart : chart.IsUniversal) (e : F₁ ≃+* F₂) :
    (chart.mapRingEquiv e).IsUniversal := by
  rw [RouteChart.isUniversal_iff] at hchart ⊢
  intro w hw
  rw [controllabilityMatrix_mapRingEquiv]
  have hdet : ((controllabilityMatrix chart w).map e).det =
      e.toRingHom (controllabilityMatrix chart w).det := by
    symm
    exact RingHom.map_det e.toRingHom (controllabilityMatrix chart w)
  rw [hdet]
  exact (hchart w hw).map e.toRingHom

/-- Equivalence of route-chart universality across a ring isomorphism `e : F₁ ≃+* F₂`. -/
theorem RouteChart.isUniversal_mapRingEquiv_iff
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂]
    (e : F₁ ≃+* F₂) (chart : RouteChart α s F₁) :
    (chart.mapRingEquiv e).IsUniversal ↔ chart.IsUniversal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapRingEquiv e⟩
  have hback := h.mapRingEquiv e.symm
  have heq : (chart.mapRingEquiv e).mapRingEquiv e.symm = chart := by
    ext t i j
    · simp
    · simp
  rwa [heq] at hback

/-- In any universal route chart of dimension `s ≥ 1` over a nontrivial commutative ring, every
control vector `chart.b t` is nonzero because it forms the last column of the controllability
matrix of the constant reduced word `t^s`. -/
theorem RouteChart.IsUniversal.b_ne_zero
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] [Nontrivial Fq]
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hs : 1 ≤ s) (t : S) :
    chart.b t ≠ 0 := by
  intro hb
  let w : Fin s → S := fun _ ↦ t
  have hw : IsReducedWord α w := by
    rw [isReducedWord_iff]
    intro _ _
    exact (α.inv_ne t).symm
  let jLast : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  have hcol : ∀ r : Fin s, controllabilityMatrix chart w r jLast = 0 := by
    intro r
    rw [controllabilityMatrix_apply, hb, Matrix.mulVec_zero, Pi.zero_apply]
  have hdet0 : (controllabilityMatrix chart w).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero jLast hcol
  have hunit : IsUnit (controllabilityMatrix chart w).det :=
    (RouteChart.isUniversal_iff chart).mp hchart w hw
  rw [hdet0] at hunit
  exact not_isUnit_zero hunit

private lemma eq_of_chartStep_eq {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [Field Fq] {chart : RouteChart α s Fq}
    (hs : 1 ≤ s) (hchart : chart.IsUniversal)
    (t : S) {l₁ l₂ : Fq} (x : Fin s → Fq)
    (h : chartStep chart t l₁ x = chartStep chart t l₂ x) :
    l₁ = l₂ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hchart.b_ne_zero hs t)
  have hi_eq := congrFun h i
  simp only [chartStep_apply, add_right_inj] at hi_eq
  exact mul_right_cancel₀ hi hi_eq

/-- If `chart` is universal on `Fin s → Fq` over a field `Fq` with `1 ≤ s`, then the lifted
multigraph `routeChartLiftMultigraph C α ℓ chart` has no parallel edges and is therefore a simple
graph (`Graph.Simple`). -/
theorem routeChartLiftMultigraph_simple
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [Field Fq]
    (ℓ : InverseConsistentLabeling C α) {chart : RouteChart α s Fq}
    (hs : 1 ≤ s) (hchart : chart.IsUniversal) :
    (routeChartLiftMultigraph C α ℓ chart).Simple where
  eq_of_isLink e₁ e₂ p q h₁ h₂ := by
    rw [isLink_routeChartLiftMultigraph_iff] at h₁ h₂
    have hends : e₁.ends = e₂.ends := h₁.trans h₂.symm
    revert hends
    refine Quotient.inductionOn₂ e₁ e₂ fun ⟨d₁, x₁, l₁⟩ ⟨d₂, x₂, l₂⟩ hends ↦ ?_
    change (RouteChartLiftEdge.mk ℓ chart d₁ x₁ l₁).ends =
      (RouteChartLiftEdge.mk ℓ chart d₂ x₂ l₂).ends at hends
    change RouteChartLiftEdge.mk ℓ chart d₁ x₁ l₁ = RouteChartLiftEdge.mk ℓ chart d₂ x₂ l₂
    rw [RouteChartLiftEdge.ends_mk, RouteChartLiftEdge.ends_mk] at hends
    rw [RouteChartLiftEdge.mk_eq_mk_iff]
    rcases Sym2.eq_iff.mp hends with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨hfst, rfl⟩ := Prod.mk.inj hp
      obtain ⟨hsnd, hy⟩ := Prod.mk.inj hq
      have hd : d₁ = d₂ := SimpleGraph.Dart.ext d₁ d₂ (Prod.ext hfst hsnd)
      subst hd
      exact Or.inl ⟨rfl, rfl, eq_of_chartStep_eq hs hchart (ℓ.label d₁) x₁ hy⟩
    · obtain ⟨hfst, hx₁⟩ := Prod.mk.inj hp
      obtain ⟨hsnd, hx₂⟩ := Prod.mk.inj hq
      have hd : d₂ = d₁.symm := SimpleGraph.Dart.ext d₂ d₁.symm (Prod.ext hsnd.symm hfst.symm)
      have hx₂' : x₂ = chartStep chart (ℓ.label d₁) l₁ x₁ := hx₂.symm
      refine Or.inr ⟨hd, hx₂', ?_⟩
      have hback : chartStep chart (α.inv (ℓ.label d₁)) l₂ x₂ =
          chartStep chart (α.inv (ℓ.label d₁)) (-l₁) x₂ := by
        calc
          chartStep chart (α.inv (ℓ.label d₁)) l₂ x₂
            = chartStep chart (ℓ.label d₂) l₂ x₂ := by rw [hd, ℓ.label_symm]
          _ = x₁ := hx₁.symm
          _ = chartStep chart (α.inv (ℓ.label d₁)) (-l₁)
                (chartStep chart (ℓ.label d₁) l₁ x₁) :=
              (chartStep_inv chart (ℓ.label d₁) l₁ x₁).symm
          _ = chartStep chart (α.inv (ℓ.label d₁)) (-l₁) x₂ := by rw [hx₂']
      exact eq_of_chartStep_eq hs hchart (α.inv (ℓ.label d₁)) x₂ hback

/-- Local finiteness of `routeChartLift` whenever the controller `C` is locally finite and the
fiber scalar ring `Fq` is finite. -/
noncomputable instance instLocallyFiniteRouteChartLift
    {V S : Type*} {C : SimpleGraph V} [C.LocallyFinite]
    {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq] [Fintype Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq) :
    (routeChartLift C α ℓ chart).LocallyFinite := fun p ↦ by
  let f : C.neighborSet p.1 × Fq → V × (Fin s → Fq) :=
    fun q ↦ (q.1.1, chartStep chart (ℓ.label ⟨(p.1, q.1.1), q.1.2⟩) q.2 p.2)
  have hsub : (routeChartLift C α ℓ chart).neighborSet p ⊆ Set.range f := by
    rintro ⟨v, y⟩ h
    rw [SimpleGraph.mem_neighborSet, routeChartLift_adj_iff] at h
    dsimp only at h
    obtain ⟨huv, lam, rfl⟩ := h
    exact ⟨(⟨v, huv⟩, lam), rfl⟩
  exact ((Set.finite_range f).subset hsub).fintype

/-- Explicit bijection between `C.neighborSet u × Fq` and the lifted neighborhood of `(u, x)` in
`routeChartLift C α ℓ chart` when `chart` is universal over a field `Fq` and `1 ≤ s`. -/
noncomputable def routeChartLiftNeighborEquiv
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [Field Fq]
    (ℓ : InverseConsistentLabeling C α) {chart : RouteChart α s Fq}
    (hs : 1 ≤ s) (hchart : chart.IsUniversal)
    (u : V) (x : Fin s → Fq) :
    C.neighborSet u × Fq ≃ (routeChartLift C α ℓ chart).neighborSet (u, x) :=
  Equiv.ofBijective
    (fun q ↦ ⟨(q.1.1, chartStep chart (ℓ.label ⟨(u, q.1.1), q.1.2⟩) q.2 x), by
      rw [SimpleGraph.mem_neighborSet, routeChartLift_adj_iff]
      exact ⟨q.1.2, q.2, rfl⟩⟩)
    ⟨by
      rintro ⟨⟨v₁, hv₁⟩, l₁⟩ ⟨⟨v₂, hv₂⟩, l₂⟩ h
      obtain ⟨hv, hy⟩ := Prod.mk.inj (congrArg Subtype.val h)
      subst hv
      exact Prod.ext rfl (eq_of_chartStep_eq hs hchart (ℓ.label ⟨(u, v₁), hv₁⟩) x hy),
     by
      rintro ⟨⟨v, y⟩, hadj⟩
      have h := hadj
      rw [SimpleGraph.mem_neighborSet, routeChartLift_adj_iff] at h
      dsimp only at h
      obtain ⟨huv, lam, rfl⟩ := h
      exact ⟨(⟨v, huv⟩, lam), rfl⟩⟩

/-- On a nonempty `ρ`-regular graph `C`, any inverse-consistent labeling into `S` forces
`Fintype.card S = ρ`. -/
theorem InverseConsistentLabeling.card_eq_of_isRegularOfDegree
    {V S : Type*} [Nonempty V] {C : SimpleGraph V} [C.LocallyFinite]
    {α : SymmetricAlphabet S} [Fintype S]
    (ℓ : InverseConsistentLabeling C α) {ρ : ℕ} (hreg : C.IsRegularOfDegree ρ) :
    Fintype.card S = ρ := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hbij := Fintype.card_of_bijective (ℓ.bijective_out u)
  rw [← hbij, C.card_neighborSet_eq_degree, hreg u]

/-- If `C` is `ρ`-regular and `chart` is universal on `Fin s → Fq` over a finite field `Fq` with
`1 ≤ s`, then `routeChartLift C α ℓ chart` is `(ρ * Fintype.card Fq)`-regular. -/
theorem routeChartLift_isRegularOfDegree
    {V S : Type*} {C : SimpleGraph V} [C.LocallyFinite]
    {α : SymmetricAlphabet S} {s ρ : ℕ}
    {Fq : Type*} [Field Fq] [Fintype Fq]
    (hreg : C.IsRegularOfDegree ρ)
    (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hs : 1 ≤ s) (hchart : chart.IsUniversal) :
    (routeChartLift C α ℓ chart).IsRegularOfDegree (ρ * Fintype.card Fq) := by
  rintro ⟨u, x⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (routeChartLiftNeighborEquiv ℓ hs hchart u x),
    Fintype.card_prod, C.card_neighborSet_eq_degree, hreg u]

/-- Variant of `routeChartLift_isRegularOfDegree` expressing the lifted degree directly as
`Fintype.card S * Fintype.card Fq` via `ℓ.bijective_out`. -/
theorem routeChartLift_isRegularOfDegree_card_mul
    {V S : Type*} {C : SimpleGraph V} [C.LocallyFinite]
    {α : SymmetricAlphabet S} [Fintype S] {s : ℕ}
    {Fq : Type*} [Field Fq] [Fintype Fq]
    (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hs : 1 ≤ s) (hchart : chart.IsUniversal) :
    (routeChartLift C α ℓ chart).IsRegularOfDegree (Fintype.card S * Fintype.card Fq) := by
  rintro ⟨u, x⟩
  have hbij := Fintype.card_of_bijective (ℓ.bijective_out u)
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (routeChartLiftNeighborEquiv ℓ hs hchart u x),
    Fintype.card_prod, hbij]

/-- Iterated affine fiber state obtained by applying `chartStep chart (w i) (lam i)` sequentially
for `i = 0, …, m - 1` starting from `x : Fin s → Fq`. -/
def wordTrajectory {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq) :
    {m : ℕ} → (Fin m → S) → (Fin m → Fq) → (Fin s → Fq) → (Fin s → Fq)
  | 0, _, _, x => x
  | _ + 1, w, lam, x =>
      wordTrajectory chart (w ∘ Fin.succ) (lam ∘ Fin.succ) (chartStep chart (w 0) (lam 0) x)

@[simp]
theorem wordTrajectory_zero {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (w : Fin 0 → S) (lam : Fin 0 → Fq) (x : Fin s → Fq) :
    wordTrajectory chart w lam x = x := by
  rfl

@[simp]
theorem wordTrajectory_succ {S : Type*} {α : SymmetricAlphabet S} {s m : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (w : Fin (m + 1) → S) (lam : Fin (m + 1) → Fq) (x : Fin s → Fq) :
    wordTrajectory chart w lam x =
      wordTrajectory chart (w ∘ Fin.succ) (lam ∘ Fin.succ) (chartStep chart (w 0) (lam 0) x) := by
  rfl

/-- Iterated affine fiber trajectory along a walk `p : C.Walk u v` under control sequence
`lam : Fin p.length → Fq`. -/
def walkTrajectory {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    (chart : RouteChart α s Fq) :
    {u v : V} → (p : C.Walk u v) → (Fin p.length → Fq) → (Fin s → Fq) → (Fin s → Fq)
  | _, _, .nil, _, x => x
  | _, _, .cons h q, lam, x =>
      walkTrajectory ℓ chart q (fun i ↦ lam i.succ)
        (chartStep chart (ℓ.label ⟨(_, _), h⟩) (lam ⟨0, Nat.zero_lt_succ q.length⟩) x)

/-- Lifted walk in `routeChartLift C α ℓ chart` tracking a base walk `p : C.Walk u v` with control
parameters `lam : Fin p.length → Fq` from initial fiber state `x`. -/
def liftRouteChartWalk {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    (chart : RouteChart α s Fq) :
    {u v : V} → (p : C.Walk u v) → (lam : Fin p.length → Fq) → (x : Fin s → Fq) →
      (routeChartLift C α ℓ chart).Walk (u, x) (v, walkTrajectory ℓ chart p lam x)
  | _, _, .nil, _, _ => .nil
  | _, _, .cons h q, lam, x =>
      .cons ((routeChartLift_adj_iff C α ℓ chart _ _).mpr
          ⟨h, lam ⟨0, Nat.zero_lt_succ q.length⟩, rfl⟩)
        (liftRouteChartWalk ℓ chart q (fun i ↦ lam i.succ)
          (chartStep chart (ℓ.label ⟨(_, _), h⟩) (lam ⟨0, Nat.zero_lt_succ q.length⟩) x))

@[simp]
theorem length_liftRouteChartWalk {V S : Type*} {C : SimpleGraph V}
    {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    (chart : RouteChart α s Fq) {u v : V} (p : C.Walk u v)
    (lam : Fin p.length → Fq) (x : Fin s → Fq) :
    (liftRouteChartWalk ℓ chart p lam x).length = p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons h q ih => exact congrArg (· + 1) (ih _ _)

/-- Identification of `walkTrajectory` along `p` with `wordTrajectory` along `walkWord ℓ p`. -/
theorem walkTrajectory_eq_wordTrajectory {V S : Type*} {C : SimpleGraph V}
    {α : SymmetricAlphabet S} {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    {u v : V} (p : C.Walk u v) (lam : Fin p.length → Fq) (x : Fin s → Fq) :
    walkTrajectory ℓ chart p lam x = wordTrajectory chart (walkWord ℓ p) lam x := by
  induction p generalizing x with
  | nil => rfl
  | cons h q ih =>
    let w' : Fin (q.length + 1) → S := walkWord ℓ (.cons h q)
    let lam' : Fin (q.length + 1) → Fq := lam
    dsimp only [walkTrajectory]
    rw [ih]
    have hrhs : wordTrajectory chart (walkWord ℓ (.cons h q)) lam x =
        wordTrajectory chart (w' ∘ Fin.succ) (lam' ∘ Fin.succ)
          (chartStep chart (w' 0) (lam' 0) x) :=
      wordTrajectory_succ chart w' lam' x
    rw [hrhs]
    have hw0 : w' 0 = ℓ.label ⟨(_, _), h⟩ :=
      walkWord_apply ℓ (.cons h q) ⟨0, Nat.zero_lt_succ q.length⟩
    have hws : w' ∘ Fin.succ = walkWord ℓ q := by
      ext i
      exact (walkWord_apply ℓ (.cons h q) i.succ).trans (walkWord_apply ℓ q i).symm
    rw [hw0, hws]
    rfl

private lemma wordTrajectory_drop_eq {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (w : Fin s → S) (lam : Fin s → Fq) :
    ∀ (m k : ℕ) (hmk : m + k = s) (x : Fin s → Fq),
      wordTrajectory (m := m) chart
          (fun i ↦ w ⟨k + i.val, by omega⟩)
          (fun i ↦ lam ⟨k + i.val, by omega⟩) x =
        ((((List.finRange s).drop k).reverse.map
            fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq)).prod).mulVec x +
          ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ k ≤ j.val),
            lam j • (controllabilityColumnMatrix chart w j).mulVec (chart.b (w j)) := by
  intro m
  induction m with
  | zero =>
    intro k hmk x
    have hks : k = s := by omega
    subst hks
    have hdrop : (List.finRange k).drop k = [] := by simp
    have hfilt : (Finset.univ.filter (fun j : Fin k ↦ k ≤ j.val)) = ∅ := by
      ext j
      simp [Nat.not_le_of_lt j.isLt]
    simp [hdrop, hfilt]
  | succ m ih =>
    intro k hmk x
    have hk_lt : k < s := by omega
    let idx : Fin s := ⟨k, hk_lt⟩
    have hstep := ih (k + 1) (by omega) (chartStep chart (w idx) (lam idx) x)
    have htraj : wordTrajectory (m := m + 1) chart
        (fun i ↦ w ⟨k + i.val, by omega⟩) (fun i ↦ lam ⟨k + i.val, by omega⟩) x =
      wordTrajectory (m := m) chart
        (fun i ↦ w ⟨(k + 1) + i.val, by omega⟩)
        (fun i ↦ lam ⟨(k + 1) + i.val, by omega⟩)
        (chartStep chart (w idx) (lam idx) x) := by
      rw [wordTrajectory_succ]
      have hw0 : w ⟨k + (0 : Fin (m + 1)).val, by omega⟩ = w idx :=
        congrArg w (Fin.ext (Nat.add_zero k))
      have hl0 : lam ⟨k + (0 : Fin (m + 1)).val, by omega⟩ = lam idx :=
        congrArg lam (Fin.ext (Nat.add_zero k))
      have hws : (fun i : Fin (m + 1) ↦ w ⟨k + i.val, by omega⟩) ∘ Fin.succ =
          fun i : Fin m ↦ w ⟨(k + 1) + i.val, by omega⟩ := by
        ext i
        exact congrArg w (Fin.ext (by simp [Fin.val_succ]; omega))
      have hls : (fun i : Fin (m + 1) ↦ lam ⟨k + i.val, by omega⟩) ∘ Fin.succ =
          fun i : Fin m ↦ lam ⟨(k + 1) + i.val, by omega⟩ := by
        ext i
        exact congrArg lam (Fin.ext (by simp [Fin.val_succ]; omega))
      rw [hw0, hl0, hws, hls]
    rw [htraj, hstep]
    have hdrop_cons : (List.finRange s).drop k = idx :: (List.finRange s).drop (k + 1) := by
      have hlen : k < (List.finRange s).length := by simpa using hk_lt
      rw [List.drop_eq_getElem_cons hlen]
      simp [idx]
    have hprod : ((((List.finRange s).drop k).reverse.map
        fun i ↦ ((chart.A (w i)).1 : Matrix (Fin s) (Fin s) Fq)).prod) =
      ((((List.finRange s).drop (k + 1)).reverse.map
        fun i ↦ ((chart.A (w i)).1 : Matrix (Fin s) (Fin s) Fq)).prod) *
          ((chart.A (w idx)).1 : Matrix (Fin s) (Fin s) Fq) := by
      rw [hdrop_cons, List.reverse_cons, List.map_append, List.prod_append]
      simp
    have hcol_idx : ((((List.finRange s).drop (k + 1)).reverse.map
        fun i ↦ ((chart.A (w i)).1 : Matrix (Fin s) (Fin s) Fq)).prod) =
          controllabilityColumnMatrix chart w idx := by
      rw [controllabilityColumnMatrix_def]
    have hfilt_ins : Finset.univ.filter (fun j : Fin s ↦ k ≤ j.val) =
        insert idx (Finset.univ.filter (fun j : Fin s ↦ k + 1 ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
      omega
    have hnot_mem : idx ∉ Finset.univ.filter (fun j : Fin s ↦ k + 1 ≤ j.val) := by
      simp [idx]
    rw [hprod, hcol_idx, hfilt_ins, Finset.sum_insert hnot_mem, chartStep_def, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_smul, add_assoc]

/-- Closed-form affine trajectory formula: iterating `x_i = A_{w(i)} x_{i-1} + λ_i b_{w(i)}` along
a word `w : Fin s → S` of length `s` yields `A_w x + M_w λ`. -/
theorem wordTrajectory_eq
    {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (w : Fin s → S) (lam : Fin s → Fq) (x : Fin s → Fq) :
    wordTrajectory chart w lam x =
      (wordMatrix chart w).mulVec x + (controllabilityMatrix chart w).mulVec lam := by
  have h0 := wordTrajectory_drop_eq chart w lam s 0 (Nat.add_zero s) x
  have hw_id : (fun i : Fin s ↦ w ⟨0 + i.val, by omega⟩) = w := by
    ext i; exact congrArg w (Fin.ext (Nat.zero_add i.val))
  have hl_id : (fun i : Fin s ↦ lam ⟨0 + i.val, by omega⟩) = lam := by
    ext i; exact congrArg lam (Fin.ext (Nat.zero_add i.val))
  have hfilt : Finset.univ.filter (fun j : Fin s ↦ 0 ≤ j.val) = Finset.univ := by
    ext j
    simp
  rw [hw_id, hl_id, List.drop_zero, ← wordMatrix_def, hfilt] at h0
  rw [h0]
  congr 1
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, controllabilityMatrix_apply, mul_comm]

/-- Every base walk `p : C.Walk c d` of length `s` and control vector `lam : Fin s → Fq` lifts to a
walk of length `s` in `routeChartLift C α ℓ chart` from `(c, x)` to
`(d, A_w x + M_w lam)`. -/
theorem exists_walk_routeChartLift_of_walk
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    (chart : RouteChart α s Fq) {c d : V} (p : C.Walk c d) (hp : p.length = s)
    (lam : Fin s → Fq) (x : Fin s → Fq) :
    ∃ P : (routeChartLift C α ℓ chart).Walk (c, x)
        (d, (wordMatrix chart (fun i ↦ walkWord ℓ p (i.cast hp.symm))).mulVec x +
          (controllabilityMatrix chart (fun i ↦ walkWord ℓ p (i.cast hp.symm))).mulVec lam),
      P.length = s := by
  subst hp
  have hend : walkTrajectory ℓ chart p lam x =
      (wordMatrix chart (walkWord ℓ p)).mulVec x +
        (controllabilityMatrix chart (walkWord ℓ p)).mulVec lam := by
    rw [walkTrajectory_eq_wordTrajectory, wordTrajectory_eq]
  refine ⟨(liftRouteChartWalk ℓ chart p lam x).copy rfl (Prod.ext rfl hend), ?_⟩
  rw [SimpleGraph.Walk.length_copy, length_liftRouteChartWalk]

/-- When `chart` is universal and `C` is an exact-NB-`s` controller, every ordered pair of vertices
in `routeChartLift C α ℓ chart` is joined by a walk of length `s`. -/
theorem exists_walk_length_eq_routeChartLift
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s)
    (p₁ p₂ : V × (Fin s → Fq)) :
    ∃ P : (routeChartLift C α ℓ chart).Walk p₁ p₂, P.length = s := by
  rcases p₁ with ⟨c, x⟩
  rcases p₂ with ⟨d, y⟩
  obtain ⟨p, hp, hnb⟩ := (isExactNBController_iff C s).mp hctrl c d
  subst hp
  have hred : IsReducedWord α (walkWord ℓ p) :=
    isReducedWord_walkWord_of_isNonbacktrackingSimpleWalk ℓ hnb
  let M := controllabilityMatrix chart (walkWord ℓ p)
  have hunit : IsUnit M.det := (RouteChart.isUniversal_iff chart).mp hchart (walkWord ℓ p) hred
  let lam : Fin p.length → Fq := M⁻¹.mulVec (y - (wordMatrix chart (walkWord ℓ p)).mulVec x)
  obtain ⟨P, hP⟩ := exists_walk_routeChartLift_of_walk ℓ chart p rfl lam x
  have htarget : (wordMatrix chart (walkWord ℓ p)).mulVec x + M.mulVec lam = y := by
    dsimp only [lam]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec, add_sub_cancel]
  exact ⟨P.copy rfl (Prod.ext rfl htarget), by rw [SimpleGraph.Walk.length_copy, hP]⟩

/-- If `V` is nonempty, `chart` is universal, and `C` is an exact-NB-`s` controller, then
`routeChartLift C α ℓ chart` is connected. -/
theorem routeChartLift_connected
    {V S : Type*} [Nonempty V] {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s) :
    (routeChartLift C α ℓ chart).Connected where
  preconnected p₁ p₂ := by
    obtain ⟨P, -⟩ := exists_walk_length_eq_routeChartLift ℓ hchart hctrl p₁ p₂
    exact ⟨P⟩
  nonempty := inferInstance

/-- Extended diameter bound `ediam ≤ s` for `routeChartLift C α ℓ chart` when `chart` is universal
and `C` is an exact-NB-`s` controller. -/
theorem routeChartLift_ediam_le
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s) :
    (routeChartLift C α ℓ chart).ediam ≤ s := by
  refine SimpleGraph.ediam_le_of_edist_le fun p₁ p₂ ↦ ?_
  obtain ⟨P, hP⟩ := exists_walk_length_eq_routeChartLift ℓ hchart hctrl p₁ p₂
  exact P.edist_le.trans (by simp [hP])

/-- Diameter bound `diam ≤ s` for `routeChartLift C α ℓ chart` when `chart` is universal and `C`
is an exact-NB-`s` controller. -/
theorem routeChartLift_diam_le
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s) :
    (routeChartLift C α ℓ chart).diam ≤ s := by
  have hed := routeChartLift_ediam_le ℓ hchart hctrl
  have hle := ENat.toNat_le_toNat hed (by simp)
  simpa [SimpleGraph.diam] using hle

/-- Vertex count `|V × Fq^s| = |V| * |Fq|^s` of a route-chart lift graph on `V × (Fin s → Fq)`. -/
theorem card_routeChartLift_verts
    (V : Type*) [Fintype V] (s : ℕ) (Fq : Type*) [Fintype Fq] :
    Fintype.card (V × (Fin s → Fq)) = Fintype.card V * (Fintype.card Fq) ^ s := by
  simp [Fintype.card_prod]

/-- Permutation $\pi_{t,\lambda}(x) = A_t x + \lambda b_t$ of `Fin s → Fq` giving the
permutation-voltage interpretation of a route-chart lift. -/
def chartStepPerm {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (t : S) (lam : Fq) : Equiv.Perm (Fin s → Fq) where
  toFun := chartStep chart t lam
  invFun := chartStep chart (α.inv t) (-lam)
  left_inv := chartStep_inv chart t lam
  right_inv x := by
    have h := chartStep_inv chart (α.inv t) (-lam) x
    rwa [α.inv_inv, neg_neg] at h

@[simp]
theorem chartStepPerm_apply {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (t : S) (lam : Fq) (x : Fin s → Fq) :
    chartStepPerm chart t lam x = chartStep chart t lam x := by
  rfl

/-- The inverse of the fiber permutation $\pi_{t,\lambda}$ is $\pi_{t^{-1},-\lambda}$. -/
@[simp]
theorem chartStepPerm_symm {S : Type*} {α : SymmetricAlphabet S} {s : ℕ}
    {Fq : Type*} [CommRing Fq] (chart : RouteChart α s Fq)
    (t : S) (lam : Fq) :
    (chartStepPerm chart t lam).symm = chartStepPerm chart (α.inv t) (-lam) := by
  ext x
  rfl

/-- Permutation-voltage characterization of adjacency in `routeChartLift`. -/
theorem routeChartLift_adj_iff_chartStepPerm
    {V S : Type*} {C : SimpleGraph V} {α : SymmetricAlphabet S}
    {s : ℕ} {Fq : Type*} [CommRing Fq]
    (ℓ : InverseConsistentLabeling C α) (chart : RouteChart α s Fq)
    (p q : V × (Fin s → Fq)) :
    (routeChartLift C α ℓ chart).Adj p q ↔
      ∃ (h : C.Adj p.1 q.1) (lam : Fq),
        q.2 = chartStepPerm chart (ℓ.label ⟨(p.1, q.1), h⟩) lam p.2 := by
  exact routeChartLift_adj_iff C α ℓ chart p q

/-- **Route-chart lift principle**: given `s ≥ 1`, a finite nonempty `ρ`-regular simple graph `C`
with an inverse-consistent labeling `ℓ` into a symmetric alphabet `α`, a universal route chart on
`Fin s → Fq` over a finite field `Fq`, and an exact-NB-`s` controller structure on `C`, the
resulting lift `routeChartLift C α ℓ chart` on `V × (Fin s → Fq)` is simple, connected, and
`(ρ * Fintype.card Fq)`-regular of order `|V| * |Fq|^s` and diameter at most `s` (where
`|Fq|` is a prime power by `FiniteField.isPrimePow_card`). -/
theorem routeChartLift_principle
    {V S : Type*} [Fintype V] [Nonempty V] {C : SimpleGraph V} [DecidableRel C.Adj]
    {α : SymmetricAlphabet S} {ρ s : ℕ}
    {Fq : Type*} [Field Fq] [Fintype Fq]
    (hs : 1 ≤ s) (hreg : C.IsRegularOfDegree ρ)
    (ℓ : InverseConsistentLabeling C α)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s) :
    IsPrimePow (Fintype.card Fq) ∧
      (routeChartLiftMultigraph C α ℓ chart).Simple ∧
      (routeChartLift C α ℓ chart).Connected ∧
      (routeChartLift C α ℓ chart).IsRegularOfDegree (ρ * Fintype.card Fq) ∧
      Fintype.card (V × (Fin s → Fq)) = Fintype.card V * (Fintype.card Fq) ^ s ∧
      (routeChartLift C α ℓ chart).ediam ≤ s ∧
      (routeChartLift C α ℓ chart).diam ≤ s :=
  ⟨FiniteField.isPrimePow_card Fq,
   routeChartLiftMultigraph_simple ℓ hs hchart,
   routeChartLift_connected ℓ hchart hctrl,
   routeChartLift_isRegularOfDegree hreg ℓ hs hchart,
   card_routeChartLift_verts V s Fq,
   routeChartLift_ediam_le ℓ hchart hctrl,
   routeChartLift_diam_le ℓ hchart hctrl⟩

/-- Combined Petersen-labeling and route-chart lift principle for any finite nonempty `2r`-regular
exact-NB-`s` controller `C` and universal route chart over a symmetric alphabet of size `2r`. -/
theorem exists_routeChartLift_of_isRegularOfDegree_two_mul
    {V S : Type*} [Fintype V] [Nonempty V] {C : SimpleGraph V} [DecidableRel C.Adj]
    {α : SymmetricAlphabet S} [Fintype S] {r s : ℕ}
    {Fq : Type*} [Field Fq] [Fintype Fq]
    (hs : 1 ≤ s) (hreg : C.IsRegularOfDegree (2 * r)) (hS : Fintype.card S = 2 * r)
    {chart : RouteChart α s Fq} (hchart : chart.IsUniversal)
    (hctrl : IsExactNBController C s) :
    ∃ ℓ : InverseConsistentLabeling C α,
      (routeChartLiftMultigraph C α ℓ chart).Simple ∧
        (routeChartLift C α ℓ chart).Connected ∧
        (routeChartLift C α ℓ chart).IsRegularOfDegree ((2 * r) * Fintype.card Fq) ∧
        Fintype.card (V × (Fin s → Fq)) = Fintype.card V * (Fintype.card Fq) ^ s ∧
        (routeChartLift C α ℓ chart).ediam ≤ s ∧
        (routeChartLift C α ℓ chart).diam ≤ s := by
  obtain ⟨ℓ⟩ := nonempty_inverseConsistentLabeling_of_isRegularOfDegree_two_mul hreg hS
  have h := routeChartLift_principle hs hreg ℓ hchart hctrl
  exact ⟨ℓ, h.2⟩

end RouteChartLiftProperties

end Papers.arxiv_2606_15860
