module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Basic Bandwidth Facts (`arXiv:2602.01755`, Sections 2–4)

Formalizes the foundational definitions and basic facts from Luis M. B. Varona,
*"A polynomial-time algorithm for recognizing high-bandwidth graphs"* (`arXiv:2602.01755`):

* **Definition 1 (`definition:1`, `main.tex:228-230`)**: `Layout` (bijections
  `V ≃ Fin (Fintype.card V)`).
* **Definition 2 (`definition:2`, `main.tex:232-234`)**: `layoutBandwidth` (`β_π(G)`) and
  `graphBandwidth` (`β(G)`).
* **Fact 1 (`fact:1`, `main.tex:238-240`)**: `graphBandwidth_le_card_sub_one` (`β(G) ≤ n - 1`).
* **Fact 2 (`fact:2`, `main.tex:242-244`)**: `graphBandwidth_eq_iSup_connectedComponents` and
  `graphBandwidth_eq_sup_connectedComponents` (`β(G)` equals the maximum bandwidth of its
  connected components).
* **Definition 3 (`definition:3`, `main.tex:248-255`)**: `LeftPartialLayout`,
  `RightPartialLayout`, `Induces`, `Compatible`, and `compatible_iff_disjoint_range`.
* **Definition 4 (`definition:4`, `main.tex:281-283`)**: `IsFeasiblePair`.
* **Sections 2–4 auxiliary objects**: `kHopNeighborhood` (`N_{G,k}(v)`), `eccentricity`
  (`ε_G(v)`), `alphaBound` (`α(G)`), `gammaBound` (`γ(G)`), `candidateSet` (`A_j`), `blockedMap`,
  and `IsBlockedArr`.
-/

public section

namespace Papers.arxiv_2602_01755

open SimpleGraph

/-! ### Definitions 1 and 2: Layouts and Graph Bandwidth -/

/-- **Definition 1 (`definition:1`, `main.tex:228-230`)**: A *layout* of a finite graph on vertex
set `V` is a bijection `π : V ≃ Fin (Fintype.card V)`. -/
abbrev Layout (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- **Definition 2 (`definition:2`, `main.tex:232-234`)**: The *layout bandwidth* `β_π(G)` is the
minimum `k : ℕ` such that `|π(u) - π(v)| ≤ k` for every edge `{u, v}` of `G`. -/
noncomputable def layoutBandwidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : Layout V) : ℕ :=
  sInf {k : ℕ | ∀ u v, G.Adj u v → Nat.dist (π u).val (π v).val ≤ k}

/-- **Definition 2 (`definition:2`, `main.tex:232-234`)**: The *graph bandwidth* `β(G)` is the
minimum of `layoutBandwidth G φ` over all layouts `φ` of `G`. -/
noncomputable def graphBandwidth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {b : ℕ | ∃ π : Layout V, layoutBandwidth G π = b}

private lemma layoutBandwidth_set_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : Layout V) :
    {k : ℕ | ∀ u v, G.Adj u v → Nat.dist (π u).val (π v).val ≤ k}.Nonempty := by
  refine ⟨Fintype.card V - 1, fun u v _ ↦ ?_⟩
  have hu : (π u).val < Fintype.card V := (π u).isLt
  have hv : (π v).val < Fintype.card V := (π v).isLt
  rw [Nat.dist]
  omega

/-- Characterization of `layoutBandwidth G π ≤ k`: every edge has label difference at most `k`. -/
theorem layoutBandwidth_le_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {π : Layout V} {k : ℕ} :
    layoutBandwidth G π ≤ k ↔ ∀ u v, G.Adj u v → Nat.dist (π u).val (π v).val ≤ k := by
  refine ⟨fun h u v huv ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact (Nat.sInf_mem (layoutBandwidth_set_nonempty G π) u v huv).trans h

/-- For every edge `{u, v}` of `G`, `|π(u) - π(v)| ≤ layoutBandwidth G π`. -/
theorem dist_le_layoutBandwidth {V : Type*} [Fintype V]
    {G : SimpleGraph V} {π : Layout V} {u v : V} (h : G.Adj u v) :
    Nat.dist (π u).val (π v).val ≤ layoutBandwidth G π :=
  layoutBandwidth_le_iff.mp le_rfl u v h

/-- Every layout has bandwidth at most `|V| - 1`. -/
theorem layoutBandwidth_le_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : Layout V) :
    layoutBandwidth G π ≤ Fintype.card V - 1 := by
  rw [layoutBandwidth_le_iff]
  intro u v _
  have hu : (π u).val < Fintype.card V := (π u).isLt
  have hv : (π v).val < Fintype.card V := (π v).isLt
  rw [Nat.dist]
  omega

/-- Explicit `Finset.sup` formula for `layoutBandwidth` when adjacency is decidable. -/
theorem layoutBandwidth_eq_sup {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Layout V) :
    layoutBandwidth G π =
      Finset.univ.sup fun p : V × V ↦ if G.Adj p.1 p.2 then Nat.dist (π p.1).val (π p.2).val
        else 0 := by
  refine le_antisymm ?_ ?_
  · rw [layoutBandwidth_le_iff]
    intro u v huv
    have hle := Finset.le_sup (f := fun p : V × V ↦
      if G.Adj p.1 p.2 then Nat.dist (π p.1).val (π p.2).val else 0) (Finset.mem_univ (u, v))
    simpa [huv] using hle
  · refine Finset.sup_le fun p _ ↦ ?_
    split_ifs with h
    · exact dist_le_layoutBandwidth h
    · exact Nat.zero_le _

/-- Every finite graph admits a layout attaining `graphBandwidth G`. -/
theorem exists_layout_layoutBandwidth_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ π : Layout V, layoutBandwidth G π = graphBandwidth G := by
  have hne : {b : ℕ | ∃ π : Layout V, layoutBandwidth G π = b}.Nonempty :=
    ⟨layoutBandwidth G (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  exact Nat.sInf_mem hne

/-- `graphBandwidth G` is at most the bandwidth of any layout `π` of `G`. -/
theorem graphBandwidth_le_layoutBandwidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : Layout V) :
    graphBandwidth G ≤ layoutBandwidth G π :=
  Nat.sInf_le (s := {b : ℕ | ∃ π : Layout V, layoutBandwidth G π = b}) ⟨π, rfl⟩

/-- `G` has bandwidth at most `k` iff there exists a layout `π` of `G` with
`layoutBandwidth G π ≤ k`. -/
theorem graphBandwidth_le_iff_exists_layout {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    graphBandwidth G ≤ k ↔ ∃ π : Layout V, layoutBandwidth G π ≤ k := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_layout_layoutBandwidth_eq G
    exact ⟨π, hπ.le.trans h⟩
  · rintro ⟨π, hπ⟩
    exact (graphBandwidth_le_layoutBandwidth G π).trans hπ

private lemma graphBandwidth_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphBandwidth G ≤ graphBandwidth H := by
  obtain ⟨π, hπ⟩ := exists_layout_layoutBandwidth_eq H
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  let π' : Layout V := (e.toEquiv.trans π).trans (finCongr hcard)
  refine (graphBandwidth_le_layoutBandwidth G π').trans ?_
  rw [← hπ, layoutBandwidth_le_iff]
  intro u v huv
  exact dist_le_layoutBandwidth (G := H) (π := π) (e.map_adj_iff.mpr huv)

/-- Graph isomorphisms preserve `graphBandwidth`. -/
theorem graphBandwidth_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphBandwidth G = graphBandwidth H :=
  le_antisymm (graphBandwidth_le_of_iso e) (graphBandwidth_le_of_iso e.symm)

/-! ### Facts 1 and 2: Upper Bound and Connected-Component Decomposition -/

/-- **Fact 1 (`fact:1`, `main.tex:238-240`)**: Every graph `G` on `n` vertices satisfies
`β(G) ≤ n - 1`. -/
theorem graphBandwidth_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphBandwidth G ≤ Fintype.card V - 1 :=
  graphBandwidth_le_iff_exists_layout.mpr
    ⟨Fintype.equivFin V, layoutBandwidth_le_card_sub_one G (Fintype.equivFin V)⟩

/-- Bandwidth of the induced subgraph on a connected component `C` of a finite graph `G`. -/
noncomputable def componentBandwidth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : ℕ := by
  classical
  exact graphBandwidth C.toSimpleGraph

/-- `componentBandwidth C` agrees with `graphBandwidth C.toSimpleGraph` for any `Fintype C`
instance. -/
theorem componentBandwidth_eq_graphBandwidth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype C] :
    componentBandwidth C = graphBandwidth C.toSimpleGraph := by
  unfold componentBandwidth
  congr!

private lemma natDist_le_of_strictMono_fin {a b : ℕ} {f : Fin a → Fin b}
    (hf : StrictMono f) (x y : Fin a) :
    Nat.dist x.val y.val ≤ Nat.dist (f x).val (f y).val := by
  have hmono : ∀ (d : ℕ) (u v : Fin a), v.val = u.val + d →
      d ≤ (f v).val - (f u).val := by
    intro d
    induction d with
    | zero =>
      intro u v h
      have : u = v := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro u v h
      have hu1 : u.val + 1 < a := by have := v.isLt; omega
      let u' : Fin a := ⟨u.val + 1, hu1⟩
      have hlt : u < u' := Fin.lt_def.mpr (by dsimp [u']; omega)
      have hle : u' ≤ v := Fin.le_iff_val_le_val.mpr (by dsimp [u']; omega)
      have h1 : (f u).val < (f u').val := Fin.lt_def.mp (hf hlt)
      have h2 := ih u' v (by dsimp [u']; omega)
      have h3 : (f u').val ≤ (f v).val := Fin.le_iff_val_le_val.mp (hf.monotone hle)
      omega
  rcases le_total x y with hxy | hyx
  · have hfx : (f x).val ≤ (f y).val := Fin.le_iff_val_le_val.mp (hf.monotone hxy)
    have hxv : x.val ≤ y.val := Fin.le_iff_val_le_val.mp hxy
    rw [Nat.dist, Nat.dist]
    have h1 := hmono (y.val - x.val) x y (by omega)
    omega
  · have hfx : (f y).val ≤ (f x).val := Fin.le_iff_val_le_val.mp (hf.monotone hyx)
    have hxv : y.val ≤ x.val := Fin.le_iff_val_le_val.mp hyx
    rw [Nat.dist, Nat.dist]
    have h1 := hmono (x.val - y.val) y x (by omega)
    omega

/-- Bandwidth of a connected component is at most the bandwidth of the ambient graph. -/
theorem componentBandwidth_le_graphBandwidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    componentBandwidth C ≤ graphBandwidth G := by
  classical
  rw [componentBandwidth_eq_graphBandwidth]
  obtain ⟨π, hπ⟩ := exists_layout_layoutBandwidth_eq G
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ π.symm i ∈ C.supp
  let eC : C ≃ s :=
    { toFun := fun x ↦ ⟨π x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      invFun := fun y ↦ ⟨π.symm y.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  have hcard : Fintype.card C = s.card := by
    rw [Fintype.card_congr eC, Fintype.card_coe]
  let ordIso := s.orderIsoOfFin rfl
  let emb : Fin s.card ↪o Fin (Fintype.card V) :=
    ordIso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let πC : Layout C := (eC.trans ordIso.symm.toEquiv).trans (finCongr hcard.symm)
  rw [graphBandwidth_le_iff_exists_layout]
  refine ⟨πC, layoutBandwidth_le_iff.mpr fun u v huv ↦ ?_⟩
  have hemb_u : emb (finCongr hcard (πC u)) = π u.1 := by
    simp [emb, πC, eC, ordIso]
  have hemb_v : emb (finCongr hcard (πC v)) = π v.1 := by
    simp [emb, πC, eC, ordIso]
  have hdist := natDist_le_of_strictMono_fin emb.strictMono (finCongr hcard (πC u))
    (finCongr hcard (πC v))
  rw [hemb_u, hemb_v] at hdist
  have hval : Nat.dist (πC u).val (πC v).val =
      Nat.dist (finCongr hcard (πC u)).val (finCongr hcard (πC v)).val := rfl
  rw [hval]
  exact hdist.trans (hπ ▸ dist_le_layoutBandwidth (G := G) (π := π) huv)

private lemma exists_sigma_fin_equiv_fin_sum {m : ℕ} (sz : Fin m → ℕ) :
    ∃ e : (Σ c : Fin m, Fin (sz c)) ≃ Fin (∑ c : Fin m, sz c),
      ∀ (c : Fin m) (i j : Fin (sz c)),
        Nat.dist (e ⟨c, i⟩).val (e ⟨c, j⟩).val = Nat.dist i.val j.val := by
  let off : Fin m → ℕ := fun c ↦ ∑ d ∈ Finset.univ.filter (· < c), sz d
  have hoff_step : ∀ c : Fin m, off c + sz c ≤ ∑ d : Fin m, sz d := by
    intro c
    have hdisj : Disjoint (Finset.univ.filter (· < c)) {c} := by
      simp [Finset.disjoint_singleton_right]
    have hsub : Finset.univ.filter (· < c) ∪ {c} ⊆ Finset.univ := Finset.subset_univ _
    calc off c + sz c
        = ∑ d ∈ Finset.univ.filter (· < c) ∪ {c}, sz d := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ ≤ ∑ d : Fin m, sz d := Finset.sum_le_sum_of_subset hsub
  have hoff_lt : ∀ c₁ c₂ : Fin m, c₁ < c₂ → off c₁ + sz c₁ ≤ off c₂ := by
    intro c₁ c₂ hlt
    have hdisj : Disjoint (Finset.univ.filter (· < c₁)) {c₁} := by
      simp [Finset.disjoint_singleton_right]
    have hsub : Finset.univ.filter (· < c₁) ∪ {c₁} ⊆ Finset.univ.filter (· < c₂) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx ⊢
      rcases hx with hx | rfl
      · exact lt_trans hx hlt
      · exact hlt
    calc off c₁ + sz c₁
        = ∑ d ∈ Finset.univ.filter (· < c₁) ∪ {c₁}, sz d := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ ≤ off c₂ := Finset.sum_le_sum_of_subset hsub
  let f : (Σ c : Fin m, Fin (sz c)) → Fin (∑ c : Fin m, sz c) :=
    fun p ↦ ⟨off p.1 + p.2.val, by have := hoff_step p.1; have := p.2.isLt; omega⟩
  have hfinj : Function.Injective f := by
    rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
    have hval : off c₁ + i₁.val = off c₂ + i₂.val := by
      have h := congrArg Fin.val heq
      dsimp only [f] at h
      exact h
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have := hoff_lt c₁ c₂ hlt
      have := i₁.isLt
      omega
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have := hoff_lt c₂ c₁ hgt
      have := i₂.isLt
      omega
  have hcard : Fintype.card (Σ c : Fin m, Fin (sz c)) =
      Fintype.card (Fin (∑ c : Fin m, sz c)) := by
    simp [Fintype.card_sigma, Fintype.card_fin]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun c i j ↦ ?_⟩
  change Nat.dist (off c + i.val) (off c + j.val) = Nat.dist i.val j.val
  rw [Nat.dist, Nat.dist]
  omega

/-- **Fact 2 (`fact:2`, `main.tex:242-244`)**: The bandwidth of a finite graph `G` equals the
supremum of the bandwidths of its connected components. -/
theorem graphBandwidth_eq_iSup_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    graphBandwidth G = ⨆ C : G.ConnectedComponent, componentBandwidth C := by
  classical
  by_cases hV : IsEmpty V
  · have hcomp_empty : IsEmpty G.ConnectedComponent := by
      refine ⟨fun C ↦ ?_⟩
      obtain ⟨v, _⟩ := C.nonempty_supp
      exact hV.false v
    have hbw0 : graphBandwidth G = 0 := by
      have hle := graphBandwidth_le_card_sub_one G
      have hc0 : Fintype.card V = 0 := Fintype.card_eq_zero
      omega
    rw [hbw0]
    symm
    exact ciSup_of_empty _
  · rw [not_isEmpty_iff] at hV
    have hcomp_ne : Nonempty G.ConnectedComponent :=
      ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    have hcomp_fin : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    have hbdd : BddAbove (Set.range (componentBandwidth (G := G))) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm ?_ (ciSup_le fun C ↦ componentBandwidth_le_graphBandwidth G C)
    set B := ⨆ C : G.ConnectedComponent, componentBandwidth C
    let m := Fintype.card G.ConnectedComponent
    let eComp : Fin m ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
    let sz : Fin m → ℕ := fun c ↦ Fintype.card (eComp c)
    have hopt : ∀ c : Fin m,
        ∃ π : Layout (eComp c), layoutBandwidth (eComp c).toSimpleGraph π ≤ B := by
      intro c
      have hle : graphBandwidth (eComp c).toSimpleGraph ≤ B := by
        rw [← componentBandwidth_eq_graphBandwidth]
        exact le_ciSup hbdd (eComp c)
      exact graphBandwidth_le_iff_exists_layout.mp hle
    choose πComp hπComp using hopt
    obtain ⟨eBlock, heBlock⟩ := exists_sigma_fin_equiv_fin_sum sz
    let eVert : V ≃ Σ c : Fin m, eComp c :=
      { toFun := fun v ↦ ⟨eComp.symm (G.connectedComponentMk v),
          ⟨v, by
            change G.connectedComponentMk v = eComp (eComp.symm (G.connectedComponentMk v))
            simp⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
          have hc : G.connectedComponentMk v = eComp c := hv
          have hcs : eComp.symm (G.connectedComponentMk v) = c := by simp [hc]
          refine Sigma.ext hcs ?_
          subst hcs
          rfl }
    let eSigma : (Σ c : Fin m, eComp c) ≃ (Σ c : Fin m, Fin (sz c)) :=
      Equiv.sigmaCongrRight fun c ↦ πComp c
    let eTotal : V ≃ Fin (∑ c : Fin m, sz c) := (eVert.trans eSigma).trans eBlock
    have hcard : ∑ c : Fin m, sz c = Fintype.card V :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr eTotal.symm)
    let π : Layout V := eTotal.trans (finCongr hcard)
    rw [graphBandwidth_le_iff_exists_layout]
    refine ⟨π, layoutBandwidth_le_iff.mpr fun u v huv ↦ ?_⟩
    let c : Fin m := eComp.symm (G.connectedComponentMk u)
    have hcu : G.connectedComponentMk u = eComp c := by simp [c]
    have hcv : G.connectedComponentMk v = eComp c := by
      rw [← hcu]
      exact (ConnectedComponent.sound huv.reachable).symm
    let uC : eComp c := ⟨u, hcu⟩
    let vC : eComp c := ⟨v, hcv⟩
    have hpu : (π u).val = (eBlock ⟨c, πComp c uC⟩).val := rfl
    have hpv : (π v).val = (eBlock ⟨c, πComp c vC⟩).val := by
      have hveq : eVert v = ⟨c, vC⟩ := eVert.symm.injective (by simp [eVert, vC])
      simp [π, eTotal, eSigma, hveq]
    rw [hpu, hpv, heBlock c (πComp c uC) (πComp c vC)]
    exact (dist_le_layoutBandwidth (G := (eComp c).toSimpleGraph) (π := πComp c)
      (u := uC) (v := vC) huv).trans (hπComp c)

/-- **Fact 2 (`fact:2`, `main.tex:242-244`)** in `Finset.sup` form. -/
theorem graphBandwidth_eq_sup_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    graphBandwidth G = Finset.univ.sup (componentBandwidth (G := G)) := by
  rw [graphBandwidth_eq_iSup_connectedComponents]
  by_cases hne : (Finset.univ : Finset G.ConnectedComponent).Nonempty
  · have : Nonempty G.ConnectedComponent := ⟨hne.choose⟩
    have hbdd : BddAbove (Set.range (componentBandwidth (G := G))) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun C ↦ Finset.le_sup (f := componentBandwidth (G := G)) (Finset.mem_univ C)
    · exact Finset.sup_le fun C _ ↦ le_ciSup hbdd C
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty G.ConnectedComponent :=
      ⟨fun C ↦ by have := Finset.mem_univ C; rw [hne] at this; exact Finset.notMem_empty C this⟩
    rw [hne, Finset.sup_empty]
    exact ciSup_of_empty _

/-! ### Definitions 3 and 4: Partial Layouts, Compatibility, and Feasible Pairs -/

/-- Domain subtype `{k + 1, k + 2, ..., n - 1}` for right partial layouts. -/
abbrev RightPos (n k : ℕ) := {p : Fin n // k + 1 ≤ p.val}

/-- Canonical position `k + j + 1` in `RightPos n k` for `j : Fin (n - k - 1)`. -/
@[expose] def rightPos {n k : ℕ} (j : Fin (n - k - 1)) : RightPos n k :=
  ⟨⟨k + j.val + 1, by have := j.isLt; omega⟩, by dsimp; omega⟩

/-- Equivalence between `Fin (n - k - 1)` and `RightPos n k = {k + 1, ..., n - 1}`. -/
@[expose] def rightPosEquiv (n k : ℕ) : Fin (n - k - 1) ≃ RightPos n k where
  toFun := rightPos
  invFun p := ⟨p.1.val - (k + 1), by have := p.1.isLt; have := p.2; omega⟩
  left_inv j := Fin.ext (by dsimp [rightPos]; omega)
  right_inv p := Subtype.ext (Fin.ext (by dsimp [rightPos]; have := p.2; omega))

@[simp]
theorem rightPos_val {n k : ℕ} (j : Fin (n - k - 1)) :
    (rightPos j).1.val = k + j.val + 1 := rfl

@[simp]
theorem rightPosEquiv_apply {n k : ℕ} (j : Fin (n - k - 1)) :
    rightPosEquiv n k j = rightPos j := rfl

@[simp]
theorem rightPosEquiv_symm_val {n k : ℕ} (p : RightPos n k) :
    ((rightPosEquiv n k).symm p).val = p.1.val - (k + 1) := by rfl

/-- **Definition 3(i) (`definition:3`, `main.tex:251`)**: A *left partial layout* of `G` with
respect to bandwidth `k` is an injection `{0, ..., n - k - 2} ↪ V`. -/
abbrev LeftPartialLayout (V : Type*) [Fintype V] (k : ℕ) :=
  Fin (Fintype.card V - k - 1) ↪ V

/-- **Definition 3(ii) (`definition:3`, `main.tex:252`)**: A *right partial layout* of `G` with
respect to bandwidth `k` is an injection `{k + 1, ..., n - 1} ↪ V`. -/
abbrev RightPartialLayout (V : Type*) [Fintype V] (k : ℕ) :=
  RightPos (Fintype.card V) k ↪ V

/-- **Definition 3(iii) (`definition:3`, `main.tex:253`)**: A layout `π` *induces* left and right
partial layouts `L` and `R` if `π⁻¹` agrees with `L` and `R` on their domains. -/
def Induces {V : Type*} [Fintype V] {k : ℕ} (π : Layout V)
    (L : LeftPartialLayout V k) (R : RightPartialLayout V k) : Prop :=
  (∀ i : Fin (Fintype.card V - k - 1),
    π.symm ⟨i.val, by have := i.isLt; omega⟩ = L i) ∧
  (∀ p : RightPos (Fintype.card V) k, π.symm p.1 = R p)

/-- Characterization of `Induces π L R`. -/
theorem induces_iff {V : Type*} [Fintype V] {k : ℕ} {π : Layout V}
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    Induces π L R ↔
      (∀ i : Fin (Fintype.card V - k - 1),
        π.symm ⟨i.val, by have := i.isLt; omega⟩ = L i) ∧
      (∀ p : RightPos (Fintype.card V) k, π.symm p.1 = R p) :=
  Iff.rfl

/-- **Definition 3(iii) (`definition:3`, `main.tex:253`)**: `L` and `R` are *compatible* if there
exists a layout `π` inducing `L` and `R`. -/
def Compatible {V : Type*} [Fintype V] {k : ℕ}
    (L : LeftPartialLayout V k) (R : RightPartialLayout V k) : Prop :=
  ∃ π : Layout V, Induces π L R

/-- Characterization of `Compatible L R`. -/
theorem compatible_iff {V : Type*} [Fintype V] {k : ℕ}
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    Compatible L R ↔ ∃ π : Layout V, Induces π L R :=
  Iff.rfl

/-- Equivalent characterization of `Compatible` from Definition 3(iii) (`main.tex:253`): when
`⌊(n - 1)/2⌋ ≤ k`, `L` and `R` are compatible iff their images are disjoint. -/
theorem compatible_iff_disjoint_range {V : Type*} [Fintype V] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k)
    (L : LeftPartialLayout V k) (R : RightPartialLayout V k) :
    Compatible L R ↔ Disjoint (Set.range L) (Set.range R) := by
  classical
  set n := Fintype.card V
  have hdisj_dom : ∀ (i : Fin (n - k - 1)) (p : RightPos n k), i.val < p.1.val := by
    intro i p
    have hi : i.val < n - k - 1 := i.isLt
    have hp : k + 1 ≤ p.1.val := p.2
    omega
  constructor
  · rintro ⟨π, hL, hR⟩
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨p, hp⟩
    rw [← hL i, ← hR p] at hp
    have heq := π.symm.injective hp
    have hval := congrArg Fin.val heq
    have := hdisj_dom i p
    dsimp at hval
    omega
  · intro hdisj
    let outerPos : Finset (Fin n) :=
      Finset.univ.filter fun x : Fin n ↦ x.val < n - k - 1 ∨ k + 1 ≤ x.val
    let outerVert : Finset V :=
      Finset.univ.filter fun v : V ↦ v ∈ Set.range L ∨ v ∈ Set.range R
    let fOuter : outerPos → outerVert := fun x ↦
      if hx : x.1.val < n - k - 1 then
        ⟨L ⟨x.1.val, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨_, rfl⟩⟩⟩
      else
        have hge : k + 1 ≤ x.1.val := by
          have hx' := (Finset.mem_filter.mp x.2).2
          exact hx'.resolve_left hx
        ⟨R ⟨x.1, hge⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨_, rfl⟩⟩⟩
    have hfOuter_inj : Function.Injective fOuter := by
      intro x y hxy
      have hval : (fOuter x).1 = (fOuter y).1 := congrArg Subtype.val hxy
      dsimp only [fOuter] at hval
      split_ifs at hval with hx hy hy <;> dsimp only at hval
      · have h1 := congrArg Fin.val (L.injective hval)
        exact Subtype.ext (Fin.ext h1)
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hval.symm⟩)
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨_, hval.symm⟩ ⟨_, rfl⟩)
      · have h1 := congrArg Subtype.val (R.injective hval)
        exact Subtype.ext h1
    have hfOuter_surj : Function.Surjective fOuter := by
      rintro ⟨v, hv⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨i, rfl⟩ | ⟨p, rfl⟩
      · have hi : i.val < n - k - 1 := i.isLt
        let x : Fin n := ⟨i.val, by omega⟩
        have hx : x ∈ outerPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩
        refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
        simp only [fOuter, x, hi, dite_true]
      · have hp_not : ¬ p.1.val < n - k - 1 := by
          have hp := p.2; omega
        have hx : p.1 ∈ outerPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr p.2⟩
        refine ⟨⟨p.1, hx⟩, Subtype.ext ?_⟩
        simp only [fOuter, hp_not, dite_false]
    let eOuter : outerPos ≃ outerVert := Equiv.ofBijective fOuter ⟨hfOuter_inj, hfOuter_surj⟩
    have hcard_outer : outerPos.card = outerVert.card := by
      simpa using Fintype.card_congr eOuter
    have hcard_compl : outerPosᶜ.card = outerVertᶜ.card := by
      have h1 := Finset.card_add_card_compl outerPos
      have h2 := Finset.card_add_card_compl outerVert
      simp only [Fintype.card_fin] at h1 h2
      omega
    let eMid : {x : Fin n // x ∉ outerPos} ≃ {v : V // v ∉ outerVert} :=
      Fintype.equivOfCardEq (by
        have hc1 : Fintype.card {x : Fin n // x ∉ outerPos} = outerPosᶜ.card := by
          simp [Finset.card_compl, Fintype.card_subtype_compl]
        have hc2 : Fintype.card {v : V // v ∉ outerVert} = outerVertᶜ.card := by
          simp [Finset.card_compl, Fintype.card_subtype_compl]
        rw [hc1, hc2, hcard_compl])
    let g : Fin n ≃ V :=
      (Equiv.sumCompl (· ∈ outerPos)).symm.trans
        ((Equiv.sumCongr eOuter eMid).trans (Equiv.sumCompl (· ∈ outerVert)))
    refine ⟨g.symm, ?_, ?_⟩
    · intro i
      have hi : i.val < n - k - 1 := i.isLt
      let x : Fin n := ⟨i.val, by omega⟩
      have hx : x ∈ outerPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩
      change g x = L i
      simp only [g, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl, eOuter, Equiv.ofBijective_apply, fOuter, x, hi,
        dite_true]
    · intro p
      have hp_not : ¬ p.1.val < n - k - 1 := by have := p.2; omega
      let x : Fin n := p.1
      have hx : x ∈ outerPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr p.2⟩
      change g x = R p
      simp only [g, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl, eOuter, Equiv.ofBijective_apply, fOuter, x, hp_not,
        dite_false]

/-- **Definition 4 (`definition:4`, `main.tex:281-283`)**: A compatible pair `(L, R)` of left and
right partial layouts is *feasible* (w.r.t. bandwidth `k`) if every layout `π` inducing `L` and
`R` satisfies `β_π(G) ≤ k`. -/
def IsFeasiblePair {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : LeftPartialLayout V k) (R : RightPartialLayout V k) : Prop :=
  Compatible L R ∧ ∀ π : Layout V, Induces π L R → layoutBandwidth G π ≤ k

/-- Characterization of `IsFeasiblePair G k L R`. -/
theorem isFeasiblePair_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {L : LeftPartialLayout V k} {R : RightPartialLayout V k} :
    IsFeasiblePair G k L R ↔
      Compatible L R ∧ ∀ π : Layout V, Induces π L R → layoutBandwidth G π ≤ k :=
  Iff.rfl

/-! ### Candidate Sets, Distance Neighborhoods, Lower Bounds, and `blockedMap` -/

/-- Candidate right-side vertex sets `A_j` from Theorem 3.2 (`main.tex:301`): unplaced vertices
not adjacent to any `L(i)` with `i ≤ j`. -/
noncomputable def candidateSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : LeftPartialLayout V k) (j : Fin (Fintype.card V - k - 1)) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    v ∉ Set.range L ∧ ∀ i : Fin (Fintype.card V - k - 1), i ≤ j → ¬ G.Adj (L i) v

/-- Membership characterization for `candidateSet`. -/
theorem mem_candidateSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {L : LeftPartialLayout V k} {j : Fin (Fintype.card V - k - 1)} {v : V} :
    v ∈ candidateSet G k L j ↔
      v ∉ Set.range L ∧ ∀ i : Fin (Fintype.card V - k - 1), i ≤ j → ¬ G.Adj (L i) v := by
  classical
  simp [candidateSet]

/-- Ceiling division `⌈a / b⌉` on natural numbers (exact when `0 < b`). -/
@[expose] def natCeilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- For `0 < b`, `natCeilDiv a b ≤ c ↔ a ≤ b * c`. -/
theorem natCeilDiv_le_iff {a b c : ℕ} (hb : 0 < b) :
    natCeilDiv a b ≤ c ↔ a ≤ b * c := by
  unfold natCeilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  omega

/-- For `0 < b`, `c < natCeilDiv a b ↔ b * c < a`. -/
theorem lt_natCeilDiv_iff {a b c : ℕ} (hb : 0 < b) :
    c < natCeilDiv a b ↔ b * c < a := by
  rw [← not_le, ← not_le, natCeilDiv_le_iff hb]

/-- For `0 < b`, `natCeilDiv a b` equals `(a + b - 1) / b`. -/
theorem natCeilDiv_eq_add_sub_one_div {a b : ℕ} (hb : 0 < b) :
    natCeilDiv a b = (a + b - 1) / b := by
  refine le_antisymm ?_ ?_
  · rw [natCeilDiv_le_iff hb]
    have := Nat.div_add_mod (a + b - 1) b
    have := Nat.mod_lt (a + b - 1) hb
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have h := (natCeilDiv_le_iff hb).mp (le_rfl : natCeilDiv a b ≤ natCeilDiv a b)
    omega

/-- For `0 < b`, `natCeilDiv a b` equals `Nat.ceil ((a : ℚ) / b)`. -/
theorem natCeilDiv_eq_ceil_rat {a b : ℕ} (hb : 0 < b) :
    natCeilDiv a b = Nat.ceil ((a : ℚ) / b) := by
  refine le_antisymm ?_ ?_
  · rw [natCeilDiv_le_iff hb]
    have hq : ((a : ℚ) / b) ≤ (Nat.ceil ((a : ℚ) / b) : ℚ) := Nat.le_ceil _
    have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
    have hmul : (a : ℚ) ≤ (b : ℚ) * (Nat.ceil ((a : ℚ) / b) : ℚ) := by
      have := (div_le_iff₀ hb_pos).mp hq
      linarith
    exact_mod_cast hmul
  · rw [Nat.ceil_le]
    have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb_pos]
    have hle : a ≤ b * natCeilDiv a b := (natCeilDiv_le_iff hb).mp le_rfl
    have hq : (a : ℚ) ≤ (b : ℚ) * (natCeilDiv a b : ℚ) := by exact_mod_cast hle
    linarith

/-- The `k`-hop neighborhood `N_{G,k}(v)` (`main.tex:220`): vertices at shortest-path distance
between `1` and `k` from `v`. -/
noncomputable def kHopNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ (1 : ℕ∞) ≤ G.edist v u ∧ G.edist v u ≤ k

/-- Membership characterization for `kHopNeighborhood`. -/
theorem mem_kHopNeighborhood {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v u : V} {k : ℕ} :
    u ∈ kHopNeighborhood G v k ↔ (1 : ℕ∞) ≤ G.edist v u ∧ G.edist v u ≤ k := by
  classical
  simp [kHopNeighborhood]

/-- Distance characterization of `kHopNeighborhood` in terms of `G.Reachable` and `G.dist`. -/
theorem mem_kHopNeighborhood_iff_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v u : V} {k : ℕ} :
    u ∈ kHopNeighborhood G v k ↔ G.Reachable v u ∧ 1 ≤ G.dist v u ∧ G.dist v u ≤ k := by
  rw [mem_kHopNeighborhood]
  constructor
  · rintro ⟨h1, hk⟩
    have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hk
    have hreach : G.Reachable v u := SimpleGraph.edist_ne_top_iff_reachable.mp hne
    have hed : G.edist v u = (G.dist v u : ℕ∞) := by
      rw [SimpleGraph.dist, ENat.natCast_toNat hne]
    rw [hed] at h1 hk
    exact ⟨hreach, Nat.cast_le.mp h1, Nat.cast_le.mp hk⟩
  · rintro ⟨hreach, h1, hk⟩
    have hne : G.edist v u ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    have hed : G.edist v u = (G.dist v u : ℕ∞) := by
      rw [SimpleGraph.dist, ENat.natCast_toNat hne]
    rw [hed]
    exact ⟨Nat.cast_le.mpr h1, Nat.cast_le.mpr hk⟩

/-- The eccentricity `ε_G(v)` (`main.tex:220`): maximum shortest-path distance from `v` to any
reachable vertex in `G` (`0` if `v` is isolated). -/
noncomputable def eccentricity {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Finset.univ.sup (G.dist v)

/-- Every vertex has `G.dist v u ≤ eccentricity G v`. -/
theorem dist_le_eccentricity {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    G.dist v u ≤ eccentricity G v :=
  Finset.le_sup (f := G.dist v) (Finset.mem_univ u)

/-- Upper-bound characterization of `eccentricity G v`. -/
theorem eccentricity_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {m : ℕ} :
    eccentricity G v ≤ m ↔ ∀ u : V, G.dist v u ≤ m := by
  unfold eccentricity
  simp

/-- Per-vertex `α` contribution `max_{1 ≤ k ≤ ε_G(v)} ⌈|N_{G,k}(v)| / (2k)⌉`. -/
noncomputable def alphaVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.Icc 1 (eccentricity G v)).sup fun k ↦
    natCeilDiv (kHopNeighborhood G v k).card (2 * k)

/-- Upper-bound characterization of `alphaVertex G v`. -/
theorem alphaVertex_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {m : ℕ} :
    alphaVertex G v ≤ m ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ eccentricity G v →
        natCeilDiv (kHopNeighborhood G v k).card (2 * k) ≤ m := by
  unfold alphaVertex
  simp [Finset.mem_Icc]

/-- Lower-bound witness for `alphaVertex G v` at any `1 ≤ k ≤ ε_G(v)`. -/
theorem le_alphaVertex_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hke : k ≤ eccentricity G v) :
    natCeilDiv (kHopNeighborhood G v k).card (2 * k) ≤ alphaVertex G v :=
  Finset.le_sup (f := fun j ↦ natCeilDiv (kHopNeighborhood G v j).card (2 * j))
    (Finset.mem_Icc.mpr ⟨hk1, hke⟩)

/-- Per-vertex `γ` contribution `max_{1 ≤ k ≤ ε_G(v)} ⌈|N_{G,k}(v)| / k⌉`. -/
noncomputable def gammaVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.Icc 1 (eccentricity G v)).sup fun k ↦
    natCeilDiv (kHopNeighborhood G v k).card k

/-- Upper-bound characterization of `gammaVertex G v`. -/
theorem gammaVertex_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {m : ℕ} :
    gammaVertex G v ≤ m ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ eccentricity G v →
        natCeilDiv (kHopNeighborhood G v k).card k ≤ m := by
  unfold gammaVertex
  simp [Finset.mem_Icc]

/-- Lower-bound witness for `gammaVertex G v` at any `1 ≤ k ≤ ε_G(v)`. -/
theorem le_gammaVertex_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {k : ℕ}
    (hk1 : 1 ≤ k) (hke : k ≤ eccentricity G v) :
    natCeilDiv (kHopNeighborhood G v k).card k ≤ gammaVertex G v :=
  Finset.le_sup (f := fun j ↦ natCeilDiv (kHopNeighborhood G v j).card j)
    (Finset.mem_Icc.mpr ⟨hk1, hke⟩)

/-- Bandwidth lower bound `α(G)` from Proposition 3.4 (`main.tex:336`). -/
noncomputable def alphaBound {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (alphaVertex G)

/-- Upper-bound characterization of `alphaBound G`. -/
theorem alphaBound_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    alphaBound G ≤ m ↔ ∀ v : V, alphaVertex G v ≤ m := by
  unfold alphaBound
  simp

/-- Bandwidth lower bound `γ(G)` from Proposition 3.4 (`main.tex:336`). -/
noncomputable def gammaBound {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.inf' h (gammaVertex G)
  else 0

/-- For an empty vertex set, `gammaBound G = 0`. -/
theorem gammaBound_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    gammaBound G = 0 := by
  unfold gammaBound
  simp

/-- For a nonempty vertex set, `gammaBound G` is the minimum of `gammaVertex G v` over all `v`. -/
theorem gammaBound_eq_inf' {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    gammaBound G = Finset.univ.inf' Finset.univ_nonempty (gammaVertex G) := by
  simp [gammaBound]

/-- For every vertex `v`, `alphaVertex G v ≤ alphaBound G`. -/
theorem alphaVertex_le_alphaBound {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    alphaVertex G v ≤ alphaBound G :=
  Finset.le_sup (f := alphaVertex G) (Finset.mem_univ v)

/-- For every vertex `v`, `gammaBound G ≤ gammaVertex G v`. -/
theorem gammaBound_le_gammaVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    gammaBound G ≤ gammaVertex G v := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  unfold gammaBound
  split_ifs
  exact Finset.inf'_le (f := gammaVertex G) (Finset.mem_univ v)

/-- `blockedMap[v]` from Section 4 (`main.tex:363`) and Algorithm 1 (`main.tex:425`): the minimum
index `i < n - k - 1` such that `L(i)` is adjacent to `v`, or `⊤` (`∞`) if none exists. -/
noncomputable def blockedMap {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : LeftPartialLayout V k) (v : V) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ i : Fin (Fintype.card V - k - 1), x = (i.val : ℕ∞) ∧ G.Adj (L i) v}

/-- `blockedMap G k L v ≤ j` iff there exists `i ≤ j` such that `{L(i), v} ∈ E(G)`. -/
theorem blockedMap_le_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {L : LeftPartialLayout V k}
    {v : V} {j : ℕ} :
    blockedMap G k L v ≤ (j : ℕ∞) ↔
      ∃ i : Fin (Fintype.card V - k - 1), i.val ≤ j ∧ G.Adj (L i) v := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hgt : ((j + 1 : ℕ) : ℕ∞) ≤ blockedMap G k L v := by
      refine le_sInf ?_
      rintro _ ⟨i, rfl, hadj⟩
      have hji : j < i.val := not_le.mp fun hi ↦ hno i hi hadj
      exact Nat.cast_le.mpr (by omega)
    have hcontr : ((j + 1 : ℕ) : ℕ∞) ≤ (j : ℕ∞) := hgt.trans hle
    have := Nat.cast_le.mp hcontr
    omega
  · rintro ⟨i, hij, hadj⟩
    refine le_trans ?_ (Nat.cast_le.mpr hij)
    exact sInf_le ⟨i, rfl, hadj⟩

/-- The set `V' = V \ im(L)` of unplaced vertices relative to left partial layout `L`. -/
noncomputable def unplacedFinset {V : Type*} [Fintype V] {k : ℕ}
    (L : LeftPartialLayout V k) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ v ∉ Set.range L

/-- Membership characterization for `unplacedFinset`. -/
theorem mem_unplacedFinset {V : Type*} [Fintype V] {k : ℕ}
    {L : LeftPartialLayout V k} {v : V} :
    v ∈ unplacedFinset L ↔ v ∉ Set.range L := by
  classical
  simp [unplacedFinset]

/-- The set `{v ∈ V \ im(L) : blockedMap[v] ≤ j}` from Section 4 (`main.tex:364, 387`). -/
noncomputable def blockedLeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : LeftPartialLayout V k) (j : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ v ∉ Set.range L ∧ blockedMap G k L v ≤ j

/-- Membership characterization for `blockedLeFinset`. -/
theorem mem_blockedLeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {L : LeftPartialLayout V k} {j : ℕ} {v : V} :
    v ∈ blockedLeFinset G k L j ↔ v ∉ Set.range L ∧ blockedMap G k L v ≤ j := by
  classical
  simp [blockedLeFinset]

/-- `arr` is a valid `blockedArr` for `(G, k, L)` (`main.tex:363, 430`): a duplicate-free list of
all vertices in `V \ im(L)` sorted in nondecreasing order of `blockedMap`. -/
structure IsBlockedArr {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : LeftPartialLayout V k) (arr : List V) : Prop where
  /-- Every vertex appears at most once in `blockedArr`. -/
  nodup : arr.Nodup
  /-- The elements of `blockedArr` are precisely the unplaced vertices `V \ im(L)`. -/
  mem_iff : ∀ v : V, v ∈ arr ↔ v ∉ Set.range L
  /-- `blockedArr` is sorted in nondecreasing order of `blockedMap`. -/
  pairwise : arr.Pairwise fun u v ↦ blockedMap G k L u ≤ blockedMap G k L v

end Papers.arxiv_2602_01755
