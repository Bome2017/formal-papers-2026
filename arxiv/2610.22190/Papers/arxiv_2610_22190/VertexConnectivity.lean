module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2610_22190.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Vertex Connectivity Bound for GHZ Graphs

This module establishes the vertex connectivity convention $\kappa(G)$, the separator-based
matching index bound $\mu(G) \le 2^{|T|-1} + |E(G[T])|$, and the vertex-connectivity bound
$\mu(G) \le 2^{\kappa(G)-1} + \binom{\kappa(G)}{2}$ for connected simple graphs on at least four
vertices, following Sections 1 and 5 of L. Sunil Chandran and Rishikesh Gajjala,
"Connectivity Bounds for GHZ Graphs" (arXiv:2610.22190v1).

## Main declarations

* `paperVertexConn`: the vertex connectivity $\kappa(G)$ of a simple graph, with
  `paperVertexConn_def`, `paperVertexConn_top`, `paperVertexConn_of_not_connected`, and
  `exists_separator_of_not_complete`.
* `vertex_conn_strong_version`: for a finite connected simple graph `G` and any vertex separator
  `T`, $\mu(G) \le 2^{|T|-1} + |E(G[T])|$.
* `matchingIndex_le_two_pow_sub_one_add_choose`: specialization of `vertex_conn_strong_version`
  to a vertex separator of size `paperVertexConn G`.
* `thm_vertex_connectivity`: for every finite connected simple graph `G` with $|V(G)| \ge 4$,
  $\mu(G) \le 2^{\kappa(G)-1} + \binom{\kappa(G)}{2}$.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u v

/-! ### 1. Vertex Connectivity Convention -/

section VertexConnDef

/-- The vertex connectivity $\kappa(G)$ of a simple graph, following the convention
$\kappa(K_n) = n - 1$ and $\kappa(G) = 0$ for disconnected graphs. -/
noncomputable def paperVertexConn {V : Type u} (G : SimpleGraph V) : ℕ :=
  G.vertexConnectivity.toNat

/-- Definitional unfolding of `paperVertexConn`. -/
theorem paperVertexConn_def {V : Type u} (G : SimpleGraph V) :
    paperVertexConn G = G.vertexConnectivity.toNat := by rfl

/-- For a complete graph on a finite vertex type, `paperVertexConn ⊤ = Fintype.card V - 1`. -/
@[simp]
theorem paperVertexConn_top {V : Type u} [Fintype V] :
    paperVertexConn (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  rw [paperVertexConn_def, SimpleGraph.vertexConnectivity_top, ENat.card_eq_coe_fintype_card]
  cases h : Fintype.card V with
  | zero => simp
  | succ n => simp

/-- Every disconnected simple graph has `paperVertexConn G = 0`. -/
@[simp]
theorem paperVertexConn_of_not_connected {V : Type u} (G : SimpleGraph V)
    (h : ¬ G.Connected) : paperVertexConn G = 0 := by
  rw [paperVertexConn_def]
  cases isEmpty_or_nonempty V
  · simp
  · have hnot : ¬ G.IsVertexConnected 1 := fun h1 ↦ h (h1.connected one_ne_zero)
    have hlt : G.vertexConnectivity < 1 :=
      lt_of_not_ge ((G.isVertexConnected_iff_le_vertexConnectivity 1).not.1 hnot)
    have hzero : G.vertexConnectivity = 0 := Order.lt_one_iff.1 hlt
    simp [hzero]

/-- Every finite connected non-complete simple graph admits a vertex separator `T` of size
`paperVertexConn G` with `1 ≤ T.card`. -/
theorem exists_separator_of_not_complete {V : Type u} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (hne_top : G ≠ ⊤) :
    ∃ T : Finset V, T.card = paperVertexConn G ∧ 1 ≤ T.card ∧
      ¬ (G.induce (Tᶜ : Set V)).Preconnected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hconn.nonempty
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne_top
    ext u v
    exact ⟨fun h ↦ h.ne, fun h ↦ hall u v h⟩
  obtain ⟨u, v, huv, hadj⟩ := hex
  let sFin : Finset V := Finset.univ \ {u, v}
  have hu_not : u ∉ (sFin : Set V) := by simp [sFin]
  have hv_not : v ∉ (sFin : Set V) := by simp [sFin]
  have hnot_pre : ¬ (G.induce (sFin : Set V)ᶜ).Preconnected := by
    intro hpre
    obtain ⟨p⟩ := hpre ⟨u, hu_not⟩ ⟨v, hv_not⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ huw _ =>
      have hw : w.1 = u ∨ w.1 = v := by
        have hw' := w.2
        simp only [sFin, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert,
          Finset.coe_singleton, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and,
          not_not] at hw'
        exact hw'
      rcases hw with hwu | hwv
      · exact G.ne_of_adj huw hwu.symm
      · exact hadj (hwv ▸ huw)
  have hsFin_card : sFin.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, Finset.card_pair huv]
  have hcard_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  have hs_encard : (sFin : Set V).encard < ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, hsFin_card, Nat.cast_lt]
    omega
  have hnot_vc : ¬ G.IsVertexConnected (Fintype.card V - 1) := fun hvc ↦
    hnot_pre ((SimpleGraph.isVertexConnected_iff.1 hvc).2 hs_encard)
  let k : ℕ := paperVertexConn G
  have hk_eq : (k : ℕ∞) = G.vertexConnectivity := ENat.natCast_toNat G.vertexConnectivity_ne_top
  have hk_vc : G.IsVertexConnected k :=
    (G.isVertexConnected_iff_le_vertexConnectivity k).2 hk_eq.le
  have hk_lt : k < Fintype.card V - 1 := by
    by_contra! hge
    exact hnot_vc ((G.isVertexConnected_iff_le_vertexConnectivity _).2
      (hk_eq ▸ Nat.cast_le.2 hge))
  have hnot_vc1 : ¬ G.IsVertexConnected (k + 1) := by
    rw [show (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) from (Nat.cast_add_one k).symm,
      G.isVertexConnected_iff_le_vertexConnectivity, ← hk_eq, Nat.cast_le]
    omega
  have hcard_le1 : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : (k + 1) + 1 ≤ Fintype.card V)
  obtain ⟨TSet, hTSet_card, hTSet_sep⟩ :
      ∃ TSet : Set V, TSet.encard < ((k + 1 : ℕ) : ℕ∞) ∧ ¬ (G.induce TSetᶜ).Preconnected := by
    have h := (SimpleGraph.isVertexConnected_iff (G := G) (k := k + 1)).not.1 hnot_vc1
    push Not at h
    exact h hcard_le1
  have hTSet_fin : TSet.Finite := Set.toFinite TSet
  let T : Finset V := hTSet_fin.toFinset
  have hT_coe : (T : Set V) = TSet := Set.Finite.coe_toFinset hTSet_fin
  have hT_le : T.card ≤ k := by
    have h1 : (T.card : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, hT_coe]
    exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 h1)
  have hT_ge : k ≤ T.card := by
    by_contra! hlt
    have h1 : TSet.encard < (k : ℕ∞) := by
      rw [← hT_coe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
      exact hlt
    exact hTSet_sep ((SimpleGraph.isVertexConnected_iff.1 hk_vc).2 h1)
  have hT_eq : T.card = k := le_antisymm hT_le hT_ge
  have hT_pos : 1 ≤ T.card := by
    by_contra! hzero
    have hTe : T = ∅ := Finset.card_eq_zero.1 (by omega)
    have hTSet_e : TSet = ∅ := by rw [← hT_coe, hTe, Finset.coe_empty]
    apply hTSet_sep
    intro a b
    obtain ⟨p⟩ := hconn.preconnected a.1 b.1
    exact ⟨p.induce TSetᶜ fun z _ ↦ by simp [hTSet_e]⟩
  exact ⟨T, hT_eq, hT_pos, by rwa [hT_coe]⟩

end VertexConnDef

/-! ### 2. Separator Matching Index Bound -/

section SeparatorBound

private theorem even_ncard_of_isPerfectMatching {V : Type u} {E : Type v}
    (G : Graph V E) [G.Loopless] [Finite V(G)] {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    Even V(G).ncard := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  let partner : V(G) → V(G) := fun v ↦
    let hinc := (Classical.choose_spec (hM.existsUnique_inc v)).1.2
    ⟨hinc.other, hinc.inc_other.vertex_mem⟩
  have hinv : Function.Involutive partner := fun v ↦ Subtype.ext <| by
    let e := Classical.choose (hM.existsUnique_inc v)
    have heM : e ∈ M := (Classical.choose_spec (hM.existsUnique_inc v)).1.1
    have hinc : G.Inc e.1 v.1 := (Classical.choose_spec (hM.existsUnique_inc v)).1.2
    have hl : G.IsLink e.1 v.1 (partner v).1 := hinc.isLink_other
    have heq : Classical.choose (hM.existsUnique_inc (partner v)) = e :=
      (hM.existsUnique_inc (partner v)).unique
        (Classical.choose_spec (hM.existsUnique_inc (partner v))).1 ⟨heM, hl.inc_right⟩
    have hl2 : G.IsLink (Classical.choose (hM.existsUnique_inc (partner v))).1
        (partner v).1 (partner (partner v)).1 :=
      (Classical.choose_spec (hM.existsUnique_inc (partner v))).1.2.isLink_other
    rw [heq] at hl2
    exact hl2.right_unique hl.symm
  have hnf : ∀ v : V(G), partner v ≠ v := fun v hv ↦ by
    let e := Classical.choose (hM.existsUnique_inc v)
    have hl : G.IsLink e.1 v.1 (partner v).1 :=
      (Classical.choose_spec (hM.existsUnique_inc v)).1.2.isLink_other
    have hvp : (partner v).1 = v.1 := congrArg Subtype.val hv
    rw [hvp] at hl
    exact G.not_isLoopAt e.1 v.1 hl
  let eV : V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)
  let σ : Fin (Fintype.card V(G)) → Fin (Fintype.card V(G)) := fun i ↦ eV (partner (eV.symm i))
  have hσ_inv : Function.Involutive σ := fun i ↦ by
    simp [σ, hinv (eV.symm i)]
  have hσ_nf : ∀ i, σ i ≠ i := fun i hi ↦ by
    apply hnf (eV.symm i)
    exact eV.injective (by simpa [σ] using hi)
  let A := Finset.univ.filter (fun i : Fin (Fintype.card V(G)) ↦ i < σ i)
  let B := Finset.univ.filter (fun i : Fin (Fintype.card V(G)) ↦ σ i < i)
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hσ_inv i]
    · intro i₁ _ i₂ _ h
      exact hσ_inv.injective h
    · intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ j, ?_, hσ_inv j⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hσ_inv j]
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.2 fun i hiA hiB ↦ ?_
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    exact lt_asymm hiA hiB
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i (σ i) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd heq.symm (hσ_nf i)
    · exact Or.inr hgt
  have hcard : Fintype.card V(G) = 2 * A.card := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, ← hAB_card, ← two_mul] at h1
    exact h1
  rw [← Set.ncard_coe, Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  exact ⟨A.card, two_mul A.card⟩

private theorem card_powerset_filter_even_add {V : Type u}
    (T : Finset V) (hT : T.Nonempty) (m : ℕ) :
    (T.powerset.filter (fun J ↦ Even (m + J.card))).card = 2 ^ (T.card - 1) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  let φ : Finset V → Finset V := fun J ↦ if t₀ ∈ J then J.erase t₀ else insert t₀ J
  have hφ_inv : ∀ J, φ (φ J) = J := fun J ↦ by
    by_cases h : t₀ ∈ J
    · simp [φ, h, Finset.insert_erase h]
    · simp [φ, h, Finset.erase_insert h]
  have hφ_sub : ∀ J ⊆ T, φ J ⊆ T := fun J hJT ↦ by
    by_cases h : t₀ ∈ J
    · simpa [φ, h] using (Finset.erase_subset t₀ J).trans hJT
    · simpa [φ, h] using Finset.insert_subset ht₀ hJT
  have hφ_even : ∀ J, Even (m + (φ J).card) ↔ ¬ Even (m + J.card) := fun J ↦ by
    by_cases h : t₀ ∈ J
    · have hc : (φ J).card + 1 = J.card := by
        dsimp [φ]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        exact Finset.card_erase_add_one h
      rw [← hc, ← add_assoc, Nat.even_add_one, not_not]
    · have hc : (φ J).card = J.card + 1 := by
        dsimp [φ]
        rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
        exact Finset.card_insert_of_notMem h
      rw [hc, ← add_assoc, Nat.even_add_one]
  let T1 := T.powerset.filter (fun J ↦ Even (m + J.card))
  let T2 := T.powerset.filter (fun J ↦ ¬ Even (m + J.card))
  have hbij : T1.card = T2.card := by
    refine Finset.card_bij (fun J _ ↦ φ J) ?_ ?_ ?_
    · intro J hJ
      simp only [T1, T2, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact ⟨hφ_sub J hJ.1, fun hev ↦ (hφ_even J).1 hev hJ.2⟩
    · intro J₁ _ J₂ _ h
      have h' := congrArg φ h
      rwa [hφ_inv, hφ_inv] at h'
    · intro K hK
      simp only [T2, Finset.mem_filter, Finset.mem_powerset] at hK
      refine ⟨φ K, ?_, hφ_inv K⟩
      simp only [T1, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hφ_sub K hK.1, (hφ_even K).2 hK.2⟩
  have hdisj : Disjoint T1 T2 :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
  have hunion : T1 ∪ T2 = T.powerset := by
    ext J
    simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
    by_cases h : Even (m + J.card) <;> simp [h]
  set p := 2 ^ (T.card - 1)
  have hsum : T1.card + T2.card = 2 * p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
    have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨t₀, ht₀⟩
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  change T1.card = p
  omega

/-- Strong separator bound: for a finite connected simple graph `G` and any vertex separator `T`,
`G.matchingIndex ≤ 2 ^ (T.card - 1) + (G.induce (T : Set V)).edgeFinset.card`. -/
theorem vertex_conn_strong_version {V : Type u} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V)
    [Fintype (G.induce (T : Set V)).edgeSet]
    (hsep : ¬ (G.induce (Tᶜ : Set V)).Preconnected) :
    G.matchingIndex ≤ 2 ^ (T.card - 1) + (G.induce (T : Set V)).edgeFinset.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Step 1: Pass to the multigraph `H := Graph.ofSimpleGraph G`.
  let H : Graph V (Sym2 V) := Graph.ofSimpleGraph G
  have : H.Loopless := ⟨fun _ _ hx ↦ by simp [H] at hx⟩
  have : Finite V(H) := Finite.of_fintype _
  have : Finite E(H) := Finite.of_fintype _
  -- Step 2: Split `Tᶜ` into a component `S` and its complement `S'`.
  obtain ⟨x', y', hxy⟩ : ∃ x' y' : (Tᶜ : Set V), ¬ (G.induce (Tᶜ : Set V)).Reachable x' y' := by
    by_contra! hall
    exact hsep hall
  let x : V := x'.1
  have hx : x ∉ T := x'.2
  let y : V := y'.1
  have hy : y ∉ T := y'.2
  let S : Set V := {z : V | ∃ hz : z ∉ T, (G.induce (Tᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
  let S' : Set V := (Tᶜ : Set V) \ S
  have hxS : x ∈ S := ⟨hx, SimpleGraph.Reachable.refl _⟩
  have hyS' : y ∈ S' := ⟨hy, fun ⟨_, hr⟩ ↦ hxy hr⟩
  have hdisj_ST : Disjoint S (T : Set V) :=
    Set.disjoint_left.2 fun _ ⟨hz, _⟩ hzT ↦ hz hzT
  have hdisj_S'T : Disjoint S' (T : Set V) :=
    Set.disjoint_left.2 fun _ hz hzT ↦ hz.1 hzT
  have hdisj_SS' : Disjoint S S' :=
    Set.disjoint_left.2 fun _ hzS hzS' ↦ hzS'.2 hzS
  have huniv_part : S ∪ S' ∪ (T : Set V) = Set.univ := by
    ext z
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    by_cases hzT : z ∈ T
    · exact Or.inr hzT
    · by_cases hzS : z ∈ S
      · exact Or.inl (Or.inl hzS)
      · exact Or.inl (Or.inr ⟨hzT, hzS⟩)
  have hno_SS' : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S' → False := by
    intro u v hadj ⟨huT, hru⟩ ⟨hvT, hvNotS⟩
    have hadj_ind : (G.induce (Tᶜ : Set V)).Adj ⟨u, huT⟩ ⟨v, hvT⟩ := hadj
    exact hvNotS ⟨hvT, hru.trans hadj_ind.reachable⟩
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    apply hxy
    obtain ⟨p⟩ := hconn.preconnected x y
    exact ⟨p.induce (Tᶜ : Set V) fun z _ ↦ by simp [hTe]⟩
  -- Step 3: Assume for contradiction that `G.matchingIndex` exceeds the bound.
  by_contra! hgt
  rw [SimpleGraph.matchingIndex_def] at hgt
  obtain ⟨c, w, hghz, hc⟩ := H.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  -- Step 4: Count feasible monochromatic colors avoiding edges inside `T`.
  let Colors : Set ℕ := {i : ℕ | (H.matchingsOfColoring c (fun _ ↦ i)).Nonempty}
  have hColors_fin : Colors.Finite := by
    refine ((H.finite_feasibleMonochromaticColorings c).image
      (fun vc : V(H) → ℕ ↦ vc ⟨x, trivial⟩)).subset ?_
    intro i hi
    exact ⟨fun _ ↦ i, (H.mem_feasibleMonochromaticColorings_iff c _).2
      ⟨hi, Graph.isMonochromaticColoring_const _ i⟩, rfl⟩
  have hColors_ncard : Colors.ncard = H.matchingIndex := by
    rw [← hc, H.ghzDimension_eq_ncard_colors c ⟨x, trivial⟩]
  let fEmb : Sym2 ↥T ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let T_edges : Finset (Sym2 V) := (G.induce (T : Set V)).edgeFinset.map fEmb
  have hT_edges_card : T_edges.card = (G.induce (T : Set V)).edgeFinset.card :=
    Finset.card_map fEmb
  let BadColors : Finset ℕ := T_edges.image c
  have hBad_card : BadColors.card ≤ (G.induce (T : Set V)).edgeFinset.card :=
    (Finset.card_image_le).trans hT_edges_card.le
  let GoodColors : Finset ℕ := hColors_fin.toFinset \ BadColors
  set p := 2 ^ (T.card - 1)
  have hGood_card : p + 1 ≤ GoodColors.card := by
    have h1 := Finset.card_sdiff_add_card_inter hColors_fin.toFinset BadColors
    have h2 : (hColors_fin.toFinset ∩ BadColors).card ≤ BadColors.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : hColors_fin.toFinset.card = H.matchingIndex := by
      rw [← hColors_ncard, Set.ncard_eq_toFinset_card Colors hColors_fin]
    change p + 1 ≤ (hColors_fin.toFinset \ BadColors).card
    change p + #(G.induce (T : Set V)).edgeFinset < H.matchingIndex at hgt
    omega
  -- Step 5: Set up the balanced subsets `𝒯` of `T` and decompose matchings for each good color.
  have hS_fin : S.Finite := Set.toFinite S
  let SFin : Finset V := hS_fin.toFinset
  have hSFin : (SFin : Set V) = S := Set.Finite.coe_toFinset hS_fin
  let 𝒯 : Finset (Finset V) := T.powerset.filter (fun J ↦ Even (SFin.card + J.card))
  have h𝒯_card : 𝒯.card = p :=
    card_powerset_filter_even_add T hT_ne SFin.card
  let A : Finset V → Set V := fun J ↦ S ∪ (J : Set V)
  let B : Finset V → Set V := fun J ↦ S' ∪ ((T \ J : Finset V) : Set V)
  have hAB_disj : ∀ J ⊆ T, Disjoint (A J) (B J) := by
    intro J hJT
    refine Set.disjoint_left.2 fun z hzA hzB ↦ ?_
    rcases hzA with hzS | hzJ <;> rcases hzB with hzS' | hzTJ
    · exact hdisj_SS'.notMem_of_mem_left hzS hzS'
    · exact hdisj_ST.notMem_of_mem_left hzS
        (Finset.mem_coe.2 (Finset.sdiff_subset (Finset.mem_coe.1 hzTJ)))
    · exact hdisj_S'T.notMem_of_mem_left hzS' (Finset.mem_coe.2 (hJT (Finset.mem_coe.1 hzJ)))
    · have hzJ' := Finset.mem_coe.1 hzJ
      have hzTJ' := Finset.mem_coe.1 hzTJ
      exact (Finset.mem_sdiff.1 hzTJ').2 hzJ'
  have hAB_union : ∀ J ⊆ T, A J ∪ B J = V(H) := by
    intro J hJT
    ext z
    change z ∈ A J ∪ B J ↔ z ∈ (Set.univ : Set V)
    simp only [A, B, Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    by_cases hzT : z ∈ T
    · by_cases hzJ : z ∈ J
      · exact Or.inl (Or.inr hzJ)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨hzT, hzJ⟩))
    · by_cases hzS : z ∈ S
      · exact Or.inl (Or.inl hzS)
      · exact Or.inr (Or.inl ⟨hzT, hzS⟩)
  have hno_T_edge : ∀ {i : ℕ}, i ∈ GoodColors → ∀ {e : Sym2 V} {u v : V},
      H.IsLink e u v → u ∈ T → v ∈ T → c e ≠ i := by
    intro i hi e u v huv huT hvT hcei
    have hi_not_bad : i ∉ BadColors := (Finset.mem_sdiff.1 hi).2
    apply hi_not_bad
    refine Finset.mem_image.2 ⟨e, ?_, hcei⟩
    rw [Graph.ofSimpleGraph_isLink] at huv
    obtain ⟨heq, hadj⟩ := huv
    refine Finset.mem_map.2 ⟨s((⟨u, huT⟩ : ↥T), ⟨v, hvT⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (SimpleGraph.mem_edgeSet G).1 (heq ▸ hadj)
    · simp [fEmb, heq]
  -- For each good color `i`, find `J_i ∈ 𝒯` with `a_i(J_i) * b_i(J_i) ≠ 0`.
  have hex_J : ∀ i ∈ GoodColors, ∃ J ∈ 𝒯,
      inducedColoringWeight H c w (A J) i * inducedColoringWeight H c w (B J) i ≠ 0 := by
    intro i hi
    have hi_col : i ∈ Colors := (Set.Finite.mem_toFinset hColors_fin).1 (Finset.mem_sdiff.1 hi).1
    let jMap : Set E(H) → Finset V :=
      fun M ↦ T.filter (fun t ↦ ∃ e ∈ M, ∃ s ∈ S, H.IsLink e.1 t s)
    have hjMap_sub : ∀ M, jMap M ⊆ T := fun M ↦ Finset.filter_subset _ T
    -- Helper: for any `M ∈ H.matchingsOfColoring c (fun _ ↦ i)` and `J := jMap M`,
    -- every edge of `M` lies inside `A J` or inside `B J`.
    have hedge_part : ∀ {M : Set E(H)}, M ∈ H.matchingsOfColoring c (fun _ ↦ i) →
        ∀ {e : E(H)}, e ∈ M →
          e.1 ∈ E(H.induce (A (jMap M))) ∨ e.1 ∈ E(H.induce (B (jMap M))) := by
      intro M hM e heM
      have hM' := (H.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
      have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
      obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet e.2
      have hcei : c e.1 = i := by
        obtain ⟨f, hfM, hfu, hfc⟩ := hM'.2 ⟨u, trivial⟩
        exact congrArg (fun g : E(H) ↦ c g.1) (hmatch.eq_of_inc heM hfM huv.inc_left hfu)
          |>.trans hfc
      have hadj : G.Adj u v := by
        have huv' := huv
        rw [Graph.ofSimpleGraph_isLink] at huv'
        exact (SimpleGraph.mem_edgeSet G).1 (huv'.1 ▸ huv'.2)
      have hmem_ind : ∀ {X : Set V}, u ∈ X → v ∈ X → e.1 ∈ E(H.induce X) := fun huX hvX ↦ by
        rw [Graph.edgeSet_induce]
        exact ⟨u, v, huv, huX, hvX⟩
      by_cases huT : u ∈ T
      · have hv_notT : v ∉ T := fun hvT ↦ hno_T_edge hi huv huT hvT hcei
        by_cases hvS : v ∈ S
        · have huJ : u ∈ jMap M := Finset.mem_filter.2 ⟨huT, e, heM, v, hvS, huv⟩
          exact Or.inl (hmem_ind (Or.inr (Finset.mem_coe.2 huJ)) (Or.inl hvS))
        · have hvS' : v ∈ S' := ⟨hv_notT, hvS⟩
          have hu_notJ : u ∉ jMap M := by
            intro huJ
            obtain ⟨_, f, hfM, s, hsS, hfs⟩ := Finset.mem_filter.1 huJ
            have hef : e = f := hmatch.eq_of_inc heM hfM huv.inc_left hfs.inc_left
            have hvs : v = s := huv.right_unique (hef ▸ hfs)
            exact hvS (hvs ▸ hsS)
          have huTJ : u ∈ T \ jMap M := Finset.mem_sdiff.2 ⟨huT, hu_notJ⟩
          exact Or.inr (hmem_ind (Or.inr (Finset.mem_coe.2 huTJ)) (Or.inl hvS'))
      · by_cases hvT : v ∈ T
        · by_cases huS : u ∈ S
          · have hvJ : v ∈ jMap M := Finset.mem_filter.2 ⟨hvT, e, heM, u, huS, huv.symm⟩
            exact Or.inl (hmem_ind (Or.inl huS) (Or.inr (Finset.mem_coe.2 hvJ)))
          · have huS' : u ∈ S' := ⟨huT, huS⟩
            have hv_notJ : v ∉ jMap M := by
              intro hvJ
              obtain ⟨_, f, hfM, s, hsS, hfs⟩ := Finset.mem_filter.1 hvJ
              have hef : e = f := hmatch.eq_of_inc heM hfM huv.inc_right hfs.inc_left
              have hus : u = s := huv.symm.right_unique (hef ▸ hfs)
              exact huS (hus ▸ hsS)
            have hvTJ : v ∈ T \ jMap M := Finset.mem_sdiff.2 ⟨hvT, hv_notJ⟩
            exact Or.inr (hmem_ind (Or.inl huS') (Or.inr (Finset.mem_coe.2 hvTJ)))
        · by_cases huS : u ∈ S
          · by_cases hvS : v ∈ S
            · exact Or.inl (hmem_ind (Or.inl huS) (Or.inl hvS))
            · exact False.elim (hno_SS' u v hadj huS ⟨hvT, hvS⟩)
          · by_cases hvS : v ∈ S
            · exact False.elim (hno_SS' v u hadj.symm hvS ⟨huT, huS⟩)
            · exact Or.inr (hmem_ind (Or.inl ⟨huT, huS⟩) (Or.inl ⟨hvT, hvS⟩))
    -- Show `jMap M ∈ 𝒯` for every color-`i` perfect matching `M`.
    have hjMap_mem : ∀ M ∈ (Set.toFinite (H.matchingsOfColoring c (fun _ ↦ i))).toFinset,
        jMap M ∈ 𝒯 := by
      intro M hM
      rw [Set.Finite.mem_toFinset] at hM
      have hM' := (H.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
      have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
      let J := jMap M
      let ιA := Set.inclusion (H.induce_le (Set.subset_univ (A J))).edgeSet_mono
      let M₁ : Set E(H.induce (A J)) := {e | ιA e ∈ M}
      have hM₁_pm : (H.induce (A J)).IsPerfectMatching M₁ := by
        rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
        refine ⟨⟨fun e he x hx ↦ hmatch.not_isLoopAt he x hx.1,
          fun e he f hf hef x ⟨hex, hfx⟩ ↦ hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
            (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hex)
            (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hfx)))⟩,
          fun v ↦ ?_⟩
        obtain ⟨e, heM, ⟨y, hy⟩, _⟩ := hM'.2 ⟨v.1, trivial⟩
        rcases hedge_part hM heM with heA | heB
        · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce H (A J)).subset heA
          have hyA : y ∈ A J := (hy.symm.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
          exact ⟨⟨e.1, heA⟩, heM, ⟨y, hy, v.2, hyA⟩⟩
        · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce H (B J)).subset heB
          have hvB : v.1 ∈ B J := (hy.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
          exact absurd hvB ((hAB_disj J (hjMap_sub M)).notMem_of_mem_left v.2)
      have : (H.induce (A J)).Loopless :=
        Graph.Loopless.anti (H.induce_le (Set.subset_univ (A J)))
      have : Finite V(H.induce (A J)) := Finite.of_fintype _
      have heven : Even V(H.induce (A J)).ncard :=
        even_ncard_of_isPerfectMatching (H.induce (A J)) hM₁_pm
      have hdisj_SJ : Disjoint S (J : Set V) :=
        hdisj_ST.mono_right (Finset.coe_subset.2 (hjMap_sub M))
      have hncard : V(H.induce (A J)).ncard = SFin.card + J.card := by
        rw [Graph.vertexSet_induce]
        change (S ∪ (J : Set V)).ncard = SFin.card + J.card
        rw [Set.ncard_union_eq hdisj_SJ hS_fin (Finset.finite_toSet J),
          ← hSFin, Set.ncard_coe_finset, Set.ncard_coe_finset]
      rw [hncard] at heven
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hjMap_sub M), heven⟩
    -- Prove the fiber weight identity for each `J ∈ 𝒯`.
    have hfiber : ∀ J ∈ 𝒯,
        ∑ M ∈ (Set.toFinite (H.matchingsOfColoring c (fun _ ↦ i))).toFinset with jMap M = J,
          H.matchingWeight w M =
          inducedColoringWeight H c w (A J) i * inducedColoringWeight H c w (B J) i := by
      intro J hJ
      have hJT : J ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1
      have hdisj := hAB_disj J hJT
      have hunion := hAB_union J hJT
      have := finite_edgeSet_induce H (A J)
      have := finite_edgeSet_induce H (B J)
      rw [inducedColoringWeight_def, inducedColoringWeight_def,
        Graph.coloringWeight_def, Graph.coloringWeight_def,
        Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      let ιA := Set.inclusion (H.induce_le (Set.subset_univ (A J))).edgeSet_mono
      let ιB := Set.inclusion (H.induce_le (Set.subset_univ (B J))).edgeSet_mono
      have hdisjE : ∀ (eA : E(H.induce (A J))) (eB : E(H.induce (B J))), ιA eA ≠ ιB eB := by
        intro eA eB h
        obtain ⟨x₁, _, hxy₁, hx₁A, _⟩ := (Graph.edgeSet_induce H (A J)).subset eA.2
        obtain ⟨x₂, y₂, hxy₂, hx₂B, hy₂B⟩ := (Graph.edgeSet_induce H (B J)).subset eB.2
        have heq : eA.1 = eB.1 := congrArg Subtype.val h
        rcases (heq ▸ hxy₁).left_eq_or_eq hxy₂ with rfl | rfl
        exacts [hdisj.notMem_of_mem_left hx₁A hx₂B, hdisj.notMem_of_mem_left hx₁A hy₂B]
      refine Finset.sum_bij (fun p _ ↦ (ιA '' p.1) ∪ (ιB '' p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨M₁, M₂⟩ hp
        obtain ⟨hM₁, hM₂⟩ := Finset.mem_product.1 hp
        rw [Set.Finite.mem_toFinset] at hM₁ hM₂
        rw [Graph.mem_matchingsOfColoring_iff] at hM₁ hM₂
        let M : Set E(H) := (ιA '' M₁) ∪ (ιB '' M₂)
        have hI₁ : H.IsMatching (ιA '' M₁) :=
          (Graph.isPerfectMatching_def.1 hM₁.1).1.image_inclusion (H.induce_le (Set.subset_univ _))
        have hI₂ : H.IsMatching (ιB '' M₂) :=
          (Graph.isPerfectMatching_def.1 hM₂.1).1.image_inclusion (H.induce_le (Set.subset_univ _))
        have hsupp : Disjoint (H.matchingSupport (ιA '' M₁)) (H.matchingSupport (ιB '' M₂)) := by
          refine Set.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
          obtain ⟨_, ⟨e₁, -, rfl⟩, ⟨y₁, h₁⟩⟩ := Graph.mem_matchingSupport.1 hz₁
          obtain ⟨_, ⟨e₂, -, rfl⟩, ⟨y₂, h₂⟩⟩ := Graph.mem_matchingSupport.1 hz₂
          obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := (Graph.edgeSet_induce H (A J)).subset e₁.2
          obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := (Graph.edgeSet_induce H (B J)).subset e₂.2
          have hzA : z ∈ A J := (h₁.left_eq_or_eq hab₁).elim (· ▸ ha₁) (· ▸ hb₁)
          have hzB : z ∈ B J := (h₂.left_eq_or_eq hab₂).elim (· ▸ ha₂) (· ▸ hb₂)
          exact hdisj.notMem_of_mem_left hzA hzB
        have hM_match : H.IsMatching M := by
          rw [Graph.isMatching_def] at hI₁ hI₂ ⊢
          refine ⟨fun e he z hz ↦ he.elim (fun h ↦ hI₁.1 e h z hz) (fun h ↦ hI₂.1 e h z hz),
            fun e he f hf hef z ⟨hez, hfz⟩ ↦ ?_⟩
          rcases he with he | he <;> rcases hf with hf | hf
          exacts [hI₁.2 e he f hf hef z ⟨hez, hfz⟩,
            hsupp.notMem_of_mem_left (Graph.mem_matchingSupport.2 ⟨_, he, hez⟩)
              (Graph.mem_matchingSupport.2 ⟨_, hf, hfz⟩),
            hsupp.notMem_of_mem_right (Graph.mem_matchingSupport.2 ⟨_, he, hez⟩)
              (Graph.mem_matchingSupport.2 ⟨_, hf, hfz⟩),
            hI₂.2 e he f hf hef z ⟨hez, hfz⟩]
        have hcov (v : V(H)) : ∃ e ∈ M, H.Inc e.1 v.1 ∧ c e.1 = i := by
          have hvU : v.1 ∈ A J ∪ B J := by rw [hunion]; exact v.2
          rcases hvU with hvA | hvB
          · obtain ⟨e, he, ⟨w', hw'⟩, hce⟩ := hM₁.2 ⟨v.1, hvA⟩
            exact ⟨ιA e, Or.inl ⟨e, he, rfl⟩, ⟨w', hw'.1⟩, hce⟩
          · obtain ⟨e, he, ⟨w', hw'⟩, hce⟩ := hM₂.2 ⟨v.1, hvB⟩
            exact ⟨ιB e, Or.inr ⟨e, he, rfl⟩, ⟨w', hw'.1⟩, hce⟩
        have hM_mem : M ∈ H.matchingsOfColoring c (fun _ ↦ i) :=
          (Graph.mem_matchingsOfColoring_iff _ _ _ _).2
            ⟨Graph.isPerfectMatching_def.2 ⟨hM_match, fun v ↦
              let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
        have hjMap_eq : jMap M = J := by
          ext t
          simp only [jMap, Finset.mem_filter]
          refine ⟨fun ⟨htT, e, heM, s, hsS, hets⟩ ↦ ?_, fun htJ ↦ ?_⟩
          · rcases heM with ⟨e₁, he₁M, rfl⟩ | ⟨e₂, he₂M, rfl⟩
            · obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := (Graph.edgeSet_induce H (A J)).subset e₁.2
              have htA : t ∈ A J := (hets.left_eq_or_eq hab₁).elim (· ▸ ha₁) (· ▸ hb₁)
              rcases htA with htS | htJ
              · exact absurd htT (hdisj_ST.notMem_of_mem_left htS)
              · exact Finset.mem_coe.1 htJ
            · obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := (Graph.edgeSet_induce H (B J)).subset e₂.2
              have hsB : s ∈ B J := (hets.symm.left_eq_or_eq hab₂).elim (· ▸ ha₂) (· ▸ hb₂)
              exact absurd (Or.inl hsS) (hdisj.notMem_of_mem_right hsB)
          · refine ⟨hJT htJ, ?_⟩
            obtain ⟨e₁, he₁M, ⟨s, hs⟩, hce₁⟩ := hM₁.2 ⟨t, Or.inr (Finset.mem_coe.2 htJ)⟩
            have hsS : s ∈ S := by
              rcases hs.2.2 with hsS | hsJ
              · exact hsS
              · exact absurd hce₁ (hno_T_edge hi hs.1 (hJT htJ) (hJT (Finset.mem_coe.1 hsJ)))
            exact ⟨ιA e₁, Or.inl ⟨e₁, he₁M, rfl⟩, s, hsS, hs.1⟩
        exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hM_mem, hjMap_eq⟩
      · rintro ⟨M₁, M₂⟩ _ ⟨N₁, N₂⟩ _ heq
        have h1 : M₁ = N₁ := by
          ext e
          have : ιA e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιA e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
          simp only [Set.mem_union, Set.mem_image] at this
          refine ⟨fun heM₁ ↦ ?_, fun heN₁ ↦ ?_⟩
          · rcases this.1 (Or.inl ⟨e, heM₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
            · exact Set.inclusion_injective _ heq' ▸ he'
            · exact absurd heq'.symm (hdisjE e e')
          · rcases this.2 (Or.inl ⟨e, heN₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
            · exact Set.inclusion_injective _ heq' ▸ he'
            · exact absurd heq'.symm (hdisjE e e')
        have h2 : M₂ = N₂ := by
          ext e
          have : ιB e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιB e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
          simp only [Set.mem_union, Set.mem_image] at this
          refine ⟨fun heM₂ ↦ ?_, fun heN₂ ↦ ?_⟩
          · rcases this.1 (Or.inr ⟨e, heM₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
            · exact absurd heq' (hdisjE e' e)
            · exact Set.inclusion_injective _ heq' ▸ he'
          · rcases this.2 (Or.inr ⟨e, heN₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
            · exact absurd heq' (hdisjE e' e)
            · exact Set.inclusion_injective _ heq' ▸ he'
        exact Prod.ext h1 h2
      · intro M hM_filt
        obtain ⟨hM_fin, hjMap_eq⟩ := Finset.mem_filter.1 hM_filt
        have hM := (Set.Finite.mem_toFinset _).1 hM_fin
        have hM' := (H.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
        have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
        have hedge : ∀ e ∈ M, e.1 ∈ E(H.induce (A J)) ∨ e.1 ∈ E(H.induce (B J)) := by
          intro e heM
          simpa only [hjMap_eq] using hedge_part hM heM
        let M₁ : Set E(H.induce (A J)) := {e | ιA e ∈ M}
        let M₂ : Set E(H.induce (B J)) := {e | ιB e ∈ M}
        have hM₁_mem : M₁ ∈ (H.induce (A J)).matchingsOfColoring c (fun _ ↦ i) := by
          have hcov₁ (v : V(H.induce (A J))) :
              ∃ e ∈ M₁, (H.induce (A J)).Inc e.1 v.1 ∧ c e.1 = i := by
            obtain ⟨e, heM, ⟨w', hw'⟩, hce⟩ := hM'.2 ⟨v.1, trivial⟩
            rcases hedge e heM with heA | heB
            · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce H (A J)).subset heA
              have hw'A : w' ∈ A J := (hw'.symm.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
              exact ⟨⟨e.1, heA⟩, heM, ⟨w', hw', v.2, hw'A⟩, hce⟩
            · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce H (B J)).subset heB
              have hvB : v.1 ∈ B J := (hw'.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
              exact absurd hvB (hdisj.notMem_of_mem_left v.2)
          rw [Graph.mem_matchingsOfColoring_iff]
          refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
            let ⟨e, he, hev, _⟩ := hcov₁ v; ⟨e, he, hev⟩⟩, hcov₁⟩
          · intro e he z hz
            exact hmatch.not_isLoopAt he z hz.1
          · intro e he f hf hef z ⟨hez, hfz⟩
            exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
              (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hez)
              (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hfz)))
        have hM₂_mem : M₂ ∈ (H.induce (B J)).matchingsOfColoring c (fun _ ↦ i) := by
          have hcov₂ (v : V(H.induce (B J))) :
              ∃ e ∈ M₂, (H.induce (B J)).Inc e.1 v.1 ∧ c e.1 = i := by
            obtain ⟨e, heM, ⟨w', hw'⟩, hce⟩ := hM'.2 ⟨v.1, trivial⟩
            rcases hedge e heM with heA | heB
            · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce H (A J)).subset heA
              have hvA : v.1 ∈ A J := (hw'.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
              exact absurd v.2 (hdisj.notMem_of_mem_left hvA)
            · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce H (B J)).subset heB
              have hw'B : w' ∈ B J := (hw'.symm.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
              exact ⟨⟨e.1, heB⟩, heM, ⟨w', hw', v.2, hw'B⟩, hce⟩
          rw [Graph.mem_matchingsOfColoring_iff]
          refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
            let ⟨e, he, hev, _⟩ := hcov₂ v; ⟨e, he, hev⟩⟩, hcov₂⟩
          · intro e he z hz
            exact hmatch.not_isLoopAt he z hz.1
          · intro e he f hf hef z ⟨hez, hfz⟩
            exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
              (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hez)
              (Graph.Inc.mono (H.induce_le (Set.subset_univ _)) hfz)))
        refine ⟨(M₁, M₂), Finset.mem_product.2
          ⟨(Set.Finite.mem_toFinset _).2 hM₁_mem, (Set.Finite.mem_toFinset _).2 hM₂_mem⟩, ?_⟩
        ext e
        refine ⟨fun h ↦ h.elim (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h') (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h'),
          fun heM ↦ ?_⟩
        rcases hedge e heM with heA | heB
        · exact Or.inl ⟨⟨e.1, heA⟩, heM, rfl⟩
        · exact Or.inr ⟨⟨e.1, heB⟩, heM, rfl⟩
      · rintro ⟨M₁, M₂⟩ _
        rw [Graph.matchingWeight_def, Graph.matchingWeight_def, Graph.matchingWeight_def]
        have hdisjM : Disjoint ((Set.toFinite M₁).toFinset.image ιA)
            ((Set.toFinite M₂).toFinset.image ιB) := by
          refine Finset.disjoint_left.2 fun _ h₁ h₂ ↦ ?_
          obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.1 h₁
          obtain ⟨e₂, -, h⟩ := Finset.mem_image.1 h₂
          exact hdisjE e₁ e₂ h.symm
        have hfinU : (Set.toFinite ((ιA '' M₁) ∪ (ιB '' M₂))).toFinset =
            (Set.toFinite M₁).toFinset.image ιA ∪ (Set.toFinite M₂).toFinset.image ιB := by
          ext e; simp
        rw [hfinU, Finset.prod_union hdisjM,
          Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h),
          Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h)]
    have hsum_one :
        ∑ J ∈ 𝒯, inducedColoringWeight H c w (A J) i * inducedColoringWeight H c w (B J) i = 1 := by
      have h1 : H.coloringWeight c w (fun _ ↦ i) = 1 :=
        hghz.monochromatic_weight_eq_one hi_col (Graph.isMonochromaticColoring_const _ i)
      rw [← h1, Graph.coloringWeight_def]
      rw [← Finset.sum_fiberwise_of_maps_to hjMap_mem]
      exact Finset.sum_congr rfl fun J hJ ↦ (hfiber J hJ).symm
    have hsum_ne :
        ∑ J ∈ 𝒯, inducedColoringWeight H c w (A J) i * inducedColoringWeight H c w (B J) i ≠ 0 := by
      rw [hsum_one]; exact one_ne_zero
    obtain ⟨J, hJ𝒯, hJne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨J, hJ𝒯, hJne⟩
  -- Step 6: Apply pigeonhole from `GoodColors` into `𝒯`.
  let fJ : ℕ → Finset V := fun i ↦ if hi : i ∈ GoodColors then (hex_J i hi).choose else ∅
  have hfJ_mem : ∀ i ∈ GoodColors, fJ i ∈ 𝒯 := by
    intro i hi
    simp only [fJ, hi, ↓reduceDIte]
    exact (hex_J i hi).choose_spec.1
  have hfJ_ne : ∀ i ∈ GoodColors,
      inducedColoringWeight H c w (A (fJ i)) i * inducedColoringWeight H c w (B (fJ i)) i ≠ 0 := by
    intro i hi
    simp only [fJ, hi, ↓reduceDIte]
    exact (hex_J i hi).choose_spec.2
  have hlt_card : 𝒯.card < GoodColors.card := by
    rw [h𝒯_card]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂, hJ_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hfJ_mem
  -- Step 7: Combine `a_{i₁}(J) ≠ 0` and `b_{i₂}(J) ≠ 0` to contradict GHZ non-monochromaticity.
  let J := fJ i₁
  have hJ_sub : J ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 (hfJ_mem i₁ hi₁)).1
  have ha₁ : inducedColoringWeight H c w (A J) i₁ ≠ 0 :=
    left_ne_zero_of_mul (hfJ_ne i₁ hi₁)
  have hb₂ : inducedColoringWeight H c w (B J) i₂ ≠ 0 :=
    right_ne_zero_of_mul (hJ_eq ▸ hfJ_ne i₂ hi₂)
  let vc : V(H) → ℕ := fun v ↦ if v.1 ∈ A J then i₁ else i₂
  have hnon : ¬ Graph.IsMonochromaticColoring vc := by
    intro hmono
    rw [Graph.isMonochromaticColoring_def] at hmono
    have hxA : x ∈ A J := Or.inl hxS
    have hy_notA : y ∉ A J := (hAB_disj J hJ_sub).notMem_of_mem_right (Or.inl hyS')
    have heq := hmono ⟨x, trivial⟩ ⟨y, trivial⟩
    simp only [vc, hxA, ↓reduceIte, hy_notA] at heq
    exact hi₁₂ heq
  have hcompl_eq : V(H) \ A J = B J := by
    ext z
    change z ∈ (Set.univ : Set V) \ A J ↔ z ∈ B J
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    refine ⟨fun hz ↦ ?_, fun hzB ↦ (hAB_disj J hJ_sub).notMem_of_mem_right hzB⟩
    have hzU : z ∈ A J ∪ B J := by rw [hAB_union J hJ_sub]; trivial
    exact hzU.resolve_left hz
  have hcw : H.coloringWeight c w vc =
      inducedColoringWeight H c w (A J) i₁ * inducedColoringWeight H c w (B J) i₂ := by
    rw [coloringWeight_eq_mul_of_ite H c w (Set.subset_univ (A J)) hi₁₂, hcompl_eq]
  have hzero : H.coloringWeight c w vc = 0 := hghz.nonmonochromatic_weight_eq_zero hnon
  rw [hcw] at hzero
  exact mul_ne_zero ha₁ hb₂ hzero

/-- Specialization of `vertex_conn_strong_version` to a vertex separator of size
`paperVertexConn G`. -/
theorem matchingIndex_le_two_pow_sub_one_add_choose {V : Type u} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V)
    (hsep : ¬ (G.induce (Tᶜ : Set V)).Preconnected) (hT : T.card = paperVertexConn G) :
    G.matchingIndex ≤ 2 ^ (paperVertexConn G - 1) + Nat.choose (paperVertexConn G) 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hstrong := vertex_conn_strong_version G hconn T hsep
  have hedge : (G.induce (T : Set V)).edgeFinset.card ≤ Nat.choose T.card 2 := by
    simpa [Fintype.card_coe] using (G.induce (T : Set V)).card_edgeFinset_le_card_choose_two
  rw [hT] at hstrong hedge
  exact hstrong.trans (Nat.add_le_add_left hedge _)

end SeparatorBound

/-! ### 3. Main Theorem: Vertex Connectivity Bound -/

section MainTheorem

private theorem matchingIndex_le_card_sub_one {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hV : Nonempty V) :
    G.matchingIndex ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := hV
  let H : Graph V (Sym2 V) := Graph.ofSimpleGraph G
  have : Finite E(H) := Finite.of_fintype _
  rw [SimpleGraph.matchingIndex_def]
  obtain ⟨c, w, _, hc⟩ := H.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  rw [← hc, H.ghzDimension_eq_ncard_colors c ⟨v₀, trivial⟩]
  let Colors : Set ℕ := {k : ℕ | (H.matchingsOfColoring c (fun _ ↦ k)).Nonempty}
  change Colors.ncard ≤ Fintype.card V - 1
  let pickEdge : ℕ → Sym2 V := fun k ↦
    if hk : k ∈ Colors then
      (Classical.choose (((H.mem_matchingsOfColoring_iff c (fun _ ↦ k) _).1
        hk.choose_spec).2 ⟨v₀, trivial⟩)).1
    else s(v₀, v₀)
  have hpick_mem : ∀ k ∈ Colors, pickEdge k ∈ G.incidenceSet v₀ := by
    intro k hk
    simp only [pickEdge, hk, ↓reduceDIte]
    have hspec := Classical.choose_spec (((H.mem_matchingsOfColoring_iff c (fun _ ↦ k) _).1
      hk.choose_spec).2 ⟨v₀, trivial⟩)
    obtain ⟨u, hu⟩ := hspec.2.1
    rw [Graph.ofSimpleGraph_isLink] at hu
    obtain ⟨heq, hadj⟩ := hu
    rw [heq] at hadj ⊢
    exact G.mk'_mem_incidenceSet_iff.2 ⟨(SimpleGraph.mem_edgeSet G).1 hadj, Or.inl rfl⟩
  have hpick_col : ∀ k ∈ Colors, c (pickEdge k) = k := by
    intro k hk
    simp only [pickEdge, hk, ↓reduceDIte]
    exact (Classical.choose_spec (((H.mem_matchingsOfColoring_iff c (fun _ ↦ k) _).1
      hk.choose_spec).2 ⟨v₀, trivial⟩)).2.2
  have hinj : Set.InjOn pickEdge Colors := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [← hpick_col k₁ hk₁, ← hpick_col k₂ hk₂, heq]
  have hle : Colors.ncard ≤ (G.incidenceSet v₀).ncard :=
    Set.ncard_le_ncard_of_injOn pickEdge (fun k hk ↦ hpick_mem k hk) hinj
      (Set.toFinite (G.incidenceSet v₀))
  rw [G.ncard_incidenceSet v₀] at hle
  have hlt := G.degree_lt_card_verts v₀
  omega

/-- Vertex-connectivity bound: for every finite connected simple graph `G` with at least four
vertices, `G.matchingIndex ≤ 2 ^ (paperVertexConn G - 1) + Nat.choose (paperVertexConn G) 2`. -/
theorem thm_vertex_connectivity {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V) :
    G.matchingIndex ≤ 2 ^ (paperVertexConn G - 1) + Nat.choose (paperVertexConn G) 2 := by
  by_cases htop : G = ⊤
  · subst htop
    rw [paperVertexConn_top]
    have hle : (⊤ : SimpleGraph V).matchingIndex ≤ Fintype.card V - 1 :=
      matchingIndex_le_card_sub_one ⊤ hconn.nonempty
    let k : ℕ := Fintype.card V - 1
    have hk : 3 ≤ k := by omega
    have hchoose : k ≤ Nat.choose k 2 := by
      rw [Nat.choose_two_right]
      have hmul : k * 2 ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      omega
    exact hle.trans (hchoose.trans (Nat.le_add_left _ _))
  · obtain ⟨T, hTcard, _, hsep⟩ := exists_separator_of_not_complete G hconn htop
    exact matchingIndex_le_two_pow_sub_one_add_choose G hconn T hsep hTcard

end MainTheorem

end Papers.arxiv_2610_22190
