module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.CutSets
public import Papers.arxiv_2609_12730.DeterminantalHilbert

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Krull Dimension and Multiplicity of Path and Cycle Graphs

Formalizes Section 5's cut-set characterizations, Krull dimensions, and multiplicities
$e_0(S / J_{m, G})$ for path graphs $P_n$ (**Lemma 5.1**, `arx-corrected.tex` lines 569–592) and
cycle graphs $C_n$ (**Theorem 5.4**, `arx-corrected.tex` lines 624–650) when $m \ge 3$, under
standard Lean axioms.

## Main declarations
* Path graphs: `mem_cutSets_pathGraph_iff`, `compCount_pathGraph_of_mem_cutSets`,
  `card_le_of_mem_cutSets_pathGraph`, `krullDimQuotient_pathGraph`,
  `krullDimQuotient_pathGraph_ceil`, `hilbertCoeff_zero_pathGraph`.
* Cycle graphs: `mem_cutSets_cycleGraph_iff`, `compCount_cycleGraph_of_mem_cutSets`,
  `card_le_of_mem_cutSets_cycleGraph`, `krullDimQuotient_cycleGraph`,
  `hilbertCoeff_zero_cycleGraph`.
-/

public section

namespace Papers.arxiv_2609_12730

open SimpleGraph (pathGraph cycleGraph pathGraph_adj pathGraph_le_cycleGraph cycleGraph_adj'
  cycleGraph_neighborSet connected_pathGraph connected_cycleGraph_add_one)

section Helpers

private noncomputable abbrev prodE0 (m : ℕ) {W : Type*} (H : SimpleGraph W) : ℤ :=
  ∏ᶠ C : H.ConnectedComponent, ((m + Nat.card C - 2).choose (m - 1) : ℤ)

private lemma isClique_of_subsingleton {V : Type*} (G : SimpleGraph V) {s : Set V}
    (hs : s.Subsingleton) : G.IsClique s := fun _ ha _ hb hne ↦ (hne (hs ha hb)).elim

private lemma finprod_choose_natCard_iso {m : ℕ} {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) : prodE0 m H₂ = prodE0 m H₁ := by
  let _ := Fintype.ofFinite H₁.ConnectedComponent
  let _ := Fintype.ofFinite H₂.ConnectedComponent
  rw [prodE0, prodE0, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  exact (Fintype.prod_equiv φ.connectedComponentEquiv _ _ fun C ↦ C.ind fun x ↦ congrArg
    (fun k ↦ ((m + k - 2).choose (m - 1) : ℤ)) (Nat.card_congr <| Equiv.subtypeEquiv φ.toEquiv
      fun a ↦ (SimpleGraph.ConnectedComponent.eq (v := a) (w := x)).trans
        (φ.reachable_iff.symm.trans SimpleGraph.ConnectedComponent.eq.symm))).symm

private lemma natCard_cc_one {W : Type*} {H : SimpleGraph W} (y : W) (hnb : ∀ z, ¬ H.Adj y z) :
    Nat.card (H.connectedComponentMk y) = 1 :=
  have _ : Unique (H.connectedComponentMk y) := ⟨⟨y, rfl⟩, fun ⟨_, hz⟩ ↦ Subtype.ext <| by
    cases (SimpleGraph.ConnectedComponent.eq.mp hz).symm.some with
    | nil => rfl | cons h _ => exact (hnb _ h).elim⟩; Nat.card_unique

private lemma finprod_choose_of_all_card_one {m : ℕ} (hm : 1 ≤ m) {W : Type*} (H : SimpleGraph W)
    (h1 : ∀ y z : W, ¬ H.Adj y z) : prodE0 m H = 1 := finprod_eq_one_of_forall_eq_one fun C ↦
  C.ind fun y ↦ by rw [natCard_cc_one y (h1 y), show m + 1 - 2 = m - 1 by omega]; simp

private lemma finprod_choose_of_unique_adj_pair {m : ℕ} (hm : 1 ≤ m) {W : Type*}
    {H : SimpleGraph W} {x₀ x₁ : W} (hne : x₀ ≠ x₁) (hadj : H.Adj x₀ x₁)
    (honly : ∀ a b : W, H.Adj a b → (a = x₀ ∧ b = x₁) ∨ (a = x₁ ∧ b = x₀)) :
    prodE0 m H = (m : ℤ) := by
  classical
  have hor (w) : H.Walk w x₀ → w = x₀ ∨ w = x₁
    | .nil => .inl rfl | .cons h _ => (honly _ _ h).elim (.inl ·.1) (.inr ·.1)
  have hcard : Nat.card (H.connectedComponentMk x₀) = 2 := (Nat.card_congr
    ⟨fun a ↦ if a.1 = x₀ then (0 : Fin 2) else 1, fun i ↦ if i = 0 then ⟨x₀, rfl⟩ else
      ⟨x₁, SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm⟩, fun a ↦
      (hor a.1 (SimpleGraph.ConnectedComponent.eq.mp a.2).some).elim
        (fun h ↦ Subtype.ext (by simp [h])) (fun h ↦ Subtype.ext (by simp [h, hne.symm])),
      fun i ↦ by fin_cases i <;> simp [hne.symm]⟩).trans (Nat.card_fin 2)
  rw [prodE0, finprod_eq_single _ (H.connectedComponentMk x₀) (SimpleGraph.ConnectedComponent.ind
      fun y hC ↦ by rw [natCard_cc_one y fun z hz ↦ (honly y z hz).elim (hC <| congrArg _ ·.1)
        (fun h ↦ hC <| SimpleGraph.ConnectedComponent.eq.mpr (h.1 ▸ hadj.reachable.symm)),
        show m + 1 - 2 = m - 1 by omega]; simp),
    hcard, show m + 2 - 2 = m by omega, Nat.choose_symm hm, Nat.choose_one_right]

private lemma not_mem_adj_of_mem_cutSets_deg_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : Finset V} (hT : T ∈ cutSets G) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hadj : G.Adj u v)
    (hdeg : ∀ a b, G.Adj u a → G.Adj u b → a ≠ v → b ≠ v → a = b) : False := by
  let _ := Classical.decPred (· ∈ (T : Set V) \ {u})
  exact not_isCutVertexIn_of_isClique_neighborSet (G := deleteVertices G ((T : Set V) \ {u}))
    (v := ⟨u, by simp⟩) (isClique_of_subsingleton _ fun a ha b hb ↦ Subtype.ext <| hdeg a.1 b.1
      (deleteVertices_adj.mp ha) (deleteVertices_adj.mp hb) (fun h ↦ a.2 ⟨h ▸ hv,
        fun hs ↦ hadj.ne.symm (h ▸ hs)⟩) (fun h ↦ b.2 ⟨h ▸ hv, fun hs ↦ hadj.ne.symm (h ▸ hs)⟩))
    (isCutSet_iff_forall_isCutVertexIn.mp (mem_cutSets_iff.mp hT) u hu)

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).1 = 1 :=
  (Fin.val_one' (n := n)).trans (Nat.mod_eq_of_lt hn)
private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x : Fin n} (hx : x.1 + 1 < n) :
    (x + 1).1 = x.1 + 1 := by rw [Fin.val_add, fin_val_one hn, Nat.mod_eq_of_lt hx]
private lemma eq_add_one_of_sub_val_eq_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a b : Fin n}
    (h : (a - b).1 = 1) : a = b + 1 :=
  (sub_eq_iff_eq_add.mp (Fin.ext (h.trans (fin_val_one hn).symm))).trans (add_comm 1 b)
private lemma fin_sub_ne_zero_pos {n : ℕ} [NeZero n] {a b : Fin n} (h : a ≠ b) : 1 ≤ (a - b).1 :=
  Nat.pos_of_ne_zero fun hz ↦ sub_ne_zero.mpr h (Fin.ext hz)

end Helpers

/-! ### Lemma 5.1: Cut sets, dimension, and multiplicity of path graphs -/

section PathGraph

private lemma pathGraph_del_reach {n : ℕ} (T : Set (Fin n)) {x y : {u : Fin n // u ∉ T}}
    (hxy : x.1 ≤ y.1) (h : ∀ z : Fin n, x.1 ≤ z → z ≤ y.1 → z ∉ T) :
    (deleteVertices (pathGraph n) T).Reachable x y := by
  induction hd : y.1.1 - x.1.1 generalizing x with
  | zero => exact (Subtype.ext (Fin.ext (by have := Fin.le_def.mp hxy; omega)) : x = y) ▸ .refl x
  | succ _ ih =>
    have hlt : x.1.1 < y.1.1 := by omega
    have hx' : x.1 ≤ ⟨x.1.1 + 1, by omega⟩ := Fin.le_def.mpr (Nat.le_succ _)
    exact (deleteVertices_adj.mpr (pathGraph_adj.mpr (.inl rfl) : (pathGraph n).Adj x.1
      ⟨x.1.1 + 1, by omega⟩)).reachable.trans (ih (x := ⟨_, h _ hx' (Fin.le_def.mpr hlt)⟩)
      (Fin.le_def.mpr hlt) (fun z h1 ↦ h z (hx'.trans h1)) (by dsimp; omega))

private lemma compCount_pathGraph_of_no_endpoints_no_adj {n : ℕ} (hn : 1 ≤ n)
    {T : Finset (Fin n)} (hend : ∀ v ∈ T, 0 < v.1 ∧ v.1 + 1 < n)
    (hind : ∀ u ∈ T, ∀ v ∈ T, ¬ (pathGraph n).Adj u v) :
    compCount (pathGraph n) (T : Set (Fin n)) = T.card + 1 := by
  classical
  let H := deleteVertices (pathGraph n) (T : Set (Fin n))
  let s : Option T → {u : Fin n // u ∉ (T : Set (Fin n))}
    | none => ⟨⟨0, hn⟩, fun h0 ↦ Nat.lt_irrefl 0 (hend _ h0).1⟩
    | some v => ⟨⟨v.1.1 + 1, (hend v.1 v.2).2⟩,
        fun hv ↦ hind _ v.2 _ hv (pathGraph_adj.mpr (.inl rfl))⟩
  have hinv {x y : {u : Fin n // u ∉ (T : Set (Fin n))}} (h : H.Reachable x y) :
      T.filter (· < x.1) = T.filter (· < y.1) := by
    rcases h with ⟨p⟩; induction p with | nil => rfl | @cons a b _ ha _ ih =>
      refine (Finset.filter_congr fun z hz ↦ ?_).trans ih
      have := pathGraph_adj.mp (deleteVertices_adj.mp ha)
      have : z.1 ≠ a.1.1 := fun e ↦ a.2 (Fin.ext e ▸ hz)
      have : z.1 ≠ b.1.1 := fun e ↦ b.2 (Fin.ext e ▸ hz); simp only [Fin.lt_def]; omega
  have hinj : Function.Injective (fun o ↦ H.connectedComponentMk (s o)) := fun a b heq ↦ by
    have hi := hinv (SimpleGraph.ConnectedComponent.eq.mp heq)
    have hm (w : T) : w.1 ∈ T.filter (· < (s (some w)).1) :=
      Finset.mem_filter.mpr ⟨w.2, Fin.lt_def.mpr (by dsimp [s]; omega)⟩
    rcases a with _ | u <;> rcases b with _ | v <;> try rfl
    · exact absurd (hi ▸ hm v) (by simp [s, Fin.lt_def])
    · exact absurd (hi.symm ▸ hm u) (by simp [s, Fin.lt_def])
    · have hu := Finset.mem_filter.mp (hi ▸ hm u)
      have hv := Finset.mem_filter.mp (hi.symm ▸ hm v)
      simp only [Fin.lt_def, s] at hu hv; exact congrArg some (Subtype.ext (Fin.ext (by omega)))
  have hsurj : Function.Surjective (fun o ↦ H.connectedComponentMk (s o)) :=
    SimpleGraph.ConnectedComponent.ind fun x ↦ by
      by_cases hL : (T.filter (· < x.1)).Nonempty
      · have ht := Finset.mem_filter.mp (Finset.max'_mem _ hL)
        exact ⟨some ⟨_, ht.1⟩, SimpleGraph.ConnectedComponent.eq.mpr <| pathGraph_del_reach _
          (Fin.le_def.mpr (Nat.succ_le_of_lt ht.2)) fun z h1 h2 hz ↦ (lt_or_eq_of_le h2).elim
            (fun hl ↦ Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)
              (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hl⟩))) (x.2 <| · ▸ hz)⟩
      · exact ⟨none, SimpleGraph.ConnectedComponent.eq.mpr <| pathGraph_del_reach _
          (Fin.le_def.mpr (Nat.zero_le _)) fun z _ h2 hz ↦ (lt_or_eq_of_le h2).elim
            (fun hl ↦ hL ⟨z, Finset.mem_filter.mpr ⟨hz, hl⟩⟩) (x.2 <| · ▸ hz)⟩
  let _ := Fintype.ofFinite H.ConnectedComponent
  rw [compCount_eq_numComponents, numComponents_eq_fintype_card,
    ← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_option, Fintype.card_coe]

/-- Characterization of cut sets of `SimpleGraph.pathGraph n`: a subset `T` is a cut set iff it
avoids both endpoints (`0` and `n - 1`) and contains no two adjacent vertices. -/
theorem mem_cutSets_pathGraph_iff {n : ℕ} {T : Finset (Fin n)} :
    T ∈ cutSets (SimpleGraph.pathGraph n) ↔ (∀ v ∈ T, 0 < v.1 ∧ v.1 + 1 < n) ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ (SimpleGraph.pathGraph n).Adj u v) := by
  have hsub (v) (hv : v ∈ T) (hend : v.1 = 0 ∨ v.1 + 1 = n) (hT : T ∈ cutSets (pathGraph n)) :=
    notMem_of_mem_cutSets_of_isClique_neighborSet (G := pathGraph n) (v := v)
      (isClique_of_subsingleton _ fun a ha b hb ↦ Fin.ext <| by
        have := pathGraph_adj.mp ha; have := pathGraph_adj.mp hb
        rcases hend with h | h <;> omega) hT hv
  refine ⟨fun hT ↦ ⟨fun v hv ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hsub v hv (.inl h0) hT,
      Nat.lt_of_le_of_ne v.2 fun h1 ↦ hsub v hv (.inr h1) hT⟩, fun u hu v hv hadj ↦
    not_mem_adj_of_mem_cutSets_deg_le_two hT hu hv hadj fun a b ha hb hav hbv ↦ Fin.ext <| by
      have := pathGraph_adj.mp ha; have := pathGraph_adj.mp hb; have := pathGraph_adj.mp hadj
      have := Fin.val_ne_of_ne hav; have := Fin.val_ne_of_ne hbv; omega⟩,
    fun ⟨hend, hind⟩ ↦ mem_cutSets_iff.mpr <| isCutSet_iff.mpr fun v hv ↦ by
      have hn : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) v.2
      rw [← Finset.coe_erase, compCount_pathGraph_of_no_endpoints_no_adj hn hend hind,
        compCount_pathGraph_of_no_endpoints_no_adj hn (fun _ hw ↦ hend _
          (Finset.mem_of_mem_erase hw)) fun _ ha _ hb ↦ hind _ (Finset.mem_of_mem_erase ha) _
          (Finset.mem_of_mem_erase hb), Finset.card_erase_of_mem hv]
      have := Finset.card_pos.mpr ⟨v, hv⟩; omega⟩

/-- Every cut set `T ∈ cutSets (SimpleGraph.pathGraph n)` (`1 ≤ n`) leaves `T.card + 1`
connected components. -/
theorem compCount_pathGraph_of_mem_cutSets {n : ℕ} (hn : 1 ≤ n) {T : Finset (Fin n)}
    (hT : T ∈ cutSets (SimpleGraph.pathGraph n)) :
    compCount (SimpleGraph.pathGraph n) (T : Set (Fin n)) = T.card + 1 :=
  compCount_pathGraph_of_no_endpoints_no_adj hn
    (mem_cutSets_pathGraph_iff.mp hT).1 (mem_cutSets_pathGraph_iff.mp hT).2

private lemma pathGraph_disjoint_pairs {n : ℕ} {T : Finset (Fin n)}
    (hT : T ∈ cutSets (pathGraph n)) : (T.image Fin.val).card = T.card ∧
      (T.image (·.1 + 1)).card = T.card ∧ Disjoint (T.image Fin.val) (T.image (·.1 + 1)) ∧
      T.image Fin.val ∪ T.image (·.1 + 1) ⊆ Finset.Ico 1 n := by
  classical
  obtain ⟨hend, hind⟩ := mem_cutSets_pathGraph_iff.mp hT
  refine ⟨Finset.card_image_of_injective T Fin.val_injective, Finset.card_image_of_injective T
      fun _ _ h ↦ Fin.ext (by omega), Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_,
    fun x hx ↦ Finset.mem_Ico.mpr ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨v, hv, huv⟩ := Finset.mem_image.mp h2
    exact hind v hv u hu (pathGraph_adj.mpr (.inl huv))
  · rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h <;>
      have := hend u hu <;> omega

/-- Every cut set `T ∈ cutSets (SimpleGraph.pathGraph n)` has cardinality at most
`(n - 1) / 2`. -/
theorem card_le_of_mem_cutSets_pathGraph {n : ℕ} {T : Finset (Fin n)}
    (hT : T ∈ cutSets (SimpleGraph.pathGraph n)) : T.card ≤ (n - 1) / 2 := by
  obtain ⟨h1, h2, hdisj, hsub⟩ := pathGraph_disjoint_pairs hT; have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, h1, h2, Nat.card_Ico] at this; omega

private lemma pathGraph_step_iff {n : ℕ} {T : Finset (Fin n)} (hT : T ∈ cutSets (pathGraph n))
    {i : ℕ} (hi : i + 1 < n) (hcov : i + 1 ∈ T.image Fin.val ∪ T.image (·.1 + 1)) :
    (⟨i + 1, hi⟩ : Fin n) ∈ T ↔ (⟨i, by omega⟩ : Fin n) ∉ T := by
  refine ⟨fun h1 h0 ↦ (mem_cutSets_pathGraph_iff.mp hT).2 _ h0 _ h1
    (pathGraph_adj.mpr (.inl rfl)), fun hn0 ↦ ?_⟩
  rcases Finset.mem_union.mp hcov with h | h <;> obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h
  · exact (Fin.ext hu_eq : u = ⟨i + 1, hi⟩) ▸ hu
  · exact (hn0 ((Fin.ext (by dsimp at hu_eq ⊢; omega) : u = ⟨i, by omega⟩) ▸ hu)).elim

private lemma pathGraph_mem_iff_odd_lt {n p : ℕ} {T : Finset (Fin n)}
    (hT : T ∈ cutSets (pathGraph n))
    (hcov : ∀ x ∈ Finset.Ico 1 p, x ∈ T.image Fin.val ∪ T.image (·.1 + 1)) :
    ∀ i : ℕ, i < p → (hi : i < n) → ((⟨i, hi⟩ : Fin n) ∈ T ↔ Odd i)
  | 0, _, _ => ⟨fun h0 ↦ (Nat.lt_irrefl 0 ((mem_cutSets_pathGraph_iff.mp hT).1 _ h0).1).elim,
      fun ⟨_, _⟩ ↦ by omega⟩
  | i + 1, hip, hi => by
      rw [pathGraph_step_iff hT hi (hcov (i + 1) (Finset.mem_Ico.mpr ⟨by omega, hip⟩)),
        pathGraph_mem_iff_odd_lt hT hcov i (by omega) (by omega), ← Nat.odd_add_one]

private def oddPathCutSet (n : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin ((n - 1) / 2))).image fun i ↦ ⟨2 * i.1 + 1, by have := i.2; omega⟩

private lemma mem_oddPathCutSet_iff {n : ℕ} (hn_odd : Odd n) {v : Fin n} :
    v ∈ oddPathCutSet n ↔ Odd v.1 := by
  obtain ⟨k, rfl⟩ := hn_odd; have := v.2
  simp only [oddPathCutSet, Finset.mem_image, Finset.mem_univ, true_and, Nat.odd_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; dsimp; omega,
    fun _ ↦ ⟨⟨v.1 / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩

private lemma oddPathCutSet_mem_cutSets {n : ℕ} (hn_odd : Odd n) :
    oddPathCutSet n ∈ cutSets (pathGraph n) := by
  rw [mem_cutSets_pathGraph_iff]; obtain ⟨k, rfl⟩ := hn_odd
  refine ⟨fun v hv ↦ ?_, fun u hu v hv h ↦ ?_⟩
  · have := Nat.odd_iff.mp ((mem_oddPathCutSet_iff ⟨k, rfl⟩).mp hv); have := v.2; omega
  · have := Nat.odd_iff.mp ((mem_oddPathCutSet_iff ⟨k, rfl⟩).mp hu)
    have := Nat.odd_iff.mp ((mem_oddPathCutSet_iff ⟨k, rfl⟩).mp hv)
    have := pathGraph_adj.mp h; omega

private lemma oddPathCutSet_card (n : ℕ) : (oddPathCutSet n).card = (n - 1) / 2 := by
  rw [oddPathCutSet, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext <| by
    have := congrArg Fin.val h; dsimp at this; omega, Finset.card_fin]

private def evenPathCutSet (n : ℕ) (j : Fin (n / 2)) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin (n / 2))).erase j).image fun i ↦
    ⟨if i.1 < j.1 then 2 * i.1 + 1 else 2 * i.1, by have := i.2; have := j.2; split_ifs <;> omega⟩

private lemma mem_evenPathCutSet_iff {n : ℕ} (hn_even : Even n) {j : Fin (n / 2)} {v : Fin n} :
    v ∈ evenPathCutSet n j ↔ (v.1 < 2 * j.1 ∧ Odd v.1) ∨ (2 * j.1 + 1 < v.1 ∧ Even v.1) := by
  obtain ⟨k, rfl⟩ := hn_even; have := v.2; have := j.2
  simp only [evenPathCutSet, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Nat.odd_iff, Nat.even_iff]
  refine ⟨fun ⟨i, hij, hi⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have hij' := Fin.val_ne_of_ne hij
    have hv : v.1 = if i.1 < j.1 then 2 * i.1 + 1 else 2 * i.1 := (congrArg Fin.val hi).symm
    split_ifs at hv <;> [left; right] <;> omega
  · refine ⟨⟨v.1 / 2, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), Fin.ext ?_⟩
    dsimp; split_ifs <;> omega

private lemma evenPathCutSet_mem_cutSets {n : ℕ} (hn_even : Even n) (j : Fin (n / 2)) :
    evenPathCutSet n j ∈ cutSets (pathGraph n) := by
  rw [mem_cutSets_pathGraph_iff]; obtain ⟨k, rfl⟩ := hn_even; have := j.2
  have hm (w : Fin (k + k)) (hw : w ∈ evenPathCutSet (k + k) j) :
      (w.1 < 2 * j.1 ∧ w.1 % 2 = 1) ∨ (2 * j.1 + 1 < w.1 ∧ w.1 % 2 = 0) := by
    simpa only [Nat.odd_iff, Nat.even_iff] using (mem_evenPathCutSet_iff ⟨k, rfl⟩).mp hw
  refine ⟨fun v hv ↦ by have := hm v hv; have := v.2; omega, fun u hu v hv hadj ↦ ?_⟩
  have := hm u hu; have := hm v hv; have := pathGraph_adj.mp hadj; omega

private lemma evenPathCutSet_card {n : ℕ} (hn_even : Even n) (j : Fin (n / 2)) :
    (evenPathCutSet n j).card = (n - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hn_even
  rw [evenPathCutSet, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext <| by
    have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; have := j.2; omega

private lemma exists_evenPathCutSet_of_card_eq {n : ℕ} (hn_even : Even n) (hn : 1 ≤ n)
    {T : Finset (Fin n)} (hT : T ∈ cutSets (pathGraph n)) (hcard : T.card = (n - 1) / 2) :
    ∃ j : Fin (n / 2), T = evenPathCutSet n j := by
  obtain ⟨h1, h2, hdisj, hsub⟩ := pathGraph_disjoint_pairs hT; obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (Finset.Ico 1 (k + k) \
    (T.image Fin.val ∪ T.image (·.1 + 1))).card = 1 by rw [Finset.card_sdiff_of_subset hsub,
      Finset.card_union_of_disjoint hdisj, h1, h2, Nat.card_Ico]; omega)
  obtain ⟨hpI, hpN⟩ := Finset.mem_sdiff.mp (hp ▸ Finset.mem_singleton_self p)
  obtain ⟨_, hpn⟩ := Finset.mem_Ico.mp hpI
  have hS {x} (h₁ : 1 ≤ x) (h₂ : x < k + k) (hxp : x ≠ p) := by_contra fun hnx ↦
    hxp (Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨h₁, h₂⟩, hnx⟩))
  have hlt := pathGraph_mem_iff_odd_lt hT fun x hx ↦
    let ⟨ha, hb⟩ := Finset.mem_Ico.mp hx; hS ha (hb.trans hpn) hb.ne
  have hp1 : (⟨p, hpn⟩ : Fin (k + k)) ∉ T :=
    fun h ↦ hpN (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
  obtain ⟨j, _⟩ : Odd p := Nat.not_even_iff_odd.mp fun ⟨r, _⟩ ↦ hpN <| Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_, (hlt (p - 1) (by omega) (by omega)).mpr ⟨r - 1, by omega⟩,
      by dsimp; omega⟩)
  have hgt (i) (hpi : p < i) (hi : i < k + k) : (⟨i, hi⟩ : Fin (k + k)) ∈ T ↔ Even i := by
    induction i with | zero => omega | succ i ih =>
      rw [pathGraph_step_iff hT hi (hS (by omega) hi (by omega))]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hpi) with rfl | hl
      · exact ⟨fun _ ↦ ⟨j + 1, by omega⟩, fun _ ↦ hp1⟩
      · rw [ih hl (by omega), Nat.even_add_one]
  refine ⟨⟨j, by omega⟩, Finset.ext fun ⟨i, hi⟩ ↦ ?_⟩; rw [mem_evenPathCutSet_iff ⟨k, rfl⟩]
  rcases lt_trichotomy i p with hl | rfl | hg
  · exact (hlt i hl hi).trans ⟨fun ⟨r, hr⟩ ↦ .inl ⟨by dsimp; omega, ⟨r, hr⟩⟩,
      fun c ↦ c.elim And.right fun ⟨_, _⟩ ↦ by dsimp at *; omega⟩
  · exact ⟨fun h ↦ (hp1 h).elim, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> dsimp at h <;> omega⟩
  · exact (hgt i hg hi).trans ⟨fun he ↦ .inr ⟨by dsimp; omega, he⟩,
      fun c ↦ c.elim (fun ⟨_, _⟩ ↦ by dsimp at *; omega) And.right⟩

private lemma maxDim_pathGraph_eval {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (m - 1) * ((n - 1) / 2 + 1) + (n - (n - 1) / 2) =
      if Even n then (n / 2) * m + 1 else ((n + 1) / 2) * m := by
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev; rw [show (k + k - 1) / 2 = k - 1 by omega, show (k + k) / 2 = k by
      omega]; zify [(by omega : 1 ≤ m), (by omega : 1 ≤ k), (by omega : k - 1 ≤ k + k)]; ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev; rw [show (2 * k + 1 - 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    zify [(by omega : 1 ≤ m), (by omega : k ≤ 2 * k + 1)]; ring

private lemma pathGraph_dim_mono {m n t : ℕ} (hm : 3 ≤ m) (ht : t ≤ (n - 1) / 2) :
    (m - 1) * (t + 1) + (n - t) ≤ (m - 1) * ((n - 1) / 2 + 1) + (n - (n - 1) / 2) ∧
      ((m - 1) * (t + 1) + (n - t) = (m - 1) * ((n - 1) / 2 + 1) + (n - (n - 1) / 2) →
        t = (n - 1) / 2) := by
  have hexp (s : ℕ) (hsn : s ≤ n) : (m - 1) * (s + 1) + (n - s) = (m - 2) * s + (m - 1) + n := by
    zify [(by omega : 1 ≤ m), (by omega : 2 ≤ m), hsn]; ring
  rw [hexp t (ht.trans (by omega)), hexp ((n - 1) / 2) (by omega)]
  refine ⟨by have := Nat.mul_le_mul_left (m - 2) ht; omega, fun heq ↦ by_contra fun hne ↦ ?_⟩
  have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne ht hne) (by omega : 0 < m - 2); omega

/-- **Lemma 5.1 (1): Krull dimension of $S / J_{m, P_n}$** (`3 ≤ m`, `1 ≤ n`). -/
theorem krullDimQuotient_pathGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph n)) =
      if Even n then (n / 2) * m + 1 else ((n + 1) / 2) * m := by
  rw [krullDimQuotient_genBinomEdgeIdeal K (by omega : 1 ≤ m) (pathGraph n),
    Fintype.card_fin, ← maxDim_pathGraph_eval hm hn]
  let f (T : Finset (Fin n)) := (m - 1) * compCount (pathGraph n) (T : Set (Fin n)) + (n - T.card)
  refine le_antisymm (Finset.sup_le fun T hT ↦ ?_) ?_
  · change f T ≤ _; dsimp [f]; rw [compCount_pathGraph_of_mem_cutSets hn hT]
    exact (pathGraph_dim_mono hm (card_le_of_mem_cutSets_pathGraph hT)).1
  · have hsup {T} (hT : T ∈ cutSets (pathGraph n)) (hc : T.card = (n - 1) / 2) :
        (m - 1) * ((n - 1) / 2 + 1) + (n - (n - 1) / 2) ≤ (cutSets (pathGraph n)).sup f :=
      (le_of_eq (by dsimp [f]; rw [compCount_pathGraph_of_mem_cutSets hn hT, hc])).trans
        (Finset.le_sup (f := f) hT)
    by_cases hev : Even n
    · exact hsup (evenPathCutSet_mem_cutSets hev ⟨0, by obtain ⟨k, rfl⟩ := hev; omega⟩)
        (evenPathCutSet_card hev _)
    · exact hsup (oddPathCutSet_mem_cutSets (Nat.not_even_iff_odd.mp hev)) (oddPathCutSet_card n)

/-- Ceiling form of **Lemma 5.1 (1)**:
`dim(S / J_{m, P_n}) = ⌈n / 2⌉ * m + 1` if `Even n`, else `⌈n / 2⌉ * m`. -/
theorem krullDimQuotient_pathGraph_ceil (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m)
    (hn : 1 ≤ n) :
    krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph n)) =
      if Even n then Nat.ceil ((n : ℚ) / 2) * m + 1 else Nat.ceil ((n : ℚ) / 2) * m := by
  rw [krullDimQuotient_pathGraph K hm hn]; split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev; rw [show (k + k) / 2 = k by omega,
      show ((k + k : ℕ) : ℚ) / 2 = k by push_cast; ring, Nat.ceil_natCast]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev; rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    exact congrArg (· * m) ((Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).mpr
      ⟨by push_cast; linarith, by push_cast; linarith⟩).symm

private lemma evenPathCutSet_prod_eq {m n : ℕ} (hm : 1 ≤ m) (hn_even : Even n) (j : Fin (n / 2)) :
    prodE0 m (deleteVertices (pathGraph n) ((evenPathCutSet n j : Finset _) : Set (Fin n))) =
      (m : ℤ) := by
  obtain ⟨k, hnk⟩ := hn_even; have hj : j.1 < k := by have := j.2; omega
  let T := (evenPathCutSet n j : Set (Fin n))
  have hnm (x) (hx : x < n) (hl : 2 * j.1 ≤ x) (hh : x ≤ 2 * j.1 + 1) : (⟨x, hx⟩ : Fin n) ∉ T :=
    fun h ↦ by rcases (mem_evenPathCutSet_iff ⟨k, hnk⟩).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
      dsimp at h' <;> omega
  let x₀ : {u : Fin n // u ∉ T} := ⟨⟨2 * j.1, by omega⟩, hnm _ _ le_rfl (by omega)⟩
  let x₁ : {u : Fin n // u ∉ T} := ⟨⟨2 * j.1 + 1, by omega⟩, hnm _ _ (by omega) le_rfl⟩
  have hstep (u v : {u : Fin n // u ∉ T}) (huv : u.1.1 + 1 = v.1.1) : u = x₀ ∧ v = x₁ := by
    have hm (w : {u : Fin n // u ∉ T}) :
        ¬ (w.1.1 < 2 * j.1 ∧ w.1.1 % 2 = 1) ∧ ¬ (2 * j.1 + 1 < w.1.1 ∧ w.1.1 % 2 = 0) := by
      simpa only [not_or, Nat.odd_iff, Nat.even_iff] using
        mt (mem_evenPathCutSet_iff ⟨k, hnk⟩).mpr w.2
    have := hm u; have := hm v
    exact ⟨Subtype.ext (Fin.ext (by dsimp [x₀]; omega)),
      Subtype.ext (Fin.ext (by dsimp [x₁]; omega))⟩
  refine finprod_choose_of_unique_adj_pair hm (x₀ := x₀) (x₁ := x₁)
    (fun h ↦ by have := congrArg (·.1.1) h; dsimp [x₀, x₁] at this; omega)
    (deleteVertices_adj.mpr (pathGraph_adj.mpr (.inl rfl))) fun a b hab ↦
      (pathGraph_adj.mp (deleteVertices_adj.mp hab)).elim (fun h ↦ .inl (hstep a b h))
        fun h ↦ .inr ⟨(hstep b a h).2, (hstep b a h).1⟩

/-- **Lemma 5.1 (2): Multiplicity of $S / J_{m, P_n}$** (`3 ≤ m`, `1 ≤ n`). -/
theorem hilbertCoeff_zero_pathGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    hilbertCoeff K (genBinomEdgeIdeal K m (SimpleGraph.pathGraph n)) 0 =
      if Even n then ((m * n / 2 : ℕ) : ℤ) else 1 := by
  rw [hilbertCoeff_zero_genBinomEdgeIdeal K (by omega : 2 ≤ m) (pathGraph n), Fintype.card_fin,
    krullDimQuotient_pathGraph K hm hn, ← maxDim_pathGraph_eval hm hn]
  have hm1 : 1 ≤ m := by omega
  have hfilt : (cutSets (pathGraph n)).filter (fun T : Finset (Fin n) ↦ (m - 1) * compCount
      (pathGraph n) (T : Set _) + (n - T.card) = (m - 1) * ((n - 1) / 2 + 1) +
        (n - (n - 1) / 2)) = (cutSets (pathGraph n)).filter (·.card = (n - 1) / 2) :=
    Finset.ext fun T ↦ by
      simp only [Finset.mem_filter]; refine and_congr_right fun hT ↦ ?_
      rw [compCount_pathGraph_of_mem_cutSets hn hT]
      exact ⟨(pathGraph_dim_mono hm (card_le_of_mem_cutSets_pathGraph hT)).2, (· ▸ rfl)⟩
  rw [hfilt]; split_ifs with hev
  · obtain ⟨k, hnk⟩ := hev
    have hinj {x y : Fin (n / 2)} (he : evenPathCutSet n x = evenPathCutSet n y) : x = y :=
      Fin.ext <| by_contra fun hne ↦ by
        wlog hxy : x.1 < y.1 generalizing x y; · exact this he.symm (Ne.symm hne) (by omega)
        have hmem : (⟨2 * x.1 + 1, by have := y.2; omega⟩ : Fin n) ∈ evenPathCutSet n y :=
          (mem_evenPathCutSet_iff ⟨k, hnk⟩).mpr (.inl ⟨by dsimp; omega, ⟨x.1, rfl⟩⟩)
        rcases (mem_evenPathCutSet_iff ⟨k, hnk⟩).mp (he ▸ hmem) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          dsimp at h <;> omega
    have hS : (cutSets (pathGraph n)).filter (·.card = (n - 1) / 2) =
        (Finset.univ : Finset (Fin (n / 2))).image (evenPathCutSet n) := Finset.ext fun T ↦ by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hT, hc⟩ ↦ (exists_evenPathCutSet_of_card_eq ⟨k, hnk⟩ hn hT hc).imp fun _ ↦
        Eq.symm, fun ⟨j, hj⟩ ↦ hj ▸ ⟨evenPathCutSet_mem_cutSets ⟨k, hnk⟩ j,
        evenPathCutSet_card ⟨k, hnk⟩ j⟩⟩
    rw [hS, Finset.sum_image fun _ _ _ _ ↦ hinj,
      Finset.sum_congr rfl fun j _ ↦ evenPathCutSet_prod_eq hm1 ⟨k, hnk⟩ j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, mul_comm,
      ← Nat.mul_div_assoc m (even_iff_two_dvd.mp ⟨k, by omega⟩)]
  · have hodd := Nat.not_even_iff_odd.mp hev
    have hS : (cutSets (pathGraph n)).filter (·.card = (n - 1) / 2) = {oddPathCutSet n} :=
      Finset.ext fun T ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hT, hc⟩ ↦ ?_,
          fun h ↦ h ▸ ⟨oddPathCutSet_mem_cutSets hodd, oddPathCutSet_card n⟩⟩
        obtain ⟨h1, h2, hdisj, hsub⟩ := pathGraph_disjoint_pairs hT; obtain ⟨k, hnk⟩ := hodd
        have hcov := Finset.eq_of_subset_of_card_le hsub <| by
          rw [Finset.card_union_of_disjoint hdisj, h1, h2, Nat.card_Ico]; omega
        ext v; rw [mem_oddPathCutSet_iff ⟨k, hnk⟩]
        exact pathGraph_mem_iff_odd_lt hT (fun x hx ↦ hcov ▸ hx) v.1 v.2 v.2
    rw [hS, Finset.sum_singleton]; refine finprod_choose_of_all_card_one hm1 _ fun y z hz ↦ z.2 ?_
    have := Nat.not_odd_iff_even.mp fun h ↦ y.2 ((mem_oddPathCutSet_iff hodd).mpr h)
    have := Nat.even_iff.mp this; have := pathGraph_adj.mp (deleteVertices_adj.mp hz)
    exact (mem_oddPathCutSet_iff hodd).mpr (Nat.odd_iff.mpr (by omega))

end PathGraph

/-! ### Theorem 5.4: Cut sets, dimension, and multiplicity of cycle graphs -/

section CycleGraph

private lemma cycleGraph_adj_iff_eq_sub_or_add {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v → v = u - 1 ∨ v = u + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; intro h
  rwa [← SimpleGraph.mem_neighborSet, cycleGraph_neighborSet] at h

private def deleteVertexCycleGraphIso {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v₀ : Fin n) :
    deleteVertex (cycleGraph n) v₀ ≃g pathGraph (n - 1) :=
  ⟨⟨fun u ↦ ⟨(u.1 - v₀).1 - 1, by have := fin_sub_ne_zero_pos u.2; have := (u.1 - v₀).2; omega⟩,
    fun k ↦ ⟨v₀ + ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩, fun h ↦ by
      have := congrArg Fin.val (add_eq_left.mp h); dsimp at this; omega⟩,
    fun u ↦ Subtype.ext <| Fin.ext <| by
      dsimp; rw [Fin.val_add]; dsimp; rw [Nat.sub_add_cancel (fin_sub_ne_zero_pos u.2),
        ← Fin.val_add]; exact congrArg Fin.val ((add_comm v₀ _).trans (sub_add_cancel u.1 v₀)),
    fun k ↦ Fin.ext <| by dsimp; rw [add_sub_cancel_left]; dsimp⟩, fun {x y} ↦ by
      have hst (a b : {u : Fin n // u ≠ v₀}) :
          (a.1 - b.1).1 = 1 ↔ (b.1 - v₀).1 + 1 = (a.1 - v₀).1 := by
        rw [← sub_sub_sub_cancel_right a.1 b.1 v₀]
        have := fin_sub_ne_zero_pos a.2; have := (b.1 - v₀).2
        refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
        · have hm := congrArg Fin.val (eq_add_one_of_sub_val_eq_one hn h1)
          rw [Fin.val_add, fin_val_one hn] at hm
          rcases Nat.lt_or_ge ((b.1 - v₀).1 + 1) n with hlt | _ <;>
            [rw [Nat.mod_eq_of_lt hlt] at hm;
             rw [show (b.1 - v₀).1 + 1 = n by omega, Nat.mod_self] at hm] <;> omega
        · rw [show a.1 - v₀ = (b.1 - v₀) + 1 from Fin.ext <|
            h1.symm.trans (fin_add_one_val (x := b.1 - v₀) hn
              (by have := (a.1 - v₀).2; omega)).symm,
            add_sub_cancel_left, fin_val_one hn]
      have := fin_sub_ne_zero_pos x.2; have := fin_sub_ne_zero_pos y.2
      rw [pathGraph_adj, deleteVertex_adj, cycleGraph_adj', hst x y, hst y x]; dsimp; omega⟩

private lemma compCount_cycleGraph_of_ind {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)}
    (hne : T.Nonempty) (hind : ∀ u ∈ T, ∀ v ∈ T, ¬ (cycleGraph n).Adj u v) :
    compCount (cycleGraph n) (T : Set (Fin n)) = T.card := by
  classical
  let _ : NeZero n := ⟨by omega⟩; obtain ⟨v₀, hv₀⟩ := hne
  let e := deleteVertexCycleGraphIso (by omega : 2 ≤ n) v₀
  let T' : Finset (Fin (n - 1)) := (T.subtype (· ≠ v₀)).map e.toEquiv.toEmbedding
  let φ : deleteVertices (cycleGraph n) (T : Set (Fin n)) ≃g
      deleteVertices (pathGraph (n - 1)) (T' : Set (Fin (n - 1))) :=
    ⟨⟨fun u ↦ ⟨e ⟨u.1, (u.2 <| · ▸ hv₀)⟩, fun hu ↦
        let ⟨w, hw, hwe⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
        u.2 (congrArg Subtype.val (e.injective hwe) ▸ Finset.mem_subtype.mp hw)⟩,
      fun k ↦ ⟨(e.symm k.1).1, fun hT ↦ k.2 (Finset.mem_coe.mpr <| Finset.mem_map.mpr
        ⟨_, Finset.mem_subtype.mpr hT, e.apply_symm_apply k.1⟩)⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩,
      fun {_ _} ↦ (deleteVertices_adj.trans (e.map_rel_iff.trans deleteVertex_adj)).trans
        deleteVertices_adj.symm⟩
  have hT' : T' ∈ cutSets (pathGraph (n - 1)) := by
    rw [mem_cutSets_pathGraph_iff]; refine ⟨fun k hk ↦ ?_, fun a ha b hb hadj ↦ ?_⟩
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_map.mp hk
      have hnot := hind v₀ hv₀ w.1 (Finset.mem_subtype.mp hw); have := fin_sub_ne_zero_pos w.2
      have : (w.1 - v₀).1 ≠ 1 := fun h1 ↦ hnot (cycleGraph_adj'.mpr (.inr h1))
      have : (w.1 - v₀).1 ≠ n - 1 := fun hl ↦ hnot <| cycleGraph_adj'.mpr <| .inl <| by
        rw [show v₀ - w.1 = -(w.1 - v₀) by abel, Fin.val_neg', hl,
          Nat.mod_eq_of_lt (by omega : n - (n - 1) < n)]; omega
      have : k.1 = (w.1 - v₀).1 - 1 := by rw [← hwe]; rfl
      have := (w.1 - v₀).2; omega
    · obtain ⟨wa, hwa, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨wb, hwb, rfl⟩ := Finset.mem_map.mp hb
      exact hind _ (Finset.mem_subtype.mp hwa) _ (Finset.mem_subtype.mp hwb)
        (deleteVertex_adj.mp (e.map_rel_iff.mp hadj))
  rw [compCount_eq_numComponents, numComponents_iso φ, ← compCount_eq_numComponents,
    compCount_pathGraph_of_mem_cutSets (by omega) hT']
  simp only [T', Finset.card_map, Finset.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem hv₀]; have := Finset.card_pos.mpr ⟨v₀, hv₀⟩; omega

/-- Characterization of cut sets of `SimpleGraph.cycleGraph n` (`4 ≤ n`): a subset `T` is a
cut set iff `T = ∅` or `T` is an independent set of cardinality at least `2`. -/
theorem mem_cutSets_cycleGraph_iff {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)} :
    T ∈ cutSets (SimpleGraph.cycleGraph n) ↔
      T = ∅ ∨ (2 ≤ T.card ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ (SimpleGraph.cycleGraph n).Adj u v) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases T.eq_empty_or_nonempty with rfl | hne; · exact .inl rfl
    refine .inr ⟨by_contra fun hlt2 ↦ ?_, fun u hu v hv hadj ↦
      not_mem_adj_of_mem_cutSets_deg_le_two hT hu hv hadj fun a b ha hb hav hbv ↦ by
        let _ : NeZero n := ⟨by omega⟩
        rcases cycleGraph_adj_iff_eq_sub_or_add (by omega) ha with rfl | rfl <;>
          rcases cycleGraph_adj_iff_eq_sub_or_add (by omega) hb with rfl | rfl <;>
          rcases cycleGraph_adj_iff_eq_sub_or_add (by omega) hadj with h3 | h3 <;>
          first | rfl | exact (hav h3.symm).elim | exact (hbv h3.symm).elim⟩
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by
      have := Finset.card_pos.mpr hne; omega)
    have hcut := isCutSet_iff.mp (mem_cutSets_iff.mp hT) v₀ (Finset.mem_singleton_self v₀)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    classical
    rw [Finset.coe_singleton, Set.sdiff_self, compCount_empty, (numComponents_eq_one_iff_connected
        _).mpr connected_cycleGraph_add_one, compCount_eq_numComponents, numComponents_iso
        (deleteVerticesSingletonIso _ v₀), numComponents_iso (deleteVertexCycleGraphIso
        (by omega : 2 ≤ k + 1) v₀), (numComponents_eq_one_iff_connected _).mpr
        (connected_pathGraph.mpr (by omega))] at hcut; omega
  · rintro (rfl | ⟨h2, hind⟩); · exact empty_mem_cutSets _
    rw [mem_cutSets_iff, isCutSet_iff]; intro v hv
    rw [← Finset.coe_erase, compCount_cycleGraph_of_ind hn ⟨v, hv⟩ hind,
      compCount_cycleGraph_of_ind hn (Finset.card_pos.mp <| by
        rw [Finset.card_erase_of_mem hv]; omega)
        (fun _ ha _ hb ↦ hind _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb)),
      Finset.card_erase_of_mem hv]; omega

/-- Number of connected components of `deleteVertices (SimpleGraph.cycleGraph n) T` for any
cut set `T ∈ cutSets (SimpleGraph.cycleGraph n)` (`4 ≤ n`). -/
theorem compCount_cycleGraph_of_mem_cutSets {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)}
    (hT : T ∈ cutSets (SimpleGraph.cycleGraph n)) :
    compCount (SimpleGraph.cycleGraph n) (T : Set (Fin n)) = if T = ∅ then 1 else T.card := by
  rcases (mem_cutSets_cycleGraph_iff hn).mp hT with rfl | ⟨h2, hind⟩
  · obtain ⟨k, hnk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simp only [ite_true, Finset.coe_empty, compCount_empty, numComponents_eq_one_iff_connected]
    exact hnk ▸ connected_cycleGraph_add_one
  · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    rw [ite_eq_right_iff.mpr (absurd · hne.ne_empty), compCount_cycleGraph_of_ind hn hne hind]

private lemma cycleGraph_disjoint_pairs {n : ℕ} [NeZero n] (hn : 2 ≤ n) {T : Finset (Fin n)}
    (hind : ∀ u ∈ T, ∀ v ∈ T, ¬ (cycleGraph n).Adj u v) :
    (T.image (· + 1)).card = T.card ∧ Disjoint T (T.image (· + 1)) :=
  ⟨Finset.card_image_of_injective T fun _ _ h ↦ by simpa using h,
    Finset.disjoint_left.mpr fun x hxT hx2 ↦
      let ⟨y, hyT, hy⟩ := Finset.mem_image.mp hx2
      hind _ hxT _ hyT (cycleGraph_adj'.mpr (.inl (by
        rw [← hy, add_sub_cancel_left, fin_val_one hn])))⟩

/-- Every cut set `T ∈ cutSets (SimpleGraph.cycleGraph n)` (`4 ≤ n`) has cardinality at most
`n / 2`. -/
theorem card_le_of_mem_cutSets_cycleGraph {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n)}
    (hT : T ∈ cutSets (SimpleGraph.cycleGraph n)) : T.card ≤ n / 2 := by
  rcases (mem_cutSets_cycleGraph_iff hn).mp hT with rfl | ⟨_, hind⟩; · simp
  · let _ : NeZero n := ⟨by omega⟩
    obtain ⟨h2, hdisj⟩ := cycleGraph_disjoint_pairs (by omega : 2 ≤ n) hind
    have hle := Finset.card_le_univ (T ∪ T.image (· + 1))
    rw [Finset.card_union_of_disjoint hdisj, h2, Fintype.card_fin] at hle; omega

private def cycleRotateIso (n : ℕ) [NeZero n] (p : Fin n) : cycleGraph n ≃g cycleGraph n :=
  ⟨Equiv.addRight p, by simp [cycleGraph_adj']⟩

private def cycleEvenCutSet (n : ℕ) (b : Bool) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (n / 2))).image fun i ↦
    ⟨2 * i.1 + if b then 0 else 1, by have := i.2; split_ifs <;> omega⟩

private lemma mem_cycleEvenCutSet_iff {n : ℕ} (hn_even : Even n) {b : Bool} {v : Fin n} :
    v ∈ cycleEvenCutSet n b ↔ (Even v.1 ↔ b = true) := by
  obtain ⟨k, rfl⟩ := hn_even; have := v.2
  simp only [cycleEvenCutSet, Finset.mem_image, Finset.mem_univ, true_and, Nat.even_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hv : v.1 = 2 * i.1 + if b then 0 else 1 := (congrArg Fin.val hi).symm
    cases b <;> simp at hv ⊢ <;> omega
  · refine ⟨⟨v.1 / 2, by omega⟩, Fin.ext ?_⟩
    cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_true, ite_false] at h ⊢ <;>
      omega

private lemma not_even_iff_even_of_cycleGraph_adj {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    {u v : Fin n} (h : (cycleGraph n).Adj u v) : Even u.1 ↔ ¬ Even v.1 := by
  let _ : NeZero n := ⟨by omega⟩; obtain ⟨k, rfl⟩ := hn_even
  have hp (w : Fin (k + k)) : Even (w + 1).1 ↔ ¬ Even w.1 := by
    have := w.2; simp only [Nat.even_iff, Fin.val_add, fin_val_one hn]
    by_cases hl : w.1 + 1 < k + k
    · rw [Nat.mod_eq_of_lt hl]; omega
    · rw [show w.1 + 1 = k + k by omega, Nat.mod_self]; omega
  rcases cycleGraph_adj'.mp h with h1 | h1 <;> rw [eq_add_one_of_sub_val_eq_one hn h1, hp]; tauto

private lemma cycleEvenCutSet_card (n : ℕ) (b : Bool) : (cycleEvenCutSet n b).card = n / 2 := by
  rw [cycleEvenCutSet, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext <| by
    have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]

private lemma cycleEvenCutSet_mem_cutSets {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (b : Bool) :
    cycleEvenCutSet n b ∈ cutSets (cycleGraph n) := by
  rw [mem_cutSets_cycleGraph_iff hn]
  refine .inr ⟨by rw [cycleEvenCutSet_card n b]; omega, fun u hu v hv hadj ↦ ?_⟩
  rw [mem_cycleEvenCutSet_iff hn_even] at hu hv
  have := not_even_iff_even_of_cycleGraph_adj hn_even (by omega) hadj; tauto

private lemma eq_cycleEvenCutSet_of_card_eq {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 4 ≤ n)
    {T : Finset (Fin n)} (hT : T ∈ cutSets (cycleGraph n)) (hcard : T.card = n / 2) :
    T = cycleEvenCutSet n true ∨ T = cycleEvenCutSet n false := by
  rcases (mem_cutSets_cycleGraph_iff hn).mp hT with rfl | ⟨_, hind⟩; · simp at hcard; omega
  obtain ⟨h2, hdisj⟩ := cycleGraph_disjoint_pairs (by omega : 2 ≤ n) hind
  have hS : T ∪ T.image (· + 1) = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint hdisj, h2, hcard, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := hn_even; omega
  have hstep (v : Fin n) : v ∈ T ↔ ¬ (v + 1 ∈ T) := ⟨fun hv hv1 ↦ hind _ hv _ hv1
    (cycleGraph_adj'.mpr (.inr (by rw [add_sub_cancel_left, fin_val_one (by omega)]))),
    fun hnv1 ↦ (Finset.mem_union.mp (hS ▸ Finset.mem_univ (v + 1))).elim (absurd · hnv1)
      fun hi ↦ by obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hi; exact (by simpa using hwe.symm :
        v = w) ▸ hw⟩
  have hev (i) (hi : i < n) : (⟨i, hi⟩ : Fin n) ∈ T ↔ (Even i ↔ (0 : Fin n) ∈ T) := by
    induction i with | zero => simp | succ i ih =>
      rw [show (⟨i + 1, hi⟩ : Fin n) = ⟨i, by omega⟩ + 1 from Fin.ext (fin_add_one_val
        (x := ⟨i, by omega⟩) (by omega) hi).symm, ← (hstep ⟨i, by omega⟩).not_left,
        ih (by omega), Nat.even_add_one]; tauto
  rcases em ((0 : Fin n) ∈ T) with h0 | h0 <;> [left; right] <;> exact Finset.ext fun v ↦ by
    rw [hev v.1 v.2, mem_cycleEvenCutSet_iff hn_even]; simp [h0]

private def cycleOddCutSet (n : ℕ) [NeZero n] (p : Fin n) : Finset (Fin n) :=
  (oddPathCutSet n).map (cycleRotateIso n p).toEquiv.toEmbedding

private lemma mem_cycleOddCutSet_iff {n : ℕ} [NeZero n] (hn_odd : Odd n) {p x : Fin n} :
    x ∈ cycleOddCutSet n p ↔ Odd (x - p).1 := by
  simp only [cycleOddCutSet, cycleRotateIso, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.coe_addRight, mem_oddPathCutSet_iff hn_odd]
  exact ⟨fun ⟨_, hy, hyp⟩ ↦ (eq_sub_of_add_eq hyp) ▸ hy, fun h ↦ ⟨x - p, h, sub_add_cancel x p⟩⟩

private lemma cycleOddCutSet_mem_cutSets {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn : 4 ≤ n)
    (p : Fin n) : cycleOddCutSet n p ∈ cutSets (cycleGraph n) := by
  rw [cycleOddCutSet, mem_cutSets_map_iso, mem_cutSets_cycleGraph_iff hn]
  obtain ⟨k, hnk⟩ := hn_odd
  refine .inr ⟨by rw [oddPathCutSet_card n]; omega, fun u hu v hv h ↦ ?_⟩
  have hno (a b : Fin n) (ha : Odd a.1) (hb : Odd b.1) (h1 : (a - b).1 = 1) : False := by
    have hval := congrArg Fin.val (eq_add_one_of_sub_val_eq_one (by omega) h1)
    have := Nat.odd_iff.mp ha; have := Nat.odd_iff.mp hb; have := b.2
    rw [fin_add_one_val (by omega) (by omega)] at hval; omega
  rcases cycleGraph_adj'.mp h with h' | h'
  · exact hno u v ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp hu)
      ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp hv) h'
  · exact hno v u ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp hv)
      ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp hu) h'

private lemma cycleOddCutSet_card {n : ℕ} [NeZero n] (hn_odd : Odd n) (p : Fin n) :
    (cycleOddCutSet n p).card = n / 2 := by
  rw [cycleOddCutSet, Finset.card_map, oddPathCutSet_card n]; obtain ⟨k, rfl⟩ := hn_odd; omega

private lemma cycleOddCutSet_injective {n : ℕ} [NeZero n] (hn_odd : Odd n) :
    Function.Injective (cycleOddCutSet n) := fun p₁ p₂ heq ↦ by_contra fun hne ↦ by
  obtain ⟨k, hnk⟩ := hn_odd; have hp := fin_sub_ne_zero_pos hne
  have hsum : (p₂ - p₁).1 = n - (p₁ - p₂).1 := by
    rw [show p₂ - p₁ = -(p₁ - p₂) by abel, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  have hbad (a b : Fin n) (ho : Odd (a - b).1) (h : cycleOddCutSet n a = cycleOddCutSet n b) := by
    have ha := h ▸ (mem_cycleOddCutSet_iff ⟨k, hnk⟩).mpr ho
    rw [mem_cycleOddCutSet_iff ⟨k, hnk⟩, sub_self, Fin.val_zero] at ha; exact Nat.not_odd_zero ha
  rcases Nat.even_or_odd (p₁ - p₂).1 with ⟨_, _⟩ | ho
  · exact hbad p₂ p₁ ⟨k - (p₁ - p₂).1 / 2, by omega⟩ heq.symm
  · exact hbad p₁ p₂ ho heq

private lemma exists_cycleOddCutSet_of_card_eq {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn : 4 ≤ n)
    {T : Finset (Fin n)} (hT : T ∈ cutSets (cycleGraph n)) (hcard : T.card = n / 2) :
    ∃ p : Fin n, T = cycleOddCutSet n p := by
  rcases (mem_cutSets_cycleGraph_iff hn).mp hT with rfl | ⟨_, hind⟩; · simp at hcard; omega
  obtain ⟨h2, hdisj⟩ := cycleGraph_disjoint_pairs (by omega : 2 ≤ n) hind
  obtain ⟨k, hnk⟩ := hn_odd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (Finset.univ \ (T ∪ T.image (· + 1))).card = 1 by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      h2, Finset.card_fin, hcard]; omega)
  have hp0 : p ∉ T := fun h ↦ ((Finset.mem_sdiff.mp (hp ▸ Finset.mem_singleton_self p)).2)
    (Finset.mem_union_left _ h)
  have hstep (v : Fin n) (hv : v + 1 ≠ p) : v + 1 ∈ T ↔ v ∉ T :=
    ⟨fun hv1 hv0 ↦ hind _ hv0 _ hv1 (cycleGraph_adj'.mpr (.inr (by
      rw [add_sub_cancel_left, fin_val_one (by omega)]))), fun hnv ↦ by
      have hm : v + 1 ∈ T ∪ T.image (· + 1) := by_contra fun hnmem ↦ hv
        (Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnmem⟩))
      refine (Finset.mem_union.mp hm).resolve_right fun hi ↦ ?_
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hi; exact hnv ((add_right_cancel hwe).symm ▸ hw)⟩
  have hodd (i : ℕ) (hi : i < n) : p + ⟨i, hi⟩ ∈ T ↔ Odd i := by
    induction i with | zero => simp [hp0] | succ i ih =>
      have hne : p + ⟨i + 1, hi⟩ ≠ p := fun h ↦ by
        have := congrArg Fin.val (add_eq_left.mp h); dsimp at this; omega
      have hadd : (⟨i + 1, hi⟩ : Fin n) = ⟨i, by omega⟩ + 1 :=
        Fin.ext (fin_add_one_val (x := ⟨i, by omega⟩) (by omega) hi).symm
      rw [hadd, ← add_assoc] at hne ⊢; rw [hstep _ hne, ih (by omega), ← Nat.odd_add_one]
  refine ⟨p, Finset.ext fun x ↦ ?_⟩; rw [mem_cycleOddCutSet_iff ⟨k, hnk⟩]
  have hx : p + ⟨(x - p).1, (x - p).2⟩ = x := by rw [Fin.eta, add_comm, sub_add_cancel]
  exact ⟨fun h ↦ (hodd _ _).mp (hx.symm ▸ h), fun h ↦ hx ▸ (hodd _ _).mpr h⟩

private lemma cycleOddCutSet_prod_eq {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn : 4 ≤ n) {m : ℕ}
    (hm : 1 ≤ m) (p : Fin n) : prodE0 m (deleteVertices (cycleGraph n)
      ((cycleOddCutSet n p : Finset _) : Set (Fin n))) = (m : ℤ) := by
  have himg : ((cycleRotateIso n p) '' (oddPathCutSet n : Set (Fin n))) =
      (cycleOddCutSet n p : Set (Fin n)) := by ext x; simp [cycleOddCutSet, cycleRotateIso]
  rw [finprod_choose_natCard_iso (himg ▸ deleteVerticesIso (cycleRotateIso n p) _)]
  obtain ⟨k, hnk⟩ := hn_odd; let T := (oddPathCutSet n : Set (Fin n))
  have hne (u : {u : Fin n // u ∉ T}) : u.1.1 % 2 = 0 := Nat.even_iff.mp <|
    Nat.not_odd_iff_even.mp fun ho ↦ u.2 ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mpr ho)
  let x₀ : {u : Fin n // u ∉ T} := ⟨0, fun h ↦ by
    have := Nat.odd_iff.mp ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp h); simp at this⟩
  let x₁ : {u : Fin n // u ∉ T} := ⟨⟨n - 1, by omega⟩, fun h ↦ by
    have := Nat.odd_iff.mp ((mem_oddPathCutSet_iff ⟨k, hnk⟩).mp h); dsimp at this; omega⟩
  have hx1 : x₁.1 + 1 = 0 := Fin.ext <| by
    rw [Fin.val_add, fin_val_one (by omega)]; dsimp [x₁]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hstep (u v : {u : Fin n // u ∉ T}) (h1 : (u.1 - v.1).1 = 1) : u = x₀ ∧ v = x₁ := by
    have huv := eq_add_one_of_sub_val_eq_one (by omega) h1
    have := hne u; have := hne v
    have hv' : v.1.1 = n - 1 := by_contra fun hn' ↦ by
      have := congrArg Fin.val huv
      rw [fin_add_one_val (by omega) (by have := v.1.2; omega)] at this; omega
    exact ⟨Subtype.ext (by rw [huv, show v.1 = x₁.1 from Fin.ext hv', hx1]),
      Subtype.ext (Fin.ext hv')⟩
  refine finprod_choose_of_unique_adj_pair hm (x₀ := x₀) (x₁ := x₁)
    (fun h ↦ by have := congrArg (·.1.1) h; dsimp [x₀, x₁] at this; omega)
    (deleteVertices_adj.mpr (cycleGraph_adj'.mpr (.inl <| by
      change (0 - x₁.1).1 = 1; rw [← hx1, add_sub_cancel_left, fin_val_one (by omega)])))
    fun a b hab ↦ (cycleGraph_adj'.mp (deleteVertices_adj.mp hab)).elim
      (fun h ↦ .inl (hstep a b h)) fun h ↦ .inr ⟨(hstep b a h).2, (hstep b a h).1⟩

private lemma maxDim_cycleGraph_eval {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    (m - 2) * (n / 2) + n = if Even n then m * n / 2 else m * (n - 1) / 2 + 1 := by
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev; rw [show (k + k) / 2 = k by omega, show m * (k + k) = m * k * 2 by
      ring, Nat.mul_div_cancel _ (by omega)]; zify [(by omega : 2 ≤ m)]; ring
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev; rw [show (2 * k + 1) / 2 = k by omega,
      show 2 * k + 1 - 1 = k * 2 by omega, show m * (k * 2) = m * k * 2 by ring,
      Nat.mul_div_cancel _ (by omega)]; zify [(by omega : 2 ≤ m)]; ring

private lemma cycleGraph_dim_cmp {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    m + n - 1 ≤ (m - 2) * (n / 2) + n ∧ (m + n - 1 = (m - 2) * (n / 2) + n ↔
      (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 5)) := by
  have := Nat.mul_le_mul_left (m - 2) (by omega : 2 ≤ n / 2)
  refine ⟨by omega, ⟨fun heq ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩⟩
  by_cases hm3 : m = 3 <;> [subst hm3; skip] <;> omega

private lemma cycleGraph_nonempty_dim_mono {m n t : ℕ} (hm : 3 ≤ m) (ht : t ≤ n / 2) :
    (m - 1) * t + (n - t) ≤ (m - 2) * (n / 2) + n ∧
      ((m - 1) * t + (n - t) = (m - 2) * (n / 2) + n → t = n / 2) := by
  rw [show (m - 1) * t + (n - t) = (m - 2) * t + n by
    zify [(by omega : 1 ≤ m), (by omega : 2 ≤ m), (by omega : t ≤ n)]; ring]
  refine ⟨by have := Nat.mul_le_mul_left (m - 2) ht; omega, fun heq ↦ by_contra fun hne ↦ ?_⟩
  have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne ht hne) (by omega : 0 < m - 2); omega

/-- **Theorem 5.4 (1): Krull dimension of $S / J_{m, C_n}$** (`3 ≤ m`, `4 ≤ n`). -/
theorem krullDimQuotient_cycleGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) =
      if Even n then m * n / 2 else m * (n - 1) / 2 + 1 := by
  rw [krullDimQuotient_genBinomEdgeIdeal K (by omega : 1 ≤ m) (cycleGraph n),
    Fintype.card_fin, ← maxDim_cycleGraph_eval hm hn]
  let f (T : Finset (Fin n)) := (m - 1) * compCount (cycleGraph n) (T : Set _) + (n - T.card)
  refine le_antisymm (Finset.sup_le fun T hT ↦ ?_) ?_
  · change f T ≤ _; dsimp [f]; rw [compCount_cycleGraph_of_mem_cutSets hn hT]; split_ifs with hTe
    · subst hTe; rw [Finset.card_empty, Nat.sub_zero, mul_one]
      have := (cycleGraph_dim_cmp hm hn).1; omega
    · exact (cycleGraph_nonempty_dim_mono hm (card_le_of_mem_cutSets_cycleGraph hn hT)).1
  · let _ : NeZero n := ⟨by omega⟩
    have hsup {T} (hT : T ∈ cutSets (cycleGraph n)) (hc : T.card = n / 2) :
        (m - 2) * (n / 2) + n ≤ (cutSets (cycleGraph n)).sup f := by
      have hne : T ≠ ∅ := fun h ↦ by subst h; simp at hc; omega
      refine (le_of_eq <| by
        dsimp [f]; rw [compCount_cycleGraph_of_mem_cutSets hn hT,
          ite_eq_right_iff.mpr (absurd · hne), hc]
        zify [(by omega : 1 ≤ m), (by omega : 2 ≤ m), Nat.div_le_self n 2]; ring).trans
        (Finset.le_sup (f := f) hT)
    by_cases hev : Even n
    · exact hsup (cycleEvenCutSet_mem_cutSets hev hn true) (cycleEvenCutSet_card n true)
    · exact hsup (cycleOddCutSet_mem_cutSets (Nat.not_even_iff_odd.mp hev) hn 0)
        (cycleOddCutSet_card (Nat.not_even_iff_odd.mp hev) 0)

/-- **Theorem 5.4 (2): Multiplicity of $S / J_{m, C_n}$** (`3 ≤ m`, `4 ≤ n`). -/
theorem hilbertCoeff_zero_cycleGraph (K : Type*) [Field K] {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    hilbertCoeff K (genBinomEdgeIdeal K m (SimpleGraph.cycleGraph n)) 0 =
      if m = 3 ∧ n = 4 then 12 else if m = 3 ∧ n = 5 then 30
      else if Even n then 2 else ((m * n : ℕ) : ℤ) := by
  rw [hilbertCoeff_zero_genBinomEdgeIdeal K (by omega : 2 ≤ m) (cycleGraph n),
    Fintype.card_fin, krullDimQuotient_cycleGraph K hm hn, ← maxDim_cycleGraph_eval hm hn]
  have hm1 : 1 ≤ m := by omega
  let _ : NeZero n := ⟨by omega⟩
  let Smax := (cutSets (cycleGraph n)).filter fun T : Finset (Fin n) ↦ T.card = n / 2
  have h0_not : (∅ : Finset (Fin n)) ∉ Smax := by simp [Smax]; omega
  have hfilter : (cutSets (cycleGraph n)).filter (fun T : Finset (Fin n) ↦ (m - 1) * compCount
      (cycleGraph n) (T : Set _) + (n - T.card) = (m - 2) * (n / 2) + n) =
      if (m = 3 ∧ n = 4) ∨ (m = 3 ∧ n = 5) then insert ∅ Smax else Smax := by
    ext T; by_cases hTe : T = ∅
    · subst hTe
      have hd0 : (m - 1) * compCount (cycleGraph n) ((∅ : Finset (Fin n)) : Set (Fin n)) +
          (n - (∅ : Finset (Fin n)).card) = m + n - 1 := by
        rw [compCount_cycleGraph_of_mem_cutSets hn (empty_mem_cutSets _)]
        simp only [ite_true, Finset.card_empty, Nat.sub_zero, mul_one]; omega
      split_ifs with hsp <;> simp only [Finset.mem_filter, Finset.mem_insert, true_or, iff_true,
        Finset.card_empty, Smax]
      · exact ⟨empty_mem_cutSets _, hd0.trans ((cycleGraph_dim_cmp hm hn).2.mpr hsp)⟩
      · exact ⟨fun ⟨_, hd⟩ ↦ (hsp ((cycleGraph_dim_cmp hm hn).2.mp (hd0 ▸ hd))).elim, by omega⟩
    · split_ifs <;> simp only [Finset.mem_filter, Finset.mem_insert, hTe, false_or, Smax] <;>
        exact and_congr_right fun hT ↦ by
          rw [compCount_cycleGraph_of_mem_cutSets hn hT, ite_eq_right_iff.mpr (absurd · hTe)]
          exact ⟨(cycleGraph_nonempty_dim_mono hm (card_le_of_mem_cutSets_cycleGraph hn hT)).2,
            fun hc ↦ by rw [hc]; zify [hm1, (by omega : 2 ≤ m), Nat.div_le_self n 2]; ring⟩
  have hempty_prod : prodE0 m (deleteVertices (cycleGraph n)
      ((∅ : Finset (Fin n)) : Set (Fin n))) = ((m + n - 2).choose (m - 1) : ℤ) := by
    obtain ⟨k, hnk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hc : (cycleGraph n).Connected := hnk ▸ connected_cycleGraph_add_one
    rw [Finset.coe_empty, finprod_choose_natCard_iso (deleteVerticesEmptyIso _).symm, prodE0,
      finprod_eq_single _ ((cycleGraph n).connectedComponentMk 0) fun C h ↦
        (h (C.ind fun x ↦ SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected x 0))).elim,
      show Nat.card ((cycleGraph n).connectedComponentMk 0) = n from (Nat.card_congr
        ⟨Subtype.val, fun u ↦ ⟨u, SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected u 0)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_fin n)]
  have hSmax_even (hev : Even n) :
      ∑ T ∈ Smax, prodE0 m (deleteVertices (cycleGraph n) (T : Set (Fin n))) = 2 := by
    have hS : Smax = {cycleEvenCutSet n true, cycleEvenCutSet n false} := Finset.ext fun T ↦ by
      simp only [Smax, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hT, hc⟩ ↦ eq_cycleEvenCutSet_of_card_eq hev hn hT hc, by rintro (rfl | rfl) <;>
        exact ⟨cycleEvenCutSet_mem_cutSets hev hn _, cycleEvenCutSet_card n _⟩⟩
    have hne : cycleEvenCutSet n true ≠ cycleEvenCutSet n false := fun e ↦ Bool.false_ne_true
      (((mem_cycleEvenCutSet_iff hev).mp (e ▸ (mem_cycleEvenCutSet_iff hev).mpr (by
        simp : Even (0 : Fin n).1 ↔ true = true))).mp (by simp))
    have hp (b) : prodE0 m (deleteVertices (cycleGraph n) ((cycleEvenCutSet n b : Finset _) :
        Set _)) = 1 := finprod_choose_of_all_card_one hm1 _ fun y z hz ↦ by
      have := mt (mem_cycleEvenCutSet_iff hev).mpr y.2
      have := mt (mem_cycleEvenCutSet_iff hev).mpr z.2
      have := not_even_iff_even_of_cycleGraph_adj hev (by omega) (deleteVertices_adj.mp hz); tauto
    rw [hS, Finset.sum_pair hne, hp true, hp false]; norm_num
  have hSmax_odd (hodd : Odd n) :
      ∑ T ∈ Smax, prodE0 m (deleteVertices (cycleGraph n) (T : Set (Fin n))) =
        ((m * n : ℕ) : ℤ) := by
    have hS : Smax = (Finset.univ : Finset (Fin n)).image (cycleOddCutSet n) := Finset.ext fun T ↦
      by simp only [Smax, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
         exact ⟨fun ⟨hT, hc⟩ ↦ (exists_cycleOddCutSet_of_card_eq hodd hn hT hc).imp fun _ ↦
           Eq.symm, fun ⟨p, hp⟩ ↦ hp ▸ ⟨cycleOddCutSet_mem_cutSets hodd hn p,
           cycleOddCutSet_card hodd p⟩⟩
    rw [hS, Finset.sum_image fun _ _ _ _ h ↦ cycleOddCutSet_injective hodd h,
      Finset.sum_congr rfl fun p _ ↦ cycleOddCutSet_prod_eq hodd hn hm1 p, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, ← Nat.cast_mul]
  rw [hfilter]; by_cases hm3 : m = 3
  · subst hm3; by_cases hn4 : n = 4
    · subst hn4; simp only [true_and, true_or, ite_true, Finset.sum_insert h0_not, hempty_prod,
        hSmax_even ⟨2, rfl⟩]; decide
    · by_cases hn5 : n = 5
      · subst hn5; simp only [true_and, or_true, ite_true, Finset.sum_insert h0_not, hempty_prod,
          hSmax_odd ⟨2, rfl⟩]; decide
      · simp only [true_and, hn4, hn5, or_self, ite_false]
        split_ifs with hev
        · exact hSmax_even hev
        · exact hSmax_odd (Nat.not_even_iff_odd.mp hev)
  · simp only [hm3, false_and, or_self, ite_false]
    split_ifs with hev
    · exact hSmax_even hev
    · exact hSmax_odd (Nat.not_even_iff_odd.mp hev)

end CycleGraph

end Papers.arxiv_2609_12730
