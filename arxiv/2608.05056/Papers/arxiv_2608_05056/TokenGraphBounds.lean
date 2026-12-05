module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticIndex
public import PaperLib.Combinatorics.SimpleGraph.TokenGraph

import PaperLib.Combinatorics.SimpleGraph.QuasiLine
import Mathlib.Data.Finset.SymmDiff

/-!
# Fundamental Achromatic Bounds for Token Graphs and Johnson Edge Decomposition

This module formalizes the introductory graph identifications and fundamental achromatic index
bounds for token graphs and Johnson graphs from *On the achromatic index of Johnson graphs
$J(n,2)$* (`arXiv:2608.05056v1`,
`FINALOnlyJhonsonGraphs_250726_.tex`), together with a structural
edge-decomposition equivalence for `johnsonGraph V 2` used in downstream lower-bound constructions:

1. **Line-graph and iterated line-graph identifications**:
   `(johnsonGraph V 2).achromaticIndex = (johnsonGraph V 2).lineGraph.achromaticNumber` and
   `(johnsonGraph V 2).achromaticIndex = (⊤ : SimpleGraph V).lineGraph.lineGraph.achromaticNumber`.
2. **Fiber characterizations and complete edge-coloring of token graphs**: defines the canonical
   token-move edge-coloring `tokenEdgeLabeling` and color classes `tokenEdgeFiber`, characterizes
   `tokenEdgeFiber G k e.1` via symmetric differences and single-token swaps, proves that
   `tokenEdgeLabeling G k` is proper for all `k` and complete whenever
   `2 ≤ k ≤ Fintype.card V - 2`, and deduces the lower bounds
   `(Nat.card G.edgeSet : ℕ∞) ≤ (G.tokenGraph k).achromaticIndex`,
   `(#G.edgeFinset : ℕ∞) ≤ (G.tokenGraph k).achromaticIndex`, and
   `(n.choose 2 : ℕ∞) ≤ (johnsonGraph (Fin n) k).achromaticIndex`.
3. **Edge-decomposition of `J(V, 2)`**: `pairSubtype` and the canonical equivalence
   `johnsonTwoEdgeEquiv`, identifying each edge `s({i, j}, {i, k})` of `johnsonGraph V 2` with
   its unique common element `i` and the corresponding edge `s(j, k)` in the complete graph on
   `{x : V // x ≠ i}`.

## Main declarations

- **Line-graph identifications**:
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_eq_lineGraph`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_eq_lineGraph_lineGraph`.
- **Token-move coloring, fiber characterizations, and complete edge-coloring of token graphs**:
  `Papers.arxiv_2608_05056.tokenEdgeLabeling`,
  `Papers.arxiv_2608_05056.tokenEdgeFiber`,
  `Papers.arxiv_2608_05056.mem_tokenEdgeFiber_iff_symmDiff`,
  `Papers.arxiv_2608_05056.mem_tokenEdgeFiber_iff_exists_swap`,
  `Papers.arxiv_2608_05056.isProperEdgeColoring_tokenEdgeLabeling`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_tokenEdgeLabeling`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_tokenGraph`,
  `Papers.arxiv_2608_05056.card_edgeSet_le_achromaticIndex_tokenGraph`,
  `Papers.arxiv_2608_05056.card_edgeFinset_le_achromaticIndex_tokenGraph`,
  `Papers.arxiv_2608_05056.choose_two_le_achromaticIndex_johnsonGraph`.
- **Edge-decomposition of `J(V, 2)`**:
  `Papers.arxiv_2608_05056.pairSubtype`, `Papers.arxiv_2608_05056.pairSubtype_def`,
  `Papers.arxiv_2608_05056.pairSubtype_val`, `Papers.arxiv_2608_05056.pairSubtype_symm`,
  `Papers.arxiv_2608_05056.pairSubtype_eq_iff`, `Papers.arxiv_2608_05056.pairSubtype_inj_right`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_symm_apply_coe`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_symm_apply_val`,
  `Papers.arxiv_2608_05056.mem_johnsonTwoEdgeEquiv_symm_iff`,
  `Papers.arxiv_2608_05056.mem_edge_iff_johnsonTwoEdgeEquiv`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_adj_symm`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_mk_pairSubtype`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_fst_mem_of_mem`,
  `Papers.arxiv_2608_05056.mem_snd_of_mem_pairSubtype_of_johnsonTwoEdgeEquiv_eq`,
  `Papers.arxiv_2608_05056.lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_symm_lineGraph_adj_iff`,
  `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv_symm_lineGraph_adj_of_ne`.

## Source correspondence

Corresponds to Section 1 (lines 84–143) and Subsection 1.1 (`\subsection{Fundamental results}`,
lines 160–246) of `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`):
- Line-graph identities `\alpha_2(J(n,2)) = \alpha(L(J(n,2))) = \alpha(L^2(K_n))`:
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_eq_lineGraph` and
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_eq_lineGraph_lineGraph`.
- Color classes `\mathcal{C}_e` and edge-coloring `\varphi : E(F_k(G)) \to E(G)` (lines 160–189):
  `Papers.arxiv_2608_05056.tokenEdgeFiber`,
  `Papers.arxiv_2608_05056.tokenEdgeLabeling`,
  `Papers.arxiv_2608_05056.mem_tokenEdgeFiber_iff_symmDiff`, and
  `Papers.arxiv_2608_05056.mem_tokenEdgeFiber_iff_exists_swap`.
- Properness and completeness of `\varphi` (lines 191–228):
  `Papers.arxiv_2608_05056.isProperEdgeColoring_tokenEdgeLabeling`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_tokenEdgeLabeling`, and
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_tokenGraph`.
- Lower bound `\alpha_2(F_k(G)) \ge |E(G)|` (lines 232–237):
  `Papers.arxiv_2608_05056.card_edgeSet_le_achromaticIndex_tokenGraph` and
  `Papers.arxiv_2608_05056.card_edgeFinset_le_achromaticIndex_tokenGraph`.
- Specialization `\alpha_2(J(n,k)) \ge \binom{n}{2}` (lines 241–246):
  `Papers.arxiv_2608_05056.choose_two_le_achromaticIndex_johnsonGraph`.
- Shared edge-decomposition equivalence for `J(V, 2)`:
  `Papers.arxiv_2608_05056.pairSubtype`, `Papers.arxiv_2608_05056.johnsonTwoEdgeEquiv`, and
  accompanying API lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

/-! ### 1. Line-Graph Identification for `J(V, 2)` -/

section JohnsonLineGraph

/-- The achromatic index of `johnsonGraph V 2` equals the achromatic number of its line graph
`(johnsonGraph V 2).lineGraph`. -/
theorem achromaticIndex_johnsonGraph_two_eq_lineGraph (V : Type*) [DecidableEq V] :
    (johnsonGraph V 2).achromaticIndex = (johnsonGraph V 2).lineGraph.achromaticNumber :=
  achromaticIndex_eq_lineGraph _

/-- The achromatic index of `johnsonGraph V 2` equals the achromatic number of the second
iterated line graph `(⊤ : SimpleGraph V).lineGraph.lineGraph`. -/
theorem achromaticIndex_johnsonGraph_two_eq_lineGraph_lineGraph (V : Type*) [DecidableEq V] :
    (johnsonGraph V 2).achromaticIndex =
      (⊤ : SimpleGraph V).lineGraph.lineGraph.achromaticNumber := by
  rw [achromaticIndex_eq_of_iso (lineGraphTopIsoJohnsonGraph V).symm, achromaticIndex_eq_lineGraph]

end JohnsonLineGraph

/-! ### 2. Complete Edge-Coloring and Achromatic Index Lower Bounds for `G.tokenGraph k` -/

section TokenGraphEdgeColoring

variable {V : Type*}

private lemma pair_sym2_eq_of_finset_eq [DecidableEq V] {S : Finset V}
    {u₁ v₁ u₂ v₂ : V} (h₁ : S = {u₁, v₁}) (h₂ : S = {u₂, v₂}) (hne₁ : u₁ ≠ v₁) :
    s(u₁, v₁) = s(u₂, v₂) := by
  have heq : ({u₁, v₁} : Finset V) = {u₂, v₂} := h₁.symm.trans h₂
  have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
  have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
  rcases hu₁ with rfl | rfl <;> rcases hv₁ with h | h
  · exact (hne₁ h.symm).elim
  · rw [h]
  · rw [h, Sym2.eq_swap]
  · exact (hne₁ h.symm).elim

private lemma exists_edge_toFinset_eq_symmDiff [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} (h : (G.tokenGraph k).Adj s t) :
    ∃ e : G.edgeSet, (e.1 : Sym2 V).toFinset = symmDiff s.1 t.1 := by
  obtain ⟨u, v, huv, hsym⟩ := (tokenGraph_adj G k s t).mp h
  exact ⟨⟨s(u, v), huv⟩, by rw [Sym2.toFinset_mk_eq, hsym]⟩

private lemma edgeSet_ext_of_toFinset_eq [DecidableEq V] {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (h : (e₁.1 : Sym2 V).toFinset = (e₂.1 : Sym2 V).toFinset) :
    e₁ = e₂ := by
  rcases e₁ with ⟨x₁, hx₁⟩
  rcases e₂ with ⟨x₂, hx₂⟩
  induction x₁ using Sym2.ind with | _ u₁ v₁ =>
  induction x₂ using Sym2.ind with | _ u₂ v₂ =>
  change s(u₁, v₁).toFinset = s(u₂, v₂).toFinset at h
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
  exact Subtype.ext (pair_sym2_eq_of_finset_eq rfl h hx₁.ne)

private noncomputable def tokenEdgeToFun [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t) : G.edgeSet :=
  Classical.choose (exists_edge_toFinset_eq_symmDiff h)

private lemma tokenEdgeToFun_toFinset [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t) :
    ((tokenEdgeToFun G k s t h : G.edgeSet).1 : Sym2 V).toFinset = symmDiff s.1 t.1 :=
  Classical.choose_spec (exists_edge_toFinset_eq_symmDiff h)

/-- Canonical token-move edge-coloring `φ : E(F_k(G)) → E(G)` mapping each edge `{A, B}` of
`G.tokenGraph k` to the base edge `symmDiff A B` along which the token moves (Definition 1.1). -/
noncomputable def tokenEdgeLabeling [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    (G.tokenGraph k).EdgeLabeling G.edgeSet :=
  EdgeLabeling.mk (tokenEdgeToFun G k) fun s t h ↦ (edgeSet_ext_of_toFinset_eq <|
    (tokenEdgeToFun_toFinset G k s t h).trans
      ((symmDiff_comm s.1 t.1).trans (tokenEdgeToFun_toFinset G k t s h.symm).symm)).symm

private lemma tokenEdgeLabeling_toFinset_eq_symmDiff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t) :
    (tokenEdgeLabeling G k ⟨s(s, t), h⟩ : Sym2 V).toFinset = symmDiff s.1 t.1 :=
  tokenEdgeToFun_toFinset G k s t h

private lemma tokenEdgeLabeling_get [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t)
    (u v : V) (huv : G.Adj u v) (hsym : symmDiff s.1 t.1 = {u, v}) :
    ((tokenEdgeLabeling G k).get s t h : Sym2 V) = s(u, v) := by
  have hsub : (tokenEdgeLabeling G k).get s t h = ⟨s(u, v), huv⟩ :=
    edgeSet_ext_of_toFinset_eq
      ((tokenEdgeLabeling_toFinset_eq_symmDiff G k s t h).trans
        (hsym.trans (Sym2.toFinset_mk_eq (x := u) (y := v)).symm))
  exact congrArg Subtype.val hsub

private lemma tokenEdgeLabeling_apply [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t)
    (u v : V) (huv : G.Adj u v) (hsym : symmDiff s.1 t.1 = {u, v}) :
    (tokenEdgeLabeling G k ⟨s(s, t), h⟩ : Sym2 V) = s(u, v) :=
  tokenEdgeLabeling_get G k s t h u v huv hsym

private lemma tokenEdgeLabeling_eq_iff_symmDiff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (e : G.edgeSet) (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t) :
    (tokenEdgeLabeling G k ⟨s(s, t), h⟩ : Sym2 V) = e.1 ↔ symmDiff s.1 t.1 = e.1.toFinset := by
  rw [← tokenEdgeLabeling_toFinset_eq_symmDiff G k s t h]
  constructor
  · intro hEq; rw [hEq]
  · intro hfin
    exact congrArg Subtype.val (edgeSet_ext_of_toFinset_eq hfin)

/-- Edge color class `C_e := {f ∈ E(F_k(G)) : φ(f) = e}` in `G.tokenGraph k`
(Definition 1.1). -/
def tokenEdgeFiber [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (e : Sym2 V) :
    Set (G.tokenGraph k).edgeSet :=
  {f | (tokenEdgeLabeling G k f : Sym2 V) = e}

private lemma mem_tokenEdgeFiber_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (e : Sym2 V) (f : (G.tokenGraph k).edgeSet) :
    f ∈ tokenEdgeFiber G k e ↔ (tokenEdgeLabeling G k f : Sym2 V) = e :=
  Iff.rfl

/-- Characterization of the edge fiber `tokenEdgeFiber G k e.1` via symmetric difference: an edge
`s(s, t)` of `G.tokenGraph k` lies in `tokenEdgeFiber G k e.1` iff
`symmDiff s.1 t.1 = e.1.toFinset`. -/
theorem mem_tokenEdgeFiber_iff_symmDiff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (e : G.edgeSet) (s t : {s : Finset V // s.card = k}) (h : (G.tokenGraph k).Adj s t) :
    ⟨s(s, t), h⟩ ∈ tokenEdgeFiber G k e.1 ↔ symmDiff s.1 t.1 = e.1.toFinset := by
  rw [mem_tokenEdgeFiber_iff, tokenEdgeLabeling_eq_iff_symmDiff]

/-- The canonical token-move edge labeling `tokenEdgeLabeling G k` is a proper edge-coloring of
`G.tokenGraph k`. -/
theorem isProperEdgeColoring_tokenEdgeLabeling [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    (G.tokenGraph k).IsProperEdgeColoring (tokenEdgeLabeling G k) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro s t₁ t₂ h₁ h₂ hcol
  have hsd₁ := tokenEdgeLabeling_toFinset_eq_symmDiff G k s t₁ h₁
  have hsd₂ := tokenEdgeLabeling_toFinset_eq_symmDiff G k s t₂ h₂
  have hval : (tokenEdgeLabeling G k ⟨s(s, t₁), h₁⟩ : Sym2 V).toFinset =
      (tokenEdgeLabeling G k ⟨s(s, t₂), h₂⟩ : Sym2 V).toFinset :=
    congrArg (fun x : G.edgeSet ↦ (x : Sym2 V).toFinset) hcol
  rw [hsd₁, hsd₂] at hval
  exact Subtype.ext (by
    rw [← symmDiff_symmDiff_cancel_left s.1 t₁.1, ← symmDiff_symmDiff_cancel_left s.1 t₂.1, hval])

private lemma symmDiff_insert_erase_local [DecidableEq V] {A : Finset V} {u v : V}
    (hu : u ∈ A) (hv : v ∉ A) :
    symmDiff A (insert v (A.erase u)) = {u, v} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all

private lemma tokenGraph_swap_adj_and_get [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (S : {s : Finset V // s.card = k}) {u v : V} (huv : G.Adj u v)
    (hu : u ∈ S.1) (hv : v ∉ S.1) :
    ∃ (T : {s : Finset V // s.card = k}) (hST : (G.tokenGraph k).Adj S T),
      ((tokenEdgeLabeling G k).get S T hST : Sym2 V) = s(u, v) := by
  have hv_er : v ∉ S.1.erase u := fun hm ↦ hv (Finset.mem_of_mem_erase hm)
  let T : {s : Finset V // s.card = k} :=
    ⟨insert v (S.1.erase u), by
      rw [Finset.card_insert_of_notMem hv_er, Finset.card_erase_add_one hu, S.2]⟩
  have hST : (G.tokenGraph k).Adj S T :=
    (tokenGraph_adj_iff_exists_insert_erase G k S T).mpr ⟨u, v, huv, hu, hv, rfl⟩
  exact ⟨T, hST, tokenEdgeLabeling_get G k S T hST u v huv (symmDiff_insert_erase_local hu hv)⟩

/-- Single-token swap characterization of `tokenEdgeFiber G k s(u, v)` for `G.Adj u v`:
an edge `f` of `G.tokenGraph k` belongs to `tokenEdgeFiber G k s(u, v)` iff `f` joins some
`k`-subset `S` with `u ∈ S` and `v ∉ S` to `insert v (S.1.erase u)`. -/
theorem mem_tokenEdgeFiber_iff_exists_swap [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {u v : V} (huv : G.Adj u v) (f : (G.tokenGraph k).edgeSet) :
    f ∈ tokenEdgeFiber G k s(u, v) ↔
      ∃ (S : {s : Finset V // s.card = k}) (hu : u ∈ S.1) (hv : v ∉ S.1),
        (f : Sym2 {s : Finset V // s.card = k}) =
          s(S, ⟨insert v (S.1.erase u), by
            rw [Finset.card_insert_of_notMem (fun hm ↦ hv (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_add_one hu, S.2]⟩) := by
  rw [mem_tokenEdgeFiber_iff]
  constructor
  · rcases f with ⟨z, hz⟩
    induction z using Sym2.inductionOn with | _ s₁ s₂ =>
    intro hlbl
    obtain ⟨a, b, hab, ha, hb, hs₂⟩ := (tokenGraph_adj_iff_exists_insert_erase G k s₁ s₂).mp hz
    have hab_eq : s(a, b) = s(u, v) :=
      (tokenEdgeLabeling_apply G k s₁ s₂ hz a b hab
        (hs₂ ▸ symmDiff_insert_erase_local ha hb)).symm.trans hlbl
    rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s₁, ha, hb, congrArg (s(s₁, ·)) (Subtype.ext hs₂)⟩
    · have hb_mem : b ∈ s₂.1 := hs₂ ▸ Finset.mem_insert_self b (s₁.1.erase a)
      have ha_not : a ∉ s₂.1 := fun has ↦ by
        rw [hs₂, Finset.mem_insert, Finset.mem_erase] at has
        rcases has with hba | ⟨hne, _⟩
        · exact hab.ne hba
        · exact hne rfl
      have hs₁ : s₁.1 = insert a (s₂.1.erase b) := by
        ext x
        rw [hs₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all [hab.ne]
      exact ⟨s₂, hb_mem, ha_not, Sym2.eq_swap.trans (congrArg (s(s₂, ·)) (Subtype.ext hs₁))⟩
  · rintro ⟨S, hu, hv, hf_eq⟩
    let T : {s : Finset V // s.card = k} :=
      ⟨insert v (S.1.erase u), by
        rw [Finset.card_insert_of_notMem (fun hm ↦ hv (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_add_one hu, S.2]⟩
    have hST : (G.tokenGraph k).Adj S T :=
      (tokenGraph_adj_iff_exists_insert_erase G k S T).mpr ⟨u, v, huv, hu, hv, rfl⟩
    have hf_sub : f = ⟨s(S, T), hST⟩ := Subtype.ext hf_eq
    rw [hf_sub]
    exact tokenEdgeLabeling_apply G k S T hST u v huv (symmDiff_insert_erase_local hu hv)

private lemma tokenGraph_pair_of_share_fst [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V - 2)
    {a b d : V} (hab : G.Adj a b) (had : G.Adj a d) :
    ∃ (S T₁ T₂ : {s : Finset V // s.card = k})
      (h₁ : (G.tokenGraph k).Adj S T₁) (h₂ : (G.tokenGraph k).Adj S T₂),
      ((tokenEdgeLabeling G k).get S T₁ h₁ : Sym2 V) = s(a, b) ∧
      ((tokenEdgeLabeling G k).get S T₂ h₂ : Sym2 V) = s(a, d) := by
  let U : Finset V := Finset.univ \ {a, b, d}
  have htri : ({a, b, d} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le a {b, d}).trans (Nat.add_le_add_right (Finset.card_insert_le b {d}) 1)
  have hUcard : k - 1 ≤ U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨R, hRU, hRcard⟩ := Finset.exists_subset_card_eq hUcard
  have haR : a ∉ R := fun ha ↦
    (Finset.mem_sdiff.mp (hRU ha)).2 (Finset.mem_insert_self a {b, d})
  have hbR : b ∉ R := fun hb ↦
    (Finset.mem_sdiff.mp (hRU hb)).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b {d}))
  have hdR : d ∉ R := fun hd ↦
    (Finset.mem_sdiff.mp (hRU hd)).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))
  let S : {s : Finset V // s.card = k} :=
    ⟨insert a R, by rw [Finset.card_insert_of_notMem haR, hRcard]; omega⟩
  have haS : a ∈ S.1 := Finset.mem_insert_self a R
  have hbS : b ∉ S.1 := fun hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact G.loopless.irrefl b hab
    · exact hbR hb'
  have hdS : d ∉ S.1 := fun hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact G.loopless.irrefl d had
    · exact hdR hd'
  obtain ⟨T₁, h₁, hget₁⟩ := tokenGraph_swap_adj_and_get S hab haS hbS
  obtain ⟨T₂, h₂, hget₂⟩ := tokenGraph_swap_adj_and_get S had haS hdS
  exact ⟨S, T₁, T₂, h₁, h₂, hget₁, hget₂⟩

private lemma tokenGraph_pair_of_disjoint [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V - 2)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hdisj : Disjoint ({a, b} : Finset V) {c, d}) :
    ∃ (S T₁ T₂ : {s : Finset V // s.card = k})
      (h₁ : (G.tokenGraph k).Adj S T₁) (h₂ : (G.tokenGraph k).Adj S T₂),
      ((tokenEdgeLabeling G k).get S T₁ h₁ : Sym2 V) = s(a, b) ∧
      ((tokenEdgeLabeling G k).get S T₂ h₂ : Sym2 V) = s(c, d) := by
  let U : Finset V := Finset.univ \ {a, b, c, d}
  have hquad : ({a, b, c, d} : Finset V).card ≤ 4 :=
    (Finset.card_insert_le a _).trans <|
      Nat.add_le_add_right ((Finset.card_insert_le b _).trans
        (Nat.add_le_add_right (Finset.card_insert_le c {d}) 1)) 1
  have hUcard : k - 2 ≤ U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨R, hRU, hRcard⟩ := Finset.exists_subset_card_eq hUcard
  have haR : a ∉ R := fun h ↦
    (Finset.mem_sdiff.mp (hRU h)).2 (Finset.mem_insert_self a {b, c, d})
  have hbR : b ∉ R := fun h ↦
    (Finset.mem_sdiff.mp (hRU h)).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c, d}))
  have hcR : c ∉ R := fun h ↦
    (Finset.mem_sdiff.mp (hRU h)).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c {d})))
  have hdR : d ∉ R := fun h ↦
    (Finset.mem_sdiff.mp (hRU h)).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))))
  have had : a ≠ d := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_self a {b}) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hac : a ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_self a {b}) (h ▸ Finset.mem_insert_self c {d})
  have hbd : b ≠ d := fun h ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let S : {s : Finset V // s.card = k} :=
    ⟨insert a (insert d R), by
      rw [Finset.card_insert_of_notMem (fun hm ↦ by
            rcases Finset.mem_insert.mp hm with h | h
            · exact had h
            · exact haR h),
        Finset.card_insert_of_notMem hdR, hRcard]
      omega⟩
  have haS : a ∈ S.1 := Finset.mem_insert_self a (insert d R)
  have hdS : d ∈ S.1 := Finset.mem_insert_of_mem (Finset.mem_insert_self d R)
  have hbS : b ∉ S.1 := fun hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact G.loopless.irrefl b hab
    · rcases Finset.mem_insert.mp hb' with h | h
      · exact hbd h
      · exact hbR h
  have hcS : c ∉ S.1 := fun hc ↦ by
    rcases Finset.mem_insert.mp hc with h | hc'
    · exact hac h.symm
    · rcases Finset.mem_insert.mp hc' with rfl | h
      · exact G.loopless.irrefl c hcd
      · exact hcR h
  obtain ⟨T₁, h₁, hget₁⟩ := tokenGraph_swap_adj_and_get S hab haS hbS
  obtain ⟨T₂, h₂, hget₂⟩ := tokenGraph_swap_adj_and_get S hcd.symm hdS hcS
  exact ⟨S, T₁, T₂, h₁, h₂, hget₁, hget₂.trans Sym2.eq_swap⟩

/-- When `2 ≤ k` and `k ≤ Fintype.card V - 2`, `tokenEdgeLabeling G k` is a complete proper
edge-coloring of `G.tokenGraph k`. -/
theorem isCompleteEdgeColoring_tokenEdgeLabeling [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V - 2) :
    (G.tokenGraph k).IsCompleteEdgeColoring (tokenEdgeLabeling G k) := by
  rw [isCompleteEdgeColoring_iff_forall_adj]
  refine ⟨isProperEdgeColoring_tokenEdgeLabeling G k, fun e ↦ ?_, fun e f hef ↦ ?_⟩
  · rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with | _ a b =>
    obtain ⟨S, T₁, _, h₁, _, hg₁, _⟩ :=
      tokenGraph_pair_of_share_fst (by omega : 1 ≤ k) hkn (he₀ : G.Adj a b) he₀
    exact ⟨⟨s(S, T₁), h₁⟩, Subtype.ext hg₁⟩
  · rcases e with ⟨e₀, he₀⟩
    rcases f with ⟨f₀, hf₀⟩
    induction e₀ using Sym2.ind with | _ a b =>
    induction f₀ using Sym2.ind with | _ c d =>
    have hab : G.Adj a b := he₀
    have hcd : G.Adj c d := hf₀
    by_cases hdisj : Disjoint ({a, b} : Finset V) {c, d}
    · obtain ⟨S, T₁, T₂, h₁, h₂, hg₁, hg₂⟩ :=
        tokenGraph_pair_of_disjoint hk hkn hab hcd hdisj
      exact ⟨S, T₁, T₂, h₁, h₂, Subtype.ext hg₁, Subtype.ext hg₂⟩
    · obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hdisj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
      · subst hx
        obtain ⟨S, T₁, T₂, h₁, h₂, hg₁, hg₂⟩ :=
          tokenGraph_pair_of_share_fst (by omega) hkn hab hcd
        exact ⟨S, T₁, T₂, h₁, h₂, Subtype.ext hg₁, Subtype.ext hg₂⟩
      · subst hx
        obtain ⟨S, T₁, T₂, h₁, h₂, hg₁, hg₂⟩ :=
          tokenGraph_pair_of_share_fst (by omega) hkn hab hcd.symm
        exact ⟨S, T₁, T₂, h₁, h₂, Subtype.ext hg₁, Subtype.ext (hg₂.trans Sym2.eq_swap)⟩
      · subst hx
        obtain ⟨S, T₁, T₂, h₁, h₂, hg₁, hg₂⟩ :=
          tokenGraph_pair_of_share_fst (by omega) hkn hab.symm hcd
        exact ⟨S, T₁, T₂, h₁, h₂, Subtype.ext (hg₁.trans Sym2.eq_swap), Subtype.ext hg₂⟩
      · subst hx
        obtain ⟨S, T₁, T₂, h₁, h₂, hg₁, hg₂⟩ :=
          tokenGraph_pair_of_share_fst (by omega) hkn hab.symm hcd.symm
        exact ⟨S, T₁, T₂, h₁, h₂, Subtype.ext (hg₁.trans Sym2.eq_swap),
          Subtype.ext (hg₂.trans Sym2.eq_swap)⟩

/-- For `2 ≤ k ≤ Fintype.card V - 2`, `G.tokenGraph k` admits a complete proper edge-coloring
with `#G.edgeFinset` colors. -/
theorem isCompletelyEdgeColorable_tokenGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V - 2) :
    (G.tokenGraph k).IsCompletelyEdgeColorable #G.edgeFinset := by
  have hc := isCompleteEdgeColoring_tokenEdgeLabeling G hk hkn
  let e : G.edgeSet ≃ Fin #G.edgeFinset := Fintype.equivFinOfCardEq G.card_edgeSet
  refine ⟨(tokenEdgeLabeling G k).compRight e, ?_⟩
  refine ⟨hc.1.compRight_of_injective e.injective, e.surjective.comp hc.2.1, fun a b hab ↦ ?_⟩
  obtain ⟨e₁, e₂, hadj, h₁, h₂⟩ := hc.2.2 (e.symm.injective.ne hab)
  exact ⟨e₁, e₂, hadj, by simp [h₁], by simp [h₂]⟩

/-- For `2 ≤ k ≤ Fintype.card V - 2`, the achromatic index of `G.tokenGraph k` is at least
`Nat.card G.edgeSet`. -/
theorem card_edgeSet_le_achromaticIndex_tokenGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V - 2) :
    (Nat.card G.edgeSet : ℕ∞) ≤ (G.tokenGraph k).achromaticIndex := by
  have hc := (isCompleteEdgeColoring_tokenEdgeLabeling G hk hkn).card_le_achromaticIndex
  rwa [ENat.card_eq_coe_natCard] at hc

/-- For `2 ≤ k ≤ Fintype.card V - 2`, the achromatic index of `G.tokenGraph k` is at least
`#G.edgeFinset`. -/
theorem card_edgeFinset_le_achromaticIndex_tokenGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V - 2) :
    (#G.edgeFinset : ℕ∞) ≤ (G.tokenGraph k).achromaticIndex := by
  rw [← G.card_edgeSet, ← Nat.card_eq_fintype_card]
  exact card_edgeSet_le_achromaticIndex_tokenGraph G hk hkn

/-- For all `n ≥ 2` and `2 ≤ k ≤ n - 2`, the achromatic index of `johnsonGraph (Fin n) k` is at
least `n.choose 2`. -/
theorem choose_two_le_achromaticIndex_johnsonGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    (n.choose 2 : ℕ∞) ≤ (johnsonGraph (Fin n) k).achromaticIndex := by
  have hadd : k + 2 ≤ n := (Nat.le_sub_iff_add_le hn).mp hkn
  have hkn' : k ≤ Fintype.card (Fin n) - 2 := by
    rw [Fintype.card_fin, Nat.le_sub_iff_add_le hn]
    exact hadd
  have hcard : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [← hcard, ← tokenGraph_top_eq_johnsonGraph (Fin n) k]
  exact card_edgeFinset_le_achromaticIndex_tokenGraph (⊤ : SimpleGraph (Fin n)) hk hkn'

end TokenGraphEdgeColoring

/-! ### 3. Shared Edge-Decomposition Equivalence for `johnsonGraph V 2` -/

section JohnsonTwoEdgeEquiv

/-- The `2`-element subset `{i, j}` as a vertex of `johnsonGraph V 2`. -/
def pairSubtype {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    {s : Finset V // s.card = 2} :=
  ⟨{i, j}, Finset.card_pair hij⟩

/-- Definitional expansion of `pairSubtype`. -/
lemma pairSubtype_def {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    pairSubtype hij = ⟨{i, j}, Finset.card_pair hij⟩ := by
  rfl

/-- Underlying finset of `pairSubtype hij`. -/
@[simp, grind =]
theorem pairSubtype_val {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    (pairSubtype hij).1 = {i, j} := by
  rfl

/-- Symmetry of `pairSubtype` under reversing the inequality witness. -/
theorem pairSubtype_symm {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    pairSubtype hij.symm = pairSubtype hij :=
  Subtype.ext (Finset.pair_comm j i)

/-- Extensional characterization of equality between `pairSubtype` vertices. -/
theorem pairSubtype_eq_iff {V : Type*} [DecidableEq V] {i₁ j₁ i₂ j₂ : V}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    pairSubtype h₁ = pairSubtype h₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  rw [Subtype.ext_iff, pairSubtype_val, pairSubtype_val, Finset.ext_iff]
  constructor
  · intro h
    have hi : i₁ = i₂ ∨ i₁ = j₂ := by simpa using (h i₁).mp (Finset.mem_insert_self i₁ {j₁})
    have hj : j₁ = i₂ ∨ j₁ = j₂ := by
      simpa using (h j₁).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁))
    rcases hi with rfl | rfl <;> rcases hj with hj' | hj'
    · exact absurd hj'.symm h₁
    · exact Or.inl ⟨rfl, hj'⟩
    · exact Or.inr ⟨rfl, hj'⟩
    · exact absurd hj'.symm h₁
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [or_comm]

/-- Right-coordinate injectivity of `pairSubtype` when the first coordinate is fixed. -/
theorem pairSubtype_inj_right {V : Type*} [DecidableEq V] (i : V) {j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (h : pairSubtype hij = pairSubtype hik) : j = k := by
  rcases (pairSubtype_eq_iff hij hik).mp h with ⟨_, hjk⟩ | ⟨_, hkj⟩
  · exact hjk
  · exact absurd hkj.symm hij

/-- Canonical equivalence decomposing every edge of `johnsonGraph V 2` into its unique common
element `i : V` together with an edge of the complete graph on `{x : V // x ≠ i}`. -/
noncomputable def johnsonTwoEdgeEquiv (V : Type*) [DecidableEq V] :
    (johnsonGraph V 2).edgeSet ≃ Σ i : V, (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet :=
  have hmem : ∀ p : Σ i : V, (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet,
      p.2.1.map (fun x ↦ pairSubtype x.2.symm) ∈ (johnsonGraph V 2).edgeSet := by
    rintro ⟨i, ⟨e, he⟩⟩
    induction e using Sym2.inductionOn with | _ j k =>
    have hjk : j.1 ≠ k.1 := Subtype.coe_ne_coe.mpr ((top_adj j k).mp he)
    simp only [Sym2.map_mk, mem_edgeSet, johnsonGraph_adj, pairSubtype_val]
    have hinter : ({i, j.1} : Finset V) ∩ {i, k.1} = {i} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rcases h with hji | hjk'
          · exact hji
          · exact absurd hjk' hjk
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]
  let decode : (Σ i : V, (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet) →
      (johnsonGraph V 2).edgeSet :=
    fun p ↦ ⟨p.2.1.map (fun x ↦ pairSubtype x.2.symm), hmem p⟩
  have hbij : Function.Bijective decode := by
    constructor
    · rintro ⟨i₁, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨e₂, he₂⟩⟩ h
      have hval : e₁.map (fun x ↦ pairSubtype x.2.symm) =
          e₂.map (fun x ↦ pairSubtype x.2.symm) :=
        congrArg Subtype.val h
      induction e₁ using Sym2.inductionOn with | _ j₁ k₁ =>
      induction e₂ using Sym2.inductionOn with | _ j₂ k₂ =>
      simp only [Sym2.map_mk] at hval
      have hjk₁ : j₁.1 ≠ k₁.1 := Subtype.coe_ne_coe.mpr ((top_adj j₁ k₁).mp he₁)
      have hjk₂ : j₂.1 ≠ k₂.1 := Subtype.coe_ne_coe.mpr ((top_adj j₂ k₂).mp he₂)
      let interOf : Sym2 {s : Finset V // s.card = 2} → Finset V :=
        Sym2.lift ⟨fun u v ↦ u.1 ∩ v.1, fun _ _ ↦ Finset.inter_comm _ _⟩
      have hinter := congrArg interOf hval
      simp only [interOf, Sym2.lift_mk, pairSubtype_val] at hinter
      have hint₁ : ({i₁, j₁.1} : Finset V) ∩ {i₁, k₁.1} = {i₁} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [rfl, (j₁.2 (h.elim id (fun h' ↦
          (hjk₁ h').elim))).elim], by rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
      have hint₂ : ({i₂, j₂.1} : Finset V) ∩ {i₂, k₂.1} = {i₂} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [rfl, (j₂.2 (h.elim id (fun h' ↦
          (hjk₂ h').elim))).elim], by rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
      rw [hint₁, hint₂] at hinter
      obtain rfl : i₁ = i₂ := Finset.singleton_injective hinter
      rcases Sym2.eq_iff.mp hval with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · have hj' : j₁ = j₂ := Subtype.ext (pairSubtype_inj_right i₁ j₁.2.symm j₂.2.symm hj)
        have hk' : k₁ = k₂ := Subtype.ext (pairSubtype_inj_right i₁ k₁.2.symm k₂.2.symm hk)
        subst hj'; subst hk'; rfl
      · have hj' : j₁ = k₂ := Subtype.ext (pairSubtype_inj_right i₁ j₁.2.symm k₂.2.symm hj)
        have hk' : k₁ = j₂ := Subtype.ext (pairSubtype_inj_right i₁ k₁.2.symm j₂.2.symm hk)
        subst hj'; subst hk'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap))
    · rintro ⟨z, hz⟩
      induction z using Sym2.inductionOn with | _ s t =>
      have hcard : (s.1 ∩ t.1).card = 1 := by
        have h := (johnsonGraph_adj 2 s t).mp hz
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      have his : i ∈ s.1 := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).1
      have hit : i ∈ t.1 := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).2
      have hscard : (s.1.erase i).card = 1 := by
        have h := Finset.card_erase_add_one his
        rw [s.2] at h
        omega
      have htcard : (t.1.erase i).card = 1 := by
        have h := Finset.card_erase_add_one hit
        rw [t.2] at h
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hscard
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp htcard
      have hj_mem : j ∈ s.1.erase i := hj ▸ Finset.mem_singleton_self j
      have hk_mem : k ∈ t.1.erase i := hk ▸ Finset.mem_singleton_self k
      have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hki : k ≠ i := (Finset.mem_erase.mp hk_mem).1
      have hjk : j ≠ k := fun h ↦ hji <| by
        have hmem : j ∈ s.1 ∩ t.1 :=
          Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hj_mem, h ▸ Finset.mem_of_mem_erase hk_mem⟩
        rw [hi, Finset.mem_singleton] at hmem
        exact hmem
      have hs_eq : s = pairSubtype hji.symm := Subtype.ext <| by
        rw [pairSubtype_val, ← hj, Finset.insert_erase his]
      have ht_eq : t = pairSubtype hki.symm := Subtype.ext <| by
        rw [pairSubtype_val, ← hk, Finset.insert_erase hit]
      refine ⟨⟨i, ⟨s(⟨j, hji⟩, ⟨k, hki⟩), fun h ↦ hjk (congrArg Subtype.val h)⟩⟩, Subtype.ext ?_⟩
      simp only [decode, Sym2.map_mk]
      rw [← hs_eq, ← ht_eq]
  { toFun := Function.surjInv hbij.2
    invFun := decode
    left_inv := fun f ↦ Function.surjInv_eq hbij.2 f
    right_inv := fun p ↦ hbij.1 (Function.surjInv_eq hbij.2 (decode p)) }

/-- Underlying `Sym2` value of `(johnsonTwoEdgeEquiv V).symm p`. -/
@[simp]
theorem johnsonTwoEdgeEquiv_symm_apply_coe {V : Type*} [DecidableEq V]
    (p : Σ i : V, (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet) :
    ((johnsonTwoEdgeEquiv V).symm p : Sym2 {s : Finset V // s.card = 2}) =
      p.2.1.map (fun x ↦ pairSubtype x.2.symm) := by
  rfl

/-- Explicit `Sym2` value of `(johnsonTwoEdgeEquiv V).symm ⟨i, ⟨s(j, k), hadj⟩⟩`. -/
theorem johnsonTwoEdgeEquiv_symm_apply_val {V : Type*} [DecidableEq V] (i : V)
    {j k : {x : V // x ≠ i}} (hadj : s(j, k) ∈ (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet) :
    ((johnsonTwoEdgeEquiv V).symm ⟨i, ⟨s(j, k), hadj⟩⟩ : Sym2 {s : Finset V // s.card = 2}) =
      s(pairSubtype j.2.symm, pairSubtype k.2.symm) := by
  rfl

/-- Vertex-incidence characterization for edges in the image of `(johnsonTwoEdgeEquiv V).symm`. -/
theorem mem_johnsonTwoEdgeEquiv_symm_iff {V : Type*} [DecidableEq V] (i : V)
    (e : (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet)
    (v : {s : Finset V // s.card = 2}) :
    v ∈ (((johnsonTwoEdgeEquiv V).symm ⟨i, e⟩ : (johnsonGraph V 2).edgeSet) :
        Sym2 {s : Finset V // s.card = 2}) ↔
      ∃ w ∈ (e : Sym2 {x : V // x ≠ i}), v.1 = {i, w.1} := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.inductionOn with | _ j k =>
  rw [johnsonTwoEdgeEquiv_symm_apply_val]
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  simp only [Subtype.ext_iff, pairSubtype_val]

/-- Vertex-incidence characterization for edges of `johnsonGraph V 2` via
`johnsonTwoEdgeEquiv`. -/
theorem mem_edge_iff_johnsonTwoEdgeEquiv {V : Type*} [DecidableEq V]
    (f : (johnsonGraph V 2).edgeSet) (v : {s : Finset V // s.card = 2}) :
    v ∈ (f : Sym2 {s : Finset V // s.card = 2}) ↔
      ∃ w ∈ ((johnsonTwoEdgeEquiv V f).2 : Sym2 {x : V // x ≠ (johnsonTwoEdgeEquiv V f).1}),
        v.1 = {(johnsonTwoEdgeEquiv V f).1, w.1} := by
  have hf : f = (johnsonTwoEdgeEquiv V).symm (johnsonTwoEdgeEquiv V f) :=
    ((johnsonTwoEdgeEquiv V).symm_apply_apply f).symm
  conv_lhs => rw [hf]
  exact mem_johnsonTwoEdgeEquiv_symm_iff (johnsonTwoEdgeEquiv V f).1 (johnsonTwoEdgeEquiv V f).2 v

/-- Forward evaluation of `johnsonTwoEdgeEquiv` on an explicit edge
`s(pairSubtype hij, pairSubtype hik)`. -/
theorem johnsonTwoEdgeEquiv_mk_pairSubtype {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hadj : (johnsonGraph V 2).Adj (pairSubtype hij) (pairSubtype hik)) :
    johnsonTwoEdgeEquiv V ⟨s(pairSubtype hij, pairSubtype hik), hadj⟩ =
      ⟨i, ⟨s(⟨j, hij.symm⟩, ⟨k, hik.symm⟩), fun h ↦ hjk (congrArg Subtype.val h)⟩⟩ := by
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext rfl

/-- The common-element coordinate `(johnsonTwoEdgeEquiv V f).1` belongs to both endpoint
`2`-subsets of `f`. -/
theorem johnsonTwoEdgeEquiv_fst_mem_of_mem {V : Type*} [DecidableEq V]
    {f : (johnsonGraph V 2).edgeSet} {v : {s : Finset V // s.card = 2}}
    (hv : v ∈ (f : Sym2 {s : Finset V // s.card = 2})) :
    (johnsonTwoEdgeEquiv V f).1 ∈ v.1 := by
  obtain ⟨w, _, hw⟩ := (mem_edge_iff_johnsonTwoEdgeEquiv f v).mp hv
  rw [hw]
  exact Finset.mem_insert_self _ _

/-- If `pairSubtype hij` is incident to `f` and `johnsonTwoEdgeEquiv V f = ⟨i, e⟩`, then
`⟨j, hij.symm⟩` is an endpoint of `e`. -/
theorem mem_snd_of_mem_pairSubtype_of_johnsonTwoEdgeEquiv_eq {V : Type*} [DecidableEq V]
    {f : (johnsonGraph V 2).edgeSet} {i j : V} (hij : i ≠ j)
    {e : (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet}
    (hf : johnsonTwoEdgeEquiv V f = ⟨i, e⟩)
    (hv : pairSubtype hij ∈ (f : Sym2 {s : Finset V // s.card = 2})) :
    ⟨j, hij.symm⟩ ∈ (e : Sym2 {x : V // x ≠ i}) := by
  obtain rfl : f = (johnsonTwoEdgeEquiv V).symm ⟨i, e⟩ :=
    (Equiv.eq_symm_apply (johnsonTwoEdgeEquiv V)).mpr hf
  obtain ⟨w, hw, hw_eq⟩ := (mem_johnsonTwoEdgeEquiv_symm_iff i e (pairSubtype hij)).mp hv
  rw [pairSubtype_val] at hw_eq
  have hmem : j ∈ ({i, w.1} : Finset V) :=
    hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  rcases Finset.mem_insert.mp hmem with hji | hjw
  · exact absurd hji.symm hij
  · obtain rfl : ⟨j, hij.symm⟩ = w := Subtype.ext (Finset.mem_singleton.mp hjw)
    exact hw

/-- Incident edges of `johnsonGraph V 2` sharing the same `johnsonTwoEdgeEquiv` center `i` map
to incident edges in `(⊤ : SimpleGraph {x : V // x ≠ i}).lineGraph`. -/
theorem lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq {V : Type*} [DecidableEq V]
    {f₁ f₂ : (johnsonGraph V 2).edgeSet} {i : V}
    {e₁ e₂ : (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet}
    (hadj : (johnsonGraph V 2).lineGraph.Adj f₁ f₂)
    (hf₁ : johnsonTwoEdgeEquiv V f₁ = ⟨i, e₁⟩)
    (hf₂ : johnsonTwoEdgeEquiv V f₂ = ⟨i, e₂⟩) :
    (⊤ : SimpleGraph {x : V // x ≠ i}).lineGraph.Adj e₁ e₂ := by
  obtain rfl : f₁ = (johnsonTwoEdgeEquiv V).symm ⟨i, e₁⟩ :=
    (Equiv.eq_symm_apply (johnsonTwoEdgeEquiv V)).mpr hf₁
  obtain rfl : f₂ = (johnsonTwoEdgeEquiv V).symm ⟨i, e₂⟩ :=
    (Equiv.eq_symm_apply (johnsonTwoEdgeEquiv V)).mpr hf₂
  obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := (mem_johnsonTwoEdgeEquiv_symm_iff i e₁ v).mp hv₁
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := (mem_johnsonTwoEdgeEquiv_symm_iff i e₂ v).mp hv₂
  have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg (johnsonTwoEdgeEquiv V).symm (by rw [h]))
  have hw_eq : w₁ = w₂ := by
    have hmem : w₁.1 ∈ ({i, w₂.1} : Finset V) :=
      hw₂_eq ▸ hw₁_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁.1)
    rcases Finset.mem_insert.mp hmem with hwi | hw
    · exact absurd hwi w₁.2
    · exact Subtype.ext (Finset.mem_singleton.mp hw)
  exact lineGraph_adj_iff_exists.mpr ⟨he_ne, w₁, hw₁, hw_eq ▸ hw₂⟩

private lemma sigma_eq_cast_of_fst_eq {α : Type*} {β : α → Type*}
    (x y : Σ a, β a) (h : x.1 = y.1) : y = ⟨x.1, h.symm ▸ y.2⟩ := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  dsimp only at h
  subst h
  rfl

/-- Two incident edges of `johnsonGraph V 2` share a common vertex `v` containing both
`johnsonTwoEdgeEquiv` centers, and when those centers coincide they map to incident edges in the
corresponding complete-graph fiber. -/
theorem johnsonTwoEdgeEquiv_adj_symm {V : Type*} [DecidableEq V]
    {f₁ f₂ : (johnsonGraph V 2).edgeSet}
    (hadj : (johnsonGraph V 2).lineGraph.Adj f₁ f₂) :
    ∃ v : {s : Finset V // s.card = 2},
      v ∈ (f₁ : Sym2 {s : Finset V // s.card = 2}) ∧
      v ∈ (f₂ : Sym2 {s : Finset V // s.card = 2}) ∧
      (johnsonTwoEdgeEquiv V f₁).1 ∈ v.1 ∧
      (johnsonTwoEdgeEquiv V f₂).1 ∈ v.1 ∧
      ∀ h : (johnsonTwoEdgeEquiv V f₁).1 = (johnsonTwoEdgeEquiv V f₂).1,
        (⊤ : SimpleGraph {x : V // x ≠ (johnsonTwoEdgeEquiv V f₁).1}).lineGraph.Adj
          (johnsonTwoEdgeEquiv V f₁).2
          (h.symm ▸ (johnsonTwoEdgeEquiv V f₂).2) := by
  obtain ⟨_, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
  refine ⟨v, hv₁, hv₂, johnsonTwoEdgeEquiv_fst_mem_of_mem hv₁,
    johnsonTwoEdgeEquiv_fst_mem_of_mem hv₂, fun h ↦ ?_⟩
  exact lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq hadj rfl
    (sigma_eq_cast_of_fst_eq (johnsonTwoEdgeEquiv V f₁) (johnsonTwoEdgeEquiv V f₂) h)

/-- Line-graph adjacency inside a single fiber of `(johnsonTwoEdgeEquiv V).symm` matches
line-graph adjacency in `(⊤ : SimpleGraph {x : V // x ≠ i})`. -/
theorem johnsonTwoEdgeEquiv_symm_lineGraph_adj_iff {V : Type*} [DecidableEq V] (i : V)
    (e₁ e₂ : (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet) :
    (johnsonGraph V 2).lineGraph.Adj
        ((johnsonTwoEdgeEquiv V).symm ⟨i, e₁⟩)
        ((johnsonTwoEdgeEquiv V).symm ⟨i, e₂⟩) ↔
      (⊤ : SimpleGraph {x : V // x ≠ i}).lineGraph.Adj e₁ e₂ := by
  constructor
  · intro hadj
    exact lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq hadj
      ((johnsonTwoEdgeEquiv V).apply_symm_apply _)
      ((johnsonTwoEdgeEquiv V).apply_symm_apply _)
  · intro hadj
    obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
    refine lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hne ?_, pairSubtype w.2.symm, ?_, ?_⟩
    · exact eq_of_heq (Sigma.ext_iff.mp ((johnsonTwoEdgeEquiv V).symm.injective h)).2
    · rw [mem_johnsonTwoEdgeEquiv_symm_iff]
      exact ⟨w, hw₁, rfl⟩
    · rw [mem_johnsonTwoEdgeEquiv_symm_iff]
      exact ⟨w, hw₂, rfl⟩

/-- Edges from distinct fibers `i ≠ j` of `(johnsonTwoEdgeEquiv V).symm` are adjacent in
`(johnsonGraph V 2).lineGraph` whenever the `i`-fiber edge is incident to `j` and the `j`-fiber
edge is incident to `i`. -/
theorem johnsonTwoEdgeEquiv_symm_lineGraph_adj_of_ne {V : Type*} [DecidableEq V] {i j : V}
    (hij : i ≠ j) {e₁ : (⊤ : SimpleGraph {x : V // x ≠ i}).edgeSet}
    {e₂ : (⊤ : SimpleGraph {x : V // x ≠ j}).edgeSet}
    (he₁ : ⟨j, hij.symm⟩ ∈ (e₁ : Sym2 {x : V // x ≠ i}))
    (he₂ : ⟨i, hij⟩ ∈ (e₂ : Sym2 {x : V // x ≠ j})) :
    (johnsonGraph V 2).lineGraph.Adj
      ((johnsonTwoEdgeEquiv V).symm ⟨i, e₁⟩)
      ((johnsonTwoEdgeEquiv V).symm ⟨j, e₂⟩) := by
  refine lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hij ?_, pairSubtype hij, ?_, ?_⟩
  · exact congrArg Sigma.fst ((johnsonTwoEdgeEquiv V).symm.injective h)
  · rw [mem_johnsonTwoEdgeEquiv_symm_iff]
    exact ⟨⟨j, hij.symm⟩, he₁, rfl⟩
  · rw [mem_johnsonTwoEdgeEquiv_symm_iff]
    exact ⟨⟨i, hij⟩, he₂, Finset.pair_comm i j⟩

end JohnsonTwoEdgeEquiv

end Papers.arxiv_2608_05056
