module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Graph-Theoretic Definitions for $2$-Factors of Hamiltonian Graphs

Foundational graph-theoretic definitions and structural bridges for the formalization of
Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), stated on `Mathlib` and
`PaperLib`'s canonical `SimpleGraph V` and `SimpleGraph.IsKFactor` carriers inside
`namespace Papers.arxiv_2605_11288`:

1. **Edge-endpoint and set-neighborhood operations** (`edgeVerts`, `setNeighborSet`, `DominatesIn`):
   endpoint union $V(E) = \bigcup_{e \in E} e$, vertex-set neighborhood
   $N_G(S) = \bigcup_{v \in S} N_G(v)$, and vertex-set domination ($e_G(x, S) > 0$ for all
   $x \in T$).
2. **$2$-factors, cycle counts, and Hamilton cycles** (`IsTwoFactor`, `cycleCount`,
   `HasTwoFactorWithCycles`, `HasTwoFactorAtMostCycles`, `IsHamiltonCycleOn`, `IsHamiltonCycle`):
   spanning $2$-regular subgraphs $F \le G$, component count `Nat.card F.ConnectedComponent`,
   isomorphism of every component of a finite $2$-regular graph to a cycle graph of length at least
   $3$, and equivalence between spanning Hamilton cycle subgraphs and `SimpleGraph.IsHamiltonian`
   for $|V| \ge 3$.
3. **Implanted $4$-cycles and auxiliary graphs** (`DisjointEdges`, `FormsC4`, `IsImplantedC4Pair`,
   `implantedC4Graph`, `implantedC4InduceCount`, `manyC4Verts`, `manyC4SetVerts`):
   pairs of non-incident edges forming a $C_4$ in $G$, implanted $C_4$'s in a $2$-factor
   $\mathscr{C}$ and the auxiliary graph $H_{\mathscr{C}}$ on $E(\mathscr{C})$, and dense-$C_4$
   vertex sets $M_{G,\zeta}(e)$ and $M_{G,\zeta}(E)$.

## Main declarations

- `Papers.arxiv_2605_11288.edgeVerts`, `Papers.arxiv_2605_11288.setNeighborSet`,
  `Papers.arxiv_2605_11288.DominatesIn`
- `Papers.arxiv_2605_11288.IsTwoFactor`, `Papers.arxiv_2605_11288.cycleCount`,
  `Papers.arxiv_2605_11288.HasTwoFactorWithCycles`,
  `Papers.arxiv_2605_11288.HasTwoFactorAtMostCycles`
- `Papers.arxiv_2605_11288.IsHamiltonCycleOn`, `Papers.arxiv_2605_11288.IsHamiltonCycle`,
  `Papers.arxiv_2605_11288.exists_isHamiltonCycle_iff_isHamiltonian`
- `Papers.arxiv_2605_11288.DisjointEdges`, `Papers.arxiv_2605_11288.FormsC4`,
  `Papers.arxiv_2605_11288.IsImplantedC4Pair`, `Papers.arxiv_2605_11288.implantedC4Graph`,
  `Papers.arxiv_2605_11288.implantedC4InduceCount`
- `Papers.arxiv_2605_11288.manyC4Verts`, `Papers.arxiv_2605_11288.manyC4SetVerts`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 1 (`main.tex:377-383`): Hamilton cycles, Hamiltonian graphs, and $2$-factors.
  - Section 2 (`main.tex:426-443`): $V(E)$, $N_G(S)$, $C_4$-formation, and implanted $C_4$'s.
  - Section 4.2 (`main.tex:651-653`): domination of a vertex set in a graph.
  - Section 5.2 (`main.tex:832-833, 851-853`): auxiliary graph $H_{\mathscr{C}}$ and vertex sets
    $M_{G,\zeta}(xy)$, $M_{G,\zeta}(E)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Section 1: Edge-Endpoint Sets, Set Neighborhoods, and Domination -/

section BasicGraphSets

variable {V : Type*}

/-- The set $V(E) = \bigcup_{e \in E} e$ of all vertices incident to at least one unordered pair in
`E`. -/
@[expose] def edgeVerts (E : Set (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ E, v ∈ e}

theorem edgeVerts_def (E : Set (Sym2 V)) :
    edgeVerts E = {v : V | ∃ e ∈ E, v ∈ e} := rfl

@[simp]
theorem mem_edgeVerts_iff {E : Set (Sym2 V)} {v : V} :
    v ∈ edgeVerts E ↔ ∃ e ∈ E, v ∈ e := Iff.rfl

@[simp]
theorem edgeVerts_empty : edgeVerts (∅ : Set (Sym2 V)) = ∅ := by
  ext v
  simp

@[simp]
theorem edgeVerts_singleton (x y : V) :
    edgeVerts ({s(x, y)} : Set (Sym2 V)) = {x, y} := by
  ext v
  simp

@[simp]
theorem edgeVerts_union (E₁ E₂ : Set (Sym2 V)) :
    edgeVerts (E₁ ∪ E₂) = edgeVerts E₁ ∪ edgeVerts E₂ := by
  ext v
  simp [or_and_right, exists_or]

theorem edgeVerts_iUnion {ι : Type*} (E : ι → Set (Sym2 V)) :
    edgeVerts (⋃ i, E i) = ⋃ i, edgeVerts (E i) := by
  ext v
  simp only [mem_edgeVerts_iff, mem_iUnion]
  exact ⟨fun ⟨e, ⟨i, he⟩, hv⟩ ↦ ⟨i, e, he, hv⟩, fun ⟨i, e, he, hv⟩ ↦ ⟨e, ⟨i, he⟩, hv⟩⟩

theorem edgeVerts_mono {E₁ E₂ : Set (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeVerts E₁ ⊆ edgeVerts E₂ :=
  fun _ ⟨e, he, hv⟩ ↦ ⟨e, h he, hv⟩

/-- Each unordered pair in `E` contributes at most $2$ endpoints, so `|V(E)| ≤ 2 |E|`. -/
theorem ncard_edgeVerts_le_two_mul [Finite V] (E : Set (Sym2 V)) :
    (edgeVerts E).ncard ≤ 2 * E.ncard := by
  classical
  have hEfin : E.Finite := Set.toFinite E
  let Efin : Finset (Sym2 V) := hEfin.toFinset
  have hsub : edgeVerts E ⊆ ↑(Efin.biUnion Sym2.toFinset) := by
    intro v hv
    rcases mem_edgeVerts_iff.mp hv with ⟨e, he, hve⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨e, (Set.Finite.mem_toFinset hEfin).mpr he, Sym2.mem_toFinset.mpr hve⟩
  have hcard2 : ∀ e : Sym2 V, e.toFinset.card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.toFinset_mk_eq]
      exact (Finset.card_insert_le x {y}).trans (by simp)
  calc
    (edgeVerts E).ncard ≤ (↑(Efin.biUnion Sym2.toFinset) : Set V).ncard :=
      ncard_le_ncard hsub (Set.toFinite _)
    _ = (Efin.biUnion Sym2.toFinset).card := ncard_coe_finset _
    _ ≤ ∑ e ∈ Efin, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Efin, 2 := Finset.sum_le_sum fun e _ ↦ hcard2 e
    _ = 2 * Efin.card := by simp [Nat.mul_comm]
    _ = 2 * E.ncard := by
      rw [← hEfin.coe_toFinset, ncard_coe_finset]

/-- The union $N_G(S) = \bigcup_{v \in S} N_G(v)$ of neighborhoods of vertices in `S`. -/
@[expose] def setNeighborSet (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ v ∈ S, G.neighborSet v

theorem setNeighborSet_def (G : SimpleGraph V) (S : Set V) :
    setNeighborSet G S = ⋃ v ∈ S, G.neighborSet v := rfl

@[simp]
theorem mem_setNeighborSet_iff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ setNeighborSet G S ↔ ∃ v ∈ S, G.Adj v u := by
  simp [setNeighborSet]

@[simp]
theorem setNeighborSet_empty (G : SimpleGraph V) :
    setNeighborSet G ∅ = ∅ := by
  ext u
  simp

theorem setNeighborSet_mono {G : SimpleGraph V} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    setNeighborSet G S₁ ⊆ setNeighborSet G S₂ := by
  intro u hu
  rcases mem_setNeighborSet_iff.mp hu with ⟨v, hv, hadj⟩
  exact mem_setNeighborSet_iff.mpr ⟨v, h hv, hadj⟩

theorem disjoint_of_isIndepSet_setNeighborSet {G : SimpleGraph V} {S : Set V}
    (hind : G.IsIndepSet S) : Disjoint S (setNeighborSet G S) := by
  rw [Set.disjoint_left]
  intro u huS huN
  rcases mem_setNeighborSet_iff.mp huN with ⟨v, hvS, hadj⟩
  exact hind hvS huS hadj.ne hadj

/-- In a $d$-regular finite graph, `|N_G(S)| ≤ d |S|`. -/
theorem ncard_setNeighborSet_le_mul_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Set V) :
    (setNeighborSet G S).ncard ≤ d * S.ncard := by
  classical
  let Sfin : Finset V := S.toFinset
  have hsub : setNeighborSet G S ⊆ ↑(Sfin.biUnion fun v ↦ G.neighborFinset v) := by
    intro u hu
    rcases mem_setNeighborSet_iff.mp hu with ⟨v, hv, hadj⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨v, mem_toFinset.mpr hv, (G.mem_neighborFinset v u).mpr hadj⟩
  calc
    (setNeighborSet G S).ncard ≤ (↑(Sfin.biUnion fun v ↦ G.neighborFinset v) : Set V).ncard :=
      ncard_le_ncard hsub (Set.toFinite _)
    _ = (Sfin.biUnion fun v ↦ G.neighborFinset v).card := ncard_coe_finset _
    _ ≤ ∑ v ∈ Sfin, (G.neighborFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ Sfin, G.degree v := rfl
    _ = ∑ _v ∈ Sfin, d := Finset.sum_congr rfl fun v _ ↦ hreg v
    _ = d * Sfin.card := by simp [Nat.mul_comm]
    _ = d * S.ncard := by
      have hS : (↑Sfin : Set V) = S := coe_toFinset S
      rw [← hS, ncard_coe_finset]

/-- Vertex set `S` dominates `T` in `G` if every `x ∈ T` has at least one neighbor in `S`. -/
@[expose] def DominatesIn (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ x ∈ T, ∃ s ∈ S, G.Adj x s

theorem dominatesIn_def (G : SimpleGraph V) (S T : Set V) :
    DominatesIn G S T ↔ ∀ x ∈ T, ∃ s ∈ S, G.Adj x s := Iff.rfl

@[simp]
theorem dominatesIn_empty_right (G : SimpleGraph V) (S : Set V) :
    DominatesIn G S ∅ :=
  fun _ hx ↦ False.elim hx

theorem DominatesIn.nonempty_of_nonempty {G : SimpleGraph V} {S T : Set V}
    (hdom : DominatesIn G S T) (hT : T.Nonempty) : S.Nonempty := by
  rcases hT with ⟨x, hx⟩
  rcases hdom x hx with ⟨s, hs, _⟩
  exact ⟨s, hs⟩

theorem DominatesIn.mono_graph {G₁ G₂ : SimpleGraph V} {S T : Set V}
    (hle : G₁ ≤ G₂) (hdom : DominatesIn G₁ S T) : DominatesIn G₂ S T :=
  fun x hx ↦ let ⟨s, hs, hadj⟩ := hdom x hx; ⟨s, hs, hle hadj⟩

theorem DominatesIn.anti_target {G : SimpleGraph V} {S T₁ T₂ : Set V}
    (hsub : T₁ ⊆ T₂) (hdom : DominatesIn G S T₂) : DominatesIn G S T₁ :=
  fun x hx ↦ hdom x (hsub hx)

end BasicGraphSets

/-! ### Section 2: $2$-Factors, Cycle Counts, and Hamilton Cycles -/

section TwoFactorsAndHamilton

variable {V : Type*}

/-- A **$2$-factor** of `G` is a spanning $2$-regular subgraph `F ≤ G`. -/
@[expose] def IsTwoFactor (G F : SimpleGraph V) : Prop :=
  G.IsKFactor F 2

theorem isTwoFactor_def (G F : SimpleGraph V) :
    IsTwoFactor G F ↔ G.IsKFactor F 2 := Iff.rfl

@[simp]
theorem isTwoFactor_iff {G F : SimpleGraph V} :
    IsTwoFactor G F ↔ G.IsKFactor F 2 := Iff.rfl

theorem isTwoFactor_iff_isRegularOfDegree {G F : SimpleGraph V} [F.LocallyFinite] :
    IsTwoFactor G F ↔ F ≤ G ∧ F.IsRegularOfDegree 2 :=
  SimpleGraph.isKFactor_iff_isRegularOfDegree

theorem IsTwoFactor.le {G F : SimpleGraph V} (h : IsTwoFactor G F) : F ≤ G := h.1

theorem IsTwoFactor.isRegularOfDegree {G F : SimpleGraph V} [F.LocallyFinite]
    (h : IsTwoFactor G F) : F.IsRegularOfDegree 2 :=
  (isTwoFactor_iff_isRegularOfDegree.mp h).2

theorem IsTwoFactor.of_isRegularOfDegree {G F : SimpleGraph V} [F.LocallyFinite]
    (hle : F ≤ G) (hreg : F.IsRegularOfDegree 2) : IsTwoFactor G F :=
  isTwoFactor_iff_isRegularOfDegree.mpr ⟨hle, hreg⟩

theorem IsTwoFactor.mono {G₁ G₂ F : SimpleGraph V} (hle : G₁ ≤ G₂) (h : IsTwoFactor G₁ F) :
    IsTwoFactor G₂ F :=
  h.mono_graph hle

/-- Every finite $2$-regular graph on `n` vertices has exactly `n` edges. -/
theorem ncard_edgeSet_of_isRegularOfDegree_two [Fintype V] {F : SimpleGraph V}
    [F.LocallyFinite] (hreg : F.IsRegularOfDegree 2) :
    F.edgeSet.ncard = Fintype.card V := by
  classical
  have hsum : ∑ v : V, F.degree v = 2 * F.edgeFinset.card := by
    rw [← F.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [SimpleGraph.degree]
    congr 1
    ext x
    simp
  have hreg_sum : ∑ v : V, F.degree v = 2 * Fintype.card V := by
    calc
      ∑ v : V, F.degree v = ∑ _v : V, 2 := Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have hcard : F.edgeFinset.card = Fintype.card V := by omega
  rw [← F.coe_edgeFinset, ncard_coe_finset, hcard]

theorem IsTwoFactor.ncard_edgeSet [Fintype V] {G F : SimpleGraph V} (h : IsTwoFactor G F) :
    F.edgeSet.ncard = Fintype.card V := by
  classical
  exact ncard_edgeSet_of_isRegularOfDegree_two h.isRegularOfDegree

private lemma nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  let _ : DecidableEq V := Classical.decEq V
  have hex_next : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj v w ∧ w ≠ u := by
    intro u v huv
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hcard : ((G.neighborFinset v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree, hreg v]
    have hne : ((G.neighborFinset v).erase u).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨w, hw⟩
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hv₀_ne : (G.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg v₀]
    omega
  obtain ⟨v₁, hv₁⟩ := hv₀_ne
  rw [G.mem_neighborFinset] at hv₁
  let nextVert : V → V → V := fun u v ↦
    if h : ∃ w : V, G.Adj v w ∧ w ≠ u then Classical.choose h else v
  let stepPair : ℕ → V × V := Nat.rec (v₀, v₁) (fun _ p ↦ (p.2, nextVert p.1 p.2))
  let f : ℕ → V := fun n ↦ (stepPair n).1
  have hadj_f : ∀ n : ℕ, G.Adj (f n) (f (n + 1)) := by
    intro n
    induction n with
    | zero => exact hv₁
    | succ n ih =>
      change G.Adj (f (n + 1)) (nextVert (f n) (f (n + 1)))
      dsimp only [nextVert]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact False.elim (h (hex_next (f n) (f (n + 1)) ih))
  have hne_f : ∀ n : ℕ, f (n + 2) ≠ f n := by
    intro n
    change nextVert (f n) (f (n + 1)) ≠ f n
    dsimp only [nextVert]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · exact False.elim (h (hex_next (f n) (f (n + 1)) (hadj_f n)))
  have hrep : ∃ b : ℕ, ∃ a < b, f a = f b := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) ↦ f i.1) (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j.1, i.1, hlt, heq⟩
    · exact ⟨i.1, j.1, hgt, heq.symm⟩
  have hb_ex : ∃ b : ℕ, (∃ a < b, f a = f b) ∧ ∀ b' < b, ¬ ∃ a < b', f a = f b' := by
    classical
    exact ⟨Nat.find hrep, Nat.find_spec hrep, fun b' hb' ↦ Nat.find_min hrep hb'⟩
  obtain ⟨b, ⟨a, hab, hfab⟩, hb_min⟩ := hb_ex
  have hab3 : a + 3 ≤ b := by
    by_contra hlt
    have hcases : b = a + 1 ∨ b = a + 2 := by omega
    rcases hcases with rfl | rfl
    · exact (hadj_f a).ne hfab
    · exact hne_f a hfab.symm
  have ha0 : a = 0 := by
    by_contra ha_ne
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h1 : f a' ∈ G.neighborFinset (f (a' + 1)) :=
      (G.mem_neighborFinset _ _).mpr (hadj_f a').symm
    have h2 : f (a' + 2) ∈ G.neighborFinset (f (a' + 1)) :=
      (G.mem_neighborFinset _ _).mpr (hadj_f (a' + 1))
    have h3 : f (b - 1) ∈ G.neighborFinset (f (a' + 1)) := by
      rw [G.mem_neighborFinset, hfab]
      have hb_eq : b - 1 + 1 = b := by omega
      exact hb_eq ▸ (hadj_f (b - 1)).symm
    have hsub : ({f a', f (a' + 2)} : Finset V) ⊆ G.neighborFinset (f (a' + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({f a', f (a' + 2)} : Finset V).card = 2 :=
      Finset.card_pair (hne_f a').symm
    have heq_nb : ({f a', f (a' + 2)} : Finset V) = G.neighborFinset (f (a' + 1)) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard_pair, G.card_neighborFinset_eq_degree, hreg (f (a' + 1))])
    rw [← heq_nb, Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with h3 | h3
    · exact hb_min (b - 1) (by omega) ⟨a', by omega, h3.symm⟩
    · exact hb_min (b - 1) (by omega) ⟨a' + 2, by omega, h3.symm⟩
  have hb3 : 3 ≤ b := by omega
  have : NeZero b := ⟨by omega⟩
  have hfb0 : f b = f 0 := hfab.symm.trans (congrArg f ha0)
  let g : Fin b → V := fun i ↦ f i.1
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hb_min j.1 j.2 ⟨i.1, hlt, hij⟩)
    · exact Fin.ext heq
    · exact False.elim (hb_min i.1 i.2 ⟨j.1, hgt, hij.symm⟩)
  have hg_adj_succ : ∀ i : Fin b, G.Adj (g i) (g (i + 1)) := by
    intro i
    dsimp only [g]
    have hmod : (i + 1).1 = if i.1 + 1 = b then 0 else i.1 + 1 := by
      have h1val : (1 : Fin b).1 = 1 := by
        rw [Fin.val_one' (n := b), Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1val]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split_ifs with h
    · rw [← hfb0]
      have hi := hadj_f i.1
      rwa [h] at hi
    · exact hadj_f i.1
  have hg_adj_pred : ∀ i : Fin b, G.Adj (g i) (g (i - 1)) := by
    intro i
    simpa [sub_add_cancel] using (hg_adj_succ (i - 1)).symm
  have hne_pm : ∀ i : Fin b, i - 1 ≠ i + 1 := by
    intro i heq
    have h2 : (1 : Fin b) + 1 = 0 := by
      calc (1 : Fin b) + 1 = (i + 1) - (i - 1) := by abel
        _ = (i + 1) - (i + 1) := by rw [heq]
        _ = 0 := sub_self _
    have hval := congrArg Fin.val h2
    have h1val : (1 : Fin b).1 = 1 := by
      rw [Fin.val_one' (n := b), Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hg_nb : ∀ i : Fin b, G.neighborFinset (g i) = {g (i - 1), g (i + 1)} := by
    intro i
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hg_adj_pred i
      · exact hg_adj_succ i
    · rw [Finset.card_pair (hg_inj.ne (hne_pm i)), G.card_neighborFinset_eq_degree, hreg (g i)]
  have hg_surj : Function.Surjective g := by
    intro w
    obtain ⟨p⟩ := hconn (g 0) w
    suffices ∀ {u v : V}, G.Walk u v → u ∈ Set.range g → v ∈ Set.range g from
      this p ⟨0, rfl⟩
    intro u v q
    induction q with
    | nil => exact fun hu ↦ hu
    | cons hux _ ih =>
      rintro ⟨i, rfl⟩
      have hx_mem : _ ∈ G.neighborFinset (g i) := (G.mem_neighborFinset _ _).mpr hux
      rw [hg_nb i, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      apply ih
      rcases hx_mem with hprev | hsucc
      · exact ⟨i - 1, hprev.symm⟩
      · exact ⟨i + 1, hsucc.symm⟩
  have hg_bij : Function.Bijective g := ⟨hg_inj, hg_surj⟩
  let e : Fin b ≃ V := Equiv.ofBijective g hg_bij
  have hcard : b = Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  let iso : cycleGraph b ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change G.Adj (g i) (g j) ↔ (cycleGraph b).Adj i j
        constructor
        · intro hadj
          have hj_mem : g j ∈ G.neighborFinset (g i) := (G.mem_neighborFinset _ _).mpr hadj
          rw [hg_nb i, Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with hj | hj
          · have hji : j = i - 1 := hg_inj hj
            have hij : i = j + 1 := eq_add_of_sub_eq hji.symm
            rw [hij]
            exact (TauCeti.cycleGraph_adj_add_one hb3 j).symm
          · have hji : j = i + 1 := hg_inj hj
            rw [hji]
            exact TauCeti.cycleGraph_adj_add_one hb3 i
        · intro hadj
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact hg_adj_succ i
          · exact (hg_adj_succ j).symm }
  have hadj_cast : ∀ {i j : Fin b},
      (cycleGraph (Fintype.card V)).Adj (Fin.cast hcard i) (Fin.cast hcard j) ↔
        (cycleGraph b).Adj i j := by
    intro i j
    suffices ∀ {m n : ℕ} (h : m = n) {x y : Fin m},
        (cycleGraph n).Adj (Fin.cast h x) (Fin.cast h y) ↔ (cycleGraph m).Adj x y from
      this hcard
    rintro m _ rfl x y
    rfl
  let castEquiv : Fin b ≃ Fin (Fintype.card V) :=
    { toFun := Fin.cast hcard
      invFun := Fin.cast hcard.symm
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  let iso_cast : cycleGraph b ≃g cycleGraph (Fintype.card V) :=
    { toEquiv := castEquiv
      map_rel_iff' := by
        intro i j
        exact hadj_cast }
  exact ⟨by omega, ⟨iso.symm.trans iso_cast⟩⟩

/-- Every connected component `K` of a finite $2$-regular graph induces a $2$-regular connected
graph on `K.supp` isomorphic to a cycle graph of length `K.supp.ncard ≥ 3`. -/
theorem connectedComponent_iso_cycleGraph_of_isRegularOfDegree_two [Finite V]
    {F : SimpleGraph V} [F.LocallyFinite] (hreg : F.IsRegularOfDegree 2)
    (K : F.ConnectedComponent) :
    3 ≤ Nat.card K.supp ∧ Nonempty (K.toSimpleGraph ≃g cycleGraph (Nat.card K.supp)) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hconn : K.toSimpleGraph.Connected := K.connected_toSimpleGraph
  have hregK : K.toSimpleGraph.IsRegularOfDegree 2 := by
    intro x
    rw [SimpleGraph.degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    have heq : (K.toSimpleGraph.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ =
        F.neighborFinset x.1 := by
      ext y
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_neighborFinset]
      constructor
      · rintro ⟨y', _, hadj, hy'⟩
        exact hy' ▸ hadj
      · intro hadj
        exact ⟨y, (K.mem_supp_congr_adj hadj).mp x.2, hadj, rfl⟩
    rw [heq]
    exact hreg x.1
  have hmain := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hregK
  have hcard : Fintype.card K = Nat.card K.supp := (Nat.card_eq_fintype_card (α := K)).symm
  rw [hcard] at hmain
  exact hmain

theorem three_le_ncard_supp_of_isRegularOfDegree_two [Finite V]
    {F : SimpleGraph V} [F.LocallyFinite] (hreg : F.IsRegularOfDegree 2)
    (K : F.ConnectedComponent) :
    3 ≤ K.supp.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact (connectedComponent_iso_cycleGraph_of_isRegularOfDegree_two hreg K).1

/-- The number of cycles (connected components) of a $2$-regular graph `F`. -/
@[expose] noncomputable def cycleCount (F : SimpleGraph V) : ℕ :=
  Nat.card F.ConnectedComponent

theorem cycleCount_def (F : SimpleGraph V) :
    cycleCount F = Nat.card F.ConnectedComponent := rfl

theorem cycleCount_pos [Finite V] [Nonempty V] (F : SimpleGraph V) :
    1 ≤ cycleCount F := by
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk (fun K ↦ K.exists_rep)
  have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary V)⟩
  exact Nat.succ_le_of_lt Nat.card_pos

theorem cycleCount_eq_one_iff_connected [Finite V] {F : SimpleGraph V} :
    cycleCount F = 1 ↔ F.Connected := by
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk (fun K ↦ K.exists_rep)
  rw [cycleCount, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨K, hK⟩
    rcases K.nonempty_supp with ⟨v, _⟩
    have : Nonempty V := ⟨v⟩
    refine ⟨fun x y ↦ ?_⟩
    exact ConnectedComponent.exact ((hK (F.connectedComponentMk x)).trans
      (hK (F.connectedComponentMk y)).symm)
  · intro hconn
    rcases hconn.nonempty with ⟨v⟩
    refine ⟨F.connectedComponentMk v, fun K ↦ ?_⟩
    rcases K.exists_rep with ⟨w, rfl⟩
    exact ConnectedComponent.sound (hconn.preconnected w v)

theorem three_mul_cycleCount_le_card [Fintype V] {F : SimpleGraph V}
    (hreg : F.IsKFactor F 2) : 3 * cycleCount F ≤ Fintype.card V := by
  classical
  have hreg2 : F.IsRegularOfDegree 2 := (SimpleGraph.isKFactor_iff_isRegularOfDegree.mp hreg).2
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
  rw [cycleCount, Nat.card_eq_fintype_card]
  have hpart : ∑ K : F.ConnectedComponent, K.supp.toFinset.card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_toFinset,
        ConnectedComponent.mem_supp_iff, iff_true]
      exact ⟨F.connectedComponentMk v, rfl⟩
    · intro K₁ _ K₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_toFinset,
        ConnectedComponent.mem_supp_iff]
      intro v hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  calc
    3 * Fintype.card F.ConnectedComponent = ∑ _K : F.ConnectedComponent, 3 := by
      simp [Nat.mul_comm]
    _ ≤ ∑ K : F.ConnectedComponent, K.supp.toFinset.card := by
      refine Finset.sum_le_sum fun K _ ↦ ?_
      have h3 := three_le_ncard_supp_of_isRegularOfDegree_two hreg2 K
      rwa [Set.ncard_eq_toFinset_card'] at h3
    _ = Fintype.card V := hpart

/-- Graph `G` contains a $2$-factor consisting of `k` cycles. -/
@[expose] def HasTwoFactorWithCycles (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F = k

theorem hasTwoFactorWithCycles_def (G : SimpleGraph V) (k : ℕ) :
    HasTwoFactorWithCycles G k ↔ ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F = k :=
  Iff.rfl

@[simp]
theorem hasTwoFactorWithCycles_iff {G : SimpleGraph V} {k : ℕ} :
    HasTwoFactorWithCycles G k ↔ ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F = k :=
  Iff.rfl

/-- Graph `G` contains a $2$-factor consisting of at most `k` cycles. -/
@[expose] def HasTwoFactorAtMostCycles (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F ≤ k

theorem hasTwoFactorAtMostCycles_def (G : SimpleGraph V) (k : ℕ) :
    HasTwoFactorAtMostCycles G k ↔ ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F ≤ k :=
  Iff.rfl

@[simp]
theorem hasTwoFactorAtMostCycles_iff {G : SimpleGraph V} {k : ℕ} :
    HasTwoFactorAtMostCycles G k ↔ ∃ F : SimpleGraph V, IsTwoFactor G F ∧ cycleCount F ≤ k :=
  Iff.rfl

theorem HasTwoFactorWithCycles.hasTwoFactorAtMostCycles {G : SimpleGraph V} {k : ℕ}
    (h : HasTwoFactorWithCycles G k) : HasTwoFactorAtMostCycles G k :=
  let ⟨F, hF, hk⟩ := h; ⟨F, hF, hk.le⟩

theorem hasTwoFactorAtMostCycles_iff_exists_le [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} :
    HasTwoFactorAtMostCycles G k ↔
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ HasTwoFactorWithCycles G ℓ := by
  constructor
  · rintro ⟨F, hF, hle⟩
    exact ⟨cycleCount F, cycleCount_pos F, hle, F, hF, rfl⟩
  · rintro ⟨ℓ, _, hle, F, hF, rfl⟩
    exact ⟨F, hF, hle⟩

/-- A **Hamilton cycle on `V`** is a connected $2$-regular simple graph on `V`. -/
@[expose] def IsHamiltonCycleOn (C : SimpleGraph V) : Prop :=
  C.Connected ∧ (⊤ : SimpleGraph V).IsKFactor C 2

theorem isHamiltonCycleOn_def (C : SimpleGraph V) :
    IsHamiltonCycleOn C ↔ C.Connected ∧ (⊤ : SimpleGraph V).IsKFactor C 2 := Iff.rfl

@[simp]
theorem isHamiltonCycleOn_iff {C : SimpleGraph V} :
    IsHamiltonCycleOn C ↔ C.Connected ∧ (⊤ : SimpleGraph V).IsKFactor C 2 := Iff.rfl

theorem isHamiltonCycleOn_iff_isRegularOfDegree {C : SimpleGraph V} [C.LocallyFinite] :
    IsHamiltonCycleOn C ↔ C.Connected ∧ C.IsRegularOfDegree 2 := by
  rw [isHamiltonCycleOn_iff, SimpleGraph.isKFactor_iff_isRegularOfDegree]
  simp

/-- A **Hamilton cycle of `G`** is a spanning connected $2$-regular subgraph `C ≤ G`. -/
@[expose] def IsHamiltonCycle (G C : SimpleGraph V) : Prop :=
  C ≤ G ∧ IsHamiltonCycleOn C

theorem isHamiltonCycle_def (G C : SimpleGraph V) :
    IsHamiltonCycle G C ↔ C ≤ G ∧ IsHamiltonCycleOn C := Iff.rfl

@[simp]
theorem isHamiltonCycle_iff {G C : SimpleGraph V} :
    IsHamiltonCycle G C ↔ C ≤ G ∧ IsHamiltonCycleOn C := Iff.rfl

theorem IsHamiltonCycle.le {G C : SimpleGraph V} (h : IsHamiltonCycle G C) : C ≤ G := h.1

theorem IsHamiltonCycle.isHamiltonCycleOn {G C : SimpleGraph V} (h : IsHamiltonCycle G C) :
    IsHamiltonCycleOn C := h.2

theorem IsHamiltonCycle.isTwoFactor {G C : SimpleGraph V} (h : IsHamiltonCycle G C) :
    IsTwoFactor G C :=
  ⟨h.1, h.2.2.2⟩

theorem isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one [Finite V]
    {G C : SimpleGraph V} :
    IsHamiltonCycle G C ↔ IsTwoFactor G C ∧ cycleCount C = 1 := by
  rw [isHamiltonCycle_iff, isHamiltonCycleOn_iff, isTwoFactor_iff, cycleCount_eq_one_iff_connected]
  constructor
  · rintro ⟨hCG, hconn, _, hdeg⟩
    exact ⟨⟨hCG, hdeg⟩, hconn⟩
  · rintro ⟨⟨hCG, hdeg⟩, hconn⟩
    exact ⟨hCG, hconn, le_top, hdeg⟩

theorem exists_isHamiltonCycle_iff_hasTwoFactorWithCycles_one [Finite V] {G : SimpleGraph V} :
    (∃ C : SimpleGraph V, IsHamiltonCycle G C) ↔ HasTwoFactorWithCycles G 1 := by
  simp_rw [isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one, hasTwoFactorWithCycles_iff]

theorem IsHamiltonCycleOn.iso_cycleGraph [Fintype V] {C : SimpleGraph V}
    (hC : IsHamiltonCycleOn C) :
    3 ≤ Fintype.card V ∧ Nonempty (C ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hreg : C.IsRegularOfDegree 2 := (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC).2
  exact nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hC.1 hreg

theorem IsHamiltonCycleOn.three_le_card [Fintype V] {C : SimpleGraph V}
    (hC : IsHamiltonCycleOn C) : 3 ≤ Fintype.card V :=
  hC.iso_cycleGraph.1

theorem IsHamiltonCycleOn.ncard_edgeSet [Fintype V] {C : SimpleGraph V}
    (hC : IsHamiltonCycleOn C) : C.edgeSet.ncard = Fintype.card V := by
  classical
  exact ncard_edgeSet_of_isRegularOfDegree_two (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC).2

/-- On $|V| \ge 3$ vertices, containing a spanning Hamilton cycle subgraph `C ≤ G` is equivalent to
`Mathlib`'s `SimpleGraph.IsHamiltonian G`. -/
theorem exists_isHamiltonCycle_iff_isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) :
    (∃ C : SimpleGraph V, IsHamiltonCycle G C) ↔ G.IsHamiltonian := by
  classical
  rw [G.isHamiltonian_iff_cycleGraph_isContained hn]
  constructor
  · rintro ⟨C, hCG, hC⟩
    rcases hC.iso_cycleGraph.2 with ⟨e⟩
    exact ⟨{ toHom := (Hom.ofLE hCG).comp e.symm.toHom
             injective' := e.symm.injective }⟩
  · rintro ⟨f⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
    let eqv : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
    let C : SimpleGraph V := (cycleGraph (Fintype.card V)).comap eqv.symm
    have isoC : cycleGraph (Fintype.card V) ≃g C :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro i j
          simp [C] }
    refine ⟨C, ?_, ?_⟩
    · intro u v huv
      have hadj : (cycleGraph (Fintype.card V)).Adj (eqv.symm u) (eqv.symm v) := huv
      have hmap : G.Adj (f (eqv.symm u)) (f (eqv.symm v)) := f.toHom.map_adj hadj
      have hu : f (eqv.symm u) = u := eqv.apply_symm_apply u
      have hv : f (eqv.symm v) = v := eqv.apply_symm_apply v
      rwa [hu, hv] at hmap
    · rw [isHamiltonCycleOn_iff_isRegularOfDegree]
      have : NeZero (Fintype.card V) := ⟨by omega⟩
      have hconnCyc : (cycleGraph (Fintype.card V)).Connected :=
        { preconnected := SimpleGraph.preconnected_cycleGraph
          nonempty := ⟨⟨0, by omega⟩⟩ }
      refine ⟨isoC.connected_iff.mp hconnCyc, ?_⟩
      intro v
      have hdeg := isoC.symm.degree_eq v
      have hnb : (cycleGraph (Fintype.card V)).neighborFinset (isoC.symm v) =
          {isoC.symm v - 1, isoC.symm v + 1} := by
        ext w
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          SimpleGraph.cycleGraph_adj']
        have hsub : (isoC.symm v - w).val = 1 ↔ w = isoC.symm v - 1 := by
          constructor
          · intro h
            have h1 : isoC.symm v - w = 1 :=
              Fin.ext (by rw [h, Fin.val_one' (n := Fintype.card V), Nat.mod_eq_of_lt (by omega)])
            have h2 : isoC.symm v = 1 + w := eq_add_of_sub_eq h1
            have h3 : isoC.symm v - 1 = w := sub_eq_iff_eq_add.mpr (by rw [h2, add_comm])
            exact h3.symm
          · intro hw
            rw [hw, sub_sub_cancel, Fin.val_one' (n := Fintype.card V)]
            exact Nat.mod_eq_of_lt (by omega)
        have hadd : (w - isoC.symm v).val = 1 ↔ w = isoC.symm v + 1 := by
          constructor
          · intro h
            have h1 : w - isoC.symm v = 1 :=
              Fin.ext (by rw [h, Fin.val_one' (n := Fintype.card V), Nat.mod_eq_of_lt (by omega)])
            have h2 : w = 1 + isoC.symm v := eq_add_of_sub_eq h1
            rwa [add_comm] at h2
          · intro hw
            rw [hw, add_sub_cancel_left, Fin.val_one' (n := Fintype.card V)]
            exact Nat.mod_eq_of_lt (by omega)
        rw [hsub, hadd]
      have hne : isoC.symm v - 1 ≠ isoC.symm v + 1 := by
        intro heq
        have h2 : (1 : Fin (Fintype.card V)) + 1 = 0 := by
          calc (1 : Fin (Fintype.card V)) + 1 = (isoC.symm v + 1) - (isoC.symm v - 1) := by abel
            _ = (isoC.symm v + 1) - (isoC.symm v + 1) := by rw [heq]
            _ = 0 := sub_self _
        have hval := congrArg Fin.val h2
        have h1val : (1 : Fin (Fintype.card V)).val = 1 := by
          rw [Fin.val_one' (n := Fintype.card V), Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have h2 : (cycleGraph (Fintype.card V)).degree (isoC.symm v) = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]
      exact hdeg.symm.trans h2

end TwoFactorsAndHamilton

/-! ### Section 3: Implanted $C_4$'s, Auxiliary Graph $H_{\mathscr{C}}$, and $M_{G,\zeta}$ -/

section ImplantedFourCycles

variable {V : Type*}

/-- Two unordered pairs `e₁, e₂ : Sym2 V` are vertex-disjoint (non-incident). -/
@[expose] def DisjointEdges (e₁ e₂ : Sym2 V) : Prop :=
  ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

theorem disjointEdges_def (e₁ e₂ : Sym2 V) :
    DisjointEdges e₁ e₂ ↔ ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂) := Iff.rfl

theorem disjointEdges_iff {e₁ e₂ : Sym2 V} :
    DisjointEdges e₁ e₂ ↔ ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂) := Iff.rfl

theorem DisjointEdges.symm {e₁ e₂ : Sym2 V} (h : DisjointEdges e₁ e₂) :
    DisjointEdges e₂ e₁ :=
  fun v ⟨h2, h1⟩ ↦ h v ⟨h1, h2⟩

theorem DisjointEdges.ne {e₁ e₂ : Sym2 V} (h : DisjointEdges e₁ e₂) : e₁ ≠ e₂ := by
  rintro rfl
  induction e₁ using Sym2.ind with
  | _ x y => exact h x ⟨Sym2.mem_mk_left x y, Sym2.mem_mk_left x y⟩

@[simp]
theorem disjointEdges_mk_iff {x y z w : V} :
    DisjointEdges s(x, y) s(z, w) ↔ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  simp only [DisjointEdges, Sym2.mem_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact h x ⟨.inl rfl, .inl rfl⟩
    · rintro rfl; exact h x ⟨.inl rfl, .inr rfl⟩
    · rintro rfl; exact h y ⟨.inr rfl, .inl rfl⟩
    · rintro rfl; exact h y ⟨.inr rfl, .inr rfl⟩
  · rintro ⟨hxz, hxw, hyz, hyw⟩ v ⟨hv1, hv2⟩
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> contradiction

/-- Two non-incident edges `e₁, e₂` of `G` **form a $C_4$** in `G` if there is a $4$-cycle in `G`
containing `e₁` and `e₂` as opposite edges (`xy, yz, zw, wx ∈ E(G)` or `xy, yw, wz, zx ∈ E(G)`). -/
@[expose] def FormsC4 (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ DisjointEdges e₁ e₂ ∧
    ∃ x y z w : V, e₁ = s(x, y) ∧ e₂ = s(z, w) ∧ G.Adj y z ∧ G.Adj w x

theorem formsC4_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    FormsC4 G e₁ e₂ ↔
      e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ DisjointEdges e₁ e₂ ∧
        ∃ x y z w : V, e₁ = s(x, y) ∧ e₂ = s(z, w) ∧ G.Adj y z ∧ G.Adj w x := Iff.rfl

theorem FormsC4.symm {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (h : FormsC4 G e₁ e₂) :
    FormsC4 G e₂ e₁ := by
  rcases h with ⟨he₁, he₂, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
  exact ⟨he₂, he₁, hdisj.symm, z, w, x, y, rfl, rfl, hwx, hyz⟩

theorem FormsC4.ne {G : SimpleGraph V} {e₁ e₂ : Sym2 V} (h : FormsC4 G e₁ e₂) : e₁ ≠ e₂ :=
  h.2.2.1.ne

theorem formsC4_mk_iff {G : SimpleGraph V} {x y z w : V} :
    FormsC4 G s(x, y) s(z, w) ↔
      G.Adj x y ∧ G.Adj z w ∧ DisjointEdges s(x, y) s(z, w) ∧
        ((G.Adj y z ∧ G.Adj w x) ∨ (G.Adj y w ∧ G.Adj z x)) := by
  constructor
  · rintro ⟨he₁, he₂, hdisj, a, b, c, d, hab, hcd, hbc, hda⟩
    rw [SimpleGraph.mem_edgeSet] at he₁ he₂
    refine ⟨he₁, he₂, hdisj, ?_⟩
    rw [Sym2.eq_iff] at hab hcd
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hbc, hda⟩
    · exact .inr ⟨hbc, hda⟩
    · exact .inr ⟨hda.symm, hbc.symm⟩
    · exact .inl ⟨hda.symm, hbc.symm⟩
  · rintro ⟨hxy, hzw, hdisj, ⟨hyz, hwx⟩ | ⟨hyw, hzx⟩⟩
    · exact ⟨G.mem_edgeSet.mpr hxy, G.mem_edgeSet.mpr hzw, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
    · exact ⟨G.mem_edgeSet.mpr hxy, G.mem_edgeSet.mpr hzw, hdisj,
        x, y, w, z, rfl, Sym2.eq_swap, hyw, hzx⟩

/-- Two non-incident edges `e₁, e₂ ∈ E(C)` form an **implanted $C_4$** in `C` inside `G` if `G` has
a $C_4$ containing `e₁` and `e₂` whose other two edges lie in `G \ C`. -/
@[expose] def IsImplantedC4Pair (G C : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ C.edgeSet ∧ e₂ ∈ C.edgeSet ∧ DisjointEdges e₁ e₂ ∧
    ∃ x y z w : V, e₁ = s(x, y) ∧ e₂ = s(z, w) ∧ (G \ C).Adj y z ∧ (G \ C).Adj w x

theorem isImplantedC4Pair_def (G C : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    IsImplantedC4Pair G C e₁ e₂ ↔
      e₁ ∈ C.edgeSet ∧ e₂ ∈ C.edgeSet ∧ DisjointEdges e₁ e₂ ∧
        ∃ x y z w : V, e₁ = s(x, y) ∧ e₂ = s(z, w) ∧ (G \ C).Adj y z ∧ (G \ C).Adj w x :=
  Iff.rfl

theorem IsImplantedC4Pair.symm {G C : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : IsImplantedC4Pair G C e₁ e₂) : IsImplantedC4Pair G C e₂ e₁ := by
  rcases h with ⟨he₁, he₂, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
  exact ⟨he₂, he₁, hdisj.symm, z, w, x, y, rfl, rfl, hwx, hyz⟩

theorem IsImplantedC4Pair.ne {G C : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : IsImplantedC4Pair G C e₁ e₂) : e₁ ≠ e₂ :=
  h.2.2.1.ne

theorem IsImplantedC4Pair.formsC4 {G C : SimpleGraph V} (hCG : C ≤ G) {e₁ e₂ : Sym2 V}
    (h : IsImplantedC4Pair G C e₁ e₂) : FormsC4 G e₁ e₂ := by
  rcases h with ⟨he₁, he₂, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
  exact ⟨edgeSet_mono hCG he₁, edgeSet_mono hCG he₂, hdisj,
    x, y, z, w, rfl, rfl, hyz.1, hwx.1⟩

theorem isImplantedC4Pair_mk_iff {G C : SimpleGraph V} {x y z w : V} :
    IsImplantedC4Pair G C s(x, y) s(z, w) ↔
      C.Adj x y ∧ C.Adj z w ∧ DisjointEdges s(x, y) s(z, w) ∧
        (((G \ C).Adj y z ∧ (G \ C).Adj w x) ∨ ((G \ C).Adj y w ∧ (G \ C).Adj z x)) := by
  constructor
  · rintro ⟨he₁, he₂, hdisj, a, b, c, d, hab, hcd, hbc, hda⟩
    rw [SimpleGraph.mem_edgeSet] at he₁ he₂
    refine ⟨he₁, he₂, hdisj, ?_⟩
    rw [Sym2.eq_iff] at hab hcd
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hbc, hda⟩
    · exact .inr ⟨hbc, hda⟩
    · exact .inr ⟨hda.symm, hbc.symm⟩
    · exact .inl ⟨hda.symm, hbc.symm⟩
  · rintro ⟨hxy, hzw, hdisj, ⟨hyz, hwx⟩ | ⟨hyw, hzx⟩⟩
    · exact ⟨C.mem_edgeSet.mpr hxy, C.mem_edgeSet.mpr hzw, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
    · exact ⟨C.mem_edgeSet.mpr hxy, C.mem_edgeSet.mpr hzw, hdisj,
        x, y, w, z, rfl, Sym2.eq_swap, hyw, hzx⟩

/-- If `e₁, e₂ ∈ E(C)` form a $C_4$ in `G` and no edge of `C` joins an endpoint of `e₁` to an
endpoint of `e₂`, then `e₁, e₂` form an implanted $C_4$ in `C`. -/
theorem isImplantedC4Pair_of_formsC4 {G C : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ C.edgeSet) (he₂ : e₂ ∈ C.edgeSet) (hf : FormsC4 G e₁ e₂)
    (hnoC : ∀ u ∈ e₁, ∀ v ∈ e₂, ¬ C.Adj u v) :
    IsImplantedC4Pair G C e₁ e₂ := by
  rcases hf with ⟨_, _, hdisj, x, y, z, w, rfl, rfl, hyz, hwx⟩
  refine ⟨he₁, he₂, hdisj, x, y, z, w, rfl, rfl, ?_, ?_⟩
  · exact ⟨hyz, hnoC y (Sym2.mem_mk_right x y) z (Sym2.mem_mk_left z w)⟩
  · exact ⟨hwx, fun hc ↦ hnoC x (Sym2.mem_mk_left x y) w (Sym2.mem_mk_right z w) hc.symm⟩

/-- The auxiliary graph $H_{\mathscr{C}}$ on vertex set $E(\mathscr{C})$, where two edges of
$\mathscr{C}$ are adjacent iff they are opposite edges of a $C_4$ in $G$ containing no other edge of
$\mathscr{C}$. -/
@[expose] def implantedC4Graph (G C : SimpleGraph V) : SimpleGraph C.edgeSet where
  Adj a b := IsImplantedC4Pair G C a.1 b.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

theorem implantedC4Graph_def (G C : SimpleGraph V) :
    implantedC4Graph G C =
      { Adj := fun a b ↦ IsImplantedC4Pair G C a.1 b.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := rfl

@[simp]
theorem implantedC4Graph_adj {G C : SimpleGraph V} {a b : C.edgeSet} :
    (implantedC4Graph G C).Adj a b ↔ IsImplantedC4Pair G C a.1 b.1 := Iff.rfl

/-- Number of edges $e(H_{\mathscr{C}}[E])$ in the subgraph of $H_{\mathscr{C}}$ induced by
`E ∩ E(C)`. -/
@[expose] noncomputable def implantedC4InduceCount (G C : SimpleGraph V) (E : Set (Sym2 V)) : ℕ :=
  ((implantedC4Graph G C).induce {a : C.edgeSet | a.1 ∈ E}).edgeSet.ncard

theorem implantedC4InduceCount_def (G C : SimpleGraph V) (E : Set (Sym2 V)) :
    implantedC4InduceCount G C E =
      ((implantedC4Graph G C).induce {a : C.edgeSet | a.1 ∈ E}).edgeSet.ncard := rfl

theorem implantedC4InduceCount_eq_ncard_pairs (G C : SimpleGraph V) (E : Set (Sym2 V)) :
    implantedC4InduceCount G C E =
      {p : Sym2 (Sym2 V) |
        ∃ e₁ ∈ E, ∃ e₂ ∈ E, p = s(e₁, e₂) ∧ IsImplantedC4Pair G C e₁ e₂}.ncard := by
  let S : Set C.edgeSet := {a : C.edgeSet | a.1 ∈ E}
  let H : SimpleGraph S := (implantedC4Graph G C).induce S
  let φ : H.edgeSet →
      {p : Sym2 (Sym2 V) | ∃ e₁ ∈ E, ∃ e₂ ∈ E, p = s(e₁, e₂) ∧ IsImplantedC4Pair G C e₁ e₂} :=
    fun q ↦
      ⟨Sym2.map (fun x : S ↦ x.1.1) q.1, by
        rcases q with ⟨q, hq⟩
        induction q using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hq
        exact ⟨a.1.1, a.2, b.1.1, b.2, rfl, hq⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ h
      apply Subtype.ext
      have hval := congr_arg Subtype.val h
      have hinj : Function.Injective (fun x : S ↦ x.1.1) :=
        fun _ _ hx ↦ Subtype.ext (Subtype.ext hx)
      exact Sym2.map.injective hinj hval
    · rintro ⟨p, e₁, he₁E, e₂, he₂E, rfl, himp⟩
      let a : S := ⟨⟨e₁, himp.1⟩, he₁E⟩
      let b : S := ⟨⟨e₂, himp.2.1⟩, he₂E⟩
      refine ⟨⟨s(a, b), H.mem_edgeSet.mpr himp⟩, ?_⟩
      ext
      rfl
  exact Nat.card_congr (Equiv.ofBijective φ hbij)

@[simp]
theorem implantedC4InduceCount_empty (G C : SimpleGraph V) :
    implantedC4InduceCount G C ∅ = 0 := by
  rw [implantedC4InduceCount_eq_ncard_pairs]
  simp

theorem implantedC4InduceCount_edgeSet (G C : SimpleGraph V) :
    implantedC4InduceCount G C C.edgeSet = (implantedC4Graph G C).edgeSet.ncard := by
  rw [implantedC4InduceCount_eq_ncard_pairs]
  let ψ : (implantedC4Graph G C).edgeSet ≃
      {p : Sym2 (Sym2 V) |
        ∃ e₁ ∈ C.edgeSet, ∃ e₂ ∈ C.edgeSet, p = s(e₁, e₂) ∧ IsImplantedC4Pair G C e₁ e₂} :=
    Equiv.ofBijective
      (fun q ↦
        ⟨Sym2.map Subtype.val q.1, by
          rcases q with ⟨q, hq⟩
          induction q using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at hq
          exact ⟨a.1, a.2, b.1, b.2, rfl, hq⟩⟩)
      ⟨fun _ _ h ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congr_arg Subtype.val h)),
       by
        rintro ⟨p, e₁, he₁, e₂, he₂, rfl, himp⟩
        exact ⟨⟨s(⟨e₁, he₁⟩, ⟨e₂, he₂⟩), (implantedC4Graph G C).mem_edgeSet.mpr himp⟩, rfl⟩⟩
  exact (Nat.card_congr ψ).symm

theorem implantedC4InduceCount_mono [Finite V] {G C : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)}
    (h : E₁ ⊆ E₂) : implantedC4InduceCount G C E₁ ≤ implantedC4InduceCount G C E₂ := by
  rw [implantedC4InduceCount_eq_ncard_pairs, implantedC4InduceCount_eq_ncard_pairs]
  exact ncard_le_ncard
    (fun p ⟨e₁, he₁, e₂, he₂, hp, himp⟩ ↦ ⟨e₁, h he₁, e₂, h he₂, hp, himp⟩) (Set.toFinite _)

/-- If `C₁` and `C₂` both contain `E` and have the same adjacencies on `V(E)`, then
$e(H_{C_1}[E]) = e(H_{C_2}[E])$. -/
theorem implantedC4InduceCount_congr_of_adj_on_edgeVerts {G C₁ C₂ : SimpleGraph V}
    {E : Set (Sym2 V)} (hE₁ : E ⊆ C₁.edgeSet) (hE₂ : E ⊆ C₂.edgeSet)
    (hadj : ∀ u ∈ edgeVerts E, ∀ v ∈ edgeVerts E, C₁.Adj u v ↔ C₂.Adj u v) :
    implantedC4InduceCount G C₁ E = implantedC4InduceCount G C₂ E := by
  rw [implantedC4InduceCount_eq_ncard_pairs, implantedC4InduceCount_eq_ncard_pairs]
  congr 1
  ext p
  constructor
  · rintro ⟨e₁, he₁E, e₂, he₂E, rfl, _, _, hdisj, x, y, z, w, he₁, he₂, hyz, hwx⟩
    have hy : y ∈ edgeVerts E := ⟨e₁, he₁E, he₁ ▸ Sym2.mem_mk_right x y⟩
    have hx : x ∈ edgeVerts E := ⟨e₁, he₁E, he₁ ▸ Sym2.mem_mk_left x y⟩
    have hz : z ∈ edgeVerts E := ⟨e₂, he₂E, he₂ ▸ Sym2.mem_mk_left z w⟩
    have hw : w ∈ edgeVerts E := ⟨e₂, he₂E, he₂ ▸ Sym2.mem_mk_right z w⟩
    refine ⟨e₁, he₁E, e₂, he₂E, rfl, hE₂ he₁E, hE₂ he₂E, hdisj, x, y, z, w, he₁, he₂, ?_, ?_⟩
    · exact ⟨hyz.1, fun hc ↦ hyz.2 ((hadj y hy z hz).mpr hc)⟩
    · exact ⟨hwx.1, fun hc ↦ hwx.2 ((hadj w hw x hx).mpr hc)⟩
  · rintro ⟨e₁, he₁E, e₂, he₂E, rfl, _, _, hdisj, x, y, z, w, he₁, he₂, hyz, hwx⟩
    have hy : y ∈ edgeVerts E := ⟨e₁, he₁E, he₁ ▸ Sym2.mem_mk_right x y⟩
    have hx : x ∈ edgeVerts E := ⟨e₁, he₁E, he₁ ▸ Sym2.mem_mk_left x y⟩
    have hz : z ∈ edgeVerts E := ⟨e₂, he₂E, he₂ ▸ Sym2.mem_mk_left z w⟩
    have hw : w ∈ edgeVerts E := ⟨e₂, he₂E, he₂ ▸ Sym2.mem_mk_right z w⟩
    refine ⟨e₁, he₁E, e₂, he₂E, rfl, hE₁ he₁E, hE₁ he₂E, hdisj, x, y, z, w, he₁, he₂, ?_, ?_⟩
    · exact ⟨hyz.1, fun hc ↦ hyz.2 ((hadj y hy z hz).mp hc)⟩
    · exact ⟨hwx.1, fun hc ↦ hwx.2 ((hadj w hw x hx).mp hc)⟩

/-- Adding a new edge `e ∉ E` to `E` increases $e(H_C[E])$ by at least the number of `e' ∈ E`
forming an implanted $C_4$ with `e` in `C`. -/
theorem implantedC4InduceCount_insert_ge [Finite V] {G C : SimpleGraph V}
    {E : Set (Sym2 V)} {e : Sym2 V} (he : e ∉ E) :
    implantedC4InduceCount G C E + {e' ∈ E | IsImplantedC4Pair G C e e'}.ncard ≤
      implantedC4InduceCount G C (insert e E) := by
  rw [implantedC4InduceCount_eq_ncard_pairs, implantedC4InduceCount_eq_ncard_pairs]
  let P₀ : Set (Sym2 (Sym2 V)) :=
    {p | ∃ e₁ ∈ E, ∃ e₂ ∈ E, p = s(e₁, e₂) ∧ IsImplantedC4Pair G C e₁ e₂}
  let N₀ : Set (Sym2 V) := {e' ∈ E | IsImplantedC4Pair G C e e'}
  let P₁ : Set (Sym2 (Sym2 V)) := (fun e' ↦ s(e, e')) '' N₀
  let P : Set (Sym2 (Sym2 V)) :=
    {p | ∃ e₁ ∈ insert e E, ∃ e₂ ∈ insert e E, p = s(e₁, e₂) ∧ IsImplantedC4Pair G C e₁ e₂}
  have hsub : P₀ ∪ P₁ ⊆ P := by
    rintro p (⟨e₁, he₁, e₂, he₂, rfl, himp⟩ | ⟨e', ⟨he'E, himp⟩, rfl⟩)
    · exact ⟨e₁, mem_insert_of_mem e he₁, e₂, mem_insert_of_mem e he₂, rfl, himp⟩
    · exact ⟨e, mem_insert e E, e', mem_insert_of_mem e he'E, rfl, himp⟩
  have hdisj : Disjoint P₀ P₁ := by
    rw [Set.disjoint_left]
    rintro p ⟨e₁, he₁, e₂, he₂, rfl, _⟩ ⟨e', _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact he (h1 ▸ he₁)
    · exact he (h2 ▸ he₂)
  have hinj : InjOn (fun e' : Sym2 V ↦ s(e, e')) N₀ := by
    intro a ⟨haE, _⟩ b ⟨hbE, _⟩ hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact False.elim (he hbE)
  calc
    P₀.ncard + N₀.ncard = P₀.ncard + P₁.ncard := by
      rw [hinj.ncard_image]
    _ = (P₀ ∪ P₁).ncard := (ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
    _ ≤ P.ncard := ncard_le_ncard hsub (Set.toFinite _)

/-- The vertex set $M_{G,\zeta}(e)$ of vertices $z \notin e$ having at least $|V|^{1-\zeta}$
neighbors $w \notin e$ such that $e$ and $zw$ form a $C_4$ in $G$. -/
@[expose] def manyC4Verts [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (e : Sym2 V) : Set V :=
  {z : V | e ∈ G.edgeSet ∧ z ∉ e ∧
    (Fintype.card V : ℝ) ^ (1 - ζ) ≤ ({w : V | FormsC4 G e s(z, w)}.ncard : ℝ)}

theorem manyC4Verts_def [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (e : Sym2 V) :
    manyC4Verts G ζ e =
      {z : V | e ∈ G.edgeSet ∧ z ∉ e ∧
        (Fintype.card V : ℝ) ^ (1 - ζ) ≤ ({w : V | FormsC4 G e s(z, w)}.ncard : ℝ)} := rfl

@[simp]
theorem mem_manyC4Verts_iff [Fintype V] {G : SimpleGraph V} {ζ : ℝ} {e : Sym2 V} {z : V} :
    z ∈ manyC4Verts G ζ e ↔
      e ∈ G.edgeSet ∧ z ∉ e ∧
        (Fintype.card V : ℝ) ^ (1 - ζ) ≤ ({w : V | FormsC4 G e s(z, w)}.ncard : ℝ) := Iff.rfl

/-- The union $M_{G,\zeta}(E) = \bigcup_{e \in E} M_{G,\zeta}(e)$ across an edge set `E`. -/
@[expose] def manyC4SetVerts [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (E : Set (Sym2 V)) : Set V :=
  ⋃ e ∈ E, manyC4Verts G ζ e

theorem manyC4SetVerts_def [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (E : Set (Sym2 V)) :
    manyC4SetVerts G ζ E = ⋃ e ∈ E, manyC4Verts G ζ e := rfl

@[simp]
theorem mem_manyC4SetVerts_iff [Fintype V] {G : SimpleGraph V} {ζ : ℝ} {E : Set (Sym2 V)}
    {z : V} :
    z ∈ manyC4SetVerts G ζ E ↔ ∃ e ∈ E, z ∈ manyC4Verts G ζ e := by
  simp only [manyC4SetVerts, Set.mem_iUnion, exists_prop]

@[simp]
theorem manyC4SetVerts_empty [Fintype V] (G : SimpleGraph V) (ζ : ℝ) :
    manyC4SetVerts G ζ ∅ = ∅ := by
  ext z
  simp

@[simp]
theorem manyC4SetVerts_singleton [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (e : Sym2 V) :
    manyC4SetVerts G ζ {e} = manyC4Verts G ζ e := by
  ext z
  simp

@[simp]
theorem manyC4SetVerts_insert [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (e : Sym2 V)
    (E : Set (Sym2 V)) :
    manyC4SetVerts G ζ (insert e E) = manyC4Verts G ζ e ∪ manyC4SetVerts G ζ E := by
  ext z
  simp

@[simp]
theorem manyC4SetVerts_union [Fintype V] (G : SimpleGraph V) (ζ : ℝ) (E₁ E₂ : Set (Sym2 V)) :
    manyC4SetVerts G ζ (E₁ ∪ E₂) = manyC4SetVerts G ζ E₁ ∪ manyC4SetVerts G ζ E₂ := by
  ext z
  simp [or_and_right, exists_or]

theorem manyC4SetVerts_mono [Fintype V] {G : SimpleGraph V} {ζ : ℝ} {E₁ E₂ : Set (Sym2 V)}
    (h : E₁ ⊆ E₂) : manyC4SetVerts G ζ E₁ ⊆ manyC4SetVerts G ζ E₂ := by
  intro z hz
  rcases mem_manyC4SetVerts_iff.mp hz with ⟨e, he, hz'⟩
  exact mem_manyC4SetVerts_iff.mpr ⟨e, h he, hz'⟩

end ImplantedFourCycles

end Papers.arxiv_2605_11288
