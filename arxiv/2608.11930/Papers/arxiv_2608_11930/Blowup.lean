module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11930.Selector
public import PaperLib.Combinatorics.SimpleGraph.VertexDeck

import Mathlib.Data.Sym.Card

/-!
# Port-Class Blowup Graphs and Isomorphism Rigidity (`arXiv:2608.11930`)

Formalizes the port-class blowup construction `S_{2k}(a)` and its isomorphism characterization
from Section 3 of Sergey Ivanov, *"Nonisomorphic
Graphs Can Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards"*
(`arXiv:2608.11930`, `Common_Card_Overlap_Fixed_r_v4.tex`).

## Main declarations

* `Papers.arxiv_2608_11930.BlowupVertex`, `Papers.arxiv_2608_11930.card_blowupVertex`,
  `Papers.arxiv_2608_11930.projToSelector`, `Papers.arxiv_2608_11930.blowupGraph`:
  the blowup graph `S_{2k}(a)` obtained by replacing each port `p_i` of `selectorGraph k` with
  an independent class `P_i` of `a i` false twins, realized as `(selectorGraph k).comap
  projToSelector`.
* `Papers.arxiv_2608_11930.blowupGraph_connected`,
  `Papers.arxiv_2608_11930.blowupGraph_degree_port`,
  `Papers.arxiv_2608_11930.blowupGraph_degree_pair`,
  `Papers.arxiv_2608_11930.blowupGraph_degree_pairMk`,
  `Papers.arxiv_2608_11930.blowupGraph_degree_sel`,
  `Papers.arxiv_2608_11930.blowupGraph_sameDegreeSequence_of_perm`:
  connectivity for `k ≥ 2` and `∀ i, 1 ≤ a i`, exact layer degrees, and degree-sequence
  invariance under arbitrary (even or odd) permutations of the size vector `a`.
* `Papers.arxiv_2608_11930.IsFalseTwin`,
  `Papers.arxiv_2608_11930.HasNontrivialFalseTwin`,
  `Papers.arxiv_2608_11930.hasNontrivialFalseTwin_blowupGraph_iff`:
  characterization showing that for `k ≥ 2` and `∀ i, 2 ≤ a i`, the classes `P_i` are precisely
  the nontrivial false-twin classes of `blowupGraph k a`.
* `Papers.arxiv_2608_11930.blowupIsoOfEvenPerm`,
  `Papers.arxiv_2608_11930.blowupGraph_iso_iff`,
  `Papers.arxiv_2608_11930.blowupVertexCardPortIso`:
  full isomorphism characterization (`S_{2k}(a) ≃g S_{2k}(b)` iff an even permutation matches `a`
  and `b`) and identification of port-deleted vertex cards.

## Source correspondence

* `\label{sec:general}` (port blowup): `BlowupVertex`, `card_blowupVertex`, `blowupGraph`,
  `blowupGraph_connected`, `blowupGraph_degree_port`, `blowupGraph_degree_pair`,
  `blowupGraph_degree_sel`, `blowupGraph_sameDegreeSequence_of_perm`.
* `\label{lem:blowup}`: `IsFalseTwin`, `HasNontrivialFalseTwin`,
  `hasNontrivialFalseTwin_blowupGraph_iff`, `blowupIsoOfEvenPerm`, `blowupGraph_iso_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Blowup Vertex Type and Graph `S_r(a)` -/

section BlowupGraphDef

/-- Vertex type of the port-class blowup graph `S_{2k}(a)`:
* `port i u`: the `u`-th vertex (`u : Fin (a i)`) in the `i`-th false-twin port class `P_i`,
* `pair q`: unordered pair vertex `q_{ij}` (`q : PairVert (2 * k)`),
* `sel F`: selector vertex `z_F` (`F : orbitFamily k`). -/
inductive BlowupVertex (k : ℕ) (a : Fin (2 * k) → ℕ) : Type
  | port (i : Fin (2 * k)) (u : Fin (a i))
  | pair (q : PairVert (2 * k))
  | sel (F : orbitFamily k)

/-- Explicit equivalence between `BlowupVertex k a` and a nested sum over the three layers. -/
def blowupVertexEquivSum (k : ℕ) (a : Fin (2 * k) → ℕ) :
    BlowupVertex k a ≃
      (Σ i : Fin (2 * k), Fin (a i)) ⊕ (PairVert (2 * k) ⊕ orbitFamily k) where
  toFun
    | .port i u => Sum.inl ⟨i, u⟩
    | .pair q => Sum.inr (Sum.inl q)
    | .sel F => Sum.inr (Sum.inr F)
  invFun
    | Sum.inl ⟨i, u⟩ => .port i u
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr F) => .sel F
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, u⟩ | q | F <;> rfl

/-- Fintype instance for `BlowupVertex k a` via `blowupVertexEquivSum`. -/
noncomputable instance instFintypeBlowupVertex (k : ℕ) (a : Fin (2 * k) → ℕ) :
    Fintype (BlowupVertex k a) :=
  Fintype.ofEquiv _ (blowupVertexEquivSum k a).symm

/-- Classical decidable equality instance for `BlowupVertex k a`. -/
noncomputable instance instDecidableEqBlowupVertex (k : ℕ) (a : Fin (2 * k) → ℕ) :
    DecidableEq (BlowupVertex k a) :=
  Classical.decEq _

/-- Exact vertex count `|V(S_{2k}(a))| = (∑ i, a i) + nonportCount k`. -/
theorem card_blowupVertex (k : ℕ) (a : Fin (2 * k) → ℕ) :
    Fintype.card (BlowupVertex k a) = (∑ i : Fin (2 * k), a i) + nonportCount k := by
  rw [Fintype.card_congr (blowupVertexEquivSum k a), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sum, card_pairVert, Fintype.card_coe]
  simp only [Fintype.card_fin]
  rfl

/-- Contraction projection from `BlowupVertex k a` to `SelectorVertex k`, collapsing each port
class `P_i` to `port i`. -/
def projToSelector {k : ℕ} {a : Fin (2 * k) → ℕ} : BlowupVertex k a → SelectorVertex k
  | .port i _ => .port i
  | .pair q => .pair q
  | .sel F => .sel F

@[simp, grind =]
theorem projToSelector_port {k : ℕ} {a : Fin (2 * k) → ℕ} (i : Fin (2 * k)) (u : Fin (a i)) :
    projToSelector (.port i u : BlowupVertex k a) = .port i := rfl

@[simp, grind =]
theorem projToSelector_pair {k : ℕ} {a : Fin (2 * k) → ℕ} (q : PairVert (2 * k)) :
    projToSelector (.pair q : BlowupVertex k a) = .pair q := rfl

@[simp, grind =]
theorem projToSelector_sel {k : ℕ} {a : Fin (2 * k) → ℕ} (F : orbitFamily k) :
    projToSelector (.sel F : BlowupVertex k a) = .sel F := rfl

/-- The port-class blowup graph `S_{2k}(a)`, obtained by pulling back `selectorGraph k` along
`projToSelector`. -/
def blowupGraph (k : ℕ) (a : Fin (2 * k) → ℕ) : SimpleGraph (BlowupVertex k a) :=
  (selectorGraph k).comap projToSelector

/-- Classical decidable adjacency instance for `blowupGraph k a`. -/
noncomputable instance instDecidableRelBlowupGraphAdj (k : ℕ) (a : Fin (2 * k) → ℕ) :
    DecidableRel (blowupGraph k a).Adj :=
  SimpleGraph.instDecidableComapAdj _ _

/-- Definitional unfolding lemma for `blowupGraph`. -/
theorem blowupGraph_def (k : ℕ) (a : Fin (2 * k) → ℕ) :
    blowupGraph k a = (selectorGraph k).comap projToSelector := rfl

/-- Two vertices are adjacent in `blowupGraph k a` iff their projections under `projToSelector`
are adjacent in `selectorGraph k`. -/
theorem blowupGraph_adj_iff_proj {k : ℕ} {a : Fin (2 * k) → ℕ} (u v : BlowupVertex k a) :
    (blowupGraph k a).Adj u v ↔ (selectorGraph k).Adj (projToSelector u) (projToSelector v) :=
  Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_port_port (k : ℕ) (a : Fin (2 * k) → ℕ) (i j : Fin (2 * k))
    (u : Fin (a i)) (v : Fin (a j)) :
    (blowupGraph k a).Adj (.port i u) (.port j v) ↔ False := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_port_pair (k : ℕ) (a : Fin (2 * k) → ℕ) (i : Fin (2 * k))
    (u : Fin (a i)) (q : PairVert (2 * k)) :
    (blowupGraph k a).Adj (.port i u) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_pair_port (k : ℕ) (a : Fin (2 * k) → ℕ) (q : PairVert (2 * k))
    (i : Fin (2 * k)) (u : Fin (a i)) :
    (blowupGraph k a).Adj (.pair q) (.port i u) ↔ i ∈ q.1 := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_port_sel (k : ℕ) (a : Fin (2 * k) → ℕ) (i : Fin (2 * k))
    (u : Fin (a i)) (F : orbitFamily k) :
    (blowupGraph k a).Adj (.port i u) (.sel F) ↔ False := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_sel_port (k : ℕ) (a : Fin (2 * k) → ℕ) (F : orbitFamily k)
    (i : Fin (2 * k)) (u : Fin (a i)) :
    (blowupGraph k a).Adj (.sel F) (.port i u) ↔ False := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_pair_pair (k : ℕ) (a : Fin (2 * k) → ℕ) (q₁ q₂ : PairVert (2 * k)) :
    (blowupGraph k a).Adj (.pair q₁) (.pair q₂) ↔ False := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_pair_sel (k : ℕ) (a : Fin (2 * k) → ℕ) (q : PairVert (2 * k))
    (F : orbitFamily k) :
    (blowupGraph k a).Adj (.pair q) (.sel F) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_sel_pair (k : ℕ) (a : Fin (2 * k) → ℕ) (F : orbitFamily k)
    (q : PairVert (2 * k)) :
    (blowupGraph k a).Adj (.sel F) (.pair q) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp, grind =]
theorem blowupGraph_adj_sel_sel (k : ℕ) (a : Fin (2 * k) → ℕ) (F₁ F₂ : orbitFamily k) :
    (blowupGraph k a).Adj (.sel F₁) (.sel F₂) ↔ F₁ ≠ F₂ := Iff.rfl

/-- Two `.port` vertices of `BlowupVertex k a` are equal when their indices and `Fin.val`s agree. -/
theorem blowupPort_eq_of_eq {k : ℕ} {a : Fin (2 * k) → ℕ} {i₁ i₂ : Fin (2 * k)}
    {u₁ : Fin (a i₁)} {u₂ : Fin (a i₂)} (hi : i₁ = i₂) (hval : u₁.1 = u₂.1) :
    (BlowupVertex.port i₁ u₁ : BlowupVertex k a) = .port i₂ u₂ := by
  subst hi
  congr 1
  exact Fin.ext hval

/-- Injectivity of `BlowupVertex.port` returning equal class index and equal `Fin.val`. -/
theorem blowupPort_inj_val {k : ℕ} {a : Fin (2 * k) → ℕ} {i₁ i₂ : Fin (2 * k)}
    {u₁ : Fin (a i₁)} {u₂ : Fin (a i₂)}
    (h : (BlowupVertex.port i₁ u₁ : BlowupVertex k a) = .port i₂ u₂) :
    i₁ = i₂ ∧ u₁.1 = u₂.1 := by
  cases h
  exact ⟨rfl, rfl⟩

end BlowupGraphDef

/-! ### Connectivity, Degrees, and Equal Degree Sequences -/

section ConnectivityAndDegrees

private def liftFromSelector {k : ℕ} {a : Fin (2 * k) → ℕ} (ha : ∀ i, 1 ≤ a i) :
    SelectorVertex k → BlowupVertex k a
  | .port i => .port i ⟨0, ha i⟩
  | .pair q => .pair q
  | .sel F => .sel F

private lemma projToSelector_liftFromSelector {k : ℕ} {a : Fin (2 * k) → ℕ}
    (ha : ∀ i, 1 ≤ a i) (x : SelectorVertex k) :
    projToSelector (liftFromSelector ha x) = x := by
  cases x <;> rfl

private def liftFromSelectorHom {k : ℕ} {a : Fin (2 * k) → ℕ} (ha : ∀ i, 1 ≤ a i) :
    selectorGraph k →g blowupGraph k a where
  toFun := liftFromSelector ha
  map_rel' := by
    intro x y hxy
    rw [blowupGraph_adj_iff_proj, projToSelector_liftFromSelector, projToSelector_liftFromSelector]
    exact hxy

/-- For `k ≥ 2` and nonempty port classes (`∀ i, 1 ≤ a i`), `blowupGraph k a` is connected. -/
theorem blowupGraph_connected {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (blowupGraph k a).Connected := by
  classical
  let s₀ : SelectorVertex k := .sel ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
  let v₀ : BlowupVertex k a := liftFromSelector ha s₀
  have hconn := selectorGraph_connected hk
  have hlift : ∀ x : SelectorVertex k, (blowupGraph k a).Reachable (liftFromSelector ha x) v₀ :=
    fun x ↦ (hconn.preconnected x s₀).elim fun w ↦ ⟨w.map (liftFromSelectorHom ha)⟩
  have hto : ∀ v : BlowupVertex k a, (blowupGraph k a).Reachable v v₀ := by
    intro v
    rcases v with ⟨i, u⟩ | q | F
    · have hne : ∃ j : Fin (2 * k), j ≠ i := by
        have hlt : 1 < Fintype.card (Fin (2 * k)) := by rw [Fintype.card_fin]; omega
        obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hlt
        by_cases hx : x = i
        · exact ⟨y, hx ▸ hxy.symm⟩
        · exact ⟨x, hx⟩
      obtain ⟨j, hj⟩ := hne
      let q := pairMk hj.symm
      have hadj : (blowupGraph k a).Adj (.port i u) (.pair q) := by simp [q]
      exact hadj.reachable.trans (hlift (.pair q))
    · exact hlift (.pair q)
    · exact hlift (.sel F)
  have : Nonempty (BlowupVertex k a) := ⟨v₀⟩
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- Every port vertex in `blowupGraph k a` has degree `2 * k - 1`. -/
theorem blowupGraph_degree_port (k : ℕ) (a : Fin (2 * k) → ℕ) (i : Fin (2 * k))
    (u : Fin (a i)) :
    (blowupGraph k a).degree (.port i u) = 2 * k - 1 := by
  classical
  let e : (blowupGraph k a).neighborSet (.port i u) ≃ (selectorGraph k).neighborSet (.port i) :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _ _, hv => False.elim (by simp at hv)
        | .pair q, hv => ⟨.pair q, hv⟩
        | .sel _, hv => False.elim (by simp at hv)
      invFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | .port _, hw => False.elim (by simp at hw)
        | .pair q, hw => ⟨.pair q, hw⟩
        | .sel _, hw => False.elim (by simp at hw)
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨j, v'⟩ | q | F
        · exact False.elim (by simp at hv)
        · rfl
        · exact False.elim (by simp at hv)
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with j | q | F
        · exact False.elim (by simp at hw)
        · rfl
        · exact False.elim (by simp at hw) }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    SimpleGraph.card_neighborSet_eq_degree, selectorGraph_degree_port]

/-- Every pair vertex `.pair q` in `blowupGraph k a` (`k ≥ 2`) has degree
`(∑ i ∈ q.1.toFinset, a i) + pairMultiplicity k`. -/
theorem blowupGraph_degree_pair {k : ℕ} (hk : 2 ≤ k) (a : Fin (2 * k) → ℕ)
    (q : PairVert (2 * k)) :
    (blowupGraph k a).degree (.pair q) = (∑ i ∈ q.1.toFinset, a i) + pairMultiplicity k := by
  classical
  let e : (Σ i : q.1.toFinset, Fin (a i.1)) ⊕ {F : orbitFamily k // q.1 ∈ F.1.edgeSet} ≃
      (blowupGraph k a).neighborSet (.pair q) :=
    { toFun := fun
        | Sum.inl ⟨⟨i, hi⟩, u⟩ => ⟨.port i u, by simp [Sym2.mem_toFinset.mp hi]⟩
        | Sum.inr ⟨F, hF⟩ => ⟨.sel F, hF⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port i u, hv => Sum.inl ⟨⟨i, Sym2.mem_toFinset.mpr hv⟩, u⟩
        | .pair _, hv => False.elim (by simp at hv)
        | .sel F, hv => Sum.inr ⟨F, hv⟩
      left_inv := fun x ↦ by rcases x with ⟨⟨i, hi⟩, u⟩ | ⟨F, hF⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨i, u⟩ | q' | F
        · rfl
        · exact False.elim (by simp at hv)
        · rfl }
  have hport : Fintype.card (Σ i : q.1.toFinset, Fin (a i.1)) = ∑ i ∈ q.1.toFinset, a i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort q.1.toFinset a
  have hsel_eq : Fintype.card ({i : Fin (2 * k) // i ∈ q.1} ⊕
      {F : orbitFamily k // q.1 ∈ F.1.edgeSet}) =
      Fintype.card ((selectorGraph k).neighborSet (.pair q)) := by
    refine Fintype.card_congr
      { toFun := fun
          | Sum.inl ⟨i, hi⟩ => ⟨.port i, (selectorGraph_adj_pair_port k q i).mpr hi⟩
          | Sum.inr ⟨F, hF⟩ => ⟨.sel F, (selectorGraph_adj_pair_sel k q F).mpr hF⟩
        invFun := fun ⟨w, hw⟩ ↦
          match w, hw with
          | .port i, hw => Sum.inl ⟨i, (selectorGraph_adj_pair_port k q i).mp hw⟩
          | .pair _, hw => False.elim (by simp at hw)
          | .sel F, hw => Sum.inr ⟨F, (selectorGraph_adj_pair_sel k q F).mp hw⟩
        left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨F, hF⟩ <;> rfl
        right_inv := fun ⟨w, hw⟩ ↦ by
          rcases w with i | q' | F <;> [rfl; exact False.elim (by simp at hw); rfl] }
  have hport2 : Fintype.card {i : Fin (2 * k) // i ∈ q.1} = 2 := by
    have hto : Fintype.card {i : Fin (2 * k) // i ∈ q.1} = q.1.toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mpr hi⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mp hi⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hto, Sym2.card_toFinset_of_not_isDiag q.1 q.2]
  have hsel : Fintype.card {F : orbitFamily k // q.1 ∈ F.1.edgeSet} = pairMultiplicity k := by
    rw [Fintype.card_sum, hport2, SimpleGraph.card_neighborSet_eq_degree,
      selectorGraph_degree_pair hk q] at hsel_eq
    omega
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hport, hsel]

/-- Specialization of `blowupGraph_degree_pair` to `pairMk hij`: the degree of `q_{ij}` equals
`a i + a j + pairMultiplicity k`. -/
theorem blowupGraph_degree_pairMk {k : ℕ} (hk : 2 ≤ k) (a : Fin (2 * k) → ℕ)
    {i j : Fin (2 * k)} (hij : i ≠ j) :
    (blowupGraph k a).degree (.pair (pairMk hij)) = a i + a j + pairMultiplicity k := by
  have hto : (pairMk hij).1.toFinset = ({i, j} : Finset (Fin (2 * k))) := by
    ext x
    simp [Sym2.mem_toFinset]
  rw [blowupGraph_degree_pair hk, hto, Finset.sum_pair hij]

/-- Every selector vertex in `blowupGraph k a` has degree `|F_{2k}| - 1 + |E(X_{2k})|`. -/
theorem blowupGraph_degree_sel (k : ℕ) (a : Fin (2 * k) → ℕ) (F : orbitFamily k) :
    (blowupGraph k a).degree (.sel F) =
      (orbitFamily k).card - 1 + (seedGraph k).edgeFinset.card := by
  classical
  let e : (blowupGraph k a).neighborSet (.sel F) ≃ (selectorGraph k).neighborSet (.sel F) :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _ _, hv => False.elim (by simp at hv)
        | .pair q, hv => ⟨.pair q, hv⟩
        | .sel F', hv => ⟨.sel F', hv⟩
      invFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | .port _, hw => False.elim (by simp at hw)
        | .pair q, hw => ⟨.pair q, hw⟩
        | .sel F', hw => ⟨.sel F', hw⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨i, u⟩ | q | F'
        · exact False.elim (by simp at hv)
        · rfl
        · rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with i | q | F'
        · exact False.elim (by simp at hw)
        · rfl
        · rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    SimpleGraph.card_neighborSet_eq_degree, selectorGraph_degree_sel]

private def blowupEquivOfPerm {k : ℕ} {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hperm : ∀ i, a i = b (σ i)) :
    BlowupVertex k a ≃ BlowupVertex k b where
  toFun
    | .port i u => .port (σ i) (Fin.cast (hperm i) u)
    | .pair q => .pair (permPair σ q)
    | .sel F => .sel F
  invFun
    | .port j v =>
        .port (σ.symm j)
          (Fin.cast ((congrArg b (σ.apply_symm_apply j).symm).trans (hperm (σ.symm j)).symm) v)
    | .pair q => .pair (permPair σ.symm q)
    | .sel F => .sel F
  left_inv x := by
    rcases x with ⟨i, u⟩ | q | F
    · exact blowupPort_eq_of_eq (σ.symm_apply_apply i) rfl
    · simp
    · rfl
  right_inv y := by
    rcases y with ⟨j, v⟩ | q | F
    · exact blowupPort_eq_of_eq (σ.apply_symm_apply j) rfl
    · simp
    · rfl

/-- If `a` and `b` are related by a port permutation `σ` (even or odd), then `blowupGraph k a`
and `blowupGraph k b` have the same degree sequence (`k ≥ 2`). -/
theorem blowupGraph_sameDegreeSequence_of_perm {k : ℕ} (hk : 2 ≤ k) {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hperm : ∀ i, a i = b (σ i)) :
    SimpleGraph.SameDegreeSequence (blowupGraph k a) (blowupGraph k b) := by
  classical
  refine SimpleGraph.sameDegreeSequence_of_equiv_ncard (blowupEquivOfPerm σ hperm) fun v ↦ ?_
  rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
  rcases v with ⟨i, u⟩ | q | F
  · change (blowupGraph k a).degree (.port i u) =
      (blowupGraph k b).degree (.port (σ i) (Fin.cast (hperm i) u))
    rw [blowupGraph_degree_port, blowupGraph_degree_port]
  · change (blowupGraph k a).degree (.pair q) =
      (blowupGraph k b).degree (.pair (permPair σ q))
    rw [blowupGraph_degree_pair hk, blowupGraph_degree_pair hk]
    have hto : (permPair σ q).1.toFinset = q.1.toFinset.image σ := by
      ext j
      simp [Sym2.mem_toFinset, Sym2.mem_map]
    rw [hto, Finset.sum_image (fun x _ y _ h ↦ σ.injective h)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hperm i
  · change (blowupGraph k a).degree (.sel F) = (blowupGraph k b).degree (.sel F)
    rw [blowupGraph_degree_sel, blowupGraph_degree_sel]

end ConnectivityAndDegrees

/-! ### False-Twin Characterization in `S_r(a)` -/

section FalseTwins

/-- Two vertices `u` and `v` in `G` are false twins if they are nonadjacent and have identical
adjacencies to all vertices outside `{u, v}`. -/
def IsFalseTwin {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Definitional unfolding lemma for `IsFalseTwin`. -/
theorem isFalseTwin_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    IsFalseTwin G u v =
      (¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := rfl

/-- Two vertices `u, v` are false twins iff they have identical neighbor sets. -/
theorem isFalseTwin_iff_neighborSet_eq {V : Type*} (G : SimpleGraph V) (u v : V) :
    IsFalseTwin G u v ↔ G.neighborSet u = G.neighborSet v := by
  constructor
  · rintro ⟨huv, hadj⟩
    ext w
    simp only [SimpleGraph.mem_neighborSet]
    by_cases hwu : w = u
    · subst hwu
      exact ⟨fun h ↦ False.elim (G.loopless.irrefl w h),
        fun h ↦ False.elim (huv h.symm)⟩
    · by_cases hwv : w = v
      · subst hwv
        exact ⟨fun h ↦ False.elim (huv h),
          fun h ↦ False.elim (G.loopless.irrefl w h)⟩
      · exact hadj w hwu hwv
  · intro hset
    have huv : ¬ G.Adj u v := by
      intro h
      have hv : v ∈ G.neighborSet v := hset ▸ h
      exact G.loopless.irrefl v hv
    refine ⟨huv, fun w _ _ ↦ ?_⟩
    simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hset w

/-- Reflexivity of `IsFalseTwin`. -/
@[simp]
theorem isFalseTwin_refl {V : Type*} (G : SimpleGraph V) (u : V) :
    IsFalseTwin G u u :=
  (isFalseTwin_iff_neighborSet_eq G u u).mpr rfl

/-- Symmetry of `IsFalseTwin`. -/
theorem IsFalseTwin.symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : IsFalseTwin G u v) :
    IsFalseTwin G v u :=
  (isFalseTwin_iff_neighborSet_eq G v u).mpr ((isFalseTwin_iff_neighborSet_eq G u v).mp h).symm

/-- Transitivity of `IsFalseTwin`. -/
theorem IsFalseTwin.trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : IsFalseTwin G u v) (hvw : IsFalseTwin G v w) : IsFalseTwin G u w :=
  (isFalseTwin_iff_neighborSet_eq G u w).mpr
    (((isFalseTwin_iff_neighborSet_eq G u v).mp huv).trans
      ((isFalseTwin_iff_neighborSet_eq G v w).mp hvw))

/-- False twins are not adjacent. -/
theorem IsFalseTwin.not_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : IsFalseTwin G u v) :
    ¬ G.Adj u v := h.1

/-- False twins have identical adjacency to every vertex `w`. -/
theorem IsFalseTwin.adj_iff {V : Type*} {G : SimpleGraph V} {u v : V} (h : IsFalseTwin G u v)
    (w : V) : G.Adj u w ↔ G.Adj v w := by
  have hset := (isFalseTwin_iff_neighborSet_eq G u v).mp h
  simpa [SimpleGraph.mem_neighborSet] using Set.ext_iff.mp hset w

/-- Graph isomorphisms preserve and reflect `IsFalseTwin`. -/
theorem Iso.isFalseTwin_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) : IsFalseTwin H (φ u) (φ v) ↔ IsFalseTwin G u v := by
  rw [isFalseTwin_iff_neighborSet_eq, isFalseTwin_iff_neighborSet_eq]
  simp only [Set.ext_iff, SimpleGraph.mem_neighborSet]
  constructor
  · intro h w
    have hw := h (φ w)
    simpa [φ.map_rel_iff] using hw
  · intro h w
    have hw := h (φ.symm w)
    rw [← φ.map_rel_iff, ← φ.map_rel_iff, φ.apply_symm_apply] at hw
    exact hw

/-- A vertex `u` has a nontrivial false twin in `G` if some distinct vertex `v ≠ u` is a false
twin of `u`. -/
def HasNontrivialFalseTwin {V : Type*} (G : SimpleGraph V) (u : V) : Prop :=
  ∃ v ≠ u, IsFalseTwin G u v

/-- Definitional unfolding lemma for `HasNontrivialFalseTwin`. -/
theorem hasNontrivialFalseTwin_def {V : Type*} (G : SimpleGraph V) (u : V) :
    HasNontrivialFalseTwin G u = ∃ v ≠ u, IsFalseTwin G u v := rfl

/-- Graph isomorphisms preserve and reflect `HasNontrivialFalseTwin`. -/
theorem Iso.hasNontrivialFalseTwin_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u : V) : HasNontrivialFalseTwin H (φ u) ↔ HasNontrivialFalseTwin G u := by
  constructor
  · rintro ⟨w, hne, hft⟩
    refine ⟨φ.symm w, fun h ↦ hne (by simpa using congrArg φ h), ?_⟩
    exact (Iso.isFalseTwin_iff φ u (φ.symm w)).mp (by simpa using hft)
  · rintro ⟨v, hne, hft⟩
    exact ⟨φ v, φ.injective.ne hne, (Iso.isFalseTwin_iff φ u v).mpr hft⟩

/-- Any two vertices in the same port class `P_i` are false twins in `blowupGraph k a`. -/
theorem isFalseTwin_port_same (k : ℕ) (a : Fin (2 * k) → ℕ) (i : Fin (2 * k))
    (u₁ u₂ : Fin (a i)) :
    IsFalseTwin (blowupGraph k a) (.port i u₁) (.port i u₂) := by
  rw [isFalseTwin_iff_neighborSet_eq]
  ext w
  rcases w with ⟨j, v⟩ | q | F <;> simp

/-- For `k ≥ 2`, two port vertices in `blowupGraph k a` are false twins iff they belong to the
same port class. -/
theorem isFalseTwin_port_port_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ}
    {i j : Fin (2 * k)} (u : Fin (a i)) (v : Fin (a j)) :
    IsFalseTwin (blowupGraph k a) (.port i u) (.port j v) ↔ i = j := by
  constructor
  · intro hft
    by_contra hij
    obtain ⟨q, hqi, hqj⟩ := selector_port_sep hk hij
    have hiff := hft.adj_iff (.pair q)
    simp only [blowupGraph_adj_port_pair] at hiff
    exact hqj (hiff.mp hqi)
  · rintro rfl
    exact isFalseTwin_port_same k a i u v

private lemma exists_ne_orbitFamily {k : ℕ} (hk : 2 ≤ k) (F : orbitFamily k) :
    ∃ F' : orbitFamily k, F' ≠ F := by
  have hpos := pairMultiplicity_pos hk
  have hlt := pairMultiplicity_lt_card_orbitFamily hk
  have hcard : 1 < Fintype.card (orbitFamily k) := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hcard
  by_cases hx : x = F
  · exact ⟨y, hx ▸ hxy.symm⟩
  · exact ⟨x, hx⟩

private lemma pair_out_fst_mem {r : ℕ} (q : PairVert r) : q.1.out.1 ∈ q.1 := by
  have h := Sym2.mem_mk_left q.1.out.1 q.1.out.2
  rwa [Sym2.mk_fst_out_snd_out] at h

private lemma isFalseTwin_eq_of_not_port_right {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    (∀ (i : Fin (2 * k)) (u : Fin (a i)) (w : BlowupVertex k a),
      IsFalseTwin (blowupGraph k a) (.port i u) w → ∃ v, w = .port i v) ∧
    (∀ (q : PairVert (2 * k)) (w : BlowupVertex k a),
      IsFalseTwin (blowupGraph k a) (.pair q) w → w = .pair q) ∧
    (∀ (F : orbitFamily k) (w : BlowupVertex k a),
      IsFalseTwin (blowupGraph k a) (.sel F) w → w = .sel F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u w hft
    rcases w with ⟨j, v⟩ | q | F
    · have hij : i = j := (isFalseTwin_port_port_iff hk u v).mp hft
      subst hij
      exact ⟨v, rfl⟩
    · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha q.1.out.1⟩)
      simp only [blowupGraph_adj_port_port, blowupGraph_adj_pair_port,
        pair_out_fst_mem q, iff_true] at hiff
    · obtain ⟨F', hF'⟩ := exists_ne_orbitFamily hk F
      have hiff := hft.adj_iff (.sel F')
      simp only [blowupGraph_adj_port_sel, blowupGraph_adj_sel_sel, false_iff, not_not] at hiff
      exact False.elim (hF' hiff.symm)
  · intro q w hft
    rcases w with ⟨i, u⟩ | q' | F
    · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha q.1.out.1⟩)
      simp only [blowupGraph_adj_pair_port, blowupGraph_adj_port_port,
        pair_out_fst_mem q, true_iff] at hiff
    · by_contra hne
      have hq : q ≠ q' := fun h ↦ hne (congrArg BlowupVertex.pair h.symm)
      obtain ⟨i, hi⟩ := selector_pair_sep hq
      have hiff := hft.adj_iff (.port i ⟨0, ha i⟩)
      simp only [blowupGraph_adj_pair_port] at hiff
      simp only [selectorGraph_adj_pair_port] at hi
      tauto
    · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha q.1.out.1⟩)
      simp only [blowupGraph_adj_pair_port, blowupGraph_adj_sel_port,
        pair_out_fst_mem q, true_iff] at hiff
  · intro F w hft
    rcases w with ⟨i, u⟩ | q | F'
    · obtain ⟨F', hF'⟩ := exists_ne_orbitFamily hk F
      have hiff := hft.adj_iff (.sel F')
      simp only [blowupGraph_adj_sel_sel, blowupGraph_adj_port_sel, iff_false, not_not] at hiff
      exact False.elim (hF' hiff.symm)
    · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha q.1.out.1⟩)
      simp only [blowupGraph_adj_sel_port, blowupGraph_adj_pair_port,
        pair_out_fst_mem q, iff_true] at hiff
    · by_contra hne
      have hF : F ≠ F' := fun h ↦ hne (congrArg BlowupVertex.sel h.symm)
      exact hft.not_adj ((blowupGraph_adj_sel_sel k a F F').mpr hF)

/-- When `∀ i, 2 ≤ a i`, every port vertex has a nontrivial false twin in `blowupGraph k a`. -/
theorem hasNontrivialFalseTwin_port {k : ℕ} {a : Fin (2 * k) → ℕ} (ha : ∀ i, 2 ≤ a i)
    (i : Fin (2 * k)) (u : Fin (a i)) :
    HasNontrivialFalseTwin (blowupGraph k a) (.port i u) := by
  have h2 : 2 ≤ a i := ha i
  have hex : ∃ v : Fin (a i), v ≠ u := by
    by_cases h0 : u.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hval := congrArg Fin.val h
      simp at hval
      omega
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
  obtain ⟨v, hv⟩ := hex
  refine ⟨.port i v, fun h ↦ hv (Fin.ext (blowupPort_inj_val h).2),
    isFalseTwin_port_same k a i u v⟩

/-- For `k ≥ 2` and `∀ i, 1 ≤ a i`, no pair vertex has a nontrivial false twin. -/
theorem not_hasNontrivialFalseTwin_pair {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ}
    (ha : ∀ i, 1 ≤ a i) (q : PairVert (2 * k)) :
    ¬ HasNontrivialFalseTwin (blowupGraph k a) (.pair q) := by
  rintro ⟨w, hne, hft⟩
  exact hne ((isFalseTwin_eq_of_not_port_right hk ha).2.1 q w hft)

/-- For `k ≥ 2` and `∀ i, 1 ≤ a i`, no selector vertex has a nontrivial false twin. -/
theorem not_hasNontrivialFalseTwin_sel {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ}
    (ha : ∀ i, 1 ≤ a i) (F : orbitFamily k) :
    ¬ HasNontrivialFalseTwin (blowupGraph k a) (.sel F) := by
  rintro ⟨w, hne, hft⟩
  exact hne ((isFalseTwin_eq_of_not_port_right hk ha).2.2 F w hft)

/-- For `k ≥ 2` and `∀ i, 2 ≤ a i`, the vertices with a nontrivial false twin in `blowupGraph k a`
are precisely the port vertices. -/
theorem hasNontrivialFalseTwin_blowupGraph_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin (2 * k) → ℕ}
    (ha : ∀ i, 2 ≤ a i) (v : BlowupVertex k a) :
    HasNontrivialFalseTwin (blowupGraph k a) v ↔ ∃ i u, v = .port i u := by
  have ha1 : ∀ i, 1 ≤ a i := fun i ↦ Nat.le_trans (by omega) (ha i)
  constructor
  · intro h
    rcases v with ⟨i, u⟩ | q | F
    · exact ⟨i, u, rfl⟩
    · exact False.elim (not_hasNontrivialFalseTwin_pair hk ha1 q h)
    · exact False.elim (not_hasNontrivialFalseTwin_sel hk ha1 F h)
  · rintro ⟨i, u, rfl⟩
    exact hasNontrivialFalseTwin_port ha i u

end FalseTwins

/-! ### Main Blowup Lemma (`lem:blowup`) and Port-Card Deletion -/

section BlowupIso

/-- Extend an even permutation `σ` satisfying `∀ i, a i = b (σ i)` to a graph isomorphism
`blowupGraph k a ≃g blowupGraph k b`. -/
noncomputable def blowupIsoOfEvenPerm {k : ℕ} {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : Equiv.Perm.sign σ = 1) (hab : ∀ i, a i = b (σ i)) :
    blowupGraph k a ≃g blowupGraph k b where
  toFun
    | .port i u => .port (σ i) (Fin.cast (hab i) u)
    | .pair q => .pair (permPair σ q)
    | .sel F => .sel ⟨permMap σ F.1, permMap_mem_orbitFamily_of_even hσ F.2⟩
  invFun
    | .port j v =>
        .port (σ.symm j)
          (Fin.cast ((congrArg b (σ.apply_symm_apply j).symm).trans (hab (σ.symm j)).symm) v)
    | .pair q => .pair (permPair σ.symm q)
    | .sel F => .sel ⟨permMap σ⁻¹ F.1, permMap_mem_orbitFamily_of_even (by simp [hσ]) F.2⟩
  left_inv x := by
    rcases x with ⟨i, u⟩ | q | F
    · exact blowupPort_eq_of_eq (σ.symm_apply_apply i) rfl
    · simp
    · simp
  right_inv y := by
    rcases y with ⟨j, v⟩ | q | F
    · exact blowupPort_eq_of_eq (σ.apply_symm_apply j) rfl
    · simp
    · simp
  map_rel_iff' := by
    intro x y
    have hproj : ∀ z : BlowupVertex k a,
        projToSelector (match z with
          | .port i u => (.port (σ i) (Fin.cast (hab i) u) : BlowupVertex k b)
          | .pair q => .pair (permPair σ q)
          | .sel F => .sel ⟨permMap σ F.1, permMap_mem_orbitFamily_of_even hσ F.2⟩) =
        extendSelectorIso σ hσ (projToSelector z) := fun z ↦ by cases z <;> rfl
    rw [blowupGraph_adj_iff_proj, blowupGraph_adj_iff_proj]
    simp only [Equiv.coe_fn_mk, hproj, (extendSelectorIso σ hσ).map_rel_iff]

@[simp]
theorem blowupIsoOfEvenPerm_port {k : ℕ} {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : Equiv.Perm.sign σ = 1) (hab : ∀ i, a i = b (σ i))
    (i : Fin (2 * k)) (u : Fin (a i)) :
    blowupIsoOfEvenPerm σ hσ hab (.port i u) = .port (σ i) (Fin.cast (hab i) u) := rfl

@[simp]
theorem blowupIsoOfEvenPerm_pair {k : ℕ} {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : Equiv.Perm.sign σ = 1) (hab : ∀ i, a i = b (σ i))
    (q : PairVert (2 * k)) :
    blowupIsoOfEvenPerm σ hσ hab (.pair q) = .pair (permPair σ q) := rfl

@[simp]
theorem blowupIsoOfEvenPerm_sel {k : ℕ} {a b : Fin (2 * k) → ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : Equiv.Perm.sign σ = 1) (hab : ∀ i, a i = b (σ i))
    (F : orbitFamily k) :
    blowupIsoOfEvenPerm σ hσ hab (.sel F) =
      .sel ⟨permMap σ F.1, permMap_mem_orbitFamily_of_even hσ F.2⟩ := rfl

private lemma blowupIso_maps_port_same_class {k : ℕ} (hk : 2 ≤ k) {a b : Fin (2 * k) → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ i, 2 ≤ b i) (φ : blowupGraph k a ≃g blowupGraph k b) :
    ∃ f : Fin (2 * k) → Fin (2 * k),
      ∀ (i : Fin (2 * k)) (u : Fin (a i)), ∃ v : Fin (b (f i)), φ (.port i u) = .port (f i) v := by
  classical
  have hport : ∀ (i : Fin (2 * k)) (u : Fin (a i)),
      ∃ j : Fin (2 * k), ∃ v : Fin (b j), φ (.port i u) = .port j v := by
    intro i u
    have hft := (Iso.hasNontrivialFalseTwin_iff φ (.port i u)).mpr
      (hasNontrivialFalseTwin_port ha i u)
    exact (hasNontrivialFalseTwin_blowupGraph_iff hk hb _).mp hft
  let u0 : ∀ i, Fin (a i) := fun i ↦ ⟨0, by have := ha i; omega⟩
  let f : Fin (2 * k) → Fin (2 * k) := fun i ↦ Classical.choose (hport i (u0 i))
  refine ⟨f, fun i u ↦ ?_⟩
  obtain ⟨v0, hv0⟩ := Classical.choose_spec (hport i (u0 i))
  obtain ⟨j, v, hv⟩ := hport i u
  have hft_a : IsFalseTwin (blowupGraph k a) (.port i (u0 i)) (.port i u) :=
    isFalseTwin_port_same k a i (u0 i) u
  have hft_b : IsFalseTwin (blowupGraph k b) (.port (f i) v0) (.port j v) := by
    rw [← hv0, ← hv]
    exact (Iso.isFalseTwin_iff φ (.port i (u0 i)) (.port i u)).mpr hft_a
  have hfj : f i = j := (isFalseTwin_port_port_iff hk v0 v).mp hft_b
  subst hfj
  exact ⟨v, hv⟩

/-- Main blowup lemma: for `k ≥ 2` and `∀ i, 2 ≤ a i`, `∀ i, 2 ≤ b i`,
`blowupGraph k a` is isomorphic to `blowupGraph k b` iff there exists an even permutation `σ`
of `Fin (2 * k)` satisfying `a i = b (σ i)` for all `i`. -/
theorem blowupGraph_iso_iff {k : ℕ} (hk : 2 ≤ k) {a b : Fin (2 * k) → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ i, 2 ≤ b i) :
    Nonempty (blowupGraph k a ≃g blowupGraph k b) ↔
      ∃ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ = 1 ∧ ∀ i, a i = b (σ i) := by
  classical
  constructor
  · rintro ⟨φ⟩
    have ha1 : ∀ i, 1 ≤ a i := fun i ↦ Nat.le_trans (by omega) (ha i)
    have hb1 : ∀ i, 1 ≤ b i := fun i ↦ Nat.le_trans (by omega) (hb i)
    obtain ⟨f, hf⟩ := blowupIso_maps_port_same_class hk ha hb φ
    obtain ⟨g, hg⟩ := blowupIso_maps_port_same_class hk hb ha φ.symm
    let τ : Equiv.Perm (Fin (2 * k)) :=
      { toFun := f
        invFun := g
        left_inv := fun i ↦ by
          obtain ⟨v, hv⟩ := hf i ⟨0, by have := ha i; omega⟩
          obtain ⟨u, hu⟩ := hg (f i) v
          have h := congrArg φ.symm hv
          rw [φ.symm_apply_apply, hu] at h
          exact (blowupPort_inj_val h).1.symm
        right_inv := fun j ↦ by
          obtain ⟨u, hu⟩ := hg j ⟨0, by have := hb j; omega⟩
          obtain ⟨v, hv⟩ := hf (g j) u
          have h := congrArg φ hu
          rw [φ.apply_symm_apply, hv] at h
          exact (blowupPort_inj_val h).1.symm }
    have hab : ∀ i, a i = b (τ i) := by
      intro i
      refine Fintype.card_fin (a i) ▸ Fintype.card_fin (b (τ i)) ▸ ?_
      refine Fintype.card_congr
        { toFun := fun u ↦ Classical.choose (hf i u)
          invFun := fun v ↦
            Fin.cast (congrArg a (τ.symm_apply_apply i)) (Classical.choose (hg (τ i) v))
          left_inv := fun u ↦ by
            have hv := Classical.choose_spec (hf i u)
            have hu' := Classical.choose_spec (hg (τ i) (Classical.choose (hf i u)))
            have h := congrArg φ.symm hv
            rw [φ.symm_apply_apply] at h
            change BlowupVertex.port i u = φ.symm (.port (τ i) (Classical.choose (hf i u))) at h
            rw [hu'] at h
            exact Fin.ext (blowupPort_inj_val h).2.symm
          right_inv := fun v ↦ by
            let u' := Fin.cast (congrArg a (τ.symm_apply_apply i)) (Classical.choose (hg (τ i) v))
            have hu' := Classical.choose_spec (hg (τ i) v)
            have hv' := Classical.choose_spec (hf i u')
            have hport : (BlowupVertex.port i u' : BlowupVertex k a) =
                .port (τ.symm (τ i)) (Classical.choose (hg (τ i) v)) :=
              blowupPort_eq_of_eq (τ.symm_apply_apply i).symm rfl
            have h := congrArg φ (hport.trans hu'.symm)
            rw [φ.apply_symm_apply] at h
            change φ (.port i u') = BlowupVertex.port (τ i) v at h
            rw [hv'] at h
            exact Fin.ext (blowupPort_inj_val h).2 }
    have hpair_a : ∀ q : PairVert (2 * k), ∃ q' : PairVert (2 * k), φ (.pair q) = .pair q' := by
      intro q
      rcases h : φ (.pair q) with ⟨j, v⟩ | q' | F
      · have hft : HasNontrivialFalseTwin (blowupGraph k b) (.port j v) :=
          hasNontrivialFalseTwin_port hb j v
        rw [← h, Iso.hasNontrivialFalseTwin_iff φ] at hft
        exact False.elim (not_hasNontrivialFalseTwin_pair hk ha1 q hft)
      · exact ⟨q', rfl⟩
      · have hadj : (blowupGraph k a).Adj (.port q.1.out.1 ⟨0, ha1 q.1.out.1⟩) (.pair q) := by
          simp [pair_out_fst_mem q]
        have hadj' := φ.map_rel_iff.mpr hadj
        obtain ⟨v, hv⟩ := hf q.1.out.1 ⟨0, ha1 q.1.out.1⟩
        rw [hv, h] at hadj'
        simp at hadj'
    have hsel_a : ∀ F : orbitFamily k, ∃ F' : orbitFamily k, φ (.sel F) = .sel F' := by
      intro F
      rcases h : φ (.sel F) with ⟨j, v⟩ | q' | F'
      · have hft : HasNontrivialFalseTwin (blowupGraph k b) (.port j v) :=
          hasNontrivialFalseTwin_port hb j v
        rw [← h, Iso.hasNontrivialFalseTwin_iff φ] at hft
        exact False.elim (not_hasNontrivialFalseTwin_sel hk ha1 F hft)
      · have hadj : (blowupGraph k b).Adj (.pair q') (.port q'.1.out.1 ⟨0, hb1 q'.1.out.1⟩) := by
          simp [pair_out_fst_mem q']
        have hadj' := φ.symm.map_rel_iff.mpr hadj
        have hsymm : φ.symm (.pair q') = .sel F := by rw [← h, φ.symm_apply_apply]
        obtain ⟨u, hu⟩ := hg q'.1.out.1 ⟨0, hb1 q'.1.out.1⟩
        rw [hsymm, hu] at hadj'
        simp at hadj'
      · exact ⟨F', rfl⟩
    let ψFun : SelectorVertex k → SelectorVertex k := fun x ↦
      projToSelector (φ (liftFromSelector ha1 x))
    let ψInv : SelectorVertex k → SelectorVertex k := fun y ↦
      projToSelector (φ.symm (liftFromSelector hb1 y))
    have hψ_port : ∀ i : Fin (2 * k), ψFun (.port i) = .port (τ i) := fun i ↦ by
      obtain ⟨v, hv⟩ := hf i ⟨0, ha1 i⟩
      change projToSelector (φ (.port i ⟨0, ha1 i⟩)) = .port (τ i)
      rw [hv, projToSelector_port]
      rfl
    let ψ : selectorGraph k ≃g selectorGraph k :=
      { toFun := ψFun
        invFun := ψInv
        left_inv := fun x ↦ by
          rcases x with i | q | F
          · rw [hψ_port i]
            obtain ⟨u, hu⟩ := hg (τ i) ⟨0, hb1 (τ i)⟩
            change projToSelector (φ.symm (.port (τ i) ⟨0, hb1 (τ i)⟩)) = .port i
            rw [hu, projToSelector_port]
            exact congrArg SelectorVertex.port (τ.symm_apply_apply i)
          · obtain ⟨q', hq'⟩ := hpair_a q
            change projToSelector (φ.symm (liftFromSelector hb1 (projToSelector (φ (.pair q))))) =
              .pair q
            rw [hq', projToSelector_pair]
            change projToSelector (φ.symm (.pair q')) = .pair q
            rw [← hq', φ.symm_apply_apply, projToSelector_pair]
          · obtain ⟨F', hF'⟩ := hsel_a F
            change projToSelector (φ.symm (liftFromSelector hb1 (projToSelector (φ (.sel F))))) =
              .sel F
            rw [hF', projToSelector_sel]
            change projToSelector (φ.symm (.sel F')) = .sel F
            rw [← hF', φ.symm_apply_apply, projToSelector_sel]
        right_inv := fun y ↦ by
          rcases y with j | q' | F'
          · obtain ⟨u, hu⟩ := hg j ⟨0, hb1 j⟩
            have hy : ψInv (.port j) = .port (τ.symm j) := by
              change projToSelector (φ.symm (.port j ⟨0, hb1 j⟩)) = .port (τ.symm j)
              rw [hu, projToSelector_port]
              rfl
            rw [hy, hψ_port, τ.apply_symm_apply]
          · have hq_b : ∃ q : PairVert (2 * k), φ.symm (.pair q') = .pair q := by
              rcases h : φ.symm (.pair q') with ⟨i, u₀⟩ | q | F
              · have hft := hasNontrivialFalseTwin_port ha i u₀
                rw [← h, Iso.hasNontrivialFalseTwin_iff φ.symm] at hft
                exact False.elim (not_hasNontrivialFalseTwin_pair hk hb1 q' hft)
              · exact ⟨q, rfl⟩
              · have hadj : (blowupGraph k b).Adj (.port q'.1.out.1 ⟨0, hb1 q'.1.out.1⟩)
                    (.pair q') := by
                  simp [pair_out_fst_mem q']
                have hadj' := φ.symm.map_rel_iff.mpr hadj
                obtain ⟨u₀, hu₀⟩ := hg q'.1.out.1 ⟨0, hb1 q'.1.out.1⟩
                rw [hu₀, h] at hadj'
                simp at hadj'
            obtain ⟨q, hq⟩ := hq_b
            change projToSelector (φ (liftFromSelector ha1 (projToSelector (φ.symm (.pair q'))))) =
              .pair q'
            rw [hq, projToSelector_pair]
            change projToSelector (φ (.pair q)) = .pair q'
            rw [← hq, φ.apply_symm_apply, projToSelector_pair]
          · have hF_b : ∃ F : orbitFamily k, φ.symm (.sel F') = .sel F := by
              rcases h : φ.symm (.sel F') with ⟨i, u₀⟩ | q | F
              · have hft := hasNontrivialFalseTwin_port ha i u₀
                rw [← h, Iso.hasNontrivialFalseTwin_iff φ.symm] at hft
                exact False.elim (not_hasNontrivialFalseTwin_sel hk hb1 F' hft)
              · have hadj : (blowupGraph k a).Adj (.pair q)
                    (.port q.1.out.1 ⟨0, ha1 q.1.out.1⟩) := by
                  simp [pair_out_fst_mem q]
                have hadj' := φ.map_rel_iff.mpr hadj
                have hfwd : φ (.pair q) = .sel F' := by rw [← h, φ.apply_symm_apply]
                obtain ⟨v₀, hv₀⟩ := hf q.1.out.1 ⟨0, ha1 q.1.out.1⟩
                rw [hfwd, hv₀] at hadj'
                simp at hadj'
              · exact ⟨F, rfl⟩
            obtain ⟨F, hF⟩ := hF_b
            change projToSelector (φ (liftFromSelector ha1 (projToSelector (φ.symm (.sel F'))))) =
              .sel F'
            rw [hF, projToSelector_sel]
            change projToSelector (φ (.sel F)) = .sel F'
            rw [← hF, φ.apply_symm_apply, projToSelector_sel]
        map_rel_iff' := by
          intro x y
          change (selectorGraph k).Adj (projToSelector (φ (liftFromSelector ha1 x)))
            (projToSelector (φ (liftFromSelector ha1 y))) ↔ (selectorGraph k).Adj x y
          rw [← blowupGraph_adj_iff_proj, φ.map_rel_iff, blowupGraph_adj_iff_proj,
            projToSelector_liftFromSelector, projToSelector_liftFromSelector] }
    have hsign : Equiv.Perm.sign τ = 1 :=
      (selector_portPerm_iff hk τ).mp ⟨ψ, hψ_port⟩
    exact ⟨τ, hsign, hab⟩
  · rintro ⟨σ, hσ, hab⟩
    exact ⟨blowupIsoOfEvenPerm σ hσ hab⟩

/-- Deleting any vertex in port class `P_j` from `blowupGraph k a` yields a card isomorphic to
`blowupGraph k (Function.update a j (a j - 1))`. -/
noncomputable def blowupVertexCardPortIso (k : ℕ) (a : Fin (2 * k) → ℕ) (j : Fin (2 * k))
    (u : Fin (a j)) :
    (blowupGraph k a).vertexCard (.port j u) ≃g
      blowupGraph k (Function.update a j (a j - 1)) := by
  classical
  let a' : Fin (2 * k) → ℕ := Function.update a j (a j - 1)
  have hcard : Fintype.card {v : Fin (a j) // v ≠ u} = a' j := by
    have hcomp := Fintype.card_subtype_compl (fun v : Fin (a j) ↦ v = u)
    have huniq : Fintype.card {v : Fin (a j) // v = u} = 1 := Fintype.card_unique
    have hsub : Fintype.card {v : Fin (a j) // v ≠ u} =
        Fintype.card {v : Fin (a j) // ¬ v = u} := Fintype.card_congr (Equiv.refl _)
    rw [hsub, hcomp, huniq, Fintype.card_fin]
    exact (Function.update_self j (a j - 1) a).symm
  let ePortJ : {v : Fin (a j) // v ≠ u} ≃ Fin (a' j) :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_fin] using hcard)
  let toFun : {w : BlowupVertex k a // w ≠ .port j u} → BlowupVertex k a' := fun ⟨w, hw⟩ ↦
    match w, hw with
    | .port i v, hw =>
        if hij : i = j then
          .port j (ePortJ ⟨Fin.cast (congrArg a hij) v, fun h ↦ by
            apply hw
            exact blowupPort_eq_of_eq hij (by simpa using congrArg Fin.val h)⟩)
        else
          .port i (Fin.cast (Function.update_of_ne hij (a j - 1) a).symm v)
    | .pair q, _ => .pair q
    | .sel F, _ => .sel F
  let invFun : BlowupVertex k a' → {w : BlowupVertex k a // w ≠ .port j u} := fun z ↦
    match z with
    | .port i v =>
        if hij : i = j then
          let p := ePortJ.symm (Fin.cast (congrArg a' hij) v)
          ⟨.port j p.1, fun h ↦ p.2 (Fin.ext (blowupPort_inj_val h).2)⟩
        else
          ⟨.port i (Fin.cast (Function.update_of_ne hij (a j - 1) a) v), fun h ↦
            hij (blowupPort_inj_val h).1⟩
    | .pair q => ⟨.pair q, by simp⟩
    | .sel F => ⟨.sel F, by simp⟩
  have hproj_to : ∀ x : {w : BlowupVertex k a // w ≠ .port j u},
      projToSelector (toFun x) = projToSelector x.1 := by
    rintro ⟨w, hw⟩
    rcases w with ⟨i, v⟩ | q | F
    · by_cases hij : i = j
      · simp [toFun, hij]
      · simp [toFun, hij]
    · rfl
    · rfl
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨w, hw⟩ ↦ ?_
      right_inv := fun z ↦ ?_
      map_rel_iff' := fun {x y} ↦ ?_ }
  · apply Subtype.ext
    rcases w with ⟨i, v⟩ | q | F
    · by_cases hij : i = j
      · subst hij
        simp [toFun, invFun]
      · simp [toFun, invFun, hij]
    · rfl
    · rfl
  · rcases z with ⟨i, v⟩ | q | F
    · by_cases hij : i = j
      · subst hij
        simp [invFun, toFun]
      · simp [invFun, toFun, hij]
    · rfl
    · rfl
  · change (blowupGraph k a').Adj (toFun x) (toFun y) ↔
      ((blowupGraph k a).vertexCard (.port j u)).Adj x y
    rw [blowupGraph_adj_iff_proj, hproj_to x, hproj_to y, ← blowupGraph_adj_iff_proj]
    rfl

end BlowupIso

end Papers.arxiv_2608_11930
