module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28222.LocalInequalities

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Order-3 Case of Secure Domination in Odd-Order Sierpiński Graphs

This file formalizes Section 3.1 of the paper: the degree-prescribed spanning subgraphs of
complete graphs (`lem:regular`), the explicit construction `n3SecureDomSet` establishing
$\gamma_s(S_k^3) = (k^3 + 1)/2$ for every odd $k \ge 3$ (`thm:n3`), and the avoidance of extreme
vertices when $k \equiv 3 \pmod 4$ (`cor:n3-noextreme`).

## Main declarations

- **Regular and near-regular spanning subgraphs of $K_n$**: `lem_regular_even`,
  `lem_regular_odd`, `lem_regular`.
- **Secure dominating set for $n = 3$**: `n3SecureDomSet`, `n3SecureDomSet_isDominatingSet`,
  `n3SecureDomSet_isSecureDominatingSet`, `n3SecureDomSet_card`, `n3SecureDomSet_noExtreme`.
- **Main order-3 results**: `thm_n3`, `cor_n3_noextreme`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`, Section 3.1):
- `\label{lem:regular}`: `lem_regular_even`, `lem_regular_odd`, `lem_regular`.
- `\label{thm:n3}`: `n3SecureDomSet`, `thm_n3`.
- `\label{cor:n3-noextreme}`: `cor_n3_noextreme`.


All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Regular and Near-Regular Spanning Subgraphs of Complete Graphs -/

private theorem degree_iSup_factors {V : Type*} [Fintype V] {m r : ℕ}
    {H : Fin m → SimpleGraph V} (hH : (⊤ : SimpleGraph V).IsKFactorization 1 H)
    (f : Fin r → Fin m) (hf : Function.Injective f)
    [DecidableRel (⨆ i : Fin r, H (f i)).Adj] (v : V) :
    (⨆ i : Fin r, H (f i)).degree v = r := by
  classical
  let G : SimpleGraph V := ⨆ i : Fin r, H (f i)
  have hfin : G.neighborFinset v =
      Finset.univ.biUnion fun i : Fin r ↦ (H (f i)).neighborFinset v := by
    ext w
    simp only [G, SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, SimpleGraph.iSup_adj]
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
      fun i j ↦ Disjoint ((H (f i)).neighborFinset v) ((H (f j)).neighborFinset v) :=
    fun i _ j _ hij ↦ SimpleGraph.disjoint_neighborFinset_of_disjoint
      (H (f i)) (H (f j)) v (hH.pairwise_disjoint (hf.ne hij))
  rw [← G.card_neighborFinset_eq_degree, hfin, Finset.card_biUnion hdisj]
  have hterm : ∀ i : Fin r, ((H (f i)).neighborFinset v).card = 1 := fun i ↦ by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (hH.isKFactor (f i)).degree_eq v
  simp [hterm]

/-- Part (1) of `lem:regular`: for `r ≥ 1`, the complete graph on `2 * r` vertices has an
`r`-regular spanning subgraph. -/
theorem lem_regular_even (r : ℕ) (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2 * r) :
    ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
      F ≤ (⊤ : SimpleGraph V) ∧ F.IsRegularOfDegree r := by
  classical
  have heven : Even (Fintype.card V) := ⟨r, by omega⟩
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  let f : Fin r → Fin (Fintype.card V - 1) := fun i ↦ ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  let F : SimpleGraph V := ⨆ i : Fin r, H (f i)
  refine ⟨F, inferInstance, le_top, fun v ↦ ?_⟩
  exact degree_iSup_factors hH f hf_inj v

/-- Part (2) of `lem:regular`: for `r ≥ 1`, the complete graph on `2 * r + 1` vertices with
specified vertex `v₀` has a spanning subgraph in which every vertex `v ≠ v₀` has degree `r` and
`v₀` has degree `r` (for even `r`) or `r + 1` (for odd `r`). -/
theorem lem_regular_odd (r : ℕ) (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2 * r + 1) (v₀ : V) :
    ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
      F ≤ (⊤ : SimpleGraph V) ∧
      (∀ v ≠ v₀, F.degree v = r) ∧
      F.degree v₀ = if Even r then r else r + 1 := by
  classical
  let V' := { v : V // v ≠ v₀ }
  have hcard' : Fintype.card V' = 2 * r := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega
  have heven : Even (Fintype.card V') := ⟨r, by omega⟩
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  let f : Fin r → Fin (Fintype.card V' - 1) := fun i ↦ ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  let i₀ : Fin r := ⟨0, by omega⟩
  let M₀ : SimpleGraph V' := H (f i₀)
  obtain ⟨μ, hμ, hM₀_eq⟩ :=
    SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor (f i₀))
  have hM₀_adj : ∀ x y : V', M₀.Adj x y ↔ μ x = y := fun x y ↦ by
    dsimp only [M₀]
    rw [← hM₀_eq, hμ.toSimpleGraph_adj]
  let e : V' ≃ Fin (2 * r) := Fintype.equivFinOfCardEq hcard'
  let P : Finset V' := Finset.univ.filter fun x ↦ e x < e (μ x)
  have hP_union : P ∪ P.image μ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      P, iff_true]
    rcases lt_or_gt_of_ne (e.injective.ne (hμ.ne x).symm) with hlt | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨μ x, ?_, hμ.apply_apply x⟩
      simpa [hμ.apply_apply x] using hgt
  have hP_disj : Disjoint P (P.image μ) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    rw [Finset.mem_filter] at hxP
    obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hxIm
    rw [Finset.mem_filter] at hyP
    rw [hμ.apply_apply] at hxP
    exact absurd (lt_trans hyP.2 hxP.2) (lt_irrefl _)
  have hμ_inj : Function.Injective μ := hμ.involutive.injective
  have hP_card : P.card = r := by
    have hsum := Finset.card_union_of_disjoint hP_disj
    rw [hP_union, Finset.card_univ, hcard', Finset.card_image_of_injective P hμ_inj] at hsum
    omega
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq (by omega : (r + 1) / 2 ≤ P.card)
  let S : Finset V' := P₀ ∪ P₀.image μ
  have hS_disj : Disjoint P₀ (P₀.image μ) :=
    hP_disj.mono hP₀_sub (Finset.image_subset_image hP₀_sub)
  have hS_card : S.card = 2 * ((r + 1) / 2) := by
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_image_of_injective P₀ hμ_inj, hP₀_card]
    omega
  have hS_iff : ∀ x : V', μ x ∈ S ↔ x ∈ S := fun x ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, hyx⟩)
      · exact Or.inr ⟨μ x, h, hμ.apply_apply x⟩
      · exact Or.inl (by simpa [hμ_inj hyx] using hy)
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, h, rfl⟩
      · simpa [hμ.apply_apply] using Or.inl hy
  let G₀ : SimpleGraph V' := ⨆ i : Fin r, H (f i)
  let G' : SimpleGraph V' :=
    { Adj := fun x y ↦ G₀.Adj x y ∧ ¬ (M₀.Adj x y ∧ x ∈ S)
      symm := ⟨by
        intro x y h
        rcases h with ⟨hadj, hnot⟩
        refine ⟨hadj.symm, fun hmy ↦ ?_⟩
        have hxy : μ x = y := (hM₀_adj x y).mp hmy.1.symm
        exact hnot ⟨hmy.1.symm, (hS_iff x).mp (hxy ▸ hmy.2)⟩⟩
      loopless := ⟨by
        intro x h
        exact G₀.loopless.irrefl x h.1⟩ }
  have hG₀_deg : ∀ x : V', G₀.degree x = r := fun x ↦ degree_iSup_factors hH f hf_inj x
  have hG'_notS : ∀ {x : V'}, x ∉ S → G'.degree x = r := fun {x} hx ↦ by
    have hnb : G'.neighborFinset x = G₀.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, G']
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ hx h'.2⟩⟩
    rw [← G'.card_neighborFinset_eq_degree, hnb, G₀.card_neighborFinset_eq_degree, hG₀_deg x]
  have hG'_inS : ∀ {x : V'}, x ∈ S → G'.degree x = r - 1 := fun {x} hx ↦ by
    have hnb : G'.neighborFinset x = (G₀.neighborFinset x).erase (μ x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, G']
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨fun hy ↦ hnot ⟨(hM₀_adj x y).mpr hy.symm, hx⟩, hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, fun hm ↦ hne ((hM₀_adj x y).mp hm.1).symm⟩
    have hμ_mem : μ x ∈ G₀.neighborFinset x := by
      rw [SimpleGraph.mem_neighborFinset]
      have hadj0 : M₀.Adj x (μ x) := (hM₀_adj x (μ x)).mpr rfl
      exact (le_iSup (fun i : Fin r ↦ H (f i)) i₀) hadj0
    rw [← G'.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hμ_mem,
      G₀.card_neighborFinset_eq_degree, hG₀_deg x]
  let F : SimpleGraph V :=
    { Adj := fun u v ↦
        (∃ (hu : u ≠ v₀) (hv : v ≠ v₀), G'.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (u = v₀ ∧ ∃ hv : v ≠ v₀, (⟨v, hv⟩ : V') ∈ S) ∨
        (v = v₀ ∧ ∃ hu : u ≠ v₀, (⟨u, hu⟩ : V') ∈ S)
      symm := ⟨by
        intro u v huv
        rcases huv with ⟨hu, hv, hadj⟩ | ⟨rfl, hv, hS⟩ | ⟨rfl, hu, hS⟩
        · exact Or.inl ⟨hv, hu, hadj.symm⟩
        · exact Or.inr (Or.inr ⟨rfl, hv, hS⟩)
        · exact Or.inr (Or.inl ⟨rfl, hu, hS⟩)⟩
      loopless := ⟨by
        intro u huu
        rcases huu with ⟨hu, _, hadj⟩ | ⟨rfl, hu, _⟩ | ⟨rfl, hu, _⟩
        · exact G'.loopless.irrefl ⟨u, hu⟩ hadj
        · exact hu rfl
        · exact hu rfl⟩ }
  refine ⟨F, inferInstance, le_top, fun v hv ↦ ?_, ?_⟩
  · let x : V' := ⟨v, hv⟩
    let ι : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    by_cases hx : x ∈ S
    · have hnb : F.neighborFinset v = insert v₀ ((G'.neighborFinset x).map ι) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, ι, F]
        constructor
        · rintro (⟨_, hw, hadj⟩ | ⟨hvv₀, -⟩ | ⟨rfl, -⟩)
          · exact Or.inr ⟨⟨w, hw⟩, hadj, rfl⟩
          · exact absurd hvv₀ hv
          · exact Or.inl rfl
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, hv, hx⟩)
          · exact Or.inl ⟨hv, y.2, hy⟩
      have hv₀_not : v₀ ∉ (G'.neighborFinset x).map ι := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, ι]
        rintro ⟨y, -, hy⟩; exact y.2 hy
      rw [← F.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hv₀_not,
        Finset.card_map, G'.card_neighborFinset_eq_degree, hG'_inS hx]
      omega
    · have hnb : F.neighborFinset v = (G'.neighborFinset x).map ι := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          ι, F]
        constructor
        · rintro (⟨_, hw, hadj⟩ | ⟨hvv₀, -⟩ | ⟨rfl, _, hxS⟩)
          · exact ⟨⟨w, hw⟩, hadj, rfl⟩
          · exact absurd hvv₀ hv
          · exact absurd hxS hx
        · rintro ⟨y, hy, rfl⟩; exact Or.inl ⟨hv, y.2, hy⟩
      rw [← F.card_neighborFinset_eq_degree, hnb, Finset.card_map,
        G'.card_neighborFinset_eq_degree, hG'_notS hx]
  · let ι : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hnb : F.neighborFinset v₀ = S.map ι := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
        ι, F]
      constructor
      · rintro (⟨hv₀, -⟩ | ⟨-, hw, hwS⟩ | ⟨-, hv₀, -⟩)
        · exact absurd rfl hv₀
        · exact ⟨⟨w, hw⟩, hwS, rfl⟩
        · exact absurd rfl hv₀
      · rintro ⟨y, hyS, rfl⟩; exact Or.inr (Or.inl ⟨trivial, y.2, hyS⟩)
    rw [← F.card_neighborFinset_eq_degree, hnb, Finset.card_map, hS_card]
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have he : Even (m + m) := ⟨m, rfl⟩; simp only [he, ↓reduceIte]; omega
    · have ho : ¬ Even (2 * m + 1) := fun ⟨t, ht⟩ ↦ by omega
      simp only [ho, ↓reduceIte]; omega

/-- Lemma `lem:regular`: combined statement of `lem_regular_even` and `lem_regular_odd`. -/
theorem lem_regular (r : ℕ) (hr : 1 ≤ r) :
    (∀ {V : Type*} [Fintype V], Fintype.card V = 2 * r →
      ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
        F ≤ (⊤ : SimpleGraph V) ∧ F.IsRegularOfDegree r) ∧
    (∀ {V : Type*} [Fintype V], Fintype.card V = 2 * r + 1 → ∀ v₀ : V,
      ∃ (F : SimpleGraph V) (_ : F.LocallyFinite),
        F ≤ (⊤ : SimpleGraph V) ∧
        (∀ v ≠ v₀, F.degree v = r) ∧
        F.degree v₀ = if Even r then r else r + 1) :=
  ⟨fun hcard ↦ lem_regular_even r hr hcard, fun hcard v₀ ↦ lem_regular_odd r hr hcard v₀⟩

/-! ### 2. Coordinate Helpers and Order-3 Construction -/

private theorem fin2_eq {k : ℕ} (u : Fin 2 → Fin k) : u = ![u 0, u 1] := by
  ext t; fin_cases t <;> rfl

private theorem fin3_eq {k : ℕ} (x : Fin 3 → Fin k) : x = ![x 0, x 1, x 2] := by
  ext t; fin_cases t <;> rfl

private theorem init_vec3 {k : ℕ} (a b c : Fin k) : Fin.init ![a, b, c] = ![a, b] := by
  ext t; fin_cases t <;> rfl

private theorem sierpinskiGraph3_adj_mid {k : ℕ} (a b c : Fin k) (hbc : b ≠ c) :
    (sierpinskiGraph k 3).Adj ![a, b, c] ![a, c, b] := by
  rw [sierpinskiGraph_adj_iff]
  refine ⟨1, fun t ht ↦ ?_, hbc, fun t ht ↦ ?_⟩
  · fin_cases t <;> first | rfl | exact absurd ht (by decide)
  · fin_cases t <;> first | exact ⟨rfl, rfl⟩ | exact absurd ht (by decide)

private theorem sierpinskiGraph3_adj_top {k : ℕ} (a b : Fin k) (hab : a ≠ b) :
    (sierpinskiGraph k 3).Adj ![a, b, b] ![b, a, a] := by
  rw [sierpinskiGraph_adj_iff]
  refine ⟨0, fun t ht ↦ ?_, hab, fun t ht ↦ ?_⟩
  · fin_cases t <;> exact absurd ht (by decide)
  · fin_cases t <;> first | exact ⟨rfl, rfl⟩ | exact absurd ht (by decide)

private theorem outNeighbor_vec3_mid {k : ℕ} {x : Fin 3 → Fin k} (h12 : x 1 ≠ x 2)
    (hx : ¬ IsExtremeVertex k 3 x) :
    outNeighbor hx = ![x 0, x 2, x 1] := by
  refine (eq_outNeighbor_of_adj hx ?_ ?_).symm
  · rw [mem_terminalClique_iff]
    intro heq
    have h1 : x 2 = x 1 := by simpa [Fin.init_def] using congrFun heq 1
    exact h12 h1.symm
  · conv_lhs => rw [fin3_eq x]
    exact sierpinskiGraph3_adj_mid (x 0) (x 1) (x 2) h12

private theorem card_ne_fin {k : ℕ} (z : Fin k) :
    Fintype.card { j : Fin k // j ≠ z } = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private noncomputable def n3EvenSubgraph (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    SimpleGraph { j : Fin k // j ≠ ⟨0, by omega⟩ } :=
  (lem_regular_even r hr (V := { j : Fin k // j ≠ ⟨0, by omega⟩ }) (by
    rw [card_ne_fin]; omega)).choose

private theorem n3EvenSubgraph_spec (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    ∃ (_ : (n3EvenSubgraph k r hr hk).LocallyFinite),
      (n3EvenSubgraph k r hr hk).IsRegularOfDegree r :=
  let ⟨hlf, _, hreg⟩ :=
    (lem_regular_even r hr (V := { j : Fin k // j ≠ ⟨0, by omega⟩ }) (by
      rw [card_ne_fin]; omega)).choose_spec
  ⟨hlf, hreg⟩

private noncomputable def n3ZeroSubgraph (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    SimpleGraph (Fin k) :=
  (lem_regular_odd r hr (V := Fin k) (by rw [Fintype.card_fin]; exact hk) ⟨0, by omega⟩).choose

private theorem n3ZeroSubgraph_spec (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    ∃ (_ : (n3ZeroSubgraph k r hr hk).LocallyFinite),
      (∀ j ≠ (⟨0, by omega⟩ : Fin k), (n3ZeroSubgraph k r hr hk).degree j = r) ∧
      (n3ZeroSubgraph k r hr hk).degree ⟨0, by omega⟩ = if Even r then r else r + 1 :=
  let ⟨hlf, _, hdeg⟩ :=
    (lem_regular_odd r hr (V := Fin k) (by rw [Fintype.card_fin]; exact hk)
      ⟨0, by omega⟩).choose_spec
  ⟨hlf, hdeg⟩

/-- The explicit secure dominating set $D \subseteq V(S_k^3)$ of size $(k^3 + 1)/2$ constructed in
the proof of `thm:n3` for $k = 2r + 1$ ($r \ge 1$). -/
noncomputable def n3SecureDomSet (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    Finset (Fin 3 → Fin k) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  exact Finset.univ.filter fun x : Fin 3 → Fin k ↦
    (x 0 ≠ z ∧ x 1 ≠ z ∧ x 2 = z) ∨
    (x 0 = z ∧ x 1 ≠ z ∧ x 2 = x 1) ∨
    (x 0 ≠ z ∧ ∃ (h1 : x 1 ≠ z) (h2 : x 2 ≠ z),
      (n3EvenSubgraph k r hr hk).Adj ⟨x 1, h1⟩ ⟨x 2, h2⟩) ∨
    (x 0 = z ∧ (n3ZeroSubgraph k r hr hk).Adj (x 1) (x 2)) ∨
    (Even r ∧ x 0 = z ∧ x 1 = z ∧ x 2 = z)

private theorem mem_n3SecureDomSet (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1)
    (x : Fin 3 → Fin k) :
    x ∈ n3SecureDomSet k r hr hk ↔
      (x 0 ≠ ⟨0, by omega⟩ ∧ x 1 ≠ ⟨0, by omega⟩ ∧ x 2 = ⟨0, by omega⟩) ∨
      (x 0 = ⟨0, by omega⟩ ∧ x 1 ≠ ⟨0, by omega⟩ ∧ x 2 = x 1) ∨
      (x 0 ≠ ⟨0, by omega⟩ ∧ ∃ (h1 : x 1 ≠ ⟨0, by omega⟩) (h2 : x 2 ≠ ⟨0, by omega⟩),
        (n3EvenSubgraph k r hr hk).Adj ⟨x 1, h1⟩ ⟨x 2, h2⟩) ∨
      (x 0 = ⟨0, by omega⟩ ∧ (n3ZeroSubgraph k r hr hk).Adj (x 1) (x 2)) ∨
      (Even r ∧ x 0 = ⟨0, by omega⟩ ∧ x 1 = ⟨0, by omega⟩ ∧ x 2 = ⟨0, by omega⟩) := by
  classical
  simp [n3SecureDomSet]

private theorem mem_n3SecureDomSet_vec3 (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1)
    (a b c : Fin k) :
    ![a, b, c] ∈ n3SecureDomSet k r hr hk ↔
      (a ≠ ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) ∨
      (a = ⟨0, by omega⟩ ∧ b ≠ ⟨0, by omega⟩ ∧ c = b) ∨
      (a ≠ ⟨0, by omega⟩ ∧ ∃ (h1 : b ≠ ⟨0, by omega⟩) (h2 : c ≠ ⟨0, by omega⟩),
        (n3EvenSubgraph k r hr hk).Adj ⟨b, h1⟩ ⟨c, h2⟩) ∨
      (a = ⟨0, by omega⟩ ∧ (n3ZeroSubgraph k r hr hk).Adj b c) ∨
      (Even r ∧ a = ⟨0, by omega⟩ ∧ b = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩) := by
  simpa using mem_n3SecureDomSet k r hr hk ![a, b, c]

private theorem cliqueCount_n3SecureDomSet_eq_card_filter (k r : ℕ) (hr : 1 ≤ r)
    (hk : k = 2 * r + 1) (u : Fin 2 → Fin k) :
    cliqueCount k 2 (n3SecureDomSet k r hr hk) u =
      (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk).card := by
  rw [cliqueCount_def]
  let φ : Fin k ↪ (Fin 3 → Fin k) :=
    ⟨fun c ↦ ![u 0, u 1, c], fun c₁ c₂ h ↦ congrFun h 2⟩
  have hEq : n3SecureDomSet k r hr hk ∩ terminalClique k 2 u =
      (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk).map φ := by
    ext x
    rw [Finset.mem_inter, mem_terminalClique_iff, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
    constructor
    · rintro ⟨hxD, hxinit⟩
      refine ⟨x 2, ?_, ?_⟩
      · have hxu : ![u 0, u 1, x 2] = x := by rw [← hxinit]; ext t; fin_cases t <;> rfl
        rwa [hxu]
      · rw [← hxinit]; ext t; fin_cases t <;> rfl
    · rintro ⟨c, hcD, rfl⟩
      exact ⟨hcD, (init_vec3 (u 0) (u 1) c).trans (fin2_eq u).symm⟩
  rw [hEq, Finset.card_map]

private theorem mem_freeCliques_n3SecureDomSet (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1)
    (u : Fin 2 → Fin k) :
    u ∈ freeCliques k 2 (n3SecureDomSet k r hr hk) ↔
      u 0 ≠ ⟨0, by omega⟩ ∧ u 1 = ⟨0, by omega⟩ := by
  rw [mem_freeCliques, cliqueCount_n3SecureDomSet_eq_card_filter, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  let z : Fin k := ⟨0, by omega⟩
  constructor
  · intro hnot
    by_contra hneg
    have hcases : (u 0 ≠ z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 = z) := by
      by_cases h0 : u 0 = z <;> by_cases h1 : u 1 = z <;> tauto
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hnot z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_n3SecureDomSet_vec3 k r hr hk (u 0) (u 1) z).mpr (Or.inl ⟨h0, h1, rfl⟩)⟩)
    · exact hnot (u 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_n3SecureDomSet_vec3 k r hr hk (u 0) (u 1) (u 1)).mpr
          (Or.inr (Or.inl ⟨h0, h1, rfl⟩))⟩)
    · by_cases hev : Even r
      · exact hnot z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_n3SecureDomSet_vec3 k r hr hk (u 0) (u 1) z).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨hev, h0, h1, rfl⟩))))⟩)
      · obtain ⟨hlf, _, hdeg⟩ := n3ZeroSubgraph_spec k r hr hk
        let _ := hlf
        simp only [hev, ↓reduceIte] at hdeg
        have hpos : 0 < ((n3ZeroSubgraph k r hr hk).neighborFinset z).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        rw [SimpleGraph.mem_neighborFinset] at hc
        exact hnot c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_n3SecureDomSet_vec3 k r hr hk (u 0) (u 1) c).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1 ▸ hc⟩))))⟩)
  · rintro ⟨h0, h1⟩ c hc
    rw [Finset.mem_filter, mem_n3SecureDomSet_vec3] at hc
    rcases hc.2 with ⟨-, hb, -⟩ | ⟨ha, -⟩ | ⟨-, hb, -⟩ | ⟨ha, -⟩ | ⟨-, ha, -⟩
    · exact hb h1
    · exact h0 ha
    · exact hb h1
    · exact h0 ha
    · exact h0 ha

private theorem cliqueCount_n3SecureDomSet_of_not_free (k r : ℕ) (hr : 1 ≤ r)
    (hk : k = 2 * r + 1) {u : Fin 2 → Fin k}
    (hu : u ∉ freeCliques k 2 (n3SecureDomSet k r hr hk)) :
    cliqueCount k 2 (n3SecureDomSet k r hr hk) u = r + 1 := by
  rw [mem_freeCliques_n3SecureDomSet] at hu
  rw [cliqueCount_n3SecureDomSet_eq_card_filter]
  let z : Fin k := ⟨0, by omega⟩
  have hcases : (u 0 ≠ z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 = z) := by
    by_cases h0 : u 0 = z <;> by_cases h1 : u 1 = z <;> tauto
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨hlf, hreg⟩ := n3EvenSubgraph_spec k r hr hk
    let _ := hlf
    let ι : { j : Fin k // j ≠ z } ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
    have hfilt :
        (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk) =
          insert z (((n3EvenSubgraph k r hr hk).neighborFinset ⟨u 1, h1⟩).map ι) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_n3SecureDomSet_vec3,
        Finset.mem_insert, Finset.mem_map, SimpleGraph.mem_neighborFinset,
        Function.Embedding.coeFn_mk, ι]
      constructor
      · rintro (⟨-, -, hc⟩ | ⟨ha, -⟩ | ⟨-, hb, hc, hadj⟩ | ⟨ha, -⟩ | ⟨-, ha, -⟩)
        · exact Or.inl hc
        · exact absurd ha h0
        · exact Or.inr ⟨⟨c, hc⟩, hadj, rfl⟩
        · exact absurd ha h0
        · exact absurd ha h0
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨h0, h1, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, y.2, hy⟩))
    have hz_not : z ∉ ((n3EvenSubgraph k r hr hk).neighborFinset ⟨u 1, h1⟩).map ι := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, ι]
      rintro ⟨y, -, hy⟩; exact y.2 hy
    rw [hfilt, Finset.card_insert_of_notMem hz_not, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, hreg ⟨u 1, h1⟩]
  · obtain ⟨hlf, hdeg_ne, _⟩ := n3ZeroSubgraph_spec k r hr hk
    let _ := hlf
    have hfilt :
        (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk) =
          insert (u 1) ((n3ZeroSubgraph k r hr hk).neighborFinset (u 1)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_n3SecureDomSet_vec3,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨ha, -⟩ | ⟨-, -, hc⟩ | ⟨ha, -⟩ | ⟨-, hadj⟩ | ⟨-, -, hb, -⟩)
        · exact absurd h0 ha
        · exact Or.inl hc
        · exact absurd h0 ha
        · exact Or.inr hadj
        · exact absurd hb h1
      · rintro (rfl | hadj)
        · exact Or.inr (Or.inl ⟨h0, h1, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hadj⟩)))
    rw [hfilt, Finset.card_insert_of_notMem
      ((n3ZeroSubgraph k r hr hk).notMem_neighborFinset_self (u 1)),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_ne (u 1) h1]
  · obtain ⟨hlf, _, hdeg0⟩ := n3ZeroSubgraph_spec k r hr hk
    let _ := hlf
    by_cases hev : Even r
    · have hfilt :
          (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk) =
            insert z ((n3ZeroSubgraph k r hr hk).neighborFinset z) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_n3SecureDomSet_vec3,
          Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨ha, -⟩ | ⟨-, hb, -⟩ | ⟨ha, -⟩ | ⟨-, hadj⟩ | ⟨-, -, -, hc⟩)
          · exact absurd h0 ha
          · exact absurd h1 hb
          · exact absurd h0 ha
          · exact Or.inr (h1 ▸ hadj)
          · exact Or.inl hc
        · rintro (rfl | hadj)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hev, h0, h1, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1 ▸ hadj⟩)))
      simp only [hev, ↓reduceIte] at hdeg0
      rw [hfilt, Finset.card_insert_of_notMem
        ((n3ZeroSubgraph k r hr hk).notMem_neighborFinset_self z),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg0]
    · have hfilt :
          (Finset.univ.filter fun c : Fin k ↦ ![u 0, u 1, c] ∈ n3SecureDomSet k r hr hk) =
            (n3ZeroSubgraph k r hr hk).neighborFinset z := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_n3SecureDomSet_vec3,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨ha, -⟩ | ⟨-, hb, -⟩ | ⟨ha, -⟩ | ⟨-, hadj⟩ | ⟨hre, -⟩)
          · exact absurd h0 ha
          · exact absurd h1 hb
          · exact absurd h0 ha
          · exact h1 ▸ hadj
          · exact absurd hre hev
        · intro hadj; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1 ▸ hadj⟩)))
      simp only [hev, ↓reduceIte] at hdeg0
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hdeg0]

/-- The set `n3SecureDomSet k r hr hk` is dominating in `sierpinskiGraph k 3`. -/
theorem n3SecureDomSet_isDominatingSet (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    (sierpinskiGraph k 3).IsDominatingSet (n3SecureDomSet k r hr hk : Set (Fin 3 → Fin k)) := by
  intro x hxD
  rw [Finset.mem_coe] at hxD
  let u := Fin.init x
  by_cases hu : u ∈ freeCliques k 2 (n3SecureDomSet k r hr hk)
  · rw [mem_freeCliques_n3SecureDomSet] at hu
    have h0 : x 0 ≠ ⟨0, by omega⟩ := hu.1
    have h1 : x 1 = ⟨0, by omega⟩ := hu.2
    let z : Fin k := ⟨0, by omega⟩
    by_cases h2 : x 2 = z
    · refine ⟨![z, x 0, x 0], ?_, ?_⟩
      · rw [Finset.mem_coe, mem_n3SecureDomSet_vec3]; exact Or.inr (Or.inl ⟨rfl, h0, rfl⟩)
      · rw [fin3_eq x, h1, h2]; exact sierpinskiGraph3_adj_top (x 0) z h0
    · refine ⟨![x 0, x 2, z], ?_, ?_⟩
      · rw [Finset.mem_coe, mem_n3SecureDomSet_vec3]; exact Or.inl ⟨h0, h2, rfl⟩
      · rw [fin3_eq x, h1]; exact sierpinskiGraph3_adj_mid (x 0) z (x 2) (Ne.symm h2)
  · obtain ⟨y, hy⟩ := exists_mem_inter_of_not_mem_freeCliques hu
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_coe.mpr hy.1, ?_⟩
    exact terminalClique_isClique k 2 u (by simp [u]) hy.2 (fun heq ↦ hxD (heq ▸ hy.1))

private theorem outUnselectedCount_n3SecureDomSet_le_one (k r : ℕ) (hr : 1 ≤ r)
    (hk : k = 2 * r + 1) {u : Fin 2 → Fin k}
    (hu : u ∉ freeCliques k 2 (n3SecureDomSet k r hr hk)) :
    outUnselectedCount k 2 (n3SecureDomSet k r hr hk) u ≤ 1 := by
  rw [mem_freeCliques_n3SecureDomSet] at hu
  rw [outUnselectedCount_def]
  let z : Fin k := ⟨0, by omega⟩
  have hmem_sub : ∀ x ∈ outUnselectedSet k 2 (n3SecureDomSet k r hr hk) u,
      (u 0 ≠ z ∧ u 1 ≠ z ∧ x = ![u 0, u 1, z]) ∨
      (u 0 = z ∧ u 1 ≠ z ∧ x = ![z, u 1, u 1]) := by
    intro x hxB
    obtain ⟨hxD, hxQ, hx_ne, houtD⟩ := (mem_outUnselectedSet k 2 _ u x).mp hxB
    have hinit : Fin.init x = u := (mem_terminalClique_iff k 2 u x).mp hxQ
    have hx0 : x 0 = u 0 := by simpa [Fin.init_def] using congrFun hinit 0
    have hx1 : x 1 = u 1 := by simpa [Fin.init_def] using congrFun hinit 1
    rw [mem_n3SecureDomSet] at hxD
    rcases hxD with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, hadj⟩ | ⟨h0, hadj⟩ |
        ⟨_, h0, h1, h2⟩
    · refine Or.inl ⟨hx0 ▸ h0, hx1 ▸ h1, ?_⟩; rw [fin3_eq x, hx0, hx1, h2]
    · refine Or.inr ⟨hx0 ▸ h0, hx1 ▸ h1, ?_⟩; rw [fin3_eq x, h0, hx1, h2, hx1]
    · exfalso; apply houtD
      have hne12 : x 1 ≠ x 2 := fun h ↦
        (n3EvenSubgraph k r hr hk).ne_of_adj hadj (Subtype.ext h)
      rw [outNeighbor_vec3_mid hne12 hx_ne, mem_n3SecureDomSet_vec3]
      exact Or.inr (Or.inr (Or.inl ⟨h0, h2, h1, hadj.symm⟩))
    · exfalso; apply houtD
      have hne12 : x 1 ≠ x 2 := (n3ZeroSubgraph k r hr hk).ne_of_adj hadj
      rw [outNeighbor_vec3_mid hne12 hx_ne, mem_n3SecureDomSet_vec3]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hadj.symm⟩)))
    · exfalso; apply hx_ne
      refine (isExtremeVertex_iff k 3 x).mpr ⟨z, ?_⟩
      rw [fin3_eq x, h0, h1, h2]; ext t; fin_cases t <;> simp [z]
  have hcases : (u 0 ≠ z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 ≠ z) ∨ (u 0 = z ∧ u 1 = z) := by
    by_cases h0 : u 0 = z <;> by_cases h1 : u 1 = z <;> tauto
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hsub : outUnselectedSet k 2 (n3SecureDomSet k r hr hk) u ⊆ {![u 0, u 1, z]} := by
      intro x hx; rw [Finset.mem_singleton]
      exact (hmem_sub x hx).elim (fun h ↦ h.2.2) (fun h ↦ absurd h.1 h0)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  · have hsub : outUnselectedSet k 2 (n3SecureDomSet k r hr hk) u ⊆ {![z, u 1, u 1]} := by
      intro x hx; rw [Finset.mem_singleton]
      exact (hmem_sub x hx).elim (fun h ↦ absurd h0 h.1) (fun h ↦ h.2.2)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  · have hempty : outUnselectedSet k 2 (n3SecureDomSet k r hr hk) u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact (hmem_sub x hx).elim (fun h ↦ h.2.1 h1) (fun h ↦ h.2.1 h1)
    rw [hempty, Finset.card_empty]; exact Nat.zero_le 1

/-- The set `n3SecureDomSet k r hr hk` is a secure dominating set of `sierpinskiGraph k 3`. -/
theorem n3SecureDomSet_isSecureDominatingSet (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    (sierpinskiGraph k 3).IsSecureDominatingSet
      (n3SecureDomSet k r hr hk : Set (Fin 3 → Fin k)) := by
  refine prop_suff_high hk (n3SecureDomSet_isDominatingSet k r hr hk) fun u hu ↦ ?_
  have hsu := cliqueCount_n3SecureDomSet_of_not_free k r hr hk hu
  have hbu := outUnselectedCount_n3SecureDomSet_le_one k r hr hk hu
  refine ⟨by omega, ?_⟩; rw [cliqueCapacity_def, hsu]; omega

/-- The cardinality of `n3SecureDomSet k r hr hk` is `(k ^ 3 + 1) / 2`. -/
theorem n3SecureDomSet_card (k r : ℕ) (hr : 1 ≤ r) (hk : k = 2 * r + 1) :
    (n3SecureDomSet k r hr hk).card = (k ^ 3 + 1) / 2 := by
  have hsum := sum_cliqueCount_sdiff_freeCliques k 2 (n3SecureDomSet k r hr hk)
  have hterm : ∀ u ∈ Finset.univ \ freeCliques k 2 (n3SecureDomSet k r hr hk),
      cliqueCount k 2 (n3SecureDomSet k r hr hk) u = r + 1 := fun u hu ↦
    cliqueCount_n3SecureDomSet_of_not_free k r hr hk (Finset.mem_sdiff.mp hu).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hsum
  let z : Fin k := ⟨0, by omega⟩
  have hfree_eq : freeCliques k 2 (n3SecureDomSet k r hr hk) =
      (Finset.univ.filter (· ≠ z)).map ⟨fun i ↦ ![i, z], fun i j h ↦ congrFun h 0⟩ := by
    ext u
    rw [mem_freeCliques_n3SecureDomSet, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨u 0, h0, by rw [show z = u 1 from h1.symm]; exact (fin2_eq u).symm⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hi, rfl⟩⟩
  have hfree_card : (freeCliques k 2 (n3SecureDomSet k r hr hk)).card = k - 1 := by
    rw [hfree_eq, Finset.card_map]
    have h1 := Finset.card_filter_add_card_filter_not (fun i : Fin k ↦ i = z) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin, ne_eq] at h1 ⊢
    have h2 : (Finset.univ.filter (fun i : Fin k ↦ i = z)) = {z} := by ext i; simp
    rw [h2, Finset.card_singleton] at h1; omega
  have hsdiff_card : (Finset.univ \ freeCliques k 2 (n3SecureDomSet k r hr hk)).card =
      k ^ 2 - (k - 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, hfree_card]
  rw [hsdiff_card] at hsum
  have hmul : 2 * (n3SecureDomSet k r hr hk).card = k ^ 3 + 1 := by
    have hk_pow : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    have hle : k - 1 ≤ k ^ 2 := by omega
    have h1k : 1 ≤ k := by omega
    zify [hle, h1k] at hsum ⊢
    rw [← hsum, show (k : ℤ) = 2 * (r : ℤ) + 1 from by exact_mod_cast hk]
    ring
  omega

/-- When `r` is odd (`k ≡ 3 (mod 4)`), `n3SecureDomSet k r hr hk` contains no extreme vertices. -/
theorem n3SecureDomSet_noExtreme {k r : ℕ} (hr : 1 ≤ r) (hk : k = 2 * r + 1) (hodd : Odd r) :
    ∀ x ∈ n3SecureDomSet k r hr hk, ¬ IsExtremeVertex k 3 x := by
  intro x hx hex
  obtain ⟨m, rfl⟩ := (isExtremeVertex_iff k 3 x).mp hex
  rw [mem_n3SecureDomSet] at hx
  rcases hx with ⟨-, h1, h2⟩ | ⟨h0, h1, -⟩ | ⟨-, h1, h2, hadj⟩ | ⟨-, hadj⟩ | ⟨hev, -⟩
  · simp only [extremeVertex_apply] at h1 h2; exact h1 h2
  · simp only [extremeVertex_apply] at h0 h1; exact h1 h0
  · simp only [extremeVertex_apply] at hadj
    exact (n3EvenSubgraph k r hr hk).loopless.irrefl ⟨m, by simpa using h1⟩ hadj
  · simp only [extremeVertex_apply] at hadj
    exact (n3ZeroSubgraph k r hr hk).loopless.irrefl m hadj
  · exact Nat.not_odd_iff_even.mpr hev hodd

/-! ### 3. Order-3 Secure Domination Number (`thm:n3`, `cor:n3-noextreme`) -/

/-- Theorem `thm:n3`: for every odd $k \ge 3$, $\gamma_s(S_k^3) = (k^3 + 1) / 2$. -/
theorem thm_n3 {k : ℕ} (hkodd : Odd k) (hk3 : 3 ≤ k) :
    (sierpinskiGraph k 3).secureDominationNumber = (k ^ 3 + 1) / 2 := by
  obtain ⟨r, hk⟩ := hkodd
  have hr : 1 ≤ r := by omega
  refine le_antisymm ?_ ?_
  · have hsec := n3SecureDomSet_isSecureDominatingSet k r hr hk
    have hcard := n3SecureDomSet_card k r hr hk
    exact ((sierpinskiGraph k 3).secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq
      hcard
  · have hhalf := lem_half (sierpinskiGraph k 3)
    simpa [Fintype.card_fun, Fintype.card_fin] using hhalf

/-- Corollary `cor:n3-noextreme`: if $k \equiv 3 \pmod 4$ (so `k ≥ 3`), then $S_k^3$ admits a
minimum secure dominating set containing no extreme vertices. -/
theorem cor_n3_noextreme {k : ℕ} (hkmod : k % 4 = 3) :
    ∃ D : Finset (Fin 3 → Fin k),
      (sierpinskiGraph k 3).IsSecureDominatingSet (D : Set (Fin 3 → Fin k)) ∧
      D.card = (sierpinskiGraph k 3).secureDominationNumber ∧
      ∀ x ∈ D, ¬ IsExtremeVertex k 3 x := by
  let r := (k - 1) / 2
  have hk : k = 2 * r + 1 := by omega
  have hr : 1 ≤ r := by omega
  have hr_odd : Odd r := ⟨(k - 3) / 4, by omega⟩
  have hk_odd : Odd k := ⟨r, hk⟩
  have hk3 : 3 ≤ k := by omega
  refine ⟨n3SecureDomSet k r hr hk, n3SecureDomSet_isSecureDominatingSet k r hr hk, ?_,
    n3SecureDomSet_noExtreme hr hk hr_odd⟩
  rw [n3SecureDomSet_card k r hr hk, thm_n3 hk_odd hk3]

end Papers.arxiv_2610_28222
