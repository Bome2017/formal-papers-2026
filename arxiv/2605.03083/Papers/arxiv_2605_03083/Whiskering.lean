module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2605_03083.Basic

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Graph Whiskering and Cyclic Sieving Extension Theorems

This module formalizes under standard Lean axioms the cyclic sieving extension theorems of White
for the whiskering construction $w(G)$ (represented on the canonical unit-leaf corona carrier
`SimpleGraph.coronaK1` on `V ⊕ V`) and its split independent-set decomposition
$\mathcal{I}_{j, k - j}(w(G))$:

1. **Whiskering actions and functoriality (`SimpleGraph.coronaK1`)**: establishes functoriality of
   `G.coronaK1` under graph isomorphisms (`coronaK1IsoOfIso`), induced graph actions
   (`instIsIsometricActionCoronaK1`), and freeness of sum actions (`instIsCancelSMulSum`).
2. **Split independent sets (`whiskerSplitIndepSet`)**: defines the class
   $\mathcal{I}_{j, k - j}(w(G))$ of $k$-independent sets of `G.coronaK1` meeting the original
   vertex set $V$ in exactly $j$ vertices (without vertex-decidability hypotheses), endows it with
   the induced group action, and establishes its unique `Finset.disjUnion` fiber decomposition over
   `G.indepSetSet j`.
3. **Whiskering CSP extension theorems and scalar cardinality corollaries**: proves the split
   whiskering cyclic sieving theorem (`exhibitsCSP_whiskerSplitIndepSet`), the main whiskering
   cyclic sieving theorem (`exhibitsCSP_coronaK1`), the $q = 1$ independent-set counting
   identity (`card_coronaK1_indepSetSet`), and a concrete benchmark instantiation on
   whiskered edgeless graphs over `Fin n`.

## Main declarations

* **Whiskering functoriality and actions**: `Papers.arxiv_2605_03083.coronaK1IsoOfIso`,
  `Papers.arxiv_2605_03083.instIsIsometricActionCoronaK1`,
  `Papers.arxiv_2605_03083.instIsCancelSMulSum`.
* **Split independent sets and fiber decomposition**:
  `Papers.arxiv_2605_03083.whiskerSplitIndepSet`,
  `Papers.arxiv_2605_03083.whiskerSplitIndepSet_def`,
  `Papers.arxiv_2605_03083.mem_whiskerSplitIndepSet_iff`,
  `Papers.arxiv_2605_03083.instMulActionWhiskerSplitIndepSet`,
  `Papers.arxiv_2605_03083.val_smul_whiskerSplitIndepSet`,
  `Papers.arxiv_2605_03083.isEmpty_whiskerSplitIndepSet_of_lt`,
  `Papers.arxiv_2605_03083.existsUnique_whiskerSplitIndepSet_decomp`,
  `Papers.arxiv_2605_03083.whiskerSplitEquivSigma`,
  `Papers.arxiv_2605_03083.whiskerIndepSetSigmaEquiv`.
* **Whiskering CSP theorems and cardinality corollaries**:
  `Papers.arxiv_2605_03083.exhibitsCSP_whiskerSplitIndepSet`,
  `Papers.arxiv_2605_03083.exhibitsCSP_coronaK1`,
  `Papers.arxiv_2605_03083.card_whiskerSplitIndepSet`,
  `Papers.arxiv_2605_03083.card_coronaK1_indepSetSet`,
  `Papers.arxiv_2605_03083.eval_one_coronaK1_poly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_coronaK1_fin_bot`,
  `Papers.arxiv_2605_03083.card_coronaK1_fin_bot`.

## Source correspondence

Corresponds to `arxiv.tex`:

* Section 1, lines 371–375 (whiskering $w(G)$ on `G.coronaK1` and extended group action):
  `coronaK1IsoOfIso`, `instIsIsometricActionCoronaK1`, `instIsCancelSMulSum`.
* Section 1, lines 378–382 (`\label{thm:whisker}`, main whiskering CSP theorem, generalized to
  all `k : ℕ`): `exhibitsCSP_coronaK1`, `card_coronaK1_indepSetSet`.
* Section 3, lines 530–662 (`\label{sec:whisker}`, split independent sets
  $\mathcal{I}_{j, k - j}(w(G))$ and split whiskering CSP theorem, generalized to all
  `j ≤ k : ℕ`): `whiskerSplitIndepSet`, `existsUnique_whiskerSplitIndepSet_decomp`,
  `whiskerSplitEquivSigma`, `exhibitsCSP_whiskerSplitIndepSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Whiskering (`SimpleGraph.coronaK1`) Functoriality and Induced Actions -/

/-- Functorial isomorphism `G.coronaK1 ≃g H.coronaK1` induced by a graph isomorphism
`e : G ≃g H`. -/
def coronaK1IsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.coronaK1 ≃g H.coronaK1 where
  toEquiv := Equiv.sumCongr e.toEquiv e.toEquiv
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact e.map_adj_iff
    · simp [e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · simp

/-- Action of `coronaK1IsoOfIso e` on original vertices `Sum.inl v`. -/
@[simp, grind =]
lemma coronaK1IsoOfIso_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    coronaK1IsoOfIso e (Sum.inl v) = Sum.inl (e v) :=
  rfl

/-- Action of `coronaK1IsoOfIso e` on pendant vertices `Sum.inr v`. -/
@[simp, grind =]
lemma coronaK1IsoOfIso_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    coronaK1IsoOfIso e (Sum.inr v) = Sum.inr (e v) :=
  rfl

/-- Action of `(coronaK1IsoOfIso e).symm` on original vertices `Sum.inl w`. -/
@[simp, grind =]
lemma coronaK1IsoOfIso_symm_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) :
    (coronaK1IsoOfIso e).symm (Sum.inl w) = Sum.inl (e.symm w) :=
  rfl

/-- Action of `(coronaK1IsoOfIso e).symm` on pendant vertices `Sum.inr w`. -/
@[simp, grind =]
lemma coronaK1IsoOfIso_symm_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) :
    (coronaK1IsoOfIso e).symm (Sum.inr w) = Sum.inr (e.symm w) :=
  rfl

/-- Extending a graph action of `C` on `G` componentwise to `V ⊕ V` preserves adjacency in
`G.coronaK1`. -/
scoped instance instIsIsometricActionCoronaK1 {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] : G.coronaK1.IsIsometricAction C where
  adj_smul_iff g {x y} := by
    rcases x with u | u <;> rcases y with v | v
    · simp only [Sum.smul_inl, SimpleGraph.coronaK1_adj_inl_inl, SimpleGraph.adj_smul]
    · simp only [Sum.smul_inl, Sum.smul_inr, SimpleGraph.coronaK1_adj_inl_inr, smul_left_cancel_iff]
    · simp only [Sum.smul_inr, Sum.smul_inl, SimpleGraph.coronaK1_adj_inr_inl, smul_left_cancel_iff]
    · simp only [Sum.smul_inr, SimpleGraph.not_coronaK1_adj_inr_inr]

/-- Componentwise action of `C` on a disjoint union `X ⊕ Y` is free whenever the actions on
`X` and `Y` are free. -/
scoped instance instIsCancelSMulSum {C X Y : Type*} [Group C] [MulAction C X] [MulAction C Y]
    [IsCancelSMul C X] [IsCancelSMul C Y] : IsCancelSMul C (X ⊕ Y) :=
  isCancelSMul_of_smul_eq_self fun g z hgz ↦ by
    rcases z with x | y
    · rw [Sum.smul_inl, Sum.inl.injEq] at hgz
      exact IsCancelSMul.eq_one_of_smul hgz
    · rw [Sum.smul_inr, Sum.inr.injEq] at hgz
      exact IsCancelSMul.eq_one_of_smul hgz

/-! ### 2. Split Independent Sets $\mathcal{I}_{j, k - j}(w(G))$ and Fiber Decomposition -/

/-- The collection $\mathcal{I}_{j, k - j}(w(G))$ of $k$-independent sets of `G.coronaK1`
containing exactly `j` original vertices `Sum.inl v`, defined without `[DecidableEq V]`. -/
def whiskerSplitIndepSet {V : Type*} (G : SimpleGraph V) (j k : ℕ) : Set (Finset (V ⊕ V)) :=
  {S | G.coronaK1.IsNIndepSet k S ∧
    (S.preimage Sum.inl Sum.inl_injective.injOn).card = j}

/-- Explicit unfolding of `whiskerSplitIndepSet`. -/
lemma whiskerSplitIndepSet_def {V : Type*} (G : SimpleGraph V) (j k : ℕ) :
    whiskerSplitIndepSet G j k =
      {S | G.coronaK1.IsNIndepSet k S ∧
        (S.preimage Sum.inl Sum.inl_injective.injOn).card = j} :=
  rfl

/-- Membership characterization for `whiskerSplitIndepSet`. -/
@[simp, grind =]
lemma mem_whiskerSplitIndepSet_iff {V : Type*} (G : SimpleGraph V) (j k : ℕ)
    (S : Finset (V ⊕ V)) :
    S ∈ whiskerSplitIndepSet G j k ↔
      G.coronaK1.IsNIndepSet k S ∧
        (S.preimage Sum.inl Sum.inl_injective.injOn).card = j :=
  Iff.rfl

/-- For a finite vertex type `V`, `↥(whiskerSplitIndepSet G j k)` is finite. -/
scoped instance finite_whiskerSplitIndepSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (j k : ℕ) : Finite ↥(whiskerSplitIndepSet G j k) :=
  Subtype.finite

private lemma preimage_inl_map_smul {C V : Type*} [Group C] [MulAction C V]
    (g : C) (S : Finset (V ⊕ V)) :
    (S.map (MulAction.toPerm g).toEmbedding).preimage Sum.inl Sum.inl_injective.injOn =
      (S.preimage Sum.inl Sum.inl_injective.injOn).map (MulAction.toPerm g).toEmbedding := by
  ext v
  simp only [Finset.mem_preimage, Finset.mem_map_equiv]
  change (g⁻¹ • Sum.inl v) ∈ S ↔ Sum.inl (g⁻¹ • v) ∈ S
  rw [Sum.smul_inl]

/-- Induced scalar multiplication of `C` on split independent sets
`↥(whiskerSplitIndepSet G j k)`. -/
scoped instance instSMulWhiskerSplitIndepSet {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (j k : ℕ) :
    SMul C ↥(whiskerSplitIndepSet G j k) where
  smul g S := ⟨S.1.map (MulAction.toPerm g).toEmbedding,
    ⟨⟨by
        intro x' hx' y' hy' hne
        rcases Finset.mem_map.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp hy' with ⟨y, hy, rfl⟩
        have hxy : x ≠ y := fun h ↦ hne (congrArg (MulAction.toPerm g).toEmbedding h)
        change ¬ G.coronaK1.Adj (g • x) (g • y)
        rw [SimpleGraph.adj_smul (Γ := G.coronaK1) g]
        exact S.2.1.isIndepSet hx hy hxy,
      by rw [Finset.card_map, S.2.1.card_eq]⟩,
    by rw [preimage_inl_map_smul, Finset.card_map, S.2.2]⟩⟩

/-- Underlying `Finset (V ⊕ V)` of `g • S` for `S : ↥(whiskerSplitIndepSet G j k)`. -/
@[simp, grind =]
theorem val_smul_whiskerSplitIndepSet {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (g : C)
    (S : ↥(whiskerSplitIndepSet G j k)) :
    ((g • S : ↥(whiskerSplitIndepSet G j k)) : Finset (V ⊕ V)) =
      (S : Finset (V ⊕ V)).map (MulAction.toPerm g).toEmbedding :=
  rfl

/-- A group action on `G` induces a `MulAction` on `↥(whiskerSplitIndepSet G j k)`. -/
scoped instance instMulActionWhiskerSplitIndepSet {C V : Type*} [Group C] [MulAction C V]
    (G : SimpleGraph V) [G.IsIsometricAction C] (j k : ℕ) :
    MulAction C ↥(whiskerSplitIndepSet G j k) where
  one_smul S := by
    apply Subtype.ext
    ext x
    simp [val_smul_whiskerSplitIndepSet]
  mul_smul g₁ g₂ S := by
    apply Subtype.ext
    ext x
    simp [val_smul_whiskerSplitIndepSet, mul_smul]

/-- Membership of `x : V ⊕ V` in `g • S` for `S : ↥(whiskerSplitIndepSet G j k)`. -/
theorem mem_smul_whiskerSplitIndepSet_iff {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (g : C)
    (S : ↥(whiskerSplitIndepSet G j k)) (x : V ⊕ V) :
    x ∈ ((g • S : ↥(whiskerSplitIndepSet G j k)) : Finset (V ⊕ V)) ↔
      g⁻¹ • x ∈ (S : Finset (V ⊕ V)) := by
  rw [val_smul_whiskerSplitIndepSet, Finset.mem_map_equiv]
  rfl

/-- Multiplying both vertex and split independent set by `g` preserves membership. -/
@[grind =]
theorem smul_mem_smul_whiskerSplitIndepSet_iff {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (g : C)
    (S : ↥(whiskerSplitIndepSet G j k)) (x : V ⊕ V) :
    g • x ∈ ((g • S : ↥(whiskerSplitIndepSet G j k)) : Finset (V ⊕ V)) ↔
      x ∈ (S : Finset (V ⊕ V)) := by
  rw [mem_smul_whiskerSplitIndepSet_iff, inv_smul_smul]

/-- When `k < j`, `↥(whiskerSplitIndepSet G j k)` is empty. -/
theorem isEmpty_whiskerSplitIndepSet_of_lt {V : Type*} (G : SimpleGraph V) {j k : ℕ}
    (hkj : k < j) : IsEmpty ↥(whiskerSplitIndepSet G j k) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
  have hle : (S.preimage Sum.inl Sum.inl_injective.injOn).card ≤ S.card :=
    Finset.card_le_card_of_injOn Sum.inl (fun _ hv ↦ Finset.mem_preimage.mp hv)
      Sum.inl_injective.injOn
  rw [hS.2, hS.1.card_eq] at hle
  omega

/-- Images of `Finset V` under `Sum.inl` and `Sum.inr` are always disjoint. -/
lemma disjoint_map_inl_inr {V : Type*} (A B : Finset V) :
    Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩) (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, _, hba⟩
  cases hba

/-- Preimage under `Sum.inl` of `A.map inl ⊔ B.map inr` recovers `A`. -/
lemma preimage_inl_disjUnion_map {V : Type*} (A B : Finset V) :
    ((A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
      (disjoint_map_inl_inr A B)).preimage Sum.inl Sum.inl_injective.injOn = A := by
  ext v
  simp

/-- Preimage under `Sum.inr` of `A.map inl ⊔ B.map inr` recovers `B`. -/
lemma preimage_inr_disjUnion_map {V : Type*} (A B : Finset V) :
    ((A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
      (disjoint_map_inl_inr A B)).preimage Sum.inr Sum.inr_injective.injOn = B := by
  ext v
  simp

/-- Characterization of when `A.map inl ⊔ B.map inr` is a $k$-independent set of
`G.coronaK1`. -/
theorem isNIndepSet_coronaK1_disjUnion_iff {V : Type*} (G : SimpleGraph V) (A B : Finset V)
    (k : ℕ) :
    G.coronaK1.IsNIndepSet k
        ((A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
          (disjoint_map_inl_inr A B)) ↔
      G.IsIndepSet (A : Set V) ∧ Disjoint A B ∧ A.card + B.card = k := by
  constructor
  · intro hS
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv huv
      have huS : Sum.inl u ∈
          (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
            (disjoint_map_inl_inr A B) :=
        Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
      have hvS : Sum.inl v ∈
          (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
            (disjoint_map_inl_inr A B) :=
        Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
      exact hS.isIndepSet huS hvS (fun h ↦ huv (Sum.inl.inj h))
    · rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 : Sum.inl v ∈
          (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
            (disjoint_map_inl_inr A B) :=
        Finset.mem_disjUnion.mpr (Or.inl (Finset.mem_map.mpr ⟨v, hvA, rfl⟩))
      have h2 : Sum.inr v ∈
          (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
            (disjoint_map_inl_inr A B) :=
        Finset.mem_disjUnion.mpr (Or.inr (Finset.mem_map.mpr ⟨v, hvB, rfl⟩))
      exact hS.isIndepSet h1 h2 (by simp) rfl
    · have hc := hS.card_eq
      rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map] at hc
      exact hc
  · rintro ⟨hA, hdisj, hcard⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      rcases Finset.mem_disjUnion.mp hx with hxA | hxB <;>
        rcases Finset.mem_disjUnion.mp hy with hyA | hyB
      · rcases Finset.mem_map.mp hxA with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hyA with ⟨v, hv, rfl⟩
        exact hA hu hv (fun h ↦ hne (congrArg Sum.inl h))
      · rcases Finset.mem_map.mp hxA with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hyB with ⟨v, hv, rfl⟩
        change ¬ G.coronaK1.Adj (Sum.inl u) (Sum.inr v)
        rw [SimpleGraph.coronaK1_adj_inl_inr]
        intro huv
        subst huv
        exact (Finset.disjoint_left.mp hdisj) hu hv
      · rcases Finset.mem_map.mp hxB with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hyA with ⟨v, hv, rfl⟩
        change ¬ G.coronaK1.Adj (Sum.inr u) (Sum.inl v)
        rw [SimpleGraph.coronaK1_adj_inr_inl]
        intro huv
        subst huv
        exact (Finset.disjoint_left.mp hdisj) hv hu
      · rcases Finset.mem_map.mp hxB with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hyB with ⟨v, _, rfl⟩
        exact SimpleGraph.not_coronaK1_adj_inr_inr G u v
    · rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, hcard]

/-- Characterization of when `A.map inl ⊔ B.map inr` lies in `whiskerSplitIndepSet G j k`. -/
theorem mem_whiskerSplitIndepSet_disjUnion_iff {V : Type*} (G : SimpleGraph V) (A B : Finset V)
    (j k : ℕ) :
    (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (B.map ⟨Sum.inr, Sum.inr_injective⟩)
        (disjoint_map_inl_inr A B) ∈ whiskerSplitIndepSet G j k ↔
      A ∈ G.indepSetSet j ∧ Disjoint A B ∧ j + B.card = k := by
  rw [mem_whiskerSplitIndepSet_iff, isNIndepSet_coronaK1_disjUnion_iff,
    preimage_inl_disjUnion_map]
  constructor
  · rintro ⟨⟨hA, hdisj, hcard⟩, hAcard⟩
    exact ⟨⟨hA, hAcard⟩, hdisj, hAcard ▸ hcard⟩
  · rintro ⟨hA, hdisj, hcard⟩
    exact ⟨⟨hA.isIndepSet, hdisj, by rw [hA.card_eq, hcard]⟩, hA.card_eq⟩

private lemma decomp_preimage_eq {V : Type*} (S : Finset (V ⊕ V)) :
    S =
      ((S.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((S.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩)
        (disjoint_map_inl_inr _ _) := by
  ext x
  cases x <;> simp

/-- Existence and uniqueness of the split decomposition `S = A.map inl ⊔ B.map inr` for every
`S ∈ whiskerSplitIndepSet G j k`. -/
theorem existsUnique_whiskerSplitIndepSet_decomp {V : Type*} (G : SimpleGraph V) {j k : ℕ}
    {S : Finset (V ⊕ V)} (hS : S ∈ whiskerSplitIndepSet G j k) :
    ∃! p : Finset V × Finset V,
      p.1 ∈ G.indepSetSet j ∧ Disjoint p.1 p.2 ∧ p.2.card = k - j ∧
        S = (p.1.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
          (p.2.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr p.1 p.2) := by
  let A := S.preimage Sum.inl Sum.inl_injective.injOn
  let B := S.preimage Sum.inr Sum.inr_injective.injOn
  have hdecomp :
      S = (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr A B) :=
    decomp_preimage_eq S
  have hmem : (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      (B.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr A B) ∈
        whiskerSplitIndepSet G j k :=
    hdecomp ▸ hS
  rw [mem_whiskerSplitIndepSet_disjUnion_iff] at hmem
  refine ⟨(A, B), ⟨hmem.1, hmem.2.1, Nat.eq_sub_of_add_eq' hmem.2.2, hdecomp⟩, ?_⟩
  rintro ⟨A', B'⟩ ⟨_, _, _, hS'⟩
  have hA' : A' = A := by
    rw [← preimage_inl_disjUnion_map A' B', ← hS']
  have hB' : B' = B := by
    rw [← preimage_inr_disjUnion_map A' B', ← hS']
  exact Prod.ext hA' hB'

/-- Finite-complement form of the unique split decomposition `B ⊆ Finset.univ \ A` when
`[Fintype V]` and `[DecidableEq V]` are available. -/
theorem existsUnique_whiskerSplitIndepSet_decomp_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {j k : ℕ} {S : Finset (V ⊕ V)} (hS : S ∈ whiskerSplitIndepSet G j k) :
    ∃! p : Finset V × Finset V,
      p.1 ∈ G.indepSetSet j ∧ p.2 ⊆ Finset.univ \ p.1 ∧ p.2.card = k - j ∧
        S = (p.1.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
          (p.2.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr p.1 p.2) := by
  have h := existsUnique_whiskerSplitIndepSet_decomp G hS
  have hsub (r : Finset V × Finset V) : r.2 ⊆ Finset.univ \ r.1 ↔ Disjoint r.1 r.2 := by
    rw [Finset.subset_sdiff, disjoint_comm, and_iff_right (Finset.subset_univ r.2)]
  refine h.imp ?_
  intro p hp
  exact ⟨⟨hp.1.1, (hsub p).mpr hp.1.2.1, hp.1.2.2⟩,
    fun q hq ↦ hp.2 q ⟨hq.1, (hsub q).mp hq.2.1, hq.2.2⟩⟩

/-- Existential characterization of `whiskerSplitIndepSet G j k` for `j ≤ k` via
`Finset.disjUnion`. -/
theorem mem_whiskerSplitIndepSet_iff_exists_disjUnion {V : Type*} (G : SimpleGraph V)
    {j k : ℕ} (hjk : j ≤ k) (S : Finset (V ⊕ V)) :
    S ∈ whiskerSplitIndepSet G j k ↔
      ∃ A B : Finset V,
        A ∈ G.indepSetSet j ∧ Disjoint A B ∧ B.card = k - j ∧
          S = (A.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
            (B.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr A B) := by
  constructor
  · intro hS
    obtain ⟨⟨A, B⟩, hAB, _⟩ := existsUnique_whiskerSplitIndepSet_decomp G hS
    exact ⟨A, B, hAB⟩
  · rintro ⟨A, B, hA, hdisj, hBcard, rfl⟩
    rw [mem_whiskerSplitIndepSet_disjUnion_iff]
    exact ⟨hA, hdisj, by omega⟩

/-- Canonical map sending `(A, B)` with `A : ↥(G.indepSetSet j)` and
`B : ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j))` to a split independent set
in `↥(whiskerSplitIndepSet G j k)`. -/
def whiskerSplitFromSigma {V : Type*} (G : SimpleGraph V) {j k : ℕ} (hjk : j ≤ k) :
    (Σ A : ↥(G.indepSetSet j),
      ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j))) →
      ↥(whiskerSplitIndepSet G j k)
  | ⟨A, B⟩ =>
    ⟨(A.1.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      ((B.1.map (Function.Embedding.subtype fun v ↦ v ∉ A.1)).map
        ⟨Sum.inr, Sum.inr_injective⟩)
      (disjoint_map_inl_inr _ _),
      by
        rw [mem_whiskerSplitIndepSet_disjUnion_iff]
        refine ⟨A.2, Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_, ?_⟩
        · rcases Finset.mem_map.mp hvB with ⟨u, _, rfl⟩
          exact u.2 hvA
        · rw [Finset.card_map, B.2.card_eq, Nat.add_sub_of_le hjk]⟩

private lemma bijective_whiskerSplitFromSigma {V : Type*} (G : SimpleGraph V) {j k : ℕ}
    (hjk : j ≤ k) : Function.Bijective (whiskerSplitFromSigma G hjk) := by
  constructor
  · rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ heq
    have hfin : (whiskerSplitFromSigma G hjk ⟨A₁, B₁⟩).1 =
        (whiskerSplitFromSigma G hjk ⟨A₂, B₂⟩).1 :=
      congrArg Subtype.val heq
    have hpre1 : A₁.1 = A₂.1 := by
      have h := congrArg (fun S : Finset (V ⊕ V) ↦
        S.preimage Sum.inl Sum.inl_injective.injOn) hfin
      dsimp only [whiskerSplitFromSigma] at h
      rwa [preimage_inl_disjUnion_map, preimage_inl_disjUnion_map] at h
    have hA : A₁ = A₂ := Subtype.ext hpre1
    rcases A₁ with ⟨A₁, hA₁⟩
    rcases A₂ with ⟨A₂, hA₂⟩
    cases hA
    congr 1
    apply Subtype.ext
    have hpre2 := congrArg (fun S : Finset (V ⊕ V) ↦
      S.preimage Sum.inr Sum.inr_injective.injOn) hfin
    dsimp only [whiskerSplitFromSigma] at hpre2
    rw [preimage_inr_disjUnion_map, preimage_inr_disjUnion_map] at hpre2
    exact Finset.map_injective (Function.Embedding.subtype _) hpre2
  · intro S
    classical
    obtain ⟨⟨A₀, B₀⟩, ⟨hA₀, hdisj, hB₀card, hdecomp⟩, _⟩ :=
      existsUnique_whiskerSplitIndepSet_decomp G S.2
    let B₁ : Finset {v : V // v ∉ A₀} := B₀.subtype fun v ↦ v ∉ A₀
    have hmap : B₁.map (Function.Embedding.subtype _) = B₀ := by
      rw [Finset.subtype_map, Finset.filter_true_of_mem]
      intro v hv hvA
      exact Finset.disjoint_left.mp hdisj hvA hv
    have hB₁ : (⊥ : SimpleGraph {v : V // v ∉ A₀}).IsNIndepSet (k - j) B₁ := by
      refine ⟨fun _ _ _ _ _ h ↦ h, ?_⟩
      rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hB₀card]
    refine ⟨⟨⟨A₀, hA₀⟩, ⟨B₁, hB₁⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [whiskerSplitFromSigma, hmap]
    exact hdecomp.symm

/-- Canonical fiber equivalence between `↥(whiskerSplitIndepSet G j k)` (for `j ≤ k`) and
pairs `(A, B)` with `A ∈ G.indepSetSet j` and `B` a `(k - j)`-subset of `{v : V // v ∉ A.1}`. -/
noncomputable def whiskerSplitEquivSigma {V : Type*} (G : SimpleGraph V) {j k : ℕ}
    (hjk : j ≤ k) :
    ↥(whiskerSplitIndepSet G j k) ≃
      Σ A : ↥(G.indepSetSet j),
        ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j)) :=
  (Equiv.ofBijective (whiskerSplitFromSigma G hjk)
    (by exact bijective_whiskerSplitFromSigma G hjk)).symm

@[simp, grind =]
lemma whiskerSplitEquivSigma_symm_apply {V : Type*} (G : SimpleGraph V) {j k : ℕ} (hjk : j ≤ k)
    (p : Σ A : ↥(G.indepSetSet j),
      ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j))) :
    (whiskerSplitEquivSigma G hjk).symm p = whiskerSplitFromSigma G hjk p :=
  rfl

/-- Partition of `↥(G.coronaK1.indepSetSet k)` into split independent sets indexed by
`j ∈ Finset.range (k + 1)`. -/
noncomputable def whiskerIndepSetSigmaEquiv {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (Σ j : ↥(Finset.range (k + 1)), ↥(whiskerSplitIndepSet G j.1 k)) ≃
      ↥(G.coronaK1.indepSetSet k) where
  toFun p := ⟨p.2.1, p.2.2.1⟩
  invFun S :=
    ⟨⟨(S.1.preimage Sum.inl Sum.inl_injective.injOn).card,
      by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hle : (S.1.preimage Sum.inl Sum.inl_injective.injOn).card ≤ S.1.card :=
          Finset.card_le_card_of_injOn Sum.inl (fun _ hv ↦ Finset.mem_preimage.mp hv)
            Sum.inl_injective.injOn
        simpa [S.2.card_eq] using hle⟩,
      ⟨S.1, S.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, ⟨S, hS₁, hS₂⟩⟩
    dsimp only at hS₂ ⊢
    cases hS₂
    rfl
  right_inv _ := rfl

/-- Equivariance of `whiskerIndepSetSigmaEquiv` under an action of `C` on `G`. -/
theorem whiskerIndepSetSigmaEquiv_smul {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] (k : ℕ) (g : C)
    (p : Σ j : ↥(Finset.range (k + 1)), ↥(whiskerSplitIndepSet G j.1 k)) :
    whiskerIndepSetSigmaEquiv G k (g • p) = g • whiskerIndepSetSigmaEquiv G k p := by
  rcases p with ⟨j, S⟩
  apply Subtype.ext
  rfl

/-! ### 3. Split and Main Whiskering CSP Theorems & Scalar Cardinality Corollaries -/

private lemma isInvariantPred_notMem_fixed {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j : ℕ} {g : C}
    (A : MulAction.fixedBy ↥(G.indepSetSet j) g) :
    IsInvariantPred (Subgroup.zpowers g) (fun v : V ↦ v ∉ (A.1 : Finset V)) := by
  refine ⟨fun h {v} hv hmem ↦ ?_⟩
  have hstab : Subgroup.zpowers g ≤ MulAction.stabilizer C A.1 :=
    Subgroup.zpowers_le.mpr A.2
  have hinv : ((h⁻¹ : Subgroup.zpowers g) : C) • A.1 = A.1 :=
    hstab (Subgroup.inv_mem _ h.2)
  have hh : ((h⁻¹ : Subgroup.zpowers g) : C) • ((h : C) • v) ∈
      (((h⁻¹ : Subgroup.zpowers g) : C) • A.1).1 :=
    (smul_mem_smul_indepSetSet_iff ((h⁻¹ : Subgroup.zpowers g) : C) A.1 ((h : C) • v)).mpr hmem
  rw [hinv, Subgroup.coe_inv, inv_smul_smul] at hh
  exact hv hh

private lemma preimage_inr_map_smul {C V : Type*} [Group C] [MulAction C V]
    (g : C) (S : Finset (V ⊕ V)) :
    (S.map (MulAction.toPerm g).toEmbedding).preimage Sum.inr Sum.inr_injective.injOn =
      (S.preimage Sum.inr Sum.inr_injective.injOn).map (MulAction.toPerm g).toEmbedding := by
  ext v
  simp only [Finset.mem_preimage, Finset.mem_map_equiv]
  change (g⁻¹ • Sum.inr v) ∈ S ↔ Sum.inr (g⁻¹ • v) ∈ S
  rw [Sum.smul_inr]

private noncomputable def fixedByWhiskerSplitFromSigma {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (hjk : j ≤ k) (g : C) :
    (Σ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
      let _ := isInvariantPred_notMem_fixed A
      MulAction.fixedBy
        ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j))
        (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g)) →
      MulAction.fixedBy ↥(whiskerSplitIndepSet G j k) g
  | ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ =>
    ⟨whiskerSplitFromSigma G hjk ⟨A, B⟩, by
      let _ := isInvariantPred_notMem_fixed (⟨A, hA⟩ : MulAction.fixedBy ↥(G.indepSetSet j) g)
      let T := whiskerSplitFromSigma G hjk ⟨A, B⟩
      have hinl :
          ((g • T : ↥(whiskerSplitIndepSet G j k)) : Finset (V ⊕ V)).preimage
              Sum.inl Sum.inl_injective.injOn =
            T.1.preimage Sum.inl Sum.inl_injective.injOn := by
        rw [val_smul_whiskerSplitIndepSet, preimage_inl_map_smul]
        dsimp only [T, whiskerSplitFromSigma]
        rw [preimage_inl_disjUnion_map]
        exact congrArg Subtype.val hA
      have hinr :
          ((g • T : ↥(whiskerSplitIndepSet G j k)) : Finset (V ⊕ V)).preimage
              Sum.inr Sum.inr_injective.injOn =
            T.1.preimage Sum.inr Sum.inr_injective.injOn := by
        rw [val_smul_whiskerSplitIndepSet, preimage_inr_map_smul]
        dsimp only [T, whiskerSplitFromSigma]
        rw [preimage_inr_disjUnion_map]
        ext v
        rw [Finset.mem_map_equiv]
        change g⁻¹ • v ∈ B.1.map (Function.Embedding.subtype _) ↔
          v ∈ B.1.map (Function.Embedding.subtype _)
        by_cases hvA : v ∈ A.1
        · have hginv : g⁻¹ • v ∈ A.1 := by
            have hm := (mem_smul_indepSetSet_iff g A v).mp
            rw [hA] at hm
            exact hm hvA
          constructor
          · intro h
            rcases Finset.mem_map.mp h with ⟨u, _, hu_eq⟩
            dsimp only [Function.Embedding.coe_subtype] at hu_eq
            exact absurd (hu_eq ▸ hginv) u.2
          · intro h
            rcases Finset.mem_map.mp h with ⟨u, _, hu_eq⟩
            dsimp only [Function.Embedding.coe_subtype] at hu_eq
            exact absurd (hu_eq ▸ hvA) u.2
        · have hginv : g⁻¹ • v ∉ A.1 :=
            (isInvariantPred_notMem_fixed
              (⟨A, hA⟩ : MulAction.fixedBy ↥(G.indepSetSet j) g)).smul_mem
              (⟨g, Subgroup.mem_zpowers g⟩⁻¹ : Subgroup.zpowers g) hvA
          have hmemB :
              (⟨v, hvA⟩ : {w : V // w ∉ A.1}) ∈
                ((⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) • B).1 ↔
                (⟨g⁻¹ • v, hginv⟩ : {w : V // w ∉ A.1}) ∈ B.1 := by
            rw [mem_smul_indepSetSet_iff]
            rfl
          rw [hB] at hmemB
          simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨w, hw, hweq, hwg⟩
            have h1 : (⟨g⁻¹ • v, hginv⟩ : {w : V // w ∉ A.1}) ∈ B.1 := by
              convert hweq using 1
              exact Subtype.ext hwg.symm
            exact ⟨v, hvA, hmemB.mpr h1, rfl⟩
          · rintro ⟨w, hw, hweq, hwv⟩
            have h1 : (⟨v, hvA⟩ : {w : V // w ∉ A.1}) ∈ B.1 := by
              convert hweq using 1
              exact Subtype.ext hwv.symm
            exact ⟨g⁻¹ • v, hginv, hmemB.mp h1, rfl⟩
      apply Subtype.ext
      rw [decomp_preimage_eq (g • T).1, decomp_preimage_eq T.1, hinl, hinr]⟩

private lemma bijective_fixedByWhiskerSplitFromSigma {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (hjk : j ≤ k) (g : C) :
    Function.Bijective (fixedByWhiskerSplitFromSigma (G := G) hjk g) := by
  constructor
  · rintro ⟨⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ ⟨⟨A₂, hA₂⟩, ⟨B₂, hB₂⟩⟩ heq
    have h1 :
        whiskerSplitFromSigma G hjk ⟨A₁, B₁⟩ = whiskerSplitFromSigma G hjk ⟨A₂, B₂⟩ :=
      congrArg Subtype.val heq
    have h2 := (bijective_whiskerSplitFromSigma G hjk).1 h1
    have hAeq : A₁ = A₂ := congrArg Sigma.fst h2
    subst hAeq
    have hBeq : B₁ = B₂ := eq_of_heq (Sigma.ext_iff.mp h2).2
    subst hBeq
    rfl
  · intro S
    obtain ⟨⟨A₀, B₀⟩, hSp⟩ := (bijective_whiskerSplitFromSigma G hjk).2 S.1
    have hpS : S.1.1 = (whiskerSplitFromSigma G hjk ⟨A₀, B₀⟩).1 :=
      congrArg Subtype.val hSp.symm
    have hgS : (g • S.1).1 = S.1.1 := congrArg Subtype.val S.2
    have hA₀ : g • A₀ = A₀ := by
      apply Subtype.ext
      have h1 := congrArg (fun T : Finset (V ⊕ V) ↦
        T.preimage Sum.inl Sum.inl_injective.injOn) hgS
      rw [val_smul_whiskerSplitIndepSet, preimage_inl_map_smul, hpS] at h1
      dsimp only [whiskerSplitFromSigma] at h1
      rwa [preimage_inl_disjUnion_map] at h1
    let A : MulAction.fixedBy ↥(G.indepSetSet j) g := ⟨A₀, hA₀⟩
    let _ := isInvariantPred_notMem_fixed A
    have hinr_eq :
        (B₀.1.map (Function.Embedding.subtype fun v ↦ v ∉ A₀.1)).map
            (MulAction.toPerm g).toEmbedding =
          B₀.1.map (Function.Embedding.subtype fun v ↦ v ∉ A₀.1) := by
      have h2 := congrArg (fun T : Finset (V ⊕ V) ↦
        T.preimage Sum.inr Sum.inr_injective.injOn) hgS
      rw [val_smul_whiskerSplitIndepSet, preimage_inr_map_smul, hpS] at h2
      dsimp only [whiskerSplitFromSigma] at h2
      rwa [preimage_inr_disjUnion_map] at h2
    have hB₀ :
        (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) • B₀ = B₀ := by
      apply Subtype.ext
      ext v
      have hginv : g⁻¹ • v.1 ∉ A₀.1 :=
        (isInvariantPred_notMem_fixed A).smul_mem
          (⟨g, Subgroup.mem_zpowers g⟩⁻¹ : Subgroup.zpowers g) v.2
      have hv_map :
          g⁻¹ • v.1 ∈ B₀.1.map (Function.Embedding.subtype fun w ↦ w ∉ A₀.1) ↔
            v.1 ∈ B₀.1.map (Function.Embedding.subtype fun w ↦ w ∉ A₀.1) := by
        have h := congrArg (fun T : Finset V ↦ v.1 ∈ T) hinr_eq
        simpa [Finset.mem_map_equiv] using h
      rw [mem_smul_indepSetSet_iff]
      have hL :
          ((⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g)⁻¹ • v ∈ B₀.1) ↔
            g⁻¹ • v.1 ∈ B₀.1.map (Function.Embedding.subtype fun w ↦ w ∉ A₀.1) := by
        simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · intro hv
          exact ⟨g⁻¹ • v.1, hginv, hv, rfl⟩
        · rintro ⟨w, hw, hwB, hweq⟩
          convert hwB using 1
          exact Subtype.ext hweq.symm
      have hR :
          v ∈ B₀.1 ↔
            v.1 ∈ B₀.1.map (Function.Embedding.subtype fun w ↦ w ∉ A₀.1) := by
        simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · intro hv
          exact ⟨v.1, v.2, hv, rfl⟩
        · rintro ⟨w, hw, hwB, hweq⟩
          convert hwB using 1
          exact Subtype.ext hweq.symm
      rw [hL, hv_map, ← hR]
    exact ⟨⟨A, ⟨B₀, hB₀⟩⟩, Subtype.ext hSp⟩

private noncomputable def fixedByWhiskerSplitEquivSigma {C V : Type*} [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] {j k : ℕ} (hjk : j ≤ k) (g : C) :
    MulAction.fixedBy ↥(whiskerSplitIndepSet G j k) g ≃
      Σ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
        let _ := isInvariantPred_notMem_fixed A
        MulAction.fixedBy
          ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j))
          (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) :=
  (Equiv.ofBijective (fixedByWhiskerSplitFromSigma (G := G) hjk g)
    (bijective_fixedByWhiskerSplitFromSigma hjk g)).symm

private lemma card_subtype_not_mem_finset {V : Type*} [Fintype V] (A : Finset V)
    [Fintype {v : V // v ∉ A}] :
    Fintype.card {v : V // v ∉ A} = Fintype.card V - A.card := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := {v : V // v ∉ A})]
  simp [Fintype.card_coe]

/-- Split whiskering cyclic sieving theorem: if a finite cyclic group `C` acts freely on `V` and
by graph automorphisms on `G`, and `(↥(G.indepSetSet j), C, fj)` exhibits the CSP, then for any
`k ≥ j`, `(↥(whiskerSplitIndepSet G j k), C, fj * polyQBinom ℂ (|V| - j) (k - j))` exhibits
the CSP. -/
theorem exhibitsCSP_whiskerSplitIndepSet {V C : Type*} [Fintype V] [Group C]
    [MulAction C V] [IsCancelSMul C V] {G : SimpleGraph V} [G.IsIsometricAction C]
    {j k : ℕ} (hjk : j ≤ k) {fj : Polynomial ℂ}
    (hfj : ExhibitsCSP ↥(G.indepSetSet j) C fj) :
    ExhibitsCSP ↥(whiskerSplitIndepSet G j k) C
      (fj * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)) := by
  have _ : IsCyclic C := hfj.1
  have _ : Finite C := hfj.2.1
  rw [exhibitsCSP_iff]
  intro g ω hω
  classical
  let H := Subgroup.zpowers g
  let g₀ : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hg₀_ord : orderOf g₀ = orderOf g :=
    (orderOf_injective H.subtype Subtype.coe_injective g₀).symm
  have hfix_fj : (Nat.card (MulAction.fixedBy ↥(G.indepSetSet j) g) : ℂ) = fj.eval ω :=
    hfj.2.2.2 g ω hω
  rw [Polynomial.eval_mul, ← hfix_fj]
  rw [Nat.card_congr (fixedByWhiskerSplitEquivSigma hjk g)]
  by_cases hne : Nonempty (MulAction.fixedBy ↥(G.indepSetSet j) g)
  · obtain ⟨A₀⟩ := hne
    let _ := isInvariantPred_notMem_fixed A₀
    have hV₀ : Fintype.card {v : V // v ∉ (A₀.1 : Finset V)} = Fintype.card V - j := by
      rw [card_subtype_not_mem_finset, A₀.1.2.card_eq]
    have hdvd : orderOf g ∣ Fintype.card V - j := by
      rw [← hV₀, ← hg₀_ord]
      exact orderOf_dvd_card_of_isCancelSMul (X := {v : V // v ∉ (A₀.1 : Finset V)}) g₀
    have hqbin :
        (QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)).eval ω =
          if orderOf g ∣ (k - j) then
            (Nat.choose ((Fintype.card V - j) / orderOf g) ((k - j) / orderOf g) : ℂ)
          else 0 :=
      eval_polyQBinom_primitiveRoot (k - j) (orderOf_pos g) hdvd hω
    let M : ℕ :=
      if orderOf g ∣ (k - j) then
        Nat.choose ((Fintype.card V - j) / orderOf g) ((k - j) / orderOf g)
      else 0
    have hfiber :
        ∀ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
          Nat.card (let _ := isInvariantPred_notMem_fixed A
            MulAction.fixedBy
              ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j)) g₀) =
            M := by
      intro A
      let _ := isInvariantPred_notMem_fixed A
      have hVA : Fintype.card {v : V // v ∉ (A.1 : Finset V)} = Fintype.card V - j := by
        rw [card_subtype_not_mem_finset, A.1.2.card_eq]
      rw [natCard_fixedBy_bot_indepSetSet_of_isCancelSMul H (k - j) g₀, hg₀_ord, hVA]
    have _ : Fintype (MulAction.fixedBy ↥(G.indepSetSet j) g) := Fintype.ofFinite _
    have _ : ∀ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
        Fintype (let _ := isInvariantPred_notMem_fixed A
          MulAction.fixedBy
            ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j)) g₀) :=
      fun _ ↦ Fintype.ofFinite _
    have hcard :
        Nat.card
            (Σ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
              let _ := isInvariantPred_notMem_fixed A
              MulAction.fixedBy
                ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j)) g₀) =
          Nat.card (MulAction.fixedBy ↥(G.indepSetSet j) g) * M := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hfiber]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    rw [hcard, Nat.cast_mul, hqbin]
    congr 1
    dsimp [M]
    split_ifs <;> simp
  · have hbot : IsEmpty (MulAction.fixedBy ↥(G.indepSetSet j) g) := not_nonempty_iff.mp hne
    have hsig :
        IsEmpty
          (Σ A : MulAction.fixedBy ↥(G.indepSetSet j) g,
            let _ := isInvariantPred_notMem_fixed A
            MulAction.fixedBy
              ↥((⊥ : SimpleGraph {v : V // v ∉ (A.1 : Finset V)}).indepSetSet (k - j)) g₀) :=
      ⟨fun ⟨A, _⟩ ↦ hbot.false A⟩
    simp

/-- Main whiskering cyclic sieving theorem: if a finite cyclic group `C` acts freely on `V` and
by graph automorphisms on `G`, and `(↥(G.indepSetSet j), C, f j)` exhibits the CSP for every
`j ≤ k`, then `(↥(G.coronaK1.indepSetSet k), C, ∑ j ∈ Finset.range (k + 1), f j *
polyQBinom ℂ (|V| - j) (k - j))` exhibits the CSP. -/
theorem exhibitsCSP_coronaK1 {V C : Type*} [Fintype V] [Group C] [IsCyclic C] [Finite C]
    [MulAction C V] [IsCancelSMul C V] {G : SimpleGraph V} [G.IsIsometricAction C]
    (k : ℕ) (f : ℕ → Polynomial ℂ)
    (hf : ∀ j ≤ k, ExhibitsCSP ↥(G.indepSetSet j) C (f j)) :
    ExhibitsCSP ↥(G.coronaK1.indepSetSet k) C
      (∑ j ∈ Finset.range (k + 1),
        f j * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)) := by
  have hsigma :
      ExhibitsCSP (Σ j : ↥(Finset.range (k + 1)), ↥(whiskerSplitIndepSet G j.1 k)) C
        (∑ j ∈ Finset.range (k + 1),
          f j * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)) :=
    ExhibitsCSP.sigma_finset (Finset.range (k + 1)) (fun j ↦ ↥(whiskerSplitIndepSet G j k))
      (fun j ↦ f j * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j))
      fun j hj ↦
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exhibitsCSP_whiskerSplitIndepSet hjk (hf j hjk)
  exact hsigma.congr (whiskerIndepSetSigmaEquiv G k) (whiskerIndepSetSigmaEquiv_smul k)

private lemma natCard_bot_indepSetSet (W : Type*) [Fintype W] (m : ℕ) :
    Nat.card ↥((⊥ : SimpleGraph W).indepSetSet m) = Nat.choose (Fintype.card W) m := by
  classical
  let e : ↥((⊥ : SimpleGraph W).indepSetSet m) ≃
      ↥((Finset.univ : Finset W).powersetCard m) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.card_eq⟩⟩
      invFun := fun S ↦ ⟨S.1, ⟨fun _ _ _ _ _ h ↦ h, (Finset.mem_powersetCard.mp S.2).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]

/-- Cardinality of split independent sets `↥(whiskerSplitIndepSet G j k)` for `j ≤ k`:
$|\mathcal{I}_{j, k - j}(w(G))| = |\mathcal{I}_j(G)| \binom{|V| - j}{k - j}$. -/
theorem card_whiskerSplitIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) {j k : ℕ}
    (hjk : j ≤ k) :
    Nat.card ↥(whiskerSplitIndepSet G j k) =
      Nat.card ↥(G.indepSetSet j) * Nat.choose (Fintype.card V - j) (k - j) := by
  classical
  have _ : ∀ A : ↥(G.indepSetSet j),
      Fintype ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j)) :=
    fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr (whiskerSplitEquivSigma G hjk), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib :
      ∀ A : ↥(G.indepSetSet j),
        Fintype.card ↥((⊥ : SimpleGraph {v : V // v ∉ A.1}).indepSetSet (k - j)) =
          Nat.choose (Fintype.card V - j) (k - j) := by
    intro A
    rw [← Nat.card_eq_fintype_card, natCard_bot_indepSetSet, card_subtype_not_mem_finset,
      A.2.card_eq]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- Scalar cardinality corollary for $k$-independent sets of `G.coronaK1`:
$|\mathcal{I}_k(w(G))| = \sum_{j = 0}^k |\mathcal{I}_j(G)| \binom{|V| - j}{k - j}$. -/
theorem card_coronaK1_indepSetSet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Nat.card ↥(G.coronaK1.indepSetSet k) =
      ∑ j ∈ Finset.range (k + 1),
        Nat.card ↥(G.indepSetSet j) * Nat.choose (Fintype.card V - j) (k - j) := by
  classical
  have _ : ∀ j : ℕ, Fintype ↥(whiskerSplitIndepSet G j k) := fun _ ↦ Fintype.ofFinite _
  rw [← Nat.card_congr (whiskerIndepSetSigmaEquiv G k), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  conv_lhs =>
    arg 2; ext j
    rw [← Nat.card_eq_fintype_card]
  rw [Finset.sum_coe_sort (Finset.range (k + 1)) (fun j ↦ Nat.card ↥(whiskerSplitIndepSet G j k))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact card_whiskerSplitIndepSet G (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Evaluation of the whiskered CSP polynomial at $q = 1$ recovers the complex-cast cardinality sum
$\sum_{j = 0}^k |\mathcal{I}_j(G)| \binom{|V| - j}{k - j}$. -/
theorem eval_one_coronaK1_poly {V C : Type*} [Fintype V] [Group C] [MulAction C V]
    {G : SimpleGraph V} [G.IsIsometricAction C] (k : ℕ) (f : ℕ → Polynomial ℂ)
    (hf : ∀ j ≤ k, ExhibitsCSP ↥(G.indepSetSet j) C (f j)) :
    (∑ j ∈ Finset.range (k + 1),
      f j * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)).eval 1 =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.card ↥(G.indepSetSet j) : ℂ) * (Nat.choose (Fintype.card V - j) (k - j) : ℂ) := by
  have hm := map_sum (Polynomial.evalRingHom (1 : ℂ))
    (fun j ↦ f j * QAnalogue.polyQBinom ℂ (Fintype.card V - j) (k - j)) (Finset.range (k + 1))
  simp only [Polynomial.coe_evalRingHom] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.eval_mul, ← (hf j hjk).card_eq_eval_one, QAnalogue.polyQBinom_eval_one]

/-! ### 4. Benchmark Instantiation on Whiskered Edgeless Graphs over `Fin n` -/

/-- For `[NeZero n]`, the $k$-independent sets of `(⊥ : SimpleGraph (Fin n)).coronaK1` under
cyclic rotation by `Multiplicative (ZMod n)` exhibit the cyclic sieving phenomenon with polynomial
$\sum_{j = 0}^k \binom{n}{j}_X \binom{n - j}{k - j}_X$. -/
theorem exhibitsCSP_coronaK1_fin_bot (n : ℕ) [NeZero n] (k : ℕ) :
    ExhibitsCSP ↥(((⊥ : SimpleGraph (Fin n)).coronaK1).indepSetSet k)
      (Multiplicative (ZMod n))
      (∑ j ∈ Finset.range (k + 1),
        QAnalogue.polyQBinom ℂ n j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) := by
  simpa [Fintype.card_fin] using
    exhibitsCSP_coronaK1 (V := Fin n) (C := Multiplicative (ZMod n))
      (G := (⊥ : SimpleGraph (Fin n))) k (fun j ↦ QAnalogue.polyQBinom ℂ n j)
      (fun j _ ↦ exhibitsCSP_fin_bot n j)

/-- Exact scalar count of $k$-independent sets in `(⊥ : SimpleGraph (Fin n)).coronaK1`:
$\sum_{j = 0}^k \binom{n}{j} \binom{n - j}{k - j}$. -/
theorem card_coronaK1_fin_bot (n k : ℕ) :
    Nat.card ↥(((⊥ : SimpleGraph (Fin n)).coronaK1).indepSetSet k) =
      ∑ j ∈ Finset.range (k + 1), Nat.choose n j * Nat.choose (n - j) (k - j) := by
  rw [card_coronaK1_indepSetSet]
  simp_rw [natCard_bot_indepSetSet, Fintype.card_fin]

end Papers.arxiv_2605_03083
