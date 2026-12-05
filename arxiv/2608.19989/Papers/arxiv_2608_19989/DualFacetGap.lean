module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19989.FacetGap

/-!
# Order-Dual Facet Gap, Dual Star Elements, and Orchid Endpoint Localization

This module formalizes the order-dual formulation of the facet-gap identity in Remark 2.2 of
Ghislain Fourier, *On facet gaps of order and chain polytopes* (`arXiv:2608.19989v1`), proving
duality invariance $\mathrm{gap}(P^{\mathrm{op}}) = \mathrm{gap}(P)$, introducing the upward
maximal-chain count $u(q)$ (`Papers.arxiv_2608_19989.upMaxChainCount P q`), lower cover count
$\ell(q)$ (`Papers.arxiv_2608_19989.downCoverCount P q`), dual star elements
(`Papers.arxiv_2608_19989.IsDualStarElement P q`,
`Papers.arxiv_2608_19989.dualStarElements P`), and dual weights
$(u(q) - 1)(\ell(q) - 1)$ (`Papers.arxiv_2608_19989.dualStarWeight P q`), evaluating the star
and dual star sets on `Order.PosetX`, and proving orchid endpoint localization when
$\mathrm{gap}(P) = 1$.

## Main declarations

- `Papers.arxiv_2608_19989.posetFacetGap_orderDual`: order-duality invariance
  $\mathrm{gap}(P^{\mathrm{op}}) = \mathrm{gap}(P)$.
- `Papers.arxiv_2608_19989.upMaxChainCount`, `Papers.arxiv_2608_19989.upMaxChainCount_def`,
  `Papers.arxiv_2608_19989.downCoverCount`, `Papers.arxiv_2608_19989.downCoverCount_def`,
  `Papers.arxiv_2608_19989.IsDualStarElement`,
  `Papers.arxiv_2608_19989.isDualStarElement_def`,
  `Papers.arxiv_2608_19989.isDualStarElement_iff`,
  `Papers.arxiv_2608_19989.dualStarElements`, `Papers.arxiv_2608_19989.dualStarElements_def`,
  `Papers.arxiv_2608_19989.mem_dualStarElements`, `Papers.arxiv_2608_19989.dualStarWeight`,
  `Papers.arxiv_2608_19989.dualStarWeight_def`: dual local counts, dual star elements, and
  dual weights.
- `Papers.arxiv_2608_19989.upMaxChainCount_eq_downMaxChainCount_orderDual`,
  `Papers.arxiv_2608_19989.downCoverCount_eq_upCoverCount_orderDual`,
  `Papers.arxiv_2608_19989.one_le_upMaxChainCount`,
  `Papers.arxiv_2608_19989.one_le_downCoverCount`,
  `Papers.arxiv_2608_19989.dualStarWeight_cast_int`,
  `Papers.arxiv_2608_19989.dualStarWeight_pos_iff`,
  `Papers.arxiv_2608_19989.dualStarWeight_eq_zero_iff`: duality identities and positivity.
- `Papers.arxiv_2608_19989.posetFacetGap_eq_sum_dual`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_sum_dualStarElements`: dual local gap formulas.
- `Papers.arxiv_2608_19989.posetFacetGap_posetX`,
  `Papers.arxiv_2608_19989.starElements_posetX`,
  `Papers.arxiv_2608_19989.dualStarElements_posetX`: evaluation on `Order.PosetX`.
- `Papers.arxiv_2608_19989.orchid_endpoint_localization`: gap-one localization at upper and
  lower stalk endpoints.

## Source correspondence

From `main__1_.tex` (`arXiv:2608.19989v1`):
- Remark 2.2 (`\label{rem:dual}`, `\eqref{eq:dual-gap}`):
  `Papers.arxiv_2608_19989.posetFacetGap_orderDual`,
  `Papers.arxiv_2608_19989.upMaxChainCount`, `Papers.arxiv_2608_19989.downCoverCount`,
  `Papers.arxiv_2608_19989.IsDualStarElement`,
  `Papers.arxiv_2608_19989.dualStarElements`, `Papers.arxiv_2608_19989.dualStarWeight`,
  `Papers.arxiv_2608_19989.upMaxChainCount_eq_downMaxChainCount_orderDual`,
  `Papers.arxiv_2608_19989.downCoverCount_eq_upCoverCount_orderDual`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_sum_dual`,
  `Papers.arxiv_2608_19989.posetFacetGap_eq_sum_dualStarElements`,
  `Papers.arxiv_2608_19989.orchid_endpoint_localization`.
- Benchmark on `Order.PosetX`: `Papers.arxiv_2608_19989.posetFacetGap_posetX`,
  `Papers.arxiv_2608_19989.starElements_posetX`,
  `Papers.arxiv_2608_19989.dualStarElements_posetX`.

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2608_19989

open Order Set Finset

private def maxChainDualOrderIsoEquiv {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : αᵒᵈ ≃o β) :
    {C : Finset α // IsMaxChain (· ≤ ·) (C : Set α)} ≃
      {C : Finset β // IsMaxChain (· ≤ ·) (C : Set β)} :=
  let φ : α ≃ β := OrderDual.toDual.trans e.toEquiv
  let rIso : RelIso (flip (· ≤ · : α → α → Prop)) (· ≤ · : β → β → Prop) :=
    ⟨φ, @fun _ _ ↦ e.map_rel_iff⟩
  { toFun := fun ⟨C, hC⟩ ↦ ⟨C.map φ.toEmbedding, by
      rw [Finset.coe_map]; exact hC.symm.image rIso⟩
    invFun := fun ⟨D, hD⟩ ↦ ⟨D.map φ.symm.toEmbedding, by
      rw [Finset.coe_map]; exact (hD.image rIso.symm).symm⟩
    left_inv := fun _ ↦ Subtype.ext (by ext; simp)
    right_inv := fun _ ↦ Subtype.ext (by ext; simp) }

/-! ### Part 1: Order-duality invariance and dual local invariants -/

section DualFacetGap

/-- The facet gap is invariant under passing to the dual poset `Pᵒᵈ`. -/
theorem posetFacetGap_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    posetFacetGap Pᵒᵈ = posetFacetGap P := by
  rw [posetFacetGap_eq_card_add_maxChain_sub, posetFacetGap_eq_card_add_maxChain_sub]
  have hcard : Fintype.card Pᵒᵈ = Fintype.card P := Fintype.card_congr OrderDual.ofDual
  have hmin : Nat.card {p : Pᵒᵈ // IsMin p} = Nat.card {p : P // IsMax p} :=
    Nat.card_congr (Equiv.subtypeEquiv OrderDual.ofDual fun _ ↦ Iff.rfl)
  have hmax : Nat.card {p : Pᵒᵈ // IsMax p} = Nat.card {p : P // IsMin p} :=
    Nat.card_congr (Equiv.subtypeEquiv OrderDual.ofDual fun _ ↦ Iff.rfl)
  have hcov : Nat.card {pq : Pᵒᵈ × Pᵒᵈ // pq.1 ⋖ pq.2} =
      Nat.card {pq : P × P // pq.1 ⋖ pq.2} :=
    Nat.card_congr (Equiv.subtypeEquiv
      ((OrderDual.ofDual.prodCongr OrderDual.ofDual).trans (Equiv.prodComm P P))
      fun _ ↦ ofDual_covBy_ofDual_iff)
  let eMC := maxChainDualOrderIsoEquiv (OrderIso.refl Pᵒᵈ)
  have hmc : Nat.card {K : Finset Pᵒᵈ // IsMaxChain (· ≤ ·) (K : Set Pᵒᵈ) ∧ K.Nonempty} =
      Nat.card {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty} :=
    Nat.card_congr ⟨fun ⟨K, hK, hne⟩ ↦ ⟨(eMC.symm ⟨K, hK⟩).1, (eMC.symm ⟨K, hK⟩).2, hne.map⟩,
      fun ⟨K, hK, hne⟩ ↦ ⟨(eMC ⟨K, hK⟩).1, (eMC ⟨K, hK⟩).2, hne.map⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  rw [hcard, hmin, hmax, hcov, hmc]; ring

/-- Number $u(q)$ of maximal chains in `WithBotTop P` from `(q : WithBotTop P)` to `⊤`. -/
noncomputable def upMaxChainCount (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  Nat.card {C : Finset (Set.Icc (q : WithBotTop P) (⊤ : WithBotTop P)) //
    IsMaxChain (· ≤ ·) (C : Set (Set.Icc (q : WithBotTop P) (⊤ : WithBotTop P)))}

/-- Definitional unfolding of `Papers.arxiv_2608_19989.upMaxChainCount`. -/
theorem upMaxChainCount_def (P : Type*) [PartialOrder P] (q : P) :
    upMaxChainCount P q =
      Nat.card {C : Finset (Set.Icc (q : WithBotTop P) (⊤ : WithBotTop P)) //
        IsMaxChain (· ≤ ·) (C : Set (Set.Icc (q : WithBotTop P) (⊤ : WithBotTop P)))} := by rfl

/-- Number $\ell(q)$ of lower covers of `(q : WithBotTop P)` in `WithBotTop P`. -/
noncomputable def downCoverCount (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  Nat.card {x : WithBotTop P // x ⋖ (q : WithBotTop P)}

/-- Definitional unfolding of `Papers.arxiv_2608_19989.downCoverCount`. -/
theorem downCoverCount_def (P : Type*) [PartialOrder P] (q : P) :
    downCoverCount P q = Nat.card {x : WithBotTop P // x ⋖ (q : WithBotTop P)} := by rfl

/-- An element `q : P` is a *dual star element* if $u(q) \ge 2$ and $\ell(q) \ge 2$. -/
def IsDualStarElement (P : Type*) [PartialOrder P] (q : P) : Prop :=
  2 ≤ upMaxChainCount P q ∧ 2 ≤ downCoverCount P q

/-- Definitional unfolding of `Papers.arxiv_2608_19989.IsDualStarElement`. -/
theorem isDualStarElement_def (P : Type*) [PartialOrder P] (q : P) :
    IsDualStarElement P q = (2 ≤ upMaxChainCount P q ∧ 2 ≤ downCoverCount P q) := by rfl

/-- Characterization of `Papers.arxiv_2608_19989.IsDualStarElement`. -/
@[simp, grind =] theorem isDualStarElement_iff {P : Type*} [PartialOrder P] {q : P} :
    IsDualStarElement P q ↔ 2 ≤ upMaxChainCount P q ∧ 2 ≤ downCoverCount P q := by rfl

/-- The finite set of dual star elements of a finite poset `P`. -/
noncomputable def dualStarElements (P : Type*) [PartialOrder P] [Fintype P] : Finset P :=
  (Set.toFinite {q : P | IsDualStarElement P q}).toFinset

/-- Definitional unfolding of `Papers.arxiv_2608_19989.dualStarElements`. -/
theorem dualStarElements_def (P : Type*) [PartialOrder P] [Fintype P] :
    dualStarElements P = (Set.toFinite {q : P | IsDualStarElement P q}).toFinset := by rfl

/-- Membership criterion for `Papers.arxiv_2608_19989.dualStarElements`. -/
@[simp, grind =] theorem mem_dualStarElements {P : Type*} [PartialOrder P] [Fintype P] {q : P} :
    q ∈ dualStarElements P ↔ IsDualStarElement P q := by
  rw [dualStarElements_def, Set.Finite.mem_toFinset]; rfl

/-- The dual star weight $(u(q) - 1)(\ell(q) - 1) \in \mathbb{N}$ of an element `q : P`. -/
noncomputable def dualStarWeight (P : Type*) [PartialOrder P] (q : P) : ℕ :=
  (upMaxChainCount P q - 1) * (downCoverCount P q - 1)

/-- Definitional unfolding of `Papers.arxiv_2608_19989.dualStarWeight`. -/
theorem dualStarWeight_def (P : Type*) [PartialOrder P] (q : P) :
    dualStarWeight P q = (upMaxChainCount P q - 1) * (downCoverCount P q - 1) := by rfl

section DualFinite

variable {P : Type*} [PartialOrder P]

/-- `upMaxChainCount P q` equals `downMaxChainCount Pᵒᵈ (OrderDual.toDual q)`. -/
theorem upMaxChainCount_eq_downMaxChainCount_orderDual (q : P) :
    upMaxChainCount P q = downMaxChainCount Pᵒᵈ (OrderDual.toDual q) := by
  let dIso : (WithBotTop P)ᵒᵈ ≃o WithBotTop Pᵒᵈ := WithBotTop.dualOrderIso
  let eI : (Set.Icc (q : WithBotTop P) (⊤ : WithBotTop P))ᵒᵈ ≃o
      Set.Icc (⊥ : WithBotTop Pᵒᵈ) (WithBotTop.coe (OrderDual.toDual q)) :=
    ⟨⟨fun z ↦ ⟨dIso (OrderDual.toDual (OrderDual.ofDual z).1), bot_le, by
        simpa [dIso] using dIso.map_rel_iff.mpr (show OrderDual.toDual (OrderDual.ofDual z).1 ≤
          OrderDual.toDual (q : WithBotTop P) from (OrderDual.ofDual z).2.1)⟩,
      fun w ↦ OrderDual.toDual ⟨OrderDual.ofDual (dIso.symm w.1), by
        simpa [dIso] using dIso.symm.map_rel_iff.mpr (show w.1 ≤
          WithBotTop.coe (OrderDual.toDual q) from w.2.2), le_top⟩,
      fun _ ↦ OrderDual.ofDual.injective (Subtype.ext (by simp [dIso])),
      fun _ ↦ Subtype.ext (by simp [dIso])⟩, @fun _ _ ↦ dIso.map_rel_iff⟩
  rw [upMaxChainCount_def, downMaxChainCount_def]
  exact Nat.card_congr (maxChainDualOrderIsoEquiv eI)

/-- `downCoverCount P q` equals `upCoverCount Pᵒᵈ (OrderDual.toDual q)`. -/
theorem downCoverCount_eq_upCoverCount_orderDual (q : P) :
    downCoverCount P q = upCoverCount Pᵒᵈ (OrderDual.toDual q) := by
  let dIso : (WithBotTop P)ᵒᵈ ≃o WithBotTop Pᵒᵈ := WithBotTop.dualOrderIso
  rw [downCoverCount_def, upCoverCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨dIso (OrderDual.toDual x), by
        simpa [dIso] using (apply_covBy_apply_iff dIso).mpr (toDual_covBy_toDual_iff.mpr hx)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨OrderDual.ofDual (dIso.symm y), toDual_covBy_toDual_iff.mp <|
        (apply_covBy_apply_iff dIso).mp (show dIso (OrderDual.toDual (q : WithBotTop P)) ⋖
          dIso (dIso.symm y) by simpa [dIso] using hy)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [dIso])
      right_inv := fun _ ↦ Subtype.ext (by simp [dIso]) }

/-- Every element `q` of a finite poset `P` satisfies `1 ≤ u(q)`. -/
theorem one_le_upMaxChainCount [Finite P] (q : P) : 1 ≤ upMaxChainCount P q :=
  upMaxChainCount_eq_downMaxChainCount_orderDual q ▸
    one_le_downMaxChainCount (OrderDual.toDual q)

/-- Every element `q` of a finite poset `P` satisfies `1 ≤ ℓ(q)`. -/
theorem one_le_downCoverCount [Finite P] (q : P) : 1 ≤ downCoverCount P q :=
  downCoverCount_eq_upCoverCount_orderDual q ▸ one_le_upCoverCount (OrderDual.toDual q)

/-- Integer-cast identity `(dualStarWeight P q : ℤ) = (u(q) - 1) * (ℓ(q) - 1)`. -/
theorem dualStarWeight_cast_int [Finite P] (q : P) : (dualStarWeight P q : ℤ) =
    ((upMaxChainCount P q : ℤ) - 1) * ((downCoverCount P q : ℤ) - 1) := by
  rw [dualStarWeight_def, Nat.cast_mul, Nat.cast_sub (one_le_upMaxChainCount q),
    Nat.cast_sub (one_le_downCoverCount q), Nat.cast_one]

/-- The dual weight $(u(q) - 1)(\ell(q) - 1)$ is strictly positive iff `q` is a dual star
element. -/
theorem dualStarWeight_pos_iff {q : P} : 0 < dualStarWeight P q ↔ IsDualStarElement P q := by
  rw [dualStarWeight_def, isDualStarElement_iff, Nat.pos_iff_ne_zero, mul_ne_zero_iff]; omega

/-- The dual weight vanishes iff `q` is not a dual star element. -/
theorem dualStarWeight_eq_zero_iff {q : P} :
    dualStarWeight P q = 0 ↔ ¬ IsDualStarElement P q := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, dualStarWeight_pos_iff, not_not]

end DualFinite

variable (P : Type*) [PartialOrder P] [Fintype P]

/-- Dual local formula $\mathrm{gap}(P) = \sum_{q \in P} (u(q) - 1)(\ell(q) - 1)$. -/
theorem posetFacetGap_eq_sum_dual : posetFacetGap P =
    ∑ q : P, ((upMaxChainCount P q : ℤ) - 1) * ((downCoverCount P q : ℤ) - 1) := by
  rw [← posetFacetGap_orderDual P, posetFacetGap_eq_sum Pᵒᵈ, ← Equiv.sum_comp OrderDual.toDual]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [upMaxChainCount_eq_downMaxChainCount_orderDual, downCoverCount_eq_upCoverCount_orderDual]

/-- Dual star-element formula
$\mathrm{gap}(P) = \sum_{q \in \mathrm{St}^*(P)} (u(q) - 1)(\ell(q) - 1)$. -/
theorem posetFacetGap_eq_sum_dualStarElements :
    posetFacetGap P = ∑ q ∈ dualStarElements P, (dualStarWeight P q : ℤ) := by
  rw [posetFacetGap_eq_sum_dual, show
    (∑ q : P, ((upMaxChainCount P q : ℤ) - 1) * ((downCoverCount P q : ℤ) - 1)) =
      ∑ q : P, (dualStarWeight P q : ℤ) from
    Finset.sum_congr rfl fun q _ ↦ (dualStarWeight_cast_int q).symm]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
  rw [mem_dualStarElements] at hq; simp [dualStarWeight_eq_zero_iff.mpr hq]

end DualFacetGap

/-! ### Part 2: Evaluation on `Order.PosetX` and orchid endpoint localization -/

section PosetXBenchmark

/-- The five-element poset `Order.PosetX` has facet gap `1` ($9 - 8 = 1$). -/
theorem posetFacetGap_posetX : posetFacetGap PosetX = 1 := by
  rw [posetFacetGap_def, PosetX.card_eq_five, show 5 - 1 = 4 from rfl,
    faceCount_chainPolytope_posetX_four, faceCount_orderPolytope_posetX_four]; norm_num

/-- The unique star element of `Order.PosetX` is its central element `PosetX.c`. -/
theorem starElements_posetX : starElements PosetX = {PosetX.c} := by
  have hmin {q : PosetX} (hq : q = .a ∨ q = .b) : ¬ IsStarElement PosetX q := by
    rcases hq with rfl | rfl <;> (rw [isStarElement_iff, downMaxChainCount_eq_one_of_isMin
      fun x ↦ by cases x <;> intro h <;> first | exact le_rfl | cases h]; omega)
  have hmax {q : PosetX} (hq : q = .g ∨ q = .h) : ¬ IsStarElement PosetX q := by
    rcases hq with rfl | rfl <;> (rw [isStarElement_iff, upCoverCount_eq_one_of_isMax
      fun x ↦ by cases x <;> intro h <;> first | exact le_rfl | cases h]; omega)
  have hc : IsStarElement PosetX .c := by
    by_contra hnot_c
    have hemp : starElements PosetX = ∅ := by
      ext q; simp only [mem_starElements, Finset.notMem_empty, iff_false]
      cases q; exacts [hmin (Or.inl rfl), hmin (Or.inr rfl), hnot_c,
        hmax (Or.inl rfl), hmax (Or.inr rfl)]
    have hgap := posetFacetGap_eq_sum_starElements PosetX
    rw [posetFacetGap_posetX, hemp, Finset.sum_empty] at hgap; norm_num at hgap
  ext q; rw [mem_starElements, Finset.mem_singleton]; cases q
  exacts [iff_of_false (hmin (Or.inl rfl)) (by decide),
    iff_of_false (hmin (Or.inr rfl)) (by decide), iff_of_true hc rfl,
    iff_of_false (hmax (Or.inl rfl)) (by decide), iff_of_false (hmax (Or.inr rfl)) (by decide)]

/-- The unique dual star element of `Order.PosetX` is its central element `PosetX.c`. -/
theorem dualStarElements_posetX : dualStarElements PosetX = {PosetX.c} := by
  have hmin {q : PosetX} (hq : q = .a ∨ q = .b) : ¬ IsDualStarElement PosetX q := by
    have hq_min : IsMin q := by
      rcases hq with rfl | rfl <;>
        exact fun x h ↦ by cases x <;> first | exact le_rfl | cases h
    rw [isDualStarElement_iff, downCoverCount_eq_upCoverCount_orderDual,
      upCoverCount_eq_one_of_isMax (isMax_toDual_iff.mpr hq_min)]
    omega
  have hmax {q : PosetX} (hq : q = .g ∨ q = .h) : ¬ IsDualStarElement PosetX q := by
    have hq_max : IsMax q := by
      rcases hq with rfl | rfl <;>
        exact fun x h ↦ by cases x <;> first | exact le_rfl | cases h
    rw [isDualStarElement_iff, upMaxChainCount_eq_downMaxChainCount_orderDual,
      downMaxChainCount_eq_one_of_isMin (isMin_toDual_iff.mpr hq_max)]
    omega
  have hc : IsDualStarElement PosetX .c := by
    by_contra hnot_c
    have hemp : dualStarElements PosetX = ∅ := by
      ext q; simp only [mem_dualStarElements, Finset.notMem_empty, iff_false]
      cases q; exacts [hmin (Or.inl rfl), hmin (Or.inr rfl), hnot_c,
        hmax (Or.inl rfl), hmax (Or.inr rfl)]
    have hgap := posetFacetGap_eq_sum_dualStarElements PosetX
    rw [posetFacetGap_posetX, hemp, Finset.sum_empty] at hgap; norm_num at hgap
  ext q; rw [mem_dualStarElements, Finset.mem_singleton]; cases q
  exacts [iff_of_false (hmin (Or.inl rfl)) (by decide),
    iff_of_false (hmin (Or.inr rfl)) (by decide), iff_of_true hc rfl,
    iff_of_false (hmax (Or.inl rfl)) (by decide), iff_of_false (hmax (Or.inr rfl)) (by decide)]

end PosetXBenchmark

section OrchidLocalization

private lemma star_endpoint_of_gap_one {Q : Type*} [PartialOrder Q] [Fintype Q]
    (hgap : posetFacetGap Q = 1) {c : Q}
    (hd : 2 ≤ downMaxChainCount Q c) (hr : 2 ≤ upCoverCount Q c) :
    starElements Q = {c} ∧ starWeight Q c = 1 ∧
      downMaxChainCount Q c = 2 ∧ upCoverCount Q c = 2 := by
  classical
  have hc_mem : c ∈ starElements Q := mem_starElements.mpr (isStarElement_iff.mpr ⟨hd, hr⟩)
  have hsum : ∑ q ∈ starElements Q, starWeight Q q = 1 := by
    have hz := posetFacetGap_eq_sum_starElements Q
    rw [hgap, ← Nat.cast_sum] at hz
    exact_mod_cast hz.symm
  have hsplit := Finset.add_sum_erase (starElements Q) (starWeight Q) hc_mem
  rw [hsum] at hsplit
  have hpos_c : 0 < starWeight Q c := starWeight_pos_iff.mpr (mem_starElements.mp hc_mem)
  have hw_c : starWeight Q c = 1 := by omega
  have hrest_zero : ∑ q ∈ (starElements Q).erase c, starWeight Q q = 0 := by omega
  have h_erase : (starElements Q).erase c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hq_pos : 0 < starWeight Q q :=
      starWeight_pos_iff.mpr (mem_starElements.mp (Finset.mem_of_mem_erase hq))
    have hq_zero := (Finset.sum_eq_zero_iff.mp hrest_zero) q hq
    omega
  have hS : starElements Q = {c} := by
    rw [← Finset.insert_erase hc_mem, h_erase]; rfl
  have hw_mul := hw_c
  rw [starWeight_def, mul_eq_one] at hw_mul
  exact ⟨hS, hw_c, by omega, by omega⟩

/-- Endpoint localization for finite posets of facet gap `1`: any element `c_k` with
$d(c_k) \ge 2$ and $r(c_k) \ge 2$ is the unique star element with weight `1` and type `(2, 2)`,
and dually any element `c_1` with $u(c_1) \ge 2$ and $\ell(c_1) \ge 2$ is the unique dual star
element with dual weight `1` and dual type `(2, 2)`. -/
theorem orchid_endpoint_localization {P : Type*} [PartialOrder P] [Fintype P]
    (hgap : posetFacetGap P = 1) :
    (∀ c_k : P, 2 ≤ downMaxChainCount P c_k → 2 ≤ upCoverCount P c_k →
      starElements P = {c_k} ∧ starWeight P c_k = 1 ∧
        downMaxChainCount P c_k = 2 ∧ upCoverCount P c_k = 2) ∧
    (∀ c_1 : P, 2 ≤ upMaxChainCount P c_1 → 2 ≤ downCoverCount P c_1 →
      dualStarElements P = {c_1} ∧ dualStarWeight P c_1 = 1 ∧
        upMaxChainCount P c_1 = 2 ∧ downCoverCount P c_1 = 2) := by
  refine ⟨fun c_k hd hr ↦ star_endpoint_of_gap_one hgap hd hr, fun c_1 hu hl ↦ ?_⟩
  have hgap_dual : posetFacetGap Pᵒᵈ = 1 := (posetFacetGap_orderDual P).trans hgap
  obtain ⟨hS_dual, hw_dual, hd2, hr2⟩ := star_endpoint_of_gap_one hgap_dual
    (upMaxChainCount_eq_downMaxChainCount_orderDual c_1 ▸ hu)
    (downCoverCount_eq_upCoverCount_orderDual c_1 ▸ hl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext q
    rw [mem_dualStarElements, isDualStarElement_iff,
      upMaxChainCount_eq_downMaxChainCount_orderDual, downCoverCount_eq_upCoverCount_orderDual,
      ← isStarElement_iff, ← mem_starElements, hS_dual, Finset.mem_singleton,
      Finset.mem_singleton, OrderDual.toDual.injective.eq_iff]
  · rw [dualStarWeight_def, upMaxChainCount_eq_downMaxChainCount_orderDual,
      downCoverCount_eq_upCoverCount_orderDual, ← starWeight_def, hw_dual]
  · rw [upMaxChainCount_eq_downMaxChainCount_orderDual, hd2]
  · rw [downCoverCount_eq_upCoverCount_orderDual, hr2]

end OrchidLocalization

end Papers.arxiv_2608_19989
