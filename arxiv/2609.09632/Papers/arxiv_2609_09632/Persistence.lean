module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.MonomialVNumber
public import Papers.arxiv_2609_09632.GallaiEdmondsBridge

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gallai–Edmonds Claims and Persistence of `v`-Number Linear Stabilization

This module establishes Claims 1 and 2 on the Gallai–Edmonds decomposition of vertex
parallelizations realizing colon ideals of powers of edge ideals, and deduces unconditional
persistence of the `2 * t - 1` stabilization regime for connected graphs under standard Lean axioms
(`Hien–Vu, arXiv:2609.09632`, `stablizationVNumber.tex`):

1. **Gallai–Edmonds Claims 1 & 2 on colon ideals**:
   `claim1_mem_cover_iff_mem_openNbhd_D` identifies the prime cover `C` with the base-vertex
   open neighborhood of `D(G_a)`, `claim2_gallaiEdmondsC_eq_empty` proves `C(G_a) = ∅`, and
   `card_gallaiEdmondsComps_eq_card_A_add_one` gives `c(D(G_a)) = |A(G_a)| + 1`.
2. **Persistence theorem (`persistence_of_colon_eq`)**:
   Whenever `G` is a connected finite graph with `|V| ≥ 2` and `I(G)^t : x^a = P_C` with
   `deg x^a = 2 * t - 1`, there exists an edge `{u, v}` of `G` such that
   `I(G)^{t+1} : (x^a x_u x_v) = P_C`.
3. **Propagation of `v(I(G)^t) = 2 * t - 1`**:
   `vNumber_edgeIdeal_pow_add_one` and `vNumber_edgeIdeal_pow_eq_of_le` propagate
   `v(I(G)^t) = 2 * t - 1` to all larger powers.

## Main declarations

- `Papers.arxiv_2609_09632.claim1_mem_cover_iff_mem_openNbhd_D`
- `Papers.arxiv_2609_09632.claim2_gallaiEdmondsC_eq_empty`
- `Papers.arxiv_2609_09632.card_gallaiEdmondsComps_eq_card_A_add_one`
- `Papers.arxiv_2609_09632.persistence_of_colon_eq`
- `Papers.arxiv_2609_09632.vNumber_edgeIdeal_pow_add_one`
- `Papers.arxiv_2609_09632.vNumber_edgeIdeal_pow_eq_of_le`

## Source correspondence

- `stablizationVNumber.tex` (Section 2, Lemma `lem_index_0`,
  lines 402–415; Section 3, Claims 1 & 2, lines 572–590).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### Parallelization Graph Isomorphism and Matching Helpers -/

section ParallelizationHelpers

private lemma maxMatchedOn_univ_le_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    H₁.maxMatchedOn Finset.univ ≤ H₂.maxMatchedOn Finset.univ := by
  classical
  obtain ⟨m, hm, hmax⟩ := H₁.exists_isMatchOn_maxMatchedOn Finset.univ
  let m' : W₂ → Option W₂ := fun y ↦ (m (φ.symm y)).map φ
  have hm' : H₂.IsMatchOn Finset.univ m' := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [m', Option.map_eq_some_iff] at huv
      obtain ⟨w, hw, rfl⟩ := huv
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      simpa using φ.map_rel_iff.mpr (hm.1 (φ.symm u) w hw).2.2
    · simp only [m', Option.map_eq_some_iff] at huv ⊢
      obtain ⟨w, hw, rfl⟩ := huv
      exact ⟨φ.symm u, by simpa using hm.2 (φ.symm u) w hw, φ.apply_symm_apply u⟩
  have hcard : matchedOn Finset.univ m' = matchedOn Finset.univ m := by
    rw [matchedOn_def, matchedOn_def]
    refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, m', Option.isSome_map] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact φ.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨φ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [m', hx]⟩,
        φ.symm_apply_apply x⟩
  exact hmax ▸ hcard ▸ matchedOn_le_maxMatchedOn hm'

private lemma maxMatchedOn_univ_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    H₁.maxMatchedOn Finset.univ = H₂.maxMatchedOn Finset.univ :=
  le_antisymm (maxMatchedOn_univ_le_of_iso φ) (maxMatchedOn_univ_le_of_iso φ.symm)

private lemma sigmaFin_ext {V : Type*} {b : V → ℕ} {v₁ v₂ : V}
    {i₁ : Fin (b v₁)} {i₂ : Fin (b v₂)} (hv : v₁ = v₂) (hi : i₁.1 = i₂.1) :
    (⟨v₁, i₁⟩ : Σ v : V, Fin (b v)) = ⟨v₂, i₂⟩ := by
  subst hv
  exact congrArg (Sigma.mk v₁) (Fin.ext hi)

private def sigmaFinAddEquiv {V : Type*} (a δ : V → ℕ) :
    (Σ v : V, Fin ((a + δ) v)) ≃ (Σ v : V, Fin (a v)) ⊕ (Σ v : V, Fin (δ v)) where
  toFun p :=
    if h : p.2.1 < a p.1 then Sum.inl ⟨p.1, ⟨p.2.1, h⟩⟩
    else Sum.inr ⟨p.1, ⟨p.2.1 - a p.1, by
      have hi := p.2.2
      simp only [Pi.add_apply] at hi
      omega⟩⟩
  invFun
    | Sum.inl x => ⟨x.1, ⟨x.2.1, by simp only [Pi.add_apply]; omega⟩⟩
    | Sum.inr y => ⟨y.1, ⟨a y.1 + y.2.1, by simp only [Pi.add_apply]; omega⟩⟩
  left_inv p := by
    rcases p with ⟨v, ⟨i, hi⟩⟩
    dsimp only
    by_cases h : i < a v
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact sigmaFin_ext (rfl) (by dsimp only; omega)
  right_inv q := by
    rcases q with ⟨v, ⟨i, hi⟩⟩ | ⟨v, ⟨j, hj⟩⟩
    · simp [hi]
    · have hnot : ¬ (a v + j < a v) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (sigmaFin_ext (rfl) (by dsimp only; omega))

private noncomputable def sigmaFinSingleOneEquiv {V : Type*} (c : V) :
    (Σ v : V, Fin (Finsupp.single c (1 : ℕ) v)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨c, ⟨0, by simp⟩⟩
  left_inv x := by
    rcases x with ⟨v, ⟨i, hi⟩⟩
    have hv : v = c := by
      by_contra hvc
      rw [Finsupp.single_eq_of_ne hvc] at hi
      omega
    subst hv
    simp only [Finsupp.single_eq_same] at hi
    exact sigmaFin_ext (rfl) (by dsimp only; omega)
  right_inv _ := (rfl)

private def parallelizationIsoComap {V W : Type*} {G : SimpleGraph V} {b : V → ℕ}
    {π : W → V} (e : (Σ v : V, Fin (b v)) ≃ W) (hπ : ∀ x, π (e x) = x.1) :
    parallelization G b ≃g G.comap π where
  toEquiv := e
  map_rel_iff' := fun {x y} ↦ by
    simp only [SimpleGraph.comap_adj, hπ, parallelization_adj]

private noncomputable def parallelizationCastIso {V : Type*} (G : SimpleGraph V)
    {b₁ b₂ : V → ℕ} (h : b₁ = b₂) :
    parallelization G b₁ ≃g parallelization G b₂ where
  toEquiv := Equiv.sigmaCongrRight fun v ↦ finCongr (congrFun h v)
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨v₁, i₁⟩
    rcases y with ⟨v₂, i₂⟩
    simp [parallelization_adj]

private noncomputable def parallelizationAddSingleIso {V : Type*} (G : SimpleGraph V)
    (a : V → ℕ) (w : V) :
    parallelization G (a + (⇑(Finsupp.single w (1 : ℕ)) : V → ℕ)) ≃g
      G.comap (Sum.elim (fun x : Σ v : V, Fin (a v) ↦ x.1) (fun _ : Unit ↦ w)) := by
  let e := (sigmaFinAddEquiv a (⇑(Finsupp.single w (1 : ℕ)))).trans
    (Equiv.sumCongr (Equiv.refl _) (sigmaFinSingleOneEquiv w))
  refine parallelizationIsoComap e (fun x ↦ ?_)
  rcases x with ⟨v, ⟨i, hi⟩⟩
  simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
    sigmaFinAddEquiv, Equiv.coe_fn_mk]
  by_cases h : i < a v
  · simp [h]
  · simp only [h, ↓reduceDIte, Sum.map_inr, Sum.elim_inr]
    by_contra hvw
    simp only [Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hvw)] at hi
    omega

private def parallelTwoAddProj {V : Type*} (a : V → ℕ) (u v : V) (δ : V → ℕ) :
    (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y)) → V
  | Sum.inl x => x.1
  | Sum.inr (Sum.inl (Sum.inl ())) => u
  | Sum.inr (Sum.inl (Sum.inr ())) => v
  | Sum.inr (Sum.inr y) => y.1

private noncomputable def parallelTwoAddEquiv {V : Type*} (a : V → ℕ) (u v : V) (δ : V → ℕ) :
    (Σ x : V, Fin ((a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) +
        (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ) + δ) x)) ≃
      (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y)) :=
  let e₁ := sigmaFinAddEquiv
    (a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) + (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ)) δ
  let e₂ := (sigmaFinAddEquiv (a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ))
      (⇑(Finsupp.single v (1 : ℕ)))).trans
    (Equiv.sumCongr (Equiv.refl _) (sigmaFinSingleOneEquiv v))
  let e₃ := (sigmaFinAddEquiv a (⇑(Finsupp.single u (1 : ℕ)))).trans
    (Equiv.sumCongr (Equiv.refl _) (sigmaFinSingleOneEquiv u))
  let eL := (e₂.trans (Equiv.sumCongr e₃ (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)
  (e₁.trans (Equiv.sumCongr eL (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)

private lemma parallelTwoAddProj_sumAssoc {V : Type*} (a : V → ℕ) (u v : V) (δ : V → ℕ)
    (z : ((Σ x : V, Fin (a x)) ⊕ Unit) ⊕ Unit) :
    parallelTwoAddProj a u v δ
      (Equiv.sumAssoc _ _ _ (Sum.inl (Equiv.sumAssoc _ _ _ z))) =
      match z with
      | Sum.inl (Sum.inl x) => x.1
      | Sum.inl (Sum.inr ()) => u
      | Sum.inr () => v := by
  rcases z with (x | ⟨⟩) | ⟨⟩ <;> rfl

private lemma parallelTwoAddProj_apply {V : Type*} (a : V → ℕ) (u v : V) (δ : V → ℕ)
    (x : Σ w : V, Fin ((a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) +
      (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ) + δ) w)) :
    parallelTwoAddProj a u v δ (parallelTwoAddEquiv a u v δ x) = x.1 := by
  rcases x with ⟨w, ⟨i, hi⟩⟩
  simp only [parallelTwoAddEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Equiv.coe_refl, sigmaFinAddEquiv, Equiv.coe_fn_mk]
  by_cases h1 : i < (a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) +
      (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ)) w
  · simp only [h1, ↓reduceDIte, Sum.map_inl]
    rw [Equiv.trans_apply, parallelTwoAddProj_sumAssoc]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Equiv.coe_fn_mk]
    by_cases h2 : i < (a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ)) w
    · simp only [h2, ↓reduceDIte, Sum.map_inl, Equiv.trans_apply, Equiv.sumCongr_apply,
        Equiv.coe_refl, id_eq, Equiv.coe_fn_mk]
      by_cases h3 : i < a w
      · simp [h3]
      · simp only [h3, ↓reduceDIte, Sum.map_inr, sigmaFinSingleOneEquiv, Equiv.coe_fn_mk]
        by_contra hwu
        have h2' : i < a w + (Finsupp.single u (1 : ℕ)) w := h2
        rw [Finsupp.single_eq_of_ne (Ne.symm hwu)] at h2'
        omega
    · simp only [h2, ↓reduceDIte, Sum.map_inr, sigmaFinSingleOneEquiv, Equiv.coe_fn_mk]
      by_contra hwv
      have h1' : i < a w + (Finsupp.single u (1 : ℕ)) w + (Finsupp.single v (1 : ℕ)) w := h1
      have h2' : ¬ i < a w + (Finsupp.single u (1 : ℕ)) w := h2
      rw [Finsupp.single_eq_of_ne (Ne.symm hwv)] at h1'
      omega
  · simp only [h1, ↓reduceDIte, Sum.map_inr]
    rfl

private noncomputable def parallelizationAddTwoAddIso {V : Type*} (G : SimpleGraph V)
    (a : V → ℕ) (u v : V) (δ : V → ℕ) :
    parallelization G
      (a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) +
        (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ) + δ) ≃g
      G.comap (parallelTwoAddProj a u v δ) :=
  parallelizationIsoComap (parallelTwoAddEquiv a u v δ) (parallelTwoAddProj_apply a u v δ)

private lemma card_parallelization_eq {V : Type*} [Fintype V] (a : V →₀ ℕ) :
    Fintype.card (Σ v : V, Fin (a v)) = a.sum fun _ e ↦ e := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ (rfl)), Fintype.card_sigma]
  simp only [Fintype.card_fin]

private lemma mem_support_of_sigmaFin {V : Type*} {δ : V →₀ ℕ}
    (y : Σ v : V, Fin (δ v)) : y.1 ∈ δ.support :=
  Finsupp.mem_support_iff.mpr (by have := y.2.2; omega)

private lemma match_eq_none_iff_of_unmatched_one {W : Type*} [Fintype W]
    {m : W → Option W} (hm_card : matchedOn Finset.univ m + 1 = Fintype.card W)
    {x₀ : W} (hx₀ : m x₀ = none) : ∀ x : W, m x = none ↔ x = x₀ := by
  classical
  have hunm : unmatchedOn Finset.univ m = 1 := by
    have hsum := matchedOn_add_unmatchedOn Finset.univ m
    rw [Finset.card_univ] at hsum
    omega
  rw [unmatchedOn_def] at hunm
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hunm
  have hx₀u : x₀ = u := Finset.mem_singleton.mp
    (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩)
  subst hx₀u
  intro x
  have hmem : x ∈ Finset.univ.filter (fun v ↦ m v = none) ↔ x ∈ ({x₀} : Finset W) := by
    rw [hu]
  simpa using hmem

private lemma matchedOn_eq_card_of_forall_ne_none {W : Type*} [Fintype W]
    {m : W → Option W} (hne : ∀ x : W, m x ≠ none) :
    matchedOn Finset.univ m = Fintype.card W := by
  classical
  have hunm : unmatchedOn Finset.univ m = 0 := by
    rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    exact hne x
  have hsum := matchedOn_add_unmatchedOn Finset.univ m
  rw [Finset.card_univ, hunm, add_zero] at hsum
  exact hsum

private lemma no_adj_D_of_card_one {V : Type*} [Fintype V] {G : SimpleGraph V} {a : V →₀ ℕ}
    (h1 : ∀ M ∈ (parallelization G a).gallaiEdmondsComps Finset.univ, M.card = 1)
    {d₁ d₂ : Σ v : V, Fin (a v)}
    (hd₁ : d₁ ∈ (parallelization G a).gallaiEdmondsD Finset.univ)
    (hd₂ : d₂ ∈ (parallelization G a).gallaiEdmondsD Finset.univ) :
    ¬ (parallelization G a).Adj d₁ d₂ := by
  classical
  intro hadj
  have hbi := ((parallelization G a).gallaiEdmondsComps_props Finset.univ).2.2.2
  obtain ⟨M, hM, hd₁M⟩ := Finset.mem_biUnion.mp (hbi.symm ▸ hd₁)
  have hd₂M : d₂ ∈ M :=
    ((parallelization G a).gallaiEdmondsComps_props Finset.univ).2.1 M hM d₁ hd₁M d₂ hd₂ hadj
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (h1 M hM)
  have h1eq : d₁ = x := Finset.mem_singleton.mp (hx ▸ hd₁M)
  have h2eq : d₂ = x := Finset.mem_singleton.mp (hx ▸ hd₂M)
  exact (parallelization G a).loopless.irrefl d₁ (h1eq.trans h2eq.symm ▸ hadj)

end ParallelizationHelpers

/-! ### Gallai–Edmonds Claims 1 and 2 on Edge Ideal Colon Ideals -/

section GallaiEdmondsClaims

/-- **Claim 1** (`lem_construct_U_V` Claim 1): under `deg x^a = 2 * t - 1` (`1 ≤ t`) and
`I(G)^t : x^a = P_C` (`C` nonempty), a vertex `v` belongs to `C` if and only if `v` is adjacent in
`G` to the base projection of some vertex in `D(G_a)`. -/
theorem claim1_mem_cover_iff_mem_openNbhd_D {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V} (hC : C.Nonempty)
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    ∀ v : V, v ∈ C ↔ ∃ x ∈ (parallelization G a).gallaiEdmondsD Finset.univ, G.Adj x.1 v := by
  classical
  have hcol_iff := colon_eq_coordVarIdeal_iff_parallelization.mp hcol
  have hmax_K : (parallelization G a).maxMatchedOn Finset.univ = 2 * (t - 1) :=
    parallelization_maxMatchedOn_eq_of_colon_eq ht hdeg hC hcol
  have hcard_K : Fintype.card (Σ w : V, Fin (a w)) = 2 * t - 1 :=
    (card_parallelization_eq a).trans hdeg
  intro v
  let π : (Σ w : V, Fin (a w)) ⊕ Unit → V := Sum.elim Sigma.fst (fun _ ↦ v)
  let H' : SimpleGraph ((Σ w : V, Fin (a w)) ⊕ Unit) := G.comap π
  have hiso : parallelization G (⇑a + ⇑(Finsupp.single v 1)) ≃g H' :=
    parallelizationAddSingleIso G (⇑a) v
  have hcard_H' : Fintype.card ((Σ w : V, Fin (a w)) ⊕ Unit) = 2 * t := by
    rw [Fintype.card_sum, hcard_K, Fintype.card_unit]
    omega
  constructor
  · intro hvC
    have hge : 2 * t ≤ H'.maxMatchedOn Finset.univ := by
      rw [← maxMatchedOn_univ_eq_of_iso hiso]
      exact hcol_iff.1 v hvC
    obtain ⟨m', hm', hm'max⟩ := H'.exists_isMatchOn_maxMatchedOn Finset.univ
    have hm'card : matchedOn Finset.univ m' = Fintype.card ((Σ w : V, Fin (a w)) ⊕ Unit) := by
      have hle := H'.maxMatchedOn_le_card Finset.univ
      rw [Finset.card_univ, hcard_H'] at hle
      omega
    have hm'_none : ∀ z, m' z ≠ none := fun z hz ↦ by
      have hunm : 1 ≤ unmatchedOn Finset.univ m' := by
        rw [unmatchedOn_def]
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      have hsum := matchedOn_add_unmatchedOn Finset.univ m'
      rw [Finset.card_univ] at hsum
      omega
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp
      (Option.isSome_iff_ne_none.mpr (hm'_none (Sum.inr ())))
    have hadj_y' : H'.Adj (Sum.inr ()) y' := (hm'.1 (Sum.inr ()) y' hy').2.2
    have hy'_ne : y' ≠ Sum.inr () := (H'.ne_of_adj hadj_y').symm
    rcases y' with x₀ | ⟨⟩
    · have hadj_vx₀ : G.Adj v x₀.1 := hadj_y'
      let m : (Σ w : V, Fin (a w)) → Option (Σ w : V, Fin (a w)) := fun x ↦
        if x = x₀ then none
        else match m' (Sum.inl x) with
          | some (Sum.inl y) => some y
          | _ => none
      have hm_spec : ∀ {x : Σ w : V, Fin (a w)}, x ≠ x₀ →
          ∃ y : Σ w : V, Fin (a w), m' (Sum.inl x) = some (Sum.inl y) ∧ y ≠ x₀ := by
        intro x hxx₀
        obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp
          (Option.isSome_iff_ne_none.mpr (hm'_none (Sum.inl x)))
        rcases z' with y | ⟨⟩
        · refine ⟨y, hz', fun hyx₀ ↦ ?_⟩
          have hsym := hm'.2 (Sum.inl x) (Sum.inl y) hz'
          rw [hyx₀, hm'.2 (Sum.inr ()) (Sum.inl x₀) hy'] at hsym
          cases hsym
        · have hsym := hm'.2 (Sum.inl x) (Sum.inr ()) hz'
          rw [hy'] at hsym
          exact (hxx₀ (Sum.inl.inj (Option.some.inj hsym).symm)).elim
      have hm_apply : ∀ {x y : Σ w : V, Fin (a w)},
          m x = some y ↔ x ≠ x₀ ∧ m' (Sum.inl x) = some (Sum.inl y) := by
        intro x y
        by_cases hx : x = x₀
        · simp [m, hx]
        · obtain ⟨y₁, hy₁, _⟩ := hm_spec hx
          simp [m, hx, hy₁]
      have hm_match : (parallelization G a).IsMatchOn Finset.univ m := by
        refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
        · obtain ⟨_, hxy'⟩ := hm_apply.mp hxy
          exact ⟨Finset.mem_univ _, Finset.mem_univ _,
            parallelization_adj.mpr (hm'.1 (Sum.inl x) (Sum.inl y) hxy').2.2⟩
        · obtain ⟨hxx₀, hxy'⟩ := hm_apply.mp hxy
          have hyx₀ : y ≠ x₀ := by
            obtain ⟨_, hy₁, hyne⟩ := hm_spec hxx₀
            rw [hy₁, Option.some.injEq, Sum.inl.injEq] at hxy'
            exact hxy' ▸ hyne
          exact hm_apply.mpr ⟨hyx₀, hm'.2 (Sum.inl x) (Sum.inl y) hxy'⟩
      have hm_none : ∀ x, m x = none ↔ x = x₀ := fun x ↦ by
        by_cases hx : x = x₀
        · simp [m, hx]
        · obtain ⟨y₁, hy₁, _⟩ := hm_spec hx
          simp [m, hx, hy₁]
      have hm_unm : unmatchedOn Finset.univ m = 1 := by
        rw [unmatchedOn_def]
        have hfilt : Finset.univ.filter (fun x ↦ m x = none) = {x₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact hm_none x
        rw [hfilt, Finset.card_singleton]
      have hm_card : matchedOn Finset.univ m = (parallelization G a).maxMatchedOn Finset.univ := by
        have hsum := matchedOn_add_unmatchedOn Finset.univ m
        rw [Finset.card_univ, hcard_K, hm_unm] at hsum
        rw [hmax_K]
        omega
      exact ⟨x₀, mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ _, m, hm_match, hm_card, by simp [m]⟩,
        hadj_vx₀.symm⟩
    · exact (hy'_ne rfl).elim
  · rintro ⟨x₀, hx₀, hadj_x₀v⟩
    obtain ⟨_, m, hm, hmax, hmx₀⟩ := mem_gallaiEdmondsD.mp hx₀
    have hm_none : ∀ x, m x = none ↔ x = x₀ :=
      match_eq_none_iff_of_unmatched_one (by rw [hmax, hmax_K, hcard_K]; omega) hmx₀
    let m' : ((Σ w : V, Fin (a w)) ⊕ Unit) → Option ((Σ w : V, Fin (a w)) ⊕ Unit)
      | Sum.inl x => if x = x₀ then some (Sum.inr ()) else (m x).map Sum.inl
      | Sum.inr () => some (Sum.inl x₀)
    have hm' : H'.IsMatchOn Finset.univ m' := by
      refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
      · rcases p with x | ⟨⟩
        · dsimp only [m'] at hpq
          split_ifs at hpq with hx
          · subst hx
            cases hpq
            exact ⟨Finset.mem_univ _, Finset.mem_univ _, hadj_x₀v⟩
          · simp only [Option.map_eq_some_iff] at hpq
            obtain ⟨y, hy, rfl⟩ := hpq
            exact ⟨Finset.mem_univ _, Finset.mem_univ _,
              parallelization_adj.mp (hm.1 x y hy).2.2⟩
        · cases hpq
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, hadj_x₀v.symm⟩
      · rcases p with x | ⟨⟩
        · dsimp only [m'] at hpq
          split_ifs at hpq with hx
          · subst hx
            cases hpq
            rfl
          · simp only [Option.map_eq_some_iff] at hpq
            obtain ⟨y, hy, rfl⟩ := hpq
            have hyx₀ : y ≠ x₀ := fun heq ↦ by
              have hmy := hm.2 x y hy
              rw [heq, hmx₀] at hmy
              cases hmy
            simp [m', hyx₀, hm.2 x y hy]
        · cases hpq
          simp [m']
    have hm'_ne : ∀ p, m' p ≠ none := by
      rintro (x | ⟨⟩)
      · by_cases hx : x = x₀
        · simp [m', hx]
        · have hne : m x ≠ none := fun h ↦ hx ((hm_none x).mp h)
          simp [m', hx, hne]
      · simp [m']
    have hge :
        2 * t ≤ (parallelization G (⇑a + ⇑(Finsupp.single v 1))).maxMatchedOn Finset.univ := by
      rw [maxMatchedOn_univ_eq_of_iso hiso, ← hcard_H',
        ← matchedOn_eq_card_of_forall_ne_none hm'_ne]
      exact matchedOn_le_maxMatchedOn hm'
    by_contra hvC
    have hsub : ((Finsupp.single v 1).support : Set V) ⊆ Cᶜ := by
      intro w hw
      have hvw : w = v := by
        by_contra hne
        have := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
        rw [Finsupp.single_eq_of_ne hne] at this
        exact this rfl
      exact hvw ▸ hvC
    have hlt := hcol_iff.2 (Finsupp.single v 1) hsub
    omega

/-- **Claim 2** (`lem_construct_U_V` Claim 2): under `deg x^a = 2 * t - 1` (`1 ≤ t`) and
`I(G)^t : x^a = P_C` (`C` nonempty vertex cover), the Gallai–Edmonds `C`-part of `G_a` is empty.
-/
theorem claim2_gallaiEdmondsC_eq_empty {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V} (hcov : G.IsVertexCover C)
    (hC : C.Nonempty)
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    gallaiEdmondsC (parallelization G a) Finset.univ = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨m, hm, hmax⟩ := (parallelization G a).exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨y, hy, hzy⟩ := isMatchOn_max_mem_gallaiEdmondsC hm hmax hz
  have hadj : G.Adj z.1 y.1 := parallelization_adj.mp (hm.1 z y hzy).2.2
  have hclaim1 := claim1_mem_cover_iff_mem_openNbhd_D ht hdeg hC hcol
  rcases hcov hadj with hzC | hyC
  · obtain ⟨x, hxD, hxz⟩ := (hclaim1 z.1).mp hzC
    exact no_adj_gallaiEdmondsD_gallaiEdmondsC hxD hz (parallelization_adj.mpr hxz)
  · obtain ⟨x, hxD, hxy⟩ := (hclaim1 y.1).mp hyC
    exact no_adj_gallaiEdmondsD_gallaiEdmondsC hxD hy (parallelization_adj.mpr hxy)

/-- Under `deg x^a = 2 * t - 1` (`1 ≤ t`) and `I(G)^t : x^a = P_C` (`C` nonempty), the number
of components in `D(G_a)` equals `|A(G_a)| + 1`. -/
theorem card_gallaiEdmondsComps_eq_card_A_add_one {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V} (hC : C.Nonempty)
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    ((parallelization G a).gallaiEdmondsComps Finset.univ).card =
      ((parallelization G a).gallaiEdmondsA Finset.univ).card + 1 := by
  have hstruct := (thm_GE_structure (parallelization G a)).2.2.2
  have hcard : Fintype.card (Σ v : V, Fin (a v)) = 2 * t - 1 :=
    (card_parallelization_eq a).trans hdeg
  have hmax : (parallelization G a).maxMatchedOn Finset.univ = 2 * (t - 1) :=
    parallelization_maxMatchedOn_eq_of_colon_eq ht hdeg hC hcol
  rw [hcard, hmax] at hstruct
  omega

end GallaiEdmondsClaims

/-! ### Persistence of `v(I(G)^t) = 2 * t - 1` -/

section PersistenceTheorem

private lemma colon_ge_coordVarIdeal_add_edge {V k : Type*} [Fintype V] [Field k]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V} (hC : C.Nonempty)
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C)
    {u v : V} (huv : G.Adj u v) :
    ∀ w ∈ C,
      2 * (t + 1) ≤ (parallelization G
        (⇑(a + Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ) +
          ⇑(Finsupp.single w (1 : ℕ)))).maxMatchedOn Finset.univ := by
  classical
  have hmax_K : (parallelization G a).maxMatchedOn Finset.univ = 2 * (t - 1) :=
    parallelization_maxMatchedOn_eq_of_colon_eq ht hdeg hC hcol
  have hcard_K : Fintype.card (Σ x : V, Fin (a x)) = 2 * t - 1 :=
    (card_parallelization_eq a).trans hdeg
  intro w hwC
  obtain ⟨z, hzD, hzw⟩ :=
    (claim1_mem_cover_iff_mem_openNbhd_D ht hdeg hC hcol w).mp hwC
  obtain ⟨_, m, hm, hmax, hmz⟩ := mem_gallaiEdmondsD.mp hzD
  have hm_none : ∀ x, m x = none ↔ x = z :=
    match_eq_none_iff_of_unmatched_one (by rw [hmax, hmax_K, hcard_K]; omega) hmz
  let W'' := (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ Unit
  let π'' : W'' → V
    | Sum.inl x => x.1
    | Sum.inr (Sum.inl (Sum.inl ())) => u
    | Sum.inr (Sum.inl (Sum.inr ())) => v
    | Sum.inr (Sum.inr ()) => w
  let H'' : SimpleGraph W'' := G.comap π''
  let e₀ := (parallelTwoAddEquiv (⇑a) u v (⇑(Finsupp.single w (1 : ℕ)))).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (sigmaFinSingleOneEquiv w)))
  have hπ'' : ∀ x, π'' (e₀ x) = x.1 := by
    intro x
    rw [← parallelTwoAddProj_apply (⇑a) u v (⇑(Finsupp.single w (1 : ℕ))) x]
    dsimp only [e₀, Equiv.trans_apply]
    rcases parallelTwoAddEquiv (⇑a) u v (⇑(Finsupp.single w (1 : ℕ))) x with
      x' | ((⟨⟩ | ⟨⟩) | ⟨wy, ⟨iy, hiy⟩⟩)
    · rfl
    · rfl
    · rfl
    · have hwy : wy = w := by
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at hiy
        omega
      subst hwy
      rfl
  have hiso : parallelization G
      (⇑a + (⇑(Finsupp.single u (1 : ℕ)) : V → ℕ) +
        (⇑(Finsupp.single v (1 : ℕ)) : V → ℕ) +
        (⇑(Finsupp.single w (1 : ℕ)) : V → ℕ)) ≃g H'' :=
    parallelizationIsoComap e₀ hπ''
  let m'' : W'' → Option W''
    | Sum.inl x => if x = z then some (Sum.inr (Sum.inr ())) else (m x).map Sum.inl
    | Sum.inr (Sum.inl (Sum.inl ())) => some (Sum.inr (Sum.inl (Sum.inr ())))
    | Sum.inr (Sum.inl (Sum.inr ())) => some (Sum.inr (Sum.inl (Sum.inl ())))
    | Sum.inr (Sum.inr ()) => some (Sum.inl z)
  have hm'' : H''.IsMatchOn Finset.univ m'' := by
    refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
    · rcases p with x | ((⟨⟩ | ⟨⟩) | ⟨⟩)
      · dsimp only [m''] at hpq
        split_ifs at hpq with hxz
        · subst hxz
          cases hpq
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, hzw⟩
        · simp only [Option.map_eq_some_iff] at hpq
          obtain ⟨y, hy, rfl⟩ := hpq
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, parallelization_adj.mp (hm.1 x y hy).2.2⟩
      · cases hpq
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩
      · cases hpq
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, huv.symm⟩
      · cases hpq
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hzw.symm⟩
    · rcases p with x | ((⟨⟩ | ⟨⟩) | ⟨⟩)
      · dsimp only [m''] at hpq
        split_ifs at hpq with hxz
        · subst hxz
          cases hpq
          rfl
        · simp only [Option.map_eq_some_iff] at hpq
          obtain ⟨y, hy, rfl⟩ := hpq
          have hyz : y ≠ z := fun heq ↦ by
            have hmy := hm.2 x y hy
            rw [heq, hmz] at hmy
            cases hmy
          simp [m'', hyz, hm.2 x y hy]
      · cases hpq
        rfl
      · cases hpq
        rfl
      · cases hpq
        simp [m'']
  have hm''_ne : ∀ p : W'', m'' p ≠ none := by
    rintro (x | ((⟨⟩ | ⟨⟩) | ⟨⟩))
    · by_cases hx : x = z
      · simp [m'', hx]
      · have hne : m x ≠ none := fun h ↦ hx ((hm_none x).mp h)
        simp [m'', hx, hne]
    · simp [m'']
    · simp [m'']
    · simp [m'']
  have hcard_W'' : Fintype.card W'' = 2 * (t + 1) := by
    simp only [W'', Fintype.card_sum, Fintype.card_unit, hcard_K]
    omega
  rw [maxMatchedOn_univ_eq_of_iso ((parallelizationCastIso G
      (by simp only [Finsupp.coe_add])).trans hiso), ← hcard_W'',
    ← matchedOn_eq_card_of_forall_ne_none hm''_ne]
  exact matchedOn_le_maxMatchedOn hm''

private lemma tutte_parallelTwoAdd_lt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} {a : V →₀ ℕ} {C : Set V} (hcov : G.IsVertexCover C)
    {u v : V} {δ : V →₀ ℕ} (hδ : (δ.support : Set V) ⊆ Cᶜ)
    {Comps' : Finset (Finset ((Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y))))}
    {inA' : Finset ((Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y)))}
    (hdisjComps : (Comps' :
      Set (Finset ((Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y))))).PairwiseDisjoint
        id)
    (hodd : ∀ K' ∈ Comps', K'.Nonempty ∧ Odd K'.card)
    (hdisjSA : Disjoint (Comps'.biUnion id) inA')
    (hnoExtS : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ Comps'.biUnion id)
    (hnoExtA : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ inA')
    (huniv : Comps'.biUnion id ∪ inA' ∪
      Finset.univ.map ⟨fun y ↦ Sum.inr (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩ =
      Finset.univ)
    (htarget : (Comps'.biUnion id).card + inA'.card + 1 = 2 * (t + 1))
    (hhall : inA'.card + 1 ≤ Comps'.card)
    (hnb : ∀ K' ∈ Comps', ∀ p ∈ K',
      ∀ q, (G.comap (parallelTwoAddProj (⇑a) u v (⇑δ))).Adj p q → q ∈ K' ∨ q ∈ inA') :
    (parallelization G
      (⇑(a + Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ) + ⇑δ)).maxMatchedOn Finset.univ <
      2 * (t + 1) := by
  classical
  rw [maxMatchedOn_univ_eq_of_iso ((parallelizationCastIso G
    (by simp only [Finsupp.coe_add])).trans (parallelizationAddTwoAddIso G (⇑a) u v (⇑δ)))]
  let embExt : (Σ y : V, Fin (δ y)) ↪
      (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y)) :=
    ⟨fun y ↦ Sum.inr (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let inExt' := Finset.univ.map embExt
  have hdisjSE : Disjoint (Comps'.biUnion id) inExt' := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hp2
    exact hnoExtS y hp1
  have hdisjAE : Disjoint inA' inExt' := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hp2
    exact hnoExtA y hp1
  have hind' : ∀ p ∈ inExt', ∀ q ∈ inExt',
      ¬ (G.comap (parallelTwoAddProj (⇑a) u v (⇑δ))).Adj p q := by
    intro p hp q hq hadj
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_map.mp hq
    rcases hcov hadj with h1 | h2
    · exact hδ (Finset.mem_coe.mpr (mem_support_of_sigmaFin y₁)) h1
    · exact hδ (Finset.mem_coe.mpr (mem_support_of_sigmaFin y₂)) h2
  exact tutte_obstruction_no_matching hdisjComps hodd hdisjSA hdisjSE hdisjAE
    huniv htarget hhall hnb hind'

private lemma exists_edge_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (u : V) : ∃ v : V, G.Adj u v := by
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact (hwu rfl).elim
  | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

private lemma exists_adj_in_comp_of_three_le_card {W : Type*} {H : SimpleGraph W}
    {M : Finset W} (hconn : (H.induce (M : Set W)).Connected) (hcard : 3 ≤ M.card) :
    ∃ x ∈ M, ∃ y ∈ M, H.Adj x y := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  obtain ⟨p⟩ := hconn ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  cases p with
  | nil => exact (hxne rfl).elim
  | @cons _ y₀ _ hadj _ => exact ⟨x₀, hx₀, y₀.1, y₀.2, hadj⟩

/-- **Persistence Theorem**: if `G` is a finite connected simple graph with `|V| ≥ 2` and
`I(G)^t : x^a = P_C` with `t ≥ 1` and `deg x^a = 2 * t - 1`, then there exists an edge `{u, v}`
of `G` such that `I(G)^{t + 1} : (x^a x_u x_v) = P_C`. -/
theorem persistence_of_colon_eq {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1) {C : Set V}
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    ∃ u v : V, G.Adj u v ∧
      ((G.edgeIdeal k) ^ (t + 1)).colon
        {monomial (a + Finsupp.single u 1 + Finsupp.single v 1) (1 : k)} =
        coordVarIdeal k C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hP : coordVarIdeal k C ∈ ((G.edgeIdeal k) ^ t).associatedPrimes :=
    mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k C) hcol
  have hcov : G.IsVertexCover C :=
    isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow hP
  have hC : C.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨v₁, hadj⟩ := exists_edge_of_connected_nontrivial hconn v₀
    exact (hcov hadj).elim (fun h ↦ ⟨v₀, h⟩) (fun h ↦ ⟨v₁, h⟩)
  let K := parallelization G a
  let D := K.gallaiEdmondsD Finset.univ
  let A := K.gallaiEdmondsA Finset.univ
  let Comps := K.gallaiEdmondsComps Finset.univ
  have hclaim1 := claim1_mem_cover_iff_mem_openNbhd_D ht hdeg hC hcol
  have hCempty : gallaiEdmondsC K Finset.univ = ∅ :=
    claim2_gallaiEdmondsC_eq_empty ht hdeg hcov hC hcol
  have hDA_univ : D ∪ A = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_contra hnot
    rw [not_or] at hnot
    have hxC : x ∈ gallaiEdmondsC K Finset.univ :=
      mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2⟩
    rw [hCempty] at hxC
    exact Finset.notMem_empty x hxC
  have hComps_card : Comps.card = A.card + 1 :=
    card_gallaiEdmondsComps_eq_card_A_add_one ht hdeg hC hcol
  have hcard_K : Fintype.card (Σ w : V, Fin (a w)) = 2 * t - 1 :=
    (card_parallelization_eq a).trans hdeg
  have hDA_disj : Disjoint D A := K.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have hDA_card : D.card + A.card = 2 * t - 1 := by
    rw [← Finset.card_union_of_disjoint hDA_disj, hDA_univ, Finset.card_univ, hcard_K]
  have hprops := K.gallaiEdmondsComps_props Finset.univ
  have hstruct := (K.gallai_edmonds_structure Finset.univ).1
  have hnot_adj_D_ext : ∀ {d : Σ w : V, Fin (a w)} {δ : V →₀ ℕ},
      d ∈ D → (δ.support : Set V) ⊆ Cᶜ →
      ∀ y : Σ w : V, Fin (δ w), ¬ G.Adj d.1 y.1 := by
    intro d δ hd hδ y hadj
    have hyC : y.1 ∈ C := (hclaim1 y.1).mpr ⟨d, hd, hadj⟩
    exact hδ (Finset.mem_coe.mpr (mem_support_of_sigmaFin y)) hyC
  by_cases hcase1 : ∃ M₀ ∈ Comps, 3 ≤ M₀.card
  · obtain ⟨M₀, hM₀, hM₀_3⟩ := hcase1
    obtain ⟨x₀, hx₀M₀, y₀, hy₀M₀, hadj_xy⟩ :=
      exists_adj_in_comp_of_three_le_card (hprops.1 M₀ hM₀).2.2 hM₀_3
    let u := x₀.1
    let v := y₀.1
    have huv : G.Adj u v := parallelization_adj.mp hadj_xy
    refine ⟨u, v, huv, colon_eq_coordVarIdeal_iff_parallelization.mpr
      ⟨colon_ge_coordVarIdeal_add_edge ht hdeg hC hcol huv, fun δ hδ ↦ ?_⟩⟩
    let W' := (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y))
    let emb : (Σ x : V, Fin (a x)) ↪ W' := ⟨Sum.inl, Sum.inl_injective⟩
    let u_new : W' := Sum.inr (Sum.inl (Sum.inl ()))
    let v_new : W' := Sum.inr (Sum.inl (Sum.inr ()))
    let M₀' : Finset W' := insert u_new (insert v_new (M₀.map emb))
    let Comps' : Finset (Finset W') :=
      insert M₀' ((Comps.erase M₀).image (fun M ↦ M.map emb))
    let inA' : Finset W' := A.map emb
    have hu_not_map : ∀ M : Finset (Σ x : V, Fin (a x)), u_new ∉ M.map emb := by
      intro M hmem
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hmem
      dsimp only [u_new, emb] at h
      cases h
    have hv_not_map : ∀ M : Finset (Σ x : V, Fin (a x)), v_new ∉ M.map emb := by
      intro M hmem
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hmem
      dsimp only [v_new, emb] at h
      cases h
    have hu_ne_v : u_new ≠ v_new := fun h ↦ by dsimp only [u_new, v_new] at h; cases h
    have hM₀'_not : M₀' ∉ (Comps.erase M₀).image (fun M ↦ M.map emb) := by
      intro hmem
      obtain ⟨M, _, hMeq⟩ := Finset.mem_image.mp hmem
      exact hu_not_map M (hMeq ▸ Finset.mem_insert_self u_new _)
    have hdisjComps' : (Comps' : Set (Finset W')).PairwiseDisjoint id := by
      intro K₁ hK₁ K₂ hK₂ hne
      simp only [Finset.mem_coe, Comps', Finset.mem_insert, Finset.mem_image] at hK₁ hK₂
      rcases hK₁ with rfl | ⟨M₁, hM₁, rfl⟩ <;> rcases hK₂ with rfl | ⟨M₂, hM₂, rfl⟩
      · exact (hne rfl).elim
      · dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp2
        simp only [M₀', Finset.mem_insert, Finset.mem_map] at hp1
        rcases hp1 with h | h | ⟨x', hx', heq⟩
        · dsimp only [u_new] at h; cases h
        · dsimp only [v_new] at h; cases h
        · exact Finset.disjoint_left.mp
            (hprops.2.2.1 hM₀ (Finset.mem_of_mem_erase hM₂)
              (Finset.ne_of_mem_erase hM₂).symm) hx' (Sum.inl.inj heq ▸ hx)
      · dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp1
        simp only [M₀', Finset.mem_insert, Finset.mem_map] at hp2
        rcases hp2 with h | h | ⟨x', hx', heq⟩
        · dsimp only [u_new] at h; cases h
        · dsimp only [v_new] at h; cases h
        · exact Finset.disjoint_left.mp
            (hprops.2.2.1 hM₀ (Finset.mem_of_mem_erase hM₁)
              (Finset.ne_of_mem_erase hM₁).symm) hx' (Sum.inl.inj heq ▸ hx)
      · dsimp only [Function.onFun, id_eq]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hp1
        obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_map.mp hp2
        exact Finset.disjoint_left.mp
          (hprops.2.2.1 (Finset.mem_of_mem_erase hM₁) (Finset.mem_of_mem_erase hM₂)
            (fun h ↦ hne (congrArg _ h))) hx₁ (Sum.inl.inj heq ▸ hx₂)
    have hodd' : ∀ K' ∈ Comps', K'.Nonempty ∧ Odd K'.card := by
      intro K' hK'
      simp only [Comps', Finset.mem_insert, Finset.mem_image] at hK'
      rcases hK' with rfl | ⟨M, hM, rfl⟩
      · refine ⟨⟨u_new, Finset.mem_insert_self _ _⟩, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hu_ne_v, hu_not_map]),
          Finset.card_insert_of_notMem (hv_not_map M₀), Finset.card_map]
        obtain ⟨r, hr⟩ := hstruct M₀ hM₀
        exact ⟨r + 1, by omega⟩
      · have hM' := Finset.mem_of_mem_erase hM
        obtain ⟨x, hx⟩ := (hprops.1 M hM').1
        exact ⟨⟨emb x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩,
          by rw [Finset.card_map]; exact hstruct M hM'⟩
    have hbi_eq : Comps'.biUnion id = insert u_new (insert v_new (D.map emb)) := by
      ext p
      simp only [Finset.mem_biUnion, id_eq, Comps', Finset.mem_insert, Finset.mem_image,
        Finset.mem_map]
      constructor
      · rintro ⟨K', rfl | ⟨M, hM, rfl⟩, hpK'⟩
        · simp only [M₀', Finset.mem_insert, Finset.mem_map] at hpK'
          rcases hpK' with rfl | rfl | ⟨x, hx, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨x, (hprops.1 M₀ hM₀).2.1 hx, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hpK'
          exact Or.inr (Or.inr ⟨x, (hprops.1 M (Finset.mem_of_mem_erase hM)).2.1 hx, rfl⟩)
      · rintro (rfl | rfl | ⟨x, hxD, rfl⟩)
        · exact ⟨M₀', Or.inl rfl, Finset.mem_insert_self _ _⟩
        · exact ⟨M₀', Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · change x ∈ K.gallaiEdmondsD Finset.univ at hxD
          rw [← hprops.2.2.2, Finset.mem_biUnion] at hxD
          obtain ⟨M, hM, hxM⟩ := hxD
          by_cases hMM₀ : M = M₀
          · subst hMM₀
            exact ⟨M₀', Or.inl rfl, Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxM, rfl⟩))⟩
          · exact ⟨M.map emb, Or.inr ⟨M, Finset.mem_erase.mpr ⟨hMM₀, hM⟩, rfl⟩,
              Finset.mem_map.mpr ⟨x, hxM, rfl⟩⟩
    have hdisjSA : Disjoint (Comps'.biUnion id) inA' := by
      rw [hbi_eq, Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hp2
      simp only [u_new, v_new, emb, Finset.mem_insert, Finset.mem_map] at hp1
      rcases hp1 with h | h | ⟨x', hx'D, heq⟩
      · cases h
      · cases h
      · exact Finset.disjoint_left.mp hDA_disj (Sum.inl.inj heq ▸ hx'D) hxA
    have hnoExtS : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ Comps'.biUnion id := by
      intro y hy
      rw [hbi_eq] at hy
      simp only [u_new, v_new, emb, Finset.mem_insert, Finset.mem_map] at hy
      rcases hy with h | h | ⟨_, _, h⟩ <;> cases h
    have hnoExtA : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ inA' := by
      intro y hy
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
      cases h
    have huniv' : Comps'.biUnion id ∪ inA' ∪
        Finset.univ.map ⟨fun y ↦ Sum.inr (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩ =
        Finset.univ := by
      rw [hbi_eq]
      ext p
      refine ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ ?_⟩
      simp only [inA', Finset.mem_union, Finset.mem_insert, Finset.mem_map]
      rcases p with x | ((⟨⟩ | ⟨⟩) | y)
      · rcases Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ x) with hxD | hxA
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨x, hxD, rfl⟩)))
        · exact Or.inl (Or.inr ⟨x, hxA, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr ⟨y, Finset.mem_univ y, rfl⟩
    have htarget' : (Comps'.biUnion id).card + inA'.card + 1 = 2 * (t + 1) := by
      rw [hbi_eq, Finset.card_insert_of_notMem (by simp [hu_ne_v, hu_not_map]),
        Finset.card_insert_of_notMem (hv_not_map D), Finset.card_map, Finset.card_map]
      omega
    have hhall' : inA'.card + 1 ≤ Comps'.card := by
      have himg : ((Comps.erase M₀).image (fun M ↦ M.map emb)).card = (Comps.erase M₀).card :=
        Finset.card_image_of_injective _ (Finset.map_injective emb)
      rw [Finset.card_map, Finset.card_insert_of_notMem hM₀'_not, himg,
        Finset.card_erase_of_mem hM₀]
      have hpos : 0 < Comps.card := Finset.card_pos.mpr ⟨M₀, hM₀⟩
      omega
    have hnb' : ∀ K' ∈ Comps', ∀ p ∈ K',
        ∀ q, (G.comap (parallelTwoAddProj (⇑a) u v (⇑δ))).Adj p q → q ∈ K' ∨ q ∈ inA' := by
      intro K' hK' p hpK' q hadj
      simp only [Comps', Finset.mem_insert, Finset.mem_image] at hK'
      rcases hK' with rfl | ⟨M, hM, rfl⟩
      · have hpD : ∃ p₀ ∈ M₀, parallelTwoAddProj (⇑a) u v (⇑δ) p = p₀.1 := by
          simp only [M₀', Finset.mem_insert, Finset.mem_map] at hpK'
          rcases hpK' with rfl | rfl | ⟨x, hx, rfl⟩
          · exact ⟨x₀, hx₀M₀, rfl⟩
          · exact ⟨y₀, hy₀M₀, rfl⟩
          · exact ⟨x, hx, rfl⟩
        obtain ⟨p₀, hp₀M₀, hpeq⟩ := hpD
        have hadj_G : G.Adj p₀.1 (parallelTwoAddProj (⇑a) u v (⇑δ) q) := hpeq ▸ hadj
        rcases q with z | ((⟨⟩ | ⟨⟩) | y)
        · rcases Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ z) with hzD | hzA
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨z,
                hprops.2.1 M₀ hM₀ p₀ hp₀M₀ z hzD (parallelization_adj.mpr hadj_G), rfl⟩)))
          · exact Or.inr (Finset.mem_map.mpr ⟨z, hzA, rfl⟩)
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact (hnot_adj_D_ext ((hprops.1 M₀ hM₀).2.1 hp₀M₀) hδ y hadj_G).elim
      · obtain ⟨x, hxM, rfl⟩ := Finset.mem_map.mp hpK'
        have hM' := Finset.mem_of_mem_erase hM
        have hxD : x ∈ D := (hprops.1 M hM').2.1 hxM
        have hadj_G : G.Adj x.1 (parallelTwoAddProj (⇑a) u v (⇑δ) q) := hadj
        rcases q with z | ((⟨⟩ | ⟨⟩) | y)
        · rcases Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ z) with hzD | hzA
          · exact Or.inl (Finset.mem_map.mpr ⟨z,
              hprops.2.1 M hM' x hxM z hzD (parallelization_adj.mpr hadj_G), rfl⟩)
          · exact Or.inr (Finset.mem_map.mpr ⟨z, hzA, rfl⟩)
        · have hx₀M : x₀ ∈ M :=
            hprops.2.1 M hM' x hxM x₀ ((hprops.1 M₀ hM₀).2.1 hx₀M₀)
              (parallelization_adj.mpr hadj_G)
          exact (Finset.disjoint_left.mp
            (hprops.2.2.1 hM' hM₀ (Finset.ne_of_mem_erase hM)) hx₀M hx₀M₀).elim
        · have hy₀M : y₀ ∈ M :=
            hprops.2.1 M hM' x hxM y₀ ((hprops.1 M₀ hM₀).2.1 hy₀M₀)
              (parallelization_adj.mpr hadj_G)
          exact (Finset.disjoint_left.mp
            (hprops.2.2.1 hM' hM₀ (Finset.ne_of_mem_erase hM)) hy₀M hy₀M₀).elim
        · exact (hnot_adj_D_ext hxD hδ y hadj_G).elim
    exact tutte_parallelTwoAdd_lt hcov hδ hdisjComps' hodd' hdisjSA hnoExtS hnoExtA
      huniv' htarget' hhall' hnb'
  · push Not at hcase1
    have hcard1 : ∀ M ∈ Comps, M.card = 1 := fun M hM ↦ by
      have hne : M.Nonempty := (hprops.1 M hM).1
      obtain ⟨r, hr⟩ := hstruct M hM
      have hlt : M.card < 3 := hcase1 M hM
      have hpos : 0 < M.card := Finset.card_pos.mpr hne
      omega
    have hD_eq_Comps : D.card = Comps.card := by
      change (K.gallaiEdmondsD Finset.univ).card = Comps.card
      rw [← hprops.2.2.2, Finset.card_biUnion hprops.2.2.1]
      calc ∑ M ∈ Comps, M.card = ∑ _M ∈ Comps, 1 := Finset.sum_congr rfl hcard1
        _ = Comps.card := by simp
    by_cases hAne : A.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne
      obtain ⟨_, _, d₀, hd₀D, ha₀d₀⟩ := mem_gallaiEdmondsA.mp ha₀
      let u := a₀.1
      let v := d₀.1
      have huv : G.Adj u v := (parallelization_adj.mp ha₀d₀).symm
      refine ⟨u, v, huv, colon_eq_coordVarIdeal_iff_parallelization.mpr
        ⟨colon_ge_coordVarIdeal_add_edge ht hdeg hC hcol huv, fun δ hδ ↦ ?_⟩⟩
      let W' := (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y))
      let emb : (Σ x : V, Fin (a x)) ↪ W' := ⟨Sum.inl, Sum.inl_injective⟩
      let u_new : W' := Sum.inr (Sum.inl (Sum.inl ()))
      let v_new : W' := Sum.inr (Sum.inl (Sum.inr ()))
      let Comps' : Finset (Finset W') := insert {v_new} (D.image fun d ↦ {emb d})
      let inA' : Finset W' := insert u_new (A.map emb)
      have hdisjComps' : (Comps' : Set (Finset W')).PairwiseDisjoint id := by
        intro K₁ hK₁ K₂ hK₂ hne
        simp only [Finset.mem_coe, Comps', Finset.mem_insert, Finset.mem_image] at hK₁ hK₂
        rcases hK₁ with rfl | ⟨d₁, _, rfl⟩ <;> rcases hK₂ with rfl | ⟨d₂, _, rfl⟩
        · exact (hne rfl).elim
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_singleton]
          intro h; dsimp only [v_new, emb] at h; cases h
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_singleton]
          intro h; dsimp only [v_new, emb] at h; cases h
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_singleton]
          intro heq
          exact hne (by rw [heq])
      have hodd' : ∀ K' ∈ Comps', K'.Nonempty ∧ Odd K'.card := by
        intro K' hK'
        simp only [Comps', Finset.mem_insert, Finset.mem_image] at hK'
        rcases hK' with rfl | ⟨d, _, rfl⟩
        · exact ⟨⟨v_new, Finset.mem_singleton_self _⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨emb d, Finset.mem_singleton_self _⟩, ⟨0, rfl⟩⟩
      have hbi_eq : Comps'.biUnion id = insert v_new (D.map emb) := by
        ext p
        simp only [Finset.mem_biUnion, id_eq, Comps', Finset.mem_insert, Finset.mem_image,
          Finset.mem_map]
        constructor
        · rintro ⟨K', rfl | ⟨d, hd, rfl⟩, hp⟩
          · exact Or.inl (Finset.mem_singleton.mp hp)
          · exact Or.inr ⟨d, hd, (Finset.mem_singleton.mp hp).symm⟩
        · rintro (rfl | ⟨d, hd, rfl⟩)
          · exact ⟨{v_new}, Or.inl rfl, Finset.mem_singleton_self _⟩
          · exact ⟨{emb d}, Or.inr ⟨d, hd, rfl⟩, Finset.mem_singleton_self _⟩
      have hdisjSA : Disjoint (Comps'.biUnion id) inA' := by
        rw [hbi_eq, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [inA', Finset.mem_insert, Finset.mem_map] at hp1 hp2
        rcases hp1 with rfl | ⟨d, hdD, rfl⟩ <;> rcases hp2 with hp2 | ⟨x, hxA, heq⟩
        · dsimp only [v_new, u_new] at hp2; cases hp2
        · dsimp only [v_new, emb] at heq; cases heq
        · dsimp only [u_new, emb] at hp2; cases hp2
        · exact Finset.disjoint_left.mp hDA_disj (Sum.inl.inj heq ▸ hdD) hxA
      have hnoExtS : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ Comps'.biUnion id := by
        intro y hy
        rw [hbi_eq] at hy
        simp only [v_new, emb, Finset.mem_insert, Finset.mem_map] at hy
        rcases hy with h | ⟨_, _, h⟩ <;> cases h
      have hnoExtA : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ inA' := by
        intro y hy
        simp only [inA', u_new, emb, Finset.mem_insert, Finset.mem_map] at hy
        rcases hy with h | ⟨_, _, h⟩ <;> cases h
      have huniv' : Comps'.biUnion id ∪ inA' ∪
          Finset.univ.map ⟨fun y ↦ Sum.inr (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩ =
          Finset.univ := by
        rw [hbi_eq]
        ext p
        refine ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ ?_⟩
        simp only [inA', Finset.mem_union, Finset.mem_insert, Finset.mem_map]
        rcases p with x | ((⟨⟩ | ⟨⟩) | y)
        · rcases Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ x) with hxD | hxA
          · exact Or.inl (Or.inl (Or.inr ⟨x, hxD, rfl⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨x, hxA, rfl⟩))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inr ⟨y, Finset.mem_univ y, rfl⟩
      have hv_not_D : v_new ∉ D.map emb := by
        intro hmem
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hmem
        dsimp only [v_new, emb] at h
        cases h
      have hu_not_A : u_new ∉ A.map emb := by
        intro hmem
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hmem
        dsimp only [u_new, emb] at h
        cases h
      have htarget' : (Comps'.biUnion id).card + inA'.card + 1 = 2 * (t + 1) := by
        rw [hbi_eq, Finset.card_insert_of_notMem hv_not_D, Finset.card_map,
          Finset.card_insert_of_notMem hu_not_A, Finset.card_map]
        omega
      have hhall' : inA'.card + 1 ≤ Comps'.card := by
        have hv_not_img : {v_new} ∉ D.image (fun d ↦ ({emb d} : Finset W')) := by
          intro hmem
          obtain ⟨d, _, heq⟩ := Finset.mem_image.mp hmem
          have hmem' : v_new ∈ ({emb d} : Finset W') := heq ▸ Finset.mem_singleton_self _
          simp only [v_new, emb, Finset.mem_singleton] at hmem'
          cases hmem'
        have himg_card : (D.image (fun d ↦ ({emb d} : Finset W'))).card = D.card := by
          refine Finset.card_image_of_injective D fun d₁ d₂ h ↦ ?_
          have hm' : emb d₁ ∈ ({emb d₂} : Finset W') := h ▸ Finset.mem_singleton_self _
          exact emb.injective (Finset.mem_singleton.mp hm')
        rw [Finset.card_insert_of_notMem hu_not_A, Finset.card_map,
          Finset.card_insert_of_notMem hv_not_img, himg_card]
        omega
      have hnb' : ∀ K' ∈ Comps', ∀ p ∈ K',
          ∀ q, (G.comap (parallelTwoAddProj (⇑a) u v (⇑δ))).Adj p q → q ∈ K' ∨ q ∈ inA' := by
        intro K' hK' p hpK' q hadj
        have hpD : ∃ d ∈ D, parallelTwoAddProj (⇑a) u v (⇑δ) p = d.1 := by
          simp only [Comps', Finset.mem_insert, Finset.mem_image] at hK'
          rcases hK' with rfl | ⟨d, hd, rfl⟩
          · rw [Finset.mem_singleton.mp hpK']
            exact ⟨d₀, hd₀D, rfl⟩
          · rw [Finset.mem_singleton.mp hpK']
            exact ⟨d, hd, rfl⟩
        obtain ⟨d, hdD, hpeq⟩ := hpD
        have hadj_G : G.Adj d.1 (parallelTwoAddProj (⇑a) u v (⇑δ) q) := hpeq ▸ hadj
        rcases q with z | ((⟨⟩ | ⟨⟩) | y)
        · rcases Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ z) with hzD | hzA
          · exact (no_adj_D_of_card_one hcard1 hdD hzD (parallelization_adj.mpr hadj_G)).elim
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hzA, rfl⟩))
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact (no_adj_D_of_card_one hcard1 hdD hd₀D (parallelization_adj.mpr hadj_G)).elim
        · exact (hnot_adj_D_ext hdD hδ y hadj_G).elim
      exact tutte_parallelTwoAdd_lt hcov hδ hdisjComps' hodd' hdisjSA hnoExtS hnoExtA
        huniv' htarget' hhall' hnb'
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hD_card1 : D.card = 1 := by
        rw [hD_eq_Comps, hComps_card, hAne, Finset.card_empty]
      obtain ⟨d₀, hD_sing⟩ := Finset.card_eq_one.mp hD_card1
      have hd₀D : d₀ ∈ D := hD_sing ▸ Finset.mem_singleton_self d₀
      let u := d₀.1
      obtain ⟨v, huv⟩ := exists_edge_of_connected_nontrivial hconn u
      refine ⟨u, v, huv, colon_eq_coordVarIdeal_iff_parallelization.mpr
        ⟨colon_ge_coordVarIdeal_add_edge ht hdeg hC hcol huv, fun δ hδ ↦ ?_⟩⟩
      let W' := (Σ x : V, Fin (a x)) ⊕ (Unit ⊕ Unit) ⊕ (Σ y : V, Fin (δ y))
      let emb : (Σ x : V, Fin (a x)) ↪ W' := ⟨Sum.inl, Sum.inl_injective⟩
      let u_new : W' := Sum.inr (Sum.inl (Sum.inl ()))
      let v_new : W' := Sum.inr (Sum.inl (Sum.inr ()))
      let Comps' : Finset (Finset W') := {{emb d₀}, {u_new}}
      let inA' : Finset W' := {v_new}
      have hdisjComps' : (Comps' : Set (Finset W')).PairwiseDisjoint id := by
        intro K₁ hK₁ K₂ hK₂ hne
        simp only [Finset.mem_coe, Comps', Finset.mem_insert, Finset.mem_singleton] at hK₁ hK₂
        rcases hK₁ with rfl | rfl <;> rcases hK₂ with rfl | rfl
        · exact (hne rfl).elim
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_singleton]
          intro h; dsimp only [emb, u_new] at h; cases h
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_singleton]
          intro h; dsimp only [emb, u_new] at h; cases h
        · exact (hne rfl).elim
      have hodd' : ∀ K' ∈ Comps', K'.Nonempty ∧ Odd K'.card := by
        intro K' hK'
        simp only [Comps', Finset.mem_insert, Finset.mem_singleton] at hK'
        rcases hK' with rfl | rfl
        · exact ⟨⟨emb d₀, Finset.mem_singleton_self _⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨u_new, Finset.mem_singleton_self _⟩, ⟨0, rfl⟩⟩
      have hbi_eq : Comps'.biUnion id = {emb d₀, u_new} := by
        ext p
        simp [Comps']
      have hdisjSA : Disjoint (Comps'.biUnion id) inA' := by
        rw [hbi_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        constructor
        · intro h; simp only [inA', Finset.mem_singleton, emb, v_new] at h; cases h
        · intro h; simp only [inA', Finset.mem_singleton, u_new, v_new] at h; cases h
      have hnoExtS : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ Comps'.biUnion id := by
        intro y hy
        rw [hbi_eq] at hy
        simp only [u_new, emb, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h <;> cases h
      have hnoExtA : ∀ y : Σ y : V, Fin (δ y), Sum.inr (Sum.inr y) ∉ inA' := by
        intro y hy
        simp only [inA', v_new, Finset.mem_singleton] at hy
        cases hy
      have hall_d₀ : ∀ x : Σ w : V, Fin (a w), x = d₀ := fun x ↦ by
        have hxDA : x ∈ D ∪ A := hDA_univ.symm ▸ Finset.mem_univ x
        rw [hD_sing, hAne, Finset.union_empty, Finset.mem_singleton] at hxDA
        exact hxDA
      have huniv' : Comps'.biUnion id ∪ inA' ∪
          Finset.univ.map ⟨fun y ↦ Sum.inr (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩ =
          Finset.univ := by
        rw [hbi_eq]
        ext p
        refine ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ ?_⟩
        simp only [inA', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
        rcases p with x | ((⟨⟩ | ⟨⟩) | y)
        · exact Or.inl (Or.inl (Or.inl (congrArg emb (hall_d₀ x))))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨y, Finset.mem_univ y, rfl⟩
      have htarget' : (Comps'.biUnion id).card + inA'.card + 1 = 2 * (t + 1) := by
        rw [hbi_eq, Finset.card_insert_of_notMem (by simp [emb, u_new]),
          Finset.card_singleton, Finset.card_singleton]
        rw [hD_card1, hAne, Finset.card_empty] at hDA_card
        omega
      have hhall' : inA'.card + 1 ≤ Comps'.card := by
        rw [Finset.card_insert_of_notMem (by simp [emb, u_new]),
          Finset.card_singleton, Finset.card_singleton]
      have hnb' : ∀ K' ∈ Comps', ∀ p ∈ K',
          ∀ q, (G.comap (parallelTwoAddProj (⇑a) u v (⇑δ))).Adj p q → q ∈ K' ∨ q ∈ inA' := by
        intro K' hK' p hpK' q hadj
        have hpeq : parallelTwoAddProj (⇑a) u v (⇑δ) p = d₀.1 := by
          simp only [Comps', Finset.mem_insert, Finset.mem_singleton] at hK'
          rcases hK' with rfl | rfl <;> rw [Finset.mem_singleton.mp hpK'] <;> rfl
        have hadj_G : G.Adj d₀.1 (parallelTwoAddProj (⇑a) u v (⇑δ) q) := hpeq ▸ hadj
        rcases q with x | ((⟨⟩ | ⟨⟩) | y)
        · rw [hall_d₀ x] at hadj_G
          exact (G.loopless.irrefl d₀.1 hadj_G).elim
        · exact (G.loopless.irrefl d₀.1 hadj_G).elim
        · exact Or.inr (Finset.mem_singleton_self _)
        · exact (hnot_adj_D_ext hd₀D hδ y hadj_G).elim
      exact tutte_parallelTwoAdd_lt hcov hδ hdisjComps' hodd' hdisjSA hnoExtS hnoExtA
        huniv' htarget' hhall' hnb'

/-- If `v(I(G)^t) = 2 * t - 1` for a connected finite graph `G` with `|V| ≥ 2` and `t ≥ 1`,
then `v(I(G)^{t + 1}) = 2 * (t + 1) - 1`. -/
theorem vNumber_edgeIdeal_pow_add_one {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V] {t : ℕ} (ht : 1 ≤ t)
    (hv : vNumber ((G.edgeIdeal k) ^ t) = 2 * t - 1) :
    vNumber ((G.edgeIdeal k) ^ (t + 1)) = 2 * (t + 1) - 1 := by
  have hG : G ≠ ⊥ := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨v₁, hadj⟩ := exists_edge_of_connected_nontrivial hconn v₀
    exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨v₀, v₁, hadj⟩
  have hle_lb : 2 * (t + 1) - 1 ≤ vNumber ((G.edgeIdeal k) ^ (t + 1)) :=
    two_mul_sub_one_le_vNumber_edgeIdeal_pow hG (by omega)
  have hpow_mon : IsMonomialIdeal ((G.edgeIdeal k) ^ t) := (isMonomialIdeal_edgeIdeal G).pow t
  have hpow_ne : (G.edgeIdeal k) ^ t ≠ ⊤ := by
    intro htop
    have hle : (G.edgeIdeal k) ^ t ≤ coordVarIdeal k (Set.univ : Set V) := by
      have hGcov : G.IsVertexCover (Set.univ : Set V) := fun _ _ _ ↦ Or.inl trivial
      exact (Ideal.pow_le_self (by omega : t ≠ 0)).trans
        (edgeIdeal_le_coordVarIdeal_iff.mpr hGcov)
    rw [htop, top_le_iff] at hle
    exact (isPrime_coordVarIdeal k (Set.univ : Set V)).ne_top hle
  obtain ⟨S, a, _, hcol, hdeg_v⟩ := exists_monomial_witness_vNumber hpow_mon hpow_ne
  have hdeg : (a.sum fun _ e ↦ e) = 2 * t - 1 := by
    rw [← totalDegree_monomial (R := k) a (one_ne_zero : (1 : k) ≠ 0), hdeg_v, hv]
  obtain ⟨u, v, _, hcol'⟩ := persistence_of_colon_eq hconn ht hdeg hcol
  have hP' : coordVarIdeal k S ∈ ((G.edgeIdeal k) ^ (t + 1)).associatedPrimes :=
    mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k S) hcol'
  have hle_ub : vNumber ((G.edgeIdeal k) ^ (t + 1)) ≤
      (monomial (a + Finsupp.single u 1 + Finsupp.single v 1) (1 : k)).totalDegree :=
    vNumber_le_totalDegree_of_monomial hP' hcol'
  rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hdeg] at hle_ub
  omega

/-- For a connected finite graph `G` with `|V| ≥ 2`, if `v(I(G)^{t₀}) = 2 * t₀ - 1` (`t₀ ≥ 1`),
then `v(I(G)^t) = 2 * t - 1` for all `t ≥ t₀`. -/
theorem vNumber_edgeIdeal_pow_eq_of_le {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V] {t₀ t : ℕ} (ht₀ : 1 ≤ t₀)
    (hle : t₀ ≤ t) (hv : vNumber ((G.edgeIdeal k) ^ t₀) = 2 * t₀ - 1) :
    vNumber ((G.edgeIdeal k) ^ t) = 2 * t - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact vNumber_edgeIdeal_pow_add_one hconn (by omega) (ih (by omega))

end PersistenceTheorem

end Papers.arxiv_2609_09632
