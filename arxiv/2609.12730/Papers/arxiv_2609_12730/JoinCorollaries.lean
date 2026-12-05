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
public import Papers.arxiv_2609_12730.HilbertSeries
public import Papers.arxiv_2609_12730.PrimaryMultiplicity
public import Papers.arxiv_2609_12730.DeterminantalHilbert
public import Papers.arxiv_2609_12730.JoinHilbertSeries

import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FinCases

/-!
# Arbitrary-Join Hilbert Series, Dimension, Height, Multipartite Graphs, and Benchmark Figures

Under standard Lean axioms, this module completes Section 3
(`arx-corrected.tex:209-245, 283-328, 392-435`):

* **Theorem 3.7** (`hilbertSeries_join`, `hilbertSeries_join_eq_joinNumeratorPoly`): Hilbert series
  of $H * H'$ for arbitrary graphs `H` and `H'` on nonempty finite vertex types via Kumar's
  decomposition, Lemma 3.3, and Lemma 3.6.
* **Corollary 3.8** (`krullDimQuotient_join`, `hilbertCoeff_zero_join`, `height_toNat_join`,
  `height_join`): Krull dimension, multiplicity, and height of $J_{m, H * H'}$.
* **Corollary 3.9** (`hilbertSeries_completeMultipartite_eq_sum`,
  `hilbertSeries_completeMultipartite`, `krullDimQuotient_completeMultipartite`,
  `hilbertCoeff_zero_completeMultipartite`, `krullDimQuotient_completeMultipartite_of_antitone`,
  `hilbertCoeff_zero_completeMultipartite_of_antitone`): Hilbert series, dimension, and
  multiplicity of complete $r$-partite graphs $K_{p_1, \ldots, p_r}$.
* **Figures 1 and 2** (`hilbertSeries_figJoinGraph`, `krullDimQuotient_figJoinGraph`,
  `hilbertCoeff_zero_figJoinGraph`, `hilbertSeries_figPartialJoinGraph`,
  `krullDimQuotient_figPartialJoinGraph`, `hilbertCoeff_zero_figPartialJoinGraph`): concrete
  evaluations of `figJoinGraph` and `figPartialJoinGraph`.
-/

public section

namespace Papers.arxiv_2609_12730

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Theorem 3.7: Hilbert series of the join of arbitrary graphs -/

section JoinArbitrary

private lemma genBinomEdgeIdeal_ne_top (K : Type*) [Field K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : genBinomEdgeIdeal K m G ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G)

private lemma hilbertSeries_kumar_eq (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    hilbertSeries K (genBinomEdgeIdeal K m G) +
        hilbertSeries K (genBinomEdgeIdeal K m (deleteVertex (cliqueCompletion G v) v)) =
      hilbertSeries K (genBinomEdgeIdeal K m (cliqueCompletion G v)) +
        hilbertSeries K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  rw [genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v, hilbertSeries_inf_eq K
      (isHomogeneous_genBinomEdgeIdeal K m _)
      ((isHomogeneous_varIdeal K m _).sup (isHomogeneous_liftDeleteVertexIdeal K m G v)),
    cliqueCompletion_sup_varIdeal_sup_liftDeleteVertexIdeal K m G v,
    hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal K m G v,
    hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal K m (cliqueCompletion G v) v]
  ring

private lemma hilbertSeries_completeGraph_eq_of_equiv (K : Type*) [Field K] (m : ℕ)
    {V V' : Type*} (e : V ≃ V') :
    hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
      hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V')) :=
  hilbertSeries_genBinomEdgeIdeal_iso K m ⟨e, by simp⟩

private lemma not_connected_sum_top_unit {V : Type*} [Finite V] [Nonempty V]
    (H : SimpleGraph V) : ¬ (H ⊕g (⊤ : SimpleGraph Unit)).Connected := by
  let _ := Fintype.ofFinite V
  intro hc
  have hc1 := (numComponents_eq_one_iff_connected (H ⊕g (⊤ : SimpleGraph Unit))).mpr hc
  rw [numComponents_sum, numComponents_top] at hc1
  have h1 : 1 ≤ numComponents H := by
    let _ := Fintype.ofFinite H.ConnectedComponent
    rw [numComponents_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
  omega

private lemma hilbertSeries_join_of_add_unit_left (K : Type*) [Field K] (m : ℕ) {V W : Type*}
    [Finite V] [Nonempty V] [Finite W] (H : SimpleGraph V) (H' : SimpleGraph W)
    (hExt :
      hilbertSeries K (genBinomEdgeIdeal K m ((H ⊕g (⊤ : SimpleGraph Unit)).join H')) =
        hilbertSeries K (genBinomEdgeIdeal K m (H ⊕g (⊤ : SimpleGraph Unit))) +
          hilbertSeries K (genBinomEdgeIdeal K m H') +
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph ((V ⊕ Unit) ⊕ W))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W))) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let q := Fintype.card W
  let eW : W ≃ Fin q := Fintype.equivFin W
  let eUnit : Fin 1 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Subsingleton.elim _ i, fun _ ↦ rfl⟩
  let H₁ : SimpleGraph (V ⊕ Unit) := H ⊕g (⊤ : SimpleGraph Unit)
  let G' : SimpleGraph ((V ⊕ Unit) ⊕ W) := H₁.join H'
  let w : (V ⊕ Unit) ⊕ W := .inl (.inr ())
  let delEquiv : {z : (V ⊕ Unit) ⊕ W // z ≠ w} ≃ V ⊕ W :=
    { toFun := fun x ↦ match x with
        | ⟨.inl (.inl u), _⟩ => .inl u
        | ⟨.inl (.inr ()), h⟩ => (h rfl).elim
        | ⟨.inr y, _⟩ => .inr y
      invFun := Sum.elim (fun u ↦ ⟨.inl (.inl u), by simp [w]⟩) (fun y ↦ ⟨.inr y, by simp [w]⟩)
      left_inv := fun ⟨x, h⟩ ↦ by rcases x with (_ | ⟨⟩) | _ <;> [rfl; exact (h rfl).elim; rfl]
      right_inv := fun x ↦ by cases x <;> rfl }
  have hdelG'_iso : deleteVertex G' w ≃g H.join H' := ⟨delEquiv, fun {a b} ↦ by
    rcases a with ⟨(_ | ⟨⟩) | _, ha⟩ <;> rcases b with ⟨(_ | ⟨⟩) | _, hb⟩ <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim |
        simp [G', H₁, delEquiv]⟩
  have hdelCl_iso : deleteVertex (cliqueCompletion G' w) w ≃g H.join (⊤ : SimpleGraph W) :=
    ⟨delEquiv, fun {a b} ↦ by
      rcases a with ⟨(_ | ⟨⟩) | y₁, ha⟩ <;> rcases b with ⟨(_ | ⟨⟩) | y₂, hb⟩
      · simp [G', H₁, w, cliqueCompletion_adj, delEquiv]
      · exact (hb rfl).elim
      · simp [G', H₁, w, cliqueCompletion_adj, delEquiv]
      · exact (ha rfl).elim
      · exact (ha rfl).elim
      · exact (ha rfl).elim
      · simp [G', H₁, w, cliqueCompletion_adj, delEquiv]
      · exact (hb rfl).elim
      · simp only [deleteVertex_adj, cliqueCompletion_adj, ne_eq, Set.mem_insert_iff,
          SimpleGraph.mem_neighborSet, G', H₁, w, delEquiv, Equiv.coe_fn_mk,
          SimpleGraph.join_adj_inr, SimpleGraph.top_adj, SimpleGraph.join_adj_inl_inr,
          reduceCtorEq, false_or, and_self, and_true, Sum.inr.injEq]
        exact ⟨Or.inr, fun h ↦ h.elim SimpleGraph.Adj.ne id⟩⟩
  have hjoinTop_iso : H.join (⊤ : SimpleGraph W) ≃g H.join (⊤ : SimpleGraph (Fin q)) :=
    ⟨Equiv.sumCongr (Equiv.refl V) eW, fun {a b} ↦ by cases a <;> cases b <;> simp⟩
  let eqvFin : V ⊕ Fin (q + 1) ≃ (V ⊕ Unit) ⊕ W :=
    { toFun := fun x ↦ match x with
        | .inl u => .inl (.inl u)
        | .inr k => if hk : k.1 < q then .inr (eW.symm ⟨k.1, hk⟩) else .inl (.inr ())
      invFun := fun x ↦ match x with
        | .inl (.inl u) => .inl u
        | .inl (.inr ()) => .inr (Fin.last q)
        | .inr y => .inr (eW y).castSucc
      left_inv := fun x ↦ by
        cases x with
        | inl _ => rfl
        | inr k =>
          dsimp only; split_ifs with hk
          · exact congrArg Sum.inr (Fin.ext (by simp))
          · exact congrArg Sum.inr (Fin.ext (by have := k.2; change q = k.1; omega))
      right_inv := fun x ↦ by
        rcases x with (_ | ⟨⟩) | y
        · rfl
        · simp [Fin.last]
        · dsimp only [Equiv.symm_apply_apply]; simp [(eW y).2] }
  have hclG'_iso : cliqueCompletion G' w ≃g partialJoinComplete H (q + 1) q :=
    ⟨eqvFin.symm, fun {a b} ↦ by
      rcases a with (_ | ⟨⟩) | y₁ <;> rcases b with (_ | ⟨⟩) | y₂
      · simp [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def]
      · simp [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def]
      · simp [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def]
      · simp [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def]
      · simp [eqvFin, G', H₁, w, partialJoinComplete_def]
      · simp only [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def,
          Equiv.coe_fn_symm_mk, partialJoin_adj_inr, SimpleGraph.top_adj,
          SimpleGraph.join_adj_inl_inr, ne_eq, reduceCtorEq, not_false_eq_true,
          Set.mem_insert_iff, SimpleGraph.mem_neighborSet, or_true, true_and]
        exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ (Fin.castSucc_lt_last _).ne.symm⟩
      · simp [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def]
      · simp only [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def,
          Equiv.coe_fn_symm_mk, partialJoin_adj_inr, SimpleGraph.top_adj,
          SimpleGraph.join_adj_inr_inl, SimpleGraph.join_adj_inl_inr, ne_eq, reduceCtorEq,
          not_false_eq_true, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, or_true, true_and]
        exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ (Fin.castSucc_lt_last _).ne⟩
      · simp only [eqvFin, G', H₁, w, cliqueCompletion_adj, partialJoinComplete_def,
          Equiv.coe_fn_symm_mk, partialJoin_adj_inr, SimpleGraph.top_adj,
          SimpleGraph.join_adj_inr, SimpleGraph.join_adj_inl_inr, ne_eq, Sum.inr.injEq,
          Set.mem_insert_iff, SimpleGraph.mem_neighborSet, reduceCtorEq, false_or, and_self,
          Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]
        exact ⟨fun h ↦ Or.inr ⟨h, trivial⟩, fun h ↦ h.elim SimpleGraph.Adj.ne And.left⟩⟩
  have hkumar := hilbertSeries_kumar_eq K m G' w
  rw [hilbertSeries_genBinomEdgeIdeal_iso K m hdelCl_iso,
    hilbertSeries_genBinomEdgeIdeal_iso K m hjoinTop_iso,
    hilbertSeries_join_complete K m H q,
    hilbertSeries_genBinomEdgeIdeal_iso K m hclG'_iso,
    hilbertSeries_partialJoinComplete K m H (Nat.lt_succ_self q),
    hilbertSeries_genBinomEdgeIdeal_iso K m hdelG'_iso, hExt,
    hilbertSeries_genBinomEdgeIdeal_sum, show q + 1 - q = 1 by omega,
    hilbertSeries_completeGraph_eq_of_equiv K m eUnit,
    hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumCongr (Equiv.refl V) eUnit),
    hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumCongr (Equiv.refl V) eW).symm,
    hilbertSeries_completeGraph_eq_of_equiv K m eqvFin] at hkumar
  exact eq_sub_of_add_eq' (by linear_combination -hkumar)

private lemma hilbertSeries_join_of_not_connected_right (K : Type*) [Field K] (m : ℕ)
    {V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (H : SimpleGraph V) {H' : SimpleGraph W} (hH' : ¬ H'.Connected) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) :=
  hilbertSeries_join_of_add_unit_left K m H H'
    (hilbertSeries_join_of_not_connected K m (not_connected_sum_top_unit H) hH')

/-- **Theorem 3.7 (Bridge form).** For arbitrary simple graphs `H` and `H'` on nonempty finite
vertex types `V` and `W`,
`HS(S/J_{m, H * H'}) = HS(S_H/J_{m, H}) + HS(S_{H'}/J_{m, H'}) + HS(S/J_{m, K_{p+q}}) -
HS(S_p/J_{m, K_p}) - HS(S_q/J_{m, K_q})`. -/
theorem hilbertSeries_join (K : Type*) [Field K] (m : ℕ) {V W : Type*}
    [Finite V] [Nonempty V] [Finite W] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) := by
  have hExt :
      hilbertSeries K (genBinomEdgeIdeal K m ((H' ⊕g (⊤ : SimpleGraph Unit)).join H)) =
        hilbertSeries K (genBinomEdgeIdeal K m (H' ⊕g (⊤ : SimpleGraph Unit))) +
          hilbertSeries K (genBinomEdgeIdeal K m H) +
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph ((W ⊕ Unit) ⊕ V))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (W ⊕ Unit))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) := by
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m
        (SimpleGraph.Iso.joinComm :
          (H' ⊕g (⊤ : SimpleGraph Unit)).join H ≃g H.join (H' ⊕g (⊤ : SimpleGraph Unit))),
      hilbertSeries_join_of_not_connected_right K m H (not_connected_sum_top_unit H'),
      hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumComm V (W ⊕ Unit))]
    ring
  have hSwap := hilbertSeries_join_of_add_unit_left K m H' H hExt
  rw [hilbertSeries_genBinomEdgeIdeal_iso K m (SimpleGraph.Iso.joinComm : H'.join H ≃g H.join H'),
    hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumComm W V)] at hSwap
  rw [hSwap]
  ring

/-- **Theorem 3.7 (Rational form).** Explicit Hilbert series formula for `H.join H'` using
`joinNumeratorPoly` when `1 ≤ m`. -/
theorem hilbertSeries_join_eq_joinNumeratorPoly (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (H : SimpleGraph V) (H' : SimpleGraph W) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        ((joinNumeratorPoly m (Fintype.card V) (Fintype.card W) : Polynomial ℤ) :
          PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + Fintype.card V + Fintype.card W - 1)).val := by
  rw [hilbertSeries_join K m H H', joinNumeratorPoly_mul_invOneSubPow K hm V W]
  ring

end JoinArbitrary

/-! ### Corollary 3.8: Dimension, height, and multiplicity of $H * H'$ -/

section JoinDimHeightMultiplicity

private lemma hilbertSeries_mul_one_sub_pow_of_le (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (hI_ne : I ≠ ⊤)
    {D : ℕ} (hle : krullDimQuotient K I ≤ D) :
    hilbertSeries K I * (1 - PowerSeries.X) ^ D =
      ((hilbertNumerator K I * (1 - Polynomial.X) ^ (D - krullDimQuotient K I) : Polynomial ℤ) :
        PowerSeries ℤ) := by
  have hexp : D = krullDimQuotient K I + (D - krullDimQuotient K I) := by omega
  conv_lhs => rw [hexp, pow_add, ← mul_assoc,
    hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI hI_ne]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X]

private lemma invOneSubPow_mul_one_sub_pow_of_le {a D : ℕ} (ha : a ≤ D) :
    (PowerSeries.invOneSubPow ℤ a).val * (1 - PowerSeries.X) ^ D =
      (((1 - Polynomial.X) ^ (D - a) : Polynomial ℤ) : PowerSeries ℤ) := by
  have hexp : D = a + (D - a) := by omega
  conv_lhs => rw [hexp, pow_add, ← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow ℤ _).val_inv, one_mul]
  simp

private lemma eval_one_mul_one_sub_pow (Q : Polynomial ℤ) (k : ℕ) :
    (Q * (1 - Polynomial.X) ^ k).eval 1 = if k = 0 then Q.eval 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp

private lemma ite_sub_eq_zero_iff {a b : ℕ} (h : a ≤ b) {α : Type*} (x y : α) :
    (if b - a = 0 then x else y) = (if a = b then x else y) := by
  split_ifs <;> first | rfl | omega

private lemma krullDimQuotient_and_hilbertCoeff_zero_join (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (H : SimpleGraph V) (H' : SimpleGraph W) :
    let dH := krullDimQuotient K (genBinomEdgeIdeal K m H)
    let dH' := krullDimQuotient K (genBinomEdgeIdeal K m H')
    let dK := m + Fintype.card V + Fintype.card W - 1
    let D := max dH (max dH' dK)
    krullDimQuotient K (genBinomEdgeIdeal K m (H.join H')) = D ∧
      hilbertCoeff K (genBinomEdgeIdeal K m (H.join H')) 0 =
        (if dH = D then hilbertCoeff K (genBinomEdgeIdeal K m H) 0 else 0) +
          (if dH' = D then hilbertCoeff K (genBinomEdgeIdeal K m H') 0 else 0) +
          (if dK = D then ((m + Fintype.card V + Fintype.card W - 2).choose (m - 1) : ℤ)
            else 0) := by
  intro dH dH' dK D
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW : 1 ≤ Fintype.card W := Fintype.card_pos
  have hJH : (genBinomEdgeIdeal K m (H.join H')).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin m × (V ⊕ W)) K) :=
    isHomogeneous_genBinomEdgeIdeal K m _
  have hJH_ne : genBinomEdgeIdeal K m (H.join H') ≠ ⊤ := genBinomEdgeIdeal_ne_top K m _
  have hd_VW : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) = dK := by
    rw [krullDimQuotient_genBinomEdgeIdeal_top K hm (V ⊕ W), Fintype.card_sum]; omega
  have hd_V : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
      m + Fintype.card V - 1 := krullDimQuotient_genBinomEdgeIdeal_top K hm V
  have hd_W : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) =
      m + Fintype.card W - 1 := krullDimQuotient_genBinomEdgeIdeal_top K hm W
  have hle_H : dH ≤ D := le_max_left _ _
  have hle_H' : dH' ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hle_dK : dK ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hlt_V : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) < D := by omega
  have hlt_W : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) < D := by omega
  let QH := hilbertNumerator K (genBinomEdgeIdeal K m H) * (1 - Polynomial.X) ^ (D - dH)
  let QH' := hilbertNumerator K (genBinomEdgeIdeal K m H') * (1 - Polynomial.X) ^ (D - dH')
  let QVW := hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) *
    (1 - Polynomial.X) ^ (D - dK)
  let QV := hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) *
    (1 - Polynomial.X) ^ (D - krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)))
  let QW := hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) *
    (1 - Polynomial.X) ^ (D - krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)))
  let Q : Polynomial ℤ := QH + QH' + QVW - QV - QW
  have hmul : hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) * (1 - PowerSeries.X) ^ D =
      (Q : PowerSeries ℤ) := by
    rw [hilbertSeries_join K m H H', sub_mul, sub_mul, add_mul, add_mul,
      hilbertSeries_mul_one_sub_pow_of_le K (isHomogeneous_genBinomEdgeIdeal K m H)
        (genBinomEdgeIdeal_ne_top K m H) hle_H,
      hilbertSeries_mul_one_sub_pow_of_le K (isHomogeneous_genBinomEdgeIdeal K m H')
        (genBinomEdgeIdeal_ne_top K m H') hle_H',
      hilbertSeries_mul_one_sub_pow_of_le K
        (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W)))
        (genBinomEdgeIdeal_ne_top K m _) (hd_VW ▸ hle_dK),
      hilbertSeries_mul_one_sub_pow_of_le K
        (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph V))
        (genBinomEdgeIdeal_ne_top K m _) hlt_V.le,
      hilbertSeries_mul_one_sub_pow_of_le K
        (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph W))
        (genBinomEdgeIdeal_ne_top K m _) hlt_W.le]
    simp only [Q, QH, QH', QVW, QV, QW, hd_VW, Polynomial.coe_add, Polynomial.coe_sub]; rfl
  have hev_Q : Q.eval 1 =
      (if dH = D then hilbertCoeff K (genBinomEdgeIdeal K m H) 0 else 0) +
        (if dH' = D then hilbertCoeff K (genBinomEdgeIdeal K m H') 0 else 0) +
        (if dK = D then ((m + Fintype.card V + Fintype.card W - 2).choose (m - 1) : ℤ)
          else 0) := by
    have hV0 : QV.eval 1 = 0 := by
      dsimp only [QV]; rw [eval_one_mul_one_sub_pow]; split_ifs <;> first | rfl | omega
    have hW0 : QW.eval 1 = 0 := by
      dsimp only [QW]; rw [eval_one_mul_one_sub_pow]; split_ifs <;> first | rfl | omega
    have hH1 : QH.eval 1 = if dH = D then hilbertCoeff K (genBinomEdgeIdeal K m H) 0 else 0 := by
      dsimp only [QH]
      rw [eval_one_mul_one_sub_pow, hilbertCoeff_zero_eq_eval_one, ite_sub_eq_zero_iff hle_H]
    have hH'1 : QH'.eval 1 =
        if dH' = D then hilbertCoeff K (genBinomEdgeIdeal K m H') 0 else 0 := by
      dsimp only [QH']
      rw [eval_one_mul_one_sub_pow, hilbertCoeff_zero_eq_eval_one, ite_sub_eq_zero_iff hle_H']
    have hVW1 : QVW.eval 1 =
        if dK = D then ((m + Fintype.card V + Fintype.card W - 2).choose (m - 1) : ℤ) else 0 := by
      dsimp only [QVW]
      rw [eval_one_mul_one_sub_pow, ← hilbertCoeff_zero_eq_eval_one,
        hilbertCoeff_zero_genBinomEdgeIdeal_top K hm (V ⊕ W), Fintype.card_sum,
        ite_sub_eq_zero_iff hle_dK, add_assoc]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, hH1, hH'1, hVW1, hV0, hW0, sub_zero]
  have hcH : 1 ≤ hilbertCoeff K (genBinomEdgeIdeal K m H) 0 :=
    one_le_hilbertCoeff_zero K (isHomogeneous_genBinomEdgeIdeal K m H)
      (genBinomEdgeIdeal_ne_top K m H)
  have hcH' : 1 ≤ hilbertCoeff K (genBinomEdgeIdeal K m H') 0 :=
    one_le_hilbertCoeff_zero K (isHomogeneous_genBinomEdgeIdeal K m H')
      (genBinomEdgeIdeal_ne_top K m H')
  have hcK : 1 ≤ ((m + Fintype.card V + Fintype.card W - 2).choose (m - 1) : ℤ) :=
    Int.ofNat_le.mpr (Nat.choose_pos (by omega))
  have hpos : 1 ≤ Q.eval 1 := by
    rw [hev_Q]
    split_ifs <;> omega
  obtain ⟨hdim, hnum⟩ :=
    krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hJH hJH_ne hmul (by omega)
  refine ⟨hdim, ?_⟩
  rw [hilbertCoeff_zero_eq_eval_one, hnum, hev_Q]

/-- **Corollary 3.8 (Dimension of $H * H'$).** -/
theorem krullDimQuotient_join (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V W : Type*}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    krullDimQuotient K (genBinomEdgeIdeal K m (H.join H')) =
      max (krullDimQuotient K (genBinomEdgeIdeal K m H))
        (max (krullDimQuotient K (genBinomEdgeIdeal K m H'))
          (m + Fintype.card V + Fintype.card W - 1)) :=
  (krullDimQuotient_and_hilbertCoeff_zero_join K hm H H').1

/-- **Multiplicity of $H * H'$** for `1 ≤ m`: `e_0(S / J_{m, H * H'})` is the sum of the
multiplicities of the terms among `H`, `H'`, and `K_{|V| + |W|}` attaining `dim(S / J_{m, H * H'})`.
-/
theorem hilbertCoeff_zero_join (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V W : Type*}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    let dH := krullDimQuotient K (genBinomEdgeIdeal K m H)
    let dH' := krullDimQuotient K (genBinomEdgeIdeal K m H')
    let dK := m + Fintype.card V + Fintype.card W - 1
    let D := max dH (max dH' dK)
    hilbertCoeff K (genBinomEdgeIdeal K m (H.join H')) 0 =
      (if dH = D then hilbertCoeff K (genBinomEdgeIdeal K m H) 0 else 0) +
        (if dH' = D then hilbertCoeff K (genBinomEdgeIdeal K m H') 0 else 0) +
        (if dK = D then ((m + Fintype.card V + Fintype.card W - 2).choose (m - 1) : ℤ)
          else 0) :=
  (krullDimQuotient_and_hilbertCoeff_zero_join K hm H H').2

/-- **Corollary 3.8 (Natural-number height of $J_{m, H * H'}$).** -/
theorem height_toNat_join (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V W : Type*}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    (genBinomEdgeIdeal K m (H.join H')).height.toNat =
      min (m * Fintype.card W + (genBinomEdgeIdeal K m H).height.toNat)
        (min (m * Fintype.card V + (genBinomEdgeIdeal K m H').height.toNat)
          ((m - 1) * (Fintype.card V + Fintype.card W - 1))) := by
  have hJ := height_toNat_add_krullDimQuotient_eq K (genBinomEdgeIdeal_ne_top K m (H.join H'))
  have hH := height_toNat_add_krullDimQuotient_eq K (genBinomEdgeIdeal_ne_top K m H)
  have hH' := height_toNat_add_krullDimQuotient_eq K (genBinomEdgeIdeal_ne_top K m H')
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hJ
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hH hH'
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW : 1 ≤ Fintype.card W := Fintype.card_pos
  have hmul : m * (Fintype.card V + Fintype.card W) = m * Fintype.card V + m * Fintype.card W :=
    Nat.mul_add m _ _
  have hK : (m - 1) * (Fintype.card V + Fintype.card W - 1) +
      (m + Fintype.card V + Fintype.card W - 1) = m * (Fintype.card V + Fintype.card W) := by
    zify [hm, (by omega : 1 ≤ Fintype.card V + Fintype.card W),
      (by omega : 1 ≤ m + Fintype.card V + Fintype.card W)]
    ring
  rw [krullDimQuotient_join K hm H H'] at hJ
  omega

/-- **Corollary 3.8 (`ℕ∞`-valued height of $J_{m, H * H'}$).** -/
theorem height_join (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V W : Type*}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    (genBinomEdgeIdeal K m (H.join H')).height =
      min ((m * Fintype.card W : ℕ) + (genBinomEdgeIdeal K m H).height)
        (min ((m * Fintype.card V : ℕ) + (genBinomEdgeIdeal K m H').height)
          (((m - 1) * (Fintype.card V + Fintype.card W - 1) : ℕ) : ℕ∞)) := by
  have hneJ := Ideal.height_ne_top (genBinomEdgeIdeal_ne_top K m (H.join H'))
  have hneH := Ideal.height_ne_top (genBinomEdgeIdeal_ne_top K m H)
  have hneH' := Ideal.height_ne_top (genBinomEdgeIdeal_ne_top K m H')
  rw [← ENat.natCast_toNat hneJ, ← ENat.natCast_toNat hneH, ← ENat.natCast_toNat hneH',
    height_toNat_join K hm H H']
  norm_cast

end JoinDimHeightMultiplicity

/-! ### Corollary 3.9: Complete $r$-partite graphs $K_{p_1, \ldots, p_r}$ -/

section CompleteMultipartite

private def completeMultipartiteFinOneIso (p : Fin 1 → ℕ) :
    SimpleGraph.completeMultipartiteGraph (fun j : Fin 1 ↦ Fin (p j)) ≃g edgelessGraph (p 0) where
  toEquiv :=
    { toFun := fun x ↦ Fin.cast (congrArg p (Subsingleton.elim x.1 0)) x.2
      invFun := fun y ↦ ⟨0, y⟩
      left_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {a b} := by
    rcases a with ⟨i, _⟩; rcases b with ⟨j, _⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp

private def completeMultipartiteSuccIso {r : ℕ} (p : Fin (r + 1) → ℕ) :
    SimpleGraph.completeMultipartiteGraph (fun j : Fin (r + 1) ↦ Fin (p j)) ≃g
      (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (Fin.init p j))).join
        (edgelessGraph (p (Fin.last r))) where
  toEquiv :=
    { toFun := fun ⟨i, x⟩ ↦ Fin.lastCases (fun y ↦ Sum.inr y) (fun j y ↦ Sum.inl ⟨j, y⟩) i x
      invFun := fun | .inl ⟨j, y⟩ => ⟨j.castSucc, y⟩ | .inr y => ⟨Fin.last r, y⟩
      left_inv := fun ⟨i, _⟩ ↦ by induction i using Fin.lastCases <;> simp
      right_inv := by rintro (⟨_, _⟩ | _) <;> simp }
  map_rel_iff' {a b} := by
    rcases a with ⟨i₁, _⟩; rcases b with ⟨i₂, _⟩
    induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases <;>
      simp [(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne.symm]

private lemma hilbertSeries_edgelessGraph (K : Type*) [Field K] (m q : ℕ) :
    hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph q)) =
      (PowerSeries.invOneSubPow ℤ (m * q)).val := by
  rw [edgelessGraph_def, genBinomEdgeIdeal_bot, hilbertSeries_bot, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Telescoping Hilbert-series decomposition of
`SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j))` (`1 ≤ r`). -/
theorem hilbertSeries_completeMultipartite_eq_sum (K : Type*) [Field K] {m r : ℕ} (hr : 1 ≤ r)
    (p : Fin r → ℕ) (hp : ∀ j, 1 ≤ p j) :
    hilbertSeries K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) =
      ∑ j : Fin r,
        (hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph (p j))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j))))) +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (∑ j : Fin r, p j)))) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · have h0 : ∑ j : Fin (0 + 1), p j = p 0 := Fin.sum_univ_one p
      rw [hilbertSeries_genBinomEdgeIdeal_iso K m (completeMultipartiteFinOneIso p),
        Fin.sum_univ_one, h0]
      ring
    · let pInit := Fin.init p
      let q := p (Fin.last r)
      have hpInit : ∀ j : Fin r, 1 ≤ pInit j := fun j ↦ hp j.castSucc
      have _ : Nonempty (Σ j : Fin r, Fin (pInit j)) := ⟨⟨⟨0, hr1⟩, ⟨0, hpInit ⟨0, hr1⟩⟩⟩⟩
      have _ : Nonempty (Fin q) := ⟨⟨0, hp (Fin.last r)⟩⟩
      have hcard : Fintype.card ((Σ j : Fin r, Fin (pInit j)) ⊕ Fin q) = ∑ j : Fin (r + 1), p j :=
        by
          rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_castSucc]
          simp [pInit, q, Fin.init]
      have hsum_top := hilbertSeries_completeGraph_eq_of_equiv K m (Fintype.equivFinOfCardEq hcard)
      have hinit_top := hilbertSeries_completeGraph_eq_of_equiv K m
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp :
          Fintype.card (Σ j : Fin r, Fin (pInit j)) = ∑ j : Fin r, pInit j))
      have hrhs :
          ∑ j : Fin (r + 1),
              (hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph (p j))) -
                hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j))))) =
            (∑ x : Fin r,
              (hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph (pInit x))) -
                hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (pInit x)))))) +
              (hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph q)) -
                hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin q)))) :=
        Fin.sum_univ_castSucc _
      rw [hilbertSeries_genBinomEdgeIdeal_iso K m (completeMultipartiteSuccIso p),
        hilbertSeries_join K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (pInit j)))
          (edgelessGraph q),
        ih hr1 pInit hpInit, hsum_top, hinit_top, hrhs]
      ring

/-- **Corollary 3.9 (Explicit rational Hilbert series of $K_{p_1, \ldots, p_r}$).** -/
theorem hilbertSeries_completeMultipartite (K : Type*) [Field K] {m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) :
    hilbertSeries K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) =
      ∑ j : Fin r,
        ((PowerSeries.invOneSubPow ℤ (m * p j)).val -
          ((∑ i ∈ Finset.range (min m (p j)),
              (((m - 1).choose i * (p j - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i :
                Polynomial ℤ) : PowerSeries ℤ) *
            (PowerSeries.invOneSubPow ℤ (m + p j - 1)).val) +
        ((∑ i ∈ Finset.range (min m (∑ j : Fin r, p j)),
            (((m - 1).choose i * (∑ j : Fin r, p j - 1).choose i : ℕ) : ℤ) •
              Polynomial.X ^ i : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + ∑ j : Fin r, p j - 1)).val := by
  have hn : 1 ≤ ∑ j : Fin r, p j :=
    (hp ⟨0, by omega⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  rw [hilbertSeries_completeMultipartite_eq_sum K (by omega) p hp,
    hilbertSeries_genBinomEdgeIdeal_top_fin K hm hn]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hilbertSeries_edgelessGraph, hilbertSeries_genBinomEdgeIdeal_top_fin K hm (hp j)]

private lemma krullDimQuotient_and_hilbertCoeff_zero_completeMultipartite (K : Type*) [Field K]
    {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) :
    let n := ∑ j : Fin r, p j
    let pMax := Finset.univ.sup p
    let t := (Finset.univ.filter fun j ↦ p j = pMax).card
    krullDimQuotient K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) =
        max (m * pMax) (m + n - 1) ∧
      hilbertCoeff K
          (genBinomEdgeIdeal K m
            (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) 0 =
        if m * pMax < m + n - 1 then ((m + n - 2).choose (m - 1) : ℤ)
        else if m + n - 1 < m * pMax then (t : ℤ)
        else (t : ℤ) + ((m + n - 2).choose (m - 1) : ℤ) := by
  intro n pMax t
  let G := SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j))
  let D := max (m * pMax) (m + n - 1)
  have hI_hom : (genBinomEdgeIdeal K m G).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin m × Σ j : Fin r, Fin (p j)) K) :=
    isHomogeneous_genBinomEdgeIdeal K m _
  have hI_ne : genBinomEdgeIdeal K m G ≠ ⊤ := genBinomEdgeIdeal_ne_top K m _
  have hp_lt : ∀ j : Fin r, p j < n := fun j ↦ by
    let k : Fin r := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjk : j ≠ k := by
      intro h; simp only [k] at h
      split_ifs at h with h0 <;> exact absurd (congrArg Fin.val h) (by simp [h0])
    have hsum : p j + p k ≤ n := by
      simpa [Finset.sum_pair hjk] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, k} : Finset (Fin r)))
          fun _ _ _ ↦ Nat.zero_le _
    have := hp k; omega
  have hle_j (j : Fin r) : m * p j ≤ D :=
    (Nat.mul_le_mul_left m (Finset.le_sup (Finset.mem_univ j))).trans (le_max_left _ _)
  have hlt_Kj (j : Fin r) :
      krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j)))) < D := by
    rw [krullDimQuotient_genBinomEdgeIdeal_top_fin K hm (hp j)]
    exact (by have := hp_lt j; omega : m + p j - 1 < m + n - 1).trans_le (le_max_right _ _)
  have hn : 1 ≤ n :=
    (hp ⟨0, by omega⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hd_Kn : krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n))) =
      m + n - 1 := krullDimQuotient_genBinomEdgeIdeal_top_fin K hm hn
  let Qj (j : Fin r) : Polynomial ℤ :=
    (1 - Polynomial.X) ^ (D - m * p j) -
      hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j)))) *
        (1 - Polynomial.X) ^
          (D - krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j)))))
  let Qn : Polynomial ℤ :=
    hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n))) *
      (1 - Polynomial.X) ^ (D - (m + n - 1))
  let Q : Polynomial ℤ := (∑ j : Fin r, Qj j) + Qn
  have hmul : hilbertSeries K (genBinomEdgeIdeal K m G) *
      (1 - PowerSeries.X) ^ D = (Q : PowerSeries ℤ) := by
    rw [hilbertSeries_completeMultipartite_eq_sum K (by omega) p hp, add_mul, Finset.sum_mul]
    have hKn_mul := hilbertSeries_mul_one_sub_pow_of_le K
      (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n)))
      (genBinomEdgeIdeal_ne_top K m _) (hd_Kn ▸ le_max_right (m * pMax) (m + n - 1))
    rw [hd_Kn] at hKn_mul
    have hsum_mul : ∑ j : Fin r,
        (hilbertSeries K (genBinomEdgeIdeal K m (edgelessGraph (p j))) -
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j))))) *
          (1 - PowerSeries.X) ^ D =
        ((∑ j : Fin r, Qj j : Polynomial ℤ) : PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_mul, hilbertSeries_edgelessGraph, invOneSubPow_mul_one_sub_pow_of_le (hle_j j),
        hilbertSeries_mul_one_sub_pow_of_le K
          (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (p j))))
          (genBinomEdgeIdeal_ne_top K m _) (hlt_Kj j).le]
      simp [Qj]
    rw [hsum_mul, hKn_mul]
    simp only [Q, Qn, D, Polynomial.coe_add]
  have hev_j (j : Fin r) : (Qj j).eval 1 = if m * p j = D then 1 else 0 := by
    dsimp only [Qj]
    rw [Polynomial.eval_sub, eval_one_mul_one_sub_pow, ite_eq_right_iff.mpr (by
        have := hlt_Kj j; omega),
      sub_zero, ← one_mul ((1 - Polynomial.X : Polynomial ℤ) ^ _), eval_one_mul_one_sub_pow,
      Polynomial.eval_one, ite_sub_eq_zero_iff (hle_j j)]
  have hev_sum : (∑ j : Fin r, Qj j).eval 1 = if m * pMax = D then (t : ℤ) else 0 := by
    rw [Polynomial.eval_finsetSum]
    simp_rw [hev_j]
    split_ifs with hD
    · simp only [t, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : m * p j = D ↔ p j = pMax := by
        rw [← hD]
        exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hm h, fun h ↦ by rw [h]⟩
      split_ifs with h1 h2 <;> simp_all
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m * p j ≠ D := fun h ↦ hD (le_antisymm (le_max_left _ _)
        (h ▸ Nat.mul_le_mul_left m (Finset.le_sup (Finset.mem_univ j))))
      split_ifs <;> first | contradiction | rfl
  have hev_Qn : Qn.eval 1 =
      if m + n - 1 = D then ((m + n - 2).choose (m - 1) : ℤ) else 0 := by
    dsimp only [Qn]
    rw [eval_one_mul_one_sub_pow, ← hilbertCoeff_zero_eq_eval_one,
      hilbertCoeff_zero_genBinomEdgeIdeal_top_fin K hm hn,
      ite_sub_eq_zero_iff (le_max_right (m * pMax) (m + n - 1))]
  have hev_Q : Q.eval 1 =
      if m * pMax < m + n - 1 then ((m + n - 2).choose (m - 1) : ℤ)
      else if m + n - 1 < m * pMax then (t : ℤ)
      else (t : ℤ) + ((m + n - 2).choose (m - 1) : ℤ) := by
    dsimp only [Q]
    rw [Polynomial.eval_add, hev_sum, hev_Qn]
    dsimp only [D]
    split_ifs <;> omega
  have ht_pos : 1 ≤ t := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
    exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩⟩
  have hch_pos : 1 ≤ (m + n - 2).choose (m - 1) := Nat.choose_pos (by omega)
  have hQ_pos : Q.eval 1 ≠ 0 := by rw [hev_Q]; split_ifs <;> omega
  obtain ⟨hdim, hnum⟩ :=
    krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hI_hom hI_ne hmul hQ_pos
  refine ⟨hdim, ?_⟩
  rw [hilbertCoeff_zero_eq_eval_one, hnum, hev_Q]

/-- **Corollary 3.9 (Krull dimension of $S / J_{m, K_{p_1, \ldots, p_r}}$).** -/
theorem krullDimQuotient_completeMultipartite (K : Type*) [Field K] {m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) :
    krullDimQuotient K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) =
      max (m * Finset.univ.sup p) (m + (∑ j : Fin r, p j) - 1) :=
  (krullDimQuotient_and_hilbertCoeff_zero_completeMultipartite K hm hr hp).1

/-- **Corollary 3.9 (Multiplicity of $S / J_{m, K_{p_1, \ldots, p_r}}$)** in general form. -/
theorem hilbertCoeff_zero_completeMultipartite (K : Type*) [Field K] {m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) :
    let n := ∑ j : Fin r, p j
    let pMax := Finset.univ.sup p
    let t := (Finset.univ.filter fun j ↦ p j = pMax).card
    hilbertCoeff K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) 0 =
      if m * pMax < m + n - 1 then ((m + n - 2).choose (m - 1) : ℤ)
      else if m + n - 1 < m * pMax then (t : ℤ)
      else (t : ℤ) + ((m + n - 2).choose (m - 1) : ℤ) :=
  (krullDimQuotient_and_hilbertCoeff_zero_completeMultipartite K hm hr hp).2

/-- **Corollary 3.9 (Krull dimension of $S / J_{m, K_{p_1, \ldots, p_r}}$)** when `p` is
antitone ($p_1 \ge \cdots \ge p_r$). -/
theorem krullDimQuotient_completeMultipartite_of_antitone (K : Type*) [Field K] {m r : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) (hp_anti : Antitone p) :
    krullDimQuotient K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) =
      max (m * p ⟨0, by omega⟩) (m + ∑ j : Fin r, p j - 1) := by
  let _ : NeZero r := ⟨by omega⟩
  have hsup : Finset.univ.sup p = p ⟨0, by omega⟩ :=
    le_antisymm (Finset.sup_le fun j _ ↦ hp_anti (Fin.zero_le j))
      (Finset.le_sup (Finset.mem_univ (⟨0, by omega⟩ : Fin r)))
  rw [krullDimQuotient_completeMultipartite K hm hr hp, hsup]

/-- **Corollary 3.9 (Multiplicity of $S / J_{m, K_{p_1, \ldots, p_r}}$)** under the sorted
ordering $p_1 = \cdots = p_t > p_{t+1} \ge \cdots \ge p_r$ (`arx-corrected.tex:425-431`). -/
theorem hilbertCoeff_zero_completeMultipartite_of_antitone (K : Type*) [Field K] {m r t : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r) {p : Fin r → ℕ} (hp : ∀ j, 1 ≤ p j) (hp_anti : Antitone p)
    (htr : t ≤ r) (hp_eq : ∀ j : Fin r, j.1 < t → p j = p ⟨0, by omega⟩)
    (hp_drop : ∀ h : t < r, p ⟨t, h⟩ < p ⟨0, by omega⟩) :
    let n := ∑ j : Fin r, p j
    hilbertCoeff K
        (genBinomEdgeIdeal K m
          (SimpleGraph.completeMultipartiteGraph (fun j : Fin r ↦ Fin (p j)))) 0 =
      if m * p ⟨0, by omega⟩ < m + n - 1 then ((m + n - 2).choose (m - 1) : ℤ)
      else if m + n - 1 < m * p ⟨0, by omega⟩ then (t : ℤ)
      else (t : ℤ) + ((m + n - 2).choose (m - 1) : ℤ) := by
  let _ : NeZero r := ⟨by omega⟩
  have hsup : Finset.univ.sup p = p ⟨0, by omega⟩ :=
    le_antisymm (Finset.sup_le fun j _ ↦ hp_anti (Fin.zero_le j))
      (Finset.le_sup (Finset.mem_univ (⟨0, by omega⟩ : Fin r)))
  have hcard : (Finset.univ.filter fun j ↦ p j = p ⟨0, by omega⟩).card = t := by
    have hfilt : (Finset.univ.filter fun j : Fin r ↦ p j = p ⟨0, by omega⟩) =
        Finset.univ.filter fun j : Fin r ↦ j.1 < t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, hp_eq j⟩
      have hlt : t < r := lt_of_le_of_lt (Nat.le_of_not_lt hnot) j.2
      have hle : p j ≤ p ⟨t, hlt⟩ := hp_anti (Nat.le_of_not_lt hnot)
      have hlt0 := hp_drop hlt
      omega
    rw [hfilt]
    calc (Finset.univ.filter fun j : Fin r ↦ j.1 < t).card
        = (Finset.univ : Finset (Fin t)).card :=
          Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin t))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
            (fun k _ ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 htr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      _ = t := Finset.card_fin t
  rw [hilbertCoeff_zero_completeMultipartite K hm hr hp, hsup, hcard]

end CompleteMultipartite

/-! ### Concrete evaluations on Figure 1 (`figJoinGraph`) and Figure 2 (`figPartialJoinGraph`) -/

section BenchmarkFigures

private def edgeOneTwoIso :
    SimpleGraph.edge (1 : Fin 3) 2 ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1)) where
  toEquiv :=
    { toFun := fun i ↦ if i = 0 then .inr 0 else if i = 1 then .inl 0 else .inl 1
      invFun := fun | .inl i => if i = 0 then 1 else 2 | .inr _ => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> rfl }
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> simp [SimpleGraph.edge_adj]

private lemma detPoly_fin_two {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (min m 2),
        (((m - 1).choose i * (2 - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i) =
      1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [show min m 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Int.ofNat_sub hm]

private lemma hilbertSeries_top_fin_two (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin 2))) =
      ((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (m + 1)).val := by
  rw [hilbertSeries_genBinomEdgeIdeal_top_fin K hm (by omega : 1 ≤ 2), detPoly_fin_two hm]
  rfl

private lemma hilbertSeries_edgeOneTwo (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertSeries K (genBinomEdgeIdeal K m (SimpleGraph.edge (1 : Fin 3) 2)) =
      ((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (2 * m + 1)).val := by
  rw [hilbertSeries_genBinomEdgeIdeal_iso K m edgeOneTwoIso, hilbertSeries_genBinomEdgeIdeal_sum,
    hilbertSeries_top_fin_two K hm, show (⊤ : SimpleGraph (Fin 1)) = ⊥ from by
      ext x y; obtain rfl := Subsingleton.elim x y; simp,
    genBinomEdgeIdeal_bot, hilbertSeries_bot, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_one, mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add,
    show m + 1 + m = 2 * m + 1 by omega]

private lemma krullDimQuotient_and_hilbertCoeff_zero_edgeOneTwo (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) :
    krullDimQuotient K (genBinomEdgeIdeal K m (SimpleGraph.edge (1 : Fin 3) 2)) = 2 * m + 1 ∧
      hilbertCoeff K (genBinomEdgeIdeal K m (SimpleGraph.edge (1 : Fin 3) 2)) 0 = (m : ℤ) := by
  have hmul : hilbertSeries K (genBinomEdgeIdeal K m (SimpleGraph.edge (1 : Fin 3) 2)) *
      (1 - PowerSeries.X) ^ (2 * m + 1) =
      ((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [hilbertSeries_edgeOneTwo K hm, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow ℤ _).val_inv, mul_one]
  have hev : (1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X).eval 1 = (m : ℤ) := by simp
  obtain ⟨hdim, hnum⟩ := krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K
    (isHomogeneous_genBinomEdgeIdeal K m _) (genBinomEdgeIdeal_ne_top K m _) hmul
    (by rw [hev]; omega)
  refine ⟨hdim, ?_⟩
  rw [hilbertCoeff_zero_eq_eval_one, hnum, hev]

/-- **Figure 1 (`figJoinGraph`) Hilbert series** (`arx-corrected.tex:210-245`, Theorem 3.2 /
3.7). -/
theorem hilbertSeries_figJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertSeries K (genBinomEdgeIdeal K m figJoinGraph) =
      (PowerSeries.invOneSubPow ℤ (3 * m)).val +
        ((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (2 * m + 1)).val +
        ((joinNumeratorPoly m 3 3 : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + 5)).val := by
  rw [figJoinGraph_def, hilbertSeries_join_eq_joinNumeratorPoly K hm figJoinLeft figJoinRight,
    figJoinLeft_def, genBinomEdgeIdeal_bot, hilbertSeries_bot, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, figJoinRight_def, hilbertSeries_edgeOneTwo K hm]
  simp [mul_comm m 3]

/-- **Figure 1 (`figJoinGraph`) Krull dimension**: `max (3 * m) (m + 5)` for `1 ≤ m`. -/
theorem krullDimQuotient_figJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    krullDimQuotient K (genBinomEdgeIdeal K m figJoinGraph) = max (3 * m) (m + 5) := by
  rw [figJoinGraph_def, krullDimQuotient_join K hm figJoinLeft figJoinRight, figJoinLeft_def,
    genBinomEdgeIdeal_bot, krullDimQuotient_bot, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, figJoinRight_def,
    (krullDimQuotient_and_hilbertCoeff_zero_edgeOneTwo K hm).1]
  omega

/-- **Figure 1 (`figJoinGraph`) multiplicity**: `(m + 4).choose (m - 1)` for `m ≤ 2`, and `1`
for `3 ≤ m`. -/
theorem hilbertCoeff_zero_figJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertCoeff K (genBinomEdgeIdeal K m figJoinGraph) 0 =
      if m ≤ 2 then ((m + 4).choose (m - 1) : ℤ) else 1 := by
  rw [figJoinGraph_def, hilbertCoeff_zero_join K hm figJoinLeft figJoinRight, figJoinLeft_def,
    genBinomEdgeIdeal_bot, krullDimQuotient_bot, hilbertCoeff_bot,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, figJoinRight_def,
    (krullDimQuotient_and_hilbertCoeff_zero_edgeOneTwo K hm).1]
  rw [show m + 3 + 3 - 1 = m + 5 by omega, show m + 3 + 3 - 2 = m + 4 by omega]
  split_ifs <;> omega

/-- **Figure 2 (`figPartialJoinGraph`) Hilbert series** (`arx-corrected.tex:284-327`,
Lemma 3.3). -/
theorem hilbertSeries_figPartialJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertSeries K (genBinomEdgeIdeal K m figPartialJoinGraph) =
      (((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X) ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (3 * m + 2)).val +
        ((∑ i ∈ Finset.range (min m 7),
            (((m - 1).choose i * (6).choose i : ℕ) : ℤ) • Polynomial.X ^ i : Polynomial ℤ) :
              PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + 6)).val -
        ((∑ i ∈ Finset.range (min m 5),
            (((m - 1).choose i * (4).choose i : ℕ) : ℤ) • Polynomial.X ^ i : Polynomial ℤ) :
              PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + 4)).val := by
  have h7 := hilbertSeries_completeGraph_eq_of_equiv K m
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 3 ⊕ Fin 4) = 7))
  have h5 := hilbertSeries_completeGraph_eq_of_equiv K m
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 3 ⊕ Fin (4 - 2)) = 5))
  rw [figPartialJoinGraph_def,
    hilbertSeries_partialJoinComplete K m figPartialLeft (by omega : 2 < 4),
    figPartialLeft_def, hilbertSeries_edgeOneTwo K hm, show (4 - 2 : ℕ) = 2 by omega,
    hilbertSeries_top_fin_two K hm, h7, hilbertSeries_genBinomEdgeIdeal_top_fin K hm (by omega),
    h5, hilbertSeries_genBinomEdgeIdeal_top_fin K hm (by omega)]
  have hprod :
      (((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (2 * m + 1)).val) *
        (((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + 1)).val) =
      (((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X) ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (3 * m + 2)).val := by
    calc _ = (((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
            ((1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ)) *
          ((PowerSeries.invOneSubPow ℤ (2 * m + 1)).val *
            (PowerSeries.invOneSubPow ℤ (m + 1)).val) := by ring
      _ = _ := by
          rw [← Units.val_mul, ← PowerSeries.invOneSubPow_add, ← Polynomial.coe_mul, ← sq,
            show 2 * m + 1 + (m + 1) = 3 * m + 2 by omega]
  rw [hprod]; rfl

private lemma krullDimQuotient_and_hilbertCoeff_zero_figPartialJoinGraph (K : Type*) [Field K]
    {m : ℕ} (hm : 1 ≤ m) :
    krullDimQuotient K (genBinomEdgeIdeal K m figPartialJoinGraph) = max (3 * m + 2) (m + 6) ∧
      hilbertCoeff K (genBinomEdgeIdeal K m figPartialJoinGraph) 0 =
        if m = 1 then 1 else if m = 2 then 11 else (m : ℤ) ^ 2 := by
  let D := max (3 * m + 2) (m + 6)
  have hI_hom : (genBinomEdgeIdeal K m figPartialJoinGraph).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin m × (Fin 3 ⊕ Fin 4)) K) :=
    isHomogeneous_genBinomEdgeIdeal K m _
  have hI_ne : genBinomEdgeIdeal K m figPartialJoinGraph ≠ ⊤ := genBinomEdgeIdeal_ne_top K m _
  let P7 : Polynomial ℤ := ∑ i ∈ Finset.range (min m 7),
    (((m - 1).choose i * (6).choose i : ℕ) : ℤ) • Polynomial.X ^ i
  let P5 : Polynomial ℤ := ∑ i ∈ Finset.range (min m 5),
    (((m - 1).choose i * (4).choose i : ℕ) : ℤ) • Polynomial.X ^ i
  let Q : Polynomial ℤ :=
    (1 + Polynomial.C ((m : ℤ) - 1) * Polynomial.X) ^ 2 * (1 - Polynomial.X) ^ (D - (3 * m + 2)) +
      P7 * (1 - Polynomial.X) ^ (D - (m + 6)) - P5 * (1 - Polynomial.X) ^ (D - (m + 4))
  have hmul : hilbertSeries K (genBinomEdgeIdeal K m figPartialJoinGraph) *
      (1 - PowerSeries.X) ^ D = (Q : PowerSeries ℤ) := by
    rw [hilbertSeries_figPartialJoinGraph K hm, sub_mul, add_mul, mul_assoc,
      invOneSubPow_mul_one_sub_pow_of_le (le_max_left _ _), mul_assoc,
      invOneSubPow_mul_one_sub_pow_of_le (le_max_right _ _), mul_assoc,
      invOneSubPow_mul_one_sub_pow_of_le ((by omega : m + 4 ≤ m + 6).trans (le_max_right _ _))]
    simp only [Q, P7, P5, D, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul]
  have hev7 : P7.eval 1 = ((m + 5).choose (m - 1) : ℤ) := by
    rw [show m + 5 = m + 7 - 2 by omega,
      ← hilbertCoeff_zero_genBinomEdgeIdeal_top_fin K (m := m) (n := 7) hm (by omega),
      hilbertCoeff_zero_eq_eval_one, hilbertNumerator_genBinomEdgeIdeal_top K hm (Fin 7),
      Fintype.card_fin]
  have hev_Q : Q.eval 1 =
      (if 3 * m + 2 = D then (m : ℤ) ^ 2 else 0) +
        (if m + 6 = D then ((m + 5).choose (m - 1) : ℤ) else 0) := by
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_add, eval_one_mul_one_sub_pow,
      eval_one_mul_one_sub_pow, eval_one_mul_one_sub_pow,
      show (if D - (m + 4) = 0 then P5.eval 1 else 0) = 0 from
        ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
      sub_zero, hev7,
      ite_sub_eq_zero_iff (le_max_left (3 * m + 2) (m + 6)),
      ite_sub_eq_zero_iff (le_max_right (3 * m + 2) (m + 6))]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_one, add_sub_cancel]
    rfl
  have hev_Q_cases : Q.eval 1 = if m = 1 then 1 else if m = 2 then 11 else (m : ℤ) ^ 2 := by
    rw [hev_Q]
    rcases show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega with rfl | rfl | hm3
    · simp [D]
    · simp [D, Nat.choose_one_right]
    · dsimp only [D]; split_ifs <;> omega
  have hQ_pos : Q.eval 1 ≠ 0 := by rw [hev_Q_cases]; split_ifs <;> positivity
  obtain ⟨hdim, hnum⟩ :=
    krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hI_hom hI_ne hmul hQ_pos
  refine ⟨hdim, ?_⟩
  rw [hilbertCoeff_zero_eq_eval_one, hnum, hev_Q_cases]

/-- **Figure 2 (`figPartialJoinGraph`) Krull dimension**: `max (3 * m + 2) (m + 6)` for `1 ≤ m`.
-/
theorem krullDimQuotient_figPartialJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    krullDimQuotient K (genBinomEdgeIdeal K m figPartialJoinGraph) = max (3 * m + 2) (m + 6) :=
  (krullDimQuotient_and_hilbertCoeff_zero_figPartialJoinGraph K hm).1

/-- **Figure 2 (`figPartialJoinGraph`) multiplicity**: `1` for `m = 1`, `11` for `m = 2`, and
`m ^ 2` for `3 ≤ m`. -/
theorem hilbertCoeff_zero_figPartialJoinGraph (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    hilbertCoeff K (genBinomEdgeIdeal K m figPartialJoinGraph) 0 =
      if m = 1 then 1 else if m = 2 then 11 else (m : ℤ) ^ 2 :=
  (krullDimQuotient_and_hilbertCoeff_zero_figPartialJoinGraph K hm).2

end BenchmarkFigures

end Papers.arxiv_2609_12730
