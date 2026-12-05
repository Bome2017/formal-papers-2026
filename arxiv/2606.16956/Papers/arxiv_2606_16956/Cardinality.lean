module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.SourceFactorizable
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding
public import Papers.arxiv_2606_16956.CardVectors
public import Papers.arxiv_2606_16956.RepresentableDAGs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Cardinality of Eventually Constant Set-Valued Quiver Representations

Formalizes the Introduction Theorem and Section 4.4 of Radford Green, Cornell Holmes, and
Mee Seong Im, "Multisymmetric polynomials on set-theoretic quiver representations"
(`arXiv:2606.16956`), under standard Lean axioms.

## Main declarations

- `eval_one_targetSpec`, `eval_one_graphWeight`, `eval_one_setWeight`,
  `eval_one_attachingWeight`: specialization of edge and vertex polynomials at `1`.
- `card_attachingSet_eq_vecPow`, `card_sinkSet_repDAGAssignment_eq_sum_chainProd`: attaching-set
  cardinality `\eqref{quiver_attaching_cardinality}` and subset-chain expansion of
  $|\mathcal D_S(U)|$ `\eqref{first_card_quiver}`.
- `chainCardMap`, `chainCardMap_mem_strictChainFinsetsIcc`, `chainLen_chainCardMap_eq`,
  `chainVecMultinomial`, `card_fiber_chainCardMap`: compression of subset chains to chains of
  cardinality vectors and multinomial fiber cardinality.
- `card_sinkSet_repDAGAssignment_eq_sum_chain`, `card_sinkSet_repDAGAssignment_eq_inv`:
  Theorem `\label{thm_cardinality_quiver}`.
- `card_repGraphs_eq_vecPow`, `card_stabilizingReps_eq_inv`,
  `card_eventuallyConstantReps_eq_inv`, `chainVecMultinomialOne`,
  `card_eventuallyConstantReps_eq_sum_chain`: cardinality independence
  `\eqref{eq:cardinality_independence}`, Theorem `\label{thm:EC_cardinality_matrix_enumerator}`,
  and the Introduction Theorem.
- `canonicalSubset`, `exists_subsets_cardVecPoint`, `card_stabilizingReps_eq_of_cardVecPoint`,
  `ecCard`, `ecCard_eq_card_stabilizingReps`, `ecCard_one_top`, `ecCard_rec`,
  `card_eventuallyConstantReps_rec`: well-definedness and signed recurrence for $E(\mathbf c,
  \mathbf d)$ and $|\mathrm{EC}|$ (Remark `\label{remark:card_recurrence}`).

## Source correspondence

- `main.tex`: Introduction Theorem and Section 4.4, Theorem `\label{thm_cardinality_quiver}`,
  Theorem
  `\label{thm:EC_cardinality_matrix_enumerator}`, and Remark `\label{remark:card_recurrence}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Nat Papers.arxiv_2606_16956

/-! ### Specialization at `1` and Subset-Chain Cardinality of $\mathcal{D}_S(U)$ -/

section EvalAtOne

/-- Specializing all target variables to `1` after `targetSpec V` equals specializing all edge
variables to `1`. -/
theorem eval_one_targetSpec (V : Type*) [Quiver V] (p : EdgePoly V) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (targetSpec V p) =
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p := by
  rw [targetSpec_def, MvPolynomial.eval_rename]
  rfl

/-- Evaluating `graphWeight H` at all variables equal to `1` yields `1`. -/
@[simp]
theorem eval_one_graphWeight {V : Type*} [Quiver V] (H : Subgraph V) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (graphWeight H) = 1 := by
  rw [graphWeight_def, map_prod]; simp

/-- Evaluating `setWeight S` at all variables equal to `1` yields `#S`. -/
@[simp]
theorem eval_one_setWeight {V : Type*} [Quiver V] (S : Finset (Subgraph V)) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (setWeight S) = (#S : ℤ) := by
  rw [setWeight_def, map_sum]; simp [eval_one_graphWeight]

/-- Evaluating `attachingWeight D T U` at all variables equal to `1` yields
`#(attachingSet D T U)`. -/
@[simp]
theorem eval_one_attachingWeight {V : Type*} [Fintype V] [DecidableEq V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    (D : DAGAssignment V) (T U : Finset V) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (attachingWeight D T U) =
      (#(attachingSet D T U) : ℤ) := by
  rw [attachingWeight_def, eval_one_setWeight]

end EvalAtOne

section QuiverChainCardinality

private lemma prod_quiverTotal_pow_eq_vecPow {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (c d : Q₀ → ℕ) :
    ∏ e : Quiver.Total Q₀, (c e.right) ^ (d e.left) =
      vecPow c (fun b ↦ ∑ a : Q₀, Fintype.card (a ⟶ b) * d a) := by
  let eEquiv : Quiver.Total Q₀ ≃ Σ b a : Q₀, a ⟶ b :=
    { toFun := fun e ↦ ⟨e.right, e.left, e.hom⟩
      invFun := fun ⟨b, a, α⟩ ↦ ⟨a, b, α⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  trans ∏ p : Σ b a : Q₀, a ⟶ b, (c p.1) ^ (d p.2.1)
  · exact Fintype.prod_equiv eEquiv (fun e ↦ (c e.right) ^ (d e.left))
      (fun p ↦ (c p.1) ^ (d p.2.1)) (fun _ ↦ rfl)
  · rw [Fintype.prod_sigma, vecPow_def]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (d _)]
    rw [Finset.prod_pow_eq_pow_sum]

private lemma toNat_mulVec_quiverAdjMatrix {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (c : Q₀ → ℕ) (b : Q₀) :
    ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (c a : ℤ)) b).toNat =
      ∑ a : Q₀, Fintype.card (a ⟶ b) * c a := by
  have hnn : 0 ≤ (quiverAdjMatrix Q₀ *ᵥ fun a ↦ (c a : ℤ)) b := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (quiverAdjMatrix_nonneg b a) (Int.natCast_nonneg _)
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnn, Matrix.mulVec_apply_eq_sum]
  simp [quiverAdjMatrix_apply]

private lemma map_chainProd {α F R S : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    [CommMonoid R] [CommMonoid S] [FunLike F R S] [MonoidHomClass F R S]
    (φ : F) (f : α → α → R) (C : Finset α) :
    φ (chainProd f C) = chainProd (fun x y ↦ φ (f x y)) C := by
  by_cases hc : IsChain (· < ·) (C : Set α)
  · rw [chainProd_of_isChain f hc, chainProd_of_isChain _ hc, map_prod]
  · rw [chainProd_of_not_isChain f hc, chainProd_of_not_isChain _ hc, map_one]

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Equation `\eqref{quiver_attaching_cardinality}`: for `T ⊆ U` and sinkless `Q₀`,
$|\mathcal A(U \setminus T, U)| = \mathbf{T}^{\mathsf A(Q)(\mathbf U - \mathbf T)}$. -/
theorem card_attachingSet_eq_vecPow (hQ : IsSinkless Q₀) {T U : Finset (RepVertex V)}
    (hTU : T ⊆ U) :
    #(attachingSet (repDAGAssignment V) (U \ T) U) =
      vecPow (cardVec T) (fun b ↦
        ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (cardVec U a : ℤ) - (cardVec T a : ℤ)) b).toNat) := by
  rw [card_attachingSet_repDAGAssignment hQ Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hTU]
  have hprod : ∏ e : Quiver.Total Q₀, (#(fiber T e.right)) ^ (#(fiber (U \ T) e.left)) =
      ∏ e : Quiver.Total Q₀, (cardVec T e.right) ^ ((cardVec U - cardVec T) e.left) :=
    Finset.prod_congr rfl fun e _ ↦ by rw [cardVec_apply, ← cardVec_sdiff hTU, cardVec_apply]
  rw [hprod, prod_quiverTotal_pow_eq_vecPow, vecPow_def, vecPow_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hto := toNat_mulVec_quiverAdjMatrix_sub (cardVecPoint_mono hTU) b
  simp only [cardVecPoint_val] at hto
  exact congrArg ((cardVec T b) ^ ·) hto.symm

/-- Equation `\eqref{first_card_quiver}`: subset-chain expansion of $|\mathcal D_S(U)|$. -/
theorem card_sinkSet_repDAGAssignment_eq_sum_chainProd (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    (#(sinkSet (repDAGAssignment V) S U) : ℤ) =
      ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
        (-1 : ℤ) ^ (#(U \ S) - chainLen Γ) *
          chainProd (fun T₁ T₂ ↦
            ((vecPow (cardVec T₁) (fun b ↦
              ((quiverAdjMatrix Q₀ *ᵥ fun a ↦
                (cardVec T₂ a : ℤ) - (cardVec T₁ a : ℤ)) b).toNat) : ℕ) : ℤ)) Γ := by
  have hw := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))
    (setWeight_sinkSet_eq_sum_neg_one_pow_chainProd
      (isSourceFactorizable_repDAGAssignment hQ) hSU)
  rw [eval_one_setWeight, map_sum] at hw
  rw [hw]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_chainProd (MvPolynomial.eval (fun _ ↦ (1 : ℤ)))]
  congr 1
  refine chainProd_congr fun T₁ _ T₂ _ hlt ↦ ?_
  rw [eval_one_attachingWeight, card_attachingSet_eq_vecPow hQ hlt.le]

end QuiverChainCardinality

/-! ### Subset-Chain to Cardinality-Chain Compression and Fiber Cardinality -/

section ChainCompression

private lemma cardVecPoint_injOn_of_isChain {Q₀ : Type*} [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {Γ : Finset (Finset (RepVertex V))}
    (hc : IsChain (· < ·) (Γ : Set (Finset (RepVertex V)))) :
    Set.InjOn (cardVecPoint (V := V)) Γ := by
  intro T₁ hT₁ T₂ hT₂ heq
  by_contra hne
  rcases hc hT₁ hT₂ hne with hlt | hlt
  · exact (cardVecPoint_strictMono hlt).ne heq
  · exact (cardVecPoint_strictMono hlt).ne heq.symm

section MapDefs

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Map a chain of vertex subsets in $\mathcal{P}(\overline{V})$ to its chain of cardinality
vectors in $[\mathbf{0}, \mathbf{\overline{V}}]$. -/
def chainCardMap (Γ : Finset (Finset (RepVertex V))) : Finset (CardPoint V) :=
  Γ.image cardVecPoint

theorem chainCardMap_def (Γ : Finset (Finset (RepVertex V))) :
    chainCardMap Γ = Γ.image cardVecPoint := rfl

@[simp, grind =]
theorem mem_chainCardMap {Γ : Finset (Finset (RepVertex V))} {c : CardPoint V} :
    c ∈ chainCardMap Γ ↔ ∃ T ∈ Γ, cardVecPoint T = c := by
  rw [chainCardMap_def, Finset.mem_image]

@[simp]
theorem chainCardMap_insert (T : Finset (RepVertex V)) (Γ : Finset (Finset (RepVertex V))) :
    chainCardMap (insert T Γ) = insert (cardVecPoint T) (chainCardMap Γ) := by
  rw [chainCardMap_def, Finset.image_insert, ← chainCardMap_def]

/-- `chainCardMap` maps endpoint-inclusive strict chains in $[S, U]$ to endpoint-inclusive
strict chains in $[\mathbf{S}, \mathbf{U}]$. -/
theorem chainCardMap_mem_strictChainFinsetsIcc {S U : Finset (RepVertex V)}
    {Γ : Finset (Finset (RepVertex V))} (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    chainCardMap Γ ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint U) := by
  obtain ⟨hsub, hc, hS, hU⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hΓ
  refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨fun c hc' ↦ ?_, ?_,
    mem_chainCardMap.2 ⟨S, hS, rfl⟩, mem_chainCardMap.2 ⟨U, hU, rfl⟩⟩
  · obtain ⟨T, hT, rfl⟩ := mem_chainCardMap.1 hc'
    obtain ⟨hST, hTU⟩ := Finset.mem_Icc.1 (hsub hT)
    exact Finset.mem_Icc.2 ⟨cardVecPoint_mono hST, cardVecPoint_mono hTU⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨T₁, hT₁, rfl⟩ := mem_chainCardMap.1 (Finset.mem_coe.1 hc₁)
    obtain ⟨T₂, hT₂, rfl⟩ := mem_chainCardMap.1 (Finset.mem_coe.1 hc₂)
    rcases hc hT₁ hT₂ (fun h ↦ hne (h ▸ rfl)) with hlt | hlt
    · exact Or.inl (cardVecPoint_strictMono hlt)
    · exact Or.inr (cardVecPoint_strictMono hlt)

/-- `chainCardMap` preserves the cardinality of strict chains. -/
theorem card_chainCardMap_of_mem {S U : Finset (RepVertex V)}
    {Γ : Finset (Finset (RepVertex V))} (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    #(chainCardMap Γ) = #Γ := by
  rw [chainCardMap_def]
  exact Finset.card_image_of_injOn
    (cardVecPoint_injOn_of_isChain (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1)

/-- `chainCardMap` preserves chain length $L(\Gamma) = |\Gamma| - 1$. -/
theorem chainLen_chainCardMap_eq {S U : Finset (RepVertex V)}
    {Γ : Finset (Finset (RepVertex V))} (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    chainLen (chainCardMap Γ) = chainLen Γ := by
  rw [chainLen_def, chainLen_def, card_chainCardMap_of_mem hΓ]

private lemma chainOrderIsoFin_chainCardMap {S U : Finset (RepVertex V)}
    {Γ : Finset (Finset (RepVertex V))} (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U)
    (hc : IsChain (· < ·) (Γ : Set (Finset (RepVertex V))))
    (hc' : IsChain (· < ·) ((chainCardMap Γ : Finset (CardPoint V)) : Set (CardPoint V)))
    (i : Fin #Γ) :
    (chainOrderIsoFin (chainCardMap Γ) hc'
      (Fin.cast (card_chainCardMap_of_mem hΓ).symm i)).1 =
      cardVecPoint (chainOrderIsoFin Γ hc i).1 := by
  let X := (chainOrderIsoFin Γ hc i).1
  have hX_mem : X ∈ Γ := (chainOrderIsoFin Γ hc i).2
  have hcX_mem : cardVecPoint X ∈ chainCardMap Γ := mem_chainCardMap.2 ⟨X, hX_mem, rfl⟩
  have hfilter : (chainCardMap Γ).filter (· < cardVecPoint X) =
      (Γ.filter (· < X)).image cardVecPoint := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, mem_chainCardMap]
    constructor
    · rintro ⟨⟨Y, hY, rfl⟩, hlt⟩
      refine ⟨Y, ⟨hY, ?_⟩, rfl⟩
      by_contra hnot
      rcases eq_or_ne Y X with rfl | hne
      · exact hlt.false
      · rcases hc hY hX_mem hne with hYX | hXY
        · exact hnot hYX
        · exact hlt.not_ge (cardVecPoint_strictMono hXY).le
    · rintro ⟨Y, ⟨hY, hYX⟩, rfl⟩
      exact ⟨⟨Y, hY, rfl⟩, cardVecPoint_strictMono hYX⟩
  have hrank : ((chainOrderIsoFin (chainCardMap Γ) hc').symm
      ⟨cardVecPoint X, hcX_mem⟩ : ℕ) = i.1 := by
    rw [chainOrderIsoFin_symm_val, hfilter, Finset.card_image_of_injOn
      ((cardVecPoint_injOn_of_isChain hc).mono (Finset.filter_subset _ _)),
      ← chainOrderIsoFin_symm_val Γ hc ⟨X, hX_mem⟩]
    simp [X]
  have hfin : (chainOrderIsoFin (chainCardMap Γ) hc').symm ⟨cardVecPoint X, hcX_mem⟩ =
      Fin.cast (card_chainCardMap_of_mem hΓ).symm i := Fin.ext hrank
  rw [← hfin, (chainOrderIsoFin (chainCardMap Γ) hc').apply_symm_apply]

/-- Computing `chainProd` of a cardinality-vector function along a subset chain `Γ` equals
computing `chainProd` along `chainCardMap Γ`. -/
theorem chainProd_chainCardMap {R : Type*} [CommMonoid R] (f : CardPoint V → CardPoint V → R)
    {S U : Finset (RepVertex V)} {Γ : Finset (Finset (RepVertex V))}
    (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc S U) :
    chainProd (fun T₁ T₂ ↦ f (cardVecPoint T₁) (cardVecPoint T₂)) Γ =
      chainProd f (chainCardMap Γ) := by
  have hc : IsChain (· < ·) (Γ : Set (Finset (RepVertex V))) :=
    (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1
  have hc' : IsChain (· < ·) ((chainCardMap Γ : Finset (CardPoint V)) : Set (CardPoint V)) :=
    (PosetChain.mem_strictChainFinsetsIcc.1 (chainCardMap_mem_strictChainFinsetsIcc hΓ)).2.1
  rw [chainProd_of_isChain _ hc, chainProd_of_isChain _ hc']
  have hlen : #Γ - 1 = #(chainCardMap Γ) - 1 := by rw [card_chainCardMap_of_mem hΓ]
  have hcast : ∀ (n m : ℕ) (hn : n = m) (g : Fin n → R),
      (∏ i : Fin n, g i) = ∏ i : Fin m, g (Fin.cast hn.symm i) := by
    rintro n _ rfl g; rfl
  rw [hcast _ _ hlen _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h0 := chainOrderIsoFin_chainCardMap hΓ hc hc' ⟨i.1, by omega⟩
  have h1 := chainOrderIsoFin_chainCardMap hΓ hc hc' ⟨i.1 + 1, by omega⟩
  have hidx0 : Fin.cast (card_chainCardMap_of_mem hΓ).symm ⟨i.1, by omega⟩ =
      ⟨i.1, by omega⟩ := Fin.ext rfl
  have hidx1 : Fin.cast (card_chainCardMap_of_mem hΓ).symm ⟨i.1 + 1, by omega⟩ =
      ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
  rw [hidx0] at h0; rw [hidx1] at h1; simp only [Fin.val_cast]; rw [h0, h1]

end MapDefs

section FiberCardinality

private lemma chainOrderIsoFin_insert_top {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b x : α} (hax : a ≤ x) (hxb : x < b)
    {C' : Finset α} (hC' : C' ∈ PosetChain.strictChainFinsetsIcc a x)
    (hc' : IsChain (· < ·) (C' : Set α) := (PosetChain.mem_strictChainFinsetsIcc.1 hC').2.1)
    (hc : IsChain (· < ·) ((insert b C' : Finset α) : Set α) :=
      (PosetChain.mem_strictChainFinsetsIcc.1
        (chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) hax hxb hC').1).2.1)
    (i : Fin #C') :
    (chainOrderIsoFin (insert b C') hc
      ⟨i.1, by
        rw [(chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) hax hxb hC').2.1]; omega⟩).1 =
      (chainOrderIsoFin C' hc' i).1 := by
  have hsub' := (PosetChain.mem_strictChainFinsetsIcc.1 hC').1
  have hmem' : (chainOrderIsoFin C' hc' i).1 ∈ insert b C' :=
    Finset.mem_insert_of_mem (chainOrderIsoFin C' hc' i).2
  have hfilter : (insert b C').filter (· < (chainOrderIsoFin C' hc' i).1) =
      C'.filter (· < (chainOrderIsoFin C' hc' i).1) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hz, hlt⟩ ↦ hz.elim (fun h ↦ False.elim (hlt.not_ge
        (h ▸ (Finset.mem_Icc.1 (hsub' (chainOrderIsoFin C' hc' i).2)).2.trans hxb.le)))
      (⟨·, hlt⟩), fun ⟨hz, hlt⟩ ↦ ⟨Or.inr hz, hlt⟩⟩
  have hrank : ((chainOrderIsoFin (insert b C') hc).symm
      ⟨(chainOrderIsoFin C' hc' i).1, hmem'⟩ : ℕ) = i.1 := by
    rw [chainOrderIsoFin_symm_val, hfilter, ← chainOrderIsoFin_symm_val C' hc' _]; simp
  have hfin : (chainOrderIsoFin (insert b C') hc).symm ⟨(chainOrderIsoFin C' hc' i).1, hmem'⟩ =
      ⟨i.1, by rw [(chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) hax hxb hC').2.1]; omega⟩ :=
    Fin.ext hrank
  rw [← hfin, (chainOrderIsoFin (insert b C') hc).apply_symm_apply]

private lemma erase_top_mem_strictChainFinsetsIcc {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} (hab : a < b)
    {C : Finset α} (hC : C ∈ PosetChain.strictChainFinsetsIcc a b)
    (hc : IsChain (· < ·) (C : Set α) := (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.1) :
    let x := (chainOrderIsoFin C hc
      ⟨#C - 2, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC) (by omega)⟩).1
    x ∈ Finset.Ico a b ∧ C.erase b ∈ PosetChain.strictChainFinsetsIcc a x ∧
      insert b (C.erase b) = C ∧ b ∉ C.erase b ∧ #(C.erase b) = #C - 1 := by
  obtain ⟨hsub, _, ha, hb⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC
  have hge := card_ge_two_of_mem_strictChainFinsetsIcc hab hC
  let e := chainOrderIsoFin C hc
  let x := (e ⟨#C - 2, by omega⟩).1
  have hx_mem : x ∈ C := (e ⟨#C - 2, by omega⟩).2
  have hxb : x < b := by
    rw [← chainOrderIsoFin_last hC hc]; exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hC'_mem : C.erase b ∈ PosetChain.strictChainFinsetsIcc a x := by
    refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨fun y hy ↦ ?_,
      hc.mono (Finset.erase_subset b C), Finset.mem_erase.2 ⟨hab.ne, ha⟩,
      Finset.mem_erase.2 ⟨hxb.ne, hx_mem⟩⟩
    obtain ⟨hne, hyC⟩ := Finset.mem_erase.1 hy
    have hrank_lt : (e.symm ⟨y, hyC⟩ : ℕ) < #C - 1 := by
      refine Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (e.symm ⟨y, hyC⟩).2) fun h ↦ hne ?_
      have hfin : e.symm ⟨y, hyC⟩ = ⟨#C - 1, by omega⟩ := Fin.ext h
      have hyb := congrArg (fun k ↦ (e k).1) hfin
      simp only [e.apply_symm_apply] at hyb
      exact hyb.trans (chainOrderIsoFin_last hC hc)
    have hle : e.symm ⟨y, hyC⟩ ≤ ⟨#C - 2, by omega⟩ :=
      Fin.mk_le_mk.2 (Nat.le_pred_of_lt hrank_lt)
    have hyx : y ≤ x := by simpa [e, x] using Subtype.coe_le_coe.2 (e.monotone hle)
    exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hsub hyC)).1, hyx⟩
  exact ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Icc.1 (hsub hx_mem)).1, hxb⟩, hC'_mem,
    Finset.insert_erase hb, Finset.notMem_erase b C, Finset.card_erase_of_mem hb⟩

/-- Multinomial coefficient $\binom{\mathbf d - \mathbf c}{\bm{\Gamma}_1 - \mathbf c, \ldots,
\mathbf d - \bm{\Gamma}_{L-1}}$ along a strict chain $\bm\Gamma$ in $[\mathbf c, \mathbf d]$. -/
noncomputable def chainVecMultinomial {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] (Γv : Finset (CardPoint V)) : ℕ :=
  if hc : IsChain (· < ·) (Γv : Set (CardPoint V)) then
    let e := chainOrderIsoFin Γv hc
    vecMultinomial Finset.univ fun i : Fin (#Γv - 1) ↦
      (e ⟨i.1 + 1, by omega⟩).1.val - (e ⟨i.1, by omega⟩).1.val
  else 1

theorem chainVecMultinomial_def {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] (Γv : Finset (CardPoint V)) :
    chainVecMultinomial Γv =
      if hc : IsChain (· < ·) (Γv : Set (CardPoint V)) then
        let e := chainOrderIsoFin Γv hc
        vecMultinomial Finset.univ fun i : Fin (#Γv - 1) ↦
          (e ⟨i.1 + 1, by omega⟩).1.val - (e ⟨i.1, by omega⟩).1.val
      else 1 := rfl

theorem chainVecMultinomial_of_isChain {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] {Γv : Finset (CardPoint V)}
    (hc : IsChain (· < ·) (Γv : Set (CardPoint V))) :
    chainVecMultinomial Γv =
      vecMultinomial Finset.univ fun i : Fin (#Γv - 1) ↦
        (chainOrderIsoFin Γv hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin Γv hc ⟨i.1, by omega⟩).1.val := by
  dsimp only [chainVecMultinomial]; split_ifs; rfl

private lemma card_Ico_filter_cardVecPoint_eq {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) {c : CardPoint V}
    (hc : c ∈ Finset.Ico (cardVecPoint S) (cardVecPoint U)) :
    #((Finset.Ico S U).filter (fun T ↦ cardVecPoint T = c)) =
      vecChoose ((cardVecPoint U).val - (cardVecPoint S).val)
        (c.val - (cardVecPoint S).val) := by
  obtain ⟨hc_ge, hc_lt⟩ := Finset.mem_Ico.1 hc
  have hfib_sub : ∀ a : Q₀, fiber S a ⊆ fiber U a := subset_iff_fiber_subset.1 hSU
  let P := ∀ a : Q₀, ↥((fiber U a \ fiber S a).powersetCard (c.val a - #(fiber S a)))
  have hcardP : Fintype.card P =
      vecChoose ((cardVecPoint U).val - (cardVecPoint S).val)
        (c.val - (cardVecPoint S).val) := by
    rw [Fintype.card_pi, vecChoose_def]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff_of_subset (hfib_sub a)]; rfl
  rw [← hcardP, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨T, hT⟩ a ↦
        have hT' := Finset.mem_filter.1 hT
        have hTIco := Finset.mem_Ico.1 hT'.1
        ⟨fiber T a \ fiber S a, Finset.mem_powersetCard.2
          ⟨Finset.sdiff_subset_sdiff (subset_iff_fiber_subset.1 hTIco.2.le a) Subset.rfl, by
            rw [Finset.card_sdiff_of_subset (subset_iff_fiber_subset.1 hTIco.1 a),
              ← cardVec_apply T a, ← cardVecPoint_val T, hT'.2]⟩⟩
      invFun := fun f ↦
        let T := S ∪ (Finset.univ : Finset (RepVertex V)).filter fun u ↦ u.elem ∈ (f u.vertex).1
        have hTf : ∀ a : Q₀, fiber T a = fiber S a ∪ (f a).1 := fun a ↦ by
          ext v
          simp only [T, mem_fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdisj : ∀ a : Q₀, Disjoint (fiber S a) (f a).1 := fun a ↦
          Finset.disjoint_left.2 fun v hvS hvfa ↦
            (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (f a).2).1 hvfa)).2 hvS
        have hTU : T ⊆ U := subset_iff_fiber_subset.2 fun a ↦ by
          rw [hTf a]
          exact Finset.union_subset (hfib_sub a)
            ((Finset.mem_powersetCard.1 (f a).2).1.trans Finset.sdiff_subset)
        have hTc : cardVecPoint T = c := by
          ext a
          rw [cardVecPoint_val, cardVec_apply, hTf a, Finset.card_union_of_disjoint (hdisj a),
            (Finset.mem_powersetCard.1 (f a).2).2]
          exact Nat.add_sub_cancel' (hc_ge a)
        ⟨T, Finset.mem_filter.2 ⟨Finset.mem_Ico.2
          ⟨Finset.subset_union_left, lt_of_le_of_ne hTU fun h ↦ hc_lt.ne (hTc ▸ h ▸ rfl)⟩, hTc⟩⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| fiber_ext fun a ↦ by
        have hTIco := Finset.mem_Ico.1 (Finset.mem_filter.1 hT).1
        ext v
        simp only [mem_fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hs ↦ hTIco.1 hs) And.left,
          fun hvT ↦ by
            by_cases hvS : (⟨a, v⟩ : RepVertex V) ∈ S
            · exact Or.inl hvS
            · exact Or.inr ⟨hvT, hvS⟩⟩
      right_inv := fun f ↦ funext fun a ↦ Subtype.ext <| by
        ext v
        have hdisj : Disjoint (fiber S a) (f a).1 :=
          Finset.disjoint_left.2 fun w hwS hwfa ↦
            (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 (f a).2).1 hwfa)).2 hwS
        simp only [Finset.mem_sdiff, mem_fiber, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨h, hns⟩ ↦ h.elim (fun hs ↦ False.elim (hns hs)) id,
          fun hv ↦ ⟨Or.inr hv, fun hs ↦ Finset.disjoint_left.1 hdisj (mem_fiber.2 hs) hv⟩⟩ }

private lemma sum_chainVecDiff_eq {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] {c d : CardPoint V} {Γv : Finset (CardPoint V)}
    (hΓv : Γv ∈ PosetChain.strictChainFinsetsIcc c d)
    (hc : IsChain (· < ·) (Γv : Set (CardPoint V))) :
    (∑ i : Fin (#Γv - 1),
      ((chainOrderIsoFin Γv hc ⟨i.1 + 1, by omega⟩).1.val -
        (chainOrderIsoFin Γv hc ⟨i.1, by omega⟩).1.val)) = d.val - c.val := by
  have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv
  let L := #Γv - 1
  have haux : ∀ k : ℕ, (hk : k ≤ L) →
      (∑ i : Fin k,
        ((chainOrderIsoFin Γv hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin Γv hc ⟨i.1, by omega⟩).1.val)) =
        (chainOrderIsoFin Γv hc ⟨k, by omega⟩).1.val -
          (chainOrderIsoFin Γv hc ⟨0, hpos⟩).1.val := by
    intro k hk; induction k with
    | zero => ext a; simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
      ext a
      have h0k : (chainOrderIsoFin Γv hc ⟨0, hpos⟩).1.val a ≤
          (chainOrderIsoFin Γv hc ⟨k, by omega⟩).1.val a :=
        (chainOrderIsoFin Γv hc).monotone (Fin.mk_le_mk.2 (Nat.zero_le k)) a
      have hk1 : (chainOrderIsoFin Γv hc ⟨k, by omega⟩).1.val a ≤
          (chainOrderIsoFin Γv hc ⟨k + 1, by omega⟩).1.val a :=
        (chainOrderIsoFin Γv hc).monotone (Fin.mk_le_mk.2 (Nat.le_succ k)) a
      simp only [Pi.add_apply, Pi.sub_apply]; omega
  have hL := haux L le_rfl
  rw [chainOrderIsoFin_zero hΓv hc, chainOrderIsoFin_last hΓv hc] at hL; exact hL

private lemma vecMultinomial_cons_top_eq_mul {Q₀ : Type*} [Fintype Q₀] {L : ℕ}
    (c₀ c₁ c₂ : Q₀ → ℕ) (hc₀₁ : c₀ ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (f_sub : Fin L → Q₀ → ℕ) (f_top : Fin (L + 1) → Q₀ → ℕ)
    (hcast : ∀ i : Fin L, f_top i.castSucc = f_sub i)
    (hlast : f_top (Fin.last L) = c₂ - c₁)
    (hsum_sub : ∑ i : Fin L, f_sub i = c₁ - c₀) :
    vecChoose (c₂ - c₀) (c₁ - c₀) * vecMultinomial Finset.univ f_sub =
      vecMultinomial Finset.univ f_top := by
  have hsum_top : ∑ i : Fin (L + 1), f_top i = c₂ - c₀ := by
    rw [Fin.sum_univ_castSucc]; simp_rw [hcast, hlast]; rw [hsum_sub]
    ext a
    have h0 : c₀ a ≤ c₁ a := hc₀₁ a
    have h1 : c₁ a ≤ c₂ a := hc₁₂ a
    simp only [Pi.add_apply, Pi.sub_apply]; omega
  have hspec_sub := vecMultinomial_spec Finset.univ f_sub; rw [hsum_sub] at hspec_sub
  have hspec_top := vecMultinomial_spec Finset.univ f_top; rw [hsum_top] at hspec_top
  have hprod_top : (∏ i : Fin (L + 1), vecFact (f_top i)) =
      (∏ i : Fin L, vecFact (f_sub i)) * vecFact (c₂ - c₁) := by
    rw [Fin.prod_univ_castSucc]; simp_rw [hcast, hlast]
  rw [hprod_top] at hspec_top
  have hle_sub : c₁ - c₀ ≤ c₂ - c₀ := fun a ↦ Nat.sub_le_sub_right (hc₁₂ a) (c₀ a)
  have hch := vecChoose_mul_vecFact hle_sub
  have hdiff : (c₂ - c₀) - (c₁ - c₀) = c₂ - c₁ := by
    ext a
    have h0 : c₀ a ≤ c₁ a := hc₀₁ a
    have h1 : c₁ a ≤ c₂ a := hc₁₂ a
    simp only [Pi.sub_apply]; omega
  rw [hdiff] at hch
  have hpos : 0 < (∏ i : Fin L, vecFact (f_sub i)) * vecFact (c₂ - c₁) :=
    Nat.mul_pos (Finset.prod_pos fun _ _ ↦ vecFact_pos _) (vecFact_pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    ((∏ i : Fin L, vecFact (f_sub i)) * vecFact (c₂ - c₁)) *
        (vecChoose (c₂ - c₀) (c₁ - c₀) * vecMultinomial Finset.univ f_sub)
      = vecChoose (c₂ - c₀) (c₁ - c₀) *
          ((∏ i : Fin L, vecFact (f_sub i)) * vecMultinomial Finset.univ f_sub) *
          vecFact (c₂ - c₁) := by ring
    _ = vecChoose (c₂ - c₀) (c₁ - c₀) * vecFact (c₁ - c₀) * vecFact (c₂ - c₁) := by rw [hspec_sub]
    _ = vecFact (c₂ - c₀) := hch
    _ = ((∏ i : Fin L, vecFact (f_sub i)) * vecFact (c₂ - c₁)) *
          vecMultinomial Finset.univ f_top := hspec_top.symm

private lemma vecMultinomial_fin_cast {Q₀ : Type*} [Fintype Q₀] {n m : ℕ} (hn : n = m)
    (g : Fin n → Q₀ → ℕ) :
    vecMultinomial Finset.univ g =
      vecMultinomial Finset.univ (fun i : Fin m ↦ g (Fin.cast hn.symm i)) := by subst hn; rfl

private lemma sum_fin_cast {α : Type*} [AddCommMonoid α] {n m : ℕ} (hn : n = m) (g : Fin n → α) :
    (∑ i : Fin n, g i) = ∑ i : Fin m, g (Fin.cast hn.symm i) := by subst hn; rfl

private lemma chainOrderIsoFin_eq_of_eq {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {A B : Finset α} (hAB : A = B) (hA : IsChain (· < ·) (A : Set α))
    (hB : IsChain (· < ·) (B : Set α)) (j₁ : Fin #A) (j₂ : Fin #B) (hj : j₁.1 = j₂.1) :
    (chainOrderIsoFin A hA j₁).1 = (chainOrderIsoFin B hB j₂).1 := by
  subst hAB; congr 2; exact Fin.ext hj

private lemma card_fiber_chainCardMap_aux {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    ∀ (L : ℕ) {S U : Finset (RepVertex V)}, S ⊆ U →
      ∀ {Γv : Finset (CardPoint V)},
      Γv ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint U) →
      #Γv - 1 = L →
      #((PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv)) =
        chainVecMultinomial Γv
  | 0, S, U, hSU, Γv, hΓv, hL => by
    have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv
    have hcard1 : #Γv = 1 := by omega
    obtain ⟨_, hc, hS, hU⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hΓv
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard1
    rw [Finset.mem_singleton] at hS hU
    have hSU_set : S = U := by
      by_contra hne
      exact (cardVecPoint_strictMono (Finset.ssubset_iff_subset_ne.2 ⟨hSU, hne⟩)).ne
        (hS.trans hU.symm)
    subst hSU_set; have hxS : x = cardVecPoint S := hS.symm; subst hxS
    have hfil : (PosetChain.strictChainFinsetsIcc S S).filter
        (fun Γ ↦ chainCardMap Γ = {cardVecPoint S}) = {{S}} := by
      ext Γ; rw [PosetChain.strictChainFinsetsIcc_self, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, by simp [h, chainCardMap_def]⟩⟩
    rw [hfil, Finset.card_singleton, chainVecMultinomial_of_isChain hc]
    have hspec := vecMultinomial_spec Finset.univ
      (fun i : Fin (#({cardVecPoint S} : Finset (CardPoint V)) - 1) ↦
        (chainOrderIsoFin {cardVecPoint S} hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin {cardVecPoint S} hc ⟨i.1, by omega⟩).1.val)
    have hempty : #({cardVecPoint S} : Finset (CardPoint V)) - 1 = 0 := by simp
    have hprod1 : (∏ i : Fin (#({cardVecPoint S} : Finset (CardPoint V)) - 1),
        vecFact ((chainOrderIsoFin {cardVecPoint S} hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin {cardVecPoint S} hc ⟨i.1, by omega⟩).1.val)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Fin.elim0 (Fin.cast hempty i)
    have hsum0 : (∑ i : Fin (#({cardVecPoint S} : Finset (CardPoint V)) - 1),
        ((chainOrderIsoFin {cardVecPoint S} hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin {cardVecPoint S} hc ⟨i.1, by omega⟩).1.val)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (Fin.cast hempty i)
    rw [hprod1, one_mul, hsum0, vecFact_zero] at hspec; exact hspec.symm
  | L + 1, S, U, hSU, Γv, hΓv, hL => by
    have hcs_lt_cu : cardVecPoint S < cardVecPoint U :=
      lt_of_le_of_ne (cardVecPoint_mono hSU) fun heq ↦ by
        have h1 : Γv ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint S) :=
          heq ▸ hΓv
        rw [PosetChain.strictChainFinsetsIcc_self, Finset.mem_singleton] at h1
        rw [h1, Finset.card_singleton] at hL; omega
    have hSU_lt : S < U := lt_of_le_of_ne hSU fun heq ↦ hcs_lt_cu.ne (heq ▸ rfl)
    have hcΓv : IsChain (· < ·) (Γv : Set (CardPoint V)) :=
      (PosetChain.mem_strictChainFinsetsIcc.1 hΓv).2.1
    have herase := erase_top_mem_strictChainFinsetsIcc hcs_lt_cu hΓv hcΓv
    let c := (chainOrderIsoFin Γv hcΓv
      ⟨#Γv - 2, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv) (by omega)⟩).1
    let Γv' := Γv.erase (cardVecPoint U)
    have hc_ico : c ∈ Finset.Ico (cardVecPoint S) (cardVecPoint U) := herase.1
    have hΓv' : Γv' ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) c := herase.2.1
    have hΓv_ins : insert (cardVecPoint U) Γv' = Γv := herase.2.2.1
    have hΓv'_card : #Γv' - 1 = L := by rw [herase.2.2.2.2]; omega
    let stepT := (Finset.Ico S U).filter (fun T ↦ cardVecPoint T = c)
    let fib (T : Finset (RepVertex V)) :=
      (PosetChain.strictChainFinsetsIcc S T).filter (fun Γ' ↦ chainCardMap Γ' = Γv')
    have hbij : #((PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv)) =
        #(stepT.sigma fib) := by
      symm; refine Finset.card_bij (fun p _ ↦ insert U p.2) ?_ ?_ ?_
      · rintro ⟨T, Γ'⟩ hp
        obtain ⟨hT, hΓ'⟩ := Finset.mem_sigma.1 hp
        have hTIco := (Finset.mem_filter.1 hT).1
        obtain ⟨hΓ'mem, hΓ'map⟩ := Finset.mem_filter.1 hΓ'
        refine Finset.mem_filter.2 ⟨(chainProd_insert_top (fun _ _ ↦ (1 : ℕ))
          (Finset.mem_Ico.1 hTIco).1 (Finset.mem_Ico.1 hTIco).2 hΓ'mem).1, ?_⟩
        rw [chainCardMap_insert, hΓ'map, hΓv_ins]
      · rintro ⟨T₁, Γ₁'⟩ hp₁ ⟨T₂, Γ₂'⟩ hp₂ heq
        obtain ⟨hT₁, hΓ₁'⟩ := Finset.mem_sigma.1 hp₁
        obtain ⟨hT₂, hΓ₂'⟩ := Finset.mem_sigma.1 hp₂
        have h₁ := (Finset.mem_filter.1 hΓ₁').1
        have h₂ := (Finset.mem_filter.1 hΓ₂').1
        have hU₁ : U ∉ Γ₁' := fun hm ↦ (Finset.mem_Ico.1 (Finset.mem_filter.1 hT₁).1).2.not_ge
          (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 h₁).1 hm)).2
        have hU₂ : U ∉ Γ₂' := fun hm ↦ (Finset.mem_Ico.1 (Finset.mem_filter.1 hT₂).1).2.not_ge
          (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 h₂).1 hm)).2
        have hΓeq : Γ₁' = Γ₂' := by
          have h := congrArg (fun X ↦ X.erase U) heq
          rwa [Finset.erase_insert hU₁, Finset.erase_insert hU₂] at h
        have hT₁₂ : T₁ = T₂ := le_antisymm
          (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 h₂).1
            (hΓeq ▸ (PosetChain.mem_strictChainFinsetsIcc.1 h₁).2.2.2))).2
          (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 h₁).1
            (hΓeq.symm ▸ (PosetChain.mem_strictChainFinsetsIcc.1 h₂).2.2.2))).2
        subst hT₁₂; subst hΓeq; rfl
      · intro Γ hΓ
        obtain ⟨hΓmem, hΓmap⟩ := Finset.mem_filter.1 hΓ
        have hcΓ := (PosetChain.mem_strictChainFinsetsIcc.1 hΓmem).2.1
        have hΓer := erase_top_mem_strictChainFinsetsIcc hSU_lt hΓmem hcΓ
        let T := (chainOrderIsoFin Γ hcΓ
          ⟨#Γ - 2, Nat.sub_lt
            (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓmem) (by omega)⟩).1
        have hU_not : cardVecPoint U ∉ chainCardMap (Γ.erase U) := fun hmem ↦ by
          obtain ⟨X, hX, hXc⟩ := mem_chainCardMap.1 hmem
          have hXU : X < U := lt_of_le_of_lt
            (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 hΓer.2.1).1 hX)).2
            (Finset.mem_Ico.1 hΓer.1).2
          exact (cardVecPoint_strictMono hXU).ne hXc
        have hmap' : chainCardMap (Γ.erase U) = Γv' := by
          have h1 : insert (cardVecPoint U) (chainCardMap (Γ.erase U)) =
              insert (cardVecPoint U) Γv' := by
            rw [← chainCardMap_insert, hΓer.2.2.1, hΓmap, hΓv_ins]
          have h2 := congrArg (fun X ↦ X.erase (cardVecPoint U)) h1
          rwa [Finset.erase_insert hU_not, Finset.erase_insert herase.2.2.2.1] at h2
        have hTc : cardVecPoint T = c := by
          have hcmem := chainCardMap_mem_strictChainFinsetsIcc hΓer.2.1
          rw [hmap'] at hcmem
          exact le_antisymm
            (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 hΓv').1
              (PosetChain.mem_strictChainFinsetsIcc.1 hcmem).2.2.2)).2
            (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 hcmem).1
              (PosetChain.mem_strictChainFinsetsIcc.1 hΓv').2.2.2)).2
        exact ⟨⟨T, Γ.erase U⟩, Finset.mem_sigma.2
          ⟨Finset.mem_filter.2 ⟨hΓer.1, hTc⟩, Finset.mem_filter.2 ⟨hΓer.2.1, hmap'⟩⟩,
          hΓer.2.2.1⟩
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ T ∈ stepT, #(fib T) = chainVecMultinomial Γv' := fun T hT ↦ by
      obtain ⟨hTIco, hTc⟩ := Finset.mem_filter.1 hT
      exact card_fiber_chainCardMap_aux L (Finset.mem_Ico.1 hTIco).1 (hTc ▸ hΓv') hΓv'_card
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_Ico_filter_cardVecPoint_eq hSU hc_ico]
    have hcΓv' : IsChain (· < ·) (Γv' : Set (CardPoint V)) :=
      (PosetChain.mem_strictChainFinsetsIcc.1 hΓv').2.1
    rw [chainVecMultinomial_of_isChain hcΓv, chainVecMultinomial_of_isChain hcΓv',
      vecMultinomial_fin_cast hL, vecMultinomial_fin_cast hΓv'_card]
    let f_top : Fin (L + 1) → Q₀ → ℕ := fun i ↦
      (chainOrderIsoFin Γv hcΓv ⟨(Fin.cast hL.symm i).1 + 1, by omega⟩).1.val -
        (chainOrderIsoFin Γv hcΓv ⟨(Fin.cast hL.symm i).1, by omega⟩).1.val
    let f_sub : Fin L → Q₀ → ℕ := fun i ↦
      (chainOrderIsoFin Γv' hcΓv' ⟨(Fin.cast hΓv'_card.symm i).1 + 1, by omega⟩).1.val -
        (chainOrderIsoFin Γv' hcΓv' ⟨(Fin.cast hΓv'_card.symm i).1, by omega⟩).1.val
    have hcΓv_ins : ∀ k : Fin #Γv',
        (chainOrderIsoFin Γv hcΓv ⟨k.1, by omega⟩).1 = (chainOrderIsoFin Γv' hcΓv' k).1 := fun k ↦
      (chainOrderIsoFin_eq_of_eq hΓv_ins
        (PosetChain.mem_strictChainFinsetsIcc.1
          (chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) (Finset.mem_Ico.1 hc_ico).1
            (Finset.mem_Ico.1 hc_ico).2 hΓv').1).2.1 hcΓv
        ⟨k.1, by rw [(chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) (Finset.mem_Ico.1 hc_ico).1
          (Finset.mem_Ico.1 hc_ico).2 hΓv').2.1]; omega⟩
        ⟨k.1, by omega⟩ rfl).symm.trans (chainOrderIsoFin_insert_top (Finset.mem_Ico.1 hc_ico).1
          (Finset.mem_Ico.1 hc_ico).2 hΓv' hcΓv' (hΓv_ins ▸ hcΓv) k)
    have hcast_step : ∀ i : Fin L, f_top i.castSucc = f_sub i := fun i ↦ by
      dsimp only [f_top, f_sub]; simp only [Fin.val_cast, Fin.val_castSucc]
      rw [hcΓv_ins ⟨i.1 + 1, by omega⟩, hcΓv_ins ⟨i.1, by omega⟩]
    have hlast : f_top (Fin.last L) = (cardVecPoint U).val - c.val := by
      dsimp only [f_top]; simp only [Fin.val_cast, Fin.val_last]
      have hidx_top : (⟨L + 1, by omega⟩ : Fin #Γv) =
          ⟨#Γv - 1, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv)
            zero_lt_one⟩ := Fin.ext (by simp; omega)
      have hidx_pen : (⟨L, by omega⟩ : Fin #Γv) =
          ⟨#Γv - 2, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv)
            (by omega)⟩ := Fin.ext (by simp; omega)
      rw [hidx_top, hidx_pen, chainOrderIsoFin_last hΓv hcΓv]
    have hsum_sub : ∑ i : Fin L, f_sub i = c.val - (cardVecPoint S).val := by
      have h := sum_chainVecDiff_eq hΓv' hcΓv'; rwa [sum_fin_cast hΓv'_card] at h
    exact vecMultinomial_cons_top_eq_mul (cardVecPoint S).val c.val (cardVecPoint U).val
      (Finset.mem_Ico.1 hc_ico).1 (Finset.mem_Ico.1 hc_ico).2.le f_sub f_top
      hcast_step hlast hsum_sub

/-- Fiber cardinality in `chainVecMultinomial` form for `Γv ∈ strictChainFinsetsIcc S U`. -/
theorem card_fiber_chainCardMap_eq_chainVecMultinomial {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) {Γv : Finset (CardPoint V)}
    (hΓv : Γv ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint U)) :
    #((PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv)) =
      chainVecMultinomial Γv :=
  card_fiber_chainCardMap_aux (#Γv - 1) hSU hΓv rfl

/-- Fiber cardinality theorem: for `S ⊆ U` and a strict chain `Γv` from `cardVecPoint S` to
`cardVecPoint U`, the number of subset chains mapping to `Γv` equals the multinomial
coefficient $\binom{\mathbf U - \mathbf S}{\bm\Gamma_1 - \mathbf S, \ldots,
\mathbf U - \bm\Gamma_{L-1}}$. -/
theorem card_fiber_chainCardMap {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) {Γv : Finset (CardPoint V)}
    (hΓv : Γv ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint U))
    (hc : IsChain (· < ·) (Γv : Set (CardPoint V)) :=
      (PosetChain.mem_strictChainFinsetsIcc.1 hΓv).2.1) :
    #((PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv)) =
      vecMultinomial Finset.univ fun i : Fin (#Γv - 1) ↦
        (chainOrderIsoFin Γv hc ⟨i.1 + 1, by
          have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv; omega⟩).1.val -
        (chainOrderIsoFin Γv hc ⟨i.1, by
          have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv; omega⟩).1.val := by
  rw [card_fiber_chainCardMap_eq_chainVecMultinomial hSU hΓv, chainVecMultinomial_of_isChain hc]

end FiberCardinality

end ChainCompression

/-! ### Theorem `\label{thm_cardinality_quiver}` -/

section TheoremCardinalityQuiver

private lemma cast_vecPow_rat {Q₀ : Type*} [Fintype Q₀] (c d : Q₀ → ℕ) :
    ((vecPow c d : ℕ) : ℚ) = vecPow (fun a ↦ (c a : ℚ)) d := by
  rw [vecPow_def, vecPow_def, Nat.cast_prod]; simp_rw [Nat.cast_pow]

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- **Theorem (`\label{thm_cardinality_quiver}`, chain form `\eqref{cardinality_chain_quiver}`)**:
for `S ⊆ U` and sinkless `Q₀`,
$|\mathcal D_S(U)| = \sum_{\bm\Gamma \in \mathcal C_{\mathbb N^{Q_0}}(\mathbf S, \mathbf U)}
(-1)^{|U \setminus S| - L(\bm\Gamma)} \binom{\mathbf U - \mathbf S}{\bm\Gamma_1 - \mathbf S,
\ldots, \mathbf U - \bm\Gamma_{L-1}} \prod_{\ell=1}^{L(\bm\Gamma)}
\bm\Gamma_{\ell-1}^{\mathsf A(Q)(\bm\Gamma_\ell - \bm\Gamma_{\ell-1})}$. -/
theorem card_sinkSet_repDAGAssignment_eq_sum_chain (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    (#(sinkSet (repDAGAssignment V) S U) : ℤ) =
      ∑ Γv ∈ PosetChain.strictChainFinsetsIcc (cardVecPoint S) (cardVecPoint U),
        (-1 : ℤ) ^ (#(U \ S) - chainLen Γv) * (chainVecMultinomial Γv : ℤ) *
          chainProd (fun c d ↦
            ((vecPow c.val (fun b ↦
              ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) : ℕ) :
              ℤ)) Γv := by
  rw [card_sinkSet_repDAGAssignment_eq_sum_chainProd hQ hSU]
  let g : Finset (CardPoint V) → ℤ := fun Γv ↦
    (-1 : ℤ) ^ (#(U \ S) - chainLen Γv) *
      chainProd (fun c d ↦ ((vecPow c.val (fun b ↦
        ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) : ℕ) : ℤ)) Γv
  have hcongr : ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
        (-1 : ℤ) ^ (#(U \ S) - chainLen Γ) *
          chainProd (fun T₁ T₂ ↦ ((vecPow (cardVec T₁) (fun b ↦
            ((quiverAdjMatrix Q₀ *ᵥ fun a ↦
              (cardVec T₂ a : ℤ) - (cardVec T₁ a : ℤ)) b).toNat) : ℕ) : ℤ)) Γ =
      ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U, g (chainCardMap Γ) := by
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    dsimp only [g]; rw [chainLen_chainCardMap_eq hΓ, ← chainProd_chainCardMap _ hΓ]
    simp only [cardVecPoint_val]
  rw [hcongr, ← Finset.sum_fiberwise_of_maps_to
    (fun Γ hΓ ↦ chainCardMap_mem_strictChainFinsetsIcc hΓ) (fun Γ ↦ g (chainCardMap Γ))]
  refine Finset.sum_congr rfl fun Γv hΓv ↦ ?_
  have hfib_sum :
      ∑ Γ ∈ (PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv),
        g (chainCardMap Γ) =
      ∑ _Γ ∈ (PosetChain.strictChainFinsetsIcc S U).filter (fun Γ ↦ chainCardMap Γ = Γv),
        g Γv :=
    Finset.sum_congr rfl fun Γ hΓ ↦ congrArg g (Finset.mem_filter.1 hΓ).2
  rw [hfib_sum, Finset.sum_const, nsmul_eq_mul,
    card_fiber_chainCardMap_eq_chainVecMultinomial hSU hΓv]
  dsimp only [g]; ring

/-- **Theorem (`\label{thm_cardinality_quiver}`, matrix form
`\eqref{cardinality_matrix_quiver}`)**: for `S ⊆ U` and sinkless `Q₀`,
$|\mathcal D_S(U)| = (\mathbf U - \mathbf S)! (I - N)^{-1}_{\mathbf S, \mathbf U}$. -/
theorem card_sinkSet_repDAGAssignment_eq_inv (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    (#(sinkSet (repDAGAssignment V) S U) : ℚ) =
      (vecFact (cardVec U - cardVec S) : ℚ) *
        (1 - attachingCardMatrix V)⁻¹ (cardVecPoint S) (cardVecPoint U) := by
  have hz := congrArg (Int.cast (R := ℚ)) (card_sinkSet_repDAGAssignment_eq_sum_chain hQ hSU)
  push_cast at hz
  rw [hz, inv_one_sub_apply_eq_sum_chainProd_of_strictUpper (attachingCardMatrix_strictUpper V),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γv hΓv ↦ ?_
  have hc := (PosetChain.mem_strictChainFinsetsIcc.1 hΓv).2.1
  have hpos := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hΓv
  let L := #Γv - 1; let e := chainOrderIsoFin Γv hc
  let g : Fin (L + 1) → Q₀ → ℕ := fun i ↦ (e ⟨i.1, by omega⟩).1.val
  have hg : ∀ i : Fin L, g i.castSucc < g i.succ :=
    fun i ↦ e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1))
  have hg0 : g 0 = cardVec S := congrArg CardPoint.val (chainOrderIsoFin_zero hΓv hc)
  have hgL : g (Fin.last L) = cardVec U := by
    have hidx : (⟨(Fin.last L).1, by omega⟩ : Fin #Γv) =
        ⟨#Γv - 1, Nat.sub_lt hpos zero_lt_one⟩ := Fin.ext (by simp [L])
    dsimp only [g]; rw [hidx]; exact congrArg CardPoint.val (chainOrderIsoFin_last hΓv hc)
  have hL1 : vecL1Norm (g (Fin.last L) - g 0) = #(U \ S) := by
    rw [hgL, hg0, ← cardVec_sdiff hSU, vecL1Norm_cardVec]
  have hmult : chainVecMultinomial Γv =
      vecMultinomial Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc) := by
    rw [chainVecMultinomial_of_isChain hc]; rfl
  have hfac := factorizing_quiver_coefficient g hg; rw [hgL, hg0] at hfac
  have hcp_int :
      ((chainProd (fun c d ↦ ((vecPow c.val (fun b ↦
          ((quiverAdjMatrix Q₀ *ᵥ fun a ↦
            (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) : ℕ) : ℤ)) Γv : ℤ) : ℚ) =
        ∏ i : Fin L, ((vecPow (g i.castSucc) (fun b ↦
          ((quiverAdjMatrix Q₀ *ᵥ fun a ↦
            (g i.succ a : ℤ) - (g i.castSucc a : ℤ)) b).toNat) : ℕ) : ℚ) := by
    change Int.castRingHom ℚ (chainProd _ Γv) = _
    rw [map_chainProd, chainProd_of_isChain _ hc]
    simp only [Int.coe_castRingHom, Int.cast_natCast]; rfl
  have hcl : chainLen Γv = L := chainLen_def Γv
  rw [hcp_int, hmult, hcl, ← hL1, hgL, hg0, hfac, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; rw [chainProd_of_isChain (fun x y ↦ attachingCardMatrix V x y) hc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [attachingCardMatrix_apply_of_lt V (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i.1))),
    ← cast_vecPow_rat]; rfl

end TheoremCardinalityQuiver

/-! ### Cardinality Independence and Theorem `\label{thm:EC_cardinality_matrix_enumerator}` -/

section ECCardinality

private lemma prod_card_mul_vecFact_sub_one {Q₀ : Type*} [Fintype Q₀] (V : Q₀ → Type*)
    [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)] :
    (∏ a : Q₀, Fintype.card (V a)) * vecFact (fun a ↦ Fintype.card (V a) - 1) =
      vecFact (fun a ↦ Fintype.card (V a)) := by
  rw [vecFact_def, vecFact_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦
    Nat.mul_factorial_pred (Fintype.card_pos (α := V a)).ne'

private lemma vecPow_const_one {Q₀ : Type*} [Fintype Q₀] (e : Q₀ → ℕ) :
    vecPow (fun _ : Q₀ ↦ (1 : ℕ)) e = 1 := by
  rw [vecPow_def]; exact Finset.prod_eq_one fun _ _ ↦ one_pow _

/-- Vector multinomial coefficient $\binom{\mathbf{\overline V}}{\mathbf 1,
\bm\Gamma_1 - \mathbf 1, \ldots, \mathbf{\overline V} - \bm\Gamma_{L-1}}$ for a chain
$\bm\Gamma$ in $[\mathbf 1, \mathbf{\overline V}]$. -/
noncomputable def chainVecMultinomialOne {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] (Γv : Finset (CardPoint V)) : ℕ :=
  if hc : IsChain (· < ·) (Γv : Set (CardPoint V)) then
    let e := chainOrderIsoFin Γv hc
    vecMultinomial Finset.univ (Fin.cons (fun _ : Q₀ ↦ (1 : ℕ)) fun i : Fin (#Γv - 1) ↦
      (e ⟨i.1 + 1, by omega⟩).1.val - (e ⟨i.1, by omega⟩).1.val)
  else 1

theorem chainVecMultinomialOne_def {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] (Γv : Finset (CardPoint V)) :
    chainVecMultinomialOne Γv =
      if hc : IsChain (· < ·) (Γv : Set (CardPoint V)) then
        let e := chainOrderIsoFin Γv hc
        vecMultinomial Finset.univ (Fin.cons (fun _ : Q₀ ↦ (1 : ℕ)) fun i : Fin (#Γv - 1) ↦
          (e ⟨i.1 + 1, by omega⟩).1.val - (e ⟨i.1, by omega⟩).1.val)
      else 1 := rfl

theorem chainVecMultinomialOne_of_isChain {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] {Γv : Finset (CardPoint V)}
    (hc : IsChain (· < ·) (Γv : Set (CardPoint V))) :
    chainVecMultinomialOne Γv =
      vecMultinomial Finset.univ (Fin.cons (fun _ : Q₀ ↦ (1 : ℕ)) fun i : Fin (#Γv - 1) ↦
        (chainOrderIsoFin Γv hc ⟨i.1 + 1, by omega⟩).1.val -
          (chainOrderIsoFin Γv hc ⟨i.1, by omega⟩).1.val) := by
  dsimp only [chainVecMultinomialOne]; split_ifs; rfl

private lemma chainVecMultinomialOne_eq_mul {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]
    {Γv : Finset (CardPoint V)}
    (hΓv : Γv ∈ PosetChain.strictChainFinsetsIcc (1 : CardPoint V) ⊤) :
    chainVecMultinomialOne Γv = (∏ a : Q₀, Fintype.card (V a)) * chainVecMultinomial Γv := by
  have hc := (PosetChain.mem_strictChainFinsetsIcc.1 hΓv).2.1
  rw [chainVecMultinomialOne_of_isChain hc, chainVecMultinomial_of_isChain hc]
  let f : Fin (#Γv - 1) → Q₀ → ℕ := fun i ↦
    (chainOrderIsoFin Γv hc ⟨i.1 + 1, by omega⟩).1.val -
      (chainOrderIsoFin Γv hc ⟨i.1, by omega⟩).1.val
  let fcons : Fin ((#Γv - 1) + 1) → Q₀ → ℕ := Fin.cons (fun _ : Q₀ ↦ (1 : ℕ)) f
  have hsum := sum_chainVecDiff_eq hΓv hc
  have hsum_cons : ∑ i : Fin ((#Γv - 1) + 1), fcons i = fun a ↦ Fintype.card (V a) := by
    dsimp only [fcons]
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [hsum]
    ext a
    have hpos := Fintype.card_pos (α := V a)
    simp only [Pi.add_apply, Pi.sub_apply, CardPoint.top_val, CardPoint.one_val]; omega
  have hprod_cons :
      (∏ i : Fin ((#Γv - 1) + 1), vecFact (fcons i)) = ∏ i : Fin (#Γv - 1), vecFact (f i) := by
    dsimp only [fcons]
    rw [Fin.prod_univ_succ, Fin.cons_zero, vecFact_one, one_mul]; simp only [Fin.cons_succ]
  have hspec1 := vecMultinomial_spec Finset.univ fcons
  rw [hsum_cons, hprod_cons] at hspec1
  have hspec2 := vecMultinomial_spec Finset.univ f; rw [hsum] at hspec2
  have hvf : vecFact (fun a : Q₀ ↦ Fintype.card (V a)) =
      (∏ a : Q₀, Fintype.card (V a)) * vecFact ((⊤ : CardPoint V).val - (1 : CardPoint V).val) :=
    (prod_card_mul_vecFact_sub_one V).symm
  have hpos : 0 < ∏ i : Fin (#Γv - 1), vecFact (f i) := Finset.prod_pos fun _ _ ↦ vecFact_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (∏ i : Fin (#Γv - 1), vecFact (f i)) *
        vecMultinomial Finset.univ (Fin.cons (fun _ ↦ (1 : ℕ)) f)
      = vecFact (fun a ↦ Fintype.card (V a)) := hspec1
    _ = (∏ a : Q₀, Fintype.card (V a)) *
          ((∏ i : Fin (#Γv - 1), vecFact (f i)) * vecMultinomial Finset.univ f) := by
          rw [hspec2, hvf]
    _ = (∏ i : Fin (#Γv - 1), vecFact (f i)) *
          ((∏ a : Q₀, Fintype.card (V a)) * vecMultinomial Finset.univ f) := by ring

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Cardinality of $\mathcal R(S)$: $|\mathcal R(S)| = \mathbf S^{\mathsf A(Q)\mathbf S}$. -/
theorem card_repGraphs_eq_vecPow (S : Finset (RepVertex V)) :
    #(repGraphs S) =
      vecPow (cardVec S)
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (cardVec S a : ℤ)) b).toNat) := by
  rw [card_repGraphs, card_repOn]
  have hprod : ∏ e : Quiver.Total Q₀, (#(fiber S e.right)) ^ (#(fiber S e.left)) =
      ∏ e : Quiver.Total Q₀, (cardVec S e.right) ^ (cardVec S e.left) :=
    Finset.prod_congr rfl fun e _ ↦ by rw [cardVec_apply, cardVec_apply]
  rw [hprod, prod_quiverTotal_pow_eq_vecPow, vecPow_def, vecPow_def]
  exact Finset.prod_congr rfl fun b _ ↦ congrArg ((cardVec S b) ^ ·)
    (toNat_mulVec_quiverAdjMatrix (cardVec S) b).symm

/-- Equation `\eqref{eq:cardinality_independence}`: for `S ⊆ U` and sinkless `Q₀`,
$|\mathrm{EC}_S(U)| = \mathbf S^{\mathsf A(Q)\mathbf S} (\mathbf U - \mathbf S)!
(I - N)^{-1}_{\mathbf S, \mathbf U}$. -/
theorem card_stabilizingReps_eq_inv (hQ : IsSinkless Q₀) {S U : Finset (RepVertex V)}
    (hSU : S ⊆ U) :
    (#(stabilizingReps V S U) : ℚ) =
      ((vecPow (cardVec S)
          (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (cardVec S a : ℤ)) b).toNat) : ℕ) : ℚ) *
        (vecFact (cardVec U - cardVec S) : ℚ) *
        (1 - attachingCardMatrix V)⁻¹ (cardVecPoint S) (cardVecPoint U) := by
  rw [card_stabilizingReps hQ hSU, Nat.cast_mul, card_sinkSet_repDAGAssignment_eq_inv hQ hSU,
    card_repGraphs_eq_vecPow S]
  ring

private lemma pairwiseDisjoint_transversals_univ (hQ : QuiverNonterminal Q₀)
    (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    ((transversals V : Finset (Finset (RepVertex V))) :
      Set (Finset (RepVertex V))).PairwiseDisjoint (fun C ↦ stabilizingReps V C Finset.univ) := by
  have hpd := stabilizingReps_pairwiseDisjoint_transversals (V := V) hQ Finset.univ
  simpa only [Finset.filter_true_of_mem (fun C _ ↦ Finset.subset_univ C)] using hpd

/-- **Theorem (`\label{thm:EC_cardinality_matrix_enumerator}` and Introduction Theorem)**:
under `QuiverNonterminal Q₀` and nonempty fibers $V_a$,
$|\mathrm{EC}| = \mathbf{\overline V}! (I - N)^{-1}_{\mathbf 1, \mathbf{\overline V}}$. -/
theorem card_eventuallyConstantReps_eq_inv (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] [∀ a, Nonempty (V a)] (hQ : QuiverNonterminal Q₀) :
    (#(eventuallyConstantReps V) : ℚ) =
      (vecFact (fun a ↦ Fintype.card (V a)) : ℚ) * (1 - attachingCardMatrix V)⁻¹ 1 ⊤ := by
  have hcard : (#(eventuallyConstantReps V) : ℚ) =
      ∑ C ∈ transversals V, (#(stabilizingReps V C Finset.univ) : ℚ) := by
    rw [eventuallyConstantReps_eq_biUnion,
      Finset.card_biUnion (pairwiseDisjoint_transversals_univ hQ V), Nat.cast_sum]
  rw [hcard]
  have hconst : ∀ C ∈ transversals V,
      (#(stabilizingReps V C Finset.univ) : ℚ) =
        (vecFact (fun a ↦ Fintype.card (V a) - 1) : ℚ) *
          (1 - attachingCardMatrix V)⁻¹ 1 ⊤ := fun C hC ↦ by
    rw [card_stabilizingReps_eq_inv hQ.no_sink (Finset.subset_univ C),
      cardVec_eq_const_one_iff.2 hC, vecPow_const_one, Nat.cast_one, one_mul,
      cardVecPoint_mem_transversals hC, cardVecPoint_univ, cardVec_univ]; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_transversals V,
    Nat.cast_prod, ← mul_assoc, ← Nat.cast_prod, ← Nat.cast_mul,
    prod_card_mul_vecFact_sub_one V]

/-- **Theorem (`\label{thm:EC_cardinality_matrix_enumerator}`, chain form)**:
under `QuiverNonterminal Q₀` and nonempty fibers $V_a$,
$|\mathrm{EC}| = \sum_{\bm\Gamma \in \mathcal C_{\mathbb N^{Q_0}}
(\mathbf 1, \mathbf{\overline V})} (-1)^{|\overline V| - |Q_0| - L(\bm\Gamma)}
\binom{\mathbf{\overline V}}{\mathbf 1, \bm\Gamma_1 - \mathbf 1, \ldots,
\mathbf{\overline V} - \bm\Gamma_{L-1}} \prod_{\ell=1}^{L(\bm\Gamma)}
\bm\Gamma_{\ell-1}^{\mathsf A(Q)(\bm\Gamma_\ell - \bm\Gamma_{\ell-1})}$. -/
theorem card_eventuallyConstantReps_eq_sum_chain (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] [∀ a, Nonempty (V a)] (hQ : QuiverNonterminal Q₀) :
    (#(eventuallyConstantReps V) : ℤ) =
      ∑ Γv ∈ PosetChain.strictChainFinsetsIcc (1 : CardPoint V) ⊤,
        (-1 : ℤ) ^ (Fintype.card (RepVertex V) - Fintype.card Q₀ - chainLen Γv) *
          (chainVecMultinomialOne Γv : ℤ) *
          chainProd (fun c d ↦
            ((vecPow c.val (fun b ↦
              ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) : ℕ) :
              ℤ)) Γv := by
  have hcard : (#(eventuallyConstantReps V) : ℤ) =
      ∑ C ∈ transversals V, (#(stabilizingReps V C Finset.univ) : ℤ) := by
    rw [eventuallyConstantReps_eq_biUnion,
      Finset.card_biUnion (pairwiseDisjoint_transversals_univ hQ V), Nat.cast_sum]
  rw [hcard]
  let S_sum : ℤ := ∑ Γv ∈ PosetChain.strictChainFinsetsIcc (1 : CardPoint V) ⊤,
    (-1 : ℤ) ^ (Fintype.card (RepVertex V) - Fintype.card Q₀ - chainLen Γv) *
      (chainVecMultinomial Γv : ℤ) *
      chainProd (fun c d ↦ ((vecPow c.val (fun b ↦
        ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) : ℕ) : ℤ)) Γv
  have hconst : ∀ C ∈ transversals V, (#(stabilizingReps V C Finset.univ) : ℤ) = S_sum := by
    intro C hC
    rw [card_stabilizingReps hQ.no_sink (Finset.subset_univ C), card_repGraphs_eq_vecPow C,
      cardVec_eq_const_one_iff.2 hC, vecPow_const_one, mul_one,
      card_sinkSet_repDAGAssignment_eq_sum_chain hQ.no_sink (Finset.subset_univ C),
      cardVecPoint_mem_transversals hC, cardVecPoint_univ]
    refine Finset.sum_congr rfl fun Γv _ ↦ ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
      card_mem_transversals hC]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_transversals V]
  dsimp only [S_sum]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γv hΓv ↦ ?_
  rw [chainVecMultinomialOne_eq_mul hΓv, Nat.cast_mul]; ring

end ECCardinality

/-! ### Cardinality Function $E(\mathbf c, \mathbf d)$ and Recurrence -/

section CardinalityRecurrence

section CanonicalSubsets

variable {Q₀ : Type*} [Fintype Q₀]
variable (V : Q₀ → Type*) [∀ a, Fintype (V a)]

/-- Canonical vertex subset of $\overline V$ realizing cardinality vector `c : CardPoint V` by
taking the first `c.val a` elements under `Fintype.equivFin (V a)` in each fiber. -/
noncomputable def canonicalSubset (c : CardPoint V) : Finset (RepVertex V) :=
  Finset.univ.filter fun u : RepVertex V ↦
    (Fintype.equivFin (V u.vertex) u.elem).1 < c.val u.vertex

theorem canonicalSubset_mono {c d : CardPoint V} (hcd : c ≤ d) :
    canonicalSubset V c ⊆ canonicalSubset V d := fun u hu ↦ by
  rw [canonicalSubset, Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 (hcd u.vertex)⟩

@[simp]
theorem cardVecPoint_canonicalSubset [DecidableEq Q₀] [∀ a, DecidableEq (V a)] (c : CardPoint V) :
    cardVecPoint (canonicalSubset V c) = c := by
  ext a; rw [cardVecPoint_val, cardVec_apply]
  let e := Fintype.equivFin (V a)
  have hfib : fiber (canonicalSubset V c) a =
      Finset.univ.filter fun v : V a ↦ (e v).1 < c.val a := by
    ext v
    simp only [mem_fiber, canonicalSubset, Finset.mem_filter, Finset.mem_univ, true_and, e]
  rw [hfib]
  have hle : c.val a ≤ Fintype.card (V a) := c.le_card a
  symm
  calc
    c.val a = #(Finset.univ : Finset (Fin (c.val a))) := (Finset.card_fin (c.val a)).symm
    _ = #(Finset.univ.filter fun v : V a ↦ (e v).1 < c.val a) := by
      refine Finset.card_bij (fun (i : Fin (c.val a)) _ ↦ e.symm (Fin.castLE hle i))
        (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun v hv ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply,
          Fin.val_castLE]
        exact i.2
      · exact Fin.castLE_injective hle (e.symm.injective h)
      · have hv' : (e v).1 < c.val a := (Finset.mem_filter.1 hv).2
        refine ⟨⟨(e v).1, hv'⟩, Finset.mem_univ _, ?_⟩
        apply e.injective; rw [e.apply_symm_apply]; rfl

end CanonicalSubsets

/-- Realize any ordered pair `c ≤ d` in $[\mathbf 0, \mathbf{\overline V}]$ as cardinality
vectors of nested vertex subsets `S ⊆ U`. -/
theorem exists_subsets_cardVecPoint {Q₀ : Type*} [Finite Q₀] [DecidableEq Q₀]
    {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {c d : CardPoint V} (hcd : c ≤ d) :
    ∃ S U : Finset (RepVertex V), S ⊆ U ∧ cardVecPoint S = c ∧ cardVecPoint U = d := by
  let _ := Fintype.ofFinite Q₀
  exact ⟨canonicalSubset V c, canonicalSubset V d, canonicalSubset_mono V hcd,
    cardVecPoint_canonicalSubset V c, cardVecPoint_canonicalSubset V d⟩

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
  [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Cardinality independence: when `Q₀` has no sinks, `#(stabilizingReps V S U)` for `S ⊆ U`
depends only on the cardinality vectors `cardVecPoint S` and `cardVecPoint U`. -/
theorem card_stabilizingReps_eq_of_cardVecPoint (hQ : IsSinkless Q₀)
    {S₁ U₁ S₂ U₂ : Finset (RepVertex V)} (h₁ : S₁ ⊆ U₁) (h₂ : S₂ ⊆ U₂)
    (hS : cardVecPoint S₁ = cardVecPoint S₂) (hU : cardVecPoint U₁ = cardVecPoint U₂) :
    #(stabilizingReps V S₁ U₁) = #(stabilizingReps V S₂ U₂) := by
  apply Nat.cast_injective (R := ℚ)
  rw [card_stabilizingReps_eq_inv hQ h₁, card_stabilizingReps_eq_inv hQ h₂]
  have hS' : cardVec S₁ = cardVec S₂ := by
    simpa only [cardVecPoint_val] using congrArg CardPoint.val hS
  have hU' : cardVec U₁ = cardVec U₂ := by
    simpa only [cardVecPoint_val] using congrArg CardPoint.val hU
  rw [hS', hU', hS, hU]

variable (V) in
/-- Cardinality function $E(\mathbf c, \mathbf d) = |\mathrm{EC}_S(U)|$ for $\mathbf c \le
\mathbf d$ in $[\mathbf 0, \mathbf{\overline V}]$ (guarded to `0` when `¬ c ≤ d`). -/
noncomputable def ecCard (c d : CardPoint V) : ℕ :=
  if c ≤ d then #(stabilizingReps V (canonicalSubset V c) (canonicalSubset V d)) else 0

theorem ecCard_def (c d : CardPoint V) :
    ecCard V c d =
      if c ≤ d then #(stabilizingReps V (canonicalSubset V c) (canonicalSubset V d)) else 0 := rfl

theorem ecCard_of_not_le {c d : CardPoint V} (h : ¬ c ≤ d) : ecCard V c d = 0 := by
  rw [ecCard_def, ite_eq_right h]

/-- For `S ⊆ U` with `cardVecPoint S = c` and `cardVecPoint U = d`,
`ecCard V c d = #(stabilizingReps V S U)`. -/
theorem ecCard_eq_card_stabilizingReps (hQ : IsSinkless Q₀)
    {S U : Finset (RepVertex V)} (hSU : S ⊆ U) {c d : CardPoint V}
    (hc : cardVecPoint S = c) (hd : cardVecPoint U = d) :
    ecCard V c d = #(stabilizingReps V S U) := by
  have hcd : c ≤ d := hc ▸ hd ▸ cardVecPoint_mono hSU
  rw [ecCard_def, ite_eq_left hcd]
  exact card_stabilizingReps_eq_of_cardVecPoint hQ (canonicalSubset_mono V hcd) hSU
    ((cardVecPoint_canonicalSubset V c).trans hc.symm)
    ((cardVecPoint_canonicalSubset V d).trans hd.symm)

/-- Matrix-inverse formula for $E(\mathbf c, \mathbf d)$ when `c ≤ d`. -/
theorem ecCard_inv_eq (hQ : IsSinkless Q₀) {c d : CardPoint V} (hcd : c ≤ d) :
    (ecCard V c d : ℚ) =
      ((vecPow c.val (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (c.val a : ℤ)) b).toNat) : ℕ) :
        ℚ) *
        (vecFact (d.val - c.val) : ℚ) * (1 - attachingCardMatrix V)⁻¹ c d := by
  rw [ecCard_def, ite_eq_left hcd, card_stabilizingReps_eq_inv hQ (canonicalSubset_mono V hcd),
    ← cardVecPoint_val (canonicalSubset V c), cardVecPoint_canonicalSubset V c,
    ← cardVecPoint_val (canonicalSubset V d), cardVecPoint_canonicalSubset V d]

/-- Evaluating $E(\mathbf 1, \mathbf{\overline V})$ recovers $|\mathrm{EC}|$ via the number
$\mathbf{\overline V}^{\mathbf 1}$ of transversals. -/
theorem ecCard_one_top (hQ : QuiverNonterminal Q₀) [∀ a, Nonempty (V a)] :
    #(eventuallyConstantReps V) =
      vecPow (fun a ↦ Fintype.card (V a)) (fun _ ↦ 1) * ecCard V 1 ⊤ := by
  rw [eventuallyConstantReps_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_transversals_univ hQ V)]
  have hconst : ∀ C ∈ transversals V, #(stabilizingReps V C Finset.univ) = ecCard V 1 ⊤ :=
    fun C hC ↦ (ecCard_eq_card_stabilizingReps hQ.no_sink (Finset.subset_univ C)
      (cardVecPoint_mem_transversals hC) cardVecPoint_univ).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_transversals V, vecPow_one]

/-- **Remark (`\label{remark:card_recurrence}`, recurrence for $E(\mathbf c, \mathbf d)$)**:
for sinkless `Q₀` and `c ≤ d`,
$E(\mathbf c, \mathbf d) = \mathbf c^{\mathsf A(Q)\mathbf c} \delta_{\mathbf c, \mathbf d} +
\sum_{\mathbf c \le \mathbf t < \mathbf d} (-1)^{|\mathbf d - \mathbf t| - 1}
\binom{\mathbf d - \mathbf c}{\mathbf t - \mathbf c}
\mathbf t^{\mathsf A(Q)(\mathbf d - \mathbf t)} E(\mathbf c, \mathbf t)$. -/
theorem ecCard_rec (hQ : IsSinkless Q₀) {c d : CardPoint V} (hcd : c ≤ d) :
    (ecCard V c d : ℤ) =
      (if c = d then
        ((vecPow c.val (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (c.val a : ℤ)) b).toNat) : ℕ) :
          ℤ)
      else 0) +
      ∑ t ∈ Finset.Ico c d,
        (-1 : ℤ) ^ (vecL1Norm (d.val - t.val) - 1) *
          (vecChoose (d.val - c.val) (t.val - c.val) : ℤ) *
          ((vecPow t.val (fun b ↦
            ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (t.val a : ℤ)) b).toNat) : ℕ) :
            ℤ) *
          (ecCard V c t : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ecCard_inv_eq hQ hcd,
    inv_one_sub_apply_eq_rec_of_strictUpper (attachingCardMatrix_strictUpper V) c d,
    mul_add, Finset.mul_sum]
  congr 1
  · split_ifs with h
    · subst h
      have hsub0 : c.val - c.val = 0 := funext fun a ↦ Nat.sub_self (c.val a)
      simp only [hsub0, vecFact_zero, Nat.cast_one, mul_one]
    · simp only [mul_zero]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hct, htd⟩ := Finset.mem_Ico.1 ht
    rw [attachingCardMatrix_apply_of_lt V htd, ecCard_inv_eq hQ hct]
    have hle_sub : t.val - c.val ≤ d.val - c.val :=
      fun a ↦ Nat.sub_le_sub_right (htd.le a) (c.val a)
    have hch := vecChoose_mul_vecFact hle_sub
    have hdiff : (d.val - c.val) - (t.val - c.val) = d.val - t.val := by
      ext a; have h1 : c.val a ≤ t.val a := hct a; have h2 : t.val a ≤ d.val a := htd.le a
      simp only [Pi.sub_apply]; omega
    rw [hdiff] at hch
    have hchq : (vecFact (d.val - c.val) : ℚ) =
        (vecChoose (d.val - c.val) (t.val - c.val) : ℚ) *
          (vecFact (t.val - c.val) : ℚ) * (vecFact (d.val - t.val) : ℚ) := by
      exact_mod_cast hch.symm
    have hne : (vecFact (d.val - t.val) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (vecFact_pos _).ne'
    rw [hchq, ← cast_vecPow_rat]; field_simp [hne]

/-- **Remark (`\label{remark:card_recurrence}`, recurrence for $|\mathrm{EC}|$)**:
under `QuiverNonterminal Q₀` and nonempty fibers $V_a$,
$|\mathrm{EC}| = \delta_{\mathbf 1, \mathbf{\overline V}} + \mathbf{\overline V}^{\mathbf 1}
\sum_{\mathbf 1 \le \mathbf t < \mathbf{\overline V}} (-1)^{|\mathbf{\overline V} - \mathbf t|
- 1} \binom{\mathbf{\overline V} - \mathbf 1}{\mathbf t - \mathbf 1}
\mathbf t^{\mathsf A(Q)(\mathbf{\overline V} - \mathbf t)} E(\mathbf 1, \mathbf t)$. -/
theorem card_eventuallyConstantReps_rec (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] [∀ a, Nonempty (V a)] (hQ : QuiverNonterminal Q₀) :
    (#(eventuallyConstantReps V) : ℤ) =
      (if (1 : CardPoint V) = ⊤ then 1 else 0) +
        ((vecPow (fun a ↦ Fintype.card (V a)) (fun _ ↦ 1) : ℕ) : ℤ) *
          ∑ t ∈ Finset.Ico (1 : CardPoint V) ⊤,
            (-1 : ℤ) ^ (vecL1Norm ((⊤ : CardPoint V).val - t.val) - 1) *
              (vecChoose ((⊤ : CardPoint V).val - (1 : CardPoint V).val)
                (t.val - (1 : CardPoint V).val) : ℤ) *
              ((vecPow t.val (fun b ↦
                ((quiverAdjMatrix Q₀ *ᵥ fun a ↦
                  ((⊤ : CardPoint V).val a : ℤ) - (t.val a : ℤ)) b).toNat) : ℕ) : ℤ) *
              (ecCard V 1 t : ℤ) := by
  have h1 : (#(eventuallyConstantReps V) : ℤ) =
      ((vecPow (fun a ↦ Fintype.card (V a)) (fun _ ↦ 1) : ℕ) : ℤ) * (ecCard V 1 ⊤ : ℤ) := by
    exact_mod_cast ecCard_one_top hQ
  rw [h1, ecCard_rec hQ.no_sink (le_top : (1 : CardPoint V) ≤ ⊤), mul_add]
  congr 1
  split_ifs with h
  · have htop : ∀ a : Q₀, Fintype.card (V a) = 1 := fun a ↦ by
      have hva := congrArg (fun x : CardPoint V ↦ x.val a) h; simpa using hva.symm
    have hvp1 : vecPow (fun a : Q₀ ↦ Fintype.card (V a)) (fun _ ↦ 1) = 1 := by
      rw [vecPow_def]; exact Finset.prod_eq_one fun a _ ↦ by rw [htop a, one_pow]
    have hvp2 : vecPow (1 : CardPoint V).val
        (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ ((1 : CardPoint V).val a : ℤ)) b).toNat) =
        1 := by
      rw [vecPow_def]; exact Finset.prod_eq_one fun a _ ↦ by simp
    rw [hvp1, hvp2, Nat.cast_one, mul_one]
  · rw [mul_zero]

end CardinalityRecurrence

end Papers.arxiv_2606_16956
