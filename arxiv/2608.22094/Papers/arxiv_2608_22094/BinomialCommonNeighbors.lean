module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, "Almost Every Graph Is
   Reconstructible from Its Token Graphs", arXiv:2608.22094, https://arxiv.org/abs/2608.22094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable


/-!
# Common-Neighbor Binomial Law in `G(n, 1/2)`

This module connects `ProbabilityTheory.erdosRenyiMeasure` with Mathlib's binomial random graph
`SimpleGraph.binomialRandom` (`G(V, p)`) and establishes the exact `Bin(n - 2, 1/4)` distribution
and tail identity for the number of common neighbors `G.commonNeighborCount u v` of two distinct
vertices `u ≠ v` in `G(V, 1/2)`:

1. **Random-graph model identification**:
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_eq_binomialRandom`: `erdosRenyiMeasure V p =
     SimpleGraph.binomialRandom V p` for every finite vertex type `V` and `p : unitInterval`.
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_fintype`: uniform counting formula at
     `p = 1/2` over any `[Fintype V]`.
2. **Exact `Bin(n - 2, 1/4)` law and tail identity**:
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_eq`:
     `P(|N_G(u) ∩ N_G(v)| = k) = Bin(|V| - 2, 1/4).real {k}`.
   - `Papers.arxiv_2608_22094.hasLaw_commonNeighborCount_erdosRenyi` and
     `Papers.arxiv_2608_22094.hasLaw_commonNeighborCount_binomialRandom`:
     `|N_G(u) ∩ N_G(v)| ~ Bin(|V| - 2, 1/4)` under `erdosRenyiMeasure` and `G(V, 1/2)`.
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_le_four`:
     exact tail probability `(3 / 4) ^ (n - 2) * ∑ j ∈ Finset.range 5, (n - 2).choose j * 3⁻¹ ^ j`.

## Main declarations

- `Papers.arxiv_2608_22094.erdosRenyiMeasure_eq_binomialRandom`
- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_fintype`
- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_eq`
- `Papers.arxiv_2608_22094.hasLaw_commonNeighborCount_erdosRenyi`
- `Papers.arxiv_2608_22094.hasLaw_commonNeighborCount_binomialRandom`
- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_le_four`
- `Papers.arxiv_2608_22094.binomialRandom_half_real_commonNeighborCount_le_four`

## Source correspondence

Corresponds to `proofread_token_graphs.tex` (`arXiv:2608.22094`):
- Lines 67–71: `hasLaw_commonNeighborCount_erdosRenyi`,
  `hasLaw_commonNeighborCount_binomialRandom`,
  `erdosRenyiMeasure_half_real_commonNeighborCount_le_four`,
  `binomialRandom_half_real_commonNeighborCount_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22094

open Finset MeasureTheory Measure ProbabilityTheory SimpleGraph
open scoped ProbabilityTheory unitInterval

/-! ### 1. Equivalence of `erdosRenyiMeasure` and `SimpleGraph.binomialRandom` -/

section ModelEquiv

/-- On any finite vertex type `V` and edge probability `p : unitInterval`,
`ProbabilityTheory.erdosRenyiMeasure V p` equals Mathlib's `SimpleGraph.binomialRandom V p`. -/
theorem erdosRenyiMeasure_eq_binomialRandom (V : Type*) [Fintype V] (p : unitInterval) :
    erdosRenyiMeasure V p = SimpleGraph.binomialRandom V p := by
  classical
  refine ext_of_measureReal_singleton fun G ↦ ?_
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let ω₀ : ι → Bool := (edgeBoolEquiv V).symm G
  have hpre : edgeBoolEquiv V ⁻¹' {G} = ({ω₀} : Set (ι → Bool)) := by
    ext ω
    simp [ω₀, ← (edgeBoolEquiv V).eq_symm_apply]
  have hE_card : (Finset.univ.filter fun e : ι ↦ ω₀ e = true).card = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, (edgeBoolEquiv_symm_apply_eq_true V G e).mp
          (Finset.mem_filter.mp he).2⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e, G.edgeSet_subset_compl_diagSet he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (edgeBoolEquiv_symm_apply_eq_true V G _).mpr he⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hEc_card : (Finset.univ.filter fun e : ι ↦ ¬ ω₀ e = true).card =
      (Fintype.card V).choose 2 - G.edgeSet.ncard := by
    have hsum : (Finset.univ.filter fun e : ι ↦ ω₀ e = true).card +
        (Finset.univ.filter fun e : ι ↦ ¬ ω₀ e = true).card = Fintype.card ι := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun e ↦ ω₀ e = true)
    have hι : Fintype.card ι = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag
    omega
  have hlhs : (erdosRenyiMeasure V p).real {G} = (p : ℝ) ^ G.edgeSet.ncard *
      (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
    rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_singleton]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hE_card, hEc_card]
  have hrhs : (SimpleGraph.binomialRandom V p).real {G} = (p : ℝ) ^ G.edgeSet.ncard *
      (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
    rw [measureReal_def, binomialRandom_singleton, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, Nat.card_eq_fintype_card]
  exact hlhs.trans hrhs.symm

/-- Uniform counting formula for any set `A` of simple graphs on a finite vertex type `V` under
`erdosRenyiMeasure V ⟨1 / 2, _⟩`. -/
theorem erdosRenyiMeasure_half_real_fintype (V : Type*) [Fintype V] (A : Set (SimpleGraph V)) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real A =
      (Nat.card A : ℝ) / (2 : ℝ) ^ (Fintype.card V).choose 2 := by
  classical
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  change (erdosRenyiMeasure V half).real A = _
  let B : Finset (ι → Bool) := (edgeBoolEquiv V ⁻¹' A).toFinset
  have hpre : edgeBoolEquiv V ⁻¹' A = (B : Set (ι → Bool)) := by ext ω; simp [B]
  have hcardB : B.card = Nat.card A := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨edgeBoolEquiv V ω, by simpa [B] using hω⟩
        invFun := fun ⟨G, hG⟩ ↦ ⟨(edgeBoolEquiv V).symm G, by simpa [B] using hG⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext ((edgeBoolEquiv V).left_inv ω)
        right_inv := fun ⟨G, _⟩ ↦ Subtype.ext ((edgeBoolEquiv V).right_inv G) }
  have hcardι : Fintype.card ι = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_apply_finset]
  have hprod : ∀ ω : ι → Bool,
      (∏ e : ι, ((fun _ : ι ↦ half) e : ℝ) ^ (ω e).toNat *
        (1 - ((fun _ : ι ↦ half) e : ℝ)) ^ (1 - (ω e).toNat)) =
        ((2 : ℝ) ^ (Fintype.card V).choose 2)⁻¹ := fun ω ↦ by
    have hfactor : ∀ e : ι, (half : ℝ) ^ (ω e).toNat * (1 - (half : ℝ)) ^ (1 - (ω e).toNat) =
        (2 : ℝ)⁻¹ := fun e ↦ by cases ω e <;> norm_num [half]
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, hcardι, inv_pow]
  rw [Finset.sum_congr rfl fun ω _ ↦ hprod ω, Finset.sum_const, nsmul_eq_mul, hcardB,
    div_eq_mul_inv]

end ModelEquiv

/-! ### 2. Exact `Bin(n - 2, 1/4)` Distribution of Common Neighbors -/

section CommonNeighborBinomial

private def commonNeighborWitnessSet {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    Finset V :=
  (Finset.univ.erase u).erase v

private lemma ne_left_of_mem_commonNeighborWitnessSet {V : Type*} [Fintype V] [DecidableEq V]
    {u v w : V} (hw : w ∈ commonNeighborWitnessSet u v) : w ≠ u :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1

private lemma ne_right_of_mem_commonNeighborWitnessSet {V : Type*} [Fintype V] [DecidableEq V]
    {u v w : V} (hw : w ∈ commonNeighborWitnessSet u v) : w ≠ v :=
  (Finset.mem_erase.mp hw).1

private lemma card_commonNeighborWitnessSet {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    (commonNeighborWitnessSet u v).card = Fintype.card V - 2 := by
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [commonNeighborWitnessSet, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]

private def commonEdgePair {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    {w : V // w ∈ commonNeighborWitnessSet u v} × Bool ↪
      {e : Sym2 V // ¬ e.IsDiag} where
  toFun p :=
    if p.2 then
      ⟨s(v, p.1.1), Sym2.mk_isDiag_iff.not.mpr
        (ne_right_of_mem_commonNeighborWitnessSet p.1.2).symm⟩
    else
      ⟨s(u, p.1.1), Sym2.mk_isDiag_iff.not.mpr
        (ne_left_of_mem_commonNeighborWitnessSet p.1.2).symm⟩
  inj' := by
    rintro ⟨⟨w₁, hw₁⟩, b₁⟩ ⟨⟨w₂, hw₂⟩, b₂⟩ h
    have h1 := congrArg Subtype.val h
    have hw1u := ne_left_of_mem_commonNeighborWitnessSet hw₁
    have hw1v := ne_right_of_mem_commonNeighborWitnessSet hw₁
    have hw2u := ne_left_of_mem_commonNeighborWitnessSet hw₂
    have hw2v := ne_right_of_mem_commonNeighborWitnessSet hw₂
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at h1
    · rcases h1 with ⟨_, rfl⟩ | ⟨h1a, _⟩
      · rfl
      · exact (hw2u h1a.symm).elim
    · rcases h1 with ⟨huv', _⟩ | ⟨h1a, _⟩
      · exact (huv huv').elim
      · exact (hw2u h1a.symm).elim
    · rcases h1 with ⟨hvu', _⟩ | ⟨h1a, _⟩
      · exact (huv hvu'.symm).elim
      · exact (hw2v h1a.symm).elim
    · rcases h1 with ⟨_, rfl⟩ | ⟨h1a, _⟩
      · rfl
      · exact (hw2v h1a.symm).elim

private lemma commonEdgePair_false {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (w : {w : V // w ∈ commonNeighborWitnessSet u v}) :
    commonEdgePair huv (w, false) =
      ⟨s(u, w.1), Sym2.mk_isDiag_iff.not.mpr
        (ne_left_of_mem_commonNeighborWitnessSet w.2).symm⟩ := rfl

private lemma commonEdgePair_true {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (w : {w : V // w ∈ commonNeighborWitnessSet u v}) :
    commonEdgePair huv (w, true) =
      ⟨s(v, w.1), Sym2.mk_isDiag_iff.not.mpr
        (ne_right_of_mem_commonNeighborWitnessSet w.2).symm⟩ := rfl

private lemma commonNeighborCount_edgeBoolEquiv_eq_card_filter
    {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    (by classical exact (edgeBoolEquiv V ω).commonNeighborCount u v) =
      (Finset.univ.filter fun w : {w : V // w ∈ commonNeighborWitnessSet u v} ↦
        ω (commonEdgePair huv (w, false)) = true ∧
          ω (commonEdgePair huv (w, true)) = true).card := by
  classical
  rw [commonNeighborCount_def]
  refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) ?_ ?_ ?_
  · rw [mem_commonNeighborFinset, edgeBoolEquiv_adj, edgeBoolEquiv_adj] at hw
    obtain ⟨⟨huw, _⟩, ⟨hvw, _⟩⟩ := hw
    exact Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩⟩
  · intro w hw
    rw [mem_commonNeighborFinset, edgeBoolEquiv_adj, edgeBoolEquiv_adj] at hw
    obtain ⟨⟨_, hωu⟩, ⟨_, hωv⟩⟩ := hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [commonEdgePair_false]; exact hωu
    · rw [commonEdgePair_true]; exact hωv
  · intro w₁ _ w₂ _ heq
    exact congrArg Subtype.val heq
  · rintro ⟨w, hw⟩ hmem
    rw [Finset.mem_filter] at hmem
    have hwu : u ≠ w := (ne_left_of_mem_commonNeighborWitnessSet hw).symm
    have hwv : v ≠ w := (ne_right_of_mem_commonNeighborWitnessSet hw).symm
    have h1 := hmem.2.1; rw [commonEdgePair_false] at h1
    have h2 := hmem.2.2; rw [commonEdgePair_true] at h2
    have hadj_u : (edgeBoolEquiv V ω).Adj u w := (edgeBoolEquiv_adj V ω u w).mpr ⟨hwu, h1⟩
    have hadj_v : (edgeBoolEquiv V ω).Adj v w := (edgeBoolEquiv_adj V ω v w).mpr ⟨hwv, h2⟩
    exact ⟨w, (mem_commonNeighborFinset).mpr ⟨hadj_u, hadj_v⟩, rfl⟩

private lemma card_pairFun_fiber_eq
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    (Finset.univ.filter fun g : α → Bool × Bool ↦
        (Finset.univ.filter fun w : α ↦ g w = (true, true)) = T).card =
      3 ^ (Fintype.card α - T.card) := by
  let P3 := {p : Bool × Bool // p ≠ (true, true)}
  have hP3 : Fintype.card P3 = 3 := by decide
  rw [← Fintype.card_subtype]
  let e : {g : α → Bool × Bool //
        (Finset.univ.filter fun w : α ↦ g w = (true, true)) = T} ≃
      ({w : α // w ∉ T} → P3) :=
    { toFun := fun ⟨g, hg⟩ w ↦ ⟨g w.1, fun h ↦ by
        have hm : w.1 ∈ Finset.univ.filter (fun x : α ↦ g x = (true, true)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact w.2 (hg ▸ hm)⟩
      invFun := fun f ↦ ⟨fun w ↦ if hw : w ∈ T then (true, true) else (f ⟨w, hw⟩).1, by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hw
        · simp [hw]
        · exact ⟨fun h ↦ ((f ⟨w, hw⟩).2 h).elim, fun h ↦ (hw h).elim⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| funext fun w ↦ by
        dsimp only
        split_ifs with hw
        · have hw' : w ∈ Finset.univ.filter (fun x : α ↦ g x = (true, true)) := hg.symm ▸ hw
          exact (Finset.mem_filter.mp hw').2.symm
        · rfl
      right_inv := fun f ↦ funext fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        dsimp only
        split_ifs
        rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, hP3]
  have hc : Fintype.card {w : α // w ∉ T} = Fintype.card α - T.card := by
    have hc' : Fintype.card {w : α // w ∉ T} = (Tᶜ).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hc', Finset.card_compl]
  rw [hc]

private lemma card_pairFun_filter_eq
    {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    Fintype.card {g : α → Bool × Bool //
        (Finset.univ.filter fun w : α ↦ g w = (true, true)).card = k} =
      (Fintype.card α).choose k * 3 ^ (Fintype.card α - k) := by
  rw [Fintype.card_subtype]
  have hbi : (Finset.univ.filter fun g : α → Bool × Bool ↦
        (Finset.univ.filter fun w : α ↦ g w = (true, true)).card = k) =
      ((Finset.univ : Finset α).powersetCard k).biUnion
        (fun T ↦ Finset.univ.filter fun g : α → Bool × Bool ↦
          (Finset.univ.filter fun w : α ↦ g w = (true, true)) = T) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hg ↦ ⟨_, hg, rfl⟩, fun ⟨_, hT, hgT⟩ ↦ hgT ▸ hT⟩
  have hdisj : ((Finset.univ : Finset α).powersetCard k : Set (Finset α)).PairwiseDisjoint
      (fun T ↦ Finset.univ.filter fun g : α → Bool × Bool ↦
        (Finset.univ.filter fun w : α ↦ g w = (true, true)) = T) := by
    intro T₁ _ T₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rw [Finset.mem_filter] at hg1 hg2
    exact hne (hg1.2.symm.trans hg2.2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hsum : ∀ T ∈ (Finset.univ : Finset α).powersetCard k,
      (Finset.univ.filter fun g : α → Bool × Bool ↦
        (Finset.univ.filter fun w : α ↦ g w = (true, true)) = T).card =
        3 ^ (Fintype.card α - k) := fun T hT ↦ by
    rw [card_pairFun_fiber_eq T, (Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ]

private def boolFunEquivBoolProd : (Bool → Bool) ≃ Bool × Bool where
  toFun h := (h false, h true)
  invFun p b := if b then p.2 else p.1
  left_inv h := by ext b; cases b <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

private lemma measurableSet_simpleGraph {V : Type*} [Finite V] (S : Set (SimpleGraph V)) :
    MeasurableSet S := by
  change @MeasurableSet (SimpleGraph V) inferInstance S
  rw [measurableSpace_simpleGraph_eq_top]
  trivial

/-- Under `erdosRenyiMeasure V ⟨1 / 2, _⟩`, the probability that two distinct vertices `u ≠ v`
have exactly `k` common neighbors equals the `Bin(|V| - 2, 1/4)` probability mass at `k`. -/
theorem erdosRenyiMeasure_half_real_commonNeighborCount_eq
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) (k : ℕ) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) = k} =
      Bin(Fintype.card V - 2, ⟨1 / 4, by norm_num⟩).real {k} := by
  classical
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let W₀ := {w : V // w ∈ commonNeighborWitnessSet u v}
  let f := commonEdgePair huv
  let R := {e : ι // e ∉ Set.range f}
  let eι : (W₀ × Bool) ⊕ R ≃ ι :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range f))
  let splitCfg : (ι → Bool) ≃ (W₀ → Bool × Bool) × (R → Bool) :=
    ((Equiv.arrowCongr eι (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow (W₀ × Bool) R Bool)).trans
      (Equiv.prodCongr
        ((Equiv.curry W₀ Bool Bool).trans
          (Equiv.arrowCongr (Equiv.refl W₀) boolFunEquivBoolProd))
        (Equiv.refl (R → Bool)))
  have hsplit_eq : ∀ (ω : ι → Bool) (w : W₀),
      (splitCfg ω).1 w = (ω (f (w, false)), ω (f (w, true))) := fun _ _ ↦ rfl
  have hW0_card : Fintype.card W₀ = Fintype.card V - 2 := by
    rw [Fintype.card_coe, card_commonNeighborWitnessSet huv]
  have hι_card : 2 * (Fintype.card V - 2) + Fintype.card R = (Fintype.card V).choose 2 := by
    have h1 := Fintype.card_congr eι
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, mul_comm _ 2,
      hW0_card, Sym2.card_subtype_not_diag] at h1
    exact h1
  have hnat_card :
      Nat.card {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) = k} =
        ((Fintype.card V - 2).choose k * 3 ^ (Fintype.card V - 2 - k)) * 2 ^ Fintype.card R := by
    have heq_pre :
        Nat.card {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) = k} =
          Nat.card {ω : ι → Bool |
            (by classical exact (edgeBoolEquiv V ω).commonNeighborCount u v) = k} :=
      Nat.card_congr
        { toFun := fun ⟨G, hG⟩ ↦ ⟨(edgeBoolEquiv V).symm G, by simpa using hG⟩
          invFun := fun ⟨ω, hω⟩ ↦ ⟨edgeBoolEquiv V ω, hω⟩
          left_inv := fun ⟨G, _⟩ ↦ Subtype.ext ((edgeBoolEquiv V).apply_symm_apply G)
          right_inv := fun ⟨ω, _⟩ ↦ Subtype.ext ((edgeBoolEquiv V).symm_apply_apply ω) }
    rw [heq_pre, Nat.card_eq_fintype_card]
    have hcfg :
        {ω : ι → Bool | (by classical exact (edgeBoolEquiv V ω).commonNeighborCount u v) = k} ≃
          {g : W₀ → Bool × Bool //
            (Finset.univ.filter fun w : W₀ ↦ g w = (true, true)).card = k} × (R → Bool) :=
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨⟨(splitCfg ω).1, by
          have h1 := commonNeighborCount_edgeBoolEquiv_eq_card_filter huv ω
          rw [Set.mem_ofPred_eq] at hω
          rw [hω] at h1
          refine (congrArg Finset.card ?_).trans h1.symm
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit_eq, Prod.ext_iff]
          rfl⟩, (splitCfg ω).2⟩
        invFun := fun ⟨⟨g, hg⟩, r⟩ ↦ ⟨splitCfg.symm (g, r), by
          rw [Set.mem_ofPred_eq, commonNeighborCount_edgeBoolEquiv_eq_card_filter huv]
          have hsp : splitCfg (splitCfg.symm (g, r)) = (g, r) := splitCfg.apply_symm_apply (g, r)
          have hf1 : ∀ w : W₀, (splitCfg (splitCfg.symm (g, r))).1 w = g w := fun w ↦ by
            rw [hsp]
          refine (congrArg Finset.card ?_).trans hg
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hf1 w, hsplit_eq,
            Prod.ext_iff]
          rfl⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (splitCfg.symm_apply_apply ω)
        right_inv := fun ⟨⟨g, _⟩, r⟩ ↦ by
          dsimp only
          have h := splitCfg.apply_symm_apply (g, r)
          refine Prod.ext ?_ ?_
          · exact Subtype.ext (congrArg Prod.fst h)
          · dsimp only; exact congrArg Prod.snd h }
    rw [Fintype.card_congr hcfg, Fintype.card_prod, card_pairFun_filter_eq k, hW0_card,
      Fintype.card_fun, Fintype.card_bool]
  rw [erdosRenyiMeasure_half_real_fintype, hnat_card, binomial_real_singleton]
  set m := Fintype.card V - 2
  have hden : (2 : ℝ) ^ (Fintype.card V).choose 2 = (4 : ℝ) ^ m * (2 : ℝ) ^ Fintype.card R := by
    rw [← hι_card, pow_add, pow_mul]
    norm_num
  rw [hden]
  push_cast
  have h2R_ne : (2 : ℝ) ^ Fintype.card R ≠ 0 := by positivity
  have hfrac : (↑(m.choose k) * (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ Fintype.card R) /
      ((4 : ℝ) ^ m * (2 : ℝ) ^ Fintype.card R) =
      (↑(m.choose k) : ℝ) * (3 : ℝ) ^ (m - k) / (4 : ℝ) ^ m := by
    field_simp [h2R_ne]
  rw [hfrac]
  by_cases hkm : k ≤ m
  · have hpow4 : (4 : ℝ) ^ m = (4 : ℝ) ^ k * (4 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow4]
    change _ = (m.choose k : ℝ) * (1 / 4 : ℝ) ^ k * (1 - (1 / 4 : ℝ)) ^ (m - k)
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34, div_pow, div_pow]
    field_simp
    simp
  · have hcho0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hkm)
    simp [hcho0]

/-- For distinct vertices `u ≠ v` in a finite vertex type `V`, the common neighbor count
`G.commonNeighborCount u v` under `erdosRenyiMeasure V ⟨1 / 2, _⟩` follows `Bin(|V| - 2, 1/4)`. -/
theorem hasLaw_commonNeighborCount_erdosRenyi
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph V ↦ by classical exact G.commonNeighborCount u v)
      Bin(Fintype.card V - 2, ⟨1 / 4, by norm_num⟩)
      (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩) where
  aemeasurable := (show Measurable
      (fun G : SimpleGraph V ↦ by classical exact G.commonNeighborCount u v) from
    fun _ _ ↦ measurableSet_simpleGraph _).aemeasurable
  map_eq := by
    refine ext_of_measureReal_singleton fun k ↦ ?_
    have hm : Measurable (fun G : SimpleGraph V ↦ by classical exact G.commonNeighborCount u v) :=
      fun _ _ ↦ measurableSet_simpleGraph _
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton k), ← measureReal_def]
    exact erdosRenyiMeasure_half_real_commonNeighborCount_eq huv k

/-- For distinct vertices `u ≠ v` in a finite vertex type `V`, `G.commonNeighborCount u v` under
`SimpleGraph.binomialRandom V ⟨1 / 2, _⟩` (`G(V, 1/2)`) follows `Bin(|V| - 2, 1/4)`. -/
theorem hasLaw_commonNeighborCount_binomialRandom
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph V ↦ by classical exact G.commonNeighborCount u v)
      Bin(Fintype.card V - 2, ⟨1 / 4, by norm_num⟩)
      G(V, ⟨1 / 2, by norm_num⟩) := by
  rw [← erdosRenyiMeasure_eq_binomialRandom]
  exact hasLaw_commonNeighborCount_erdosRenyi huv

/-- Exact lower-tail identity for `P(|N_G(u) ∩ N_G(v)| ≤ 4)` under `erdosRenyiMeasure V ⟨1/2, _⟩`:
`(3 / 4) ^ (|V| - 2) * ∑ j ∈ Finset.range 5, (|V| - 2).choose j * 3⁻¹ ^ j`. -/
theorem erdosRenyiMeasure_half_real_commonNeighborCount_le_four
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) ≤ 4} =
      (3 / 4 : ℝ) ^ (Fintype.card V - 2) *
        ∑ j ∈ Finset.range 5, ((Fintype.card V - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j := by
  have hunion :
      {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) ≤ 4} =
        ⋃ j ∈ Finset.range 5,
          {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) = j} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨_, by omega, rfl⟩, fun ⟨j, hj, heq⟩ ↦ heq ▸ by omega⟩
  have hdisj : (↑(Finset.range 5) : Set ℕ).PairwiseDisjoint
      (fun j ↦ {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) = j}) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro G hGi hGj
    exact hij (hGi.symm.trans hGj)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_simpleGraph _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erdosRenyiMeasure_half_real_commonNeighborCount_eq huv j, binomial_real_singleton]
  set m := Fintype.card V - 2
  by_cases hjm : j ≤ m
  · have hpow34 : (3 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ j * (3 / 4 : ℝ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    rw [hpow34]
    change (m.choose j : ℝ) * (1 / 4 : ℝ) ^ j * (1 - (1 / 4 : ℝ)) ^ (m - j) = _
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34, inv_pow, div_pow, div_pow, div_pow]
    field_simp
    simp
  · have hcho0 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hjm)
    simp [hcho0]

/-- Exact lower-tail identity for `P(|N_G(u) ∩ N_G(v)| ≤ 4)` under `G(V, 1/2)`:
`(3 / 4) ^ (|V| - 2) * ∑ j ∈ Finset.range 5, (|V| - 2).choose j * 3⁻¹ ^ j`. -/
theorem binomialRandom_half_real_commonNeighborCount_le_four
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (G(V, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) ≤ 4} =
      (3 / 4 : ℝ) ^ (Fintype.card V - 2) *
        ∑ j ∈ Finset.range 5, ((Fintype.card V - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j := by
  rw [← erdosRenyiMeasure_eq_binomialRandom]
  exact erdosRenyiMeasure_half_real_commonNeighborCount_le_four huv

end CommonNeighborBinomial

end Papers.arxiv_2608_22094
