module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_24515.HypercubeLayerBasis
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grebennikov–Marciano First-Moment Bound and Odd-Layer $C_6^-$-Free Hypercube Subgraph

This module builds on `Papers.arxiv_2603_24515.HypercubeLayerBasis` and formalizes under
standard Lean axioms the probabilistic counting argument and odd-layer union of the
Grebennikov–Marciano construction in $Q_n$:

1. **First-moment edge count and averaging lower bound**: exact count
   `card_filter_gmLayerGraph_adj_upward` of assignments
   $\omega : \mathrm{Fin}\,n \to (\mathbb{F}_2^r \setminus \{0\})$ retaining a fixed upward layer
   edge, and averaging lower bound `exists_gmLayerGraph_card_edgeFinset_ge` showing that for every
   $1 \le r \le n$ some choice of $\omega$ keeps at least $\frac{4725}{32768}|E(L_r(Q_n))|$ edges.
2. **Odd-layer union and $C_6^-$-freeness**: the $C_6^-$ configuration predicate
   `IsCubeSixCycleMinus`, the odd-layer union `gmOddUnion n ωs`, $C_6^-$-freeness
   `not_isCubeSixCycleMinus_gmOddUnion`, the additive edge-count decomposition
   `card_edgeFinset_gmOddUnion`, and the combined density bound
   `exists_gmOddUnion_card_edgeFinset_ge` giving a $C_6^-$-free spanning subgraph of $Q_n$ with at
   least $\frac{4725}{65536}|E(Q_n)|$ edges for every `n : ℕ`.

## Main declarations
* `Papers.arxiv_2603_24515.card_filter_gmLayerGraph_adj_upward`,
  `Papers.arxiv_2603_24515.exists_gmLayerGraph_card_edgeFinset_ge`.
* `Papers.arxiv_2603_24515.IsCubeSixCycleMinus`,
  `Papers.arxiv_2603_24515.isCubeSixCycleMinus_def`,
  `Papers.arxiv_2603_24515.isCubeSixCycleMinus_iff`,
  `Papers.arxiv_2603_24515.gmOddUnion`,
  `Papers.arxiv_2603_24515.gmOddUnion_def`,
  `Papers.arxiv_2603_24515.gmOddUnion_adj`,
  `Papers.arxiv_2603_24515.gmOddUnion_eq_biSup`,
  `Papers.arxiv_2603_24515.gmOddUnion_le_hypercubeGraph`,
  `Papers.arxiv_2603_24515.not_isCubeSixCycleMinus_gmOddUnion`,
  `Papers.arxiv_2603_24515.card_edgeFinset_gmOddUnion`,
  `Papers.arxiv_2603_24515.exists_gmOddUnion_card_edgeFinset_ge`.

## Source correspondence
* `cycles.tex`:
  * Section 2, Grebennikov–Marciano $C_6^-$-free odd-layer construction (lines 263–281):
    `card_filter_gmLayerGraph_adj_upward`, `exists_gmLayerGraph_card_edgeFinset_ge`,
    `IsCubeSixCycleMinus`, `gmOddUnion`, `not_isCubeSixCycleMinus_gmOddUnion`,
    `card_edgeFinset_gmOddUnion`, `exists_gmOddUnion_card_edgeFinset_ge`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24515

open Finset Function

/-! ### 1. First-moment counting and averaging lower bound -/

section FirstMoment

private local instance instDecidableLinearIndependentZMod2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (v : ι → Fin r → ZMod 2) : Decidable (LinearIndependent (ZMod 2) v) :=
  decidableLinearIndependentZMod2 v

private lemma linearIndependent_iff_of_eq {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {v w : ι → M} (h : ∀ i, v i = w i) :
    LinearIndependent R v ↔ LinearIndependent R w := by
  rw [funext h]

private lemma option_linearIndependent_iff_notMem_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} {f : ι → Fin r → ZMod 2} (hf : LinearIndependent (ZMod 2) f) (v : Fin r → ZMod 2) :
    LinearIndependent (ZMod 2) (fun o : Option ι ↦ o.elim v f) ↔
      v ∉ Finset.univ.image (fun c : ι → ZMod 2 ↦ ∑ i, c i • f i) := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli hv ↦ ?_, fun hnot g hg o ↦ ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
    have h0 := hli (fun o ↦ o.elim 1 c) (by
      rw [Fintype.sum_option]
      simpa using vec_add_self _) none
    exact one_ne_zero h0
  · rw [Fintype.sum_option] at hg
    simp only [Option.elim_none, Option.elim_some] at hg
    have hg0 : g none = 0 := by
      rcases zmod2_eq_zero_or_one (g none) with h0 | h1
      · exact h0
      · exfalso
        rw [h1, one_smul] at hg
        refine hnot (Finset.mem_image.mpr ⟨fun i ↦ g (some i), Finset.mem_univ _, ?_⟩)
        calc ∑ i, g (some i) • f i
            = (v + v) + ∑ i, g (some i) • f i := by rw [vec_add_self, zero_add]
          _ = v + (v + ∑ i, g (some i) • f i) := by abel
          _ = v := by rw [hg, add_zero]
    cases o with
    | none => exact hg0
    | some i =>
      rw [hg0, zero_smul, zero_add] at hg
      exact Fintype.linearIndependent_iff.mp hf (fun j ↦ g (some j)) hg i

private lemma card_nonzeroF2Vec_option_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} {f : ι → Fin r → ZMod 2} (hf : LinearIndependent (ZMod 2) f) :
    #(Finset.univ.filter fun a : NonzeroF2Vec r ↦
        LinearIndependent (ZMod 2) (fun o : Option ι ↦ o.elim a.1 f)) =
      2 ^ r - 2 ^ Fintype.card ι := by
  let Sspan : Finset (Fin r → ZMod 2) :=
    Finset.univ.image (fun c : ι → ZMod 2 ↦ ∑ i, c i • f i)
  have hinj : Function.Injective (fun c : ι → ZMod 2 ↦ ∑ i, c i • f i) := by
    intro c₁ c₂ heq
    funext i
    have h0 : ∑ j, (c₁ j - c₂ j) • f j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hf _ h0 i)
  have hcardS : #Sspan = 2 ^ Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
    simp
  have hbij : ((Finset.univ.filter fun a : NonzeroF2Vec r ↦
      LinearIndependent (ZMod 2) (fun o : Option ι ↦ o.elim a.1 f)).image Subtype.val) =
        Finset.univ \ Sspan := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      option_linearIndependent_iff_notMem_span hf, Finset.mem_sdiff, Sspan]
    refine ⟨fun ⟨a, ha, hval⟩ ↦ hval ▸ ha, fun hv ↦ ?_⟩
    have hv0 : v ≠ 0 := fun h ↦ hv ⟨0, by simp [h]⟩
    exact ⟨⟨v, hv0⟩, hv, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi, hcardS]
  simp

private lemma card_filter_mul_card_of_update_count {n : ℕ} {α : Type*} [Fintype α]
    (P Q : (Fin n → α) → Prop) [DecidablePred P] [DecidablePred Q] (i : Fin n) (K : ℕ)
    (hPQ : ∀ ω, P ω → Q ω)
    (hQ_upd : ∀ ω a, Q (Function.update ω i a) ↔ Q ω)
    (hcount : ∀ ω, Q ω → #(Finset.univ.filter fun a : α ↦ P (Function.update ω i a)) = K) :
    #(Finset.univ.filter P) * Fintype.card α = #(Finset.univ.filter Q) * K := by
  have hPQ : ∀ ω, P ω → Q ω := hPQ
  classical
  let LHS : Finset ((Fin n → α) × α) :=
    Finset.univ.filter fun p ↦ P (Function.update p.1 i p.2)
  let RHS : Finset ((Fin n → α) × α) :=
    (Finset.univ.filter P) ×ˢ Finset.univ
  let swapUpd : (Fin n → α) × α → (Fin n → α) × α :=
    fun p ↦ (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive swapUpd := by
    rintro ⟨ω, a⟩
    simp [swapUpd]
  have himg : LHS.image swapUpd = RHS := by
    ext ⟨ω', b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, LHS, RHS]
    refine ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun hP ↦ ⟨swapUpd (ω', b), ?_, hinv (ω', b)⟩⟩
    · have hfst : Function.update p.1 i p.2 = ω' := congrArg Prod.fst heq
      exact hfst ▸ hp
    · have hfst : Function.update (Function.update ω' i b) i (ω' i) = ω' :=
        congrArg Prod.fst (hinv (ω', b))
      simpa [swapUpd, hfst] using hP
  have hcard1 : #LHS = #(Finset.univ.filter P) * Fintype.card α := by
    rw [← Finset.card_image_of_injective _ hinv.injective, himg, Finset.card_product,
      Finset.card_univ]
  have hcard2 : #LHS = ∑ ω : Fin n → α,
      #(Finset.univ.filter fun a : α ↦ P (Function.update ω i a)) := by
    have hbij : LHS = Finset.univ.biUnion (fun ω : Fin n → α ↦
        (Finset.univ.filter fun a : α ↦ P (Function.update ω i a)).image (fun a ↦ (ω, a))) := by
      ext ⟨ω, a⟩
      simp [LHS]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro ω₁ _ ω₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
      exact (Prod.mk.inj h2).1.symm
  rw [← hcard1, hcard2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Q))]
  · rw [Finset.sum_congr rfl fun ω hω ↦ hcount ω (Finset.mem_filter.mp hω).2,
      Finset.sum_const, smul_eq_mul]
  · intro ω _ hnotQ
    rw [Finset.mem_filter] at hnotQ
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hP := (Finset.mem_filter.mp ha).2
    exact hnotQ ⟨Finset.mem_univ _, (hQ_upd ω a).mp (hPQ _ hP)⟩

private def lowerSubsetPred {n r : ℕ} (hr : 1 ≤ r) (A : Finset (Fin n))
    (ω : Fin n → NonzeroF2Vec r) : Prop :=
  LinearIndependent (ZMod 2)
    (fun o : Option A ↦ o.elim (gmBaseVec r hr) (fun s ↦ (ω s.1).1))

private local instance instDecidablePredLowerSubsetPred {n r : ℕ} (hr : 1 ≤ r)
    (A : Finset (Fin n)) : DecidablePred (lowerSubsetPred (n := n) hr A) := fun _ ↦
  decidableLinearIndependentZMod2 _

private lemma card_lowerSubsetPred_mul {n r : ℕ} (hr : 1 ≤ r) :
    ∀ (A : Finset (Fin n)), #A < r →
      #(Finset.univ.filter (lowerSubsetPred (n := n) hr A)) * (2 ^ r - 1) ^ #A =
        (2 ^ r - 1) ^ n * ∏ k ∈ Finset.Ico 1 (#A + 1), (2 ^ r - 2 ^ k) := by
  intro A
  induction A using Finset.cons_induction with
  | empty =>
    intro _
    have htrue : Finset.univ.filter (lowerSubsetPred (n := n) hr ∅) = Finset.univ := by
      refine Finset.filter_true_of_mem fun ω _ ↦ ?_
      refine Fintype.linearIndependent_iff.mpr fun g hg o ↦ ?_
      cases o with
      | none =>
        rw [Fintype.sum_option] at hg
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Option.elim] at hg
        rcases zmod2_eq_zero_or_one (g none) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hg
          exact (gmBaseVec_ne_zero r hr hg).elim
      | some s => exact Finset.notMem_empty s.1 s.2 |>.elim
    simp [htrue, Fintype.card_pi]
  | cons i A hi ih =>
    intro hcard
    rw [Finset.card_cons] at hcard ⊢
    have hltA : #A < r := by omega
    -- Equiv between `Option (cons i A)` and `Option (Option A)` putting `some ⟨i, _⟩` at `none`.
    let ev : Option (Finset.cons i A hi) ≃ Option (Option A) :=
      { toFun := fun o ↦ match o with
          | none => some none
          | some ⟨j, hj⟩ =>
            if hji : j = i then none
            else some (some ⟨j, (Finset.mem_cons.mp hj).resolve_left hji⟩)
        invFun := fun o ↦ match o with
          | none => some ⟨i, Finset.mem_cons_self i A⟩
          | some none => none
          | some (some ⟨j, hj⟩) => some ⟨j, Finset.mem_cons.mpr (Or.inr hj)⟩
        left_inv := fun o ↦ by
          cases o with
          | none => rfl
          | some s =>
            rcases s with ⟨j, hj⟩
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some o' =>
            cases o' with
            | none => rfl
            | some s =>
              rcases s with ⟨j, hj⟩
              have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
              simp [hji] }
    have hstep_iff : ∀ ω : Fin n → NonzeroF2Vec r,
        lowerSubsetPred hr (Finset.cons i A hi) ω ↔
          LinearIndependent (ZMod 2) (fun o : Option (Option A) ↦
            o.elim (ω i).1 (fun o' ↦ o'.elim (gmBaseVec r hr) (fun s ↦ (ω s.1).1))) := by
      intro ω
      simp only [lowerSubsetPred]
      rw [← linearIndependent_equiv ev]
      refine linearIndependent_iff_of_eq fun o ↦ ?_
      cases o with
      | none => rfl
      | some s =>
        rcases s with ⟨j, hj⟩
        by_cases hji : j = i
        · subst hji; simp [ev]
        · simp [ev, hji]
    have hmul := card_filter_mul_card_of_update_count
      (lowerSubsetPred hr (Finset.cons i A hi)) (lowerSubsetPred hr A) i (2 ^ r - 2 ^ (#A + 1))
      (fun ω hω ↦ by
        have hli := (hstep_iff ω).mp hω
        exact hli.comp some (@Option.some_injective _))
      (fun ω a ↦ by
        simp only [lowerSubsetPred]
        refine linearIndependent_iff_of_eq fun o ↦ ?_
        cases o with
        | none => rfl
        | some s =>
          have hne : s.1 ≠ i := fun h ↦ hi (h ▸ s.2)
          simp [Function.update_of_ne hne])
      (fun ω hω ↦ by
        have hli_A : LinearIndependent (ZMod 2)
            (fun o : Option A ↦ o.elim (gmBaseVec r hr) (fun s ↦ (ω s.1).1)) := hω
        have heq_filter : (Finset.univ.filter fun a : NonzeroF2Vec r ↦
            lowerSubsetPred hr (Finset.cons i A hi) (Function.update ω i a)) =
              Finset.univ.filter fun a : NonzeroF2Vec r ↦
                LinearIndependent (ZMod 2) (fun o : Option (Option A) ↦
                  o.elim a.1 (fun o' ↦ o'.elim (gmBaseVec r hr) (fun s ↦ (ω s.1).1))) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep_iff]
          refine linearIndependent_iff_of_eq fun o ↦ ?_
          cases o with
          | none => simp
          | some o' =>
            cases o' with
            | none => rfl
            | some s =>
              have hne : s.1 ≠ i := fun h ↦ hi (h ▸ s.2)
              simp [Function.update_of_ne hne]
        rw [heq_filter, card_nonzeroF2Vec_option_extension hli_A, Fintype.card_option,
          Fintype.card_coe])
    rw [card_nonzeroF2Vec] at hmul
    calc #(Finset.univ.filter (lowerSubsetPred hr (Finset.cons i A hi))) *
            (2 ^ r - 1) ^ (#A + 1)
        = (#(Finset.univ.filter (lowerSubsetPred hr (Finset.cons i A hi))) * (2 ^ r - 1)) *
            (2 ^ r - 1) ^ #A := by ring
      _ = (#(Finset.univ.filter (lowerSubsetPred hr A)) * (2 ^ r - 2 ^ (#A + 1))) *
            (2 ^ r - 1) ^ #A := by rw [hmul]
      _ = (#(Finset.univ.filter (lowerSubsetPred hr A)) * (2 ^ r - 1) ^ #A) *
            (2 ^ r - 2 ^ (#A + 1)) := by ring
      _ = ((2 ^ r - 1) ^ n * ∏ k ∈ Finset.Ico 1 (#A + 1), (2 ^ r - 2 ^ k)) *
            (2 ^ r - 2 ^ (#A + 1)) := by rw [ih hltA]
      _ = (2 ^ r - 1) ^ n *
            ((∏ k ∈ Finset.Ico 1 (#A + 1), (2 ^ r - 2 ^ k)) * (2 ^ r - 2 ^ (#A + 1))) := by ring
      _ = (2 ^ r - 1) ^ n * ∏ k ∈ Finset.Ico 1 (#A + 1 + 1), (2 ^ r - 2 ^ k) := by
          conv_rhs => rw [Finset.prod_Ico_succ_top (by omega)]

/-- Exact count of assignments `ω : Fin n → NonzeroF2Vec r` keeping a given upward layer edge
`(x, Function.update x j true)` (`x j = false`, `bitWeight x + 1 = r`) in `gmLayerGraph`. -/
theorem card_filter_gmLayerGraph_adj_upward {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {x : Fin n → Bool} {j : Fin n} (hxj : x j = false) (hwx : bitWeight x + 1 = r) :
    #(Finset.univ.filter fun ω : Fin n → NonzeroF2Vec r ↦
        (gmLayerGraph n r hr ω).Adj x (Function.update x j true)) =
      (2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) * ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) := by
  let y := Function.update x j true
  let S := bitSupport x
  have hjS : j ∉ S := by simp [S, hxj]
  have hcardS : #S = r - 1 := by rw [card_bitSupport]; omega
  have hadj_cube : (SimpleGraph.hypercubeGraph n).Adj x y :=
    SimpleGraph.adj_hypercubeGraph_update x j (by simp [hxj])
  have hwy : bitWeight y = r := by rw [bitWeight_update_true_of_false hxj, hwx]
  have hlower_eq : ∀ ω : Fin n → NonzeroF2Vec r,
      x ∈ gmLowerSet n r hr ω ↔ lowerSubsetPred hr S ω := by
    intro ω
    simp only [mem_gmLowerSet, lowerSubsetPred]
    have hwx' : bitWeight x = r - 1 := by omega
    simp only [hwx', true_and]
    let es : Option {i : Fin n // x i = true} ≃ Option S :=
      Equiv.optionCongr (Equiv.subtypeEquivRight fun i ↦ mem_bitSupport.symm)
    rw [← linearIndependent_equiv es.symm]
    refine linearIndependent_iff_of_eq fun o ↦ ?_
    cases o <;> rfl
  have hupper_eq : ∀ ω : Fin n → NonzeroF2Vec r,
      y ∈ gmUpperSet n r ω ↔
        LinearIndependent (ZMod 2) (fun o : Option S ↦ o.elim (ω j).1 (fun s ↦ (ω s.1).1)) := by
    intro ω
    simp only [mem_gmUpperSet, hwy, true_and]
    let ey : {i : Fin n // y i = true} ≃ Option S :=
      { toFun := fun i ↦ if hij : i.1 = j then none
          else some ⟨i.1, by
            have hyi := i.2
            simp only [y, Function.update_of_ne hij] at hyi
            exact mem_bitSupport.mpr hyi⟩
        invFun := fun o ↦ match o with
          | none => ⟨j, by simp [y]⟩
          | some s => ⟨s.1, by
              have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
              simp [y, Function.update_of_ne hne, mem_bitSupport.mp s.2]⟩
        left_inv := fun i ↦ by
          rcases i with ⟨k, hk⟩
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some s =>
            have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
            simp [hne] }
    rw [← linearIndependent_equiv ey.symm]
    refine linearIndependent_iff_of_eq fun o ↦ ?_
    cases o with
    | none => rfl
    | some s =>
      have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
      simp [ey]
  let P : (Fin n → NonzeroF2Vec r) → Prop := fun ω ↦
    (gmLayerGraph n r hr ω).Adj x y
  have hP_iff : ∀ ω, P ω ↔ lowerSubsetPred hr S ω ∧
      LinearIndependent (ZMod 2) (fun o : Option S ↦ o.elim (ω j).1 (fun s ↦ (ω s.1).1)) := by
    intro ω
    simp only [P, gmLayerGraph_adj, hadj_cube, true_and]
    have hnot_xu : x ∉ gmUpperSet n r ω := fun h ↦ by have := (mem_gmUpperSet.mp h).1; omega
    have hnot_yl : y ∉ gmLowerSet n r hr ω := fun h ↦ by have := (mem_gmLowerSet.mp h).1; omega
    simp [mem_gmVertSet, hnot_xu, hnot_yl, hlower_eq, hupper_eq]
  have hmul_j := card_filter_mul_card_of_update_count P (lowerSubsetPred hr S) j (2 ^ (r - 1))
    (fun ω hω ↦ ((hP_iff ω).mp hω).1)
    (fun ω a ↦ by
      simp only [lowerSubsetPred]
      refine linearIndependent_iff_of_eq fun o ↦ ?_
      cases o with
      | none => rfl
      | some s =>
        have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
        simp [Function.update_of_ne hne])
    (fun ω hω ↦ by
      have hli_S : LinearIndependent (ZMod 2) (fun s : S ↦ (ω s.1).1) :=
        hω.comp some (@Option.some_injective _)
      have heq_f : (Finset.univ.filter fun a : NonzeroF2Vec r ↦ P (Function.update ω j a)) =
          Finset.univ.filter fun a : NonzeroF2Vec r ↦
            LinearIndependent (ZMod 2) (fun o : Option S ↦ o.elim a.1 (fun s ↦ (ω s.1).1)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff]
        have hQ : lowerSubsetPred hr S (Function.update ω j a) := by
          have heq : (fun o : Option S ↦
              o.elim (gmBaseVec r hr) fun s ↦ (Function.update ω j a s.1).1) =
              fun o : Option S ↦ o.elim (gmBaseVec r hr) fun s ↦ (ω s.1).1 := by
            funext o
            cases o with
            | none => rfl
            | some s =>
              have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
              simp [Function.update_of_ne hne]
          simpa only [lowerSubsetPred, heq] using hω
        simp only [hQ, true_and]
        refine linearIndependent_iff_of_eq fun o ↦ ?_
        cases o with
        | none => simp
        | some s =>
          have hne : s.1 ≠ j := fun h ↦ hjS (h ▸ s.2)
          simp [Function.update_of_ne hne]
      rw [heq_f, card_nonzeroF2Vec_option_extension hli_S, Fintype.card_coe, hcardS]
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      omega)
  rw [card_nonzeroF2Vec] at hmul_j
  have hbase := card_lowerSubsetPred_mul (n := n) hr S (by omega)
  have hico : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hcardS] at hbase
  rw [hico] at hbase
  have hpow_r : (2 ^ r - 1) ^ r = (2 ^ r - 1) * (2 ^ r - 1) ^ (r - 1) := by
    conv_lhs => arg 2; rw [← hico]
    rw [pow_succ']
  have hprod_eq : #(Finset.univ.filter P) * (2 ^ r - 1) ^ r =
      ((2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) * ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k)) *
        (2 ^ r - 1) ^ r := by
    calc #(Finset.univ.filter P) * (2 ^ r - 1) ^ r
        = (#(Finset.univ.filter P) * (2 ^ r - 1)) * (2 ^ r - 1) ^ (r - 1) := by
          rw [hpow_r]; ring
      _ = (#(Finset.univ.filter (lowerSubsetPred hr S)) * 2 ^ (r - 1)) *
            (2 ^ r - 1) ^ (r - 1) := by rw [hmul_j]
      _ = (#(Finset.univ.filter (lowerSubsetPred hr S)) * (2 ^ r - 1) ^ (r - 1)) *
            2 ^ (r - 1) := by ring
      _ = ((2 ^ r - 1) ^ n * ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k)) * 2 ^ (r - 1) := by
          rw [hbase]
      _ = ((2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) * ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k)) *
            (2 ^ r - 1) ^ r := by
          have hn : (2 ^ r - 1) ^ n = (2 ^ r - 1) ^ (n - r) * (2 ^ r - 1) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hrn]
          rw [hn]; ring
  have hpos : 0 < (2 ^ r - 1) ^ r := by
    apply pow_pos
    have : 2 ≤ 2 ^ r := le_self_pow₀ (by omega) (by omega)
    omega
  exact Nat.eq_of_mul_eq_mul_right hpos hprod_eq

private lemma prod_one_sub_ge {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have ih' := ih (fun a ha ↦ hf0 a (Finset.mem_cons_of_mem ha))
      (fun a ha ↦ hf1 a (Finset.mem_cons_of_mem ha))
    have hx0 := hf0 x (Finset.mem_cons_self x s)
    have hx1 := hf1 x (Finset.mem_cons_self x s)
    have hprod_nonneg : 0 ≤ ∏ a ∈ s, (1 - f a) :=
      Finset.prod_nonneg fun a ha ↦ sub_nonneg.mpr (hf1 a (Finset.mem_cons_of_mem ha))
    have hsum_nonneg : 0 ≤ ∑ a ∈ s, f a :=
      Finset.sum_nonneg fun a ha ↦ hf0 a (Finset.mem_cons_of_mem ha)
    by_cases hle : 0 ≤ 1 - ∑ a ∈ s, f a
    · calc 1 - (f x + ∑ a ∈ s, f a)
          ≤ (1 - f x) * (1 - ∑ a ∈ s, f a) := by nlinarith
        _ ≤ (1 - f x) * ∏ a ∈ s, (1 - f a) :=
            mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hx1)
    · have : 1 - (f x + ∑ a ∈ s, f a) ≤ 0 := by linarith
      exact this.trans (mul_nonneg (sub_nonneg.mpr hx1) hprod_nonneg)

private lemma sum_half_pow_Ico_le (M : ℕ) (hM : 4 ≤ M) :
    ∑ m ∈ Finset.Ico 5 (M + 1), ((1 / 2 : ℝ) ^ m) ≤ (1 / 16 : ℝ) := by
  have hsum_eq : ∀ K : ℕ, 4 ≤ K →
      ∑ m ∈ Finset.Ico 5 (K + 1), ((1 / 2 : ℝ) ^ m) = (1 / 16 : ℝ) - (1 / 2 : ℝ) ^ K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => norm_num
    | succ K hK ihK =>
      rw [Finset.sum_Ico_succ_top (by omega), ihK]
      have : (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ K := by ring
      linarith
  rw [hsum_eq M hM]
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
  linarith

private lemma prod_dyadic_ge (r : ℕ) (hr : 1 ≤ r) :
    (4725 / 16384 : ℝ) ≤ ∏ m ∈ Finset.Ico 1 r, (1 - (1 / 2 : ℝ) ^ m) := by
  rcases Nat.lt_or_ge r 6 with hr6 | hr6
  · interval_cases r <;> norm_num [Finset.prod_Ico_succ_top]
  · have hsplit : Finset.Ico 1 r = Finset.Ico 1 5 ∪ Finset.Ico 5 r :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico 1 5) (Finset.Ico 5 r) :=
      Finset.Ico_disjoint_Ico_consecutive 1 5 r
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ m ∈ Finset.Ico 1 5, (1 - (1 / 2 : ℝ) ^ m) = (315 / 1024 : ℝ) := by
      norm_num [Finset.prod_Ico_succ_top]
    have htail : (15 / 16 : ℝ) ≤ ∏ m ∈ Finset.Ico 5 r, (1 - (1 / 2 : ℝ) ^ m) := by
      have h1 := prod_one_sub_ge (Finset.Ico 5 r) (fun m ↦ (1 / 2 : ℝ) ^ m)
        (fun m _ ↦ by positivity)
        (fun m _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
      have h2 : ∑ m ∈ Finset.Ico 5 r, ((1 / 2 : ℝ) ^ m) ≤ (1 / 16 : ℝ) := by
        have hr' : r = (r - 1) + 1 := by omega
        rw [hr']
        exact sum_half_pow_Ico_le (r - 1) (by omega)
      linarith
    rw [hhead]
    nlinarith

private lemma gm_ratio_ge {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (4725 / 32768 : ℝ) * ((2 ^ r - 1 : ℕ) ^ n : ℝ) ≤
      (((2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) *
        ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) := by
  have h2r : 2 ≤ 2 ^ r := le_self_pow₀ (by omega) (by omega)
  have hpos_base : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ r - 1)
  have hsplit_n : ((2 ^ r - 1 : ℕ) ^ n : ℝ) =
      ((2 ^ r - 1 : ℕ) ^ (n - r) : ℝ) * ((2 ^ r - 1 : ℕ) ^ r : ℝ) := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  -- Compare factor by factor against `(1/2) * ∏_{m=1}^{r-1} (1 - (1/2)^m)`.
  have hfirst : (1 / 2 : ℝ) * ((2 ^ r - 1 : ℕ) : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by
    have hcast : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    linarith
  have hprod_factors :
      (∏ m ∈ Finset.Ico 1 r, (1 - (1 / 2 : ℝ) ^ m)) * ((2 ^ r - 1 : ℕ) ^ (r - 1) : ℝ) ≤
        ((∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) := by
    -- Reverse index `k ↦ r - k` on `Ico 1 r`.
    have hrev : ∏ m ∈ Finset.Ico 1 r, (1 - (1 / 2 : ℝ) ^ m) =
        ∏ k ∈ Finset.Ico 1 r, (1 - (1 / 2 : ℝ) ^ (r - k)) := by
      refine Finset.prod_bij (fun m _ ↦ r - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
        (fun k hk ↦ ⟨r - k, ?_, ?_⟩) (fun m hm ↦ ?_)
      · rw [Finset.mem_Ico] at hm ⊢; omega
      · rw [Finset.mem_Ico] at hm₁ hm₂; omega
      · rw [Finset.mem_Ico] at hk ⊢; omega
      · rw [Finset.mem_Ico] at hk; omega
      · rw [Finset.mem_Ico] at hm
        have : r - (r - m) = m := by omega
        rw [this]
    have hcard_Ico : #(Finset.Ico 1 r) = r - 1 := by simp
    rw [hrev, ← hcard_Ico, ← Finset.prod_const, ← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · have h1 : (1 / 2 : ℝ) ^ (r - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_nonneg (by linarith) (le_of_lt hpos_base)
    · rw [Finset.mem_Ico] at hk
      have h2kr : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hcast1 : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hcast2 : ((2 ^ r - 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ r - (2 : ℝ) ^ k := by
        rw [Nat.cast_sub h2kr, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast1, hcast2]
      have hpow_split : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (r - k) = (2 : ℝ) ^ k := by
        have hrk : r = (r - k) + k := by omega
        conv_lhs => arg 1; rw [hrk, pow_add]
        have h1 : (2 : ℝ) ^ (r - k) * (1 / 2 : ℝ) ^ (r - k) = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (r - k) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (r - k)
            = ((2 : ℝ) ^ (r - k) * (1 / 2 : ℝ) ^ (r - k)) * (2 : ℝ) ^ k := by ring
          _ = (2 : ℝ) ^ k := by rw [h1, one_mul]
      have hpos_pow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r - k) := by positivity
      calc (1 - (1 / 2 : ℝ) ^ (r - k)) * ((2 : ℝ) ^ r - 1)
          = (2 : ℝ) ^ r - (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (r - k) - 1 +
              (1 / 2 : ℝ) ^ (r - k) := by ring
        _ = (2 : ℝ) ^ r - (2 : ℝ) ^ k - (1 - (1 / 2 : ℝ) ^ (r - k)) := by
            rw [hpow_split]; ring
        _ ≤ (2 : ℝ) ^ r - (2 : ℝ) ^ k := by
            have : (1 / 2 : ℝ) ^ (r - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
  have hcore : (4725 / 32768 : ℝ) * ((2 ^ r - 1 : ℕ) ^ r : ℝ) ≤
      ((2 ^ (r - 1) : ℕ) : ℝ) * ((∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) := by
    have hr_pow : ((2 ^ r - 1 : ℕ) ^ r : ℝ) =
        ((2 ^ r - 1 : ℕ) : ℝ) * ((2 ^ r - 1 : ℕ) ^ (r - 1) : ℝ) := by
      have h1 : 1 + (r - 1) = r := by omega
      conv_lhs => arg 2; rw [← h1]
      rw [pow_add, pow_one]
    rw [hr_pow]
    have hdy := prod_dyadic_ge r hr
    calc (4725 / 32768 : ℝ) * (((2 ^ r - 1 : ℕ) : ℝ) * ((2 ^ r - 1 : ℕ) ^ (r - 1) : ℝ))
        = ((1 / 2 : ℝ) * ((2 ^ r - 1 : ℕ) : ℝ)) *
            ((4725 / 16384 : ℝ) * ((2 ^ r - 1 : ℕ) ^ (r - 1) : ℝ)) := by ring
      _ ≤ ((2 ^ (r - 1) : ℕ) : ℝ) *
            ((∏ m ∈ Finset.Ico 1 r, (1 - (1 / 2 : ℝ) ^ m)) *
              ((2 ^ r - 1 : ℕ) ^ (r - 1) : ℝ)) := by
          refine mul_le_mul hfirst ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hdy (by positivity)
      _ ≤ ((2 ^ (r - 1) : ℕ) : ℝ) * ((∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_factors (by positivity)
  rw [hsplit_n, Nat.cast_mul, Nat.cast_mul]
  calc (4725 / 32768 : ℝ) *
          (((2 ^ r - 1 : ℕ) ^ (n - r) : ℝ) * ((2 ^ r - 1 : ℕ) ^ r : ℝ))
      = (((2 ^ r - 1) ^ (n - r) : ℕ) : ℝ) *
          ((4725 / 32768 : ℝ) * ((2 ^ r - 1 : ℕ) ^ r : ℝ)) := by push_cast; ring
    _ ≤ (((2 ^ r - 1) ^ (n - r) : ℕ) : ℝ) *
          (((2 ^ (r - 1) : ℕ) : ℝ) *
            ((∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (((2 ^ r - 1) ^ (n - r) : ℕ) : ℝ) * ((2 ^ (r - 1) : ℕ) : ℝ) *
          ((∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) := by ring

end FirstMoment

/-- By first-moment averaging over `ω : Fin n → NonzeroF2Vec r`, for every `1 ≤ r ≤ n` there
exists a choice `ω` whose layer subgraph `gmLayerGraph n r hr ω` retains at least `4725 / 32768`
of the edges of `hypercubeLayerGraph n r`. -/
theorem exists_gmLayerGraph_card_edgeFinset_ge {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ ω : Fin n → NonzeroF2Vec r,
      (4725 / 32768 : ℝ) * (#(hypercubeLayerGraph n r).edgeFinset : ℝ) ≤
        (#(gmLayerGraph n r hr ω).edgeFinset : ℝ) := by
  let L := (upwardPairs n).filter fun p ↦ bitWeight p.1 + 1 = r
  have hcardL : #(hypercubeLayerGraph n r).edgeFinset = #L := by
    rw [card_edgeFinset_eq_card_upward _ (hypercubeLayerGraph_le_hypercubeGraph n r)]
    congr 1
    ext p
    simp only [Finset.mem_filter, L]
    exact and_congr_right fun hp ↦
      hypercubeLayerGraph_adj_upward_iff (mem_upwardPairs.mp hp)
  have hcard_gm : ∀ ω : Fin n → NonzeroF2Vec r,
      #(gmLayerGraph n r hr ω).edgeFinset =
        #(L.filter fun p ↦ (gmLayerGraph n r hr ω).Adj p.1 (Function.update p.1 p.2 true)) := by
    intro ω
    rw [card_edgeFinset_eq_card_upward _
      ((gmLayerGraph_le_hypercubeLayerGraph n r hr ω).trans
        (hypercubeLayerGraph_le_hypercubeGraph n r))]
    congr 1
    ext p
    simp only [Finset.mem_filter, L]
    refine ⟨fun ⟨hp, hadj⟩ ↦ ⟨⟨hp, ?_⟩, hadj⟩, fun ⟨⟨hp, _⟩, hadj⟩ ↦ ⟨hp, hadj⟩⟩
    exact (hypercubeLayerGraph_adj_upward_iff (mem_upwardPairs.mp hp)).mp
      (gmLayerGraph_le_hypercubeLayerGraph n r hr ω hadj)
  have hdouble : (∑ ω : Fin n → NonzeroF2Vec r, #(gmLayerGraph n r hr ω).edgeFinset) =
      #L * ((2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) *
        ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k)) := by
    simp_rw [hcard_gm]
    have hswap : (∑ ω : Fin n → NonzeroF2Vec r,
        #(L.filter fun p ↦ (gmLayerGraph n r hr ω).Adj p.1 (Function.update p.1 p.2 true))) =
          ∑ p ∈ L, #(Finset.univ.filter fun ω : Fin n → NonzeroF2Vec r ↦
            (gmLayerGraph n r hr ω).Adj p.1 (Function.update p.1 p.2 true)) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl fun p hp ↦ ?_, Finset.sum_const, smul_eq_mul]
    have hp' := Finset.mem_filter.mp hp
    exact card_filter_gmLayerGraph_adj_upward hr hrn (mem_upwardPairs.mp hp'.1) hp'.2
  have hne : (Finset.univ : Finset (Fin n → NonzeroF2Vec r)).Nonempty :=
    ⟨fun _ ↦ ⟨gmBaseVec r hr, gmBaseVec_ne_zero r hr⟩, Finset.mem_univ _⟩
  have hcard_univ : (#(Finset.univ : Finset (Fin n → NonzeroF2Vec r)) : ℝ) =
      ((2 ^ r - 1 : ℕ) ^ n : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fun, card_nonzeroF2Vec, Fintype.card_fin, Nat.cast_pow]
  have hsum_ge : (#(Finset.univ : Finset (Fin n → NonzeroF2Vec r)) : ℝ) *
      ((4725 / 32768 : ℝ) * (#(hypercubeLayerGraph n r).edgeFinset : ℝ)) ≤
        ∑ ω ∈ Finset.univ, (#(gmLayerGraph n r hr ω).edgeFinset : ℝ) := by
    rw [← Nat.cast_sum, hdouble, hcardL, hcard_univ, Nat.cast_mul]
    have hgm := gm_ratio_ge (n := n) r hr hrn
    calc (((2 ^ r - 1 : ℕ) ^ n : ℝ)) * ((4725 / 32768 : ℝ) * (#L : ℝ))
        = (#L : ℝ) * ((4725 / 32768 : ℝ) * ((2 ^ r - 1 : ℕ) ^ n : ℝ)) := by ring
      _ ≤ (#L : ℝ) * (((2 ^ r - 1) ^ (n - r) * 2 ^ (r - 1) *
            ∏ k ∈ Finset.Ico 1 r, (2 ^ r - 2 ^ k) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgm (Nat.cast_nonneg _)
  have hsum_ge' : ∑ _ω ∈ (Finset.univ : Finset (Fin n → NonzeroF2Vec r)),
      ((4725 / 32768 : ℝ) * (#(hypercubeLayerGraph n r).edgeFinset : ℝ)) ≤
        ∑ ω ∈ Finset.univ, (#(gmLayerGraph n r hr ω).edgeFinset : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact hsum_ge
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le hne hsum_ge'
  exact ⟨ω, hω⟩

/-! ### 2. Union across odd layers and $C_6^-$-freeness -/

/-- A $6$-tuple `v : Fin 6 → (Fin n → Bool)` forms a $C_6^-$ configuration in `H` (a $5$-edge path
in $H \cap Q_n$ whose endpoints are adjacent in $Q_n$, i.e., a copy of $C_6$ in $Q_n$ with at most
one edge missing from `H`). -/
def IsCubeSixCycleMinus {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin 6 → Fin n → Bool) : Prop :=
  Function.Injective v ∧
    (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
      (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
    (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)

/-- Definitional expansion of `IsCubeSixCycleMinus`. -/
theorem isCubeSixCycleMinus_def {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin 6 → Fin n → Bool) :
    IsCubeSixCycleMinus H v =
      (Function.Injective v ∧
        (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)) := by
  simp only [IsCubeSixCycleMinus]

/-- Unfolding equivalence for `IsCubeSixCycleMinus`. -/
@[simp, grind =]
theorem isCubeSixCycleMinus_iff {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    {v : Fin 6 → Fin n → Bool} :
    IsCubeSixCycleMinus H v ↔
      Function.Injective v ∧
        (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0) := by
  simp only [IsCubeSixCycleMinus]

/-- The spanning subgraph of `hypercubeGraph n` formed by taking the union of
`gmLayerGraph n r hr (ωs r hr)` over all odd integers `1 ≤ r ≤ n`. -/
def gmOddUnion (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ r : {r : ℕ // r ∈ (Finset.Icc 1 n).filter Odd},
    (gmLayerGraph n r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1
      (ωs r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1)).Adj x y
  symm := ⟨fun _ _ ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩
  loopless := ⟨fun _ ⟨r, hr⟩ ↦ (gmLayerGraph n r.1 _ _).loopless.irrefl _ hr⟩

/-- Definitional expansion of `gmOddUnion`. -/
theorem gmOddUnion_def (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    gmOddUnion n ωs =
      { Adj := fun x y ↦ ∃ r : {r : ℕ // r ∈ (Finset.Icc 1 n).filter Odd},
          (gmLayerGraph n r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1
            (ωs r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1)).Adj x y
        symm := ⟨fun _ _ ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩
        loopless := ⟨fun _ ⟨r, hr⟩ ↦
          (gmLayerGraph n r.1 _ _).loopless.irrefl _ hr⟩ } := by
  simp only [gmOddUnion]

/-- Adjacency characterization for `gmOddUnion`. -/
@[simp, grind =]
theorem gmOddUnion_adj {n : ℕ} {ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r}
    {x y : Fin n → Bool} :
    (gmOddUnion n ωs).Adj x y ↔
      ∃ r : {r : ℕ // r ∈ (Finset.Icc 1 n).filter Odd},
        (gmLayerGraph n r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1
          (ωs r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1)).Adj x y := by
  simp only [gmOddUnion]

/-- Decidable adjacency instance for `gmOddUnion`. -/
instance instDecidableRelGmOddUnionAdj (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    DecidableRel (gmOddUnion n ωs).Adj := fun _ _ ↦
  @decidable_of_iff _ _ gmOddUnion_adj.symm Fintype.decidableExistsFintype

/-- `gmOddUnion n ωs` equals the indexed supremum `⨆` of `gmLayerGraph` over odd `1 ≤ r ≤ n`. -/
theorem gmOddUnion_eq_biSup (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    gmOddUnion n ωs =
      ⨆ r : {r : ℕ // r ∈ (Finset.Icc 1 n).filter Odd},
        gmLayerGraph n r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1
          (ωs r.1 (Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1).1) := by
  ext x y
  simp [SimpleGraph.iSup_adj]

/-- `gmOddUnion n ωs` is a spanning subgraph of `hypercubeGraph n`. -/
theorem gmOddUnion_le_hypercubeGraph (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    gmOddUnion n ωs ≤ SimpleGraph.hypercubeGraph n := by
  intro x y h
  obtain ⟨r, hr⟩ := gmOddUnion_adj.mp h
  exact (gmLayerGraph_adj.mp hr).1

private lemma gmVertSet_eq_of_odd {n r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ho₁ : Odd r₁) (ho₂ : Odd r₂) {ω₁ : Fin n → NonzeroF2Vec r₁}
    {ω₂ : Fin n → NonzeroF2Vec r₂} {x : Fin n → Bool}
    (hx₁ : x ∈ gmVertSet n r₁ hr₁ ω₁) (hx₂ : x ∈ gmVertSet n r₂ hr₂ ω₂) :
    r₁ = r₂ := by
  obtain ⟨k₁, rfl⟩ := ho₁
  obtain ⟨k₂, rfl⟩ := ho₂
  rcases mem_gmVertSet.mp hx₁ with h₁ | h₁ <;> rcases mem_gmVertSet.mp hx₂ with h₂ | h₂
  · have := (mem_gmLowerSet.mp h₁).1; have := (mem_gmLowerSet.mp h₂).1; omega
  · have := (mem_gmLowerSet.mp h₁).1; have := (mem_gmUpperSet.mp h₂).1; omega
  · have := (mem_gmUpperSet.mp h₁).1; have := (mem_gmLowerSet.mp h₂).1; omega
  · have := (mem_gmUpperSet.mp h₁).1; have := (mem_gmUpperSet.mp h₂).1; omega

/-- For any family of vector assignments `ωs`, the odd-layer union `gmOddUnion n ωs` contains no
$C_6^-$ configuration in $Q_n$. -/
theorem not_isCubeSixCycleMinus_gmOddUnion (n : ℕ)
    (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) (v : Fin 6 → Fin n → Bool) :
    ¬ IsCubeSixCycleMinus (gmOddUnion n ωs) v := by
  intro h
  obtain ⟨hinj, hpath, hadj50⟩ := isCubeSixCycleMinus_iff.mp h
  obtain ⟨r₀, hr₀⟩ := gmOddUnion_adj.mp (hpath 0).1
  let hr₀_le : 1 ≤ r₀.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp r₀.2).1).1
  let ho₀ : Odd r₀.1 := (Finset.mem_filter.mp r₀.2).2
  let G₀ := gmLayerGraph n r₀.1 hr₀_le (ωs r₀.1 hr₀_le)
  have hall_vert : ∀ m : Fin 6, v m ∈ gmVertSet n r₀.1 hr₀_le (ωs r₀.1 hr₀_le) := by
    intro m
    induction m using Fin.induction with
    | zero => exact (gmLayerGraph_adj.mp hr₀).2.1
    | succ k ih =>
      obtain ⟨rk, hrk⟩ := gmOddUnion_adj.mp (hpath k).1
      have heq : rk = r₀ := Subtype.ext <|
        gmVertSet_eq_of_odd
          (Finset.mem_Icc.mp (Finset.mem_filter.mp rk.2).1).1 hr₀_le
          (Finset.mem_filter.mp rk.2).2 ho₀ (gmLayerGraph_adj.mp hrk).2.1 ih
      subst heq
      exact (gmLayerGraph_adj.mp hrk).2.2
  have hall_adj : ∀ k : Fin 5, G₀.Adj (v k.castSucc) (v k.succ) := fun k ↦
    gmLayerGraph_adj.mpr ⟨(hpath k).2, hall_vert k.castSucc, hall_vert k.succ⟩
  have hadj_close : G₀.Adj (v 5) (v 0) :=
    gmLayerGraph_adj.mpr ⟨hadj50, hall_vert 5, hall_vert 0⟩
  -- Assemble a copy of `cycleGraph 6` in `G₀`.
  refine free_cycleGraph_six_gmLayerGraph n r₀.1 hr₀_le (ωs r₀.1 hr₀_le) ⟨⟨⟨v, ?_⟩, hinj⟩⟩
  intro a b hab
  have hstep : ∀ x y : Fin 6, y - x = 1 → G₀.Adj (v x) (v y) := by
    intro x y hxy
    have hy : y = 1 + x := eq_add_of_sub_eq hxy
    rw [add_comm] at hy
    subst hy
    fin_cases x
    · exact hall_adj 0
    · exact hall_adj 1
    · exact hall_adj 2
    · exact hall_adj 3
    · exact hall_adj 4
    · exact hadj_close
  rcases SimpleGraph.cycleGraph_adj.mp hab with hba | hab'
  · exact (hstep b a hba).symm
  · exact hstep a b hab'

/-- Edge count of `gmOddUnion n ωs` equals the sum of the edge counts across all odd `1 ≤ r ≤ n`. -/
theorem card_edgeFinset_gmOddUnion (n : ℕ) (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) :
    #(gmOddUnion n ωs).edgeFinset =
      ∑ r ∈ (Finset.Icc 1 n).filter Odd,
        if hr : 1 ≤ r then #(gmLayerGraph n r hr (ωs r hr)).edgeFinset else 0 := by
  rw [card_edgeFinset_eq_card_upward _ (gmOddUnion_le_hypercubeGraph n ωs)]
  have hterm : ∀ r ∈ (Finset.Icc 1 n).filter Odd,
      (if hr : 1 ≤ r then #(gmLayerGraph n r hr (ωs r hr)).edgeFinset else 0) =
        #((upwardPairs n).filter fun p ↦ ∃ hr : 1 ≤ r,
          (gmLayerGraph n r hr (ωs r hr)).Adj p.1 (Function.update p.1 p.2 true)) := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).1
    simp only [hr1, ↓reduceDIte]
    rw [card_edgeFinset_eq_card_upward _
      ((gmLayerGraph_le_hypercubeLayerGraph n r hr1 (ωs r hr1)).trans
        (hypercubeLayerGraph_le_hypercubeGraph n r))]
    congr 1
  rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, gmOddUnion_adj, Subtype.exists]
    refine ⟨fun ⟨hp, r, hr_mem, hadj⟩ ↦
      ⟨r, hr_mem, hp, (Finset.mem_Icc.mp hr_mem.1).1, hadj⟩,
      fun ⟨r, hr_mem, hp, _, hadj⟩ ↦ ⟨hp, r, hr_mem, hadj⟩⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, hle₁, hadj₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hle₂, hadj₂⟩ := Finset.mem_filter.mp hp₂
    exact gmVertSet_eq_of_odd hle₁ hle₂
      (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
      (gmLayerGraph_adj.mp hadj₁).2.1 (gmLayerGraph_adj.mp hadj₂).2.1

/-- For every `n : ℕ`, there exists an odd-layer family `ωs` whose union `gmOddUnion n ωs`
retains at least `4725 / 65536` of the edges of `SimpleGraph.hypercubeGraph n`. -/
theorem exists_gmOddUnion_card_edgeFinset_ge (n : ℕ) :
    ∃ ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r,
      (4725 / 65536 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) ≤
        (#(gmOddUnion n ωs).edgeFinset : ℝ) := by
  classical
  let ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r := fun r hr ↦
    if hrn : r ≤ n then (exists_gmLayerGraph_card_edgeFinset_ge hr hrn).choose
    else fun _ ↦ ⟨gmBaseVec r hr, gmBaseVec_ne_zero r hr⟩
  refine ⟨ωs, ?_⟩
  have hodd_real : (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) ≤
      2 * ∑ r ∈ (Finset.Icc 1 n).filter Odd, (#(hypercubeLayerGraph n r).edgeFinset : ℝ) := by
    exact_mod_cast card_edgeFinset_hypercubeGraph_le_two_mul_sum_odd n
  have hsum_le : ∑ r ∈ (Finset.Icc 1 n).filter Odd,
      (4725 / 32768 : ℝ) * (#(hypercubeLayerGraph n r).edgeFinset : ℝ) ≤
        ∑ r ∈ (Finset.Icc 1 n).filter Odd,
          ((if hr : 1 ≤ r then #(gmLayerGraph n r hr (ωs r hr)).edgeFinset else 0 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun r hr_mem ↦ ?_
    have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
    have hr1 : 1 ≤ r := hr_icc.1
    have hrn : r ≤ n := hr_icc.2
    simp only [hr1, ↓reduceDIte]
    have hωs : ωs r hr1 = (exists_gmLayerGraph_card_edgeFinset_ge hr1 hrn).choose := by
      simp only [ωs, hrn, ↓reduceDIte]
    rw [hωs]
    exact (exists_gmLayerGraph_card_edgeFinset_ge hr1 hrn).choose_spec
  have hunion : (#(gmOddUnion n ωs).edgeFinset : ℝ) =
      ∑ r ∈ (Finset.Icc 1 n).filter Odd,
        ((if hr : 1 ≤ r then #(gmLayerGraph n r hr (ωs r hr)).edgeFinset else 0 : ℕ) : ℝ) := by
    rw [card_edgeFinset_gmOddUnion, Nat.cast_sum]
  rw [hunion]
  rw [← Finset.mul_sum] at hsum_le
  linarith

end Papers.arxiv_2603_24515
