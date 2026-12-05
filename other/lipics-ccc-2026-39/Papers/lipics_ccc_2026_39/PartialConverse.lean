module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
public import Papers.lipics_ccc_2026_39.TreeOfORs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Partial Converse for `FIND1` (Proposition 21 and Lemma 7)

This module formalizes Section 3.4 (`Proposition 21`) and `Lemma 7` (`sec:faux-derand-intro`)
of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main results

- `prop_21_counterexample`: refutes the `2^(t + 1)` exponent in Proposition 21 without the
  output-querying assumption at `n = 4, t = 1, k = 1`.
- `prop_21_of_queries_output`: exact `2^(t + 1)` bound when every tree in the support queries its
  output on `0^n` (for even `n ≥ 4 t^2`).
- `prop_21_exists_adversary`, `prop_21`: unconditional sharp repair with exponent `2^(t + 2)` for
  all `n ≥ 4 (t + 1)^2`.
- `lemma_7`: every depth-`t` randomized algorithm for `FIND1_n` (`n ≥ 8 (t + 1)^2`) is refuted with
  probability at least `1/2` by a deterministic adversary making fewer than `2^(t + 1)` queries.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Private arithmetic and probability utilities -/

private lemma card_filter_add_not {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun a => ¬ p a).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (p a)⟩
  · exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hx0 := h0 x (Finset.mem_insert_self x t)
    have hx1 := h1 x (Finset.mem_insert_self x t)
    have hsum0 : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ t, a i) ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hprod0 : 0 ≤ a x * ∑ i ∈ t, a i := mul_nonneg hx0 hsum0
    linarith

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), PMF.tsum_coe, ENNReal.toReal_one]

private lemma pmf_toOuterMeasure_toReal_eq_tsum {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal =
      ∑' a, by classical exact if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1; ext a; by_cases ha : a ∈ s <;> simp [ha]
  · intro a; by_cases ha : a ∈ s
    · simpa [Set.indicator_of_mem ha] using p.apply_ne_top a
    · simp [Set.indicator_of_notMem ha]

private lemma sum_ite_uniformPMF_toReal' {α : Type*} [Fintype α] (p : α → Prop) :
    by classical exact
      (∑ a : α, if p a then ((Fintype.card α : ENNReal))⁻¹ else 0).toReal =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have h1 : (∑ a : α, if p a then ((Fintype.card α : ENNReal))⁻¹ else 0) =
      ((Finset.univ.filter p).card : ENNReal) / (Fintype.card α : ENNReal) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Part 3: Proposition 21 (Counterexample, Exact & Unconditional Repair) and Lemma 7 -/

private abbrev Pair4 : Type := { p : Fin 4 × Fin 4 // p.1 ≠ p.2 }

private def treeOfPair4 (p : Pair4) : DTree (Fin 4) Bool (Fin 4) :=
  DTree.node p.1.1 (fun b => DTree.leaf (if b then p.1.1 else p.1.2))

private lemma depth_treeOfPair4 (p : Pair4) : (treeOfPair4 p).depth ≤ 1 := by
  simp [treeOfPair4, DTree.depth_node]

private lemma card_pair4 : Fintype.card Pair4 = 12 := by decide

private lemma card_bad_pair4_le (x : BitString 4) (hx : 4 ≤ 2 * BitString.weight x) :
    (Finset.univ.filter fun p : Pair4 => x p.1.1 = false ∧ x p.1.2 = false).card ≤ 2 := by
  revert x hx; decide

/-- **Proposition 21 (counterexample without output-querying assumption)**: at `n = 4, t = 1,
k = 1`, the uniform distribution over depth-1 trees `T_{i,j}` (`i ≠ j`) achieves error at most
`1/6 < 1 - e^{-1/4}` against 0-query adversaries, refuting the `2^(t + 1)` exponent without
requiring `T[0^n] ∈ queriedSet(0^n)`. -/
theorem prop_21_counterexample :
    ∃ 𝒯 : RandDTree (Fin 4) Bool (Fin 4),
      𝒯.maxDepth ≤ 1 ∧
      IsFauxDet (findOneRel 4) (1 : ℝ) (1 - Real.exp (-(1 : ℝ) / 2 ^ (1 + 1))) 𝒯 := by
  classical
  have : Nonempty Pair4 := ⟨⟨(0, 1), by decide⟩⟩
  let 𝒯 : RandDTree (Fin 4) Bool (Fin 4) :=
    { dist := PMF.map treeOfPair4 (uniformPMF Pair4)
      bddDepth := by
        refine ⟨1, ?_⟩
        rintro _ ⟨T, hT, rfl⟩
        rw [PMF.support_map] at hT; obtain ⟨p, _, rfl⟩ := hT; exact depth_treeOfPair4 p }
  refine ⟨𝒯, ?_, ?_⟩
  · rw [RandDTree.maxDepth_le_iff]; intro T hT
    rw [PMF.support_map] at hT; obtain ⟨p, _, rfl⟩ := hT; exact depth_treeOfPair4 p
  · rw [isFauxDet_iff]; intro A _ hcost
    cases A with
    | node q k =>
      have hc := hcost (fun _ => 0)
      simp [DTree.cost_node] at hc
      linarith [Nat.cast_nonneg (α := ℝ) ((k 0).cost (fun _ => 0))]
    | leaf x =>
      have hprob : advSuccessProb (findOneRel 4) 𝒯 (.leaf x) =
          ((Finset.univ.filter fun p : Pair4 =>
            IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x).card : ℝ) /
          (Fintype.card Pair4 : ℝ) := by
        rw [advSuccessProb_eq]; dsimp only [𝒯]
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
        have hterm : ∀ p : Pair4,
            (treeOfPair4 ⁻¹' {T | IsAdversarialInput (findOneRel 4) T x}).indicator
              (⇑(uniformPMF Pair4)) p =
            if IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x then
              ((Fintype.card Pair4 : ENNReal))⁻¹ else 0 := fun p => by
          by_cases h : IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x
          · rw [Set.indicator_of_mem h, uniformPMF_apply, ite_eq_left_iff.mpr fun hc => (hc h).elim]
          · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hc => (h hc).elim]
        simp_rw [DTree.eval_leaf, hterm]; exact sum_ite_uniformPMF_toReal' _
      rw [hprob, card_pair4]
      have hexp : Real.exp (-(1 : ℝ) / 2 ^ (1 + 1)) ≤ 4 / 5 := by
        have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        rw [show -(1 : ℝ) / 2 ^ (1 + 1) = -(1 / 4 : ℝ) by norm_num, Real.exp_neg]
        calc (Real.exp (1 / 4))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          _ = 4 / 5 := by norm_num
      by_cases hx : x ∈ (findOneRel 4).dom
      · have hwt : 4 ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (by omega)).mp hx
        have hsub : (Finset.univ.filter fun p : Pair4 =>
            IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x) ⊆
            (Finset.univ.filter fun p : Pair4 => x p.1.1 = false ∧ x p.1.2 = false) := by
          intro p hp
          have hadv := (Finset.mem_filter.mp hp).2
          rw [isAdversarialInput_iff, findOneRel_iff] at hadv
          have hfalse : x ((treeOfPair4 p).eval x) = false := by
            cases h : x ((treeOfPair4 p).eval x)
            · rfl
            · exact (hadv.2 ⟨hwt, h⟩).elim
          simp only [treeOfPair4, DTree.eval_node, DTree.eval_leaf] at hfalse
          cases h1 : x p.1.1
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfalse
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hfalse⟩
          · simp [h1] at hfalse
        have hcard : ((Finset.univ.filter fun p : Pair4 =>
            IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x).card : ℝ) ≤ 2 := by
          exact_mod_cast (Finset.card_le_card hsub).trans (card_bad_pair4_le x hwt)
        linarith
      · have hempty : (Finset.univ.filter fun p : Pair4 =>
            IsAdversarialInput (findOneRel 4) (treeOfPair4 p) x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p _ hadv
          exact hx ((isAdversarialInput_iff).mp hadv).1
        rw [hempty, Finset.card_empty]; norm_num

/-! ### Shared combinatorial and averaging core for Proposition 21 and Lemma 7 -/

private abbrev WeightSlice (n m : ℕ) : Type := { x : BitString n // BitString.weight x = m }

private lemma card_weightSlice (n m : ℕ) : Fintype.card (WeightSlice n m) = n.choose m := by
  have e : WeightSlice n m ≃ Finset.powersetCard m (Finset.univ : Finset (Fin n)) :=
    { toFun := fun x => ⟨Finset.univ.filter fun i => x.1 i = true,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩
      invFun := fun S => ⟨fun i => decide (i ∈ S.1), by
        have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ S.1) = true) = S.1 := by
          ext i; simp
        rw [BitString.weight, hfilt]; exact (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun x => Subtype.ext (funext fun i => by cases hx : x.1 i <;> simp [hx])
      right_inv := fun S => Subtype.ext (by ext i; simp) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_weightSlice_vanish (n m : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter fun x : WeightSlice n m => ∀ i ∈ S, x.1 i = false).card =
      (n - S.card).choose m := by
  have hbij : (Finset.univ.filter fun x : WeightSlice n m => ∀ i ∈ S, x.1 i = false).card =
      (Finset.powersetCard m (Finset.univ \ S)).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x.1 i = true) ?_ ?_ ?_
    · intro x hx
      have hvan := (Finset.mem_filter.mp hx).2
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hiS => ?_⟩, x.2⟩
      have h1 := (Finset.mem_filter.mp hi).2; rw [hvan i hiS] at h1; cases h1
    · intro x₁ _ x₂ _ heq; apply Subtype.ext; funext i
      have hiff : x₁.1 i = true ↔ x₂.1 i = true := by simpa using Finset.ext_iff.mp heq i
      cases h1 : x₁.1 i <;> cases h2 : x₂.1 i <;> simp_all
    · intro A hA; obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
      let x : WeightSlice n m := ⟨fun i => decide (i ∈ A), by
        have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [BitString.weight, hfilt, hcard]⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS => ?_⟩, by ext i; simp [x]⟩
      have hnot : i ∉ A := fun hiA => (Finset.mem_sdiff.mp (hsub hiA)).2 hiS
      simp [x, hnot]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

private lemma succ_mul_choose_pred (b m : ℕ) :
    (b + 1) * b.choose m = (b + 1 - m) * (b + 1).choose m := by
  by_cases hmb : m ≤ b
  · have h1 := Nat.choose_mul_factorial_mul_factorial hmb
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hmb)
    have hfac : (b + 1 - m).factorial = (b + 1 - m) * (b - m).factorial := by
      rw [show b + 1 - m = (b - m) + 1 by omega, Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    calc (b + 1) * b.choose m * (m.factorial * (b - m).factorial)
        = (b + 1) * (b.choose m * m.factorial * (b - m).factorial) := by ring
      _ = (b + 1) * b.factorial := by rw [h1]
      _ = (b + 1).factorial := (Nat.factorial_succ b).symm
      _ = (b + 1).choose m * m.factorial * (b + 1 - m).factorial := h2.symm
      _ = (b + 1 - m) * (b + 1).choose m * (m.factorial * (b - m).factorial) := by rw [hfac]; ring
  · by_cases heq : m = b + 1
    · subst heq; simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : b < m),
        Nat.choose_eq_zero_of_lt (by omega : b + 1 < m)]

private lemma choose_sub_ratio_eq_prod {n m s : ℕ} (hms : m + s ≤ n) :
    ((n - s).choose m : ℝ) / (n.choose m : ℝ) =
      ∏ j : Fin s, (((n - m - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) := by
  induction s with
  | zero =>
    have hpos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simp [div_self (ne_of_gt hpos)]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega)]
    have hne1 : (n.choose m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hne3 : ((n - r : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
    have hstep : ((n - r : ℕ) : ℝ) * ((n - (r + 1)).choose m : ℝ) =
        ((n - m - r : ℕ) : ℝ) * ((n - r).choose m : ℝ) := by
      have hnat := succ_mul_choose_pred (n - (r + 1)) m
      rw [show n - (r + 1) + 1 = n - r by omega, show n - r - m = n - m - r by omega] at hnat
      exact_mod_cast hnat
    field_simp [hne1, hne3]; linarith [hstep]

private def advOfList {n : ℕ} : BitString n → List (BitString n) →
    DTree (BitString n) (Fin n) (BitString n)
  | x, [] => DTree.leaf x
  | x, y :: rest =>
      DTree.node x (fun i => if x i = true then advOfList y rest else DTree.leaf x)

private lemma cost_advOfList_le {n : ℕ} (x : BitString n) (xs : List (BitString n))
    (f : BitString n → Fin n) : (advOfList x xs).cost f ≤ xs.length := by
  induction xs generalizing x with
  | nil => simp [advOfList]
  | cons y rest ih =>
    simp only [advOfList, DTree.cost_node, List.length_cons]
    split_ifs
    · have := ih y; omega
    · simp

private lemma queriesInDom_advOfList {n : ℕ} (x : BitString n) (xs : List (BitString n))
    (hx : x ∈ (findOneRel n).dom) (hxs : ∀ z ∈ xs, z ∈ (findOneRel n).dom) :
    AdversaryQueriesInDom (findOneRel n) (advOfList x xs) := by
  induction xs generalizing x with
  | nil => exact .leaf x
  | cons y rest ih =>
    refine .node x hx _ (fun i => ?_)
    split_ifs
    · exact ih y (hxs y (List.mem_cons_self ..)) fun z hz => hxs z (List.mem_cons_of_mem y hz)
    · exact .leaf x

private lemma isAdversarialInput_advOfList {n : ℕ} (hn : 0 < n)
    (T : DTree (Fin n) Bool (Fin n)) (x : BitString n) (xs : List (BitString n))
    (hx : x ∈ (findOneRel n).dom) (hxs : ∀ z ∈ xs, z ∈ (findOneRel n).dom)
    (hex : IsAdversarialInput (findOneRel n) T x ∨
      ∃ z ∈ xs, IsAdversarialInput (findOneRel n) T z) :
    IsAdversarialInput (findOneRel n) T ((advOfList x xs).eval T.eval) := by
  induction xs generalizing x with
  | nil =>
    rcases hex with h | ⟨_, h, _⟩
    · simpa [advOfList] using h
    · cases h
  | cons y rest ih =>
    simp only [advOfList, DTree.eval_node]
    by_cases hxi : x (T.eval x) = true
    · simp only [hxi, ↓reduceIte]
      have hnotx : ¬ IsAdversarialInput (findOneRel n) T x := by
        rw [isAdversarialInput_iff, not_and_or, not_not]
        exact Or.inr ⟨(mem_dom_findOneRel_iff hn).mp hx, hxi⟩
      rcases hex with h | ⟨z, hz, hza⟩
      · exact (hnotx h).elim
      · refine ih y (hxs y (List.mem_cons_self ..))
          (fun w hw => hxs w (List.mem_cons_of_mem y hw)) ?_
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact Or.inl hza
        · exact Or.inr ⟨z, hmem, hza⟩
    · simp only [hxi, Bool.false_eq_true, ↓reduceIte, DTree.eval_leaf, isAdversarialInput_iff]
      exact ⟨hx, fun h => hxi h.2⟩

private lemma exists_adversary_of_pointwise_failProb {n m k : ℕ} (hn : 0 < n)
    (hm_lo : n ≤ 2 * m) (hm_hi : m ≤ n) (hk : 1 ≤ k)
    (𝒯 : RandDTree (Fin n) Bool (Fin n)) {p₀ : ℝ} (_hp₀_nonneg : 0 ≤ p₀) (_hp₀_le : p₀ ≤ 1)
    (hfail : ∀ T ∈ 𝒯.dist.support,
      by classical exact
        p₀ ≤ ((Finset.univ.filter fun x : WeightSlice n m =>
          IsAdversarialInput (findOneRel n) T x.1).card : ℝ) /
          (Fintype.card (WeightSlice n m) : ℝ)) :
    ∃ A : DTree (BitString n) (Fin n) (BitString n),
      AdversaryQueriesInDom (findOneRel n) A ∧
      (∀ f : BitString n → Fin n, A.cost f ≤ k - 1) ∧
      1 - (1 - p₀) ^ k ≤ advSuccessProb (findOneRel n) 𝒯 A := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let Ω := Fin (k' + 1) → WeightSlice n m
  have : Nonempty (WeightSlice n m) :=
    Fintype.card_pos_iff.mp (by rw [card_weightSlice]; exact Nat.choose_pos hm_hi)
  have : Nonempty Ω := inferInstance
  let advOf : Ω → DTree (BitString n) (Fin n) (BitString n) := fun X =>
    advOfList (X 0).1 (List.ofFn fun i : Fin k' => (X i.succ).1)
  have hmem_dom : ∀ x : WeightSlice n m, x.1 ∈ (findOneRel n).dom := fun x =>
    (mem_dom_findOneRel_iff hn).mpr (by rw [x.2]; exact hm_lo)
  have hdom : ∀ X : Ω, AdversaryQueriesInDom (findOneRel n) (advOf X) := fun X =>
    queriesInDom_advOfList (X 0).1 _ (hmem_dom (X 0)) fun z hz => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hmem_dom (X i.succ)
  have hcost : ∀ (X : Ω) (f : BitString n → Fin n), (advOf X).cost f ≤ k' := fun X f => by
    simpa [advOf] using cost_advOfList_le (X 0).1 (List.ofFn fun i : Fin k' => (X i.succ).1) f
  have hsucc_of_exists : ∀ (T : DTree (Fin n) Bool (Fin n)) (X : Ω),
      (∃ r : Fin (k' + 1), IsAdversarialInput (findOneRel n) T (X r).1) →
      IsAdversarialInput (findOneRel n) T ((advOf X).eval T.eval) := by
    intro T X ⟨r, hr⟩
    refine isAdversarialInput_advOfList hn T (X 0).1 _ (hmem_dom (X 0))
      (fun z hz => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hmem_dom (X i.succ)) ?_
    rcases r with ⟨_ | i, hi⟩
    · exact Or.inl hr
    · exact Or.inr ⟨(X ⟨i + 1, hi⟩).1, List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩, hr⟩
  have hsum_ge : (1 - (1 - p₀) ^ (k' + 1)) * (Fintype.card Ω : ℝ) ≤
      ∑ X : Ω, advSuccessProb (findOneRel n) 𝒯 (advOf X) := by
    have hrewrite : ∀ X : Ω, advSuccessProb (findOneRel n) 𝒯 (advOf X) =
        ∑' T : DTree (Fin n) Bool (Fin n),
          if IsAdversarialInput (findOneRel n) T ((advOf X).eval T.eval)
          then (𝒯.dist T).toReal else 0 := fun X => by
      rw [advSuccessProb_eq, pmf_toOuterMeasure_toReal_eq_tsum]; rfl
    simp_rw [hrewrite]
    have hsumm : ∀ X : Ω, Summable (fun T : DTree (Fin n) Bool (Fin n) =>
        if IsAdversarialInput (findOneRel n) T ((advOf X).eval T.eval)
        then (𝒯.dist T).toReal else 0) := fun X =>
      (summable_pmf_toReal 𝒯.dist).of_nonneg_of_le
        (fun T => by split_ifs <;> positivity)
        (fun T => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    rw [← Summable.tsum_finsetSum (fun X _ => hsumm X)]
    have hpt : ∀ T : DTree (Fin n) Bool (Fin n),
        (𝒯.dist T).toReal * ((1 - (1 - p₀) ^ (k' + 1)) * (Fintype.card Ω : ℝ)) ≤
        ∑ X : Ω, if IsAdversarialInput (findOneRel n) T ((advOf X).eval T.eval)
          then (𝒯.dist T).toReal else 0 := by
      intro T
      by_cases hT : T ∈ 𝒯.dist.support
      · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_comm _ (𝒯.dist T).toReal]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        let goodX := Finset.univ.filter fun x : WeightSlice n m =>
          ¬ IsAdversarialInput (findOneRel n) T x.1
        let badX := Finset.univ.filter fun x : WeightSlice n m =>
          IsAdversarialInput (findOneRel n) T x.1
        let failΩ := Finset.univ.filter fun X : Ω =>
          ∃ r : Fin (k' + 1), IsAdversarialInput (findOneRel n) T (X r).1
        let goodΩ := Finset.univ.filter fun X : Ω =>
          ∀ r : Fin (k' + 1), ¬ IsAdversarialInput (findOneRel n) T (X r).1
        have hsub : failΩ ⊆ Finset.univ.filter fun X : Ω =>
            IsAdversarialInput (findOneRel n) T ((advOf X).eval T.eval) := fun X hX =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hsucc_of_exists T X (Finset.mem_filter.mp hX).2⟩
        have hgoodΩ_eq : goodΩ = Fintype.piFinset (fun _ : Fin (k' + 1) => goodX) := by
          ext X
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          simp [goodX]
        have hgoodΩ_card : goodΩ.card = goodX.card ^ (k' + 1) := by
          rw [hgoodΩ_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        have hpartΩ : failΩ.card + goodΩ.card = Fintype.card Ω := by
          have h1 := card_filter_add_not
            (fun X : Ω => ∃ r : Fin (k' + 1), IsAdversarialInput (findOneRel n) T (X r).1)
          have h2 : (Finset.univ.filter fun X : Ω =>
              ¬ ∃ r : Fin (k' + 1), IsAdversarialInput (findOneRel n) T (X r).1) = goodΩ := by
            ext X; simp [goodΩ]
          rw [h2] at h1; exact h1
        have hpartX : badX.card + goodX.card = Fintype.card (WeightSlice n m) :=
          card_filter_add_not (fun x : WeightSlice n m => IsAdversarialInput (findOneRel n) T x.1)
        have hW_pos : (0 : ℝ) < (Fintype.card (WeightSlice n m) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hgoodX_le : (goodX.card : ℝ) ≤ (1 - p₀) * (Fintype.card (WeightSlice n m) : ℝ) := by
          have h1 : p₀ * (Fintype.card (WeightSlice n m) : ℝ) ≤ (badX.card : ℝ) :=
            (le_div_iff₀ hW_pos).mp (hfail T hT)
          have h2 : (badX.card : ℝ) + (goodX.card : ℝ) = (Fintype.card (WeightSlice n m) : ℝ) := by
            exact_mod_cast hpartX
          linarith
        have hΩ_card : (Fintype.card Ω : ℝ) = (Fintype.card (WeightSlice n m) : ℝ) ^ (k' + 1) := by
          have : Fintype.card Ω = Fintype.card (WeightSlice n m) ^ (k' + 1) := by
            simp [Ω, Fintype.card_fin]
          exact_mod_cast this
        have hgoodΩ_le : (goodΩ.card : ℝ) ≤ (1 - p₀) ^ (k' + 1) * (Fintype.card Ω : ℝ) := by
          rw [hgoodΩ_card, Nat.cast_pow, hΩ_card, ← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hgoodX_le (k' + 1)
        have hfailΩ_ge : (1 - (1 - p₀) ^ (k' + 1)) * (Fintype.card Ω : ℝ) ≤ (failΩ.card : ℝ) := by
          have h1 : (failΩ.card : ℝ) + (goodΩ.card : ℝ) = (Fintype.card Ω : ℝ) := by
            exact_mod_cast hpartΩ
          linarith
        exact le_trans hfailΩ_ge (by exact_mod_cast Finset.card_le_card hsub)
      · rw [PMF.mem_support_iff, not_not] at hT; simp [hT]
    have hlhs : (1 - (1 - p₀) ^ (k' + 1)) * (Fintype.card Ω : ℝ) =
        ∑' T : DTree (Fin n) Bool (Fin n),
          (𝒯.dist T).toReal * ((1 - (1 - p₀) ^ (k' + 1)) * (Fintype.card Ω : ℝ)) := by
      rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
    rw [hlhs]
    exact Summable.tsum_le_tsum hpt ((summable_pmf_toReal 𝒯.dist).mul_right _)
      (summable_sum fun X _ => hsumm X)
  have hex : ∃ X : Ω, 1 - (1 - p₀) ^ (k' + 1) ≤ advSuccessProb (findOneRel n) 𝒯 (advOf X) := by
    by_contra hnot; push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun X _ => hnot X
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hlt
    linarith
  obtain ⟨X, hX⟩ := hex
  exact ⟨advOf X, hdom X, fun f => by simpa using hcost X f, hX⟩

private lemma failFrac_ge_of_vanish_set {n m : ℕ} (hn : 0 < n) (hm_lo : n ≤ 2 * m)
    (T : DTree (Fin n) Bool (Fin n)) (S : Finset (Fin n))
    (hQ : T.queriedSet (fun _ => false) ⊆ S) (hO : T.eval (fun _ => false) ∈ S) :
    ((n - S.card).choose m : ℝ) / (n.choose m : ℝ) ≤
      by classical exact
        ((Finset.univ.filter fun x : WeightSlice n m =>
          IsAdversarialInput (findOneRel n) T x.1).card : ℝ) /
        (Fintype.card (WeightSlice n m) : ℝ) := by
  classical
  rw [card_weightSlice, ← card_weightSlice_vanish n m S]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun x : WeightSlice n m => ∀ i ∈ S, x.1 i = false) ⊆
      (Finset.univ.filter fun x : WeightSlice n m => IsAdversarialInput (findOneRel n) T x.1) := by
    intro x hx
    have hvan := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdversarialInput_iff.mpr ⟨?_, ?_⟩⟩
    · exact (mem_dom_findOneRel_iff hn).mpr (by rw [x.2]; exact hm_lo)
    · have heval : T.eval x.1 = T.eval (fun _ => false) :=
        T.eval_eq_of_eqOn_queriedSet fun i hi => hvan i (hQ hi)
      rw [heval, findOneRel_iff]
      rintro ⟨_, ht⟩; rw [hvan _ hO] at ht; cases ht
  exact_mod_cast Finset.card_le_card hsub

private lemma sum_fin_val_eq (s : ℕ) : (∑ j : Fin s, (j.1 : ℝ)) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
  induction s with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; push_cast; ring

private lemma sum_fin_val_add_one_le {s u : ℕ} (hsu : s ≤ u) (hu : 1 ≤ u) :
    (∑ j : Fin s, ((j.1 : ℝ) + 1)) ≤ (u : ℝ) ^ 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sum_fin_val_eq]
  have hsR : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  nlinarith

private lemma choose_ratio_even_lower {n t s : ℕ} (heven : Even n) (ht : 4 * t ^ 2 ≤ n)
    (hs : s ≤ t) :
    (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ t ≤ ((n - s).choose (n / 2) : ℝ) / (n.choose (n / 2) : ℝ) := by
  obtain ⟨r, rfl⟩ := heven
  rw [show (r + r) / 2 = r by omega]
  by_cases hs0 : s = 0
  · subst hs0
    have hpos : (0 : ℝ) < ((r + r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Nat.sub_zero, div_self (ne_of_gt hpos)]
    have hhalf : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  · have ht1 : 1 ≤ t := by omega
    have hms : r + s ≤ r + r := by nlinarith
    rw [choose_sub_ratio_eq_prod hms]
    have hfac : ∀ j : Fin s,
        (((r + r - r - j.1 : ℕ) : ℝ) / ((r + r - j.1 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (1 - (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ)) := fun j => by
      have hjr : j.1 ≤ r := by have := j.2; omega
      have hpos : (0 : ℝ) < ((r + r - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc1 : ((r + r - r - j.1 : ℕ) : ℝ) = (r : ℝ) - (j.1 : ℝ) := by
        rw [show r + r - r - j.1 = r - j.1 by omega, Nat.cast_sub hjr]
      have hc2 : ((r + r - j.1 : ℕ) : ℝ) = 2 * (r : ℝ) - (j.1 : ℝ) := by
        rw [Nat.cast_sub (by omega : j.1 ≤ r + r)]; push_cast; ring
      rw [hc1]; field_simp [ne_of_gt hpos]; rw [hc2]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdenom : ∀ j : Fin s, 3 * (t : ℝ) ^ 2 ≤ ((r + r - j.1 : ℕ) : ℝ) := fun j => by
      have h1 : 3 * t ^ 2 + j.1 ≤ r + r := by have := j.2; nlinarith
      exact_mod_cast (by omega : 3 * t ^ 2 ≤ r + r - j.1)
    have hprod_ge : 1 - ∑ j : Fin s, (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ) ≤
        ∏ j : Fin s, (1 - (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ)) := by
      refine one_sub_sum_le_prod_one_sub Finset.univ _ (fun j _ => by positivity) (fun j _ => ?_)
      have hpos : (0 : ℝ) < ((r + r - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
      rw [div_le_one hpos]
      have h1 : j.1 + j.1 ≤ r + r := by have := j.2; nlinarith
      exact_mod_cast (by omega : j.1 ≤ r + r - j.1)
    have hsum_le : ∑ j : Fin s, (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ) ≤ 1 / 6 := by
      have ht2_pos : (0 : ℝ) < 3 * (t : ℝ) ^ 2 := by positivity
      have hs_sq : (∑ j : Fin s, (j.1 : ℝ)) ≤ (t : ℝ) ^ 2 / 2 := by
        rw [sum_fin_val_eq]
        have hsR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs
        nlinarith
      calc ∑ j : Fin s, (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ)
          ≤ ∑ j : Fin s, (j.1 : ℝ) / (3 * (t : ℝ) ^ 2) :=
            Finset.sum_le_sum fun j _ =>
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht2_pos (hdenom j)
        _ = (∑ j : Fin s, (j.1 : ℝ)) / (3 * (t : ℝ) ^ 2) := (Finset.sum_div _ _ _).symm
        _ ≤ ((t : ℝ) ^ 2 / 2) / (3 * (t : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hs_sq (le_of_lt ht2_pos)
        _ = 1 / 6 := by field_simp; norm_num
    have hpow_ge : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ s :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hs
    calc (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ t
        ≤ (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ s := by gcongr
      _ = (1 / 2 : ℝ) ^ s * (5 / 6 : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) ^ s * (∏ j : Fin s, (1 - (j.1 : ℝ) / ((r + r - j.1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma choose_ratio_general_lower {n u s c : ℕ} (hu : 1 ≤ u) (hc : 2 ≤ c)
    (hn : c * u ^ 2 ≤ n) (hs : s ≤ u) :
    (1 - 1 / ((c - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ u ≤
      ((n - s).choose ((n + 1) / 2) : ℝ) / (n.choose ((n + 1) / 2) : ℝ) := by
  let m := (n + 1) / 2
  have h2u : 2 * u ≤ n := by nlinarith
  have hms : m + s ≤ n := by omega
  rw [choose_sub_ratio_eq_prod hms]
  have hfac_ge : ∀ j : Fin s,
      (1 / 2 : ℝ) * (1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ)) ≤
      (((n - m - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) := fun j => by
    have hpos : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
    have hcast : ((n - j.1 : ℕ) : ℝ) - ((j.1 : ℝ) + 1) ≤ 2 * ((n - m - j.1 : ℕ) : ℝ) := by
      have hj1 : j.1 ≤ n := by have := j.2; omega
      have h2mR : 2 * (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * m ≤ n + 1)
      rw [Nat.cast_sub hj1, Nat.cast_sub (by have := j.2; omega : j.1 ≤ n - m),
        Nat.cast_sub (by omega : m ≤ n)]
      linarith
    rw [show (1 / 2 : ℝ) * (1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ)) =
      (((n - j.1 : ℕ) : ℝ) - ((j.1 : ℝ) + 1)) / (2 * ((n - j.1 : ℕ) : ℝ)) by
        field_simp [ne_of_gt hpos]]
    rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith
  have hdenom : ∀ j : Fin s, ((c - 1 : ℕ) : ℝ) * (u : ℝ) ^ 2 ≤ ((n - j.1 : ℕ) : ℝ) := fun j => by
    have h1 : (c - 1) * u ^ 2 + j.1 ≤ n := by
      have h2 : c * u ^ 2 = (c - 1) * u ^ 2 + u ^ 2 := by
        have hc1 : c = (c - 1) + 1 := by omega
        conv_lhs => rw [hc1]; ring_nf
      have hj : j.1 ≤ u ^ 2 := by have := j.2; nlinarith
      omega
    exact_mod_cast (by omega : (c - 1) * u ^ 2 ≤ n - j.1)
  have hnonneg : ∀ j : Fin s, 0 ≤ 1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ) := fun j => by
    have hpos : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := j.2; omega)
    have h1 : j.1 + 1 + j.1 ≤ n := by have := j.2; nlinarith
    have hle : ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hpos]; exact_mod_cast (by omega : j.1 + 1 ≤ n - j.1)
    linarith
  have hprod_ge1 : (∏ j : Fin s, (1 / 2 : ℝ) * (1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ))) ≤
      ∏ j : Fin s, (((n - m - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) := by
    have hle_sub : ∀ t : Finset (Fin s),
        (∏ j ∈ t, (1 / 2 : ℝ) * (1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ))) ≤
        ∏ j ∈ t, (((n - m - j.1 : ℕ) : ℝ) / ((n - j.1 : ℕ) : ℝ)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac_ge a) ih
          (Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (hnonneg j)) (by positivity)
    exact hle_sub Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_ge1
  have hprod_ge2 := one_sub_sum_le_prod_one_sub (Finset.univ : Finset (Fin s))
    (fun j => ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ)) (fun j _ => by positivity)
    (fun j _ => by linarith [hnonneg j])
  have hc1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu2_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) * (u : ℝ) ^ 2 := by positivity
  have hsum_le : ∑ j : Fin s, ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ) ≤ 1 / ((c - 1 : ℕ) : ℝ) := by
    calc ∑ j : Fin s, ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ)
        ≤ ∑ j : Fin s, ((j.1 : ℝ) + 1) / (((c - 1 : ℕ) : ℝ) * (u : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ =>
            div_le_div_of_nonneg_left (by positivity) hu2_pos (hdenom j)
      _ = (∑ j : Fin s, ((j.1 : ℝ) + 1)) / (((c - 1 : ℕ) : ℝ) * (u : ℝ) ^ 2) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (u : ℝ) ^ 2 / (((c - 1 : ℕ) : ℝ) * (u : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (sum_fin_val_add_one_le hs hu) (le_of_lt hu2_pos)
      _ = 1 / ((c - 1 : ℕ) : ℝ) := by
          have hu_ne : (u : ℝ) ^ 2 ≠ 0 := by positivity
          have hc1_ne : ((c - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hc1_pos
          field_simp [hu_ne, hc1_ne]
  have h1c_nonneg : 0 ≤ 1 - 1 / ((c - 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hc1_pos]; exact_mod_cast (by omega : 1 ≤ c - 1)
  have hpow_ge : (1 / 2 : ℝ) ^ u ≤ (1 / 2 : ℝ) ^ s :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hs
  calc (1 - 1 / ((c - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ u
      ≤ (1 - 1 / ((c - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left hpow_ge h1c_nonneg
    _ = (1 / 2 : ℝ) ^ s * (1 - 1 / ((c - 1 : ℕ) : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ s * (∏ j : Fin s, (1 - ((j.1 : ℝ) + 1) / ((n - j.1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := hprod_ge1

/-- **Proposition 21 (exact `2^(t + 1)` bound under output-querying)**: if `𝒯` has depth at most
`t`, every tree in its support queries its output on `0^n`, `n > 0` is even with `4 t^2 ≤ n`, and
`k ≥ 1`, then `𝒯` is not `(k, 1 - exp(-k / 2^(t + 1)))`-faux-deterministic for `FIND1_n`. -/
theorem prop_21_of_queries_output {n t k : ℕ} (𝒯 : RandDTree (Fin n) Bool (Fin n))
    (hdepth : 𝒯.maxDepth ≤ t)
    (hquery : ∀ T ∈ 𝒯.dist.support, T.eval (fun _ => false) ∈ T.queriedSet (fun _ => false))
    (heven : Even n) (hn : 0 < n) (ht : 4 * t ^ 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsFauxDet (findOneRel n) (k : ℝ) (1 - Real.exp (-(k : ℝ) / 2 ^ (t + 1))) 𝒯 := by
  let p₀ : ℝ := (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ t
  let p₁ : ℝ := 1 / (2 : ℝ) ^ (t + 1)
  have hp₀_le : p₀ ≤ 1 := by
    have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    dsimp only [p₀]; linarith
  have hm_lo : n ≤ 2 * (n / 2) := by obtain ⟨r, rfl⟩ := heven; omega
  obtain ⟨A, hdom, hcost, hsucc⟩ := exists_adversary_of_pointwise_failProb hn hm_lo
    (Nat.div_le_self n 2) hk 𝒯 (by positivity) hp₀_le fun T hT => by
      have hTd : T.depth ≤ t := (RandDTree.maxDepth_le_iff _).mp hdepth T hT
      have hcard : (T.queriedSet (fun _ => false)).card ≤ t :=
        le_trans (DTree.card_queriedSet_le_depth T _) hTd
      exact le_trans (choose_ratio_even_lower heven ht hcard)
        (failFrac_ge_of_vanish_set hn hm_lo T _ Finset.Subset.rfl (hquery T hT))
  intro hfaux
  have hle := isFauxDet_iff.mp hfaux A hdom fun f => by
    exact_mod_cast lt_of_le_of_lt (hcost f) (by omega : k - 1 < k)
  have hp_lt : p₁ < p₀ := by
    dsimp only [p₀, p₁]; rw [pow_succ, one_div, one_div, inv_pow, mul_inv]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ t)⁻¹ := by positivity
    linarith
  have h1_lt : 1 - p₀ < Real.exp (-p₁) := by linarith [Real.add_one_le_exp (-p₁)]
  have hpow_lt : (1 - p₀) ^ k < Real.exp (-(k : ℝ) / 2 ^ (t + 1)) := by
    have h1 := pow_lt_pow_left₀ h1_lt (by linarith) (by omega : k ≠ 0)
    rw [← Real.exp_nat_mul] at h1
    rwa [show (k : ℝ) * -p₁ = -(k : ℝ) / 2 ^ (t + 1) by dsimp only [p₁]; ring] at h1
  linarith

/-- **Proposition 21 (explicit adversary for unconditional repair)**: for any distribution `𝒯` of
depth at most `t` with `4 (t + 1)^2 ≤ n` and `k ≥ 1`, there exists a `(k - 1)`-query deterministic
adversary succeeding with probability strictly exceeding `1 - exp(-k / 2^(t + 2))`. -/
theorem prop_21_exists_adversary {n t k : ℕ} (𝒯 : RandDTree (Fin n) Bool (Fin n))
    (hdepth : 𝒯.maxDepth ≤ t) (hn : 0 < n) (ht : 4 * (t + 1) ^ 2 ≤ n) (hk : 1 ≤ k) :
    ∃ A : DTree (BitString n) (Fin n) (BitString n),
      AdversaryQueriesInDom (findOneRel n) A ∧
      (∀ f : BitString n → Fin n, A.cost f ≤ k - 1) ∧
      1 - Real.exp (-(k : ℝ) / 2 ^ (t + 2)) < advSuccessProb (findOneRel n) 𝒯 A := by
  let p₀ : ℝ := (1 - 1 / ((4 - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (t + 1)
  let p₁ : ℝ := 1 / (2 : ℝ) ^ (t + 2)
  have hp₀_eq : p₀ = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by dsimp only [p₀]; norm_num
  have hp₀_le : p₀ ≤ 1 := by
    rw [hp₀_eq]
    have hhalf : (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  obtain ⟨A, hdom, hcost, hsucc⟩ :=
    exists_adversary_of_pointwise_failProb hn (by omega : n ≤ 2 * ((n + 1) / 2))
      (by omega : (n + 1) / 2 ≤ n) hk 𝒯 (by rw [hp₀_eq]; positivity) hp₀_le fun T hT => by
        have hTd : T.depth ≤ t := (RandDTree.maxDepth_le_iff _).mp hdepth T hT
        let S := insert (T.eval (fun _ => false)) (T.queriedSet (fun _ => false))
        have hcard : S.card ≤ t + 1 :=
          (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((DTree.card_queriedSet_le_depth T _).trans hTd) 1)
        exact le_trans (choose_ratio_general_lower (by omega) (by omega) ht hcard)
          (failFrac_ge_of_vanish_set hn (by omega) T S (Finset.subset_insert _ _)
            (Finset.mem_insert_self _ _))
  refine ⟨A, hdom, hcost, ?_⟩
  have hp_lt : p₁ < p₀ := by
    rw [hp₀_eq]; dsimp only [p₁]
    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, one_div, one_div, inv_pow, mul_inv]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (t + 1))⁻¹ := by positivity
    linarith
  have h1_lt : 1 - p₀ < Real.exp (-p₁) := by linarith [Real.add_one_le_exp (-p₁)]
  have hpow_lt : (1 - p₀) ^ k < Real.exp (-(k : ℝ) / 2 ^ (t + 2)) := by
    have h1 := pow_lt_pow_left₀ h1_lt (by linarith) (by omega : k ≠ 0)
    rw [← Real.exp_nat_mul] at h1
    rwa [show (k : ℝ) * -p₁ = -(k : ℝ) / 2 ^ (t + 2) by dsimp only [p₁]; ring] at h1
  linarith

/-- **Proposition 21 (unconditional sharp repair)**: for any distribution `𝒯` of depth at most `t`
with `4 (t + 1)^2 ≤ n` and `k ≥ 1`, `𝒯` is not `(k, 1 - exp(-k / 2^(t + 2)))`-faux-deterministic
for `FIND1_n`. -/
theorem prop_21 {n t k : ℕ} (𝒯 : RandDTree (Fin n) Bool (Fin n))
    (hdepth : 𝒯.maxDepth ≤ t) (hn : 0 < n) (ht : 4 * (t + 1) ^ 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsFauxDet (findOneRel n) (k : ℝ) (1 - Real.exp (-(k : ℝ) / 2 ^ (t + 2))) 𝒯 := by
  obtain ⟨A, hdom, hcost, hgt⟩ := prop_21_exists_adversary 𝒯 hdepth hn ht hk
  intro hfaux
  have hle := isFauxDet_iff.mp hfaux A hdom fun f => by
    exact_mod_cast lt_of_le_of_lt (hcost f) (by omega : k - 1 < k)
  linarith

/-- **Lemma 7 (partial converse for `FIND1_n`)**: for any depth-`t` randomized decision tree `𝒯`
with `8 (t + 1)^2 ≤ n`, there exists a deterministic adversary making fewer than `2^(t + 1)`
queries in `dom(FIND1_n)` that finds an adversarial input with probability at least `1/2`. -/
theorem lemma_7 {n t : ℕ} (𝒯 : RandDTree (Fin n) Bool (Fin n))
    (hdepth : 𝒯.maxDepth ≤ t) (hn : 0 < n) (ht : 8 * (t + 1) ^ 2 ≤ n) :
    ∃ A : DTree (BitString n) (Fin n) (BitString n),
      AdversaryQueriesInDom (findOneRel n) A ∧
      (∀ f : BitString n → Fin n, A.cost f < 2 ^ (t + 1)) ∧
      (1 / 2 : ℝ) ≤ advSuccessProb (findOneRel n) 𝒯 A := by
  let k : ℕ := 2 ^ (t + 1)
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  let p₀ : ℝ := (1 - 1 / ((8 - 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (t + 1)
  have hp₀_eq : p₀ = (6 / 7 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by dsimp only [p₀]; norm_num
  have hp₀_le : p₀ ≤ 1 := by
    rw [hp₀_eq]
    have hhalf : (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  obtain ⟨A, hdom, hcost, hsucc⟩ :=
    exists_adversary_of_pointwise_failProb hn (by omega : n ≤ 2 * ((n + 1) / 2))
      (by omega : (n + 1) / 2 ≤ n) hk 𝒯 (by rw [hp₀_eq]; positivity) hp₀_le fun T hT => by
        have hTd : T.depth ≤ t := (RandDTree.maxDepth_le_iff _).mp hdepth T hT
        let S := insert (T.eval (fun _ => false)) (T.queriedSet (fun _ => false))
        have hcard : S.card ≤ t + 1 :=
          (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((DTree.card_queriedSet_le_depth T _).trans hTd) 1)
        exact le_trans (choose_ratio_general_lower (by omega) (by omega) ht hcard)
          (failFrac_ge_of_vanish_set hn (by omega) T S (Finset.subset_insert _ _)
            (Finset.mem_insert_self _ _))
  refine ⟨A, hdom, fun f => lt_of_le_of_lt (hcost f) (by omega), ?_⟩
  have h1_le : 1 - p₀ ≤ Real.exp (-p₀) := by linarith [Real.add_one_le_exp (-p₀)]
  have hpow_le : (1 - p₀) ^ k ≤ Real.exp (-(6 / 7 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by linarith) h1_le k
    rw [← Real.exp_nat_mul] at h1
    have h2 : (2 : ℝ) ^ (t + 1) * (1 / 2 : ℝ) ^ (t + 1) = 1 := by rw [← mul_pow]; norm_num
    have heq : (k : ℝ) * -p₀ = -(6 / 7 : ℝ) := by
      rw [hp₀_eq]; dsimp only [k]; push_cast
      calc (2 : ℝ) ^ (t + 1) * -((6 / 7 : ℝ) * (1 / 2 : ℝ) ^ (t + 1))
          = -(6 / 7 : ℝ) * ((2 : ℝ) ^ (t + 1) * (1 / 2 : ℝ) ^ (t + 1)) := by ring
        _ = -(6 / 7 : ℝ) := by rw [h2, mul_one]
    rwa [heq] at h1
  have hexp_le : Real.exp (-(6 / 7 : ℝ)) ≤ 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 7) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hge2 : (2 : ℝ) ≤ Real.exp (6 / 7) := by norm_num at hsum; linarith
    rw [Real.exp_neg]
    calc (Real.exp (6 / 7))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge2
      _ = 1 / 2 := by norm_num
  linarith

end Papers.lipics_ccc_2026_39

end
