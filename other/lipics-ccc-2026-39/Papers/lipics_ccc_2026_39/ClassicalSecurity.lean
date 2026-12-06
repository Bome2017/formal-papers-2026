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
import Papers.lipics_ccc_2026_39.QuantumSecurity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Classical Security of the Tree of ORs (`Theorem 15` and `Corollary 16`)

This module formalizes Section 3.2 of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism*
(LIPIcs CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `findOneOptRel`: optional-output `FIND1_n` search family defined for all `n : ℕ`.

## Main results

- `theorem_15_counterexample`: refutes the literal `(2^d, d * 2^(d - w))` query threshold at
  `n = 10, w = 3, d = 1` via an explicit 1-query adversary with success probability `1/3 > 1/4`.
- `theorem_15_sharp`, `theorem_15`: sharp classical faux-determinism security of `treeOfORsDist`
  for `FIND1_n` against fewer than `2^d - 1` queries, with error at most
  `d * (2^d - 1) * 2^(-w) ≤ d * 2^(d - w)`.
- `cor_16`, `cor_16_polylog`, `cor_16_inFauxP`, `findOneOptRel_inFauxP`: finite-depth
  `(2^(√t / 4), 2^(-√t / 4))` security (Corollary 16) and polylogarithmic `FauxP` membership.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString QueryComplexity

/-! ### Part 1: Theorem 15 — Counterexample to the literal `2^d` bound -/

private def ceQuery10 : BitString 10 := fun j => decide (j.1 ≠ 0)

private def ceOut10 (i : Fin 10) : BitString 10 := fun j =>
  if i.1 = 0 then decide (5 ≤ j.1)
  else if i.1 ≤ 6 then decide (j.1 ≠ 0 ∧ ¬ (i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 3))
  else decide (j.1 ≠ 0 ∧ j.1 < 6)

private def ceAdv10 : DTree (BitString 10) (Fin 10) (BitString 10) :=
  DTree.node ceQuery10 (fun i => DTree.leaf (ceOut10 i))

private lemma ceQuery10_mem_dom : ceQuery10 ∈ (findOneRel 10).dom := by
  rw [mem_dom_findOneRel_iff (by omega)]
  have hw : BitString.weight ceQuery10 = 9 := by decide
  omega

private lemma ceOut10_weight (i : Fin 10) : BitString.weight (ceOut10 i) = 5 := by
  revert i; decide

private lemma ceOut10_zero_false (i : Fin 10) : ceOut10 i 0 = false := by
  revert i; decide

private lemma ceOut10_mem_dom (i : Fin 10) : ceOut10 i ∈ (findOneRel 10).dom := by
  rw [mem_dom_findOneRel_iff (by omega), ceOut10_weight]

private def minPos10 (B : Finset (Fin 10)) : Fin 10 :=
  if h : (B.filter fun j : Fin 10 => j.1 ≠ 0).Nonempty then
    (B.filter fun j : Fin 10 => j.1 ≠ 0).min' h
  else 0

private lemma internalLabel_one_eq_root (z : InternalLabel 1) :
    z = ⟨TreeLabel.root 1, by simp⟩ := by
  apply Subtype.ext
  have hlen : z.1.len.1 = 0 := by have := z.2; omega
  refine TreeLabel.ext (Fin.ext (by simp [hlen])) (funext fun i => ?_)
  rw [z.1.bits_pad i (by omega), TreeLabel.bits_root]

private lemma card_filter_pos_of_card_three (B : Finset (Fin 10)) (hB : B.card = 3) :
    (B.filter fun j : Fin 10 => j.1 ≠ 0).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hsub : B ⊆ {(0 : Fin 10)} := fun j hj => by
    rw [Finset.mem_singleton]; by_contra h0
    have hmem : j ∈ B.filter (fun j : Fin 10 => j.1 ≠ 0) :=
      Finset.mem_filter.mpr ⟨hj, fun h => h0 (Fin.ext h)⟩
    rw [hne] at hmem; cases hmem
  have := Finset.card_le_card hsub; simp [hB] at this

private lemma card_ce_bad_blocks :
    ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 10))).filter
      fun B => ∀ j ∈ B, ceOut10 (minPos10 B) j = false).card = 40 := by
  decide

private lemma ceAdv10_eval_eq (cfg : TreeOfORsConfig 10 3 1) :
    let z₀ : InternalLabel 1 := ⟨TreeLabel.root 1, by simp⟩
    (toDTree cfg).eval ceQuery10 = minPos10 (cfg z₀).1 := by
  intro z₀
  rw [eval_toDTree]
  have hne : ((cfg z₀).1.filter fun j : Fin 10 => j.1 ≠ 0).Nonempty :=
    card_filter_pos_of_card_three (cfg z₀).1 (cfg z₀).2
  have hlt : (reachedLeafIdx cfg ceQuery10).1 < 2 ^ 1 - 1 := by
    by_contra hnot
    have hidx : (reachedLeafIdx cfg ceQuery10).1 = 1 := by
      have := (reachedLeafIdx cfg ceQuery10).2; omega
    have hleaf_eq : reachedLeaf cfg ceQuery10 = rightmostLeaf 1 := by
      rw [← nthLeaf_reachedLeafIdx, rightmostLeaf_eq_nthLeaf]
      congr 1; exact Fin.ext (by simp [hidx])
    have hbit0 := reachedLeaf_bit_eq_blockEval cfg ceQuery10 (k := 0) (by omega)
    have hfalse : (reachedLeaf cfg ceQuery10).1.bits ⟨0, by omega⟩ = false := by
      rw [hleaf_eq]; exact rightmostLeaf_bits 1 ⟨0, by omega⟩
    have htake : (⟨(reachedLeaf cfg ceQuery10).1.take 0
        (by rw [(reachedLeaf cfg ceQuery10).2]; omega),
        by simp⟩ : InternalLabel 1) = z₀ := internalLabel_one_eq_root _
    rw [htake] at hbit0
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hjB, hjne⟩ := Finset.mem_filter.mp hj
    have htrue : blockEval cfg z₀ ceQuery10 = true :=
      (blockEval_eq_true_iff cfg z₀ ceQuery10).mpr ⟨j, hjB, by simpa [ceQuery10] using hjne⟩
    rw [hfalse, htrue] at hbit0; cases hbit0
  have hnth : nthInternal ⟨(reachedLeafIdx cfg ceQuery10).1, hlt⟩ = z₀ :=
    internalLabel_one_eq_root _
  have hS : ((cfg (nthInternal ⟨(reachedLeafIdx cfg ceQuery10).1, hlt⟩)).1.filter
      (fun i => ceQuery10 i = true)).Nonempty := by
    rw [hnth]
    simpa [ceQuery10] using hne
  rw [evalTreeOfORs_of_lt cfg ceQuery10 hlt hS]
  simp only [minPos10, hne, ↓reduceDIte]
  congr 1; rw [hnth]; ext i; simp [ceQuery10]

/-- **Theorem 15 (counterexample to the literal `2^d` bound)**: at `n = 10, w = 3, d = 1`, a
1-query deterministic adversary (`< 2^1 = 2` queries) refutes `treeOfORsDist 10 3 1` with
probability `1/3 > 1/4 = 1 * 2^(1 - 3)`. -/
theorem theorem_15_counterexample :
    ∃ hw : 3 ≤ 10,
      ¬ IsFauxDet (findOneRel 10) ((2 ^ 1 : ℕ) : ℝ) ((1 : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - 3))
        (treeOfORsDist 10 3 1 hw) := by
  classical
  refine ⟨by omega, fun hfaux => ?_⟩
  have hdom : AdversaryQueriesInDom (findOneRel 10) ceAdv10 :=
    .node ceQuery10 ceQuery10_mem_dom _ fun i => .leaf (ceOut10 i)
  have hcost : ∀ f : BitString 10 → Fin 10, (ceAdv10.cost f : ℝ) < ((2 ^ 1 : ℕ) : ℝ) := fun f => by
    simp [ceAdv10, DTree.cost_node, DTree.cost_leaf]
  have hle := isFauxDet_iff.mp hfaux ceAdv10 hdom hcost
  rw [advSuccessProb_treeOfORsDist_eq (by omega) ceAdv10] at hle
  let z₀ : InternalLabel 1 := ⟨TreeLabel.root 1, by simp⟩
  let e : TreeOfORsConfig 10 3 1 ≃ Finset.powersetCard 3 (Finset.univ : Finset (Fin 10)) :=
    { toFun := fun cfg =>
        ⟨(cfg z₀).1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (cfg z₀).2⟩⟩
      invFun := fun B _ => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      left_inv := fun cfg => funext fun z => by rw [internalLabel_one_eq_root z]
      right_inv := fun B => Subtype.ext rfl }
  have hcard_tot : Fintype.card (TreeOfORsConfig 10 3 1) = 120 := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    norm_num [Nat.choose]
  let mkCfg : Finset (Fin 10) → TreeOfORsConfig 10 3 1 := fun B _ =>
    if h : B.card = 3 then ⟨B, h⟩ else ⟨{0, 1, 2}, by decide⟩
  have hcard_bad : 40 ≤ (Finset.univ.filter fun cfg : TreeOfORsConfig 10 3 1 =>
      IsAdversarialInput (findOneRel 10) (toDTree cfg) (ceAdv10.eval (toDTree cfg).eval)).card := by
    rw [← card_ce_bad_blocks]
    refine Finset.card_le_card_of_injOn mkCfg ?_ ?_
    · intro B hB
      have hBm := Finset.mem_filter.mp hB
      have hBc : B.card = 3 := (Finset.mem_powersetCard.mp hBm.1).2
      have hcfg_z : (mkCfg B z₀).1 = B := by simp [mkCfg, hBc]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdversarialInput_iff.mpr ⟨?_, ?_⟩⟩
      · simp only [ceAdv10, DTree.eval_node, DTree.eval_leaf]
        exact ceOut10_mem_dom _
      · simp only [ceAdv10, DTree.eval_node, DTree.eval_leaf]
        rw [ceAdv10_eval_eq (mkCfg B), hcfg_z, eval_toDTree]
        rintro ⟨_, htrue⟩
        by_cases hlt : (reachedLeafIdx (mkCfg B) (ceOut10 (minPos10 B))).1 < 2 ^ 1 - 1
        · have hmem := prop_12_output_mem_and_true (mkCfg B) (ceOut10 (minPos10 B)) hlt
          have hnth : (mkCfg B (nthInternal ⟨(reachedLeafIdx (mkCfg B)
              (ceOut10 (minPos10 B))).1, hlt⟩)).1 = B := by
            rw [internalLabel_one_eq_root (nthInternal _)]; exact hcfg_z
          rw [hnth] at hmem
          have hfalse := hBm.2 _ hmem.1
          rw [hmem.2] at hfalse; cases hfalse
        · have hzero : evalTreeOfORs (mkCfg B) (ceOut10 (minPos10 B)) = 0 :=
            evalTreeOfORs_of_not_lt _ _ hlt
          rw [hzero, ceOut10_zero_false] at htrue; cases htrue
    · intro B₁ hB₁ B₂ hB₂ heq
      have hB₁c : B₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₁).1).2
      have hB₂c : B₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₂).1).2
      have h1 := congrArg (fun cfg : TreeOfORsConfig 10 3 1 => (cfg z₀).1) heq
      simpa [mkCfg, hB₁c, hB₂c] using h1
  have hdiv_ge : (1 / 3 : ℝ) ≤
      ((Finset.univ.filter fun cfg : TreeOfORsConfig 10 3 1 =>
        IsAdversarialInput (findOneRel 10) (toDTree cfg)
          (ceAdv10.eval (toDTree cfg).eval)).card : ℝ) /
      (Fintype.card (TreeOfORsConfig 10 3 1) : ℝ) := by
    rw [hcard_tot]
    have h40 := Nat.cast_le (α := ℝ).mpr hcard_bad; push_cast at h40
    linarith
  have hrhs : (1 : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - 3) = 1 / 4 := by norm_num
  rw [hrhs] at hle
  have : (1 / 3 : ℝ) ≤ 1 / 4 := hdiv_ge.trans (by convert hle)
  linarith

/-! ### Part 2: Sharp Classical Security of the Tree of ORs (`Theorem 15`) -/

private lemma bernoulli_sub_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x * x := by positivity
    rw [pow_succ, Nat.cast_succ]; linarith

private lemma four_mul_add_six_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 4 * k + 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private def pruneDTree {I A O : Type*} [DecidableEq I] :
    DTree I A O → (I → Option A) → DTree I A O
  | .leaf o, _ => .leaf o
  | .node i k, seen =>
      match seen i with
      | some a => pruneDTree (k a) seen
      | none => .node i (fun a => pruneDTree (k a) (fun j => if j = i then some a else seen j))

private lemma eval_pruneDTree {I A O : Type*} [DecidableEq I] (T : DTree I A O)
    (seen : I → Option A) (f : I → A) (hseen : ∀ i a, seen i = some a → f i = a) :
    (pruneDTree T seen).eval f = T.eval f := by
  induction T generalizing seen with
  | leaf _ => rfl
  | node i k ih =>
    simp only [pruneDTree, DTree.eval_node]
    cases h : seen i with
    | some a => rw [hseen i a h]; exact ih a seen hseen
    | none =>
      exact ih (f i) _ fun j b hj => by
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, Option.some.injEq] at hj; exact hj
        · simp only [hji, ↓reduceIte] at hj; exact hseen j b hj

private lemma queriesInDom_pruneDTree {n : ℕ} {O : Type*} (R : SearchRel n O)
    (A : DTree (BitString n) O (BitString n)) (hdom : AdversaryQueriesInDom R A)
    (seen : BitString n → Option O) :
    AdversaryQueriesInDom R (pruneDTree A seen) := by
  induction hdom generalizing seen with
  | leaf x => exact .leaf x
  | node x hx k _ ih =>
    simp only [pruneDTree]
    cases seen x with
    | some a => exact ih a seen
    | none => exact .node x hx _ fun a => ih a _

private lemma depth_pruneDTree_le {I A O : Type*} [DecidableEq I] [Fintype A] [Inhabited A]
    (T : DTree I A O) :
    ∀ (d : ℕ) (seen : I → Option A),
      (∀ f : I → A, (∀ i a, seen i = some a → f i = a) → T.cost f ≤ d) →
      (pruneDTree T seen).depth ≤ d := by
  induction T with
  | leaf _ => intros; simp [pruneDTree]
  | node i k ih =>
    intro d seen hc
    simp only [pruneDTree]
    cases hsi : seen i with
    | some a =>
      refine ih a d seen fun f hf => ?_
      have h1 := hc f hf; simp only [DTree.cost_node, hf i a hsi] at h1; omega
    | none =>
      have hex_f : ∀ a : A, ∃ f : I → A, f i = a ∧ ∀ j b, seen j = some b → f j = b := fun a =>
        ⟨fun j => if j = i then a else match seen j with | some b => b | none => default,
          by simp, fun j b hjb => by
          by_cases hji : j = i
          · subst hji; rw [hsi] at hjb; cases hjb
          · simp [hji, hjb]⟩
      have hd1 : 1 ≤ d := by
        obtain ⟨f, _, hf⟩ := hex_f default
        have h1 := hc f hf; simp only [DTree.cost_node] at h1; omega
      rw [DTree.depth_node]
      have hsup : (Finset.univ.sup fun a =>
          (pruneDTree (k a) (fun j => if j = i then some a else seen j)).depth) ≤ d - 1 := by
        refine Finset.sup_le fun a _ =>
          ih a (d - 1) (fun j => if j = i then some a else seen j) fun f hf => ?_
        have hfi : f i = a := hf i a (by simp)
        have h1 := hc f fun j b hjb => by
          apply hf; by_cases hji : j = i
          · subst hji; rw [hsi] at hjb; cases hjb
          · simp [hji, hjb]
        simp only [DTree.cost_node, hfi] at h1; omega
      omega

private noncomputable def evalHybrid {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (k : ℕ) : DTree (BitString n) (Fin n) (BitString n) → ℕ → BitString n
  | .leaf x, _ => x
  | .node x cont, t =>
      let ans := if t < k then simTreeEval (t + 1) cfg x else (toDTree cfg).eval x
      evalHybrid cfg k (cont ans) (t + 1)

private noncomputable def queryAtStep {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d) :
    DTree (BitString n) (Fin n) (BitString n) → ℕ → ℕ → Option (BitString n)
  | .leaf _, _, _ => none
  | .node x cont, t, k =>
      if t = k then some x
      else if t < k then queryAtStep cfg (cont (simTreeEval (t + 1) cfg x)) (t + 1) k
      else none

private lemma evalHybrid_zero {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (A : DTree (BitString n) (Fin n) (BitString n)) (t : ℕ) :
    evalHybrid cfg 0 A t = A.eval (toDTree cfg).eval := by
  induction A generalizing t with
  | leaf _ => rfl
  | node x cont ih =>
    simp only [evalHybrid, Nat.not_lt_zero, ↓reduceIte, DTree.eval_node]; exact ih _ (t + 1)

private lemma evalHybrid_of_le {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    {k : ℕ} (A : DTree (BitString n) (Fin n) (BitString n)) {t : ℕ} (ht : k ≤ t) :
    evalHybrid cfg k A t = A.eval (toDTree cfg).eval := by
  induction A generalizing t with
  | leaf _ => rfl
  | node x cont ih =>
    simp only [evalHybrid, not_lt.mpr ht, ↓reduceIte, DTree.eval_node]; exact ih _ (by omega)

private lemma evalHybrid_congr_prefix {n w d : ℕ} [NeZero n] {k : ℕ}
    {cfg₁ cfg₂ : TreeOfORsConfig n w d}
    (hpref : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j))
    (A : DTree (BitString n) (Fin n) (BitString n)) (t : ℕ) (hdep : t + A.depth ≤ k) :
    evalHybrid cfg₁ k A t = evalHybrid cfg₂ k A t := by
  induction A generalizing t with
  | leaf _ => rfl
  | node x cont ih =>
    rw [DTree.depth_node] at hdep
    have htk : t < k := by omega
    simp only [evalHybrid, htk, ↓reduceIte]
    have hsim : simTreeEval (t + 1) cfg₁ x = simTreeEval (t + 1) cfg₂ x :=
      simTreeEval_congr_prefix (fun j hj => hpref j (by omega)) x
    rw [hsim]
    have hsub : (cont (simTreeEval (t + 1) cfg₂ x)).depth ≤
        Finset.univ.sup fun a => (cont a).depth :=
      Finset.le_sup (f := fun a : Fin n => (cont a).depth) (Finset.mem_univ _)
    exact ih _ (t + 1) (by omega)

private lemma queryAtStep_congr_prefix {n w d : ℕ} [NeZero n] {k : ℕ}
    {cfg₁ cfg₂ : TreeOfORsConfig n w d}
    (hpref : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j))
    (A : DTree (BitString n) (Fin n) (BitString n)) (t : ℕ) (ht : t ≤ k) :
    queryAtStep cfg₁ A t k = queryAtStep cfg₂ A t k := by
  induction A generalizing t with
  | leaf _ => rfl
  | node x cont ih =>
    unfold queryAtStep
    by_cases hteq : t = k
    · simp [hteq]
    · have htk : t < k := by omega
      simp only [hteq, htk, ↓reduceIte]
      have hsim : simTreeEval (t + 1) cfg₁ x = simTreeEval (t + 1) cfg₂ x :=
        simTreeEval_congr_prefix (fun j hj => hpref j (by omega)) x
      rw [hsim]; exact ih _ (t + 1) (by omega)

private lemma queryAtStep_mem_dom {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    (A : DTree (BitString n) (Fin n) (BitString n)) (hdom : AdversaryQueriesInDom (findOneRel n) A)
    (t k : ℕ) (x : BitString n) (hq : queryAtStep cfg A t k = some x) :
    x ∈ (findOneRel n).dom := by
  induction hdom generalizing t with
  | leaf _ => simp [queryAtStep] at hq
  | node y hy cont _ ih =>
    unfold queryAtStep at hq; split_ifs at hq
    · cases hq; exact hy
    · exact ih _ (t + 1) hq

private lemma evalHybrid_succ_ne_implies {n w d : ℕ} [NeZero n] (cfg : TreeOfORsConfig n w d)
    {k : ℕ} (hk : k + 1 ≤ 2 ^ d - 1) (A : DTree (BitString n) (Fin n) (BitString n))
    (t : ℕ) (ht : t ≤ k) (hne : evalHybrid cfg k A t ≠ evalHybrid cfg (k + 1) A t) :
    ∃ x : BitString n, queryAtStep cfg A t k = some x ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k := by
  induction A generalizing t with
  | leaf _ => exact (hne rfl).elim
  | node x cont ih =>
    by_cases hteq : t = k
    · subst hteq
      simp only [evalHybrid, lt_irrefl, Nat.lt_succ_self, ↓reduceIte] at hne
      rw [evalHybrid_of_le cfg _ (le_refl _), evalHybrid_of_le cfg _ (Nat.le_succ _)] at hne
      have hsim_ne : simTreeEval (t + 1) cfg x ≠ (toDTree cfg).eval x :=
        fun heq => hne (by rw [heq])
      have hnot : ¬ (reachedLeafIdx cfg x).1 ≤ t := fun hle =>
        hsim_ne (by rw [eval_toDTree]; exact simTreeEval_eq_evalTreeOfORs hk cfg x (by omega))
      exact ⟨x, by simp [queryAtStep], hnot⟩
    · have htk : t < k := by omega
      have htk1 : t < k + 1 := by omega
      simp only [evalHybrid, htk, htk1, ↓reduceIte] at hne
      obtain ⟨y, hy_q, hy_not⟩ := ih _ (t + 1) (by omega) hne
      exact ⟨y, by simp [queryAtStep, hteq, htk, hy_q], hy_not⟩

private lemma count_agreesOnPrefix_bad {n w d : ℕ} (k' : Fin (2 ^ d)) (hk : k'.1 ≤ 2 ^ d - 1)
    (P : TreeOfORsConfig n w d → Prop) (p_err : ℝ) (hp : 0 ≤ p_err)
    (hfiber : ∀ Bhat : Fin k'.1 → BlockChoice n w,
      (by classical exact
        (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg).Nonempty) →
      by classical exact
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg ∧ P cfg).card : ℝ) ≤
        p_err * ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg).card : ℝ)) :
    by classical exact
      ((Finset.univ.filter P).card : ℝ) ≤ p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
  classical
  let fiberFn : TreeOfORsConfig n w d → (Fin k'.1 → BlockChoice n w) :=
    fun cfg j => cfg (nthInternal ⟨j.1, by omega⟩)
  have hfib_sum : ((Finset.univ.filter P).card : ℝ) =
      ∑ Bhat : Fin k'.1 → BlockChoice n w,
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg ∧ P cfg).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (f := fiberFn)
      (s := Finset.univ.filter P) (t := (Finset.univ : Finset (Fin k'.1 → BlockChoice n w)))
      (fun _ _ => Finset.mem_univ _)
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Bhat _ => congrArg (Nat.cast (R := ℝ)) ?_
    refine congrArg Finset.card (Finset.ext fun cfg => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, fiberFn, agreesOnPrefix_iff]
    exact ⟨fun ⟨hP, hf⟩ => ⟨fun j => congrFun hf j, hP⟩, fun ⟨ha, hP⟩ => ⟨hP, funext ha⟩⟩
  have htot_sum : (Fintype.card (TreeOfORsConfig n w d) : ℝ) =
      ∑ Bhat : Fin k'.1 → BlockChoice n w,
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (f := fiberFn)
      (s := (Finset.univ : Finset (TreeOfORsConfig n w d)))
      (t := (Finset.univ : Finset (Fin k'.1 → BlockChoice n w)))
      (fun _ _ => Finset.mem_univ _)
    rw [← Finset.card_univ, hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Bhat _ => congrArg (Nat.cast (R := ℝ)) ?_
    refine congrArg Finset.card (Finset.ext fun cfg => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, fiberFn, agreesOnPrefix_iff]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [hfib_sum, htot_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun Bhat _ => ?_
  by_cases hne : (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
      AgreesOnPrefix k' Bhat cfg).Nonempty
  · exact hfiber Bhat hne
  · have hempty : (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ P cfg) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro cfg _ h; exact hne ⟨cfg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hp (Nat.cast_nonneg _)

private lemma bad_fraction_of_fixed_input {n w d : ℕ} (hw : w ≤ n) [NeZero n]
    {x : BitString n} (hx : x ∈ (findOneRel n).dom) (k' : Fin (2 ^ d))
    (Bhat : Fin k'.1 → BlockChoice n w)
    (hFne : by classical exact
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg).Nonempty) :
    by classical exact
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ ¬ reachedLeafIdx cfg x ≤ k').card : ℝ) ≤
      (d : ℝ) * (1 / 2 : ℝ) ^ w *
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix k' Bhat cfg).card : ℝ) := by
  classical
  let F := Finset.univ.filter fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k' Bhat cfg
  have hx_wt : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (NeZero.pos n)).mp hx
  have h13 := lemma_13 hw hx_wt k' Bhat
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hpart :
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ reachedLeafIdx cfg x ≤ k').card +
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ ¬ reachedLeafIdx cfg x ≤ k').card = F.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext cfg; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
      tauto
    · exact Finset.disjoint_left.mpr fun cfg ha hb =>
        (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp ha).2.2
  have hgood_ge : (1 - (1 / 2 : ℝ) ^ w) ^ d * (F.card : ℝ) ≤
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ reachedLeafIdx cfg x ≤ k').card : ℝ) :=
    (le_div_iff₀ hFpos).mp h13
  have hpart_r : ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ reachedLeafIdx cfg x ≤ k').card : ℝ) +
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ ¬ reachedLeafIdx cfg x ≤ k').card : ℝ) =
      (F.card : ℝ) := by exact_mod_cast hpart
  have hbern := bernoulli_sub_le' (by positivity : 0 ≤ (1 / 2 : ℝ) ^ w)
    (pow_le_one₀ (by positivity) (by norm_num)) d
  have hle_bad : ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        AgreesOnPrefix k' Bhat cfg ∧ ¬ reachedLeafIdx cfg x ≤ k').card : ℝ) ≤
      (1 - (1 - (1 / 2 : ℝ) ^ w) ^ d) * (F.card : ℝ) := by linarith
  exact hle_bad.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- **Theorem 15 (sharp classical security of the Tree of ORs)**: for `w ≤ n` and `[NeZero n]`,
`treeOfORsDist n w d hw` is `(2^d - 1, d * (2^d - 1) * 2^(-w))`-faux-deterministic for `FIND1_n`. -/
theorem theorem_15_sharp {n w d : ℕ} (hw : w ≤ n) [NeZero n] :
    IsFauxDet (findOneRel n) ((2 ^ d - 1 : ℕ) : ℝ)
      ((d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w) (treeOfORsDist n w d hw) := by
  classical
  rw [isFauxDet_iff]
  intro A_raw hdom_raw hcost_raw
  by_cases hd0 : d = 0
  · subst hd0; exfalso
    have h0 := hcost_raw (fun _ => 0); simp at h0
    linarith [Nat.cast_nonneg (α := ℝ) (A_raw.cost (fun _ => 0))]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have h2d : 2 ≤ 2 ^ d := by
    rw [show d = (d - 1) + 1 by omega, pow_succ]; have := Nat.one_le_pow (d - 1) 2 (by omega); omega
  let m : ℕ := 2 ^ d - 2
  have hm_succ : m + 1 = 2 ^ d - 1 := by omega
  let A := pruneDTree A_raw (fun _ => none)
  have hdom : AdversaryQueriesInDom (findOneRel n) A := queriesInDom_pruneDTree _ A_raw hdom_raw _
  have hA_eval : ∀ f, A.eval f = A_raw.eval f := fun f =>
    eval_pruneDTree A_raw (fun _ => none) f (fun _ _ h => by cases h)
  have hA_depth : A.depth ≤ m :=
    depth_pruneDTree_le A_raw m (fun _ => none) fun f _ => by
      have hlt : A_raw.cost f < 2 ^ d - 1 := Nat.cast_lt.mp (hcost_raw f); omega
  let p_err : ℝ := (d : ℝ) * (1 / 2 : ℝ) ^ w
  have hp_nonneg : 0 ≤ p_err := by dsimp only [p_err]; positivity
  have hN_pos : (0 : ℝ) < (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hstep_prob : ∀ k : Fin m,
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0).card : ℝ) ≤
        p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := fun k => by
    let k' : Fin (2 ^ d) := ⟨k.1, by omega⟩
    let badStep : TreeOfORsConfig n w d → Prop := fun cfg =>
      ∃ x : BitString n, queryAtStep cfg A 0 k.1 = some x ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k.1
    have hsub : (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0) ⊆ Finset.univ.filter badStep :=
      fun cfg hcfg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        evalHybrid_succ_ne_implies cfg (by omega) A 0 (Nat.zero_le _) (Finset.mem_filter.mp hcfg).2⟩
    have hbad_le :=
      count_agreesOnPrefix_bad k' (by omega) badStep p_err hp_nonneg fun Bhat hne => by
      have ⟨cfg₀, hcfg₀⟩ := hne
      have hagree₀ := (Finset.mem_filter.mp hcfg₀).2
      have hq_const : ∀ cfg, AgreesOnPrefix k' Bhat cfg →
          queryAtStep cfg A 0 k.1 = queryAtStep cfg₀ A 0 k.1 := fun cfg hagree =>
        queryAtStep_congr_prefix (fun j hj => (hagree ⟨j.1, hj⟩).trans (hagree₀ ⟨j.1, hj⟩).symm)
          A 0 (Nat.zero_le _)
      cases hq₀ : queryAtStep cfg₀ A 0 k.1 with
      | none =>
        refine le_trans (le_of_eq ?_) (mul_nonneg hp_nonneg (Nat.cast_nonneg _))
        simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro cfg _ ⟨hagree, x, hx, _⟩
        rw [hq_const cfg hagree, hq₀] at hx; cases hx
      | some x =>
        have hx_dom : x ∈ (findOneRel n).dom := queryAtStep_mem_dom cfg₀ A hdom 0 k.1 x hq₀
        have hbad_sub : Finset.univ.filter (fun cfg : TreeOfORsConfig n w d =>
              AgreesOnPrefix k' Bhat cfg ∧ badStep cfg) ⊆
            Finset.univ.filter (fun cfg : TreeOfORsConfig n w d =>
              AgreesOnPrefix k' Bhat cfg ∧ ¬ reachedLeafIdx cfg x ≤ k') := by
          intro cfg hcfg
          obtain ⟨hagree, y, hy, hnot⟩ := (Finset.mem_filter.mp hcfg).2
          rw [hq_const cfg hagree, hq₀] at hy; cases hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree, hnot⟩
        convert (Nat.cast_le.mpr (Finset.card_le_card hbad_sub)).trans
          (bad_fraction_of_fixed_input hw hx_dom k' Bhat hne)
    refine le_trans ?_ hbad_le
    convert (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub))
  have hfinal_prob :
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)).card : ℝ) ≤
        p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    let m' : Fin (2 ^ d) := ⟨m, by omega⟩
    refine count_agreesOnPrefix_bad m' (by omega)
      (fun cfg => IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0))
      p_err hp_nonneg fun Bhat hne => ?_
    have ⟨cfg₀, hcfg₀⟩ := hne
    have hagree₀ := (Finset.mem_filter.mp hcfg₀).2
    let x_fin := evalHybrid cfg₀ m A 0
    have hx_const : ∀ cfg, AgreesOnPrefix m' Bhat cfg → evalHybrid cfg m A 0 = x_fin :=
      fun cfg hagree => evalHybrid_congr_prefix
        (fun j hj => (hagree ⟨j.1, hj⟩).trans (hagree₀ ⟨j.1, hj⟩).symm)
        A 0 (by simpa using hA_depth)
    by_cases hx_dom : x_fin ∈ (findOneRel n).dom
    · have hbad_sub : Finset.univ.filter (fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix m' Bhat cfg ∧
              IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)) ⊆
          Finset.univ.filter (fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix m' Bhat cfg ∧ ¬ reachedLeafIdx cfg x_fin ≤ m') := by
        intro cfg hcfg
        obtain ⟨hagree, hadv⟩ := (Finset.mem_filter.mp hcfg).2
        rw [hx_const cfg hagree] at hadv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree, fun hle => ?_⟩
        have hlt_leaf : (reachedLeafIdx cfg x_fin).1 < 2 ^ d - 1 := by
          have : (reachedLeafIdx cfg x_fin).1 ≤ m := hle; omega
        rw [isAdversarialInput_iff] at hadv
        apply hadv.2; rw [eval_toDTree]; exact prop_12_findOne_of_lt cfg hx_dom hlt_leaf
      exact (Nat.cast_le.mpr (Finset.card_le_card hbad_sub)).trans
        (bad_fraction_of_fixed_input hw hx_dom m' Bhat hne)
    · have hempty : Finset.univ.filter (fun cfg : TreeOfORsConfig n w d =>
          AgreesOnPrefix m' Bhat cfg ∧
            IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro cfg _ ⟨hagree, hadv⟩
        rw [hx_const cfg hagree, isAdversarialInput_iff] at hadv; exact hx_dom hadv.1
      rw [hempty, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hp_nonneg (Nat.cast_nonneg _)
  have hcover :
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        IsAdversarialInput (findOneRel n) (toDTree cfg) (A_raw.eval (toDTree cfg).eval)) ⊆
      (Finset.univ.biUnion fun k : Fin m =>
        Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0) ∪
      (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)) := by
    intro cfg hcfg
    have hadv := (Finset.mem_filter.mp hcfg).2
    rw [← hA_eval] at hadv
    rw [Finset.mem_union]
    by_cases hchain : ∀ k : Fin m, evalHybrid cfg k.1 A 0 = evalHybrid cfg (k.1 + 1) A 0
    · right
      have heq_all : ∀ r ≤ m, evalHybrid cfg 0 A 0 = evalHybrid cfg r A 0 := fun r hr => by
        induction r with
        | zero => rfl
        | succ s ih => exact (ih (by omega)).trans (hchain ⟨s, hr⟩)
      have heq0 : A.eval (toDTree cfg).eval = evalHybrid cfg m A 0 :=
        (evalHybrid_zero cfg A 0).symm.trans (heq_all m le_rfl)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0 ▸ hadv⟩
    · left; push Not at hchain; obtain ⟨k, hk⟩ := hchain
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hcard_tot :
      ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        IsAdversarialInput (findOneRel n) (toDTree cfg) (A_raw.eval (toDTree cfg).eval)).card : ℝ) ≤
        ((m : ℝ) + 1) * p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hcover)
    have h2 : ((Finset.univ.biUnion (fun k : Fin m =>
        Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0) ∪
        Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)).card : ℝ) ≤
        (∑ k : Fin m, ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0).card : ℝ)) +
        ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)).card : ℝ) := by
      have hu := Nat.cast_le (α := ℝ).mpr (Finset.card_union_le
        (Finset.univ.biUnion fun k : Fin m =>
          Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0)
        (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          IsAdversarialInput (findOneRel n) (toDTree cfg) (evalHybrid cfg m A 0)))
      have hb : ((Finset.univ.biUnion fun k : Fin m =>
          Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0).card : ℝ) ≤
          ∑ k : Fin m, ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      push_cast at hu; linarith
    have h3 : (∑ k : Fin m, ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
        evalHybrid cfg k.1 A 0 ≠ evalHybrid cfg (k.1 + 1) A 0).card : ℝ)) ≤
        (m : ℝ) * (p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ)) :=
      (Finset.sum_le_sum fun k _ => hstep_prob k).trans (by simp)
    linarith
  rw [advSuccessProb_treeOfORsDist_eq hw A_raw, div_le_iff₀ hN_pos]
  have hm_cast : ((m : ℝ) + 1) = ((2 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hm_succ
  calc ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
          IsAdversarialInput (findOneRel n) (toDTree cfg) (A_raw.eval (toDTree cfg).eval)).card : ℝ)
      ≤ ((m : ℝ) + 1) * p_err * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := hcard_tot
    _ = ((d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w) *
          (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
        rw [hm_cast]; dsimp only [p_err]; ring

/-- **Theorem 15 (Tree of ORs classical faux determinism)**: `treeOfORsDist n w d hw` has depth
at most `w * d` and is `(2^d - 1, d * 2^(d - w))`-faux-deterministic for `FIND1_n`. -/
theorem theorem_15 {n w d : ℕ} (hw : w ≤ n) [NeZero n] :
    (treeOfORsDist n w d hw).maxDepth ≤ w * d ∧
    IsFauxDet (findOneRel n) ((2 ^ d - 1 : ℕ) : ℝ) ((d : ℝ) * (2 : ℝ) ^ ((d : ℤ) - (w : ℤ)))
      (treeOfORsDist n w d hw) := by
  refine ⟨maxDepth_treeOfORsDist_le hw, isFauxDet_mono (theorem_15_sharp hw) le_rfl ?_⟩
  have hsub_le : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hpow : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ w = (2 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg, zpow_natCast, one_div,
      inv_pow]
  calc (d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w
      ≤ (d : ℝ) * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
          (by positivity)
    _ = (d : ℝ) * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ w) := by ring
    _ = (d : ℝ) * (2 : ℝ) ^ ((d : ℤ) - (w : ℤ)) := by rw [hpow]

/-! ### Part 3: Corollary 16 and `FauxP` Membership for `FIND1` -/

private lemma isFauxDet_allQueries_findOne (n : ℕ) [NeZero n] (q ε : ℝ) (hε : 0 ≤ ε) :
    ∃ 𝒯 : RandDTree (Fin n) Bool (Fin n), 𝒯.maxDepth ≤ n ∧ IsFauxDet (findOneRel n) q ε 𝒯 := by
  classical
  let f : BitString n → Fin n := fun x =>
    if h : ∃ i : Fin n, x i = true then Classical.choose h else 0
  let T : DTree (Fin n) Bool (Fin n) := DTree.ofAllQueries f
  refine ⟨RandDTree.ofDTree T, ?_, ?_⟩
  · rw [RandDTree.maxDepth_ofDTree]; simpa using DTree.depth_ofAllQueries_le f
  · rw [isFauxDet_iff]; intro A _ _
    rw [advSuccessProb_eq, RandDTree.dist_ofDTree]
    have hnot : ¬ IsAdversarialInput (findOneRel n) T (A.eval T.eval) := by
      rw [isAdversarialInput_iff]; rintro ⟨hdom, hfail⟩
      have hex : ∃ i : Fin n, A.eval T.eval i = true := by
        obtain ⟨i, _, hi⟩ := (mem_dom_iff).mp hdom; exact ⟨i, hi⟩
      have hwt : n ≤ 2 * BitString.weight (A.eval T.eval) :=
        (mem_dom_findOneRel_iff (NeZero.pos n)).mp hdom
      have hev : T.eval (A.eval T.eval) = Classical.choose hex := by
        rw [DTree.eval_ofAllQueries]; simp [f, hex]
      exact hfail ⟨hwt, by rw [hev]; exact Classical.choose_spec hex⟩
    have hzero : (PMF.pure T).toOuterMeasure
        { T' : DTree (Fin n) Bool (Fin n) |
          IsAdversarialInput (findOneRel n) T' (A.eval T'.eval) } = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hnot]
    rw [hzero, ENNReal.toReal_zero]; exact hε

private lemma ceil_div4_add_two_le_two_pow {s : ℝ} (hs160 : 160 ≤ s) :
    ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s / 16) := by
  let k : ℕ := Nat.floor (s / 16)
  have hk10 : 10 ≤ k := Nat.le_floor (by linarith)
  have hsk : s < 16 * ((k : ℝ) + 1) := by have := Nat.lt_floor_add_one (s / 16); linarith
  have hd_le : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ s / 4 + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ s / 4); push_cast; linarith
  have : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) < 4 * (k : ℝ) + 6 := by linarith
  have hd_le_2k : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hr : ((4 * k + 6 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast four_mul_add_six_le_two_pow (by omega : 5 ≤ k)
    push_cast at hr; linarith
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (s / 16) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  exact hd_le_2k.trans h2k_le

/-- **Corollary 16 (Explicit trade-off)**: for all `t ≥ 25600` and all `n ≥ 1`, `FIND1_n` has a
`(2^{√t/4}, 2^{-√t/4})`-classical-faux-deterministic algorithm of depth at most `t`. -/
theorem cor_16 : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ (n : ℕ) [NeZero n] (t : ℕ), t₀ ≤ t →
    ∃ 𝒯 : RandDTree (Fin n) Bool (Fin n),
      𝒯.maxDepth ≤ t ∧
      IsFauxDet (findOneRel n) ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 4))
        ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 4))) 𝒯 := by
  refine ⟨25600, by omega, fun n _ t ht => ?_⟩
  let s : ℝ := Real.sqrt (t : ℝ)
  have hs160 : 160 ≤ s := by
    have h160 : (160 : ℝ) = Real.sqrt (25600 : ℝ) := by
      rw [show (25600 : ℝ) = 160 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h160]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  let w : ℕ := Nat.floor ((7 / 8 : ℝ) * s)
  let d : ℕ := Nat.floor (s / 4) + 2
  have hw_le : (w : ℝ) ≤ (7 / 8 : ℝ) * s := Nat.floor_le (by positivity)
  have hw_gt : (7 / 8 : ℝ) * s - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one ((7 / 8 : ℝ) * s); linarith
  have hd_le : (d : ℝ) ≤ s / 4 + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ s / 4); push_cast [d]; linarith
  have hd_gt : s / 4 + 1 < (d : ℝ) := by
    have := Nat.lt_floor_add_one (s / 4); push_cast [d]; linarith
  have hwd_le : w * d ≤ t := by
    have hs_sq : s * s = (t : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg t)
    have h1 := mul_le_mul hw_le hd_le (Nat.cast_nonneg d) (by positivity)
    exact_mod_cast (by nlinarith : (w : ℝ) * (d : ℝ) ≤ (t : ℝ))
  by_cases hw : w ≤ n
  · refine ⟨treeOfORsDist n w d hw, (maxDepth_treeOfORsDist_le hw).trans hwd_le,
      isFauxDet_mono (theorem_15_sharp (d := d) hw) ?_ ?_⟩
    · have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (le_of_lt hd_gt)
      have hge1 : 1 ≤ (2 : ℝ) ^ (s / 4) := Real.one_le_rpow (by norm_num) (by positivity)
      have hadd : (2 : ℝ) ^ (s / 4 + 1) = 2 * (2 : ℝ) ^ (s / 4) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← Real.rpow_natCast]; linarith
    · have hsub_le : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, ← Real.rpow_natCast]; linarith
      have hhalf : (1 / 2 : ℝ) ^ w = (2 : ℝ) ^ (-(w : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) w, Real.rpow_neg (by norm_num)]
      have h1 : (d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w ≤
          (2 : ℝ) ^ (s / 16) * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) := by
        rw [hhalf]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (ceil_div4_add_two_le_two_pow hs160) hsub_le
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
      exact h1.trans <| by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hnt : n ≤ t :=
      (le_of_lt (lt_of_not_ge hw)).trans ((Nat.le_mul_of_pos_right w (by omega)).trans hwd_le)
    obtain ⟨𝒯, hdep, hfaux⟩ := isFauxDet_allQueries_findOne n
      ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 4)) ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 4))) (by positivity)
    exact ⟨𝒯, hdep.trans hnt, hfaux⟩

private lemma poly_eventually_le_quasiPoly {q : ℕ → ℝ} (hq : IsQuasiPolyLower q) :
    IsSuperPoly q := by
  rw [isQuasiPolyLower_iff] at hq
  obtain ⟨δ, C, hδ, hC, hq_ev⟩ := hq
  rw [isSuperPoly_iff]; intro p hp
  rw [isPoly_iff] at hp; obtain ⟨C₀, c, _, hp_ev⟩ := hp
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Filter.Eventually (fun n : ℕ => ((c : ℝ) + 1) / (C * Real.log 2) ≤
      (Real.log (n : ℝ)) ^ δ) Filter.atTop :=
    ((tendsto_rpow_atTop hδ).comp hlog_top).eventually_ge_atTop _
  filter_upwards [hq_ev, hp_ev, hB, tendsto_natCast_atTop_atTop.eventually_ge_atTop C₀,
    Filter.eventually_ge_atTop 3] with n hqn hpn hBn hC0n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hClog2 : 0 < C * Real.log 2 := mul_pos hC (Real.log_pos (by norm_num))
  have hexp_le : ((c : ℝ) + 1) * Real.log (n : ℝ) ≤
      (C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2 := by
    have h1 : (c : ℝ) + 1 ≤ C * Real.log 2 * (Real.log (n : ℝ)) ^ δ :=
      ((div_le_iff₀ hClog2).mp hBn).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog_pos)
    have hrp : (Real.log (n : ℝ)) ^ (1 + δ) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ δ := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    linarith [h2, show (C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2 =
      (C * Real.log 2 * (Real.log (n : ℝ)) ^ δ) * Real.log (n : ℝ) by rw [hrp]; ring]
  have hpn' : p n ≤ (n : ℝ) ^ (c + 1) := by
    calc p n ≤ C₀ * (n : ℝ) ^ c := hpn
      _ ≤ (n : ℝ) * (n : ℝ) ^ c := mul_le_mul_of_nonneg_right hC0n (by positivity)
      _ = (n : ℝ) ^ (c + 1) := by rw [pow_succ, mul_comm]
  have hn_pow : (n : ℝ) ^ (c + 1) = Real.exp (((c : ℝ) + 1) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
  have h2_pow : (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) =
      Real.exp ((C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  calc p n ≤ (n : ℝ) ^ (c + 1) := hpn'
    _ = Real.exp (((c : ℝ) + 1) * Real.log (n : ℝ)) := hn_pow
    _ ≤ Real.exp ((C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) := h2_pow.symm
    _ ≤ q n := hqn

/-- **Corollary 16 (Asymptotic `polylog` form)**: for every `ε > 0`, setting
`t(n) = ⌈(log n)^{2+ε}⌉` yields a `polylog(n)`-depth family of randomized decision trees that is
eventually `(q(n), ε'(n))`-classical-faux-deterministic for `FIND1_n` with quasi-polynomial `q`
and negligible `ε'`. -/
theorem cor_16_polylog {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ → ℕ) (𝒯 : ∀ (n : ℕ) [NeZero n], RandDTree (Fin n) Bool (Fin n)) (q ε' : ℕ → ℝ),
      IsPolyLog t ∧ (∀ (n : ℕ) [NeZero n], (𝒯 n).maxDepth ≤ t n) ∧
      IsQuasiPolyLower q ∧ IsNegligible ε' ∧
      ∀ᶠ n in Filter.atTop, ∀ (_hn : NeZero n), IsFauxDet (findOneRel n) (q n) (ε' n) (𝒯 n) := by
  classical
  obtain ⟨t₀, _, ht₀⟩ := cor_16
  let t : ℕ → ℕ := fun n => Nat.ceil ((Real.log (n : ℝ)) ^ (2 + ε))
  let 𝒯 : ∀ (n : ℕ) [NeZero n], RandDTree (Fin n) Bool (Fin n) := fun n _ =>
    if h : t₀ ≤ t n then Classical.choose (ht₀ n (t n) h) else RandDTree.ofDTree (DTree.leaf 0)
  let q : ℕ → ℝ := fun n => (2 : ℝ) ^ (Real.sqrt (t n : ℝ) / 4)
  let ε' : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(Real.sqrt (t n : ℝ) / 4))
  have hlog_ge_one : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (Real.exp 1) + 1, fun n hn => ?_⟩
    have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (Real.exp 1) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have ht_polylog : IsPolyLog t := by
    rw [isPolyLog_iff]; refine ⟨2, Nat.ceil (2 + ε), by norm_num, ?_⟩
    filter_upwards [hlog_ge_one] with n hn
    have hpow_le : (Real.log (n : ℝ)) ^ (2 + ε) ≤ (Real.log (n : ℝ)) ^ (Nat.ceil (2 + ε) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil _)
    have hceil : (t n : ℝ) < (Real.log (n : ℝ)) ^ (2 + ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (Nat.ceil (2 + ε)) := one_le_pow₀ hn
    rw [Real.rpow_natCast] at hpow_le; linarith
  have hdepth : ∀ (n : ℕ) [NeZero n], (𝒯 n).maxDepth ≤ t n := by
    intro n _; dsimp only [𝒯]; split_ifs with h
    · exact (Classical.choose_spec (ht₀ n (t n) h)).1
    · simp [RandDTree.maxDepth_ofDTree]
  have hsqrt_t : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (1 + ε / 2) ≤ Real.sqrt (t n : ℝ) := by
    filter_upwards [hlog_ge_one] with n hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hsq : ((Real.log (n : ℝ)) ^ (1 + ε / 2)) ^ 2 ≤ (t n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
      have hmul : (1 + ε / 2) * ((2 : ℕ) : ℝ) = 2 + ε := by push_cast; ring
      rw [hmul]; exact Nat.le_ceil _
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ (1 + ε / 2))]
    exact Real.sqrt_le_sqrt hsq
  have hq_quasi : IsQuasiPolyLower q := by
    rw [isQuasiPolyLower_iff]; refine ⟨ε / 2, 1 / 4, by linarith, by norm_num, ?_⟩
    filter_upwards [hsqrt_t] with n hn
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht_tendsto : Filter.Tendsto t Filter.atTop Filter.atTop := by
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hrpow_atTop := (tendsto_rpow_atTop (by linarith : 0 < 2 + ε)).comp hlog_atTop
    rw [Filter.tendsto_atTop_atTop] at hrpow_atTop ⊢
    intro b; obtain ⟨N, hN⟩ := hrpow_atTop (b : ℝ)
    exact ⟨N, fun n hn => Nat.cast_le.mp ((hN n hn).trans (Nat.le_ceil _))⟩
  have hε_neg : IsNegligible ε' := by
    rw [isNegligible_iff]; intro c
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhalf_atTop := (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp hlog_atTop
    have hbig := hhalf_atTop.eventually_ge_atTop (4 * ((c : ℝ) / Real.log 2))
    have hn_pos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (n : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => by exact_mod_cast hn⟩
    filter_upwards [hlog_ge_one, hsqrt_t, hbig, hn_pos] with n hlog1 hsq hge hn0
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hexp_ge : ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤ Real.sqrt (t n : ℝ) / 4 := by
      have h1 : 4 * ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤
          (Real.log (n : ℝ)) ^ (ε / 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hge hlog0
      have h2 : (Real.log (n : ℝ)) ^ (ε / 2) * Real.log (n : ℝ) =
          (Real.log (n : ℝ)) ^ (1 + ε / 2) := by
        conv_rhs => rw [add_comm, Real.rpow_add (by linarith), Real.rpow_one]
      linarith
    have hle1 : ε' n ≤ (2 : ℝ) ^ (-(((c : ℝ) / Real.log 2) * Real.log (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hrhs : (2 : ℝ) ^ (-(((c : ℝ) / Real.log 2) * Real.log (n : ℝ))) =
        (n : ℝ) ^ (-(c : ℤ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hmul : Real.log 2 * -((c : ℝ) / Real.log 2 * Real.log (n : ℝ)) =
          Real.log (n : ℝ) * ((-(c : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [hmul, ← Real.rpow_def_of_pos hn0, Real.rpow_intCast]
    exact hle1.trans_eq hrhs
  refine ⟨t, 𝒯, q, ε', ht_polylog, hdepth, hq_quasi, hε_neg, ?_⟩
  filter_upwards [ht_tendsto.eventually_ge_atTop t₀] with n ht _hn
  dsimp only [𝒯]; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (ht₀ n (t n) ht)).2

/-- **Corollary 16 (`FauxP` form for `FIND1_n`)**: there exists a `polylog(n)`-depth family of
randomized decision trees for `FIND1_n` (`n ≥ 1`) that is `(p(n), negl(n))`-classical-faux-
deterministic for every polynomial `p`. -/
theorem cor_16_inFauxP :
    ∃ (d : ℕ → ℕ) (𝒯 : ∀ (n : ℕ) [NeZero n], RandDTree (Fin n) Bool (Fin n)),
      IsPolyLog d ∧ (∀ (n : ℕ) [NeZero n], (𝒯 n).maxDepth ≤ d n) ∧
      ∀ p : ℕ → ℝ, IsPoly p →
        ∃ ε : ℕ → ℝ, IsNegligible ε ∧
          ∀ᶠ n in Filter.atTop, ∀ (_hn : NeZero n), IsFauxDet (findOneRel n) (p n) (ε n) (𝒯 n) := by
  obtain ⟨d, 𝒯, q, ε', hd, hdep, hq, hε, hcl⟩ := cor_16_polylog (by norm_num : (0 : ℝ) < 1)
  have hsup := isSuperPoly_iff.mp (poly_eventually_le_quasiPoly hq)
  refine ⟨d, 𝒯, hd, hdep, fun p hp => ⟨ε', hε, ?_⟩⟩
  filter_upwards [hsup p hp, hcl] with n hpn hcn hn
  exact isFauxDet_mono (hcn hn) hpn le_rfl

/-- Optional-output `FIND1_n` search family defined for all `n : ℕ` (including `n = 0`, where the
domain is empty and `Option (Fin 0)` is inhabited by `none`). -/
@[nolint defsWithUnderscore]
def findOneOptRel : SearchFamily (fun n => Option (Fin n)) :=
  fun n x o => ∃ i : Fin n, o = some i ∧ findOneRel n x i

lemma findOneOptRel_iff {n : ℕ} {x : BitString n} {o : Option (Fin n)} :
    findOneOptRel n x o ↔ ∃ i : Fin n, o = some i ∧ findOneRel n x i :=
  Iff.rfl

private def mapOutputDTree {I A O₁ O₂ : Type*} (g : O₁ → O₂) :
    DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (g o)
  | .node i k => .node i (fun a => mapOutputDTree g (k a))

private lemma eval_mapOutputDTree {I A O₁ O₂ : Type*} (g : O₁ → O₂)
    (T : DTree I A O₁) (x : I → A) : (mapOutputDTree g T).eval x = g (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | node i _ ih => exact ih (x i)

private lemma depth_mapOutputDTree {I A O₁ O₂ : Type*} [Fintype A] (g : O₁ → O₂)
    (T : DTree I A O₁) : (mapOutputDTree g T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node i k ih => simp [mapOutputDTree, DTree.depth_node, ih]

private def pullbackAdv {I O₁ O₂ : Type*} (g : O₁ → O₂) : DTree I O₂ I → DTree I O₁ I
  | .leaf x => .leaf x
  | .node x k => .node x (fun y => pullbackAdv g (k (g y)))

private lemma eval_pullbackAdv {I O₁ O₂ : Type*} (g : O₁ → O₂)
    (A : DTree I O₂ I) (f : I → O₁) : (pullbackAdv g A).eval f = A.eval (g ∘ f) := by
  induction A with
  | leaf _ => rfl
  | node x _ ih => exact ih (g (f x))

private lemma cost_pullbackAdv {I O₁ O₂ : Type*} (g : O₁ → O₂)
    (A : DTree I O₂ I) (f : I → O₁) : (pullbackAdv g A).cost f = A.cost (g ∘ f) := by
  induction A with
  | leaf _ => rfl
  | node x k ih => simp [pullbackAdv, DTree.cost_node, ih]

private lemma queriesInDom_pullbackAdv {n : ℕ}
    (A : DTree (BitString n) (Option (Fin n)) (BitString n))
    (hdom : AdversaryQueriesInDom (findOneOptRel n) A) :
    AdversaryQueriesInDom (findOneRel n) (pullbackAdv some A) := by
  induction hdom with
  | leaf x => exact .leaf x
  | node x hx k _ ih =>
    refine .node x ?_ _ (fun y => ih (some y))
    rw [mem_dom_iff] at hx ⊢
    obtain ⟨_, i, rfl, hi⟩ := hx; exact ⟨i, hi⟩

/-- `findOneOptRel` belongs to `FauxP` for all `n : ℕ`. -/
theorem findOneOptRel_inFauxP : InFauxP findOneOptRel := by
  classical
  obtain ⟨d, 𝒯₀, hd, hdep, hcl⟩ := cor_16_inFauxP
  let 𝒯 : ∀ n, RandDTree (Fin n) Bool (Option (Fin n)) := fun n =>
    match n with
    | 0 => RandDTree.ofDTree (DTree.leaf none)
    | k + 1 =>
      let _ : NeZero (k + 1) := ⟨by omega⟩
      { dist := PMF.map (mapOutputDTree some) (𝒯₀ (k + 1)).dist
        bddDepth := by
          refine ⟨(𝒯₀ (k + 1)).maxDepth, ?_⟩
          rintro _ ⟨T, hT, rfl⟩
          rw [PMF.support_map] at hT
          obtain ⟨T', hT', rfl⟩ := hT
          rw [depth_mapOutputDTree]
          exact (RandDTree.maxDepth_le_iff _).mp le_rfl T' hT' }
  refine inFauxP_iff.mpr ⟨d, 𝒯, hd, fun n => ?_, fun p hp => ?_⟩
  · cases n with
    | zero => simp [𝒯, RandDTree.maxDepth_ofDTree]
    | succ k =>
      let _ : NeZero (k + 1) := ⟨by omega⟩
      have hle : (𝒯 (k + 1)).maxDepth ≤ (𝒯₀ (k + 1)).maxDepth := by
        rw [RandDTree.maxDepth_le_iff]
        intro T hT
        change T ∈ (PMF.map (mapOutputDTree some) (𝒯₀ (k + 1)).dist).support at hT
        rw [PMF.support_map] at hT
        obtain ⟨T', hT', rfl⟩ := hT
        rw [depth_mapOutputDTree]
        exact (RandDTree.maxDepth_le_iff _).mp le_rfl T' hT'
      exact hle.trans (hdep (k + 1))
  · obtain ⟨ε, hε_negl, hε_ev⟩ := hcl p hp
    refine ⟨ε, hε_negl, ?_⟩
    filter_upwards [hε_ev, Filter.eventually_ge_atTop 1] with n hn hn1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let _ : NeZero (k + 1) := ⟨by omega⟩
    have hfx := hn ⟨by omega⟩
    rw [isFauxDet_iff]; intro A hdom hcost
    let A' : DTree (BitString (k + 1)) (Fin (k + 1)) (BitString (k + 1)) := pullbackAdv some A
    have hdom' : AdversaryQueriesInDom (findOneRel (k + 1)) A' := queriesInDom_pullbackAdv A hdom
    have hcost' : ∀ f : BitString (k + 1) → Fin (k + 1), (A'.cost f : ℝ) < p (k + 1) :=
      fun f => by simpa [A', cost_pullbackAdv] using hcost (some ∘ f)
    have hle := isFauxDet_iff.mp hfx A' hdom' hcost'
    have hprob : advSuccessProb (findOneOptRel (k + 1)) (𝒯 (k + 1)) A ≤
        advSuccessProb (findOneRel (k + 1)) (𝒯₀ (k + 1)) A' := by
      rw [advSuccessProb_eq, advSuccessProb_eq]
      change ((PMF.map (mapOutputDTree some) (𝒯₀ (k + 1)).dist).toOuterMeasure _).toReal ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (by
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          (((𝒯₀ (k + 1)).dist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
            (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]))) ?_
      refine (𝒯₀ (k + 1)).dist.toOuterMeasure.mono fun T hT => ?_
      rw [Set.mem_preimage, Set.mem_ofPred_eq, isAdversarialInput_iff] at hT
      rw [Set.mem_ofPred_eq, isAdversarialInput_iff]
      have heval : A.eval (mapOutputDTree some T).eval = A'.eval T.eval := by
        rw [eval_pullbackAdv]; congr 1; funext x; exact eval_mapOutputDTree some T x
      rw [heval] at hT
      refine ⟨?_, fun hok => hT.2 ?_⟩
      · rw [mem_dom_iff] at hT ⊢
        obtain ⟨_, i, rfl, hi⟩ := hT.1; exact ⟨i, hi⟩
      · refine ⟨T.eval (A'.eval T.eval), eval_mapOutputDTree some T _, hok⟩
    exact hprob.trans hle

end Papers.lipics_ccc_2026_39

end
