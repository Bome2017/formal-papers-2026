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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Security of the Tree of ORs Construction

This module formalizes Section 3.3 (Algorithm 1, Claim 18, Claim 19, Theorem 17, and Corollary 20)
of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `simTreeNode`, `simTreeLeaf`, `simTreeEval`: leaf-based partial simulation `T^k` of the Tree of
  ORs (Algorithm 1).
- `simOracleTable`, `hybridState`, `hybridSuccessProb`: simulated XOR oracle `O^{T^k}`, hybrid
  quantum state `|ψ_t^k⟩`, and hybrid adversarial measurement probability.

## Main results

- `simTreeEval_congr_prefix`, `simTreeEval_eq_evalTreeOfORs`: prefix dependence and exactness of
  the partial simulation `T^k`.
- `hybridState_zero`, `norm_hybridState`, `hybridState_eq_of_le`, `hybridState_congr_prefix`,
  `norm_hybridState_succ_sub`, `norm_valueOracle_sub_sq_le`: structural and norm-distance bounds
  for hybrid quantum states.
- `claim_18_i`, `claim_18_ii`: Claim 18(i)–(ii), bounding the average Euclidean distance between
  adjacent and endpoint hybrid states.
- `claim_19`: Claim 19, bounding the average adversarial success probability in the fully simulated
  hybrid state `|ψ_q^q⟩`.
- `theorem_17`: Theorem 17, establishing `(2^d - 1, √d · 2^{d + 2 - w/2})`-quantum faux
  determinism for `treeOfORsDist n w d hw` in depth at most `w * d`.
- `cor_20`, `cor_20_polylog`: Corollary 20, obtaining explicit `(2^{√t/8}, 2^{-√t/8})`-quantum
  faux determinism in depth `≤ t` and the resulting quasi-polynomial quantum security in
  `polylog(n)` queries (`(log n)^{2+ε}`).
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString Cslib.Quantum QueryComplexity

/-! ### Private algebraic and combinatorial helpers -/

private lemma bernoulli_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x * x := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith

private lemma runValue_zero {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x : ι → α) :
    runValue step U ψ₀ x 0 = U 0 ψ₀ :=
  rfl

private lemma runValue_succ {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x : ι → α) (t : ℕ) :
    runValue step U ψ₀ x (t + 1) =
      U (t + 1) (valueOracle step x (runValue step U ψ₀ x t)) :=
  rfl

private lemma pow_two_ge_add_sixteen {k : ℕ} (hk : 5 ≤ k) : k + 16 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-! ### Algorithm 1: Partial simulation `T^k`, simulated oracle `O^{T^k}`, and `|ψ_t^k⟩` -/

/-- Vertex reached after `r ≤ d` steps of the partial simulation `T^k` (Algorithm 1): at internal
node `z`, branch on `blockEval cfg z x` if `((internalEquiv d).symm z).1 < k`, else branch left
(`true`). -/
@[nolint defsWithUnderscore]
noncomputable def simTreeNode {n w d : ℕ} (k : ℕ) (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : (r : ℕ) → r ≤ d → { z : TreeLabel d // z.len.1 = r }
  | 0, _ => ⟨TreeLabel.root d, TreeLabel.len_root d⟩
  | r + 1, hr =>
    let prev := simTreeNode k cfg x r (Nat.le_of_succ_le hr)
    let z : InternalLabel d := ⟨prev.1, by rw [prev.2]; exact hr⟩
    let b := if ((internalEquiv d).symm z).1 < k then blockEval cfg z x else true
    ⟨z.child b, by rw [InternalLabel.len_child]; exact congrArg (· + 1) prev.2⟩

/-- Leaf reached by the partial simulation `T^k` on input `x` (Algorithm 1). -/
@[nolint defsWithUnderscore]
noncomputable def simTreeLeaf {n w d : ℕ} (k : ℕ) (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : LeafLabel d :=
  simTreeNode k cfg x d le_rfl

/-- Leaf-based evaluation of the partial simulation `T^k` on input `x` (Algorithm 1): at leaf
`l`, let `j := (leafEquiv d).symm l`; if `j.1 < k` and `j.1 < 2 ^ d - 1` and
`blockEval cfg (nthInternal ⟨j.1, _⟩) x = true`, return the minimum `1`-index in that block,
else `0`. -/
@[nolint defsWithUnderscore]
noncomputable def simTreeEval {n w d : ℕ} [NeZero n] (k : ℕ) (cfg : TreeOfORsConfig n w d)
    (x : BitString n) : Fin n :=
  let j := (leafEquiv d).symm (simTreeLeaf k cfg x)
  if hj : j.1 < k ∧ j.1 < 2 ^ d - 1 then
    let z := nthInternal ⟨j.1, hj.2⟩
    let S := (cfg z).1.filter (fun i => x i = true)
    if hS : S.Nonempty then S.min' hS else 0
  else 0

private lemma simTreeNode_congr_prefix {n w d : ℕ} {k : ℕ}
    {cfg₁ cfg₂ : TreeOfORsConfig n w d}
    (h : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j))
    (x : BitString n) :
    ∀ (r : ℕ) (hr : r ≤ d), simTreeNode k cfg₁ x r hr = simTreeNode k cfg₂ x r hr
  | 0, _ => rfl
  | r + 1, hr => by
    have ih := simTreeNode_congr_prefix h x r (Nat.le_of_succ_le hr)
    unfold simTreeNode
    dsimp only
    have hbranch : ∀ (z₁ z₂ : InternalLabel d), z₁ = z₂ →
        (if ((internalEquiv d).symm z₁).1 < k then blockEval cfg₁ z₁ x else true) =
        (if ((internalEquiv d).symm z₂).1 < k then blockEval cfg₂ z₂ x else true) := by
      rintro z₁ _ rfl
      split_ifs with hz
      · have hcfg : cfg₁ z₁ = cfg₂ z₁ := by
          rw [← nthInternal_symm_eq z₁]
          exact h _ hz
        rw [Bool.eq_iff_iff, blockEval_eq_true_iff, blockEval_eq_true_iff, hcfg]
      · rfl
    have hz_eq : (⟨(simTreeNode k cfg₁ x r (Nat.le_of_succ_le hr)).1,
          by rw [(simTreeNode k cfg₁ x r _).2]; exact hr⟩ : InternalLabel d) =
        ⟨(simTreeNode k cfg₂ x r (Nat.le_of_succ_le hr)).1,
          by rw [(simTreeNode k cfg₂ x r _).2]; exact hr⟩ :=
      Subtype.ext (congrArg (fun p : { z : TreeLabel d // z.len.1 = r } => p.1) ih)
    have hb := hbranch _ _ hz_eq
    exact Subtype.ext (congrArg₂ InternalLabel.child hz_eq hb)

/-- `simTreeEval k cfg x` depends only on the first `k` internal blocks `B_0, …, B_{k-1}`. -/
theorem simTreeEval_congr_prefix {n w d : ℕ} [NeZero n] {k : ℕ}
    {cfg₁ cfg₂ : TreeOfORsConfig n w d}
    (h : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j))
    (x : BitString n) :
    simTreeEval k cfg₁ x = simTreeEval k cfg₂ x := by
  have hleaf : simTreeLeaf k cfg₁ x = simTreeLeaf k cfg₂ x :=
    simTreeNode_congr_prefix h x d le_rfl
  have pick_eq : ∀ (B₁ B₂ : BlockChoice n w), B₁ = B₂ →
      (let S₁ := B₁.1.filter (fun i => x i = true)
       if hS₁ : S₁.Nonempty then S₁.min' hS₁ else 0) =
      (let S₂ := B₂.1.filter (fun i => x i = true)
       if hS₂ : S₂.Nonempty then S₂.min' hS₂ else 0) := by
    rintro _ _ rfl; rfl
  unfold simTreeEval
  have step : ∀ (l₁ l₂ : LeafLabel d), l₁ = l₂ →
      (let j := (leafEquiv d).symm l₁
       if hj : j.1 < k ∧ j.1 < 2 ^ d - 1 then
         let z := nthInternal ⟨j.1, hj.2⟩
         let S := (cfg₁ z).1.filter (fun i => x i = true)
         if hS : S.Nonempty then S.min' hS else 0
       else 0) =
      (let j := (leafEquiv d).symm l₂
       if hj : j.1 < k ∧ j.1 < 2 ^ d - 1 then
         let z := nthInternal ⟨j.1, hj.2⟩
         let S := (cfg₂ z).1.filter (fun i => x i = true)
         if hS : S.Nonempty then S.min' hS else 0
       else 0) := by
    rintro l _ rfl
    dsimp only
    by_cases hj : ((leafEquiv d).symm l).1 < k ∧ ((leafEquiv d).symm l).1 < 2 ^ d - 1
    · rw [dite_eq_left hj, dite_eq_left hj]
      exact pick_eq _ _ (h ⟨((leafEquiv d).symm l).1, hj.2⟩ hj.1)
    · rw [dite_eq_right hj, dite_eq_right hj]
  exact step _ _ hleaf

private lemma simTreeNode_eq_reachedNode {n w d : ℕ} {k : ℕ}
    (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (hidx : (reachedLeafIdx cfg x).1 < k) :
    ∀ (r : ℕ) (hr : r ≤ d),
      (simTreeNode k cfg x r hr).1 = (reachedNode cfg x r hr).1
  | 0, _ => rfl
  | r + 1, hr => by
    have ih := simTreeNode_eq_reachedNode cfg x hidx r (Nat.le_of_succ_le hr)
    unfold simTreeNode
    rw [reachedNode_succ]
    dsimp only
    have hz_eq : (⟨(simTreeNode k cfg x r (Nat.le_of_succ_le hr)).1,
          by rw [(simTreeNode k cfg x r _).2]; exact hr⟩ : InternalLabel d) =
        ⟨(reachedNode cfg x r (Nat.le_of_succ_le hr)).1,
          by rw [(reachedNode cfg x r _).2]; exact hr⟩ :=
      Subtype.ext ih
    rw [hz_eq]
    congr 1
    let z : InternalLabel d := ⟨(reachedNode cfg x r (Nat.le_of_succ_le hr)).1,
      by rw [(reachedNode cfg x r _).2]; exact hr⟩
    by_cases hzk : ((internalEquiv d).symm z).1 < k
    · simp only [z, hzk, ↓reduceIte]
    · simp only [z, hzk, ↓reduceIte]
      by_contra hfalse
      have hbf : blockEval cfg z x = false := Bool.eq_false_iff.mpr (fun ht => hfalse ht.symm)
      have htake : z.1 = (reachedLeaf cfg x).1.take r
          (by rw [(reachedLeaf cfg x).2]; exact Nat.le_of_succ_le hr) :=
        reachedNode_eq_take cfg x (Nat.le_of_succ_le hr) le_rfl
      have hlen_z : z.1.len.1 = r := (reachedNode cfg x r (Nat.le_of_succ_le hr)).2
      have hlt_label : z.1 < (reachedLeaf cfg x).1 := by
        rw [TreeLabel.lt_iff_lex]
        refine ⟨⟨r, hr⟩, fun j hj => ?_, ?_⟩
        · have hjr : j.1 < r := hj
          rw [TreeLabel.symAt_of_lt z.1 (by rw [hlen_z]; exact hjr),
            TreeLabel.symAt_of_lt (reachedLeaf cfg x).1 (by rw [(reachedLeaf cfg x).2]; omega),
            htake, TreeLabel.bits_take, ite_eq_left_iff.mpr fun hc => (hc hjr).elim]
        · rw [TreeLabel.symAt_of_ge z.1 (by rw [hlen_z]),
            TreeLabel.symAt_of_lt (reachedLeaf cfg x).1 (by rw [(reachedLeaf cfg x).2]; exact hr)]
          have hbit : (reachedLeaf cfg x).1.bits ⟨r, hr⟩ = false := by
            rw [reachedLeaf_bit_eq_blockEval cfg x hr]
            have hz' : (⟨(reachedLeaf cfg x).1.take r
                (by rw [(reachedLeaf cfg x).2]; exact Nat.le_of_succ_le hr), by simp; omega⟩ :
                InternalLabel d) = z := Subtype.ext htake.symm
            rw [hz']
            exact hbf
          rw [hbit, TreeSym.ofBool_false]
          exact TreeSym.star_lt_zero
      have hrank_lt : (inOrderRank d z.1).1 < (inOrderRank d (reachedLeaf cfg x).1).1 :=
        (inOrderRank d).lt_iff_lt.mpr hlt_label
      have hrank1 : (inOrderRank d z.1).1 = 2 * ((internalEquiv d).symm z).1 + 1 := by
        conv_lhs => rw [← nthInternal_symm_eq z]
        exact inOrderRank_nthInternal _
      have hrank2 : (inOrderRank d (reachedLeaf cfg x).1).1 = 2 * (reachedLeafIdx cfg x).1 := by
        conv_lhs => rw [← nthLeaf_reachedLeafIdx cfg x]
        exact inOrderRank_nthLeaf _
      rw [hrank1, hrank2] at hrank_lt
      omega

/-- Agreement of the partial simulation `T^k` with `evalTreeOfORs`: whenever `k ≤ 2 ^ d - 1` and
`(reachedLeafIdx cfg x).1 < k`, `simTreeEval k cfg x = evalTreeOfORs cfg x`. -/
theorem simTreeEval_eq_evalTreeOfORs {n w d : ℕ} [NeZero n] {k : ℕ}
    (hk : k ≤ 2 ^ d - 1) (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (hidx : (reachedLeafIdx cfg x).1 < k) :
    simTreeEval k cfg x = evalTreeOfORs cfg x := by
  have hleaf : simTreeLeaf k cfg x = reachedLeaf cfg x :=
    Subtype.ext (simTreeNode_eq_reachedNode cfg x hidx d le_rfl)
  have hlt : (reachedLeafIdx cfg x).1 < 2 ^ d - 1 := lt_of_lt_of_le hidx hk
  have hj_eq : (leafEquiv d).symm (reachedLeaf cfg x) = reachedLeafIdx cfg x := by
    rw [← nthLeaf_reachedLeafIdx cfg x, ← leafEquiv_apply, (leafEquiv d).symm_apply_apply]
  have hne : ((cfg (nthInternal ⟨(reachedLeafIdx cfg x).1, hlt⟩)).1.filter
      (fun i => x i = true)).Nonempty := by
    obtain ⟨i, hi, hxi⟩ := (blockEval_eq_true_iff cfg _ x).mp
      (reachedLeaf_successor_spec cfg x hlt).2.1
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  rw [evalTreeOfORs_of_lt cfg x hlt hne]
  unfold simTreeEval
  have step : ∀ j₀ : Fin (2 ^ d), j₀ = reachedLeafIdx cfg x →
      (if hj : j₀.1 < k ∧ j₀.1 < 2 ^ d - 1 then
        let z := nthInternal ⟨j₀.1, hj.2⟩
        let S := (cfg z).1.filter (fun i => x i = true)
        if hS : S.Nonempty then S.min' hS else 0
      else 0) =
      ((cfg (nthInternal ⟨(reachedLeafIdx cfg x).1, hlt⟩)).1.filter
        (fun i => x i = true)).min' hne := by
    rintro _ rfl
    simp only [hidx, hlt, and_self, ↓reduceDIte, hne]
  exact step _ (by rw [hleaf, hj_eq])

/-- Classical oracle table for the partial simulation `T^k` on promise `dom(FIND1_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def simOracleTable {n w d b : ℕ} [NeZero n] (enc : Fin n → XorReg b)
    (k : ℕ) (cfg : TreeOfORsConfig n w d) (x : BitString n) : XorReg b :=
  by classical exact if x ∈ (findOneRel n).dom then enc (simTreeEval k cfg x) else 0

private lemma simOracleTable_eq_of_lt {n w d b : ℕ} [NeZero n] (enc : Fin n → XorReg b)
    {k : ℕ} (hk : k ≤ 2 ^ d - 1) (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (hidx : (reachedLeafIdx cfg x).1 < k) :
    simOracleTable enc k cfg x = oracleTable (findOneRel n) enc (toDTree cfg) x := by
  classical
  unfold simOracleTable
  split_ifs with hx
  · rw [oracleTable_of_mem hx, simTreeEval_eq_evalTreeOfORs hk cfg x hidx, eval_toDTree]
  · rw [oracleTable_of_not_mem hx]

private lemma simOracleTable_congr_prefix {n w d b : ℕ} [NeZero n] (enc : Fin n → XorReg b)
    {k : ℕ} {cfg₁ cfg₂ : TreeOfORsConfig n w d}
    (h : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j))
    (x : BitString n) :
    simOracleTable enc k cfg₁ x = simOracleTable enc k cfg₂ x := by
  classical
  unfold simOracleTable
  rw [simTreeEval_congr_prefix h x]

/-- Hybrid quantum state `|ψ_t^k⟩` after `t` queries (Algorithm 1): matches `runValue` at `t = 0`,
and at step `s → s + 1` queries `simOracleTable enc (s + 1) cfg` if `s < k`, else the real oracle
`oracleTable (findOneRel n) enc (toDTree cfg)`, followed by `𝒬.unitary (s + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def hybridState {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d)
    (k : ℕ) : ℕ → ValueState (BitString n) (XorReg b) W
  | 0 => 𝒬.unitary 0 𝒬.init
  | t + 1 =>
    let tbl := if t < k then simOracleTable enc (t + 1) cfg
      else oracleTable (findOneRel n) enc (toDTree cfg)
    𝒬.unitary (t + 1) (valueOracle (addStep (V := XorReg b)) tbl (hybridState enc 𝒬 cfg k t))

private lemma hybridState_zero_aux {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d) :
    ∀ t : ℕ, hybridState enc 𝒬 cfg 0 t =
      runValue (addStep (V := XorReg b)) 𝒬.unitary 𝒬.init
        (oracleTable (findOneRel n) enc (toDTree cfg)) t
  | 0 => rfl
  | t + 1 => by
    rw [hybridState, runValue_succ, hybridState_zero_aux enc 𝒬 cfg t]
    simp

/-- At `k = 0` and `t = q`, `hybridState enc 𝒬 cfg 0 q` coincides identically with the adversary's
real final state `𝒬.finalState (findOneRel n) enc (toDTree cfg)`. -/
theorem hybridState_zero {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d) :
    hybridState enc 𝒬 cfg 0 q = 𝒬.finalState (findOneRel n) enc (toDTree cfg) :=
  hybridState_zero_aux enc 𝒬 cfg q

/-- Every hybrid state `|ψ_t^k⟩` has unit Euclidean norm. -/
theorem norm_hybridState {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d)
    (k : ℕ) : ∀ t : ℕ, ‖hybridState enc 𝒬 cfg k t‖ = 1
  | 0 => by
    rw [hybridState, (𝒬.unitary 0).norm_map, 𝒬.norm_init]
  | t + 1 => by
    rw [hybridState, (𝒬.unitary (t + 1)).norm_map, LinearIsometryEquiv.norm_map,
      norm_hybridState enc 𝒬 cfg k t]

/-- For `t ≤ k`, the hybrid states `|ψ_t^{k+1}⟩` and `|ψ_t^k⟩` coincide identically. -/
theorem hybridState_eq_of_le {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d)
    (k : ℕ) : ∀ {t : ℕ}, t ≤ k →
      hybridState enc 𝒬 cfg (k + 1) t = hybridState enc 𝒬 cfg k t
  | 0, _ => rfl
  | t + 1, ht => by
    have htk : t < k := by omega
    have htk1 : t < k + 1 := by omega
    rw [hybridState, hybridState]
    simp only [htk, htk1, ↓reduceIte]
    rw [hybridState_eq_of_le enc 𝒬 cfg k (Nat.le_of_lt htk)]

/-- For `t ≤ k`, `hybridState enc 𝒬 cfg k t` depends only on the first `k` internal blocks
`B_0, …, B_{k-1}`. -/
theorem hybridState_congr_prefix {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q)
    {cfg₁ cfg₂ : TreeOfORsConfig n w d} {k : ℕ}
    (h : ∀ j : Fin (2 ^ d - 1), j.1 < k → cfg₁ (nthInternal j) = cfg₂ (nthInternal j)) :
    ∀ {t : ℕ}, t ≤ k → hybridState enc 𝒬 cfg₁ k t = hybridState enc 𝒬 cfg₂ k t
  | 0, _ => rfl
  | t + 1, ht => by
    have htk : t < k := by omega
    rw [hybridState, hybridState]
    simp only [htk, ↓reduceIte]
    have htbl : simOracleTable enc (t + 1) cfg₁ = simOracleTable enc (t + 1) cfg₂ :=
      funext fun x => simOracleTable_congr_prefix enc (fun j hj => h j (by omega)) x
    rw [htbl, hybridState_congr_prefix enc 𝒬 h (Nat.le_of_lt htk)]

private lemma norm_hybridState_succ_sub_aux {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d)
    (k : ℕ) : ∀ t : ℕ, k + 1 ≤ t →
      ‖hybridState enc 𝒬 cfg (k + 1) t - hybridState enc 𝒬 cfg k t‖ =
        ‖valueOracle (addStep (V := XorReg b)) (simOracleTable enc (k + 1) cfg)
            (hybridState enc 𝒬 cfg k k) -
          valueOracle (addStep (V := XorReg b)) (oracleTable (findOneRel n) enc (toDTree cfg))
            (hybridState enc 𝒬 cfg k k)‖
  | 0, ht => (Nat.not_succ_le_zero k ht).elim
  | t + 1, ht => by
    by_cases heq : t = k
    · subst heq
      rw [hybridState, hybridState]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl]
      rw [hybridState_eq_of_le enc 𝒬 cfg t le_rfl, ← (𝒬.unitary (t + 1)).map_sub,
        (𝒬.unitary (t + 1)).norm_map]
    · have hle : k + 1 ≤ t := by omega
      have hntk : ¬ t < k := by omega
      have hntk1 : ¬ t < k + 1 := by omega
      rw [hybridState, hybridState]
      simp only [hntk, hntk1, ↓reduceIte]
      rw [← (𝒬.unitary (t + 1)).map_sub, (𝒬.unitary (t + 1)).norm_map,
        ← LinearIsometryEquiv.map_sub (valueOracle (addStep (V := XorReg b))
          (oracleTable (findOneRel n) enc (toDTree cfg))),
        LinearIsometryEquiv.norm_map]
      exact norm_hybridState_succ_sub_aux enc 𝒬 cfg k t hle

/-- Unitary invariance of adjacent hybrid state differences: for `k < q`,
`‖|ψ_q^{k+1}⟩ - |ψ_q^k⟩‖ = ‖(O^{T^{k+1}} - O^T) |ψ_k^k⟩‖`. -/
theorem norm_hybridState_succ_sub {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d)
    {k : ℕ} (hk : k < q) :
    ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ =
      ‖valueOracle (addStep (V := XorReg b)) (simOracleTable enc (k + 1) cfg)
          (hybridState enc 𝒬 cfg k k) -
        valueOracle (addStep (V := XorReg b)) (oracleTable (findOneRel n) enc (toDTree cfg))
          (hybridState enc 𝒬 cfg k k)‖ :=
  norm_hybridState_succ_sub_aux enc 𝒬 cfg k q hk

/-- Fiberwise squared-norm bound for the difference of two XOR value-query oracles applied to the
same quantum state `ψ`. -/
theorem norm_valueOracle_sub_sq_le {n b : ℕ} {W : Type*} [Fintype W]
    (f g : BitString n → XorReg b) (ψ : ValueState (BitString n) (XorReg b) W) :
    ‖valueOracle (addStep (V := XorReg b)) f ψ -
        valueOracle (addStep (V := XorReg b)) g ψ‖ ^ 2 ≤
      4 * ∑ x : BitString n,
        if f x ≠ g x then ∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0 := by
  let φ := valueOracle (addStep (V := XorReg b)) f ψ - valueOracle (addStep (V := XorReg b)) g ψ
  have hnorm_φ : ‖φ‖ ^ 2 = ∑ x : BitString n, ∑ w : W, ∑ v : XorReg b, ‖φ.ofLp (x, v, w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hslice : ∀ (x : BitString n) (w : W),
      (∑ v : XorReg b, ‖φ.ofLp (x, v, w)‖ ^ 2) ≤
        4 * (if f x ≠ g x then ∑ v : XorReg b, ‖ψ.ofLp (x, v, w)‖ ^ 2 else 0) := by
    intro x w
    let u : EuclideanSpace ℂ (XorReg b) := WithLp.toLp 2 fun v' => ψ.ofLp (x, v', w)
    have hpt : ∀ v : XorReg b,
        φ.ofLp (x, v, w) = (addStep (f x) u - addStep (g x) u).ofLp v := by
      intro v
      change (valueOracle (addStep (V := XorReg b)) f ψ).ofLp (x, v, w) -
          (valueOracle (addStep (V := XorReg b)) g ψ).ofLp (x, v, w) =
        (addStep (f x) u).ofLp v - (addStep (g x) u).ofLp v
      rw [valueOracle_apply, valueOracle_apply]
    simp_rw [hpt, ← EuclideanSpace.norm_sq_eq]
    by_cases hfg : f x = g x
    · simp [hfg]
    · simp only [ne_eq, hfg, not_false_eq_true, ↓reduceIte]
      have htri : ‖addStep (f x) u - addStep (g x) u‖ ≤ 2 * ‖u‖ := by
        calc ‖addStep (f x) u - addStep (g x) u‖
            ≤ ‖addStep (f x) u‖ + ‖addStep (g x) u‖ := norm_sub_le _ _
          _ = ‖u‖ + ‖u‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          _ = 2 * ‖u‖ := by ring
      have hsq : ‖addStep (f x) u - addStep (g x) u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hu : ‖u‖ ^ 2 = ∑ v : XorReg b, ‖ψ.ofLp (x, v, w)‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq u
      have : (2 * ‖u‖) ^ 2 = 4 * ‖u‖ ^ 2 := by ring
      linarith
  rw [hnorm_φ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsum_w : (∑ w : W, ∑ v : XorReg b, ‖φ.ofLp (x, v, w)‖ ^ 2) ≤
      ∑ w : W, 4 * (if f x ≠ g x then ∑ v : XorReg b, ‖ψ.ofLp (x, v, w)‖ ^ 2 else 0) :=
    Finset.sum_le_sum fun w _ => hslice x w
  refine hsum_w.trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hfg : f x ≠ g x
  · simp_rw [ite_eq_left hfg]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  · simp_rw [ite_eq_right hfg]
    simp only [Finset.sum_const_zero]

/-! ### Prefix-partition infrastructure -/

private noncomputable def prefixOf {n w d : ℕ} (k : Fin (2 ^ d)) (hk : k.1 ≤ 2 ^ d - 1)
    (cfg : TreeOfORsConfig n w d) : Fin k.1 → BlockChoice n w :=
  fun j => cfg (nthInternal ⟨j.1, by omega⟩)

private lemma agreesOnPrefix_iff_prefixOf {n w d : ℕ} {k : Fin (2 ^ d)} (hk : k.1 ≤ 2 ^ d - 1)
    (Bhat : Fin k.1 → BlockChoice n w) (cfg : TreeOfORsConfig n w d) :
    AgreesOnPrefix k Bhat cfg ↔ prefixOf k hk cfg = Bhat := by
  constructor
  · intro h; funext j; exact h j
  · intro h j; exact congrFun h j

private lemma prefix_fiber_nonempty {n w d : ℕ} (hw : w ≤ n) (k : Fin (2 ^ d))
    (hk : k.1 ≤ 2 ^ d - 1) (Bhat : Fin k.1 → BlockChoice n w) :
    ∃ cfg : TreeOfORsConfig n w d, AgreesOnPrefix k Bhat cfg := by
  obtain ⟨B₀⟩ := nonempty_blockChoice hw
  refine ⟨fun z => if hz : ((internalEquiv d).symm z).1 < k.1 then
      Bhat ⟨((internalEquiv d).symm z).1, hz⟩ else B₀, fun j => ?_⟩
  have hsymm : (internalEquiv d).symm (nthInternal ⟨j.1, by omega⟩) = ⟨j.1, by omega⟩ := by
    have h1 := (internalEquiv d).symm_apply_apply ⟨j.1, by omega⟩
    rw [internalEquiv_apply] at h1
    exact h1
  simp [hsymm, j.2]

private lemma sum_over_prefix_fibers {n w d : ℕ} (k : Fin (2 ^ d)) (hk : k.1 ≤ 2 ^ d - 1)
    (f : TreeOfORsConfig n w d → ℝ) :
    by
      classical
      exact (∑ cfg : TreeOfORsConfig n w d, f cfg) =
        ∑ Bhat : Fin k.1 → BlockChoice n w,
          ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k Bhat cfg),
            f cfg := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (TreeOfORsConfig n w d)))
    (t := (Finset.univ : Finset (Fin k.1 → BlockChoice n w)))
    (g := prefixOf k hk) (fun _ _ => Finset.mem_univ _) f
  rw [← hfib]
  refine Finset.sum_congr rfl fun Bhat _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext cfg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (agreesOnPrefix_iff_prefixOf hk Bhat cfg).symm

/-! ### Claim 18 -/

/-- **Claim 18(i)**: For `w ≤ n`, `q < 2 ^ d - 1`, and `k < q`, the average Euclidean distance
between `|ψ_q^{k+1}⟩` and `|ψ_q^k⟩` is at most `√(4d / 2^w)`. -/
theorem claim_18_i {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (hw : w ≤ n) (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q)
    (hq : q < 2 ^ d - 1) {k : ℕ} (hk : k < q) :
    (∑ cfg : TreeOfORsConfig n w d,
        ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) ≤
      Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) := by
  classical
  have hk_lt_pow : k < 2 ^ d := by omega
  have hk1_le : k + 1 ≤ 2 ^ d - 1 := by omega
  let k' : Fin (2 ^ d) := ⟨k, hk_lt_pow⟩
  have hk'_le : k'.1 ≤ 2 ^ d - 1 := by dsimp [k']; omega
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  have hfiber_sq : ∀ Bhat : Fin k'.1 → BlockChoice n w,
      ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k' Bhat cfg),
        ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2 ≤
        (4 * (d : ℝ) / (2 : ℝ) ^ w) *
          ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k' Bhat cfg).card : ℝ) := by
    intro Bhat
    let F := Finset.univ.filter fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k' Bhat cfg
    obtain ⟨cfg₀, hcfg₀⟩ := prefix_fiber_nonempty hw k' hk'_le Bhat
    let ψ := hybridState enc 𝒬 cfg₀ k k
    have hψ_const : ∀ cfg ∈ F, hybridState enc 𝒬 cfg k k = ψ := by
      intro cfg hcfg
      have hagree := (Finset.mem_filter.mp hcfg).2
      refine hybridState_congr_prefix enc 𝒬 (fun j hj => ?_) le_rfl
      have h1 := hagree ⟨j.1, hj⟩
      have h2 := hcfg₀ ⟨j.1, hj⟩
      exact h1.trans h2.symm
    have hpt : ∀ cfg ∈ F,
        ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2 ≤
          4 * ∑ x : BitString n,
            (if x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k then
              ∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0) := by
      intro cfg hcfg
      rw [norm_hybridState_succ_sub enc 𝒬 cfg hk, hψ_const cfg hcfg]
      refine (norm_valueOracle_sub_sq_le _ _ ψ).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
      by_cases hcond : x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k
      · rw [ite_eq_left hcond]
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · have heq : simOracleTable enc (k + 1) cfg x =
            oracleTable (findOneRel n) enc (toDTree cfg) x := by
          by_cases hx : x ∈ (findOneRel n).dom
          · have hle : (reachedLeafIdx cfg x).1 ≤ k := by
              by_contra hnot
              exact hcond ⟨hx, hnot⟩
            exact simOracleTable_eq_of_lt enc hk1_le cfg x (Nat.lt_succ_of_le hle)
          · unfold simOracleTable
            rw [ite_eq_right hx, oracleTable_of_not_mem hx]
        rw [ite_eq_right hcond]
        simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, le_rfl]
    have hsum_le : ∑ cfg ∈ F,
        ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2 ≤
        4 * ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2) *
          ((F.filter fun cfg => x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k).card :
            ℝ) := by
      calc ∑ cfg ∈ F, ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2
          ≤ ∑ cfg ∈ F, 4 * ∑ x : BitString n,
              (if x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k then
                ∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0) :=
            Finset.sum_le_sum hpt
        _ = 4 * ∑ x : BitString n, ∑ cfg ∈ F,
              (if x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k then
                ∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = 4 * ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2) *
              ((F.filter fun cfg =>
                x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, zero_mul, add_zero,
              mul_comm]
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨cfg₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcfg₀⟩⟩)
    have hbad_bound : ∀ x : BitString n,
        ((F.filter fun cfg =>
            x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) ≤
          ((d : ℝ) / (2 : ℝ) ^ w) * (F.card : ℝ) := by
      intro x
      by_cases hx : x ∈ (findOneRel n).dom
      · have hwx : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (NeZero.pos n)).mp hx
        have hl13 := lemma_13 hw hwx k' Bhat
        have hpart : (F.filter fun cfg => (reachedLeafIdx cfg x).1 ≤ k).card +
            (F.filter fun cfg => ¬ (reachedLeafIdx cfg x).1 ≤ k).card = F.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext cfg; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
              fun h => (em _).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
          · exact Finset.disjoint_left.mpr fun _ ha hb =>
              (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
        have hle_eq : (Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
              AgreesOnPrefix k' Bhat cfg ∧ reachedLeafIdx cfg x ≤ k') =
            F.filter (fun cfg => (reachedLeafIdx cfg x).1 ≤ k) := by
          ext cfg
          simp [F, Fin.le_def, k']
        have hbad_eq : (F.filter fun cfg =>
              x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k) =
            F.filter (fun cfg => ¬ (reachedLeafIdx cfg x).1 ≤ k) := by
          ext cfg; simp [hx]
        rw [hbad_eq]
        have hgood_real : ((F.filter fun cfg => (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) ≥
            (1 - (1 / 2 : ℝ) ^ w) ^ d * (F.card : ℝ) := by
          rw [← hle_eq]
          exact (le_div_iff₀ hF_pos).mp hl13
        have hpart_real : ((F.filter fun cfg => (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) +
            ((F.filter fun cfg => ¬ (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) = (F.card : ℝ) := by
          exact_mod_cast hpart
        have hbern : 1 - (d : ℝ) * (1 / 2 : ℝ) ^ w ≤ (1 - (1 / 2 : ℝ) ^ w) ^ d :=
          bernoulli_sub_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) d
        have h1 : ((F.filter fun cfg => ¬ (reachedLeafIdx cfg x).1 ≤ k).card : ℝ) ≤
            (1 - (1 - (1 / 2 : ℝ) ^ w) ^ d) * (F.card : ℝ) := by
          nlinarith
        have h2 : (1 - (1 - (1 / 2 : ℝ) ^ w) ^ d) ≤ (d : ℝ) / (2 : ℝ) ^ w := by
          have hbern' : 1 - (d : ℝ) / (2 : ℝ) ^ w ≤ (1 - (1 / 2 : ℝ) ^ w) ^ d := by
            simpa [div_eq_mul_inv, one_div, inv_pow] using hbern
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hF_pos))
      · have h0 : (F.filter fun cfg =>
            x ∈ (findOneRel n).dom ∧ ¬ (reachedLeafIdx cfg x).1 ≤ k) = ∅ := by
          ext cfg; simp [hx]
        rw [h0, Finset.card_empty, Nat.cast_zero]
        positivity
    have hψ_norm : ∑ x : BitString n, ∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2 = 1 := by
      rw [← Fintype.sum_prod_type (f := fun p : BitString n × (XorReg b × W) => ‖ψ.ofLp p‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, norm_hybridState enc 𝒬 cfg₀ k k, one_pow]
    calc ∑ cfg ∈ F, ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2
        ≤ 4 * ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ.ofLp (x, vw.1, vw.2)‖ ^ 2) *
            (((d : ℝ) / (2 : ℝ) ^ w) * (F.card : ℝ)) := by
          refine hsum_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
            (by norm_num))
          exact mul_le_mul_of_nonneg_left (hbad_bound x)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (4 * (d : ℝ) / (2 : ℝ) ^ w) * (F.card : ℝ) := by
          rw [← Finset.sum_mul, hψ_norm]
          ring
  have htotal_sq : ∑ cfg : TreeOfORsConfig n w d,
      ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2 ≤
      (4 * (d : ℝ) / (2 : ℝ) ^ w) * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    rw [sum_over_prefix_fibers k' hk'_le]
    have h1 : (∑ Bhat : Fin k'.1 → BlockChoice n w,
        ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix k' Bhat cfg),
          ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2) ≤
        ∑ Bhat : Fin k'.1 → BlockChoice n w, (4 * (d : ℝ) / (2 : ℝ) ^ w) *
          ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix k' Bhat cfg).card : ℝ) :=
      Finset.sum_le_sum fun Bhat _ => hfiber_sq Bhat
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hcards := sum_over_prefix_fibers k' hk'_le (fun _ : TreeOfORsConfig n w d => (1 : ℝ))
    simpa using hcards.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TreeOfORsConfig n w d))
    (fun _ => (1 : ℝ))
    (fun cfg => ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hN_pos : (0 : ℝ) < (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsq_avg : ((∑ cfg : TreeOfORsConfig n w d,
      ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ)) ^ 2 ≤ 4 * (d : ℝ) / (2 : ℝ) ^ w := by
    rw [div_pow, div_le_iff₀ (pow_pos hN_pos 2)]
    calc (∑ cfg : TreeOfORsConfig n w d,
          ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) ^ 2
        ≤ (Fintype.card (TreeOfORsConfig n w d) : ℝ) * ∑ cfg : TreeOfORsConfig n w d,
            ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ ^ 2 := hcs
      _ ≤ (Fintype.card (TreeOfORsConfig n w d) : ℝ) *
            ((4 * (d : ℝ) / (2 : ℝ) ^ w) * (Fintype.card (TreeOfORsConfig n w d) : ℝ)) :=
          mul_le_mul_of_nonneg_left htotal_sq (le_of_lt hN_pos)
      _ = 4 * (d : ℝ) / (2 : ℝ) ^ w * (Fintype.card (TreeOfORsConfig n w d) : ℝ) ^ 2 := by ring
  have havg_nonneg : 0 ≤ (∑ cfg : TreeOfORsConfig n w d,
      ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    refine div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (le_of_lt hN_pos)
  rw [← Real.sqrt_sq havg_nonneg]
  exact Real.sqrt_le_sqrt hsq_avg

/-- **Claim 18(ii)**: For `w ≤ n` and `q < 2 ^ d - 1`, the average Euclidean distance between the
fully simulated hybrid state `|ψ_q^q⟩` and the real final state `|ψ_q^0⟩` is at most
`q · √(4d / 2^w)`. -/
theorem claim_18_ii {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (hw : w ≤ n) (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q)
    (hq : q < 2 ^ d - 1) :
    (∑ cfg : TreeOfORsConfig n w d,
        ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) ≤
      (q : ℝ) * Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) := by
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  have hN_pos : (0 : ℝ) < (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have htri : ∀ cfg : TreeOfORsConfig n w d,
      ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ ≤
        ∑ k ∈ Finset.range q, ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖ := by
    intro cfg
    have htele : hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q =
        ∑ k ∈ Finset.range q, (hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q) := by
      rw [Finset.sum_range_sub (fun k => hybridState enc 𝒬 cfg k q)]
    rw [htele]
    exact norm_sum_le _ _
  calc (∑ cfg : TreeOfORsConfig n w d,
        ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ)
      ≤ (∑ cfg : TreeOfORsConfig n w d, ∑ k ∈ Finset.range q,
          ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun cfg _ => htri cfg) (le_of_lt hN_pos)
    _ = ∑ k ∈ Finset.range q,
          (∑ cfg : TreeOfORsConfig n w d,
            ‖hybridState enc 𝒬 cfg (k + 1) q - hybridState enc 𝒬 cfg k q‖) /
          (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _k ∈ Finset.range q, Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) :=
        Finset.sum_le_sum fun k hk => claim_18_i hw enc 𝒬 hq (Finset.mem_range.mp hk)
    _ = (q : ℝ) * Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Claim 19 -/

/-- Adversarial measurement success probability `‖Π₁(T) |ψ_q^q⟩‖²` in the fully simulated hybrid
state `|ψ_q^q⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def hybridSuccessProb {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q) (cfg : TreeOfORsConfig n w d) : ℝ :=
  by classical
  exact ∑ p : BitString n × XorReg b × W,
    if IsAdversarialInput (findOneRel n) (toDTree cfg) p.1 then
      ‖(hybridState enc 𝒬 cfg q q).ofLp p‖ ^ 2
    else 0

private lemma isAdversarialInput_toDTree_implies {n w d : ℕ} [NeZero n]
    (cfg : TreeOfORsConfig n w d) {x : BitString n}
    (hx : IsAdversarialInput (findOneRel n) (toDTree cfg) x) :
    x ∈ (findOneRel n).dom ∧ reachedLeaf cfg x = rightmostLeaf d := by
  have hx' := isAdversarialInput_iff.mp hx
  refine ⟨hx'.1, ?_⟩
  by_contra hne
  have hlt : (reachedLeafIdx cfg x).1 < 2 ^ d - 1 := by
    by_contra hge
    have hlt_last : 2 ^ d - 1 < 2 ^ d := Nat.sub_lt (Nat.one_le_pow d 2 (by omega)) one_pos
    have hidx : reachedLeafIdx cfg x = ⟨2 ^ d - 1, hlt_last⟩ := by
      apply Fin.ext; dsimp only; have := (reachedLeafIdx cfg x).2; omega
    apply hne
    rw [← nthLeaf_reachedLeafIdx, hidx, rightmostLeaf_eq_nthLeaf]
  have hsol := prop_12_findOne_of_lt cfg hx'.1 hlt
  rw [← eval_toDTree] at hsol
  exact hx'.2 hsol

private lemma rightmost_blockEval_last {n w d : ℕ} (hd : 1 ≤ d)
    (cfg : TreeOfORsConfig n w d) (x : BitString n)
    (hx : reachedLeaf cfg x = rightmostLeaf d) :
    blockEval cfg (nthInternal ⟨2 ^ d - 2, by
      have hpow : 2 ≤ 2 ^ d := by
        rw [show d = (d - 1) + 1 by omega, pow_succ]
        have := Nat.one_le_pow (d - 1) 2 (by omega); omega
      omega⟩) x = false := by
  have hpow : 2 ≤ 2 ^ d := by
    rw [show d = (d - 1) + 1 by omega, pow_succ]
    have := Nat.one_le_pow (d - 1) 2 (by omega); omega
  let zlast : InternalLabel d := nthInternal ⟨2 ^ d - 2, by omega⟩
  let z' : InternalLabel d := ⟨(rightmostLeaf d).1.take (d - 1)
    (by rw [(rightmostLeaf d).2]; omega), by simp; omega⟩
  have hz'_max : ∀ z : InternalLabel d, z.1 ≤ z'.1 := by
    intro z
    by_cases heq : ∀ j : Fin d, j.1 < d - 1 → z.1.symAt j = .zero
    · have hge : d - 1 ≤ z.1.len.1 := by
        by_contra hlt
        have hlen_lt : (⟨z.1.len.1, z.2⟩ : Fin d).1 < d - 1 := Nat.lt_of_not_ge hlt
        have h1 : z.1.symAt ⟨z.1.len.1, z.2⟩ = .zero := heq ⟨z.1.len.1, z.2⟩ hlen_lt
        rw [TreeLabel.symAt_of_ge z.1 le_rfl] at h1
        cases h1
      have hlen : z.1.len.1 = d - 1 := by have := z.2; omega
      have hzeq : z.1 = z'.1 := by
        apply TreeLabel.ext (Fin.ext (by simp [z', hlen]))
        funext j
        by_cases hj : j.1 < d - 1
        · have hj1 := heq j hj
          rw [TreeLabel.symAt_of_lt z.1 (by rw [hlen]; exact hj), ← TreeSym.ofBool_false] at hj1
          have hbf := TreeSym.ofBool_injective hj1
          simp [z', rightmostLeaf_bits, hj, hbf]
        · rw [z.1.bits_pad j (by rw [hlen]; omega), z'.1.bits_pad j (by simp [z']; omega)]
      exact le_of_eq hzeq
    · push Not at heq
      let S : Finset (Fin d) :=
        Finset.univ.filter fun j : Fin d => j.1 < d - 1 ∧ z.1.symAt j ≠ .zero
      have hS : S.Nonempty := by
        obtain ⟨j, hj, hne⟩ := heq
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hne⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
      refine le_of_lt (TreeLabel.lt_iff_lex.mpr ⟨j₀, fun k hk => ?_, ?_⟩)
      · have hnot : k ∉ S := fun hkS => not_lt_of_ge (Finset.min'_le S k hkS) hk
        have hlt_d1 : k.1 < d - 1 := lt_trans hk hj₀_mem.2.1
        have hzk : z.1.symAt k = .zero := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_d1, hne⟩)
        rw [hzk, TreeLabel.symAt_of_lt z'.1 (by simp only [z', TreeLabel.len_take]; exact hlt_d1)]
        simp only [z', rightmostLeaf_bits, TreeLabel.bits_take, hlt_d1, ↓reduceIte,
          TreeSym.ofBool_false]
      · rw [TreeLabel.symAt_of_lt z'.1 (by simp only [z', TreeLabel.len_take]; exact hj₀_mem.2.1)]
        simp only [z', rightmostLeaf_bits, TreeLabel.bits_take, ite_self, TreeSym.ofBool_false]
        cases hs : z.1.symAt j₀
        · exact TreeSym.one_lt_zero
        · exact TreeSym.star_lt_zero
        · exact (hj₀_mem.2.2 hs).elim
  have hz_eq : z' = zlast := by
    apply Subtype.ext; apply (inOrderRank d).injective; apply Fin.ext
    have hz'_eq_nth : z' = nthInternal ((internalEquiv d).symm z') :=
      (nthInternal_symm_eq z').symm
    have hle1 : (inOrderRank d zlast.1).1 ≤ (inOrderRank d z'.1).1 :=
      (inOrderRank d).monotone (hz'_max zlast)
    have hle2 : ((internalEquiv d).symm z').1 ≤ 2 ^ d - 2 := by
      have := ((internalEquiv d).symm z').2; omega
    have hle3 : (inOrderRank d z'.1).1 ≤ (inOrderRank d zlast.1).1 := by
      conv_lhs => rw [hz'_eq_nth, inOrderRank_nthInternal]
      rw [inOrderRank_nthInternal]
      change 2 * ((internalEquiv d).symm z').1 + 1 ≤ 2 * (2 ^ d - 2) + 1
      omega
    omega
  have hbit := reachedLeaf_bit_eq_blockEval cfg x (show d - 1 < d by omega)
  have htake_eq :
      (⟨(reachedLeaf cfg x).1.take (d - 1)
          (by rw [(reachedLeaf cfg x).2]; omega), by simp; omega⟩ : InternalLabel d) = z' := by
    apply Subtype.ext; rw [hx]
  have hbit_rm : (reachedLeaf cfg x).1.bits ⟨d - 1, by omega⟩ = false := by
    rw [hx]; rfl
  rw [htake_eq, hz_eq, hbit_rm] at hbit
  exact hbit.symm

/-- **Claim 19**: For `w ≤ n` and `q < 2 ^ d - 1`, the average adversarial success probability in
the fully simulated hybrid state `|ψ_q^q⟩` is at most `(1 / 2) ^ w`. -/
theorem claim_19 {n w d b q : ℕ} {W : Type*} [Fintype W] [NeZero n]
    (hw : w ≤ n) (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q)
    (hq : q < 2 ^ d - 1) :
    (∑ cfg : TreeOfORsConfig n w d, hybridSuccessProb enc 𝒬 cfg) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) ≤
      (1 / 2 : ℝ) ^ w := by
  classical
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; norm_num at hq
  have hpow : 2 ≤ 2 ^ d := by
    rw [show d = (d - 1) + 1 by omega, pow_succ]
    have := Nat.one_le_pow (d - 1) 2 (by omega); omega
  have hq_lt_pow : q < 2 ^ d := by omega
  let q' : Fin (2 ^ d) := ⟨q, hq_lt_pow⟩
  have hq'_le : q'.1 ≤ 2 ^ d - 1 := by dsimp [q']; omega
  let zlast : InternalLabel d := nthInternal ⟨2 ^ d - 2, by omega⟩
  have hzlast_ge : q ≤ ((internalEquiv d).symm zlast).1 := by
    have h1 : (internalEquiv d).symm zlast = ⟨2 ^ d - 2, by omega⟩ := by
      have h := (internalEquiv d).symm_apply_apply ⟨2 ^ d - 2, by omega⟩
      rw [internalEquiv_apply] at h
      exact h
    rw [h1]; dsimp only; omega
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  have hfiber : ∀ Bhat : Fin q'.1 → BlockChoice n w,
      ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix q' Bhat cfg),
        hybridSuccessProb enc 𝒬 cfg ≤
        (1 / 2 : ℝ) ^ w *
          ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix q' Bhat cfg).card : ℝ) := by
    intro Bhat
    let F := Finset.univ.filter fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix q' Bhat cfg
    obtain ⟨cfg₀, hcfg₀⟩ := prefix_fiber_nonempty hw q' hq'_le Bhat
    let ψ' := hybridState enc 𝒬 cfg₀ q q
    have hψ'_const : ∀ cfg ∈ F, hybridState enc 𝒬 cfg q q = ψ' := by
      intro cfg hcfg
      have hagree := (Finset.mem_filter.mp hcfg).2
      refine hybridState_congr_prefix enc 𝒬 (fun j hj => ?_) le_rfl
      exact (hagree ⟨j.1, hj⟩).trans (hcfg₀ ⟨j.1, hj⟩).symm
    have hF_pos : (0 : ℝ) < (F.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨cfg₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcfg₀⟩⟩)
    let S : InternalLabel d → Finset (BlockChoice n w) := fun z =>
      if hz : ((internalEquiv d).symm z).1 < q then {Bhat ⟨((internalEquiv d).symm z).1, hz⟩}
      else Finset.univ
    have hF_pi : F = Fintype.piFinset S := by
      ext cfg
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h z; dsimp only [S]; split_ifs with hz
        · rw [Finset.mem_singleton]
          simpa [nthInternal_symm_eq z] using h ⟨((internalEquiv d).symm z).1, hz⟩
        · exact Finset.mem_univ _
      · intro h j
        have hspec := h (nthInternal ⟨j.1, by omega⟩)
        have hsymm : (internalEquiv d).symm (nthInternal ⟨j.1, by omega⟩) = ⟨j.1, by omega⟩ := by
          have h1 := (internalEquiv d).symm_apply_apply ⟨j.1, by omega⟩
          rw [internalEquiv_apply] at h1; exact h1
        dsimp only [S] at hspec; rw [hsymm] at hspec
        simpa [show j.1 < q from j.2] using hspec
    have hbad_frac : ∀ x : BitString n, x ∈ (findOneRel n).dom →
        ((F.filter fun cfg => blockEval cfg zlast x = false).card : ℝ) ≤
          (1 / 2 : ℝ) ^ w * (F.card : ℝ) := by
      intro x hx
      let badBlocks : Finset (BlockChoice n w) :=
        Finset.univ.filter fun B : BlockChoice n w => ¬ ∃ i ∈ B.1, x i = true
      let goodBlocks : Finset (BlockChoice n w) :=
        Finset.univ.filter fun B : BlockChoice n w => ∃ i ∈ B.1, x i = true
      let S' : InternalLabel d → Finset (BlockChoice n w) := fun z =>
        if z = zlast then badBlocks else S z
      have hbad_pi : F.filter (fun cfg => blockEval cfg zlast x = false) = Fintype.piFinset S' := by
        ext cfg
        simp only [Finset.mem_filter, hF_pi, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hmem, hev⟩ z
          dsimp only [S']
          split_ifs with hz
          · subst hz
            simp only [badBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
            have hfalse := (blockEval_eq_false_iff cfg zlast x).mp hev
            exact fun ⟨i, hi, hxi⟩ => Bool.false_ne_true ((hfalse i hi).symm.trans hxi)
          · exact hmem z
        · intro h
          refine ⟨fun z => ?_, ?_⟩
          · have hz := h z
            dsimp only [S'] at hz
            split_ifs at hz with hzz
            · subst hzz
              dsimp only [S]
              simp [not_lt.mpr hzlast_ge]
            · exact hz
          · have hz := h zlast
            simp only [S', ↓reduceIte, badBlocks, Finset.mem_filter, Finset.mem_univ,
              true_and] at hz
            refine (blockEval_eq_false_iff cfg zlast x).mpr fun i hi => ?_
            exact Bool.eq_false_iff.mpr fun hxi => hz ⟨i, hi, hxi⟩
      have hwx : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (NeZero.pos n)).mp hx
      have hgood_ge := single_block_or_prob_ge hw hwx
      have hpart_b : goodBlocks.card + badBlocks.card = Fintype.card (BlockChoice n w) := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext B; simp only [goodBlocks, badBlocks, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => em _⟩
        · exact Finset.disjoint_left.mpr fun _ ha hb =>
            (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
      have hM_pos : (0 : ℝ) < (Fintype.card (BlockChoice n w) : ℝ) := by
        rw [card_blockChoice]; exact Nat.cast_pos.mpr (Nat.choose_pos hw)
      have hbad_b : (badBlocks.card : ℝ) ≤
          (1 / 2 : ℝ) ^ w * (Fintype.card (BlockChoice n w) : ℝ) := by
        have hpart_r : (goodBlocks.card : ℝ) + (badBlocks.card : ℝ) =
            (Fintype.card (BlockChoice n w) : ℝ) := by exact_mod_cast hpart_b
        have hgood_r : (1 - (1 / 2 : ℝ) ^ w) * (Fintype.card (BlockChoice n w) : ℝ) ≤
            (goodBlocks.card : ℝ) := (le_div_iff₀ hM_pos).mp hgood_ge
        linarith
      have hS_pos : ∀ z : InternalLabel d, 0 < (S z).card := fun z => by
        dsimp only [S]; split_ifs
        · simp
        · rw [Finset.card_univ, card_blockChoice]; exact Nat.choose_pos hw
      have hprod_S : (F.card : ℝ) = ∏ z : InternalLabel d, ((S z).card : ℝ) := by
        rw [hF_pi, Fintype.card_piFinset, Nat.cast_prod]
      have hprod_S' : ((F.filter fun cfg => blockEval cfg zlast x = false).card : ℝ) =
          ∏ z : InternalLabel d, ((S' z).card : ℝ) := by
        rw [hbad_pi, Fintype.card_piFinset, Nat.cast_prod]
      have hSz : (S zlast).card = Fintype.card (BlockChoice n w) := by
        dsimp only [S]; simp [not_lt.mpr hzlast_ge]
      have hS'_eq : (∏ z : InternalLabel d, ((S' z).card : ℝ)) =
          ((badBlocks.card : ℝ) / ((S zlast).card : ℝ)) *
            ∏ z : InternalLabel d, ((S z).card : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun z => ((S z).card : ℝ)) (Finset.mem_univ zlast),
          ← Finset.mul_prod_erase Finset.univ (fun z => ((S' z).card : ℝ)) (Finset.mem_univ zlast)]
        have hrest : (∏ z ∈ Finset.univ.erase zlast, ((S' z).card : ℝ)) =
            ∏ z ∈ Finset.univ.erase zlast, ((S z).card : ℝ) := by
          refine Finset.prod_congr rfl fun z hz => ?_
          have hne : z ≠ zlast := (Finset.mem_erase.mp hz).1
          simp [S', hne]
        rw [hrest]
        have hSz_pos : ((S zlast).card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hS_pos zlast))
        simp only [S', ↓reduceIte]
        rw [← mul_assoc, div_mul_cancel₀ _ hSz_pos]
      rw [hprod_S', hS'_eq, ← hprod_S, hSz]
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      calc (badBlocks.card : ℝ) * (F.card : ℝ)
          ≤ ((1 / 2 : ℝ) ^ w * (Fintype.card (BlockChoice n w) : ℝ)) * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_right hbad_b (le_of_lt hF_pos)
        _ = (1 / 2 : ℝ) ^ w * (F.card : ℝ) * (Fintype.card (BlockChoice n w) : ℝ) := by ring
    have hsum_le : ∑ cfg ∈ F, hybridSuccessProb enc 𝒬 cfg ≤
        ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2) *
          (if x ∈ (findOneRel n).dom then (1 / 2 : ℝ) ^ w * (F.card : ℝ) else 0) := by
      have hpt : ∀ cfg ∈ F, hybridSuccessProb enc 𝒬 cfg ≤
          ∑ x : BitString n,
            (if x ∈ (findOneRel n).dom ∧ blockEval cfg zlast x = false then
              ∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0) := by
        intro cfg hcfg
        unfold hybridSuccessProb
        rw [hψ'_const cfg hcfg, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hadv : IsAdversarialInput (findOneRel n) (toDTree cfg) x
        · have hspec := isAdversarialInput_toDTree_implies cfg hadv
          have hbl := rightmost_blockEval_last hd1 cfg x hspec.2
          change blockEval cfg zlast x = false at hbl
          simp only [hadv, hspec.1, hbl, and_self, ↓reduceIte]
          exact le_rfl
        · simp only [hadv, ↓reduceIte, Finset.sum_const_zero]
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · exact le_rfl
      calc ∑ cfg ∈ F, hybridSuccessProb enc 𝒬 cfg
          ≤ ∑ cfg ∈ F, ∑ x : BitString n,
              (if x ∈ (findOneRel n).dom ∧ blockEval cfg zlast x = false then
                ∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2 else 0) :=
            Finset.sum_le_sum hpt
        _ = ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2) *
              ((F.filter fun cfg => x ∈ (findOneRel n).dom ∧ blockEval cfg zlast x = false).card :
                ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, zero_mul, add_zero,
              mul_comm]
        _ ≤ ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2) *
              (if x ∈ (findOneRel n).dom then (1 / 2 : ℝ) ^ w * (F.card : ℝ) else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            by_cases hx : x ∈ (findOneRel n).dom
            · have hfeq : F.filter (fun cfg => x ∈ (findOneRel n).dom ∧
                blockEval cfg zlast x = false) =
                  F.filter (fun cfg => blockEval cfg zlast x = false) := by
                ext cfg; simp [hx]
              rw [hfeq, ite_eq_left hx]
              exact hbad_frac x hx
            · have hfeq : F.filter (fun cfg => x ∈ (findOneRel n).dom ∧
                blockEval cfg zlast x = false) = ∅ := by ext cfg; simp [hx]
              rw [hfeq, ite_eq_right hx]; simp
    have hψ'_norm : ∑ x : BitString n, ∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2 = 1 := by
      rw [← Fintype.sum_prod_type (f := fun p : BitString n × (XorReg b × W) => ‖ψ'.ofLp p‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, norm_hybridState enc 𝒬 cfg₀ q q, one_pow]
    calc ∑ cfg ∈ F, hybridSuccessProb enc 𝒬 cfg
        ≤ ∑ x : BitString n, (∑ vw : XorReg b × W, ‖ψ'.ofLp (x, vw.1, vw.2)‖ ^ 2) *
            ((1 / 2 : ℝ) ^ w * (F.card : ℝ)) := by
          refine hsum_le.trans (Finset.sum_le_sum fun x _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          split_ifs
          · exact le_rfl
          · positivity
      _ = (1 / 2 : ℝ) ^ w * (F.card : ℝ) := by
          rw [← Finset.sum_mul, hψ'_norm, one_mul]
  have hN_pos : (0 : ℝ) < (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have htotal : ∑ cfg : TreeOfORsConfig n w d, hybridSuccessProb enc 𝒬 cfg ≤
      (1 / 2 : ℝ) ^ w * (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    rw [sum_over_prefix_fibers q' hq'_le]
    have h1 : (∑ Bhat : Fin q'.1 → BlockChoice n w,
        ∑ cfg ∈ Finset.univ.filter (fun cfg : TreeOfORsConfig n w d => AgreesOnPrefix q' Bhat cfg),
          hybridSuccessProb enc 𝒬 cfg) ≤
        ∑ Bhat : Fin q'.1 → BlockChoice n w, (1 / 2 : ℝ) ^ w *
          ((Finset.univ.filter fun cfg : TreeOfORsConfig n w d =>
            AgreesOnPrefix q' Bhat cfg).card : ℝ) :=
      Finset.sum_le_sum fun Bhat _ => hfiber Bhat
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hcards := sum_over_prefix_fibers q' hq'_le (fun _ : TreeOfORsConfig n w d => (1 : ℝ))
    simpa using hcards.symm
  exact (div_le_iff₀ hN_pos).mpr htotal

/-! ### Theorem 17 -/

private lemma qAdvSuccessProb_le_norm_sub_add_sqrt {n w d b q : ℕ} {W : Type*} [Fintype W]
    [NeZero n] (enc : Fin n → XorReg b) (𝒬 : QuantumAdversary n b W q)
    (cfg : TreeOfORsConfig n w d) :
    qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg) ≤
      ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ +
        Real.sqrt (hybridSuccessProb enc 𝒬 cfg) := by
  classical
  let P : BitString n × XorReg b × W → Prop :=
    fun p => IsAdversarialInput (findOneRel n) (toDTree cfg) p.1
  let proj : ValueState (BitString n) (XorReg b) W → ValueState (BitString n) (XorReg b) W :=
    fun φ => WithLp.toLp 2 fun p => if P p then φ.ofLp p else 0
  have hproj_norm_le : ∀ φ, ‖proj φ‖ ≤ ‖φ‖ := fun φ => by
    have hsq : ‖proj φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ => ?_
      change ‖if P p then φ.ofLp p else 0‖ ^ 2 ≤ ‖φ.ofLp p‖ ^ 2
      split_ifs <;> simp
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hp_eq : qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg) =
      ‖proj (hybridState enc 𝒬 cfg 0 q)‖ ^ 2 := by
    rw [qAdvSuccessProb_eq, hybridState_zero, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (if P p then ‖(𝒬.finalState (findOneRel n) enc (toDTree cfg)).ofLp p‖ ^ 2 else 0) =
      ‖if P p then (𝒬.finalState (findOneRel n) enc (toDTree cfg)).ofLp p else 0‖ ^ 2
    split_ifs <;> simp
  have hp'_eq : hybridSuccessProb enc 𝒬 cfg = ‖proj (hybridState enc 𝒬 cfg q q)‖ ^ 2 := by
    unfold hybridSuccessProb
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (if P p then ‖(hybridState enc 𝒬 cfg q q).ofLp p‖ ^ 2 else 0) =
      ‖if P p then (hybridState enc 𝒬 cfg q q).ofLp p else 0‖ ^ 2
    split_ifs <;> simp
  have hp_le_sqrt : qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg) ≤
      Real.sqrt (qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg)) := by
    have h0 := qAdvSuccessProb_nonneg (findOneRel n) enc 𝒬 (toDTree cfg)
    have h1 := qAdvSuccessProb_le_one (findOneRel n) enc 𝒬 (toDTree cfg)
    have hsq : qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg) ^ 2 ≤
        qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg) := by
      nlinarith
    conv_lhs => rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hsq
  have hproj_sub : proj (hybridState enc 𝒬 cfg 0 q) - proj (hybridState enc 𝒬 cfg q q) =
      proj (hybridState enc 𝒬 cfg 0 q - hybridState enc 𝒬 cfg q q) := by
    ext p
    change (if P p then (hybridState enc 𝒬 cfg 0 q).ofLp p else 0) -
        (if P p then (hybridState enc 𝒬 cfg q q).ofLp p else 0) =
      if P p then (hybridState enc 𝒬 cfg 0 q).ofLp p - (hybridState enc 𝒬 cfg q q).ofLp p else 0
    split_ifs <;> simp
  have htri : ‖proj (hybridState enc 𝒬 cfg 0 q)‖ ≤
      ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ +
        ‖proj (hybridState enc 𝒬 cfg q q)‖ := by
    calc ‖proj (hybridState enc 𝒬 cfg 0 q)‖
        = ‖(proj (hybridState enc 𝒬 cfg 0 q) - proj (hybridState enc 𝒬 cfg q q)) +
            proj (hybridState enc 𝒬 cfg q q)‖ := by congr 1; abel
      _ ≤ ‖proj (hybridState enc 𝒬 cfg 0 q) - proj (hybridState enc 𝒬 cfg q q)‖ +
            ‖proj (hybridState enc 𝒬 cfg q q)‖ := norm_add_le _ _
      _ = ‖proj (hybridState enc 𝒬 cfg 0 q - hybridState enc 𝒬 cfg q q)‖ +
            ‖proj (hybridState enc 𝒬 cfg q q)‖ := by rw [hproj_sub]
      _ ≤ ‖hybridState enc 𝒬 cfg 0 q - hybridState enc 𝒬 cfg q q‖ +
            ‖proj (hybridState enc 𝒬 cfg q q)‖ := add_le_add (hproj_norm_le _) le_rfl
      _ = ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ +
            ‖proj (hybridState enc 𝒬 cfg q q)‖ := by rw [norm_sub_rev]
  calc qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg)
      ≤ Real.sqrt (qAdvSuccessProb (findOneRel n) enc 𝒬 (toDTree cfg)) := hp_le_sqrt
    _ = ‖proj (hybridState enc 𝒬 cfg 0 q)‖ := by rw [hp_eq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ +
          ‖proj (hybridState enc 𝒬 cfg q q)‖ := htri
    _ = ‖hybridState enc 𝒬 cfg q q - hybridState enc 𝒬 cfg 0 q‖ +
          Real.sqrt (hybridSuccessProb enc 𝒬 cfg) := by
        rw [hp'_eq, Real.sqrt_sq (norm_nonneg _)]

/-- **Theorem 17 (Quantum Security of the Tree of ORs)**: for `w ≤ n`, the distribution
`treeOfORsDist n w d hw` has maximum depth at most `w * d` and is
`(2^d - 1, √d · 2^{d + 2 - w/2})`-quantum-faux-deterministic for `FIND1_n` under every output
encoding `enc : Fin n → XorReg b`. -/
theorem theorem_17 {n w d b : ℕ} (hw : w ≤ n) [NeZero n] (enc : Fin n → XorReg b) :
    (treeOfORsDist n w d hw).maxDepth ≤ w * d ∧
      IsQuantumFauxDet (findOneRel n) enc ((2 ^ d - 1 : ℕ) : ℝ)
        (Real.sqrt (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2))
        (treeOfORsDist n w d hw) := by
  refine ⟨maxDepth_treeOfORsDist_le hw, ?_⟩
  rw [isQuantumFauxDet_iff]
  intro W _ m hm 𝒬
  have hm_nat : m < 2 ^ d - 1 := Nat.cast_lt.mp hm
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; norm_num at hm_nat
  have : Nonempty (TreeOfORsConfig n w d) := nonempty_treeOfORsConfig hw
  have hN_pos : (0 : ℝ) < (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpoint : qAdvExpectedSuccessProb (findOneRel n) enc (treeOfORsDist n w d hw) 𝒬 ≤
      (∑ cfg : TreeOfORsConfig n w d,
        ‖hybridState enc 𝒬 cfg m m - hybridState enc 𝒬 cfg 0 m‖) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) +
      (∑ cfg : TreeOfORsConfig n w d, Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) := by
    rw [qAdvExpectedSuccessProb_treeOfORsDist_eq hw enc 𝒬, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun cfg _ => qAdvSuccessProb_le_norm_sub_add_sqrt enc 𝒬 cfg
  have h18 := claim_18_ii hw enc 𝒬 hm_nat
  have h19 := claim_19 hw enc 𝒬 hm_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TreeOfORsConfig n w d))
    (fun _ => (1 : ℝ)) (fun cfg => Real.sqrt (hybridSuccessProb enc 𝒬 cfg))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hp'_nonneg : ∀ cfg : TreeOfORsConfig n w d, 0 ≤ hybridSuccessProb enc 𝒬 cfg := fun cfg =>
    by classical exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcs_avg : ((∑ cfg : TreeOfORsConfig n w d, Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ w := by
    rw [div_pow, div_le_iff₀ (pow_pos hN_pos 2)]
    have hsq_eq : (∑ cfg : TreeOfORsConfig n w d, (Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) ^ 2) =
        ∑ cfg : TreeOfORsConfig n w d, hybridSuccessProb enc 𝒬 cfg :=
      Finset.sum_congr rfl fun cfg _ => Real.sq_sqrt (hp'_nonneg cfg)
    rw [hsq_eq] at hcs
    calc (∑ cfg : TreeOfORsConfig n w d, Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) ^ 2
        ≤ (Fintype.card (TreeOfORsConfig n w d) : ℝ) *
            ∑ cfg : TreeOfORsConfig n w d, hybridSuccessProb enc 𝒬 cfg := hcs
      _ ≤ (Fintype.card (TreeOfORsConfig n w d) : ℝ) *
            ((1 / 2 : ℝ) ^ w * (Fintype.card (TreeOfORsConfig n w d) : ℝ)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_pos).mp h19) (le_of_lt hN_pos)
      _ = (1 / 2 : ℝ) ^ w * (Fintype.card (TreeOfORsConfig n w d) : ℝ) ^ 2 := by ring
  have havg2 : (∑ cfg : TreeOfORsConfig n w d, Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) /
      (Fintype.card (TreeOfORsConfig n w d) : ℝ) ≤ (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    have hnonneg : 0 ≤ (∑ cfg : TreeOfORsConfig n w d, Real.sqrt (hybridSuccessProb enc 𝒬 cfg)) /
        (Fintype.card (TreeOfORsConfig n w d) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (le_of_lt hN_pos)
    have hsqrt_pow : Real.sqrt ((1 / 2 : ℝ) ^ w) = (2 : ℝ) ^ (-(w : ℝ) / 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(w : ℝ) / 2))]
      congr 1
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← hsqrt_pow, ← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hcs_avg
  have hsqrt_4d : Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) =
      2 * Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    have hpow_half : Real.sqrt ((2 : ℝ) ^ w) = (2 : ℝ) ^ ((w : ℝ) / 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) / 2))]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) w, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hpow_half, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num)]
    congr 1; ring_nf
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by
    have hm' : (m : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast (by omega : m ≤ 2 ^ d)
    simpa [Real.rpow_natCast] using hm'
  have hsqrt_d : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  have h2d_ge : 1 ≤ (2 : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact one_le_pow₀ (by norm_num)
  have hexp : (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  calc qAdvExpectedSuccessProb (findOneRel n) enc (treeOfORsDist n w d hw) 𝒬
      ≤ (m : ℝ) * Real.sqrt (4 * (d : ℝ) / (2 : ℝ) ^ w) + (2 : ℝ) ^ (-(w : ℝ) / 2) :=
        hpoint.trans (add_le_add h18 havg2)
    _ = (2 * (m : ℝ) * Real.sqrt (d : ℝ) + 1) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
        rw [hsqrt_4d]; ring
    _ ≤ (2 * (2 : ℝ) ^ (d : ℝ) * Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ)) *
          (2 : ℝ) ^ (-(w : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
    _ = (2 * (2 : ℝ) ^ (d : ℝ) + 1) * Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by ring
    _ ≤ (4 * (2 : ℝ) ^ (d : ℝ)) * Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt (d : ℝ) * ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2)) := by
        norm_num; ring
    _ = Real.sqrt (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) := by rw [hexp]

/-! ### Corollary 20 -/

private noncomputable def deterministicFindOne {n : ℕ} [NeZero n] :
    DTree (Fin n) Bool (Fin n) :=
  DTree.ofAllQueries fun x =>
    by classical exact if h : ∃ i : Fin n, x i = true then Classical.choose h else 0

private lemma deterministicFindOne_no_adversarial {n : ℕ} [NeZero n] (x : BitString n) :
    ¬ IsAdversarialInput (findOneRel n) (deterministicFindOne (n := n)) x := by
  classical
  intro h
  rw [isAdversarialInput_iff] at h
  rcases h with ⟨hx, hnot⟩
  have hwx : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (NeZero.pos n)).mp hx
  have hpos : 0 < BitString.weight x := by have := NeZero.pos n; omega
  rw [BitString.weight, Finset.card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  have hex : ∃ j : Fin n, x j = true := ⟨i, (Finset.mem_filter.mp hi).2⟩
  have heval : (deterministicFindOne (n := n)).eval x = Classical.choose hex := by
    unfold deterministicFindOne
    rw [DTree.eval_ofAllQueries]
    simp [hex]
  apply hnot
  rw [heval]
  exact ⟨hwx, Classical.choose_spec hex⟩

private lemma isQuantumFauxDet_deterministicFindOne {n b : ℕ} [NeZero n]
    (enc : Fin n → XorReg b) (q ε : ℝ) (hε : 0 ≤ ε) :
    IsQuantumFauxDet (findOneRel n) enc q ε (RandDTree.ofDTree (deterministicFindOne (n :=
      n))) := by
  classical
  rw [isQuantumFauxDet_iff]
  intro W _ m _ 𝒬
  rw [qAdvExpectedSuccessProb_eq]
  have hzero : ∀ T : DTree (Fin n) Bool (Fin n),
      (((RandDTree.ofDTree (deterministicFindOne (n := n))).dist T).toReal *
        qAdvSuccessProb (findOneRel n) enc 𝒬 T) = 0 := by
    intro T
    by_cases hT : T = deterministicFindOne
    · subst hT
      have hprob : qAdvSuccessProb (findOneRel n) enc 𝒬 deterministicFindOne = 0 := by
        rw [qAdvSuccessProb_eq]
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [deterministicFindOne_no_adversarial p.1]
      simp [hprob]
    · simp [RandDTree.dist_ofDTree, PMF.pure_apply, hT]
  simp_rw [hzero]
  simpa using hε

/-- **Corollary 20 (Explicit trade-off)**: for all `t ≥ 1600`, all `n ≥ 1`, and all output
encodings `enc : Fin n → XorReg b`, there exists a randomized decision tree `𝒯` of depth at most
`t` that is `(2^{√t/8}, 2^{-√t/8})`-quantum-faux-deterministic for `FIND1_n`. -/
theorem cor_20 : ∃ t₀ : ℕ, ∀ (n : ℕ) [NeZero n] (t : ℕ), t₀ ≤ t →
    ∃ 𝒯 : RandDTree (Fin n) Bool (Fin n),
      𝒯.maxDepth ≤ t ∧
      ∀ (b : ℕ) (enc : Fin n → XorReg b),
        IsQuantumFauxDet (findOneRel n) enc
          ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8)) ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 8))) 𝒯 := by
  refine ⟨1600, fun n _ t ht => ?_⟩
  let s : ℝ := Real.sqrt (t : ℝ)
  have hs40 : 40 ≤ s := by
    have h40 : (40 : ℝ) = Real.sqrt (1600 : ℝ) := by
      rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h40]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  let d : ℕ := Nat.floor (s / 8) + 2
  let w : ℕ := Nat.floor ((7 / 8 : ℝ) * s)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hw_le_real : (w : ℝ) ≤ (7 / 8 : ℝ) * s := Nat.floor_le (by positivity)
  have hd_le_real : (d : ℝ) ≤ s / 8 + 2 := by
    have hfl : (Nat.floor (s / 8) : ℝ) ≤ s / 8 := Nat.floor_le (by positivity)
    push_cast [d]; linarith
  have hwd_le_t : w * d ≤ t := by
    have hreal : (w : ℝ) * (d : ℝ) ≤ (t : ℝ) := by
      have h1 : (w : ℝ) ≤ s := by linarith
      have h2 : (d : ℝ) ≤ s / 4 := by linarith
      have hs_sq : s * s = (t : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg t)
      calc (w : ℝ) * (d : ℝ) ≤ s * (s / 4) := mul_le_mul h1 h2 (Nat.cast_nonneg d) hs0
        _ ≤ s * s := by nlinarith
        _ = (t : ℝ) := hs_sq
    exact_mod_cast hreal
  by_cases hw : w ≤ n
  · refine ⟨treeOfORsDist n w d hw, (maxDepth_treeOfORsDist_le hw).trans hwd_le_t, ?_⟩
    intro b enc
    have h17 := (theorem_17 (d := d) hw enc).2
    have hq_le : (2 : ℝ) ^ (s / 8) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by
      have hlt : s / 8 + 1 < (d : ℝ) := by
        have := Nat.lt_floor_add_one (s / 8); push_cast [d]; linarith
      have hrpow : (2 : ℝ) ^ (s / 8 + 1) ≤ (2 : ℝ) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt)
      have hge1 : 1 ≤ (2 : ℝ) ^ (s / 8) := Real.one_le_rpow (by norm_num) (by positivity)
      have hadd : (2 : ℝ) ^ (s / 8 + 1) = 2 * (2 : ℝ) ^ (s / 8) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Real.rpow_natCast]
      linarith
    have hε_le : Real.sqrt (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) ≤
        (2 : ℝ) ^ (-(s / 8)) := by
      have hw_gt : (7 / 8 : ℝ) * s - 1 < (w : ℝ) := by
        have := Nat.lt_floor_add_one ((7 / 8 : ℝ) * s); linarith
      have : (d : ℝ) + 2 - (w : ℝ) / 2 ≤ 9 / 2 - 5 / 16 * s := by linarith
      let k : ℕ := Nat.floor (3 / 8 * s - 9)
      have hk6 : 6 ≤ k := Nat.le_floor (by linarith)
      have hsk : s < 8 / 3 * ((k : ℝ) + 10) := by
        have := Nat.lt_floor_add_one (3 / 8 * s - 9); linarith
      have : (d : ℝ) < (k : ℝ) + 16 := by linarith
      have hd_le_2k : (d : ℝ) ≤ (2 : ℝ) ^ k := by
        have hr : ((k + 16 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
          by exact_mod_cast pow_two_ge_add_sixteen (by omega : 5 ≤ k)
        push_cast at hr; linarith
      have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 / 8 * s - 9) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
      have hsqrt_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (3 / 16 * s - 9 / 2) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 16 * s - 9 / 2))]
        apply Real.sqrt_le_sqrt
        refine (hd_le_2k.trans h2k_le).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hcomb : (2 : ℝ) ^ (3 / 16 * s - 9 / 2) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) ≤
          (2 : ℝ) ^ (-(s / 8)) := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans hcomb
    exact isQuantumFauxDet_mono h17 hq_le hε_le
  · have hnw : n < w := lt_of_not_ge hw
    have hnt : n ≤ t := by
      have hd1 : 1 ≤ d := by omega
      exact le_trans (le_of_lt hnw) (le_trans (Nat.le_mul_of_pos_right w hd1) hwd_le_t)
    refine ⟨RandDTree.ofDTree (deterministicFindOne (n := n)), ?_, fun b enc =>
      isQuantumFauxDet_deterministicFindOne enc _ _ (by positivity)⟩
    rw [RandDTree.maxDepth_ofDTree]
    exact (DTree.depth_ofAllQueries_le _).trans (by simpa using hnt)

/-- **Corollary 20 (Asymptotic `polylog` form)**: for every `ε > 0`, setting
`t(n) = ⌈(log n)^{2+ε}⌉` yields a `polylog(n)`-depth family of randomized decision trees that is
eventually `(q(n), ε'(n))`-quantum-faux-deterministic for `FIND1_n` with quasi-polynomial `q`
and negligible `ε'`, uniformly over all output encodings `enc n : Fin n → XorReg (b n)`. -/
theorem cor_20_polylog {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ → ℕ) (𝒯 : ∀ (n : ℕ) [NeZero n], RandDTree (Fin n) Bool (Fin n))
      (q ε' : ℕ → ℝ),
      IsPolyLog t ∧
      (∀ (n : ℕ) [NeZero n], (𝒯 n).maxDepth ≤ t n) ∧
      IsQuasiPolyLower q ∧
      IsNegligible ε' ∧
      ∀ (b : ℕ → ℕ) (enc : ∀ n, Fin n → XorReg (b n)),
        ∀ᶠ n in Filter.atTop, ∀ (_hn : NeZero n),
          IsQuantumFauxDet (findOneRel n) (enc n) (q n) (ε' n) (𝒯 n) := by
  classical
  obtain ⟨t₀, ht₀⟩ := cor_20
  let t : ℕ → ℕ := fun n => Nat.ceil ((Real.log (n : ℝ)) ^ (2 + ε))
  let 𝒯 : ∀ (n : ℕ) [NeZero n], RandDTree (Fin n) Bool (Fin n) := fun n _ =>
    if h : t₀ ≤ t n then Classical.choose (ht₀ n (t n) h) else RandDTree.ofDTree (DTree.leaf 0)
  let q : ℕ → ℝ := fun n => (2 : ℝ) ^ (Real.sqrt (t n : ℝ) / 8)
  let ε' : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(Real.sqrt (t n : ℝ) / 8))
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
    rw [isQuasiPolyLower_iff]; refine ⟨ε / 2, 1 / 8, by linarith, by norm_num, ?_⟩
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
    have hbig := hhalf_atTop.eventually_ge_atTop (8 * ((c : ℝ) / Real.log 2))
    have hn_pos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (n : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => by exact_mod_cast hn⟩
    filter_upwards [hlog_ge_one, hsqrt_t, hbig, hn_pos] with n hlog1 hsq hge hn0
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hexp_ge : ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤ Real.sqrt (t n : ℝ) / 8 := by
      have h1 : 8 * ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤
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
  refine ⟨t, 𝒯, q, ε', ht_polylog, hdepth, hq_quasi, hε_neg, fun b enc => ?_⟩
  filter_upwards [ht_tendsto.eventually_ge_atTop t₀] with n ht _hn
  dsimp only [𝒯]; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (ht₀ n (t n) ht)).2 (b n) (enc n)

end Papers.lipics_ccc_2026_39

end
