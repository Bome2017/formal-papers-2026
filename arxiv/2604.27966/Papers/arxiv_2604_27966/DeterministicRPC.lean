module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.SamplingTreeProb
public import CslibFrontier.Algorithms.Lean.PessimisticEstimator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.ConditionalExpectation
import CslibFrontier.Probability.Product.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Replacement Path Coverings (`arXiv:2604.27966`, Section 3)

This module formalizes Section 3 of `arXiv:2604.27966`:
- Active, passive, well-separated, and poorly-separated pairs (Definition 7,
  `def:well-separated`), using the repaired shifted threshold `sepThreshold p L h d`
  (`(√(p^d L) + 1)^2` for `d < h`, `0` at leaves `d = h`) together with Observation 8
  (`main.tex:809-811`) and handled pairs (Definition 9, `main.tex:816-821`);
- **Repaired Lemma 11** (`lem:parent-to-child-well-separated-pair`, `main.tex:925-970`): under
  `p ≤ 1 / 4`, `p^h L ≤ 1 / 25`, and `1 / α ≤ p^f`, the exact three inequalities
  `ℙ₁ ≤ 1 - 1 / α`, `ℙ₂ ≥ (1 / 2)(1 - ℙ₁)`, and `ℙ₃ ≤ (1 / 2)(1 - ℙ₁)` hold unconditionally;
- **Procedure 1 & Algorithm 2** (`Procedure:Derandomize-Ti-x`,
  `Algorithm:Deterministic-Sampling-Tree`, `main.tex:843-873`): edge-by-edge derandomization
  implemented directly on `Cslib.Algorithms.Lean.PessimisticEstimator.ProductDerandomizer`;
- **Lemma 12** (`lem:derand-consecutive-layers`, `main.tex:974-1037`):
  `∑_j |D_{y_j}| ≥ (2/11)|D_x|`;
- Explicit non-asymptotic deterministic RPC construction `deterministic_rpc_explicit`
  (asymptotic Theorem 2 regimes live in `DeterministicRPCAsymptotics.lean`).

## Main definitions

* `Papers.arxiv_2604_27966.sepThreshold`: repaired separation threshold at depth `d`.
* `Papers.arxiv_2604_27966.IsWellSeparated` / `IsPoorlySeparated` / `IsActive` / `IsPassive`:
  pair classification (Definition 7).
* `Papers.arxiv_2604_27966.IsHandledByTree`: handled pairs (Definition 9).
* `Papers.arxiv_2604_27966.derandomizeChild` / `derandomizeSubtree` / `derandomizeForestAux`:
  Procedure 1 and Algorithm 2 built on `ProductDerandomizer`.

## Main results

* `Papers.arxiv_2604_27966.observation_root_well_separated`: Observation 8 (`main.tex:809`).
* `Papers.arxiv_2604_27966.lemma_parent_to_child_well_separated_repaired`: repaired Lemma 11.
* `Papers.arxiv_2604_27966.lemma_derand_consecutive_layers`: Lemma 12 (`≥ 2/11`).
* `Papers.arxiv_2604_27966.deterministic_rpc_explicit`: explicit non-asymptotic deterministic RPC.
-/

public section

namespace Papers.arxiv_2604_27966

open scoped NNReal ENNReal
open Cslib.Probability Cslib.Algorithms.Lean.PessimisticEstimator

/-! ### Definitions 7, 9, 10 & Observation 8 (`main.tex:745-837`) -/

/-- Repaired depth-`d` separation threshold: `(√(p^d * L) + 1)^2` for internal depths `d < h`,
and `0` at leaves `d = h` (ensuring `P ∩ A_x = ∅` at every leaf). -/
@[expose] noncomputable def sepThreshold (p : ℝ) (L h d : ℕ) : ℝ :=
  if d < h then (Real.sqrt (p ^ d * (L : ℝ)) + 1) ^ 2 else 0

theorem sepThreshold_lt {p : ℝ} {L h d : ℕ} (hd : d < h) :
    sepThreshold p L h d = (Real.sqrt (p ^ d * (L : ℝ)) + 1) ^ 2 := by
  simp [sepThreshold, hd]

theorem sepThreshold_ge {p : ℝ} {L h d : ℕ} (hd : h ≤ d) :
    sepThreshold p L h d = 0 := by
  simp [sepThreshold, not_lt.mpr hd]

/-- A pair `(P, F)` is active w.r.t. removed set `A` if `F ⊆ A` (`def:well-separated`). -/
@[expose] def IsActive {U : Type*} (A : Finset U) (pf : Finset U × Finset U) : Prop :=
  pf.2 ⊆ A

/-- A pair `(P, F)` is passive w.r.t. removed set `A` if `F ⊈ A` (`def:well-separated`). -/
@[expose] def IsPassive {U : Type*} (A : Finset U) (pf : Finset U × Finset U) : Prop :=
  ¬ pf.2 ⊆ A

/-- A pair `(P, F)` is well separated w.r.t. `(d, A)` if `F ⊆ A` and
`|P ∩ A| ≤ sepThreshold p L h d` (Definition 7, `def:well-separated`, repaired threshold). -/
@[expose] def IsWellSeparated {U : Type*} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A : Finset U) (pf : Finset U × Finset U) : Prop :=
  pf.2 ⊆ A ∧ ((pf.1 ∩ A).card : ℝ) ≤ sepThreshold p L h d

/-- A pair `(P, F)` is poorly separated w.r.t. `(d, A)` if `F ⊆ A` and
`|P ∩ A| > sepThreshold p L h d` (Definition 7, `def:well-separated`). -/
@[expose] def IsPoorlySeparated {U : Type*} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A : Finset U) (pf : Finset U × Finset U) : Prop :=
  pf.2 ⊆ A ∧ ¬ ((pf.1 ∩ A).card : ℝ) ≤ sepThreshold p L h d

/-- Binary indicator `X_{P,F,x}` for well-separated pairs (`main.tex:789-793`). -/
@[expose] noncomputable def wellSepInd {U : Type*} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A : Finset U) (pf : Finset U × Finset U) : ℝ := by
  classical
  exact if IsWellSeparated p L h d A pf then 1 else 0

/-- Binary indicator `Y_{P,F,x}` for poorly-separated pairs (`main.tex:794-798`). -/
@[expose] noncomputable def poorSepInd {U : Type*} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A : Finset U) (pf : Finset U × Finset U) : ℝ := by
  classical
  exact if IsPoorlySeparated p L h d A pf then 1 else 0

/-- **Observation 8** (`main.tex:809-811`): for `h ≥ 1`, every pair `(P, F)` with `|P| ≤ L` is well
separated with respect to the root (`d = 0`, `A_r = Finset.univ`). -/
theorem observation_root_well_separated {U : Type*} [Fintype U] [DecidableEq U]
    {p : ℝ} {L h : ℕ} (hh : 1 ≤ h) {pf : Finset U × Finset U} (hP : pf.1.card ≤ L) :
    IsWellSeparated p L h 0 Finset.univ pf := by
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.inter_univ, sepThreshold, ite_eq_left (by omega : 0 < h), pow_zero, one_mul]
  have hPL : (pf.1.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hP
  have hsq : (Real.sqrt (L : ℝ)) ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
  nlinarith [Real.sqrt_nonneg (L : ℝ)]

/-- A pair `(P, F)` is handled by a subtree `T` rooted at depth `d` (`d + rem = h`) if `(P, F)`
is well separated at every node along the path traced by Algorithm 1 on input `F`
(Definition 9, `main.tex:816-821`). -/
@[expose] def IsHandledBySubtree {U : Type*} [DecidableEq U] {α : ℕ} (p : ℝ) (L h : ℕ) :
    ∀ (rem d : ℕ), d + rem = h → DetSamplingTree U α rem → Finset U × Finset U → Prop
  | 0, d, _, .leaf A, pf => IsWellSeparated p L h d A pf
  | rem + 1, d, hdh, .node A c, pf =>
    IsWellSeparated p L h d A pf ∧
      match (List.finRange α).find? (fun j ↦ decide (pf.2 ⊆ (c j).rootSet)) with
      | some j => IsHandledBySubtree p L h rem (d + 1) (by omega) (c j) pf
      | none => False

/-- A pair `(P, F)` is handled by a height-`h` sampling tree `T` (Definition 9,
`main.tex:816-821`). -/
@[expose] def IsHandledByTree {U : Type*} [DecidableEq U] {α : ℕ} (p : ℝ) (L h : ℕ)
    (T : DetSamplingTree U α h) (pf : Finset U × Finset U) : Prop :=
  IsHandledBySubtree p L h h 0 (zero_add h) T pf

private theorem isHandledBySubtree_covers {U : Type*} [DecidableEq U] {α : ℕ} (p : ℝ) (L h : ℕ) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (T : DetSamplingTree U α rem) (pf : Finset U × Finset U),
      IsHandledBySubtree p L h rem d hdh T pf →
      ∃ A, T.queryTree pf.2 = some A ∧ Disjoint pf.1 A
  | 0, d, hdh, .leaf A, pf, hhand => by
    have hdh' : d = h := by omega
    subst hdh'
    obtain ⟨hsub, hcard⟩ := hhand
    rw [sepThreshold, ite_eq_right (lt_irrefl d)] at hcard
    have hzero : (pf.1 ∩ A).card = 0 := by
      have h0 : ((pf.1 ∩ A).card : ℝ) = 0 := le_antisymm hcard (Nat.cast_nonneg _)
      exact_mod_cast h0
    have hdisj : Disjoint pf.1 A := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hzero)
    exact ⟨A, by simp [DetSamplingTree.queryTree_leaf, hsub], hdisj⟩
  | rem + 1, d, hdh, .node A c, pf, hhand => by
    obtain ⟨hws, hrec⟩ := hhand
    simp only [DetSamplingTree.queryTree_node, ite_eq_left hws.1]
    cases hfind : (List.finRange α).find? (fun j ↦ decide (pf.2 ⊆ (c j).rootSet)) with
    | none => rw [hfind] at hrec; exact False.elim hrec
    | some j =>
      rw [hfind] at hrec
      exact isHandledBySubtree_covers p L h rem (d + 1) (by omega) (c j) pf hrec

/-- Every pair `(P, F)` handled by `T` is covered by `T.queryTree F` (`main.tex:775-781`):
Algorithm 1 reaches a leaf `A` with `Disjoint P A` (and `F ⊆ A`). -/
theorem isHandledByTree_covers {U : Type*} [DecidableEq U] {α : ℕ} {p : ℝ} {L h : ℕ}
    {T : DetSamplingTree U α h} {pf : Finset U × Finset U}
    (hhand : IsHandledByTree p L h T pf) :
    ∃ A, T.queryTree pf.2 = some A ∧ Disjoint pf.1 A :=
  isHandledBySubtree_covers p L h h 0 (zero_add h) T pf hhand

/-! ### Repaired Lemma 11 (`lem:parent-to-child-well-separated-pair`, `main.tex:925-970`) -/

private theorem sepThreshold_step_prob {U : Type*} [Fintype U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d : ℕ} (hd : d < h) (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25)
    (S : Finset U) (hS : (S.card : ℝ) ≤ sepThreshold (p : ℝ) L h d) :
    (1 / 2 : ℝ) ≤ ((bernoulliPMF U p hp1).toOuterMeasure
      {ω | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤
        sepThreshold (p : ℝ) L h (d + 1)}).toReal := by
  classical
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hsqrtp : Real.sqrt (p : ℝ) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]; norm_num; exact hp4
  rw [sepThreshold, ite_eq_left hd] at hS
  set μ : ℝ := (S.card : ℝ) * (p : ℝ)
  have hμ_le : μ ≤ (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + 1 / 2) ^ 2 := by
    have hmul : (p : ℝ) * (Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) + 1) ^ 2 =
        (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) =
          Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) := by
        rw [← Real.sqrt_mul hp0]
        congr 1; rw [pow_succ']; ring
      have hsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0
      calc (p : ℝ) * (Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) + 1) ^ 2
          = (Real.sqrt (p : ℝ)) ^ 2 * (Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) + 1) ^ 2 := by rw [hsq]
        _ = (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 := by
            ring
        _ = (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 := by rw [h1]
    have hle1 : μ ≤ (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 := by
      calc μ = (p : ℝ) * (S.card : ℝ) := mul_comm _ _
        _ ≤ (p : ℝ) * (Real.sqrt ((p : ℝ) ^ d * (L : ℝ)) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hS hp0
        _ = (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 := hmul
    have hnonneg : 0 ≤ Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ) := by positivity
    have hsq2 : (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + Real.sqrt (p : ℝ)) ^ 2 ≤
        (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + 1 / 2) ^ 2 := by nlinarith
    exact hle1.trans hsq2
  by_cases hd1 : d + 1 < h
  · rw [sepThreshold, ite_eq_left hd1]
    have hsqrtμ : Real.sqrt μ ≤ Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hμ_le⟩
    have hdom : μ + Real.sqrt μ ≤ (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((p : ℝ) ^ (d + 1) * (L : ℝ))]
    have hsub : {ω : U → Bool | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤ μ + Real.sqrt μ} ⊆
        {ω | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤
          (Real.sqrt ((p : ℝ) ^ (d + 1) * (L : ℝ)) + 1) ^ 2} :=
      fun ω hω ↦ le_trans hω hdom
    exact (prob_bernoulli_card_le_mean_add_sqrt S p hp1).trans
      (PMF.toOuterMeasure_toReal_mono (bernoulliPMF U p hp1) hsub)
  · have hdh : d + 1 = h := by omega
    rw [sepThreshold, ite_eq_right hd1]
    rw [hdh] at hμ_le
    have hsqrtL : Real.sqrt ((p : ℝ) ^ h * (L : ℝ)) ≤ 1 / 5 := by
      rw [Real.sqrt_le_iff]; norm_num; exact hpL
    have hμ_half : μ ≤ 49 / 100 := by
      have h0 : 0 ≤ Real.sqrt ((p : ℝ) ^ h * (L : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have hsub : {ω : U → Bool | (S.filter (fun u ↦ ω u = true)).card = 0} ⊆
        {ω | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]; norm_num
    have hzero := prob_bernoulli_card_eq_zero_ge S p hp1
    have hmono := PMF.toOuterMeasure_toReal_mono (bernoulliPMF U p hp1) hsub
    linarith

/-- **Repaired Lemma 11** (`lem:parent-to-child-well-separated-pair`, `main.tex:925-970`):
Under `p ≤ 1 / 4`, `p^h * L ≤ 1 / 25`, and `1 / α ≤ p^f`, if `(P, F)` is well separated at parent
`(d, A_x)` (`d < h`, `Disjoint P F`, `|F| ≤ f`), then sampling `A_y = A_x.filter ω` under
`bernoulliPMF U p hp1` satisfies all three inequalities of Lemma 11:
1. `ℙ₁ ≤ 1 - 1 / α`,
2. `ℙ₂ ≥ (1 / 2) * (1 - ℙ₁)`,
3. `ℙ₃ ≤ (1 / 2) * (1 - ℙ₁)`. -/
theorem lemma_parent_to_child_well_separated_repaired {U : Type*} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d f α : ℕ} (hd : d < h) (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25)
    (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    {A_x : Finset U} {pf : Finset U × Finset U}
    (hdisj : Disjoint pf.1 pf.2) (hFcard : pf.2.card ≤ f)
    (hws : IsWellSeparated (p : ℝ) L h d A_x pf) :
    let child (ω : U → Bool) : Finset U := A_x.filter (fun u ↦ ω u = true)
    let P1 := ((bernoulliPMF U p hp1).toOuterMeasure {ω | IsPassive (child ω) pf}).toReal
    let P2 := ((bernoulliPMF U p hp1).toOuterMeasure
      {ω | IsWellSeparated (p : ℝ) L h (d + 1) (child ω) pf}).toReal
    let P3 := ((bernoulliPMF U p hp1).toOuterMeasure
      {ω | IsPoorlySeparated (p : ℝ) L h (d + 1) (child ω) pf}).toReal
    P1 ≤ 1 - 1 / (α : ℝ) ∧ (1 / 2 : ℝ) * (1 - P1) ≤ P2 ∧ P3 ≤ (1 / 2 : ℝ) * (1 - P1) := by
  intro child P1 P2 P3
  have hF_iff : ∀ ω : U → Bool, pf.2 ⊆ child ω ↔ ∀ u ∈ pf.2, ω u = true := fun ω ↦ by
    simp only [child, Finset.subset_iff, Finset.mem_filter]
    exact ⟨fun h u hu ↦ (h hu).2, fun h u hu ↦ ⟨hws.1 hu, h u hu⟩⟩
  have hP_inter : ∀ ω : U → Bool,
      pf.1 ∩ child ω = (pf.1 ∩ A_x).filter (fun u ↦ ω u = true) := fun ω ↦ by
    ext u; simp [child, and_assoc]
  have hP1_eq : 1 - P1 = (p : ℝ) ^ pf.2.card := by
    have heq : {ω : U → Bool | IsPassive (child ω) pf} =
        {ω : U → Bool | ∀ u ∈ pf.2, ω u = true}ᶜ := by
      ext ω; simp [IsPassive, hF_iff]
    have hadd := PMF.toOuterMeasure_toReal_add_compl (bernoulliPMF U p hp1)
      {ω : U → Bool | ∀ u ∈ pf.2, ω u = true}
    have hP1 : P1 = ((bernoulliPMF U p hp1).toOuterMeasure
        {ω : U → Bool | ∀ u ∈ pf.2, ω u = true}ᶜ).toReal := by
      simp only [P1, heq]
    rw [prob_bernoulli_all_true] at hadd
    linarith
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hp_le1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hP1_bound : P1 ≤ 1 - 1 / (α : ℝ) := by
    have hpow : (p : ℝ) ^ f ≤ (p : ℝ) ^ pf.2.card := pow_le_pow_of_le_one hp0 hp_le1 hFcard
    linarith
  have hdisj_S : Disjoint pf.2 (pf.1 ∩ A_x) :=
    hdisj.symm.mono_right Finset.inter_subset_left
  let E_S : Set (U → Bool) :=
    {ω | (((pf.1 ∩ A_x).filter (fun u ↦ ω u = true)).card : ℝ) ≤ sepThreshold (p : ℝ) L h (d + 1)}
  have hdep_S : DependsOn (· ∈ E_S) ((pf.1 ∩ A_x : Finset U) : Set U) := by
    intro ω₁ ω₂ hEq
    have hf : (pf.1 ∩ A_x).filter (fun u ↦ ω₁ u = true) =
        (pf.1 ∩ A_x).filter (fun u ↦ ω₂ u = true) :=
      Finset.filter_congr (fun u hu ↦ by rw [hEq u hu])
    exact propext (by simp [E_S, hf])
  have hP2_eq : P2 = (1 - P1) * ((bernoulliPMF U p hp1).toOuterMeasure E_S).toReal := by
    have hint : {ω : U → Bool | IsWellSeparated (p : ℝ) L h (d + 1) (child ω) pf} =
        {ω | ∀ u ∈ pf.2, ω u = true} ∩ E_S := by
      ext ω; simp [IsWellSeparated, hF_iff, hP_inter, E_S]
    change ((bernoulliPMF U p hp1).toOuterMeasure _).toReal = _
    rw [hint, prob_bernoulli_inter_disjoint pf.2 (pf.1 ∩ A_x) hdisj_S p hp1 hdep_S, hP1_eq]
  have hES_ge : (1 / 2 : ℝ) ≤ ((bernoulliPMF U p hp1).toOuterMeasure E_S).toReal :=
    sepThreshold_step_prob hp4 hp1 hd hpL (pf.1 ∩ A_x) hws.2
  have hP2_bound : (1 / 2 : ℝ) * (1 - P1) ≤ P2 := by
    rw [hP2_eq]
    have hnonneg : 0 ≤ 1 - P1 := by rw [hP1_eq]; exact pow_nonneg hp0 _
    nlinarith
  have hP23 : P2 + P3 = 1 - P1 := by
    let A := {ω : U → Bool | IsWellSeparated (p : ℝ) L h (d + 1) (child ω) pf}
    let B := {ω : U → Bool | IsPoorlySeparated (p : ℝ) L h (d + 1) (child ω) pf}
    have hun : {ω : U → Bool | ∀ u ∈ pf.2, ω u = true} =
        ⋃ b ∈ ({true, false} : Finset Bool), if b then A else B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_insert,
        Finset.mem_singleton, A, B, IsWellSeparated, IsPoorlySeparated]
      constructor
      · intro hF
        have hF' : pf.2 ⊆ child ω := (hF_iff ω).mpr hF
        by_cases hle : ((pf.1 ∩ child ω).card : ℝ) ≤ sepThreshold (p : ℝ) L h (d + 1)
        · exact ⟨true, Or.inl rfl,
            by simpa only [↓reduceIte, Set.mem_ofPred_eq] using And.intro hF' hle⟩
        · exact ⟨false, Or.inr rfl,
            by simpa only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] using
              And.intro hF' hle⟩
      · rintro ⟨b, rfl | rfl, hb⟩
        · simp only [↓reduceIte, Set.mem_ofPred_eq] at hb; exact (hF_iff ω).mp hb.1
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hb
          exact (hF_iff ω).mp hb.1
    have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ hB.2 hA.2
    have hd_ab : ∀ a ∈ ({true, false} : Finset Bool), ∀ b ∈ ({true, false} : Finset Bool),
        a ≠ b → Disjoint (if a then A else B) (if b then A else B) := by
      intro a _ b _ hab
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hdisjAB.symm
      · exact hdisjAB
      · exact absurd rfl hab
    have hbi := pmf_toOuterMeasure_toReal_biUnion (bernoulliPMF U p hp1) {true, false}
      (fun b ↦ if b then A else B) hd_ab
    rw [← hun, prob_bernoulli_all_true] at hbi
    simp only [Finset.sum_insert (show true ∉ ({false} : Finset Bool) by decide),
      Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true] at hbi
    linarith [hP1_eq]
  exact ⟨hP1_bound, hP2_bound, by linarith⟩

/-! ### Procedure 1 & Algorithm 2 via `ProductDerandomizer` (`main.tex:843-905`) -/

/-- The objective `∑_{(P,F) ∈ D} (X_{P,F,y} - (1/2) Y_{P,F,y})` evaluated at child set `A_y`
(`main.tex:863, 899`). -/
@[expose] noncomputable def childScore {U : Type*} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A_y : Finset U) (D : Finset (Finset U × Finset U)) : ℝ :=
  ∑ pf ∈ D, (wellSepInd p L h d A_y pf - (1 / 2 : ℝ) * poorSepInd p L h d A_y pf)

private theorem expected_childScore_ge {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d f α : ℕ} (hd : d < h) (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25)
    (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (A_x : Finset U) (D : Finset (Finset U × Finset U))
    (hD : ∀ pf ∈ D, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf) :
    (D.card : ℝ) / (4 * (α : ℝ)) ≤
      ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
        childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D := by
  classical
  simp_rw [childScore, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ pf ∈ D, (1 : ℝ) / (4 * (α : ℝ)) ≤
      ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
        (wellSepInd (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) pf -
          (1 / 2 : ℝ) * poorSepInd (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) pf) := by
    intro pf hpf
    obtain ⟨hdisj, hFcard, hws⟩ := hD pf hpf
    obtain ⟨h1, h2, h3⟩ := lemma_parent_to_child_well_separated_repaired hp4 hp1 hd hpL hα
      hdisj hFcard hws
    have hsplit : ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
          (wellSepInd (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) pf -
            (1 / 2 : ℝ) * poorSepInd (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) pf) =
        ((bernoulliPMF U p hp1).toOuterMeasure
          {ω | IsWellSeparated (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) pf}).toReal -
        (1 / 2 : ℝ) * ((bernoulliPMF U p hp1).toOuterMeasure
          {ω | IsPoorlySeparated (p : ℝ) L h (d + 1)
            (A_x.filter (fun u ↦ ω u = true)) pf}).toReal := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
        show ∀ a b : ℝ, a * (1 / 2) * b = (1 / 2) * (a * b) from fun _ _ ↦ by ring,
        ← Finset.mul_sum]
      rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite]
      simp_rw [wellSepInd, poorSepInd, Set.mem_ofPred_eq]
    rw [hsplit]
    dsimp only at h1 h2 h3
    have hdiv : (1 : ℝ) / (4 * (α : ℝ)) = (1 / 4 : ℝ) * (1 / (α : ℝ)) := by ring
    linarith
  calc (D.card : ℝ) / (4 * (α : ℝ))
      = ∑ _pf ∈ D, (1 : ℝ) / (4 * (α : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Single-child edge-by-edge derandomization (Procedure 1, `main.tex:862-864`), implemented
directly via `Cslib.Algorithms.Lean.PessimisticEstimator.ProductDerandomizer`: picks a subset
`A_y ⊆ A_x` whose `childScore` is at least its expectation under `bernoulliPMF U p hp1`. -/
noncomputable def derandomizeChild {U : Type} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp1 : p ≤ 1) (L h d : ℕ) (A_x : Finset U)
    (D : Finset (Finset U × Finset U)) : Finset U :=
  let derand : ProductDerandomizer U (fun _ ↦ Bool) ℝ :=
    { choices := fun _ ↦ [false, true]
      condExp := PMF.condExpect (fun _ : U ↦ bernoulliCoinPMF p hp1)
        (fun ω ↦ - childScore (p : ℝ) L h d (A_x.filter (fun u ↦ ω u = true)) D) }
  let ωStar := derand.derandomize (Finset.univ : Finset U).toList (fun _ ↦ false)
  A_x.filter (fun u ↦ ωStar u = true)

theorem derandomizeChild_score_ge {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d f α : ℕ} (hd : d < h) (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25)
    (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (A_x : Finset U) (D : Finset (Finset U × Finset U))
    (hD : ∀ pf ∈ D, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf) :
    (D.card : ℝ) / (4 * (α : ℝ)) ≤
      childScore (p : ℝ) L h (d + 1) (derandomizeChild p hp1 L h (d + 1) A_x D) D := by
  let derand : ProductDerandomizer U (fun _ ↦ Bool) ℝ :=
    { choices := fun _ ↦ [false, true]
      condExp := PMF.condExpect (fun _ : U ↦ bernoulliCoinPMF p hp1)
        (fun ω ↦ - childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D) }
  have hspec := ProductDerandomizer.derandomize_spec derand
    (fun _ : U ↦ bernoulliCoinPMF p hp1)
    (fun ω ↦ - childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D)
    (toReal := id) monotone_id (fun _ _ ↦ rfl)
    (fun _ b _ ↦ by cases b <;> simp [derand])
    (Finset.univ : Finset U).toList (Finset.nodup_toList _)
    (fun u ↦ Finset.mem_toList.mpr (Finset.mem_univ u)) (fun _ ↦ false)
  have hneg : ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
        (- childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D) =
      - ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
        childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hexp := expected_childScore_ge hp4 hp1 hd hpL hα A_x D hD
  change (D.card : ℝ) / (4 * (α : ℝ)) ≤
    childScore (p : ℝ) L h (d + 1)
      (A_x.filter (fun u ↦ derand.derandomize (Finset.univ : Finset U).toList
        (fun _ ↦ false) u = true)) D
  have hspec' : - childScore (p : ℝ) L h (d + 1)
        (A_x.filter (fun u ↦ derand.derandomize (Finset.univ : Finset U).toList
          (fun _ ↦ false) u = true)) D ≤
      ∑ ω : U → Bool, (bernoulliPMF U p hp1 ω).toReal *
        (- childScore (p : ℝ) L h (d + 1) (A_x.filter (fun u ↦ ω u = true)) D) := hspec
  rw [hneg] at hspec'
  linarith

/-- Sequential child derandomization loop (Procedure 1, lines `for j = 1 to m`, `main.tex:857-870`):
returns `(childSets, wellSepSets, poorSepSets, remainingPassive)`. -/
noncomputable def derandomizeChildrenAux {U : Type} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp1 : p ≤ 1) (L h d : ℕ) (A_x : Finset U)
    (D_x : Finset (Finset U × Finset U)) :
    (m : ℕ) →
      (Fin m → Finset U) × (Fin m → Finset (Finset U × Finset U)) ×
        (Fin m → Finset (Finset U × Finset U)) × Finset (Finset U × Finset U)
  | 0 => (Fin.elim0, Fin.elim0, Fin.elim0, D_x)
  | m + 1 =>
    let res := derandomizeChildrenAux p hp1 L h d A_x D_x m
    let sets := res.1
    let well := res.2.1
    let poor := res.2.2.1
    let rem := res.2.2.2
    let A_new := derandomizeChild p hp1 L h (d + 1) A_x rem
    let W_new := by
      classical exact rem.filter (IsWellSeparated (p : ℝ) L h (d + 1) A_new)
    let P_new := by
      classical exact rem.filter (IsPoorlySeparated (p : ℝ) L h (d + 1) A_new)
    let rem' := by
      classical exact rem.filter (IsPassive A_new)
    (Fin.snoc sets A_new, Fin.snoc well W_new, Fin.snoc poor P_new, rem')

private theorem childScore_eq_card_sub_half {U : Type} [DecidableEq U]
    (p : ℝ) (L h d : ℕ) (A : Finset U) (D : Finset (Finset U × Finset U))
    [DecidablePred (IsWellSeparated p L h d A)]
    [DecidablePred (IsPoorlySeparated p L h d A)] :
    childScore p L h d A D =
      ((D.filter (IsWellSeparated p L h d A)).card : ℝ) -
        (1 / 2 : ℝ) * ((D.filter (IsPoorlySeparated p L h d A)).card : ℝ) := by
  simp only [childScore, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · simp only [wellSepInd, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun pf _ ↦ ?_
    split_ifs <;> simp
  · congr 1
    simp only [poorSepInd, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun pf _ ↦ ?_
    split_ifs <;> simp

private theorem derandomizeChildrenAux_spec {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d f α : ℕ} (hd : d < h) (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25)
    (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (A_x : Finset U) (D_x : Finset (Finset U × Finset U))
    (hDx : ∀ pf ∈ D_x, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf) :
    ∀ m : ℕ,
      let res := derandomizeChildrenAux p hp1 L h d A_x D_x m
      let sets := res.1
      let well := res.2.1
      let poor := res.2.2.1
      let rem := res.2.2.2
      (∀ j : Fin m, well j ⊆ D_x) ∧
      rem ⊆ D_x ∧
      (∀ j : Fin m, ∀ pf ∈ well j, IsWellSeparated (p : ℝ) L h (d + 1) (sets j) pf) ∧
      (∀ j : Fin m, ∀ pf ∈ well j, ∀ k : Fin m, k < j → IsPassive (sets k) pf) ∧
      (∀ pf ∈ rem, ∀ k : Fin m, IsPassive (sets k) pf) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (well j₁) (well j₂)) ∧
      rem.card + (∑ j : Fin m, (well j).card) + (∑ j : Fin m, (poor j).card) = D_x.card ∧
      (m : ℝ) * (rem.card : ℝ) / (4 * (α : ℝ)) ≤
        (∑ j : Fin m, ((well j).card : ℝ)) - (1 / 2 : ℝ) * (∑ j : Fin m, ((poor j).card : ℝ))
  | 0 => by
    refine ⟨fun j ↦ j.elim0, Finset.Subset.refl _, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun _ _ k ↦ k.elim0, fun j₁ ↦ j₁.elim0, by simp [derandomizeChildrenAux], by
        simp [derandomizeChildrenAux]⟩
  | m + 1 => by
    classical
    obtain ⟨hwell_sub, hrem_sub, hwell_ws, hwell_pass, hrem_pass,
      hwell_disj, hcard_eq, hscore_ih⟩ :=
      derandomizeChildrenAux_spec hp4 hp1 hd hpL hα A_x D_x hDx m
    set res := derandomizeChildrenAux p hp1 L h d A_x D_x m
    set sets := res.1
    set well := res.2.1
    set poor := res.2.2.1
    set rem := res.2.2.2
    set A_new := derandomizeChild p hp1 L h (d + 1) A_x rem
    set W_new := rem.filter (IsWellSeparated (p : ℝ) L h (d + 1) A_new)
    set P_new := rem.filter (IsPoorlySeparated (p : ℝ) L h (d + 1) A_new)
    set rem' := rem.filter (IsPassive A_new)
    have hrem_valid : ∀ pf ∈ rem,
        Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf :=
      fun pf hpf ↦ hDx pf (hrem_sub hpf)
    have hstep_score := derandomizeChild_score_ge hp4 hp1 hd hpL hα A_x rem hrem_valid
    rw [childScore_eq_card_sub_half] at hstep_score
    -- Partition `rem` into `rem'`, `W_new`, `P_new`
    have hpart_disj1 : Disjoint rem' W_new := Finset.disjoint_left.mpr fun pf h1 h2 ↦
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have hpart_disj2 : Disjoint (rem' ∪ W_new) P_new := Finset.disjoint_left.mpr fun pf h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hr | hw
      · exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp h2).2.1
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hw).2.2
    have hpart_union : rem' ∪ W_new ∪ P_new = rem := by
      ext pf
      simp only [Finset.mem_union, Finset.mem_filter, rem', W_new, P_new, IsPassive,
        IsWellSeparated, IsPoorlySeparated]
      constructor
      · rintro ((⟨hpf, _⟩ | ⟨hpf, _⟩) | ⟨hpf, _⟩) <;> exact hpf
      · intro hpf_rem
        by_cases hA : pf.2 ⊆ A_new
        · by_cases hle : ((pf.1 ∩ A_new).card : ℝ) ≤ sepThreshold (p : ℝ) L h (d + 1)
          · exact Or.inl (Or.inr ⟨hpf_rem, hA, hle⟩)
          · exact Or.inr ⟨hpf_rem, hA, hle⟩
        · exact Or.inl (Or.inl ⟨hpf_rem, hA⟩)
    have hrem_card : rem'.card + W_new.card + P_new.card = rem.card := by
      rw [← Finset.card_union_of_disjoint hpart_disj1,
        ← Finset.card_union_of_disjoint hpart_disj2, hpart_union]
    have hrem'_le : (rem'.card : ℝ) ≤ (rem.card : ℝ) := by
      exact_mod_cast (show rem'.card ≤ rem.card by omega)
    have hrem_disj_well : ∀ j : Fin m, Disjoint (well j) rem := by
      intro j
      refine Finset.disjoint_left.mpr fun pf hj hr ↦ ?_
      exact hrem_pass pf hr j (hwell_ws j pf hj).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [derandomizeChildrenAux, Fin.snoc_last]
        exact (Finset.filter_subset _ _).trans hrem_sub
      · simp only [derandomizeChildrenAux, Fin.snoc_castSucc]
        exact hwell_sub i
    · exact (Finset.filter_subset _ _).trans hrem_sub
    · intro j pf hpf
      refine Fin.lastCases (motive := fun j ↦
          pf ∈ (derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).2.1 j →
            IsWellSeparated (p : ℝ) L h (d + 1)
              ((derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).1 j) pf)
        ?_ (fun i ↦ ?_) j hpf
      · simp only [derandomizeChildrenAux, Fin.snoc_last]
        intro hmem; exact (Finset.mem_filter.mp hmem).2
      · simp only [derandomizeChildrenAux, Fin.snoc_castSucc]
        intro hmem; exact hwell_ws i pf hmem
    · intro j pf hpf k hkj
      refine Fin.lastCases (motive := fun j ↦
          pf ∈ (derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).2.1 j →
            k < j → IsPassive ((derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).1 k) pf)
        ?_ (fun i ↦ ?_) j hpf hkj
      · intro hmem hklt
        simp only [derandomizeChildrenAux, Fin.snoc_last] at hmem
        have hk_lt_m : k.val < m := hklt
        have hk_eq : k = (⟨k.val, hk_lt_m⟩ : Fin m).castSucc := rfl
        rw [hk_eq]
        simp only [derandomizeChildrenAux, Fin.snoc_castSucc]
        exact hrem_pass pf (Finset.mem_filter.mp hmem).1 ⟨k.val, hk_lt_m⟩
      · intro hmem hklt
        simp only [derandomizeChildrenAux, Fin.snoc_castSucc] at hmem
        have hk_lt_m : k.val < m := lt_trans hklt i.isLt
        have hk_eq : k = (⟨k.val, hk_lt_m⟩ : Fin m).castSucc := rfl
        rw [hk_eq]
        simp only [derandomizeChildrenAux, Fin.snoc_castSucc]
        exact hwell_pass i pf hmem ⟨k.val, hk_lt_m⟩ hklt
    · intro pf hpf k
      have hpf_rem : pf ∈ rem := (Finset.mem_filter.mp hpf).1
      have hpf_pass : IsPassive A_new pf := (Finset.mem_filter.mp hpf).2
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [derandomizeChildrenAux, Fin.snoc_last]; exact hpf_pass
      · simp only [derandomizeChildrenAux, Fin.snoc_castSucc]; exact hrem_pass pf hpf_rem i
    · intro j₁ j₂ hne
      refine Fin.lastCases (motive := fun j₁ ↦ j₁ ≠ j₂ →
          Disjoint ((derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).2.1 j₁)
            ((derandomizeChildrenAux p hp1 L h d A_x D_x (m + 1)).2.1 j₂))
        ?_ (fun i₁ ↦ ?_) j₁ hne
      · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
        · intro h; exact absurd rfl h
        · intro _
          simp only [derandomizeChildrenAux, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hrem_disj_well i₂).symm.mono_left (Finset.filter_subset _ _)
      · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
        · intro _
          simp only [derandomizeChildrenAux, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hrem_disj_well i₁).mono_right (Finset.filter_subset _ _)
        · intro hne'
          simp only [derandomizeChildrenAux, Fin.snoc_castSucc]
          exact hwell_disj i₁ i₂ (fun h ↦ hne' (congrArg Fin.castSucc h))
    · simp only [derandomizeChildrenAux, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      change rem'.card + ((∑ j : Fin m, (well j).card) + W_new.card) +
        ((∑ j : Fin m, (poor j).card) + P_new.card) = D_x.card
      omega
    · simp only [derandomizeChildrenAux, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hdiv_le1 : (m : ℝ) * (rem'.card : ℝ) / (4 * (α : ℝ)) ≤
          (m : ℝ) * (rem.card : ℝ) / (4 * (α : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hrem'_le (Nat.cast_nonneg m)
      have hdiv_le2 : (rem'.card : ℝ) / (4 * (α : ℝ)) ≤ (rem.card : ℝ) / (4 * (α : ℝ)) :=
        div_le_div_of_nonneg_right hrem'_le (by positivity)
      have hadd_lhs : (((m + 1 : ℕ) : ℝ) * (rem'.card : ℝ)) / (4 * (α : ℝ)) =
          (m : ℝ) * (rem'.card : ℝ) / (4 * (α : ℝ)) + (rem'.card : ℝ) / (4 * (α : ℝ)) := by
        push_cast; ring
      rw [hadd_lhs]
      have hstep' : (rem.card : ℝ) / (4 * (α : ℝ)) ≤
          (W_new.card : ℝ) - (1 / 2 : ℝ) * (P_new.card : ℝ) := hstep_score
      linarith

/-- **Lemma 12** (`lem:derand-consecutive-layers`, `main.tex:974-1037`):
For any non-leaf node `(d, A_x)` (`d < h`) with well-separated pairs `D_x`, the child well-separated
sets `D_{y_1}, ..., D_{y_α}` produced by Procedure 1 satisfy
`∑_{j=1}^α |D_{y_j}| ≥ (1 / 5) * |D_x| ≥ (2 / 11) * |D_x|`. -/
theorem lemma_derand_consecutive_layers {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h d f α : ℕ} (hd : d < h) (hα_pos : 1 ≤ α)
    (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25) (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (A_x : Finset U) (D_x : Finset (Finset U × Finset U))
    (hDx : ∀ pf ∈ D_x, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf) :
    let well := (derandomizeChildrenAux p hp1 L h d A_x D_x α).2.1
    (2 / 11 : ℝ) * (D_x.card : ℝ) ≤ ∑ j : Fin α, ((well j).card : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hcard_eq, hscore⟩ :=
    derandomizeChildrenAux_spec hp4 hp1 hd hpL hα A_x D_x hDx α
  set res := derandomizeChildrenAux p hp1 L h d A_x D_x α
  set S : ℝ := ∑ j : Fin α, ((res.2.1 j).card : ℝ)
  set Q : ℝ := ∑ j : Fin α, ((res.2.2.1 j).card : ℝ)
  set R : ℝ := (res.2.2.2.card : ℝ)
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_eq : R + S + Q = (D_x.card : ℝ) := by
    simp only [R, S, Q, ← Nat.cast_sum, ← Nat.cast_add]
    exact_mod_cast hcard_eq
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcancel : (α : ℝ) * R / (4 * (α : ℝ)) = R / 4 := by field_simp
  rw [hcancel] at hscore
  have hS_ge_fifth : (1 / 5 : ℝ) * (D_x.card : ℝ) ≤ S := by linarith
  have hD_nonneg : (0 : ℝ) ≤ (D_x.card : ℝ) := Nat.cast_nonneg _
  linarith

/-- Recursive derandomization of a subtree of remaining height `rem` rooted at depth `d`
(`Procedure:Derandomize-Ti-x`, `main.tex:855-873`), returning `(subtree, handledPairs)`. -/
noncomputable def derandomizeSubtree {U : Type} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp1 : p ≤ 1) (L h α : ℕ) :
    ∀ (rem d : ℕ), d + rem = h → Finset U → Finset (Finset U × Finset U) →
      DetSamplingTree U α rem × Finset (Finset U × Finset U)
  | 0, _, _, A_x, D_x => (.leaf A_x, D_x)
  | rem + 1, d, hdh, A_x, D_x =>
    let res := derandomizeChildrenAux p hp1 L h d A_x D_x α
    let sets := res.1
    let well := res.2.1
    let sub := fun j : Fin α ↦
      derandomizeSubtree p hp1 L h α rem (d + 1) (by omega) (sets j) (well j)
    (.node A_x (fun j ↦ (sub j).1), Finset.univ.biUnion (fun j ↦ (sub j).2))

private theorem derandomizeSubtree_rootSet {U : Type} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp1 : p ≤ 1) (L h α : ℕ) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (A_x : Finset U) (D_x : Finset (Finset U × Finset U)),
      (derandomizeSubtree p hp1 L h α rem d hdh A_x D_x).1.rootSet = A_x
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, _ => rfl

private theorem derandomizeSubtree_spec {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h f α : ℕ} (hα_pos : 1 ≤ α)
    (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25) (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (A_x : Finset U) (D_x : Finset (Finset U × Finset U)),
      (∀ pf ∈ D_x, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ IsWellSeparated (p : ℝ) L h d A_x pf) →
      let out := derandomizeSubtree p hp1 L h α rem d hdh A_x D_x
      out.2 ⊆ D_x ∧
      (∀ pf ∈ out.2, IsHandledBySubtree (p : ℝ) L h rem d hdh out.1 pf) ∧
      (2 / 11 : ℝ) ^ rem * (D_x.card : ℝ) ≤ (out.2.card : ℝ)
  | 0, d, hdh, A_x, D_x, hDx => by
    refine ⟨Finset.Subset.refl _, fun pf hpf ↦ (hDx pf hpf).2.2, by simp [derandomizeSubtree]⟩
  | rem + 1, d, hdh, A_x, D_x, hDx => by
    have hd : d < h := by omega
    obtain ⟨hwell_sub, _, hwell_ws, hwell_pass, _, hwell_disj, _, _⟩ :=
      derandomizeChildrenAux_spec hp4 hp1 hd hpL hα A_x D_x hDx α
    have hlayer := lemma_derand_consecutive_layers hp4 hp1 hd hα_pos hpL hα A_x D_x hDx
    set res := derandomizeChildrenAux p hp1 L h d A_x D_x α
    set sets := res.1
    set well := res.2.1
    let sub := fun j : Fin α ↦
      derandomizeSubtree p hp1 L h α rem (d + 1) (by omega) (sets j) (well j)
    have hsub_spec : ∀ j : Fin α,
        (sub j).2 ⊆ well j ∧
        (∀ pf ∈ (sub j).2, IsHandledBySubtree (p : ℝ) L h rem (d + 1) (by omega) (sub j).1 pf) ∧
        (2 / 11 : ℝ) ^ rem * ((well j).card : ℝ) ≤ ((sub j).2.card : ℝ) := fun j ↦
      derandomizeSubtree_spec hp4 hp1 hα_pos hpL hα rem (d + 1) (by omega) (sets j) (well j)
        (fun pf hpf ↦ ⟨(hDx pf (hwell_sub j hpf)).1, (hDx pf (hwell_sub j hpf)).2.1,
          hwell_ws j pf hpf⟩)
    have hdisj_sub : Set.PairwiseDisjoint (Set.univ : Set (Fin α)) (fun j ↦ (sub j).2) := by
      intro j₁ _ j₂ _ hne
      exact (hwell_disj j₁ j₂ hne).mono (hsub_spec j₁).1 (hsub_spec j₂).1
    refine ⟨?_, ?_, ?_⟩
    · intro pf hpf
      obtain ⟨j, _, hpfj⟩ := Finset.mem_biUnion.mp hpf
      exact hwell_sub j ((hsub_spec j).1 hpfj)
    · intro pf hpf
      obtain ⟨j, _, hpfj⟩ := Finset.mem_biUnion.mp hpf
      have hpf_well : pf ∈ well j := (hsub_spec j).1 hpfj
      have hws_parent : IsWellSeparated (p : ℝ) L h d A_x pf := (hDx pf (hwell_sub j hpf_well)).2.2
      have hfind : (List.finRange α).find?
            (fun k ↦ decide (pf.2 ⊆ (sub k).1.rootSet)) = some j := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨?_, j.val, by simp, by simp, ?_⟩
        · rw [derandomizeSubtree_rootSet]
          exact decide_eq_true (hwell_ws j pf hpf_well).1
        · intro i hi
          simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [derandomizeSubtree_rootSet]
          exact hwell_pass j pf hpf_well ⟨i, by omega⟩ hi
      refine ⟨hws_parent, ?_⟩
      change match (List.finRange α).find? (fun k ↦ decide (pf.2 ⊆ (sub k).1.rootSet)) with
        | some k => IsHandledBySubtree (p : ℝ) L h rem (d + 1) (by omega) (sub k).1 pf
        | none => False
      rw [hfind]
      exact (hsub_spec j).2.1 pf hpfj
    · change (2 / 11 : ℝ) ^ (rem + 1) * (D_x.card : ℝ) ≤
        ((Finset.univ.biUnion (fun j ↦ (sub j).2)).card : ℝ)
      rw [Finset.card_biUnion
          (fun j₁ _ j₂ _ hne ↦ hdisj_sub (Set.mem_univ j₁) (Set.mem_univ j₂) hne),
        Nat.cast_sum]
      calc (2 / 11 : ℝ) ^ (rem + 1) * (D_x.card : ℝ)
          = (2 / 11 : ℝ) ^ rem * ((2 / 11 : ℝ) * (D_x.card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (2 / 11 : ℝ) ^ rem * (∑ j : Fin α, ((well j).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hlayer (by positivity)
        _ = ∑ j : Fin α, (2 / 11 : ℝ) ^ rem * ((well j).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin α, ((sub j).2.card : ℝ) := Finset.sum_le_sum (fun j _ ↦ (hsub_spec j).2.2)

/-- **Algorithm 2** (`Algorithm:Deterministic-Sampling-Tree`, `main.tex:843-853`):
iteratively derandomizes `K` sampling trees, removing pairs handled by previous trees before
building each subsequent tree. Returns `(forest, remainingUnhandled)`. -/
noncomputable def derandomizeForestAux {U : Type} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp1 : p ≤ 1) (L h α : ℕ) (C : Finset (Finset U × Finset U)) :
    (K : ℕ) → (Fin K → DetSamplingTree U α h) × Finset (Finset U × Finset U)
  | 0 => (Fin.elim0, C)
  | K + 1 =>
    let prev := derandomizeForestAux p hp1 L h α C K
    let treeOut := derandomizeSubtree p hp1 L h α h 0 (zero_add h) Finset.univ prev.2
    (Fin.snoc prev.1 treeOut.1, prev.2 \ treeOut.2)

private theorem derandomizeForestAux_spec {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h f α : ℕ} (hh : 1 ≤ h) (hα_pos : 1 ≤ α)
    (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25) (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (C : Finset (Finset U × Finset U))
    (hC : ∀ pf ∈ C, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L) :
    ∀ K : ℕ,
      let out := derandomizeForestAux p hp1 L h α C K
      out.2 ⊆ C ∧
      (∀ pf ∈ C, pf ∉ out.2 → ∃ i : Fin K, IsHandledByTree (p : ℝ) L h (out.1 i) pf) ∧
      (out.2.card : ℝ) ≤ (1 - (2 / 11 : ℝ) ^ h) ^ K * (C.card : ℝ)
  | 0 => by
    refine ⟨Finset.Subset.refl _, fun _ h1 h2 ↦ absurd h1 h2, by simp [derandomizeForestAux]⟩
  | K + 1 => by
    obtain ⟨hrem_sub, hcov_prev, hcard_prev⟩ :=
      derandomizeForestAux_spec hp4 hp1 hh hα_pos hpL hα C hC K
    set prev := derandomizeForestAux p hp1 L h α C K
    set treeOut := derandomizeSubtree p hp1 L h α h 0 (zero_add h) Finset.univ prev.2
    have hprev_valid : ∀ pf ∈ prev.2, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧
        IsWellSeparated (p : ℝ) L h 0 Finset.univ pf := fun pf hpf ↦
      ⟨(hC pf (hrem_sub hpf)).1, (hC pf (hrem_sub hpf)).2.1,
        observation_root_well_separated hh (hC pf (hrem_sub hpf)).2.2⟩
    obtain ⟨hhand_sub, hhand_ok, hhand_card⟩ :=
      derandomizeSubtree_spec hp4 hp1 hα_pos hpL hα h 0 (zero_add h) Finset.univ prev.2 hprev_valid
    refine ⟨Finset.sdiff_subset.trans hrem_sub, ?_, ?_⟩
    · intro pf hpfC hnot
      change pf ∉ prev.2 \ treeOut.2 at hnot
      by_cases hprev : pf ∈ prev.2
      · have hpf_hand : pf ∈ treeOut.2 := by
          by_contra hnh; exact hnot (Finset.mem_sdiff.mpr ⟨hprev, hnh⟩)
        refine ⟨Fin.last K, ?_⟩
        simp only [derandomizeForestAux, Fin.snoc_last]
        exact hhand_ok pf hpf_hand
      · obtain ⟨i, hi⟩ := hcov_prev pf hpfC hprev
        refine ⟨i.castSucc, ?_⟩
        simp only [derandomizeForestAux, Fin.snoc_castSucc]
        exact hi
    · change ((prev.2 \ treeOut.2).card : ℝ) ≤ (1 - (2 / 11 : ℝ) ^ h) ^ (K + 1) * (C.card : ℝ)
      have hsdiff_card : ((prev.2 \ treeOut.2).card : ℝ) =
          (prev.2.card : ℝ) - (treeOut.2.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hhand_sub,
          Nat.cast_sub (Finset.card_le_card hhand_sub)]
      have hfactor_nonneg : 0 ≤ 1 - (2 / 11 : ℝ) ^ h := by
        have : (2 / 11 : ℝ) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc ((prev.2 \ treeOut.2).card : ℝ)
          = (prev.2.card : ℝ) - (treeOut.2.card : ℝ) := hsdiff_card
        _ ≤ (prev.2.card : ℝ) - (2 / 11 : ℝ) ^ h * (prev.2.card : ℝ) := by linarith
        _ = (1 - (2 / 11 : ℝ) ^ h) * (prev.2.card : ℝ) := by ring
        _ ≤ (1 - (2 / 11 : ℝ) ^ h) * ((1 - (2 / 11 : ℝ) ^ h) ^ K * (C.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_prev hfactor_nonneg
        _ = (1 - (2 / 11 : ℝ) ^ h) ^ (K + 1) * (C.card : ℝ) := by rw [pow_succ']; ring

/-- **Complete derandomized covering** (`main.tex:1049-1060`):
choosing `K ≥ ⌈(11/2)^h * log (|C| + 1)⌉ + 1` exhausts 100% of pairs in `C`, so every `(P, F) ∈ C`
is covered by `queryForest`. -/
theorem derandomizeForest_covers_all {U : Type} [Fintype U] [DecidableEq U]
    {p : ℝ≥0} (hp4 : (p : ℝ) ≤ 1 / 4) (hp1 : p ≤ 1)
    {L h f α K : ℕ} (hh : 1 ≤ h) (hα_pos : 1 ≤ α)
    (hpL : (p : ℝ) ^ h * (L : ℝ) ≤ 1 / 25) (hα : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f)
    (C : Finset (Finset U × Finset U))
    (hC : ∀ pf ∈ C, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L)
    (hK : (11 / 2 : ℝ) ^ h * Real.log ((C.card : ℝ) + 1) < (K : ℝ)) :
    let forest := (derandomizeForestAux p hp1 L h α C K).1
    ∀ pf ∈ C, ∃ A ∈ DetSamplingTree.queryForest forest pf.2, Disjoint pf.1 A := by
  obtain ⟨_, hcov, hcard⟩ := derandomizeForestAux_spec hp4 hp1 hh hα_pos hpL hα C hC K
  set out := derandomizeForestAux p hp1 L h α C K
  have hlt1 : (out.2.card : ℝ) < 1 := by
    have h1mx : 1 - (2 / 11 : ℝ) ^ h ≤ Real.exp (- (2 / 11 : ℝ) ^ h) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (- (2 / 11 : ℝ) ^ h)
    have hnonneg : 0 ≤ 1 - (2 / 11 : ℝ) ^ h := by
      have : (2 / 11 : ℝ) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hpow : (1 - (2 / 11 : ℝ) ^ h) ^ K ≤ Real.exp (- ((K : ℝ) * (2 / 11 : ℝ) ^ h)) := by
      calc (1 - (2 / 11 : ℝ) ^ h) ^ K
          ≤ (Real.exp (- (2 / 11 : ℝ) ^ h)) ^ K := pow_le_pow_left₀ hnonneg h1mx K
        _ = Real.exp ((K : ℝ) * (- (2 / 11 : ℝ) ^ h)) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (- ((K : ℝ) * (2 / 11 : ℝ) ^ h)) := by congr 1; ring
    have hexp_lt : Real.exp (- ((K : ℝ) * (2 / 11 : ℝ) ^ h)) < ((C.card : ℝ) + 1)⁻¹ := by
      have hprod : Real.log ((C.card : ℝ) + 1) < (K : ℝ) * (2 / 11 : ℝ) ^ h := by
        have hinv : (11 / 2 : ℝ) ^ h * (2 / 11 : ℝ) ^ h = 1 := by
          rw [← mul_pow]; norm_num
        have hmul := mul_lt_mul_of_pos_right hK (show (0 : ℝ) < (2 / 11 : ℝ) ^ h by positivity)
        have hl : (11 / 2 : ℝ) ^ h * Real.log ((C.card : ℝ) + 1) * (2 / 11 : ℝ) ^ h =
            Real.log ((C.card : ℝ) + 1) := by
          calc _ = ((11 / 2 : ℝ) ^ h * (2 / 11 : ℝ) ^ h) * Real.log ((C.card : ℝ) + 1) := by ring
            _ = Real.log ((C.card : ℝ) + 1) := by rw [hinv, one_mul]
        linarith
      rw [← Real.exp_log (show (0 : ℝ) < (C.card : ℝ) + 1 by positivity), ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc (out.2.card : ℝ)
        ≤ (1 - (2 / 11 : ℝ) ^ h) ^ K * (C.card : ℝ) := hcard
      _ ≤ Real.exp (- ((K : ℝ) * (2 / 11 : ℝ) ^ h)) * (C.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ Real.exp (- ((K : ℝ) * (2 / 11 : ℝ) ^ h)) * ((C.card : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
      _ < ((C.card : ℝ) + 1)⁻¹ * ((C.card : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hexp_lt (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hemp : out.2 = ∅ := by
    rw [← Finset.card_eq_zero]
    have : out.2.card < 1 := by exact_mod_cast hlt1
    omega
  intro forest pf hpf
  obtain ⟨i, hi⟩ := hcov pf hpf (by rw [hemp]; simp)
  obtain ⟨A, hq, hdisj⟩ := isHandledByTree_covers hi
  refine ⟨A, ?_, hdisj⟩
  exact (DetSamplingTree.mem_queryForest_iff _ _).mpr ⟨i, hq⟩

/-! ### Graph Candidate-Pair Collection & Explicit Deterministic RPC
(`main.tex:660-672, 1062-1097`) -/

/-- Upper bound on the number of subsets of `U` of size at most `f`:
`|{F : Finset U // F.card ≤ f}| ≤ (Fintype.card U + 1) ^ f`. -/
theorem card_finset_le_pow {U : Type*} [Fintype U] (f : ℕ) :
    ((Finset.univ : Finset (Finset U)).filter (fun F ↦ F.card ≤ f)).card ≤
      (Fintype.card U + 1) ^ f := by
  classical
  let toFinset : (Fin f → Option U) → Finset U := fun g ↦
    (Finset.univ : Finset (Fin f)).biUnion fun i ↦ (g i).toFinset
  have hsub : (Finset.univ : Finset (Finset U)).filter (fun F ↦ F.card ≤ f) ⊆
      (Finset.univ : Finset (Fin f → Option U)).image toFinset := by
    intro F hF
    have hcard : F.card ≤ f := (Finset.mem_filter.mp hF).2
    let l := F.toList
    have hlen : l.length ≤ f := by simpa [l] using hcard
    let g : Fin f → Option U := fun i ↦ l[i.val]?
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
    ext u
    simp only [toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, g]
    constructor
    · rintro ⟨i, hi⟩
      have hmeml : u ∈ l := List.mem_of_getElem? hi
      exact Finset.mem_toList.mp hmeml
    · intro hu
      have hmeml : u ∈ l := Finset.mem_toList.mpr hu
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmeml
      refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
      simp [List.getElem?_eq_getElem hidx, hget]
  calc ((Finset.univ : Finset (Finset U)).filter (fun F ↦ F.card ≤ f)).card
      ≤ ((Finset.univ : Finset (Fin f → Option U)).image toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin f → Option U)).card := Finset.card_image_le
    _ = (Fintype.card U + 1) ^ f := by simp [Fintype.card_option]

/-- Explicit non-asymptotic deterministic `(L, f)`-replacement path covering for any positively
weighted digraph `W` on `n ≥ 2` vertices (`main.tex:1062-1071`).
Given any `L₀ ≥ min L (n - 1)` with `1 ≤ L₀` and height `h ≥ 1` satisfying
`4 ≤ (25 * L₀ : ℝ) ^ (1 / h : ℝ)`, produces a deterministic forest of `K` sampling trees of
branching factor `α = ⌈(25 * L₀)^(f / h)⌉` and height `h` yielding a valid
`ReplacementPathCovering W L f`. -/
theorem deterministic_rpc_explicit {V : Type} [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {L f L₀ h : ℕ}
    (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hL₀ : 1 ≤ L₀) (hLmin : min L (Fintype.card V - 1) ≤ L₀)
    (hh : 1 ≤ h) (h4 : (4 : ℝ) ≤ (25 * (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ))) :
    let α : ℕ := Nat.ceil ((25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil ((11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (Fintype.card V))) + 1
    ∃ (forest : Fin K → DetSamplingTree (V × V) α h), ∃ hcov,
      let C := DetSamplingTree.toReplacementPathCovering W (L := L) (f := f) forest hcov
      C.coveringValue ≤ K * α ^ h ∧
      (∀ F : Finset (V × V), (C.query F).card ≤ K) ∧
      (∀ F : Finset (V × V), F.card ≤ f →
        DetSamplingTree.queryForestSteps forest F ≤ f * α * h * K) := by
  classical
  intro α K
  set n := Fintype.card V
  set L' := min L (n - 1)
  -- Build candidate pair collection `𝒞` over valid `(s, t, F)` with a `≤ L'`-hop path
  let validTriples : Finset ((V × V) × Finset (V × V)) :=
    (Finset.univ : Finset (V × V)).product
      ((Finset.univ : Finset (Finset (V × V))).filter (fun F ↦
        (∀ e ∈ F, W.graph.Adj e.1 e.2) ∧ F.card ≤ f))
  let activeTriples := validTriples.filter (fun stF ↦
    HasHopShortReplacementPath W L' (stF.2 : Set (V × V)) stF.1.1 stF.1.2)
  let pickPair (stF : (V × V) × Finset (V × V)) : Finset (V × V) × Finset (V × V) :=
    if hsp : HasHopShortReplacementPath W L' (stF.2 : Set (V × V)) stF.1.1 stF.1.2 then
      ((Classical.choose hsp).edges.toFinset, stF.2)
    else (∅, stF.2)
  let Cset : Finset (Finset (V × V) × Finset (V × V)) := activeTriples.image pickPair
  have hCset_valid : ∀ pf ∈ Cset, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L₀ := by
    intro pf hpf
    obtain ⟨stF, hstF, rfl⟩ := Finset.mem_image.mp hpf
    obtain ⟨hvt, hsp⟩ := Finset.mem_filter.mp hstF
    have hFcard : stF.2.card ≤ f := (Finset.mem_filter.mp (Finset.mem_product.mp hvt).2).2.2
    simp only [pickPair, dite_eq_left hsp]
    set p := Classical.choose hsp
    have hp_spec := Classical.choose_spec hsp
    refine ⟨?_, hFcard, ?_⟩
    · refine Finset.disjoint_left.mpr fun e heP heF ↦ ?_
      have he_edges : e ∈ p.edges := List.mem_toFinset.mp heP
      have hadj := p.adj_of_mem_edges he_edges
      exact hadj.2 heF
    · calc p.edges.toFinset.card ≤ p.edges.length := List.toFinset_card_le _
        _ = p.length := Walk.length_edges p
        _ ≤ L' := hp_spec.2
        _ ≤ L₀ := hLmin
  -- Bound `Cset.card + 1 ≤ n ^ (3 * f + 3)`
  have hCset_card : (Cset.card : ℝ) + 1 ≤ (n : ℝ) ^ (3 * f + 3) := by
    have h1 : Cset.card ≤ n ^ 2 * (n ^ 2 + 1) ^ f := by
      calc Cset.card ≤ activeTriples.card := Finset.card_image_le
        _ ≤ validTriples.card := Finset.card_filter_le _ _
        _ = (Finset.univ : Finset (V × V)).card *
              ((Finset.univ : Finset (Finset (V × V))).filter
                (fun F ↦ (∀ e ∈ F, W.graph.Adj e.1 e.2) ∧ F.card ≤ f)).card :=
            Finset.card_product _ _
        _ ≤ n ^ 2 * ((Finset.univ : Finset (Finset (V × V))).filter (fun F ↦ F.card ≤ f)).card := by
            apply Nat.mul_le_mul
            · simp [n, sq]
            · exact Finset.card_le_card (fun F hF ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.2⟩)
        _ ≤ n ^ 2 * (n ^ 2 + 1) ^ f := by
            apply Nat.mul_le_mul_left
            simpa [n, sq] using card_finset_le_pow (U := V × V) f
    have hn2_le : n ^ 2 + 1 ≤ n ^ 3 := by
      have : n ^ 2 * 2 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
      have : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
    have hnat : Cset.card + 1 ≤ n ^ (3 * f + 3) := by
      have h2 : n ^ 2 * (n ^ 2 + 1) ^ f ≤ n ^ 2 * (n ^ 3) ^ f :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2_le f)
      have h3 : n ^ 2 * (n ^ 3) ^ f = n ^ (3 * f + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have h4 : n ^ (3 * f + 2) + 1 ≤ n ^ (3 * f + 3) := by
        have hpos : 1 ≤ n ^ (3 * f + 2) := Nat.one_le_pow _ _ (by omega)
        have hmul : 2 * n ^ (3 * f + 2) ≤ n * n ^ (3 * f + 2) :=
          Nat.mul_le_mul_right _ hn
        rw [← pow_succ', show 3 * f + 2 + 1 = 3 * f + 3 by omega] at hmul
        omega
      omega
    exact_mod_cast hnat
  -- Set `p = (25 * L₀) ^ (-1 / h)` and verify `p ≤ 1/4`, `p^h * L₀ ≤ 1/25`, `1/α ≤ p^f`
  have h25L_pos : (0 : ℝ) < 25 * (L₀ : ℝ) := by positivity
  let pReal : ℝ := (25 * (L₀ : ℝ)) ^ (-(1 : ℝ) / (h : ℝ))
  let p : ℝ≥0 := ⟨pReal, Real.rpow_nonneg (le_of_lt h25L_pos) _⟩
  have hp_inv : (p : ℝ) = ((25 * (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ)))⁻¹ := by
    change (25 * (L₀ : ℝ)) ^ (-(1 : ℝ) / (h : ℝ)) = _
    rw [neg_div, Real.rpow_neg (le_of_lt h25L_pos)]
  have hp4 : (p : ℝ) ≤ 1 / 4 := by
    rw [hp_inv, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h4
  have hp1 : p ≤ 1 := by change (p : ℝ) ≤ 1; linarith
  have hpL : (p : ℝ) ^ h * (L₀ : ℝ) ≤ 1 / 25 := by
    have hph : (p : ℝ) ^ h = (25 * (L₀ : ℝ))⁻¹ := by
      change ((25 * (L₀ : ℝ)) ^ (-(1 : ℝ) / (h : ℝ))) ^ h = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h25L_pos)]
      have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show -(1 : ℝ) / (h : ℝ) * (h : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    rw [hph]
    have hL₀ne : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (25 * (L₀ : ℝ))⁻¹ * (L₀ : ℝ) = 1 / 25 := by field_simp
    linarith
  have hα_pos : 1 ≤ α := by
    have h1 : (1 : ℝ) ≤ (25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)) := by
      have hbase : (1 : ℝ) ≤ 25 * (L₀ : ℝ) := by
        have : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
        linarith
      exact Real.one_le_rpow hbase (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_ceil ((25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
      change (25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)) ≤ (α : ℝ) at hle
      rw [h0] at hle; norm_num at hle; linarith)
  have hα_bound : (1 : ℝ) / (α : ℝ) ≤ (p : ℝ) ^ f := by
    have hpf : (p : ℝ) ^ f = ((25 * (L₀ : ℝ)) ^ ((f : ℝ) / (h : ℝ)))⁻¹ := by
      change ((25 * (L₀ : ℝ)) ^ (-(1 : ℝ) / (h : ℝ))) ^ f = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h25L_pos),
        show -(1 : ℝ) / (h : ℝ) * (f : ℝ) = -((f : ℝ) / (h : ℝ)) by ring,
        Real.rpow_neg (le_of_lt h25L_pos)]
    rw [hpf, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos h25L_pos _) (Nat.le_ceil _)
  have hK_strict : (11 / 2 : ℝ) ^ h * Real.log ((Cset.card : ℝ) + 1) < (K : ℝ) := by
    have hlog_le : Real.log ((Cset.card : ℝ) + 1) ≤ (3 * (f : ℝ) + 3) * Real.log (n : ℝ) := by
      have h1 : Real.log ((Cset.card : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (3 * f + 3)) :=
        Real.log_le_log (by positivity) hCset_card
      rw [Real.log_pow] at h1
      push_cast at h1 ⊢
      exact h1
    have hmul : (11 / 2 : ℝ) ^ h * Real.log ((Cset.card : ℝ) + 1) ≤
        (11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hceil := Nat.le_ceil ((11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ)))
    have hK_eq : (K : ℝ) =
        ((Nat.ceil ((11 / 2 : ℝ) ^ h * ((3 * (f : ℝ) + 3) * Real.log (n : ℝ))) : ℕ) : ℝ) + 1 := by
      simp [K, n]
    linarith
  let forest := (derandomizeForestAux p hp1 L₀ h α Cset K).1
  have hcov_all := derandomizeForest_covers_all hp4 hp1 hh hα_pos hpL hα_bound Cset hCset_valid
    hK_strict
  have hcov_rpc : ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
      ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
        ∃ A ∈ DetSamplingTree.queryForest forest F,
          HasShortestReplacementPathIn W (DetSamplingTree.subgraphOfRemoved W A) L
            (F : Set (V × V)) s t := by
    intro F hFadj hFcard s t hsp
    have hsp' : HasHopShortReplacementPath W L' (F : Set (V × V)) s t :=
      (hasHopShortReplacementPath_min_card W L (F : Set (V × V)) s t).mp hsp
    have hmem_act : ((s, t), F) ∈ activeTriples := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFadj, hFcard⟩⟩, hsp'⟩
    have hmem_C : pickPair ((s, t), F) ∈ Cset := Finset.mem_image_of_mem _ hmem_act
    obtain ⟨A, hA_mem, hdisj⟩ := hcov_all (pickPair ((s, t), F)) hmem_C
    simp only [pickPair, dite_eq_left hsp'] at hA_mem hdisj
    refine ⟨A, hA_mem, Classical.choose hsp', (Classical.choose_spec hsp').1,
      (Classical.choose_spec hsp').2.trans (Nat.min_le_left _ _), ?_⟩
    intro e he
    have hadj := (Classical.choose hsp').adj_of_mem_edges he
    exact ⟨hadj.1, Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he)⟩
  refine ⟨forest, hcov_rpc,
    DetSamplingTree.toReplacementPathCovering_coveringValue_le W forest hcov_rpc,
    DetSamplingTree.toReplacementPathCovering_query_card_le W forest hcov_rpc,
    fun F hF ↦ (DetSamplingTree.queryForestSteps_le forest F).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)))⟩

attribute [nolint defsWithUnderscore]
  sepThreshold IsActive IsPassive IsWellSeparated IsPoorlySeparated
  IsHandledBySubtree IsHandledByTree wellSepInd poorSepInd childScore
  derandomizeChild derandomizeChildrenAux derandomizeSubtree derandomizeForestAux

end Papers.arxiv_2604_27966
