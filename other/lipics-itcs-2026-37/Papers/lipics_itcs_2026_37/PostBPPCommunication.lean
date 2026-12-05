module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.RectangleBound

/-!
# PostBPP Communication Lower Bounds for XOR-Missing-String (Claim 20, Theorem 4, Claim 21, Cor 22)

This module proves Sections 3.1.2–3.1.3 of the paper:

- **Claim 20** (`claim20_postBPP_to_amc`): every PostBPP communication protocol `Π` solving a
  search problem `f` with error `ε` and complexity `C` yields an approximate majority cover solving
  `f` with error `ε` and size at most `2 ^ C`.
- **Theorem 4** (`theorem4_postBPP_lower_bound`, plus list-solver generalization
  `theorem4_postBPP_list_lower_bound`): for `n ≥ 1` and `20 * n ≤ m`, any PostBPP communication
  protocol solving `XOR-Missing-String(n, m)` with error `≤ 2^{-5n}` has communication complexity
  strictly greater than `m / 2` (i.e. `Ω(m)`).
- **Claim 21** (`claim21_pseudodeterministic_amplification`): any pseudodeterministic PostBPP
  communication protocol solving `XOR-Missing-String(n, m)` with error `1 / 3` and complexity `C`
  can be amplified to error `≤ 2^{-k}` with complexity `18 * (k + 2) * C = O(C * k)`.
- **Corollary 22** (`corollary22_pseudodeterministic_lower_bound`): for `n ≥ 1` and `20 * n ≤ m`,
  any pseudodeterministic PostBPP communication protocol solving `XOR-Missing-String(n, m)` with
  error `≤ 1 / 3` requires communication complexity `Ω(m / n)`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.Communication Cslib.Probability Finset

/-! ### Claim 20: PostBPP Communication Protocols to Approximate Majority Covers -/

/-- The approximate majority cover constructed from the non-`⊥` leaf rectangles of all
deterministic protocols `P.proto r` (Claim 20). -/
noncomputable def PostBPPProtocol.toApproxMajorityCover {X Y O : Type*}
    (P : PostBPPProtocol X Y O) : ApproxMajorityCover X Y O := by
  classical
  let leaves : Finset (Σ r : BitString P.randBits, Fin (P.proto r).leafCount) :=
    Finset.univ.filter fun p => ((P.proto p.1).leafOutput p.2).isSome
  let e : Fin leaves.card ≃ {p // p ∈ leaves} := (Finset.equivFin leaves).symm
  refine ⟨leaves.card, fun idx => ?_⟩
  let p := (e idx).1
  have hp : ((P.proto p.1).leafOutput p.2).isSome := (Finset.mem_filter.mp (e idx).2).2
  exact
    { alice := (P.proto p.1).leafAlice p.2
      bob := (P.proto p.1).leafBob p.2
      label := ((P.proto p.1).leafOutput p.2).get hp }

/-- The size of the approximate majority cover from Claim 20 is at most `2 ^ P.complexity`. -/
theorem PostBPPProtocol.toApproxMajorityCover_size_le {X Y O : Type*}
    (P : PostBPPProtocol X Y O) :
    P.toApproxMajorityCover.size ≤ 2 ^ P.complexity := by
  classical
  rw [PostBPPProtocol.complexity_eq_add]
  unfold PostBPPProtocol.toApproxMajorityCover
  dsimp only
  calc (Finset.univ.filter fun p : Σ r : BitString P.randBits, Fin (P.proto r).leafCount =>
          ((P.proto p.1).leafOutput p.2).isSome).card
      ≤ (Finset.univ : Finset (Σ r : BitString P.randBits, Fin (P.proto r).leafCount)).card :=
        Finset.card_le_univ _
    _ = ∑ r : BitString P.randBits, (P.proto r).leafCount := by
        simp [Fintype.card_sigma]
    _ ≤ ∑ _r : BitString P.randBits, 2 ^ P.commBits := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact (P.proto r).leafCount_le_two_pow_depth.trans
          (Nat.pow_le_pow_right (by decide) (P.depth_le r))
    _ = 2 ^ P.randBits * 2 ^ P.commBits := by
        rw [Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul]
    _ = 2 ^ (P.randBits + P.commBits) := (Nat.pow_add 2 _ _).symm

theorem PostBPPProtocol.toApproxMajorityCover_coverCount {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (x : X) (y : Y) :
    P.toApproxMajorityCover.coverCount x y = P.nonBotCount x y := by
  classical
  rw [ApproxMajorityCover.coverCount_eq_card, PostBPPProtocol.nonBotCount_eq_card]
  unfold PostBPPProtocol.toApproxMajorityCover
  dsimp only
  let leaves : Finset (Σ r : BitString P.randBits, Fin (P.proto r).leafCount) :=
    Finset.univ.filter fun p => ((P.proto p.1).leafOutput p.2).isSome
  let e : Fin leaves.card ≃ {p // p ∈ leaves} := (Finset.equivFin leaves).symm
  refine Finset.card_bij
    (fun (idx : Fin leaves.card) _ => (e idx).1.1)
    (fun idx hidx => ?_)
    (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    (fun r hr => ?_)
  · have hmem : (LabeledRectangle.Mem _ x y) := (Finset.mem_filter.mp hidx).2
    have hleaf : (P.proto (e idx).1.1).leaf x y = (e idx).1.2 :=
      Protocol.leaf_eq_iff.mpr hmem
    have hsome : ((P.proto (e idx).1.1).leafOutput (e idx).1.2).isSome :=
      (Finset.mem_filter.mp (e idx).2).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Protocol.run_eq_leafOutput_leaf, hleaf]
    exact Option.isSome_iff_ne_none.mp hsome
  · have hm₁ : (LabeledRectangle.Mem _ x y) := (Finset.mem_filter.mp hi₁).2
    have hm₂ : (LabeledRectangle.Mem _ x y) := (Finset.mem_filter.mp hi₂).2
    have hl₁ : (P.proto (e i₁).1.1).leaf x y = (e i₁).1.2 := Protocol.leaf_eq_iff.mpr hm₁
    have hl₂ : (P.proto (e i₂).1.1).leaf x y = (e i₂).1.2 := Protocol.leaf_eq_iff.mpr hm₂
    apply e.injective
    apply Subtype.ext
    rcases h1 : (e i₁).1 with ⟨r₁, l₁⟩
    rcases h2 : (e i₂).1 with ⟨r₂, l₂⟩
    rw [h1] at heq hl₁
    rw [h2] at heq hl₂
    dsimp only at heq hl₁ hl₂
    subst heq
    rw [← hl₁, hl₂]
  · have hne : (P.proto r).run x y ≠ none := (Finset.mem_filter.mp hr).2
    let p : Σ r' : BitString P.randBits, Fin (P.proto r').leafCount :=
      ⟨r, (P.proto r).leaf x y⟩
    have hp : p ∈ leaves := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Option.isSome_iff_ne_none, ← Protocol.run_eq_leafOutput_leaf]
      exact hne
    refine ⟨e.symm ⟨p, hp⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
      change x ∈ (P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafAlice (e (e.symm ⟨p, hp⟩)).1.2 ∧
        y ∈ (P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafBob (e (e.symm ⟨p, hp⟩)).1.2
      rw [he]
      exact Protocol.leaf_eq_iff.mp rfl
    · have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
      rw [he]

theorem PostBPPProtocol.toApproxMajorityCover_validCount {X Y O : Type*}
    (P : PostBPPProtocol X Y O) (f : SearchProblem X Y O) (x : X) (y : Y) :
    P.toApproxMajorityCover.validCount f x y = P.validCount f x y := by
  classical
  rw [ApproxMajorityCover.validCount_eq_card, PostBPPProtocol.validCount_eq_card]
  unfold PostBPPProtocol.toApproxMajorityCover
  dsimp only
  let leaves : Finset (Σ r : BitString P.randBits, Fin (P.proto r).leafCount) :=
    Finset.univ.filter fun p => ((P.proto p.1).leafOutput p.2).isSome
  let e : Fin leaves.card ≃ {p // p ∈ leaves} := (Finset.equivFin leaves).symm
  refine Finset.card_bij
    (fun (idx : Fin leaves.card) _ => (e idx).1.1)
    (fun idx hidx => ?_)
    (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    (fun r hr => ?_)
  · obtain ⟨_, hmem, hrel⟩ := Finset.mem_filter.mp hidx
    have hleaf : (P.proto (e idx).1.1).leaf x y = (e idx).1.2 :=
      Protocol.leaf_eq_iff.mpr hmem
    have hsome : ((P.proto (e idx).1.1).leafOutput (e idx).1.2).isSome :=
      (Finset.mem_filter.mp (e idx).2).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ((P.proto (e idx).1.1).leafOutput (e idx).1.2).get hsome, ?_, hrel⟩
    rw [Protocol.run_eq_leafOutput_leaf, hleaf, Option.some_get]
  · obtain ⟨_, hm₁, _⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨_, hm₂, _⟩ := Finset.mem_filter.mp hi₂
    have hl₁ : (P.proto (e i₁).1.1).leaf x y = (e i₁).1.2 := Protocol.leaf_eq_iff.mpr hm₁
    have hl₂ : (P.proto (e i₂).1.1).leaf x y = (e i₂).1.2 := Protocol.leaf_eq_iff.mpr hm₂
    apply e.injective
    apply Subtype.ext
    rcases h1 : (e i₁).1 with ⟨r₁, l₁⟩
    rcases h2 : (e i₂).1 with ⟨r₂, l₂⟩
    rw [h1] at heq hl₁
    rw [h2] at heq hl₂
    dsimp only at heq hl₁ hl₂
    subst heq
    rw [← hl₁, hl₂]
  · obtain ⟨_, s, hrun, hrel⟩ := Finset.mem_filter.mp hr
    let p : Σ r' : BitString P.randBits, Fin (P.proto r').leafCount :=
      ⟨r, (P.proto r).leaf x y⟩
    have hout : (P.proto r).leafOutput ((P.proto r).leaf x y) = some s := by
      rw [← Protocol.run_eq_leafOutput_leaf]
      exact hrun
    have hp : p ∈ leaves := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [p, hout]⟩
    refine ⟨e.symm ⟨p, hp⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
      have hmem' : x ∈ (P.proto p.1).leafAlice p.2 ∧ y ∈ (P.proto p.1).leafBob p.2 :=
        Protocol.leaf_eq_iff.mp rfl
      have hget : ((P.proto p.1).leafOutput p.2).get
          ((Finset.mem_filter.mp hp).2) = s := by
        simp [p, hout]
      constructor
      · change x ∈ (P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafAlice (e (e.symm ⟨p, hp⟩)).1.2 ∧
          y ∈ (P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafBob (e (e.symm ⟨p, hp⟩)).1.2
        rw [he]
        exact hmem'
      · have hlab :
            ((P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafOutput (e (e.symm ⟨p, hp⟩)).1.2).get
              (Finset.mem_filter.mp (e (e.symm ⟨p, hp⟩)).2).2 = s := by
          generalize_proofs hpf
          have h1 : (P.proto (e (e.symm ⟨p, hp⟩)).1.1).leafOutput (e (e.symm ⟨p, hp⟩)).1.2 =
              some s := by
            rw [he]
            exact hout
          exact Option.some.inj ((Option.some_get hpf).trans h1)
        change f.rel x y _
        rw [hlab]
        exact hrel
    · have he : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
      rw [he]

/-- **Claim 20** (Section 3.1.2): any PostBPP communication protocol `Π` solving a search problem
`f` with error `ε` and complexity `C` yields an approximate majority cover solving `f` with error
`ε` and size at most `2 ^ C`. -/
theorem claim20_postBPP_to_amc {X Y O : Type*} {f : SearchProblem X Y O} {ε : ℝ}
    (P : PostBPPProtocol X Y O) (hP : P.Solves f ε) :
    ∃ C : ApproxMajorityCover X Y O, C.Solves f ε ∧ C.size ≤ 2 ^ P.complexity := by
  refine ⟨P.toApproxMajorityCover, fun x y => ?_, P.toApproxMajorityCover_size_le⟩
  rw [P.toApproxMajorityCover_coverCount x y, P.toApproxMajorityCover_validCount f x y]
  exact hP x y

/-! ### Approximate Majority Cover Lower Bounds & Theorem 4 -/

/-- Double-counting identity for total rectangle area `S = ∑ i, |A_i| * |B_i|`. -/
private theorem sum_coverCount_eq_sum_rect_area {X Y O : Type*} [Fintype X] [Fintype Y]
    (C : ApproxMajorityCover X Y O) :
    ∑ p : X × Y, C.coverCount p.1 p.2 =
      ∑ i : Fin C.size,
        (by classical exact (Finset.univ.filter fun x : X => x ∈ (C.rect i).alice).card) *
        (by classical exact (Finset.univ.filter fun y : Y => y ∈ (C.rect i).bob).card) := by
  classical
  have h1 : ∑ p : X × Y, C.coverCount p.1 p.2 =
      ∑ p : X × Y, ∑ i : Fin C.size, if (C.rect i).Mem p.1 p.2 then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ApproxMajorityCover.coverCount_eq_card, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : X,
      (∑ y : Y, if (C.rect i).Mem x y then (1 : ℕ) else 0) =
        if x ∈ (C.rect i).alice then
          (Finset.univ.filter fun y : Y => y ∈ (C.rect i).bob).card
        else 0 := by
    intro x
    by_cases hx : x ∈ (C.rect i).alice
    · simp only [LabeledRectangle.mem_iff, hx, true_and, ite_true, Finset.card_filter]
    · simp only [LabeledRectangle.mem_iff, hx, false_and, ite_false, Finset.sum_const_zero]
  simp_rw [hrow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

/-- Double-counting identity for total valid-label pairs `C_correct`. -/
private theorem sum_validCount_eq_sum_rect_valid {X Y O : Type*} [Fintype X] [Fintype Y]
    (C : ApproxMajorityCover X Y O) (f : SearchProblem X Y O) :
    ∑ p : X × Y, C.validCount f p.1 p.2 =
      ∑ i : Fin C.size,
        (by classical exact
          (((Finset.univ.filter fun x : X => x ∈ (C.rect i).alice) ×ˢ
            (Finset.univ.filter fun y : Y => y ∈ (C.rect i).bob)).filter
              (fun p => f.rel p.1 p.2 (C.rect i).label)).card) := by
  classical
  have h1 : ∑ p : X × Y, C.validCount f p.1 p.2 =
      ∑ p : X × Y, ∑ i : Fin C.size,
        if (C.rect i).Mem p.1 p.2 ∧ f.rel p.1 p.2 (C.rect i).label then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ApproxMajorityCover.validCount_eq_card, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  have hprod :
      ∑ p ∈ (Finset.univ.filter fun x : X => x ∈ (C.rect i).alice) ×ˢ
          (Finset.univ.filter fun y : Y => y ∈ (C.rect i).bob),
        (if f.rel p.1 p.2 (C.rect i).label then (1 : ℕ) else 0) =
      ∑ p : X × Y,
        if (C.rect i).Mem p.1 p.2 ∧ f.rel p.1 p.2 (C.rect i).label then 1 else 0 := by
    have hfilt :
        (Finset.univ.filter fun p : X × Y => (C.rect i).Mem p.1 p.2) =
          (Finset.univ.filter fun x : X => x ∈ (C.rect i).alice) ×ˢ
          (Finset.univ.filter fun y : Y => y ∈ (C.rect i).bob) := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      simp [LabeledRectangle.mem_iff]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : (C.rect i).Mem p.1 p.2 <;> by_cases h2 : f.rel p.1 p.2 (C.rect i).label <;>
      simp [h1, h2]
  exact hprod.symm

/-- Core AMC size lower bound for `(xorMissingString n m).listSearch L` (used both for `L = 1`
in Theorem 4 with exponent `B = m / 2` and for general `L ≥ 1` with exponent `B = m / 4`). -/
theorem amc_list_lower_bound_core {n m L B : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hB : B + 2 + (L - 1) * (2 * n + 2) + 8 * L * n ≤ m)
    (C : ApproxMajorityCover (XorList n m) (XorList n m) (List (BitString n)))
    (hC : C.Solves ((xorMissingString n m).listSearch L) ((2 : ℝ) ^ (-(5 * L * n : ℤ)))) :
    2 ^ B < C.size := by
  classical
  let f := (xorMissingString n m).listSearch L
  let A_set (i : Fin C.size) : Finset (XorList n m) :=
    Finset.univ.filter fun X => X ∈ (C.rect i).alice
  let B_set (i : Fin C.size) : Finset (XorList n m) :=
    Finset.univ.filter fun Y => Y ∈ (C.rect i).bob
  let area (i : Fin C.size) : ℕ := (A_set i).card * (B_set i).card
  let validIn (i : Fin C.size) : ℕ :=
    ((A_set i ×ˢ B_set i).filter fun p => f.rel p.1 p.2 (C.rect i).label).card
  let S : ℕ := ∑ i : Fin C.size, area i
  let C_corr : ℕ := ∑ i : Fin C.size, validIn i
  -- Step 1: `S ≥ 2 ^ (2 * n * m) > 0`.
  have hS_eq : ∑ p : XorList n m × XorList n m, C.coverCount p.1 p.2 = S :=
    sum_coverCount_eq_sum_rect_area C
  have hS_ge : 2 ^ (2 * n * m) ≤ S := by
    rw [← hS_eq]
    calc 2 ^ (2 * n * m)
        = Fintype.card (XorList n m × XorList n m) := by
          rw [Fintype.card_prod, XorList.card, ← Nat.pow_add]
          congr 1; ring
      _ = ∑ _p : XorList n m × XorList n m, 1 := by simp
      _ ≤ ∑ p : XorList n m × XorList n m, C.coverCount p.1 p.2 :=
          Finset.sum_le_sum fun p _ => (hC p.1 p.2).1
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    have : 0 < S := lt_of_lt_of_le (Nat.two_pow_pos _) hS_ge
    exact_mod_cast this
  -- Step 2: Lower bound `C_corr ≥ (1 - 2^{-5 L n}) * S`.
  have hC_eq : ∑ p : XorList n m × XorList n m, C.validCount f p.1 p.2 = C_corr :=
    sum_validCount_eq_sum_rect_valid C f
  have hC_lower : (1 - (2 : ℝ) ^ (-(5 * L * n : ℤ))) * (S : ℝ) ≤ (C_corr : ℝ) := by
    rw [← hS_eq, ← hC_eq, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => (hC p.1 p.2).2
  -- Step 3: Split rectangles into large (`≥ thresh`) and small (`< thresh`).
  let thresh : ℕ := 2 ^ (2 * n * m - m + 2 + (L - 1) * (2 * n + 2))
  let largeIdx : Finset (Fin C.size) := Finset.univ.filter fun i => thresh ≤ area i
  let smallIdx : Finset (Fin C.size) := Finset.univ.filter fun i => area i < thresh
  have hsplit : C_corr = (∑ i ∈ largeIdx, validIn i) + (∑ i ∈ smallIdx, validIn i) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin C.size => thresh ≤
      area i)
      validIn).symm
    simpa only [largeIdx, smallIdx, not_le] using h
  -- Step 4: Bound large rectangles via iterated Lemma 17.
  have hlarge_each : ∀ i ∈ largeIdx,
      (validIn i : ℝ) ≤ (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ))) * (area i : ℝ) := by
    intro i hi
    have hbig : thresh ≤ area i := (Finset.mem_filter.mp hi).2
    by_cases hlen : (C.rect i).label.length ≤ L
    · let emb : XorList n m ↪ XorList n m × Unit :=
        ⟨fun X => (X, ()), fun _ _ h => (Prod.mk.inj h).1⟩
      let 𝒜u : Finset (XorList n m × Unit) := (A_set i).map emb
      let ℬu : Finset (XorList n m × Unit) := (B_set i).map emb
      have h𝒜u : 𝒜u.card = (A_set i).card := Finset.card_map _
      have hℬu : ℬu.card = (B_set i).card := Finset.card_map _
      have hsize_u :
          2 ^ (2 * n * m - m + 2 + ((C.rect i).label.length - 1) * (2 * n + 2)) *
            Fintype.card Unit * Fintype.card Unit ≤ 𝒜u.card * ℬu.card := by
        rw [h𝒜u, hℬu, Fintype.card_unit, mul_one, mul_one]
        refine le_trans ?_ hbig
        dsimp only [thresh]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hlen 1)) _)
      obtain ⟨𝒜u', ℬu', hAsub, hBsub, hcard', hbad'⟩ :=
        xorMissingString_rectangle_bound_list_aux hn hm (C.rect i).label 𝒜u ℬu hsize_u
      let proj : XorList n m × Unit ↪ XorList n m :=
        ⟨Prod.fst, fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h => Prod.ext h (Subsingleton.elim u₁ u₂)⟩
      let 𝒜' : Finset (XorList n m) := 𝒜u'.map proj
      let ℬ' : Finset (XorList n m) := ℬu'.map proj
      have hA'sub : 𝒜' ⊆ A_set i := by
        intro X hX
        obtain ⟨⟨X', u⟩, hm', rfl⟩ := Finset.mem_map.mp hX
        obtain ⟨X'', hX'', heq⟩ := Finset.mem_map.mp (hAsub hm')
        simpa [emb] using (Prod.mk.inj heq).1 ▸ hX''
      have hB'sub : ℬ' ⊆ B_set i := by
        intro Y hY
        obtain ⟨⟨Y', v⟩, hm', rfl⟩ := Finset.mem_map.mp hY
        obtain ⟨Y'', hY'', heq⟩ := Finset.mem_map.mp (hBsub hm')
        simpa [emb] using (Prod.mk.inj heq).1 ▸ hY''
      have hdisj : Disjoint
          ((A_set i ×ˢ B_set i).filter fun p => f.rel p.1 p.2 (C.rect i).label)
          (𝒜' ×ˢ ℬ') := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, s, hs, hrel⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp2
        obtain ⟨⟨X', u⟩, hX', hXeq⟩ := Finset.mem_map.mp hpA
        obtain ⟨⟨Y', v⟩, hY', hYeq⟩ := Finset.mem_map.mp hpB
        change X' = p.1 at hXeq
        change Y' = p.2 at hYeq
        rw [← hXeq, ← hYeq] at hrel
        exact hbad' (X', u) hX' (Y', v) hY' s hs hrel
      have hunion_sub :
          ((A_set i ×ˢ B_set i).filter fun p => f.rel p.1 p.2 (C.rect i).label) ∪ (𝒜' ×ˢ ℬ') ⊆
            A_set i ×ˢ B_set i :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.product_subset_product hA'sub hB'sub)
      have hvalid_add : validIn i + 𝒜'.card * ℬ'.card ≤ area i := by
        calc validIn i + 𝒜'.card * ℬ'.card
            = (((A_set i ×ˢ B_set i).filter fun p => f.rel p.1 p.2 (C.rect i).label) ∪
                (𝒜' ×ˢ ℬ')).card := by
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_product]
          _ ≤ (A_set i ×ˢ B_set i).card := Finset.card_le_card hunion_sub
          _ = area i := Finset.card_product _ _
      have hexp_le : (C.rect i).label.length * (2 * n + 2) ≤ 4 * L * n := by
        have h2n : 2 * n + 2 ≤ 4 * n := by omega
        calc (C.rect i).label.length * (2 * n + 2)
            ≤ L * (4 * n) := Nat.mul_le_mul hlen h2n
          _ = 4 * L * n := by ring
      have hbad_ge : area i ≤ 2 ^ (4 * L * n) * (𝒜'.card * ℬ'.card) := by
        have hA'c : 𝒜'.card = 𝒜u'.card := Finset.card_map _
        have hB'c : ℬ'.card = ℬu'.card := Finset.card_map _
        rw [hA'c, hB'c]
        calc area i = 𝒜u.card * ℬu.card := by rw [h𝒜u, hℬu]
          _ ≤ 2 ^ ((C.rect i).label.length * (2 * n + 2)) * (𝒜u'.card * ℬu'.card) := hcard'
          _ ≤ 2 ^ (4 * L * n) * (𝒜u'.card * ℬu'.card) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
      have hbad_real : (2 : ℝ) ^ (-(4 * L * n : ℤ)) * (area i : ℝ) ≤
          ((𝒜'.card * ℬ'.card : ℕ) : ℝ) := by
        have hcast : (area i : ℝ) ≤ (2 : ℝ) ^ (4 * L * n) * ((𝒜'.card * ℬ'.card : ℕ) : ℝ) := by
          exact_mod_cast hbad_ge
        have hpow_neg : (2 : ℝ) ^ (-(4 * L * n : ℤ)) = ((2 : ℝ) ^ (4 * L * n))⁻¹ := by
          have hz : (-(4 * L * n : ℤ)) = -((4 * L * n : ℕ) : ℤ) := by push_cast; ring
          rw [hz, zpow_neg, zpow_natCast]
        rw [hpow_neg, inv_mul_le_iff₀ (by positivity)]
        exact hcast
      have hadd_real : (validIn i : ℝ) + ((𝒜'.card * ℬ'.card : ℕ) : ℝ) ≤ (area i : ℝ) := by
        exact_mod_cast hvalid_add
      linarith
    · have hzero : validIn i = 0 := by
        unfold validIn
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hrel
        exact hlen hrel.1
      rw [hzero, Nat.cast_zero]
      have hnonneg : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(4 * L * n : ℤ)) := by
        have hle1 : (2 : ℝ) ^ (-(4 * L * n : ℤ)) ≤ 1 := by
          have hz : (-(4 * L * n : ℤ)) = -((4 * L * n : ℕ) : ℤ) := by push_cast; ring
          rw [hz, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        linarith
      positivity
  have hlarge_sum :
      ((∑ i ∈ largeIdx, validIn i : ℕ) : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ))) * (S : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i ∈ largeIdx, (validIn i : ℝ)
        ≤ ∑ i ∈ largeIdx, (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ))) * (area i : ℝ) :=
          Finset.sum_le_sum fun i hi => hlarge_each i hi
      _ = (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ))) * (∑ i ∈ largeIdx, (area i : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ))) * (S : ℝ) := by
          have hnonneg : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(4 * L * n : ℤ)) := by
            have hz : (-(4 * L * n : ℤ)) = -((4 * L * n : ℕ) : ℤ) := by push_cast; ring
            rw [hz, zpow_neg, zpow_natCast]
            have : ((2 : ℝ) ^ (4 * L * n))⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            linarith
          have hsub : ∑ i ∈ largeIdx, (area i : ℝ) ≤ (S : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          exact mul_le_mul_of_nonneg_left hsub hnonneg
  -- Step 5: Assume for contradiction `C.size ≤ 2 ^ B`, bound small rectangles, and contradict.
  by_contra hle
  have hC_le : C.size ≤ 2 ^ B := not_lt.mp hle
  have hsmall_nat : ∑ i ∈ smallIdx, validIn i ≤ C.size * thresh := by
    calc ∑ i ∈ smallIdx, validIn i
        ≤ ∑ i ∈ smallIdx, area i := Finset.sum_le_sum fun i _ => by
          calc validIn i ≤ (A_set i ×ˢ B_set i).card := Finset.card_filter_le _ _
            _ = area i := Finset.card_product _ _
      _ ≤ ∑ _i ∈ smallIdx, thresh :=
          Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
      _ = smallIdx.card * thresh := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C.size * thresh := by
          refine Nat.mul_le_mul_right _ ?_
          calc smallIdx.card ≤ Fintype.card (Fin C.size) := Finset.card_le_univ _
            _ = C.size := Fintype.card_fin _
  have hsmall_mul : 2 ^ (8 * L * n) * (∑ i ∈ smallIdx, validIn i) ≤ S := by
    have hm_le_2nm : m ≤ 2 * n * m := by nlinarith
    have hexp : 8 * L * n + B + (2 * n * m - m + 2 + (L - 1) * (2 * n + 2)) ≤ 2 * n * m := by
      omega
    calc 2 ^ (8 * L * n) * (∑ i ∈ smallIdx, validIn i)
        ≤ 2 ^ (8 * L * n) * (C.size * thresh) := Nat.mul_le_mul_left _ hsmall_nat
      _ ≤ 2 ^ (8 * L * n) * (2 ^ B * thresh) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC_le)
      _ = 2 ^ (8 * L * n + B + (2 * n * m - m + 2 + (L - 1) * (2 * n + 2))) := by
          dsimp only [thresh]
          rw [← mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (2 * n * m) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ S := hS_ge
  have hsmall_real :
      ((∑ i ∈ smallIdx, validIn i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(8 * L * n : ℤ)) * (S : ℝ) := by
    have hcast : (2 : ℝ) ^ (8 * L * n) * ((∑ i ∈ smallIdx, validIn i : ℕ) : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hsmall_mul
    have hpow_neg : (2 : ℝ) ^ (-(8 * L * n : ℤ)) = ((2 : ℝ) ^ (8 * L * n))⁻¹ := by
      have hz : (-(8 * L * n : ℤ)) = -((8 * L * n : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast]
    rw [hpow_neg, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  -- Step 6: Compare upper and lower bounds on `C_corr`.
  have hC_upper :
      (C_corr : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(4 * L * n : ℤ)) + (2 : ℝ) ^ (-(8 * L * n : ℤ))) * (S : ℝ) := by
    have hsplitR : (C_corr : ℝ) =
        ((∑ i ∈ largeIdx, validIn i : ℕ) : ℝ) + ((∑ i ∈ smallIdx, validIn i : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hcancel :
      (1 - (2 : ℝ) ^ (-(5 * L * n : ℤ))) ≤
        1 - (2 : ℝ) ^ (-(4 * L * n : ℤ)) + (2 : ℝ) ^ (-(8 * L * n : ℤ)) := by
    nlinarith
  -- Multiply by `2 ^ (8 * L * n)`: `2 ^ (4 * L * n) ≤ 2 ^ (3 * L * n) + 1`, impossible for `L * n ≥
  -- 1`.
  have hmul8 :
      (2 : ℝ) ^ (4 * L * n) ≤ (2 : ℝ) ^ (3 * L * n) + 1 := by
    have hpos8 : (0 : ℝ) < (2 : ℝ) ^ (8 * L * n) := by positivity
    have h1 : (2 : ℝ) ^ (-(4 * L * n : ℤ)) ≤
        (2 : ℝ) ^ (-(5 * L * n : ℤ)) + (2 : ℝ) ^ (-(8 * L * n : ℤ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hpos8.le
    have hp4 : (2 : ℝ) ^ (8 * L * n) * (2 : ℝ) ^ (-(4 * L * n : ℤ)) = (2 : ℝ) ^ (4 * L * n) := by
      rw [← zpow_natCast (2 : ℝ) (8 * L * n), ← zpow_add₀ (by norm_num)]
      have : ((8 * L * n : ℕ) : ℤ) + -(4 * L * n : ℤ) = ((4 * L * n : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, zpow_natCast]
    have hp5 : (2 : ℝ) ^ (8 * L * n) * (2 : ℝ) ^ (-(5 * L * n : ℤ)) = (2 : ℝ) ^ (3 * L * n) := by
      rw [← zpow_natCast (2 : ℝ) (8 * L * n), ← zpow_add₀ (by norm_num)]
      have : ((8 * L * n : ℕ) : ℤ) + -(5 * L * n : ℤ) = ((3 * L * n : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, zpow_natCast]
    have hp8 : (2 : ℝ) ^ (8 * L * n) * (2 : ℝ) ^ (-(8 * L * n : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℝ) (8 * L * n), ← zpow_add₀ (by norm_num)]
      have : ((8 * L * n : ℕ) : ℤ) + -(8 * L * n : ℤ) = 0 := by push_cast; ring
      rw [this, zpow_zero]
    rw [mul_add, hp4, hp5, hp8] at h2
    exact h2
  have hmul8_nat : 2 ^ (4 * L * n) ≤ 2 ^ (3 * L * n) + 1 := by exact_mod_cast hmul8
  have hLn : 1 ≤ L * n := Nat.mul_pos hL hn
  have hpow_strict : 2 ^ (3 * L * n) + 1 < 2 ^ (4 * L * n) := by
    have hlt3 : 1 < 2 ^ (3 * L * n) := by
      have h3ge : 1 ≤ 3 * L * n := by nlinarith
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (3 * L * n) := Nat.pow_le_pow_right (by decide) h3ge
    have hge2 : 2 * 2 ^ (3 * L * n) ≤ 2 ^ (4 * L * n) := by
      have h34 : 3 * L * n + 1 ≤ 4 * L * n := by nlinarith
      calc 2 * 2 ^ (3 * L * n) = 2 ^ (3 * L * n + 1) := by rw [Nat.pow_succ, mul_comm]
        _ ≤ 2 ^ (4 * L * n) := Nat.pow_le_pow_right (by decide) h34
    omega
  omega

/-- **Theorem 4** (Sections 1.1 and 3.1.3): for `n ≥ 1` and `20 * n ≤ m`, any PostBPP
communication protocol solving `XOR-Missing-String(n, m)` with error at most `2^{-5n}` has
communication complexity strictly greater than `m / 2` (i.e. `Ω(m)`). -/
theorem theorem4_postBPP_lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 20 * n ≤ m)
    (P : PostBPPProtocol (XorList n m) (XorList n m) (BitString n))
    (hP : P.Solves (xorMissingString n m) ((2 : ℝ) ^ (-(5 * (n : ℤ))))) :
    m / 2 < P.complexity := by
  -- Lift `Π` to a list-solver with list size `L = 1`.
  let P₁ : PostBPPProtocol (XorList n m) (XorList n m) (List (BitString n)) :=
    { randBits := P.randBits
      commBits := P.commBits
      proto := fun r => (P.proto r).map (Option.map fun s => [s])
      depth_le := fun r => by simpa using P.depth_le r }
  have hnonBot : ∀ X Y, P₁.nonBotCount X Y = P.nonBotCount X Y := by
    intro X Y
    classical
    rw [PostBPPProtocol.nonBotCount_eq_card, PostBPPProtocol.nonBotCount_eq_card]
    congr 1
    ext r
    simp [P₁]
  have hvalid : ∀ X Y,
      P₁.validCount ((xorMissingString n m).listSearch 1) X Y =
        P.validCount (xorMissingString n m) X Y := by
    intro X Y
    classical
    rw [PostBPPProtocol.validCount_eq_card, PostBPPProtocol.validCount_eq_card]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁, Protocol.run_map,
      SearchProblem.listSearch_rel_iff]
    cases h : (P.proto r).run X Y with
    | none => simp
    | some s => simp
  have hP₁ : P₁.Solves ((xorMissingString n m).listSearch 1) ((2 : ℝ) ^ (-(5 * 1 * n : ℤ))) := by
    intro X Y
    rw [hnonBot X Y, hvalid X Y]
    have h := hP X Y
    simpa [mul_one] using h
  obtain ⟨C, hC, hC_size⟩ := claim20_postBPP_to_amc P₁ hP₁
  have hgt := amc_list_lower_bound_core (n := n) (m := m) (L := 1) (B := m / 2)
    hn le_rfl (by omega) (by omega) C hC
  have hpow : 2 ^ (m / 2) < 2 ^ P.complexity := lt_of_lt_of_le hgt hC_size
  by_contra hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hle)
  omega

/-- List-solver generalization of **Theorem 4** (mentioned in Section 1.4): for `n ≥ 1`, `L ≥ 1`,
and `20 * L * n ≤ m`, any PostBPP list-solver communication protocol solving
`(xorMissingString n m).listSearch L` with error at most `2^{-5 L n}` has communication complexity
strictly greater than `m / 4`. -/
theorem theorem4_postBPP_list_lower_bound {n m L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hm : 20 * L * n ≤ m)
    (P : PostBPPProtocol (XorList n m) (XorList n m) (List (BitString n)))
    (hP : P.Solves ((xorMissingString n m).listSearch L) ((2 : ℝ) ^ (-(5 * L * n : ℤ)))) :
    m / 4 < P.complexity := by
  obtain ⟨C, hC, hC_size⟩ := claim20_postBPP_to_amc P hP
  have hB : m / 4 + 2 + (L - 1) * (2 * n + 2) + 8 * L * n ≤ m := by
    have h1 : (L - 1) * (2 * n + 2) ≤ (L - 1) * (4 * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (L - 1) * (4 * n) + 4 * n = 4 * L * n := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    have h3 : 2 ≤ 4 * n := by omega
    have h4 : 4 * (2 + (L - 1) * (2 * n + 2) + 8 * L * n) ≤ 3 * m := by nlinarith
    have h5 : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
    omega
  have hgt := amc_list_lower_bound_core (n := n) (m := m) (L := L) (B := m / 4)
    hn hL (by omega) hB C hC
  have hpow : 2 ^ (m / 4) < 2 ^ P.complexity := lt_of_lt_of_le hgt hC_size
  by_contra hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hle)
  omega

/-! ### Claim 21 & Corollary 22: Pseudodeterministic PostBPP Amplification and Lower Bound -/

/-- If a PostBPP protocol `Π` is pseudodeterministic with canonical output `s*` and solves `f`
with error `≤ 1 / 3`, then `s*` must be a valid solution to `f`. -/
private theorem pseudodeterministic_canonical_is_solution {X Y O : Type*}
    {f : SearchProblem X Y O} (P : PostBPPProtocol X Y O)
    (x : X) (y : Y) {s : O}
    (hpos : 0 < P.nonBotCount x y)
    (hcan : (2 : ℝ) / 3 * (P.nonBotCount x y : ℝ) ≤ (P.outputCount x y s : ℝ))
    (hval : (1 - (1 : ℝ) / 3) * (P.nonBotCount x y : ℝ) ≤ (P.validCount f x y : ℝ)) :
    f.rel x y s := by
  classical
  by_contra hnot
  let S_out := Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y = some s
  let S_val := Finset.univ.filter fun r : BitString P.randBits =>
    ∃ t, (P.proto r).run x y = some t ∧ f.rel x y t
  let S_nb := Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y ≠ none
  have hdisj : Disjoint S_out S_val := by
    rw [Finset.disjoint_filter]
    rintro r _ h1 ⟨t, h2, hrel⟩
    have hst : s = t := Option.some.inj (h1.symm.trans h2)
    exact hnot (hst ▸ hrel)
  have hsub : S_out ∪ S_val ⊆ S_nb := by
    intro r hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hr with h1 | h2
    · rw [(Finset.mem_filter.mp h1).2]
      exact Option.some_ne_none _
    · obtain ⟨t, ht, _⟩ := (Finset.mem_filter.mp h2).2
      rw [ht]
      exact Option.some_ne_none _
  have hsum_le : P.outputCount x y s + P.validCount f x y ≤ P.nonBotCount x y := by
    change S_out.card + S_val.card ≤ S_nb.card
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hsumR : (P.outputCount x y s : ℝ) + (P.validCount f x y : ℝ) ≤ (P.nonBotCount x y : ℝ) := by
    exact_mod_cast hsum_le
  have hposR : (0 : ℝ) < (P.nonBotCount x y : ℝ) := by exact_mod_cast hpos
  linarith

/-- Strict-majority aggregator on `t` outputs in `Option (BitString n)`: returns `none` if any
run returned `none`, otherwise returns the unique string appearing strictly more than `t / 2`
times (or `0^n` if no strict majority exists). -/
private noncomputable def majorityOption {n t : ℕ}
    (outs : Fin t → Option (BitString n)) : Option (BitString n) := by
  classical
  exact if h : ∀ j : Fin t, (outs j).isSome then
    if hmaj : ∃ s : BitString n,
        t < 2 * (Finset.univ.filter fun j : Fin t => outs j = some s).card then
      some hmaj.choose
    else
      some (fun _ => false)
  else
    none

private theorem majorityOption_ne_none_iff {n t : ℕ} (outs : Fin t → Option (BitString n)) :
    majorityOption outs ≠ none ↔ ∀ j : Fin t, outs j ≠ none := by
  classical
  unfold majorityOption
  split_ifs with h1 h2
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    intro j
    exact Option.isSome_iff_ne_none.mp (h1 j)
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    intro j
    exact Option.isSome_iff_ne_none.mp (h1 j)
  · simp only [ne_eq, not_true_eq_false, false_iff, not_forall, not_not]
    push Not at h1
    obtain ⟨j, hj⟩ := h1
    exact ⟨j, Option.not_isSome_iff_eq_none.mp hj⟩

private theorem majorityOption_eq_some_of_strict_maj {n t : ℕ}
    (outs : Fin t → Option (BitString n)) (s : BitString n)
    (hall : ∀ j : Fin t, outs j ≠ none)
    (hmaj : t < 2 * (Finset.univ.filter fun j : Fin t => outs j = some s).card) :
    majorityOption outs = some s := by
  classical
  unfold majorityOption
  have h1 : ∀ j : Fin t, (outs j).isSome := fun j => Option.isSome_iff_ne_none.mpr (hall j)
  have h2 : ∃ s' : BitString n,
      t < 2 * (Finset.univ.filter fun j : Fin t => outs j = some s').card := ⟨s, hmaj⟩
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 1
  by_contra hne
  let s' := h2.choose
  have hmaj' : t < 2 * (Finset.univ.filter fun j : Fin t => outs j = some s').card := h2.choose_spec
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin t => outs j = some s')
      (Finset.univ.filter fun j : Fin t => outs j = some s) := by
    rw [Finset.disjoint_filter]
    intro j _ hj1 hj2
    exact hne (Option.some.inj (hj1.symm.trans hj2))
  have hle : (Finset.univ.filter fun j : Fin t => outs j = some s').card +
      (Finset.univ.filter fun j : Fin t => outs j = some s).card ≤ t := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
      _ = t := Fintype.card_fin t
  omega

/-- Exponential-to-base-2 inequality `Real.exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`. -/
private theorem exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ x ≤ (Real.exp 1) ^ x := Real.rpow_le_rpow (by norm_num) h2e hx
  have hexp_eq : (Real.exp 1) ^ x = Real.exp x := by
    rw [← Real.exp_mul, one_mul]
  rw [hexp_eq] at hpow
  rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) hpow

/-- **Claim 21** (Section 3.1.3): any pseudodeterministic PostBPP communication protocol `Π`
solving `XOR-Missing-String(n, m)` with error `1 / 3` and communication complexity `C` yields,
for every `k ≥ 1`, a pseudodeterministic PostBPP communication protocol `Π_k` solving
`XOR-Missing-String(n, m)` with error at most `2 ^ (-k)` and communication complexity
`18 * (k + 2) * C = O(C * k)`. -/
theorem claim21_pseudodeterministic_amplification {n m : ℕ}
    (P : PostBPPProtocol (XorList n m) (XorList n m) (BitString n))
    (hpseudo : P.IsPseudodeterministic)
    (hsolves : P.Solves (xorMissingString n m) ((1 : ℝ) / 3))
    (k : ℕ) :
    ∃ Pk : PostBPPProtocol (XorList n m) (XorList n m) (BitString n),
      Pk.IsPseudodeterministic ∧
      Pk.Solves (xorMissingString n m) ((2 : ℝ) ^ (-(k : ℤ))) ∧
      Pk.complexity = 18 * (k + 2) * P.complexity := by
  classical
  let t : ℕ := 18 * (k + 2)
  have ht_pos : 0 < t := by positivity
  -- Bijection between `BitString (t * P.randBits)` and `Fin t → BitString P.randBits`.
  let splitCoins : BitString (t * P.randBits) ≃ (Fin t → BitString P.randBits) :=
    { toFun := fun R j i => R ⟨j.val * P.randBits + i.val, by
        calc j.val * P.randBits + i.val
            < j.val * P.randBits + P.randBits := Nat.add_lt_add_left i.isLt _
          _ = (j.val + 1) * P.randBits := by ring
          _ ≤ t * P.randBits := Nat.mul_le_mul_right _ j.isLt⟩
      invFun := fun f idx =>
        have hr_pos : 0 < P.randBits := by
          by_contra h0
          have hlt := idx.isLt
          have h0' : P.randBits = 0 := by omega
          have hmul : t * P.randBits = 0 := by rw [h0', mul_zero]
          omega
        f ⟨idx.val / P.randBits, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)⟩
          ⟨idx.val % P.randBits, Nat.mod_lt _ hr_pos⟩
      left_inv := fun R => by
        funext idx
        have hr_pos : 0 < P.randBits := by
          by_contra h0
          have hlt := idx.isLt
          have h0' : P.randBits = 0 := by omega
          have hmul : t * P.randBits = 0 := by rw [h0', mul_zero]
          omega
        dsimp only
        congr 1
        apply Fin.ext
        dsimp only
        rw [mul_comm]
        exact Nat.div_add_mod idx.val P.randBits
      right_inv := fun f => by
        funext j i
        have hr_pos : 0 < P.randBits := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hdiv : (j.val * P.randBits + i.val) / P.randBits = j.val := by
          rw [mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hmod : (j.val * P.randBits + i.val) % P.randBits = i.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        simp [hdiv, hmod] }
  let Pk : PostBPPProtocol (XorList n m) (XorList n m) (BitString n) :=
    { randBits := t * P.randBits
      commBits := t * P.commBits
      proto := fun R => Protocol.runAll (fun j : Fin t => P.proto (splitCoins R j)) majorityOption
      depth_le := fun R => Protocol.depth_runAll_le fun j => P.depth_le (splitCoins R j) }
  have hcomp : Pk.complexity = 18 * (k + 2) * P.complexity := by
    rw [PostBPPProtocol.complexity_eq_add, PostBPPProtocol.complexity_eq_add]
    dsimp only [Pk, t]
    ring
  -- For every `(X, Y)`, prove both pseudodeterminism and amplified error `≤ 2^{-(k + 2)}`.
  have hkey : ∀ X Y : XorList n m,
      0 < Pk.nonBotCount X Y ∧
      ∃ sStar : BitString n, (xorMissingString n m).rel X Y sStar ∧
        (1 - (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))) * (Pk.nonBotCount X Y : ℝ) ≤
          (Pk.outputCount X Y sStar : ℝ) := by
    intro X Y
    obtain ⟨hnb_pos, sStar, hcan⟩ := hpseudo X Y
    have hsol_star : (xorMissingString n m).rel X Y sStar :=
      pseudodeterministic_canonical_is_solution P X Y hnb_pos hcan (hsolves X Y).2
    let GoodR : Type := {r : BitString P.randBits // (P.proto r).run X Y ≠ none}
    have hcard_GoodR : Fintype.card GoodR = P.nonBotCount X Y := by
      rw [PostBPPProtocol.nonBotCount_eq_card]
      exact Fintype.card_subtype _
    have _ : Nonempty GoodR := Fintype.card_pos_iff.mp (hcard_GoodR.symm ▸ hnb_pos)
    -- `Pk.nonBotCount X Y = (P.nonBotCount X Y) ^ t`.
    have hnb_k : Pk.nonBotCount X Y = Fintype.card (Fin t → GoodR) := by
      rw [PostBPPProtocol.nonBotCount_eq_card]
      dsimp only [Pk]
      refine Finset.card_bij
        (fun (R : BitString (t * P.randBits)) hR j =>
          ⟨splitCoins R j, by
            have hmem := (Finset.mem_filter.mp hR).2
            rw [Protocol.run_runAll, majorityOption_ne_none_iff] at hmem
            exact hmem j⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun R₁ _ R₂ _ heq => by
          apply splitCoins.injective
          funext j
          exact congrArg Subtype.val (congrFun heq j))
        (fun ω _ => ⟨splitCoins.symm (fun j => (ω j).1), ?_, ?_⟩)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Protocol.run_runAll, majorityOption_ne_none_iff]
        intro j
        simpa using (ω j).2
      · funext j
        apply Subtype.ext
        simp
    have hnb_k_pos : 0 < Pk.nonBotCount X Y := by
      rw [hnb_k]
      exact Fintype.card_pos
    -- Apply Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`) on `Fin t
    -- → GoodR`.
    let p : PMF GoodR := PMF.uniformOfFintype GoodR
    let score : GoodR → ℝ := fun r => if (P.proto r.1).run X Y = some sStar then 1 else 0
    have hscore_range : ∀ (_ : Fin t) (r : GoodR), r ∈ p.support → score r ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ r _
      dsimp only [score]
      split_ifs <;> constructor <;> norm_num
    have hmean_one : ∑ r : GoodR, (p r).toReal * score r ≥ (2 : ℝ) / 3 := by
      have hsum_eq : ∑ r : GoodR, (p r).toReal * score r =
          (P.outputCount X Y sStar : ℝ) / (P.nonBotCount X Y : ℝ) := by
        have hpr : ∀ r : GoodR, (p r).toReal = ((P.nonBotCount X Y : ℝ))⁻¹ := by
          intro r
          simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            hcard_GoodR]
        simp_rw [hpr, ← Finset.mul_sum, inv_mul_eq_div]
        congr 1
        dsimp only [score]
        rw [Finset.sum_boole]
        congr 1
        rw [PostBPPProtocol.outputCount_eq_card]
        refine Finset.card_bij (fun (r : GoodR) _ => r.1)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact hr)
          (fun r₁ _ r₂ _ h => Subtype.ext h)
          (fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            refine ⟨⟨r, by rw [hr]; exact Option.some_ne_none _⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hr)
      rw [hsum_eq, ge_iff_le, le_div_iff₀ (by exact_mod_cast hnb_pos)]
      exact hcan
    have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin t => p) (fun _ => score)
      hscore_range (γ := (1 : ℝ) / 6) (by norm_num)
    -- Event `bad`: at most `t / 2` runs output `some sStar`.
    let badSet : Finset (Fin t → GoodR) :=
      Finset.univ.filter fun ω =>
        2 * (Finset.univ.filter fun j : Fin t => (P.proto (ω j).1).run X Y = some sStar).card ≤ t
    have hbad_sub : (badSet : Set (Fin t → GoodR)) ⊆
        {ω | ∑ j : Fin t, score (ω j) ≤
          (∑ _j : Fin t, ∑ r : GoodR, (p r).toReal * score r) -
            (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6)} := by
      intro ω hω
      have hcard_le : 2 * (Finset.univ.filter fun j : Fin t =>
          (P.proto (ω j).1).run X Y = some sStar).card ≤ t := (Finset.mem_filter.mp hω).2
      have hsum_score : ∑ j : Fin t, score (ω j) =
          ((Finset.univ.filter fun j : Fin t =>
            (P.proto (ω j).1).run X Y = some sStar).card : ℝ) := by
        dsimp only [score]
        rw [Finset.sum_boole]
      have hsum_mean : ∑ _j : Fin t, ∑ r : GoodR, (p r).toReal * score r ≥
          (t : ℝ) * ((2 : ℝ) / 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left hmean_one (Nat.cast_nonneg t)
      have hle_half : ∑ j : Fin t, score (ω j) ≤ (t : ℝ) / 2 := by
        rw [hsum_score]
        have hcast : (2 : ℝ) * ((Finset.univ.filter fun j : Fin t =>
            (P.proto (ω j).1).run X Y = some sStar).card : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast hcard_le
        linarith
      simp only [Set.mem_ofPred_eq, Fintype.card_fin]
      linarith
    have hbad_prob : (badSet.card : ℝ) / (Fintype.card (Fin t → GoodR) : ℝ) ≤
        (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
      have hmeas_eq :
          ((PMF.pi fun _ : Fin t => p).toOuterMeasure (badSet : Set (Fin t → GoodR))).toReal =
            (badSet.card : ℝ) / (Fintype.card (Fin t → GoodR) : ℝ) := by
        rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
        simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
      rw [← hmeas_eq]
      have hne_top : (PMF.pi fun _ : Fin t => p).toOuterMeasure
          {ω | ∑ j : Fin t, score (ω j) ≤
            (∑ _j : Fin t, ∑ r : GoodR, (p r).toReal * score r) -
              (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6)} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          (((PMF.pi fun _ : Fin t => p).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff (p := PMF.pi fun _ : Fin t => p)
              (s := Set.univ)).mpr (Set.subset_univ _)))
      have hmono := ENNReal.toReal_mono hne_top
        ((PMF.pi fun _ : Fin t => p).toOuterMeasure.mono hbad_sub)
      have hexp_eq : -2 * (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ^ 2 = -((k + 2 : ℕ) : ℝ) := by
        rw [Fintype.card_fin]
        dsimp only [t]
        push_cast
        ring
      have h2bound : Real.exp (-((k + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by
        have h := exp_neg_le_two_rpow_neg (x := ((k + 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at h
        rw [zpow_neg, zpow_natCast]
        exact h
      exact (hmono.trans hhoeff).trans (hexp_eq ▸ h2bound)
    -- Every `ω ∉ badSet` maps to an element counted in `Pk.outputCount X Y sStar`.
    have hgood_le_out : (Fintype.card (Fin t →
      GoodR) - badSet.card) ≤ Pk.outputCount X Y sStar := by
      have hcomp_card : (Finset.univ.filter fun ω : Fin t → GoodR => ω ∉ badSet).card =
          Fintype.card (Fin t → GoodR) - badSet.card := by
        have h := Finset.card_filter_add_card_filter_not (s :=
          (Finset.univ : Finset (Fin t → GoodR)))
          (p := fun ω => ω ∈ badSet)
        have h1 : (Finset.univ.filter fun ω : Fin t → GoodR => ω ∈ badSet) = badSet := by
          ext ω; simp
        rw [h1, Finset.card_univ] at h
        omega
      rw [← hcomp_card]
      rw [PostBPPProtocol.outputCount_eq_card]
      dsimp only [Pk]
      refine Finset.card_le_card_of_injOn
        (fun ω => splitCoins.symm (fun j => (ω j).1))
        (fun ω hω => ?_)
        (fun ω₁ _ ω₂ _ heq => ?_)
      · rw [Finset.mem_coe] at hω ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [Protocol.run_runAll]
        have hgt : t < 2 * (Finset.univ.filter fun j : Fin t =>
            (P.proto (ω j).1).run X Y = some sStar).card := by
          by_contra hle
          exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
        refine majorityOption_eq_some_of_strict_maj _ sStar ?_ ?_
        · intro j
          simpa using (ω j).2
        · simpa using hgt
      · have h1 := splitCoins.symm.injective heq
        funext j
        exact Subtype.ext (congrFun h1 j)
    refine ⟨hnb_k_pos, sStar, hsol_star, ?_⟩
    rw [hnb_k]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin t → GoodR) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hbad_le_tot : badSet.card ≤ Fintype.card (Fin t → GoodR) := Finset.card_le_univ _
    have hgoodR : (Fintype.card (Fin t → GoodR) : ℝ) - (badSet.card : ℝ) ≤
        (Pk.outputCount X Y sStar : ℝ) := by
      have h1 : ((Fintype.card (Fin t → GoodR) - badSet.card : ℕ) : ℝ) ≤
          (Pk.outputCount X Y sStar : ℝ) := by exact_mod_cast hgood_le_out
      rwa [Nat.cast_sub hbad_le_tot] at h1
    have hbad_mul : (badSet.card : ℝ) ≤
        (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * (Fintype.card (Fin t → GoodR) : ℝ) :=
      (div_le_iff₀ hcard_pos).mp hbad_prob
    linarith
  refine ⟨Pk, ?_, ?_, hcomp⟩
  · -- Pseudodeterministic: `1 - 2^{-(k + 2)} ≥ 1 - 1/4 = 3/4 ≥ 2/3`.
    intro X Y
    obtain ⟨hpos, sStar, _, hbound⟩ := hkey X Y
    refine ⟨hpos, sStar, ?_⟩
    have hle_third : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ (1 : ℝ) / 3 := by
      rw [zpow_neg, zpow_natCast]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hnb_nn : (0 : ℝ) ≤ (Pk.nonBotCount X Y : ℝ) := Nat.cast_nonneg _
    nlinarith
  · -- Solves with error `≤ 2^{-k}` (since `2^{-(k + 2)} ≤ 2^{-k}` and `sStar` is valid).
    intro X Y
    obtain ⟨hpos, sStar, hsol_star, hbound⟩ := hkey X Y
    refine ⟨hpos, ?_⟩
    have hout_le_val : Pk.outputCount X Y sStar ≤ Pk.validCount (xorMissingString n m) X Y := by
      rw [PostBPPProtocol.outputCount_eq_card, PostBPPProtocol.validCount_eq_card]
      refine Finset.card_le_card fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨sStar, hr, hsol_star⟩
    have hpow_le : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hnb_nn : (0 : ℝ) ≤ (Pk.nonBotCount X Y : ℝ) := Nat.cast_nonneg _
    have hvalR : (Pk.outputCount X Y sStar : ℝ) ≤
        (Pk.validCount (xorMissingString n m) X Y : ℝ) := by exact_mod_cast hout_le_val
    nlinarith

/-- **Corollary 22** (Section 3.1.3): for `n ≥ 1` and `20 * n ≤ m`, any pseudodeterministic
PostBPP communication protocol solving `XOR-Missing-String(n, m)` with error at most `1 / 3`
requires communication complexity `Ω(m / n)` (explicitly, `m / 2 < 18 * (5 * n + 2) * P.complexity`,
hence `m < 252 * n * P.complexity + 2`). -/
theorem corollary22_pseudodeterministic_lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 20 * n ≤ m)
    (P : PostBPPProtocol (XorList n m) (XorList n m) (BitString n))
    (hpseudo : P.IsPseudodeterministic)
    (hsolves : P.Solves (xorMissingString n m) ((1 : ℝ) / 3)) :
    m / 2 < 18 * (5 * n + 2) * P.complexity := by
  obtain ⟨Pk, _, hsolves_k, hcomp_k⟩ :=
    claim21_pseudodeterministic_amplification P hpseudo hsolves (5 * n)
  have hsolves_k' : Pk.Solves (xorMissingString n m) ((2 : ℝ) ^ (-(5 * (n : ℤ)))) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hsolves_k
  have hlb := theorem4_postBPP_lower_bound hn hm Pk hsolves_k'
  rwa [hcomp_k] at hlb

end Papers.lipics_itcs_2026_37
