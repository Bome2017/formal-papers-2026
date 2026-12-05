module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06405.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Inapproximability of TRMOA, Unscaled User-Count Equivalence, and Witnesses (Theorem 1)

This module completes the formalization of Section 3.3 (**Theorem 1**, `main.tex:333–346`) of
Dildar Ali, Abishek Salaria, Ansh Jasrotia, and Suman Banerjee,
*Tag-specific Regret Minimization Problem in Outdoor Advertising* (`arXiv:2603.06405`):

* Polynomial-time zero-regret certificate checker `checkN3DMAlloc` on Theorem 1's `N3DM → TRMOA`
  instances, yielding unconditional inapproximability (`P = NP` from any polynomial-time
  `τ`-approximation algorithm for `minTRMOA`, and impossibility of any polynomial-time
  approximation assuming `P ≠ NP`).
* Exact regret identity between the literal unscaled disjoint-user realization `n3dmUnscaledModel`
  (Theorem 1 Step 3) and the polynomial-size rational encoding `n3dmToTRMOA`.
* Concrete `n = 2` positive (`optRegret = 0`) and negative (`optRegret > 0`) non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2603_06405.checkN3DMAlloc`: polynomial-time verifier checking whether a candidate
  `TRMOAAlloc` attains zero regret on `n3dmToTRMOA x`.
* `Papers.arxiv_2603_06405.n3dmUnscaledModel`: literal unscaled disjoint-user realization from
  Theorem 1 Step 3.
* `Papers.arxiv_2603_06405.n3dmYesWitness`, `n3dmNoWitness`: concrete `n = 2` witnesses.

## Main results

* `Papers.arxiv_2603_06405.P_eq_NP_of_trmoa_approx`: any polynomial-time `τ`-approximation for
  TRMOA implies `P = NP` (Theorem 1).
* `Papers.arxiv_2603_06405.no_polyTime_trmoa_approx_of_P_ne_NP`: assuming `P ≠ NP`, no
  polynomial-time algorithm approximates TRMOA within any factor `τ` (Theorem 1).
* `Papers.arxiv_2603_06405.n3dmUnscaledModel_totalRegret_eq_scaled`: exact regret equality
  between the literal unscaled user-count model and the scaled polynomial-size rational encoding.
* `Papers.arxiv_2603_06405.n3dmYesWitness_trmoa_zeroRegret`,
  `Papers.arxiv_2603_06405.n3dmNoWitness_trmoa_posRegret`: non-vacuity of `TRMOAZeroRegret` and
  `trmoaZeroPosGap`.
-/

public section

namespace Papers.arxiv_2603_06405

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ## Polynomial-Time Zero-Regret Checker and Inapproximability (Theorem 1) -/

/-- Polynomial-time zero-regret checker on `n3dmToTRMOA x` for a candidate `TRMOAAlloc`. -/
def checkN3DMAlloc (x : N3DMInstance) (alloc : TRMOAAlloc) : Bool :=
  validN3DM x &&
    (alloc.length == x.xs.length) &&
    ((List.range (3 * x.xs.length)).all fun s =>
      decide (alloc.countP (fun S => S.any (· == s)) ≤ 1)) &&
    (alloc.all fun S =>
      (((List.range (3 * x.xs.length)).filter fun s => S.any (· == s)).map
        (n3dmSlotWeight x)).sum == 13 * n3dmConst x + x.target)

private theorem computableInPolyTime_checkN3DMAlloc :
    ComputableInPolyTime (fun p : N3DMInstance × TRMOAAlloc => checkN3DMAlloc p.1 p.2)
      (encPair encN3DM encTRMOAAlloc) encBool := by
  have hvalid : ComputableInPolyTime (fun p : N3DMInstance × TRMOAAlloc => validN3DM p.1)
      (encPair encN3DM encTRMOAAlloc) encBool :=
    computableInPolyTime_validN3DM.comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun p : N3DMInstance × TRMOAAlloc => p.1.xs.length)
      (encPair encN3DM encTRMOAAlloc) encUnary := by fun_prop
  have halloc : ComputableInPolyTime (fun p : N3DMInstance × TRMOAAlloc => p.2)
      (encPair encN3DM encTRMOAAlloc) (encList (encList encUnary)) :=
    computableInPolyTime_id_trmoaAlloc.comp (ComputableInPolyTime.snd _ _)
  have hlen_list : ComputableInPolyTime (fun L : List (List ℕ) => L.length)
      (encList (encList encUnary)) encUnary := by fun_prop
  have hlen_eq : ComputableInPolyTime
      (fun p : N3DMInstance × TRMOAAlloc => p.2.length == p.1.xs.length)
      (encPair encN3DM encTRMOAAlloc) encBool :=
    ComputableInPolyTime.unary_beq (hlen_list.comp halloc) hn
  have hrange3n : ComputableInPolyTime
      (fun p : N3DMInstance × TRMOAAlloc => List.range (3 * p.1.xs.length))
      (encPair encN3DM encTRMOAAlloc) (encList encUnary) := by fun_prop
  have hany_slot : ComputableInPolyTime
      (fun q : ((N3DMInstance × TRMOAAlloc) × ℕ) × List ℕ => q.2.any (· == q.1.2))
      (encPair (encPair (encPair encN3DM encTRMOAAlloc) encUnary) (encList encUnary)) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  have hcnt_slot : ComputableInPolyTime
      (fun q : (N3DMInstance × TRMOAAlloc) × ℕ => q.1.2.countP fun S => S.any (· == q.2))
      (encPair (encPair encN3DM encTRMOAAlloc) encUnary) encUnary :=
    ComputableInPolyTime.countPWithInput
      (halloc.comp (ComputableInPolyTime.fst _ _)) hany_slot
  have hdisj : ComputableInPolyTime
      (fun p : N3DMInstance × TRMOAAlloc =>
        (List.range (3 * p.1.xs.length)).all fun s =>
          decide (p.2.countP (fun S => S.any (· == s)) ≤ 1))
      (encPair encN3DM encTRMOAAlloc) encBool :=
    ComputableInPolyTime.allWithInput hrange3n
      (ComputableInPolyTime.unary_le' hcnt_slot (.const 1))
  have hfilt_slots : ComputableInPolyTime
      (fun q : (N3DMInstance × TRMOAAlloc) × List ℕ =>
        (List.range (3 * q.1.1.xs.length)).filter fun s => q.2.any (· == s))
      (encPair (encPair encN3DM encTRMOAAlloc) (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (hrange3n.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop))
  have hw_mapped : ComputableInPolyTime
      (fun q : (N3DMInstance × TRMOAAlloc) × List ℕ =>
        ((List.range (3 * q.1.1.xs.length)).filter fun s => q.2.any (· == s)).map
          (n3dmSlotWeight q.1.1))
      (encPair (encPair encN3DM encTRMOAAlloc) (encList encUnary)) (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (q : (N3DMInstance × TRMOAAlloc) × List ℕ) (s : ℕ) => n3dmSlotWeight q.1.1 s)
      hfilt_slots
      (computableInPolyTime_n3dmSlotWeight.comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _)) |>.prod (ComputableInPolyTime.snd _ _)))
  have hsum_w : ComputableInPolyTime
      (fun q : (N3DMInstance × TRMOAAlloc) × List ℕ =>
        (((List.range (3 * q.1.1.xs.length)).filter fun s => q.2.any (· == s)).map
          (n3dmSlotWeight q.1.1)).sum)
      (encPair (encPair encN3DM encTRMOAAlloc) (encList encUnary)) encNat :=
    ComputableInPolyTime.binary_sum.comp hw_mapped
  have htargetW : ComputableInPolyTime
      (fun q : (N3DMInstance × TRMOAAlloc) × List ℕ =>
        13 * n3dmConst q.1.1 + q.1.1.target)
      (encPair (encPair encN3DM encTRMOAAlloc) (encList encUnary)) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 13)
        (computableInPolyTime_n3dmConst.comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
      (computableInPolyTime_targetN3DM.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hweights : ComputableInPolyTime
      (fun p : N3DMInstance × TRMOAAlloc =>
        p.2.all fun S =>
          (((List.range (3 * p.1.xs.length)).filter fun s => S.any (· == s)).map
            (n3dmSlotWeight p.1)).sum == 13 * n3dmConst p.1 + p.1.target)
      (encPair encN3DM encTRMOAAlloc) encBool :=
    ComputableInPolyTime.allWithInput halloc (ComputableInPolyTime.beq hsum_w htargetW)
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact hand.comp ((hand.comp ((hand.comp (hvalid.prod hlen_eq)).prod hdisj)).prod hweights)

private theorem sum_filter_range_eq_finset {n : ℕ} (S : List ℕ) (f : ℕ → ℕ) :
    (((List.range n).filter fun s => S.any (· == s)).map f).sum =
      ∑ s ∈ (S.filterMap fun s => if h : s < n then some (⟨s, h⟩ : Fin n) else none).toFinset,
        f s.1 := by
  have hnodup : ((List.range n).filter fun s => S.any (· == s)).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun s hs => ⟨s, by
      have hmem := List.mem_toFinset.mp hs
      exact List.mem_range.mp (List.mem_filter.mp hmem).1⟩)
    (fun s hs => by
      have hmem := List.mem_filter.mp (List.mem_toFinset.mp hs)
      obtain ⟨s', hs', heq⟩ := List.any_eq_true.mp hmem.2
      simp only [beq_iff_eq] at heq
      subst heq
      simp only [List.mem_toFinset, List.mem_filterMap, Option.dite_none_right_eq_some,
        Option.some.injEq]
      exact ⟨s', hs', List.mem_range.mp hmem.1, rfl⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun s hs => by
      simp only [List.mem_toFinset, List.mem_filterMap, Option.dite_none_right_eq_some,
        Option.some.injEq] at hs
      obtain ⟨s', hs', hlt, heq⟩ := hs
      have hs'eq : s' = s.1 := congrArg Fin.val heq
      subst hs'eq
      refine ⟨s.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr hlt, List.any_eq_true.mpr ⟨s.1, hs', by simp⟩⟩), Fin.ext rfl⟩)
    (fun _ _ => rfl)

private theorem countP_any_eq_card_fin (alloc : TRMOAAlloc) (s : ℕ) :
    alloc.countP (fun S => S.any (· == s)) =
      #{a : Fin alloc.length | alloc[a].any (· == s) = true} := by
  induction alloc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.countP_cons, ih]
    let emb : Fin tl.length ↪ Fin (hd :: tl).length := Fin.succEmb _
    have hsplit : (Finset.univ.filter fun a : Fin (hd :: tl).length =>
          (hd :: tl)[a].any (· == s) = true) =
        (if hd.any (· == s) = true then {(0 : Fin (hd :: tl).length)} else ∅) ∪
          (Finset.univ.filter fun a : Fin tl.length => tl[a].any (· == s) = true).map emb := by
      ext a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · by_cases hh : hd.any (· == s) = true
        · rw [ite_eq_left hh]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, hh, Finset.mem_union, Finset.mem_singleton, true_or]
        · rw [ite_eq_right hh]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, Finset.empty_union, Finset.mem_map, emb, Fin.succEmb,
            Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false]
          exact iff_of_false hh id
      · by_cases hh : hd.any (· == s) = true
        · rw [ite_eq_left hh]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, Fin.val_succ,
            List.getElem_cons_succ, Finset.mem_union, Finset.mem_singleton, Fin.succ_ne_zero,
            false_or, Finset.mem_map, emb, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
            exists_eq_right]
        · rw [ite_eq_right hh]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, Fin.val_succ,
            List.getElem_cons_succ, Finset.empty_union, Finset.mem_map, emb, Fin.succEmb,
            Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
    have hdj : Disjoint (if hd.any (· == s) = true then {(0 : Fin (hd :: tl).length)} else ∅)
        ((Finset.univ.filter fun a : Fin tl.length => tl[a].any (· == s) = true).map emb) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨a', -, rfl⟩ := Finset.mem_map.mp ha2
      by_cases hh : hd.any (· == s) = true
      · rw [ite_eq_left hh] at ha1
        exact Fin.succ_ne_zero a' (Finset.mem_singleton.mp ha1)
      · rw [ite_eq_right hh] at ha1
        exact Finset.notMem_empty _ ha1
    rw [hsplit, Finset.card_union_of_disjoint hdj, Finset.card_map]
    by_cases hh : hd.any (· == s) = true <;> simp [hh, Nat.add_comm]

private theorem checkN3DMAlloc_eq_true_of_zeroRegret {x : N3DMInstance}
    (hv : validN3DM x = true) {alloc : TRMOAAlloc}
    (hfeas : (n3dmToTRMOA x).IsValidAlloc alloc)
    (hzero : (n3dmToTRMOA x).allocRegret alloc = 0) :
    checkN3DMAlloc x alloc = true := by
  have hdem : (n3dmToTRMOA x).demands.length = x.xs.length := n3dmToTRMOA_demands_length hv
  have hslots : (n3dmToTRMOA x).numSlots = 3 * x.xs.length := n3dmToTRMOA_numSlots hv
  have hWdisj := (n3dmToTRMOA x).isDisjointAllocation_allocToFinset hfeas
  obtain ⟨hlen, -, hdisj⟩ := ((n3dmToTRMOA x).isValidAlloc_iff alloc).mp hfeas
  rw [TRMOAInstance.allocRegret_eq] at hzero
  have hsums := (n3dmToTRMOA_totalRegret_eq_zero_iff hv hWdisj).mp hzero
  simp only [checkN3DMAlloc, hv, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨⟨hlen.trans hdem, fun s _ => ?_⟩, fun S hS => ?_⟩
  · rw [countP_any_eq_card_fin, Finset.card_le_one]
    intro a₁ ha₁ a₂ ha₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
      beq_iff_eq] at ha₁ ha₂
    obtain ⟨s₁, hs₁, h1eq⟩ := ha₁
    obtain ⟨s₂, hs₂, h2eq⟩ := ha₂
    subst h1eq; subst h2eq
    by_contra hne
    exact hdisj ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) s₂ hs₁ hs₂
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hS
    have ha := hsums ⟨k, by omega⟩
    rw [sum_filter_range_eq_finset]
    have hset_eq :
        ∑ s ∈ (alloc[k].filterMap fun s =>
            if h : s < 3 * x.xs.length then some (⟨s, h⟩ : Fin (3 * x.xs.length))
            else none).toFinset,
          n3dmSlotWeight x s.1 =
        ∑ s ∈ (n3dmToTRMOA x).allocToFinset alloc ⟨k, by omega⟩, n3dmSlotWeight x s.1 := by
      refine Finset.sum_bij (fun s _ => ⟨s.1, by omega⟩)
        (fun s hs => ?_) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun s hs => ⟨⟨s.1, by omega⟩, ?_, Fin.ext rfl⟩) (fun _ _ => rfl)
      · rw [TRMOAInstance.mem_allocToFinset_iff hk]
        simp only [List.mem_toFinset, List.mem_filterMap, Option.dite_none_right_eq_some,
          Option.some.injEq] at hs
        obtain ⟨s', hs', _, heq⟩ := hs
        have hval : s' = s.1 := by simpa using congrArg Fin.val heq
        exact hval ▸ hs'
      · rw [TRMOAInstance.mem_allocToFinset_iff hk] at hs
        simp only [List.mem_toFinset, List.mem_filterMap, Option.dite_none_right_eq_some,
          Option.some.injEq]
        exact ⟨s.1, hs, by omega, Fin.ext rfl⟩
    exact hset_eq.trans ha

private theorem mem_N3DM_of_checkN3DMAlloc {x : N3DMInstance} {alloc : TRMOAAlloc}
    (h : checkN3DMAlloc x alloc = true) : x ∈ N3DM := by
  simp only [checkN3DMAlloc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨hv, hlen⟩, hdisj⟩, hweights⟩ := h
  let n := x.xs.length
  let W : Fin n → Finset (Fin (3 * n)) := fun i =>
    ((alloc[i.1]'(by rw [hlen]; exact i.2)).filterMap fun s =>
      if hlt : s < 3 * n then some ⟨s, hlt⟩ else none).toFinset
  refine mem_N3DM_of_slotWeight_sum hv (W := W) (fun i j hne => ?_) (fun i => ?_)
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [W, List.mem_toFinset, List.mem_filterMap, Option.dite_none_right_eq_some,
      Option.some.injEq] at hs1 hs2
    obtain ⟨s₁, hs₁, _, heq1⟩ := hs1
    obtain ⟨s₂, hs₂, _, heq2⟩ := hs2
    have h1 : s₁ = s.1 := congrArg Fin.val heq1
    have h2 : s₂ = s.1 := congrArg Fin.val heq2
    subst h1
    have hcnt := hdisj s.1 s.2
    have hge2 : 2 ≤ alloc.countP (fun S => S.any (· == s.1)) := by
      rw [countP_any_eq_card_fin]
      let ai : Fin alloc.length := ⟨i.1, by rw [hlen]; exact i.2⟩
      let aj : Fin alloc.length := ⟨j.1, by rw [hlen]; exact j.2⟩
      have hne' : ai ≠ aj := fun h => hne (Fin.ext (by simpa [ai, aj] using congrArg Fin.val h))
      have hmi : ai ∈ Finset.univ.filter fun a : Fin alloc.length =>
          alloc[a].any (· == s.1) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ⟨s.1, hs₁, by simp⟩⟩
      have hmj : aj ∈ Finset.univ.filter fun a : Fin alloc.length =>
          alloc[a].any (· == s.1) = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ⟨s₂, hs₂, by simp [h2]⟩⟩
      calc 2 = ({ai, aj} : Finset (Fin alloc.length)).card := (Finset.card_pair hne').symm
        _ ≤ _ := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hmi, Finset.singleton_subset_iff.mpr hmj⟩)
    omega
  · have hw := hweights _ (List.getElem_mem (by rw [hlen]; exact i.2))
    rw [sum_filter_range_eq_finset] at hw
    exact hw

/-- **Theorem 1 (Inapproximability)**: if ANY polynomial-time algorithm `A` approximates `minTRMOA`
within ANY factor `τ : TRMOAInstance → ℝ` (in particular, any constant factor `τ`), then
`P enc = NP enc` for every encoding `enc`. -/
theorem P_eq_NP_of_trmoa_approx {τ : TRMOAInstance → ℝ} {A : TRMOAInstance → TRMOAAlloc}
    (hA : ComputableInPolyTime A encTRMOA encTRMOAAlloc)
    (happrox : minTRMOA.IsApprox τ A) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have hdec : ComputableInPolyTime (fun x : N3DMInstance => checkN3DMAlloc x (A (n3dmToTRMOA x)))
      encN3DM encBool :=
    computableInPolyTime_checkN3DMAlloc.comp
      (ComputableInPolyTime.prod (by fun_prop) (hA.comp computableInPolyTime_n3dmToTRMOA))
  have hN3DM_P : N3DM ∈ P encN3DM := by
    refine ⟨fun x => checkN3DMAlloc x (A (n3dmToTRMOA x)), hdec, fun x => ?_⟩
    constructor
    · intro hx
      have hv : validN3DM x = true := validN3DM_of_mem hx
      have hval : (n3dmToTRMOA x).IsValid := n3dmToTRMOA_isValid x
      have hopt0 : (n3dmToTRMOA x).optRegret = 0 :=
        ((mem_TRMOAZeroRegret_iff _).mp ((n3dmToTRMOA_zeroRegret_iff x).mpr hx)).2
      obtain ⟨hfeas, hcost⟩ := minTRMOA_isApprox_spec happrox hval
      rw [hopt0, mul_zero] at hcost
      have hge0 : 0 ≤ (n3dmToTRMOA x).allocRegret (A (n3dmToTRMOA x)) := by
        rw [TRMOAInstance.allocRegret_eq]
        exact (n3dmToTRMOA x).toModel.totalRegret_nonneg (TRMOAInstance.isValid_isWellPosed hval)
          ((n3dmToTRMOA x).isDisjointAllocation_allocToFinset hfeas)
      exact checkN3DMAlloc_eq_true_of_zeroRegret hv hfeas (le_antisymm hcost hge0)
    · intro htrue
      exact mem_N3DM_of_checkN3DMAlloc htrue
  exact P_subset_NP.antisymm fun L hL => (n3dm_npHard enc L hL).mem_P hN3DM_P

/-- **Theorem 1 (Corollary, assuming `P ≠ NP`)**: no polynomial-time algorithm can approximate
TRMOA within any factor `τ` (in particular, any constant factor). -/
theorem no_polyTime_trmoa_approx_of_P_ne_NP {α : Type} {enc : α ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) (τ : TRMOAInstance → ℝ) :
    ¬ ∃ A : TRMOAInstance → TRMOAAlloc,
        ComputableInPolyTime A encTRMOA encTRMOAAlloc ∧ minTRMOA.IsApprox τ A := by
  rintro ⟨A, hA, happrox⟩
  exact hPneNP (P_eq_NP_of_trmoa_approx hA happrox enc)

/-! ## Literal Unscaled Disjoint-User Realization (Theorem 1 Step 3) -/

/-- Literal unscaled disjoint-user realization of Theorem 1 Step 3 (`main.tex:338`):
for each slot `s ∈ Fin (3 * n)`, create `n3dmSlotWeight x s` distinct users observed with
probability `1` exclusively on slot `s`, with advertiser demand `13 * c + x.target`, payment `1`,
and penalty ratio `δ = 1/2`. -/
noncomputable def n3dmUnscaledModel (x : N3DMInstance) :
    TRMOAModel (Σ s : Fin (3 * x.xs.length), Fin (n3dmSlotWeight x s.1))
      (Fin (3 * x.xs.length)) Unit (Fin x.xs.length) where
  users := Finset.univ
  slots := Finset.univ
  advertisers := Finset.univ
  prob u b _ := if u.1 = b then 1 else 0
  advTags _ := {()}
  demand _ := ((13 * n3dmConst x + x.target : ℕ) : ℝ)
  payment _ := 1
  delta := 1 / 2

/-- In `n3dmUnscaledModel x`, the tag-specific influence of any slot set `S` is the exact unscaled
weight sum `∑ s ∈ S, n3dmSlotWeight x s.1` (Theorem 1 Step 3). -/
theorem n3dmUnscaledModel_advInfluence (x : N3DMInstance) (a : Fin x.xs.length)
    (S : Finset (Fin (3 * x.xs.length))) :
    (n3dmUnscaledModel x).advInfluence a S = ∑ s ∈ S, (n3dmSlotWeight x s.1 : ℝ) := by
  have hadd := tagSlotInfluence_eq_sum_of_disjoint_users
    (n3dmUnscaledModel x).users (n3dmUnscaledModel x).prob ((n3dmUnscaledModel x).advTags a)
    Sigma.fst (fun u _ b hne => ite_eq_right (Ne.symm hne)) S
  rw [TRMOAModel.advInfluence_eq, hadd]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tagSlotInfluence_singleton]
  simp only [n3dmUnscaledModel]
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp
  · intro s' _ hne
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right hne
  · intro hnot
    exact absurd (Finset.mem_univ s) hnot

/-- **Exact Regret Preservation Between Unscaled and Scaled Theorem 1 Models**:
on every valid `N3DMInstance`, scaling all influences and demands by `1 / (10 * c)` preserves the
exact total regret of every allocation identically. -/
theorem n3dmUnscaledModel_totalRegret_eq_scaled {x : N3DMInstance} (hv : validN3DM x = true)
    (W : Fin x.xs.length → Finset (Fin (3 * x.xs.length))) :
    (n3dmUnscaledModel x).totalRegret W =
      (n3dmToTRMOA x).toModel.totalRegret
        (fun a =>
          have hdem := n3dmToTRMOA_demands_length hv
          have hslots := n3dmToTRMOA_numSlots hv
          (W ⟨a.1, by omega⟩).map
            ⟨fun s => ⟨s.1, by omega⟩,
              fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
  have hdem := n3dmToTRMOA_demands_length hv
  have hslots := n3dmToTRMOA_numSlots hv
  have hMpos : (0 : ℝ) < ((10 * n3dmConst x : ℕ) : ℝ) := by
    have := n3dmConst_pos x
    exact_mod_cast (show 0 < 10 * n3dmConst x by omega)
  rw [TRMOAModel.totalRegret_eq, TRMOAModel.totalRegret_eq, n3dmToTRMOA_advertisers]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
  rw [TRMOAModel.advRegret_eq, TRMOAModel.advRegret_eq,
    n3dmUnscaledModel_advInfluence, n3dmToTRMOA_advInfluence hv, Finset.sum_map,
    n3dmToTRMOA_demand hv, n3dmToTRMOA_payment hv, n3dmToTRMOA_delta hv]
  change advertiserRegret 1 ((13 * n3dmConst x + x.target : ℕ) : ℝ) (1 / 2)
      (∑ s ∈ W i, (n3dmSlotWeight x s.1 : ℝ)) =
    advertiserRegret 1 (((13 * n3dmConst x + x.target : ℕ) : ℝ) / ((10 * n3dmConst x : ℕ) : ℝ))
      (1 / 2) ((∑ s ∈ W i, (n3dmSlotWeight x s.1 : ℝ)) / ((10 * n3dmConst x : ℕ) : ℝ))
  have hscale := advertiserRegret_scale (u := 1) (σ := ((13 * n3dmConst x + x.target : ℕ) : ℝ))
    (δ := 1 / 2) (inf := ∑ s ∈ W i, (n3dmSlotWeight x s.1 : ℝ))
    (c := ((10 * n3dmConst x : ℕ) : ℝ)⁻¹) (inv_pos.mpr hMpos)
  simpa only [div_eq_mul_inv, mul_comm] using hscale.symm

/-! ## Non-Vacuity Witnesses (Concrete `n = 2` Positive and Negative Instances) -/

/-- Concrete `n = 2` positive N3DM witness: `X = [1, 2], Y = [3, 4], Z = [5, 3], target = 9`
(`1 + 3 + 5 = 9` and `2 + 4 + 3 = 9`). -/
def n3dmYesWitness : N3DMInstance :=
  ⟨[1, 2], [3, 4], [5, 3], 9⟩

/-- Concrete `n = 2` negative N3DM witness satisfying the total-sum invariant (`8 = 2 * 4`):
`X = [1, 1], Y = [1, 1], Z = [1, 3], target = 4`. -/
def n3dmNoWitness : N3DMInstance :=
  ⟨[1, 1], [1, 1], [1, 3], 4⟩

/-- Non-vacuity of `TRMOAZeroRegret` and `n3dmToTRMOA`: the `n = 2` positive witness produces a
well-posed 6-slot, 2-advertiser TRMOA instance with `optRegret = 0`. -/
theorem n3dmYesWitness_trmoa_zeroRegret :
    n3dmYesWitness ∈ N3DM ∧
      (n3dmToTRMOA n3dmYesWitness).IsValid ∧
      (n3dmToTRMOA n3dmYesWitness).optRegret = 0 := by
  have hmem : n3dmYesWitness ∈ N3DM := by
    rw [mem_N3DM_iff]
    refine ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun i => ?_⟩
    fin_cases i <;> decide
  have htr := (mem_TRMOAZeroRegret_iff _).mp ((n3dmToTRMOA_zeroRegret_iff n3dmYesWitness).mpr hmem)
  exact ⟨hmem, htr.1, htr.2⟩

/-- Non-vacuity of `trmoaZeroPosGap.no`: the `n = 2` negative witness produces a well-posed 6-slot,
2-advertiser TRMOA instance with strictly positive optimal regret. -/
theorem n3dmNoWitness_trmoa_posRegret :
    n3dmNoWitness ∉ N3DM ∧
      (n3dmToTRMOA n3dmNoWitness).IsValid ∧
      0 < (n3dmToTRMOA n3dmNoWitness).optRegret := by
  have hnot : n3dmNoWitness ∉ N3DM := by
    rw [mem_N3DM_iff]
    rintro ⟨_, _, πY, πZ, h⟩
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have hne : πZ ⟨0, by decide⟩ ≠ πZ ⟨1, by decide⟩ := fun heq =>
      absurd (congrArg Fin.val (πZ.injective heq)) (by decide)
    generalize hz0 : πZ ⟨0, by decide⟩ = z0
    generalize hz1 : πZ ⟨1, by decide⟩ = z1
    generalize hy0 : πY ⟨0, by decide⟩ = y0
    generalize hy1 : πY ⟨1, by decide⟩ = y1
    simp only [hz0, hy0] at h0
    simp only [hz1, hy1] at h1
    rw [hz0, hz1] at hne
    fin_cases z0 <;> fin_cases z1 <;> fin_cases y0 <;> fin_cases y1 <;>
      simp_all [n3dmNoWitness]
  have hval := n3dmToTRMOA_isValid n3dmNoWitness
  have hge : 0 ≤ (n3dmToTRMOA n3dmNoWitness).optRegret := by
    rw [TRMOAInstance.optRegret_eq]
    exact (n3dmToTRMOA n3dmNoWitness).toModel.optRegret_nonneg
      (TRMOAInstance.isValid_isWellPosed hval)
  have hne : (n3dmToTRMOA n3dmNoWitness).optRegret ≠ 0 := fun h0 =>
    hnot ((n3dmToTRMOA_zeroRegret_iff n3dmNoWitness).mp
      ((mem_TRMOAZeroRegret_iff _).mpr ⟨hval, h0⟩))
  exact ⟨hnot, hval, lt_of_le_of_ne hge hne.symm⟩

end Papers.arxiv_2603_06405
