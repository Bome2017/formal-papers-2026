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
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.MultilinearSimulation
import Papers.lipics_itcs_2026_37.OracleSliceCircuits
import Papers.lipics_itcs_2026_37.PostBPPCommunication

/-!
# Stage Diagonalization and Han–Hemaspaandra–Thierauf Simulation for Theorem 3

This module provides the communication-to-diagonalization bridge for Theorem 3 (Section 3.2):

- `stage_diagonalize_postBPP`: given a family of single-input PostBPP protocols `S x` for
  `x : BitString ℓ` whose truth-table amplification complexity fits in `m / 2`, Theorem 4 and a
  Hoeffding union bound yield `(X, Y)` and `(a, b)` such that the non-solution `(X a) ⊕ (Y b)`
  agrees with every input `x` satisfying the PostBPP promise under `S x`.
- `maeToPostBPP_single` and `maeToPostBPP_single_correct`: the Han–Hemaspaandra–Thierauf
  reduction simulating a single-input `MA_E` verifier querying `mleOracle A` as a PostBPP
  communication protocol between `oracleHalf A false` and `oracleHalf A true`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Turing Turing.MultiTapeTM
  Turing.MultiTapePTM Finset

private theorem pmf_pi_uniform_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (s : Finset (ι → α)) :
    ((PMF.pi fun _ : ι => PMF.uniformOfFintype α).toOuterMeasure (s : Set (ι → α))).toReal =
      (s.card : ℝ) / (Fintype.card (ι → α) : ℝ) := by
  rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff (p := p) (s := Set.univ)).mpr (Set.subset_univ _)))

/-! ### Stage Diagonalization Lemma (Using Theorem 4 + Hoeffding Union Bound) -/

/-- Pad a single-input PostBPP protocol `P` with `P.randBits + 10` extra public coins so that
postselection always succeeds with positive probability while shifting any input satisfying the
`≥ 2/3` PostBPP promise to conditional accuracy `≥ 3/5`. -/
private noncomputable def padPostBPP {X Y : Type*} (P : PostBPPProtocol X Y Bool) :
    PostBPPProtocol X Y Bool where
  randBits := (P.randBits + 10) + P.randBits
  commBits := P.commBits
  proto R :=
    if BitString.fstBits R = (fun _ => false) then
      Protocol.output (some false)
    else
      P.proto (BitString.sndBits R)
  depth_le R := by
    split_ifs
    · simp
    · exact P.depth_le _

private theorem padPostBPP_nonBot_pos {X Y : Type*} (P : PostBPPProtocol X Y Bool) (x : X) (y : Y) :
    0 < (padPostBPP P).nonBotCount x y := by
  classical
  rw [PostBPPProtocol.nonBotCount_eq_card]
  unfold padPostBPP
  refine Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hfst : BitString.fstBits (a := P.randBits + 10) (b := P.randBits) (fun _ => false) =
      fun _ => false := rfl
  simp [hfst]

private theorem padPostBPP_preserves_good {X Y : Type*} (P : PostBPPProtocol X Y Bool)
    (x : X) (y : Y) (b : Bool)
    (hpos : 0 < P.nonBotCount x y)
    (hgood : (2 : ℝ) / 3 * (P.nonBotCount x y : ℝ) ≤ (P.outputCount x y b : ℝ)) :
    (3 : ℝ) / 5 * ((padPostBPP P).nonBotCount x y : ℝ) ≤
      ((padPostBPP P).outputCount x y b : ℝ) := by
  classical
  let e : BitString ((P.randBits + 10) + P.randBits) ≃
      BitString (P.randBits + 10) × BitString P.randBits :=
    { toFun := fun R => (BitString.fstBits R, BitString.sndBits R)
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun R => BitString.append_fstBits_sndBits R
      right_inv := fun ⟨u, v⟩ => Prod.ext (BitString.fstBits_append u v)
        (BitString.sndBits_append u v) }
  have hnb_eq : (padPostBPP P).nonBotCount x y =
      2 ^ P.randBits + (2 ^ (P.randBits + 10) - 1) * P.nonBotCount x y := by
    rw [PostBPPProtocol.nonBotCount_eq_card, PostBPPProtocol.nonBotCount_eq_card]
    unfold padPostBPP
    let S := Finset.univ.filter fun p : BitString (P.randBits + 10) × BitString P.randBits =>
      (if p.1 = (fun _ => false) then Protocol.output (some false) else P.proto p.2).run x y ≠ none
    have hcard_e : (Finset.univ.filter fun R : BitString ((P.randBits + 10) + P.randBits) =>
        (if BitString.fstBits R = (fun _ => false) then Protocol.output (some false)
          else P.proto (BitString.sndBits R)).run x y ≠ none).card = S.card := by
      refine Finset.card_bij (fun R _ => e R)
        (fun R hR => by
          rw [Finset.mem_filter] at hR ⊢
          exact ⟨Finset.mem_univ _, hR.2⟩)
        (fun R₁ _ R₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, by
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [e, BitString.fstBits_append, BitString.sndBits_append] using hp.2,
          e.apply_symm_apply p⟩)
    rw [hcard_e]
    let S0 : Finset (BitString (P.randBits + 10) × BitString P.randBits) :=
      ({(fun _ => false)} : Finset (BitString (P.randBits + 10))) ×ˢ Finset.univ
    let S1 : Finset (BitString (P.randBits + 10) × BitString P.randBits) :=
      (Finset.univ.erase (fun _ => false)) ×ˢ
        (Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y ≠ none)
    have hSeq : S = S0 ∪ S1 := by
      ext ⟨u, v⟩
      simp only [S, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, ne_eq]
      by_cases hu : u = (fun _ => false) <;> simp [hu]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h0 h1
      have hu0 := Finset.mem_singleton.mp (Finset.mem_product.mp h0).1
      have hu1 := (Finset.mem_erase.mp (Finset.mem_product.mp h1).1).1
      exact hu1 hu0
    rw [hSeq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_singleton, one_mul, Finset.card_univ, BitString.card,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card]
  have hout_ge : (2 ^ (P.randBits + 10) - 1) * P.outputCount x y b ≤
      (padPostBPP P).outputCount x y b := by
    let S1 : Finset (BitString (P.randBits + 10) × BitString P.randBits) :=
      (Finset.univ.erase (fun _ => false)) ×ˢ
        (Finset.univ.filter fun r : BitString P.randBits => (P.proto r).run x y = some b)
    have hS1_card : S1.card = (2 ^ (P.randBits + 10) - 1) * P.outputCount x y b := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        BitString.card, PostBPPProtocol.outputCount_eq_card]
    rw [← hS1_card, PostBPPProtocol.outputCount_eq_card]
    unfold padPostBPP
    refine Finset.card_le_card_of_injOn (fun p => e.symm p) (fun ⟨u, v⟩ hp => ?_)
      (fun p₁ _ p₂ _ h => e.symm.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hu_ne : u ≠ (fun _ => false) := (Finset.mem_erase.mp hu).1
    have hv_eq : (P.proto v).run x y = some b := (Finset.mem_filter.mp hv).2
    simpa [e, BitString.fstBits_append, BitString.sndBits_append, hu_ne] using hv_eq
  have hnb1 : (1 : ℝ) ≤ (P.nonBotCount x y : ℝ) := by exact_mod_cast hpos
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P.randBits := one_le_pow₀ (by norm_num)
  have hnbR : ((padPostBPP P).nonBotCount x y : ℝ) =
      (2 : ℝ) ^ P.randBits + ((2 : ℝ) ^ (P.randBits + 10) - 1) * (P.nonBotCount x y : ℝ) := by
    rw [hnb_eq]
    have h1le : 1 ≤ 2 ^ (P.randBits + 10) := Nat.one_le_pow _ _ (by decide)
    push_cast [Nat.cast_sub h1le]
    rfl
  have houtR : ((2 : ℝ) ^ (P.randBits + 10) - 1) * (P.outputCount x y b : ℝ) ≤
      ((padPostBPP P).outputCount x y b : ℝ) := by
    have h1le : 1 ≤ 2 ^ (P.randBits + 10) := Nat.one_le_pow _ _ (by decide)
    have hcast : (((2 ^ (P.randBits + 10) - 1) * P.outputCount x y b : ℕ) : ℝ) ≤
        ((padPostBPP P).outputCount x y b : ℝ) := by exact_mod_cast hout_ge
    simpa [Nat.cast_sub h1le] using hcast
  have hpow10 : (2 : ℝ) ^ (P.randBits + 10) = 1024 * (2 : ℝ) ^ P.randBits := by
    rw [pow_add]
    norm_num
    ring
  rw [hnbR, hpow10]
  rw [hpow10] at houtR
  have hcoef : (0 : ℝ) ≤ 1024 * (2 : ℝ) ^ P.randBits - 1 := by linarith
  have hstep := mul_le_mul_of_nonneg_left hgood hcoef
  have hprod1 : (2 : ℝ) ^ P.randBits ≤ (2 : ℝ) ^ P.randBits * (P.nonBotCount x y : ℝ) := by
    nlinarith
  have hprod2 : (P.nonBotCount x y : ℝ) ≤ (2 : ℝ) ^ P.randBits * (P.nonBotCount x y : ℝ) := by
    nlinarith
  linarith

/-- **Stage Diagonalization Lemma** (Section 3.2): given parameters `ℓ ≥ 1`, `n = 2 ^ ℓ`,
`20 * n ≤ m`, and a family of single-input PostBPP protocols `S x` on `XorList n m × XorList n m`
whose aggregate truth-table amplification complexity fits in `m / 2`, there exist inputs `(X, Y)`
and indices `a, b : Fin m` such that the non-solution `α = (X a) ⊕ (Y b)` agrees with every input
`x : BitString ℓ` that satisfies the PostBPP promise under `S x`. -/
theorem stage_diagonalize_postBPP {ℓ m Kr Kc : ℕ} (hℓ : 1 ≤ ℓ)
    (hm : 20 * 2 ^ ℓ ≤ m)
    (S : BitString ℓ → PostBPPProtocol (XorList (2 ^ ℓ) m) (XorList (2 ^ ℓ) m) Bool)
    (hKr : ∀ x, (S x).randBits ≤ Kr) (hKc : ∀ x, (S x).commBits ≤ Kc)
    (hcomp : 2 ^ ℓ * (1000 * 2 ^ ℓ + 1) * (2 * Kr + 10 + Kc) ≤ m / 2) :
    ∃ (X Y : XorList (2 ^ ℓ) m) (a b : Fin m),
      ∀ (x : BitString ℓ) (bit : Bool),
        0 < (S x).nonBotCount X Y →
        (2 : ℝ) / 3 * ((S x).nonBotCount X Y : ℝ) ≤ ((S x).outputCount X Y bit : ℝ) →
        xor (X a (BitString.equivFin ℓ x)) (Y b (BitString.equivFin ℓ x)) = bit := by
  classical
  let n := 2 ^ ℓ
  let R := 1000 * n + 1
  have hn_ge2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hn_pos : 1 ≤ n := by omega
  let S' (x : BitString ℓ) := padPostBPP (S x)
  let Kr' : ℕ := 2 * Kr + 10
  have hS'_r : ∀ x, (S' x).randBits ≤ Kr' := fun x => by
    change ((S x).randBits + 10) + (S x).randBits ≤ 2 * Kr + 10
    have := hKr x
    omega
  have hS'_c : ∀ x, (S' x).commBits ≤ Kc := fun x => by
    change (S x).commBits ≤ Kc
    exact hKc x
  let U (x : BitString ℓ) : PostBPPProtocol (XorList n m) (XorList n m) Bool :=
    { randBits := Kr'
      commBits := Kc
      proto := fun r => (S' x).proto (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩)
      depth_le := fun r => ((S' x).depth_le _).trans (hS'_c x) }
  have hU_nb : ∀ x X Y, (U x).nonBotCount X Y =
      2 ^ (Kr' - (S' x).randBits) * (S' x).nonBotCount X Y := by
    intro x X Y
    rw [PostBPPProtocol.nonBotCount_eq_card, PostBPPProtocol.nonBotCount_eq_card]
    dsimp only [U]
    let e : BitString Kr' ≃ BitString (S' x).randBits × BitString (Kr' - (S' x).randBits) :=
      { toFun := fun r =>
          (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩,
           fun j => r ⟨(S' x).randBits + j.val, by omega⟩)
        invFun := fun p idx =>
          if h : idx.val < (S' x).randBits then p.1 ⟨idx.val, h⟩
          else p.2 ⟨idx.val - (S' x).randBits, by omega⟩
        left_inv := fun r => by
          funext idx
          by_cases h : idx.val < (S' x).randBits
          · simp [h]
          · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp [i.isLt]
          · have hge : ¬((S' x).randBits + i.val < (S' x).randBits) := by omega
            simp [hge] }
    have hcard := Finset.card_bij (fun (r : BitString Kr') _ => e r)
      (s := Finset.univ.filter fun r : BitString Kr' =>
        ((S' x).proto fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩).run X Y ≠ none)
      (t := (Finset.univ.filter fun r : BitString (S' x).randBits =>
        ((S' x).proto r).run X Y ≠ none) ×ˢ
        (Finset.univ : Finset (BitString (Kr' - (S' x).randBits))))
      (fun r hr => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _⟩)
      (fun r₁ _ r₂ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : (fun i : Fin (S' x).randBits =>
            e.symm p ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩) = p.1 := by
          funext i; simp [e, i.isLt]
        rw [h1]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,
        e.apply_symm_apply p⟩)
    rw [hcard, Finset.card_product, Finset.card_univ, BitString.card, mul_comm]
  have hU_out : ∀ x X Y bit, (U x).outputCount X Y bit =
      2 ^ (Kr' - (S' x).randBits) * (S' x).outputCount X Y bit := by
    intro x X Y bit
    let e : BitString Kr' ≃ BitString (S' x).randBits × BitString (Kr' - (S' x).randBits) :=
      { toFun := fun r =>
          (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩,
           fun j => r ⟨(S' x).randBits + j.val, by omega⟩)
        invFun := fun p idx =>
          if h : idx.val < (S' x).randBits then p.1 ⟨idx.val, h⟩
          else p.2 ⟨idx.val - (S' x).randBits, by omega⟩
        left_inv := fun r => by
          funext idx
          by_cases h : idx.val < (S' x).randBits
          · simp [h]
          · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp [i.isLt]
          · have hge : ¬((S' x).randBits + i.val < (S' x).randBits) := by omega
            simp [hge] }
    have hcard := Finset.card_bij (fun (r : BitString Kr') _ => e r)
      (s := Finset.univ.filter fun r : BitString Kr' =>
        ((S' x).proto fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩).run X Y = some bit)
      (t := (Finset.univ.filter fun r : BitString (S' x).randBits =>
        ((S' x).proto r).run X Y = some bit) ×ˢ
        (Finset.univ : Finset (BitString (Kr' - (S' x).randBits))))
      (fun r hr => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _⟩)
      (fun r₁ _ r₂ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : (fun i : Fin (S' x).randBits =>
            e.symm p ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩) = p.1 := by
          funext i; simp [e, i.isLt]
        rw [h1]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2,
        e.apply_symm_apply p⟩)
    have hlhs : (U x).outputCount X Y bit = (Finset.univ.filter fun r : BitString Kr' =>
        ((S' x).proto fun i => r ⟨i.val, lt_of_lt_of_le i.isLt (hS'_r x)⟩).run X Y =
          some bit).card := by
      rw [PostBPPProtocol.outputCount_eq_card]
    rw [hlhs, hcard, Finset.card_product, Finset.card_univ, BitString.card, mul_comm,
      PostBPPProtocol.outputCount_eq_card]
  have hU_pos : ∀ x X Y, 0 < (U x).nonBotCount X Y := fun x X Y => by
    rw [hU_nb]
    exact Nat.mul_pos (Nat.two_pow_pos _) (padPostBPP_nonBot_pos (S x) X Y)
  have hU_good : ∀ x X Y bit,
      0 < (S x).nonBotCount X Y →
      (2 : ℝ) / 3 * ((S x).nonBotCount X Y : ℝ) ≤ ((S x).outputCount X Y bit : ℝ) →
      (3 : ℝ) / 5 * ((U x).nonBotCount X Y : ℝ) ≤ ((U x).outputCount X Y bit : ℝ) := by
    intro x X Y bit hp hg
    rw [hU_nb, hU_out]
    push_cast
    have h := padPostBPP_preserves_good (S x) X Y bit hp hg
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (Kr' - (S' x).randBits) := by positivity
    nlinarith
  let pairEquiv : Fin (n * R) ≃ Fin n × Fin R := finProdFinEquiv.symm
  have hKr'_pos : 0 < Kr' := by dsimp only [Kr']; omega
  let coinGrid : BitString ((n * R) * Kr') ≃ (Fin n → Fin R → BitString Kr') :=
    { toFun := fun c ix ir ik =>
        let idx := finProdFinEquiv (ix, ir)
        c ⟨idx.val * Kr' + ik.val, by
          calc idx.val * Kr' + ik.val
              < idx.val * Kr' + Kr' := Nat.add_lt_add_left ik.isLt _
            _ = (idx.val + 1) * Kr' := by ring
            _ ≤ (n * R) * Kr' := Nat.mul_le_mul_right _ idx.isLt⟩
      invFun := fun g idx =>
        let p := pairEquiv ⟨idx.val / Kr',
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)⟩
        g p.1 p.2 ⟨idx.val % Kr', Nat.mod_lt _ hKr'_pos⟩
      left_inv := fun c => by
        funext idx
        dsimp only
        congr 1
        apply Fin.ext
        have hpe : finProdFinEquiv (pairEquiv ⟨idx.val / Kr',
            Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)⟩) =
            ⟨idx.val / Kr', Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)⟩ :=
          finProdFinEquiv.apply_symm_apply _
        rw [hpe]
        dsimp only
        rw [mul_comm]
        exact Nat.div_add_mod idx.val Kr'
      right_inv := fun g => by
        funext ix ir ik
        have hdiv : ((finProdFinEquiv (ix, ir)).val * Kr' + ik.val) / Kr' =
            (finProdFinEquiv (ix, ir)).val := by
          rw [mul_comm, Nat.mul_add_div hKr'_pos, Nat.div_eq_of_lt ik.isLt, Nat.add_zero]
        have hmod : ((finProdFinEquiv (ix, ir)).val * Kr' + ik.val) % Kr' = ik.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ik.isLt]
        have hp : pairEquiv ⟨((finProdFinEquiv (ix, ir)).val * Kr' + ik.val) / Kr',
            Nat.div_lt_of_lt_mul (by
              have hlt : (finProdFinEquiv (ix, ir)).val * Kr' + ik.val < (n * R) * Kr' := by
                calc (finProdFinEquiv (ix, ir)).val * Kr' + ik.val
                    < (finProdFinEquiv (ix, ir)).val * Kr' + Kr' := Nat.add_lt_add_left ik.isLt _
                  _ = ((finProdFinEquiv (ix, ir)).val + 1) * Kr' := by ring
                  _ ≤ (n * R) * Kr' := Nat.mul_le_mul_right _ (finProdFinEquiv (ix, ir)).isLt
              simpa [mul_comm] using hlt)⟩ = (ix, ir) := by
          apply finProdFinEquiv.injective
          rw [finProdFinEquiv.apply_symm_apply]
          exact Fin.ext hdiv
        simp only [hp, hmod] }
  let aggTT (outs : Fin (n * R) → Option Bool) : Option (BitString n) :=
    if ∀ p, (outs p).isSome then
      some fun ix : Fin n =>
        decide (R < 2 * (Finset.univ.filter fun ir : Fin R =>
          outs (finProdFinEquiv (ix, ir)) = some true).card)
    else
      none
  let Ptt : PostBPPProtocol (XorList n m) (XorList n m) (BitString n) :=
    { randBits := (n * R) * Kr'
      commBits := (n * R) * Kc
      proto := fun c =>
        Protocol.runAll
          (fun idx : Fin (n * R) =>
            let p := pairEquiv idx
            (U ((BitString.equivFin ℓ).symm p.1)).proto (coinGrid c p.1 p.2))
          aggTT
      depth_le := fun c => Protocol.depth_runAll_le fun idx => (U _).depth_le _ }
  have hPtt_comp : Ptt.complexity ≤ m / 2 := by
    rw [PostBPPProtocol.complexity_eq_add]
    dsimp only [Ptt, Kr']
    calc (n * R) * (2 * Kr + 10) + (n * R) * Kc
        = n * R * (2 * Kr + 10 + Kc) := by ring
      _ ≤ m / 2 := hcomp
  have hnot_solves : ¬Ptt.Solves (xorMissingString n m) ((2 : ℝ) ^ (-(5 * (n : ℤ)))) := by
    intro hsol
    have hgt := theorem4_postBPP_lower_bound hn_pos hm Ptt hsol
    omega
  rw [PostBPPProtocol.solves_iff] at hnot_solves
  push Not at hnot_solves
  obtain ⟨X, Y, hXY⟩ := hnot_solves
  let GoodCoin (ix : Fin n) : Type :=
    {r : BitString Kr' // ((U ((BitString.equivFin ℓ).symm ix)).proto r).run X Y ≠ none}
  have hcard_GC : ∀ ix : Fin n, Fintype.card (GoodCoin ix) =
      (U ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y := fun ix => by
    rw [PostBPPProtocol.nonBotCount_eq_card]
    exact Fintype.card_subtype _
  have _ : ∀ ix : Fin n, Nonempty (GoodCoin ix) := fun ix =>
    Fintype.card_pos_iff.mp (hcard_GC ix ▸ hU_pos _ X Y)
  let GridSpace := ∀ ix : Fin n, Fin R → GoodCoin ix
  have _ : Nonempty GridSpace := inferInstance
  let toCoin (ω : GridSpace) : BitString ((n * R) * Kr') :=
    coinGrid.symm (fun ix ir => (ω ix ir).1)
  have htoCoin_inj : Function.Injective toCoin := fun ω₁ ω₂ h => by
    have h1 := coinGrid.symm.injective h
    funext ix ir
    exact Subtype.ext (congrFun (congrFun h1 ix) ir)
  have htoCoin_nb : ∀ ω : GridSpace, (Ptt.proto (toCoin ω)).run X Y ≠ none := by
    intro ω
    dsimp only [Ptt, toCoin]
    rw [Protocol.run_runAll]
    dsimp only [aggTT]
    have hall : ∀ idx : Fin (n * R),
        (((U ((BitString.equivFin ℓ).symm (pairEquiv idx).1)).proto
          (coinGrid (coinGrid.symm fun ix ir => (ω ix ir).1) (pairEquiv idx).1
            (pairEquiv idx).2)).run X Y).isSome := by
      intro idx
      rw [coinGrid.apply_symm_apply]
      exact Option.isSome_iff_ne_none.mpr (ω (pairEquiv idx).1 (pairEquiv idx).2).2
    simp only [hall, forall_const, ite_true, ne_eq]
    exact Option.some_ne_none _
  have hPtt_nb_card : Ptt.nonBotCount X Y = Fintype.card GridSpace := by
    rw [PostBPPProtocol.nonBotCount_eq_card]
    refine (Finset.card_bij (fun (ω : GridSpace) _ => toCoin ω)
      (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoCoin_nb ω⟩)
      (fun ω₁ _ ω₂ _ h => htoCoin_inj h)
      (fun c hc => ?_)).symm
    have hrun := (Finset.mem_filter.mp hc).2
    dsimp only [Ptt] at hrun
    rw [Protocol.run_runAll] at hrun
    dsimp only [aggTT] at hrun
    have hall : ∀ idx : Fin (n * R),
        (((U ((BitString.equivFin ℓ).symm (pairEquiv idx).1)).proto
          (coinGrid c (pairEquiv idx).1 (pairEquiv idx).2)).run X Y).isSome := by
      by_contra h
      simp [h] at hrun
    refine ⟨fun ix ir => ⟨coinGrid c ix ir, ?_⟩, Finset.mem_univ _, ?_⟩
    · have h1 := hall (finProdFinEquiv (ix, ir))
      have hp : pairEquiv (finProdFinEquiv (ix, ir)) = (ix, ir) :=
        finProdFinEquiv.symm_apply_apply _
      rw [hp] at h1
      exact Option.isSome_iff_ne_none.mp h1
    · dsimp only [toCoin]
      exact coinGrid.symm_apply_apply c
  have hPtt_pos : 0 < Ptt.nonBotCount X Y := by
    rw [hPtt_nb_card]
    exact Fintype.card_pos
  have hfail_gt :
      (Ptt.validCount (xorMissingString n m) X Y : ℝ) <
        (1 - (2 : ℝ) ^ (-(5 * (n : ℤ)))) * (Ptt.nonBotCount X Y : ℝ) := hXY hPtt_pos
  let ttOf (ω : GridSpace) : BitString n := fun ix : Fin n =>
    decide (R < 2 * (Finset.univ.filter fun ir : Fin R =>
      ((U ((BitString.equivFin ℓ).symm ix)).proto (ω ix ir).1).run X Y = some true).card)
  have hPtt_run_toCoin : ∀ ω : GridSpace, (Ptt.proto (toCoin ω)).run X Y = some (ttOf ω) := by
    intro ω
    dsimp only [Ptt, toCoin]
    rw [Protocol.run_runAll]
    dsimp only [aggTT]
    have hall : ∀ idx : Fin (n * R),
        (((U ((BitString.equivFin ℓ).symm (pairEquiv idx).1)).proto
          (coinGrid (coinGrid.symm fun ix ir => (ω ix ir).1) (pairEquiv idx).1
            (pairEquiv idx).2)).run X Y).isSome := by
      intro idx
      rw [coinGrid.apply_symm_apply]
      exact Option.isSome_iff_ne_none.mpr (ω (pairEquiv idx).1 (pairEquiv idx).2).2
    simp only [hall, forall_const, ite_true]
    apply congrArg some
    funext ix
    dsimp only [ttOf]
    apply congrArg (fun k => decide (R < 2 * k))
    apply congrArg Finset.card
    ext ir
    have hp : pairEquiv (finProdFinEquiv (ix, ir)) = (ix, ir) := finProdFinEquiv.symm_apply_apply _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [coinGrid.apply_symm_apply, hp]
  have hvalid_grid_lt :
      ((Finset.univ.filter fun ω : GridSpace => (xorMissingString n m).rel X Y (ttOf ω)).card : ℝ) <
        (1 - (2 : ℝ) ^ (-(5 * (n : ℤ)))) * (Fintype.card GridSpace : ℝ) := by
    have hcard_eq : (Finset.univ.filter fun ω : GridSpace =>
        (xorMissingString n m).rel X Y (ttOf ω)).card =
        Ptt.validCount (xorMissingString n m) X Y := by
      rw [PostBPPProtocol.validCount_eq_card]
      refine Finset.card_bij (fun (ω : GridSpace) _ => toCoin ω)
        (fun ω hω => by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ttOf ω, hPtt_run_toCoin ω, (Finset.mem_filter.mp hω).2⟩)
        (fun ω₁ _ ω₂ _ h => htoCoin_inj h)
        (fun c hc => ?_)
      obtain ⟨_, s, hrun, hrel⟩ := Finset.mem_filter.mp hc
      have hnb : (Ptt.proto c).run X Y ≠ none := by rw [hrun]; exact Option.some_ne_none _
      have hall : ∀ idx : Fin (n * R),
          (((U ((BitString.equivFin ℓ).symm (pairEquiv idx).1)).proto
            (coinGrid c (pairEquiv idx).1 (pairEquiv idx).2)).run X Y).isSome := by
        dsimp only [Ptt] at hnb
        rw [Protocol.run_runAll] at hnb
        dsimp only [aggTT] at hnb
        by_contra h
        simp [h] at hnb
      let ω : GridSpace := fun ix ir => ⟨coinGrid c ix ir, by
        have h1 := hall (finProdFinEquiv (ix, ir))
        have hp : pairEquiv (finProdFinEquiv (ix, ir)) = (ix, ir) :=
          finProdFinEquiv.symm_apply_apply _
        rw [hp] at h1
        exact Option.isSome_iff_ne_none.mp h1⟩
      have htc : toCoin ω = c := coinGrid.symm_apply_apply c
      refine ⟨ω, ?_, htc⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hseq : ttOf ω = s := Option.some.inj ((hPtt_run_toCoin ω).symm.trans (htc.symm ▸ hrun))
      rwa [hseq]
    rw [hcard_eq, ← hPtt_nb_card]
    exact hfail_gt
  let BadAt (ix : Fin n) (ω : GridSpace) : Prop :=
    ∃ bit : Bool,
      0 < (S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y ∧
      (2 : ℝ) / 3 * ((S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y : ℝ) ≤
        ((S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit : ℝ) ∧
      ttOf ω ix ≠ bit
  have hbad_at_le : ∀ ix : Fin n,
      ((Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card : ℝ) ≤
        (2 : ℝ) ^ (-(20 * (n : ℤ))) * (Fintype.card GridSpace : ℝ) := by
    intro ix
    by_cases hgood_ex : ∃ bit : Bool,
        0 < (S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y ∧
        (2 : ℝ) / 3 * ((S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y : ℝ) ≤
          ((S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit : ℝ)
    · obtain ⟨bit, hpos_s, hacc_s⟩ := hgood_ex
      have hbit_uniq : ∀ bit' : Bool,
          (2 : ℝ) / 3 * ((S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y : ℝ) ≤
            ((S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit' : ℝ) → bit' = bit := by
        intro bit' hacc'
        by_contra hne
        have hdisj : Disjoint
            (Finset.univ.filter fun r =>
              ((S ((BitString.equivFin ℓ).symm ix)).proto r).run X Y = some bit)
            (Finset.univ.filter fun r =>
              ((S ((BitString.equivFin ℓ).symm ix)).proto r).run X Y = some bit') := by
          rw [Finset.disjoint_filter]
          intro r _ h1 h2
          exact hne (Option.some.inj (h2.symm.trans h1))
        have hsub : (Finset.univ.filter fun r =>
              ((S ((BitString.equivFin ℓ).symm ix)).proto r).run X Y = some bit) ∪
            (Finset.univ.filter fun r =>
              ((S ((BitString.equivFin ℓ).symm ix)).proto r).run X Y = some bit') ⊆
            (Finset.univ.filter fun r =>
              ((S ((BitString.equivFin ℓ).symm ix)).proto r).run X Y ≠ none) := by
          intro r hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hr with h1 | h2
          · rw [(Finset.mem_filter.mp h1).2]; exact Option.some_ne_none _
          · rw [(Finset.mem_filter.mp h2).2]; exact Option.some_ne_none _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have hle_nat : (S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit +
            (S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit' ≤
            (S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y := by
          rw [PostBPPProtocol.outputCount_eq_card, PostBPPProtocol.outputCount_eq_card,
            PostBPPProtocol.nonBotCount_eq_card]
          exact hle
        have hleR : ((S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit : ℝ) +
            ((S ((BitString.equivFin ℓ).symm ix)).outputCount X Y bit' : ℝ) ≤
            ((S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y : ℝ) := by
          exact_mod_cast hle_nat
        have hposR : (0 : ℝ) < ((S ((BitString.equivFin ℓ).symm ix)).nonBotCount X Y : ℝ) := by
          exact_mod_cast hpos_s
        linarith
      let p := PMF.uniformOfFintype (GoodCoin ix)
      let x := (BitString.equivFin ℓ).symm ix
      let score : GoodCoin ix → ℝ := fun r => if ((U x).proto r.1).run X Y = some bit then 1 else 0
      have hmean : (3 : ℝ) / 5 ≤ ∑ r : GoodCoin ix, (p r).toReal * score r := by
        have hsum : ∑ r : GoodCoin ix, (p r).toReal * score r =
            ((U x).outputCount X Y bit : ℝ) / ((U x).nonBotCount X Y : ℝ) := by
          have hpr : ∀ r : GoodCoin ix, (p r).toReal = (((U x).nonBotCount X Y : ℝ))⁻¹ :=
            fun r => by
              simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
                hcard_GC ix]
              rfl
          simp_rw [hpr, ← Finset.mul_sum, inv_mul_eq_div]
          congr 1
          dsimp only [score]
          rw [Finset.sum_boole]
          congr 1
          rw [PostBPPProtocol.outputCount_eq_card]
          refine Finset.card_bij (fun (r : GoodCoin ix) _ => r.1)
            (fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              exact hr)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact ⟨⟨r, by rw [hr]; exact Option.some_ne_none _⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩)
        rw [hsum, le_div_iff₀ (by exact_mod_cast hU_pos x X Y)]
        exact hU_good x X Y bit hpos_s hacc_s
      let badRow : Finset (Fin R → GoodCoin ix) :=
        Finset.univ.filter fun row =>
          2 * (Finset.univ.filter fun ir : Fin R =>
            ((U x).proto (row ir).1).run X Y = some bit).card ≤ R
      have hrow_prob : (badRow.card : ℝ) / (Fintype.card (Fin R → GoodCoin ix) : ℝ) ≤
          (2 : ℝ) ^ (-(20 * (n : ℤ))) := by
        have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin R => p) (fun _ => score)
          (fun _ r _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
          (γ := (1 : ℝ) / 10) (by norm_num)
        have hsub : (badRow : Set (Fin R → GoodCoin ix)) ⊆
            {row | ∑ ir : Fin R, score (row ir) ≤
              (∑ _ir : Fin R, ∑ r : GoodCoin ix, (p r).toReal * score r) -
                (Fintype.card (Fin R) : ℝ) * ((1 : ℝ) / 10)} := by
          intro row hrow
          have hle := (Finset.mem_filter.mp hrow).2
          have hsc : ∑ ir : Fin R, score (row ir) =
              ((Finset.univ.filter fun ir : Fin R =>
                ((U x).proto (row ir).1).run X Y = some bit).card : ℝ) := by
            dsimp only [score]; rw [Finset.sum_boole]
          have hsc_le : ∑ ir : Fin R, score (row ir) ≤ (R : ℝ) / 2 := by
            rw [hsc]
            have : (2 : ℝ) * ((Finset.univ.filter fun ir : Fin R =>
                ((U x).proto (row ir).1).run X Y = some bit).card : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast hle
            linarith
          simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          nlinarith
        have hmeas :
            ((PMF.pi fun _ : Fin R => p).toOuterMeasure
              (badRow : Set (Fin R → GoodCoin ix))).toReal =
              (badRow.card : ℝ) / (Fintype.card (Fin R → GoodCoin ix) : ℝ) :=
          pmf_pi_uniform_toReal badRow
        rw [← hmeas]
        have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
          ((PMF.pi fun _ : Fin R => p).toOuterMeasure.mono hsub)).trans hhoeff
        have h2 : Real.exp (-2 * (Fintype.card (Fin R) : ℝ) * ((1 : ℝ) / 10) ^ 2) ≤
            (2 : ℝ) ^ (-(20 * (n : ℤ))) := by
          rw [Fintype.card_fin]
          have hexp_le : -2 * (R : ℝ) * ((1 : ℝ) / 10) ^ 2 ≤ -((20 * n : ℕ) : ℝ) := by
            dsimp only [R]
            push_cast
            linarith
          calc Real.exp (-2 * (R : ℝ) * ((1 : ℝ) / 10) ^ 2)
              ≤ Real.exp (-((20 * n : ℕ) : ℝ)) := Real.exp_le_exp.mpr hexp_le
            _ ≤ (2 : ℝ) ^ (-((20 * n : ℕ) : ℝ)) := exp_neg_le_two_rpow_neg (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ (-(20 * (n : ℤ))) := by
                rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
                have hz : -(20 * (n : ℤ)) = -((20 * n : ℕ) : ℤ) := by push_cast; ring
                rw [hz, zpow_neg, zpow_natCast]
        exact h1.trans h2
      have hbad_imp : ∀ ω : GridSpace, BadAt ix ω → ω ix ∈ badRow := by
        intro ω ⟨bit', _, hacc', hne⟩
        have hbeq : bit' = bit := hbit_uniq bit' hacc'
        rcases hbeq.symm with rfl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [ttOf] at hne
        cases bit with
        | true =>
          have hf : decide (R < 2 * (Finset.univ.filter fun ir : Fin R =>
              ((U x).proto (ω ix ir).1).run X Y = some true).card) = false := by
            simpa using hne
          exact not_lt.mp (decide_eq_false_iff_not.mp hf)
        | false =>
          have ht' : decide (R < 2 * (Finset.univ.filter fun ir : Fin R =>
              ((U x).proto (ω ix ir).1).run X Y = some true).card) = true := by
            simpa using hne
          have hgt_true : R < 2 * (Finset.univ.filter fun ir : Fin R =>
              ((U x).proto (ω ix ir).1).run X Y = some true).card := decide_eq_true_eq.mp ht'
          have hdisj : Disjoint
              (Finset.univ.filter fun ir : Fin R => ((U x).proto (ω ix ir).1).run X Y = some true)
              (Finset.univ.filter fun ir : Fin R =>
                ((U x).proto (ω ix ir).1).run X Y = some false) := by
            rw [Finset.disjoint_filter]
            intro ir _ h1 h2
            exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
          have hsum_le :
              (Finset.univ.filter fun ir : Fin R =>
                ((U x).proto (ω ix ir).1).run X Y = some true).card +
              (Finset.univ.filter fun ir : Fin R =>
                ((U x).proto (ω ix ir).1).run X Y = some false).card ≤ R := by
            rw [← Finset.card_union_of_disjoint hdisj]
            calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_univ _
              _ = R := Fintype.card_fin R
          omega
      let RestSpace := ∀ j : {j : Fin n // j ≠ ix}, Fin R → GoodCoin j.1
      let splitGrid : GridSpace ≃ (Fin R → GoodCoin ix) × RestSpace :=
        { toFun := fun ω => (ω ix, fun j => ω j.1)
          invFun := fun p j => if h : j = ix then h ▸ p.1 else p.2 ⟨j, h⟩
          left_inv := fun ω => by
            funext j
            by_cases h : j = ix
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨r0, rest⟩ => by
            refine Prod.ext (by simp) ?_
            funext j
            simp [j.2] }
      have hcard_split : Fintype.card GridSpace =
          Fintype.card (Fin R → GoodCoin ix) * Fintype.card RestSpace := by
        rw [Fintype.card_congr splitGrid, Fintype.card_prod]
      have hbad_card_le : (Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card ≤
          badRow.card * Fintype.card RestSpace := by
        calc (Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card
            ≤ (Finset.univ.filter fun ω : GridSpace => ω ix ∈ badRow).card :=
              Finset.card_le_card fun ω hω =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_imp ω (Finset.mem_filter.mp hω).2⟩
          _ = (badRow ×ˢ (Finset.univ : Finset RestSpace)).card := by
              refine Finset.card_bij (fun ω _ => splitGrid ω)
                (fun ω hω => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hω).2,
                  Finset.mem_univ _⟩)
                (fun _ _ _ _ h => splitGrid.injective h)
                (fun p hp => ⟨splitGrid.symm p, ?_, splitGrid.apply_symm_apply p⟩)
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have h1 : (splitGrid.symm p) ix = p.1 := by simp [splitGrid]
              rw [h1]
              exact (Finset.mem_product.mp hp).1
          _ = badRow.card * Fintype.card RestSpace := by
              rw [Finset.card_product, Finset.card_univ]
      have hrow_mul : (badRow.card : ℝ) ≤
          (2 : ℝ) ^ (-(20 * (n : ℤ))) * (Fintype.card (Fin R → GoodCoin ix) : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mp hrow_prob
      have hle_cast : ((Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card : ℝ) ≤
          (badRow.card : ℝ) * (Fintype.card RestSpace : ℝ) := by exact_mod_cast hbad_card_le
      have hgrid_cast : (Fintype.card GridSpace : ℝ) =
          (Fintype.card (Fin R → GoodCoin ix) : ℝ) * (Fintype.card RestSpace : ℝ) := by
        exact_mod_cast hcard_split
      rw [hgrid_cast]
      have hrest_nn : (0 : ℝ) ≤ (Fintype.card RestSpace : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hempty : (Finset.univ.filter fun ω : GridSpace => BadAt ix ω) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ ⟨bit, h1, h2, _⟩
        exact hgood_ex ⟨bit, h1, h2⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  let anyBad : Finset GridSpace := Finset.univ.filter fun ω => ∃ ix : Fin n, BadAt ix ω
  have hanyBad_le :
      (anyBad.card : ℝ) ≤ (2 : ℝ) ^ (-(5 * (n : ℤ))) * (Fintype.card GridSpace : ℝ) := by
    have hsub : anyBad ⊆ (Finset.univ : Finset (Fin n)).biUnion
        (fun ix => Finset.univ.filter fun ω : GridSpace => BadAt ix ω) := by
      intro ω hω
      obtain ⟨ix, hix⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr
        ⟨ix, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩⟩
    have hcard_union : (anyBad.card : ℝ) ≤
        ∑ ix : Fin n, ((Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_le : ∑ ix : Fin n, ((Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-(20 * (n : ℤ))) * (Fintype.card GridSpace : ℝ) := by
      calc ∑ ix : Fin n, ((Finset.univ.filter fun ω : GridSpace => BadAt ix ω).card : ℝ)
          ≤ ∑ _ix : Fin n, (2 : ℝ) ^ (-(20 * (n : ℤ))) * (Fintype.card GridSpace : ℝ) :=
            Finset.sum_le_sum fun ix _ => hbad_at_le ix
        _ = (n : ℝ) * (2 : ℝ) ^ (-(20 * (n : ℤ))) * (Fintype.card GridSpace : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hn_le_pow : (n : ℝ) * (2 : ℝ) ^ (-(20 * (n : ℤ))) ≤ (2 : ℝ) ^ (-(5 * (n : ℤ))) := by
      have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (15 * n) := by
        have : n ≤ 2 ^ (15 * n) :=
          le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (by omega))
        exact_mod_cast this
      calc (n : ℝ) * (2 : ℝ) ^ (-(20 * (n : ℤ)))
          ≤ (2 : ℝ) ^ (15 * n) * (2 : ℝ) ^ (-(20 * (n : ℤ))) :=
            mul_le_mul_of_nonneg_right hn_lt (by positivity)
        _ = (2 : ℝ) ^ (-(5 * (n : ℤ))) := by
            rw [← zpow_natCast (2 : ℝ) (15 * n), ← zpow_add₀ (by norm_num)]
            congr 1
            push_cast
            ring
    exact (hcard_union.trans hsum_le).trans
      (mul_le_mul_of_nonneg_right hn_le_pow (Nat.cast_nonneg _))
  have hex_good_nonSol : ∃ ω : GridSpace,
      ¬(xorMissingString n m).rel X Y (ttOf ω) ∧ ∀ ix : Fin n, ¬BadAt ix ω := by
    by_contra hall
    push Not at hall
    have hcov : (Finset.univ : Finset GridSpace) ⊆
        (Finset.univ.filter fun ω : GridSpace => (xorMissingString n m).rel X Y (ttOf ω)) ∪
          anyBad := by
      intro ω _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hrel : (xorMissingString n m).rel X Y (ttOf ω)
      · exact Or.inl ⟨Finset.mem_univ _, hrel⟩
      · exact Or.inr ⟨Finset.mem_univ _, hall ω hrel⟩
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at hle
    have hleR : (Fintype.card GridSpace : ℝ) ≤
        ((Finset.univ.filter fun ω : GridSpace =>
          (xorMissingString n m).rel X Y (ttOf ω)).card : ℝ) +
        (anyBad.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨ωStar, hnonSol, hconsistent⟩ := hex_good_nonSol
  rw [xorMissingString_rel_iff] at hnonSol
  push Not at hnonSol
  obtain ⟨a, b, hab⟩ := hnonSol
  refine ⟨X, Y, a, b, fun x bit hpos_s hacc_s => ?_⟩
  let ix := BitString.equivFin ℓ x
  have hnotBad := hconsistent ix
  have hsym : (BitString.equivFin ℓ).symm ix = x := (BitString.equivFin ℓ).symm_apply_apply x
  have htt_eq : ttOf ωStar ix = bit := by
    by_contra hne
    rw [← hsym] at hpos_s hacc_s
    exact hnotBad ⟨bit, hpos_s, hacc_s, hne⟩
  have hbit_eq : xor (X a ix) (Y b ix) = ttOf ωStar ix := (congrFun hab ix).symm
  exact hbit_eq.trans htt_eq

/-! ### Han–Hemaspaandra–Thierauf PostBPP Simulation of `MA_E` Verifiers -/

/-- Single-input PostBPP communication protocol simulating an `MA_E` verifier `V` (with time bound
`T` and proof length `L`) on input `x` relative to `mleOracle A`, via Han–Hemaspaandra–Thierauf
amplification and postselection. -/
noncomputable def maeToPostBPP_single {k m_st : ℕ}
    (V : MultiTapePTM k Bool (Fin m_st) Unit) (T L : ℕ) (x : List Bool) :
    PostBPPProtocol (Language Bool) (Language Bool) Bool :=
  let t : ℕ := 18 * (2 * L + 6)
  { randBits := (L + 2) + L + t * T
    commBits := t * (2 * T ^ 2)
    proto := fun R =>
      let u : BitString (L + 2) := BitString.fstBits (BitString.fstBits R)
      let π : BitString L := BitString.sndBits (BitString.fstBits R)
      let rAll : BitString (t * T) := BitString.sndBits R
      if u = (fun _ => false) then
        Protocol.output (some false)
      else
        let inp := encPair encBits encBits (x, List.ofFn π)
        let rAt (j : Fin t) : BitString T := fun i =>
          rAll ⟨j.val * T + i.val, by
            calc j.val * T + i.val < j.val * T + T := Nat.add_lt_add_left i.isLt _
              _ = (j.val + 1) * T := by ring
              _ ≤ t * T := Nat.mul_le_mul_right _ j.isLt⟩
        Protocol.runAll (fun j : Fin t => (simMleProtocol V T inp (rAt j)).map decodeBoolOut)
          fun outs =>
            if t < 2 * (Finset.univ.filter fun j : Fin t => outs j = true).card then
              some true
            else
              none
    depth_le := fun R => by
      dsimp only
      split_ifs
      · simp
      · refine Protocol.depth_runAll_le fun j => ?_
        simpa using depth_simMleProtocol_le V T _ _ }

theorem maeToPostBPP_single_randBits {k m_st : ℕ}
    (V : MultiTapePTM k Bool (Fin m_st) Unit) (T L : ℕ) (x : List Bool) :
    (maeToPostBPP_single V T L x).randBits = (L + 2) + L + 18 * (2 * L + 6) * T := by
  unfold maeToPostBPP_single; rfl

theorem maeToPostBPP_single_commBits {k m_st : ℕ}
    (V : MultiTapePTM k Bool (Fin m_st) Unit) (T L : ℕ) (x : List Bool) :
    (maeToPostBPP_single V T L x).commBits = 18 * (2 * L + 6) * (2 * T ^ 2) := by
  unfold maeToPostBPP_single; rfl

/-- Correctness of `maeToPostBPP_single`: on any input `x` and oracle `A`, postselection always
succeeds with positive probability; if `V` accepts some proof `π` with probability `≥ 2/3` then
the protocol outputs `true` with conditional probability `≥ 2/3`; if `V` accepts every proof `π`
with probability `≤ 1/3` then the protocol outputs `false` with conditional probability `≥ 2/3`. -/
theorem maeToPostBPP_single_correct {k m_st : ℕ}
    (V : MultiTapePTM k Bool (Fin m_st) Unit) (T L : ℕ) (x : List Bool) (A : Language Bool) :
    let P := maeToPostBPP_single V T L x
    let A₀ := oracleHalf A false
    let A₁ := oracleHalf A true
    0 < P.nonBotCount A₀ A₁ ∧
    ((∃ π : BitString L, (2 : ℝ) / 3 ≤
        machineProb V (mleOracle A) T (encPair encBits encBits (x, List.ofFn π))
          (fun w => decodeBoolOut w = true)) →
      (2 : ℝ) / 3 * (P.nonBotCount A₀ A₁ : ℝ) ≤ (P.outputCount A₀ A₁ true : ℝ)) ∧
    ((∀ π : BitString L,
        machineProb V (mleOracle A) T (encPair encBits encBits (x, List.ofFn π))
          (fun w => decodeBoolOut w = true) ≤ (1 : ℝ) / 3) →
      (2 : ℝ) / 3 * (P.nonBotCount A₀ A₁ : ℝ) ≤ (P.outputCount A₀ A₁ false : ℝ)) := by
  classical
  dsimp only
  let t : ℕ := 18 * (2 * L + 6)
  have ht_pos : 0 < t := by positivity
  let P := maeToPostBPP_single V T L x
  let A₀ := oracleHalf A false
  let A₁ := oracleHalf A true
  let splitR : BitString ((L + 2) + L + t * T) ≃
      BitString (L + 2) × BitString L × (Fin t → BitString T) :=
    { toFun := fun R =>
        (BitString.fstBits (BitString.fstBits R),
         BitString.sndBits (BitString.fstBits R),
         fun j i => (BitString.sndBits R) ⟨j.val * T + i.val, by
           calc j.val * T + i.val < j.val * T + T := Nat.add_lt_add_left i.isLt _
             _ = (j.val + 1) * T := by ring
             _ ≤ t * T := Nat.mul_le_mul_right _ j.isLt⟩)
      invFun := fun ⟨u, π, r⟩ =>
        Fin.append (Fin.append u π) fun idx =>
          have hT_pos : 0 < T := by
            by_contra h0
            have h0' : T = 0 := by omega
            have hmul : t * T = 0 := by rw [h0', mul_zero]
            have := idx.isLt
            omega
          r ⟨idx.val / T, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using idx.isLt)⟩
            ⟨idx.val % T, Nat.mod_lt _ hT_pos⟩
      left_inv := fun R => by
        conv_rhs => rw [← BitString.append_fstBits_sndBits R]
        dsimp only
        congr 1
        · exact BitString.append_fstBits_sndBits (BitString.fstBits R)
        · funext idx
          have hT_pos : 0 < T := by
            by_contra h0
            have h0' : T = 0 := by omega
            have hmul : t * T = 0 := by rw [h0', mul_zero]
            have := idx.isLt
            omega
          congr 1
          apply Fin.ext
          have hdm := Nat.div_add_mod idx.val T
          rw [mul_comm] at hdm
          exact hdm
      right_inv := fun ⟨u, π, r⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [BitString.fstBits_append]
        · simp [BitString.fstBits_append, BitString.sndBits_append]
        · funext j i
          have hT_pos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) i.isLt
          have hdiv : (j.val * T + i.val) / T = j.val := by
            rw [mul_comm, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
          have hmod : (j.val * T + i.val) % T = i.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          dsimp only
          rw [BitString.sndBits_append]
          exact congr (congrArg r (Fin.ext hdiv)) (Fin.ext hmod) }
  let majAcc (π : BitString L) : Finset (Fin t → BitString T) :=
    Finset.univ.filter fun r =>
      t < 2 * (Finset.univ.filter fun j : Fin t =>
        decodeBoolOut (runWithCoins V (mleOracle A) T
          (encPair encBits encBits (x, List.ofFn π)) (r j)) = true).card
  have hrun_split : ∀ R,
      (P.proto R).run A₀ A₁ =
        if (splitR R).1 = (fun _ => false) then some false
        else if (splitR R).2.2 ∈ majAcc (splitR R).2.1 then some true
        else none := by
    intro R
    dsimp only [P, maeToPostBPP_single, splitR, Equiv.coe_fn_mk]
    by_cases hu : BitString.fstBits (BitString.fstBits R) = (fun _ => false)
    · simp only [hu, ite_true, Protocol.run_output]
    · simp only [hu, ite_false]
      rw [Protocol.run_runAll]
      simp only [A₀, A₁, Protocol.run_map, run_simMleProtocol, majAcc, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rfl
  have hout_false : P.outputCount A₀ A₁ false = 2 ^ L * 2 ^ (t * T) := by
    let splitRP : BitString P.randBits ≃
        BitString (L + 2) × BitString L × (Fin t → BitString T) := splitR
    have hlhs : P.outputCount A₀ A₁ false =
        (Finset.univ.filter fun R : BitString P.randBits =>
          (P.proto R).run A₀ A₁ = some false).card :=
      P.outputCount_eq_card A₀ A₁ false
    have hcard := Finset.card_bij (fun R _ => splitRP R)
      (s := Finset.univ.filter fun R : BitString P.randBits =>
        (P.proto R).run A₀ A₁ = some false)
      (t := ({(fun _ => false)} : Finset (BitString (L + 2))) ×ˢ
        ((Finset.univ : Finset (BitString L)) ×ˢ (Finset.univ : Finset (Fin t → BitString T))))
      (fun R hR => by
        have h := (Finset.mem_filter.mp hR).2
        rw [hrun_split R] at h
        split_ifs at h with hu hm
        · exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hu,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
        · cases h)
      (fun _ _ _ _ h => splitRP.injective h)
      (fun p hp => ⟨splitRP.symm p, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrun_split (splitRP.symm p)]
        have hsp : splitR (splitRP.symm p) = p := splitRP.apply_symm_apply p
        rw [hsp]
        have hu := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
        simp [hu],
        splitRP.apply_symm_apply p⟩)
    rw [hlhs, hcard, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_univ, Finset.card_univ, BitString.card, Fintype.card_fun, BitString.card,
      Fintype.card_fin, ← Nat.pow_mul, mul_comm T t]
  have hout_true : P.outputCount A₀ A₁ true =
      (2 ^ (L + 2) - 1) * ∑ π : BitString L, (majAcc π).card := by
    let splitRP : BitString P.randBits ≃
        BitString (L + 2) × BitString L × (Fin t → BitString T) := splitR
    have hlhs : P.outputCount A₀ A₁ true =
        (Finset.univ.filter fun R : BitString P.randBits =>
          (P.proto R).run A₀ A₁ = some true).card :=
      P.outputCount_eq_card A₀ A₁ true
    let Tset : Finset (BitString (L + 2) × BitString L × (Fin t → BitString T)) :=
      (Finset.univ.erase (fun _ => false)) ×ˢ
        (Finset.univ.filter fun q : BitString L × (Fin t → BitString T) => q.2 ∈ majAcc q.1)
    have hcard := Finset.card_bij (fun R _ => splitRP R)
      (s := Finset.univ.filter fun R : BitString P.randBits =>
        (P.proto R).run A₀ A₁ = some true)
      (t := Tset)
      (fun R hR => by
        have h := (Finset.mem_filter.mp hR).2
        rw [hrun_split R] at h
        split_ifs at h with hu hm
        · cases h
        · exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
      (fun _ _ _ _ h => splitRP.injective h)
      (fun p hp => ⟨splitRP.symm p, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrun_split (splitRP.symm p)]
        have hsp : splitR (splitRP.symm p) = p := splitRP.apply_symm_apply p
        rw [hsp]
        have hu := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
        have hm := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        simp [hu, hm],
        splitRP.apply_symm_apply p⟩)
    rw [hlhs, hcard, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, BitString.card]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_boole]
    simp
  have hnb_eq : P.nonBotCount A₀ A₁ = P.outputCount A₀ A₁ true + P.outputCount A₀ A₁ false := by
    rw [PostBPPProtocol.nonBotCount_eq_card, PostBPPProtocol.outputCount_eq_card,
      PostBPPProtocol.outputCount_eq_card]
    have hdisj : Disjoint
        (Finset.univ.filter fun R : BitString P.randBits => (P.proto R).run A₀ A₁ = some true)
        (Finset.univ.filter fun R : BitString P.randBits => (P.proto R).run A₀ A₁ =
          some false) := by
      rw [Finset.disjoint_filter]
      intro R _ h1 h2
      exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases (P.proto R).run A₀ A₁ with
    | none => simp
    | some b => cases b <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hnb_eq, hout_false]
    have : 0 < 2 ^ L * 2 ^ (t * T) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    omega
  · rintro ⟨πStar, hacc⟩
    let u := PMF.uniformOfFintype (BitString T)
    let score : BitString T → ℝ := fun r =>
      if decodeBoolOut (runWithCoins V (mleOracle A) T
        (encPair encBits encBits (x, List.ofFn πStar)) r) = true then 1 else 0
    have hmean : ∑ r : BitString T, (u r).toReal * score r =
        machineProb V (mleOracle A) T (encPair encBits encBits (x, List.ofFn πStar))
          (fun w => decodeBoolOut w = true) := by
      rw [machineProb_eq_card_div]
      simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        BitString.card, ← Finset.mul_sum, inv_mul_eq_div]
      congr 1
      · dsimp only [score]
        rw [Finset.sum_boole]
      · push_cast
        rfl
    have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin t => u) (fun _ => score)
      (fun _ r _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
      (γ := (1 : ℝ) / 6) (by norm_num)
    let failSet : Finset (Fin t → BitString T) := Finset.univ.filter fun r => r ∉ majAcc πStar
    have hfail_sub : (failSet : Set (Fin t → BitString T)) ⊆
        {r | ∑ j : Fin t, score (r j) ≤
          (∑ _j : Fin t, ∑ c : BitString T, (u c).toReal * score c) -
            (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6)} := by
      intro r hr
      have hnot := (Finset.mem_filter.mp hr).2
      simp only [majAcc, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hsc : ∑ j : Fin t, score (r j) =
          ((Finset.univ.filter fun j : Fin t =>
            decodeBoolOut (runWithCoins V (mleOracle A) T
              (encPair encBits encBits (x, List.ofFn πStar)) (r j)) = true).card : ℝ) := by
        dsimp only [score]; rw [Finset.sum_boole]
      have hsc_le : ∑ j : Fin t, score (r j) ≤ (t : ℝ) / 2 := by
        rw [hsc]
        have : (2 : ℝ) * ((Finset.univ.filter fun j : Fin t =>
            decodeBoolOut (runWithCoins V (mleOracle A) T
              (encPair encBits encBits (x, List.ofFn πStar)) (r j)) = true).card : ℝ) ≤
            (t : ℝ) := by exact_mod_cast hnot
        linarith
      simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      nlinarith
    have hfail_prob : (failSet.card : ℝ) / ((2 : ℝ) ^ (t * T)) ≤ (1 : ℝ) / 4 := by
      have hcard_tot : (Fintype.card (Fin t → BitString T) : ℝ) = (2 : ℝ) ^ (t * T) := by
        rw [Fintype.card_fun, BitString.card, Fintype.card_fin, ← Nat.pow_mul, mul_comm T t]
        norm_cast
      have hmeas :
          ((PMF.pi fun _ : Fin t => u).toOuterMeasure
            (failSet : Set (Fin t → BitString T))).toReal =
            (failSet.card : ℝ) / ((2 : ℝ) ^ (t * T)) := by
        rw [pmf_pi_uniform_toReal failSet, hcard_tot]
      rw [← hmeas]
      have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono hfail_sub)).trans hhoeff
      have h2 : Real.exp (-2 * (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ^ 2) ≤ (1 : ℝ) / 4 := by
        rw [Fintype.card_fin]
        have hexp_le : -2 * (t : ℝ) * ((1 : ℝ) / 6) ^ 2 ≤ -2 := by
          dsimp only [t]; push_cast; linarith
        calc Real.exp (-2 * (t : ℝ) * ((1 : ℝ) / 6) ^ 2)
            ≤ Real.exp (-2) := Real.exp_le_exp.mpr hexp_le
          _ ≤ (2 : ℝ) ^ (-(2 : ℝ)) := exp_neg_le_two_rpow_neg (by norm_num)
          _ = (1 : ℝ) / 4 := by norm_num
      exact h1.trans h2
    have hmaj_ge : (3 : ℝ) / 4 * (2 : ℝ) ^ (t * T) ≤ ((majAcc πStar).card : ℝ) := by
      have hcomp : (majAcc πStar).card + failSet.card = 2 ^ (t * T) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin t → BitString T))) (p := fun r => r ∈ majAcc πStar)
        have h1 : (Finset.univ.filter fun r => r ∈ majAcc πStar) = majAcc πStar := by ext r; simp
        rw [h1, Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_fin,
          ← Nat.pow_mul, mul_comm T t] at h
        exact h
      have hcompR : ((majAcc πStar).card : ℝ) + (failSet.card : ℝ) = (2 : ℝ) ^ (t * T) := by
        exact_mod_cast hcomp
      have hfail_mul : (failSet.card : ℝ) ≤ (1 : ℝ) / 4 * (2 : ℝ) ^ (t * T) :=
        (div_le_iff₀ (by positivity)).mp hfail_prob
      linarith
    have hsum_ge : ((majAcc πStar).card : ℝ) ≤ ∑ π : BitString L, ((majAcc π).card : ℝ) :=
      Finset.single_le_sum (f := fun π : BitString L => ((majAcc π).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ πStar)
    have ht_ge_2f : (2 : ℝ) * (P.outputCount A₀ A₁ false : ℝ) ≤ (P.outputCount A₀ A₁ true : ℝ) := by
      rw [hout_true, hout_false]
      have h1le : 1 ≤ 2 ^ (L + 2) := Nat.one_le_pow _ _ (by decide)
      push_cast [Nat.cast_sub h1le]
      have hpow2 : (2 : ℝ) ^ (L + 2) = 4 * (2 : ℝ) ^ L := by rw [pow_add]; norm_num; ring
      rw [hpow2]
      have h1_le_2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
      have hcoef : (3 : ℝ) * (2 : ℝ) ^ L ≤ 4 * (2 : ℝ) ^ L - 1 := by linarith
      have hpos_tT : (0 : ℝ) ≤ (2 : ℝ) ^ (t * T) := by positivity
      calc (2 : ℝ) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (t * T))
          ≤ (3 : ℝ) * (2 : ℝ) ^ L * ((3 : ℝ) / 4 * (2 : ℝ) ^ (t * T)) := by nlinarith
        _ ≤ (4 * (2 : ℝ) ^ L - 1) * (∑ π : BitString L, ((majAcc π).card : ℝ)) :=
            mul_le_mul hcoef (hmaj_ge.trans hsum_ge) (by positivity) (by linarith)
    rw [hnb_eq]
    push_cast
    linarith
  · intro hrej
    have hmaj_le : ∀ π : BitString L,
        ((majAcc π).card : ℝ) ≤ (2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T) := by
      intro π
      let u := PMF.uniformOfFintype (BitString T)
      let score : BitString T → ℝ := fun r =>
        if decodeBoolOut (runWithCoins V (mleOracle A) T
          (encPair encBits encBits (x, List.ofFn π)) r) = true then 1 else 0
      have hmean : ∑ r : BitString T, (u r).toReal * score r =
          machineProb V (mleOracle A) T (encPair encBits encBits (x, List.ofFn π))
            (fun w => decodeBoolOut w = true) := by
        rw [machineProb_eq_card_div]
        simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          BitString.card, ← Finset.mul_sum, inv_mul_eq_div]
        congr 1
        · dsimp only [score]
          rw [Finset.sum_boole]
        · push_cast
          rfl
      have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin t => u) (fun _ => score)
        (fun _ r _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
        (γ := (1 : ℝ) / 6) (by norm_num)
      have hsub : (majAcc π : Set (Fin t → BitString T)) ⊆
          {r | (∑ _j : Fin t, ∑ c : BitString T, (u c).toReal * score c) +
              (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ≤ ∑ j : Fin t, score (r j)} := by
        intro r hr
        have hgt := (Finset.mem_filter.mp hr).2
        have hsc : ∑ j : Fin t, score (r j) =
            ((Finset.univ.filter fun j : Fin t =>
              decodeBoolOut (runWithCoins V (mleOracle A) T
                (encPair encBits encBits (x, List.ofFn π)) (r j)) = true).card : ℝ) := by
          dsimp only [score]; rw [Finset.sum_boole]
        have hsc_ge : (t : ℝ) / 2 ≤ ∑ j : Fin t, score (r j) := by
          rw [hsc]
          have : (t : ℝ) < (2 : ℝ) * ((Finset.univ.filter fun j : Fin t =>
              decodeBoolOut (runWithCoins V (mleOracle A) T
                (encPair encBits encBits (x, List.ofFn π)) (r j)) = true).card : ℝ) := by
            exact_mod_cast hgt
          linarith
        have hle3 := hrej π
        simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        nlinarith
      have hcard_tot : (Fintype.card (Fin t → BitString T) : ℝ) = (2 : ℝ) ^ (t * T) := by
        rw [Fintype.card_fun, BitString.card, Fintype.card_fin, ← Nat.pow_mul, mul_comm T t]
        norm_cast
      have hmeas :
          ((PMF.pi fun _ : Fin t => u).toOuterMeasure
            (majAcc π : Set (Fin t → BitString T))).toReal =
            ((majAcc π).card : ℝ) / ((2 : ℝ) ^ (t * T)) := by
        rw [pmf_pi_uniform_toReal (majAcc π), hcard_tot]
      have hprob : ((majAcc π).card : ℝ) / ((2 : ℝ) ^ (t * T)) ≤
          (2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) := by
        rw [← hmeas]
        have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
          ((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono hsub)).trans hhoeff
        have hexp_eq : -2 * (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ^ 2 =
            -((2 * L + 6 : ℕ) : ℝ) := by
          rw [Fintype.card_fin]
          dsimp only [t]
          push_cast
          ring
        rw [hexp_eq] at h1
        have h2 := exp_neg_le_two_rpow_neg (x := ((2 * L + 6 : ℕ) : ℝ)) (Nat.cast_nonneg _)
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at h2
        rw [zpow_neg, zpow_natCast]
        exact h1.trans h2
      exact (div_le_iff₀ (by positivity)).mp hprob
    have h2t_le_f : (2 : ℝ) * (P.outputCount A₀ A₁ true : ℝ) ≤ (P.outputCount A₀ A₁ false : ℝ) := by
      rw [hout_true, hout_false]
      have h1le : 1 ≤ 2 ^ (L + 2) := Nat.one_le_pow _ _ (by decide)
      push_cast [Nat.cast_sub h1le]
      have hsum_le : ∑ π : BitString L, ((majAcc π).card : ℝ) ≤
          (2 : ℝ) ^ L * ((2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T)) := by
        calc ∑ π : BitString L, ((majAcc π).card : ℝ)
            ≤ ∑ _π : BitString L, (2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T) :=
              Finset.sum_le_sum fun π _ => hmaj_le π
          _ = (2 : ℝ) ^ L * ((2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T)) := by
              rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
              push_cast
              rfl
      have hpow_simp : (2 : ℝ) * (2 : ℝ) ^ (L + 2) *
          ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T))) =
          ((1 : ℝ) / 8) * (2 : ℝ) ^ (t * T) := by
        rw [zpow_neg, zpow_natCast]
        have h1 : (2 : ℝ) ^ (2 * L + 6) = 8 * ((2 : ℝ) * (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ L) := by
          have : 2 * L + 6 = 3 + (1 + (L + 2) + L) := by omega
          rw [this, pow_add, pow_add, pow_add]
          norm_num
        rw [h1]
        have hne : (2 : ℝ) * (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ L ≠ 0 := by positivity
        field_simp
      have hle1 : (2 : ℝ) * (((2 : ℝ) ^ (L + 2) - 1) * ∑ π : BitString L, ((majAcc π).card : ℝ)) ≤
          (2 : ℝ) * (2 : ℝ) ^ (L + 2) *
            ((2 : ℝ) ^ L * ((2 : ℝ) ^ (-((2 * L + 6 : ℕ) : ℤ)) * (2 : ℝ) ^ (t * T))) := by
        have hsum_nn : (0 : ℝ) ≤ ∑ π : BitString L, ((majAcc π).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hstep1 :
            (2 : ℝ) * (((2 : ℝ) ^ (L + 2) - 1) * ∑ π : BitString L, ((majAcc π).card : ℝ)) ≤
            (2 : ℝ) * (2 : ℝ) ^ (L + 2) * ∑ π : BitString L, ((majAcc π).card : ℝ) := by
          nlinarith
        exact hstep1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      rw [hpow_simp] at hle1
      have h1_le_2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
      have htT_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (t * T) := by positivity
      nlinarith
    rw [hnb_eq]
    push_cast
    linarith

end Papers.lipics_itcs_2026_37
