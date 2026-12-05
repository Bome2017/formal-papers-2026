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
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.MultilinearSimulation
import Papers.lipics_itcs_2026_37.OracleSliceCircuits
import Papers.lipics_itcs_2026_37.PostBPEStage

/-!
# Infinitely-Often Algebrization Barrier for `pr-PostBPE` and `pr-MA_E` (Theorem 3)

This module proves **Theorem 3** (Sections 1.1 and 3.2):

- `theorem3_algebrization_barrier`: there exists a single oracle `A₁` such that both
  `pr-PostBPE^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]` and `pr-MA_E^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]`.
- `theorem3_postBPE_algebrization_barrier`: `∃ A₁, PromisePostBPEWithOracle (mleOracle A₁) ⊆
  IOLinearOracleSIZE A₁`.
- `theorem3_maE_algebrization_barrier`: `∃ A₁, PromiseMAEWithOracle (mleOracle A₁) ⊆
  IOLinearOracleSIZE A₁`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean
  Turing Turing.MultiTapeTM Turing.MultiTapePTM Finset

/-! ### Candidate Enumeration & Stage Parameters -/

/-- Candidate machines diagonalized in Theorem 3: either a `PostBPE` machine `(M, c, d)` or an
`MA_E` verifier `(V, c, d, cπ, dπ)`. -/
private inductive Stage3Candidate : Type
  | postBPE (k m : ℕ) (M : MultiTapePTM k Bool (Fin m) Unit) (c d : ℕ)
  | maE (k m : ℕ) (V : MultiTapePTM k Bool (Fin m) Unit) (c d cπ dπ : ℕ)

private instance instCountableStage3Candidate : Countable Stage3Candidate := by
  have : ∀ k m, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => (finite_multiTapePTM k m).to_countable
  let enc : Stage3Candidate →
      (Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ) ⊕
      (Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ × ℕ × ℕ)
    | .postBPE k m M c d => Sum.inl ⟨k, m, M, c, d⟩
    | .maE k m V c d cπ dπ => Sum.inr ⟨k, m, V, c, d, cπ, dπ⟩
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a <;> cases b <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    rfl
  · obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
    rfl

private instance instNonemptyStage3Candidate : Nonempty Stage3Candidate :=
  ⟨.postBPE 0 1
    { initial := 0
      tr := fun _ _ _ _ _ => .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0) }
    1 1⟩

/-- Surjective enumeration of `Stage3Candidate` hitting every candidate infinitely often. -/
private noncomputable def enumCand3 (i : ℕ) : Stage3Candidate :=
  (exists_surjective_nat Stage3Candidate).choose (Nat.unpair i).1

private theorem enumCand3_infinitely_often (cand : Stage3Candidate) (N : ℕ) :
    ∃ i ≥ N, enumCand3 i = cand := by
  obtain ⟨r, hr⟩ := (exists_surjective_nat Stage3Candidate).choose_spec cand
  refine ⟨Nat.pair r N, Nat.right_le_pair r N, ?_⟩
  unfold enumCand3
  rw [Nat.unpair_pair]
  exact hr

/-- Exponent parameter `expM` fixed per candidate, yielding `O(ℓ)` wire size across all stages
assigned to `cand`. -/
private def candExpM : Stage3Candidate → ℕ
  | .postBPE _ _ _ _ d => 2 * max 1 d + 10
  | .maE _ _ _ _ d _ dπ => 2 * max 1 d + max 1 dπ + 12

private theorem two_le_candExpM (cand : Stage3Candidate) : 2 ≤ candExpM cand := by
  cases cand <;> simp [candExpM]

/-- Query-length upper bound of `cand` on inputs of length `ℓ`. -/
private def candTimeBound (cand : Stage3Candidate) (ℓ : ℕ) : ℕ :=
  match cand with
  | .postBPE _ _ _ c d => max 1 c * 2 ^ (max 1 d * ℓ)
  | .maE _ _ _ c d _ _ => max 1 c * 2 ^ (max 1 d * ℓ)

/-- Minimum input length `ℓ` ensuring all Theorem 4 parameter inequalities hold for `cand`. -/
private def candMinLen : Stage3Candidate → ℕ
  | .postBPE _ _ _ c _ => max 14 (14 + max 1 c)
  | .maE _ _ _ c _ cπ _ => max 20 (20 + max 1 c + max 1 cπ)

/-- Input length `stageLen3 i` for stage `i`, growing fast enough that oracle arities
`stageArity3 i = candExpM (enumCand3 i) * stageLen3 i + stageLen3 i + 1` are strictly increasing
and exceed every query length made by earlier stages. -/
private noncomputable def stageLen3 : ℕ → ℕ
  | 0 => candMinLen (enumCand3 0)
  | i + 1 =>
    let prev := stageLen3 i
    let prevArity := candExpM (enumCand3 i) * prev + prev + 1
    let prevBound := max prevArity (candTimeBound (enumCand3 i) prev)
    max (prevBound + 1) (candMinLen (enumCand3 (i + 1)))

private noncomputable abbrev stageArity3 (i : ℕ) : ℕ :=
  candExpM (enumCand3 i) * stageLen3 i + stageLen3 i + 1

private theorem stageLen3_succ (i : ℕ) :
    stageLen3 (i + 1) =
      max (max (stageArity3 i) (candTimeBound (enumCand3 i) (stageLen3 i)) + 1)
        (candMinLen (enumCand3 (i + 1))) := rfl

private theorem one_le_stageLen3 (i : ℕ) : 1 ≤ stageLen3 i := by
  cases i with
  | zero =>
    unfold stageLen3
    cases enumCand3 0 <;> (dsimp only [candMinLen]; omega)
  | succ i =>
    rw [stageLen3_succ]
    exact le_trans (by omega : 1 ≤ _ + 1) (le_max_left _ _)

private theorem stageLen3_ge_minLen (i : ℕ) : candMinLen (enumCand3 i) ≤ stageLen3 i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_right _ _

private theorem stageArity3_strictMono : StrictMono stageArity3 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hlen : stageArity3 i < stageLen3 (i + 1) := by
    rw [stageLen3_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (le_max_left _ _)
  have hle : stageLen3 (i + 1) ≤ stageArity3 (i + 1) := by
    dsimp only [stageArity3]
    omega
  omega

private theorem candTimeBound_lt_stageArity3_of_lt {i j : ℕ} (hij : i < j) :
    candTimeBound (enumCand3 i) (stageLen3 i) < stageArity3 j := by
  have hstep : candTimeBound (enumCand3 i) (stageLen3 i) < stageArity3 (i + 1) := by
    have hlen : candTimeBound (enumCand3 i) (stageLen3 i) < stageLen3 (i + 1) := by
      rw [stageLen3_succ]
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (le_max_left _ _)
    have hle : stageLen3 (i + 1) ≤ stageArity3 (i + 1) := by
      dsimp only [stageArity3]
      omega
    omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt
  · exact hstep
  · exact lt_trans hstep (stageArity3_strictMono hlt)

/-! ### Inductive Stage Step & Oracle `A₁` Construction -/

/-- Auxiliary inductive diagonalization step parameterized directly by `cand` and `ℓ`. -/
private noncomputable def stage3StepAux (cand : Stage3Candidate) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hmin : candMinLen cand ≤ ℓ) (A_prev : Language Bool) :
    { p : XorList (2 ^ ℓ) (2 ^ (candExpM cand * ℓ)) ×
          XorList (2 ^ ℓ) (2 ^ (candExpM cand * ℓ)) ×
          Fin (2 ^ (candExpM cand * ℓ)) ×
          Fin (2 ^ (candExpM cand * ℓ)) //
      let bitM := candExpM cand * ℓ
      let A_cur := patchOracleSlice A_prev (bitM + ℓ + 1)
        (encodeXorSliceBit ℓ bitM p.1 p.2.1)
      match cand with
      | .postBPE _ _ M c d =>
        ∀ (x : BitString ℓ) (bit : Bool),
          PostBPPAcceptsAt M (mleOracle A_cur) (c * 2 ^ (d * ℓ)) (List.ofFn x) bit →
          xor (p.1 p.2.2.1 (BitString.equivFin ℓ x)) (p.2.1 p.2.2.2 (BitString.equivFin ℓ x)) = bit
      | .maE _ _ V c d cπ dπ =>
        ∀ (x : BitString ℓ),
          ((∃ π : BitString (cπ * 2 ^ (dπ * ℓ)),
              (2 : ℝ) / 3 ≤ machineProb V (mleOracle A_cur) (c * 2 ^ (d * ℓ))
                (encPair encBits encBits (List.ofFn x, List.ofFn π))
                (fun w => decodeBoolOut w = true)) →
            xor (p.1 p.2.2.1 (BitString.equivFin ℓ x))
              (p.2.1 p.2.2.2 (BitString.equivFin ℓ x)) = true) ∧
          ((∀ π : BitString (cπ * 2 ^ (dπ * ℓ)),
              machineProb V (mleOracle A_cur) (c * 2 ^ (d * ℓ))
                (encPair encBits encBits (List.ofFn x, List.ofFn π))
                (fun w => decodeBoolOut w = true) ≤ (1 : ℝ) / 3) →
            xor (p.1 p.2.2.1 (BitString.equivFin ℓ x))
              (p.2.1 p.2.2.2 (BitString.equivFin ℓ x)) = false) } := by
  classical
  cases cand with
  | postBPE k m_st M c d =>
    let expM := candExpM (.postBPE k m_st M c d)
    let bitM := expM * ℓ
    let n := 2 ^ ℓ
    let m := 2 ^ bitM
    let aliceOf (X : XorList n m) : Language Bool :=
      patchHalfLen (oracleHalf A_prev false) (bitM + ℓ) (encodeXorHalfBit ℓ bitM X)
    let bobOf (Y : XorList n m) : Language Bool :=
      patchHalfLen (oracleHalf A_prev true) (bitM + ℓ) (encodeXorHalfBit ℓ bitM Y)
    have hexp_eq : expM = 2 * max 1 d + 10 := rfl
    have hℓ_ge : max 14 (14 + max 1 c) ≤ ℓ := hmin
    have hℓc : 14 + max 1 c ≤ ℓ := le_trans (le_max_right _ _) hℓ_ge
    let T := c * 2 ^ (d * ℓ)
    let S (x : BitString ℓ) : PostBPPProtocol (XorList n m) (XorList n m) Bool :=
      { randBits := T
        commBits := 2 * T ^ 2
        proto := fun r =>
          ((theorem15_postBPP_simulation M T (List.ofFn x)).proto r).comap aliceOf bobOf
        depth_le := fun r => by
          rw [Protocol.depth_comap]
          exact (theorem15_postBPP_simulation M T (List.ofFn x)).depth_le r }
    have hm_ge : 20 * n ≤ m := by
      dsimp only [n, m, bitM]
      have h1 : 20 ≤ 2 ^ 5 := by decide
      have hd1 : 1 ≤ max 1 d := le_max_left 1 d
      have h2 : 5 + ℓ ≤ expM * ℓ := by rw [hexp_eq]; nlinarith
      calc 20 * 2 ^ ℓ ≤ 2 ^ 5 * 2 ^ ℓ := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (5 + ℓ) := (Nat.pow_add 2 5 ℓ).symm
        _ ≤ 2 ^ (expM * ℓ) := Nat.pow_le_pow_right (by decide) h2
    have hcomp_le : n * (1000 * n + 1) * (2 * T + 10 + 2 * T ^ 2) ≤ m / 2 := by
      let c' := max 1 c
      let d' := max 1 d
      have hT_le : T ≤ c' * 2 ^ (d' * ℓ) := by
        dsimp only [T, c', d']
        exact Nat.mul_le_mul (le_max_right 1 c)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ (le_max_right 1 d)))
      have hT_sq : 2 * T + 10 + 2 * T ^ 2 ≤ 14 * (c' * 2 ^ (d' * ℓ)) ^ 2 := by
        have hpos : 1 ≤ c' * 2 ^ (d' * ℓ) := Nat.mul_pos (le_max_left 1 c) (Nat.two_pow_pos _)
        nlinarith
      have hn_part : n * (1000 * n + 1) ≤ 1001 * n ^ 2 := by
        have : 1 ≤ n := Nat.two_pow_pos ℓ
        nlinarith
      have hprod : 2 * (n * (1000 * n + 1) * (2 * T + 10 + 2 * T ^ 2)) ≤ m := by
        have hpow_c : c' ^ 2 ≤ 2 ^ (2 * c') := by
          calc c' ^ 2 ≤ (2 ^ c') ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
            _ = 2 ^ (2 * c') := by rw [← Nat.pow_mul, mul_comm]
        have h28 : 28028 ≤ 2 ^ 15 := by decide
        have hexp_bound : 15 + 2 * c' + (2 * d' + 2) * ℓ ≤ expM * ℓ := by
          rw [hexp_eq]
          dsimp only [c', d'] at hℓc ⊢
          nlinarith
        calc 2 * (n * (1000 * n + 1) * (2 * T + 10 + 2 * T ^ 2))
            ≤ 2 * (1001 * n ^ 2 * (14 * (c' * 2 ^ (d' * ℓ)) ^ 2)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_part hT_sq)
          _ = 28028 * c' ^ 2 * (n ^ 2 * (2 ^ (d' * ℓ)) ^ 2) := by ring
          _ ≤ 2 ^ 15 * 2 ^ (2 * c') * (2 ^ (2 * ℓ) * 2 ^ (2 * d' * ℓ)) := by
              have hn2 : n ^ 2 = 2 ^ (2 * ℓ) := by dsimp only [n]; rw [← Nat.pow_mul, mul_comm]
              have hd2 : (2 ^ (d' * ℓ)) ^ 2 = 2 ^ (2 * d' * ℓ) := by
                rw [← Nat.pow_mul]; congr 1; ring
              rw [hn2, hd2]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h28 hpow_c)
          _ = 2 ^ (15 + 2 * c' + (2 * d' + 2) * ℓ) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
              congr 1; ring
          _ ≤ 2 ^ bitM := Nat.pow_le_pow_right (by decide) hexp_bound
      omega
    have hex := stage_diagonalize_postBPP hℓ hm_ge S (fun _ => le_rfl) (fun _ => le_rfl) hcomp_le
    let X := hex.choose
    let Y := hex.choose_spec.choose
    let a := hex.choose_spec.choose_spec.choose
    let b := hex.choose_spec.choose_spec.choose_spec.choose
    have hprop := hex.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨⟨X, Y, a, b⟩, ?_⟩
    dsimp only
    intro x bit hacc
    let A_cur := patchOracleSlice A_prev (bitM + ℓ + 1) (encodeXorSliceBit ℓ bitM X Y)
    have hhalf0 : oracleHalf A_cur false = aliceOf X :=
      oracleHalf_patchOracleSliceBit_false A_prev ℓ bitM X Y
    have hhalf1 : oracleHalf A_cur true = bobOf Y :=
      oracleHalf_patchOracleSliceBit_true A_prev ℓ bitM X Y
    have hrun_eq : ∀ r : BitString T,
        ((S x).proto r).run X Y =
          decodePostOut (runWithCoins M (mleOracle A_cur) T (List.ofFn x) r) := by
      intro r
      dsimp only [S]
      rw [Protocol.run_comap, ← hhalf0, ← hhalf1]
      exact run_theorem15_postBPP_simulation M T (List.ofFn x) A_cur r
    have hnb_eq : (S x).nonBotCount X Y =
        (Finset.univ.filter fun r : BitString T =>
          decodePostOut (runWithCoins M (mleOracle A_cur) T (List.ofFn x) r) ≠ none).card := by
      rw [PostBPPProtocol.nonBotCount_eq_card]
      apply congrArg Finset.card; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq r]
    have hout_eq : (S x).outputCount X Y bit =
        (Finset.univ.filter fun r : BitString T =>
          decodePostOut (runWithCoins M (mleOracle A_cur) T (List.ofFn x) r) = some bit).card := by
      rw [PostBPPProtocol.outputCount_eq_card]
      apply congrArg Finset.card; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq r]
    have hmp_nb :
        machineProb M (mleOracle A_cur) T (List.ofFn x) (fun w => decodePostOut w ≠ none) =
        ((S x).nonBotCount X Y : ℝ) / (2 : ℝ) ^ T := by
      rw [machineProb_eq_card_div, hnb_eq]
    have hmp_out :
        machineProb M (mleOracle A_cur) T (List.ofFn x) (fun w => decodePostOut w = some bit) =
        ((S x).outputCount X Y bit : ℝ) / (2 : ℝ) ^ T := by
      rw [machineProb_eq_card_div, hout_eq]
    have hpos_S : 0 < (S x).nonBotCount X Y := by
      have hp : 0 < machineProb M (mleOracle A_cur) T (List.ofFn x)
          (fun w => decodePostOut w ≠ none) := hacc.1
      rw [hmp_nb] at hp
      have h2p : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have hposR : (0 : ℝ) < ((S x).nonBotCount X Y : ℝ) := (div_pos_iff_of_pos_right h2p).mp hp
      exact_mod_cast hposR
    have hgood_S :
        (2 : ℝ) / 3 * ((S x).nonBotCount X Y : ℝ) ≤ ((S x).outputCount X Y bit : ℝ) := by
      have hg : (2 : ℝ) / 3 * machineProb M (mleOracle A_cur) T (List.ofFn x)
            (fun w => decodePostOut w ≠ none) ≤
          machineProb M (mleOracle A_cur) T (List.ofFn x)
            (fun w => decodePostOut w = some bit) := hacc.2
      rw [hmp_nb, hmp_out] at hg
      have h2p : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      have h1 := mul_le_mul_of_nonneg_right hg h2p.le
      rw [mul_assoc, div_mul_cancel₀ _ h2p.ne', div_mul_cancel₀ _ h2p.ne'] at h1
      exact h1
    exact hprop x bit hpos_S hgood_S
  | maE k m_st V c d cπ dπ =>
    let expM := candExpM (.maE k m_st V c d cπ dπ)
    let bitM := expM * ℓ
    let n := 2 ^ ℓ
    let m := 2 ^ bitM
    let aliceOf (X : XorList n m) : Language Bool :=
      patchHalfLen (oracleHalf A_prev false) (bitM + ℓ) (encodeXorHalfBit ℓ bitM X)
    let bobOf (Y : XorList n m) : Language Bool :=
      patchHalfLen (oracleHalf A_prev true) (bitM + ℓ) (encodeXorHalfBit ℓ bitM Y)
    have hexp_eq : expM = 2 * max 1 d + max 1 dπ + 12 := rfl
    have hℓ_ge : max 20 (20 + max 1 c + max 1 cπ) ≤ ℓ := hmin
    have hℓc : 20 + max 1 c + max 1 cπ ≤ ℓ := le_trans (le_max_right _ _) hℓ_ge
    let T := c * 2 ^ (d * ℓ)
    let L := cπ * 2 ^ (dπ * ℓ)
    let t := 18 * (2 * L + 6)
    let S (x : BitString ℓ) : PostBPPProtocol (XorList n m) (XorList n m) Bool :=
      { randBits := (maeToPostBPP_single V T L (List.ofFn x)).randBits
        commBits := (maeToPostBPP_single V T L (List.ofFn x)).commBits
        proto := fun r =>
          ((maeToPostBPP_single V T L (List.ofFn x)).proto r).comap aliceOf bobOf
        depth_le := fun r => by
          rw [Protocol.depth_comap]
          exact (maeToPostBPP_single V T L (List.ofFn x)).depth_le r }
    have hm_ge : 20 * n ≤ m := by
      dsimp only [n, m, bitM]
      have h1 : 20 ≤ 2 ^ 5 := by decide
      have hd1 : 1 ≤ max 1 d := le_max_left 1 d
      have hdπ1 : 1 ≤ max 1 dπ := le_max_left 1 dπ
      have h2 : 5 + ℓ ≤ expM * ℓ := by rw [hexp_eq]; nlinarith
      calc 20 * 2 ^ ℓ ≤ 2 ^ 5 * 2 ^ ℓ := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (5 + ℓ) := (Nat.pow_add 2 5 ℓ).symm
        _ ≤ 2 ^ (expM * ℓ) := Nat.pow_le_pow_right (by decide) h2
    have hcomp_le :
        n * (1000 * n + 1) * (2 * ((L + 2) + L + t * T) + 10 + t * (2 * T ^ 2)) ≤ m / 2 := by
      let c' := max 1 c
      let d' := max 1 d
      let cπ' := max 1 cπ
      let dπ' := max 1 dπ
      have hT_le : T ≤ c' * 2 ^ (d' * ℓ) := Nat.mul_le_mul (le_max_right 1 c)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ (le_max_right 1 d)))
      have hL_le : L ≤ cπ' * 2 ^ (dπ' * ℓ) := Nat.mul_le_mul (le_max_right 1 cπ)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ (le_max_right 1 dπ)))
      have hT_pos : 1 ≤ c' * 2 ^ (d' * ℓ) := Nat.mul_pos (le_max_left 1 c) (Nat.two_pow_pos _)
      have hL_pos : 1 ≤ cπ' * 2 ^ (dπ' * ℓ) := Nat.mul_pos (le_max_left 1 cπ) (Nat.two_pow_pos _)
      have ht_le : t ≤ 144 * (cπ' * 2 ^ (dπ' * ℓ)) := by dsimp only [t]; nlinarith
      have hinner : 2 * ((L + 2) + L + t * T) + 10 + t * (2 * T ^ 2) ≤
          600 * (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2 := by
        have h1 : t * T ≤ 144 * (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) :=
          Nat.mul_le_mul ht_le hT_le
        have h2 : t * (2 * T ^ 2) ≤ 288 * (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2 := by
          have : 2 * T ^ 2 ≤ 2 * (c' * 2 ^ (d' * ℓ)) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hT_le 2)
          calc t * (2 * T ^ 2)
              ≤ (144 * (cπ' * 2 ^ (dπ' * ℓ))) * (2 * (c' * 2 ^ (d' * ℓ)) ^ 2) :=
                Nat.mul_le_mul ht_le this
            _ = _ := by ring
        have h3 : (c' * 2 ^ (d' * ℓ)) ≤ (c' * 2 ^ (d' * ℓ)) ^ 2 := by nlinarith
        have h4 : (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ≤
            (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2 := Nat.mul_le_mul_left _ h3
        have h5 : (cπ' * 2 ^ (dπ' * ℓ)) ≤ (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2 :=
          Nat.le_mul_of_pos_right _ (by positivity)
        have h6 : 1 ≤ (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2 :=
          Nat.mul_pos hL_pos (by positivity)
        linarith
      have hn_part : n * (1000 * n + 1) ≤ 1001 * n ^ 2 := by
        have : 1 ≤ n := Nat.two_pow_pos ℓ
        nlinarith
      have hprod : 2 * (n * (1000 * n + 1) *
          (2 * ((L + 2) + L + t * T) + 10 + t * (2 * T ^ 2))) ≤ m := by
        have hconst : 2 * 1001 * 600 ≤ 2 ^ 21 := by decide
        have hc2 : c' ^ 2 ≤ 2 ^ (2 * c') := by
          calc c' ^ 2 ≤ (2 ^ c') ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
            _ = 2 ^ (2 * c') := by rw [← Nat.pow_mul, mul_comm]
        have hcπ : cπ' ≤ 2 ^ cπ' := Nat.lt_two_pow_self.le
        have hexp_bound : 21 + cπ' + 2 * c' + (2 * d' + dπ' + 2) * ℓ ≤ expM * ℓ := by
          rw [hexp_eq]
          have h10 : 21 + cπ' + 2 * c' ≤ 10 * ℓ := by dsimp only [c', cπ'] at hℓc ⊢; omega
          have hmul : (2 * d' + dπ' + 2) * ℓ + 10 * ℓ = (2 * d' + dπ' + 12) * ℓ := by ring
          dsimp only [d', dπ'] at hmul ⊢
          omega
        calc 2 * (n * (1000 * n + 1) *
              (2 * ((L + 2) + L + t * T) + 10 + t * (2 * T ^ 2)))
            ≤ 2 * (1001 * n ^ 2 * (600 * (cπ' * 2 ^ (dπ' * ℓ)) * (c' * 2 ^ (d' * ℓ)) ^ 2)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_part hinner)
          _ = (2 * 1001 * 600) * cπ' * c' ^ 2 *
                (n ^ 2 * 2 ^ (dπ' * ℓ) * (2 ^ (d' * ℓ)) ^ 2) := by ring
          _ ≤ 2 ^ 21 * 2 ^ cπ' * 2 ^ (2 * c') *
              (2 ^ (2 * ℓ) * 2 ^ (dπ' * ℓ) * 2 ^ (2 * d' * ℓ)) := by
              have hn2 : n ^ 2 = 2 ^ (2 * ℓ) := by dsimp only [n]; rw [← Nat.pow_mul, mul_comm]
              have hd2 : (2 ^ (d' * ℓ)) ^ 2 = 2 ^ (2 * d' * ℓ) := by
                rw [← Nat.pow_mul]; congr 1; ring
              rw [hn2, hd2]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hconst hcπ) hc2)
          _ = 2 ^ (21 + cπ' + 2 * c' + (2 * d' + dπ' + 2) * ℓ) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
              congr 1; ring
          _ ≤ 2 ^ bitM := Nat.pow_le_pow_right (by decide) hexp_bound
      omega
    have hex := stage_diagonalize_postBPP hℓ hm_ge S
      (fun x => (maeToPostBPP_single_randBits V T L (List.ofFn x)).le)
      (fun x => (maeToPostBPP_single_commBits V T L (List.ofFn x)).le) hcomp_le
    let X := hex.choose
    let Y := hex.choose_spec.choose
    let a := hex.choose_spec.choose_spec.choose
    let b := hex.choose_spec.choose_spec.choose_spec.choose
    have hprop := hex.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨⟨X, Y, a, b⟩, ?_⟩
    dsimp only
    intro x
    let A_cur := patchOracleSlice A_prev (bitM + ℓ + 1) (encodeXorSliceBit ℓ bitM X Y)
    have hhalf0 : oracleHalf A_cur false = aliceOf X :=
      oracleHalf_patchOracleSliceBit_false A_prev ℓ bitM X Y
    have hhalf1 : oracleHalf A_cur true = bobOf Y :=
      oracleHalf_patchOracleSliceBit_true A_prev ℓ bitM X Y
    have hnb_eq : (S x).nonBotCount X Y =
        (maeToPostBPP_single V T L (List.ofFn x)).nonBotCount (oracleHalf A_cur false)
          (oracleHalf A_cur true) := by
      rw [PostBPPProtocol.nonBotCount_eq_card, PostBPPProtocol.nonBotCount_eq_card]
      apply congrArg Finset.card; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Protocol.run_comap, hhalf0,
        hhalf1]
    have hout_eq : ∀ bit, (S x).outputCount X Y bit =
        (maeToPostBPP_single V T L (List.ofFn x)).outputCount (oracleHalf A_cur false)
          (oracleHalf A_cur true) bit := fun bit => by
      rw [PostBPPProtocol.outputCount_eq_card, PostBPPProtocol.outputCount_eq_card]
      apply congrArg Finset.card; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Protocol.run_comap, hhalf0,
        hhalf1]
    obtain ⟨hpos_ma, hyes_ma, hno_ma⟩ := maeToPostBPP_single_correct V T L (List.ofFn x) A_cur
    constructor
    · intro hyes
      have h1 := hyes_ma hyes
      rw [← hnb_eq] at hpos_ma h1
      rw [← hout_eq true] at h1
      exact hprop x true hpos_ma h1
    · intro hno
      have h1 := hno_ma hno
      rw [← hnb_eq] at hpos_ma h1
      rw [← hout_eq false] at h1
      exact hprop x false hpos_ma h1

/-- One inductive diagonalization step at stage `i`: given the partial oracle `A_prev` from stages
`< i`, choose `(X, Y, a, b)` at stage `i` and patch `A_prev` at arity `stageArity3 i`. -/
private noncomputable def stage3Step (i : ℕ) (A_prev : Language Bool) :=
  stage3StepAux (enumCand3 i) (stageLen3 i) (one_le_stageLen3 i) (stageLen3_ge_minLen i) A_prev

/-- Partial oracle `oracle3Prefix i` constructed after finishing stages `0, ..., i - 1`. -/
private noncomputable def oracle3Prefix : ℕ → Language Bool
  | 0 => (∅ : Set (List Bool))
  | i + 1 =>
    let A_prev := oracle3Prefix i
    let step := stage3Step i A_prev
    patchOracleSlice A_prev (stageArity3 i)
      (encodeXorSliceBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
        step.1.1 step.1.2.1)

private theorem oracle3Prefix_succ (i : ℕ) :
    oracle3Prefix (i + 1) =
      patchOracleSlice (oracle3Prefix i) (stageArity3 i)
        (encodeXorSliceBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
          (stage3Step i (oracle3Prefix i)).1.1 (stage3Step i (oracle3Prefix i)).1.2.1) := rfl

/-- The final oracle `A₁` for Theorem 3. -/
private noncomputable def oracleA1 : Language Bool :=
  {w : List Bool | ∃ i : ℕ, stageArity3 i = w.length ∧ w ∈ oracle3Prefix (i + 1)}

private theorem oracle3Prefix_mem_of_lt {i : ℕ} {w : List Bool}
    (hw : ∀ j < i, stageArity3 j ≠ w.length) : w ∉ oracle3Prefix i := by
  induction i with
  | zero => exact Set.notMem_empty w
  | succ i ih =>
    rw [oracle3Prefix_succ]
    rw [patchOracleSlice_mem_of_ne _ _ _ (hw i (Nat.lt_succ_self i)).symm]
    exact ih fun j hj => hw j (Nat.lt_succ_of_lt hj)

private theorem oracle3Prefix_agree_of_le {i j : ℕ} (hij : i ≤ j) {w : List Bool}
    (hw : ∀ k, i ≤ k → k < j → stageArity3 k ≠ w.length) :
    w ∈ oracle3Prefix j ↔ w ∈ oracle3Prefix i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · have hij' : i ≤ j := Nat.le_of_lt_succ hlt
      rw [oracle3Prefix_succ]
      rw [patchOracleSlice_mem_of_ne _ _ _ (hw j hij' (Nat.lt_succ_self j)).symm]
      exact ih hij' fun k h1 h2 => hw k h1 (Nat.lt_succ_of_lt h2)

private theorem oracleA1_agree_prefix (i : ℕ) {w : List Bool}
    (hw : w.length ≤ candTimeBound (enumCand3 i) (stageLen3 i)) :
    w ∈ oracleA1 ↔ w ∈ oracle3Prefix (i + 1) := by
  constructor
  · rintro ⟨j, hjlen, hjmem⟩
    have hj_le : j ≤ i := by
      by_contra hgt
      have hlt := candTimeBound_lt_stageArity3_of_lt (not_le.mp hgt)
      omega
    exact (oracle3Prefix_agree_of_le (w := w) (Nat.succ_le_succ hj_le) fun k hk1 _ => by
      have hlt := stageArity3_strictMono (Nat.lt_of_succ_le hk1)
      omega).mpr hjmem
  · intro hmem
    by_cases hex : ∃ j ≤ i, stageArity3 j = w.length
    · obtain ⟨j, hjle, hjlen⟩ := hex
      refine ⟨j, hjlen, ?_⟩
      exact (oracle3Prefix_agree_of_le (w := w) (Nat.succ_le_succ hjle) fun k hk1 _ => by
        have hlt := stageArity3_strictMono (Nat.lt_of_succ_le hk1)
        omega).mp hmem
    · exfalso
      apply oracle3Prefix_mem_of_lt (i := i + 1) (w := w) _ hmem
      intro j hj hjeq
      exact hex ⟨j, Nat.le_of_lt_succ hj, hjeq⟩

private theorem oracleA1_slice_stage (i : ℕ) :
    oracleA1.slice (stageArity3 i) =
      encodeXorSliceBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
        (stage3Step i (oracle3Prefix i)).1.1
        (stage3Step i (oracle3Prefix i)).1.2.1 := by
  funext u
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  have hmem_iff : List.ofFn u ∈ oracleA1 ↔ List.ofFn u ∈ oracle3Prefix (i + 1) := by
    constructor
    · rintro ⟨j, hjlen, hjmem⟩
      have hji : j = i := stageArity3_strictMono.injective (hjlen.trans (by simp))
      subst hji
      exact hjmem
    · intro hm
      exact ⟨i, by simp, hm⟩
  rw [hmem_iff]
  have hsl := patchOracleSlice_slice_self (oracle3Prefix i) (stageArity3 i)
    (encodeXorSliceBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
      (stage3Step i (oracle3Prefix i)).1.1
      (stage3Step i (oracle3Prefix i)).1.2.1)
  have hu := congrFun hsl u
  rw [← Language.slice_eq_true_iff]
  dsimp only [oracle3Prefix]
  rw [hu]

private theorem le_stageLen3 (i : ℕ) : i ≤ stageLen3 i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 : stageLen3 i ≤ stageArity3 i := by dsimp only [stageArity3]; omega
    have h2 : stageArity3 i < stageLen3 (i + 1) := by
      rw [stageLen3_succ]
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (le_max_left _ _)
    omega

private theorem stage3Step_postBPE_spec (i : ℕ) {k m_st c d : ℕ}
    {M' : MultiTapePTM k Bool (Fin m_st) Unit}
    (hcand : enumCand3 i = .postBPE k m_st M' c d) :
    let step := stage3Step i (oracle3Prefix i)
    ∀ (x : BitString (stageLen3 i)) (bit : Bool),
      PostBPPAcceptsAt M' (mleOracle (oracle3Prefix (i + 1))) (c * 2 ^ (d * stageLen3 i))
        (List.ofFn x) bit →
      xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
        (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = bit := by
  have hgen : ∀ (cand : Stage3Candidate) (hmin : candMinLen cand ≤ stageLen3 i)
      (h : cand = .postBPE k m_st M' c d),
      let step := stage3StepAux cand (stageLen3 i) (one_le_stageLen3 i) hmin (oracle3Prefix i)
      let A_cur := patchOracleSlice (oracle3Prefix i)
        (candExpM cand * stageLen3 i + stageLen3 i + 1)
        (encodeXorSliceBit (stageLen3 i) (candExpM cand * stageLen3 i) step.1.1 step.1.2.1)
      ∀ (x : BitString (stageLen3 i)) (bit : Bool),
        PostBPPAcceptsAt M' (mleOracle A_cur) (c * 2 ^ (d * stageLen3 i)) (List.ofFn x) bit →
        xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
          (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = bit := by
    rintro _ hmin rfl
    exact (stage3StepAux _ _ _ hmin (oracle3Prefix i)).2
  rw [oracle3Prefix_succ]
  exact hgen (enumCand3 i) (stageLen3_ge_minLen i) hcand

private theorem stage3Step_maE_spec (i : ℕ) {k m_st c d cπ dπ : ℕ}
    {V' : MultiTapePTM k Bool (Fin m_st) Unit}
    (hcand : enumCand3 i = .maE k m_st V' c d cπ dπ) :
    let step := stage3Step i (oracle3Prefix i)
    ∀ (x : BitString (stageLen3 i)),
      ((∃ π : BitString (cπ * 2 ^ (dπ * stageLen3 i)),
          (2 : ℝ) / 3 ≤ machineProb V' (mleOracle (oracle3Prefix (i + 1)))
            (c * 2 ^ (d * stageLen3 i))
            (encPair encBits encBits (List.ofFn x, List.ofFn π))
            (fun w => decodeBoolOut w = true)) →
        xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
          (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = true) ∧
      ((∀ π : BitString (cπ * 2 ^ (dπ * stageLen3 i)),
          machineProb V' (mleOracle (oracle3Prefix (i + 1))) (c * 2 ^ (d * stageLen3 i))
            (encPair encBits encBits (List.ofFn x, List.ofFn π))
            (fun w => decodeBoolOut w = true) ≤ (1 : ℝ) / 3) →
        xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
          (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = false) := by
  have hgen : ∀ (cand : Stage3Candidate) (hmin : candMinLen cand ≤ stageLen3 i)
      (h : cand = .maE k m_st V' c d cπ dπ),
      let step := stage3StepAux cand (stageLen3 i) (one_le_stageLen3 i) hmin (oracle3Prefix i)
      let A_cur := patchOracleSlice (oracle3Prefix i)
        (candExpM cand * stageLen3 i + stageLen3 i + 1)
        (encodeXorSliceBit (stageLen3 i) (candExpM cand * stageLen3 i) step.1.1 step.1.2.1)
      ∀ (x : BitString (stageLen3 i)),
        ((∃ π : BitString (cπ * 2 ^ (dπ * stageLen3 i)),
            (2 : ℝ) / 3 ≤ machineProb V' (mleOracle A_cur) (c * 2 ^ (d * stageLen3 i))
              (encPair encBits encBits (List.ofFn x, List.ofFn π))
              (fun w => decodeBoolOut w = true)) →
          xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
            (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = true) ∧
        ((∀ π : BitString (cπ * 2 ^ (dπ * stageLen3 i)),
            machineProb V' (mleOracle A_cur) (c * 2 ^ (d * stageLen3 i))
              (encPair encBits encBits (List.ofFn x, List.ofFn π))
              (fun w => decodeBoolOut w = true) ≤ (1 : ℝ) / 3) →
          xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
            (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) = false) := by
    rintro _ hmin rfl
    exact (stage3StepAux _ _ _ hmin (oracle3Prefix i)).2
  rw [oracle3Prefix_succ]
  exact hgen (enumCand3 i) (stageLen3_ge_minLen i) hcand

/-- **Theorem 3** (Sections 1.1 and 3.2): there exists an oracle `A₁` such that both
`pr-PostBPE^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]` and `pr-MA_E^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]`. -/
theorem theorem3_algebrization_barrier :
    ∃ A₁ : Language Bool,
      PromisePostBPEWithOracle (mleOracle A₁) ⊆ IOLinearOracleSIZE A₁ ∧
      PromiseMAEWithOracle (mleOracle A₁) ⊆ IOLinearOracleSIZE A₁ := by
  refine ⟨oracleA1, ?_, ?_⟩
  · rintro Q ⟨k, Control, hfin, M, c, d, hyes, hno⟩
    let _ := Fintype.ofFinite Control
    let eCtrl := Fintype.equivFin Control
    let M' : MultiTapePTM k Bool (Fin (Fintype.card Control)) Unit := relabelPTM M eCtrl
    let cand : Stage3Candidate := .postBPE k (Fintype.card Control) M' c d
    refine ⟨2 * candExpM cand + 10, fun N => ?_⟩
    obtain ⟨i, hiN, hicand⟩ := enumCand3_infinitely_often cand N
    let step := stage3Step i (oracle3Prefix i)
    let C := xorNonSolCircuitBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
      step.1.2.2.1 step.1.2.2.2
    refine ⟨stageLen3 i, hiN.trans (le_stageLen3 i), C, ?_, ?_⟩
    · rw [wireSize_xorNonSolCircuitBit, hicand]
      nlinarith
    · have hfuel_le : c * 2 ^ (d * stageLen3 i) ≤ candTimeBound (enumCand3 i) (stageLen3 i) := by
        rw [hicand]
        dsimp only [candTimeBound]
        exact Nat.mul_le_mul (le_max_right 1 c)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right 1 d)))
      have hagree : ∀ w : List Bool, w.length ≤ c * 2 ^ (d * stageLen3 i) →
          (w ∈ oracleA1 ↔ w ∈ oracle3Prefix (i + 1)) := fun w hw =>
        oracleA1_agree_prefix i (hw.trans hfuel_le)
      have heval : ∀ x : BitString (stageLen3 i),
          C.eval (oracleInterpretation oracleA1) x 0 =
            xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
              (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) := fun x =>
        eval_xorNonSolCircuitBit _ _ oracleA1 step.1.1 step.1.2.1 (oracleA1_slice_stage i) _ _ x
      dsimp only [cand] at hicand
      have hsp := stage3Step_postBPE_spec i hicand
      constructor
      · intro x hx
        rw [heval x]
        have hacc := hyes (List.ofFn x) hx
        simp only [List.length_ofFn] at hacc
        refine hsp x true ?_
        rw [postBPPAcceptsAt_iff] at hacc ⊢
        rw [machineProb_relabel, machineProb_relabel,
          ← machineProb_mleOracle_congr M hagree, ← machineProb_mleOracle_congr M hagree]
        exact hacc
      · intro x hx
        rw [heval x]
        have hacc := hno (List.ofFn x) hx
        simp only [List.length_ofFn] at hacc
        refine hsp x false ?_
        rw [postBPPAcceptsAt_iff] at hacc ⊢
        rw [machineProb_relabel, machineProb_relabel,
          ← machineProb_mleOracle_congr M hagree, ← machineProb_mleOracle_congr M hagree]
        exact hacc
  · rintro Q ⟨k, Control, hfin, V, c, d, cπ, dπ, hyes, hno⟩
    let _ := Fintype.ofFinite Control
    let eCtrl := Fintype.equivFin Control
    let V' : MultiTapePTM k Bool (Fin (Fintype.card Control)) Unit := relabelPTM V eCtrl
    let cand : Stage3Candidate := .maE k (Fintype.card Control) V' c d cπ dπ
    refine ⟨2 * candExpM cand + 10, fun N => ?_⟩
    obtain ⟨i, hiN, hicand⟩ := enumCand3_infinitely_often cand N
    let step := stage3Step i (oracle3Prefix i)
    let C := xorNonSolCircuitBit (stageLen3 i) (candExpM (enumCand3 i) * stageLen3 i)
      step.1.2.2.1 step.1.2.2.2
    refine ⟨stageLen3 i, hiN.trans (le_stageLen3 i), C, ?_, ?_⟩
    · rw [wireSize_xorNonSolCircuitBit, hicand]
      nlinarith
    · have hfuel_le : c * 2 ^ (d * stageLen3 i) ≤ candTimeBound (enumCand3 i) (stageLen3 i) := by
        rw [hicand]
        dsimp only [candTimeBound]
        exact Nat.mul_le_mul (le_max_right 1 c)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right 1 d)))
      have hagree : ∀ w : List Bool, w.length ≤ c * 2 ^ (d * stageLen3 i) →
          (w ∈ oracleA1 ↔ w ∈ oracle3Prefix (i + 1)) := fun w hw =>
        oracleA1_agree_prefix i (hw.trans hfuel_le)
      have heval : ∀ x : BitString (stageLen3 i),
          C.eval (oracleInterpretation oracleA1) x 0 =
            xor (step.1.1 step.1.2.2.1 (BitString.equivFin _ x))
              (step.1.2.1 step.1.2.2.2 (BitString.equivFin _ x)) := fun x =>
        eval_xorNonSolCircuitBit _ _ oracleA1 step.1.1 step.1.2.1 (oracleA1_slice_stage i) _ _ x
      dsimp only [cand] at hicand
      have hsp := stage3Step_maE_spec i hicand
      constructor
      · intro x hx
        rw [heval x]
        have hfx := hyes (List.ofFn x) hx
        rw [List.length_ofFn] at hfx
        obtain ⟨π, hπ⟩ := hfx
        refine (hsp x).1 ⟨π, ?_⟩
        rw [machineProb_relabel, ← machineProb_mleOracle_congr V hagree]
        exact hπ
      · intro x hx
        rw [heval x]
        have hπs := hno (List.ofFn x) hx
        rw [List.length_ofFn] at hπs
        refine (hsp x).2 fun π => ?_
        rw [machineProb_relabel, ← machineProb_mleOracle_congr V hagree]
        exact hπs π

/-- **Theorem 3** (Section 1.1 & Section 3.2): there exists an oracle `A₁` such that
`pr-PostBPE^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]`. -/
theorem theorem3_postBPE_algebrization_barrier :
    ∃ A₁ : Language Bool, PromisePostBPEWithOracle (mleOracle A₁) ⊆ IOLinearOracleSIZE A₁ :=
  let ⟨A₁, h1, _⟩ := theorem3_algebrization_barrier
  ⟨A₁, h1⟩

/-- **Corollary of Theorem 3** (Section 1.1): there exists an oracle `A₁` such that
`pr-MA_E^{Ã₁} ⊆ i.o.-SIZE^{A₁}[O(n)]`. -/
theorem theorem3_maE_algebrization_barrier :
    ∃ A₁ : Language Bool, PromiseMAEWithOracle (mleOracle A₁) ⊆ IOLinearOracleSIZE A₁ :=
  let ⟨A₁, _, h2⟩ := theorem3_algebrization_barrier
  ⟨A₁, h2⟩

end Papers.lipics_itcs_2026_37
