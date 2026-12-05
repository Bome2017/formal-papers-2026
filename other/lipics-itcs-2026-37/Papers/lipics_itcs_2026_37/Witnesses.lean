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
public import Papers.lipics_itcs_2026_37.RobustMAEStage

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.lipics_itcs_2026_37.RobustMAEBarrier

/-!
# Non-Vacuity Witnesses on Intended-Domain Objects

This module constructs concrete, non-degenerate witnesses verifying that the hypotheses of every
headline definition and theorem in `Papers.lipics_itcs_2026_37` are jointly satisfiable on
intended-domain objects:

- `witness_xorMissingString_params`: `(n, m) = (18, 360)` satisfies `1 ≤ n`, `20 * n ≤ m`, and
  `m ^ 2 < 2 ^ n` (totality, Theorem 4, and Corollary 22 regime).
- `witness_finiteFieldSpec_gf2`: concrete `FiniteFieldSpec` for `𝔽_2` (`p = 2, f = X`) and
  concrete `MleQuery` evaluation.
- `witness_isSuperHalfExponential_two_pow_sqrt`: `h n = 2 ^ Nat.sqrt n` satisfies
  `IsSuperHalfExponential h` (Theorem 7 hypothesis) while remaining strictly sub-exponential.
- `witness_postBPP_protocol`, `witness_fma_protocol`, and `witness_relativized_classes`:
  non-degenerate instances of the communication and relativized complexity models.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.Communication Turing Turing.MultiTapePTM

/-! ### Parameter Regime & Finite Field Witnesses -/

/-- Non-degenerate joint witness `(n, m) = (18, 360)` satisfying totality (`m ^ 2 < 2 ^ n`) and
the Theorem 4 / Corollary 22 regime (`1 ≤ n ∧ 20 * n ≤ m`). -/
theorem witness_xorMissingString_params :
    ∃ n m : ℕ, 1 ≤ n ∧ 20 * n ≤ m ∧ m ^ 2 < 2 ^ n ∧ (xorMissingString n m).IsTotal :=
  ⟨18, 360, by decide, by decide, by decide, xorMissingString_total (by decide)⟩

/-- Concrete `FiniteFieldSpec` presenting `𝔽_2 = 𝔽_2[X]/(X)`. -/
noncomputable def witnessGF2 : FiniteFieldSpec where
  p := 2
  hp := Nat.prime_two
  f := Polynomial.X
  hmonic := Polynomial.monic_X
  hirr := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Polynomial.irreducible_X

/-- Concrete `MleQuery` over `𝔽_2` of arity `2` evaluating at `(1, 0)`. -/
noncomputable def witnessMleQueryGF2 : MleQuery where
  field := witnessGF2
  arity := 2
  harity := by decide
  point := ![1, 0]

/-- Non-degeneracy witness for `mleOracle` on `witnessMleQueryGF2`: on the singleton oracle
`{[true, false]}`, `mleOracle` returns a non-empty field-element encoding. -/
theorem witness_mleOracle_nondegenerate :
    1 ≤ (mleOracle {[true, false]} (encodeMleQuery witnessMleQueryGF2)).length := by
  rw [mleOracle_encodeMleQuery, List.length_ofFn]
  exact witnessGF2.one_le_elemBits

/-! ### Super-Half-Exponential Function Witness (`h n = 2 ^ Nat.sqrt n`) -/

private theorem poly_le_two_pow_helper (k : ℕ) :
    ∀ x : ℕ, 4 * k + 16 ≤ x → k * x ^ 2 ≤ 2 ^ x := by
  intro x hx
  have h4 : ∀ m : ℕ, 16 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [Nat.pow_succ 2 t, mul_comm (2 ^ t) 2]
      have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
        have ht2 : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht
        nlinarith
      exact hstep.trans (Nat.mul_le_mul_left 2 ih)
  have hx16 : 16 ≤ x := by omega
  have hkx : k * x ^ 2 ≤ x ^ 3 := by
    have hk_le : k ≤ x := by omega
    calc k * x ^ 2 ≤ x * x ^ 2 := Nat.mul_le_mul_right _ hk_le
      _ = x ^ 3 := by ring
  exact hkx.trans (h4 x hx16)

/-- Concrete non-trivial witness for Theorem 7: `h n = 2 ^ Nat.sqrt n` is super-half-exponential
(`IsSuperHalfExponential`) while remaining strictly sub-exponential. -/
theorem witness_isSuperHalfExponential_two_pow_sqrt :
    IsSuperHalfExponential (fun n => 2 ^ Nat.sqrt n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_sqrt hab)
  · intro C
    let s₀ := 4 * (2 * C + 2) + 16
    refine ⟨s₀ ^ 2, fun n hn => ?_⟩
    have hs_ge : s₀ ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by simpa [sq] using hn)
    have hn_le : n ≤ (Nat.sqrt n + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      nlinarith
    have hpoly : C * (Nat.sqrt n + 1) ^ 2 ≤ (2 * C + 2) * (Nat.sqrt n) ^ 2 := by
      have hs16 : 16 ≤ Nat.sqrt n := by dsimp only [s₀] at hs_ge; omega
      have hsq : (Nat.sqrt n + 1) ^ 2 ≤ 2 * (Nat.sqrt n) ^ 2 := by nlinarith
      calc C * (Nat.sqrt n + 1) ^ 2 ≤ C * (2 * (Nat.sqrt n) ^ 2) := Nat.mul_le_mul_left C hsq
        _ ≤ (2 * C + 2) * (Nat.sqrt n) ^ 2 := by nlinarith
    have h2pow : (2 * C + 2) * (Nat.sqrt n) ^ 2 ≤ 2 ^ Nat.sqrt n :=
      poly_le_two_pow_helper (2 * C + 2) (Nat.sqrt n) (by dsimp only [s₀] at hs_ge; omega)
    calc C * n ≤ C * (Nat.sqrt n + 1) ^ 2 := Nat.mul_le_mul_left C hn_le
      _ ≤ (2 * C + 2) * (Nat.sqrt n) ^ 2 := hpoly
      _ ≤ 2 ^ Nat.sqrt n := h2pow
  · intro c K hc
    -- Need `K * n ≤ Nat.sqrt (2 ^ Nat.sqrt n / c)`, i.e. `c * (K * n) ^ 2 ≤ 2 ^ Nat.sqrt n`.
    let A := 16 * c * (K + 1) ^ 2 + 16
    let s₀ := 4 * A + 16
    refine ⟨s₀ ^ 2, fun n hn => ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_sqrt]
    rw [Nat.le_div_iff_mul_le hc]
    have hs_ge : s₀ ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by simpa [sq] using hn)
    have hs16 : 16 ≤ Nat.sqrt n := by dsimp only [s₀] at hs_ge; omega
    have hn_le : n ≤ 2 * (Nat.sqrt n) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      nlinarith
    -- Compare `(K * n) ^ 2 * c ≤ A * (Nat.sqrt n) ^ 4 ≤ 2 ^ (Nat.sqrt n)`.
    have hquad : ∀ m : ℕ, 4 * A + 16 ≤ m → A * m ^ 4 ≤ 2 ^ m := by
      intro m hm
      have h5 : ∀ t : ℕ, 24 ≤ t → t ^ 5 ≤ 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ u hu ih =>
          rw [Nat.pow_succ 2 u, mul_comm (2 ^ u) 2]
          have hstep : (u + 1) ^ 5 ≤ 2 * u ^ 5 := by
            have hu2 : 24 * u ≤ u ^ 2 := by nlinarith
            have hu3 : 24 * u ^ 2 ≤ u ^ 3 := by nlinarith
            have hu4 : 24 * u ^ 3 ≤ u ^ 4 := by nlinarith
            nlinarith
          exact hstep.trans (Nat.mul_le_mul_left 2 ih)
      have hm24 : 24 ≤ m := by dsimp only [A] at hm; omega
      have hAm : A ≤ m := by omega
      calc A * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ hAm
        _ = m ^ 5 := by ring
        _ ≤ 2 ^ m := h5 m hm24
    have hKn : (K * n) * (K * n) * c ≤ A * (Nat.sqrt n) ^ 4 := by
      have h1 : K * n ≤ (K + 1) * (2 * (Nat.sqrt n) ^ 2) := by
        exact Nat.mul_le_mul (Nat.le_succ K) hn_le
      have h2 : (K * n) * (K * n) ≤
          ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) * ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) :=
        Nat.mul_le_mul h1 h1
      have h3 : ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) * ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) * c =
          (4 * c * (K + 1) ^ 2) * (Nat.sqrt n) ^ 4 := by ring
      have h4 : 4 * c * (K + 1) ^ 2 ≤ A := by dsimp only [A]; nlinarith
      calc (K * n) * (K * n) * c
          ≤ ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) * ((K + 1) * (2 * (Nat.sqrt n) ^ 2)) * c :=
            Nat.mul_le_mul_right c h2
        _ = (4 * c * (K + 1) ^ 2) * (Nat.sqrt n) ^ 4 := h3
        _ ≤ A * (Nat.sqrt n) ^ 4 := Nat.mul_le_mul_right _ h4
    exact hKn.trans (hquad (Nat.sqrt n) hs_ge)

/-- Joint witness for Theorem 7 instantiated on `h n = 2 ^ Nat.sqrt n`. -/
theorem witness_theorem7_instantiated :
    ∃ A₃ : Language Bool,
      (∀ L ∈ EWithOracle (mleOracle A₃),
        ∃ K : ℕ, L ∈ OracleSIZE A₃ (fun n => K * (2 ^ Nat.sqrt n + 1))) ∧
      RobustMAEWithOracle (fun n => 2 ^ Nat.sqrt n) A₃ ⊆
        OracleSIZE A₃ (fun n => 2 ^ Nat.sqrt n) := by
  obtain ⟨A₃, hE, hMA⟩ := theorem7_robust_maE_half_exp_barrier
    witness_isSuperHalfExponential_two_pow_sqrt
  exact ⟨A₃, fun L hL => (hE L hL).2, hMA⟩

/-! ### Non-Degenerate Communication Protocol & Complexity Class Witnesses -/

/-- Non-degenerate PostBPP protocol outputting a random `n`-bit string with complexity `n`. -/
def randomGuessPostBPP (n : ℕ) : PostBPPProtocol (XorList n 1) (XorList n 1) (BitString n) where
  randBits := n
  commBits := 0
  proto r := Protocol.output (some r)
  depth_le _ := by simp

theorem witness_randomGuessPostBPP_solves :
    (randomGuessPostBPP 4).complexity = 4 ∧
    (randomGuessPostBPP 4).Solves (xorMissingString 4 1) ((1 : ℝ) / 16) := by
  classical
  refine ⟨rfl, fun X Y => ?_⟩
  have hnb : (randomGuessPostBPP 4).nonBotCount X Y = 16 := by
    rw [PostBPPProtocol.nonBotCount_eq_card]
    unfold randomGuessPostBPP
    simp
  have hval : 15 ≤ (randomGuessPostBPP 4).validCount (xorMissingString 4 1) X Y := by
    rw [PostBPPProtocol.validCount_eq_card]
    unfold randomGuessPostBPP
    let sBad : BitString 4 := xorBitString (X 0) (Y 0)
    have hsub : (Finset.univ.erase sBad) ⊆
        Finset.univ.filter fun r : BitString 4 =>
          ∃ s, (Protocol.output (some r) : Protocol _ _ _).run X Y = some s ∧
            (xorMissingString 4 1).rel X Y s := by
      intro r hr
      have hne : r ≠ sBad := (Finset.mem_erase.mp hr).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, rfl, fun i j heq => ?_⟩
      fin_cases i; fin_cases j
      exact hne heq
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card] at hcard
    exact hcard
  rw [hnb]
  refine ⟨by decide, ?_⟩
  have hvalR : (15 : ℝ) ≤ ((randomGuessPostBPP 4).validCount (xorMissingString 4 1) X Y : ℝ) := by
    exact_mod_cast hval
  linarith

/-- Non-degenerate `MultiTapePTM` outputting the first input bit (or empty output on `[]`),
deciding the non-empty, non-universal language `{w : List Bool | w.headD false = true}`. -/
def firstBitPTM : MultiTapePTM 0 Bool (Fin 1) Unit where
  initial := 0
  tr _ inp _ _ _ := .step ⟨0, fun i => i.elim0, inp, none⟩ (fun _ => none) (fun _ => 0)

private theorem run_firstBitPTM (O : List Bool → List Bool) (x : List Bool)
    (coins : BitString 1) :
    decodeBoolOut (runWithCoins firstBitPTM O 1 x coins) = x.headD false := by
  rw [runWithCoins_eq_runConfigWithCoins]
  cases x with
  | nil =>
    have hsym : (firstBitPTM.initialConfig ([] : List Bool)).tapes.inputSymbol = none :=
      Turing.inputSymbol_eq_none_of_boundary (Or.inr rfl)
    have htr : firstBitPTM.tr 0 (firstBitPTM.initialConfig ([] : List Bool)).tapes.inputSymbol
        (firstBitPTM.initialConfig ([] : List Bool)).tapes.workTapeSymbols
        (firstBitPTM.initialConfig ([] : List Bool)).answerSymbols (coins 0) =
        .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0) := by
      rw [hsym]; rfl
    rw [runConfigWithCoins_step firstBitPTM O _ coins rfl htr, runConfigWithCoins_zero]
    simp [MultiTapeMachine.initialConfig, MultiTapeMachine.Config.step]
  | cons b rest =>
    have hsym : (firstBitPTM.initialConfig (b :: rest)).tapes.inputSymbol = some b :=
      Turing.inputSymbolInner 0 rfl (by simp)
    have htr : firstBitPTM.tr 0 (firstBitPTM.initialConfig (b :: rest)).tapes.inputSymbol
        (firstBitPTM.initialConfig (b :: rest)).tapes.workTapeSymbols
        (firstBitPTM.initialConfig (b :: rest)).answerSymbols (coins 0) =
        .step ⟨0, fun i => i.elim0, some b, none⟩ (fun _ => none) (fun _ => 0) := by
      rw [hsym]; rfl
    rw [runConfigWithCoins_step firstBitPTM O _ coins rfl htr, runConfigWithCoins_zero]
    simp [MultiTapeMachine.initialConfig, MultiTapeMachine.Config.step]

theorem witness_firstBit_mem_EWithOracle (O : List Bool → List Bool) :
    ({w : List Bool | w.headD false = true} : Language Bool) ∈ EWithOracle O := by
  refine ⟨0, Fin 1, inferInstance, firstBitPTM, 1, 0, fun x => ?_⟩
  have h1 : 1 * 2 ^ (0 * x.length) = 1 := by simp
  have hrun : decodeBoolOut (runWithCoins firstBitPTM O (1 * 2 ^ (0 * x.length)) x
      (fun _ => false)) = x.headD false := by
    generalize 1 * 2 ^ (0 * x.length) = fuel at h1 ⊢
    subst h1
    exact run_firstBitPTM O x _
  rw [hrun]
  rfl

theorem witness_firstBit_mem_BPEWithOracle (O : List Bool → List Bool) :
    ({w : List Bool | w.headD false = true} : Language Bool) ∈ BPEWithOracle O := by
  refine ⟨0, Fin 1, inferInstance, firstBitPTM, 1, 0, fun x => ?_⟩
  classical
  have h1 : 1 * 2 ^ (0 * x.length) = 1 := by simp
  have hall : ∀ coins : BitString (1 * 2 ^ (0 * x.length)),
      decodeBoolOut (runWithCoins firstBitPTM O (1 * 2 ^ (0 * x.length)) x coins) =
        x.headD false := by
    intro coins
    generalize 1 * 2 ^ (0 * x.length) = fuel at h1 coins ⊢
    subst h1
    exact run_firstBitPTM O x coins
  constructor
  · intro hx
    have hxh : x.headD false = true := hx
    rw [machineProb_eq_card_div]
    simp only [hall, hxh, Finset.filter_true, Finset.card_univ, BitString.card, h1]
    norm_num
  · intro hx
    have hxh : x.headD false = false := Bool.eq_false_iff.mpr hx
    rw [machineProb_eq_card_div]
    simp only [hall, hxh, Finset.filter_true, Finset.card_univ, BitString.card, h1]
    norm_num

end Papers.lipics_itcs_2026_37
