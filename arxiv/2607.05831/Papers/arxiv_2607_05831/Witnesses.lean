module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05831.Counterexample
public import Papers.arxiv_2607_05831.SDVSWithdraw

import Cslib.Crypto.Primitives.PRG.Basic
import Mathlib.Tactic.NormNum

/-!
# Joint-Hypothesis Non-Vacuity Witnesses

This module constructs genuine, non-degenerate, intended-domain mathematical objects satisfying
all joint hypotheses of every headline theorem in `Papers.arxiv_2607_05831`:

* `witPKE`, `witPRG`, `witPRG11`, `witDilCoreBitEnc`: concrete 2-bit-key randomized XOR PKE
  (`witPKE.Correct`, `PkeDecErrorBounded witPKE 0`), concrete PRGs, and a concrete 11-bit
  `BitEncoding (DilCoreSig ceParams) 11` (`1444 ≤ 2^11 = 2048`).
* `witCoreScheme`: concrete multi-key `PublicCoreScheme` over `Msg = Fin 2`, `Comm = Fin 4`,
  `CoreSig = Fin 4 → Bool`, `Digest = ZMod 4` with `HasCommitmentMinEntropy 4` (`α = 4 > 0`) and
  `HasWitnessFreeSim 0` (`ε_zk = 0`), coupled with `witPKE.keyGen`.
* `witEufAdv`, `witWithdrawAdv`, `witSDVSEufAdv`, `witSDVSWithdrawAdv`: concrete adversaries with
  strictly positive query counts (`qW = qC = qHM = 1`, `qW₁ = qW₂ = qHM₁ = qHM₂ = 1`, `m = 2`,
  `s = 0 ≠ v = 1`).

## Main results

* `Papers.arxiv_2607_05831.witness_lemma1_witness_free_sim`: non-vacuity of Lemma 1 (`lem:zk`).
* `Papers.arxiv_2607_05831.witness_theorem2_unforge`: non-vacuity of Theorem 2 (`thm:unforge`).
* `Papers.arxiv_2607_05831.witness_theorem3_withdraw`: non-vacuity of Theorem 3 (`thm:withdraw`)
  in both the lazy-ROM and fresh-challenge models.
* `Papers.arxiv_2607_05831.witness_dilithium_section32`: non-vacuity of Lemma 2, Remarks
  `rem:sym` & `rem:rr`, Table 1 (`ML-DSA-44/65/87`), and Corollary 1.
* `Papers.arxiv_2607_05831.witness_sdvs_prop1_correctness_and_third_party`: non-vacuity of
  Proposition 1 correctness, single-signature pseudorandomness, and third-party withdrawability.
* `Papers.arxiv_2607_05831.witness_sdvs_prop1_dv_and_euf`: non-vacuity of Proposition 1
  designated-verifier withdrawability (repaired & fresh-challenge) and EUF-CMA-ic unforgeability.
* `Papers.arxiv_2607_05831.witness_counterexamples_concrete`: non-vacuity of both Proposition 1
  Bullet 2 disproofs (`61/120 > 1/2` and `41/80 > 1/2`) on concrete `(witPKE, witPRG11,
  witDilCoreBitEnc)`.
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Concrete non-degenerate PKE, PRGs, and `BitEncoding (DilCoreSig ceParams) 11` -/

/-- Non-degenerate symmetric-key-structured `PKE` on `Fin 2 → Bool` (4 keys, 4 messages, 4
ciphertexts): `Enc(k, m) = k ⊕ m`, `Dec(k, ct) = some (k ⊕ ct)`. -/
noncomputable def witPKE :
    PKE (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool) where
  keyGen := do
    let k ← ProbComp.uniform (Fin 2 → Bool)
    return (k, k)
  encrypt ek m := pure (xorBits ek m)
  decrypt dk ct := some (xorBits dk ct)

/-- `witPKE` is perfectly correct (`witPKE.Correct`). -/
theorem witPKE_correct : witPKE.Correct := by
  intro keys hkeys m ct hct
  simp only [witPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hct
  obtain ⟨k, _, rfl⟩ := hkeys
  subst hct
  simp [witPKE, xorBits_left_involutive]

/-- Every key pair `(k, k)` lies in the support of `witPKE.keyGen`. -/
theorem witPKE_key_mem (k : Fin 2 → Bool) :
    (k, k) ∈ (ProbComp.eval witPKE.keyGen).support := by
  simp only [witPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
  exact ⟨k, by simp, rfl⟩

/-- Concrete PRG expanding 2-bit seeds to 4-bit pads. -/
def witPRG : PRG.Generator (Fin 2 → Bool) (Fin 4 → Bool) :=
  ⟨fun k i => k ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩⟩

/-- Concrete PRG expanding 2-bit seeds to 11-bit pads (for `DilCoreSig ceParams`). -/
def witPRG11 : PRG.Generator (Fin 2 → Bool) (Fin 11 → Bool) :=
  ⟨fun k i => k ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩⟩

/-- Explicit equivalence `DilCoreSig ceParams ≃ ZMod 2 × ZMod 2 × ZMod 19 × ZMod 19`
showing `|DilCoreSig ceParams| = 1444 ≤ 2^11 = 2048`. -/
def ceDilCoreSigEquiv :
    DilCoreSig ceParams ≃ ZMod 2 × ZMod 2 × ZMod 19 × ZMod 19 where
  toFun ρ := (ceEquiv.symm ρ.c_s, ceEquiv.symm ρ.c_v, ρ.z_s 0 0, ρ.z_v 0 0)
  invFun t := ⟨ceEquiv t.1, ceEquiv t.2.1, ceVec t.2.2.1, ceVec t.2.2.2⟩
  left_inv ρ := by
    cases ρ with
    | mk c_s c_v z_s z_v =>
      have hz₁ : ceVec (z_s 0 0) = z_s := by
        funext i j; fin_cases i; fin_cases j; rfl
      have hz₂ : ceVec (z_v 0 0) = z_v := by
        funext i j; fin_cases i; fin_cases j; rfl
      simp [hz₁, hz₂]
  right_inv t := by
    rcases t with ⟨a, b, x, y⟩
    simp [ceVec_apply]

/-- Concrete 11-bit serialization `BitEncoding (DilCoreSig ceParams) 11` (`1444 ≤ 2048`). -/
noncomputable def witDilCoreBitEnc : BitEncoding (DilCoreSig ceParams) 11 :=
  let _ : Fintype (DilCoreSig ceParams) := Fintype.ofEquiv _ ceDilCoreSigEquiv.symm
  BitEncoding.ofCardLe (by
    rw [Fintype.card_congr ceDilCoreSigEquiv]
    simp only [Fintype.card_prod, ZMod.card]
    norm_num)

/-! ### Concrete non-degenerate `PublicCoreScheme` with `α = 4` and `ε_zk = 0` -/

/-- Honest 2-key base signature scheme on `Msg = Fin 2` with `verify pk μ σ = decide (σ = μ)`. -/
noncomputable def witBaseSig : BaseROMSigScheme Unit Bool Bool (Fin 2) (Fin 2) Unit Bool where
  keyGen _ := do
    let b ← ProbComp.uniform Bool
    return (b, b)
  sign _ μ := pure μ
  verify _ μ σ := pure (decide (σ = μ))

/-- Non-degenerate `PublicCoreScheme` with 2-bit messages (`Fin 2`), 4-valued commitments
(`Fin 4`, giving `α = 4` bits of pair min-entropy), 4-bit core signatures (`Fin 4 → Bool`),
perfect witness-free simulatability (`ε_zk = 0`), and `encKeyGen = witPKE.keyGen`. -/
noncomputable def witCoreScheme :
    PublicCoreScheme Unit Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2) (Fin 4)
      (Fin 4 → Bool) (Fin 2) (Fin 2) Unit Bool (ZMod 4) where
  setup := PMF.pure ()
  baseSig := witBaseSig
  encKeyGen := witPKE.keyGen
  distHM := ProbComp.uniform (ZMod 4)
  distHDS := PMF.uniformOfFintype Bool
  realCommit _ _ _ _ := PMF.uniformOfFintype (Fin 4 × Fin 4)
  realFreshGivenCommit _ _ _ _ w :=
    PMF.pure (fun i => decide (i.val < w.1.val), (w.1.val : ZMod 4) + (w.2.val : ZMod 4))
  realClash _ _ _ _ w _ := PMF.pure (fun i => decide (i.val < w.1.val))
  sim _ _ := do
    let w ← ProbComp.uniform (Fin 4 × Fin 4)
    return ⟨fun i => decide (i.val < w.1.val), w.1, w.2, (w.1.val : ZMod 4) + (w.2.val : ZMod 4)⟩
  wsVerifyPub μ π _ := do
    let _ ← OracleComp.query ⟨μ, (0 : Fin 4), (0 : Fin 4), π⟩
    return true
  encodeConfirmMsg μ _ _ := μ
  encodeConfirmMsg_injective_msg := id

/-- `witCoreScheme` has exact commitment min-entropy `α = 4` (`1/16 = 2^(-4)`). -/
theorem witCoreScheme_minEntropy : witCoreScheme.HasCommitmentMinEntropy 4 := by
  refine ⟨fun _ _ _ _ _ _ _ _ w => ?_⟩
  simp only [witCoreScheme, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  norm_num [div_eq_mul_inv]

/-- `witCoreScheme` satisfies exact witness-free simulatability (`HasWitnessFreeSim 0`). -/
theorem witCoreScheme_hasWitnessFreeSim : witCoreScheme.HasWitnessFreeSim 0 := by
  refine ⟨fun pp _ kp₀ _ kp₁ _ b μ => ?_⟩
  dsimp only
  have hEq : witCoreScheme.realFresh b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) μ =
      witCoreScheme.simLaw (kp₀.1, kp₁.1) μ := by
    rw [PublicCoreScheme.realFresh_eq_bind, ← PublicCoreScheme.eval_sim]
    simp only [witCoreScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_map]
  rw [hEq]
  exact CloseTo.refl _

/-! ### Concrete positive-query adversaries (`qW = qC = qHM = 1`, `qW₁ = qW₂ = qHM₁ = qHM₂ = 1`) -/

/-- Non-trivial EUF-CMA-ic adversary (`m = 2`, `s = 0 ≠ v = 1`) making `1` `wSign`, `1` `confirm`,
and `1` `H_M` query against `witCoreScheme`. -/
def witEufAdv :
    EufIcAdversary 2 Unit (FullPK Bool (Fin 2 → Bool))
      (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool))
      (Fin 2) (Fin 4) (Fin 4 → Bool) (Fin 2) (ZMod 4) Unit Bool where
  run _ π := do
    let σOpt ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (Fin 2) (ZMod 4) Unit Bool)
      (Sum.inl (.wSign 0))
    let _ ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (Fin 2) (ZMod 4) Unit Bool)
      (Sum.inl (.confirm 0 (σOpt.getD (fun _ => false))))
    let _ ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (Fin 2) (ZMod 4) Unit Bool)
      (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))
    return (1, σOpt.getD (fun _ => false), 1)

/-- `witEufAdv` satisfies `QueryBounded 1 1 1`. -/
theorem witEufAdv_queryBounded : witEufAdv.QueryBounded 1 1 1 := by
  let S := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
    (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (Fin 2) (ZMod 4) Unit Bool
  refine ⟨fun _ π => ?_, fun _ π => ?_, fun _ π => ?_⟩
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inl (.confirm 0 (σOpt.getD (fun _ => false))))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [eufWSignCost_inl]))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inl (.confirm 0 (σOpt.getD (fun _ => false))))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [eufConfirmCost_inl]))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      ((ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inl (.confirm 0 (σOpt.getD (fun _ => false))))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (m := 1)
        (by simp [eufHMCost_inl, eufHMCost_inr])).mono
        (by simp [eufHMCost_inl]))

/-- Non-trivial withdrawability adversary against `witCoreScheme` making `1` signing query and
`1` `H_M` query in each of Stage 1 and Stage 2 (`QueryBounded 1 1 1 1`). -/
def witWithdrawAdv {Aux : Type} :
    WithdrawAdversary Unit (FullPK Bool (Fin 2 → Bool)) Aux (Fin 2) (Fin 4)
      (Fin 4 → Bool) (ZMod 4) (FullPK Bool (Fin 2 → Bool) × FullPK Bool (Fin 2 → Bool)) where
  stage1 _ π _ := do
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (ZMod 4))
      (Sum.inl 0)
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (ZMod 4))
      (Sum.inr ⟨0, 0, 0, π⟩)
    return (1, π)
  stage2 π σ := do
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (ZMod 4))
      (Sum.inl 0)
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (ZMod 4))
      (Sum.inr ⟨1, 0, 0, π⟩)
    return σ 0

/-- `witWithdrawAdv` satisfies `QueryBounded 1 1 1 1`. -/
theorem witWithdrawAdv_queryBounded {Aux : Type} :
    (witWithdrawAdv (Aux := Aux)).QueryBounded 1 1 1 1 := by
  let S := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) (Fin 4 → Bool) (ZMod 4)
  refine ⟨fun _ π _ => ?_, fun _ π _ => ?_, fun π _ => ?_, fun π _ => ?_⟩
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inr ⟨0, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ⟨0, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inr ⟨1, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ⟨1, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))

/-- Non-trivial SDVS withdrawability adversary making `1` signing query and `1` `H_M` query in
each stage (`QueryBounded 1 1 1 1`). -/
def witSDVSWithdrawAdv {Aux : Type} :
    WithdrawAdversary Unit (FullPK Bool (Fin 2 → Bool)) Aux (Fin 2) (Fin 4)
      (SDVSSig (Fin 2 → Bool) 4) (ZMod 4)
      (FullPK Bool (Fin 2 → Bool) × FullPK Bool (Fin 2 → Bool)) where
  stage1 _ π _ := do
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool))
        (SDVSSig (Fin 2 → Bool) 4) (ZMod 4))
      (Sum.inl 0)
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool))
        (SDVSSig (Fin 2 → Bool) 4) (ZMod 4))
      (Sum.inr ⟨0, 0, 0, π⟩)
    return (1, π)
  stage2 π σ := do
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool))
        (SDVSSig (Fin 2 → Bool) 4) (ZMod 4))
      (Sum.inl 0)
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool))
        (SDVSSig (Fin 2 → Bool) 4) (ZMod 4))
      (Sum.inr ⟨1, 0, 0, π⟩)
    return σ.pad 0

/-- `witSDVSWithdrawAdv` satisfies `QueryBounded 1 1 1 1`. -/
theorem witSDVSWithdrawAdv_queryBounded {Aux : Type} :
    (witSDVSWithdrawAdv (Aux := Aux)).QueryBounded 1 1 1 1 := by
  let S := WithdrawSpec (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool))
    (SDVSSig (Fin 2 → Bool) 4) (ZMod 4)
  refine ⟨fun _ π _ => ?_, fun _ π _ => ?_, fun π _ => ?_, fun π _ => ?_⟩
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inr ⟨0, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ⟨0, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 1) (fun _ => 0))
        (Sum.inr ⟨1, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inl 0)).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) (Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ⟨1, 0, 0, π⟩)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp))

/-- Non-trivial SDVS EUF-CMA-ic adversary (`m = 2`, `s = 0 ≠ v = 1`) making `1` `wSign`,
`1` `confirm`, and `1` `H_M` query (`QueryBounded 1 1 1`). -/
def witSDVSEufAdv :
    EufIcAdversary 2 Unit (FullPK Bool (Fin 2 → Bool))
      (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
      (SDVSSig (Fin 2 → Bool) 4) (Option (SDVSConfirmToken (Fin 2) (Fin 4 → Bool) 2))
      (ZMod 4) Unit Bool where
  run _ π := do
    let σOpt ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (SDVSSig (Fin 2 → Bool) 4)
        (Option (SDVSConfirmToken (Fin 2) (Fin 4 → Bool) 2)) (ZMod 4) Unit Bool)
      (Sum.inl (.wSign 0))
    let _ ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (SDVSSig (Fin 2 → Bool) 4)
        (Option (SDVSConfirmToken (Fin 2) (Fin 4 → Bool) 2)) (ZMod 4) Unit Bool)
      (Sum.inl (.confirm 0
        (σOpt.getD ⟨fun _ => false, fun _ => false, fun _ => false⟩)))
    let _ ← ProbOracleComp.query
      (spec := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
        (FullPK Bool (Fin 2 → Bool)) (SDVSSig (Fin 2 → Bool) 4)
        (Option (SDVSConfirmToken (Fin 2) (Fin 4 → Bool) 2)) (ZMod 4) Unit Bool)
      (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))
    return (1, σOpt.getD ⟨fun _ => false, fun _ => false, fun _ => false⟩, none)

/-- `witSDVSEufAdv` satisfies `QueryBounded 1 1 1`. -/
theorem witSDVSEufAdv_queryBounded : witSDVSEufAdv.QueryBounded 1 1 1 := by
  let S := EufIcSpec 2 (FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) (Fin 2) (Fin 4)
    (FullPK Bool (Fin 2 → Bool)) (SDVSSig (Fin 2 → Bool) 4)
    (Option (SDVSConfirmToken (Fin 2) (Fin 4 → Bool) 2)) (ZMod 4) Unit Bool
  refine ⟨fun _ π => ?_, fun _ π => ?_, fun _ π => ?_⟩
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inl (.confirm 0
          (σOpt.getD ⟨fun _ => false, fun _ => false, fun _ => false⟩)))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufWSignCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [eufWSignCost_inl]))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inl (.confirm 0
          (σOpt.getD ⟨fun _ => false, fun _ => false, fun _ => false⟩)))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufConfirmCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [eufConfirmCost_inl]))
  · exact (((ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inl (.wSign 0))).bind fun σOpt =>
      ((ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inl (.confirm 0
          (σOpt.getD ⟨fun _ => false, fun _ => false, fun _ => false⟩)))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query (spec := S) eufHMCost
        (Sum.inr (Sum.inl ⟨1, 0, 0, π⟩))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (m := 1)
        (by simp [eufHMCost_inl, eufHMCost_inr])).mono
        (by simp [eufHMCost_inl]))

/-! ### Joint-hypothesis non-vacuity theorems for every headline result -/

/-- **Non-vacuity of Lemma 1 (`lem:zk`)**: instantiates `witness_free_sim_closeTo` on the
non-degenerate bijection `ceEquiv : ZMod 2 ≃ ChallengeSet ceParams`. -/
theorem witness_lemma1_witness_free_sim :
    let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
    let simV : PMF (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19) × DilComm ceParams) :=
      PMF.pure (ceCPlus, ceVec 0, ceComm 0)
    let branchS : ChallengeSet ceParams → PMF ((Fin 1 → Fin 1 → ZMod 19) × DilComm ceParams) :=
      fun _ => PMF.pure (ceVec 1, ceComm 1)
    CloseTo (orRealTranscript ceEquiv simV branchS)
      (orSimTranscript ceEquiv branchS simV) 0 := by
  let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
  exact witness_free_sim_closeTo ceEquiv _ _ _ (CloseTo.refl _)

/-- **Non-vacuity of Theorem 2 (`thm:unforge`)**: instantiates `publicCore_eufCmaIc_le` on
`witCoreScheme` (`α = 4`, `ε_zk = 0`) and `witEufAdv` (`m = 2`, `s = 0 ≠ v = 1`,
`qW = qC = qHM = 1`). -/
theorem witness_theorem2_unforge :
    (eufCmaIcAdv witCoreScheme witEufAdv (0 : Fin 2) (1 : Fin 2) : ℝ) ≤
      (baseEufCmaAdv witCoreScheme.setup witCoreScheme.baseSig witCoreScheme.distHDS
        (unforgeReduction witCoreScheme witEufAdv 0 1) : ℝ) +
      ((1 : ℕ) : ℝ) * (0 : ℝ≥0) + ((1 * (1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 4 :=
  publicCore_eufCmaIc_le witCoreScheme witEufAdv 0 1 (by decide)
    witCoreScheme_minEntropy witCoreScheme_hasWitnessFreeSim witEufAdv_queryBounded

/-- **Non-vacuity of Theorem 3 (`thm:withdraw`)**: jointly instantiates `publicCore_withdraw_le`
(lazy ROM) and `publicCore_withdraw_overwrite_le` (fresh-challenge model) on `witCoreScheme`
(`α = 4`, `ε_zk = 0`) and `witWithdrawAdv` (`qW₁ = qW₂ = qHM₁ = qHM₂ = 1`). -/
theorem witness_theorem3_withdraw :
    (withdrawAdv witCoreScheme (fun _ _ => ()) (witWithdrawAdv (Aux := Unit)) : ℝ) ≤
      1 / 2 + ((2 + 1 : ℕ) : ℝ) * (0 : ℝ≥0) +
        (((2 + 1) * (2 + 2 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 4 ∧
    (withdrawOverwriteAdv witCoreScheme (fun _ _ => ()) (witWithdrawAdv (Aux := Unit)) : ℝ) ≤
      1 / 2 + ((2 + 1 : ℕ) : ℝ) * (0 : ℝ≥0) :=
  ⟨publicCore_withdraw_le witCoreScheme (fun _ _ => ()) witWithdrawAdv
      witCoreScheme_minEntropy witCoreScheme_hasWitnessFreeSim witWithdrawAdv_queryBounded,
   publicCore_withdraw_overwrite_le witCoreScheme (fun _ _ => ()) witWithdrawAdv
      witCoreScheme_hasWitnessFreeSim witWithdrawAdv_queryBounded⟩

/-- **Non-vacuity of Section 3.2 (Lemma 2, Remarks `rem:sym`/`rem:rr`, Table 1, Corollary 1)**:
witnesses `dil_perfect_naHVZK`, `dil_wSign_symm`, `dilithiumPublicCore_hasWitnessFreeSim`,
`dilithium_concrete_withdraw_overwrite`, and all three NIST ML-DSA parameter sets (`44/65/87`). -/
theorem witness_dilithium_section32 :
    let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
    let _ : DecidableEq (MLDSA.PublicKey ceParams) := decidableEqMLDSAPublicKey ceParams
    let sk₀ : FullSK (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams) Unit Unit :=
      ⟨⟨cePK₀, ()⟩, ceSK₀, ()⟩
    let sk₁ : FullSK (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams) Unit Unit :=
      ⟨⟨cePK₁, ()⟩, ceSK₁, ()⟩
    let S := dilithiumPublicCore ceParams ceEquiv (PMF.pure ceA) (pure ((), ())) 1
      (fun _ _ _ _ _ _ => PMF.pure ⟨ceCPlus, ceCPlus, ceVec 0, ceVec 0⟩)
    dilWSignRealFresh ceParams ceEquiv false sk₀ (sk₀.pk, sk₁.pk) =
      dilWSignRealFresh ceParams ceEquiv true sk₁ (sk₀.pk, sk₁.pk) ∧
    S.HasWitnessFreeSim 0 ∧
    (withdrawOverwriteAdv S (fun _ _ => ())
      ({ stage1 := fun _ _ _ => pure ((), ()),
         stage2 := fun _ _ => pure false } :
        WithdrawAdversary (DilPP ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit) Unit Unit
          (DilComm ceParams) (DilCoreSig ceParams) (ZMod 2) Unit) : ℝ) ≤ 1 / 2 ∧
    DilithiumValid MLDSA.Params.mldsa44 ∧
    DilithiumValid MLDSA.Params.mldsa65 ∧
    DilithiumValid MLDSA.Params.mldsa87 := by
  let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
  let _ : DecidableEq (MLDSA.PublicKey ceParams) := decidableEqMLDSAPublicKey ceParams
  refine ⟨dil_wSign_symm ceParams ceParams_valid ceEquiv rfl rfl ceSK₀_short ceSK₁_short,
    dilithiumPublicCore_hasWitnessFreeSim ceParams ceParams_valid ceEquiv _ _ 1 _,
    dilithium_concrete_withdraw_overwrite ceParams ceParams_valid ceEquiv _ _ 1 _
      (fun _ _ => ()) _
      ⟨fun _ _ _ => OracleComp.IsCostBounded.pure _ 0,
       fun _ _ _ => OracleComp.IsCostBounded.pure _ 0,
       fun _ _ => OracleComp.IsCostBounded.pure _ 0,
       fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩,
    dilithiumValid_mldsa44, dilithiumValid_mldsa65, dilithiumValid_mldsa87⟩

/-- Helper: any `pkePrAdv` is bounded by `1`. -/
private theorem pkePrAdv_le_one {EK DK M CT St : Type} [Fintype CT] [Nonempty CT]
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) :
    pkePrAdv E D ≤ (1 : ℝ≥0) := by
  rw [pkePrAdv_eq]
  have h1 : (pkePrReal E D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)
  have h2 : (pkePrIdeal E D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)
  have h10 : 0 ≤ (pkePrReal E D true).toReal := ENNReal.toReal_nonneg
  have h20 : 0 ≤ (pkePrIdeal E D true).toReal := ENNReal.toReal_nonneg
  simp only [NNReal.coe_one, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Helper: any `PRG.Generator.advantage` is bounded by `1`. -/
private theorem prg_advantage_le_one {Seed Out : Type} [Fintype Seed] [Nonempty Seed]
    [Fintype Out] [Nonempty Out] (G : PRG.Generator Seed Out) (D : Out → PMF Bool) :
    G.advantage D ≤ (1 : ℝ≥0) := by
  simpa using G.advantage_le_one D

/-- **Non-vacuity of Proposition 1 (Parts 1 & 2a: correctness, single-sig PR, third-party
withdrawability)**: jointly instantiates `sdvs_wsVerify_correct`, `sdvs_confirm_cVerify_correct`,
`sdvs_single_sig_pseudorandom`, and `sdvs_withdraw_third_party` on `(witCoreScheme, witPKE,
witPRG)` with `qW₁ = qW₂ = qHM₁ = qHM₂ = 1`. -/
theorem witness_sdvs_prop1_correctness_and_third_party :
    let encCore := BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))
    let ks : FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) :=
      ⟨⟨false, fun _ => false⟩, false, fun _ => false⟩
    let kv : FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) :=
      ⟨⟨true, fun _ => true⟩, true, fun _ => true⟩
    let ρ : Fin 4 → Bool := fun _ => true
    let D : (Fin 2 → Bool) → (Fin 2 → Bool) → SDVSSig (Fin 2 → Bool) 4 → PMF Bool :=
      fun _ _ σ => PMF.pure (σ.pad 0)
    let wSignOracle : Bool → Bool →
        FullPK Bool (Fin 2 → Bool) × FullPK Bool (Fin 2 → Bool) → Fin 2 →
        ProbOracleComp (fun _ : CoreHashQuery (Fin 2) (Fin 4) (FullPK Bool (Fin 2 → Bool)) =>
          ZMod 4) (Fin 4 → Bool) :=
      fun _ _ _ _ => pure ρ
    ((ProbComp.eval (sdvsEncryptCore witPKE witPRG encCore ks.pk.ek kv.pk.ek ρ)).bind fun σ =>
      ((OracleComp.interpret (memoize fun _ => witCoreScheme.distHMLaw)
        (sdvsWSVerify witCoreScheme witPKE witPRG encCore 0 kv ks.pk σ)).run []).map Prod.fst)
        false ≤ 0 ∧
    ((ProbComp.eval (sdvsEncryptCore witPKE witPRG encCore ks.pk.ek kv.pk.ek ρ)).bind fun σ =>
      sdvsCheckBoth witCoreScheme witPKE witPRG encCore (fun μ _ _ => μ) 0 ks kv σ [] [])
        false ≤ 0 ∧
    |(((ProbComp.eval witPKE.keyGen).bind fun (ek_s, _) =>
        (ProbComp.eval witPKE.keyGen).bind fun (ek_v, _) =>
        (ProbComp.eval (sdvsEncryptCore witPKE witPRG encCore ek_s ek_v ρ)).bind fun σ =>
          D ek_s ek_v σ) true).toReal -
      (((ProbComp.eval witPKE.keyGen).bind fun (ek_s, _) =>
        (ProbComp.eval witPKE.keyGen).bind fun (ek_v, _) =>
        (sdvsUniformSig (Fin 2 → Bool) 4).bind fun σ =>
          D ek_s ek_v σ) true).toReal| ≤
      pkePrAdv witPKE (sdvsSinglePkeLeftRed witPKE witPRG encCore ρ D) +
      pkePrAdv witPKE (sdvsSinglePkeRightRed witPKE witPRG encCore ρ D) +
      witPRG.advantage (sdvsSinglePrgRed witPKE encCore ρ D) ∧
    (sdvsThirdPartyWithdrawAdv (PMF.pure ()) witBaseSig.keyGen witPKE witPRG encCore
      witCoreScheme.distHMLaw wSignOracle (witSDVSWithdrawAdv (Aux := Unit)) : ℝ) ≤
      1 / 2 + ((1 + 1 + 1 : ℕ) : ℝ) * (2 * ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)) := by
  let encCore := BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))
  let ks : FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) :=
    ⟨⟨false, fun _ => false⟩, false, fun _ => false⟩
  let kv : FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) :=
    ⟨⟨true, fun _ => true⟩, true, fun _ => true⟩
  let ρ : Fin 4 → Bool := fun _ => true
  let D : (Fin 2 → Bool) → (Fin 2 → Bool) → SDVSSig (Fin 2 → Bool) 4 → PMF Bool :=
    fun _ _ σ => PMF.pure (σ.pad 0)
  have hDec : PkeDecErrorBounded witPKE 0 := pke_correct_decError_zero witPKE_correct
  have hCore : (((OracleComp.interpret (memoize fun _ => witCoreScheme.distHMLaw)
      (witCoreScheme.wsVerifyPub 0 (ks.pk, kv.pk) ρ)).run []).map Prod.fst) false ≤ (0 : ℝ≥0) := by
    simp [witCoreScheme, OracleComp.interpret_query]
  have hBase : ∀ σ : SDVSSig (Fin 2 → Bool) 4,
      ((ProbOracleComp.runWith (memoize fun _ => witCoreScheme.distHDS)
        (witCoreScheme.baseSig.sign ks.sigSK 0) []).bind fun (σbar, cacheDS') =>
        ((OracleComp.interpret (memoize fun _ => witCoreScheme.distHDS)
          (witCoreScheme.baseSig.verify ks.pk.sigPK 0 σbar)).run cacheDS').map Prod.fst)
        false ≤ (0 : ℝ≥0) := fun _ => by
    simp [witCoreScheme, witBaseSig, ProbOracleComp.runWith_pure, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using sdvs_wsVerify_correct witCoreScheme witPKE witPRG encCore hDec
      (witPKE_key_mem (fun _ => true)) 0 ρ [] hCore
  · simpa using sdvs_confirm_cVerify_correct witCoreScheme witPKE witPRG encCore (fun μ _ _ => μ)
      hDec (witPKE_key_mem (fun _ => false)) (witPKE_key_mem (fun _ => true)) 0 ρ [] [] hCore hBase
  · exact sdvs_single_sig_pseudorandom witPKE witPRG encCore ρ D
  · exact sdvs_withdraw_third_party (PMF.pure ()) witBaseSig.keyGen witPKE witPRG encCore
      witCoreScheme.distHMLaw (fun _ _ _ _ => pure ρ) witSDVSWithdrawAdv
      witSDVSWithdrawAdv_queryBounded
      (fun _ _ => pkePrAdv_le_one _ _) (fun _ _ => pkePrAdv_le_one _ _)
      (fun _ _ => prg_advantage_le_one _ _)

/-- **Non-vacuity of Proposition 1 (Parts 2b & 3: designated-verifier withdrawability and
EUF-CMA-ic unforgeability)**: jointly instantiates `sdvs_withdraw_designated_verifier_repaired`,
`sdvs_withdraw_designated_verifier_fresh`, and `sdvs_eufCmaIc_le` on `(witCoreScheme, witPKE,
witPRG)` with `m = 2`, `s = 0 ≠ v = 1`, `α = 4`, and positive query bounds (`1` per oracle). -/
theorem witness_sdvs_prop1_dv_and_euf :
    let encCore := BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))
    let auxOf : (FullPK Bool (Fin 2 → Bool) × FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) →
        (FullPK Bool (Fin 2 → Bool) × FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool)) →
        FullSK Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) := fun _ kp₁ => kp₁.2
    let S' := sdvsPublicCore witCoreScheme witPKE witPRG encCore (fun μ _ _ => μ) id
    (Game.succProbability
      (sdvsCoreWithdrawGame witCoreScheme witPKE witPRG encCore auxOf witSDVSWithdrawAdv) : ℝ) ≤
      1 / 2 + ((2 + 1 : ℕ) : ℝ) * (0 : ℝ≥0) +
        (((2 + 1) * (2 + 2 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 4 ∧
    (Game.succProbability
      (sdvsCoreWithdrawOverwriteGame witCoreScheme witPKE witPRG encCore auxOf
        witSDVSWithdrawAdv) : ℝ) ≤
      1 / 2 + ((2 + 1 : ℕ) : ℝ) * (0 : ℝ≥0) ∧
    (sdvsEufCmaIcAdv witCoreScheme witPKE witPRG encCore (fun μ _ _ => μ) witSDVSEufAdv 0 1 : ℝ) ≤
      (baseEufCmaAdv witCoreScheme.setup witCoreScheme.baseSig witCoreScheme.distHDS
        (unforgeReduction S'
          (sdvsEufToCore (fun _ => false) 0 witSDVSEufAdv) 0 1) : ℝ) +
      ((1 : ℕ) : ℝ) * (0 : ℝ≥0) + ((1 * (1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 4 :=
  ⟨sdvs_withdraw_designated_verifier_repaired witCoreScheme witPKE witPRG
      (BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))) (fun _ kp₁ => kp₁.2) witSDVSWithdrawAdv
      witCoreScheme_minEntropy witCoreScheme_hasWitnessFreeSim witSDVSWithdrawAdv_queryBounded,
   sdvs_withdraw_designated_verifier_fresh witCoreScheme witPKE witPRG
      (BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))) (fun _ kp₁ => kp₁.2) witSDVSWithdrawAdv
      witCoreScheme_hasWitnessFreeSim witSDVSWithdrawAdv_queryBounded,
   sdvs_eufCmaIc_le witCoreScheme witPKE rfl witPKE_correct witPRG
      (BitEncoding.ofEquiv (Equiv.refl (Fin 4 → Bool))) (fun μ _ _ => μ) id
      (fun _ => false) 0 witSDVSEufAdv 0 1 (by decide)
      witCoreScheme_minEntropy witCoreScheme_hasWitnessFreeSim witSDVSEufAdv_queryBounded⟩

/-- **Non-vacuity of both Proposition 1 Bullet 2 counterexamples**: instantiates
`sdvs_dv_withdraw_zero_collision_counterexample` on concrete `(witPKE, witPRG11, witDilCoreBitEnc)`
(exact `61/120 > 1/2`) alongside `dilithium_lazy_withdraw_counterexample` (`41/80 > 1/2`). -/
theorem witness_counterexamples_concrete :
    let ek₀ : Fin 2 → Bool := fun _ => false
    let ek₁ : Fin 2 → Bool := fun _ => true
    let H : DilComm ceParams × DilComm ceParams → ZMod 2 := fun _ => 0
    (Game.succProbability (ceSDVSWithdrawGame witPKE witPRG11 witDilCoreBitEnc ek₀ ek₁ ek₁ H) : ℝ) =
      61 / 120 ∧
    (1 / 2 : ℝ) <
      (Game.succProbability (ceSDVSWithdrawGame witPKE witPRG11 witDilCoreBitEnc ek₀ ek₁ ek₁ H) :
        ℝ) ∧
    (let _ : DecidableEq (MLDSA.PublicKey ceParams) := decidableEqMLDSAPublicKey ceParams
     let S := cePublicCore (pure ((), ()) : ProbComp (Unit × Unit))
     (withdrawAdv S (fun _ _ => ()) ceLazyAdversary : ℝ) = 41 / 80) := by
  have h1 := sdvs_dv_withdraw_zero_collision_counterexample witPKE witPKE_correct witPRG11
    witDilCoreBitEnc (ek₀ := fun _ => false) (witPKE_key_mem (fun _ => true)) (fun _ => 0)
  have h2 := dilithium_lazy_withdraw_counterexample
  exact ⟨h1.1, h1.2, h2.2.2.1⟩

end Papers.arxiv_2607_05831
