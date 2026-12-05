module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01965.Protocol
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.BinaryBridge
import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
import CslibFrontier.Foundations.Data.Hamming

/-!
# Sponge-Extracted 2-to-1 FRI Soundness Bridge

Bridges the executable sponge-chained FRI commit and query verifiers (`friCommitVerifier`,
`friQueryVerifier`) to `CslibFrontier`'s unconditional unique-decoding binary/smooth FRI soundness
machinery (`weightedCurveGapPerRound_of_unique`,
`weightedLineGapPerRound_iff_weightedCurveGapPerRound`, `card_filter_friPrefixPasses_eq`, and
`sum_agree_friOracleFilterWeight_le`), corresponding to `Soundness/Soundness_FRI_Oracle.thy`,
`Soundness/Soundness_FRI_Commit.thy`, and `Soundness/Soundness_FRI_Query.thy` of
`arXiv:2608.01965` (Section 6).

## Main definitions

* `friExplicitFinalPasses`: single-query FRI acceptance predicate against an explicit constant
  final value `finalVal : F`.
* `BadFRICommitRoundPred`: prefix-local field-oracle bad event for FRI folding round `j`.
* `BadFRIQueryPred`: prefix-local query-batch bad event for FRI query acceptance under a doomed
  final prefix.

## Main results

* `extractTable_eq_of_prefix`: under `¬ FreshHitsKnownLog`, every Merkle root committed in a prefix
  extracts the exact same table in the prefix and in the full log.
* `weightedLineGapPerRound_of_unique`: unconditional binary 2-to-1 per-round weighted line
  proximity-gap theorem in the unique-decoding regime (via `CslibFrontier`).
* `card_badFRICommitRoundPred_le`: unconditional cardinality bound `≤ 2 ^ (d - (j + 1))` on the
  per-round FRI commit bad-challenge set.
* `toOuterMeasure_badFRIQueryPred_le`: unconditional query-batch probability bound for doomed FRI
  instances.
* `fri_extracted_close_or_bad_event`: deterministic FRI soundness dichotomy — every accepting
  collision-free run either yields a layer-0 table within Hamming distance `≤ e` of the initial
  Reed–Solomon code, triggers a prefix-local commit bad event at some round `j < r`, or triggers
  the prefix-local FRI query bad event.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Polynomial Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI Cslib.Probability
open QuerySampler

/-! ### Prefix Merkle table invariance -/

section PrefixTableInvariance

variable {F : Type} {numQueries : ℕ}

/-- `¬ FreshHitsKnownLog` inherits downward to prefixes. -/
theorem not_freshHitsKnownLog_of_extends [Zero F] [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hext : OracleLogExtends l₁ l₂) (hclean : ¬ FreshHitsKnownLog l₂) :
    ¬ FreshHitsKnownLog l₁ := by
  intro hbad
  exact hclean (freshHitsKnownLog_mono hext hbad)

/-- **Prefix Merkle Table Invariance**: under `¬ FreshHitsKnownLog`, any Merkle root already
known in `rest` (or referenced by `ev`) extracts the identical table in `newer ++ ev :: rest` and
in `rest`. -/
theorem extractTable_eq_of_prefix [Zero F] [DecidableEq F]
    {newer rest : OracleLog F numQueries} {ev : OracleEvent F numQueries}
    (hwf : OracleLogWellFormed (newer ++ ev :: rest))
    (hclean : ¬ FreshHitsKnownLog (newer ++ ev :: rest))
    {root : F} (hdep : root ∈ eventInputDigests ev ∨ root ∈ knownDigestsLog rest) (d : ℕ) :
    extractTable (newer ++ ev :: rest) root d = extractTable rest root d := by
  have hext : OracleLogExtends rest (newer ++ ev :: rest) :=
    ⟨newer ++ [ev], by simp [List.append_assoc]⟩
  have hwf_rest : OracleLogWellFormed rest :=
    oracleLogWellFormed_of_append (newer := newer ++ [ev]) (by simpa [List.append_assoc] using hwf)
  have hclean_rest : ¬ FreshHitsKnownLog rest := not_freshHitsKnownLog_of_extends hext hclean
  funext i
  by_cases hex : ∃ v p, AuthenticatedOpening (newer ++ ev :: rest) root d i.val v p
  · rcases hex with ⟨v, p, ho⟩
    have ho_rest : AuthenticatedOpening rest root d i.val v p :=
      authenticatedOpening_of_prefix_not_freshHitsKnown hwf hclean ho hdep
    rw [extractTable_eq_of_authenticatedOpening hwf hclean ho,
      extractTable_eq_of_authenticatedOpening hwf_rest hclean_rest ho_rest]
  · have hno_rest : ¬ ∃ v p, AuthenticatedOpening rest root d i.val v p := by
      rintro ⟨v, p, ho_rest⟩
      exact hex ⟨v, p, authenticatedOpening_mono hwf hext ho_rest⟩
    rw [extractTable_eq_zero_of_not_exists hex, extractTable_eq_zero_of_not_exists hno_rest]

end PrefixTableInvariance

/-! ### Unconditional binary FRI proximity-gap and final-layer counting -/

section BinaryFRIGapAndCounting

variable {F : Type} [Field F]

/-- **Unconditional binary per-round weighted line proximity-gap theorem** in the unique-decoding
regime `2 * e + params.dim 0 ≤ 2 ^ params.d`, obtained directly from
`Cslib.Crypto.Protocols.FRI.weightedCurveGapPerRound_of_unique`. -/
theorem weightedLineGapPerRound_of_unique [DecidableEq F]
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d) :
    WeightedLineGapPerRound params (2 ^ params.d - e - 1)
      (fun i ↦ 2 ^ (params.d - (i.val + 1))) := by
  rw [weightedLineGapPerRound_iff_weightedCurveGapPerRound]
  have huniqS : 2 * e + params.toSmooth.dim 0 ≤ 2 ^ params.toSmooth.d := by
    simpa only [params.toSmooth_dim (Nat.zero_le params.m)] using huniq
  refine (weightedCurveGapPerRound_of_unique params.toSmooth huniqS).mono fun i ↦ ?_
  simp [FRISmoothParams.arity, params.toSmooth_domainSize i.isLt]

private theorem sum_agree_fold2_le_of_commitDoomed [DecidableEq F] (params : FRIParams F)
    {B : ℕ} (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : Fin params.m) (π : OracleTable params.d F)
    (hdoomed : friCommitDoomed params B stmt pref i.val i.isLt.le)
    {v₀ v₁ : Fin (2 ^ (params.d - (i.val + 1))) → F}
    (hv₀ : v₀ ∈ params.rsCode (i.val + 1)) (hv₁ : v₁ ∈ params.rsCode (i.val + 1)) :
    let hid : i.val < params.d := lt_of_lt_of_le i.isLt params.hm
    let f : Fin (2 * 2 ^ (params.d - (i.val + 1))) → F :=
      fun idx ↦ restrictOracle (i := i.val) π (reindexDouble hid idx)
    (∑ j ∈ Finset.univ.filter (fun j ↦
        fold2Even f j = v₀ j ∧
          fold2Odd (params.g ^ (2 ^ i.val)) (params.ω ^ (2 ^ i.val)) f j = v₁ j),
      friNextWeight params stmt pref i.val i.isLt π j) ≤ B := by
  have hid : i.val < params.d := lt_of_lt_of_le i.isLt params.hm
  have hpow_g : (params.g ^ (2 ^ i.val)) ^ 2 = params.g ^ (2 ^ (i.val + 1)) := by
    rw [← pow_mul, mul_comm, ← pow_succ']
  have hpow_ω : (params.ω ^ (2 ^ i.val)) ^ 2 = params.ω ^ (2 ^ (i.val + 1)) := by
    rw [← pow_mul, mul_comm, ← pow_succ']
  have hωi : IsPrimitiveRoot (params.ω ^ (2 ^ i.val)) (2 * 2 ^ (params.d - (i.val + 1))) :=
    params.domainSize_eq_two_mul_succ hid ▸ isPrimitiveRoot_pow_two_pow params.hω hid.le
  have hv₀' : v₀ ∈ reedSolomon
      (cosetPoint ((params.g ^ (2 ^ i.val)) ^ 2) ((params.ω ^ (2 ^ i.val)) ^ 2)
        (2 ^ (params.d - (i.val + 1)))) (params.dim (i.val + 1)) := by
    simpa only [FRIParams.rsCode, FRIParams.eval, cosetEval, hpow_g, hpow_ω] using hv₀
  have hv₁' : v₁ ∈ reedSolomon
      (cosetPoint ((params.g ^ (2 ^ i.val)) ^ 2) ((params.ω ^ (2 ^ i.val)) ^ 2)
        (2 ^ (params.d - (i.val + 1)))) (params.dim (i.val + 1)) := by
    simpa only [FRIParams.rsCode, FRIParams.eval, cosetEval, hpow_g, hpow_ω] using hv₁
  let eqv := reindexDoubleEquiv hid
  let f : Fin (2 * 2 ^ (params.d - (i.val + 1))) → F :=
    fun idx ↦ restrictOracle (i := i.val) π (eqv idx)
  let Wf : Fin (2 * 2 ^ (params.d - (i.val + 1))) → ℕ :=
    fun idx ↦ friOracleFilterWeight params stmt pref i.val i.isLt.le π (eqv idx)
  obtain ⟨c, hc_rs, hc_sum⟩ := exists_mem_reedSolomon_weighted_agree_lift_two
    (pow_ne_zero _ params.hg) params.h2 (Nat.pow_pos (by omega)) hωi f hv₀' hv₁' Wf
  obtain ⟨p, hp, hpeq⟩ := mem_reedSolomon.mp hc_rs
  have hc'_rs : (c ∘ eqv.symm) ∈ params.rsCode i.val := mem_reedSolomon.mpr
    ⟨p, (params.dim_eq_two_mul_succ i.isLt).symm ▸ hp, funext fun y ↦ by
      have hval : (eqv.symm y).val = y.val := rfl
      simpa only [Function.comp_apply, FRIParams.eval, cosetEval, cosetPoint, hval] using
        congrFun hpeq (eqv.symm y)⟩
  have hsum_eq :
      (∑ idx ∈ Finset.univ.filter (fun idx ↦ f idx = c idx), Wf idx) =
        ∑ y ∈ Finset.univ.filter (fun y ↦ restrictOracle (i := i.val) π y = (c ∘ eqv.symm) y),
          friOracleFilterWeight params stmt pref i.val i.isLt.le π y := by
    simp only [Finset.sum_filter, f, Wf, Function.comp_apply]
    exact (Finset.sum_congr rfl fun idx _ ↦ by
      simp only [Equiv.symm_apply_apply]).trans (Equiv.sum_comp eqv _)
  refine hc_sum.trans (hsum_eq.trans_le ?_)
  exact (sum_agree_friOracleFilterWeight_le params stmt pref i.val i.isLt.le π (c ∘ eqv.symm)).trans
    (hdoomed _ hc'_rs)

/-- **Unconditional per-round FRI commit escape cardinality bound**: from any doomed round-`i`
prefix, at most `2 ^ (d - (i + 1))` folding scalars `β : F` escape `friCommitDoomed`. -/
theorem card_friCommitEscape_le [DecidableEq F]
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : Fin params.m) (hlen : pref.length = i.val) (π : OracleTable params.d F)
    (hdoomed : friCommitDoomed params (2 ^ params.d - e - 1) stmt pref i.val i.isLt.le)
    (Z : Finset F)
    (hZ : ∀ β ∈ Z,
      let c0 : Fin params.q → Fin (2 ^ params.d) := fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩
      ¬ friCommitDoomed params (2 ^ params.d - e - 1) stmt
          (pref ++ [(π, (⟨β, c0⟩ : FRIChal F params.d params.q))]) (i.val + 1) i.isLt) :
    Z.card ≤ 2 ^ (params.d - (i.val + 1)) := by
  rcases i with ⟨k, hk⟩
  subst hlen
  have hid : pref.length < params.d := lt_of_lt_of_le hk params.hm
  let f : Fin (2 * 2 ^ (params.d - (pref.length + 1))) → F :=
    fun idx ↦ restrictOracle (i := pref.length) π (reindexDouble hid idx)
  let u₀ := fold2Even f
  let u₁ := fold2Odd (params.g ^ (2 ^ pref.length)) (params.ω ^ (2 ^ pref.length)) f
  let W := friNextWeight params stmt pref pref.length hk π
  have hgap := weightedLineGapPerRound_of_unique params huniq ⟨pref.length, hk⟩ W
    (friNextWeight_le params stmt pref pref.length hk π)
    (sum_friNextWeight_le params stmt pref pref.length hk π) u₀ u₁
    (fun v₀ hv₀ v₁ hv₁ ↦
      sum_agree_fold2_le_of_commitDoomed params stmt pref ⟨pref.length, hk⟩ π hdoomed hv₀ hv₁)
  refine hgap Z fun β hβ ↦ ?_
  have hnot := hZ β hβ
  dsimp only at hnot
  unfold friCommitDoomed at hnot
  push Not at hnot
  rcases hnot with ⟨v, hv_rs, hlt⟩
  refine ⟨v, hv_rs, ?_⟩
  let cβ : FRIChal F params.d params.q := ⟨β, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩
  have htw : friTargetWord params stmt (pref ++ [(π, cβ)]) (pref.length + 1) hk = u₀ + β • u₁ :=
    (friTargetWord_append_step params stmt pref hk π cβ).trans (fold2_eq_line _ _ _ _)
  have hpw : friPreWeight params stmt (pref ++ [(π, cβ)]) (pref.length + 1) hk = W :=
    friPreWeight_append_step params stmt pref hk π cβ
  change 2 ^ params.d - e - 1 <
      ∑ j ∈ Finset.univ.filter (fun j ↦
        friTargetWord params stmt (pref ++ [(π, cβ)]) (pref.length + 1) hk j = v j),
      friPreWeight params stmt (pref ++ [(π, cβ)]) (pref.length + 1) hk j at hlt
  rwa [htw, hpw] at hlt

/-- Initial doomed invariant: any input word `stmt` at Hamming distance `> e` from
`params.initialCode` satisfies `friCommitDoomed` at round `0`. -/
theorem friCommitDoomed_zero_of_not_mem_proximityLang [DecidableEq F]
    (params : FRIParams F) {e : ℕ} {stmt : OracleTable params.d F}
    (hfar : stmt ∉ params.proximityLang e) :
    friCommitDoomed params (2 ^ params.d - e - 1) stmt [] 0 (Nat.zero_le _) := by
  intro c hc
  have he_lt : e < hammingDist stmt c := Nat.lt_of_not_ge fun h ↦ hfar ⟨c, hc, h⟩
  have hpart := Fintype.card_fin (2 ^ params.d) ▸ card_filter_eq_add_hammingDist stmt c
  simp only [friTargetWord, friPreWeight, restrictOracle, Nat.sub_zero, Fin.eta, Finset.sum_const,
    smul_eq_mul, mul_one]
  change (Finset.univ.filter fun j ↦ stmt j = c j).card ≤ 2 ^ params.d - e - 1
  omega

/-- Single-query FRI acceptance predicate against an explicit constant final value `finalVal : F`,
matching `friQueryVerifier` (`Soundness_FRI_Query`). -/
@[expose] def friExplicitFinalPasses (params : FRIParams F) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (πFinal : OracleTable params.d F) (finalVal : F) (s : Fin (2 ^ params.d)) : Prop :=
  let c0 : FRIChal F params.d params.q := ⟨0, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩
  friPrefixPasses params stmt (pref ++ [(πFinal, c0)]) params.m s ∧
    πFinal (friFinalIdx params s) = finalVal

instance instDecidableFriExplicitFinalPasses [DecidableEq F] (params : FRIParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (πFinal : OracleTable params.d F) (finalVal : F) (s : Fin (2 ^ params.d)) :
    Decidable (friExplicitFinalPasses params stmt pref πFinal finalVal s) := by
  unfold friExplicitFinalPasses
  infer_instance

/-- Any constant vector on the final domain lies in `params.rsCode params.m` when `kFinal = 1`. -/
theorem const_mem_rsCode_last (params : FRIParams F) (hk1 : params.kFinal = 1) (c : F) :
    (fun _ : Fin (2 ^ (params.d - params.m)) ↦ c) ∈ params.rsCode params.m := by
  rw [FRIParams.rsCode, FRIParams.dim, hk1, Nat.sub_self, pow_zero, mul_one, mem_reedSolomon]
  refine ⟨Polynomial.C c, ?_, by funext _; simp⟩
  exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)

/-- **Explicit-final-value query acceptance counting bound**: when `params.kFinal = 1`, `pref` has
length `params.m`, and `friCommitDoomed params B stmt pref params.m` holds, at most `B` starting
indices `s : Fin (2 ^ d)` pass `friExplicitFinalPasses` for any final oracle `πFinal` and explicit
final value `finalVal`. -/
theorem card_filter_friExplicitFinalPasses_le_of_commitDoomed [DecidableEq F]
    (params : FRIParams F) (hk1 : params.kFinal = 1) {B : ℕ}
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (πFinal : OracleTable params.d F) (finalVal : F)
    (hdoomed : friCommitDoomed params B stmt pref params.m le_rfl) :
    (Finset.univ.filter fun s : Fin (2 ^ params.d) ↦
      friExplicitFinalPasses params stmt pref πFinal finalVal s).card ≤ B := by
  let c0 : FRIChal F params.d params.q := ⟨0, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩
  let pref' := pref ++ [(πFinal, c0)]
  have hπm : prefOracle pref' params.m = πFinal := hlen ▸ prefOracle_append_self pref πFinal c0
  have hfw (j : Fin (2 ^ (params.d - params.m))) :
      friOracleFilterWeight params stmt pref' params.m le_rfl (prefOracle pref' params.m) j =
        friOracleFilterWeight params stmt pref params.m le_rfl πFinal j := by
    simp only [friOracleFilterWeight, pref', hπm,
      friTargetWord_append params stmt pref [(πFinal, c0)] le_rfl hlen.symm.le,
      friPreWeight_append params stmt pref [(πFinal, c0)] le_rfl hlen.symm.le]
  let constCW : Fin (2 ^ (params.d - params.m)) → F := fun _ ↦ finalVal
  have hcw_rs : constCW ∈ params.rsCode params.m := const_mem_rsCode_last params hk1 finalVal
  rw [Finset.card_eq_sum_card_fiberwise (f := friFinalFin params) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le
    (((Finset.sum_filter _ _).symm.trans_le
      (sum_agree_friOracleFilterWeight_le params stmt pref params.m le_rfl πFinal constCW)).trans
      (hdoomed constCW hcw_rs))
  change (Finset.filter (fun s ↦ friFinalFin params s = j)
      (Finset.univ.filter fun s ↦ friExplicitFinalPasses params stmt pref πFinal finalVal s)).card =
    if restrictOracle (i := params.m) πFinal j = constCW j then
      friOracleFilterWeight params stmt pref params.m le_rfl πFinal j
    else 0
  have hidx {s : Fin (2 ^ params.d)} (hfin : friFinalFin params s = j) :
      friFinalIdx params s =
        ⟨j.val, j.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩ :=
    Fin.ext (congrArg (Fin.val (n := 2 ^ (params.d - params.m))) hfin)
  split_ifs with hok
  · rw [← hfw j, ← card_filter_friPrefixPasses_eq params stmt pref' params.m le_rfl j]
    refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, friExplicitFinalPasses]
    refine ⟨fun ⟨⟨hp, _⟩, hfin⟩ ↦ ⟨congrArg Fin.val hfin, hp⟩, fun ⟨hmod, hp⟩ ↦ ?_⟩
    have hfin : friFinalFin params s = j := Fin.ext hmod
    refine ⟨⟨hp, ?_⟩, hfin⟩
    rw [hidx hfin]
    exact hok
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s hs rfl
    obtain ⟨-, heq⟩ := (Finset.mem_filter.mp hs).2
    exact hok (by rwa [hidx rfl] at heq)

end BinaryFRIGapAndCounting

/-! ### Sponge-decoded FRI transcripts and prefix-local bad events -/

section SpongeDecodedFRI

variable {F : Type} [Field F] {numQueries : ℕ}

/-- Decode the `i`-th FRI layer root from the chronological message list `rev = msgs.reverse`. -/
@[expose] def decodedFRIRoot (rev : List F) (root0Pos baseLen i : ℕ) : F :=
  if i = 0 then rev.getD root0Pos 0 else rev.getD (baseLen + 2 * (i - 1) + 1) 0

/-- Decode the `i`-th FRI folding challenge from `rev = msgs.reverse`. -/
@[expose] def decodedFRIChal (rev : List F) (baseLen i : ℕ) : F :=
  rev.getD (baseLen + 2 * i) 0

/-- Extract and pad the `i`-th FRI layer oracle table from `(log, rev)`. -/
noncomputable def decodedFRITable [DecidableEq F] (log : OracleLog F numQueries)
    (d root0Pos baseLen : ℕ) (rev : List F) (i : ℕ) : OracleTable d F :=
  padOracle (d := d) (i := i) (extractTable log (decodedFRIRoot rev root0Pos baseLen i) (d - i))

/-- Construct the length-`k` binary FRI transcript prefix decoded from `(log, rev)`. -/
noncomputable def decodedFRIPrefix [DecidableEq F] (log : OracleLog F numQueries)
    (params : FRIParams F) (root0Pos baseLen : ℕ) (rev : List F) (k : ℕ) :
    List (OracleTable params.d F × FRIChal F params.d params.q) :=
  List.ofFn fun i : Fin k ↦
    (decodedFRITable log params.d root0Pos baseLen rev i.val,
      ⟨decodedFRIChal rev baseLen i.val, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩)

theorem length_decodedFRIPrefix [DecidableEq F] (log : OracleLog F numQueries)
    (params : FRIParams F) (root0Pos baseLen : ℕ) (rev : List F) (k : ℕ) :
    (decodedFRIPrefix log params root0Pos baseLen rev k).length = k :=
  List.length_ofFn

theorem decodedFRIPrefix_succ [DecidableEq F] (log : OracleLog F numQueries)
    (params : FRIParams F) (root0Pos baseLen : ℕ) (rev : List F) (k : ℕ) :
    decodedFRIPrefix log params root0Pos baseLen rev (k + 1) =
      decodedFRIPrefix log params root0Pos baseLen rev k ++
        [(decodedFRITable log params.d root0Pos baseLen rev k,
          ⟨decodedFRIChal rev baseLen k, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩)] := by
  rw [decodedFRIPrefix, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Prefix-local field-oracle bad event for FRI folding round `j : Fin params.m`: the fresh
challenge `β` at counter `baseCtr + j` escapes `friCommitDoomed` from a doomed length-`j`
sponge-decoded prefix. -/
def BadFRICommitRoundPred [DecidableEq F] (params : FRIParams F)
    (e root0Pos baseLen baseCtr : ℕ) (j : Fin params.m)
    (rest : OracleLog F numQueries) (k : HashKey F) (β : F) : Prop :=
  OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
    match k with
    | .challenge ctr st =>
        ctr = baseCtr + j.val ∧
        ∃ msgs : List F, msgs.length = baseLen + 2 * j.val ∧ AbsorbChain rest msgs st ∧
          let rev := msgs.reverse
          let stmt := extractTable rest (rev.getD root0Pos 0) params.d
          let pref := decodedFRIPrefix rest params root0Pos baseLen rev j.val
          let π := decodedFRITable rest params.d root0Pos baseLen rev j.val
          let cβ : FRIChal F params.d params.q := ⟨β, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩
          friCommitDoomed params (2 ^ params.d - e - 1) stmt pref j.val j.isLt.le ∧
          ¬ friCommitDoomed params (2 ^ params.d - e - 1) stmt (pref ++ [(π, cβ)]) (j.val + 1)
              j.isLt
    | _ => False

/-- **Unconditional cardinality bound on `BadFRICommitRoundPred`**: for EVERY prefix log `rest`
and key `k`, at most `2 ^ (d - (j + 1))` field elements satisfy `BadFRICommitRoundPred`. -/
theorem card_badFRICommitRoundPred_le [Fintype F] [DecidableEq F]
    (params : FRIParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (root0Pos baseLen baseCtr : ℕ) (j : Fin params.m)
    (rest : OracleLog F numQueries) (k : HashKey F)
    [DecidablePred (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest k)] :
    (Finset.univ.filter (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest k)).card ≤
      2 ^ (params.d - (j.val + 1)) := by
  classical
  by_cases hclean : OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest
  · cases k with
    | leaf x =>
        have hempty : Finset.univ.filter
            (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest (.leaf x)) = ∅ := by
          ext β; simp [BadFRICommitRoundPred]
        rw [hempty]; simp
    | node x y =>
        have hempty : Finset.univ.filter
            (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest (.node x y)) = ∅ := by
          ext β; simp [BadFRICommitRoundPred]
        rw [hempty]; simp
    | absorb x y =>
        have hempty : Finset.univ.filter
            (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest (.absorb x y)) = ∅ := by
          ext β; simp [BadFRICommitRoundPred]
        rw [hempty]; simp
    | challenge ctr st =>
        by_cases hex : ∃ msgs : List F,
            msgs.length = baseLen + 2 * j.val ∧ AbsorbChain rest msgs st ∧
              friCommitDoomed params (2 ^ params.d - e - 1)
                (extractTable rest (msgs.reverse.getD root0Pos 0) params.d)
                (decodedFRIPrefix rest params root0Pos baseLen msgs.reverse j.val) j.val j.isLt.le
        · rcases hex with ⟨msgs₀, hlen₀, hch₀, hdoom₀⟩
          let rev₀ := msgs₀.reverse
          let stmt₀ := extractTable rest (rev₀.getD root0Pos 0) params.d
          let pref₀ := decodedFRIPrefix rest params root0Pos baseLen rev₀ j.val
          let π₀ := decodedFRITable rest params.d root0Pos baseLen rev₀ j.val
          refine card_friCommitEscape_le params huniq stmt₀ pref₀ j
            (length_decodedFRIPrefix rest params root0Pos baseLen rev₀ j.val) π₀ hdoom₀ _
            fun β hβ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadFRICommitRoundPred] at hβ
          rcases hβ with ⟨-, -, -, msgs, -, hch, -, hnot⟩
          have hmeq : msgs = msgs₀ := absorbChain_unique hclean.1 hclean.2 hch hch₀
          subst hmeq
          exact hnot
        · have hempty : Finset.univ.filter
              (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest
                (.challenge ctr st)) = ∅ := by
            ext β
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, BadFRICommitRoundPred]
            rintro ⟨-, -, -, msgs, hlen, hch, hdoom, -⟩
            exact hex ⟨msgs, hlen, hch, hdoom⟩
          rw [hempty]; simp
  · have hempty : Finset.univ.filter
        (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest k) = ∅ := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        BadFRICommitRoundPred]
      rintro ⟨hwf, hcl, -⟩
      exact hclean ⟨hwf, hcl⟩
    rw [hempty]; simp

/-- Any `BadFRICommitRoundPred` match forces the key to be `.challenge (baseCtr + j.val) st`. -/
theorem badFRICommitRoundPred_key_eq [DecidableEq F]
    (params : FRIParams F) (e root0Pos baseLen baseCtr : ℕ) (j : Fin params.m)
    {rest : OracleLog F numQueries} {k : HashKey F} {β : F}
    (hp : BadFRICommitRoundPred params e root0Pos baseLen baseCtr j rest k β) :
    ∃ st, k = .challenge (baseCtr + j.val) st := by
  cases k with
  | leaf _ | node _ _ | absorb _ _ => exact hp.2.2.elim
  | challenge ctr st => exact ⟨st, by rw [hp.2.2.1]⟩

/-- Prefix-local query-batch bad event for FRI: the sponge state `st` decodes to a doomed length-`r`
FRI prefix, yet all `numQueries` projected starting queries pass `friExplicitFinalPasses`. -/
def BadFRIQueryPred [Fintype F] [DecidableEq F] (params : FRIParams F) (sampler : QuerySampler F)
    (e root0Pos baseLen totalMsgsLen : ℕ)
    (rest : OracleLog F numQueries) (st : F) (rawQs : Fin numQueries → F) : Prop :=
  OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
    ∃ msgs : List F, msgs.length = totalMsgsLen ∧ AbsorbChain rest msgs st ∧
      let rev := msgs.reverse
      let stmt := extractTable rest (rev.getD root0Pos 0) params.d
      let pref := decodedFRIPrefix rest params root0Pos baseLen rev params.m
      let πFinal := decodedFRITable rest params.d root0Pos baseLen rev params.m
      let finalVal := rev.getD (baseLen + 2 * params.m) 0
      friCommitDoomed params (2 ^ params.d - e - 1) stmt pref params.m le_rfl ∧
      ∀ a : Fin numQueries,
        friExplicitFinalPasses params stmt pref πFinal finalVal
          (sampler.projectQuery (Nat.pow_pos (by omega)) (rawQs a))

/-- **Unconditional probability bound on `BadFRIQueryPred`**: for EVERY prefix log `rest` and
sponge state `st`, a uniformly sampled query batch hits `BadFRIQueryPred` with probability at most
`(rawPreimageUpper |F| (2 ^ d) (2 ^ d - e - 1) / |F|) ^ numQueries`. -/
theorem toOuterMeasure_badFRIQueryPred_le [Fintype F] [DecidableEq F]
    (params : FRIParams F) (hk1 : params.kFinal = 1) (sampler : QuerySampler F)
    (e root0Pos baseLen totalMsgsLen : ℕ)
    (rest : OracleLog F numQueries) (st : F) :
    (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
        {rawQs | BadFRIQueryPred params sampler e root0Pos baseLen totalMsgsLen rest st rawQs} ≤
      ((rawPreimageUpper (Fintype.card F) (2 ^ params.d) (2 ^ params.d - e - 1) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) ^ numQueries := by
  classical
  by_cases hcond : OracleLogWellFormed rest ∧ ¬ FreshHitsKnownLog rest ∧
      ∃ msgs : List F, msgs.length = totalMsgsLen ∧ AbsorbChain rest msgs st ∧
        friCommitDoomed params (2 ^ params.d - e - 1)
          (extractTable rest (msgs.reverse.getD root0Pos 0) params.d)
          (decodedFRIPrefix rest params root0Pos baseLen msgs.reverse params.m) params.m le_rfl
  · rcases hcond with ⟨hwf, hcl, msgs₀, hlen₀, hch₀, hdoom₀⟩
    let rev₀ := msgs₀.reverse
    let stmt₀ := extractTable rest (rev₀.getD root0Pos 0) params.d
    let pref₀ := decodedFRIPrefix rest params root0Pos baseLen rev₀ params.m
    let πFinal₀ := decodedFRITable rest params.d root0Pos baseLen rev₀ params.m
    let finalVal₀ := rev₀.getD (baseLen + 2 * params.m) 0
    let S : Finset (Fin (2 ^ params.d)) :=
      Finset.univ.filter fun s ↦ friExplicitFinalPasses params stmt₀ pref₀ πFinal₀ finalVal₀ s
    have hScard : S.card ≤ 2 ^ params.d - e - 1 :=
      (card_filter_friExplicitFinalPasses_le_of_commitDoomed params hk1 stmt₀ pref₀
        (length_decodedFRIPrefix rest params root0Pos baseLen rev₀ params.m) πFinal₀ finalVal₀
        hdoom₀)
    have hsub : {rawQs : Fin numQueries → F |
          BadFRIQueryPred params sampler e root0Pos baseLen totalMsgsLen rest st rawQs} ⊆
        {rawQs : Fin numQueries → F |
          ∀ a : Fin numQueries, sampler.projectQuery (Nat.pow_pos (by omega)) (rawQs a) ∈ S} := by
      intro rawQs hraw
      rcases hraw with ⟨-, -, msgs, -, hch, -, hpass⟩
      have hmeq : msgs = msgs₀ := absorbChain_unique hwf hcl hch hch₀
      subst hmeq
      intro a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass a⟩
    exact ((PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure.mono hsub).trans <|
      (sampler.toOuterMeasure_batch_projectQuery_le (Nat.pow_pos (by omega)) S).trans <| by
        gcongr
        exact Nat.mul_le_mul_right _ hScard
  · have hempty : {rawQs : Fin numQueries → F |
        BadFRIQueryPred params sampler e root0Pos baseLen totalMsgsLen rest st rawQs} = ∅ := by
      ext rawQs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hwf, hcl, msgs, hlen, hch, hdoom, -⟩
      exact hcond ⟨hwf, hcl, msgs, hlen, hch, hdoom⟩
    rw [hempty]
    simp

end SpongeDecodedFRI

/-! ### Support extraction from `friCommitVerifier` and `friQueryVerifier` -/

section VerifierFRIExtraction

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Support extraction for `read`: preserves transcript, sponge state, challenge counter, and
oracle log. -/
theorem read_support {s s' : ChannelState F numQueries} {x : F}
    (hmem : some (x, s') ∈ (read s).support) :
    s'.transcript = s.transcript ∧ s'.fsState = s.fsState ∧
      s'.challengeCounter = s.challengeCounter ∧ s'.oracleLog = s.oracleLog := by
  by_cases hlt : s.readPos < s.transcript.length
  · rw [read_apply_of_lt hlt] at hmem
    simp only [PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [read_apply_of_not_lt hlt] at hmem
    simp at hmem

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Support extraction for `readList`: preserves transcript, sponge state, challenge counter, and
oracle log. -/
theorem readList_support :
    ∀ {n : ℕ} {s s' : ChannelState F numQueries} {xs : List F},
      some (xs, s') ∈ (readList n s).support →
      s'.transcript = s.transcript ∧ s'.fsState = s.fsState ∧
        s'.challengeCounter = s.challengeCounter ∧ s'.oracleLog = s.oracleLog
  | 0, s, s', xs, hmem => by
      simp only [readList, ProbStateM.repeatM, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, s, s', xs, hmem => by
      rw [readList, ProbStateM.repeatM, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨x, s₁, h1, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨ys, s₂, h2, hret⟩
      simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨-, rfl⟩
      have hs1 := read_support h1
      have hs2 := readList_support h2
      exact ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
        hs2.2.2.2.trans hs1.2.2.2⟩

/-- One `hashOracle` call increases `oracleLog.length` by at most `1`. -/
theorem hashOracle_log_len_le {k : HashKey F} {s s' : ChannelState F numQueries} {v : F}
    (hmem : some (v, s') ∈ (hashOracle k s).support) :
    s'.oracleLog.length ≤ s.oracleLog.length + 1 := by
  rw [mem_support_hashOracle_iff] at hmem
  rcases hmem with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rw [heq.2]; omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rw [heq.2]; simp

/-- Chronological sponge messages absorbed during `friCommitLoopVerifier` up to round `k ≤ r`,
stored head-first matching `AbsorbChain`. -/
@[expose] def friCommitMsgs (initMsgs : List F) {r : ℕ} (hdr : FRIVerifierHeader F r) :
    (k : ℕ) → k ≤ r → List F
  | 0, _ => initMsgs
  | k + 1, hk =>
      hdr.roots ⟨k + 1, Nat.succ_lt_succ hk⟩ :: hdr.challenges ⟨k, hk⟩ ::
        friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem friCommitMsgs_zero (initMsgs : List F) {r : ℕ} (hdr : FRIVerifierHeader F r) (hk : 0 ≤ r) :
    friCommitMsgs initMsgs hdr 0 hk = initMsgs := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem friCommitMsgs_succ (initMsgs : List F) {r k : ℕ} (hdr : FRIVerifierHeader F r)
    (hk : k + 1 ≤ r) :
    friCommitMsgs initMsgs hdr (k + 1) hk =
      hdr.roots ⟨k + 1, Nat.succ_lt_succ hk⟩ :: hdr.challenges ⟨k, hk⟩ ::
        friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk) := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem length_friCommitMsgs (initMsgs : List F) {r : ℕ} (hdr : FRIVerifierHeader F r) :
    ∀ (k : ℕ) (hk : k ≤ r),
      (friCommitMsgs initMsgs hdr k hk).length = initMsgs.length + 2 * k
  | 0, _ => by simp [friCommitMsgs]
  | k + 1, hk => by
      simp only [friCommitMsgs, List.length_cons,
        length_friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)]
      omega

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem getD_reverse_append_left [Zero F] {xs ys : List F} {idx : ℕ}
    (h : idx < xs.length) :
    (xs ++ ys).getD idx 0 = xs.getD idx 0 := by
  simp [List.getD, List.getElem?_append_left h]

omit [Fintype F] [DecidableEq F] in
theorem reverse_friCommitMsgs_prefix (initMsgs : List F) {r : ℕ} (hdr : FRIVerifierHeader F r) :
    ∀ (k : ℕ) (hk : k ≤ r),
      ∃ tail : List F,
        (friCommitMsgs initMsgs hdr k hk).reverse = initMsgs.reverse ++ tail ∧
        ∀ (i : ℕ) (hi : i < k),
          (friCommitMsgs initMsgs hdr k hk).reverse.getD (initMsgs.length + 2 * i) 0 =
            hdr.challenges ⟨i, lt_of_lt_of_le hi hk⟩ ∧
          (friCommitMsgs initMsgs hdr k hk).reverse.getD (initMsgs.length + 2 * i + 1) 0 =
            hdr.roots ⟨i + 1, Nat.succ_lt_succ (lt_of_lt_of_le hi hk)⟩
  | 0, _ => ⟨[], by simp [friCommitMsgs], fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | k + 1, hk => by
      obtain ⟨tail, hrev, hidx⟩ :=
        reverse_friCommitMsgs_prefix initMsgs hdr k (Nat.le_of_succ_le hk)
      have hrev' : (friCommitMsgs initMsgs hdr (k + 1) hk).reverse =
          (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse ++
            [hdr.challenges ⟨k, hk⟩, hdr.roots ⟨k + 1, Nat.succ_lt_succ hk⟩] := by
        simp [friCommitMsgs, List.append_assoc]
      have hlenk : (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse.length =
          initMsgs.length + 2 * k := by
        rw [List.length_reverse, length_friCommitMsgs]
      refine ⟨tail ++ [hdr.challenges ⟨k, hk⟩, hdr.roots ⟨k + 1, Nat.succ_lt_succ hk⟩],
        by rw [hrev', hrev, List.append_assoc], fun i hi ↦ ?_⟩
      by_cases hik : i < k
      · have h1 : initMsgs.length + 2 * i <
            (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse.length := by omega
        have h2 : initMsgs.length + 2 * i + 1 <
            (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse.length := by omega
        rw [hrev', getD_reverse_append_left h1, getD_reverse_append_left h2]
        exact hidx i hik
      · have heq : i = k := by omega
        subst i
        rw [hrev']
        refine ⟨?_, ?_⟩
        · have hge : (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse.length ≤
              initMsgs.length + 2 * k := by omega
          rw [List.getD, List.getElem?_append_right hge, hlenk]
          simp
        · have hge : (friCommitMsgs initMsgs hdr k (Nat.le_of_succ_le hk)).reverse.length ≤
              initMsgs.length + 2 * k + 1 := by omega
          rw [List.getD, List.getElem?_append_right hge, hlenk]
          have hsub : initMsgs.length + 2 * k + 1 - (initMsgs.length + 2 * k) = 1 := by omega
          simp [hsub]

/-- Support extraction for `absorb` (used across verifier soundness reductions). -/
theorem absorb_support_extract (msg : F) {s s' : ChannelState F numQueries}
    (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some ((), s') ∈ (absorb msg s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      fieldLookup s'.oracleLog (.absorb s.fsState msg) = some s'.fsState ∧
      s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
      s'.challengeCounter = s.challengeCounter ∧
      s'.oracleLog.length ≤ s.oracleLog.length + 1 := by
  rw [absorb_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨st, s₁, hget, hmem⟩
  simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
  rcases hget with ⟨hst, hs₁⟩
  subst hst; subst hs₁
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨st', s₂, hh, hmod⟩
  simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
  rcases hmod with ⟨-, hs'⟩
  subst hs'
  obtain ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, _, hcc₂, -, -⟩ := hashOracle_preserves_wf hwf hh
  exact ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hcc₂, by simpa using hashOracle_log_len_le hh⟩

/-- Support extraction for `challenge` (used across verifier soundness reductions). -/
theorem challenge_support_extract {s s' : ChannelState F numQueries} {c : F}
    (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some (c, s') ∈ (challenge s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      fieldLookup s'.oracleLog (.challenge s.challengeCounter s.fsState) = some c ∧
      s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter + 1 ∧
      s'.oracleLog.length ≤ s.oracleLog.length + 1 := by
  rw [challenge_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨st, s₁, hget, hmem⟩
  simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
  rcases hget with ⟨hst, hs₁⟩
  subst hst; subst hs₁
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨c', s₂, hh, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₃, hmod, hret⟩
  simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at hmod
  rcases hmod with ⟨-, hs₃⟩
  subst hs₃
  simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨hc, hs'⟩
  subst hc; subst hs'
  obtain ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hfs₂, hcc₂, -, -⟩ := hashOracle_preserves_wf hwf hh
  exact ⟨hwf₂, hext₂, hlu₂, htr₂, hrp₂, hfs₂, by simp [hcc₂],
    by simpa using hashOracle_log_len_le hh⟩

/-- Support extraction for `readAndCheckOpening`: succeeds only if an `AuthenticatedOpening` holds
in the post-state log, preserving well-formedness and using at most `d + 1` field queries. -/
theorem readAndCheckOpening_support (root : F) (d idx : ℕ) (s s' : ChannelState F numQueries)
    (v : F) (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some (v, s') ∈ (readAndCheckOpening root d idx s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      s'.oracleLog.length ≤ s.oracleLog.length + (d + 1) ∧
      ∃ path : List F, AuthenticatedOpening s'.oracleLog root d idx v path := by
  rw [readAndCheckOpening_eq, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨val, s₁, hread, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨path, s₂, hreadL, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₃, hcheck, hret⟩
  simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨hv, hs'⟩
  subst hv; subst hs'
  have h1 := read_support hread
  have h2 := readList_support hreadL
  have hwf₂ : OracleLogWellFormed s₂.oracleLog := by rw [h2.2.2.2, h1.2.2.2]; exact hwf
  obtain ⟨hwf₃, hext₃, -, -, hauth, -, -, hfs₃, hcc₃, -, -⟩ := merkleCheck_support hwf₂ hcheck
  have hlen₃ := merkleCheck_log_len_le hcheck
  refine ⟨hwf₃, ?_, ?_, ?_, ?_, path, hauth⟩
  · rw [h2.2.2.2, h1.2.2.2] at hext₃; exact hext₃
  · rw [hfs₃, h2.2.1, h1.2.1]
  · rw [hcc₃, h2.2.2.1, h1.2.2.1]
  · rw [h2.2.2.2, h1.2.2.2] at hlen₃; exact hlen₃

/-- Support extraction for `friCommitLoopVerifier`: extracts sponge absorption chains, challenge
lookups, well-formedness, and the `3 * k` field-query budget. -/
theorem friCommitLoopVerifier_support (root0 : F) :
    ∀ (k : ℕ) (s s' : ChannelState F numQueries) (hdr : FRIVerifierHeader F k),
      OracleLogWellFormed s.oracleLog →
      some (hdr, s') ∈ (friCommitLoopVerifier root0 k s).support →
      OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
        hdr.roots ⟨0, Nat.zero_lt_succ k⟩ = root0 ∧
        s'.challengeCounter = s.challengeCounter + k ∧
        s'.oracleLog.length ≤ s.oracleLog.length + 3 * k ∧
        ∀ initMsgs : List F, AbsorbChain s.oracleLog initMsgs s.fsState →
          AbsorbChain s'.oracleLog (friCommitMsgs initMsgs hdr k le_rfl) s'.fsState ∧
          ∀ j : Fin k, ∃ stPre : F,
            AbsorbChain s'.oracleLog (friCommitMsgs initMsgs hdr j.val j.isLt.le) stPre ∧
            fieldLookup s'.oracleLog (.challenge (s.challengeCounter + j.val) stPre) =
              some (hdr.challenges j)
  | 0, s, s', hdr, hwf, hmem => by
      simp only [friCommitLoopVerifier_zero, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨hwf, oracleLogExtends_refl _, rfl, by omega, by omega,
        fun _ hch ↦ ⟨hch, fun j ↦ Fin.elim0 j⟩⟩
  | k + 1, s, s', hdr, hwf, hmem => by
      rw [friCommitLoopVerifier_succ, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨prev, s₁, hprev, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨β, s₂, hchβ, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₃, hab₁, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨nextRoot, s₄, hread, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₅, hab₂, hret⟩
      simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨hhdr, hs'⟩
      subst hhdr; subst hs'
      obtain ⟨hwf₁, hext₁, hroot0, hcc₁, hlen₁, hchains₁⟩ :=
        friCommitLoopVerifier_support root0 k s s₁ prev hwf hprev
      obtain ⟨hwf₂, hext₂, hlu_β, -, -, hfs₂, hcc₂, hlen₂⟩ :=
        challenge_support_extract hwf₁ hchβ
      obtain ⟨hwf₃, hext₃, hlu_ab₁, -, -, hcc₃, hlen₃⟩ :=
        absorb_support_extract β hwf₂ hab₁
      have hread_s := read_support hread
      have hwf₄ : OracleLogWellFormed s₄.oracleLog := hread_s.2.2.2 ▸ hwf₃
      obtain ⟨hwf₅, hext₅, hlu_ab₂, -, -, hcc₅, hlen₅⟩ :=
        absorb_support_extract nextRoot hwf₄ hab₂
      have hext₁₅ : OracleLogExtends s₁.oracleLog s'.oracleLog :=
        oracleLogExtends_trans hext₂ (oracleLogExtends_trans hext₃
          (hread_s.2.2.2 ▸ hext₅))
      have hext₂₅ : OracleLogExtends s₂.oracleLog s'.oracleLog :=
        oracleLogExtends_trans hext₃ (hread_s.2.2.2 ▸ hext₅)
      have hext₃₅ : OracleLogExtends s₃.oracleLog s'.oracleLog :=
        hread_s.2.2.2 ▸ hext₅
      have hlen_tot : s'.oracleLog.length ≤ s.oracleLog.length + 3 * (k + 1) := by
        have h4len : s₄.oracleLog.length = s₃.oracleLog.length := congrArg List.length hread_s.2.2.2
        omega
      refine ⟨hwf₅, oracleLogExtends_trans hext₁ hext₁₅, ?_, ?_, hlen_tot, fun initMsgs hinit ↦ ?_⟩
      · have h0 : snocFin prev.roots nextRoot ⟨0, Nat.zero_lt_succ (k + 1)⟩ =
            prev.roots ⟨0, Nat.zero_lt_succ k⟩ :=
          Fin.lastCases_castSucc (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))
        dsimp only
        rw [h0]
        exact hroot0
      · rw [hcc₅, hread_s.2.2.1, hcc₃, hcc₂, hcc₁]
        omega
      · obtain ⟨hch_k, hch_prev⟩ := hchains₁ initMsgs hinit
        have hmsgs_eq : ∀ (m : ℕ) (hm : m ≤ k),
            friCommitMsgs initMsgs
              { roots := snocFin prev.roots nextRoot, challenges := snocFin prev.challenges β }
              m (Nat.le_succ_of_le hm) = friCommitMsgs initMsgs prev m hm := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ih =>
              simp only [friCommitMsgs, ih (Nat.le_of_succ_le hm)]
              have hr1 : snocFin prev.roots nextRoot
                  ⟨m' + 1, Nat.succ_lt_succ (Nat.le_succ_of_le hm)⟩ =
                  prev.roots ⟨m' + 1, Nat.succ_lt_succ hm⟩ :=
                Fin.lastCases_castSucc (⟨m' + 1, Nat.succ_lt_succ hm⟩ : Fin (k + 1))
              have hc1 : snocFin prev.challenges β ⟨m', Nat.le_succ_of_le hm⟩ =
                  prev.challenges ⟨m', hm⟩ :=
                Fin.lastCases_castSucc (⟨m', hm⟩ : Fin k)
              rw [hr1, hc1]
        have hch_k₅ : AbsorbChain s'.oracleLog (friCommitMsgs initMsgs prev k le_rfl) s₁.fsState :=
          absorbChain_mono hwf₅ hext₁₅ hch_k
        have hlu_ab₁' : fieldLookup s'.oracleLog (.absorb s₁.fsState β) = some s₃.fsState :=
          hfs₂ ▸ fieldLookup_mono hwf₅ hext₃₅ hlu_ab₁
        have hlu_ab₂' : fieldLookup s'.oracleLog (.absorb s₃.fsState nextRoot) = some s'.fsState :=
          hread_s.2.1 ▸ hlu_ab₂
        have hch_succ : AbsorbChain s'.oracleLog
            (friCommitMsgs initMsgs
              { roots := snocFin prev.roots nextRoot, challenges := snocFin prev.challenges β }
              (k + 1) le_rfl) s'.fsState := by
          simp only [friCommitMsgs, hmsgs_eq k le_rfl]
          have hrLast : snocFin prev.roots nextRoot ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = nextRoot :=
            Fin.lastCases_last
          have hcLast : snocFin prev.challenges β ⟨k, Nat.lt_succ_self k⟩ = β :=
            Fin.lastCases_last
          rw [hrLast, hcLast]
          exact .cons (.cons hch_k₅ hlu_ab₁') hlu_ab₂'
        refine ⟨hch_succ, fun j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · refine ⟨s₁.fsState, ?_, ?_⟩
          · simpa only [Fin.val_last, hmsgs_eq k le_rfl] using hch_k₅
          · have hcLast : snocFin prev.challenges β (Fin.last k) = β := Fin.lastCases_last
            dsimp only
            rw [hcLast, Fin.val_last, ← hcc₁]
            exact fieldLookup_mono hwf₅ hext₂₅ hlu_β
        · obtain ⟨stP, hstP, hluP⟩ := hch_prev j'
          refine ⟨stP, ?_, ?_⟩
          · simpa only [Fin.val_castSucc, hmsgs_eq j'.val j'.isLt.le] using
              absorbChain_mono hwf₅ hext₁₅ hstP
          · have hcCast : snocFin prev.challenges β j'.castSucc = prev.challenges j' :=
              Fin.lastCases_castSucc j'
            dsimp only
            rw [hcCast, Fin.val_castSucc]
            exact fieldLookup_mono hwf₅ hext₁₅ hluP

/-- Support extraction for `friCommitVerifier`: extracts sponge chains, challenge lookups, final
value absorption, and the `3 * r + 1` field-query budget. -/
theorem friCommitVerifier_support (root0 : F) (r : ℕ) (s s' : ChannelState F numQueries)
    (hdr : FRIVerifierHeader F r) (finalVal : F) (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some ((hdr, finalVal), s') ∈ (friCommitVerifier root0 r s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      hdr.roots ⟨0, Nat.zero_lt_succ r⟩ = root0 ∧
      s'.challengeCounter = s.challengeCounter + r ∧
      s'.oracleLog.length ≤ s.oracleLog.length + (3 * r + 1) ∧
      ∀ initMsgs : List F, AbsorbChain s.oracleLog initMsgs s.fsState →
        AbsorbChain s'.oracleLog (finalVal :: friCommitMsgs initMsgs hdr r le_rfl) s'.fsState ∧
        ∀ j : Fin r, ∃ stPre : F,
          AbsorbChain s'.oracleLog (friCommitMsgs initMsgs hdr j.val j.isLt.le) stPre ∧
          fieldLookup s'.oracleLog (.challenge (s.challengeCounter + j.val) stPre) =
            some (hdr.challenges j) := by
  rw [friCommitVerifier_eq, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨hdr', s₁, hloop, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨fv, s₂, hread, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₃, hab, hret⟩
  simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
  rcases hret with ⟨⟨hhdr, hfv⟩, hs'⟩
  subst hhdr; subst hfv; subst hs'
  obtain ⟨hwf₁, hext₁, hroot0, hcc₁, hlen₁, hch₁⟩ :=
    friCommitLoopVerifier_support root0 r s s₁ hdr hwf hloop
  have hread_s := read_support hread
  have hwf₂ : OracleLogWellFormed s₂.oracleLog := hread_s.2.2.2 ▸ hwf₁
  obtain ⟨hwf₃, hext₃, hlu_ab, -, -, hcc₃, hlen₃⟩ := absorb_support_extract finalVal hwf₂ hab
  have hext₁₃ : OracleLogExtends s₁.oracleLog s'.oracleLog := hread_s.2.2.2 ▸ hext₃
  have hlen_tot : s'.oracleLog.length ≤ s.oracleLog.length + (3 * r + 1) := by
    have h2len : s₂.oracleLog.length = s₁.oracleLog.length := congrArg List.length hread_s.2.2.2
    omega
  refine ⟨hwf₃, oracleLogExtends_trans hext₁ hext₁₃, hroot0, ?_, hlen_tot, fun initMsgs hinit ↦ ?_⟩
  · rw [hcc₃, hread_s.2.2.1, hcc₁]
  · obtain ⟨hch_r, hch_j⟩ := hch₁ initMsgs hinit
    refine ⟨.cons (absorbChain_mono hwf₃ hext₁₃ hch_r) (hread_s.2.1 ▸ hlu_ab), fun j ↦ ?_⟩
    obtain ⟨stPre, hstPre, hluPre⟩ := hch_j j
    exact ⟨stPre, absorbChain_mono hwf₃ hext₁₃ hstPre, fieldLookup_mono hwf₃ hext₁₃ hluPre⟩

/-- Extracted round-by-round authenticated openings and local fold equations for a single FRI
query position `q`. -/
@[expose] def FRIQueryEvidence (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (log : OracleLog F numQueries) (hdr : FRIVerifierHeader F r) (finalVal : F)
    (q : Fin (2 ^ d)) : Prop :=
  (∀ j : Fin r,
    let halfSize := 2 ^ (d - (j.val + 1))
    let halfIdx := q.val % halfSize
    have hjd : j.val < d := lt_of_lt_of_le j.isLt hr
    have hPowEq : 2 * halfSize = 2 ^ (d - j.val) := by
      change 2 * 2 ^ (d - (j.val + 1)) = 2 ^ (d - j.val)
      rw [← pow_succ', show d - (j.val + 1) + 1 = d - j.val by omega]
    have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ (Nat.pow_pos (by omega))
    ∃ vPos vNeg vNext pPos pNeg pNext,
      AuthenticatedOpening log (hdr.roots j.castSucc) (d - j.val) halfIdx vPos pPos ∧
      AuthenticatedOpening log (hdr.roots j.castSucc) (d - j.val) (halfIdx + halfSize) vNeg pNeg ∧
      AuthenticatedOpening log (hdr.roots j.succ) (d - (j.val + 1)) halfIdx vNext pNext ∧
      vNext = fold2Fiber vPos vNeg (cosetEval shift h d j.val ⟨halfIdx, by omega⟩)
        (hdr.challenges j)) ∧
  ∃ pF, AuthenticatedOpening log (hdr.roots (Fin.last r)) (d - r) (q.val % 2 ^ (d - r)) finalVal pF

omit [Fintype F] in
theorem friQueryEvidence_mono {shift h : F} {d r : ℕ} {hr : r ≤ d}
    {l₁ l₂ : OracleLog F numQueries} (hwf₂ : OracleLogWellFormed l₂)
    (hext : OracleLogExtends l₁ l₂) {hdr : FRIVerifierHeader F r} {finalVal : F} {q : Fin (2 ^ d)}
    (hev : FRIQueryEvidence shift h hr l₁ hdr finalVal q) :
    FRIQueryEvidence shift h hr l₂ hdr finalVal q := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hev.1 j with ⟨vPos, vNeg, vNext, pPos, pNeg, pNext, h1, h2, h3, hfold⟩
    exact ⟨vPos, vNeg, vNext, pPos, pNeg, pNext,
      authenticatedOpening_mono hwf₂ hext h1,
      authenticatedOpening_mono hwf₂ hext h2,
      authenticatedOpening_mono hwf₂ hext h3, hfold⟩
  · rcases hev.2 with ⟨pF, hF⟩
    exact ⟨pF, authenticatedOpening_mono hwf₂ hext hF⟩

/-- Support extraction for `friQueryLoopVerifier`: extracts per-round authenticated FRI fold
openings and the exact `friQueryLoopFieldQueries d k` field-oracle budget. -/
theorem friQueryLoopVerifier_support (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (q : Fin (2 ^ d)) :
    ∀ (k : ℕ) (hk : k ≤ r) (s s' : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog →
      some ((), s') ∈ (friQueryLoopVerifier shift h hr hdr q k hk s).support →
      OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
        s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
        s'.oracleLog.length ≤ s.oracleLog.length + friQueryLoopFieldQueries d k ∧
        ∀ j : Fin r, j.val < k →
          let halfSize := 2 ^ (d - (j.val + 1))
          let halfIdx := q.val % halfSize
          have hjd : j.val < d := lt_of_lt_of_le j.isLt hr
          have hPowEq : 2 * halfSize = 2 ^ (d - j.val) := by
            change 2 * 2 ^ (d - (j.val + 1)) = 2 ^ (d - j.val)
            rw [← pow_succ', show d - (j.val + 1) + 1 = d - j.val by omega]
          have hHalfLt : halfIdx < halfSize := Nat.mod_lt _ (Nat.pow_pos (by omega))
          ∃ vPos vNeg vNext pPos pNeg pNext,
            AuthenticatedOpening s'.oracleLog (hdr.roots j.castSucc) (d - j.val) halfIdx vPos pPos ∧
            AuthenticatedOpening s'.oracleLog (hdr.roots j.castSucc) (d - j.val)
              (halfIdx + halfSize) vNeg pNeg ∧
            AuthenticatedOpening s'.oracleLog (hdr.roots j.succ) (d - (j.val + 1))
              halfIdx vNext pNext ∧
            vNext = fold2Fiber vPos vNeg (cosetEval shift h d j.val ⟨halfIdx, by omega⟩)
              (hdr.challenges j)
  | 0, _, s, s', hwf, hmem => by
      simp only [friQueryLoopVerifier_zero, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, rfl⟩
      exact ⟨hwf, oracleLogExtends_refl _, rfl, rfl, by simp [friQueryLoopFieldQueries_zero],
        fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | k + 1, hk, s, s', hwf, hmem => by
      rw [friQueryLoopVerifier_succ, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₁, hprev, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨vPos, s₂, ho1, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨vNeg, s₃, ho2, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨vNext, s₄, ho3, hass⟩
      rw [ProbStateM.mem_support_assert_iff] at hass
      rcases hass with ⟨hfold, heq⟩ | ⟨_, hne⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨-, rfl⟩
        obtain ⟨hwf₁, hext₁, hfs₁, hcc₁, hlen₁, hev₁⟩ :=
          friQueryLoopVerifier_support shift h hr hdr q k (Nat.le_of_succ_le hk) s s₁ hwf hprev
        obtain ⟨hwf₂, hext₂, hfs₂, hcc₂, hlen₂, pPos, hauth1⟩ :=
          readAndCheckOpening_support _ _ _ s₁ s₂ vPos hwf₁ ho1
        obtain ⟨hwf₃, hext₃, hfs₃, hcc₃, hlen₃, pNeg, hauth2⟩ :=
          readAndCheckOpening_support _ _ _ s₂ s₃ vNeg hwf₂ ho2
        obtain ⟨hwf₄, hext₄, hfs₄, hcc₄, hlen₄, pNext, hauth3⟩ :=
          readAndCheckOpening_support _ _ _ s₃ s' vNext hwf₃ ho3
        have hext₁₄ : OracleLogExtends s₁.oracleLog s'.oracleLog :=
          oracleLogExtends_trans hext₂ (oracleLogExtends_trans hext₃ hext₄)
        refine ⟨hwf₄, oracleLogExtends_trans hext₁ hext₁₄, by rw [hfs₄, hfs₃, hfs₂, hfs₁],
          by rw [hcc₄, hcc₃, hcc₂, hcc₁], by simp only [friQueryLoopFieldQueries_succ]; omega,
          fun j hj ↦ ?_⟩
        by_cases hjk : j.val < k
        · rcases hev₁ j hjk with ⟨a, b, c, pa, pb, pc, ha, hb, hc, hf⟩
          exact ⟨a, b, c, pa, pb, pc,
            authenticatedOpening_mono hwf₄ hext₁₄ ha,
            authenticatedOpening_mono hwf₄ hext₁₄ hb,
            authenticatedOpening_mono hwf₄ hext₁₄ hc, hf⟩
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          subst hjeq
          exact ⟨vPos, vNeg, vNext, pPos, pNeg, pNext,
            authenticatedOpening_mono hwf₄ (oracleLogExtends_trans hext₃ hext₄) hauth1,
            authenticatedOpening_mono hwf₄ hext₄ hauth2,
            hauth3, hfold⟩
      · cases hne

/-- Support extraction for `friQueryVerifier`: extracts `FRIQueryEvidence` and the exact
`friQueryFieldQueries d r` field-oracle budget. -/
theorem friQueryVerifier_support (shift h : F) {d r : ℕ} (hr : r ≤ d)
    (hdr : FRIVerifierHeader F r) (finalVal : F) (q : Fin (2 ^ d))
    (s s' : ChannelState F numQueries) (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some ((), s') ∈ (friQueryVerifier shift h hr hdr finalVal q s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      s'.oracleLog.length ≤ s.oracleLog.length + friQueryFieldQueries d r ∧
      FRIQueryEvidence shift h hr s'.oracleLog hdr finalVal q := by
  rw [friQueryVerifier_eq, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨_, s₁, hloop, hmem⟩
  rw [ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨vFinal, s₂, hoF, hass⟩
  rw [ProbStateM.mem_support_assert_iff] at hass
  rcases hass with ⟨hvEq, heq⟩ | ⟨_, hne⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨-, rfl⟩
    obtain ⟨hwf₁, hext₁, hfs₁, hcc₁, hlen₁, hev₁⟩ :=
      friQueryLoopVerifier_support shift h hr hdr q r le_rfl s s₁ hwf hloop
    obtain ⟨hwf₂, hext₂, hfs₂, hcc₂, hlen₂, pF, hauthF⟩ :=
      readAndCheckOpening_support _ _ _ s₁ s' vFinal hwf₁ hoF
    refine ⟨hwf₂, oracleLogExtends_trans hext₁ hext₂, by rw [hfs₂, hfs₁], by rw [hcc₂, hcc₁],
      by simp only [friQueryFieldQueries_eq]; omega, fun j ↦ ?_, pF, hvEq ▸ hauthF⟩
    rcases hev₁ j j.isLt with ⟨a, b, c, pa, pb, pc, ha, hb, hc, hf⟩
    exact ⟨a, b, c, pa, pb, pc,
      authenticatedOpening_mono hwf₂ hext₂ ha,
      authenticatedOpening_mono hwf₂ hext₂ hb,
      authenticatedOpening_mono hwf₂ hext₂ hc, hf⟩
  · cases hne

end VerifierFRIExtraction

/-! ### Deterministic FRI soundness dichotomy -/

section DeterministicFRIDichotomy

variable {F : Type} [Field F] {numQueries : ℕ}

private theorem friCommitDoomed_induction_or_escape [DecidableEq F]
    (params : FRIParams F) (B : ℕ) (log : OracleLog F numQueries)
    (root0Pos baseLen : ℕ) (rev : List F) :
    ∀ (k : ℕ) (hk : k ≤ params.m),
      friCommitDoomed params B (extractTable log (rev.getD root0Pos 0) params.d)
        (decodedFRIPrefix log params root0Pos baseLen rev 0) 0 (Nat.zero_le _) →
      friCommitDoomed params B (extractTable log (rev.getD root0Pos 0) params.d)
        (decodedFRIPrefix log params root0Pos baseLen rev k) k hk ∨
      ∃ j : Fin params.m, j.val < k ∧
        friCommitDoomed params B (extractTable log (rev.getD root0Pos 0) params.d)
          (decodedFRIPrefix log params root0Pos baseLen rev j.val) j.val j.isLt.le ∧
        ¬ friCommitDoomed params B (extractTable log (rev.getD root0Pos 0) params.d)
            (decodedFRIPrefix log params root0Pos baseLen rev j.val ++
              [(decodedFRITable log params.d root0Pos baseLen rev j.val,
                ⟨decodedFRIChal rev baseLen j.val, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩)])
            (j.val + 1) j.isLt
  | 0, _, h0 => Or.inl h0
  | k + 1, hk, h0 => by
      rcases friCommitDoomed_induction_or_escape params B log root0Pos baseLen rev k
          (Nat.le_of_succ_le hk) h0 with hdk | ⟨j, hjk, hd, hnd⟩
      · by_cases hdk1 : friCommitDoomed params B (extractTable log (rev.getD root0Pos 0) params.d)
            (decodedFRIPrefix log params root0Pos baseLen rev (k + 1)) (k + 1) hk
        · exact Or.inl hdk1
        · rw [decodedFRIPrefix_succ] at hdk1
          exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hdk, hdk1⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hd, hnd⟩

private theorem decodedFRIRoot_mem_of_lt {msgs : List F} {root0Pos baseLen i : ℕ}
    (h0 : root0Pos < msgs.length) (hi : i = 0 ∨ baseLen + 2 * (i - 1) + 1 < msgs.length) :
    decodedFRIRoot msgs.reverse root0Pos baseLen i ∈ msgs := by
  have hlen : msgs.reverse.length = msgs.length := List.length_reverse
  rcases hi with rfl | hlt
  · simp only [decodedFRIRoot, ↓reduceIte, List.getD]
    have hlt' : root0Pos < msgs.reverse.length := hlen ▸ h0
    rw [List.getElem?_eq_getElem hlt']
    exact List.mem_reverse.mp (List.getElem_mem hlt')
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [decodedFRIRoot, ↓reduceIte, List.getD]
      have hlt' : root0Pos < msgs.reverse.length := hlen ▸ h0
      rw [List.getElem?_eq_getElem hlt']
      exact List.mem_reverse.mp (List.getElem_mem hlt')
    · simp only [decodedFRIRoot, hi0, ↓reduceIte, List.getD]
      have hlt' : baseLen + 2 * (i - 1) + 1 < msgs.reverse.length := hlen ▸ hlt
      rw [List.getElem?_eq_getElem hlt']
      exact List.mem_reverse.mp (List.getElem_mem hlt')

/-- **Deterministic FRI Soundness Dichotomy** (`Soundness_FRI_Oracle`, `Soundness_FRI_Commit`,
`Soundness_FRI_Query`): given a well-formed, collision-free final oracle log containing an
accepting FRI commit sponge chain and accepting `FRIQueryEvidence` at all `numQueries` projected
queries, either:
1. the extracted layer-0 table lies within Hamming distance `≤ e` of `params.initialCode`, OR
2. some folding round `j < params.m` triggered `PrefixTargetHitField (BadFRICommitRoundPred ...)`,
   OR
3. the query-batch oracle call triggered `PrefixTargetHitQuery (BadFRIQueryPred ...)`. -/
theorem fri_extracted_close_or_bad_event [Fintype F] [DecidableEq F]
    (params : FRIParams F) (sampler : QuerySampler F)
    (e root0Pos baseLen baseCtr totalMsgsLen : ℕ)
    (hroot0Lt : root0Pos < baseLen)
    (hbaseLe : baseLen + 2 * params.m < totalMsgsLen)
    {finalLog : OracleLog F numQueries}
    (hwf : OracleLogWellFormed finalLog) (hclean : ¬ FreshHitsKnownLog finalLog)
    (hdr : FRIVerifierHeader F params.m) (finalVal : F)
    (msgsQ : List F) (stQ : F) (rawQs : Fin numQueries → F)
    (hmsgsQLen : msgsQ.length = totalMsgsLen)
    (hchainQ : AbsorbChain finalLog msgsQ stQ)
    (hluQ : queryLookup finalLog stQ = some rawQs)
    (hrevRoot0 : msgsQ.reverse.getD root0Pos 0 = hdr.roots ⟨0, Nat.zero_lt_succ params.m⟩)
    (hrevFinal : msgsQ.reverse.getD (baseLen + 2 * params.m) 0 = finalVal)
    (hrevRound : ∀ j : Fin params.m,
      msgsQ.reverse.getD (baseLen + 2 * j.val) 0 = hdr.challenges j ∧
      msgsQ.reverse.getD (baseLen + 2 * j.val + 1) 0 = hdr.roots j.succ)
    (hroundChains : ∀ j : Fin params.m, ∃ msgsJ stPre,
      msgsJ.length = baseLen + 2 * j.val ∧
      msgsJ.reverse = msgsQ.reverse.take (baseLen + 2 * j.val) ∧
      AbsorbChain finalLog msgsJ stPre ∧
      fieldLookup finalLog (.challenge (baseCtr + j.val) stPre) = some (hdr.challenges j))
    (hev : ∀ a : Fin numQueries,
      FRIQueryEvidence params.g params.ω params.hm finalLog hdr finalVal
        (sampler.projectQuery (Nat.pow_pos (by omega)) (rawQs a))) :
    extractTable finalLog (hdr.roots ⟨0, Nat.zero_lt_succ params.m⟩) params.d ∈
        params.proximityLang e ∨
      (∃ j : Fin params.m,
        PrefixTargetHitField (BadFRICommitRoundPred params e root0Pos baseLen baseCtr j)
          finalLog) ∨
      PrefixTargetHitQuery (BadFRIQueryPred params sampler e root0Pos baseLen totalMsgsLen)
        finalLog := by
  by_cases hclose :
      extractTable finalLog (hdr.roots ⟨0, Nat.zero_lt_succ params.m⟩) params.d ∈
        params.proximityLang e
  · exact Or.inl hclose
  · right
    let revQ := msgsQ.reverse
    have hstmtEq : extractTable finalLog (revQ.getD root0Pos 0) params.d =
        extractTable finalLog (hdr.roots ⟨0, Nat.zero_lt_succ params.m⟩) params.d := by
      dsimp only [revQ]
      rw [hrevRoot0]
    have hdoom0 : friCommitDoomed params (2 ^ params.d - e - 1)
        (extractTable finalLog (revQ.getD root0Pos 0) params.d)
        (decodedFRIPrefix finalLog params root0Pos baseLen revQ 0) 0 (Nat.zero_le _) := by
      rw [hstmtEq]
      simpa [decodedFRIPrefix] using friCommitDoomed_zero_of_not_mem_proximityLang params hclose
    rcases friCommitDoomed_induction_or_escape params (2 ^ params.d - e - 1) finalLog
        root0Pos baseLen revQ params.m le_rfl hdoom0 with hdoomM | ⟨j, -, hdoomJ, hnotDoomJ1⟩
    · -- Case B: doomed all the way to round `m`, so the query-batch event hits `BadFRIQueryPred`
      right
      have hmemQ : OracleEvent.queryBatch stQ rawQs ∈ finalLog := mem_of_queryLookup_eq_some hluQ
      obtain ⟨newer, rest, hsplit⟩ := List.append_of_mem hmemQ
      refine ⟨newer, stQ, rawQs, rest, hsplit, ?_⟩
      have hwf_split : OracleLogWellFormed (newer ++ OracleEvent.queryBatch stQ rawQs :: rest) :=
        hsplit ▸ hwf
      have hclean_split :
          ¬ FreshHitsKnownLog (newer ++ OracleEvent.queryBatch stQ rawQs :: rest) :=
        hsplit ▸ hclean
      have hwf_rest : OracleLogWellFormed rest :=
        oracleLogWellFormed_of_append (newer := newer ++ [OracleEvent.queryBatch stQ rawQs])
          (by simpa [List.append_assoc] using hwf_split)
      have hclean_rest : ¬ FreshHitsKnownLog rest :=
        not_freshHitsKnownLog_of_extends ⟨newer ++ [OracleEvent.queryBatch stQ rawQs],
          by simp [List.append_assoc]⟩ hclean_split
      obtain ⟨hchainQ_rest, hknownQ⟩ := absorbChain_of_prefix hwf_split hclean_split
        (hsplit ▸ hchainQ) (Or.inl (Finset.mem_singleton_self stQ))
      have htbl_eq : ∀ i ≤ params.m,
          extractTable finalLog (decodedFRIRoot revQ root0Pos baseLen i) (params.d - i) =
            extractTable rest (decodedFRIRoot revQ root0Pos baseLen i) (params.d - i) := by
        intro i hi
        have hmem_m : decodedFRIRoot revQ root0Pos baseLen i ∈ msgsQ :=
          decodedFRIRoot_mem_of_lt (by rw [hmsgsQLen]; omega)
            (if hi0 : i = 0 then Or.inl hi0 else Or.inr (by rw [hmsgsQLen]; omega))
        rw [hsplit]
        exact extractTable_eq_of_prefix hwf_split hclean_split (Or.inr (hknownQ _ hmem_m)) _
      have hstmt_rest : extractTable rest (revQ.getD root0Pos 0) params.d =
          extractTable finalLog (revQ.getD root0Pos 0) params.d := by
        simpa [decodedFRIRoot] using (htbl_eq 0 (Nat.zero_le _)).symm
      have hpref_rest : decodedFRIPrefix rest params root0Pos baseLen revQ params.m =
          decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m := by
        simp only [decodedFRIPrefix]
        congr 1
        funext i
        simp only [decodedFRITable, htbl_eq i.val i.isLt.le]
      have hπFinal_rest : decodedFRITable rest params.d root0Pos baseLen revQ params.m =
          decodedFRITable finalLog params.d root0Pos baseLen revQ params.m := by
        simp only [decodedFRITable, htbl_eq params.m le_rfl]
      refine ⟨hwf_rest, hclean_rest, msgsQ, hmsgsQLen, hchainQ_rest, ?_, ?_⟩
      · simpa only [revQ, hstmt_rest, hpref_rest] using hdoomM
      · intro a
        let q : Fin (2 ^ params.d) :=
          sampler.projectQuery (Nat.pow_pos (a := 2) (by omega)) (rawQs a)
        let c0 : FRIChal F params.d params.q := ⟨0, fun _ ↦ ⟨0, Nat.pow_pos (by omega)⟩⟩
        have hroot_eq : ∀ i : Fin (params.m + 1),
            decodedFRIRoot revQ root0Pos baseLen i.val = hdr.roots i := by
          intro i
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, Nat.zero_lt_succ params.m⟩ := Fin.ext hi0
            subst this
            simp only [decodedFRIRoot, ↓reduceIte]
            exact hrevRoot0
          · have hprev : i.val - 1 < params.m := by omega
            have hsucc : (⟨i.val - 1, hprev⟩ : Fin params.m).succ = i :=
              Fin.ext (by simp; omega)
            simpa [decodedFRIRoot, hi0, revQ, hsucc] using (hrevRound ⟨i.val - 1, hprev⟩).2
        have hroot_last : decodedFRIRoot revQ root0Pos baseLen params.m =
            hdr.roots (Fin.last params.m) := by
          simpa only [Fin.val_last] using hroot_eq (Fin.last params.m)
        have hprefOracle_eq : ∀ i : Fin (params.m + 1),
            prefOracle (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
              [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)]) i.val =
              padOracle (d := params.d) (i := i.val)
                (extractTable finalLog (hdr.roots i) (params.d - i.val)) := by
          intro i
          by_cases him : i.val < params.m
          · rw [prefOracle_append_left _ _ (by rw [length_decodedFRIPrefix]; exact him)]
            simp [decodedFRIPrefix, prefOracle, him, decodedFRITable, hroot_eq i]
          · have hiEq : i = Fin.last params.m := Fin.ext (by simp [Fin.val_last]; omega)
            subst hiEq
            have hlenP : (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m).length =
                params.m := length_decodedFRIPrefix _ _ _ _ _ _
            simpa only [Fin.val_last, hlenP, decodedFRITable, hroot_last] using
              prefOracle_append_self
                (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m)
                (decodedFRITable finalLog params.d root0Pos baseLen revQ params.m) c0
        have hchal_eq : ∀ k : Fin params.m,
            prefFoldScalar (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
              [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)]) k.val =
              hdr.challenges k := by
          intro k
          rw [prefFoldScalar_append_left _ _ (by rw [length_decodedFRIPrefix]; exact k.isLt)]
          simpa [decodedFRIPrefix, prefFoldScalar, k.isLt, decodedFRIChal, revQ] using
            (hrevRound k).1
        change friExplicitFinalPasses params
            (extractTable rest (revQ.getD root0Pos 0) params.d)
            (decodedFRIPrefix rest params root0Pos baseLen revQ params.m)
            (decodedFRITable rest params.d root0Pos baseLen revQ params.m)
            (revQ.getD (baseLen + 2 * params.m) 0) q
        rw [hstmt_rest, hpref_rest, hπFinal_rest, hrevFinal]
        refine ⟨⟨?_, fun k _ ↦ ?_⟩, ?_⟩
        · change prefOracle (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
              [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)])
              (⟨0, Nat.zero_lt_succ params.m⟩ : Fin (params.m + 1)).val q = _
          rw [hprefOracle_eq ⟨0, Nat.zero_lt_succ params.m⟩, hstmtEq]
          simp [padOracle]
        · change fold2Fiber
              (prefOracle (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
                [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)])
                k.castSucc.val (friRoundPosIdx params k q))
              (prefOracle (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
                [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)])
                k.castSucc.val (friRoundNegIdx params k q))
              (params.eval k.val (friRoundPosFin params k q))
              (prefFoldScalar (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
                [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)]) k.val) =
            prefOracle (decodedFRIPrefix finalLog params root0Pos baseLen revQ params.m ++
              [(decodedFRITable finalLog params.d root0Pos baseLen revQ params.m, c0)])
              k.succ.val (friRoundPosIdx params k q)
          rw [hprefOracle_eq k.castSucc, hprefOracle_eq k.succ, hchal_eq k]
          rcases (hev a).1 k with
            ⟨vPos, vNeg, vNext, pPos, pNeg, pNext, hoPos, hoNeg, hoNext, hfold⟩
          have hkd : k.val < params.d := lt_of_lt_of_le k.isLt params.hm
          have hPowEq : 2 * 2 ^ (params.d - (k.val + 1)) = 2 ^ (params.d - k.val) := by
            rw [← pow_succ', show params.d - (k.val + 1) + 1 = params.d - k.val by omega]
          have hHalfLt : q.val % 2 ^ (params.d - (k.val + 1)) < 2 ^ (params.d - (k.val + 1)) :=
            Nat.mod_lt _ (Nat.pow_pos (by omega))
          have hPosLt : (friRoundPosIdx params k q).val < 2 ^ (params.d - k.val) := by
            change q.val % 2 ^ (params.d - (k.val + 1)) < 2 ^ (params.d - k.val); omega
          have hNegLt : (friRoundNegIdx params k q).val < 2 ^ (params.d - k.val) := by
            change q.val % 2 ^ (params.d - (k.val + 1)) + 2 ^ (params.d - (k.val + 1)) <
              2 ^ (params.d - k.val); omega
          have hNextLt : (friRoundPosIdx params k q).val < 2 ^ (params.d - (k.val + 1)) := hHalfLt
          rw [padOracle_apply_of_lt _ _ hPosLt, padOracle_apply_of_lt _ _ hNegLt,
            padOracle_apply_of_lt _ _ hNextLt]
          have heqPos := extractTable_eq_of_authenticatedOpening hwf hclean
            (i := ⟨(friRoundPosIdx params k q).val, hPosLt⟩) hoPos
          have heqNeg := extractTable_eq_of_authenticatedOpening hwf hclean
            (i := ⟨(friRoundNegIdx params k q).val, hNegLt⟩) hoNeg
          have heqNext := extractTable_eq_of_authenticatedOpening hwf hclean
            (i := ⟨(friRoundPosIdx params k q).val, hNextLt⟩) hoNext
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [heqPos, heqNeg, heqNext]
          exact hfold.symm
        · rcases (hev a).2 with ⟨pF, hoF⟩
          have hFLt : (friFinalIdx params q).val < 2 ^ (params.d - params.m) :=
            Nat.mod_lt _ (Nat.pow_pos (by omega))
          simp only [decodedFRITable, hroot_last]
          rw [padOracle_apply_of_lt _ _ hFLt]
          exact extractTable_eq_of_authenticatedOpening hwf hclean
            (i := ⟨(friFinalIdx params q).val, hFLt⟩) hoF
    · -- Case A: round `j` escapes `friCommitDoomed`, hitting `BadFRICommitRoundPred`
      left
      refine ⟨j, ?_⟩
      obtain ⟨msgsJ, stPre, hlenJ, hrevJ_take, hchainJ, hluJ⟩ := hroundChains j
      have hmemJ : OracleEvent.field (.challenge (baseCtr + j.val) stPre) (hdr.challenges j) ∈
          finalLog := mem_of_fieldLookup_eq_some hluJ
      obtain ⟨newer, rest, hsplit⟩ := List.append_of_mem hmemJ
      refine ⟨newer, .challenge (baseCtr + j.val) stPre, hdr.challenges j, rest, hsplit, ?_⟩
      have hwf_split : OracleLogWellFormed
          (newer ++ OracleEvent.field (.challenge (baseCtr + j.val) stPre) (hdr.challenges j) ::
            rest) := hsplit ▸ hwf
      have hclean_split : ¬ FreshHitsKnownLog
          (newer ++ OracleEvent.field (.challenge (baseCtr + j.val) stPre) (hdr.challenges j) ::
            rest) := hsplit ▸ hclean
      have hwf_rest : OracleLogWellFormed rest :=
        oracleLogWellFormed_of_append
          (newer := newer ++ [OracleEvent.field (.challenge (baseCtr + j.val) stPre)
            (hdr.challenges j)])
          (by simpa [List.append_assoc] using hwf_split)
      have hclean_rest : ¬ FreshHitsKnownLog rest :=
        not_freshHitsKnownLog_of_extends
          ⟨newer ++ [OracleEvent.field (.challenge (baseCtr + j.val) stPre) (hdr.challenges j)],
            by simp [List.append_assoc]⟩ hclean_split
      obtain ⟨hchainJ_rest, hknownJ⟩ := absorbChain_of_prefix hwf_split hclean_split
        (hsplit ▸ hchainJ) (Or.inl (Finset.mem_singleton_self stPre))
      have hgetD_take : ∀ idx < baseLen + 2 * j.val,
          msgsJ.reverse.getD idx 0 = revQ.getD idx 0 := by
        intro idx hidx
        rw [hrevJ_take]
        simp [List.getD, List.getElem?_take_of_lt hidx, revQ]
      have hroot_eq_j : ∀ i ≤ j.val,
          decodedFRIRoot msgsJ.reverse root0Pos baseLen i =
            decodedFRIRoot revQ root0Pos baseLen i := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [decodedFRIRoot, ↓reduceIte]
          exact hgetD_take root0Pos (by omega)
        · simp only [decodedFRIRoot, hi0, ↓reduceIte]
          exact hgetD_take (baseLen + 2 * (i - 1) + 1) (by omega)
      have hchal_eq_j : ∀ i < j.val,
          decodedFRIChal msgsJ.reverse baseLen i = decodedFRIChal revQ baseLen i := by
        intro i hi
        exact hgetD_take (baseLen + 2 * i) (by omega)
      have htbl_eq_j : ∀ i ≤ j.val,
          extractTable rest (decodedFRIRoot msgsJ.reverse root0Pos baseLen i) (params.d - i) =
            extractTable finalLog (decodedFRIRoot revQ root0Pos baseLen i) (params.d - i) := by
        intro i hi
        have hmem_m : decodedFRIRoot msgsJ.reverse root0Pos baseLen i ∈ msgsJ :=
          decodedFRIRoot_mem_of_lt (by rw [hlenJ]; omega)
            (if hi0 : i = 0 then Or.inl hi0 else Or.inr (by rw [hlenJ]; omega))
        rw [← hroot_eq_j i hi, hsplit]
        exact (extractTable_eq_of_prefix hwf_split hclean_split
          (Or.inr (hknownJ _ hmem_m)) _).symm
      have hstmt_j : extractTable rest (msgsJ.reverse.getD root0Pos 0) params.d =
          extractTable finalLog (revQ.getD root0Pos 0) params.d := by
        simpa [decodedFRIRoot] using htbl_eq_j 0 (Nat.zero_le _)
      have hpref_j : decodedFRIPrefix rest params root0Pos baseLen msgsJ.reverse j.val =
          decodedFRIPrefix finalLog params root0Pos baseLen revQ j.val := by
        simp only [decodedFRIPrefix]
        congr 1
        funext i
        simp only [decodedFRITable, htbl_eq_j i.val i.isLt.le, hchal_eq_j i.val i.isLt]
      have hπ_j : decodedFRITable rest params.d root0Pos baseLen msgsJ.reverse j.val =
          decodedFRITable finalLog params.d root0Pos baseLen revQ j.val := by
        simp only [decodedFRITable, htbl_eq_j j.val le_rfl]
      have hch_val : decodedFRIChal revQ baseLen j.val = hdr.challenges j := (hrevRound j).1
      refine ⟨hwf_rest, hclean_rest, rfl, msgsJ, hlenJ, hchainJ_rest, ?_, ?_⟩
      · simpa only [hstmt_j, hpref_j] using hdoomJ
      · simpa only [hstmt_j, hpref_j, hπ_j, ← hch_val] using hnotDoomJ1

end DeterministicFRIDichotomy

end Papers.arxiv_2608_01965
