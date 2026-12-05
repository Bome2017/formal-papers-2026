module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_17900.ForgeBound
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 2: INT-CTXT Authenticity and Header-Tag Forgery Bounds for SymFrog-512

This module proves Theorem 2 of `arXiv:2602.17900` (`main.tex:321–331`), the Section 7.2
direct tag-guessing exactness theorem (`main.tex:272`), and the Section 8.4 header-tag forgery
bound (`main.tex:333–335`) in the ideal-permutation model, together with unconditional joint
non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2602_17900.ForgeryAttempt`, `forgeGame`, `IsForgeQueryBounded`: INT-CTXT
  authenticity experiment against the SymFrog-512 encryption and bidirectional permutation oracles
  with total permutation-call budget `q` (including forgery verification).
* `Papers.arxiv_2602_17900.NoEncQueries`: predicate characterizing adversaries that issue zero
  encryption queries (while permitting arbitrary direct permutation queries).
* `Papers.arxiv_2602_17900.HeaderForgeryAttempt`, `headerForgeGame`,
  `IsHeaderForgeQueryBounded`: Section 8.4 header-tag forgery experiment against the AEAD and
  permutation oracles.
* `Papers.arxiv_2602_17900.witnessAdvINTCTXT`, `witnessAdvHeaderTag`: concrete adaptive
  non-degenerate forgery adversaries exercising direct permutation queries, encryption queries, and
  fresh forgery attempts.

## Main results

* `Papers.arxiv_2602_17900.intCtxt_bound`: **Theorem 2 (`main.tex:321–331`)** — for any
  randomized adversary making at most `q` total permutation calls (including verification),
  `Adv^{int-ctxt}(A) ≤ q(q - 1) / 2^(c + 1) + 2^(-t)`.
* `Papers.arxiv_2602_17900.intCtxt_zero_enc_exact`: **Section 7.2 tightness (`main.tex:272`)** —
  any adversary issuing zero encryption queries succeeds with exact probability `2^(-t) = 2^(-256)`,
  even with arbitrary direct permutation queries.
* `Papers.arxiv_2602_17900.headerTag_forge_bound`: **Section 8.4 (`main.tex:333–335`)** — for
  any randomized adversary with total permutation-call budget `q`, forging a keyed header tag
  succeeds with probability at most `q(q - 1) / 2^(c + 1) + 2^(-t)`.
* `Papers.arxiv_2602_17900.nonvacuity_intCtxt`, `nonvacuity_headerTag`: unconditional joint
  non-vacuity witnesses for Theorem 2 and Section 8.4.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### Helper for averaging success probabilities over random coins -/

private theorem succProbability_bind_le {α : Type*} (μ : PMF α) (f : α → Game) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ a, (Game.succProbability (f a) : ℝ) ≤ B) :
    (Game.succProbability (μ.bind f) : ℝ) ≤ B := by
  have hle : (μ.bind f) true ≤ ENNReal.ofReal B := by
    rw [PMF.bind_apply]
    calc
      ∑' a, μ a * f a true ≤ ∑' a, μ a * ENNReal.ofReal B := by
        refine tsum_le_tsum fun a ↦ ?_
        gcongr
        have ha : (f a true).toReal ≤ B := by
          simpa only [Game.coe_succProbability] using hf a
        have hne : f a true ≠ ⊤ := PMF.apply_ne_top (f a) true
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal ha
      _ = (∑' a, μ a) * ENNReal.ofReal B := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal B := by rw [PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by rw [ENNReal.toReal_ofReal hB])

private theorem succProbability_bind_eq {α : Type*} (μ : PMF α) (f : α → Game) (B : ℝ≥0∞)
    (hf : ∀ a, f a true = B) :
    (μ.bind f) true = B := by
  rw [PMF.bind_apply]
  simp_rw [hf]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem birthday_plus_tag_nonneg (q : ℕ) :
    (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) +
      (2 : ℝ) ^ (-(tagBits : ℤ)) := by
  have h1 : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
    cases q with
    | zero => simp
    | succ m =>
      have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) (by positivity)
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(tagBits : ℤ)) := by positivity
  linarith

/-! ### Theorem 2: INT-CTXT Authenticity Bound (`main.tex:321–331`) -/

/-- A candidate AEAD forgery `(nonce, ad, ct, tag)` output by an INT-CTXT adversary. -/
@[ext] structure ForgeryAttempt where
  /-- Target 256-bit nonce. -/
  nonce : Nonce
  /-- Associated data bytes. -/
  ad : List Byte
  /-- Candidate ciphertext bytes. -/
  ct : List Byte
  /-- Candidate 256-bit authentication tag. -/
  tag : Tag

/-- INT-CTXT authenticity game for SymFrog-512 in the ideal-permutation model: the adversary
interacts with `realAEADOracle` (direct `π / π⁻¹` queries and nonce-respecting encryption queries)
and wins iff its candidate forgery `(nonce, ad, ct, tag)` was not returned by any encryption query
and is accepted by `symfrogDecrypt`. -/
@[expose] noncomputable def forgeGame (iv : IV)
    (A : ProbOracleComp IdealAEADSpec ForgeryAttempt) : Game :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
      (ProbOracleComp.runWith (realAEADOracle iv k π) A []).map fun (f, log) ↦
        decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
          (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome

/-- Total permutation-call budget for an INT-CTXT adversary `A`: along every execution path, the
sum of all direct permutation and encryption oracle calls plus the `symfrogPermCalls f.ad f.ct`
verification calls for the output forgery `f` is at most `q`. -/
abbrev IsForgeQueryBounded
    (A : ProbOracleComp IdealAEADSpec ForgeryAttempt) (q : ℕ) : Prop :=
  IsTotalCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost)
    (fun f ↦ symfrogPermCalls f.ad f.ct) A q

/-- **Theorem 2 (INT-CTXT bound, `main.tex:321–331`)**:
For SymFrog-512 instantiated with an ideal permutation on `1024`-bit states (`c = 512`, `t = 256`),
every randomized adversary making at most `q` total permutation calls (including forgery
verification) satisfies
`Adv^{int-ctxt}(A) ≤ q(q - 1) / 2^(c + 1) + 2^(-t)`. -/
theorem intCtxt_bound (iv : IV) {A : ProbOracleComp IdealAEADSpec ForgeryAttempt} {q : ℕ}
    (hcost : IsForgeQueryBounded A q) :
    (Game.succProbability (forgeGame iv A) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) + (2 : ℝ) ^ (-(tagBits : ℤ)) := by
  let detGame (D : OracleComp IdealAEADSpec ForgeryAttempt) : Game :=
    (PMF.uniformOfFintype Key).bind fun k ↦
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
        (OracleComp.runWith (realAEADOracle iv k π) D []).map fun (f, log) ↦
          decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
            decide (tagFromRate
              (outputTransform
                (runTranscript π (initState π iv k f.nonce) (aeadTranscript f.ad f.ct))) =
              f.tag)
  have hdecomp :
      forgeGame iv A = (ProbOracleComp.coinLaw A).bind fun ω ↦
        detGame (ProbOracleComp.fixCoins A ω) := by
    have hdec_eq : ∀ (k : Key) (π : Equiv.Perm State) (f : ForgeryAttempt),
        (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome =
          decide (tagFromRate
            (outputTransform
              (runTranscript π (initState π iv k f.nonce) (aeadTranscript f.ad f.ct))) =
            f.tag) := fun k π f ↦ by
      rw [← symfrogTag_eq_runTranscript]
      have hiff := symfrogDecrypt_isSome_iff π iv k f.nonce f.ad f.ct f.tag
      exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)
    have h1 :
        (fun k : Key ↦ (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          (ProbOracleComp.runWith (realAEADOracle iv k π) A []).map fun (f, log) ↦
            decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
              (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome) =
        (fun k : Key ↦ (ProbOracleComp.coinLaw A).bind fun ω ↦
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            (OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []).map
              fun (f, log) ↦
                decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
                  decide (tagFromRate
                    (outputTransform
                      (runTranscript π (initState π iv k f.nonce) (aeadTranscript f.ad f.ct))) =
                    f.tag)) := by
      funext k
      simp_rw [hdec_eq, ← ProbOracleComp.coinLaw_bind_runWith_fixCoins, PMF.map_bind]
      exact PMF.bind_comm _ _ _
    simp only [forgeGame, detGame, h1]
    exact PMF.bind_comm _ _ _
  rw [hdecomp]
  refine succProbability_bind_le _ _ _ (birthday_plus_tag_nonneg q) fun ω ↦ ?_
  refine forge_transcript_det_bound iv ForgeryAttempt.nonce
    (fun f ↦ aeadTranscript f.ad f.ct) ForgeryAttempt.tag
    (fun f log ↦ decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log))
    (fun f ↦ aeadTranscript_ne_nil f.ad f.ct) ?_ (isTotalCostBounded_fixCoins hcost ω)
  intro π k f log e baseIdx hfr hlook hdiff htag hEq
  obtain ⟨hmem, hnonce⟩ := logStartIdx_some_mem hlook
  have hadct : (f.ad, f.ct) = (e.2.1, e.2.2.1) := by
    by_contra hne
    obtain ⟨idx, hidx⟩ := firstDiffIdx_aead_of_ne hne
    rw [hidx] at hdiff
    cases hdiff
  injection hadct with had hct
  have hf_tag : f.tag = e.2.2.2 := by
    rw [← symfrogTag_eq_runTranscript] at hEq
    rw [← hEq, htag, hnonce, had, hct]
  have hf_eq : (f.nonce, f.ad, f.ct, f.tag) = e := by
    rcases e with ⟨en, ead, ect, etag⟩
    dsimp only at hnonce had hct hf_tag
    rw [hnonce, had, hct, hf_tag]
  rw [decide_eq_true_eq] at hfr
  exact hfr (hf_eq ▸ hmem)

/-! ### Section 7.2 Exact Tightness for Zero-Encryption Adversaries (`main.tex:272`) -/

/-- Predicate asserting that an adversary issues zero AEAD encryption queries (while permitting
arbitrary coin flips and arbitrary direct forward/inverse permutation queries). -/
inductive NoEncQueries {α : Type} : ProbOracleComp IdealAEADSpec α → Prop where
  | pure (a : α) : NoEncQueries (.pure a)
  | coin (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp IdealAEADSpec α)
      (hcont : ∀ y, NoEncQueries (cont y)) :
      NoEncQueries (.liftBind (Sum.inl k) cont)
  | perm (pq : PermQuery State) (cont : State → ProbOracleComp IdealAEADSpec α)
      (hcont : ∀ y, NoEncQueries (cont y)) :
      NoEncQueries (.liftBind (Sum.inr (.perm pq)) cont)

private inductive NoEncQueriesDet {α : Type} : OracleComp IdealAEADSpec α → Prop where
  | pure (a : α) : NoEncQueriesDet (.pure a)
  | perm (pq : PermQuery State) (cont : State → OracleComp IdealAEADSpec α)
      (hcont : ∀ y, NoEncQueriesDet (cont y)) :
      NoEncQueriesDet (.liftBind (.perm pq) cont)

private theorem noEncQueries_fixCoins {α : Type} {A : ProbOracleComp IdealAEADSpec α}
    (h : NoEncQueries A) (ω : ProbOracleComp.Coins A) :
    NoEncQueriesDet (ProbOracleComp.fixCoins A ω) := by
  induction h with
  | pure a => exact .pure a
  | coin k cont _ ih =>
    rcases ω with ⟨c, ω'⟩
    exact ih c ω'
  | perm pq cont _ ih =>
    exact .perm pq _ fun y ↦ ih y (ω y)

private theorem runWith_noEncQueriesDet {α : Type} (π : Equiv.Perm State)
    {D : OracleComp IdealAEADSpec α} (h : NoEncQueriesDet D) :
    ∃ a : α, ∀ (iv : IV) (k : Key) (log : List EncLogEntry),
      OracleComp.runWith (realAEADOracle iv k π) D log = PMF.pure (a, log) := by
  induction h with
  | pure a =>
    exact ⟨a, fun iv k log ↦ OracleComp.runWith_pure _ a log⟩
  | perm pq cont _ ih =>
    obtain ⟨a, ha⟩ := ih (evalPerm π pq)
    refine ⟨a, fun iv k log ↦ ?_⟩
    have hbind : PFunctor.FreeM.liftBind (IdealAEADQuery.perm pq) cont =
        (OracleComp.query (spec := IdealAEADSpec) (IdealAEADQuery.perm pq) >>= cont) := rfl
    rw [hbind, OracleComp.runWith_bind, OracleComp.runWith_query]
    simp only [realAEADOracle_perm, PMF.pure_bind]
    exact ha iv k log

private theorem absorbStep_bijective (π : Equiv.Perm State) (ds : Byte) (blk : Rate) :
    Function.Bijective (fun s : State ↦ absorbStep π ds s blk) := by
  have heq : (fun s : State ↦ absorbStep π ds s blk) =
      π ∘ (Equiv.prodCongr (fixedBytesXorEquiv blk) (applyDSEquiv ds)) := by
    funext s
    simp [absorbStep_eq, Prod.map]
  rw [heq]
  exact π.bijective.comp (Equiv.prodCongr (fixedBytesXorEquiv blk) (applyDSEquiv ds)).bijective

private theorem runTranscript_bijective (π : Equiv.Perm State) (steps : List TranscriptStep) :
    Function.Bijective (fun s : State ↦ runTranscript π s steps) := by
  induction steps with
  | nil =>
    have heq : (fun s : State ↦ runTranscript π s []) = id :=
      funext fun s ↦ runTranscript_nil π s
    rw [heq]
    exact Function.bijective_id
  | cons step rest ih =>
    have heq : (fun s : State ↦ runTranscript π s (step :: rest)) =
        (fun s ↦ runTranscript π s rest) ∘ (fun s ↦ absorbStep π step.2 s step.1) :=
      funext fun s ↦ runTranscript_cons π s step rest
    rw [heq]
    exact ih.comp (absorbStep_bijective π step.2 step.1)

private theorem uniform_symfrogTag_of_key (π : Equiv.Perm State) (iv : IV) (n : Nonce)
    (ad ct : List Byte) :
    (PMF.uniformOfFintype Key).map (fun k ↦ symfrogTag π iv k n ad ct) =
      PMF.uniformOfFintype Tag := by
  have hbij : Function.Bijective
      (fun k : Key ↦ runTranscript π (initState π iv k n) (aeadTranscript ad ct)) := by
    have hcomp :
        (fun k : Key ↦ runTranscript π (initState π iv k n) (aeadTranscript ad ct)) =
          (fun s ↦ runTranscript π s (aeadTranscript ad ct)) ∘
            (fun s ↦ π s) ∘ (fun k ↦ initInput iv k n) :=
      funext fun k ↦ by simp only [Function.comp_apply, initState_eq]
    rw [hcomp]
    exact (runTranscript_bijective π (aeadTranscript ad ct)).comp
      (π.bijective.comp (initInput_bijective_key iv n))
  let e : Key ≃ State := Equiv.ofBijective _ hbij
  have htag : (fun k : Key ↦ symfrogTag π iv k n ad ct) =
      (fun s : State ↦ tagFromRate (outputTransform s)) ∘ e := by
    funext k
    exact symfrogTag_eq_runTranscript π iv k n ad ct
  rw [htag, ← PMF.map_comp, uniformOfFintype_map_equiv e]
  exact uniform_tagFromRate_outputTransform

/-- **Section 7.2 exact tag-guessing probability (`main.tex:272`)**:
Any adversary issuing zero encryption queries (even with arbitrary direct queries to `π` and `π⁻¹`)
succeeds in `forgeGame` with exact probability `2^(-t) = 2^(-256)`, proving tightness of the
tag-guessing term in Theorem 2. -/
theorem intCtxt_zero_enc_exact (iv : IV) {A : ProbOracleComp IdealAEADSpec ForgeryAttempt}
    (hno : NoEncQueries A) :
    (Game.succProbability (forgeGame iv A) : ℝ) = (2 : ℝ) ^ (-(tagBits : ℤ)) := by
  have hpmf : (forgeGame iv A) true = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    have hdecomp :
        forgeGame iv A = (ProbOracleComp.coinLaw A).bind fun ω ↦
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            (PMF.uniformOfFintype Key).bind fun k ↦
              (OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []).map
                fun (f, log) ↦
                  decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
                    (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome := by
      have h1 :
          (fun k : Key ↦ (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            (ProbOracleComp.runWith (realAEADOracle iv k π) A []).map fun (f, log) ↦
              decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
                (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome) =
          (fun k : Key ↦ (ProbOracleComp.coinLaw A).bind fun ω ↦
            (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
              (OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []).map
                fun (f, log) ↦
                  decide ((f.nonce, f.ad, f.ct, f.tag) ∉ log) &&
                    (symfrogDecrypt π iv k f.nonce f.ad (f.ct, f.tag)).isSome) := by
        funext k
        simp_rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins, PMF.map_bind]
        exact PMF.bind_comm _ _ _
      simp only [forgeGame, h1]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun ω ↦ ?_)
      exact PMF.bind_comm _ _ _
    rw [hdecomp]
    refine succProbability_bind_eq _ _ _ fun ω ↦ ?_
    refine succProbability_bind_eq _ _ _ fun π ↦ ?_
    obtain ⟨f, hf⟩ := runWith_noEncQueriesDet π (noEncQueries_fixCoins hno ω)
    have hinner :
        ((PMF.uniformOfFintype Key).bind fun k ↦
          (OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []).map
            fun (f', log) ↦
              decide ((f'.nonce, f'.ad, f'.ct, f'.tag) ∉ log) &&
                (symfrogDecrypt π iv k f'.nonce f'.ad (f'.ct, f'.tag)).isSome) =
        ((PMF.uniformOfFintype Key).map fun k ↦
          decide (symfrogTag π iv k f.nonce f.ad f.ct = f.tag)) := by
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind _) (funext fun k ↦ ?_)
      rw [hf iv k [], PMF.pure_map]
      simp only [List.not_mem_nil, not_false_eq_true, decide_true, Bool.true_and, Function.comp_def]
      congr 1
      have hiff := symfrogDecrypt_isSome_iff π iv k f.nonce f.ad f.ct f.tag
      exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)
    rw [hinner]
    have hmap :
        ((PMF.uniformOfFintype Key).map fun k ↦
          decide (symfrogTag π iv k f.nonce f.ad f.ct = f.tag)) =
        ((PMF.uniformOfFintype Tag).map fun t ↦ decide (t = f.tag)) := by
      rw [← uniform_symfrogTag_of_key π iv f.nonce f.ad f.ct, PMF.map_comp]
      rfl
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hset : (fun t : Tag ↦ decide (t = f.tag)) ⁻¹' {true} = {t : Tag | t = f.tag} := by
      ext t
      simp
    rw [hset, toOuterMeasure_uniform_eq_singleton, card_tag]
    norm_cast
  rw [Game.coe_succProbability, hpmf, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp only [tagBits, zpow_neg, zpow_natCast]

/-! ### Section 8.4: Keyed Header-Tag Forgery Bound (`main.tex:333–335`) -/

/-- A candidate keyed header-tag forgery `(nonce, h0, ad, tag)` for Section 8.4. -/
@[ext] structure HeaderForgeryAttempt where
  /-- Target 256-bit nonce. -/
  nonce : Nonce
  /-- Pre-tag header byte prefix `H0`. -/
  h0 : List Byte
  /-- Associated data bytes. -/
  ad : List Byte
  /-- Candidate 256-bit header authentication tag. -/
  tag : Tag

/-- Section 8.4 header-tag forgery game: the adversary has full access to the SymFrog-512 AEAD
encryption oracle and bidirectional permutation oracle, and wins iff it outputs `(nonce, h0, ad,
tag)` satisfying `headerTag π iv k nonce h0 ad = tag`. No freshness exclusion against the AEAD
encryption log is needed because `headerTranscript` and `aeadTranscript` are domain-separated. -/
@[expose] noncomputable def headerForgeGame (iv : IV)
    (A : ProbOracleComp IdealAEADSpec HeaderForgeryAttempt) : Game :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
      (ProbOracleComp.runWith (realAEADOracle iv k π) A []).map fun (f, _) ↦
        decide (headerTag π iv k f.nonce f.h0 f.ad = f.tag)

/-- Total permutation-call budget for a Section 8.4 header-tag adversary `A`, counting both oracle
queries and the `headerTagPermCalls f.h0 f.ad` verification calls. -/
abbrev IsHeaderForgeQueryBounded
    (A : ProbOracleComp IdealAEADSpec HeaderForgeryAttempt) (q : ℕ) : Prop :=
  IsTotalCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost)
    (fun f ↦ headerTagPermCalls f.h0 f.ad) A q

/-- **Section 8.4 header-tag authenticity bound (`main.tex:333–335`)**:
Even after issuing arbitrary AEAD encryption queries (including on the same nonce) and direct
permutation queries up to total budget `q` (including header-tag verification), forging a keyed
header tag succeeds with probability at most `q(q - 1) / 2^(c + 1) + 2^(-t)`. -/
theorem headerTag_forge_bound (iv : IV)
    {A : ProbOracleComp IdealAEADSpec HeaderForgeryAttempt} {q : ℕ}
    (hcost : IsHeaderForgeQueryBounded A q) :
    (Game.succProbability (headerForgeGame iv A) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) + (2 : ℝ) ^ (-(tagBits : ℤ)) := by
  let detGame (D : OracleComp IdealAEADSpec HeaderForgeryAttempt) : Game :=
    (PMF.uniformOfFintype Key).bind fun k ↦
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
        (OracleComp.runWith (realAEADOracle iv k π) D []).map fun (f, _) ↦
          true &&
            decide (tagFromRate
              (outputTransform
                (runTranscript π (initState π iv k f.nonce) (headerTranscript f.h0 f.ad))) =
              f.tag)
  have hdecomp :
      headerForgeGame iv A = (ProbOracleComp.coinLaw A).bind fun ω ↦
        detGame (ProbOracleComp.fixCoins A ω) := by
    have htag_eq : ∀ (k : Key) (π : Equiv.Perm State) (f : HeaderForgeryAttempt),
        decide (headerTag π iv k f.nonce f.h0 f.ad = f.tag) =
          (true &&
            decide (tagFromRate
              (outputTransform
                (runTranscript π (initState π iv k f.nonce) (headerTranscript f.h0 f.ad))) =
              f.tag)) := fun k π f ↦ by
      rw [Bool.true_and, headerTag_eq_runTranscript]
    have h1 :
        (fun k : Key ↦ (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
          (ProbOracleComp.runWith (realAEADOracle iv k π) A []).map fun (f, _) ↦
            decide (headerTag π iv k f.nonce f.h0 f.ad = f.tag)) =
        (fun k : Key ↦ (ProbOracleComp.coinLaw A).bind fun ω ↦
          (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π ↦
            (OracleComp.runWith (realAEADOracle iv k π) (ProbOracleComp.fixCoins A ω) []).map
              fun (f, _) ↦
                true &&
                  decide (tagFromRate
                    (outputTransform
                      (runTranscript π (initState π iv k f.nonce) (headerTranscript f.h0 f.ad))) =
                    f.tag)) := by
      funext k
      simp_rw [htag_eq, ← ProbOracleComp.coinLaw_bind_runWith_fixCoins, PMF.map_bind]
      exact PMF.bind_comm _ _ _
    simp only [headerForgeGame, detGame, h1]
    exact PMF.bind_comm _ _ _
  rw [hdecomp]
  refine succProbability_bind_le _ _ _ (birthday_plus_tag_nonneg q) fun ω ↦ ?_
  refine forge_transcript_det_bound iv HeaderForgeryAttempt.nonce
    (fun f ↦ headerTranscript f.h0 f.ad) HeaderForgeryAttempt.tag
    (fun _ _ ↦ true)
    (fun f ↦ headerTranscript_ne_nil f.h0 f.ad) ?_ (isTotalCostBounded_fixCoins hcost ω)
  intro π k f log e baseIdx _ _ hdiff _
  rw [firstDiffIdx_header_aead] at hdiff
  cases hdiff

/-! ### Unconditional Joint Non-Vacuity Witnesses -/

/-- Non-degenerate adaptive INT-CTXT adversary making one direct permutation query (cost `1`),
one non-empty AEAD encryption query on `ad = [1]`, `pt = [42]` (cost `4`), and outputting a fresh
modified ciphertext forgery on the same nonce (verification cost `4`), for total budget `q = 9`. -/
@[expose] def witnessAdvINTCTXT : ProbOracleComp IdealAEADSpec ForgeryAttempt :=
  .liftBind (Sum.inr (.perm (.forward (zeroBytes 64, zeroBytes 64)))) fun _ ↦
    .liftBind (Sum.inr (.enc (zeroBytes 32) [1] [42])) fun res ↦
      match res with
      | none => .pure ⟨zeroBytes 32, [1], [43], zeroBytes 32⟩
      | some (ct, tag) => .pure ⟨zeroBytes 32, [1], [byteXor (ct ⟨0, by decide⟩) 1], tag⟩

/-- Exact total permutation-call budget `q = 9` for `witnessAdvINTCTXT`. -/
theorem isForgeQueryBounded_witnessAdvINTCTXT :
    IsForgeQueryBounded witnessAdvINTCTXT 9 := by
  unfold witnessAdvINTCTXT IsForgeQueryBounded
  refine IsTotalCostBounded.liftBind _ _ (by decide) fun _ ↦ ?_
  refine IsTotalCostBounded.liftBind _ _ (by simp [symfrogPermCalls_eq]) fun res ↦ ?_
  cases res with
  | none => exact IsTotalCostBounded.pure _ (by simp [symfrogPermCalls_eq])
  | some p => exact IsTotalCostBounded.pure _ (by simp [symfrogPermCalls_eq])

/-- Unconditional joint non-vacuity witness for Theorem 2 (`intCtxt_bound`) at `q = 9`. -/
theorem nonvacuity_intCtxt (iv : IV) :
    IsForgeQueryBounded witnessAdvINTCTXT 9 ∧
      (Game.succProbability (forgeGame iv witnessAdvINTCTXT) : ℝ) ≤
        (9 : ℝ) * ((9 : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) + (2 : ℝ) ^ (-(tagBits : ℤ)) :=
  ⟨isForgeQueryBounded_witnessAdvINTCTXT, intCtxt_bound iv isForgeQueryBounded_witnessAdvINTCTXT⟩

/-- Non-degenerate adaptive header-tag forgery adversary making one direct permutation query
(cost `1`), one AEAD encryption query on `ad = [1]`, `pt = [42]` (cost `4`), and attempting to
forge a header tag for `h0 = [7]`, `ad = [1]` on the same nonce (verification cost `3`), for
total budget `q = 8`. -/
@[expose] def witnessAdvHeaderTag : ProbOracleComp IdealAEADSpec HeaderForgeryAttempt :=
  .liftBind (Sum.inr (.perm (.forward (zeroBytes 64, zeroBytes 64)))) fun _ ↦
    .liftBind (Sum.inr (.enc (zeroBytes 32) [1] [42])) fun res ↦
      match res with
      | none => .pure ⟨zeroBytes 32, [7], [1], zeroBytes 32⟩
      | some (_, tag) => .pure ⟨zeroBytes 32, [7], [1], tag⟩

/-- Exact total permutation-call budget `q = 8` for `witnessAdvHeaderTag`. -/
theorem isHeaderForgeQueryBounded_witnessAdvHeaderTag :
    IsHeaderForgeQueryBounded witnessAdvHeaderTag 8 := by
  unfold witnessAdvHeaderTag IsHeaderForgeQueryBounded
  refine IsTotalCostBounded.liftBind _ _ (by decide) fun _ ↦ ?_
  refine IsTotalCostBounded.liftBind _ _ (by simp [symfrogPermCalls_eq]) fun res ↦ ?_
  have hhdr : headerTagPermCalls [7] [1] = 3 := by
    rw [headerTagPermCalls_eq]
    decide
  cases res with
  | none =>
    exact IsTotalCostBounded.pure _ (by simp [symfrogPermCalls_eq, hhdr])
  | some _ =>
    exact IsTotalCostBounded.pure _ (by simp [symfrogPermCalls_eq, hhdr])

/-- Unconditional joint non-vacuity witness for Section 8.4 (`headerTag_forge_bound`) at `q = 8`. -/
theorem nonvacuity_headerTag (iv : IV) :
    IsHeaderForgeQueryBounded witnessAdvHeaderTag 8 ∧
      (Game.succProbability (headerForgeGame iv witnessAdvHeaderTag) : ℝ) ≤
        (8 : ℝ) * ((8 : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) + (2 : ℝ) ^ (-(tagBits : ℤ)) :=
  ⟨isHeaderForgeQueryBounded_witnessAdvHeaderTag,
    headerTag_forge_bound iv isHeaderForgeQueryBounded_witnessAdvHeaderTag⟩

end Papers.arxiv_2602_17900
