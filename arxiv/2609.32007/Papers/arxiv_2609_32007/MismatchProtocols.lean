module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.SeqDescentSoundness
public import Papers.arxiv_2609_32007.WeightedHammingWeight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-Box Protocols Under Evaluator Disagreement (`arXiv:2609.32007`, §4.2.3 & Appendix A)

This module constructs and verifies under standard Lean axioms the black-box interactive proofs of
proximity for certifying a prover-side mean score `μ_P = E_{X ~ D}[f_P(X)]` using a mismatched
verifier evaluator `f_V : X → S_K` under bounded `(ρ, γ)`-mismatch (Definition 4.12):

1. `wrapSeqDescentBB`: black-box Sample-And-Verify wrapper lifting `seqDescentFixed` to arbitrary
   finite domains `X` with deduplicated honest-prover queries (`≤ min(m, |X|)`).
2. `piMisBB` & `piMisBB_spec` (**Theorem 4.15**,
   `corrupted_queries.tex:227-395`) and `piMisBB_fixed_fraction` (**Corollary 4.16**,
   `corrupted_queries.tex:400-411`).
3. `piBandBB` & `piBandBB_spec` (**Theorem A.2**,
   `banded_protocol.tex:63-220`, and **Remark 4.17**, `corrupted_queries.tex:413-436`).

## Main definitions

* `wrapSeqDescentBB`: black-box Sample-And-Verify wrapper around `seqDescentFixed`.
* `piMisBB`: black-box protocol `Π_mis^BB` (Theorem 4.15).
* `piBandBB`: black-box banded protocol `Π_band^BB` (Theorem A.2 & Remark 4.17).

## Main results

* `piMisBB_spec`: Theorem 4.15.
* `piMisBB_fixed_fraction`: Corollary 4.16.
* `piBandBB_spec`: Theorem A.2.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- Wrap `seqDescentFixed` into a black-box protocol on `(D, f_P, f_V)` over a finite domain `X`
with `ℓ`-bit encoding `(enc, dec)`: in round `0` the verifier draws `m` i.i.d. samples from `D`
and sends their `m ℓ`-bit description to the prover, who evaluates `f_P` on distinct points via
`queryVecDedup` (`≤ min(m, |X|)` distinct queries), caches `p`, and returns the global sum `W`;
rounds `1 .. q ⌈log₂ m⌉` execute `seqDescentFixed` with verifier queries mapped onto `f_V ∘ samp`
and prover responses computed from the cached vector `p` with zero additional queries. -/
noncomputable def wrapSeqDescentBB {X : Type} [DecidableEq X] {ℓ : ℕ}
    (enc : X → List Bool) (dec : List Bool → Option X) (m K q : ℕ) (σ ε_c a θ : ℝ)
    {LeafCoin : Type} (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X :=
  let sub := seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp
  { rounds := sub.rounds
    VState := Option (Fin m → X) × sub.VState
    PState := sub.PState
    vInit := sub.vInit.map fun sv ↦ (none, sv)
    pInit := sub.pInit
    vSend := fun r st ↦
      if r.1 = 0 then
        (OracleProg.drawSamples m).andThen fun samp ↦
          .ret (encodeVec enc samp, (some samp, st.2))
      else
        match st.1 with
        | none => .ret ([], st)
        | some samp =>
          ((sub.vSend r st.2).mapOracleU samp (fun _ s ↦ s)).andThen fun res ↦
            .ret (res.1, (some samp, res.2))
    vRecv := fun r st mp ↦ (st.1, sub.vRecv r st.2 mp)
    pRespond := fun r sp mv ↦
      if r.1 = 0 then
        match decodeVec ℓ dec m mv with
        | none => .ret ([], (none, (0, m)))
        | some samp =>
          (queryVecDedup samp).andThen fun p ↦
            let W := ∑ j : Fin m, (p j).1
            if hW : W ≤ K * m then
              .ret (encodeFin (⟨W, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)), (some p, (0, m)))
            else .ret ([], (none, (0, m)))
      else
        match sp.1 with
        | none => .ret ([], sp)
        | some p => (sub.pRespond r sp mv).fromCacheU p
    vDecide := fun st ↦
      match st.1 with
      | none => .ret false
      | some samp => (sub.vDecide st.2).mapOracleU samp (fun _ s ↦ s) }

/-- Coupling and complexity specification of `wrapSeqDescentBB`: reduces black-box acceptance
probabilities directly to `iidSamples D m`-mixtures of `seqDescentFixed` while guaranteeing
`s_V = m`, `q_V = q`, `s_P = 0`, `q_P = min(m, |X|)`, `rounds = 1 + q ⌈log₂ m⌉`, and communication
`m ℓ + ⌈log₂(K m + 1)⌉ + q ⌈log₂ m⌉ (1 + 2 ⌈log₂(K m + 1)⌉)`. -/
private lemma wrapSeqDescentBB_spec {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {enc : X → List Bool} {dec : List Bool → Option X}
    (hlen : ∀ x, (enc x).length = ℓ) (hdec : ∀ x, dec (enc x) = some x)
    {m K : ℕ} (q : ℕ) (hm2 : 2 ≤ m) (hK : 0 < K) (σ ε_c a θ : ℝ)
    {LeafCoin : Type} [Finite LeafCoin] (leafLaw : PMF LeafCoin)
    (leafCmp : ScoreGrid K → ScoreGrid K → LeafCoin → Bool) :
    let P := wrapSeqDescentBB (ℓ := ℓ) enc dec m K q σ ε_c a θ leafLaw leafCmp
    let sub := seqDescentFixed m K q σ ε_c a θ leafLaw leafCmp
    let d := Nat.clog 2 m
    P.rounds = 1 + q * d ∧
      (∀ fV, P.VerifierSamplesAtMost fV m) ∧
      (∀ fV, P.VerifierQueriesAtMost fV q) ∧
      (∀ fV fP, P.ProverSamplesAtMost fV fP 0) ∧
      (∀ fV fP, P.ProverDistinctQueriesAtMost fV fP (min m (Fintype.card X))) ∧
      (∀ fV fP, P.CommBitsAtMost fV fP
        (m * ℓ + Nat.clog 2 (K * m + 1) + q * d * (1 + 2 * Nat.clog 2 (K * m + 1)))) ∧
      (∀ (D : PMF X) (fV fP : X → ScoreGrid K),
        P.runAgainst fV D (P.honestStrategy fP D) =
          (iidSamples D m).bind fun samp ↦
            sub.runAgainst (fV ∘ samp) unitPMF (sub.honestStrategy (fP ∘ samp) unitPMF)) ∧
      (∀ (D : PMF X) (fV : X → ScoreGrid K) (C : CheatingProver P.rounds),
        ∃ Csub : (Fin m → X) → CheatingProver sub.rounds,
          P.runAgainst fV D C =
            (iidSamples D m).bind fun samp ↦ sub.runAgainst (fV ∘ samp) unitPMF (Csub samp)) := by
  intro P sub d
  have hsub := seqDescentFixed_spec (q := q) hm2 hK σ ε_c a θ leafLaw leafCmp
  have h0lt : 0 < P.rounds := by change 0 < 1 + q * d; omega
  -- Helper: from `idx ≥ 1`, `P` with `st = (some samp, sv)` duplicates `sub` on `fV ∘ samp`.
  have htail_snd : ∀ (fV : X → ScoreGrid K) (D : PMF X) (C : CheatingProver P.rounds)
      (samp : Fin m → X) (idx : ℕ), 1 ≤ idx → ∀ (sv : sub.VState) (sc : C.State),
      P.runFrom fV D C idx (some samp, sv) sc =
        sub.runFrom (fV ∘ samp) unitPMF C idx sv sc := by
    intro fV D C samp idx
    induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro h1 sv sc
      by_cases hlt : idx < sub.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (P.runFrom_lt fV D C hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_lt (fV ∘ samp) unitPMF C hlt _ _).symm)
        dsimp only [P, wrapSeqDescentBB]
        simp only [hne0, ↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_mapOracleU,
          PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
        exact pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦
          ih _ (by omega) (idx + 1) rfl (by omega) _ _
      · refine (P.runFrom_ge fV D C hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_ge (fV ∘ samp) unitPMF C hlt _ _).symm)
        exact OracleProg.eval_mapOracleU samp (fun _ s ↦ s) fV D (sub.vDecide sv)
  have htail_hon : ∀ (fV fP : X → ScoreGrid K) (D : PMF X) (samp : Fin m → X) (idx : ℕ),
      1 ≤ idx → ∀ (sv : sub.VState) (sp : sub.PState),
      (sp.1 = none ∨ sp.1 = some (fP ∘ samp)) →
      P.runFrom fV D (P.honestStrategy fP D) idx (some samp, sv) sp =
        sub.runFrom (fV ∘ samp) unitPMF (sub.honestStrategy (fP ∘ samp) unitPMF) idx sv sp := by
    intro fV fP D samp idx
    induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro h1 sv sp hsp
      by_cases hlt : idx < sub.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (P.runFrom_honest_lt fV fP D hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_honest_lt (fV ∘ samp) (fP ∘ samp) unitPMF hlt _ _).symm)
        dsimp only [P, wrapSeqDescentBB]
        simp only [hne0, ↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_mapOracleU,
          PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resV _ ↦ ?_
        rcases hsp with hnone | hsome
        · have hsub_none : (sub.pRespond ⟨idx, hlt⟩ sp resV.1) = .ret ([], sp) := by
            dsimp only [sub]
            rw [seqDescentFixed_pRespond_ne_zero hne0, hnone]
          simp only [hnone, hsub_none, OracleProg.eval_ret, PMF.pure_bind]
          exact ih _ (by omega) (idx + 1) rfl (by omega) _ sp (Or.inl hnone)
        · simp only [hsome, OracleProg.eval_fromCacheU]
          have hpres : ∀ resP ∈ ((sub.pRespond ⟨idx, hlt⟩ sp resV.1).eval
              (fP ∘ samp) unitPMF).support, resP.2.1 = some (fP ∘ samp) := by
            intro resP hmem
            dsimp only [sub] at hmem
            rw [seqDescentFixed_pRespond_ne_zero hne0] at hmem
            simp only [hsome] at hmem
            split_ifs at hmem <;>
              simp only [OracleProg.eval_ret, PMF.support_pure] at hmem <;>
              rw [hmem]
          exact pmf_bind_congr _ fun resP hmem ↦
            ih _ (by omega) (idx + 1) rfl (by omega) _ resP.2 (Or.inr (hpres resP hmem))
      · refine (P.runFrom_ge fV D _ hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_ge (fV ∘ samp) unitPMF _ hlt _ _).symm)
        exact OracleProg.eval_mapOracleU samp (fun _ s ↦ s) fV D (sub.vDecide sv)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- s_V ≤ m (`m` samples in round 0, `0` thereafter).
    intro fV st hst
    have htail0 : ∀ (samp : Fin m → X) (idx : ℕ), 1 ≤ idx → ∀ (sv : sub.VState),
        P.vSampleFrom fV idx (some samp, sv) 0 := by
      intro samp idx
      induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro h1 sv
        refine (P.vSampleFrom_iff fV idx (some samp, sv) 0).mpr ?_
        by_cases hlt : idx < sub.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [show idx < P.rounds from hlt, ↓reduceDIte]
          dsimp only [P, wrapSeqDescentBB]; simp only [hne0, ↓reduceIte]
          exact OracleProg.sampleBudget_andThen
            (OracleProg.sampleBudget_mapOracleU samp (fun _ s ↦ s) fV
              (OracleProg.forallOutcomes_true _ _ fun _ _ ↦
                ih _ (by omega) (idx + 1) rfl (by omega) _))
        · simp only [show ¬(idx < P.rounds) from hlt, ↓reduceDIte]
          exact OracleProg.sampleBudget_mapOracleU samp (fun _ s ↦ s) fV
            (OracleProg.forallOutcomes_true _ _ fun _ ↦ trivial)
    obtain ⟨sv, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
    refine (P.vSampleFrom_iff fV 0 (none, sv) (m + 0)).mpr ?_
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, wrapSeqDescentBB]; simp only [↓reduceIte]
    exact OracleProg.sampleBudget_andThen
      (OracleProg.sampleBudget_drawSamples fV m 0 fun samp _ ↦ htail0 samp 1 le_rfl _)
  · -- q_V ≤ q (`0` queries in round 0, `≤ q` thereafter).
    intro fV st hst
    have htailq : ∀ (samp : Fin m → X) (idx : ℕ), 1 ≤ idx → ∀ (sv : sub.VState) (r r' : ℕ),
        sub.vQueryFrom (fun _ ↦ true) (fV ∘ samp) idx sv r → r ≤ r' →
        P.vQueryFrom (fun _ ↦ true) fV idx (some samp, sv) r' := by
      intro samp idx
      induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro h1 sv r r' hq hrr
        rw [sub.vQueryFrom_iff] at hq
        refine (P.vQueryFrom_iff (fun _ ↦ true) fV idx (some samp, sv) r').mpr ?_
        by_cases hlt : idx < sub.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte] at hq
          simp only [show idx < P.rounds from hlt, ↓reduceDIte]
          dsimp only [P, wrapSeqDescentBB]; simp only [hne0, ↓reduceIte]
          exact OracleProg.queryBudget_andThen
            ((OracleProg.queryBudget_mapOracleU samp (fun _ s ↦ s) fV (fun _ ↦ true) hq).mono
              hrr fun _ r₁ r₂ hr' hrr₁ mp ↦
                ih _ (by omega) (idx + 1) rfl (by omega) _ r₁ r₂ (hr' mp) hrr₁)
        · simp only [hlt, ↓reduceDIte] at hq
          simp only [show ¬(idx < P.rounds) from hlt, ↓reduceDIte]
          exact (OracleProg.queryBudget_mapOracleU samp (fun _ s ↦ s) fV (fun _ ↦ true) hq).mono
            hrr fun _ _ _ _ _ ↦ trivial
    obtain ⟨sv, hsv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
    refine (P.vQueryFrom_iff (fun _ ↦ true) fV 0 (none, sv) q).mpr ?_
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, wrapSeqDescentBB]; simp only [↓reduceIte]
    refine OracleProg.queryBudget_andThen
      (OracleProg.queryBudget_drawSamples (fun _ ↦ true) fV m q fun samp mp ↦ ?_)
    have hq0 := hsub.2.2.1 (fV ∘ samp) sv hsv
    have h0s : 0 < sub.rounds := by rw [hsub.1]; omega
    rw [sub.vQueryFrom_iff] at hq0; simp only [h0s, ↓reduceDIte] at hq0
    dsimp only [sub] at hq0
    erw [seqDescentFixed_vSend_zero rfl, OracleProg.queryBudget_ret] at hq0
    exact htailq samp 1 le_rfl _ q q (hq0 mp) le_rfl
  · -- s_P ≤ 0 (`queryVecDedup` and `fromCacheU` issue `0` samples).
    intro fV fP st _ sp _
    have htail0 : ∀ idx (st' : P.VState) (sp' : P.PState), 1 ≤ idx →
        P.pSampleFrom fV fP idx st' sp' 0 := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st' sp' h1; refine (P.pSampleFrom_iff fV fP idx st' sp' 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          dsimp only [P, wrapSeqDescentBB]; simp only [hne0, ↓reduceIte]
          cases sp'.1 with
          | none => exact ih _ (by omega) (idx + 1) rfl _ _ (by omega)
          | some pc =>
            exact OracleProg.sampleBudget_fromCacheU pc fP
              (OracleProg.forallOutcomes_true pc _ fun _ ↦
                ih _ (by omega) (idx + 1) rfl _ _ (by omega))
        · simp [hlt]
    refine (P.pSampleFrom_iff fV fP 0 st sp 0).mpr ?_
    simp only [h0lt, ↓reduceDIte]
    refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
    dsimp only [P, wrapSeqDescentBB]; simp only [↓reduceIte]
    cases decodeVec ℓ dec m resV.1 with
    | none => exact htail0 1 _ _ le_rfl
    | some samp =>
      refine OracleProg.sampleBudget_andThen ((queryVecDedup_spec fP (PMF.pure (samp ⟨0,
        by omega⟩)) samp).2.2.1 0 _ ?_)
      dsimp only; split_ifs <;> exact htail0 1 _ _ le_rfl
  · -- q_P ≤ min(m, |X|) distinct queries (`queryVecDedup` in round 0, `fromCacheU` = 0 thereafter).
    intro fV fP st _ sp _
    have htail0 : ∀ idx (st' : P.VState) (sp' : P.PState) (seen : Finset X),
        1 ≤ idx → #seen ≤ min m (Fintype.card X) →
        P.pDistinctFrom fV fP (min m (Fintype.card X)) idx st' sp' seen := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st' sp' seen h1 hseen
        refine (P.pDistinctFrom_iff fV fP _ idx st' sp' seen).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          dsimp only [P, wrapSeqDescentBB]; simp only [hne0, ↓reduceIte]
          cases sp'.1 with
          | none => exact ih _ (by omega) (idx + 1) rfl _ _ seen (by omega) hseen
          | some pc =>
            exact OracleProg.distinctQueryPost_fromCacheU pc fP seen
              (OracleProg.forallOutcomes_true pc _ fun _ ↦
                ih _ (by omega) (idx + 1) rfl _ _ seen (by omega) hseen)
        · simp [hlt, hseen]
    refine (P.pDistinctFrom_iff fV fP _ 0 st sp ∅).mpr ?_
    simp only [h0lt, ↓reduceDIte]
    refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
    dsimp only [P, wrapSeqDescentBB]; simp only [↓reduceIte]
    cases decodeVec ℓ dec m resV.1 with
    | none => exact htail0 1 _ _ ∅ le_rfl (by simp)
    | some samp =>
      refine OracleProg.distinctQueryPost_andThen
        ((queryVecDedup_spec fP (PMF.pure (samp ⟨0, by omega⟩)) samp).2.1 ∅ _ ?_)
      have hcard : #(∅ ∪ univ.image samp) ≤ min m (Fintype.card X) := by
        rw [empty_union]; exact card_image_le_min samp
      dsimp only; split_ifs <;> exact htail0 1 _ _ _ le_rfl hcard
  · -- Communication ≤ m * ℓ + b + q * d * (1 + 2 * b).
    intro fV fP st _ sp _
    let b := Nat.clog 2 (K * m + 1)
    have htail : ∀ (samp : Fin m → X) (idx : ℕ) (sv : sub.VState) (sp' : sub.PState),
        1 ≤ idx → idx ≤ 1 + q * d →
        P.commFrom fV fP idx (some samp, sv) sp' ((1 + q * d - idx) * (1 + 2 * b)) := by
      intro samp idx
      induction hri : (1 + q * d) - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv sp' h1 hle
        rw [← hri]
        refine (P.commFrom_iff fV fP idx (some samp, sv) sp' _).mpr ?_
        by_cases hlt : idx < sub.rounds
        · have hlt' : idx < 1 + q * d := hsub.1 ▸ hlt
          have hne0 : idx ≠ 0 := by omega
          have hsplit : (1 + q * d - idx) * (1 + 2 * b) =
              (1 + 2 * b) + (1 + q * d - (idx + 1)) * (1 + 2 * b) := by
            rw [show 1 + q * d - idx = 1 + (1 + q * d - (idx + 1)) by omega, add_mul, one_mul]
          have hvlen : (sub.vSend ⟨idx, hlt⟩ sv).ForallOutcomes (fV ∘ samp)
              fun r ↦ r.1.length ≤ 1 := by
            dsimp only [sub]
            rw [seqDescentFixed_vSend_ne_zero hne0]
            dsimp only; split_ifs <;> simp
          simp only [show idx < P.rounds from hlt, ↓reduceDIte]
          dsimp only [P, wrapSeqDescentBB]; simp only [hne0, ↓reduceIte]
          refine OracleProg.forallOutcomes_andThen
            (OracleProg.forallOutcomes_mapOracleU samp (fun _ s ↦ s) fV
              (OracleProg.forallOutcomes_mono hvlen fun resV hmv ↦ ?_))
          simp only [OracleProg.forallOutcomes_ret]
          have hpok : ∀ (mp : List Bool) (sp₂ : sub.PState), mp.length ≤ 2 * b →
              resV.1.length + mp.length ≤ (1 + q * d - idx) * (1 + 2 * b) ∧
                P.commFrom fV fP (idx + 1) (some samp, sub.vRecv ⟨idx, hlt⟩ resV.2 mp) sp₂
                  ((1 + q * d - idx) * (1 + 2 * b) - (resV.1.length + mp.length)) :=
            fun mp sp₂ hmp ↦ ⟨by omega, P.commFrom_mono (by omega)
              (ih _ (by omega) (idx + 1) rfl _ _ (by omega) (by omega))⟩
          cases hsp1 : sp'.1 with
          | none => exact hpok [] sp' (Nat.zero_le _)
          | some pc =>
            have hp_len : (sub.pRespond ⟨idx, hlt⟩ sp' resV.1).ForallOutcomes pc
                fun resP ↦ resP.1.length ≤ 2 * b := by
              dsimp only [sub, b]
              rw [seqDescentFixed_pRespond_ne_zero hne0]
              simp only [hsp1]
              split_ifs <;> simp only [OracleProg.forallOutcomes_ret]
              all_goals first | exact (encodeScorePair_spec K m _).1.le | exact Nat.zero_le _
            exact OracleProg.forallOutcomes_fromCacheU pc fP
              (OracleProg.forallOutcomes_mono hp_len fun resP hmp ↦ hpok resP.1 resP.2 hmp)
        · simp [show ¬(idx < P.rounds) from hlt]
    refine (P.commFrom_iff fV fP 0 st sp (m * ℓ + b + q * d * (1 + 2 * b))).mpr ?_
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, wrapSeqDescentBB]; simp only [↓reduceIte]
    refine OracleProg.forallOutcomes_andThen
      (OracleProg.forallOutcomes_drawSamples fV m fun samp ↦ ?_)
    simp only [OracleProg.forallOutcomes_ret]
    rw [decodeVec_encodeVec hlen hdec]
    refine OracleProg.forallOutcomes_andThen ((queryVecDedup_spec fP (PMF.pure (samp ⟨0,
      by omega⟩)) samp).2.2.2 _ ?_)
    have hml := length_encodeVec hlen samp
    dsimp only; split_ifs
    · have hbl := length_encodeFin (⟨_, Nat.lt_succ_of_le ‹_›⟩ : Fin (K * m + 1))
      exact ⟨by rw [hml, hbl]; dsimp [b]; omega,
        P.commFrom_mono (by rw [hml, hbl, Nat.add_sub_cancel_left (m * ℓ + b),
          Nat.add_sub_cancel_left 1 (q * d)]) (htail samp 1 _ _ le_rfl (by omega))⟩
    · exact ⟨by rw [hml]; simp; omega,
        P.commFrom_mono (by rw [hml, List.length_nil, add_zero, add_assoc (m * ℓ),
          Nat.add_sub_cancel_left 1 (q * d), Nat.add_sub_cancel_left (m * ℓ)]
                            exact Nat.le_add_left _ b)
          (htail samp 1 _ _ le_rfl (by omega))⟩
  · -- Honest execution equals `iidSamples D m`-mixture of `sub` honest execution!
    intro D fV fP
    let sp0 : sub.PState := (none, (0, m))
    have hr0 : ∀ sv : sub.VState,
        P.runFrom fV D (P.honestStrategy fP D) 0 (none, sv) sp0 =
          (iidSamples D m).bind fun samp ↦
            sub.runFrom (fV ∘ samp) unitPMF (sub.honestStrategy (fP ∘ samp) unitPMF) 0
              sv sp0 := fun sv ↦ by
      refine (P.runFrom_honest_lt fV fP D h0lt (none, sv) sp0).trans ?_
      dsimp only [P, wrapSeqDescentBB]
      simp only [↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_drawSamples, PMF.bind_bind,
        OracleProg.eval_ret, PMF.pure_bind, decodeVec_encodeVec hlen hdec,
        (queryVecDedup_spec fP D _).1]
      refine pmf_bind_congr _ fun samp _ ↦ ?_
      have h0s : 0 < sub.rounds := by rw [hsub.1]; omega
      refine Eq.trans ?_ (sub.runFrom_honest_lt (fV ∘ samp) (fP ∘ samp) unitPMF h0s sv sp0).symm
      dsimp only [sub, sp0]
      rw [seqDescentFixed_vSend_zero rfl]
      simp only [OracleProg.eval_ret, PMF.pure_bind]
      rw [seqDescentFixed_pRespond_zero rfl]
      simp only [OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind]
      have hsum_eq : (∑ j : Fin m, ((fP ∘ samp) j).1) = ∑ j : Fin m, (fP (samp j)).1 := rfl
      by_cases hW : (∑ j : Fin m, (fP (samp j)).1) ≤ K * m <;>
        simp only [hsum_eq, hW, ↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
      · exact htail_hon fV fP D samp 1 le_rfl _ _ (Or.inr rfl)
      · exact htail_hon fV fP D samp 1 le_rfl _ _ (Or.inl rfl)
    refine (show P.runAgainst fV D (P.honestStrategy fP D) =
        ((sub.vInit.map fun sv ↦ (none, sv)).bind fun st ↦
          (PMF.pure sp0).bind fun sp ↦
            P.runFrom fV D (P.honestStrategy fP D) 0 st sp) from rfl).trans ?_
    refine (PMF.bind_map _ _ _).trans ?_
    refine (pmf_bind_congr _ fun sv _ ↦ (PMF.pure_bind sp0 _).trans (hr0 sv)).trans ?_
    refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr _ fun samp _ ↦ ?_)
    exact pmf_bind_congr _ fun sv _ ↦
      (PMF.pure_bind sp0 fun sp ↦
        sub.runFrom (fV ∘ samp) unitPMF (sub.honestStrategy (fP ∘ samp) unitPMF) 0 sv sp).symm
  · -- Cheating execution equals `iidSamples D m`-mixture of `sub` against `Csub samp`!
    intro D fV C
    let Csub (samp : Fin m → X) : CheatingProver sub.rounds :=
      { State := C.State
        init := C.init
        respond := fun r sc mv ↦
          C.respond r sc (if r.1 = 0 then encodeVec enc samp else mv) }
    refine ⟨Csub, ?_⟩
    rw [P.runAgainst_eq_bind]; dsimp only [P, wrapSeqDescentBB]
    rw [PMF.bind_map]
    have hr0 : ∀ (sv : sub.VState) (sc₀ : C.State),
        P.runFrom fV D C 0 (none, sv) sc₀ =
          (iidSamples D m).bind fun samp ↦
            sub.runFrom (fV ∘ samp) unitPMF (Csub samp) 0 sv sc₀ := fun sv sc₀ ↦ by
      refine (P.runFrom_lt fV D C h0lt _ _).trans ?_
      dsimp only [P, wrapSeqDescentBB]
      simp only [↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_drawSamples, PMF.bind_bind,
        OracleProg.eval_ret, PMF.pure_bind]
      refine pmf_bind_congr _ fun samp _ ↦ ?_
      have h0s : 0 < sub.rounds := by rw [hsub.1]; omega
      refine Eq.trans ?_ (sub.runFrom_lt (fV ∘ samp) unitPMF (Csub samp) h0s sv sc₀).symm
      have hts : ∀ (sv₁ : sub.VState) (sc₁ : C.State),
          P.runFrom fV D C 1 (some samp, sv₁) sc₁ =
            sub.runFrom (fV ∘ samp) unitPMF (Csub samp) 1 sv₁ sc₁ := by
        intro sv₁ sc₁
        refine (htail_snd fV D C samp 1 le_rfl sv₁ sc₁).trans ?_
        have heq : ∀ idx, 1 ≤ idx → ∀ sv₂ sc₂,
            sub.runFrom (fV ∘ samp) unitPMF C idx sv₂ sc₂ =
              sub.runFrom (fV ∘ samp) unitPMF (Csub samp) idx sv₂ sc₂ := by
          intro idx
          induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
          | _ _ ih =>
            intro h1 sv₂ sc₂
            by_cases hlt : idx < sub.rounds
            · have hne0 : idx ≠ 0 := by omega
              refine (sub.runFrom_lt _ unitPMF C hlt _ _).trans
                (Eq.trans ?_ (sub.runFrom_lt _ unitPMF (Csub samp) hlt _ _).symm)
              dsimp only [Csub]; simp only [hne0, ↓reduceIte]
              exact pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
                ih _ (by omega) (idx + 1) rfl (by omega) _ _
            · exact (sub.runFrom_ge _ unitPMF C hlt _ _).trans
                (sub.runFrom_ge _ unitPMF (Csub samp) hlt _ _).symm
        exact heq 1 le_rfl sv₁ sc₁
      have hv0 : (sub.vSend ⟨0, h0s⟩ sv).eval (fV ∘ samp) unitPMF = PMF.pure ([], sv) := by
        dsimp only [sub]; rw [seqDescentFixed_vSend_zero rfl, OracleProg.eval_ret]
      have hresp0 : (Csub samp).respond ⟨0, h0s⟩ sc₀ [] =
          C.respond ⟨0, h0lt⟩ sc₀ (encodeVec enc samp) := rfl
      erw [hv0, PMF.pure_bind, hresp0]
      exact pmf_bind_congr _ fun resP _ ↦ hts _ resP.2
    refine (pmf_bind_congr _ fun sv _ ↦
      (pmf_bind_congr _ fun sc₀ _ ↦ hr0 sv sc₀).trans (PMF.bind_comm _ _ _)).trans
      (PMF.bind_comm _ _ _)

/-- Elementary logarithm bound `1 < log(12 / δ)` for `δ ∈ (0, 1 / 3)`. -/
theorem one_lt_log_twelve_div {δ : ℝ} (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) :
    1 < Real.log (12 / δ) := by
  have h12 : (36 : ℝ) < 12 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have he : Real.exp 1 < 12 / δ := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hge : (1 / 4 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by nlinarith
    nlinarith
  rwa [← Real.exp_lt_exp, Real.exp_log (by positivity)]

/-- **Protocol `Π_mis^BB`** (`corrupted_queries.tex:241-271`): black-box interactive proof of
proximity for certifying `μ_P = E_{X ~ D}[f_P(X)]` under bounded `(ρ, γ)`-mismatch, with sample size
`m = ⌈32 ln(12 / δ) / η²⌉₊`, query count `q = ⌈24 g ln(12 / δ) / η²⌉₊`, window slack `a = η / 8`,
threshold `g q / 2`, and randomized threshold leaf comparison `C_K`. -/
noncomputable def piMisBB {X : Type} [DecidableEq X] {ℓ : ℕ}
    (enc : X → List Bool) (dec : List Bool → Option X)
    {K : ℕ} (hK : 0 < K) (ρ γ σ ε_c ε_f δ : ℝ) :
    OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X :=
  let g := toleranceGap ε_c ε_f
  let η := mismatchEta ε_c ε_f ρ γ
  let m := ⌈32 * Real.log (12 / δ) / η ^ 2⌉₊
  let q := ⌈24 * g * Real.log (12 / δ) / η ^ 2⌉₊
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  wrapSeqDescentBB (ℓ := ℓ) enc dec m K q σ ε_c (η / 8) (g * (q : ℝ) / 2)
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp

/-- **Theorem 4.15 (Verification Under Bounded Evaluator Disagreement — Protocol `Π_mis^BB`)**
(`\label{thm:corrupted-query-upper-bound}`, `corrupted_queries.tex:227-395`): for every finite
domain `X` with `ℓ`-bit encoding, score resolution `K ≥ 1`, mismatch parameters `ρ, γ ∈ [0, 1]`,
tolerances `0 ≤ ε_c < ε_f ≤ 1` (`g = ε_f - ε_c`, `κ = ρ + (1 - ρ) γ`), `η = g - 2 κ > 0`, claimed
mean `σ ∈ [0, 1]` (indeed any `σ : ℝ`), and failure probability `δ ∈ (0, 1 / 3)`, `piMisBB` is a
`(δ, δ)`-error `(ε_c, ε_f)`-IPP (hence also a `(2/3, 1/3)`-IPP) achieving:
- verifier samples `m = ⌈32 ln(12 / δ) / η²⌉₊ = O(log(1 / δ) / η²)`,
- verifier queries `q = ⌈24 g ln(12 / δ) / η²⌉₊ = O(g log(1 / δ) / η²)`,
- prover samples `0` and prover distinct queries `≤ min(m, |X|)`,
- communication `m ℓ + ⌈log₂(K m + 1)⌉ + q ⌈log₂ m⌉ (1 + 2 ⌈log₂(K m + 1)⌉)` bits,
- round complexity `1 + q ⌈log₂ m⌉`. -/
theorem piMisBB_spec {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {enc : X → List Bool} {dec : List Bool → Option X}
    (hlen : ∀ x, (enc x).length = ℓ) (hdec : ∀ x, dec (enc x) = some x)
    {K : ℕ} (hK : 0 < K) {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ : ℝ) {ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hη : 0 < mismatchEta ε_c ε_f ρ γ) (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) :
    let g := toleranceGap ε_c ε_f
    let η := mismatchEta ε_c ε_f ρ γ
    let m := ⌈32 * Real.log (12 / δ) / η ^ 2⌉₊
    let q := ⌈24 * g * Real.log (12 / δ) / η ^ 2⌉₊
    let P := piMisBB (ℓ := ℓ) enc dec hK ρ γ σ ε_c ε_f δ
    IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P ∧
      IsMismatchBBIPP X K ρ γ σ ε_c ε_f P ∧
      P.rounds = 1 + q * Nat.clog 2 m ∧
      (∀ fV, P.VerifierSamplesAtMost fV m) ∧
      (∀ fV, P.VerifierQueriesAtMost fV q) ∧
      (∀ fV fP, P.ProverSamplesAtMost fV fP 0) ∧
      (∀ fV fP, P.ProverDistinctQueriesAtMost fV fP (min m (Fintype.card X))) ∧
      (∀ fV fP, P.CommBitsAtMost fV fP
        (m * ℓ + Nat.clog 2 (K * m + 1) +
          q * Nat.clog 2 m * (1 + 2 * Nat.clog 2 (K * m + 1)))) := by
  intro g η m q P
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let κ := mismatchKappa ρ γ
  have hκ0 : 0 ≤ κ := mismatchKappa_nonneg hρ0 hρ1 hγ0
  have hη_eq : η = g - 2 * κ := rfl
  have hη_le_g : η ≤ g := by linarith
  have hg_pos : 0 < g := toleranceGap_pos hε
  have hg_le1 : g ≤ 1 := toleranceGap_le_one hεc hεf
  have hlog : 1 < Real.log (12 / δ) := one_lt_log_twelve_div hδ0 hδ3
  have hη2_le1 : η ^ 2 ≤ 1 := by nlinarith
  have hm2 : 2 ≤ m := by
    have hge : 32 * Real.log (12 / δ) / η ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have h32 : (32 : ℝ) ≤ 32 * Real.log (12 / δ) / η ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hη)]; nlinarith
    exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
  have hm : 0 < m := by omega
  have hexp_δ12 : Real.exp (-Real.log (12 / δ)) = δ / 12 := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  have hexp_m : Real.exp (-2 * (m : ℝ) * (η / 8) ^ 2) ≤ δ / 12 := by
    have hm_ge := (div_le_iff₀ (sq_pos_of_pos hη)).mp (Nat.le_ceil _ :
      32 * Real.log (12 / δ) / η ^ 2 ≤ (m : ℝ))
    rw [← hexp_δ12]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hq_ge : 24 * g * Real.log (12 / δ) ≤ (q : ℝ) * η ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hη)).mp (Nat.le_ceil _)
  have hwrap := wrapSeqDescentBB_spec (ℓ := ℓ) hlen hdec q hm2 hK σ ε_c (η / 8) (g * (q : ℝ) / 2)
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp
  have hsub := seqDescentFixed_spec (q := q) hm2 hK σ ε_c (η / 8) (g * (q : ℝ) / 2)
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp
  have hleaf_eq : ∀ x y : ScoreGrid K,
      (((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (randScoreCmp x y)) true).toReal =
        |scoreVal x - scoreVal y| := fun x y ↦ by
    rw [pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply]
    exact randScoreCmp_prob_eq hK x y
  have hmain : IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P := by
    refine ⟨hεc, hε, hεf, fun inst hclose ↦ ?_, fun inst hfar C ↦ ?_⟩
    · -- Completeness (`|μ_P - σ| ≤ ε_c`): error ≤ δ/6 + δ/12 + δ/12 = δ/3 ≤ δ.
      have hkl := fixed_mismatch_mean_le hK hγ1 inst.hmis
      let μD := ∑ x : X, (inst.D x).toReal * |scoreVal (inst.fP x) - scoreVal (inst.fV x)|
      let E1 : Set (Fin m → X) :=
        {s | η / 8 < |(∑ j : Fin m, scoreVal (inst.fP (s j))) / (m : ℝ) -
          scoreMean inst.D inst.fP|}
      let E2 : Set (Fin m → X) :=
        {s | μD + η / 8 ≤ (∑ j : Fin m, |scoreVal (inst.fP (s j)) -
          scoreVal (inst.fV (s j))|) / (m : ℝ)}
      have hE1 : ((iidSamples inst.D m).toOuterMeasure E1).toReal ≤ δ / 6 :=
        (iidSamples_bounded_hoeffding_abs inst.D (fun x ↦ scoreVal (inst.fP x))
          (fun x ↦ scoreVal_mem_Icc hK _) hm (by positivity)).trans (by linarith)
      have hE2 : ((iidSamples inst.D m).toOuterMeasure E2).toReal ≤ δ / 12 :=
        (iidSamples_bounded_hoeffding_ge inst.D
          (fun x ↦ |scoreVal (inst.fP x) - scoreVal (inst.fV x)|)
          (fun x ↦ abs_scoreVal_sub_mem_Icc hK _ _) hm (by positivity)).trans hexp_m
      let Gset : Set (Fin m → X) := (E1 ∪ E2)ᶜ
      have hGc : ((iidSamples inst.D m).toOuterMeasure Gsetᶜ).toReal ≤ δ / 6 + δ / 12 := by
        rw [compl_compl]
        exact (pmf_prob_union_le _ E1 E2).trans (add_le_add hE1 hE2)
      -- On `Gset`, `|p̄ - σ| ≤ ε_c + η/8` and `d̄ ≤ κ + η/8 = g/2 - 3η/8`!
      have hgood : ∀ s ∈ (iidSamples inst.D m).support, s ∈ Gset →
          (((seqDescentFixed m K q σ ε_c (η / 8) (g * (q : ℝ) / 2)
              (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp).runAgainst
              (inst.fV ∘ s) unitPMF
              ((seqDescentFixed m K q σ ε_c (η / 8) (g * (q : ℝ) / 2)
                (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp).honestStrategy
                (inst.fP ∘ s) unitPMF)).toOuterMeasure {false}).toReal ≤ δ / 12 := by
        intro s _ hs
        have hn1 : ¬(s ∈ E1) := fun h ↦ hs (Or.inl h)
        have hn2 : ¬(s ∈ E2) := fun h ↦ hs (Or.inr h)
        simp only [E1, E2, Set.mem_ofPred_eq, not_lt, not_le] at hn1 hn2
        have hwin : |(∑ j : Fin m, scoreVal (inst.fP (s j))) / (m : ℝ) - σ| ≤ ε_c + η / 8 := by
          have hc : |scoreMean inst.D inst.fP - σ| ≤ ε_c := hclose
          set d1 := (∑ j : Fin m, scoreVal (inst.fP (s j))) / (m : ℝ) - scoreMean inst.D inst.fP
          set d2 := scoreMean inst.D inst.fP - σ
          rw [show (∑ j : Fin m, scoreVal (inst.fP (s j))) / (m : ℝ) - σ = d1 + d2 by ring]
          linarith [abs_add_le d1 d2]
        have hrate : (∑ j : Fin m, |scoreVal (inst.fP (s j)) - scoreVal (inst.fV (s j))|) /
            (m : ℝ) ≤ κ + η / 8 := by linarith [hkl.1]
        have hq_eq : (q : ℝ) * (κ + η / 8 + 3 * η / 8) ≤ g * (q : ℝ) / 2 := by
          have : η = g - 2 * κ := rfl; nlinarith
        have hacc := hsub.2.2.2.2.2.2.2.1 (inst.fV ∘ s) (inst.fP ∘ s)
          (p_hi := κ + η / 8) (τ := 3 * η / 8) (by positivity) (by positivity) hq_eq
          hwin (by simpa only [Function.comp_apply, hleaf_eq] using hrate)
        have hfalse : ∀ μ : PMF Bool, (μ.toOuterMeasure {false}).toReal = 1 - (μ true).toReal := by
          intro μ
          have : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
          rw [this, pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
        rw [hfalse]
        rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at hacc
        have htail_bd : Real.exp (-((q : ℝ) * (3 * η / 8) ^ 2) /
            (2 * (κ + η / 8 + 3 * η / 8 / 3))) ≤ δ / 12 := by
          rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
          have hden_pos : 0 < 2 * (κ + η / 8 + 3 * η / 8 / 3) := by positivity
          have hden_le : 2 * (κ + η / 8 + 3 * η / 8 / 3) ≤ g := by linarith
          have hlog_pos : 0 < Real.log (12 / δ) := by linarith
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
          calc Real.log (12 / δ) * (2 * (κ + η / 8 + 3 * η / 8 / 3))
              ≤ Real.log (12 / δ) * g := mul_le_mul_of_nonneg_left hden_le hlog_pos.le
            _ ≤ (q : ℝ) * (3 * η / 8) ^ 2 := by nlinarith
        linarith
      have hrej := pmf_bind_prob_le_split (iidSamples inst.D m) _ Gset {false} (by positivity) hgood
      rw [P.honestAcceptProb_eq_outerMeasure,
        show P.runAgainst inst.fV inst.D (P.honestStrategy inst.fP inst.D) = _ from
          hwrap.2.2.2.2.2.2.1 inst.D inst.fV inst.fP]
      have hc : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [hc, pmf_prob_compl]; linarith
    · -- Soundness (`|μ_P - σ| > ε_f`): error ≤ δ/6 + δ/12 = δ/4 ≤ δ.
      have hkl := (fixed_mismatch_mean_le hK hγ1 inst.hmis).2
      obtain ⟨Csub, hrun_eq⟩ := hwrap.2.2.2.2.2.2.2 inst.D inst.fV C
      let Ev : Set (Fin m → X) :=
        {s | η / 8 < |(∑ j : Fin m, scoreVal (inst.fV (s j))) / (m : ℝ) -
          scoreMean inst.D inst.fV|}
      have hEv : ((iidSamples inst.D m).toOuterMeasure Ev).toReal ≤ δ / 6 :=
        (iidSamples_bounded_hoeffding_abs inst.D (fun x ↦ scoreVal (inst.fV x))
          (fun x ↦ scoreVal_mem_Icc hK _) hm (by positivity)).trans (by linarith)
      have hgood : ∀ s ∈ (iidSamples inst.D m).support, s ∈ Evᶜ →
          (((seqDescentFixed m K q σ ε_c (η / 8) (g * (q : ℝ) / 2)
              (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp).runAgainst
              (inst.fV ∘ s) unitPMF (Csub s)).toOuterMeasure {true}).toReal ≤ δ / 12 := by
        intro s _ hs
        have hnv : |(∑ j : Fin m, scoreVal (inst.fV (s j))) / (m : ℝ) -
            scoreMean inst.D inst.fV| ≤ η / 8 := not_lt.mp hs
        rw [← pmf_bool_true_eq_outerMeasure]
        set p_lo := g / 2 + η / 4
        have hsnd := hsub.2.2.2.2.2.2.2.2 (inst.fV ∘ s) id (p_lo := p_lo) (τ := η / 4)
          le_rfl le_rfl (fun _ _ _ hxy _ ↦ hxy) (fun _ _ _ _ _ _ _ ↦ le_rfl)
          (fun x y ↦ (hleaf_eq x y).ge) (by dsimp [p_lo]; positivity) (by positivity)
          (by dsimp [p_lo]; linarith) (by dsimp [p_lo]; linarith)
          (fun W _ hpass ↦ by
            dsimp only [id, Function.comp_apply, p_lo]
            have hf : ε_f < |scoreMean inst.D inst.fP - σ| := hfar
            have hg_def : g = ε_f - ε_c := rfl
            set a1 := scoreMean inst.D inst.fP - scoreMean inst.D inst.fV
            set a2 := (∑ j, scoreVal (inst.fV (s j))) / (m : ℝ) - scoreMean inst.D inst.fV
            set a3 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j, scoreVal (inst.fV (s j))) / (m : ℝ)
            set a4 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) - σ
            rw [show scoreMean inst.D inst.fP - σ = ((a1 - a2) - a3) + a4 by ring] at hf
            linarith [abs_add_le ((a1 - a2) - a3) a4, abs_sub (a1 - a2) a3, abs_sub a1 a2])
          (Csub s)
        refine hsnd.trans ?_
        rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
        have h2p_pos : 0 < 2 * p_lo := by dsimp [p_lo]; positivity
        have h2p_le : 2 * p_lo ≤ 3 * g / 2 := by dsimp [p_lo]; linarith
        have hlog_pos : 0 < Real.log (12 / δ) := by linarith
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ h2p_pos]
        calc Real.log (12 / δ) * (2 * p_lo)
            ≤ Real.log (12 / δ) * (3 * g / 2) := mul_le_mul_of_nonneg_left h2p_le hlog_pos.le
          _ ≤ (q : ℝ) * (η / 4) ^ 2 := by nlinarith
      have hsp := pmf_bind_prob_le_split (iidSamples inst.D m) _ Evᶜ {true} (by positivity) hgood
      rw [compl_compl] at hsp
      rw [P.acceptProbAgainst_eq_outerMeasure, show P.runAgainst inst.fV inst.D C = _ from hrun_eq]
      linarith
  have hipp : IsMismatchBBIPP X K ρ γ σ ε_c ε_f P :=
    ⟨hεc, hε, hεf, fun inst hc ↦ by linarith [hmain.2.2.2.1 inst hc],
      fun inst hf C ↦ (hmain.2.2.2.2 inst hf C).trans hδ3.le⟩
  exact ⟨hmain, hipp, hwrap.1, hwrap.2.1, hwrap.2.2.1, hwrap.2.2.2.1, hwrap.2.2.2.2.1,
    hwrap.2.2.2.2.2.1⟩

/-- **Corollary 4.16 (Fixed-Fraction Mismatch Regime)**
(`\label{cor:corrupted-query-fixed-fraction}`,
`corrupted_queries.tex:400-411`): if `κ ≤ c · g` for a constant `c ∈ [0, 1 / 2)`, then
`η ≥ (1 - 2 c) g > 0`, and `piMisBB` is a `(δ, δ)`-error `(ε_c, ε_f)`-IPP with sample complexity
`m ≤ 32 ln(12 / δ) / ((1 - 2 c)² g²) + 1 = O(log(1 / δ) / g²)` and verifier query complexity
`q ≤ 24 ln(12 / δ) / ((1 - 2 c)² g) + 1 = O(log(1 / δ) / g)`. -/
theorem piMisBB_fixed_fraction {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {enc : X → List Bool} {dec : List Bool → Option X}
    (hlen : ∀ x, (enc x).length = ℓ) (hdec : ∀ x, dec (enc x) = some x)
    {K : ℕ} (hK : 0 < K) {ρ γ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (_hc0 : 0 ≤ c) (hc : c < 1 / 2) (σ : ℝ) {ε_c ε_f δ : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hκ : mismatchKappa ρ γ ≤ c * toleranceGap ε_c ε_f)
    (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) :
    let g := toleranceGap ε_c ε_f
    let η := mismatchEta ε_c ε_f ρ γ
    let m := ⌈32 * Real.log (12 / δ) / η ^ 2⌉₊
    let q := ⌈24 * g * Real.log (12 / δ) / η ^ 2⌉₊
    let P := piMisBB (ℓ := ℓ) enc dec hK ρ γ σ ε_c ε_f δ
    (1 - 2 * c) * g ≤ η ∧
      IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P ∧
      (m : ℝ) ≤ 32 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g ^ 2) + 1 ∧
      (q : ℝ) ≤ 24 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g) + 1 ∧
      (∀ fV, P.VerifierSamplesAtMost fV m) ∧
      (∀ fV, P.VerifierQueriesAtMost fV q) := by
  intro g η m q P
  have hg : 0 < g := toleranceGap_pos hε
  have h12c : 0 < 1 - 2 * c := by linarith
  have hη_ge : (1 - 2 * c) * g ≤ η := by
    have := mismatchEta_add_two_mul_kappa ε_c ε_f ρ γ
    dsimp only [g, η] at *; nlinarith
  have hη_pos : 0 < η := lt_of_lt_of_le (mul_pos h12c hg) hη_ge
  have hsq : (1 - 2 * c) ^ 2 * g ^ 2 ≤ η ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hη_ge 2
  have hlog : 0 < Real.log (12 / δ) := lt_trans zero_lt_one (one_lt_log_twelve_div hδ0 hδ3)
  have hspec := piMisBB_spec hlen hdec hK hρ0 hρ1 hγ0 hγ1 σ hεc hε hεf hη_pos hδ0 hδ3
  have hm_bd : (m : ℝ) ≤ 32 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g ^ 2) + 1 := by
    have h1 : (m : ℝ) ≤ 32 * Real.log (12 / δ) / η ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 32 * Real.log (12 / δ) / η ^ 2 ≤
        32 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    linarith
  have hq_bd : (q : ℝ) ≤ 24 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g) + 1 := by
    have h1 : (q : ℝ) ≤ 24 * g * Real.log (12 / δ) / η ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 24 * g * Real.log (12 / δ) / η ^ 2 ≤
        24 * g * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    have h3 : 24 * g * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g ^ 2) =
        24 * Real.log (12 / δ) / ((1 - 2 * c) ^ 2 * g) := by
      have : g ≠ 0 := hg.ne'; have : 1 - 2 * c ≠ 0 := h12c.ne'; field_simp
    linarith
  exact ⟨hη_ge, hspec.1, hm_bd, hq_bd, hspec.2.2.2.1, hspec.2.2.2.2.1⟩

/-- **Protocol `Π_band^BB`** (`banded_protocol.tex:77-105`, Appendix A & Remark 4.17): banded
black-box verification protocol under `(ρ, γ)`-mismatch replacing `C_K` with the deterministic
threshold flag `1[|a - b| > γ]`, with `m = ⌈32 ln(12 / δ) / η²⌉₊`,
`q_b = ⌈64 (ρ + η) ln(12 / δ) / η²⌉₊`, and acceptance threshold `(ρ + η / 2) q_b`. -/
noncomputable def piBandBB {X : Type} [DecidableEq X] {ℓ : ℕ}
    (enc : X → List Bool) (dec : List Bool → Option X)
    (K : ℕ) (ρ γ σ ε_c ε_f δ : ℝ) :
    OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X :=
  let η := mismatchEta ε_c ε_f ρ γ
  let m := ⌈32 * Real.log (12 / δ) / η ^ 2⌉₊
  let qb := ⌈64 * (ρ + η) * Real.log (12 / δ) / η ^ 2⌉₊
  wrapSeqDescentBB (ℓ := ℓ) enc dec m K qb σ ε_c (η / 8) ((ρ + η / 2) * (qb : ℝ))
    unitPMF (fun x y _ ↦ decide (γ < |scoreVal x - scoreVal y|))

/-- **Theorem A.2 (Banded Verification Under Evaluator Disagreement — Protocol `Π_band^BB`)**
(`\label{thm:band-upper-bound}`, `banded_protocol.tex:63-220`, and **Remark 4.17**,
`corrupted_queries.tex:413-436`): under the exact hypotheses of Theorem 4.15, `piBandBB` is a
`(δ, δ)`-error `(ε_c, ε_f)`-IPP (hence also a `(2/3, 1/3)`-IPP) refining verifier query complexity
from `O(g log(1 / δ) / η²)` to `q_b = ⌈64 (ρ + η) ln(12 / δ) / η²⌉₊ = O((ρ + η) log(1 / δ) / η²)`,
with `s_V = ⌈32 ln(12 / δ) / η²⌉₊`, `q_P ≤ min(m, |X|)`, `1 + q_b ⌈log₂ m⌉` rounds, and
`m ℓ + ⌈log₂(K m + 1)⌉ + q_b ⌈log₂ m⌉ (1 + 2 ⌈log₂(K m + 1)⌉)` bits of communication. -/
theorem piBandBB_spec {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {enc : X → List Bool} {dec : List Bool → Option X}
    (hlen : ∀ x, (enc x).length = ℓ) (hdec : ∀ x, dec (enc x) = some x)
    {K : ℕ} (hK : 0 < K) {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ : ℝ) {ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hη : 0 < mismatchEta ε_c ε_f ρ γ) (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) :
    let η := mismatchEta ε_c ε_f ρ γ
    let m := ⌈32 * Real.log (12 / δ) / η ^ 2⌉₊
    let qb := ⌈64 * (ρ + η) * Real.log (12 / δ) / η ^ 2⌉₊
    let P := piBandBB (ℓ := ℓ) enc dec K ρ γ σ ε_c ε_f δ
    IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P ∧
      IsMismatchBBIPP X K ρ γ σ ε_c ε_f P ∧
      P.rounds = 1 + qb * Nat.clog 2 m ∧
      (∀ fV, P.VerifierSamplesAtMost fV m) ∧
      (∀ fV, P.VerifierQueriesAtMost fV qb) ∧
      (∀ fV fP, P.ProverSamplesAtMost fV fP 0) ∧
      (∀ fV fP, P.ProverDistinctQueriesAtMost fV fP (min m (Fintype.card X))) ∧
      (∀ fV fP, P.CommBitsAtMost fV fP
        (m * ℓ + Nat.clog 2 (K * m + 1) +
          qb * Nat.clog 2 m * (1 + 2 * Nat.clog 2 (K * m + 1)))) := by
  intro η m qb P
  let g := toleranceGap ε_c ε_f
  let κ := mismatchKappa ρ γ
  obtain ⟨hg_le1, _, _, hγ_half, h1γ_half, hρη_le_g⟩ :=
    mismatchEta_pos_bounds hεc hεf hρ0 hρ1 hγ0 hη
  have h1γ : 0 < 1 - γ := by linarith
  have hη_le1 : η ≤ 1 := by linarith
  have hlog : 1 < Real.log (12 / δ) := one_lt_log_twelve_div hδ0 hδ3
  have hm2 : 2 ≤ m := by
    have hge : 32 * Real.log (12 / δ) / η ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have h32 : (32 : ℝ) ≤ 32 * Real.log (12 / δ) / η ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hη)]; nlinarith [show η ^ 2 ≤ 1 by nlinarith]
    exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
  have hm : 0 < m := by omega
  have hexp_δ12 : Real.exp (-Real.log (12 / δ)) = δ / 12 := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  have hexp_m : Real.exp (-2 * (m : ℝ) * (η / 8) ^ 2) ≤ δ / 12 := by
    have hm_ge := (div_le_iff₀ (sq_pos_of_pos hη)).mp
      (Nat.le_ceil _ : 32 * Real.log (12 / δ) / η ^ 2 ≤ (m : ℝ))
    rw [← hexp_δ12]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hqb_ge : 64 * (ρ + η) * Real.log (12 / δ) ≤ (qb : ℝ) * η ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hη)).mp (Nat.le_ceil _)
  let bandCmp : ScoreGrid K → ScoreGrid K → PUnit → Bool :=
    fun x y _ ↦ decide (γ < |scoreVal x - scoreVal y|)
  have hwrap := wrapSeqDescentBB_spec (ℓ := ℓ) hlen hdec qb hm2 hK σ ε_c (η / 8)
    ((ρ + η / 2) * (qb : ℝ)) unitPMF bandCmp
  have hsub := seqDescentFixed_spec (q := qb) hm2 hK σ ε_c (η / 8) ((ρ + η / 2) * (qb : ℝ))
    unitPMF bandCmp
  have hband_flag : ∀ x y : ScoreGrid K,
      ((unitPMF.map (bandCmp x y)) true).toReal =
        if γ < |scoreVal x - scoreVal y| then 1 else 0 := fun x y ↦ by
    have hpf : (PMF.pure false true : ℝ≥0∞) = 0 := by simp [PMF.pure_apply]
    rw [unitPMF_map]; dsimp only [bandCmp]
    by_cases hgt : γ < |scoreVal x - scoreVal y|
    · rw [decide_eq_true hgt, PMF.pure_apply_self, ENNReal.toReal_one,
        ite_eq_left_iff.mpr fun hn ↦ absurd hgt hn]
    · rw [decide_eq_false hgt, hpf, ENNReal.toReal_zero,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt]
  let ϕ : ℝ → ℝ := fun x ↦ max (x - γ) 0 / (1 - γ)
  have hmain : IsMismatchBBIPPWithErrors X K ρ γ σ ε_c ε_f δ δ P := by
    refine ⟨hεc, hε, hεf, fun inst hclose ↦ ?_, fun inst hfar C ↦ ?_⟩
    · -- Completeness: `V_γ = {x | γ < |f_P(x) - f_V(x)|} ⊆ B ⇒ D(V_γ) ≤ ρ`.
      classical
      let viol : X → ℝ := fun x ↦ if γ < |scoreVal (inst.fP x) - scoreVal (inst.fV x)| then 1 else 0
      have hviol_mean : ∑ x : X, (inst.D x).toReal * viol x ≤ ρ := by
        obtain ⟨B, hDB, hoff⟩ := inst.hmis
        have hsubB : {x : X | γ < |scoreVal (inst.fP x) - scoreVal (inst.fV x)|} ⊆ B :=
          fun x hx ↦ by_contra fun hnB ↦ not_le_of_gt hx (hoff x hnB)
        have hpr := pmf_prob_eq_sum inst.D
          {x : X | γ < |scoreVal (inst.fP x) - scoreVal (inst.fV x)|}
        simp only [Set.mem_ofPred_eq] at hpr
        exact (show _ = _ from hpr.symm).trans_le ((pmf_prob_mono inst.D hsubB).trans hDB)
      let E1 : Set (Fin m → X) :=
        {s | η / 8 < |(∑ j : Fin m, scoreVal (inst.fP (s j))) / (m : ℝ) -
          scoreMean inst.D inst.fP|}
      let E2 : Set (Fin m → X) :=
        {s | (∑ x, (inst.D x).toReal * viol x) + η / 8 ≤ (∑ j : Fin m, viol (s j)) / (m : ℝ)}
      have hE1 : ((iidSamples inst.D m).toOuterMeasure E1).toReal ≤ δ / 6 :=
        (iidSamples_bounded_hoeffding_abs inst.D (fun x ↦ scoreVal (inst.fP x))
          (fun x ↦ scoreVal_mem_Icc hK _) hm (by positivity)).trans (by linarith)
      have hE2 : ((iidSamples inst.D m).toOuterMeasure E2).toReal ≤ δ / 12 :=
        (iidSamples_bounded_hoeffding_ge inst.D viol
          (fun x ↦ by dsimp [viol]; split_ifs <;> constructor <;> norm_num)
          hm (by positivity)).trans hexp_m
      let Gset : Set (Fin m → X) := (E1 ∪ E2)ᶜ
      have hGc : ((iidSamples inst.D m).toOuterMeasure Gsetᶜ).toReal ≤ δ / 6 + δ / 12 := by
        rw [compl_compl]; exact (pmf_prob_union_le _ E1 E2).trans (add_le_add hE1 hE2)
      have hgood : ∀ s ∈ (iidSamples inst.D m).support, s ∈ Gset →
          (((seqDescentFixed m K qb σ ε_c (η / 8) ((ρ + η / 2) * (qb : ℝ))
              unitPMF bandCmp).runAgainst (inst.fV ∘ s) unitPMF
              ((seqDescentFixed m K qb σ ε_c (η / 8) ((ρ + η / 2) * (qb : ℝ))
                unitPMF bandCmp).honestStrategy (inst.fP ∘ s) unitPMF)).toOuterMeasure
            {false}).toReal ≤ δ / 12 := by
        intro s _ hs
        have hn1 : |(∑ j, scoreVal (inst.fP (s j))) / (m : ℝ) - scoreMean inst.D inst.fP| ≤
            η / 8 := not_lt.mp fun h ↦ hs (Or.inl h)
        have hn2 : (∑ j, viol (s j)) / (m : ℝ) < (∑ x, (inst.D x).toReal * viol x) + η / 8 :=
          not_le.mp fun h ↦ hs (Or.inr h)
        have hwin : |(∑ j, scoreVal (inst.fP (s j))) / (m : ℝ) - σ| ≤ ε_c + η / 8 := by
          have hc : |scoreMean inst.D inst.fP - σ| ≤ ε_c := hclose
          set d1 := (∑ j, scoreVal (inst.fP (s j))) / (m : ℝ) - scoreMean inst.D inst.fP
          set d2 := scoreMean inst.D inst.fP - σ
          rw [show (∑ j, scoreVal (inst.fP (s j))) / (m : ℝ) - σ = d1 + d2 by ring]
          linarith [abs_add_le d1 d2]
        have hacc := hsub.2.2.2.2.2.2.2.1 (inst.fV ∘ s) (inst.fP ∘ s)
          (p_hi := ρ + η / 8) (τ := 3 * η / 8) (by positivity) (by positivity)
          (by linarith) hwin
          (by simpa only [Function.comp_apply, hband_flag, viol] using
            (show (∑ j, viol (s j)) / (m : ℝ) ≤ ρ + η / 8 by linarith))
        have hfalse : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
        rw [hfalse, pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
        rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at hacc
        have htail_bd : Real.exp (-((qb : ℝ) * (3 * η / 8) ^ 2) /
            (2 * (ρ + η / 8 + 3 * η / 8 / 3))) ≤ δ / 12 := by
          rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
          have hdp : 0 < 2 * (ρ + η / 8 + 3 * η / 8 / 3) := by positivity
          have hdl : 2 * (ρ + η / 8 + 3 * η / 8 / 3) ≤ 2 * (ρ + η) := by linarith
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdp]
          calc Real.log (12 / δ) * (2 * (ρ + η / 8 + 3 * η / 8 / 3))
              ≤ Real.log (12 / δ) * (2 * (ρ + η)) :=
                mul_le_mul_of_nonneg_left hdl (by linarith)
            _ ≤ (qb : ℝ) * (3 * η / 8) ^ 2 := by nlinarith
        linarith
      have hrej := pmf_bind_prob_le_split (iidSamples inst.D m) _ Gset {false} (by positivity) hgood
      rw [P.honestAcceptProb_eq_outerMeasure,
        show P.runAgainst inst.fV inst.D (P.honestStrategy inst.fP inst.D) = _ from
          hwrap.2.2.2.2.2.2.1 inst.D inst.fV inst.fP,
        show ({true} : Set Bool) = ({false} : Set Bool)ᶜ by ext b; cases b <;> simp,
        pmf_prob_compl]
      linarith
    · -- Soundness via Lemma A.1 (`ϕ x = max(x - γ, 0) / (1 - γ)`), `p_lo = ρ + 3 η / 4`!
      have hkl := (fixed_mismatch_mean_le hK hγ1 inst.hmis).2
      obtain ⟨Csub, hrun_eq⟩ := hwrap.2.2.2.2.2.2.2 inst.D inst.fV C
      let Ev : Set (Fin m → X) :=
        {s | η / 8 < |(∑ j, scoreVal (inst.fV (s j))) / (m : ℝ) - scoreMean inst.D inst.fV|}
      have hEv : ((iidSamples inst.D m).toOuterMeasure Ev).toReal ≤ δ / 6 :=
        (iidSamples_bounded_hoeffding_abs inst.D (fun x ↦ scoreVal (inst.fV x))
          (fun x ↦ scoreVal_mem_Icc hK _) hm (by positivity)).trans (by linarith)
      have hgood : ∀ s ∈ (iidSamples inst.D m).support, s ∈ Evᶜ →
          (((seqDescentFixed m K qb σ ε_c (η / 8) ((ρ + η / 2) * (qb : ℝ))
              unitPMF bandCmp).runAgainst (inst.fV ∘ s) unitPMF (Csub s)).toOuterMeasure
            {true}).toReal ≤ δ / 12 := by
        intro s _ hs
        have hnv : |(∑ j, scoreVal (inst.fV (s j))) / (m : ℝ) - scoreMean inst.D inst.fV| ≤
            η / 8 := not_lt.mp hs
        rw [← pmf_bool_true_eq_outerMeasure]
        have hsnd := hsub.2.2.2.2.2.2.2.2 (inst.fV ∘ s) ϕ (p_lo := ρ + 3 * η / 4) (τ := η / 4)
          (by dsimp [ϕ]; rw [max_eq_right (by linarith), zero_div])
          (by dsimp [ϕ]; rw [max_eq_left h1γ.le, div_self h1γ.ne'])
          (fun _ _ _ hxy _ ↦ div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) h1γ.le)
          (fun x y α _ _ hα0 hα1 ↦ by
            dsimp only [ϕ]; rw [div_le_iff₀ h1γ]
            have : (α * (max (x - γ) 0 / (1 - γ)) +
                (1 - α) * (max (y - γ) 0 / (1 - γ))) * (1 - γ) =
                α * max (x - γ) 0 + (1 - α) * max (y - γ) 0 := by field_simp
            rw [this]
            refine max_le ?_ (add_nonneg (mul_nonneg hα0 (le_max_right _ _))
              (mul_nonneg (by linarith) (le_max_right _ _)))
            linarith [mul_le_mul_of_nonneg_left (le_max_left (x - γ) 0) hα0,
              mul_le_mul_of_nonneg_left (le_max_left (y - γ) 0) (show 0 ≤ 1 - α by linarith)])
          (fun x y ↦ by
            rw [hband_flag]; dsimp only [ϕ]
            split_ifs with hgt
            · rw [div_le_one h1γ]
              exact max_le (by linarith [(abs_scoreVal_sub_mem_Icc hK x y).2]) h1γ.le
            · rw [max_eq_right (by linarith), zero_div])
          (by positivity) (by positivity) (by linarith) (by linarith)
          (fun W _ hpass ↦ by
            dsimp only [ϕ, Function.comp_apply]
            have hf : ε_f < |scoreMean inst.D inst.fP - σ| := hfar
            have hdiff : g - κ - η / 4 <
                |(W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j, scoreVal (inst.fV (s j))) / (m : ℝ)| := by
              have : g = ε_f - ε_c := rfl
              set a1 := scoreMean inst.D inst.fP - scoreMean inst.D inst.fV
              set a2 := (∑ j, scoreVal (inst.fV (s j))) / (m : ℝ) - scoreMean inst.D inst.fV
              set a3 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) - (∑ j, scoreVal (inst.fV (s j))) / (m : ℝ)
              set a4 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) - σ
              rw [show scoreMean inst.D inst.fP - σ = ((a1 - a2) - a3) + a4 by ring] at hf
              linarith [abs_add_le ((a1 - a2) - a3) a4, abs_sub (a1 - a2) a3, abs_sub a1 a2]
            have halg : g - κ - η / 4 - γ = ρ * (1 - γ) + 3 * η / 4 := by
              change g - (ρ + (1 - ρ) * γ) - η / 4 - γ = _
              have : η = g - 2 * (ρ + (1 - ρ) * γ) := rfl
              linarith
            rw [le_div_iff₀ h1γ]
            refine le_trans ?_ (le_max_left _ _)
            nlinarith)
          (Csub s)
        refine hsnd.trans ?_
        rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
        have hdp : 0 < 2 * (ρ + 3 * η / 4) := by positivity
        have hdl : 2 * (ρ + 3 * η / 4) ≤ 2 * (ρ + η) := by linarith
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdp]
        calc Real.log (12 / δ) * (2 * (ρ + 3 * η / 4))
            ≤ Real.log (12 / δ) * (2 * (ρ + η)) := mul_le_mul_of_nonneg_left hdl (by linarith)
          _ ≤ (qb : ℝ) * (η / 4) ^ 2 := by nlinarith
      have hsp := pmf_bind_prob_le_split (iidSamples inst.D m) _ Evᶜ {true} (by positivity) hgood
      rw [compl_compl] at hsp
      rw [P.acceptProbAgainst_eq_outerMeasure, show P.runAgainst inst.fV inst.D C = _ from hrun_eq]
      linarith
  have hipp : IsMismatchBBIPP X K ρ γ σ ε_c ε_f P :=
    ⟨hεc, hε, hεf, fun inst hc ↦ by linarith [hmain.2.2.2.1 inst hc],
      fun inst hf C ↦ (hmain.2.2.2.2 inst hf C).trans hδ3.le⟩
  exact ⟨hmain, hipp, hwrap.1, hwrap.2.1, hwrap.2.2.1, hwrap.2.2.2.1, hwrap.2.2.2.2.1,
    hwrap.2.2.2.2.2.1⟩

end Papers.arxiv_2609_32007
