module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "HFIPay:
   Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers",
   arXiv:2603.26970, https://arxiv.org/abs/2603.26970. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Papers.arxiv_2603_26970.Defs
public import Papers.arxiv_2603_26970.PrivacyG1
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Transcript
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# HFIPay Pre-Claim Address Unlinkability (G2) in the Random Oracle Model

Companion to `Papers.arxiv_2603_26970.PrivacyG2` proving Proposition 5.2 (`prop:unlink`,
`main.tex:779-792`) in the Random Oracle Model against adaptive `q`-query observers with explicit
concrete bounds in both the handle bit-length `κ` and the intent identifier bit-length `λ`.

## Main definitions

* `Papers.arxiv_2603_26970.G2RomObserver`, `g2RomSameBranch`, `g2RomDiffBranch`,
  `g2RomIdealGame`, `g2RomChallengeGame`, `g2RomAdvantage`: adaptive Random Oracle Model G2
  bit-guessing experiment and advantage $|\Pr[b' = b] - 1/2|$.

## Main results

* `Papers.arxiv_2603_26970.g2RomAdvantage_le`: concrete bound
  `2 * g2RomAdvantage ≤ 3 * q / |Handle| + 2 / |IntentId|`.
* `Papers.arxiv_2603_26970.g2RomAdvantage_negligible`: asymptotic `Cslib.Crypto.Negligible`
  G2 unlinkability in `min(λ, κ)` (`main.tex:784`) for any polynomially query-bounded observer.
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- Type of an adaptive Random Oracle observer in the G2 unlinkability challenge. -/
abbrev G2RomObserver (Handle IntentId Digest : Type) :=
  IntentId → List Byte → Digest → PublicMetadata →
  IntentId → List Byte → Digest → PublicMetadata →
  OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool

/-- Same-recipient ROM branch (`b = 0`): sample one uniform hidden handle `u` and two uniform
`intentId`s `id₁, id₂`; answer `H(u, id₁)` and `H(u, id₂)` consistently via lazy `memoize` on the
initial empty cache, then run the adaptive RO observer `obs` against the resulting cache. -/
noncomputable def g2RomSameBranch {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest) : Game :=
  let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  (PMF.uniformOfFintype Handle).bind fun u =>
    (PMF.uniformOfFintype IntentId).bind fun id₁ =>
      (PMF.uniformOfFintype IntentId).bind fun id₂ =>
        (PMF.uniformOfFintype Digest).bind fun rho₁ =>
          if id₂ = id₁ then
            ((OracleComp.interpret (memoize dist)
              (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u, id₁), rho₁)]).map Prod.fst
          else
            (PMF.uniformOfFintype Digest).bind fun rho₂ =>
              ((OracleComp.interpret (memoize dist)
                (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                [((u, id₂), rho₂), ((u, id₁), rho₁)]).map Prod.fst

/-- Different-recipient ROM branch (`b = 1`): sample two independent uniform hidden handles
`u₁, u₂` and two uniform `intentId`s `id₁, id₂`; answer `H(u₁, id₁)` and `H(u₂, id₂)` consistently
via lazy `memoize`, then run `obs` against the resulting cache. -/
noncomputable def g2RomDiffBranch {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest) : Game :=
  let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  (PMF.uniformOfFintype Handle).bind fun u₁ =>
    (PMF.uniformOfFintype Handle).bind fun u₂ =>
      (PMF.uniformOfFintype IntentId).bind fun id₁ =>
        (PMF.uniformOfFintype IntentId).bind fun id₂ =>
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            if (u₂, id₂) = (u₁, id₁) then
              ((OracleComp.interpret (memoize dist)
                (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u₁, id₁), rho₁)]).map Prod.fst
            else
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                  [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst

/-- Ideal empty-cache ROM G2 game with independent uniform `(ρ₁, ρ₂)` and empty oracle cache. -/
noncomputable def g2RomIdealGame {Handle IntentId Digest : Type}
    [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest) : Game :=
  let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  (PMF.uniformOfFintype IntentId).bind fun id₁ =>
    (PMF.uniformOfFintype IntentId).bind fun id₂ =>
      (PMF.uniformOfFintype Digest).bind fun rho₁ =>
        (PMF.uniformOfFintype Digest).bind fun rho₂ =>
          ((OracleComp.interpret (memoize dist)
            (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
              id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run []).map Prod.fst

/-- Bit-guessing Random Oracle Model G2 challenge (`main.tex:765-785`). -/
noncomputable def g2RomChallengeGame {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      g2RomDiffBranch deriveAddr m₁ m₂ obs
    else
      g2RomSameBranch deriveAddr m₁ m₂ obs).map (· == b)

/-- Guessing advantage in the Random Oracle Model G2 challenge. -/
noncomputable def g2RomAdvantage {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest) : ℝ≥0 :=
  Game.guessingAdvantage (g2RomChallengeGame deriveAddr m₁ m₂ obs)

private def overlayCache {Query Value : Type} [BEq Query]
    (patch : List (Query × Value))
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    RandomOracle.Cache (fun _ : Query => Value) :=
  fun q => match patch.lookup q with
    | some v => some v
    | none => cache q

private noncomputable def replacePatchAnswer {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (patch : List (Query × Value)) (q : Query) :
    StateT (RandomOracle.Cache (fun _ : Query => Value)) PMF Value :=
  fun cache =>
    match patch.lookup q with
    | some v => PMF.pure (v, cache)
    | none => RandomOracle.answer dist q cache

private theorem replacePatchAnswer_map {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (patch : List (Query × Value))
    (q : Query) (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    (replacePatchAnswer dist patch q cache).map
        (fun out => (out.1, overlayCache patch out.2)) =
      RandomOracle.answer dist q (overlayCache patch cache) := by
  unfold replacePatchAnswer
  cases hlu : patch.lookup q with
  | some v =>
    simp [overlayCache, hlu, RandomOracle.answer]
  | none =>
    simp only [RandomOracle.answer, overlayCache, hlu]
    cases hcq : cache q with
    | some v => simp
    | none =>
      simp only [PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.map · (dist q)) (funext fun w => ?_)
      refine Prod.ext rfl (funext fun q' => ?_)
      simp only [overlayCache]
      by_cases hq' : q' = q
      · subst hq'
        simp [hlu]
      · cases hlu' : patch.lookup q' <;> simp [overlayCache, hlu', Function.update_of_ne hq']

private theorem replacePatchAnswer_untilBad {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (patch : List (Query × Value)) :
    OracleComp.IdenticalUntilBad
      (OracleComp.withTranscript (replacePatchAnswer dist patch))
      (OracleComp.withTranscript (RandomOracle.answer dist))
      (fun st => ∃ entry ∈ st.2, (patch.lookup entry.1).isSome) where
  agree q st _ reply next hgood := by
    cases hlu : patch.lookup q with
    | some v =>
      suffices ∀ h : Query → StateT (RandomOracle.Cache (fun _ : Query => Value)) PMF Value,
          OracleComp.withTranscript h q st (reply, next) = 0 by rw [this, this]
      intro h
      by_contra hnz
      obtain ⟨⟨_, _⟩, _, ⟨⟩⟩ :=
        (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hnz)
      exact hgood ⟨⟨q, reply⟩, List.mem_cons_self, by simp [hlu]⟩
    | none =>
      simp only [OracleComp.withTranscript, replacePatchAnswer, hlu]
  absorb_first q st hs out hout := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    obtain ⟨entry, he, ht⟩ := hs
    exact ⟨entry, List.mem_cons_of_mem _ he, ht⟩
  absorb_second q st hs out hout := by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    obtain ⟨entry, he, ht⟩ := hs
    exact ⟨entry, List.mem_cons_of_mem _ he, ht⟩

private theorem closeTo_run_interpret_memoize_patch {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (patch : List (Query × Value))
    (prog : OracleComp (fun _ : Query => Value) α) :
    CloseTo
      (((OracleComp.interpret (memoize dist) prog).run patch).map Prod.fst)
      (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst)
      (((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run
        ([], [])).toOuterMeasure {out | ∃ entry ∈ out.2.2, (patch.lookup entry.1).isSome}) := by
  let emptyC : RandomOracle.Cache (fun _ : Query => Value) := RandomOracle.ofList []
  have hPatchEq : overlayCache patch emptyC = RandomOracle.ofList patch := by
    funext q
    simp only [overlayCache, emptyC, RandomOracle.ofList, List.lookup_nil]
    cases patch.lookup q <;> rfl
  have h1 := ((replacePatchAnswer_untilBad dist patch).closeTo_run prog (emptyC, [])).map Prod.fst
  rw [(replacePatchAnswer_untilBad dist patch).bad_eq] at h1
  have hrep :
      ((OracleComp.interpret (replacePatchAnswer dist patch) prog).run emptyC).map
          (fun out => (out.1, overlayCache patch out.2)) =
        (OracleComp.interpret (RandomOracle.answer dist) prog).run (overlayCache patch emptyC) :=
    OracleComp.run_interpret_map_state (replacePatchAnswer dist patch) (RandomOracle.answer dist)
      (overlayCache patch) (replacePatchAnswer_map dist patch) prog emptyC
  have hl1 :
      (((OracleComp.interpret (OracleComp.withTranscript (replacePatchAnswer dist patch)) prog).run
        (emptyC, [])).map Prod.fst) =
      (((OracleComp.interpret (memoize dist) prog).run patch).map Prod.fst) := by
    have ht := congrArg (PMF.map Prod.fst)
      (OracleComp.run_interpret_withTranscript (replacePatchAnswer dist patch) prog emptyC [])
    have hr := congrArg (PMF.map Prod.fst) hrep
    have hm := congrArg (PMF.map Prod.fst) (RandomOracle.run_interpret_memoize dist prog patch)
    simp only [PMF.map_comp, Function.comp_def] at ht hr hm
    calc ((OracleComp.interpret (OracleComp.withTranscript (replacePatchAnswer dist patch))
            prog).run (emptyC, [])).map Prod.fst
        = ((OracleComp.interpret (replacePatchAnswer dist patch) prog).run emptyC).map Prod.fst :=
          ht
      _ = ((OracleComp.interpret (RandomOracle.answer dist) prog).run
            (overlayCache patch emptyC)).map Prod.fst := hr
      _ = ((OracleComp.interpret (RandomOracle.answer dist) prog).run
            (RandomOracle.ofList patch)).map Prod.fst := by rw [hPatchEq]
      _ = ((OracleComp.interpret (memoize dist) prog).run patch).map Prod.fst := hm.symm
  have hr1 :
      (((OracleComp.interpret (OracleComp.withTranscript (RandomOracle.answer dist)) prog).run
        (emptyC, [])).map Prod.fst) =
      (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst) := by
    have ht := congrArg (PMF.map Prod.fst)
      (OracleComp.run_interpret_withTranscript (RandomOracle.answer dist) prog emptyC [])
    have hm := congrArg (PMF.map Prod.fst) (RandomOracle.run_interpret_memoize dist prog [])
    simp only [PMF.map_comp, Function.comp_def] at ht hm
    calc ((OracleComp.interpret (OracleComp.withTranscript (RandomOracle.answer dist)) prog).run
            (emptyC, [])).map Prod.fst
        = ((OracleComp.interpret (RandomOracle.answer dist) prog).run emptyC).map Prod.fst := ht
      _ = ((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst := hm.symm
  have htr :
      ((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run ([], [])).map
          (fun out => (out.1, RandomOracle.ofList out.2.1, out.2.2)) =
        (OracleComp.interpret (OracleComp.withTranscript (RandomOracle.answer dist)) prog).run
          (emptyC, []) :=
    OracleComp.run_interpret_map_state
      (OracleComp.withTranscript (memoize dist))
      (OracleComp.withTranscript (RandomOracle.answer dist))
      (fun st => (RandomOracle.ofList st.1, st.2))
      (fun q st => by
        have hq := RandomOracle.run_interpret_memoize dist (OracleComp.query q) st.1
        simp only [OracleComp.run_interpret_query] at hq
        simpa only [OracleComp.withTranscript, PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun out => (out.1, out.2, ⟨q, out.1⟩ :: st.2)) hq) prog ([], [])
  have he := congrArg
    (·.toOuterMeasure {out | ∃ entry ∈ out.2.2, (patch.lookup entry.1).isSome}) htr
  rw [PMF.toOuterMeasure_map_apply] at he
  rwa [hl1, hr1, ← he] at h1

private theorem uniform_hit_fst_le {Handle IntentId Value : Type}
    [Fintype Handle] [Nonempty Handle]
    (q : ℕ) (tr : List (Σ _ : Handle × IntentId, Value)) (hlen : tr.length ≤ q) :
    (PMF.uniformOfFintype Handle).toOuterMeasure
        {u : Handle | ∃ entry ∈ tr, entry.1.1 = u} ≤
      (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
  classical
  let S : Finset Handle := (tr.map fun e => e.1.1).toFinset
  have hsub : {u : Handle | ∃ entry ∈ tr, entry.1.1 = u} ⊆ (S : Set Handle) := by
    intro u ⟨entry, hm, heq⟩
    simp only [Finset.mem_coe, S, List.mem_toFinset, List.mem_map]
    exact ⟨entry, hm, heq⟩
  have hcard : S.card ≤ q := by
    calc S.card ≤ (tr.map fun e => e.1.1).length := List.toFinset_card_le _
      _ = tr.length := List.length_map _
      _ ≤ q := hlen
  calc (PMF.uniformOfFintype Handle).toOuterMeasure {u : Handle | ∃ entry ∈ tr, entry.1.1 = u}
      ≤ (PMF.uniformOfFintype Handle).toOuterMeasure (S : Set Handle) :=
        MeasureTheory.OuterMeasure.mono _ hsub
    _ = (S.card : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
        rw [PMF.toOuterMeasure_apply_finset]
        simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
    _ ≤ (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by gcongr

private theorem lookup_pair_fst {Handle IntentId Digest : Type}
    [DecidableEq Handle] [DecidableEq IntentId]
    {k : BindROQuery Handle IntentId} {u₁ u₂ : Handle} {id₁ id₂ : IntentId} {rho₁ rho₂ : Digest}
    (h : ([((u₂, id₂), rho₂), ((u₁, id₁), rho₁)].lookup k).isSome = true) :
    k.1 = u₁ ∨ k.1 = u₂ := by
  simp only [List.lookup] at h
  cases h2 : (k == (u₂, id₂))
  · rw [h2] at h
    cases h1 : (k == (u₁, id₁))
    · rw [h1] at h
      cases h
    · exact Or.inl (congrArg Prod.fst (beq_iff_eq.mp h1))
  · exact Or.inr (congrArg Prod.fst (beq_iff_eq.mp h2))

private theorem avg_hit_fst_le {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (prog : OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool)
    (q : ℕ) (hq : OracleComp.IsQueryBounded prog q) :
    let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
    let ν := (OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run ([], [])
    (∑' u : Handle, (PMF.uniformOfFintype Handle) u *
      ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u}) ≤
    (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
  intro dist ν
  calc ∑' u : Handle, (PMF.uniformOfFintype Handle) u *
          ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u}
      = ∑' out, ν out *
          (PMF.uniformOfFintype Handle).toOuterMeasure
            {u : Handle | ∃ entry ∈ out.2.2, entry.1.1 = u} := by
        have hl : ∀ u : Handle,
            (PMF.uniformOfFintype Handle) u *
              ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u} =
            ∑' out, (PMF.uniformOfFintype Handle) u *
              if ∃ entry ∈ out.2.2, entry.1.1 = u then ν out else 0 := by
          intro u
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun out => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        simp_rw [hl]
        rw [tsum_comm]
        refine tsum_congr fun out => ?_
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun u => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> ring
    _ ≤ ∑' out, ν out * ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
        refine tsum_le_tsum fun out => ?_
        by_cases hmem : out ∈ ν.support
        · have hlen := hq.length_transcript_le (memoize dist) hmem
          have hhit := uniform_hit_fst_le q out.2.2 hlen
          gcongr
        · have hz : ν out = 0 := by simpa [PMF.mem_support_iff] using hmem
          simp [hz]
    _ = (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

private theorem g2RomSameBranch_closeTo_ideal {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest)
    (q : ℕ)
    (hq : ∀ id₁ id₂ rho₁ rho₂, OracleComp.IsQueryBounded
      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂) q) :
    CloseTo
      (g2RomSameBranch deriveAddr m₁ m₂ obs)
      (g2RomIdealGame deriveAddr m₁ m₂ obs)
      ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) := by
  classical
  let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  have hcomm : g2RomSameBranch deriveAddr m₁ m₂ obs =
      (PMF.uniformOfFintype IntentId).bind fun id₁ =>
        (PMF.uniformOfFintype IntentId).bind fun id₂ =>
          (PMF.uniformOfFintype Handle).bind fun u =>
            (PMF.uniformOfFintype Digest).bind fun rho₁ =>
              if id₂ = id₁ then
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u, id₁), rho₁)]).map Prod.fst
              else
                (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u, id₂), rho₂), ((u, id₁), rho₁)]).map Prod.fst := by
    unfold g2RomSameBranch
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun id₁ => ?_)
    rw [PMF.bind_comm]
  rw [hcomm]
  unfold g2RomIdealGame
  refine CloseTo.bind_right (PMF.uniformOfFintype IntentId) fun id₁ _ => ?_
  have hstep : ∀ id₂ ∈ (PMF.uniformOfFintype IntentId).support,
      CloseTo
        ((PMF.uniformOfFintype Handle).bind fun u =>
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            if id₂ = id₁ then
              ((OracleComp.interpret (memoize dist)
                (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u, id₁), rho₁)]).map Prod.fst
            else
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                  [((u, id₂), rho₂), ((u, id₁), rho₁)]).map Prod.fst)
        ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
          (PMF.uniformOfFintype Digest).bind fun rho₂ =>
            ((OracleComp.interpret (memoize dist)
              (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run []).map Prod.fst)
        (if id₂ = id₁ then 1 else (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
    intro id₂ _
    by_cases hEq : id₂ = id₁
    · simp only [hEq, ↓reduceIte]
      rw [closeTo_iff_tsum_tsub_le]
      calc ∑' b : Bool, _ ≤ ∑' b : Bool, _ := tsum_le_tsum fun _ => tsub_le_self
        _ = 1 := PMF.tsum_coe _
    · simp only [hEq, ↓reduceIte]
      have hswap :
          ((PMF.uniformOfFintype Handle).bind fun u =>
            (PMF.uniformOfFintype Digest).bind fun rho₁ =>
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                  [((u, id₂), rho₂), ((u, id₁), rho₁)]).map Prod.fst) =
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            (PMF.uniformOfFintype Digest).bind fun rho₂ =>
              (PMF.uniformOfFintype Handle).bind fun u =>
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                  [((u, id₂), rho₂), ((u, id₁), rho₁)]).map Prod.fst := by
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun rho₁ => ?_)
        rw [PMF.bind_comm]
      rw [hswap]
      refine CloseTo.bind_right (PMF.uniformOfFintype Digest) fun rho₁ _ => ?_
      refine CloseTo.bind_right (PMF.uniformOfFintype Digest) fun rho₂ _ => ?_
      let prog := obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂
      have hconst :
          (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst) =
          (PMF.uniformOfFintype Handle).bind fun _ =>
            (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst) := by
        rw [PMF.bind_const]
      rw [hconst]
      have hbind := CloseTo.bind_right_tsum (PMF.uniformOfFintype Handle) (fun u _ =>
        closeTo_run_interpret_memoize_patch dist [((u, id₂), rho₂), ((u, id₁), rho₁)] prog)
      refine hbind.mono ?_
      let ν := (OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run ([], [])
      have hsub_ev : ∀ u : Handle,
          ν.toOuterMeasure {out | ∃ entry ∈ out.2.2,
            ([((u, id₂), rho₂), ((u, id₁), rho₁)].lookup entry.1).isSome} ≤
          ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u} := by
        intro u
        refine MeasureTheory.OuterMeasure.mono _ fun out ⟨entry, hm, hlu⟩ => ?_
        rcases lookup_pair_fst hlu with h1 | h2
        · exact ⟨entry, hm, h1⟩
        · exact ⟨entry, hm, h2⟩
      calc ∑' u : Handle, (PMF.uniformOfFintype Handle) u *
              ν.toOuterMeasure {out | ∃ entry ∈ out.2.2,
                ([((u, id₂), rho₂), ((u, id₁), rho₁)].lookup entry.1).isSome}
          ≤ ∑' u : Handle, (PMF.uniformOfFintype Handle) u *
              ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u} := by
            refine tsum_le_tsum fun u => ?_
            have := hsub_ev u
            gcongr
        _ ≤ (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) :=
            avg_hit_fst_le prog q (hq id₁ id₂ rho₁ rho₂)
  refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype IntentId) hstep).mono ?_
  calc ∑' id₂ : IntentId, (PMF.uniformOfFintype IntentId) id₂ *
          (if id₂ = id₁ then (1 : ℝ≥0∞) else (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞))
      ≤ ∑' id₂ : IntentId,
          ((PMF.uniformOfFintype IntentId) id₂ * ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) +
           if id₂ = id₁ then (PMF.uniformOfFintype IntentId) id₂ else 0) := by
        refine tsum_le_tsum fun id₂ => ?_
        split_ifs <;> simp
    _ = (∑' id₂ : IntentId, (PMF.uniformOfFintype IntentId) id₂ *
            ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞))) +
        (∑' id₂ : IntentId, if id₂ = id₁ then (PMF.uniformOfFintype IntentId) id₂ else 0) :=
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ = (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq,
          PMF.uniformOfFintype_apply, one_div]

private theorem g2RomDiffBranch_closeTo_ideal {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest)
    (q : ℕ)
    (hq : ∀ id₁ id₂ rho₁ rho₂, OracleComp.IsQueryBounded
      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂) q) :
    CloseTo
      (g2RomDiffBranch deriveAddr m₁ m₂ obs)
      (g2RomIdealGame deriveAddr m₁ m₂ obs)
      ((2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) := by
  classical
  let dist : BindROQuery Handle IntentId → PMF Digest := fun _ => PMF.uniformOfFintype Digest
  have hcomm : g2RomDiffBranch deriveAddr m₁ m₂ obs =
      (PMF.uniformOfFintype IntentId).bind fun id₁ =>
        (PMF.uniformOfFintype IntentId).bind fun id₂ =>
          (PMF.uniformOfFintype Handle).bind fun u₁ =>
            (PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                if (u₂, id₂) = (u₁, id₁) then
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u₁, id₁), rho₁)]).map Prod.fst
                else
                  (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                      [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst := by
    unfold g2RomDiffBranch
    have hswap1 : ∀ (a : Handle),
        ((PMF.uniformOfFintype Handle).bind fun u₂ =>
          (PMF.uniformOfFintype IntentId).bind fun id₁ =>
            (PMF.uniformOfFintype IntentId).bind fun id₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                if (u₂, id₂) = (a, id₁) then
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((a, id₁), rho₁)]).map Prod.fst
                else
                  (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                      [((u₂, id₂), rho₂), ((a, id₁), rho₁)]).map Prod.fst) =
        (PMF.uniformOfFintype IntentId).bind fun id₁ =>
          (PMF.uniformOfFintype IntentId).bind fun id₂ =>
            (PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                if (u₂, id₂) = (a, id₁) then
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((a, id₁), rho₁)]).map Prod.fst
                else
                  (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                      [((u₂, id₂), rho₂), ((a, id₁), rho₁)]).map Prod.fst := by
      intro a
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun id₁ => ?_)
      rw [PMF.bind_comm]
    have hstep1 :
        ((PMF.uniformOfFintype Handle).bind fun u₁ =>
          (PMF.uniformOfFintype Handle).bind fun u₂ =>
            (PMF.uniformOfFintype IntentId).bind fun id₁ =>
              (PMF.uniformOfFintype IntentId).bind fun id₂ =>
                (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                  if (u₂, id₂) = (u₁, id₁) then
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run
                      [((u₁, id₁), rho₁)]).map Prod.fst
                  else
                    (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                      ((OracleComp.interpret (memoize dist)
                        (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                          id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                        [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst) =
        (PMF.uniformOfFintype Handle).bind fun u₁ =>
          (PMF.uniformOfFintype IntentId).bind fun id₁ =>
            (PMF.uniformOfFintype IntentId).bind fun id₂ =>
              (PMF.uniformOfFintype Handle).bind fun u₂ =>
                (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                  if (u₂, id₂) = (u₁, id₁) then
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run
                      [((u₁, id₁), rho₁)]).map Prod.fst
                  else
                    (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                      ((OracleComp.interpret (memoize dist)
                        (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                          id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                        [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst :=
      congrArg _ (funext hswap1)
    rw [hstep1]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun id₁ => ?_)
    rw [PMF.bind_comm]
  rw [hcomm]
  unfold g2RomIdealGame
  refine CloseTo.bind_right (PMF.uniformOfFintype IntentId) fun id₁ _ => ?_
  have hstep : ∀ id₂ ∈ (PMF.uniformOfFintype IntentId).support,
      CloseTo
        ((PMF.uniformOfFintype Handle).bind fun u₁ =>
          (PMF.uniformOfFintype Handle).bind fun u₂ =>
            (PMF.uniformOfFintype Digest).bind fun rho₁ =>
              if (u₂, id₂) = (u₁, id₁) then
                ((OracleComp.interpret (memoize dist)
                  (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u₁, id₁), rho₁)]).map Prod.fst
              else
                (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst)
        ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
          (PMF.uniformOfFintype Digest).bind fun rho₂ =>
            ((OracleComp.interpret (memoize dist)
              (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run []).map Prod.fst)
        (if id₂ = id₁ then 1 else (2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
    intro id₂ _
    by_cases hEq : id₂ = id₁
    · simp only [hEq, ↓reduceIte]
      rw [closeTo_iff_tsum_tsub_le]
      calc ∑' b : Bool, _ ≤ ∑' b : Bool, _ := tsum_le_tsum fun _ => tsub_le_self
        _ = 1 := PMF.tsum_coe _
    · have hnePair : ∀ u₁ u₂ : Handle, (u₂, id₂) ≠ (u₁, id₁) :=
        fun _ _ h => hEq (congrArg Prod.snd h)
      simp only [hEq, ↓reduceIte]
      have hdropIf :
          ((PMF.uniformOfFintype Handle).bind fun u₁ =>
            (PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                if (u₂, id₂) = (u₁, id₁) then
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)).run [((u₁, id₁), rho₁)]).map Prod.fst
                else
                  (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                    ((OracleComp.interpret (memoize dist)
                      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                        id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                      [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst) =
          (PMF.uniformOfFintype Handle).bind fun u₁ =>
            (PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst := by
        refine congrArg _ (funext fun u₁ => congrArg _ (funext fun u₂ =>
          congrArg _ (funext fun rho₁ => ?_)))
        exact ite_eq_right_iff.mpr fun h => absurd h (hnePair u₁ u₂)
      rw [hdropIf]
      have hswap :
          ((PMF.uniformOfFintype Handle).bind fun u₁ =>
            (PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst) =
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            (PMF.uniformOfFintype Digest).bind fun rho₂ =>
              (PMF.uniformOfFintype Handle).bind fun u₁ =>
                (PMF.uniformOfFintype Handle).bind fun u₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst := by
        have hs1 : ∀ u₁ : Handle,
            ((PMF.uniformOfFintype Handle).bind fun u₂ =>
              (PMF.uniformOfFintype Digest).bind fun rho₁ =>
                (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst) =
            (PMF.uniformOfFintype Digest).bind fun rho₁ =>
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                (PMF.uniformOfFintype Handle).bind fun u₂ =>
                  ((OracleComp.interpret (memoize dist)
                    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)).run
                    [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst := by
          intro u₁
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun rho₁ => ?_)
          rw [PMF.bind_comm]
        simp_rw [hs1]
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun rho₁ => ?_)
        rw [PMF.bind_comm]
      rw [hswap]
      refine CloseTo.bind_right (PMF.uniformOfFintype Digest) fun rho₁ _ => ?_
      refine CloseTo.bind_right (PMF.uniformOfFintype Digest) fun rho₂ _ => ?_
      let prog := obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂
      have hconst :
          (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst) =
          (PMF.uniformOfFintype Handle).bind fun _ =>
            (PMF.uniformOfFintype Handle).bind fun _ =>
              (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst) := by
        simp [PMF.bind_const]
      rw [hconst]
      let ν := (OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run ([], [])
      have hinner : ∀ u₁ : Handle,
          CloseTo
            ((PMF.uniformOfFintype Handle).bind fun u₂ =>
              ((OracleComp.interpret (memoize dist) prog).run
                [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)]).map Prod.fst)
            ((PMF.uniformOfFintype Handle).bind fun _ =>
              ((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst)
            (∑' u₂ : Handle, (PMF.uniformOfFintype Handle) u₂ *
              (ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} +
               ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂})) := by
        intro u₁
        refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype Handle) (fun u₂ _ =>
          closeTo_run_interpret_memoize_patch dist
            [((u₂, id₂), rho₂), ((u₁, id₁), rho₁)] prog)).mono ?_
        refine tsum_le_tsum fun u₂ => ?_
        have hsub :
            {out : Bool × List (BindROQuery Handle IntentId × Digest) ×
                OracleComp.Transcript (fun _ : BindROQuery Handle IntentId => Digest) |
              ∃ entry ∈ out.2.2,
                ([((u₂, id₂), rho₂), ((u₁, id₁), rho₁)].lookup entry.1).isSome} ⊆
            {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} ∪
              {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂} := by
          intro out ⟨entry, hm, hlu⟩
          rcases lookup_pair_fst hlu with h1 | h2
          · exact Or.inl ⟨entry, hm, h1⟩
          · exact Or.inr ⟨entry, hm, h2⟩
        have hunion : ν.toOuterMeasure
            ({out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} ∪
              {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂}) ≤
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} +
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂} := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
            ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
          refine tsum_le_tsum fun out => ?_
          simp only [Set.indicator_apply, Set.mem_union]
          split_ifs <;> simp_all
        have hle :
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2,
              ([((u₂, id₂), rho₂), ((u₁, id₁), rho₁)].lookup entry.1).isSome} ≤
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} +
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂} :=
          le_trans (MeasureTheory.OuterMeasure.mono ν.toOuterMeasure hsub) hunion
        gcongr
      refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype Handle)
        (fun u₁ _ => hinner u₁)).mono ?_
      have havg := avg_hit_fst_le prog q (hq id₁ id₂ rho₁ rho₂)
      have hsplit : ∀ u₁ : Handle,
          (∑' u₂ : Handle, (PMF.uniformOfFintype Handle) u₂ *
            (ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} +
             ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂})) =
          ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁} +
          (∑' u₂ : Handle, (PMF.uniformOfFintype Handle) u₂ *
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂}) := by
        intro u₁
        simp_rw [mul_add]
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      simp_rw [hsplit, mul_add]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc (∑' u₁ : Handle, (PMF.uniformOfFintype Handle) u₁ *
              ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₁}) +
            (∑' u₂ : Handle, (PMF.uniformOfFintype Handle) u₂ *
              ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1.1 = u₂})
          ≤ (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
            (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := add_le_add havg havg
        _ = (2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
            rw [← ENNReal.add_div, two_mul]
  refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype IntentId) hstep).mono ?_
  calc ∑' id₂ : IntentId, (PMF.uniformOfFintype IntentId) id₂ *
          (if id₂ = id₁ then (1 : ℝ≥0∞) else (2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞))
      ≤ ∑' id₂ : IntentId,
          ((PMF.uniformOfFintype IntentId) id₂ * ((2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) +
           if id₂ = id₁ then (PMF.uniformOfFintype IntentId) id₂ else 0) := by
        refine tsum_le_tsum fun id₂ => ?_
        split_ifs <;> simp
    _ = (∑' id₂ : IntentId, (PMF.uniformOfFintype IntentId) id₂ *
            ((2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞))) +
        (∑' id₂ : IntentId, if id₂ = id₁ then (PMF.uniformOfFintype IntentId) id₂ else 0) :=
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ = (2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq,
          PMF.uniformOfFintype_apply, one_div]

/-- Concrete Random Oracle Model Proposition 5.2 (`prop:unlink`, `main.tex:779-792`):
against any adaptive observer making at most `q` queries to the domain-separated binding oracle,
the G2 pre-claim unlinkability advantage is bounded explicitly by
`(3 * q) / (2 * |Handle|) + 1 / |IntentId|`. -/
theorem g2RomAdvantage_le {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2RomObserver Handle IntentId Digest)
    (q : ℕ)
    (hq : ∀ id₁ id₂ rho₁ rho₂, OracleComp.IsQueryBounded
      (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂) q) :
    2 * g2RomAdvantage deriveAddr m₁ m₂ obs ≤
      (3 * (q : ℝ≥0)) / (Fintype.card Handle : ℝ≥0) +
      (2 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) := by
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      g2RomDiffBranch deriveAddr m₁ m₂ obs
    else
      g2RomSameBranch deriveAddr m₁ m₂ obs)
  have hgoal : 2 * g2RomAdvantage deriveAddr m₁ m₂ obs =
      Game.advantage (g2RomSameBranch deriveAddr m₁ m₂ obs)
        (g2RomDiffBranch deriveAddr m₁ m₂ obs) := by
    simpa only [g2RomAdvantage, g2RomChallengeGame, Bool.false_eq_true, ↓reduceIte] using hbit.symm
  rw [hgoal]
  have hsame := g2RomSameBranch_closeTo_ideal deriveAddr m₁ m₂ obs q hq
  have hdiff := g2RomDiffBranch_closeTo_ideal deriveAddr m₁ m₂ obs q hq
  have hboth := hsame.trans hdiff.symm
  have hposH : (Fintype.card Handle : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hposI : (Fintype.card IntentId : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum :
      ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) +
      ((2 * q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) =
      ((((3 * (q : ℝ≥0)) / (Fintype.card Handle : ℝ≥0) +
        (2 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.coe_add, ENNReal.coe_div hposH, ENNReal.coe_div hposI, ENNReal.coe_mul,
      ENNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_natCast,
      ENNReal.coe_natCast]
    have h1 : (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
        (2 * (q : ℝ≥0∞)) / (Fintype.card Handle : ℝ≥0∞) =
        (3 * (q : ℝ≥0∞)) / (Fintype.card Handle : ℝ≥0∞) := by
      rw [← ENNReal.add_div]
      congr 1
      ring
    have h2 : (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) +
        (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) =
        (2 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) := by
      rw [← ENNReal.add_div]
      norm_num
    calc ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
            (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) +
          ((2 * (q : ℝ≥0∞)) / (Fintype.card Handle : ℝ≥0∞) +
            (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞))
        = ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) +
            (2 * (q : ℝ≥0∞)) / (Fintype.card Handle : ℝ≥0∞)) +
          ((1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞) +
            (1 : ℝ≥0∞) / (Fintype.card IntentId : ℝ≥0∞)) := by ring
      _ = _ := by rw [h1, h2]
  rw [hsum] at hboth
  have hadv := (Game.closeTo_iff_forall_advantage_map_le.mp hboth) id
  simpa only [PMF.map_id] using hadv

/-- Asymptotic Random Oracle Model Proposition 5.2 (`prop:unlink`, `main.tex:779-792`):
for `BitString (κ n)` handles and `BitString (λ n)` intent IDs with `n ≤ min (λ n) (κ n)`,
any polynomially query-bounded observer has `Cslib.Crypto.Negligible` G2 unlinkability advantage
in `min(λ, κ)` (`main.tex:784`). -/
theorem g2RomAdvantage_negligible
    (lam kap q : ℕ → ℕ)
    (hmin : ∀ n, n ≤ min (lam n) (kap n))
    (hqPoly : PolynomiallyBounded q)
    (deriveAddr : ∀ n, List Byte → BitString (lam n) → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : ∀ n, G2RomObserver (BitString (kap n)) (BitString (lam n)) (BitString (kap n)))
    (hq : ∀ n id₁ id₂ rho₁ rho₂, OracleComp.IsQueryBounded
      (obs n id₁ (deriveAddr n m₁.chain id₁) rho₁ m₁
        id₂ (deriveAddr n m₂.chain id₂) rho₂ m₂) (q n)) :
    Negligible fun n => g2RomAdvantage (deriveAddr n) m₁ m₂ (obs n) := by
  have hqNeg : Negligible fun n => (3 : ℝ≥0) * ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    hqPoly.negligible_div_two_pow.const_mul 3
  have hcNeg : Negligible fun n => (2 : ℝ≥0) / (2 : ℝ≥0) ^ n :=
    negligible_const_div_two_pow 2
  refine negligible_of_le ((hqNeg.add hcNeg).div_const_right 2) fun n => ?_
  have hbound := g2RomAdvantage_le (deriveAddr n) m₁ m₂ (obs n) (q n) (hq n)
  have hcardH : Fintype.card (BitString (kap n)) = 2 ^ (kap n) := by simp [BitString]
  have hcardI : Fintype.card (BitString (lam n)) = 2 ^ (lam n) := by simp [BitString]
  rw [hcardH, hcardI, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hbound
  have hkn : n ≤ kap n := le_trans (hmin n) (min_le_right _ _)
  have hln : n ≤ lam n := le_trans (hmin n) (min_le_left _ _)
  have hpowK : (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) ^ (kap n) := pow_le_pow_right₀ (by norm_num) hkn
  have hpowL : (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) ^ (lam n) := pow_le_pow_right₀ (by norm_num) hln
  have h1 : (3 * (q n : ℝ≥0)) / (2 : ℝ≥0) ^ (kap n) ≤
      (3 : ℝ≥0) * ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    rw [mul_div_assoc]
    gcongr
  have h2 : (2 : ℝ≥0) / (2 : ℝ≥0) ^ (lam n) ≤ (2 : ℝ≥0) / (2 : ℝ≥0) ^ n := by gcongr
  have hle : 2 * g2RomAdvantage (deriveAddr n) m₁ m₂ (obs n) ≤
      (3 : ℝ≥0) * ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) + (2 : ℝ≥0) / (2 : ℝ≥0) ^ n :=
    le_trans hbound (add_le_add h1 h2)
  change g2RomAdvantage (deriveAddr n) m₁ m₂ (obs n) ≤
    ((3 : ℝ≥0) * ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) + (2 : ℝ≥0) / (2 : ℝ≥0) ^ n) / 2
  calc g2RomAdvantage (deriveAddr n) m₁ m₂ (obs n)
      = (2 * g2RomAdvantage (deriveAddr n) m₁ m₂ (obs n)) / 2 := by
        rw [mul_div_cancel_left₀ _ (by norm_num)]
    _ ≤ ((3 : ℝ≥0) * ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) + (2 : ℝ≥0) / (2 : ℝ≥0) ^ n) / 2 := by
        gcongr

end Papers.arxiv_2603_26970
