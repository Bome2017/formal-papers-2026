module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeonhak Kim, Suhri Kim, "POKEx:
   Performance analysis of POKE-key exchange and SIDH-variants", arXiv:2608.06826,
   https://arxiv.org/abs/2608.06826, DOI: https://doi.org/10.1109/ACCESS.2026.3660893. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Security
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Challenge
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Correctness
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Hybrids
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Lazy
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Pushforward
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Tight ROM IND-CCA Bound for Perfectly Correct `FO-notbot`

Formalizes the hidden-bit advantage normalization of [HofheinzHoevelmannsKiltz2017]
(Definitions 2.2 and 2.4) and establishes a tightened concrete ROM IND-CCA security bound for the
implicit-rejection Fujisaki–Okamoto transform `FO-notbot = U-notbot ∘ T` on any perfectly correct
explicit-coin PKE:

* In two-world advantage:
  `Adv_{2w}^{IND-CCA}(B) ≤ Adv_{2w}^{IND-CPA}(romCpaReduction B) + (qG + 2 * qH) / |M|`.
* In hidden-bit advantage (`|Pr[b' = b] - 1/2| = Adv_{2w} / 2`):
  `Adv_{hb}^{IND-CCA}(B) ≤ Adv_{hb}^{IND-CPA}(romCpaReduction B) + (qG / 2 + qH) / |M|`,
  which directly implies the exact Theorem 2 bound of `arXiv:2608.06826` (`main.tex:529`):
  `Adv_{hb}^{IND-CCA}(B) ≤ (2 * qG + qH + 1) / 2^n + 3 * Adv_{hb}^{IND-CPA}(romCpaReduction B)`
  whenever `|M| = 2^n`.

Two refinements over the generic `δ`-correct bound in
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot` yield the sharper constants:
1. In the fallback-decoupling hop, tracking whether `H` queries the fallback seed `s` lets us
   bound the real two-world difference directly by the masked hybrid difference plus a single
   `qH / |M|` term (instead of `2 * qH / |M|`).
2. In the challenge hop under perfect correctness, comparing the real and random coupled games
   directly via `IdenticalUntilBad` on `Hq(c*)` bounds their two-world distance by a single
   `Pr[OW]` term (instead of `2 * Pr[OW]`).

## Main definitions

* `Papers.arxiv_2608_06826.hiddenBitGame`, `Papers.arxiv_2608_06826.hiddenBitAdvantage`:
  standard hidden-bit guessing game and advantage `|Pr[b' = b] - 1/2|`.
* `Papers.arxiv_2608_06826.foHiddenBitIndCcaAdvantage`,
  `Papers.arxiv_2608_06826.pkeHiddenBitIndCpaAdvantage`: hidden-bit IND-CCA advantage for
  `FO-notbot` and two-stage IND-CPA advantage for `ExplicitCoinPKE`.

## Main results

* `Papers.arxiv_2608_06826.hiddenBitAdvantage_eq_half_advantage`:
  `hiddenBitAdvantage game = (Experiment.advantage (game false) (game true) : ℝ) / 2`.
* `Papers.arxiv_2608_06826.fo_notBot_perfect_indCca_twoWorld_le`: tight two-world IND-CCA bound
  for perfectly correct `FO-notbot`.
* `Papers.arxiv_2608_06826.fo_notBot_perfect_indCca_hiddenBit_le` and
  `Papers.arxiv_2608_06826.fo_notBot_perfect_indCca_hhk_le`: tight hidden-bit IND-CCA bound and
  the exact `(2 * qG + qH + 1) / 2^n + 3 * Adv^{IND-CPA}` bound of Theorem 2 (`main.tex:529`).
-/

public section

namespace Papers.arxiv_2608_06826

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Hidden-Bit Guessing Advantage Normalization -/

/-- The hidden-bit guessing experiment for a two-world game `game : Bool → ProbComp Bool`:
samples a uniform challenge bit `b ← Bool`, runs `g ← game b`, and returns `g == b`. -/
noncomputable def hiddenBitGame (game : Bool → ProbComp Bool) : ProbComp Bool := do
  let b ← ProbComp.uniform Bool
  let g ← game b
  return (g == b)

/-- The hidden-bit distinguishing advantage `|Pr[b' = b] - 1/2|` ([HofheinzHoevelmannsKiltz2017],
Definitions 2.2 and 2.4). -/
noncomputable def hiddenBitAdvantage (game : Bool → ProbComp Bool) : ℝ :=
  |Pr[hiddenBitGame game] - 1 / 2|

/-- `hiddenBitAdvantage` is non-negative. -/
theorem hiddenBitAdvantage_nonneg (game : Bool → ProbComp Bool) :
    0 ≤ hiddenBitAdvantage game :=
  abs_nonneg _

/-- The hidden-bit advantage `|Pr[b' = b] - 1/2|` equals half the two-world distinguishing
advantage `|Pr[game false = true] - Pr[game true = true]| / 2`. -/
theorem hiddenBitAdvantage_eq_half_advantage (game : Bool → ProbComp Bool) :
    hiddenBitAdvantage game =
      (Experiment.advantage (game false) (game true) : ℝ) / 2 := by
  have hprob : Pr[hiddenBitGame game] =
      (1 - Pr[game false] + Pr[game true]) / 2 := by
    simp only [hiddenBitGame, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool,
      PMF.pure_apply]
    simp only [show (false == false) = true from rfl, show (true == false) = false from rfl,
      show (false == true) = false from rfl, show (true == true) = true from rfl,
      ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
    have hneF : (2 : ℝ≥0∞)⁻¹ * ProbComp.eval (game false) false ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)
    have hneT : (2 : ℝ≥0∞)⁻¹ * ProbComp.eval (game true) true ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_add hneF hneT, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hsumF : (ProbComp.eval (game false) true).toReal +
        (ProbComp.eval (game false) false).toReal = 1 := by
      have h1 := Probability.PMF.apply_true_add_apply_false (ProbComp.eval (game false))
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h2
      exact h2
    change (2 : ℝ)⁻¹ * (ProbComp.eval (game false) false).toReal +
        (2 : ℝ)⁻¹ * (ProbComp.eval (game true) true).toReal =
      (1 - (ProbComp.eval (game false) true).toReal +
        (ProbComp.eval (game true) true).toReal) / 2
    linarith
  rw [hiddenBitAdvantage, hprob, Experiment.coe_advantage]
  have heq : (1 - Pr[game false] + Pr[game true]) / 2 - 1 / 2 =
      -(Pr[game false] - Pr[game true]) / 2 := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Hidden-bit ROM IND-CCA advantage of a randomized adversary `A` against `FO-notbot`. -/
noncomputable def foHiddenBitIndCcaAdvantage {PK SK M R CT K : Type} [DecidableEq M]
    [DecidableEq CT] (S : FujisakiOkamoto.Scheme PK SK M R CT K)
    (A : RandomizedROAdversary PK M R CT K) : ℝ :=
  hiddenBitAdvantage (A.play S.roIndCcaGame)

/-- Hidden-bit two-stage IND-CPA advantage of an adversary `A` against an `ExplicitCoinPKE`. -/
noncomputable def pkeHiddenBitIndCpaAdvantage {PK SK M R CT σ : Type}
    (P : ExplicitCoinPKE PK SK M R CT) (A : TwoStage PK (MessagePair M) CT Bool σ) : ℝ :=
  hiddenBitAdvantage (P.toPKE.cpaExperiment (fun _ _ _ => true) A)

/-- `foHiddenBitIndCcaAdvantage` equals half of `Scheme.indCcaRomAdvantage`. -/
theorem foHiddenBitIndCcaAdvantage_eq_half {PK SK M R CT K : Type} [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (A : RandomizedROAdversary PK M R CT K) :
    foHiddenBitIndCcaAdvantage S A = (S.indCcaRomAdvantage A : ℝ) / 2 :=
  hiddenBitAdvantage_eq_half_advantage _

/-- `pkeHiddenBitIndCpaAdvantage` equals half of `ExplicitCoinPKE.cpaAdvantage`. -/
theorem pkeHiddenBitIndCpaAdvantage_eq_half {PK SK M R CT σ : Type}
    (P : ExplicitCoinPKE PK SK M R CT) (A : TwoStage PK (MessagePair M) CT Bool σ) :
    pkeHiddenBitIndCpaAdvantage P A = (P.cpaAdvantage A : ℝ) / 2 :=
  hiddenBitAdvantage_eq_half_advantage _

/-! ### Private Helpers for Tight Fallback and Challenge Hops -/

section TightFOProof

variable {PK SK M R CT K : Type}

/-! #### 1. Masking an adversary when it queries `H` at the fallback seed `s` -/

/-- Transform an oracle program so that it makes the exact same queries, while returning `false`
if any `H`-query ever has message component equal to `s`. -/
private def maskHitSeed [DecidableEq M] (s : M) :
    OracleComp (ROResp (M := M) (CT := CT) R K) Bool → Bool →
      OracleComp (ROResp (M := M) (CT := CT) R K) Bool
  | .pure b, hit => .pure (b && !hit)
  | .liftBind q cont, hit =>
    let hit' := hit || match q with
      | .H x => decide (x.2.1 = s)
      | _ => false
    .liftBind q fun r => maskHitSeed s (cont r) hit'

/-- Wrapper adversary executing `A` and masking its output to `false` if `A` queries `H` at `s`. -/
private def maskAdversary [DecidableEq M] (s : M) (A : ROAdversary PK M R CT K) :
    ROAdversary PK M R CT K :=
  fun ch => maskHitSeed s (A ch) false

private theorem maskHitSeed_isCostBounded [DecidableEq M] (s : M)
    (cost : ROQuery M CT → ℕ) {prog : OracleComp (ROResp (M := M) (CT := CT) R K) Bool} {k : ℕ}
    (h : OracleComp.IsCostBounded cost prog k) (hit : Bool) :
    OracleComp.IsCostBounded cost (maskHitSeed s prog hit) k := by
  induction h generalizing hit with
  | pure a n => exact OracleComp.IsCostBounded.pure (a && !hit) n
  | liftBind q cont n _ ih =>
    exact OracleComp.IsCostBounded.liftBind q _ n fun r => ih r _

private theorem maskAdversary_queryBounds [DecidableEq M] (s : M) {A : ROAdversary PK M R CT K}
    {qG qH : ℕ} (hq : ROQueryBounds A qG qH) :
    ROQueryBounds (maskAdversary s A) qG qH :=
  fun ch => ⟨maskHitSeed_isCostBounded s _ (hq ch).1 false,
    maskHitSeed_isCostBounded s _ (hq ch).2 false⟩

private theorem run_interpret_map_snd_maskHitSeed [DecidableEq M] {σ : Type}
    (handler : (q : ROQuery M CT) → StateT σ PMF (ROResp R K q)) (s : M)
    (prog : OracleComp (ROResp (M := M) (CT := CT) R K) Bool) (hit : Bool) (st : σ) :
    ((OracleComp.interpret handler (maskHitSeed s prog hit)).run st).map Prod.snd =
      ((OracleComp.interpret handler prog).run st).map Prod.snd := by
  induction prog generalizing hit st with
  | pure b =>
    simp [maskHitSeed]
  | liftBind q cont ih =>
    dsimp only [maskHitSeed]
    change ((OracleComp.interpret handler (OracleComp.query q >>= _)).run st).map Prod.snd =
      ((OracleComp.interpret handler (OracleComp.query q >>= cont)).run st).map Prod.snd
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y.1 _ y.2)

private theorem simFilterOwExperiment_maskAdversary [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (s : M) (A : ROAdversary PK M R CT K) :
    Pr[S.simFilterOwExperiment (fun _ _ _ => true) (maskAdversary s A)] =
      Pr[S.simFilterOwExperiment (fun _ _ _ => true) A] := by
  have heq : ProbComp.eval (S.simFilterOwExperiment (fun _ _ _ => true) (maskAdversary s A)) =
      ProbComp.eval (S.simFilterOwExperiment (fun _ _ _ => true) A) := by
    simp only [FujisakiOkamoto.Scheme.simFilterOwExperiment, FujisakiOkamoto.Scheme.simFilterHit,
      maskAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      OracleComp.map_run_interpret ProbComp.isMonadHom_eval]
    congr 1 with keys : 1
    congr 1 with m : 1
    congr 1 with cStar : 1
    congr 1 with kStar : 1
    have hmap := congrArg (PMF.map fun st : SimState M R CT K => (st.gCache.lookup m).isSome)
      (run_interpret_map_snd_maskHitSeed
        (fun q st => ProbComp.eval (S.simFilterHandler (fun _ _ => true) keys.1 cStar q st))
        s (A ⟨keys.1, cStar, kStar⟩) false {})
    simpa [PMF.map_comp, PMF.map, Function.comp_def] using hmap
  exact congrArg (fun μ : PMF Bool => (μ true).toReal) heq

/-- Log of the message components of `H`-queries. -/
private def logM : ROQuery M CT → List M → List M
  | .H x, l => x.2.1 :: l
  | .G _, l => l
  | .decaps _, l => l

private theorem mem_logM {s : M} {l : List M} (q : ROQuery M CT) (h : s ∈ l) : s ∈ logM q l := by
  cases q <;> simp [logM, h]

private theorem length_logM (q : ROQuery M CT) (l : List M) :
    (logM q l).length ≤ l.length + q.hCost := by
  cases q <;> simp [logM]

private theorem interpret_maskHitSeed_eq_log [DecidableEq M]
    (h : (q : ROQuery M CT) → PMF (ROResp R K q)) (s : M)
    (prog : OracleComp (ROResp (M := M) (CT := CT) R K) Bool) (hit : Bool) (l : List M)
    (hl : hit = decide (s ∈ l)) :
    OracleComp.interpret h (maskHitSeed s prog hit) =
      ((OracleComp.interpret (m := StateT (List M) PMF)
        (fun q st => (h q).map (·, logM q st)) prog).run l).map
          (fun x => x.1 && !decide (s ∈ x.2)) := by
  induction prog generalizing hit l with
  | pure b =>
    simp [maskHitSeed, hl]
  | liftBind q cont ih =>
    dsimp only [maskHitSeed]
    change OracleComp.interpret h (OracleComp.query q >>= _) =
      ((OracleComp.interpret (m := StateT (List M) PMF)
        (fun q st => (h q).map (·, logM q st)) (OracleComp.query q >>= cont)).run l).map
          (fun x => x.1 && !decide (s ∈ x.2))
    rw [OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun r => ih r _ (logM q l) ?_)
    cases q with
    | G _ | decaps _ => simp only [logM, Bool.or_false, hl] ; rfl
    | H x =>
      by_cases hx : x.2.1 = s
      · subst hx; simp [logM]
      · simp [logM, hx, Ne.symm hx, hl]

private theorem map_fst_run_interpret_log {ι σ α : Type} {spec : ι → Type}
    (h : (q : ι) → PMF (spec q)) (upd : ι → σ → σ) (prog : OracleComp spec α) (st : σ) :
    ((OracleComp.interpret (m := StateT σ PMF) (fun q st => (h q).map (·, upd q st))
      prog).run st).map Prod.fst = OracleComp.interpret h prog := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.evalWith_eq_interpret]
  induction prog using OracleComp.induction generalizing st with
  | pure a => simp
  | query_bind q cont ih =>
    rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query]
    simp only [OracleComp.evalWith_freeMBind, OracleComp.evalWith_query, PMF.map_bind,
      PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun a => ih a _)

/-- Resample eligible entries of the seed row in `H`. -/
private def fbTable [DecidableEq M] (eligible : CT → Bool) (s : M) (H : Bool × M × CT → K)
    (Hfb : CT → K) : Bool × M × CT → K :=
  fun x => if x.1 = false ∧ x.2.1 = s ∧ eligible x.2.2 then Hfb x.2.2 else H x

private theorem pi_eq_bind_map_fbTable [DecidableEq M] [Fintype M] [Fintype CT] [Finite K]
    (κ : PMF K) (eligible : CT → Bool) (s : M) :
    pi (fun _ : Bool × M × CT => κ) =
      (pi fun _ : Bool × M × CT => κ).bind fun H =>
        (pi fun _ : CT => κ).map (fbTable eligible s H) := by
  classical
  let bad : Bool × M × CT → Prop := fun x => x.1 = false ∧ x.2.1 = s ∧ eligible x.2.2
  have hfac : (fun _ : Bool × M × CT => κ) = fun x =>
      (κ.bind fun a => κ.map (a, ·)).map (fun ab => if bad x then ab.2 else ab.1) := by
    funext x
    split_ifs
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact (PMF.map_id κ).symm
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      conv_rhs => enter [2, a]; rw [show (fun _ : K => a) = Function.const K a from rfl,
        PMF.map_const]
      exact (PMF.bind_pure κ).symm
  have hpair := pi_bind_pair (fun _ : Bool × M × CT => κ) (fun _ _ => κ)
  have hinj : Function.Injective fun c : CT => ((false, s, c) : Bool × M × CT) :=
    fun c c' h => by simpa using h
  have hrow := pi_map_comp_injective (fun _ : Bool × M × CT => κ) hinj
  conv_lhs => rw [hfac, pi_map]
  calc (pi fun _ : Bool × M × CT => κ.bind fun a => κ.map (a, ·)).map
        (fun o x => if bad x then (o x).2 else (o x).1)
      = ((pi fun _ : Bool × M × CT => κ.bind fun a => κ.map (a, ·)).map
          (fun o => (fun x => (o x).1, fun x => (o x).2))).map
          (fun HH x => if bad x then HH.2 x else HH.1 x) := by
        rw [PMF.map_comp]; rfl
    _ = _ := by
        rw [hpair, PMF.map_bind]
        congr 1 with H : 1
        rw [PMF.map_comp, ← hrow, PMF.map_comp]
        congr 1 with H₂ : 1
        funext ⟨t, m, c⟩
        by_cases hx : t = false ∧ m = s ∧ eligible c
        · obtain ⟨rfl, rfl, hc⟩ := hx
          simp only [bad, fbTable, hc, and_self, ↓reduceIte, Function.comp_apply]
        · simp only [bad, fbTable, hx, ↓reduceIte, Function.comp_apply]

private def usesFallback [DecidableEq CT] (S : FujisakiOkamoto.Scheme PK SK M R CT K) (G : M → R)
    (pk : PK) (sk : SK) (cStar c : CT) : Bool :=
  decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)

private theorem eagerHandler_fbTable [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (G : M → R)
    (H : Bool × M × CT → K) (Hfb : CT → K) (pk : PK) (sk : SK) (s : M) (cStar : CT)
    (q : ROQuery M CT) (hq : ∀ x, q = .H x → x.2.1 ≠ s) :
    S.eagerHandler G (fbTable (usesFallback S G pk sk cStar) s H Hfb) ⟨sk, pk, s⟩ cStar q =
      S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ cStar q := by
  cases q with
  | G m => rfl
  | H x => simp [FujisakiOkamoto.Scheme.eagerHandler, FujisakiOkamoto.Scheme.eagerFbHandler,
      fbTable, hq x rfl]
  | decaps c =>
    simp only [FujisakiOkamoto.Scheme.eagerHandler, FujisakiOkamoto.Scheme.eagerFbHandler,
      FujisakiOkamoto.Scheme.decapsNotBot_eq, ROQuery.dispatch]
    by_cases hc : c = cStar
    · simp [hc]
    · cases hdec : decT S.pke G pk sk c <;> simp [hc, hdec, usesFallback, fbTable]

private theorem identicalUntilBad_log [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (G : M → R)
    (H : Bool × M × CT → K) (Hfb : CT → K) (pk : PK) (sk : SK) (s : M) (cStar : CT) :
    OracleComp.IdenticalUntilBad
      (fun q st => (S.eagerHandler G (fbTable (usesFallback S G pk sk cStar) s H Hfb)
        ⟨sk, pk, s⟩ cStar q).map (·, logM q st))
      (fun q st => (S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ cStar q).map (·, logM q st))
      (fun st => s ∈ st) where
  agree q st _ a st' hst' := by
    by_cases hbad : ∃ x, q = .H x ∧ x.2.1 = s
    · obtain ⟨x, rfl, hx⟩ := hbad
      have hz (μ : PMF K) : (μ.map (·, logM (.H x) st)) (a, st') = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          hst' (by rw [show st' = _ from snd_eq_of_mem_support_map_pair hmem]; simp [logM, hx])
      exact (hz _).trans (hz _).symm
    · rw [eagerHandler_fbTable S G H Hfb pk sk s cStar q fun x hq hx => hbad ⟨x, hq, hx⟩]
  absorb_first q st hst x hx := by
    rw [snd_eq_of_mem_support_map_pair hx]; exact mem_logM q hst
  absorb_second q st hst x hx := by
    rw [snd_eq_of_mem_support_map_pair hx]; exact mem_logM q hst

/-- **Tight fallback hop**: the two-world IND-CCA advantage of `eagerIndCcaGame` is bounded by the
seed-averaged two-world advantage of `coupledGame` on the masked adversary `maskAdversary s A`,
plus a single `qH / |M|` term (saving a factor of 2 on the fallback term). -/
private theorem advantage_eagerIndCcaGame_le_masked_add [DecidableEq M] [DecidableEq CT]
    [Fintype M] [Nonempty M] [Finite R] [Fintype CT] [Finite K]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    {qG qH : ℕ} (hq : ROQueryBounds A qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M) :
    (Game.advantage (S.eagerIndCcaGame A false) (S.eagerIndCcaGame A true) : ℝ) ≤
      (∑' s : M, (ProbComp.eval S.sampleMsg s).toReal *
        (Game.advantage (ProbComp.eval (S.coupledGame (maskAdversary s A) false))
          (ProbComp.eval (S.coupledGame (maskAdversary s A) true)) : ℝ)) +
        qH / Fintype.card M := by
  -- Express `eagerIndCcaGame A b` and `sampleMsg >>= fun s => eagerFbGame (maskAdversary s A) b`
  -- over the same outer randomness `expect`.
  let expect (F : PK → SK → M → (M → R) → (Bool × M × CT → K) → (CT → K) → M → K → PMF Bool) :
      PMF Bool :=
    (ProbComp.eval S.pke.keyGen).bind fun ks =>
    (ProbComp.eval S.sampleMsg).bind fun s =>
    S.coinTable.bind fun G =>
    (S.keyTable (Bool × M × CT)).bind fun H =>
    (S.keyTable CT).bind fun Hfb =>
    (ProbComp.eval S.sampleMsg).bind fun m =>
    (ProbComp.eval S.sampleKey).bind fun kRand => F ks.1 ks.2 s G H Hfb m kRand
  let runReal (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R)
      (H : Bool × M × CT → K) (Hfb : CT → K) (m : M) (kRand : K) : PMF Bool :=
    let c := encT S.pke G pk m
    let H' := fbTable (usesFallback S G pk sk c) s H Hfb
    OracleComp.interpret (S.eagerHandler G H' ⟨sk, pk, s⟩ c)
      (A ⟨pk, c, if b then kRand else H (false, m, c)⟩)
  let runMask (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R)
      (H : Bool × M × CT → K) (Hfb : CT → K) (m : M) (kRand : K) : PMF Bool :=
    let c := encT S.pke G pk m
    OracleComp.interpret (S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ c)
      (maskAdversary s A ⟨pk, c, if b then kRand else H (false, m, c)⟩)
  let runHit (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R)
      (H : Bool × M × CT → K) (Hfb : CT → K) (m : M) (kRand : K) : PMF Bool :=
    let c := encT S.pke G pk m
    ((OracleComp.interpret (m := StateT (List M) PMF)
      (fun q st => (S.eagerFbHandler G H Hfb ⟨sk, pk, m⟩ c q).map (·, logM q st))
      (A ⟨pk, c, if b then kRand else H (false, m, c)⟩)).run []).map
        fun x => decide (s ∈ x.2)
  have hreal_eq (b : Bool) : S.eagerIndCcaGame A b = expect (runReal b) := by
    simp only [FujisakiOkamoto.Scheme.eagerIndCcaGame, expect, FujisakiOkamoto.Scheme.coinTable,
      FujisakiOkamoto.Scheme.keyTable, FujisakiOkamoto.Scheme.keyGenNotBot,
      FujisakiOkamoto.Scheme.encapsNotBot, FujisakiOkamoto.Scheme.encapsBot,
      ProbComp.eval_bind, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind, PMF.bind_bind,
      PMF.pure_bind]
    congr 1 with ⟨pk, sk⟩ : 1
    congr 1 with s : 1
    congr 1 with G : 1
    conv_lhs => rw [PMF.bind_comm _ (ProbComp.eval S.sampleMsg)]
    conv_rhs =>
      enter [2, H]
      rw [PMF.bind_comm _ (ProbComp.eval S.sampleMsg)]
    conv_rhs => rw [PMF.bind_comm _ (ProbComp.eval S.sampleMsg)]
    congr 1 with m : 1
    conv_lhs => rw [pi_eq_bind_map_fbTable _ (usesFallback S G pk sk (encT S.pke G pk m)) s,
      PMF.bind_bind]
    congr 1 with H : 1
    rw [PMF.bind_map]
    congr 1 with Hfb : 1
    simp [runReal, fbTable, usesFallback]
  have hmask_eq (b : Bool) :
      expect (runMask b) =
        (ProbComp.eval S.sampleMsg).bind fun s =>
          ProbComp.eval (S.coupledGame (maskAdversary s A) b) := by
    have hfb (s : M) :
        ProbComp.eval (S.coupledGame (maskAdversary s A) b) =
          S.eagerFbGame (maskAdversary s A) b := by
      rw [S.eval_coupledGame_eq_eagerCoupledGame, S.eagerCoupledGame_eq_eagerFbGame]
    simp_rw [hfb]
    simp only [expect, runMask, FujisakiOkamoto.Scheme.eagerFbGame,
      FujisakiOkamoto.Scheme.coinTable, FujisakiOkamoto.Scheme.keyTable,
      FujisakiOkamoto.Scheme.keyGenNotBot, FujisakiOkamoto.Scheme.encapsNotBot,
      FujisakiOkamoto.Scheme.encapsBot, ProbComp.eval_bind, ProbComp.eval_pure,
      Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm (ProbComp.eval S.pke.keyGen) (ProbComp.eval S.sampleMsg)]
    congr 1 with s : 1
    congr 1 with ⟨pk, sk⟩ : 1
    -- `eagerFbHandler` does not read `dk.fallback`, so the inner `sampleMsg` draw is constant.
    have hindep : ∀ s' G H Hfb c,
        S.eagerFbHandler G H Hfb ⟨sk, pk, s'⟩ c = S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ c := by
      intro s' G H Hfb c; funext q; cases q <;> rfl
    simp_rw [hindep]
    rw [PMF.bind_const]
  -- Pointwise sandwich: `runMask b ≤ runReal b ≤ runMask b + runHit b`.
  have hpt (b : Bool) (pk : PK) (sk : SK) (s : M) (G : M → R)
      (H : Bool × M × CT → K) (Hfb : CT → K) (m : M) (kRand : K) :
      runMask b pk sk s G H Hfb m kRand true ≤ runReal b pk sk s G H Hfb m kRand true ∧
        runReal b pk sk s G H Hfb m kRand true ≤
          runMask b pk sk s G H Hfb m kRand true + runHit b pk sk s G H Hfb m kRand true := by
    set c := encT S.pke G pk m
    set prog := A ⟨pk, c, if b then kRand else H (false, m, c)⟩
    have hiub := identicalUntilBad_log S G H Hfb pk sk s c
    set L₁ := (OracleComp.interpret (m := StateT (List M) PMF)
      (fun q st => (S.eagerHandler G (fbTable (usesFallback S G pk sk c) s H Hfb)
        ⟨sk, pk, s⟩ c q).map (·, logM q st)) prog).run []
    set L₂ := (OracleComp.interpret (m := StateT (List M) PMF)
      (fun q st => (S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ c q).map (·, logM q st)) prog).run []
    have hR_eq : runReal b pk sk s G H Hfb m kRand true =
        L₁.toOuterMeasure {x | x.1 = true} := by
      have hm := map_fst_run_interpret_log
        (S.eagerHandler G (fbTable (usesFallback S G pk sk c) s H Hfb) ⟨sk, pk, s⟩ c)
        logM prog []
      change (OracleComp.interpret (m := PMF) _ prog) true = _
      rw [← hm, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    have hM_eq : runMask b pk sk s G H Hfb m kRand true =
        L₂.toOuterMeasure {x | x.1 = true ∧ s ∉ x.2} := by
      change (OracleComp.interpret (m := PMF) _ (maskHitSeed s prog false)) true = _
      rw [interpret_maskHitSeed_eq_log _ s prog false [] (by simp),
        ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      exact congrArg L₂.toOuterMeasure (Set.ext fun x => by simp)
    have hM_eq_L₁ : L₂.toOuterMeasure {x | x.1 = true ∧ s ∉ x.2} =
        L₁.toOuterMeasure {x | x.1 = true ∧ s ∉ x.2} := by
      simp only [PMF.toOuterMeasure_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x.1 = true ∧ s ∉ x.2
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          show x = (x.1, x.2) from rfl, hiub.run_apply prog [] x.1 x.2 hx.2]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hH_eq : runHit b pk sk s G H Hfb m kRand true =
        L₁.toOuterMeasure {x | s ∈ x.2} := by
      have hindep : S.eagerFbHandler G H Hfb ⟨sk, pk, m⟩ c =
          S.eagerFbHandler G H Hfb ⟨sk, pk, s⟩ c := by
        funext q; cases q <;> rfl
      rw [show runHit b pk sk s G H Hfb m kRand true =
          (L₂.map fun x => decide (s ∈ x.2)) true by simp [runHit, L₂, hindep, c, prog]]
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show ((fun x : Bool × List M => decide (s ∈ x.2)) ⁻¹' {true}) = {x | s ∈ x.2} from
          Set.ext fun x => by simp]
      exact (hiub.bad_eq prog []).symm
    rw [hR_eq, hM_eq, hM_eq_L₁, hH_eq]
    constructor
    · exact L₁.toOuterMeasure.mono fun x hx => hx.1
    · calc L₁.toOuterMeasure {x | x.1 = true}
          ≤ L₁.toOuterMeasure ({x | x.1 = true ∧ s ∉ x.2} ∪ {x | s ∈ x.2}) :=
            L₁.toOuterMeasure.mono fun x hx => by
              by_cases hs : s ∈ x.2
              · exact Or.inr hs
              · exact Or.inl ⟨hx, hs⟩
        _ ≤ _ := MeasureTheory.measure_union_le _ _
  -- Lift pointwise sandwich through `expect`.
  have hexpect_mono (F₁ F₂ : _ → _ → _ → _ → _ → _ → _ → _ → PMF Bool)
      (hle : ∀ pk sk s G H Hfb m kRand,
        F₁ pk sk s G H Hfb m kRand true ≤ F₂ pk sk s G H Hfb m kRand true) :
      expect F₁ true ≤ expect F₂ true := by
    have hstep {α : Type} (μ : PMF α) (f g : α → PMF Bool)
        (h : ∀ a, f a true ≤ g a true) : μ.bind f true ≤ μ.bind g true := by
      simp only [PMF.bind_apply]
      exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
    exact hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
      hstep _ _ _ fun _ => hstep _ _ _ fun _ => hstep _ _ _ fun _ =>
      hstep _ _ _ fun _ => hle _ _ _ _ _ _ _ _
  have hexpect_add (F₁ F₂ F₃ : _ → _ → _ → _ → _ → _ → _ → _ → PMF Bool)
      (hle : ∀ pk sk s G H Hfb m kRand,
        F₁ pk sk s G H Hfb m kRand true ≤
          F₂ pk sk s G H Hfb m kRand true + F₃ pk sk s G H Hfb m kRand true) :
      expect F₁ true ≤ expect F₂ true + expect F₃ true := by
    iterate 7
      refine Probability.PMF.bind_apply_le_add_on_support _ _ fun _ _ => ?_
    exact hle _ _ _ _ _ _ _ _
  -- Bound `expect (runHit b) true ≤ qH / |M|`.
  have hhit_le (b : Bool) : expect (runHit b) true ≤ qH * ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) := by
    have hp : ∀ s, ProbComp.eval S.sampleMsg s ≤ ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) := fun s => by
      rw [hmsg, PMF.uniformOfFintype_apply, ENNReal.coe_inv (by simp), ENNReal.coe_natCast]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    iterate 5
      rw [PMF.bind_comm (ProbComp.eval S.sampleMsg)]
      refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    dsimp only [runHit, PMF.map]
    rw [PMF.bind_comm (ProbComp.eval S.sampleMsg)]
    refine Probability.PMF.bind_apply_le_on_support _ fun x hx => ?_
    have hlen : x.2.length ≤ qH := by
      simpa using (hq _).2.measure_le _ List.length
        (fun q st res st' hmem => by
          rw [show st' = logM q st from snd_eq_of_mem_support_map_pair hmem]
          exact length_logM q st)
        hx
    have hμ : ∀ s, ((ProbComp.eval S.sampleMsg).map id) s ≤ ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) :=
      fun s => by rw [PMF.map_id]; exact hp s
    change ((ProbComp.eval S.sampleMsg).map fun s => decide (s ∈ x.2)) true ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    calc (ProbComp.eval S.sampleMsg).toOuterMeasure ((fun s => decide (s ∈ x.2)) ⁻¹' {true})
        ≤ (ProbComp.eval S.sampleMsg).toOuterMeasure
            {a | ∃ e ∈ x.2.map (·, ()), e.1 = id a} :=
          (ProbComp.eval S.sampleMsg).toOuterMeasure.mono fun a ha => by simpa using ha
      _ ≤ (x.2.map (·, ())).length * ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) :=
          RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ _
      _ ≤ qH * ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) := by
          rw [List.length_map]; gcongr
  -- Convert the two-sided sandwich to reals and combine `b = false` and `b = true`!
  have hlo (b : Bool) :
      (expect (runMask b) true).toReal ≤ (expect (runReal b) true).toReal :=
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hexpect_mono _ _ fun _ _ _ _ _ _ _ _ =>
      (hpt b _ _ _ _ _ _ _ _).1)
  have hhi (b : Bool) :
      (expect (runReal b) true).toReal ≤
        (expect (runMask b) true).toReal + qH / Fintype.card M := by
    have h1 := hexpect_add (runReal b) (runMask b) (runHit b)
      (fun pk sk s G H Hfb m kRand => (hpt b pk sk s G H Hfb m kRand).2)
    have h2 : expect (runReal b) true ≤
        expect (runMask b) true + qH * ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) :=
      h1.trans (add_le_add le_rfl (hhit_le b))
    have hne : (qH : ℝ≥0∞) * ((Fintype.card M : ℝ≥0)⁻¹ : ℝ≥0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
    have h3 := ENNReal.toReal_le_add h2 (PMF.apply_ne_top _ _) hne
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, div_eq_mul_inv] using h3
  have habs_main :
      |(expect (runReal false) true).toReal - (expect (runReal true) true).toReal| ≤
        |(expect (runMask false) true).toReal - (expect (runMask true) true).toReal| +
          qH / Fintype.card M := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [hhi false, hlo true, le_abs_self ((expect (runMask false) true).toReal -
        (expect (runMask true) true).toReal)]
    · linarith [hhi true, hlo false, neg_le_abs ((expect (runMask false) true).toReal -
        (expect (runMask true) true).toReal)]
  -- Bound `|(expect (runMask false) true).toReal - (expect (runMask true) true).toReal|` by the
  -- `sampleMsg`-average of `Game.advantage`.
  have hmask_diff :
      |(expect (runMask false) true).toReal - (expect (runMask true) true).toReal| ≤
        ∑' s : M, (ProbComp.eval S.sampleMsg s).toReal *
          (Game.advantage (ProbComp.eval (S.coupledGame (maskAdversary s A) false))
            (ProbComp.eval (S.coupledGame (maskAdversary s A) true)) : ℝ) := by
    rw [hmask_eq false, hmask_eq true, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
      tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, Game.coe_advantage]
    rfl
  rw [Game.coe_advantage, hreal_eq false, hreal_eq true]
  exact habs_main.trans (by linarith)

/-! #### 2. Direct challenge hop for perfectly correct PKEs (saving factor 2 on `Pr[OW]`) -/

private def genHashG [DecidableEq M] (gs : M → ProbComp R) (m : M) :
    StateT (SimState M R CT K) ProbComp R :=
  RandomOracle.zoomStateT (fun st => st.gCache) (fun st c => { st with gCache := c })
    (memoize (fun _ => gs m) m)

private def genHashHq [DecidableEq CT] (hs : CT → ProbComp K) (c : CT) :
    StateT (SimState M R CT K) ProbComp K :=
  RandomOracle.zoomStateT SimState.hqCache (fun st c' => { st with hqCache := c' })
    (memoize (fun _ => hs c) c)

private def coupledGenHandler [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (cStar : CT) (q : ROQuery M CT) :
    StateT (SimState M R CT K) ProbComp (ROResp R K q) :=
  ROQuery.dispatch (genHashG gs)
    (fun
      | (false, m, c) => do
        let r ← genHashG gs m
        if S.pke.encDet pk m r = c ∧ S.pke.dec sk c = some m then genHashHq hs c
        else simHashHRaw S.sampleKey (false, m, c)
      | (true, m, c) => simHashHRaw S.sampleKey (true, m, c))
    (filterDecaps (genHashHq hs) (fun _ _ => true)) cStar q

private noncomputable def coupledGenRun [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (A : ROAdversary PK M R CT K)
    (cStar : CT) (k : K) (st : SimState M R CT K) : PMF (Bool × SimState M R CT K) :=
  (OracleComp.interpret (m := StateT (SimState M R CT K) PMF)
    (fun q s => ProbComp.eval (coupledGenHandler S pk sk gs hs cStar q s))
    (A ⟨pk, cStar, k⟩)).run st

private def progG [DecidableEq M] (S : FujisakiOkamoto.Scheme PK SK M R CT K)
    (mStar : M) (rStar : R) (m : M) : ProbComp R :=
  if m = mStar then pure rStar else S.pke.sampleCoins

private def progHq [DecidableEq CT] (S : FujisakiOkamoto.Scheme PK SK M R CT K)
    (cStar : CT) (kq : K) (c : CT) : ProbComp K :=
  if c = cStar then pure kq else S.sampleKey

private theorem suffix_of_mem_support_memoize {α β : Type} [BEq α] (d : α → PMF β) (y : α)
    (L : List (α × β)) (p : β × List (α × β)) (hp : p ∈ (memoize d y L).support) : L <:+ p.2 := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hp with ⟨-, h⟩ | ⟨-, -, h⟩ <;>
    simp [h, List.suffix_cons]

private theorem isSome_lookup_of_suffix {α β : Type} [BEq α] {L₁ L₂ : List (α × β)}
    (h : L₁ <:+ L₂) (x : α) (hx : (L₁.lookup x).isSome) : (L₂.lookup x).isSome := by
  by_contra hnone
  exact Option.not_isSome_iff_eq_none.mpr
    (h.lookup_eq_none (Option.not_isSome_iff_eq_none.mp hnone)) hx

private theorem lookup_isSome_of_mem_support_memoize {α β : Type} [BEq α] [LawfulBEq α]
    (d : α → PMF β) (x : α) (L : List (α × β)) (hL : L.lookup x = none)
    (p : β × List (α × β)) (hp : p ∈ (memoize d x L).support) : (p.2.lookup x).isSome := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hp with ⟨h, -⟩ | ⟨-, -, h⟩
  · rw [hL] at h; cases h
  · rw [h]; simp

private theorem zoomMemoize_agree {α β σ : Type} [DecidableEq α]
    (get : σ → List (α × β)) (set : σ → List (α × β) → σ) (hget : ∀ s p, get (set s p) = p)
    {d₁ d₂ : α → ProbComp β} {xStar : α} (hd : ∀ x, x ≠ xStar → d₁ x = d₂ x)
    (x : α) (s : σ) (hs : (get s).lookup xStar = none) (z : β × σ)
    (hz : (get z.2).lookup xStar = none) :
    ProbComp.eval (RandomOracle.zoomStateT get set (memoize (fun _ => d₁ x) x) s) z =
      ProbComp.eval (RandomOracle.zoomStateT get set (memoize (fun _ => d₂ x) x) s) z := by
  rw [RandomOracle.eval_zoomStateT_memoize, RandomOracle.eval_zoomStateT_memoize]
  by_cases hx : x = xStar
  · subst hx
    have hzero (d : α → ProbComp β) :
        ((memoize (fun _ => ProbComp.eval (d x)) x (get s)).map
          fun p => (p.1, set s p.2)) z = 0 := by
      refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => ?_
      supp_cases hmem with ⟨p, hp, rfl⟩
      exact absurd (lookup_isSome_of_mem_support_memoize _ x (get s) hs p hp)
        (by simpa only [hget, ← Option.not_isSome_iff_eq_none] using hz)
    rw [hzero, hzero]
  · cases (get s).lookup x <;> simp [memoize, hd x hx]

private theorem eval_coupledGenHandler_H_false [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (cStar : CT) (m : M) (c : CT)
    (s : SimState M R CT K) :
    ProbComp.eval (coupledGenHandler S pk sk gs hs cStar (.H (false, m, c)) s) =
      (ProbComp.eval (genHashG gs m s)).bind fun z =>
        if S.pke.encDet pk m z.1 = c ∧
          S.pke.dec sk c = some m then ProbComp.eval (genHashHq hs c z.2)
        else ProbComp.eval (simHashHRaw S.sampleKey (false, m, c) z.2) := by
  dsimp only [coupledGenHandler, ROQuery.dispatch, Bind.bind, StateT.bind]
  erw [ProbComp.eval_bind]
  exact congrArg _ (funext fun z => by split_ifs <;> rfl)

private theorem genHashG_mono [DecidableEq M] (gs : M → ProbComp R) (m : M)
    (s : SimState M R CT K) (x : R × SimState M R CT K)
    (hx : x ∈ (ProbComp.eval (genHashG gs m s)).support) :
    s.gCache <:+ x.2.gCache ∧ x.2.hqCache = s.hqCache ∧ (m, x.1) ∈ x.2.gCache := by
  supp_cases hx [genHashG, RandomOracle.eval_zoomStateT_memoize] with ⟨p, hp, rfl⟩
  refine ⟨suffix_of_mem_support_memoize _ _ _ p hp, rfl, ?_⟩
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hp with ⟨hl, hnext⟩ | ⟨-, -, hnext⟩
  · obtain ⟨l₁, l₂, hlist, -⟩ := List.lookup_eq_some_iff.mp hl
    simp [hnext, hlist]
  · simp [hnext]

private theorem genHashHq_mono [DecidableEq CT] (hs : CT → ProbComp K) (c cStar : CT)
    (s : SimState M R CT K) (x : K × SimState M R CT K)
    (hx : x ∈ (ProbComp.eval (genHashHq hs c s)).support) :
    x.2.gCache = s.gCache ∧ s.hqCache <:+ x.2.hqCache ∧
      ((x.2.hqCache.lookup cStar).isSome → c = cStar ∨ (s.hqCache.lookup cStar).isSome) := by
  supp_cases hx [genHashHq, RandomOracle.eval_zoomStateT_memoize] with ⟨p, hp, rfl⟩
  refine ⟨rfl, suffix_of_mem_support_memoize _ _ _ p hp, fun h => ?_⟩
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hp with ⟨-, hnext⟩ | ⟨-, -, hnext⟩
  · exact Or.inr (hnext ▸ h)
  · obtain ⟨q, hq, hqk⟩ := List.lookup_isSome_iff.mp (hnext ▸ h)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (eq_of_beq hqk).symm
    · exact Or.inr (List.lookup_isSome_iff.mpr ⟨q, hq, hqk⟩)

private theorem simHashHRaw_mono [DecidableEq M] [DecidableEq CT] (sk : ProbComp K)
    (x : Bool × M × CT) (s : SimState M R CT K) (z : K × SimState M R CT K)
    (hz : z ∈ (ProbComp.eval (simHashHRaw sk x s)).support) :
    z.2.gCache = s.gCache ∧ z.2.hqCache = s.hqCache := by
  supp_cases hz [simHashHRaw, RandomOracle.eval_zoomStateT_memoize] with ⟨_, -, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem eval_coupledGenHandler_decaps_eq [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (cStar : CT)
    (s : SimState M R CT K) :
    ProbComp.eval (coupledGenHandler S pk sk gs hs cStar (.decaps cStar) s) =
      PMF.pure (none, s) := by
  simp only [coupledGenHandler, ROQuery.dispatch, ↓reduceIte]
  exact ProbComp.eval_pure (none, s)

private theorem eval_coupledGenHandler_decaps_ne [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) {cStar c : CT} (hc : c ≠ cStar)
    (s : SimState M R CT K) :
    ProbComp.eval (coupledGenHandler S pk sk gs hs cStar (.decaps c) s) =
      (ProbComp.eval (genHashHq hs c s)).map fun z => (some z.1, z.2) := by
  simp only [coupledGenHandler, ROQuery.dispatch, hc, ↓reduceIte, filterDecaps, Bool.cond_true]
  change ProbComp.eval (genHashHq hs c s >>= fun z => pure (some z.1, z.2)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  rfl

private theorem bind_apply_eq_of_good {α β σ : Type} {μ₁ μ₂ : PMF (α × σ)}
    {f₁ f₂ : α × σ → PMF (β × σ)} {bad : σ → Prop}
    (hμ : ∀ z, ¬bad z.2 → μ₁ z = μ₂ z)
    (hf : ∀ z, ¬bad z.2 → ∀ y, ¬bad y.2 → f₁ z y = f₂ z y)
    (habs₁ : ∀ z, bad z.2 → ∀ y ∈ (f₁ z).support, bad y.2)
    (habs₂ : ∀ z, bad z.2 → ∀ y ∈ (f₂ z).support, bad y.2)
    (y : β × σ) (hy : ¬bad y.2) :
    μ₁.bind f₁ y = μ₂.bind f₂ y := by
  simp only [PMF.bind_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : bad z.2
  · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => hy (habs₁ z hz y hm),
      (PMF.apply_eq_zero_iff _ _).mpr fun hm => hy (habs₂ z hz y hm), mul_zero, mul_zero]
  · rw [hμ z hz, hf z hz y hy]

private theorem coupledGenHandler_mono [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (cStar : CT)
    (q : ROQuery M CT) (s : SimState M R CT K) (x : ROResp R K q × SimState M R CT K)
    (hx : x ∈ (ProbComp.eval (coupledGenHandler S pk sk gs hs cStar q s)).support) :
    s.gCache <:+ x.2.gCache ∧ s.hqCache <:+ x.2.hqCache := by
  rcases q with m | ⟨_ | _, m, c⟩ | c
  · have h := genHashG_mono gs m s x hx; exact ⟨h.1, h.2.1 ▸ List.suffix_refl _⟩
  · rw [eval_coupledGenHandler_H_false] at hx
    supp_cases hx with ⟨z, hz, ⟨-, hx⟩ | ⟨-, hx⟩⟩
    · have hg := genHashG_mono gs m s z hz
      have hq := genHashHq_mono hs c cStar z.2 x hx
      exact ⟨hq.1 ▸ hg.1, hg.2.1 ▸ hq.2.1⟩
    · have hg := genHashG_mono gs m s z hz
      have hr := simHashHRaw_mono S.sampleKey _ z.2 x hx
      exact ⟨hr.1 ▸ hg.1, (hr.2.trans hg.2.1) ▸ List.suffix_refl _⟩
  · have hr := simHashHRaw_mono S.sampleKey _ s x hx
    exact ⟨hr.1 ▸ List.suffix_refl _, hr.2 ▸ List.suffix_refl _⟩
  · by_cases hc : c = cStar
    · subst hc
      rw [eval_coupledGenHandler_decaps_eq, PMF.mem_support_pure_iff] at hx
      rw [hx]; exact ⟨List.suffix_refl _, List.suffix_refl _⟩
    · rw [eval_coupledGenHandler_decaps_ne S pk sk gs hs hc, PMF.mem_support_map_iff] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hq := genHashHq_mono hs c cStar s z hz
      exact ⟨hq.1 ▸ List.suffix_refl _, hq.2.1⟩

/-- If `dec sk cStar = some mStar`, then in any run of `coupledGenHandler` from empty caches,
caching `cStar` in `hqCache` forces `mStar` to be cached in `gCache`. -/
private theorem coupledGenRun_hqCache_implies_gCache [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) (hs : CT → ProbComp K) (A : ROAdversary PK M R CT K)
    (mStar : M) (cStar : CT) (k : K) (hdec : S.pke.dec sk cStar = some mStar)
    {x : Bool × SimState M R CT K}
    (hx : x ∈ (coupledGenRun S pk sk gs hs A cStar k {}).support)
    (hhq : (x.2.hqCache.lookup cStar).isSome) : (x.2.gCache.lookup mStar).isSome := by
  refine OracleComp.run_interpret_invariant _
    (fun st : SimState M R CT K =>
      (st.hqCache.lookup cStar).isSome → (st.gCache.lookup mStar).isSome)
    (fun q s hs_inv a s' hmem hq' => ?_) _ _ (by simp) x.1 x.2 hx hhq
  rcases q with m | ⟨_ | _, m, c⟩ | c
  · have hg := genHashG_mono gs m s (a, s') hmem
    exact isSome_lookup_of_suffix hg.1 mStar (hs_inv (hg.2.1 ▸ hq'))
  · rw [eval_coupledGenHandler_H_false] at hmem
    supp_cases hmem with ⟨z, hz, ⟨⟨_, hdc⟩, hmem'⟩ | ⟨-, hmem'⟩⟩
    · have hg := genHashG_mono gs m s z hz
      have hq := genHashHq_mono hs c cStar z.2 (a, s') hmem'
      rcases hq.2.2 hq' with rfl | hold
      · have hm : m = mStar := Option.some.inj (hdc.symm.trans hdec)
        subst hm
        rw [hq.1]
        exact List.lookup_isSome_iff.mpr ⟨(m, z.1), hg.2.2, beq_self_eq_true m⟩
      · exact isSome_lookup_of_suffix (hq.1 ▸ hg.1) mStar (hs_inv (hg.2.1 ▸ hold))
    · have hg := genHashG_mono gs m s z hz
      have hr := simHashHRaw_mono S.sampleKey _ z.2 (a, s') hmem'
      exact isSome_lookup_of_suffix (hr.1 ▸ hg.1) mStar (hs_inv ((hr.2.trans hg.2.1) ▸ hq'))
  · have hr := simHashHRaw_mono S.sampleKey _ s (a, s') hmem
    rw [hr.1]; exact hs_inv (hr.2 ▸ hq')
  · by_cases hc : c = cStar
    · subst hc
      rw [eval_coupledGenHandler_decaps_eq, PMF.mem_support_pure_iff] at hmem
      exact (Prod.mk.inj hmem).2 ▸ hs_inv ((Prod.mk.inj hmem).2 ▸ hq')
    · rw [eval_coupledGenHandler_decaps_ne S pk sk gs hs hc, PMF.mem_support_map_iff] at hmem
      obtain ⟨z, hz, hmk⟩ := hmem
      have hs' : s' = z.2 := (Prod.mk.inj hmk).2.symm
      subst hs'
      have hq := genHashHq_mono hs c cStar s z hz
      rw [hq.1]
      exact hs_inv ((hq.2.2 hq').resolve_left hc)

/-- Two `coupledGenHandler`s sharing the same `gs` and agreeing on `hs` away from `cStar` are
identical until `cStar` is cached in `hqCache`. -/
private theorem identicalUntilBad_coupledGenHandler_hq [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (gs : M → ProbComp R) {hs₁ hs₂ : CT → ProbComp K} (cStar : CT)
    (hhs : ∀ c, c ≠ cStar → hs₁ c = hs₂ c) :
    OracleComp.IdenticalUntilBad
      (fun q s => ProbComp.eval (coupledGenHandler S pk sk gs hs₁ cStar q s))
      (fun q s => ProbComp.eval (coupledGenHandler S pk sk gs hs₂ cStar q s))
      (fun s => (s.hqCache.lookup cStar).isSome) where
  agree q s hs a s' hs' := by
    have hsq : s.hqCache.lookup cStar = none := Option.not_isSome_iff_eq_none.mp hs
    have hsq' : s'.hqCache.lookup cStar = none := Option.not_isSome_iff_eq_none.mp hs'
    rcases q with m | ⟨_ | _, m, c⟩ | c
    · rfl
    · rw [eval_coupledGenHandler_H_false, eval_coupledGenHandler_H_false]
      simp only [PMF.bind_apply]
      refine tsum_congr fun z => ?_
      by_cases hz : z ∈ (ProbComp.eval (genHashG gs m s)).support
      · have hzq : z.2.hqCache.lookup cStar = none := (genHashG_mono gs m s z hz).2.1 ▸ hsq
        congr 1
        split_ifs
        · exact zoomMemoize_agree SimState.hqCache (fun s c => { s with hqCache := c })
            (fun _ _ => rfl) hhs c z.2 hzq (a, s') hsq'
        · rfl
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, zero_mul, zero_mul]
    · rfl
    · by_cases hc : c = cStar
      · subst hc
        rw [eval_coupledGenHandler_decaps_eq, eval_coupledGenHandler_decaps_eq]
      · rw [eval_coupledGenHandler_decaps_ne S pk sk gs hs₁ hc,
          eval_coupledGenHandler_decaps_ne S pk sk gs hs₂ hc,
          PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z => ?_
        by_cases hmk : (a, s') = (some z.1, z.2)
        · have hz2 : z.2 = s' := (Prod.mk.inj hmk).2.symm
          simp only [hmk, ↓reduceIte]
          exact zoomMemoize_agree SimState.hqCache (fun s c => { s with hqCache := c })
            (fun _ _ => rfl) hhs c s hsq z (hz2 ▸ hsq')
        · simp only [hmk, ↓reduceIte]
  absorb_first q s hs x hx :=
    isSome_lookup_of_suffix (coupledGenHandler_mono S pk sk gs hs₁ cStar q s x hx).2 cStar hs
  absorb_second q s hs x hx :=
    isSome_lookup_of_suffix (coupledGenHandler_mono S pk sk gs hs₂ cStar q s x hx).2 cStar hs

/-- Two `coupledGenHandler`s whose `gs` differ only at `mStar` and `hs` differ only at `cStar` are
identical until `mStar` is cached in `gCache` or `cStar` is cached in `hqCache`. -/
private theorem identicalUntilBad_coupledGenHandler_both [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    {gs₁ gs₂ : M → ProbComp R} {hs₁ hs₂ : CT → ProbComp K} (mStar : M) (cStar : CT)
    (hgs : ∀ m, m ≠ mStar → gs₁ m = gs₂ m) (hhs : ∀ c, c ≠ cStar → hs₁ c = hs₂ c) :
    OracleComp.IdenticalUntilBad
      (fun q s => ProbComp.eval (coupledGenHandler S pk sk gs₁ hs₁ cStar q s))
      (fun q s => ProbComp.eval (coupledGenHandler S pk sk gs₂ hs₂ cStar q s))
      (fun s => (s.gCache.lookup mStar).isSome ∨ (s.hqCache.lookup cStar).isSome) where
  agree q s hs a s' hs' := by
    have hnot (t : SimState M R CT K)
        (h : ¬((t.gCache.lookup mStar).isSome ∨ (t.hqCache.lookup cStar).isSome)) :
        t.gCache.lookup mStar = none ∧ t.hqCache.lookup cStar = none := by
      simpa only [not_or, Option.not_isSome_iff_eq_none] using h
    obtain ⟨hsg, hsq⟩ := hnot s hs
    obtain ⟨hsg', hsq'⟩ := hnot s' hs'
    rcases q with m | ⟨_ | _, m, c⟩ | c
    · exact zoomMemoize_agree (fun s : SimState M R CT K => s.gCache)
        (fun s c => { s with gCache := c }) (fun _ _ => rfl) hgs m s hsg (a, s') hsg'
    · rw [eval_coupledGenHandler_H_false, eval_coupledGenHandler_H_false]
      refine bind_apply_eq_of_good
        (bad := fun t : SimState M R CT K =>
          (t.gCache.lookup mStar).isSome ∨ (t.hqCache.lookup cStar).isSome)
        (fun z hz => zoomMemoize_agree (fun s : SimState M R CT K => s.gCache)
          (fun s c => { s with gCache := c }) (fun _ _ => rfl) hgs m s hsg z (hnot z.2 hz).1)
        (fun z hz y hy => by
          split_ifs
          · exact zoomMemoize_agree SimState.hqCache (fun s c => { s with hqCache := c })
              (fun _ _ => rfl) hhs c z.2 (hnot z.2 hz).2 y (hnot y.2 hy).2
          · rfl) ?_ ?_ (a, s') hs'
      all_goals
        intro z hz y hy
        supp_cases hy with ⟨-, hy⟩ | ⟨-, hy⟩
        · have hq := genHashHq_mono _ c cStar z.2 y hy
          exact hz.imp (fun hg => hq.1 ▸ hg) (isSome_lookup_of_suffix hq.2.1 cStar)
        · have hr := simHashHRaw_mono S.sampleKey _ z.2 y hy
          exact hz.imp (fun hg => hr.1 ▸ hg) (fun hq => hr.2 ▸ hq)
    · rfl
    · by_cases hc : c = cStar
      · subst hc
        rw [eval_coupledGenHandler_decaps_eq, eval_coupledGenHandler_decaps_eq]
      · rw [eval_coupledGenHandler_decaps_ne S pk sk gs₁ hs₁ hc,
          eval_coupledGenHandler_decaps_ne S pk sk gs₂ hs₂ hc,
          PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun z => ?_
        by_cases hmk : (a, s') = (some z.1, z.2)
        · have hz2 : z.2 = s' := (Prod.mk.inj hmk).2.symm
          simp only [hmk, ↓reduceIte]
          exact zoomMemoize_agree SimState.hqCache (fun s c => { s with hqCache := c })
            (fun _ _ => rfl) hhs c s hsq z (hz2 ▸ hsq')
        · simp only [hmk, ↓reduceIte]
  absorb_first q s hs x hx :=
    let h := coupledGenHandler_mono S pk sk gs₁ hs₁ cStar q s x hx
    hs.imp (isSome_lookup_of_suffix h.1 mStar) (isSome_lookup_of_suffix h.2 cStar)
  absorb_second q s hs x hx :=
    let h := coupledGenHandler_mono S pk sk gs₂ hs₂ cStar q s x hx
    hs.imp (isSome_lookup_of_suffix h.1 mStar) (isSome_lookup_of_suffix h.2 cStar)

/-- Association-list invariant: `x` is either absent or mapped to `v`. -/
private def LookupNoneOr {α β : Type} [BEq α] (x : α) (v : β) (L : List (α × β)) : Prop :=
  L.lookup x = none ∨ L.lookup x = some v

/-- Moving the programmed entries to the end of `gCache` and `hqCache`. -/
private def presetState [DecidableEq M] [DecidableEq CT]
    (mStar : M) (rStar : R) (cStar : CT) (kq : K)
    (s : SimState M R CT K) : SimState M R CT K :=
  { s with gCache := ens mStar rStar s.gCache, hqCache := ens cStar kq s.hqCache }

private def PresetInv [DecidableEq M] [DecidableEq CT]
    (mStar : M) (rStar : R) (cStar : CT) (kq : K)
    (s : SimState M R CT K) : Prop :=
  LookupNoneOr mStar rStar s.gCache ∧ LookupNoneOr cStar kq s.hqCache

private theorem lookupNoneOr_memoize {α β : Type} [DecidableEq α] (d : PMF β) (x : α) (v : β)
    (y : α) (L : List (α × β)) (hL : LookupNoneOr x v L) (p : β × List (α × β))
    (hp : p ∈ (memoize (fun _ => if y = x then PMF.pure v else d) y L).support) :
    LookupNoneOr x v p.2 := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hp with ⟨-, h⟩ | ⟨-, hw, h⟩
  · exact h ▸ hL
  · rw [h]
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, PMF.mem_support_pure_iff] at hw
      exact Or.inr (by simp [hw])
    · simpa [LookupNoneOr, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hy)] using hL

private theorem memoize_ens {α β : Type} [DecidableEq α] (d : PMF β) (x : α) (v : β) (y : α)
    (L : List (α × β)) (hL : LookupNoneOr x v L) :
    (memoize (fun _ => if y = x then PMF.pure v else d) y L).map
        (fun p => (p.1, ens x v p.2)) =
      memoize (fun _ => d) y (ens x v L) := by
  by_cases hy : y = x
  · subst hy
    rw [memoize_of_some (fun _ => d) y (ens y v L) v (by simp [lookup_ens])]
    rcases hL with hL | hL
    · simp [memoize_of_none _ _ _ hL, ens, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    · simp [memoize_of_some _ _ _ v hL, PMF.monad_pure_eq_pure]
  · have hlook : (ens x v L).lookup y = L.lookup y := by simp [lookup_ens, hy]
    cases h : L.lookup y with
    | some w =>
      rw [memoize_of_some _ _ _ w h, memoize_of_some _ _ _ w (hlook.trans h),
        PMF.monad_pure_eq_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
    | none =>
      rw [memoize_of_none _ _ _ h, memoize_of_none _ _ _ (hlook.trans h)]
      simp [hy, ens, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]

private theorem zoomMemoize_presetState {α β σ : Type} [DecidableEq α]
    (get : σ → List (α × β)) (set : σ → List (α × β) → σ) (f : σ → σ)
    (x : α) (v : β) (y : α) (d₁ d₂ : ProbComp β) (s : σ)
    (hd : ProbComp.eval d₁ = if y = x then PMF.pure v else ProbComp.eval d₂)
    (hs : LookupNoneOr x v (get s)) (hget : get (f s) = ens x v (get s))
    (hset : ∀ p, f (set s p) = set (f s) (ens x v p)) :
    (ProbComp.eval (RandomOracle.zoomStateT get set (memoize (fun _ => d₁) y) s)).map
        (fun z => (z.1, f z.2)) =
      ProbComp.eval (RandomOracle.zoomStateT get set (memoize (fun _ => d₂) y) (f s)) := by
  rw [RandomOracle.eval_zoomStateT_memoize, RandomOracle.eval_zoomStateT_memoize, hd, hget,
    ← memoize_ens (ProbComp.eval d₂) x v y (get s) hs, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  exact Prod.ext rfl (hset p.2)

private theorem coupledGenRun_preset_eq [DecidableEq M] [DecidableEq CT]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (A : ROAdversary PK M R CT K) (mStar : M) (rStar : R) (cStar : CT) (kq k : K) :
    (coupledGenRun S pk sk (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey) A cStar k
        { gCache := [(mStar, rStar)], hqCache := [(cStar, kq)] }).map Prod.fst =
      (coupledGenRun S pk sk (progG S mStar rStar) (progHq S cStar kq) A cStar k {}).map
        Prod.fst := by
  have hevalG (m : M) : ProbComp.eval (progG S mStar rStar m) =
      if m = mStar then PMF.pure rStar else ProbComp.eval S.pke.sampleCoins := by
    unfold progG; split_ifs <;> simp [ProbComp.eval_pure]
  have hevalHq (c : CT) : ProbComp.eval (progHq S cStar kq c) =
      if c = cStar then PMF.pure kq else ProbComp.eval S.sampleKey := by
    unfold progHq; split_ifs <;> simp [ProbComp.eval_pure]
  have hinvG (m : M) (s : SimState M R CT K) (hs : PresetInv mStar rStar cStar kq s)
      (z : R × SimState M R CT K)
      (hz : z ∈ (ProbComp.eval (genHashG (progG S mStar rStar) m s)).support) :
      PresetInv mStar rStar cStar kq z.2 := by
    supp_cases hz [genHashG, RandomOracle.eval_zoomStateT_memoize, hevalG] with ⟨p, hp, rfl⟩
    exact ⟨lookupNoneOr_memoize _ _ _ _ _ hs.1 p hp, hs.2⟩
  have hinvHq (c : CT) (s : SimState M R CT K) (hs : PresetInv mStar rStar cStar kq s)
      (z : K × SimState M R CT K)
      (hz : z ∈ (ProbComp.eval (genHashHq (progHq S cStar kq) c s)).support) :
      PresetInv mStar rStar cStar kq z.2 := by
    supp_cases hz [genHashHq, RandomOracle.eval_zoomStateT_memoize, hevalHq] with ⟨p, hp, rfl⟩
    exact ⟨hs.1, lookupNoneOr_memoize _ _ _ _ _ hs.2 p hp⟩
  have hsim := OracleComp.run_interpret_map_state_of_invariant
    (fun q s => ProbComp.eval
      (coupledGenHandler S pk sk (progG S mStar rStar) (progHq S cStar kq) cStar q s))
    (fun q s => ProbComp.eval
      (coupledGenHandler S pk sk (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey) cStar q s))
    (presetState mStar rStar cStar kq) (PresetInv mStar rStar cStar kq)
    (fun q s hs a s' hx => by
      rcases q with m | ⟨_ | _, m, c⟩ | c
      · exact hinvG m s hs (a, s') hx
      · rw [eval_coupledGenHandler_H_false] at hx
        supp_cases hx with ⟨z, hz, ⟨-, hx⟩ | ⟨-, hx⟩⟩
        · exact hinvHq c z.2 (hinvG m s hs z hz) (a, s') hx
        · have hr := simHashHRaw_mono S.sampleKey _ z.2 (a, s') hx
          have hgz := hinvG m s hs z hz
          exact ⟨hr.1 ▸ hgz.1, hr.2 ▸ hgz.2⟩
      · have hr := simHashHRaw_mono S.sampleKey _ s (a, s') hx
        exact ⟨hr.1 ▸ hs.1, hr.2 ▸ hs.2⟩
      · by_cases hc : c = cStar
        · subst hc
          rw [eval_coupledGenHandler_decaps_eq, PMF.mem_support_pure_iff] at hx
          exact (Prod.mk.inj hx).2 ▸ hs
        · rw [eval_coupledGenHandler_decaps_ne S pk sk _ _ hc, PMF.mem_support_map_iff] at hx
          obtain ⟨z, hz, hmk⟩ := hx
          exact (Prod.mk.inj hmk).2 ▸ hinvHq c s hs z hz)
    (fun q s hs => by
      have hraw (y s₁) :
          (ProbComp.eval (simHashHRaw S.sampleKey y s₁)).map
              (fun x => (x.1, presetState mStar rStar cStar kq x.2)) =
            ProbComp.eval (simHashHRaw S.sampleKey y (presetState mStar rStar cStar kq s₁)) := by
        simp only [simHashHRaw, RandomOracle.eval_zoomStateT_memoize, PMF.map_comp]
        rfl
      rcases q with m | ⟨_ | _, m, c⟩ | c
      · exact zoomMemoize_presetState (fun s : SimState M R CT K => s.gCache)
          (fun s c => { s with gCache := c }) (presetState mStar rStar cStar kq) mStar rStar m
          _ _ s (hevalG m) hs.1 rfl fun _ => rfl
      · rw [eval_coupledGenHandler_H_false, eval_coupledGenHandler_H_false, PMF.map_bind]
        dsimp only [genHashG]
        rw [← zoomMemoize_presetState (fun s : SimState M R CT K => s.gCache)
            (fun s c => { s with gCache := c }) (presetState mStar rStar cStar kq) mStar rStar m
            _ _ s (hevalG m) hs.1 rfl fun _ => rfl, PMF.bind_map]
        apply Probability.PMF.bind_congr_on_support
        intro z hz
        have hz' := hinvG m s hs z hz
        dsimp only [Function.comp_apply]
        split_ifs
        · exact zoomMemoize_presetState SimState.hqCache (fun s c => { s with hqCache := c })
            (presetState mStar rStar cStar kq) cStar kq c _ _ z.2 (hevalHq c) hz'.2 rfl
            fun _ => rfl
        · exact hraw _ z.2
      · exact hraw _ s
      · by_cases hc : c = cStar
        · subst hc
          rw [eval_coupledGenHandler_decaps_eq, eval_coupledGenHandler_decaps_eq, PMF.pure_map]
        · rw [eval_coupledGenHandler_decaps_ne S pk sk _ _ hc,
            eval_coupledGenHandler_decaps_ne S pk sk _ _ hc]
          dsimp only [genHashHq]
          have hq := zoomMemoize_presetState SimState.hqCache (fun s c => { s with hqCache := c })
            (presetState mStar rStar cStar kq) cStar kq c _ _ s (hevalHq c) hs.2 rfl fun _ => rfl
          rw [← hq, PMF.map_comp, PMF.map_comp]
          rfl)
    (A ⟨pk, cStar, k⟩) {} ⟨Or.inl rfl, Or.inl rfl⟩
  have hfst := congrArg (PMF.map Prod.fst) hsim
  simpa [coupledGenRun, presetState, ens, PMF.map_comp, Function.comp_def] using hfst.symm

/-- **Tight challenge hop under perfect correctness**: the two-world distinguishing advantage
between `coupledGame A false` and `coupledGame A true` is bounded by a single
`Pr[simFilterOwExperiment A]` (saving a factor of 2 compared to triangulating via the
unprogrammed run). -/
private theorem advantage_coupledGame_le_of_perfect [DecidableEq M] [DecidableEq CT]
    [Finite M] [Nonempty M]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K)
    {qG qH : ℕ} (hq : ROQueryBounds A qG qH)
    (hperf : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval S.pke.keyGen).support →
      ∀ m, ∀ r ∈ (ProbComp.eval S.pke.sampleCoins).support,
        S.pke.dec sk (S.pke.encDet pk m r) = some m) :
    (Game.advantage (ProbComp.eval (S.coupledGame A false))
        (ProbComp.eval (S.coupledGame A true)) : ℝ) ≤
      Pr[S.simFilterOwExperiment (fun _ _ _ => true) A] := by
  have : Fintype M := Fintype.ofFinite M
  -- Express `coupledGame A b` over the common outer randomness `((pk, sk), mStar, rStar, k*, kq)`.
  let outer : PMF ((PK × SK) × M × R × K × K) :=
    (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
    (ProbComp.eval S.sampleKey).bind fun kStar =>
    (ProbComp.eval S.sampleKey).bind fun kq => PMF.pure (keys, mStar, rStar, kStar, kq)
  let outer4 : PMF ((PK × SK) × M × R × K) :=
    (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
    (ProbComp.eval S.sampleKey).bind fun kStar => PMF.pure (keys, mStar, rStar, kStar)
  have heq_handler (pk : PK) (sk : SK) (cStar : CT) :
      S.coupledFilterHandler (fun _ _ => true) pk sk cStar =
        coupledGenHandler S pk sk (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey) cStar := by
    funext q; rcases q with m | ⟨_ | _, m, c⟩ | c <;> rfl
  have heval_init (pk : PK) (sk : SK) (mStar : M) (rStar : R)
      (hr : S.pke.dec sk (S.pke.encDet pk mStar rStar) = some mStar) :
      ProbComp.eval ((S.coupledHashH pk sk (false, mStar, S.pke.encDet pk mStar rStar)).run
        { gCache := [(mStar, rStar)] }) =
        (ProbComp.eval S.sampleKey).map fun kq =>
          (kq, ({ gCache := [(mStar, rStar)],
                  hqCache := [(S.pke.encDet pk mStar rStar, kq)] } : SimState M R CT K)) := by
    rw [FujisakiOkamoto.Scheme.coupledHashH, StateT.run_bind, ProbComp.eval_bind]
    have hG : ProbComp.eval (simHashG (CT := CT) (K := K) S.pke.sampleCoins mStar
        ({ gCache := [(mStar, rStar)] } : SimState M R CT K)) =
        PMF.pure (rStar, ({ gCache := [(mStar, rStar)] } : SimState M R CT K)) := by
      rw [simHashG, RandomOracle.eval_zoomStateT_memoize,
        memoize_of_some _ _ _ rStar (by simp), PMF.monad_pure_eq_pure, PMF.pure_map]
    simp only [StateT.run, hG, PMF.pure_bind, hr, true_and, ↓reduceIte, simHashHq,
      RandomOracle.eval_zoomStateT_memoize, memoize, List.lookup_nil, pmf_norm]
    rfl
  have heval_false : ProbComp.eval (S.coupledGame A false) =
      outer.bind fun t =>
        (coupledGenRun S t.1.1 t.1.2 (progG S t.2.1 t.2.2.1)
          (progHq S (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1) A
          (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1 {}).map Prod.fst := by
    simp only [FujisakiOkamoto.Scheme.coupledGame, FujisakiOkamoto.Scheme.coupledFilterGame,
      outer, pmf_norm]
    apply Probability.PMF.bind_congr_on_support
    intro keys hkeys
    congr 1 with mStar : 1
    apply Probability.PMF.bind_congr_on_support
    intro rStar hrStar
    rw [heval_init keys.1 keys.2 mStar rStar (hperf keys.1 keys.2 hkeys mStar rStar hrStar),
      PMF.bind_map]
    congr 1 with kStar : 1
    dsimp only [Function.comp_apply]
    congr 1 with kq : 1
    rw [OracleComp.map_run_interpret ProbComp.isMonadHom_eval, heq_handler]
    exact coupledGenRun_preset_eq S keys.1 keys.2 A mStar rStar _ kStar kStar
  have heval_true : ProbComp.eval (S.coupledGame A true) =
      outer.bind fun t =>
        (coupledGenRun S t.1.1 t.1.2 (progG S t.2.1 t.2.2.1)
          (progHq S (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.2) A
          (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1 {}).map Prod.fst := by
    simp only [FujisakiOkamoto.Scheme.coupledGame, FujisakiOkamoto.Scheme.coupledFilterGame,
      outer, pmf_norm]
    apply Probability.PMF.bind_congr_on_support
    intro keys hkeys
    congr 1 with mStar : 1
    apply Probability.PMF.bind_congr_on_support
    intro rStar hrStar
    rw [heval_init keys.1 keys.2 mStar rStar (hperf keys.1 keys.2 hkeys mStar rStar hrStar),
      PMF.bind_map]
    simp only [Function.comp_def]
    conv_lhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun kStar => congrArg (PMF.bind _) (funext fun kq => ?_))
    rw [OracleComp.map_run_interpret ProbComp.isMonadHom_eval, heq_handler]
    exact coupledGenRun_preset_eq S keys.1 keys.2 A mStar rStar _ kq kStar
  -- Bound pointwise `CloseTo` by `Pr[simRun hits mStar]`.
  let owAt (u : (PK × SK) × M × R × K) : ℝ≥0∞ :=
    ((OracleComp.interpret (m := StateT (SimState M R CT K) PMF)
      (fun q st => ProbComp.eval (S.simFilterHandler (fun _ _ => true) u.1.1
        (S.pke.encDet u.1.1 u.2.1 u.2.2.1) q st))
      (A ⟨u.1.1, S.pke.encDet u.1.1 u.2.1 u.2.2.1, u.2.2.2⟩)).run {}).toOuterMeasure
        {x | (x.2.gCache.lookup u.2.1).isSome}
  have hpt_close (t : (PK × SK) × M × R × K × K) (ht : t ∈ outer.support) :
      CloseTo
        ((coupledGenRun S t.1.1 t.1.2 (progG S t.2.1 t.2.2.1)
          (progHq S (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1) A
          (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1 {}).map Prod.fst)
        ((coupledGenRun S t.1.1 t.1.2 (progG S t.2.1 t.2.2.1)
          (progHq S (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.2) A
          (S.pke.encDet t.1.1 t.2.1 t.2.2.1) t.2.2.2.1 {}).map Prod.fst)
        (owAt (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) := by
    supp_cases ht [outer] with ⟨keys, hkeys, mStar, -, rStar, hrStar, kStar, -, kq, -, rfl⟩
    set cStar := S.pke.encDet keys.1 mStar rStar
    have hdec : S.pke.dec keys.2 cStar = some mStar := hperf keys.1 keys.2 hkeys mStar rStar hrStar
    -- Step 1: Compare `progHq cStar kStar` and `progHq cStar kq` directly via `IdenticalUntilBad`.
    have hiub1 := identicalUntilBad_coupledGenHandler_hq S keys.1 keys.2 (progG S mStar rStar)
      cStar (hs₁ := progHq S cStar kStar) (hs₂ := progHq S cStar kq)
      (fun c hc => by simp [progHq, hc])
    have hc1 := (hiub1.closeTo_run (A ⟨keys.1, cStar, kStar⟩) {}).map Prod.fst
    rw [hiub1.bad_eq] at hc1
    -- Step 2: `hqCache[cStar] → gCache[mStar]`, and switch `(progG, progHq)` to unprogrammed.
    have hiub2 := identicalUntilBad_coupledGenHandler_both S keys.1 keys.2
      (gs₁ := progG S mStar rStar) (gs₂ := fun _ => S.pke.sampleCoins)
      (hs₁ := progHq S cStar kq) (hs₂ := fun _ => S.sampleKey) mStar cStar
      (fun m hm => by simp [progG, hm]) (fun c hc => by simp [progHq, hc])
    have hle_unprog :
        (coupledGenRun S keys.1 keys.2 (progG S mStar rStar) (progHq S cStar kq) A cStar kStar
          {}).toOuterMeasure {x | (x.2.hqCache.lookup cStar).isSome} ≤
        (coupledGenRun S keys.1 keys.2 (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey)
          A cStar kStar {}).toOuterMeasure {x | (x.2.gCache.lookup mStar).isSome} := by
      calc _ ≤ (coupledGenRun S keys.1 keys.2 (progG S mStar rStar) (progHq S cStar kq) A cStar
              kStar {}).toOuterMeasure
              {x | (x.2.gCache.lookup mStar).isSome ∨ (x.2.hqCache.lookup cStar).isSome} :=
            PMF.toOuterMeasure_mono _ fun x ⟨hx, _⟩ => Or.inr hx
        _ = (coupledGenRun S keys.1 keys.2 (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey)
              A cStar kStar {}).toOuterMeasure
              {x | (x.2.gCache.lookup mStar).isSome ∨ (x.2.hqCache.lookup cStar).isSome} :=
            hiub2.bad_eq (A ⟨keys.1, cStar, kStar⟩) {}
        _ ≤ (coupledGenRun S keys.1 keys.2 (fun _ => S.pke.sampleCoins) (fun _ => S.sampleKey)
              A cStar kStar {}).toOuterMeasure {x | (x.2.gCache.lookup mStar).isSome} :=
            PMF.toOuterMeasure_mono _ fun x ⟨hx, hsupp⟩ => hx.elim id fun hh =>
              coupledGenRun_hqCache_implies_gCache S keys.1 keys.2 _ _ A mStar cStar kStar hdec
                hsupp hh
    -- Step 3: Remove the decryption test (zero cost since `keyPairMaxFailProb = 0`).
    have hfail0 : S.pke.keyPairMaxFailProb keys.1 keys.2 = 0 := le_antisymm
      (Finset.sup'_le _ _ fun m _ =>
        (S.pke.msgFailProb_eq_zero_of_support keys.1 keys.2 m (hperf keys.1 keys.2 hkeys m)).le)
      (S.pke.keyPairMaxFailProb_nonneg keys.1 keys.2)
    have hcorr := S.closeTo_run_coupledFilterHandler_simFilterHandler keys.1 keys.2 cStar
      (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => rfl) (A ⟨keys.1, cStar, kStar⟩)
      (hq.ghCost _) (st := {}) (fun _ he => by simp at he) PMF.pure
      {x | (x.2.gCache.lookup mStar).isSome}
    simp only [hfail0, ENNReal.ofReal_zero, mul_zero, add_zero, PMF.bind_pure,
      heq_handler] at hcorr
    exact hc1.mono (hle_unprog.trans hcorr)
  have hclose : CloseTo (ProbComp.eval (S.coupledGame A false))
      (ProbComp.eval (S.coupledGame A true))
      (∑' t, outer t * owAt (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) := by
    rw [heval_false, heval_true]
    exact CloseTo.bind_right_tsum outer hpt_close
  have htsum_eq : (∑' t, outer t * owAt (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) =
      ProbComp.eval (S.simFilterOwExperiment (fun _ _ _ => true) A) true := by
    have hproj : outer.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) = outer4 := by
      simp only [outer, outer4, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rw [← Cslib.Probability.PMF.tsum_map_mul outer (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) owAt,
      hproj]
    have how_eval : ProbComp.eval (S.simFilterOwExperiment (fun _ _ _ => true) A) =
        outer4.bind fun u =>
          ((OracleComp.interpret (m := StateT (SimState M R CT K) PMF)
            (fun q st => ProbComp.eval (S.simFilterHandler (fun _ _ => true) u.1.1
              (S.pke.encDet u.1.1 u.2.1 u.2.2.1) q st))
            (A ⟨u.1.1, S.pke.encDet u.1.1 u.2.1 u.2.2.1, u.2.2.2⟩)).run {}).map
              fun x => (x.2.gCache.lookup u.2.1).isSome := by
      simp only [FujisakiOkamoto.Scheme.simFilterOwExperiment, FujisakiOkamoto.Scheme.simFilterHit,
        ExplicitCoinPKE.encrypt, outer4, OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
        pmf_norm]
      rfl
    rw [how_eval, PMF.bind_apply]
    refine tsum_congr fun u => ?_
    congr 1
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hadv := Game.closeTo_iff_coe_advantage_le.mp hclose
  rw [htsum_eq] at hadv
  ennreal_to_real using hadv

/-- Averaging a per-coin bound `Adv(A.run ω) ≤ e + Pr[ow (A.run ω)]` over adversary coins. -/
private theorem advantage_play_le_one (B : RandomizedROAdversary PK M R CT K)
    (game : ROAdversary PK M R CT K → Bool → ProbComp Bool)
    (ow : ROAdversary PK M R CT K → Experiment) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ ω, (Experiment.advantage (game (B.run ω) false) (game (B.run ω) true) : ℝ) ≤
      e + Pr[ow (B.run ω)]) :
    (Experiment.advantage (B.play game false) (B.play game true) : ℝ) ≤
      e + Pr[B.coins >>= fun ω => ow (B.run ω)] := by
  set err : B.Coins → ℝ≥0∞ := fun ω => ENNReal.ofReal e + ProbComp.eval (ow (B.run ω)) true
  have hclose : CloseTo (ProbComp.eval (B.play game false)) (ProbComp.eval (B.play game true))
      (∑' ω, ProbComp.eval B.coins ω * err ω) := by
    simp only [RandomizedROAdversary.play, ProbComp.eval_bind]
    refine CloseTo.bind_right_tsum _ fun ω _ => Game.closeTo_iff_coe_advantage_le.mpr ?_
    calc (Experiment.advantage (game (B.run ω) false) (game (B.run ω) true) : ℝ≥0∞)
        = ENNReal.ofReal (Experiment.advantage (game (B.run ω) false)
            (game (B.run ω) true) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (e + Pr[ow (B.run ω)]) := ENNReal.ofReal_le_ofReal (h ω)
      _ = err ω := by
        rw [ENNReal.ofReal_add he ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hsum : ∑' ω, ProbComp.eval B.coins ω * err ω =
      ENNReal.ofReal e + ProbComp.eval (B.coins >>= fun ω => ow (B.run ω)) true := by
    simp only [err, mul_add, tsum_add, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, ProbComp.eval_bind, PMF.bind_apply]
  ennreal_to_real using hsum ▸ Game.closeTo_iff_coe_advantage_le.mp hclose

end TightFOProof

/-! ### Main Tight `FO-notbot` Security Theorems -/

/-- **Tight concrete two-world ROM IND-CCA bound for perfectly correct `FO-notbot`**:
for uniform messages, a perfectly correct explicit-coin PKE, and a randomized adversary whose
every coin value makes at most `qG` queries to `G` and `qH` queries to `H`,
`Adv_{2w}^{IND-CCA}(B) ≤ Adv_{2w}^{IND-CPA}(romCpaReduction B) + (qG + 2 * qH) / |M|`. -/
theorem fo_notBot_perfect_indCca_twoWorld_le {PK SK M R CT K : Type}
    [DecidableEq M] [DecidableEq CT] [Fintype M] [Nonempty M] [Finite R] [Finite CT] [Finite K]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (B : RandomizedROAdversary PK M R CT K)
    {qG qH : ℕ} (hq : B.QueryBounds qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M)
    (hperf : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval S.pke.keyGen).support →
      ∀ m, ∀ r ∈ (ProbComp.eval S.pke.sampleCoins).support,
        S.pke.dec sk (S.pke.encDet pk m r) = some m) :
    (S.indCcaRomAdvantage B : ℝ) ≤
      (S.pke.cpaAdvantage (S.romCpaReduction B) : ℝ) +
        ((qG : ℝ) + 2 * qH) / Fintype.card M := by
  have : Fintype CT := Fintype.ofFinite CT
  have hcoin (ω : B.Coins) :
      (Experiment.advantage (S.roIndCcaGame (B.run ω) false)
        (S.roIndCcaGame (B.run ω) true) : ℝ) ≤
      (qH : ℝ) / Fintype.card M +
        Pr[S.simFilterOwExperiment (fun _ _ _ => true) (B.run ω)] := by
    simp only [Experiment.advantage, S.eval_roIndCcaGame_eq_eagerIndCcaGame]
    have h1 := advantage_eagerIndCcaGame_le_masked_add S (B.run ω) (hq ω) hmsg
    have h2 :
        (∑' s : M, (ProbComp.eval S.sampleMsg s).toReal *
          (Game.advantage (ProbComp.eval (S.coupledGame (maskAdversary s (B.run ω)) false))
            (ProbComp.eval (S.coupledGame (maskAdversary s (B.run ω)) true)) : ℝ)) ≤
          Pr[S.simFilterOwExperiment (fun _ _ _ => true) (B.run ω)] := by
      rw [tsum_fintype]
      calc ∑ s : M, (ProbComp.eval S.sampleMsg s).toReal *
              (Game.advantage (ProbComp.eval (S.coupledGame (maskAdversary s (B.run ω)) false))
                (ProbComp.eval (S.coupledGame (maskAdversary s (B.run ω)) true)) : ℝ)
          ≤ ∑ s : M, (ProbComp.eval S.sampleMsg s).toReal *
              Pr[S.simFilterOwExperiment (fun _ _ _ => true) (B.run ω)] := by
            refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hc := advantage_coupledGame_le_of_perfect S (maskAdversary s (B.run ω))
              (maskAdversary_queryBounds s (hq ω)) hperf
            rwa [simFilterOwExperiment_maskAdversary] at hc
        _ = (∑ s : M, (ProbComp.eval S.sampleMsg s).toReal) *
              Pr[S.simFilterOwExperiment (fun _ _ _ => true) (B.run ω)] :=
            (Finset.sum_mul _ _ _).symm
        _ = Pr[S.simFilterOwExperiment (fun _ _ _ => true) (B.run ω)] := by
            have hsum : ∑ s : M, (ProbComp.eval S.sampleMsg s).toReal = 1 := by
              rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
                ← tsum_fintype (L := SummationFilter.unconditional M),
                PMF.tsum_coe, ENNReal.toReal_one]
            rw [hsum, one_mul]
    linarith
  have hmix := advantage_play_le_one B (e := (qH : ℝ) / Fintype.card M)
    S.roIndCcaGame (S.simFilterOwExperiment fun _ _ _ => true) (by positivity) hcoin
  have how := S.succProbability_simFilterOwExperiment_le (fun _ _ _ => true) B hq hmsg
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  rw [FujisakiOkamoto.Scheme.indCcaRomAdvantage, FujisakiOkamoto.Scheme.romCpaReduction] at *
  have hcomb : (Experiment.advantage (B.play S.roIndCcaGame false)
      (B.play S.roIndCcaGame true) : ℝ) ≤
      (qH : ℝ) / Fintype.card M +
        ((S.pke.cpaAdvantage (S.romFilterCpaReduction (fun _ _ _ => true) B) : ℝ) +
          ((qG : ℝ) + qH) / Fintype.card M) := by
    linarith
  calc (Experiment.advantage (B.play S.roIndCcaGame false)
        (B.play S.roIndCcaGame true) : ℝ)
      ≤ _ := hcomb
    _ = (S.pke.cpaAdvantage (S.romFilterCpaReduction (fun _ _ _ => true) B) : ℝ) +
          ((qG : ℝ) + 2 * qH) / Fintype.card M := by
        field_simp; ring

/-- **Tight concrete hidden-bit ROM IND-CCA bound for perfectly correct `FO-notbot`**:
`Adv_{hb}^{IND-CCA}(B) ≤ Adv_{hb}^{IND-CPA}(romCpaReduction B) + (qG / 2 + qH) / |M|`. -/
theorem fo_notBot_perfect_indCca_hiddenBit_le {PK SK M R CT K : Type}
    [DecidableEq M] [DecidableEq CT] [Fintype M] [Nonempty M] [Finite R] [Finite CT] [Finite K]
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (B : RandomizedROAdversary PK M R CT K)
    {qG qH : ℕ} (hq : B.QueryBounds qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M)
    (hperf : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval S.pke.keyGen).support →
      ∀ m, ∀ r ∈ (ProbComp.eval S.pke.sampleCoins).support,
        S.pke.dec sk (S.pke.encDet pk m r) = some m) :
    foHiddenBitIndCcaAdvantage S B ≤
      pkeHiddenBitIndCpaAdvantage S.pke (S.romCpaReduction B) +
        ((qG : ℝ) / 2 + qH) / Fintype.card M := by
  rw [foHiddenBitIndCcaAdvantage_eq_half, pkeHiddenBitIndCpaAdvantage_eq_half]
  have h := fo_notBot_perfect_indCca_twoWorld_le S B hq hmsg hperf
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hrhs : ((S.pke.cpaAdvantage (S.romCpaReduction B) : ℝ) +
      ((qG : ℝ) + 2 * qH) / Fintype.card M) / 2 =
      (S.pke.cpaAdvantage (S.romCpaReduction B) : ℝ) / 2 +
        ((qG : ℝ) / 2 + qH) / Fintype.card M := by
    field_simp
  linarith

/-- **Exact HHK17 / Theorem 2 bound for perfectly correct `FO-notbot`** (`main.tex:529`):
when `|M| = 2^n`, the hidden-bit IND-CCA advantage of `B` is bounded by
`(2 * qG + qH + 1) / 2^n + 3 * Adv_{hb}^{IND-CPA}(romCpaReduction B)`. -/
theorem fo_notBot_perfect_indCca_hhk_le {PK SK M R CT K : Type}
    [DecidableEq M] [DecidableEq CT] [Fintype M] [Nonempty M] [Finite R] [Finite CT] [Finite K]
    {n : ℕ} (hcard : Fintype.card M = 2 ^ n)
    (S : FujisakiOkamoto.Scheme PK SK M R CT K) (B : RandomizedROAdversary PK M R CT K)
    {qG qH : ℕ} (hq : B.QueryBounds qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M)
    (hperf : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval S.pke.keyGen).support →
      ∀ m, ∀ r ∈ (ProbComp.eval S.pke.sampleCoins).support,
        S.pke.dec sk (S.pke.encDet pk m r) = some m) :
    foHiddenBitIndCcaAdvantage S B ≤
      (2 * (qG : ℝ) + qH + 1) / (2 : ℝ) ^ n +
        3 * pkeHiddenBitIndCpaAdvantage S.pke (S.romCpaReduction B) := by
  have htight := fo_notBot_perfect_indCca_hiddenBit_le S B hq hmsg hperf
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at htight
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcpa_nn : 0 ≤ pkeHiddenBitIndCpaAdvantage S.pke (S.romCpaReduction B) :=
    hiddenBitAdvantage_nonneg _
  have hqG_nn : (0 : ℝ) ≤ qG := Nat.cast_nonneg qG
  have hnum : (qG : ℝ) / 2 + qH ≤ 2 * (qG : ℝ) + qH + 1 := by linarith
  have hdiv : ((qG : ℝ) / 2 + qH) / (2 : ℝ) ^ n ≤ (2 * (qG : ℝ) + qH + 1) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right hnum hpow_pos.le
  linarith

end Papers.arxiv_2608_06826
