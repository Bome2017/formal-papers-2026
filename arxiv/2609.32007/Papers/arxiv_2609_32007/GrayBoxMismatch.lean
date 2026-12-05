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

public import Papers.arxiv_2609_32007.MismatchProtocols
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gray-Box Verification Under Bounded Evaluator Disagreement (`arXiv:2609.32007`, §4.2.4)

This module constructs and verifies under standard Lean axioms protocol `Π_mis^GB` (**Corollary
4.17**, `corrupted_queries.tex:464-493`), using affine
pairwise-independent random tapes over `𝔽_{2^s}` (`exists_gf2_pairwiseIndependent_tapes`) to
certify `μ_P = E_{X ~ D}[f_P(X)]` under bounded `(ρ, γ)`-mismatch in the gray-box sampling model
with succinct `2 s`-bit seed transmission and zero black-box samples.

## Main definitions

* `simGrayBoxScore`: single-point gray-box score evaluation (`1` call to `G`, `1` call to `f`).
* `liftScoreProgGB`: lifts pure-query `OracleProg`s on `Fin m` onto `grayBoxScoreOracle`.

## Main results

* `piMisGB_spec`: Corollary 4.17.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- Simulate a single score evaluation `f(G(r))` in the gray-box model using `1` chosen-randomness
call `.inl r` to `G` followed by `1` score query `.inr (G r)` to `f`. -/
def simGrayBoxScore {R K : ℕ} {X : Type} (r : Fin R → Bool) (_hK : 0 < K) :
    OracleProg (GrayBoxQuery R X) (GrayBoxScoreAns X K) PUnit (ScoreGrid K) :=
  .query (.inl r) fun aG ↦
    match aG with
    | .pt x => .query (.inr x) fun af ↦
      match af with
      | .score sc => .ret sc
      | .pt _ => .ret ⟨0, Nat.succ_pos K⟩
    | .score _ => .ret ⟨0, Nat.succ_pos K⟩

/-- Lift any pure-query `OracleProg (Fin m) (ScoreGrid K) PUnit α` onto `grayBoxScoreOracle G f`
along a tape sequence `tapes : Fin m → (Fin R → Bool)`. -/
def liftScoreProgGB {R m K : ℕ} {X α : Type} (tapes : Fin m → Fin R → Bool) (hK : 0 < K) :
    OracleProg (Fin m) (ScoreGrid K) PUnit α →
      OracleProg (GrayBoxQuery R X) (GrayBoxScoreAns X K) PUnit α
  | .ret v => .ret v
  | .query j next =>
    (simGrayBoxScore (tapes j) hK).andThen fun s ↦ liftScoreProgGB tapes hK (next s)
  | .sample next => .sample fun u ↦ liftScoreProgGB tapes hK (next u)

private lemma liftScoreProgGB_spec {R m K : ℕ} {X α : Type} (tapes : Fin m → Fin R → Bool)
    (hK : 0 < K) (G : (Fin R → Bool) → X) (f : X → ScoreGrid K) :
    ∀ p : OracleProg (Fin m) (ScoreGrid K) PUnit α,
      (liftScoreProgGB tapes hK p).eval (grayBoxScoreOracle G f) unitPMF =
          p.eval (fun j ↦ f (G (tapes j))) unitPMF ∧
        (∀ q post, p.QueryBudget (fun _ ↦ true) (fun j ↦ f (G (tapes j))) q post →
          (liftScoreProgGB tapes hK p).QueryBudget Sum.isLeft (grayBoxScoreOracle G f) q post ∧
          (liftScoreProgGB tapes hK p).QueryBudget Sum.isRight (grayBoxScoreOracle G f) q post) ∧
        (∀ s post, p.SampleBudget (fun j ↦ f (G (tapes j))) s post →
          (liftScoreProgGB tapes hK p).SampleBudget (grayBoxScoreOracle G f) s post) ∧
        (∀ post, p.ForallOutcomes (fun j ↦ f (G (tapes j))) post →
          (liftScoreProgGB tapes hK p).ForallOutcomes (grayBoxScoreOracle G f) post)
  | .ret _ => ⟨rfl, fun _ _ h ↦ ⟨h, h⟩, fun _ _ h ↦ h, fun _ h ↦ h⟩
  | .query j next => by
    obtain ⟨he, hq, hs, hf⟩ := liftScoreProgGB_spec tapes hK G f (next (f (G (tapes j))))
    refine ⟨?_, fun q post h ↦ ?_, fun s post h ↦ hs s post h, fun post h ↦ hf post h⟩
    · simpa [liftScoreProgGB, simGrayBoxScore] using he
    · cases q with
      | zero => exact False.elim h
      | succ r =>
        rw [OracleProg.queryBudget_query] at h
        simp only [↓reduceIte] at h
        exact ⟨(hq r post h).1, (hq r post h).2⟩
  | .sample next => by
    have ih := fun u ↦ liftScoreProgGB_spec tapes hK G f (next u)
    refine ⟨by simp only [liftScoreProgGB, OracleProg.eval_sample]
               exact pmf_bind_congr _ fun u _ ↦ (ih u).1,
      fun q post h ↦ ⟨fun u ↦ ((ih u).2.1 q post (h u)).1, fun u ↦ ((ih u).2.1 q post (h u)).2⟩,
      fun s post h ↦ by
        cases s with | zero => exact h | succ r => exact fun u ↦ (ih u).2.2.1 r post (h u),
      fun post h u ↦ (ih u).2.2.2 post (h u)⟩

/-- **Corollary 4.17 (Gray-Box Verification Under Evaluator Disagreement — Protocol `Π_mis^GB`)**
(`\label{cor:corrupted-query-gray-box}`, `corrupted_queries.tex:464-493`): under chosen-randomness
access to an `R`-bit generator `G : {0, 1}^R → X` for `D`, for every finite domain `X`, `K ≥ 1`,
`ρ, γ ∈ [0, 1]`, `0 ≤ ε_c < ε_f ≤ 1` (`g = ε_f - ε_c`, `κ = ρ + (1 - ρ) γ`), `η = g - 2 κ > 0`,
`σ : ℝ`, and `δ ∈ (0, 1 / 3)`, setting `m = ⌈64 / (δ η²)⌉₊`, `q = ⌈24 g ln(12 / δ) / η²⌉₊`, and
`s = max 1 (max R ⌈log₂ m⌉)` gives a `(δ, δ)`-error gray-box `(ε_c, ε_f)`-IPP with `q` verifier
calls to `G` and queries to `f_V`, `m` honest-prover calls to `G` and queries to `f_P`, `0`
black-box samples, `1 + q ⌈log₂ m⌉` rounds, and communication
`2 s + ⌈log₂(K m + 1)⌉ + q ⌈log₂ m⌉ (1 + 2 ⌈log₂(K m + 1)⌉) = O(R + log m + q log m log(m K))`
bits (independent of `|X|`, and `O(R) + Õ(1 / g)` when `κ ≤ c · g` for `c < 1 / 2`). -/
theorem piMisGB_spec (R : ℕ) (X : Type) [Fintype X] {K : ℕ} (hK : 0 < K)
    {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (σ : ℝ) {ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hη : 0 < mismatchEta ε_c ε_f ρ γ) (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) :
    let g := toleranceGap ε_c ε_f
    let η := mismatchEta ε_c ε_f ρ γ
    let m := ⌈64 / (δ * η ^ 2)⌉₊
    let q := ⌈24 * g * Real.log (12 / δ) / η ^ 2⌉₊
    let s := max 1 (max R (Nat.clog 2 m))
    ∃ P : OracleProtocol (GrayBoxQuery R X) (GrayBoxScoreAns X K)
        (GrayBoxQuery R X) (GrayBoxScoreAns X K) PUnit,
      IsMismatchGBIPPWithErrors R X K ρ γ σ ε_c ε_f δ δ P ∧
      IsMismatchGBIPPWithErrors R X K ρ γ σ ε_c ε_f (1 / 3) (1 / 3) P ∧
      P.rounds = 1 + q * Nat.clog 2 m ∧
      (∀ G fV, P.VerifierQueriesFilteredAtMost Sum.isLeft (grayBoxScoreOracle G fV) q) ∧
      (∀ G fV, P.VerifierQueriesFilteredAtMost Sum.isRight (grayBoxScoreOracle G fV) q) ∧
      (∀ G fV fP, P.ProverQueriesFilteredAtMost Sum.isLeft (grayBoxScoreOracle G fV)
        (grayBoxScoreOracle G fP) m) ∧
      (∀ G fV fP, P.ProverQueriesFilteredAtMost Sum.isRight (grayBoxScoreOracle G fV)
        (grayBoxScoreOracle G fP) m) ∧
      (∀ G fV, P.VerifierSamplesAtMost (grayBoxScoreOracle G fV) 0) ∧
      (∀ G fV fP, P.ProverSamplesAtMost (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) 0) ∧
      (∀ G fV fP, P.CommBitsAtMost (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP)
        (2 * s + Nat.clog 2 (K * m + 1) +
          q * Nat.clog 2 m * (1 + 2 * Nat.clog 2 (K * m + 1)))) := by
  intro g η m q s
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let κ := mismatchKappa ρ γ
  have hκ0 : 0 ≤ κ := mismatchKappa_nonneg hρ0 hρ1 hγ0
  have hη_le_g : η ≤ g := by change g - 2 * κ ≤ g; linarith
  have hg_pos : 0 < g := toleranceGap_pos hε
  have hg_le1 : g ≤ 1 := toleranceGap_le_one hεc hεf
  have hm2 : 2 ≤ m := by
    have hge : 64 / (δ * η ^ 2) ≤ (m : ℝ) := Nat.le_ceil _
    have hd1 : δ * η ^ 2 ≤ 1 := by nlinarith [show η ^ 2 ≤ 1 by nlinarith]
    have h64 : (64 : ℝ) ≤ 64 / (δ * η ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
  have hm : 0 < m := by omega
  obtain ⟨evalT, h1T, h2T⟩ := exists_gf2_pairwiseIndependent_tapes R m
  let _ : Nonempty (Fin (2 ^ (2 * s))) := ⟨⟨0, by positivity⟩⟩
  let ν : PMF (Fin (2 ^ (2 * s))) := Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * s)))
  let sub := seqDescentFixed m K q σ ε_c (η / 8) (g * (q : ℝ) / 2)
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp
  have hsub := seqDescentFixed_spec (q := q) hm2 hK σ ε_c (η / 8) (g * (q : ℝ) / 2)
    (Cslib.Probability.PMF.uniformOfFintype (Fin K)) randScoreCmp
  -- Construct `Π_mis^GB`: verifier sends `2 s`-bit seed `sd` in round 0, delegates rounds `1..q*d`.
  let P : OracleProtocol (GrayBoxQuery R X) (GrayBoxScoreAns X K)
      (GrayBoxQuery R X) (GrayBoxScoreAns X K) PUnit :=
    { rounds := sub.rounds
      VState := Fin (2 ^ (2 * s)) × sub.VState
      PState := sub.PState
      vInit := ν.bind fun sd ↦ sub.vInit.map fun sv ↦ (sd, sv)
      pInit := sub.pInit
      vSend := fun r st ↦
        if r.1 = 0 then .ret (encodeFin st.1, st)
        else
          (liftScoreProgGB (evalT st.1) hK (sub.vSend r st.2)).andThen fun res ↦
            .ret (res.1, (st.1, res.2))
      vRecv := fun r st mp ↦ (st.1, sub.vRecv r st.2 mp)
      pRespond := fun r sp mv ↦
        if r.1 = 0 then
          match decodeFin (2 ^ (2 * s)) mv with
          | none => .ret ([], (none, (0, m)))
          | some sd => liftScoreProgGB (evalT sd) hK (sub.pRespond r sp [])
        else
          match sp.1 with
          | none => .ret ([], sp)
          | some p => (sub.pRespond r sp mv).fromCacheU p
      vDecide := fun st ↦ liftScoreProgGB (evalT st.1) hK (sub.vDecide st.2) }
  have h0s : 0 < sub.rounds := by rw [hsub.1]; omega
  have h0lt : 0 < P.rounds := h0s
  -- Pairwise-independent Chebyshev for any `u : X → [0, 1]` under `G(U_R) = D`: error `≤ δ / 4`.
  have hcheb : ∀ {D : PMF X} {G : (Fin R → Bool) → X}, IsGrayBoxSampler R D G →
      ∀ (u : X → ℝ), (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) →
      (ν.toOuterMeasure {sd | η / 8 ≤
        |(∑ j : Fin m, u (G (evalT sd j))) / (m : ℝ) - ∑ x : X, (D x).toReal * u x|}).toReal ≤
        δ / 4 := by
    intro D G hG u hu
    have hpull : (∑ r : Fin R → Bool, u (G r)) / (Fintype.card (Fin R → Bool) : ℝ) =
        ∑ x : X, (D x).toReal * u x := by
      rw [← hG]
      have hmap_sum : ∑ x : X, (((Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)).map G)
          x).toReal * u x = ∑ r : Fin R → Bool,
          (Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool) r).toReal * u (G r) := by
        classical
        have hpx : ∀ x : X,
            (((Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)).map G) x).toReal =
              ∑ r ∈ univ.filter (fun r ↦ G r = x),
                (Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool) r).toReal := fun x ↦ by
          rw [PMF.map_apply, tsum_fintype (L := .unconditional _),
            ENNReal.toReal_sum fun r _ ↦ by split_ifs <;> simp, sum_filter]
          exact sum_congr rfl fun r _ ↦ by by_cases h : x = G r <;> simp [h, eq_comm]
        simp_rw [hpx, sum_mul]
        rw [← sum_fiberwise_of_maps_to (g := G) (fun r _ ↦ mem_univ (G r))]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun r hr ↦ by rw [(mem_filter.mp hr).2]
      rw [hmap_sum]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, inv_mul_eq_div, ← sum_div]
    have hpre : {sd | η / 8 ≤
        |(∑ j : Fin m, u (G (evalT sd j))) / (m : ℝ) - ∑ x : X, (D x).toReal * u x|} =
        evalT ⁻¹' {h : Fin m → Fin R → Bool | η / 8 ≤
          |(∑ j : Fin m, (u ∘ G) (h j)) / (Fintype.card (Fin m) : ℝ) -
            (∑ r, (u ∘ G) r) / (Fintype.card (Fin R → Bool) : ℝ)|} := by
      ext sd
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fintype.card_fin, Function.comp_apply, hpull]
    rw [hpre, ← PMF.toOuterMeasure_map_apply]
    have hc := h1T.empirical_mean_chebyshev h2T (by simpa using hm) (u ∘ G)
      (fun r ↦ hu (G r)) (show 0 < η / 8 by positivity)
    simp only [Fintype.card_fin] at hc
    dsimp only [ν, s]; simp only [Fintype.card_fin]
    refine hc.trans ?_
    have hm_ge := (div_le_iff₀ (show 0 < δ * η ^ 2 by positivity)).mp
      (Nat.le_ceil _ : 64 / (δ * η ^ 2) ≤ (m : ℝ))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- Tail couplings from `idx ≥ 1`.
  have htail_snd : ∀ (G : (Fin R → Bool) → X) (fV : X → ScoreGrid K)
      (C : CheatingProver P.rounds) (sd : Fin (2 ^ (2 * s))) (idx : ℕ), 1 ≤ idx →
      ∀ (sv : sub.VState) (sc : C.State),
        P.runFrom (grayBoxScoreOracle G fV) unitPMF C idx (sd, sv) sc =
          sub.runFrom (fun j ↦ fV (G (evalT sd j))) unitPMF C idx sv sc := by
    intro G fV C sd idx
    induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro h1 sv sc
      by_cases hlt : idx < sub.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (P.runFrom_lt _ unitPMF C hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_lt _ unitPMF C hlt _ _).symm)
        dsimp only [P]
        simp only [hne0, ↓reduceIte, OracleProg.eval_andThen,
          (liftScoreProgGB_spec (evalT sd) hK G fV _).1, PMF.bind_bind, OracleProg.eval_ret,
          PMF.pure_bind]
        exact pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
          ih _ (by omega) (idx + 1) rfl (by omega) _ _
      · refine (P.runFrom_ge _ unitPMF C hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_ge _ unitPMF C hlt _ _).symm)
        exact (liftScoreProgGB_spec (evalT sd) hK G fV _).1
  have htail_hon : ∀ (G : (Fin R → Bool) → X) (fV fP : X → ScoreGrid K)
      (sd : Fin (2 ^ (2 * s))) (idx : ℕ), 1 ≤ idx → ∀ (sv : sub.VState) (sp : sub.PState),
      (sp.1 = none ∨ sp.1 = some (fun j ↦ fP (G (evalT sd j)))) →
      P.runFrom (grayBoxScoreOracle G fV) unitPMF
        (P.honestStrategy (grayBoxScoreOracle G fP) unitPMF) idx (sd, sv) sp =
      sub.runFrom (fun j ↦ fV (G (evalT sd j))) unitPMF
        (sub.honestStrategy (fun j ↦ fP (G (evalT sd j))) unitPMF) idx sv sp := by
    intro G fV fP sd idx
    induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro h1 sv sp hsp
      by_cases hlt : idx < sub.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (P.runFrom_honest_lt _ _ unitPMF hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_honest_lt _ _ unitPMF hlt _ _).symm)
        dsimp only [P]
        simp only [hne0, ↓reduceIte, OracleProg.eval_andThen,
          (liftScoreProgGB_spec (evalT sd) hK G fV _).1, PMF.bind_bind, OracleProg.eval_ret,
          PMF.pure_bind]
        refine pmf_bind_congr _ fun resV _ ↦ ?_
        rcases hsp with hn | hs
        · have hsn : sub.pRespond ⟨idx, hlt⟩ sp resV.1 = .ret ([], sp) := by
            dsimp only [sub]
            rw [seqDescentFixed_pRespond_ne_zero hne0, hn]
          simp only [hn, hsn, OracleProg.eval_ret, PMF.pure_bind]
          exact ih _ (by omega) (idx + 1) rfl (by omega) _ sp (Or.inl hn)
        · simp only [hs, OracleProg.eval_fromCacheU]
          have hpres : ∀ resP ∈ ((sub.pRespond ⟨idx, hlt⟩ sp resV.1).eval
              (fun j ↦ fP (G (evalT sd j))) unitPMF).support,
              resP.2.1 = some (fun j ↦ fP (G (evalT sd j))) := by
            intro resP hmem
            dsimp only [sub] at hmem
            rw [seqDescentFixed_pRespond_ne_zero hne0] at hmem
            simp only [hs] at hmem
            split_ifs at hmem <;>
              simp only [OracleProg.eval_ret, PMF.support_pure] at hmem <;>
              rw [hmem]
          exact pmf_bind_congr _ fun resP hmem ↦
            ih _ (by omega) (idx + 1) rfl (by omega) _ resP.2 (Or.inr (hpres resP hmem))
      · refine (P.runFrom_ge _ unitPMF _ hlt _ _).trans
          (Eq.trans ?_ (sub.runFrom_ge _ unitPMF _ hlt _ _).symm)
        exact (liftScoreProgGB_spec (evalT sd) hK G fV _).1
  have hexp_δ12 : Real.exp (-Real.log (12 / δ)) = δ / 12 := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  have hlog : 1 < Real.log (12 / δ) := one_lt_log_twelve_div hδ0 hδ3
  have hq_ge : 24 * g * Real.log (12 / δ) ≤ (q : ℝ) * η ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hη)).mp (Nat.le_ceil _)
  have hleaf_eq : ∀ x y : ScoreGrid K,
      (((Cslib.Probability.PMF.uniformOfFintype (Fin K)).map (randScoreCmp x y)) true).toReal =
        |scoreVal x - scoreVal y| := fun x y ↦ by
    rw [pmf_bool_true_eq_outerMeasure,
      PMF.toOuterMeasure_map_apply]; exact randScoreCmp_prob_eq hK x y
  -- Completeness and soundness of `P` with errors `(δ, δ)`.
  have hmain : IsMismatchGBIPPWithErrors R X K ρ γ σ ε_c ε_f δ δ P := by
    refine ⟨hεc, hε, hεf, fun inst hclose ↦ ?_, fun inst hfar C ↦ ?_⟩
    · -- Honest law equals `ν`-mixture of `sub` honest law on `j ↦ f (G (evalT sd j))`!
      have hhon_eq : P.runAgainst (grayBoxScoreOracle inst.G inst.fV) unitPMF
          (P.honestStrategy (grayBoxScoreOracle inst.G inst.fP) unitPMF) =
          ν.bind fun sd ↦ sub.runAgainst (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
            (sub.honestStrategy (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF) := by
        let sp0 : sub.PState := (none, (0, m))
        have hr0 : ∀ (sd : Fin (2 ^ (2 * s))) (sv : sub.VState),
            P.runFrom (grayBoxScoreOracle inst.G inst.fV) unitPMF
              (P.honestStrategy (grayBoxScoreOracle inst.G inst.fP) unitPMF) 0 (sd, sv) sp0 =
              sub.runFrom (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
                (sub.honestStrategy (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF) 0 sv sp0 :=
          fun sd sv ↦ by
            have h0s : 0 < sub.rounds := by rw [hsub.1]; omega
            refine (P.runFrom_honest_lt (grayBoxScoreOracle inst.G inst.fV)
                (grayBoxScoreOracle inst.G inst.fP) unitPMF h0lt (sd, sv) sp0).trans
              (Eq.trans ?_ (sub.runFrom_honest_lt (fun j ↦ inst.fV (inst.G (evalT sd j)))
                (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF h0s sv sp0).symm)
            have hvsP : P.vSend ⟨0, h0lt⟩ (sd, sv) = .ret (encodeFin sd, (sd, sv)) := rfl
            have hprP : (P.pRespond ⟨0, h0lt⟩ sp0 (encodeFin sd)).eval
                (grayBoxScoreOracle inst.G inst.fP) unitPMF =
                (sub.pRespond ⟨0, h0s⟩ sp0 []).eval
                  (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF := by
              dsimp only [P]
              simp only [↓reduceIte, decodeFin_encodeFin,
                (liftScoreProgGB_spec (evalT sd) hK inst.G inst.fP _).1]
            have hvsS : sub.vSend ⟨0, h0s⟩ sv = .ret ([], sv) := by
              dsimp only [sub]; exact seqDescentFixed_vSend_zero rfl sv
            have hp0_eval : (sub.pRespond ⟨0, h0s⟩ sp0 []).eval
                (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF =
                if hW : (∑ j : Fin m, (inst.fP (inst.G (evalT sd j))).1) ≤ K * m then
                  PMF.pure (encodeFin (⟨∑ j : Fin m, (inst.fP (inst.G (evalT sd j))).1,
                    Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1)),
                    (some (fun j ↦ inst.fP (inst.G (evalT sd j))), (0, m)))
                else PMF.pure ([], (none, (0, m))) := by
              dsimp only [sub]
              erw [seqDescentFixed_pRespond_zero rfl]
              simp only [OracleProg.eval_andThen, OracleProg.eval_queryVec, PMF.pure_bind]
              split_ifs <;> simp only [OracleProg.eval_ret]
            rw [hvsP, hvsS]
            simp only [OracleProg.eval_ret, PMF.pure_bind, hprP, hp0_eval]
            by_cases hW : (∑ j : Fin m, (inst.fP (inst.G (evalT sd j))).1) ≤ K * m
            · simp only [hW, ↓reduceDIte]
              refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
              refine htail_hon inst.G inst.fV inst.fP sd 1 le_rfl _ _ ?_; exact Or.inr rfl
            · simp only [hW, ↓reduceDIte]
              refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
              refine htail_hon inst.G inst.fV inst.fP sd 1 le_rfl _ _ ?_; exact Or.inl rfl
        refine (show P.runAgainst (grayBoxScoreOracle inst.G inst.fV) unitPMF
            (P.honestStrategy (grayBoxScoreOracle inst.G inst.fP) unitPMF) =
          ((ν.bind fun sd ↦ sub.vInit.map fun sv ↦ (sd, sv)).bind fun st ↦
            (PMF.pure sp0).bind fun sp ↦
              P.runFrom (grayBoxScoreOracle inst.G inst.fV) unitPMF
                (P.honestStrategy (grayBoxScoreOracle inst.G inst.fP) unitPMF) 0 st sp) from
          rfl).trans ?_
        refine (PMF.bind_bind _ _ _).trans (pmf_bind_congr _ fun sd _ ↦ ?_)
        refine (PMF.bind_map _ _ _).trans (pmf_bind_congr _ fun sv _ ↦ ?_)
        exact (PMF.pure_bind sp0 _).trans ((hr0 sd sv).trans
          (PMF.pure_bind sp0 fun sp ↦
            sub.runFrom (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
              (sub.honestStrategy (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF) 0 sv sp).symm)
      have hkl := fixed_mismatch_mean_le hK hγ1 inst.hmis
      let dFn : X → ℝ := fun x ↦ |scoreVal (inst.fP x) - scoreVal (inst.fV x)|
      let E1 : Set (Fin (2 ^ (2 * s))) :=
        {sd | η / 8 ≤ |(∑ j, scoreVal (inst.fP (inst.G (evalT sd j)))) / (m : ℝ) -
          scoreMean inst.D inst.fP|}
      let E2 : Set (Fin (2 ^ (2 * s))) :=
        {sd | η / 8 ≤ |(∑ j, dFn (inst.G (evalT sd j))) / (m : ℝ) -
          ∑ x, (inst.D x).toReal * dFn x|}
      have hE1 : (ν.toOuterMeasure E1).toReal ≤ δ / 4 :=
        hcheb inst.hG (fun x ↦ scoreVal (inst.fP x)) (fun _ ↦ scoreVal_mem_Icc hK _)
      have hE2 : (ν.toOuterMeasure E2).toReal ≤ δ / 4 :=
        hcheb inst.hG dFn (fun _ ↦ abs_scoreVal_sub_mem_Icc hK _ _)
      have hGc : (ν.toOuterMeasure (E1 ∪ E2)ᶜᶜ).toReal ≤ δ / 2 := by
        rw [compl_compl]; linarith [pmf_prob_union_le ν E1 E2]
      have hgood : ∀ sd ∈ ν.support, sd ∈ (E1 ∪ E2)ᶜ →
          ((sub.runAgainst (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
            (sub.honestStrategy (fun j ↦ inst.fP (inst.G (evalT sd j))) unitPMF)).toOuterMeasure
            {false}).toReal ≤ δ / 12 := by
        intro sd _ hsd
        have hn1 : |(∑ j, scoreVal (inst.fP (inst.G (evalT sd j)))) / (m : ℝ) -
            scoreMean inst.D inst.fP| < η / 8 := not_le.mp fun h ↦ hsd (Or.inl h)
        have hn2 : |(∑ j, dFn (inst.G (evalT sd j))) / (m : ℝ) -
            ∑ x, (inst.D x).toReal * dFn x| < η / 8 := not_le.mp fun h ↦ hsd (Or.inr h)
        have hwin : |(∑ j, scoreVal (inst.fP (inst.G (evalT sd j)))) / (m : ℝ) - σ| ≤
            ε_c + η / 8 := by
          have hc : |scoreMean inst.D inst.fP - σ| ≤ ε_c := hclose
          set d1 := (∑ j, scoreVal (inst.fP (inst.G (evalT sd j)))) / (m : ℝ) -
            scoreMean inst.D inst.fP
          set d2 := scoreMean inst.D inst.fP - σ
          rw [show (∑ j, scoreVal (inst.fP (inst.G (evalT sd j)))) / (m : ℝ) - σ = d1 + d2 by ring]
          linarith [abs_add_le d1 d2]
        have hrate : (∑ j, dFn (inst.G (evalT sd j))) / (m : ℝ) ≤ κ + η / 8 := by
          linarith [(abs_lt.mp hn2).2, hkl.1]
        have hq_th : (q : ℝ) * (κ + η / 8 + 3 * η / 8) ≤ g * (q : ℝ) / 2 :=
          le_of_eq (by
            change (q : ℝ) * (κ + (g - 2 * κ) / 8 + 3 * (g - 2 * κ) / 8) = g * (q : ℝ) / 2
            ring)
        have hacc := hsub.2.2.2.2.2.2.2.1 (fun j ↦ inst.fV (inst.G (evalT sd j)))
          (fun j ↦ inst.fP (inst.G (evalT sd j))) (p_hi := κ + η / 8) (τ := 3 * η / 8)
          (by positivity) (by positivity) hq_th
          hwin (by simpa only [hleaf_eq, dFn] using hrate)
        rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp,
          pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
        rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at hacc
        have htb : Real.exp (-((q : ℝ) * (3 * η / 8) ^ 2) /
            (2 * (κ + η / 8 + 3 * η / 8 / 3))) ≤ δ / 12 := by
          rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
          have hdp : 0 < 2 * (κ + η / 8 + 3 * η / 8 / 3) := by positivity
          have hdl : 2 * (κ + η / 8 + 3 * η / 8 / 3) ≤ g := by
            have : η = g - 2 * κ := rfl; linarith
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdp]
          calc Real.log (12 / δ) * (2 * (κ + η / 8 + 3 * η / 8 / 3))
              ≤ Real.log (12 / δ) * g := mul_le_mul_of_nonneg_left hdl (by linarith)
            _ ≤ (q : ℝ) * (3 * η / 8) ^ 2 := by
                rw [show (q : ℝ) * (3 * η / 8) ^ 2 = (9 / 64) * ((q : ℝ) * η ^ 2) by ring]
                have hlg : 0 ≤ g * Real.log (12 / δ) := mul_nonneg hg_pos.le (by linarith)
                linarith
        linarith
      have hrej := pmf_bind_prob_le_split ν _ (E1 ∪ E2)ᶜ {false} (by positivity) hgood
      rw [P.honestAcceptProb_eq_outerMeasure, hhon_eq,
        show ({true} : Set Bool) = ({false} : Set Bool)ᶜ by ext b; cases b <;> simp,
        pmf_prob_compl]
      linarith
    · -- Soundness: `δ / 4 + δ / 12 = δ / 3 ≤ δ`!
      let Csub (sd : Fin (2 ^ (2 * s))) : CheatingProver sub.rounds :=
        { State := C.State, init := C.init,
          respond := fun r sc mv ↦ C.respond r sc (if r.1 = 0 then encodeFin sd else mv) }
      have hsnd_eq : P.runAgainst (grayBoxScoreOracle inst.G inst.fV) unitPMF C =
          ν.bind fun sd ↦ sub.runAgainst (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
            (Csub sd) := by
        rw [P.runAgainst_eq_bind]; dsimp only [P]
        simp only [PMF.bind_bind, PMF.bind_map, sub.runAgainst_eq_bind]
        dsimp only [Csub]
        refine pmf_bind_congr _ fun sd _ ↦ pmf_bind_congr _ fun sv _ ↦
          pmf_bind_congr _ fun sc₀ _ ↦ ?_
        refine (P.runFrom_lt _ unitPMF C h0lt _ _).trans
          (Eq.trans ?_ (sub.runFrom_lt _ unitPMF (Csub sd) h0s sv sc₀).symm)
        have hvP0 : (P.vSend ⟨0, h0lt⟩ (sd, sv)).eval (grayBoxScoreOracle inst.G inst.fV)
            unitPMF = PMF.pure (encodeFin sd, (sd, sv)) := by
          dsimp only [P]; simp [OracleProg.eval_ret]
        have hvS0 : (sub.vSend ⟨0, h0s⟩ sv).eval
            (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF = PMF.pure ([], sv) := by
          dsimp only [sub]; rw [seqDescentFixed_vSend_zero rfl, OracleProg.eval_ret]
        have hresp0 : (Csub sd).respond ⟨0, h0s⟩ sc₀ [] =
            C.respond ⟨0, h0lt⟩ sc₀ (encodeFin sd) := rfl
        erw [hvP0, PMF.pure_bind, hvS0, PMF.pure_bind, hresp0]
        refine pmf_bind_congr _ fun resP _ ↦ (htail_snd inst.G inst.fV C sd 1 le_rfl _ _).trans ?_
        have heq : ∀ idx, 1 ≤ idx → ∀ sv₂ sc₂,
            sub.runFrom (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF C idx sv₂ sc₂ =
              sub.runFrom (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF (Csub sd)
                idx sv₂ sc₂ := by
          intro idx
          induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
          | _ _ ih =>
            intro h1 sv₂ sc₂
            by_cases hlt : idx < sub.rounds
            · have hne0 : idx ≠ 0 := by omega
              refine (sub.runFrom_lt _ unitPMF C hlt _ _).trans
                (Eq.trans ?_ (sub.runFrom_lt _ unitPMF (Csub sd) hlt _ _).symm)
              dsimp only [Csub]; simp only [hne0, ↓reduceIte]
              exact pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
                ih _ (by omega) (idx + 1) rfl (by omega) _ _
            · exact (sub.runFrom_ge _ unitPMF C hlt _ _).trans
                (sub.runFrom_ge _ unitPMF (Csub sd) hlt _ _).symm
        exact heq 1 le_rfl _ resP.2
      have hkl := (fixed_mismatch_mean_le hK hγ1 inst.hmis).2
      let Ev : Set (Fin (2 ^ (2 * s))) :=
        {sd | η / 8 ≤ |(∑ j, scoreVal (inst.fV (inst.G (evalT sd j)))) / (m : ℝ) -
          scoreMean inst.D inst.fV|}
      have hEv : (ν.toOuterMeasure Ev).toReal ≤ δ / 4 :=
        hcheb inst.hG (fun x ↦ scoreVal (inst.fV x)) (fun _ ↦ scoreVal_mem_Icc hK _)
      have hgood : ∀ sd ∈ ν.support, sd ∈ Evᶜ →
          ((sub.runAgainst (fun j ↦ inst.fV (inst.G (evalT sd j))) unitPMF
            (Csub sd)).toOuterMeasure {true}).toReal ≤ δ / 12 := by
        intro sd _ hsd
        have hnv : |(∑ j, scoreVal (inst.fV (inst.G (evalT sd j)))) / (m : ℝ) -
            scoreMean inst.D inst.fV| ≤ η / 8 := (not_le.mp hsd).le
        rw [← pmf_bool_true_eq_outerMeasure]
        have hsnd := hsub.2.2.2.2.2.2.2.2 (fun j ↦ inst.fV (inst.G (evalT sd j))) id
          (p_lo := g / 2 + η / 4) (τ := η / 4) le_rfl le_rfl (fun _ _ _ hxy _ ↦ hxy)
          (fun _ _ _ _ _ _ _ ↦ le_rfl) (fun x y ↦ (hleaf_eq x y).ge) (by positivity)
          (by positivity) (by linarith) (by linarith)
          (fun W _ hpass ↦ by
            dsimp only [id]
            have hf : ε_f < |scoreMean inst.D inst.fP - σ| := hfar
            have : g = ε_f - ε_c := rfl
            have : η = g - 2 * κ := rfl
            set a1 := scoreMean inst.D inst.fP - scoreMean inst.D inst.fV
            set a2 := (∑ j, scoreVal (inst.fV (inst.G (evalT sd j)))) / (m : ℝ) -
              scoreMean inst.D inst.fV
            set a3 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) -
              (∑ j, scoreVal (inst.fV (inst.G (evalT sd j)))) / (m : ℝ)
            set a4 := (W : ℝ) / ((K : ℝ) * (m : ℝ)) - σ
            rw [show scoreMean inst.D inst.fP - σ = ((a1 - a2) - a3) + a4 by ring] at hf
            linarith [abs_add_le ((a1 - a2) - a3) a4, abs_sub (a1 - a2) a3, abs_sub a1 a2])
          (Csub sd)
        refine hsnd.trans ?_
        rw [← hexp_δ12]; refine Real.exp_le_exp.mpr ?_
        have hdp : 0 < 2 * (g / 2 + η / 4) := by positivity
        have hdl : 2 * (g / 2 + η / 4) ≤ 3 * g / 2 := by linarith
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdp]
        calc Real.log (12 / δ) * (2 * (g / 2 + η / 4))
            ≤ Real.log (12 / δ) * (3 * g / 2) := mul_le_mul_of_nonneg_left hdl (by linarith)
          _ ≤ (q : ℝ) * (η / 4) ^ 2 := by
              rw [show (q : ℝ) * (η / 4) ^ 2 = ((q : ℝ) * η ^ 2) / 16 by ring]
              linarith
      have hsp := pmf_bind_prob_le_split ν _ Evᶜ {true} (by positivity) hgood
      rw [compl_compl] at hsp
      rw [P.acceptProbAgainst_eq_outerMeasure, hsnd_eq]; linarith
  -- Gray-box resource bounds (verifier: `q` calls to `G` and `f_V`, `0` samples; prover: `m`
  -- calls to `G` and `f_P`, `0` samples; comm: `2 s + b + q d (1 + 2 b)`).
  have hvQ_both : ∀ G fV,
      P.VerifierQueriesFilteredAtMost Sum.isLeft (grayBoxScoreOracle G fV) q ∧
        P.VerifierQueriesFilteredAtMost Sum.isRight (grayBoxScoreOracle G fV) q := by
    intro G fV
    have htl : ∀ sd idx sv r, 1 ≤ idx →
        sub.vQueryFrom (fun _ ↦ true) (fun j ↦ fV (G (evalT sd j))) idx sv r →
        P.vQueryFrom Sum.isLeft (grayBoxScoreOracle G fV) idx (sd, sv) r ∧
          P.vQueryFrom Sum.isRight (grayBoxScoreOracle G fV) idx (sd, sv) r := by
      intro sd idx
      induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv r h1 hq
        rw [sub.vQueryFrom_iff] at hq
        constructor <;> refine (P.vQueryFrom_iff _ _ idx (sd, sv) r).mpr ?_
        · by_cases hlt : idx < sub.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte] at hq
            simp only [show idx < P.rounds from hlt, ↓reduceDIte]
            dsimp only [P]; simp only [hne0, ↓reduceIte]
            exact OracleProg.queryBudget_andThen
              (((liftScoreProgGB_spec (evalT sd) hK G fV _).2.1 r _ hq).1.mono le_rfl
                fun resV r' r'' hr' hrr' mp ↦
                  P.vQueryFrom_mono _ _ (idx + 1) _
                    (ih _ (by omega) (idx + 1) rfl _ r' (by omega) (hr' mp)).1 hrr')
          · simp only [hlt, ↓reduceDIte] at hq
            simp only [show ¬(idx < P.rounds) from hlt, ↓reduceDIte]
            exact ((liftScoreProgGB_spec (evalT sd) hK G fV _).2.1 r _ hq).1
        · by_cases hlt : idx < sub.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte] at hq
            simp only [show idx < P.rounds from hlt, ↓reduceDIte]
            dsimp only [P]; simp only [hne0, ↓reduceIte]
            exact OracleProg.queryBudget_andThen
              (((liftScoreProgGB_spec (evalT sd) hK G fV _).2.1 r _ hq).2.mono le_rfl
                fun resV r' r'' hr' hrr' mp ↦
                  P.vQueryFrom_mono _ _ (idx + 1) _
                    (ih _ (by omega) (idx + 1) rfl _ r' (by omega) (hr' mp)).2 hrr')
          · simp only [hlt, ↓reduceDIte] at hq
            simp only [show ¬(idx < P.rounds) from hlt, ↓reduceDIte]
            exact ((liftScoreProgGB_spec (evalT sd) hK G fV _).2.1 r _ hq).2
    have h0 : ∀ st ∈ P.vInit.support,
        P.vQueryFrom Sum.isLeft (grayBoxScoreOracle G fV) 0 st q ∧
          P.vQueryFrom Sum.isRight (grayBoxScoreOracle G fV) 0 st q := by
      intro st hst
      obtain ⟨sd, _, hmap⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
      obtain ⟨sv, hsv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmap
      have hq0 := hsub.2.2.1 (fun j ↦ fV (G (evalT sd j))) sv hsv
      rw [sub.vQueryFrom_iff] at hq0; simp only [h0s, ↓reduceDIte] at hq0
      dsimp only [sub] at hq0
      erw [seqDescentFixed_vSend_zero rfl, OracleProg.queryBudget_ret] at hq0
      constructor <;> refine (P.vQueryFrom_iff _ _ 0 (sd, sv) q).mpr ?_ <;>
        (simp only [h0lt, ↓reduceDIte]; dsimp only [P];
         simp only [↓reduceIte, OracleProg.queryBudget_ret]; intro mp)
      · exact (htl sd 1 _ q le_rfl (hq0 mp)).1
      · exact (htl sd 1 _ q le_rfl (hq0 mp)).2
    exact ⟨fun st hst ↦ (h0 st hst).1, fun st hst ↦ (h0 st hst).2⟩
  have hpQ_both : ∀ (pred : GrayBoxQuery R X → Bool),
      (pred = Sum.isLeft ∨ pred = Sum.isRight) →
      ∀ G fV fP, P.ProverQueriesFilteredAtMost pred (grayBoxScoreOracle G fV)
        (grayBoxScoreOracle G fP) m := by
    intro pred hpred G fV fP st _ sp _
    have htl : ∀ idx st' sp' rem, 1 ≤ idx →
        P.pQueryFilteredFrom pred (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) idx st' sp'
          rem := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st' sp' rem h1; refine (P.pQueryFilteredFrom_iff _ _ _ idx st' sp' rem).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          have hpr : P.pRespond ⟨idx, hlt⟩ sp' resV.1 =
              match sp'.1 with
              | none => .ret ([], sp')
              | some pc => (sub.pRespond ⟨idx, hlt⟩ sp' resV.1).fromCacheU pc := by
            dsimp only [P]; simp only [hne0, ↓reduceIte]
          rw [hpr]
          cases sp'.1 with
          | none => exact ih _ (by omega) (idx + 1) rfl _ _ rem (by omega)
          | some pc =>
            exact OracleProg.queryBudget_fromCacheU pred pc _ rem
              (OracleProg.forallOutcomes_true pc _ fun _ ↦
                ih _ (by omega) (idx + 1) rfl _ _ rem (by omega))
        · simp [hlt]
    refine (P.pQueryFilteredFrom_iff _ _ _ 0 st sp m).mpr ?_
    simp only [h0lt, ↓reduceDIte]
    refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
    have hpr0 : P.pRespond ⟨0, h0lt⟩ sp resV.1 =
        match decodeFin (2 ^ (2 * s)) resV.1 with
        | none => .ret ([], (none, (0, m)))
        | some sd => liftScoreProgGB (evalT sd) hK (sub.pRespond ⟨0, h0s⟩ sp []) := rfl
    rw [hpr0]
    cases decodeFin (2 ^ (2 * s)) resV.1 with
    | none =>
      simp only [OracleProg.queryBudget_ret]
      exact htl 1 _ _ m le_rfl
    | some sd =>
      have hsub_q : (sub.pRespond ⟨0, h0s⟩ sp []).QueryBudget (fun _ ↦ true)
          (fun j ↦ fP (G (evalT sd j))) m fun resP r ↦
          P.pQueryFilteredFrom pred (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) 1
            (P.vRecv ⟨0, h0lt⟩ resV.2 resP.1) resP.2 r := by
        change (sub.pRespond ⟨0, h0s⟩ sp []).QueryBudget (fun _ ↦ true)
          (fun j ↦ fP (G (evalT sd j))) (m + 0) fun resP r ↦
          P.pQueryFilteredFrom pred (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) 1
            (P.vRecv ⟨0, h0lt⟩ resV.2 resP.1) resP.2 r
        dsimp only [sub]
        rw [seqDescentFixed_pRespond_zero rfl]
        refine OracleProg.queryBudget_andThen
          (OracleProg.queryBudget_queryVec (X := PUnit) (fun _ ↦ true)
            (fun j ↦ fP (G (evalT sd j))) (fun j : Fin m ↦ j) 0 fun r _ ↦ ?_)
        dsimp only
        by_cases hW : (∑ j : Fin m, (fP (G (evalT sd j))).1) ≤ K * m <;>
          simp only [hW, ↓reduceDIte, OracleProg.queryBudget_ret] <;>
          exact htl 1 _ _ r le_rfl
      have hboth := (liftScoreProgGB_spec (evalT sd) hK G fP _).2.1 m _ hsub_q
      rcases hpred with rfl | rfl
      · exact hboth.1
      · exact hboth.2
  have hvS : ∀ G fV, P.VerifierSamplesAtMost (grayBoxScoreOracle G fV) 0 := by
    intro G fV st _
    have haux : ∀ idx (st' : P.VState), P.vSampleFrom (grayBoxScoreOracle G fV) idx st' 0 := by
      intro idx
      induction hri : sub.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro ⟨sd, sv⟩; refine (P.vSampleFrom_iff _ idx (sd, sv) 0).mpr ?_
        by_cases hlt : idx < sub.rounds
        · simp only [show idx < P.rounds from hlt, ↓reduceDIte]
          by_cases h0 : idx = 0
          · subst h0
            have hvs0 : P.vSend ⟨0, hlt⟩ (sd, sv) = .ret (encodeFin sd, (sd, sv)) := rfl
            erw [hvs0]; simp only [OracleProg.sampleBudget_ret]
            exact fun _ ↦ ih _ (by omega) 1 rfl _
          · have hvs : P.vSend ⟨idx, hlt⟩ (sd, sv) =
                (liftScoreProgGB (evalT sd) hK (sub.vSend ⟨idx, hlt⟩ sv)).andThen fun res ↦
                  .ret (res.1, (sd, res.2)) := by
              dsimp only [P]; simp only [h0, ↓reduceIte]
            rw [hvs]
            refine OracleProg.sampleBudget_andThen
              ((liftScoreProgGB_spec (evalT sd) hK G fV _).2.2.1 0 _ ?_)
            dsimp only [sub]
            rw [seqDescentFixed_vSend_ne_zero h0]
            dsimp only
            split_ifs <;> simp only [OracleProg.sampleBudget_ret, OracleProg.sampleBudget_query] <;>
              exact fun _ ↦ ih _ (by omega) (idx + 1) rfl _
        · simp only [show ¬(idx < P.rounds) from hlt, ↓reduceDIte]
          have hvd : P.vDecide (sd, sv) = liftScoreProgGB (evalT sd) hK (sub.vDecide sv) := rfl
          rw [hvd]
          refine (liftScoreProgGB_spec (evalT sd) hK G fV _).2.2.1 0 _ ?_
          dsimp only [sub]; rw [seqDescentFixed_vDecide]
          dsimp only; split_ifs <;> simp
    exact haux 0 st
  have hpS : ∀ G fV fP, P.ProverSamplesAtMost (grayBoxScoreOracle G fV)
      (grayBoxScoreOracle G fP) 0 := by
    intro G fV fP st _ sp _
    have htail0 : ∀ idx (st' : P.VState) (sp' : P.PState), 1 ≤ idx →
        P.pSampleFrom (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) idx st' sp' 0 := by
      intro idx
      induction hri : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro st' sp' h1; refine (P.pSampleFrom_iff _ _ idx st' sp' 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          have hpr : P.pRespond ⟨idx, hlt⟩ sp' resV.1 =
              match sp'.1 with
              | none => .ret ([], sp')
              | some pc => (sub.pRespond ⟨idx, hlt⟩ sp' resV.1).fromCacheU pc := by
            dsimp only [P]; simp only [hne0, ↓reduceIte]
          rw [hpr]
          cases sp'.1 with
          | none => exact ih _ (by omega) (idx + 1) rfl _ _ (by omega)
          | some pc =>
            exact OracleProg.sampleBudget_fromCacheU pc _
              (OracleProg.forallOutcomes_true pc _ fun _ ↦
                ih _ (by omega) (idx + 1) rfl _ _ (by omega))
        · simp [hlt]
    refine (P.pSampleFrom_iff _ _ 0 st sp 0).mpr ?_
    simp only [h0lt, ↓reduceDIte]
    refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
    have hpr0 : P.pRespond ⟨0, h0lt⟩ sp resV.1 =
        match decodeFin (2 ^ (2 * s)) resV.1 with
        | none => .ret ([], (none, (0, m)))
        | some sd => liftScoreProgGB (evalT sd) hK (sub.pRespond ⟨0, h0s⟩ sp []) := rfl
    rw [hpr0]
    cases decodeFin (2 ^ (2 * s)) resV.1 with
    | none => exact htail0 1 _ _ le_rfl
    | some sd =>
      refine (liftScoreProgGB_spec (evalT sd) hK G fP _).2.2.1 0 _ ?_
      dsimp only [sub]
      rw [seqDescentFixed_pRespond_zero rfl]
      refine OracleProg.sampleBudget_andThen
        (OracleProg.sampleBudget_queryVec (X := PUnit)
          (fun j ↦ fP (G (evalT sd j))) (fun j : Fin m ↦ j) 0 ?_)
      dsimp only
      by_cases hW : (∑ j : Fin m, (fP (G (evalT sd j))).1) ≤ K * m <;>
        simp only [hW, ↓reduceDIte, OracleProg.sampleBudget_ret] <;>
        exact htail0 1 _ _ le_rfl
  have hcomm : ∀ G fV fP, P.CommBitsAtMost (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP)
      (2 * s + Nat.clog 2 (K * m + 1) +
        q * Nat.clog 2 m * (1 + 2 * Nat.clog 2 (K * m + 1))) := by
    intro G fV fP ⟨sd₀, sv₀⟩ _ sp _
    let d := Nat.clog 2 m
    let b := Nat.clog 2 (K * m + 1)
    have htl : ∀ idx (st' : P.VState) (sp' : P.PState), 1 ≤ idx → idx ≤ 1 + q * d →
        P.commFrom (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) idx st' sp'
          ((1 + q * d - idx) * (1 + 2 * b)) := by
      intro idx
      induction hri : (1 + q * d) - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro ⟨sd, sv⟩ sp' h1 hle
        rw [← hri]
        refine (P.commFrom_iff _ _ idx (sd, sv) sp' _).mpr ?_
        by_cases hlt : idx < sub.rounds
        · have hlt' : idx < 1 + q * d := hsub.1 ▸ hlt
          have hne0 : idx ≠ 0 := by omega
          have hsp_eq : (1 + q * d - idx) * (1 + 2 * b) =
              (1 + 2 * b) + (1 + q * d - (idx + 1)) * (1 + 2 * b) := by
            rw [show 1 + q * d - idx = 1 + (1 + q * d - (idx + 1)) by omega, add_mul, one_mul]
          have hvlen : (sub.vSend ⟨idx, hlt⟩ sv).ForallOutcomes
              (fun j ↦ fV (G (evalT sd j))) fun r ↦ r.1.length ≤ 1 := by
            dsimp only [sub]
            rw [seqDescentFixed_vSend_ne_zero hne0]
            dsimp only; split_ifs <;> simp
          simp only [show idx < P.rounds from hlt, ↓reduceDIte]
          dsimp only [P]; simp only [hne0, ↓reduceIte]
          refine OracleProg.forallOutcomes_andThen
            ((liftScoreProgGB_spec (evalT sd) hK G fV _).2.2.2 _
              (OracleProg.forallOutcomes_mono hvlen fun resV hmv ↦ ?_))
          simp only [OracleProg.forallOutcomes_ret]
          have hpok : ∀ (mp : List Bool) (sp₂ : sub.PState), mp.length ≤ 2 * b →
              resV.1.length + mp.length ≤ (1 + q * d - idx) * (1 + 2 * b) ∧
                P.commFrom (grayBoxScoreOracle G fV) (grayBoxScoreOracle G fP) (idx + 1)
                  (sd, sub.vRecv ⟨idx, hlt⟩ resV.2 mp) sp₂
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
            exact OracleProg.forallOutcomes_fromCacheU pc _
              (OracleProg.forallOutcomes_mono hp_len fun resP hmp ↦ hpok resP.1 resP.2 hmp)
        · simp [show ¬(idx < P.rounds) from hlt]
    refine (P.commFrom_iff _ _ 0 (sd₀, sv₀) sp (2 * s + b + q * d * (1 + 2 * b))).mpr ?_
    simp only [h0lt, ↓reduceDIte]
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd₀, sv₀) = .ret (encodeFin sd₀, (sd₀, sv₀)) := rfl
    have hpr0 : P.pRespond ⟨0, h0lt⟩ sp (encodeFin sd₀) =
        liftScoreProgGB (evalT sd₀) hK (sub.pRespond ⟨0, h0s⟩ sp []) := by
      dsimp only [P]; simp only [↓reduceIte, decodeFin_encodeFin]
    erw [hvs0, OracleProg.forallOutcomes_ret, hpr0]
    refine (liftScoreProgGB_spec (evalT sd₀) hK G fP _).2.2.2 _ ?_
    dsimp only [sub]
    rw [seqDescentFixed_pRespond_zero rfl]
    refine OracleProg.forallOutcomes_andThen
      (OracleProg.forallOutcomes_queryVec (X := PUnit) _ _ ?_)
    have hsd_len : (encodeFin sd₀).length = 2 * s := by
      rw [length_encodeFin, Nat.clog_pow 2 (2 * s) Nat.one_lt_two]
    dsimp only
    by_cases hW : (∑ j : Fin m, (fP (G (evalT sd₀ j))).1) ≤ K * m
    · simp only [hW, ↓reduceDIte, OracleProg.forallOutcomes_ret]
      have hbl := length_encodeFin (⟨_, Nat.lt_succ_of_le hW⟩ : Fin (K * m + 1))
      exact ⟨by rw [hsd_len, hbl]; dsimp [b]; omega,
        P.commFrom_mono (by rw [hsd_len, hbl, Nat.add_sub_cancel_left (2 * s + b),
          Nat.add_sub_cancel_left 1 (q * d)]) (htl 1 _ _ le_rfl (by omega))⟩
    · simp only [hW, ↓reduceDIte, OracleProg.forallOutcomes_ret]
      exact ⟨by rw [hsd_len]; simp; omega,
        P.commFrom_mono (by rw [hsd_len, List.length_nil, add_zero, add_assoc (2 * s),
          Nat.add_sub_cancel_left 1 (q * d), Nat.add_sub_cancel_left (2 * s)]
                            exact Nat.le_add_left _ b)
          (htl 1 _ _ le_rfl (by omega))⟩
  have hipp : IsMismatchGBIPPWithErrors R X K ρ γ σ ε_c ε_f (1 / 3) (1 / 3) P :=
    ⟨hεc, hε, hεf, fun inst hc ↦ by linarith [hmain.2.2.2.1 inst hc],
      fun inst hf C ↦ (hmain.2.2.2.2 inst hf C).trans hδ3.le⟩
  exact ⟨P, hmain, hipp, rfl, fun G fV ↦ (hvQ_both G fV).1, fun G fV ↦ (hvQ_both G fV).2,
    hpQ_both Sum.isLeft (Or.inl rfl), hpQ_both Sum.isRight (Or.inr rfl), hvS, hpS, hcomm⟩

end Papers.arxiv_2609_32007
