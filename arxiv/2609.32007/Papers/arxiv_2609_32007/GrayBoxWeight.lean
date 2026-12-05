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

public import Papers.arxiv_2609_32007.WeightedHammingWeight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gray-Box Weighted Hamming Weight & Reusable Public Audit Sets (`arXiv:2609.32007`, §§4.1.2–3)

Section 4.1.2 (Lemma 4.9, Protocol `Π_WM^GB` & Theorem 4.10) and Section 4.1.3 (Proposition 4.11)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-- Canonical bijection `Fin (2 ^ R) ≃ (Fin R → Bool)` indexing `R`-bit sampler random tapes. -/
noncomputable def tapeFinEquiv (R : ℕ) : Fin (2 ^ R) ≃ (Fin R → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Virtual Boolean string `z : Fin (2 ^ R) → Bool` pulling `f` back along `G`. -/
noncomputable def grayBoxPullback {R : ℕ} {X : Type} (G : (Fin R → Bool) → X) (f : X → Bool) :
    Fin (2 ^ R) → Bool := fun i ↦ f (G (tapeFinEquiv R i))

/-- Simulate coordinate query `z(r) = f(G(r))` via one call to `G` and one query to `f`. -/
def simGrayBoxBit {R : ℕ} {X : Type} (r : Fin R → Bool) :
    OracleProg (GrayBoxQuery R X) (GrayBoxAns X) PUnit Bool :=
  .query (.inl r) fun aG ↦ match aG with
    | .inl x => .query (.inr x) fun af ↦ match af with | .inr b => .ret b | .inl _ => .ret false
    | .inr _ => .ret false

/-- **Lemma 4.9 (Pullback to the Sampler's Random Tapes)** (`\label{lem:gray-box-pullback}`,
`weighted_hamming_weight.tex:453-484`): if `G : (Fin R → Bool) → X` pushes `U_R` forward to `D`,
then `z(r) = f(G(r))` has `wt(z) = wt_D(f)` and `Δ_HW(z, σ) = Δ_dwHW((D, f), σ)`, and each query
`z(r)` uses `1` call to `G` and `1` query to `f`. -/
theorem grayBox_pullback_weight {R : ℕ} {X : Type} {D : PMF X} {G : (Fin R → Bool) → X}
    (hG : IsGrayBoxSampler R D G) (f : X → Bool) :
    relHammingWeight (grayBoxPullback G f) = weightedHammingWeight D f ∧
      (∀ σ : ℝ, hwDist (grayBoxPullback G f) σ = dwHWDist D f σ) ∧
      (∀ r : Fin R → Bool,
        (simGrayBoxBit r).eval (grayBoxOracle G f) unitPMF = PMF.pure (f (G r)) ∧
        (simGrayBoxBit r).QueryBudget Sum.isLeft (grayBoxOracle G f) 1 (fun _ _ ↦ True) ∧
        (simGrayBoxBit r).QueryBudget Sum.isRight (grayBoxOracle G f) 1 (fun _ _ ↦ True)) := by
  have hwt : relHammingWeight (grayBoxPullback G f) = weightedHammingWeight D f := by
    have h1 : weightedHammingWeight D f =
        (((Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)).map (f ∘ G)) true).toReal := by
      rw [← hG, weightedHammingWeight_map, weightedHammingWeight_eq_pushforward]; rfl
    rw [h1, pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, inv_mul_eq_div, ← sum_div,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard : absHammingWeight (grayBoxPullback G f) =
        #(univ.filter fun r : Fin R → Bool ↦ f (G r) = true) :=
      absHammingWeight_eq_of_filter_card <| card_bij (fun i _ ↦ tapeFinEquiv R i)
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (tapeFinEquiv R).injective h)
        (fun r hr ↦ ⟨(tapeFinEquiv R).symm r, mem_filter.mpr ⟨mem_univ _,
          by simpa [grayBoxPullback] using (mem_filter.mp hr).2⟩,
          (tapeFinEquiv R).apply_symm_apply r⟩)
    rw [relHammingWeight_of_absHammingWeight hcard, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨hwt, hwDist_eq_dwHWDist_of_eq hwt, fun r ↦ ⟨rfl, trivial, trivial⟩⟩

/-- Lift any `OracleProg (Fin (2 ^ R)) Bool PUnit γ` to the gray-box oracle by replacing each query
`i : Fin (2 ^ R)` with one call to `G (tapeFinEquiv R i)` followed by one query to `f`. -/
noncomputable def liftProgGrayBox {R : ℕ} {X γ : Type} :
    OracleProg (Fin (2 ^ R)) Bool PUnit γ →
      OracleProg (GrayBoxQuery R X) (GrayBoxAns X) PUnit γ
  | .ret v => .ret v
  | .query i next =>
    (simGrayBoxBit (tapeFinEquiv R i)).andThen fun b ↦ liftProgGrayBox (next b)
  | .sample next => .sample fun u ↦ liftProgGrayBox (next u)

private lemma liftProgGrayBox_spec {R : ℕ} {X γ : Type} (G : (Fin R → Bool) → X) (f : X → Bool) :
    ∀ (p : OracleProg (Fin (2 ^ R)) Bool PUnit γ),
      (liftProgGrayBox (X := X) p).eval (grayBoxOracle G f) unitPMF =
          p.eval (grayBoxPullback G f) unitPMF ∧
        (∀ q post, p.QueryBudget (fun _ ↦ true) (grayBoxPullback G f) q post →
          (liftProgGrayBox (X := X) p).QueryBudget Sum.isLeft (grayBoxOracle G f) q post ∧
          (liftProgGrayBox (X := X) p).QueryBudget Sum.isRight (grayBoxOracle G f) q post) ∧
        (∀ s post, p.SampleBudget (grayBoxPullback G f) s post →
          (liftProgGrayBox (X := X) p).SampleBudget (grayBoxOracle G f) s post) ∧
        (∀ post, p.ForallOutcomes (grayBoxPullback G f) post →
          (liftProgGrayBox (X := X) p).ForallOutcomes (grayBoxOracle G f) post)
  | .ret _ => ⟨rfl, fun _ _ h ↦ ⟨h, h⟩, fun _ _ h ↦ h, fun _ h ↦ h⟩
  | .query i next => by
    obtain ⟨he, hq, hs, hf⟩ := liftProgGrayBox_spec G f (next (grayBoxPullback G f i))
    refine ⟨he, fun q post h ↦ ?_, fun s post h ↦ hs s post h, fun post h ↦ hf post h⟩
    cases q with
    | zero => exact False.elim h
    | succ q' =>
      rw [OracleProg.queryBudget_query] at h; simp only [↓reduceIte] at h
      exact ⟨(hq q' post h).1, (hq q' post h).2⟩
  | .sample next => by
    refine ⟨?_, fun q post h ↦ ⟨fun u ↦ ((liftProgGrayBox_spec G f (next u)).2.1 q post (h u)).1,
        fun u ↦ ((liftProgGrayBox_spec G f (next u)).2.1 q post (h u)).2⟩,
      fun s post h ↦ ?_,
      fun post h u ↦ (liftProgGrayBox_spec G f (next u)).2.2.2 post (h u)⟩
    · simp only [liftProgGrayBox, OracleProg.eval_sample]
      exact pmf_bind_congr _ fun u _ ↦ (liftProgGrayBox_spec G f (next u)).1
    · cases s with
      | zero => exact False.elim h
      | succ s' => exact fun u ↦ (liftProgGrayBox_spec G f (next u)).2.2.1 s' post (h u)

/-- **General Gray-Box Transfer Compiler** (`weighted_hamming_weight.tex:486-505, 529-531`):
transforms any Hamming-weight protocol `P` on `Fin (2 ^ R)` into a gray-box DWHW protocol over `X`
by answering each coordinate query `z(r)` via one call to `G(r)` and one query to `f(G(r))`. -/
noncomputable def grayBoxTransfer (R : ℕ) (X : Type)
    (P : OracleProtocol (Fin (2 ^ R)) Bool (Fin (2 ^ R)) Bool PUnit) :
    OracleProtocol (GrayBoxQuery R X) (GrayBoxAns X) (GrayBoxQuery R X) (GrayBoxAns X) PUnit where
  rounds := P.rounds; VState := P.VState; PState := P.PState; vInit := P.vInit; pInit := P.pInit
  vSend := fun k sv ↦ liftProgGrayBox (P.vSend k sv); vRecv := P.vRecv
  pRespond := fun k sp mv ↦ liftProgGrayBox (P.pRespond k sp mv)
  vDecide := fun sv ↦ liftProgGrayBox (P.vDecide sv)

/-- **Theorem 4.10 (Part 1 — General Gray-Box Transfer of Any Section 3 Trade-off)**
(`\label{thm:gray-box-whw}`, `weighted_hamming_weight.tex:529-548`): any protocol `P` on
`Fin (2 ^ R)` for `σ` transfers to `grayBoxTransfer R X P` with identical errors, rounds, and
communication, `qV` verifier calls/queries to `G`/`f`, `qP` honest-prover calls/queries, and `0`
samples. -/
theorem grayBox_transfer_spec (R : ℕ) (X : Type) {σ ε_c ε_f δ_c δ_s : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (P : OracleProtocol (Fin (2 ^ R)) Bool (Fin (2 ^ R)) Bool PUnit) (qV qP c : ℕ)
    (hcomp : ∀ z, hwDist z σ ≤ ε_c → 1 - δ_c ≤ P.honestAcceptProb z z unitPMF)
    (hsound : ∀ z, ε_f < hwDist z σ → ∀ C, P.acceptProbAgainst z unitPMF C ≤ δ_s)
    (hV : ∀ z, P.VerifierQueriesAtMost z qV)
    (hP : ∀ z, P.ProverQueriesFilteredAtMost (fun _ ↦ true) z z qP)
    (hsV : ∀ z, P.VerifierSamplesAtMost z 0) (hsP : ∀ z, P.ProverSamplesAtMost z z 0)
    (hc : ∀ z, P.CommBitsAtMost z z c) :
    let Q := grayBoxTransfer R X P
    IsGrayBoxDWHWIPPWithErrors R X σ ε_c ε_f δ_c δ_s Q ∧ Q.rounds = P.rounds ∧
      (∀ G f, Q.VerifierQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f) qV) ∧
      (∀ G f, Q.VerifierQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f) qV) ∧
      (∀ G f, Q.ProverQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f)
        (grayBoxOracle G f) qP) ∧
      (∀ G f, Q.ProverQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f)
        (grayBoxOracle G f) qP) ∧
      (∀ G f, Q.VerifierSamplesAtMost (grayBoxOracle G f) 0) ∧
      (∀ G f, Q.ProverSamplesAtMost (grayBoxOracle G f) (grayBoxOracle G f) 0) ∧
      (∀ G f, Q.CommBitsAtMost (grayBoxOracle G f) (grayBoxOracle G f) c) := by
  intro Q
  have hrun_snd : ∀ (G : (Fin R → Bool) → X) (f : X → Bool) (C : CheatingProver P.rounds),
      Q.runAgainst (grayBoxOracle G f) unitPMF C =
        P.runAgainst (grayBoxPullback G f) unitPMF C := fun G f C ↦ by
    have hstep : ∀ idx sv sc, Q.runFrom (grayBoxOracle G f) unitPMF C idx sv sc =
        P.runFrom (grayBoxPullback G f) unitPMF C idx sv sc := by
      intro idx; induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        intro sv sc; by_cases hlt : idx < P.rounds
        · refine (Q.runFrom_lt (grayBoxOracle G f) unitPMF C hlt sv sc).trans
            (Eq.trans ?_ (P.runFrom_lt (grayBoxPullback G f) unitPMF C hlt sv sc).symm)
          dsimp only [Q, grayBoxTransfer]; rw [(liftProgGrayBox_spec G f _).1]
          exact pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
            ih _ (by omega) (idx + 1) rfl _ _
        · exact (Q.runFrom_ge (grayBoxOracle G f) unitPMF C hlt sv sc).trans
            ((liftProgGrayBox_spec G f _).1.trans
              (P.runFrom_ge (grayBoxPullback G f) unitPMF C hlt sv sc).symm)
    erw [Q.runAgainst_eq_bind, P.runAgainst_eq_bind]; dsimp only [Q, grayBoxTransfer]
    exact pmf_bind_congr _ fun sv _ ↦ pmf_bind_congr _ fun sc _ ↦ hstep 0 sv sc
  have hhon_eq : ∀ (G : (Fin R → Bool) → X) (f : X → Bool),
      Q.honestAcceptProb (grayBoxOracle G f) (grayBoxOracle G f) unitPMF =
        P.honestAcceptProb (grayBoxPullback G f) (grayBoxPullback G f) unitPMF := fun G f ↦ by
    rw [Q.honestAcceptProb_eq_true_toReal, P.honestAcceptProb_eq_true_toReal,
      P.runAgainst_honestStrategy_eq_bind]
    erw [hrun_snd, P.runAgainst_eq_bind]
    have hinit : (Q.honestStrategy (grayBoxOracle G f) unitPMF).init = P.pInit :=
      Q.honestStrategy_init _ _
    erw [hinit]; congr 2; refine pmf_bind_congr _ fun sv _ ↦ pmf_bind_congr _ fun sp _ ↦ ?_
    suffices ∀ idx sv sp,
        P.runFrom (grayBoxPullback G f) unitPMF (Q.honestStrategy (grayBoxOracle G f) unitPMF)
          idx sv sp =
        P.runFrom (grayBoxPullback G f) unitPMF
          (P.honestStrategy (grayBoxPullback G f) unitPMF) idx sv sp from this 0 sv sp
    intro idx; induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv sp; by_cases hlt : idx < P.rounds
      · erw [P.runFrom_lt _ _ _ hlt, P.runFrom_lt _ _ _ hlt]
        refine pmf_bind_congr _ fun resV _ ↦ ?_
        have hrQ : (Q.honestStrategy (grayBoxOracle G f) unitPMF).respond ⟨idx, hlt⟩ sp resV.1 =
            (P.pRespond ⟨idx, hlt⟩ sp resV.1).eval (grayBoxPullback G f) unitPMF :=
          (Q.honestStrategy_respond _ _ ⟨idx, hlt⟩ sp resV.1).trans (liftProgGrayBox_spec G f _).1
        erw [hrQ, P.honestStrategy_respond]
        exact pmf_bind_congr _ fun _ _ ↦ ih _ (by omega) (idx + 1) rfl _ _
      · erw [P.runFrom_ge _ _ _ hlt, P.runFrom_ge _ _ _ hlt]
  have hvQ : ∀ (pr : GrayBoxQuery R X → Bool), pr = Sum.isLeft ∨ pr = Sum.isRight →
      ∀ G f idx sv q q', P.vQueryFrom (fun _ ↦ true) (grayBoxPullback G f) idx sv q → q ≤ q' →
      Q.vQueryFrom pr (grayBoxOracle G f) idx sv q' := by
    intro pr hpr G f idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv q q' h hqq; rw [P.vQueryFrom_iff] at h
      refine (Q.vQueryFrom_iff pr (grayBoxOracle G f) idx sv q').mpr ?_
      by_cases hlt : idx < P.rounds
      · simp only [hlt, ↓reduceDIte] at h; have hltQ : idx < Q.rounds := hlt
        simp only [hltQ, ↓reduceDIte]
        have hsp := (liftProgGrayBox_spec G f (P.vSend ⟨idx, hlt⟩ sv)).2.1 q _ h
        rcases hpr with rfl | rfl
        · exact hsp.1.mono hqq fun _ r r' hr hrr mp ↦ ih _ (by omega) (idx + 1) rfl _ r r' (hr mp)
            hrr
        · exact hsp.2.mono hqq fun _ r r' hr hrr mp ↦ ih _ (by omega) (idx + 1) rfl _ r r' (hr mp)
            hrr
      · simp only [hlt, ↓reduceDIte] at h; have hgeQ : ¬ (idx < Q.rounds) := hlt
        simp only [hgeQ, ↓reduceDIte]
        have hsp := (liftProgGrayBox_spec G f (P.vDecide sv)).2.1 q _ h
        rcases hpr with rfl | rfl
        · exact hsp.1.mono hqq fun _ _ _ _ _ ↦ trivial
        · exact hsp.2.mono hqq fun _ _ _ _ _ ↦ trivial
  have hpQ : ∀ (pr : GrayBoxQuery R X → Bool), pr = Sum.isLeft ∨ pr = Sum.isRight →
      ∀ G f idx sv sp q q',
      P.pQueryFilteredFrom (fun _ ↦ true) (grayBoxPullback G f) (grayBoxPullback G f) idx sv sp q →
      q ≤ q' → Q.pQueryFilteredFrom pr (grayBoxOracle G f) (grayBoxOracle G f) idx sv sp q' := by
    intro pr hpr G f idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv sp q q' h hqq; rw [P.pQueryFilteredFrom_iff] at h
      refine (Q.pQueryFilteredFrom_iff pr _ _ idx sv sp q').mpr ?_
      by_cases hlt : idx < P.rounds
      · simp only [hlt, ↓reduceDIte] at h; have hltQ : idx < Q.rounds := hlt
        simp only [hltQ, ↓reduceDIte]
        refine (liftProgGrayBox_spec G f _).2.2.2 _
          (OracleProg.forallOutcomes_mono h fun resV hr ↦ ?_)
        have hsp := (liftProgGrayBox_spec G f (P.pRespond ⟨idx, hlt⟩ sp resV.1)).2.1 q _ hr
        rcases hpr with rfl | rfl
        · exact hsp.1.mono hqq fun _ r r' h1 h2 ↦ ih _ (by omega) (idx + 1) rfl _ _ r r' h1 h2
        · exact hsp.2.mono hqq fun _ r r' h1 h2 ↦ ih _ (by omega) (idx + 1) rfl _ _ r r' h1 h2
      · have hgeQ : ¬ (idx < Q.rounds) := hlt; simp only [hgeQ, ↓reduceDIte]
  have hvS : ∀ G f idx sv s s', P.vSampleFrom (grayBoxPullback G f) idx sv s → s ≤ s' →
      Q.vSampleFrom (grayBoxOracle G f) idx sv s' := by
    intro G f idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv s s' h hss; rw [P.vSampleFrom_iff] at h
      refine (Q.vSampleFrom_iff _ idx sv s').mpr ?_
      by_cases hlt : idx < P.rounds
      · simp only [hlt, ↓reduceDIte] at h; have hltQ : idx < Q.rounds := hlt
        simp only [hltQ, ↓reduceDIte]
        exact ((liftProgGrayBox_spec G f _).2.2.1 s _ h).mono hss fun _ r r' hr hrr mp ↦
          ih _ (by omega) (idx + 1) rfl _ r r' (hr mp) hrr
      · simp only [hlt, ↓reduceDIte] at h; have hgeQ : ¬ (idx < Q.rounds) := hlt
        simp only [hgeQ, ↓reduceDIte]
        exact ((liftProgGrayBox_spec G f _).2.2.1 s _ h).mono hss fun _ _ _ _ _ ↦ trivial
  have hpS : ∀ G f idx sv sp s s',
      P.pSampleFrom (grayBoxPullback G f) (grayBoxPullback G f) idx sv sp s → s ≤ s' →
      Q.pSampleFrom (grayBoxOracle G f) (grayBoxOracle G f) idx sv sp s' := by
    intro G f idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv sp s s' h hss; rw [P.pSampleFrom_iff] at h
      refine (Q.pSampleFrom_iff _ _ idx sv sp s').mpr ?_
      by_cases hlt : idx < P.rounds
      · simp only [hlt, ↓reduceDIte] at h; have hltQ : idx < Q.rounds := hlt
        simp only [hltQ, ↓reduceDIte]
        exact (liftProgGrayBox_spec G f _).2.2.2 _ (OracleProg.forallOutcomes_mono h fun _ hr ↦
          ((liftProgGrayBox_spec G f _).2.2.1 s _ hr).mono hss fun _ r r' hr' hrr ↦
            ih _ (by omega) (idx + 1) rfl _ _ r r' hr' hrr)
      · have hgeQ : ¬ (idx < Q.rounds) := hlt; simp only [hgeQ, ↓reduceDIte]
  have hC : ∀ G f idx sv sp b, P.commFrom (grayBoxPullback G f) (grayBoxPullback G f) idx sv sp b →
      Q.commFrom (grayBoxOracle G f) (grayBoxOracle G f) idx sv sp b := by
    intro G f idx
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro sv sp b h; rw [P.commFrom_iff] at h; refine (Q.commFrom_iff _ _ idx sv sp b).mpr ?_
      by_cases hlt : idx < P.rounds
      · simp only [hlt, ↓reduceDIte] at h; have hltQ : idx < Q.rounds := hlt
        simp only [hltQ, ↓reduceDIte]
        exact (liftProgGrayBox_spec G f _).2.2.2 _ (OracleProg.forallOutcomes_mono h fun _ hr ↦
          (liftProgGrayBox_spec G f _).2.2.2 _ (OracleProg.forallOutcomes_mono hr fun _ hr' ↦
            ⟨hr'.1, ih _ (by omega) (idx + 1) rfl _ _ _ hr'.2⟩))
      · have hgeQ : ¬ (idx < Q.rounds) := hlt; simp only [hgeQ, ↓reduceDIte]
  refine ⟨⟨hεc, hε, hεf, fun inst hclose ↦ ?_, fun inst hfar C ↦ ?_⟩, rfl,
    fun G f sv hsv ↦ hvQ _ (Or.inl rfl) G f 0 sv qV qV (hV _ sv hsv) le_rfl,
    fun G f sv hsv ↦ hvQ _ (Or.inr rfl) G f 0 sv qV qV (hV _ sv hsv) le_rfl,
    fun G f sv hsv sp hsp ↦ hpQ _ (Or.inl rfl) G f 0 sv sp qP qP (hP _ sv hsv sp hsp) le_rfl,
    fun G f sv hsv sp hsp ↦ hpQ _ (Or.inr rfl) G f 0 sv sp qP qP (hP _ sv hsv sp hsp) le_rfl,
    fun G f sv hsv ↦ hvS G f 0 sv 0 0 (hsV _ sv hsv) le_rfl,
    fun G f sv hsv sp hsp ↦ hpS G f 0 sv sp 0 0 (hsP _ sv hsv sp hsp) le_rfl,
    fun G f sv hsv sp hsp ↦ hC G f 0 sv sp c (hc _ sv hsv sp hsp)⟩
  · dsimp only at hclose ⊢; rw [hhon_eq]
    exact hcomp _ ((grayBox_pullback_weight inst.isSampler inst.f).2.1 σ ▸ hclose)
  · dsimp only at hfar ⊢
    exact (congrArg (fun μ : PMF Bool ↦ (μ true).toReal) (hrun_snd inst.G inst.f C)).trans_le
      (hsound _ ((grayBox_pullback_weight inst.isSampler inst.f).2.1 σ ▸ hfar) C)

/-- **Theorem 4.10 (Part 2 — Protocol `Π_WM^GB` Logarithmic-Round Gray-Box Upper Bound)**
(`\label{thm:gray-box-whw}`, `weighted_hamming_weight.tex:507-548`): for `R : ℕ`, `X`, `σ : ℝ`,
`0 ≤ ε_c < ε_f ≤ 1` (`g = ε_f - ε_c`), and `δ ∈ (0, 1 / 4)`, combining `GF(2^s)` affine
pairwise-independent tape sampling (`s = max 1 (max R ⌈log₂ m⌉)`) with `exactHWLogIPP` and
`grayBoxTransfer` gives errors `≤ 2 δ` (an IPP when `δ ≤ 1 / 6`), `1 + ⌈log₂ m⌉` rounds,
`q = ⌈4 ln(1 / δ) / g⌉₊` verifier calls/queries, `m = ⌈4 / (δ g²)⌉₊` honest-prover calls/queries,
`0` samples, and `2 s + ⌈log₂(m + 1)⌉ + ⌈log₂ m⌉ (q + q ⌈log₂(m + 1)⌉)` communication bits. -/
theorem piWMGB_spec (R : ℕ) (X : Type) {σ ε_c ε_f δ : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1) (hδ0 : 0 < δ) (_hδ4 : δ < 1 / 4) :
    let g := toleranceGap ε_c ε_f; let m := ⌈4 / (δ * g ^ 2)⌉₊
    let q := ⌈4 * Real.log (1 / δ) / g⌉₊; let s := max 1 (max R (Nat.clog 2 m))
    ∃ P : OracleProtocol (GrayBoxQuery R X) (GrayBoxAns X)
        (GrayBoxQuery R X) (GrayBoxAns X) PUnit,
      IsGrayBoxDWHWIPPWithErrors R X σ ε_c ε_f (2 * δ) (2 * δ) P ∧
      (δ ≤ 1 / 6 → IsGrayBoxDWHWIPP R X σ ε_c ε_f P) ∧ P.rounds = 1 + Nat.clog 2 m ∧
      (∀ G f, P.VerifierQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f) q) ∧
      (∀ G f, P.VerifierQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f) q) ∧
      (∀ G f, P.ProverQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f)
        (grayBoxOracle G f) m) ∧
      (∀ G f, P.ProverQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f)
        (grayBoxOracle G f) m) ∧
      (∀ G f, P.VerifierSamplesAtMost (grayBoxOracle G f) 0) ∧
      (∀ G f, P.ProverSamplesAtMost (grayBoxOracle G f) (grayBoxOracle G f) 0) ∧
      (∀ G f, P.CommBitsAtMost (grayBoxOracle G f) (grayBoxOracle G f)
        (2 * s + Nat.clog 2 (m + 1) + Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1)))) := by
  intro g m q s
  have hg : 0 < g := toleranceGap_pos hε
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨evalT, h1T, h2T⟩ := exists_gf2_pairwiseIndependent_tapes R m
  let _ : Nonempty (Fin (2 ^ (2 * s))) := ⟨⟨0, by positivity⟩⟩
  let ν : PMF (Fin (2 ^ (2 * s))) := Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * s)))
  let evalIdx : Fin (2 ^ (2 * s)) → Fin m → Fin (2 ^ R) :=
    fun sd j ↦ (tapeFinEquiv R).symm (evalT sd j)
  let sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit :=
    fun W ↦ exactHWLogIPP m W.1 q
  let rSub := Nat.clog 2 m
  have hsub_spec := fun W : Fin (m + 1) ↦ exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q
  have hsub_r : ∀ W : Fin (m + 1), (sub W).rounds = rSub := fun W ↦ (hsub_spec W).1
  let base : OracleProtocol (Fin (2 ^ R)) Bool (Fin (2 ^ R)) Bool PUnit :=
    { rounds := 1 + rSub
      VState := Fin (2 ^ (2 * s)) × SVPhase (fun W ↦ (sub W).VState) ×
        (∀ W : Fin (m + 1), (sub W).VState)
      PState := Option (Fin (m + 1) × (Fin m → Bool)) × (∀ W : Fin (m + 1), (sub W).PState)
      vInit := ν.bind fun sd ↦
        (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (sd, SVPhase.init, svAll)
      pInit := (depFinPMF fun W ↦ (sub W).pInit).map fun spAll ↦ (none, spAll)
      vSend := fun r st ↦
        if h0 : r.1 = 0 then .ret (encodeFin st.1, st)
        else match st.2.1 with
          | .active W sv =>
            let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hsub_r W]; have := r.2; omega⟩
            (((sub W).vSend j sv).mapOracleU (evalIdx st.1) (fun _ b ↦ b)).andThen fun res ↦
              .ret (res.1, (st.1, .active W res.2, st.2.2))
          | _ => .ret ([], st)
      vRecv := fun r st mp ↦
        if h0 : r.1 = 0 then
          match decodeFin (m + 1) mp with
          | none => (st.1, .reject, st.2.2)
          | some W =>
            if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
              (st.1, .active W (st.2.2 W), st.2.2)
            else (st.1, .reject, st.2.2)
        else match st.2.1 with
          | .active W sv =>
            let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hsub_r W]; have := r.2; omega⟩
            (st.1, .active W ((sub W).vRecv j sv mp), st.2.2)
          | ph => (st.1, ph, st.2.2)
      pRespond := fun r sp mv ↦
        if h0 : r.1 = 0 then
          match decodeFin (2 ^ (2 * s)) mv with
          | none => .ret ([], sp)
          | some sd =>
            (OracleProg.queryVec (evalIdx sd)).andThen fun y ↦
              let W : Fin (m + 1) := ⟨absHammingWeight y,
                Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
              let nextOpt :=
                if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then some (W, y) else none
              .ret (encodeFin W, (nextOpt, sp.2))
        else match sp.1 with
          | none => .ret ([], sp)
          | some (W, y) =>
            let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hsub_r W]; have := r.2; omega⟩
            (((sub W).pRespond j (sp.2 W) mv).fromCacheU y).andThen fun res ↦
              .ret (res.1, (some (W, y), Function.update sp.2 W res.2))
      vDecide := fun st ↦
        match st.2.1 with
        | .active W sv => ((sub W).vDecide sv).mapOracleU (evalIdx st.1) (fun _ b ↦ b)
        | _ => .ret false }
  -- Pairwise-independent Chebyshev on `evalT`.
  have hcheb : ∀ (z : Fin (2 ^ R) → Bool) {τ : ℝ}, 0 < τ →
      ((ν.toOuterMeasure {sd |
        τ ≤ |relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z|}).toReal) ≤
        1 / (4 * (m : ℝ) * τ ^ 2) := by
    intro z τ hτ
    let ind : (Fin R → Bool) → ℝ := fun r ↦ if z ((tapeFinEquiv R).symm r) = true then 1 else 0
    have hind : ∀ r, ind r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have hmz : (∑ r : Fin R → Bool, ind r) / (Fintype.card (Fin R → Bool) : ℝ) =
        relHammingWeight z := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hcz : absHammingWeight z =
          #(univ.filter fun r : Fin R → Bool ↦ z ((tapeFinEquiv R).symm r) = true) :=
        absHammingWeight_eq_of_filter_card <| card_bij (fun i _ ↦ tapeFinEquiv R i)
          (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ (tapeFinEquiv R).injective h)
          (fun r hr ↦ ⟨(tapeFinEquiv R).symm r, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩,
            (tapeFinEquiv R).apply_symm_apply r⟩)
      rw [relHammingWeight_of_absHammingWeight hcz, Nat.cast_pow, Nat.cast_ofNat]
    have hemp : ∀ sd, (∑ i : Fin m, ind (evalT sd i)) / (m : ℝ) =
        relHammingWeight (fun i ↦ z (evalIdx sd i)) :=
      fun sd ↦ relHammingWeight_eq_ind_avg _ (fun i ↦ ind (evalT sd i)) fun _ ↦ rfl
    have hpre : {sd | τ ≤ |relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z|} =
        evalT ⁻¹' {h : Fin m → Fin R → Bool |
          τ ≤ |(∑ i : Fin m, ind (h i)) / (Fintype.card (Fin m) : ℝ) -
            (∑ r, ind r) / (Fintype.card (Fin R → Bool) : ℝ)|} := by
      ext sd; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin, hmz, hemp]
    rw [hpre, ← PMF.toOuterMeasure_map_apply]
    simpa [Fintype.card_fin] using h1T.empirical_mean_chebyshev h2T (by simpa using hm) ind hind hτ
  have hmg2 : 4 / (m : ℝ) / g ^ 2 ≤ δ := by
    have hm_ge : 4 / (δ * g ^ 2) ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_div, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hm_ge; nlinarith
  have hclog_seed : Nat.clog 2 (2 ^ (2 * s)) = 2 * s := Nat.clog_pow 2 (2 * s) Nat.one_lt_two
  have hrej : ∀ z C sd svAll idx sc, 0 < idx →
      base.runFrom z unitPMF C idx (sd, SVPhase.reject, svAll) sc = PMF.pure false := by
    intro z C sd svAll idx sc hpos
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx sc with
    | _ _ ih =>
      by_cases hlt : idx < base.rounds
      · have hne0 : idx ≠ 0 := by omega
        refine (base.runFrom_lt z unitPMF C hlt _ _).trans ?_
        dsimp only [base]; simp only [hne0, ↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
        have hn : ∀ res : List Bool × C.State,
            base.runFrom z unitPMF C (idx + 1) (sd, SVPhase.reject, svAll) res.2 =
              PMF.pure false := fun res ↦
          ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) res.2 (by omega) rfl
        refine (pmf_bind_congr _ fun res _ ↦ hn res).trans ?_
        ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · exact base.runFrom_ge z unitPMF C hlt _ _
  -- Verify `base` specs and apply `grayBox_transfer_spec`.
  have hbase_comp : ∀ z : Fin (2 ^ R) → Bool, hwDist z σ ≤ ε_c →
      1 - 2 * δ ≤ base.honestAcceptProb z z unitPMF := by
    intro z hclose
    have h0lt : 0 < base.rounds := by change 0 < 1 + rSub; omega
    have htail : ∀ sd (W : Fin (m + 1)) svAll j sv spMap, j ≤ rSub →
        let y : Fin m → Bool := fun i ↦ z (evalIdx sd i)
        base.runFrom z unitPMF (base.honestStrategy z unitPMF) (1 + j)
            (sd, SVPhase.active W sv, svAll) (some (W, y), spMap) =
          (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) j sv (spMap W) := by
      intro sd W svAll j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro sv spMap _ y
        by_cases hlt : j < rSub
        · have hltP : 1 + j < base.rounds := by change 1 + j < 1 + rSub; omega
          have hltS : j < (sub W).rounds := by rw [hsub_r W]; exact hlt
          have hne0 : 1 + j ≠ 0 := by omega
          have hfin : (⟨1 + j - 1, by rw [hsub_r W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
            ext; dsimp; omega
          refine (base.runFrom_honest_lt z z unitPMF hltP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_honest_lt y y unitPMF hltS _ _).symm)
          dsimp only [base]
          simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracleU,
            OracleProg.eval_fromCacheU, PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
          refine pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
          have h1 := ih _ (by omega) (j + 1) rfl ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1)
            (Function.update spMap W resP.2) (by omega)
          rw [Function.update_self] at h1
          rw [show 1 + j + 1 = 1 + (j + 1) by omega]; exact h1
        · have hgeP : ¬ (1 + j < base.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_r W]; exact hlt
          refine (base.runFrom_ge z unitPMF _ hgeP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_ge y unitPMF _ hgeS _ _).symm)
          exact OracleProg.eval_mapOracleU (evalIdx sd) (fun _ b ↦ b) z unitPMF _
    have hrun : base.runAgainst z unitPMF (base.honestStrategy z unitPMF) =
        ν.bind fun sd ↦
          let y : Fin m → Bool := fun i ↦ z (evalIdx sd i)
          let W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
            (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
          else PMF.pure false := by
      rw [base.runAgainst_honestStrategy_eq_bind]; dsimp only [base]; rw [PMF.bind_bind]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      have hb : ∀ svAll spAll,
          base.runFrom z unitPMF (base.honestStrategy z unitPMF) 0
              (sd, SVPhase.init, svAll) (none, spAll) =
            let y : Fin m → Bool := fun i ↦ z (evalIdx sd i)
            let W : Fin (m + 1) := ⟨absHammingWeight y,
              Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
              (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 (svAll W) (spAll W)
            else PMF.pure false := by
        intro svAll spAll
        refine (base.runFrom_honest_lt z z unitPMF h0lt _ _).trans ?_
        dsimp only [base]
        simp only [↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind, decodeFin_encodeFin,
          OracleProg.eval_andThen, OracleProg.eval_queryVec]
        split_ifs
        · exact htail sd _ svAll 0 (svAll _) spAll (Nat.zero_le rSub)
        · exact hrej z _ sd svAll 1 _ Nat.one_pos
      refine (PMF.bind_map _ _ _).trans ((pmf_bind_congr _ fun svAll _ ↦
        (PMF.bind_map _ _ _).trans (pmf_bind_congr _ fun spAll _ ↦ hb svAll spAll)).trans ?_)
      by_cases hpw : |((absHammingWeight (fun i ↦ z (evalIdx sd i)) : ℝ) / (m : ℝ)) - σ| ≤
          ε_c + g / 4
      · set W : Fin (m + 1) := ⟨absHammingWeight (fun i ↦ z (evalIdx sd i)),
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        refine (pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
          ite_eq_left_iff.mpr fun hn ↦ absurd hpw hn).trans
          (Eq.trans ?_ (ite_eq_left_iff.mpr fun hn ↦ absurd hpw hn).symm)
        rw [(sub W).runAgainst_honestStrategy_eq_bind,
          ← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W,
          ← (depFinPMF_map_and_support (fun W' ↦ (sub W').pInit)).1 W, PMF.bind_map]
        refine pmf_bind_congr _ fun _ _ ↦ ?_
        dsimp only [Function.comp_def]; exact (PMF.bind_map _ _ _).symm
      · refine (pmf_bind_congr _ fun _ _ ↦ pmf_bind_congr _ fun _ _ ↦
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hpw).trans
          (Eq.trans ?_ (ite_eq_right_iff.mpr fun hp ↦ absurd hp hpw).symm)
        have h1 : ∀ _ : ∀ W', (sub W').VState,
            ((depFinPMF fun W' ↦ (sub W').pInit).bind fun _ ↦ PMF.pure false) = PMF.pure false :=
          fun _ ↦ by ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        refine (pmf_bind_congr _ fun svAll _ ↦ h1 svAll).trans ?_
        ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [base.honestAcceptProb_eq_outerMeasure, hrun]
    let bad : Set (Fin (2 ^ (2 * s))) :=
      {sd | g / 4 ≤ |relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z|}
    have hbad : (ν.toOuterMeasure bad).toReal ≤ δ :=
      (hcheb z (by positivity)).trans (by
        rw [show 1 / (4 * (m : ℝ) * (g / 4) ^ 2) = 4 / (m : ℝ) / g ^ 2 by field_simp]
        exact hmg2)
    let F : Fin (2 ^ (2 * s)) → PMF Bool := fun sd ↦
      let y : Fin m → Bool := fun i ↦ z (evalIdx sd i)
      let W : Fin (m + 1) := ⟨absHammingWeight y,
        Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
        (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
      else PMF.pure false
    have hrl := pmf_bind_prob_le_split ν (fun sd ↦ (F sd).map Bool.not) badᶜ {true} (b := 0)
      le_rfl fun sd _ hsd ↦ by
        simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hsd
        have hpass : |relHammingWeight (fun i ↦ z (evalIdx sd i)) - σ| ≤ ε_c + g / 4 := by
          have hcz : |relHammingWeight z - σ| ≤ ε_c := hclose
          have : relHammingWeight (fun i ↦ z (evalIdx sd i)) - σ =
              (relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z) +
                (relHammingWeight z - σ) := by ring
          linarith [this ▸ abs_add_le
            (relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z)
            (relHammingWeight z - σ)]
        rw [relHammingWeight_of_absHammingWeight rfl] at hpass
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpass hn,
          PMF.toOuterMeasure_map_apply]
        have hp : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
          ext b; cases b <;> simp
        rw [hp, pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
        have h1 := (hsub_spec ⟨absHammingWeight (fun i ↦ z (evalIdx sd i)),
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩).2.2.2.2.2.2.1
          (fun i ↦ z (evalIdx sd i)) rfl
        rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at h1
        linarith
    have hnot : ((ν.bind fun sd ↦ (F sd).map Bool.not).toOuterMeasure {true}).toReal =
        1 - ((ν.bind F).toOuterMeasure {true}).toReal := by
      rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply]
      have : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [this, pmf_prob_compl]
    rw [compl_compl] at hrl
    change 1 - 2 * δ ≤ ((ν.bind F).toOuterMeasure {true}).toReal
    linarith
  have hbase_snd : ∀ z : Fin (2 ^ R) → Bool, ε_f < hwDist z σ →
      ∀ C : CheatingProver base.rounds, base.acceptProbAgainst z unitPMF C ≤ 2 * δ := by
    intro z hfar C
    have h0lt : 0 < base.rounds := by change 0 < 1 + rSub; omega
    have htail : ∀ sd (W : Fin (m + 1)) (init₀ : PMF C.State) svAll₁ j sv sc, j ≤ rSub →
        let Csub : CheatingProver (sub W).rounds :=
          { State := C.State, init := init₀,
            respond := fun k sc' mv ↦ C.respond
              ⟨1 + k.1, show 1 + k.1 < base.rounds from Nat.add_lt_add_left (hsub_r W ▸ k.2) 1⟩
              sc' mv }
        base.runFrom z unitPMF C (1 + j) (sd, SVPhase.active W sv, svAll₁) sc =
          (sub W).runFrom (fun i ↦ z (evalIdx sd i)) unitPMF Csub j sv sc := by
      intro sd W init₀ svAll₁ j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro sv sc _ Csub
        by_cases hlt : j < rSub
        · have hltP : 1 + j < base.rounds := by change 1 + j < 1 + rSub; omega
          have hltS : j < (sub W).rounds := by rw [hsub_r W]; exact hlt
          have hne0 : 1 + j ≠ 0 := by omega
          have hfin : (⟨1 + j - 1, by rw [hsub_r W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
            ext; dsimp; omega
          refine (base.runFrom_lt z unitPMF C hltP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_lt _ unitPMF Csub hltS _ _).symm)
          dsimp only [base, Csub]
          simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracleU,
            PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
          refine pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
          change base.runFrom z unitPMF C (1 + j + 1)
            (sd, SVPhase.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1), svAll₁) resP.2 = _
          rw [show 1 + j + 1 = 1 + (j + 1) by omega]
          exact ih _ (by omega) (j + 1) rfl _ _ (by omega)
        · have hgeP : ¬ (1 + j < base.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_r W]; exact hlt
          refine (base.runFrom_ge z unitPMF C hgeP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_ge _ unitPMF Csub hgeS _ _).symm)
          exact OracleProg.eval_mapOracleU (evalIdx sd) (fun _ b ↦ b) z unitPMF _
    have hrun : base.runAgainst z unitPMF C =
        ν.bind fun sd ↦ C.init.bind fun sc₀ ↦
          (C.respond ⟨0, h0lt⟩ sc₀ (encodeFin sd)).bind fun resP ↦
            match decodeFin (m + 1) resP.1 with
            | none => PMF.pure false
            | some W =>
              if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
                let Csub : CheatingProver (sub W).rounds :=
                  { State := C.State, init := PMF.pure resP.2,
                    respond := fun k sc' mv ↦ C.respond ⟨1 + k.1,
                      show 1 + k.1 < base.rounds from Nat.add_lt_add_left (hsub_r W ▸ k.2) 1⟩
                      sc' mv }
                (sub W).runAgainst (fun i ↦ z (evalIdx sd i)) unitPMF Csub
              else PMF.pure false := by
      rw [base.runAgainst_eq_bind]; dsimp only [base]; rw [PMF.bind_bind]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      refine ((PMF.bind_map _ _ _).trans (PMF.bind_comm _ _ _)).trans ?_
      refine pmf_bind_congr _ fun sc₀ _ ↦ ?_
      have hs0 : ∀ svAll, base.runFrom z unitPMF C 0 (sd, SVPhase.init, svAll) sc₀ =
          (C.respond ⟨0, h0lt⟩ sc₀ (encodeFin sd)).bind fun resP ↦
            match decodeFin (m + 1) resP.1 with
            | none => PMF.pure false
            | some W =>
              if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
                let Csub : CheatingProver (sub W).rounds :=
                  { State := C.State, init := PMF.pure resP.2,
                    respond := fun k sc' mv ↦ C.respond ⟨1 + k.1,
                      show 1 + k.1 < base.rounds from Nat.add_lt_add_left (hsub_r W ▸ k.2) 1⟩
                      sc' mv }
                (sub W).runFrom (fun i ↦ z (evalIdx sd i)) unitPMF Csub 0 (svAll W) resP.2
              else PMF.pure false := fun svAll ↦ by
        refine (base.runFrom_lt z unitPMF C h0lt _ _).trans ?_
        dsimp only [base]; simp only [↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        cases decodeFin (m + 1) resP.1 with
        | none => exact hrej z C sd svAll 1 resP.2 Nat.one_pos
        | some W =>
          change base.runFrom z unitPMF C 1
              (if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then
                 (sd, SVPhase.active W (svAll W), svAll)
               else (sd, SVPhase.reject, svAll)) resP.2 =
            if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4 then _ else _
          split_ifs with hpw
          · exact htail sd W (PMF.pure resP.2) svAll 0 (svAll W) resP.2 (Nat.zero_le rSub)
          · exact hrej z C sd svAll 1 resP.2 Nat.one_pos
      refine (pmf_bind_congr _ fun svAll _ ↦ hs0 svAll).trans ((PMF.bind_comm _ _ _).trans ?_)
      refine pmf_bind_congr _ fun resP _ ↦ ?_
      cases decodeFin (m + 1) resP.1 with
      | none =>
        change ((depFinPMF fun W' ↦ (sub W').vInit).bind fun _ ↦ PMF.pure false) = PMF.pure false
        ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | some W =>
        by_cases hpw : |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 4
        · have hi := fun {α : Type} {a b : α} ↦
            @ite_eq_left_iff α _ _ a b |>.mpr fun hn : ¬(|((W.1 : ℝ) / (m : ℝ)) - σ| ≤ _) ↦
              absurd hpw hn
          refine (pmf_bind_congr _ fun _ _ ↦ hi).trans ?_
          dsimp only; rw [hi, (sub W).runAgainst_eq_bind,
            ← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W, PMF.bind_map]
          exact pmf_bind_congr _ fun _ _ ↦ (PMF.pure_bind _ _).symm
        · have hi := fun {α : Type} {a b : α} ↦
            @ite_eq_right_iff α _ _ a b |>.mpr fun hp : |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ _ ↦
              absurd hp hpw
          refine (pmf_bind_congr _ fun _ _ ↦ hi).trans ?_; dsimp only; rw [hi]
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [base.acceptProbAgainst_eq_outerMeasure, hrun]
    let bad : Set (Fin (2 ^ (2 * s))) :=
      {sd | g / 2 ≤ |relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z|}
    have hbad : (ν.toOuterMeasure bad).toReal ≤ δ / 4 :=
      (hcheb z (by positivity)).trans (by
        have h1 : 1 / (4 * (m : ℝ) * (g / 2) ^ 2) = (4 / (m : ℝ) / g ^ 2) / 4 := by
          have : (m : ℝ) ≠ 0 := by positivity
          field_simp; ring
        linarith)
    refine (pmf_bind_prob_le_split ν _ badᶜ {true} (b := δ) hδ0.le fun sd _ hsd ↦ ?_).trans
      (by rw [compl_compl]; linarith)
    simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hsd
    refine pmf_bind_prob_le C.init _ {true} hδ0.le fun _ _ ↦
      pmf_bind_prob_le _ _ {true} hδ0.le fun resP _ ↦ ?_
    cases decodeFin (m + 1) resP.1 with
    | none => simp [hδ0.le]
    | some W =>
      dsimp only
      split_ifs with hpass
      · rw [← pmf_bool_true_eq_outerMeasure]
        have hdist : g / 4 < hwDist (fun i ↦ z (evalIdx sd i)) ((W.1 : ℝ) / (m : ℝ)) := by
          rw [lt_hwDist_iff] at hfar ⊢
          have htri : |relHammingWeight z - σ| ≤
              |relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z| +
                |relHammingWeight (fun i ↦ z (evalIdx sd i)) - (W.1 : ℝ) / (m : ℝ)| +
                |(W.1 : ℝ) / (m : ℝ) - σ| := by
            set a1 := relHammingWeight (fun i ↦ z (evalIdx sd i)) - relHammingWeight z
            set a2 := relHammingWeight (fun i ↦ z (evalIdx sd i)) - (W.1 : ℝ) / (m : ℝ)
            set a3 := (W.1 : ℝ) / (m : ℝ) - σ
            rw [show relHammingWeight z - σ = (-a1 + a2) + a3 by ring]
            linarith [abs_add_le (-a1 + a2) a3, abs_add_le (-a1) a2, abs_neg a1]
          have : ε_f - ε_c = g := rfl
          linarith
        have hq_ge : ⌈Real.log (1 / δ) / (g / 4)⌉₊ ≤ q := by
          rw [show Real.log (1 / δ) / (g / 4) = 4 * Real.log (1 / δ) / g by ring]
        exact exactHWLogIPP_sound_of_dist_ge hm (Nat.lt_succ_iff.mp W.2) (by positivity) hδ0
          hq_ge hdist.le _
      · simp [hδ0.le]
  have htr := grayBox_transfer_spec R X hεc hε hεf base q m
    (2 * s + Nat.clog 2 (m + 1) + rSub * (q + q * Nat.clog 2 (m + 1)))
    hbase_comp hbase_snd
    (fun z st hst ↦ by
      change st ∈ (ν.bind _).support at hst
      obtain ⟨sd, _, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
      obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
      have hrj : ∀ idx, 0 < idx →
          base.vQueryFrom (fun _ ↦ true) z idx (sd, SVPhase.reject, svAll) q := by
        intro idx hp
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx with
        | _ _ ih =>
          refine (base.vQueryFrom_iff _ z idx _ q).mpr ?_
          by_cases hlt : idx < base.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]; dsimp only [base]; simp only [hne0, ↓reduceDIte]
            exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (by omega) rfl
          · simp only [hlt, ↓reduceDIte]; trivial
      have hact : ∀ (W : Fin (m + 1)) j sv q₁ q₂,
          (sub W).vQueryFrom (fun _ ↦ true) (fun i ↦ z (evalIdx sd i)) j sv q₁ → q₁ ≤ q₂ →
          base.vQueryFrom (fun _ ↦ true) z (1 + j) (sd, SVPhase.active W sv, svAll) q₂ := by
        intro W j; induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv q₁ q₂ hq hqq; rw [(sub W).vQueryFrom_iff] at hq
          refine (base.vQueryFrom_iff _ z (1 + j) _ q₂).mpr ?_
          by_cases hlt : j < rSub
          · have hltP : 1 + j < base.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hsub_r W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hsub_r W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            simp only [hltS, ↓reduceDIte] at hq; simp only [hltP, ↓reduceDIte]
            dsimp only [base]; simp only [hne0, ↓reduceDIte, hfin]
            exact OracleProg.queryBudget_andThen
              ((OracleProg.queryBudget_mapOracleU _ _ z (fun _ ↦ true) hq).mono hqq
                fun _ r₁ r₂ hr hrr mp ↦ by
                  dsimp only; simp only [hfin, show 1 + j + 1 = 1 + (j + 1) by omega]
                  exact ih _ (by omega) (j + 1) rfl _ r₁ r₂ (hr mp) hrr)
          · have hgeP : ¬ (1 + j < base.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_r W]; exact hlt
            simp only [hgeS, ↓reduceDIte] at hq; simp only [hgeP, ↓reduceDIte]
            exact (OracleProg.queryBudget_mapOracleU _ _ z (fun _ ↦ true) hq).mono hqq
              fun _ _ _ _ _ ↦ trivial
      refine (base.vQueryFrom_iff _ z 0 _ q).mpr ?_
      have h0lt : 0 < base.rounds := by change 0 < 1 + rSub; omega
      simp only [h0lt, ↓reduceDIte]; dsimp only [base]; simp only [↓reduceDIte]
      intro mp; cases decodeFin (m + 1) mp with
      | none => exact hrj 1 Nat.one_pos
      | some W =>
        dsimp only; split_ifs
        · exact hact W 0 (svAll W) q q
            ((hsub_spec W).2.1 _ _ ((depFinPMF_map_and_support _).2 svAll hsvAll W)) le_rfl
        · exact hrj 1 Nat.one_pos)
    (fun z st _ sp _ ↦ by
      have htail : ∀ idx s' p' r, 0 < idx →
          base.pQueryFilteredFrom (fun _ ↦ true) z z idx s' p' r := by
        intro idx s' p' r hpos
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s' p' with
        | _ _ ih =>
          refine (base.pQueryFilteredFrom_iff _ z z idx s' p' r).mpr ?_
          by_cases hlt : idx < base.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]
            refine OracleProg.forallOutcomes_true _ _ fun _ ↦ ?_
            dsimp only [base]; simp only [hne0, ↓reduceDIte]
            cases p'.1 with
            | none =>
              exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
            | some wy =>
              exact OracleProg.queryBudget_andThen
                (OracleProg.queryBudget_fromCacheU _ wy.2 z r
                  (OracleProg.forallOutcomes_true wy.2 _ fun _ ↦
                    ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl))
          · simp only [hlt, ↓reduceDIte]
      refine (base.pQueryFilteredFrom_iff _ z z 0 st sp (m + 0)).mpr ?_
      have h0lt : 0 < base.rounds := by change 0 < 1 + rSub; omega
      simp only [h0lt, ↓reduceDIte]; dsimp only [base]; simp only [↓reduceDIte,
        OracleProg.forallOutcomes_ret, decodeFin_encodeFin]
      exact OracleProg.queryBudget_andThen
        (OracleProg.queryBudget_queryVec _ z _ 0 fun r _ ↦ htail 1 _ _ r Nat.one_pos))
    (fun z st _ ↦ by
      have haux : ∀ idx s', base.vSampleFrom z idx s' 0 := by
        intro idx s'
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s' with
        | _ _ ih =>
          refine (base.vSampleFrom_iff z idx s' 0).mpr ?_
          by_cases hlt : idx < base.rounds
          · simp only [hlt, ↓reduceDIte]; dsimp only [base]; split_ifs
            · exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ rfl
            · cases s'.2.1 with
              | active W sv =>
                exact OracleProg.sampleBudget_andThen
                  (OracleProg.sampleBudget_mapOracleU _ _ z
                    (OracleProg.forallOutcomes_true _ _ fun _ mp ↦
                      ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ rfl))
              | _ => exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ rfl
          · simp only [hlt, ↓reduceDIte]; dsimp only [base]
            cases s'.2.1 with
            | active W sv =>
              exact OracleProg.sampleBudget_mapOracleU _ _ z
                (OracleProg.forallOutcomes_true _ _ fun _ ↦ trivial)
            | _ => trivial
      exact haux 0 st)
    (fun z st _ sp _ ↦ by
      have haux : ∀ idx s' p', base.pSampleFrom z z idx s' p' 0 := by
        intro idx s' p'
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s' p' with
        | _ _ ih =>
          refine (base.pSampleFrom_iff z z idx s' p' 0).mpr ?_
          by_cases hlt : idx < base.rounds
          · simp only [hlt, ↓reduceDIte]
            refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
            dsimp only [base]; split_ifs
            · cases decodeFin (2 ^ (2 * s)) resV.1 with
              | none => exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl
              | some sd =>
                exact OracleProg.sampleBudget_andThen (OracleProg.sampleBudget_queryVec z _ 0
                  (ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl))
            · cases p'.1 with
              | none => exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl
              | some wy =>
                exact OracleProg.sampleBudget_andThen
                  (OracleProg.sampleBudget_fromCacheU wy.2 z
                    (OracleProg.forallOutcomes_true wy.2 _ fun _ ↦
                      ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl))
          · simp only [hlt, ↓reduceDIte]
      exact haux 0 st sp)
    (fun z st hst sp hsp ↦ by
      change st ∈ (ν.bind _).support at hst
      change sp ∈ ((depFinPMF _).map _).support at hsp
      obtain ⟨sd, _, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
      obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
      obtain ⟨spAll, hspAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsp
      have hact : ∀ (W : Fin (m + 1)) j sv spMap b,
          let y : Fin m → Bool := fun i ↦ z (evalIdx sd i)
          (sub W).commFrom y y j sv (spMap W) b →
          base.commFrom z z (1 + j) (sd, SVPhase.active W sv, svAll) (some (W, y), spMap) b := by
        intro W j
        induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv spMap b y hc; rw [(sub W).commFrom_iff] at hc
          refine (base.commFrom_iff z z (1 + j) _ _ b).mpr ?_
          by_cases hlt : j < rSub
          · have hltP : 1 + j < base.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hsub_r W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hsub_r W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            simp only [hltS, ↓reduceDIte] at hc
            simp only [hltP, ↓reduceDIte]; dsimp only [base]; simp only [hne0, ↓reduceDIte, hfin]
            refine OracleProg.forallOutcomes_andThen
              (OracleProg.forallOutcomes_mapOracleU _ _ z
                (OracleProg.forallOutcomes_mono hc fun resV hres ↦ ?_))
            refine OracleProg.forallOutcomes_andThen
              (OracleProg.forallOutcomes_fromCacheU y z
                (OracleProg.forallOutcomes_mono hres fun resP hr' ↦ ⟨hr'.1, ?_⟩))
            have h1 := ih _ (by omega) (j + 1) rfl ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1)
              (Function.update spMap W resP.2) _ (by rw [Function.update_self]; exact hr'.2)
            dsimp only; simp only [hfin, show 1 + j + 1 = 1 + (j + 1) by omega]; exact h1
          · have hgeP : ¬ (1 + j < base.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            simp only [hgeP, ↓reduceDIte]
      have hrej_c : ∀ idx b, 0 < idx →
          base.commFrom z z idx (sd, SVPhase.reject, svAll) (none, spAll) b := by
        intro idx b hpos
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx b with
        | _ _ ih =>
          refine (base.commFrom_iff z z idx _ _ b).mpr ?_
          by_cases hlt : idx < base.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]; dsimp only [base]
            simp only [hne0, ↓reduceDIte, OracleProg.forallOutcomes_ret, List.length_nil, add_zero]
            exact ⟨Nat.zero_le b,
              ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (b - 0) (by omega) rfl⟩
          · simp only [hlt, ↓reduceDIte]
      refine (base.commFrom_iff z z 0 _ _ _).mpr ?_
      have h0lt : 0 < base.rounds := by change 0 < 1 + rSub; omega
      simp only [h0lt, ↓reduceDIte]; dsimp only [base]
      simp only [↓reduceDIte, OracleProg.forallOutcomes_ret, decodeFin_encodeFin]
      refine OracleProg.forallOutcomes_andThen (OracleProg.forallOutcomes_queryVec z _ ⟨?_, ?_⟩)
      · simp only [length_encodeFin, hclog_seed]; omega
      · simp only [length_encodeFin, hclog_seed, decodeFin_encodeFin]
        set cSub := rSub * (q + q * Nat.clog 2 (m + 1))
        simp only [show 2 * s + Nat.clog 2 (m + 1) + cSub - (2 * s + Nat.clog 2 (m + 1)) = cSub
          by omega]
        split_ifs
        · exact hact _ 0 _ spAll cSub
            ((hsub_spec _).2.2.2.2.2.1 _ _ ((depFinPMF_map_and_support _).2 svAll hsvAll _)
              _ ((depFinPMF_map_and_support _).2 spAll hspAll _))
        · exact hrej_c 1 cSub Nat.one_pos)
  exact ⟨_, htr.1, fun hδ6 ↦ ⟨hεc, hε, hεf, fun i hi ↦ by linarith [htr.1.2.2.2.1 i hi],
      fun i hi C ↦ by linarith [htr.1.2.2.2.2 i hi C]⟩,
    htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.1,
    htr.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2⟩

/-- **Theorem 4.10 (Part 3 — One-Round Gray-Box Transfer of Theorem 3.4)**
(`weighted_hamming_weight.tex:529-531`): for `σ = σ_nat / 2^R`, Theorem 3.4 transfers directly to a
single-round (`rounds = 1`) gray-box DWHW IPP with `Õ(1 / g^{4/3})` verifier calls to `G` and `f`,
`O(1 / g²)` honest-prover calls to `G` and `f`, and `O(R) + Õ(1 / g^{4/3})` communication. -/
theorem grayBox_oneRound_isDWHWIPP (R σ_nat : ℕ) (hσ : σ_nat ≤ 2 ^ R) (X : Type) {ε_c ε_f : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1) :
    let g := toleranceGap ε_c ε_f
    ∃ (qV qP c : ℕ) (P : OracleProtocol (GrayBoxQuery R X) (GrayBoxAns X)
        (GrayBoxQuery R X) (GrayBoxAns X) PUnit),
      IsGrayBoxDWHWIPP R X ((σ_nat : ℝ) / ((2 ^ R : ℕ) : ℝ)) ε_c ε_f P ∧
      P.rounds = 1 ∧
      (∀ G f, P.VerifierQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f) qV) ∧
      (∀ G f, P.VerifierQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f) qV) ∧
      (∀ G f, P.ProverQueriesFilteredAtMost Sum.isLeft (grayBoxOracle G f)
        (grayBoxOracle G f) qP) ∧
      (∀ G f, P.ProverQueriesFilteredAtMost Sum.isRight (grayBoxOracle G f)
        (grayBoxOracle G f) qP) ∧
      (∀ G f, P.CommBitsAtMost (grayBoxOracle G f) (grayBoxOracle G f) c) ∧
      (qV : ℝ) ≤ 2000000 * (1 / g) ^ ((4 : ℝ) / 3) * (Real.log (2 / g)) ^ 3 ∧
      qP ≤ ⌈96 / g ^ 2⌉₊ ∧
      (c : ℝ) ≤ 5 * (R : ℝ) + 250 * (1 / g) ^ ((4 : ℝ) / 3) * Real.log (2 / g) := by
  intro g; set m := ⌈96 / g ^ 2⌉₊
  obtain ⟨_, c, P₀, _, _, hipp, hr, hV, hsV, _, hP, hsP, hC, hqV_ub, hc_ub⟩ :=
    oneRoundHW_isHWIPP (n := 2 ^ R) (σ := σ_nat) (by positivity) hσ hεc hε hεf
  rw [Nat.clog_pow 2 R Nat.one_lt_two] at hc_ub
  have hdist_eq : ∀ z : Fin (2 ^ R) → Bool,
      stringPropDist z (hammingWeightSet (2 ^ R) σ_nat) =
        hwDist z ((σ_nat : ℝ) / ((2 ^ R : ℕ) : ℝ)) :=
    stringPropDist_hammingWeightSet (by positivity) hσ
  have htr := grayBox_transfer_spec R X hεc hε hεf P₀ _ m c
    (fun z hz ↦ by have h := hipp.2.2.2.1 z; dsimp only at h; exact h ((hdist_eq z).symm ▸ hz))
    (fun z hz ↦ by have h := hipp.2.2.2.2 z; dsimp only at h; exact h ((hdist_eq z).symm ▸ hz))
    hV hP hsV hsP hC
  exact ⟨_, m, c, _, htr.1, htr.2.1.trans hr, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1,
    htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2, hqV_ub, le_rfl, hc_ub⟩

/-! ### Section 4.1.3: Reusable Public Samples (Proposition 4.11) -/

/-- **Zero-Sample-Transmission Public-Audit Protocol** (`weighted_hamming_weight.tex:561-570`):
given a fixed publicly known tuple of random tapes `tapes : Fin m → Fin R → Bool` and sampler
`G : (Fin R → Bool) → X`, the prover sends only `W_a = ‖Y^{(a)}‖₁` (`⌈log₂(m + 1)⌉` bits, zero
sample transmission!), the verifier checks `|W_a / m - σ_a| ≤ ε_c + g / 2`, and the parties execute
`sub W_a` on `Y^{(a)}_i = f_a(G(tapes i))` (with prover caching `f_a` across distinct points). -/
noncomputable def publicAuditProtocol {R m : ℕ} {X : Type} [DecidableEq X]
    (G : (Fin R → Bool) → X) (tapes : Fin m → Fin R → Bool) (σ_a ε_c ε_f : ℝ) (rSub : ℕ)
    (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub) :
    OracleProtocol X Bool X Bool PUnit :=
  let g := toleranceGap ε_c ε_f
  let pts : Fin m → X := fun i ↦ G (tapes i)
  { rounds := 1 + rSub
    VState := SVPhase (fun W ↦ (sub W).VState) × (∀ W : Fin (m + 1), (sub W).VState)
    PState := Option (Fin (m + 1) × (Fin m → Bool)) × (∀ W : Fin (m + 1), (sub W).PState)
    vInit := (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (.init, svAll)
    pInit := (depFinPMF fun W ↦ (sub W).pInit).map fun spAll ↦ (none, spAll)
    vSend := fun r st ↦
      if h0 : r.1 = 0 then .ret ([], st)
      else match st.1 with
        | .active W sv =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; have := r.2; omega⟩
          (((sub W).vSend j sv).mapOracle pts (fun _ b ↦ b)).andThen fun res ↦
            .ret (res.1, (.active W res.2, st.2))
        | _ => .ret ([], st)
    vRecv := fun r st mp ↦
      if h0 : r.1 = 0 then
        match decodeFin (m + 1) mp with
        | none => (.reject, st.2)
        | some W =>
          if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then (.active W (st.2 W), st.2)
          else (.reject, st.2)
      else match st.1 with
        | .active W sv =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; have := r.2; omega⟩
          (.active W ((sub W).vRecv j sv mp), st.2)
        | ph => (ph, st.2)
    pRespond := fun r sp mv ↦
      if h0 : r.1 = 0 then
        (queryVecDedup pts).andThen fun y ↦
          let W : Fin (m + 1) :=
            ⟨absHammingWeight y,
              Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          let nextOpt :=
            if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then some (W, y) else none
          .ret (encodeFin W, (nextOpt, sp.2))
      else match sp.1 with
        | none => .ret ([], sp)
        | some (W, y) =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; have := r.2; omega⟩
          (((sub W).pRespond j (sp.2 W) mv).fromCache y).andThen fun res ↦
            .ret (res.1, (some (W, y), Function.update sp.2 W res.2))
    vDecide := fun st ↦
      match st.1 with
      | .active W sv => ((sub W).vDecide sv).mapOracle pts (fun _ b ↦ b)
      | _ => .ret false }

/-- **Proposition 4.11 (Reusable Public Audit Set)** (`\label{prop:reusable-audit-set}`,
`weighted_hamming_weight.tex:554-571`): for an `R`-bit gray-box sampler `G` for `D` on finite `X`,
`k ≥ 1` Boolean criteria `f : Fin k → X → Bool`, `δ_samp ∈ (0, 1)`, `0 ≤ ε_c < ε_f ≤ 1`
(`g = ε_f - ε_c`), and `m ≥ ⌈8 ln(2 k / δ_samp) / g²⌉₊`, i.i.d. uniform tapes `r ← U_R^m` achieve:
(1) simultaneous `g / 4` concentration across all `k` criteria w.p. `≥ 1 - δ_samp`; (2) conditional
zero-sample-transmission audit (`⌈log₂(m + 1)⌉ + cSub` bits, `≤ qV` verifier queries, `≤ min m |X|`
distinct honest-prover queries, completeness `≥ 1 - δ_ipp`, soundness `≤ δ_ipp`); and (3)
unconditional completeness `≥ 1 - (δ_samp + δ_ipp)` and soundness `≤ δ_samp + δ_ipp`. -/
theorem reusable_audit_set {R k m : ℕ} {X : Type} [Fintype X] [DecidableEq X] (hk : 0 < k)
    {D : PMF X} {G : (Fin R → Bool) → X} (hG : IsGrayBoxSampler R D G)
    (f : Fin k → X → Bool) {ε_c ε_f δ_samp δ_ipp : ℝ}
    (_hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (_hεf : ε_f ≤ 1)
    (hδs0 : 0 < δ_samp) (hδs1 : δ_samp < 1) (hδi0 : 0 ≤ δ_ipp)
    (hm_ge : ⌈8 * Real.log (2 * (k : ℝ) / δ_samp) / (toleranceGap ε_c ε_f) ^ 2⌉₊ ≤ m)
    (rSub qV cSub : ℕ) (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub) (hsub_qV : ∀ W y, (sub W).VerifierQueriesAtMost y qV)
    (hsub_comm : ∀ W y, (sub W).CommBitsAtMost y y cSub)
    (hsub_comp : ∀ W y, absHammingWeight y = W.1 →
      1 - δ_ipp ≤ (sub W).honestAcceptProb y y unitPMF)
    (hsub_sound : ∀ W y, toleranceGap ε_c ε_f / 4 < hwDist y ((W.1 : ℝ) / (m : ℝ)) →
      ∀ C, (sub W).acceptProbAgainst y unitPMF C ≤ δ_ipp) :
    let g := toleranceGap ε_c ε_f
    let tapeLaw := iidSamples (Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)) m
    let good : Set (Fin m → Fin R → Bool) :=
      {r | ∀ a, |relHammingWeight (fun i ↦ f a (G (r i))) - weightedHammingWeight D (f a)| ≤ g / 4}
    1 - δ_samp ≤ (tapeLaw.toOuterMeasure good).toReal ∧
      (∀ (a : Fin k) (σ_a : ℝ) (r : Fin m → Fin R → Bool),
        let P := publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds
        P.rounds = 1 + rSub ∧ P.VerifierQueriesAtMost (f a) qV ∧
          P.ProverDistinctQueriesAtMost (f a) (f a) (min m (Fintype.card X)) ∧
          P.CommBitsAtMost (f a) (f a) (Nat.clog 2 (m + 1) + cSub) ∧
          (r ∈ good → dwHWDist D (f a) σ_a ≤ ε_c →
            1 - δ_ipp ≤ P.honestAcceptProb (f a) (f a) unitPMF) ∧
          (r ∈ good → ε_f < dwHWDist D (f a) σ_a →
            ∀ C, P.acceptProbAgainst (f a) unitPMF C ≤ δ_ipp)) ∧
      (∀ (a : Fin k) (σ_a : ℝ),
        (dwHWDist D (f a) σ_a ≤ ε_c →
          1 - (δ_samp + δ_ipp) ≤
            ((tapeLaw.bind fun r ↦
              let P := publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds
              P.runAgainst (f a) unitPMF (P.honestStrategy (f a) unitPMF)) true).toReal) ∧
        (ε_f < dwHWDist D (f a) σ_a →
          ∀ C : (r : Fin m → Fin R → Bool) →
            CheatingProver (publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds).rounds,
            ((tapeLaw.bind fun r ↦
              (publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds).runAgainst
                (f a) unitPMF (C r)) true).toReal ≤ δ_samp + δ_ipp)) := by
  intro g tapeLaw good
  have hg : 0 < g := toleranceGap_pos hε
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (2 * (k : ℝ) / δ_samp) :=
    Real.log_pos (by rw [one_lt_div hδs0]; linarith)
  have hm : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hm_ge
  let unifR := Cslib.Probability.PMF.uniformOfFintype (Fin R → Bool)
  -- Step 1: Per-criterion Hoeffding + finite union bound over `a : Fin k`.
  have hper_a : ∀ a : Fin k,
      (tapeLaw.toOuterMeasure {r |
        g / 4 < |relHammingWeight (fun i ↦ f a (G (r i))) -
          weightedHammingWeight D (f a)|}).toReal ≤ δ_samp / (k : ℝ) := by
    intro a
    let ind : (Fin R → Bool) → ℝ := fun t ↦ if f a (G t) = true then 1 else 0
    have hind : ∀ t, ind t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have hmean : ∑ t : Fin R → Bool, (unifR t).toReal * ind t = weightedHammingWeight D (f a) := by
      have h1 : weightedHammingWeight D (f a) = ((unifR.map (f a ∘ G)) true).toReal := by
        rw [← hG, weightedHammingWeight_map, weightedHammingWeight_eq_pushforward]; rfl
      rw [h1, pmf_bool_true_eq_outerMeasure, PMF.toOuterMeasure_map_apply, pmf_prob_eq_sum]
      exact sum_congr rfl fun t _ ↦ by
        dsimp only [ind, Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
        by_cases ht : f a (G t) = true <;> simp [ht]
    have hemp : ∀ r : Fin m → Fin R → Bool,
        (∑ i : Fin m, ind (r i)) / (m : ℝ) = relHammingWeight (fun i ↦ f a (G (r i))) :=
      fun r ↦ relHammingWeight_eq_ind_avg _ (fun i ↦ ind (r i)) fun _ ↦ rfl
    simp_rw [← hemp, ← hmean]
    refine (iidSamples_hoeffding_abs_gt unifR ind hind hm (by positivity)).trans ?_
    have hm_r : 8 * Real.log (2 * (k : ℝ) / δ_samp) / g ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge)
    have hexp : Real.log (2 * (k : ℝ) / δ_samp) ≤ 2 * (m : ℝ) * (g / 4) ^ 2 := by
      rw [show 2 * (m : ℝ) * (g / 4) ^ 2 = (m : ℝ) * g ^ 2 / 8 by ring]
      have := (div_le_iff₀ (sq_pos_of_pos hg)).mp hm_r; linarith
    calc 2 * Real.exp (-2 * (m : ℝ) * (g / 4) ^ 2)
        ≤ 2 * Real.exp (-Real.log (2 * (k : ℝ) / δ_samp)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 2 * (δ_samp / (2 * (k : ℝ))) := by
          rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
      _ = δ_samp / (k : ℝ) := by field_simp
  have hbad_le : (tapeLaw.toOuterMeasure goodᶜ).toReal ≤ δ_samp := by
    have hfin_union : ∀ (s : Finset (Fin k)),
        (tapeLaw.toOuterMeasure {r | ∃ a ∈ s, g / 4 <
          |relHammingWeight (fun i ↦ f a (G (r i))) - weightedHammingWeight D (f a)|}).toReal ≤
        (#s : ℝ) * (δ_samp / (k : ℝ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a₀ s ha₀ ih =>
        have hsub : {r : Fin m → Fin R → Bool | ∃ a ∈ insert a₀ s, g / 4 <
            |relHammingWeight (fun i ↦ f a (G (r i))) - weightedHammingWeight D (f a)|} ⊆
          {r : Fin m → Fin R → Bool | g / 4 < |relHammingWeight (fun i ↦ f a₀ (G (r i))) -
            weightedHammingWeight D (f a₀)|} ∪
          {r : Fin m → Fin R → Bool | ∃ a ∈ s, g / 4 <
            |relHammingWeight (fun i ↦ f a (G (r i))) - weightedHammingWeight D (f a)|} := by
          intro r ⟨a, ha, hgt⟩
          rcases mem_insert.mp ha with rfl | has
          · exact Or.inl hgt
          · exact Or.inr ⟨a, has, hgt⟩
        calc (tapeLaw.toOuterMeasure _).toReal
            ≤ _ := (pmf_prob_mono tapeLaw hsub).trans (pmf_prob_union_le tapeLaw _ _)
          _ ≤ δ_samp / (k : ℝ) + (#s : ℝ) * (δ_samp / (k : ℝ)) := add_le_add (hper_a a₀) ih
          _ = (#(insert a₀ s) : ℝ) * (δ_samp / (k : ℝ)) := by
              rw [card_insert_of_notMem ha₀, Nat.cast_add, Nat.cast_one]; ring
    have heq_c : goodᶜ = {r | ∃ a ∈ (univ : Finset (Fin k)), g / 4 <
        |relHammingWeight (fun i ↦ f a (G (r i))) - weightedHammingWeight D (f a)|} := by
      ext r; simp [good]
    rw [heq_c]
    exact (hfin_union univ).trans_eq (by
      rw [card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')])
  have hgood_ge : 1 - δ_samp ≤ (tapeLaw.toOuterMeasure good).toReal := by
    rw [show good = goodᶜᶜ from (compl_compl good).symm, pmf_prob_compl]; linarith
  -- Step 2: Conditional protocol guarantees for any fixed `r : Fin m → Fin R → Bool`.
  have hcond : ∀ (a : Fin k) (σ_a : ℝ) (r : Fin m → Fin R → Bool),
      let P := publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds
      P.rounds = 1 + rSub ∧
        P.VerifierQueriesAtMost (f a) qV ∧
        P.ProverDistinctQueriesAtMost (f a) (f a) (min m (Fintype.card X)) ∧
        P.CommBitsAtMost (f a) (f a) (Nat.clog 2 (m + 1) + cSub) ∧
        (r ∈ good → dwHWDist D (f a) σ_a ≤ ε_c →
          1 - δ_ipp ≤ P.honestAcceptProb (f a) (f a) unitPMF) ∧
        (r ∈ good → ε_f < dwHWDist D (f a) σ_a →
          ∀ C, P.acceptProbAgainst (f a) unitPMF C ≤ δ_ipp) := by
    intro a σ_a r P
    set pts : Fin m → X := fun i ↦ G (r i)
    set y : Fin m → Bool := fun i ↦ f a (pts i)
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hrej : ∀ C svAll idx sc, 0 < idx →
        P.runFrom (f a) unitPMF C idx (.reject, svAll) sc = PMF.pure false := by
      intro C svAll idx sc hpos
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx sc with
      | _ _ ih =>
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          refine (P.runFrom_lt (f a) unitPMF C hlt _ _).trans ?_
          dsimp only [P, publicAuditProtocol]
          simp only [hne0, ↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
          have hn : ∀ res : List Bool × C.State,
              P.runFrom (f a) unitPMF C (idx + 1) (.reject, svAll) res.2 = PMF.pure false :=
            fun res ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) res.2 (by omega) rfl
          refine (pmf_bind_congr _ fun res _ ↦ hn res).trans ?_
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        · exact P.runFrom_ge (f a) unitPMF C hlt _ _
    refine ⟨rfl, fun st hst ↦ ?_, fun st _ sp _ ↦ ?_, fun st hst sp hsp ↦ ?_,
      fun hrg hclose ↦ ?_, fun hrg hfar C ↦ ?_⟩
    · -- `VerifierQueriesAtMost qV`.
      change st ∈ ((depFinPMF _).map _).support at hst
      obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
      have hact : ∀ (W : Fin (m + 1)) j sv q q',
          (sub W).vQueryFrom (fun _ ↦ true) y j sv q → q ≤ q' →
          P.vQueryFrom (fun _ ↦ true) (f a) (1 + j) (.active W sv, svAll) q' := by
        intro W j; induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv q q' hq hqq; rw [(sub W).vQueryFrom_iff] at hq
          refine (P.vQueryFrom_iff (fun _ ↦ true) (f a) (1 + j) _ q').mpr ?_
          by_cases hlt : j < rSub
          · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            simp only [hltS, ↓reduceDIte] at hq
            simp only [hltP, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]
            simp only [hne0, ↓reduceDIte, hfin]
            exact OracleProg.queryBudget_andThen
              ((OracleProg.queryBudget_mapOracle pts (fun _ b ↦ b) (f a) (fun _ ↦ true)
                hq).mono hqq fun _ r₁ r₂ hr' hrr mp ↦ by
                  dsimp only; simp only [hfin, show 1 + j + 1 = 1 + (j + 1) by omega]
                  exact ih _ (by omega) (j + 1) rfl _ r₁ r₂ (hr' mp) hrr)
          · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
            simp only [hgeS, ↓reduceDIte] at hq; simp only [hgeP, ↓reduceDIte]
            exact (OracleProg.queryBudget_mapOracle pts (fun _ b ↦ b) (f a) (fun _ ↦ true) hq).mono
              hqq fun _ _ _ _ _ ↦ trivial
      have hrj : ∀ idx, 0 < idx → P.vQueryFrom (fun _ ↦ true) (f a) idx (.reject, svAll) qV := by
        intro idx hp; induction hrem : (1 + rSub) - idx using Nat.strong_induction_on
          generalizing idx with
        | _ _ ih =>
          refine (P.vQueryFrom_iff _ (f a) idx _ qV).mpr ?_
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]
            simp only [hne0, ↓reduceDIte]
            exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (by omega) rfl
          · simp only [hlt, ↓reduceDIte]; trivial
      refine (P.vQueryFrom_iff _ (f a) 0 _ qV).mpr ?_
      simp only [h0lt, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]; simp only [↓reduceDIte]
      intro mp; cases decodeFin (m + 1) mp with
      | none => exact hrj 1 Nat.one_pos
      | some W =>
        dsimp only; split_ifs
        · exact hact W 0 _ qV qV
            (hsub_qV W y _ ((depFinPMF_map_and_support _).2 svAll hsvAll W)) le_rfl
        · exact hrj 1 Nat.one_pos
    · -- `ProverDistinctQueriesAtMost (min m |X|)`.
      have htl : ∀ idx s' p' seen, 0 < idx → #seen ≤ min m (Fintype.card X) →
          P.pDistinctFrom (f a) (f a) (min m (Fintype.card X)) idx s' p' seen := by
        intro idx s' p' seen hp hc
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s' p' with
        | _ _ ih =>
          refine (P.pDistinctFrom_iff _ _ _ idx s' p' seen).mpr ?_
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]
            refine OracleProg.forallOutcomes_true _ _ fun _ ↦ ?_
            dsimp only [P, publicAuditProtocol]; simp only [hne0, ↓reduceDIte]
            cases p'.1 with
            | none =>
              exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
            | some wy =>
              exact OracleProg.distinctQueryPost_andThen
                (OracleProg.distinctQueryPost_fromCache wy.2 (f a) seen
                  (OracleProg.forallOutcomes_true wy.2 _ fun _ ↦
                    ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl))
          · simp only [hlt, ↓reduceDIte]; exact hc
      refine (P.pDistinctFrom_iff _ _ _ 0 st sp ∅).mpr ?_
      simp only [h0lt, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]
      simp only [↓reduceDIte, OracleProg.forallOutcomes_ret]
      refine OracleProg.distinctQueryPost_andThen
        ((queryVecDedup_spec (f a) unitPMF pts).2.1 ∅ _ ?_)
      rw [empty_union]; exact htl 1 _ _ _ Nat.one_pos (card_image_le_min pts)
    · -- `CommBitsAtMost (Nat.clog 2 (m + 1) + cSub)` — zero sample transmission!
      change st ∈ ((depFinPMF _).map _).support at hst
      change sp ∈ ((depFinPMF _).map _).support at hsp
      obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
      obtain ⟨spAll, hspAll, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsp
      have hact : ∀ (W : Fin (m + 1)) j sv spMap b,
          (sub W).commFrom y y j sv (spMap W) b →
          P.commFrom (f a) (f a) (1 + j) (.active W sv, svAll) (some (W, y), spMap) b := by
        intro W j; induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv spMap b hc; rw [(sub W).commFrom_iff] at hc
          refine (P.commFrom_iff (f a) (f a) (1 + j) _ _ b).mpr ?_
          by_cases hlt : j < rSub
          · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            simp only [hltS, ↓reduceDIte] at hc; simp only [hltP, ↓reduceDIte]
            dsimp only [P, publicAuditProtocol]; simp only [hne0, ↓reduceDIte, hfin]
            exact OracleProg.forallOutcomes_andThen
              (OracleProg.forallOutcomes_mapOracle pts (fun _ b ↦ b) (f a)
                (OracleProg.forallOutcomes_mono hc fun _ hr ↦
                  OracleProg.forallOutcomes_andThen
                    (OracleProg.forallOutcomes_fromCache y (f a)
                      (OracleProg.forallOutcomes_mono hr fun resP hr' ↦ ⟨hr'.1, by
                        have h1 := ih _ (by omega) (j + 1) rfl
                          ((sub W).vRecv ⟨j, hltS⟩ _ resP.1) (Function.update spMap W resP.2) _
                          (by rw [Function.update_self]; exact hr'.2)
                        dsimp only; simp only [hfin, show 1 + j + 1 = 1 + (j + 1) by omega]
                        exact h1⟩))))
          · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            simp only [hgeP, ↓reduceDIte]
      have hrj : ∀ idx b, 0 < idx →
        P.commFrom (f a) (f a) idx (.reject, svAll) (none, spAll) b := by
        intro idx b hp; induction hrem : (1 + rSub) - idx using Nat.strong_induction_on
          generalizing idx b with
        | _ _ ih =>
          refine (P.commFrom_iff _ _ idx _ _ b).mpr ?_
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]
            simp only [hne0, ↓reduceDIte, OracleProg.forallOutcomes_ret, List.length_nil, add_zero]
            exact ⟨Nat.zero_le b,
              ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (b - 0) (by omega) rfl⟩
          · simp only [hlt, ↓reduceDIte]
      refine (P.commFrom_iff _ _ 0 _ _ _).mpr ?_
      simp only [h0lt, ↓reduceDIte]; dsimp only [P, publicAuditProtocol]
      simp only [↓reduceDIte, OracleProg.forallOutcomes_ret]
      refine OracleProg.forallOutcomes_andThen
        ((queryVecDedup_spec (f a) unitPMF (fun i ↦ G (r i))).2.2.2 _ (And.intro
          (by simp only [List.length_nil, zero_add, length_encodeFin]; omega) ?_))
      simp only [List.length_nil, zero_add, length_encodeFin, decodeFin_encodeFin,
        show Nat.clog 2 (m + 1) + cSub - Nat.clog 2 (m + 1) = cSub by omega]
      split_ifs
      · exact hact _ 0 _ spAll cSub
          (hsub_comm _ y _ ((depFinPMF_map_and_support _).2 svAll hsvAll _)
            _ ((depFinPMF_map_and_support _).2 spAll hspAll _))
      · exact hrj 1 cSub Nat.one_pos
    · -- Conditional completeness `≥ 1 - δ_ipp` on `r ∈ good`.
      have hpass : |relHammingWeight y - σ_a| ≤ ε_c + g / 2 := by
        have h1 := hrg a
        have h2 : |weightedHammingWeight D (f a) - σ_a| ≤ ε_c := hclose
        have : relHammingWeight y - σ_a =
            (relHammingWeight y - weightedHammingWeight D (f a)) +
              (weightedHammingWeight D (f a) - σ_a) := by ring
        linarith [this ▸ abs_add_le (relHammingWeight y - weightedHammingWeight D (f a))
          (weightedHammingWeight D (f a) - σ_a)]
      let W : Fin (m + 1) :=
        ⟨absHammingWeight y, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      have htl' : ∀ svAll j sv spMap, j ≤ rSub →
          P.runFrom (f a) unitPMF (P.honestStrategy (f a) unitPMF) (1 + j)
              (.active W sv, svAll) (some (W, y), spMap) =
            (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) j sv (spMap W) := by
        intro svAll j; induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv spMap _
          by_cases hlt : j < rSub
          · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            refine (P.runFrom_honest_lt (f a) (f a) unitPMF hltP _ _).trans
              (Eq.trans ?_ ((sub W).runFrom_honest_lt y y unitPMF hltS _ _).symm)
            dsimp only [P, publicAuditProtocol]
            simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracle,
              OracleProg.eval_fromCache, PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
            refine pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
            have h1 := ih _ (by omega) (j + 1) rfl ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1)
              (Function.update spMap W resP.2) (by omega)
            rw [Function.update_self] at h1
            rw [show 1 + j + 1 = 1 + (j + 1) by omega]; exact h1
          · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
            exact (P.runFrom_ge (f a) unitPMF _ hgeP _ _).trans
              ((OracleProg.eval_mapOracle pts (fun _ b ↦ b) (f a) unitPMF _).trans
                ((sub W).runFrom_ge y unitPMF _ hgeS _ _).symm)
      have heq_run : P.runAgainst (f a) unitPMF (P.honestStrategy (f a) unitPMF) =
          (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF) := by
        have hb : ∀ svAll spAll,
            P.runFrom (f a) unitPMF (P.honestStrategy (f a) unitPMF) 0 (.init, svAll)
                (none, spAll) =
              (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 (svAll W) (spAll W) :=
          fun svAll spAll ↦ by
            refine (P.runFrom_honest_lt (f a) (f a) unitPMF h0lt _ _).trans ?_
            dsimp only [P, publicAuditProtocol]
            simp only [↓reduceDIte, OracleProg.eval_ret, OracleProg.eval_andThen,
              (queryVecDedup_spec (f a) unitPMF (fun i ↦ G (r i))).1,
              PMF.pure_bind, decodeFin_encodeFin]
            rw [relHammingWeight_of_absHammingWeight rfl] at hpass
            have hpass' : |((absHammingWeight y : ℝ) / (m : ℝ)) - σ_a| ≤
                ε_c + toleranceGap ε_c ε_f / 2 := hpass
            simp only [show (fun i ↦ f a (G (r i))) = y from rfl, hpass', ↓reduceIte]
            exact htl' svAll 0 (svAll W) spAll (Nat.zero_le rSub)
        rw [P.runAgainst_honestStrategy_eq_bind, (sub W).runAgainst_honestStrategy_eq_bind]
        dsimp only [P, publicAuditProtocol]
        refine (PMF.bind_map _ _ _).trans ((pmf_bind_congr _ fun svAll _ ↦
          (PMF.bind_map _ _ _).trans (pmf_bind_congr _ fun spAll _ ↦ hb svAll spAll)).trans ?_)
        rw [← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W,
          ← (depFinPMF_map_and_support (fun W' ↦ (sub W').pInit)).1 W, PMF.bind_map]
        refine pmf_bind_congr _ fun _ _ ↦ ?_
        dsimp only [Function.comp_def]; exact (PMF.bind_map _ _ _).symm
      rw [P.honestAcceptProb_eq_true_toReal, heq_run, ← (sub W).honestAcceptProb_eq_true_toReal]
      exact hsub_comp W y rfl
    · -- Conditional soundness `≤ δ_ipp` on `r ∈ good`.
      have htl : ∀ (W : Fin (m + 1)) (init₀ : PMF C.State) svAll j sv sc, j ≤ rSub →
          let Csub : CheatingProver (sub W).rounds :=
            { State := C.State, init := init₀,
              respond := fun k sc' mv ↦ C.respond
                ⟨1 + k.1, show 1 + k.1 < P.rounds from Nat.add_lt_add_left (hrounds W ▸ k.2) 1⟩
                sc' mv }
          P.runFrom (f a) unitPMF C (1 + j) (.active W sv, svAll) sc =
            (sub W).runFrom y unitPMF Csub j sv sc := by
        intro W init₀ svAll j; induction hrem : rSub - j using Nat.strong_induction_on
          generalizing j with
        | _ _ ih =>
          intro sv sc _ Csub
          by_cases hlt : j < rSub
          · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
            have hne0 : 1 + j ≠ 0 := by omega
            have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) =
              ⟨j, hltS⟩ := by ext; dsimp; omega
            refine (P.runFrom_lt (f a) unitPMF C hltP _ _).trans
              (Eq.trans ?_ ((sub W).runFrom_lt y unitPMF Csub hltS _ _).symm)
            dsimp only [P, publicAuditProtocol, Csub]
            simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracle,
              PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
            exact pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ by
              change P.runFrom (f a) unitPMF C (1 + j + 1)
                (.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1), svAll) resP.2 = _
              rw [show 1 + j + 1 = 1 + (j + 1) by omega]
              exact ih _ (by omega) (j + 1) rfl _ _ (by omega)
          · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
            exact (P.runFrom_ge (f a) unitPMF C hgeP _ _).trans
              ((OracleProg.eval_mapOracle pts (fun _ b ↦ b) (f a) unitPMF _).trans
                ((sub W).runFrom_ge y unitPMF Csub hgeS _ _).symm)
      have heq_run : P.runAgainst (f a) unitPMF C =
          C.init.bind fun sc₀ ↦ (C.respond ⟨0, h0lt⟩ sc₀ []).bind fun resP ↦
            match decodeFin (m + 1) resP.1 with
            | none => PMF.pure false
            | some W =>
              if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then
                let Csub : CheatingProver (sub W).rounds :=
                  { State := C.State, init := PMF.pure resP.2,
                    respond := fun k sc' mv ↦ C.respond ⟨1 + k.1,
                      show 1 + k.1 < P.rounds from Nat.add_lt_add_left (hrounds W ▸ k.2) 1⟩ sc' mv }
                (sub W).runAgainst y unitPMF Csub
              else PMF.pure false := by
        rw [P.runAgainst_eq_bind]; dsimp only [P, publicAuditProtocol]
        refine ((PMF.bind_map _ _ _).trans (PMF.bind_comm _ _ _)).trans ?_
        refine pmf_bind_congr _ fun sc₀ _ ↦ ?_
        have hs0 : ∀ svAll, P.runFrom (f a) unitPMF C 0 (.init, svAll) sc₀ =
            (C.respond ⟨0, h0lt⟩ sc₀ []).bind fun resP ↦
              match decodeFin (m + 1) resP.1 with
              | none => PMF.pure false
              | some W =>
                if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then
                  let Csub : CheatingProver (sub W).rounds :=
                    { State := C.State, init := PMF.pure resP.2,
                      respond := fun k sc' mv ↦ C.respond ⟨1 + k.1,
                        show 1 + k.1 < P.rounds from Nat.add_lt_add_left (hrounds W ▸ k.2) 1⟩
                        sc' mv }
                  (sub W).runFrom y unitPMF Csub 0 (svAll W) resP.2
                else PMF.pure false := fun svAll ↦ by
          refine (P.runFrom_lt (f a) unitPMF C h0lt _ _).trans ?_
          dsimp only [P, publicAuditProtocol]; simp only [↓reduceDIte, OracleProg.eval_ret,
            PMF.pure_bind]
          refine pmf_bind_congr _ fun resP _ ↦ ?_
          cases decodeFin (m + 1) resP.1 with
          | none => exact hrej C svAll 1 resP.2 Nat.one_pos
          | some W =>
            change P.runFrom (f a) unitPMF C 1
                (if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then (.active W (svAll W), svAll)
                 else (.reject, svAll)) resP.2 =
              if |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2 then _ else _
            by_cases hpw : |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2
            · erw [ite_eq_left_of_eq_true _ _ (eq_true hpw),
                ite_eq_left_of_eq_true _ _ (eq_true hpw)]
              exact htl W (PMF.pure resP.2) svAll 0 (svAll W) resP.2 (Nat.zero_le rSub)
            · erw [ite_eq_right_of_eq_false _ _ (eq_false hpw),
                ite_eq_right_of_eq_false _ _ (eq_false hpw)]
              exact hrej C svAll 1 resP.2 Nat.one_pos
        refine (pmf_bind_congr _ fun svAll _ ↦ hs0 svAll).trans ((PMF.bind_comm _ _ _).trans ?_)
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        cases decodeFin (m + 1) resP.1 with
        | none =>
          change ((depFinPMF fun W' ↦ (sub W').vInit).bind fun _ ↦ PMF.pure false) = PMF.pure false
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | some W =>
          by_cases hpw : |((W.1 : ℝ) / (m : ℝ)) - σ_a| ≤ ε_c + g / 2
          · refine (pmf_bind_congr _ fun _ _ ↦
              ite_eq_left_iff.mpr fun hn ↦ absurd hpw hn).trans ?_
            dsimp only; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpw hn, (sub W).runAgainst_eq_bind,
              ← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W, PMF.bind_map]
            exact pmf_bind_congr _ fun _ _ ↦ (PMF.pure_bind _ _).symm
          · refine (pmf_bind_congr _ fun _ _ ↦
              ite_eq_right_iff.mpr fun hp ↦ absurd hp hpw).trans ?_
            dsimp only; rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hpw]
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [P.acceptProbAgainst_eq_outerMeasure, heq_run]
      refine pmf_bind_prob_le C.init _ {true} hδi0 fun _ _ ↦
        pmf_bind_prob_le _ _ {true} hδi0 fun resP _ ↦ ?_
      cases decodeFin (m + 1) resP.1 with
      | none => simp [hδi0]
      | some W =>
        dsimp only
        split_ifs with hpass
        · rw [← pmf_bool_true_eq_outerMeasure]
          have hdist : g / 4 < hwDist y ((W.1 : ℝ) / (m : ℝ)) := by
            have h1 := hrg a
            have h2 : ε_f < |weightedHammingWeight D (f a) - σ_a| := hfar
            rw [lt_hwDist_iff]
            have htri : |weightedHammingWeight D (f a) - σ_a| ≤
                |relHammingWeight y - weightedHammingWeight D (f a)| +
                  |relHammingWeight y - (W.1 : ℝ) / (m : ℝ)| +
                  |(W.1 : ℝ) / (m : ℝ) - σ_a| := by
              set a1 := relHammingWeight y - weightedHammingWeight D (f a)
              set a2 := relHammingWeight y - (W.1 : ℝ) / (m : ℝ)
              set a3 := (W.1 : ℝ) / (m : ℝ) - σ_a
              rw [show weightedHammingWeight D (f a) - σ_a = (-a1 + a2) + a3 by ring]
              linarith [abs_add_le (-a1 + a2) a3, abs_add_le (-a1) a2, abs_neg a1]
            have : ε_f - ε_c = g := rfl
            linarith
          exact hsub_sound W y hdist _
        · simp [hδi0]
  -- Step 3: Unconditional error bound `≤ δ_samp + δ_ipp`.
  refine ⟨hgood_ge, hcond, fun a σ_a ↦ ⟨fun hclose ↦ ?_, fun hfar C ↦ ?_⟩⟩
  · rw [pmf_bool_true_eq_outerMeasure]
    let F : (Fin m → Fin R → Bool) → PMF Bool := fun r ↦
      let P := publicAuditProtocol G r σ_a ε_c ε_f rSub sub hrounds
      P.runAgainst (f a) unitPMF (P.honestStrategy (f a) unitPMF)
    have hrl := pmf_bind_prob_le_split tapeLaw (fun r ↦ (F r).map Bool.not) good {true}
      (b := δ_ipp) hδi0 fun r _ hr ↦ by
        rw [PMF.toOuterMeasure_map_apply]
        have : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
        rw [this, pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
        have hcc := (hcond a σ_a r).2.2.2.2.1 hr hclose
        rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at hcc; dsimp only [F]; linarith
    have hnot : ((tapeLaw.bind fun r ↦ (F r).map Bool.not).toOuterMeasure {true}).toReal =
        1 - ((tapeLaw.bind F).toOuterMeasure {true}).toReal := by
      rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply]
      have : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [this, pmf_prob_compl]
    change 1 - (δ_samp + δ_ipp) ≤ ((tapeLaw.bind F).toOuterMeasure {true}).toReal; linarith
  · rw [pmf_bool_true_eq_outerMeasure]
    refine (pmf_bind_prob_le_split tapeLaw _ good {true} (b := δ_ipp) hδi0 fun r _ hr ↦ ?_).trans
      (by linarith)
    rw [← pmf_bool_true_eq_outerMeasure]; exact (hcond a σ_a r).2.2.2.2.2 hr hfar (C r)

end Papers.arxiv_2609_32007
