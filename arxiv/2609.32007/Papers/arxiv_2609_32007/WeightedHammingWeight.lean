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

public import Papers.arxiv_2609_32007.HammingWeightOptimality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional Weighted Hamming Weight — Common-Evaluator Setting (`arXiv:2609.32007`, §4.1)

This module formalizes Section 4.1 (`weighted_hamming_weight.tex`) of `arXiv:2609.32007` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Protocol `Π_WM^BB` & Theorem 4.4** (`piWMBB`, `piWMBB_spec`, `piWMBB_isBlackBoxDWHWIPP`,
`weighted_hamming_weight.tex:24-203`): black-box sampling & query
   upper bound with `m = ⌈8 ln(2 / δ) / g²⌉₊` verifier samples, `q = ⌈4 ln(1 / δ) / g⌉₊` verifier
   queries, `0` prover samples, `≤ min m |X|` distinct honest-prover queries, communication
   `m ℓ + O(ln(1 / δ) polylog(m) / g)` bits, and `1 + ⌈log₂ m⌉` rounds.
2. **Theorem 4.5** (`blackBox_sample_lower_bound`, `blackBox_sample_lower_bound_bool`,
`weighted_hamming_weight.tex:209-350`): exact
   `s ≥ α(1 - α)(1 - 4 δ)² / (2 g²)` black-box verifier sample lower bound regardless of rounds,
   communication, queries to `f`, and honest-prover sample access.
3. **Remark 4.6** (`blackBoxBoundaryTester`, `blackBox_boundary_tester_spec`,
`weighted_hamming_weight.tex:404-415`): boundary regime
   `σ = ε_c = 0` standalone tester with perfect completeness and `s = ⌈ln(1 / δ) / g⌉₊` samples.
4. **Remark 4.7** (`blackBox_sample_lower_bound_log_delta`,
`weighted_hamming_weight.tex:417-429`): exact
   Bretagnolle–Huber lower bound `s ≥ (α(1 - α) / (4 g²)) ln(1 / (8 δ))` for `δ ∈ (0, 1 / 8)`.
5. **Corollary 4.8** (`blackBox_sample_complexity_optimal`,
`weighted_hamming_weight.tex:431-434`): constant-factor
   optimality of the `Θ(1 / g²)` black-box verifier sample complexity across interior regimes.
6. **Lemma 4.9** (`tapeFinEquiv`, `grayBoxPullback`, `grayBox_pullback_weight`,
`weighted_hamming_weight.tex:453-484`): pullback to `{0, 1}^R`
   preserving exact relative weight `wt(z) = wt_D(f)` and distance `Δ_HW = Δ_dwHW`, plus 1-to-1
   query simulation.
7. **Protocol `Π_WM^GB` & Theorem 4.10** (`grayBoxTransfer`, `grayBox_transfer_spec`, `piWMGB`,
   `piWMGB_spec`, `grayBox_oneRound_isDWHWIPP`,
   `weighted_hamming_weight.tex:486-548`): general round/query/communication-preserving transfer of
   any Section 3 Hamming-weight IPP to gray-box DWHW, plus explicit `GF(2^s)`-seed logarithmic-round
   protocol with `O(R) + Õ(1 / g)` communication and 1-round transfer of Theorem 3.4.
8. **Proposition 4.11** (`publicAuditProtocol`, `reusable_audit_set`,
`weighted_hamming_weight.tex:554-571`): reusable public audit
   set simultaneously concentrating `k` Boolean criteria with zero sample transmission per audit.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Section 4.1.1: Black-Box Upper Bound (`Π_WM^BB`, Theorem 4.4) -/

/-- Verifier phase state in `piWMBB`. -/
private inductive BBPhase {X : Type} {m : ℕ} (VSub : Fin (m + 1) → Type) : Type
  | init : BBPhase VSub
  | sampled (samp : Fin m → X) : BBPhase VSub
  | active (samp : Fin m → X) (W : Fin (m + 1)) (sv : VSub W) : BBPhase VSub
  | reject : BBPhase VSub

/-- Lift a `PUnit`-sample oracle program across an oracle translation `(fQ, fA)` into any sample
type `X` (replacing dummy `.sample` steps with `PUnit.unit`). -/
def OracleProg.mapOracleU {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂) (fA : Q₁ → A₂ → A₁) :
    OracleProg Q₁ A₁ PUnit γ → OracleProg Q₂ A₂ X γ
  | .ret v => .ret v
  | .query q next => .query (fQ q) fun a₂ ↦ (next (fA q a₂)).mapOracleU fQ fA
  | .sample next => (next PUnit.unit).mapOracleU fQ fA

/-- Answer a `PUnit`-sample oracle program from a cached table `tbl` in any `(Q', A', X)`. -/
def OracleProg.fromCacheU {Q A Q' A' X γ : Type} (tbl : Q → A) :
    OracleProg Q A PUnit γ → OracleProg Q' A' X γ
  | .ret v => .ret v
  | .query q next => (next (tbl q)).fromCacheU tbl
  | .sample next => (next PUnit.unit).fromCacheU tbl

private lemma unitPMF_eq_pure : (unitPMF : PMF PUnit) = PMF.pure PUnit.unit := by
  ext ⟨⟩; rw [PMF.pure_apply_self]
  have h := unitPMF.tsum_coe; rwa [tsum_fintype (L := .unconditional _), Fintype.sum_unique] at h

/-- `mapOracleU` evaluates to the exact `unitPMF` semantics on the pulled-back oracle. -/
theorem OracleProg.eval_mapOracleU {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂) (fA : Q₁ → A₂ → A₁)
    (orc : Q₂ → A₂) (D : PMF X) :
    ∀ p : OracleProg Q₁ A₁ PUnit γ,
      (p.mapOracleU (X := X) fQ fA).eval orc D = p.eval (fun q ↦ fA q (orc (fQ q))) unitPMF
  | .ret _ => rfl
  | .query _ next => eval_mapOracleU fQ fA orc D (next _)
  | .sample next => by
    simp only [mapOracleU, eval_sample]
    rw [unitPMF_eq_pure, PMF.pure_bind]
    exact eval_mapOracleU fQ fA orc D (next PUnit.unit)

/-- `fromCacheU` evaluates to the exact `unitPMF` semantics on the cached table `tbl`. -/
theorem OracleProg.eval_fromCacheU {Q A Q' A' X γ : Type} (tbl : Q → A) (orc : Q' → A')
    (D : PMF X) :
    ∀ p : OracleProg Q A PUnit γ,
      (p.fromCacheU (Q' := Q') (A' := A') (X := X) tbl).eval orc D = p.eval tbl unitPMF
  | .ret _ => rfl
  | .query q next => eval_fromCacheU tbl orc D (next (tbl q))
  | .sample next => by
    simp only [fromCacheU, eval_sample]
    rw [unitPMF_eq_pure, PMF.pure_bind]
    exact eval_fromCacheU tbl orc D (next PUnit.unit)

/-- `mapOracleU` consumes `0` samples. -/
theorem OracleProg.sampleBudget_mapOracleU {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc : Q₂ → A₂) {p : OracleProg Q₁ A₁ PUnit γ} {post : γ → ℕ → Prop}
    (h : p.ForallOutcomes (fun q ↦ fA q (orc (fQ q))) (fun v ↦ post v 0)) :
    (p.mapOracleU (X := X) fQ fA).SampleBudget orc 0 post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `fromCacheU` consumes `0` samples. -/
theorem OracleProg.sampleBudget_fromCacheU {Q A Q' A' X γ : Type} (tbl : Q → A) (orc : Q' → A')
    {p : OracleProg Q A PUnit γ} {post : γ → ℕ → Prop}
    (h : p.ForallOutcomes tbl (fun v ↦ post v 0)) :
    (p.fromCacheU (Q' := Q') (A' := A') (X := X) tbl).SampleBudget orc 0 post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `mapOracleU` preserves filtered query budgets. -/
theorem OracleProg.queryBudget_mapOracleU {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc : Q₂ → A₂) (pred₂ : Q₂ → Bool)
    {p : OracleProg Q₁ A₁ PUnit γ} {q : ℕ} {post : γ → ℕ → Prop}
    (h : p.QueryBudget (fun q₁ ↦ pred₂ (fQ q₁)) (fun q₁ ↦ fA q₁ (orc (fQ q₁))) q post) :
    (p.mapOracleU (X := X) fQ fA).QueryBudget pred₂ orc q post := by
  induction p generalizing q with
  | ret _ => exact h
  | query q₁ _ ih =>
    rw [OracleProg.queryBudget_query] at h
    dsimp only [mapOracleU]; rw [OracleProg.queryBudget_query]
    by_cases hp : pred₂ (fQ q₁) = true
    · simp only [hp, ↓reduceIte] at h ⊢
      cases q with
      | zero => exact h
      | succ q => exact ih _ h
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `fromCacheU` consumes `0` oracle queries (leaving budget `q` unchanged). -/
theorem OracleProg.queryBudget_fromCacheU {Q A Q' A' X γ : Type} (pred : Q' → Bool)
    (tbl : Q → A) (orc : Q' → A') (q : ℕ) {p : OracleProg Q A PUnit γ} {post : γ → ℕ → Prop}
    (h : p.ForallOutcomes tbl (fun v ↦ post v q)) :
    (p.fromCacheU (Q' := Q') (A' := A') (X := X) tbl).QueryBudget pred orc q post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `fromCacheU` issues `0` oracle queries (leaving `seen` unchanged). -/
theorem OracleProg.distinctQueryPost_fromCacheU {Q A Q' A' X γ : Type} [DecidableEq Q']
    (tbl : Q → A) (orc : Q' → A') (seen : Finset Q')
    {p : OracleProg Q A PUnit γ} {post : γ → Finset Q' → Prop}
    (h : p.ForallOutcomes tbl (fun v ↦ post v seen)) :
    (p.fromCacheU (Q' := Q') (A' := A') (X := X) tbl).DistinctQueryPost orc seen post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `mapOracleU` preserves `ForallOutcomes`. -/
theorem OracleProg.forallOutcomes_mapOracleU {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc : Q₂ → A₂) {p : OracleProg Q₁ A₁ PUnit γ} {post : γ → Prop}
    (h : p.ForallOutcomes (fun q ↦ fA q (orc (fQ q))) post) :
    (p.mapOracleU (X := X) fQ fA).ForallOutcomes orc post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- `fromCacheU` preserves `ForallOutcomes`. -/
theorem OracleProg.forallOutcomes_fromCacheU {Q A Q' A' X γ : Type} (tbl : Q → A) (orc : Q' → A')
    {p : OracleProg Q A PUnit γ} {post : γ → Prop}
    (h : p.ForallOutcomes tbl post) :
    (p.fromCacheU (Q' := Q') (A' := A') (X := X) tbl).ForallOutcomes orc post := by
  induction p with
  | ret _ => exact h
  | query _ _ ih => exact ih _ h
  | sample _ ih => exact ih PUnit.unit (h PUnit.unit)

/-- **Protocol `Π_WM^BB`** (Figure 3, `weighted_hamming_weight.tex:37-71`): the verifier draws `m`
i.i.d. samples `S = (X_1, ..., X_m)` from `D` and sends their `ℓ`-bit encodings (`m ℓ` bits); the
honest prover queries `f` once on each distinct sampled point, caches `Y_j = f(X_j)`, and sends
`W = ‖Y‖₁`; the verifier rejects if `|W / m - σ| > ε_c + g / 2`, and otherwise the parties execute
`exactHWLogIPP m W q` on `Y` (verifier querying `f(X_j)`, prover answering from its cache). -/
noncomputable def piWMBB {X : Type} [DecidableEq X] (m q ℓ : ℕ)
    (enc : X → List Bool) (dec : List Bool → Option X) (σ ε_c ε_f : ℝ) :
    OracleProtocol X Bool X Bool X :=
  let g := toleranceGap ε_c ε_f
  let sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit :=
    fun W ↦ exactHWLogIPP m W.1 q
  let rSub := Nat.clog 2 m
  { rounds := 1 + rSub
    VState := BBPhase (X := X) (fun W ↦ (sub W).VState) × (∀ W : Fin (m + 1), (sub W).VState)
    PState := Option (Fin (m + 1) × (Fin m → Bool)) × (∀ W : Fin (m + 1), (sub W).PState)
    vInit := (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (.init, svAll)
    pInit := (depFinPMF fun W ↦ (sub W).pInit).map fun spAll ↦ (none, spAll)
    vSend := fun r st ↦
      if r.1 = 0 then
        (OracleProg.drawSamples m).andThen fun samp ↦
          .ret (encodeVec enc samp, (.sampled samp, st.2))
      else
        match st.1 with
        | .active samp W sv =>
          if hlt : r.1 - 1 < (sub W).rounds then
            (((sub W).vSend ⟨r.1 - 1, hlt⟩ sv).mapOracleU samp (fun _ b ↦ b)).andThen fun res ↦
              .ret (res.1, (.active samp W res.2, st.2))
          else .ret ([], st)
        | _ => .ret ([], st)
    vRecv := fun r st mp ↦
      if r.1 = 0 then
        match st.1, decodeFin (m + 1) mp with
        | .sampled samp, some W =>
          if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
            (.active samp W (st.2 W), st.2)
          else (.reject, st.2)
        | _, _ => (.reject, st.2)
      else
        match st.1 with
        | .active samp W sv =>
          if hlt : r.1 - 1 < (sub W).rounds then
            (.active samp W ((sub W).vRecv ⟨r.1 - 1, hlt⟩ sv mp), st.2)
          else (.active samp W sv, st.2)
        | ph => (ph, st.2)
    pRespond := fun r sp mv ↦
      if r.1 = 0 then
        match decodeVec ℓ dec m mv with
        | none => .ret ([], sp)
        | some samp =>
          (queryVecDedup samp).andThen fun y ↦
            let W : Fin (m + 1) :=
              ⟨absHammingWeight y,
                Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            let nextOpt :=
              if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then some (W, y) else none
            .ret (encodeFin W, (nextOpt, sp.2))
      else
        match sp.1 with
        | none => .ret ([], sp)
        | some (W, y) =>
          if hlt : r.1 - 1 < (sub W).rounds then
            (((sub W).pRespond ⟨r.1 - 1, hlt⟩ (sp.2 W) mv).fromCacheU y).andThen fun res ↦
              .ret (res.1, (some (W, y), Function.update sp.2 W res.2))
          else .ret ([], sp)
    vDecide := fun st ↦
      match st.1 with
      | .active samp W sv => ((sub W).vDecide sv).mapOracleU samp (fun _ b ↦ b)
      | _ => .ret false }

/-- **Theorem 4.4 (Black-Box DWHW Upper Bound)** (`\label{thm:black-box-whw}`,
`weighted_hamming_weight.tex:73-203`): for every finite domain `X` with `ℓ`-bit element encoding
`(enc, dec)`, `0 ≤ ε_c < ε_f ≤ 1`, `g = ε_f - ε_c`, `σ : ℝ`, and `δ ∈ (0, 1 / 4)`, setting
`m = ⌈8 ln(2 / δ) / g²⌉₊` and `q = ⌈4 ln(1 / δ) / g⌉₊`, Protocol `Π_WM^BB` has completeness and
soundness errors at most `2 δ` (hence is an `(ε_c, ε_f)`-IPP when `δ ≤ 1 / 6`), draws `m` verifier
samples from `D`, makes `≤ q` verifier queries to `f`, draws `0` honest-prover samples, makes at
most `min m |X|` distinct honest-prover queries to `f`, runs in `1 + ⌈log₂ m⌉` rounds, and
communicates at most `m ℓ + ⌈log₂(m + 1)⌉ + ⌈log₂ m⌉ · (q + q ⌈log₂(m + 1)⌉)` bits. -/
theorem piWMBB_spec {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    (enc : X → List Bool) (dec : List Bool → Option X)
    (hlen : ∀ x, (enc x).length = ℓ) (hdec : ∀ x, dec (enc x) = some x)
    {σ ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    let g := toleranceGap ε_c ε_f
    let m := ⌈8 * Real.log (2 / δ) / g ^ 2⌉₊
    let q := ⌈4 * Real.log (1 / δ) / g⌉₊
    let P := piWMBB m q ℓ enc dec σ ε_c ε_f
    IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P ∧
      (δ ≤ 1 / 6 → IsBlackBoxDWHWIPP X σ ε_c ε_f P) ∧
      P.rounds = 1 + Nat.clog 2 m ∧
      (∀ f, P.VerifierSamplesAtMost f m) ∧
      (∀ f, P.VerifierQueriesAtMost f q) ∧
      (∀ f, P.ProverSamplesAtMost f f 0) ∧
      (∀ f, P.ProverDistinctQueriesAtMost f f (min m (Fintype.card X))) ∧
      (∀ f, P.CommBitsAtMost f f
        (m * ℓ + Nat.clog 2 (m + 1) + Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1)))) := by
  intro g m q P
  have hg : 0 < g := toleranceGap_pos hε
  have hlog2d : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  let sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit :=
    fun W ↦ exactHWLogIPP m W.1 q
  let rSub := Nat.clog 2 m
  have hsub_spec := fun W : Fin (m + 1) ↦ exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q
  -- Hoeffding concentration of `relHammingWeight (f ∘ samp)` around `weightedHammingWeight D f`.
  have hhoeff : ∀ (D : PMF X) (f : X → Bool),
      ((iidSamples D m).toOuterMeasure
        {samp : Fin m → X |
          g / 4 < |relHammingWeight (fun j ↦ f (samp j)) - weightedHammingWeight D f|}).toReal ≤
        δ := by
    intro D f
    let ind : X → ℝ := fun x ↦ if f x = true then 1 else 0
    have hind : ∀ x, ind x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have hmu : ∑ x : X, (D x).toReal * ind x = weightedHammingWeight D f := by
      rw [weightedHammingWeight_eq_expect]
    have hemp : ∀ samp : Fin m → X,
        (∑ j : Fin m, ind (samp j)) / (m : ℝ) = relHammingWeight (fun j ↦ f (samp j)) :=
      fun samp ↦ relHammingWeight_eq_ind_avg _ (fun j ↦ ind (samp j)) fun _ ↦ rfl
    simp_rw [← hemp, ← hmu]
    refine (iidSamples_hoeffding_abs_gt D ind hind hm (by positivity)).trans ?_
    have hm_ge : 8 * Real.log (2 / δ) / g ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hexp : Real.log (2 / δ) ≤ 2 * (m : ℝ) * (g / 4) ^ 2 := by
      have : 2 * (m : ℝ) * (g / 4) ^ 2 = (m : ℝ) * g ^ 2 / 8 := by ring
      rw [this]; have := (div_le_iff₀ (sq_pos_of_pos hg)).mp hm_ge; linarith
    calc 2 * Real.exp (-2 * (m : ℝ) * (g / 4) ^ 2)
        ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = 2 * (δ / 2) := by rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
      _ = δ := by ring
  have hsub_rounds : ∀ W : Fin (m + 1), (sub W).rounds = rSub := fun W ↦ (hsub_spec W).1
  -- Tail simulation (honest & cheating) and rejection lemma.
  have hrej_run : ∀ (f : X → Bool) (D : PMF X) (C : CheatingProver P.rounds) svAll idx sc,
      0 < idx → P.runFrom f D C idx (BBPhase.reject, svAll) sc = PMF.pure false := by
    intro f D C svAll idx sc hpos
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx sc with
    | _ _ ih =>
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        have hvS : P.vSend ⟨idx, hlt⟩ (BBPhase.reject, svAll) =
          .ret ([], (BBPhase.reject, svAll)) := by
          dsimp only [P, piWMBB]; simp [hne0]
        have hvR : ∀ mp, P.vRecv ⟨idx, hlt⟩ (BBPhase.reject, svAll) mp = (BBPhase.reject, svAll) :=
          fun mp ↦ by dsimp only [P, piWMBB]; simp [hne0]
        refine (P.runFrom_lt f D C hlt _ _).trans ?_
        rw [hvS, OracleProg.eval_ret, PMF.pure_bind]
        simp_rw [hvR]
        have hn : ∀ res : List Bool × C.State,
            P.runFrom f D C (idx + 1) (BBPhase.reject, svAll) res.2 = PMF.pure false := fun res ↦
          ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) res.2 (by omega) rfl
        simp_rw [hn]; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · exact P.runFrom_ge f D C hlt _ _
  have htail_hon : ∀ (f : X → Bool) (D : PMF X) (samp : Fin m → X) (W : Fin (m + 1)) svAll j sv
      spMap, j ≤ rSub →
      let y : Fin m → Bool := fun i ↦ f (samp i)
      P.runFrom f D (P.honestStrategy f D) (1 + j) (.active samp W sv, svAll) (some (W, y), spMap) =
        (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) j sv (spMap W) := by
    intro f D samp W svAll j
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv spMap _ y
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hsub_rounds W]; exact hlt
        have hltS' : 1 + j - 1 < (exactHWLogIPP m W.1 q).rounds := by simpa [sub] using hltS
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, hltS'⟩ : Fin (exactHWLogIPP m W.1 q).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        refine (P.runFrom_honest_lt f f D hltP _ _).trans
          (Eq.trans ?_ ((sub W).runFrom_honest_lt y y unitPMF hltS _ _).symm)
        dsimp only [P, piWMBB, sub]
        simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte, hfin, OracleProg.eval_andThen,
          OracleProg.eval_mapOracleU, PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resV _ ↦ ?_
        rw [OracleProg.eval_fromCacheU]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) rfl
          ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1) (Function.update spMap W resP.2) (by omega)
        rwa [Function.update_self, show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_rounds W]; exact hlt
        refine (P.runFrom_ge f D _ hgeP _ _).trans
          (Eq.trans ?_ ((sub W).runFrom_ge y unitPMF _ hgeS _ _).symm)
        exact OracleProg.eval_mapOracleU samp (fun _ b ↦ b) f D _
  have htail_snd : ∀ (f : X → Bool) (D : PMF X) (samp : Fin m → X) (W : Fin (m + 1)) svAll
      (C : CheatingProver P.rounds) sc₁,
      let Csub : CheatingProver (sub W).rounds :=
        { State := C.State
          init := PMF.pure sc₁
          respond := fun j sc mv ↦
            have hjP : 1 + j.1 < P.rounds := by
              have hj : j.1 < rSub := hsub_rounds W ▸ j.2; change _ < 1 + rSub; omega
            C.respond ⟨1 + j.1, hjP⟩ sc mv }
      (sub W).vInit.bind (fun sv₀ ↦
          P.runFrom f D C 1 (.active samp W sv₀, svAll) sc₁) =
        (sub W).runAgainst (fun i ↦ f (samp i)) unitPMF Csub := by
    intro f D samp W svAll C sc₁ Csub
    set y : Fin m → Bool := fun i ↦ f (samp i)
    have hstep : ∀ j ≤ rSub, ∀ sv sc,
        P.runFrom f D C (1 + j) (.active samp W sv, svAll) sc =
          (sub W).runFrom y unitPMF Csub j sv sc := by
      intro j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro _ sv sc
        by_cases hlt : j < rSub
        · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
          have hltS : j < (sub W).rounds := by rw [hsub_rounds W]; exact hlt
          have hltS' : 1 + j - 1 < (exactHWLogIPP m W.1 q).rounds := by simpa [sub] using hltS
          have hne0 : 1 + j ≠ 0 := by omega
          have hfin : (⟨1 + j - 1, hltS'⟩ : Fin (exactHWLogIPP m W.1 q).rounds) = ⟨j, hltS⟩ := by
            ext; dsimp; omega
          have hvS : P.vSend ⟨1 + j, hltP⟩ (.active samp W sv, svAll) =
              (((sub W).vSend ⟨j, hltS⟩ sv).mapOracleU samp (fun _ b ↦ b)).andThen fun res ↦
                .ret (res.1, (.active samp W res.2, svAll)) := by
            dsimp only [P, piWMBB, sub]
            simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte, hfin]
          have hvR : ∀ sv' mp, P.vRecv ⟨1 + j, hltP⟩ (.active samp W sv', svAll) mp =
              (.active samp W ((sub W).vRecv ⟨j, hltS⟩ sv' mp), svAll) := fun sv' mp ↦ by
            dsimp only [P, piWMBB, sub]
            simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte, hfin]
          refine (P.runFrom_lt f D C hltP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_lt y unitPMF Csub hltS _ _).symm)
          rw [hvS]
          refine (congrArg (fun μ ↦ PMF.bind μ _)
            ((OracleProg.eval_andThen f D _ _).trans
              (by rw [OracleProg.eval_mapOracleU]))).trans ?_
          rw [PMF.bind_bind]
          refine pmf_bind_congr _ fun resV _ ↦ (PMF.pure_bind _ _).trans ?_
          refine pmf_bind_congr _ fun resP _ ↦ ?_
          rw [hvR]
          have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) rfl (by omega)
            ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1) resP.2
          rwa [show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
        · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_rounds W]; exact hlt
          refine (P.runFrom_ge f D C hgeP _ _).trans
            (Eq.trans ?_ ((sub W).runFrom_ge y unitPMF Csub hgeS _ _).symm)
          exact OracleProg.eval_mapOracleU samp (fun _ b ↦ b) f D _
    rw [(sub W).runAgainst_eq_bind]; dsimp only [Csub]
    refine pmf_bind_congr _ fun sv₀ _ ↦ ?_
    rw [PMF.pure_bind]; simpa using hstep 0 (Nat.zero_le rSub) sv₀ sc₁
  have hipp : IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P := by
    refine ⟨hεc, hε, hεf, fun ⟨D, f⟩ hclose ↦ ?_, fun ⟨D, f⟩ hfar C ↦ ?_⟩
    · -- Completeness: `honestAcceptProb ≥ 1 - δ ≥ 1 - 2 δ`.
      have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
      have hrun : P.runAgainst f D (P.honestStrategy f D) =
          (iidSamples D m).bind fun samp ↦
            let y : Fin m → Bool := fun i ↦ f (samp i)
            let W : Fin (m + 1) := ⟨absHammingWeight y,
              Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
              (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
            else PMF.pure false := by
        have hbody : ∀ svAll spAll,
            P.runFrom f D (P.honestStrategy f D) 0 (.init, svAll) (none, spAll) =
              (iidSamples D m).bind fun samp ↦
                let y : Fin m → Bool := fun i ↦ f (samp i)
                let W : Fin (m + 1) := ⟨absHammingWeight y,
                  Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
                if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
                  (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 (svAll W) (spAll W)
                else PMF.pure false := by
          intro svAll spAll
          refine (P.runFrom_honest_lt f f D h0lt _ _).trans ?_
          dsimp only [P, piWMBB, g]
          simp only [↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_drawSamples,
            PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind,
            decodeVec_encodeVec hlen hdec, (queryVecDedup_spec f D _).1, decodeFin_encodeFin]
          refine pmf_bind_congr _ fun samp _ ↦ ?_
          set y : Fin m → Bool := fun i ↦ f (samp i)
          set W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          by_cases hpass :
              |((absHammingWeight (fun j ↦ f (samp j)) : ℝ) / (m : ℝ)) - σ| ≤
                ε_c + toleranceGap ε_c ε_f / 2
          · have hpass' : |((absHammingWeight y : ℝ) / (m : ℝ)) - σ| ≤
                ε_c + toleranceGap ε_c ε_f / 2 := hpass
            simp only [hpass', ↓reduceIte]
            exact htail_hon f D samp W svAll 0 (svAll W) spAll (Nat.zero_le rSub)
          · have hpass' : ¬(|((absHammingWeight y : ℝ) / (m : ℝ)) - σ| ≤
                ε_c + toleranceGap ε_c ε_f / 2) := hpass
            simp only [hpass', ↓reduceIte]
            exact hrej_run f D (P.honestStrategy f D) svAll 1 (none, spAll) Nat.one_pos
        rw [P.runAgainst_honestStrategy_eq_bind]
        refine (PMF.bind_map _ _ _).trans ?_
        dsimp only [Function.comp_def]
        refine (pmf_bind_congr _ fun svAll _ ↦ (PMF.bind_map _ _ _).trans
          (pmf_bind_congr _ fun spAll _ ↦ hbody svAll spAll)).trans ?_
        refine (PMF.bind_comm _ _ _).trans ?_
        refine (pmf_bind_congr _ fun spAll _ ↦ PMF.bind_comm _ _ _).trans ?_
        refine (PMF.bind_comm _ _ _).trans ?_
        refine pmf_bind_congr _ fun samp _ ↦ ?_
        set y : Fin m → Bool := fun i ↦ f (samp i)
        set W : Fin (m + 1) := ⟨absHammingWeight y,
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        by_cases hpass : |((absHammingWeight y : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2
        · simp only [hpass, ↓reduceIte]
          rw [(sub W).runAgainst_honestStrategy_eq_bind]
          have hv_proj := (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W
          have hp_proj := (depFinPMF_map_and_support (fun W' ↦ (sub W').pInit)).1 W
          refine (PMF.bind_comm _ _ _).trans ?_
          symm
          rw [← hv_proj, PMF.bind_map]
          dsimp only [Function.comp_def]
          refine pmf_bind_congr _ fun svAll _ ↦ ?_
          rw [← hp_proj, PMF.bind_map]; rfl
        · simp only [hpass, ↓reduceIte]
          have h1 : ((depFinPMF fun W' ↦ (sub W').vInit).bind fun _ ↦ PMF.pure false) =
              PMF.pure false := by
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          refine (pmf_bind_congr _ fun _ _ ↦ h1).trans ?_
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      dsimp only
      rw [P.honestAcceptProb_eq_outerMeasure, hrun]
      let bad : Set (Fin m → X) :=
        {samp | g / 4 < |relHammingWeight (fun j ↦ f (samp j)) - weightedHammingWeight D f|}
      let F : (Fin m → X) → PMF Bool := fun samp ↦
        let y : Fin m → Bool := fun i ↦ f (samp i)
        let W : Fin (m + 1) := ⟨absHammingWeight y,
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
          (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
        else PMF.pure false
      have hrej_le := pmf_bind_prob_le_split (iidSamples D m) (fun s ↦ (F s).map Bool.not) badᶜ
        {true} (b := 0) le_rfl fun samp _ hsamp ↦ by
          simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hsamp
          have hpass : |relHammingWeight (fun j ↦ f (samp j)) - σ| ≤ ε_c + g / 2 := by
            have hcx : |weightedHammingWeight D f - σ| ≤ ε_c := hclose
            have htri : |relHammingWeight (fun j ↦ f (samp j)) - σ| ≤
                |relHammingWeight (fun j ↦ f (samp j)) - weightedHammingWeight D f| +
                  |weightedHammingWeight D f - σ| := by
              have : relHammingWeight (fun j ↦ f (samp j)) - σ =
                  (relHammingWeight (fun j ↦ f (samp j)) - weightedHammingWeight D f) +
                    (weightedHammingWeight D f - σ) := by ring
              rw [this]; exact abs_add_le _ _
            linarith
          have hpass' :
              |((absHammingWeight (fun j ↦ f (samp j)) : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 :=
            hpass
          dsimp only [F]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpass' hn, PMF.toOuterMeasure_map_apply]
          have hpre : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
            ext b; cases b <;> simp
          rw [hpre, pmf_prob_compl, ← pmf_bool_true_eq_outerMeasure]
          let Ws : Fin (m + 1) := ⟨absHammingWeight (fun i ↦ f (samp i)),
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          have h1 := (hsub_spec Ws).2.2.2.2.2.2.1 (fun i ↦ f (samp i)) rfl
          rw [OracleProtocol.honestAcceptProb_eq_true_toReal] at h1
          linarith
      have hnot_eq : (((iidSamples D m).bind fun s ↦ (F s).map Bool.not).toOuterMeasure
          {true}).toReal = 1 - (((iidSamples D m).bind F).toOuterMeasure {true}).toReal := by
        rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply]
        have : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
        rw [this, pmf_prob_compl]
      rw [compl_compl] at hrej_le
      change 1 - 2 * δ ≤ (((iidSamples D m).bind F).toOuterMeasure {true}).toReal
      linarith [hhoeff D f]
    · -- Soundness: `acceptProbAgainst ≤ δ + δ = 2 δ`.
      have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
      have hno_svAll : ∀ samp (W : Fin (m + 1)) svAll₁ svAll₂ j sv sc,
          P.runFrom f D C (1 + j) (.active samp W sv, svAll₁) sc =
            P.runFrom f D C (1 + j) (.active samp W sv, svAll₂) sc := by
        intro samp W svAll₁ svAll₂ j
        induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
        | _ _ ih =>
          intro sv sc
          by_cases hlt : j < rSub
          · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
            have hltS : j < (sub W).rounds := by rw [hsub_rounds W]; exact hlt
            have hltS' : 1 + j - 1 < (exactHWLogIPP m W.1 q).rounds := by simpa [sub] using hltS
            have hne0 : 1 + j ≠ 0 := by omega
            have hvS : ∀ svA, P.vSend ⟨1 + j, hltP⟩ (.active samp W sv, svA) =
                (((sub W).vSend ⟨1 + j - 1, hltS'⟩ sv).mapOracleU samp (fun _ b ↦ b)).andThen
                  fun res ↦ .ret (res.1, (.active samp W res.2, svA)) := fun svA ↦ by
              dsimp only [P, piWMBB, sub]; simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte]
            have hvR : ∀ sv' svA mp, P.vRecv ⟨1 + j, hltP⟩ (.active samp W sv', svA) mp =
                (.active samp W ((sub W).vRecv ⟨1 + j - 1, hltS'⟩ sv' mp), svA) :=
              fun sv' svA mp ↦ by
                dsimp only [P, piWMBB, sub]; simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte]
            refine (P.runFrom_lt f D C hltP _ _).trans
              (Eq.trans ?_ (P.runFrom_lt f D C hltP _ _).symm)
            rw [hvS svAll₁, hvS svAll₂]
            refine (congrArg (fun μ ↦ PMF.bind μ _) (OracleProg.eval_andThen f D _ _)).trans
              (Eq.trans ?_
                (congrArg (fun μ ↦ PMF.bind μ _) (OracleProg.eval_andThen f D _ _)).symm)
            rw [PMF.bind_bind, PMF.bind_bind]
            refine pmf_bind_congr _ fun resV _ ↦
              (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
            refine pmf_bind_congr _ fun resP _ ↦ ?_
            rw [hvR, hvR]
            have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) rfl
              ((sub W).vRecv ⟨1 + j - 1, hltS'⟩ resV.2 resP.1) resP.2
            rwa [show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
          · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
            refine (P.runFrom_ge f D C hgeP _ _).trans
              (Eq.trans ?_ (P.runFrom_ge f D C hgeP _ _).symm)
            rfl
      have hrun : P.runAgainst f D C =
          (iidSamples D m).bind fun samp ↦ C.init.bind fun sc₀ ↦
            (C.respond ⟨0, h0lt⟩ sc₀ (encodeVec enc samp)).bind fun resP ↦
              match decodeFin (m + 1) resP.1 with
              | none => PMF.pure false
              | some W =>
                if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
                  (depFinPMF fun W' ↦ (sub W').vInit).bind fun svAll ↦
                    P.runFrom f D C 1 (.active samp W (svAll W), svAll) resP.2
                else PMF.pure false := by
        have hstep0 : ∀ svAll sc₀,
            P.runFrom f D C 0 (.init, svAll) sc₀ =
              (iidSamples D m).bind fun samp ↦
                (C.respond ⟨0, h0lt⟩ sc₀ (encodeVec enc samp)).bind fun resP ↦
                  match decodeFin (m + 1) resP.1 with
                  | none => PMF.pure false
                  | some W =>
                    if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then
                      P.runFrom f D C 1 (.active samp W (svAll W), svAll) resP.2
                    else PMF.pure false := by
          intro svAll sc₀
          refine (P.runFrom_lt f D C h0lt _ _).trans ?_
          dsimp only [P, piWMBB]
          simp only [↓reduceIte, OracleProg.eval_andThen, OracleProg.eval_drawSamples,
            PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
          refine pmf_bind_congr _ fun samp _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
          cases decodeFin (m + 1) resP.1 with
          | none => exact hrej_run f D C svAll 1 resP.2 Nat.one_pos
          | some W =>
            dsimp only; split_ifs
            · rfl
            · exact hrej_run f D C svAll 1 resP.2 Nat.one_pos
        rw [P.runAgainst_eq_bind]
        refine (PMF.bind_map _ _ _).trans ?_
        dsimp only [Function.comp_def]
        refine (PMF.bind_comm _ _ _).trans ?_
        refine (pmf_bind_congr _ fun sc₀ _ ↦
          (pmf_bind_congr _ fun svAll _ ↦ hstep0 svAll sc₀).trans
            (PMF.bind_comm _ _ _)).trans ?_
        refine (PMF.bind_comm _ _ _).trans ?_
        refine pmf_bind_congr _ fun samp _ ↦ pmf_bind_congr _ fun sc₀ _ ↦ ?_
        refine (PMF.bind_comm _ _ _).trans ?_
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        cases decodeFin (m + 1) resP.1 with
        | none =>
          dsimp only; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | some W =>
          dsimp only; split_ifs
          · rfl
          · ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      dsimp only
      rw [P.acceptProbAgainst_eq_outerMeasure, hrun]
      let bad : Set (Fin m → X) :=
        {samp | g / 4 < |relHammingWeight (fun j ↦ f (samp j)) - weightedHammingWeight D f|}
      refine (pmf_bind_prob_le_split (iidSamples D m) _ badᶜ {true} (b := δ) hδ0.le
        fun samp _ hsamp ↦ ?_).trans (by rw [compl_compl]; linarith [hhoeff D f])
      simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hsamp
      refine pmf_bind_prob_le C.init _ {true} hδ0.le fun sc₀ _ ↦
        pmf_bind_prob_le _ _ {true} hδ0.le fun resP _ ↦ ?_
      cases decodeFin (m + 1) resP.1 with
      | none => simp [hδ0.le]
      | some W =>
        dsimp only; split_ifs with hpass
        · have hdist : g / 4 < hwDist (fun i ↦ f (samp i)) ((W.1 : ℝ) / (m : ℝ)) := by
            have hfx : ε_f < |weightedHammingWeight D f - σ| := hfar
            rw [lt_hwDist_iff]
            have htri : |weightedHammingWeight D f - σ| ≤
                |relHammingWeight (fun i ↦ f (samp i)) - weightedHammingWeight D f| +
                  |relHammingWeight (fun i ↦ f (samp i)) - (W.1 : ℝ) / (m : ℝ)| +
                  |(W.1 : ℝ) / (m : ℝ) - σ| := by
              have : weightedHammingWeight D f - σ =
                  -(relHammingWeight (fun i ↦ f (samp i)) - weightedHammingWeight D f) +
                    (relHammingWeight (fun i ↦ f (samp i)) - (W.1 : ℝ) / (m : ℝ)) +
                    ((W.1 : ℝ) / (m : ℝ) - σ) := by ring
              have h12 := abs_add_le
                (-(relHammingWeight (fun i ↦ f (samp i)) - weightedHammingWeight D f))
                (relHammingWeight (fun i ↦ f (samp i)) - (W.1 : ℝ) / (m : ℝ))
              rw [abs_neg] at h12
              rw [this]; exact (abs_add_le _ _).trans (add_le_add_left h12 _)
            have : ε_f - ε_c = g := rfl
            linarith
          obtain ⟨svAll₀, _⟩ := (depFinPMF fun W' ↦ (sub W').vInit).support_nonempty
          have hrew : ((depFinPMF fun W' ↦ (sub W').vInit).bind fun svAll ↦
              P.runFrom f D C 1 (.active samp W (svAll W), svAll) resP.2) =
              (sub W).vInit.bind fun sv₀ ↦
                P.runFrom f D C 1 (.active samp W sv₀, svAll₀) resP.2 := by
            simp_rw [fun svAll ↦ hno_svAll samp W svAll svAll₀ 0 (svAll W) resP.2]
            rw [← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W, PMF.bind_map]; rfl
          rw [hrew, htail_snd f D samp W svAll₀ C resP.2, ← pmf_bool_true_eq_outerMeasure]
          have hq_ge : ⌈Real.log (1 / δ) / (g / 4)⌉₊ ≤ q := by
            have : Real.log (1 / δ) / (g / 4) = 4 * Real.log (1 / δ) / g := by ring
            rw [this]
          exact exactHWLogIPP_sound_of_dist_ge hm (Nat.lt_succ_iff.mp W.2) (by positivity) hδ0
            hq_ge hdist.le _
        · simp [hδ0.le]
  -- Resource bounds for `P`.
  refine ⟨hipp, fun hδ6 ↦ ⟨hεc, hε, hεf, fun inst hi ↦ by linarith [hipp.2.2.2.1 inst hi],
      fun inst hi C ↦ by linarith [hipp.2.2.2.2 inst hi C]⟩,
    rfl, fun f st hst ↦ ?_, fun f st hst ↦ ?_, fun f st hst sp hsp ↦ ?_,
    fun f st hst sp hsp ↦ ?_, fun f st hst sp hsp ↦ ?_⟩
  · -- Verifier samples ≤ m (`m` in round 0, `0` thereafter).
    obtain ⟨svAll, _, rfl⟩ := (PMF.mem_support_map_iff _ _ st).mp hst
    have hzero : ∀ idx (ph : BBPhase (X := X) (fun W ↦ (sub W).VState)), 0 < idx →
        P.vSampleFrom f idx (ph, svAll) 0 := by
      intro idx ph hpos
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx ph with
      | _ _ ih =>
        refine (P.vSampleFrom_iff f idx _ 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [hne0, ↓reduceIte]
          cases ph with
          | active samp W sv =>
            have hltS : idx - 1 < (exactHWLogIPP m W.1 q).rounds := by
              change idx - 1 < (sub W).rounds
              rw [hsub_rounds W]; change idx < 1 + rSub at hlt; omega
            simp only [hltS, ↓reduceDIte]
            refine OracleProg.sampleBudget_andThen
              (OracleProg.sampleBudget_mapOracleU samp (fun _ b ↦ b) f
                (OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_))
            simp only [OracleProg.sampleBudget_ret]
            intro mp; simp only [hltS, ↓reduceDIte]
            exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ (by omega) rfl
          | _ =>
            exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ (by omega) rfl
        · simp only [hlt, ↓reduceDIte]; dsimp only [P, piWMBB]
          cases ph with
          | active samp W sv =>
            exact OracleProg.sampleBudget_mapOracleU samp (fun _ b ↦ b) f
              (OracleProg.forallOutcomes_true _ _ fun _ ↦ trivial)
          | _ => trivial
    refine (P.vSampleFrom_iff f 0 _ m).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [↓reduceIte]
    refine OracleProg.sampleBudget_andThen (s := m + 0)
      (OracleProg.sampleBudget_drawSamples f m 0 fun samp ↦ ?_)
    simp only [OracleProg.sampleBudget_ret]
    intro mp
    cases decodeFin (m + 1) mp with
    | none => exact hzero 1 _ Nat.one_pos
    | some W => dsimp only; split_ifs <;> exact hzero 1 _ Nat.one_pos
  · -- Verifier queries ≤ q (follows directly from `(sub W).VerifierQueriesAtMost y q`).
    obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ st).mp hst
    have hsv_i := (depFinPMF_map_and_support _).2 svAll hsvAll
    have hrej_q : ∀ idx, 0 < idx → P.vQueryFrom (fun _ ↦ true) f idx (.reject, svAll) q := by
      intro idx hpos
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx with
      | _ _ ih =>
        refine (P.vQueryFrom_iff (fun _ ↦ true) f idx _ q).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [hne0, ↓reduceIte]
          exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (by omega) rfl
        · simp only [hlt, ↓reduceDIte]; trivial
    have hact_q : ∀ samp (W : Fin (m + 1)) j sv q' q'',
        (sub W).vQueryFrom (fun _ ↦ true) (fun i ↦ f (samp i)) j sv q' → q' ≤ q'' →
        P.vQueryFrom (fun _ ↦ true) f (1 + j) (.active samp W sv, svAll) q'' := by
      intro samp W j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro sv q' q'' hqS hqq
        rw [(sub W).vQueryFrom_iff] at hqS
        refine (P.vQueryFrom_iff (fun _ ↦ true) f (1 + j) _ q'').mpr ?_
        by_cases hlt : j < rSub
        · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
          have hltS : j < (sub W).rounds := by rw [hsub_rounds W]; exact hlt
          have hltS' : 1 + j - 1 < (exactHWLogIPP m W.1 q).rounds := by simpa [sub] using hltS
          have hne0 : 1 + j ≠ 0 := by omega
          have hfin : (⟨1 + j - 1, hltS'⟩ : Fin (exactHWLogIPP m W.1 q).rounds) = ⟨j, hltS⟩ := by
            ext; dsimp; omega
          simp only [hltS, ↓reduceDIte] at hqS
          simp only [hltP, ↓reduceDIte]; dsimp only [P, piWMBB, sub]
          simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte, hfin]
          refine OracleProg.queryBudget_andThen
            ((OracleProg.queryBudget_mapOracleU samp (fun _ b ↦ b) f (fun _ ↦ true) hqS).mono
              hqq fun res r r' hres hrr mp ↦ ?_)
          dsimp only
          simp only [hltS', ↓reduceDIte, hfin, show 1 + j + 1 = 1 + (j + 1) by omega]
          exact ih (rSub - (j + 1)) (by omega) (j + 1) rfl _ r r' (hres mp) hrr
        · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          have hgeS : ¬ (j < (sub W).rounds) := by rw [hsub_rounds W]; exact hlt
          simp only [hgeS, ↓reduceDIte] at hqS
          simp only [hgeP, ↓reduceDIte]; dsimp only [P, piWMBB]
          exact (OracleProg.queryBudget_mapOracleU samp (fun _ b ↦ b) f (fun _ ↦ true) hqS).mono
            hqq fun _ _ _ _ _ ↦ trivial
    refine (P.vQueryFrom_iff (fun _ ↦ true) f 0 _ q).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [↓reduceIte]
    refine OracleProg.queryBudget_andThen
      (OracleProg.queryBudget_drawSamples _ f m q fun samp ↦ ?_)
    simp only [OracleProg.queryBudget_ret]
    intro mp
    cases decodeFin (m + 1) mp with
    | none => exact hrej_q 1 Nat.one_pos
    | some W =>
      dsimp only; split_ifs
      · have h0q := hact_q samp W 0 (svAll W) q q ((hsub_spec W).2.1 _ (svAll W) (hsv_i W)) le_rfl
        rwa [add_zero] at h0q
      · exact hrej_q 1 Nat.one_pos
  · -- Prover samples ≤ 0.
    have haux : ∀ idx (s : P.VState) (p : P.PState), P.pSampleFrom f f idx s p 0 := by
      intro idx s p
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s p with
      | _ _ ih =>
        refine (P.pSampleFrom_iff f f idx s p 0).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          by_cases h0 : idx = 0
          · have hpr : P.pRespond ⟨idx, hlt⟩ p resV.1 =
                match decodeVec ℓ dec m resV.1 with
                | none => .ret ([], p)
                | some samp =>
                  (queryVecDedup samp).andThen fun y ↦
                    let W : Fin (m + 1) :=
                      ⟨absHammingWeight y,
                        Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
                    let nextOpt :=
                      if |((W.1 : ℝ) / (m : ℝ)) - σ| ≤ ε_c + g / 2 then some (W, y) else none
                    .ret (encodeFin W, (nextOpt, p.2)) := by
              dsimp only [P, piWMBB, g]; simp only [h0, ↓reduceIte]
            rw [hpr]
            cases decodeVec ℓ dec m resV.1 with
            | none => exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl
            | some samp =>
              exact OracleProg.sampleBudget_andThen
                ((queryVecDedup_spec f (PMF.pure (samp ⟨0, hm⟩)) samp).2.2.1 0 _
                  (ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl))
          · dsimp only [P, piWMBB]; simp only [h0, ↓reduceIte]
            cases p.1 with
            | none => exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl
            | some wy =>
              dsimp only; split_ifs
              · exact OracleProg.sampleBudget_andThen
                  (OracleProg.sampleBudget_fromCacheU wy.2 f
                    (OracleProg.forallOutcomes_true _ _ fun _ ↦
                      ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl))
              · exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl
        · simp only [hlt, ↓reduceDIte]
    exact haux 0 st sp
  · -- Honest-prover distinct queries ≤ min m |X|.
    have htail : ∀ idx (s : P.VState) (p : P.PState) (seen : Finset X),
        0 < idx → #seen ≤ min m (Fintype.card X) →
        P.pDistinctFrom f f (min m (Fintype.card X)) idx s p seen := by
      intro idx s p seen hpos hcard
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx s p with
      | _ _ ih =>
        refine (P.pDistinctFrom_iff f f _ idx s p seen).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]
          refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
          dsimp only [P, piWMBB]; simp only [hne0, ↓reduceIte]
          cases p.1 with
          | none =>
            exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
          | some wy =>
            dsimp only; split_ifs
            · exact OracleProg.distinctQueryPost_andThen
                (OracleProg.distinctQueryPost_fromCacheU wy.2 f seen
                  (OracleProg.forallOutcomes_true wy.2 _ fun _ ↦
                    ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl))
            · exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
        · simp only [hlt, ↓reduceDIte]; exact hcard
    refine (P.pDistinctFrom_iff f f _ 0 st sp ∅).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [↓reduceIte]
    refine OracleProg.forallOutcomes_andThen
      (OracleProg.forallOutcomes_drawSamples f m fun samp ↦ ?_)
    simp only [OracleProg.forallOutcomes_ret, decodeVec_encodeVec hlen hdec]
    refine OracleProg.distinctQueryPost_andThen
      ((queryVecDedup_spec f (PMF.pure (samp ⟨0, hm⟩)) samp).2.1 ∅ _ ?_)
    simp only [OracleProg.distinctQueryPost_ret, empty_union]
    exact htail 1 _ _ _ Nat.one_pos (card_image_le_min samp)
  · -- Total communication ≤ m * ℓ + clog 2 (m + 1) + rSub * (q + q * clog 2 (m + 1)).
    obtain ⟨svAll, hsvAll, rfl⟩ := (PMF.mem_support_map_iff _ _ st).mp hst
    obtain ⟨spAll, hspAll, rfl⟩ := (PMF.mem_support_map_iff _ _ sp).mp hsp
    have hsv_i := (depFinPMF_map_and_support _).2 svAll hsvAll
    have hsp_i := (depFinPMF_map_and_support _).2 spAll hspAll
    have hact_c : ∀ samp (W : Fin (m + 1)) j sv spMap b,
        let y : Fin m → Bool := fun i ↦ f (samp i)
        (sub W).commFrom y y j sv (spMap W) b →
        P.commFrom f f (1 + j) (.active samp W sv, svAll) (some (W, y), spMap) b := by
      intro samp W j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro sv spMap b y hc
        rw [(sub W).commFrom_iff] at hc
        refine (P.commFrom_iff f f (1 + j) _ _ b).mpr ?_
        by_cases hlt : j < rSub
        · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
          have hltS : j < (sub W).rounds := by rw [hsub_rounds W]; exact hlt
          have hltS' : 1 + j - 1 < (exactHWLogIPP m W.1 q).rounds := by simpa [sub] using hltS
          have hne0 : 1 + j ≠ 0 := by omega
          have hfin : (⟨1 + j - 1, hltS'⟩ : Fin (exactHWLogIPP m W.1 q).rounds) = ⟨j, hltS⟩ := by
            ext; dsimp; omega
          simp only [hltS, ↓reduceDIte] at hc
          simp only [hltP, ↓reduceDIte]; dsimp only [P, piWMBB, sub]
          simp only [hne0, ↓reduceIte, hltS', ↓reduceDIte, hfin]
          refine OracleProg.forallOutcomes_andThen
            (OracleProg.forallOutcomes_mapOracleU samp (fun _ b ↦ b) f
              (OracleProg.forallOutcomes_mono hc fun resV hresV ↦ ?_))
          simp only [OracleProg.forallOutcomes_ret]
          refine OracleProg.forallOutcomes_andThen
            (OracleProg.forallOutcomes_fromCacheU y f
              (OracleProg.forallOutcomes_mono hresV fun resP hresP ↦ ?_))
          simp only [OracleProg.forallOutcomes_ret, hltS', ↓reduceDIte, hfin]
          refine ⟨hresP.1, ?_⟩
          rw [show 1 + j + 1 = 1 + (j + 1) by omega]
          exact ih (rSub - (j + 1)) (by omega) (j + 1) rfl _ (Function.update spMap W resP.2) _
            (by simpa only [Function.update_self] using hresP.2)
        · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          simp only [hgeP, ↓reduceDIte]
    have hrej_c : ∀ idx spMap b, 0 < idx → P.commFrom f f idx (.reject, svAll) (none, spMap) b := by
      intro idx spMap b hpos
      induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx b with
      | _ _ ih =>
        refine (P.commFrom_iff f f idx _ _ b).mpr ?_
        by_cases hlt : idx < P.rounds
        · have hne0 : idx ≠ 0 := by omega
          simp only [hlt, ↓reduceDIte]; dsimp only [P, piWMBB]
          simp only [hne0, ↓reduceIte, OracleProg.forallOutcomes_ret, List.length_nil, add_zero]
          exact ⟨Nat.zero_le b,
            ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (b - 0) (by omega) rfl⟩
        · simp only [hlt, ↓reduceDIte]
    refine (P.commFrom_iff f f 0 _ _ _).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    simp only [h0lt, ↓reduceDIte]; dsimp only [P, piWMBB]; simp only [↓reduceIte]
    refine OracleProg.forallOutcomes_andThen
      (OracleProg.forallOutcomes_drawSamples f m fun samp ↦ ?_)
    simp only [OracleProg.forallOutcomes_ret, decodeVec_encodeVec hlen hdec]
    refine OracleProg.forallOutcomes_andThen
      ((queryVecDedup_spec f (PMF.pure (samp ⟨0, hm⟩)) samp).2.2.2 _ ?_)
    simp only [OracleProg.forallOutcomes_ret]
    refine ⟨?_, ?_⟩
    · rw [length_encodeVec hlen, length_encodeFin]; omega
    · rw [length_encodeVec hlen, length_encodeFin, decodeFin_encodeFin]
      set cSub := rSub * (q + q * Nat.clog 2 (m + 1))
      rw [show m * ℓ + Nat.clog 2 (m + 1) + cSub - (m * ℓ + Nat.clog 2 (m + 1)) = cSub by omega]
      set y : Fin m → Bool := fun j ↦ f (samp j)
      set W : Fin (m + 1) := ⟨absHammingWeight y,
        Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      by_cases hpass : |((absHammingWeight y : ℝ) / (m : ℝ)) - σ| ≤ ε_c + toleranceGap ε_c ε_f / 2
      · simp only [hpass, ↓reduceIte]
        have h0c := hact_c samp W 0 (svAll W) spAll cSub
          ((hsub_spec W).2.2.2.2.2.1 y (svAll W) (hsv_i W) (spAll W) (hsp_i W))
        rwa [add_zero] at h0c
      · simp only [hpass, ↓reduceIte]
        exact hrej_c 1 spAll cSub Nat.one_pos

/-- Canonical binary-encoding specialization of **Theorem 4.4** with `ℓ = ⌈log₂ |X|⌉`. -/
theorem piWMBB_isBlackBoxDWHWIPP {X : Type} [Fintype X] [DecidableEq X]
    {σ ε_c ε_f δ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 6) :
    let g := toleranceGap ε_c ε_f
    let m := ⌈8 * Real.log (2 / δ) / g ^ 2⌉₊
    let q := ⌈4 * Real.log (1 / δ) / g⌉₊
    let ℓ := Nat.clog 2 (Fintype.card X)
    ∃ P : OracleProtocol X Bool X Bool X,
      IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P ∧
      IsBlackBoxDWHWIPP X σ ε_c ε_f P ∧
      P.rounds = 1 + Nat.clog 2 m ∧
      (∀ f, P.VerifierSamplesAtMost f m) ∧
      (∀ f, P.VerifierQueriesAtMost f q) ∧
      (∀ f, P.ProverSamplesAtMost f f 0) ∧
      (∀ f, P.ProverDistinctQueriesAtMost f f (min m (Fintype.card X))) ∧
      (∀ f, P.CommBitsAtMost f f
        (m * ℓ + Nat.clog 2 (m + 1) + Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1)))) := by
  let e := Fintype.equivFin X
  let enc : X → List Bool := fun x ↦ encodeFin (e x)
  let dec : List Bool → Option X := fun bs ↦ (decodeFin (Fintype.card X) bs).map e.symm
  have hlen : ∀ x, (enc x).length = Nat.clog 2 (Fintype.card X) := fun x ↦ length_encodeFin (e x)
  have hdec : ∀ x, dec (enc x) = some x := fun x ↦ by simp [enc, dec, decodeFin_encodeFin]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    piWMBB_spec enc dec hlen hdec (σ := σ) hεc hε hεf hδ0 (by linarith)
  exact ⟨_, h1, h2 hδ6, h3, h4, h5, h6, h7, h8⟩

/-! ### Theorem 4.5, Remarks 4.6 & 4.7, and Corollary 4.8: Black-Box Sample Lower Bounds -/

/-- Two-point distribution pushing `bernoulliPMF p` along `false ↦ x₀, true ↦ x₁`. -/
private noncomputable def twoPointPMF {X : Type} (x₀ x₁ : X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF X :=
  (bernoulliPMF p hp0 hp1).map fun b ↦ if b then x₁ else x₀

private lemma bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top).mp ?_
  have hself := dwHWDist_eq_tvDist_bernoulli (bernoulliPMF p hp0 hp1) id hp0 hp1
  have hmap : pushforwardDist (bernoulliPMF p hp0 hp1) id = bernoulliPMF p hp0 hp1 := PMF.map_id _
  have htv0 : tvDistPMF (bernoulliPMF p hp0 hp1) (bernoulliPMF p hp0 hp1) = 0 :=
    (tvDistPMF_eq_zero_iff _ _).mpr rfl
  rw [hmap, htv0, dwHWDist_eq_zero_iff, weightedHammingWeight_eq_pushforward, hmap] at hself
  rw [hself, ENNReal.toReal_ofReal hp0]

private lemma bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  have hsum := pmf_sum_toReal (bernoulliPMF p hp0 hp1)
  rw [Fintype.sum_bool, bernoulliPMF_true hp0 hp1, ENNReal.toReal_ofReal hp0] at hsum
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top).mp
    (by rw [ENNReal.toReal_ofReal (by linarith)]; linarith)

private lemma weightedHammingWeight_twoPointPMF {X : Type} {x₀ x₁ : X} {f : X → Bool}
    (hf0 : f x₀ = false) (hf1 : f x₁ = true) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    weightedHammingWeight (twoPointPMF x₀ x₁ p hp0 hp1) f = p := by
  rw [weightedHammingWeight_eq_toReal_event _ _ rfl, twoPointPMF, PMF.toOuterMeasure_map_apply]
  have hpre : (fun b : Bool ↦ if b then x₁ else x₀) ⁻¹' {x | f x = true} = {true} := by
    ext b; cases b <;> simp [hf0, hf1]
  rw [hpre, ← pmf_bool_true_eq_outerMeasure, bernoulliPMF_true hp0 hp1, ENNReal.toReal_ofReal hp0]

private lemma bernoulliPMF_support_subset {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliPMF p hp0 hp1).support ⊆ (bernoulliPMF q hq0.le hq1.le).support := by
  intro b _
  rw [PMF.mem_support_iff]
  cases b
  · rw [bernoulliPMF_false]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · rw [bernoulliPMF_true]; exact (ENNReal.ofReal_pos.mpr hq0).ne'

private lemma twoPointPMF_support_subset {X : Type} (x₀ x₁ : X) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (twoPointPMF x₀ x₁ p hp0 hp1).support ⊆ (twoPointPMF x₀ x₁ q hq0.le hq1.le).support := by
  intro x hx
  rw [twoPointPMF, PMF.mem_support_map_iff] at hx ⊢
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨b, bernoulliPMF_support_subset hp0 hp1 hq0 hq1 hb, rfl⟩

private lemma pmfKL_twoPointPMF_le {X : Type} [Fintype X] (x₀ x₁ : X) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    pmfKL (twoPointPMF x₀ x₁ p hp0 hp1) (twoPointPMF x₀ x₁ q hq0.le hq1.le) ≤
      (p - q) ^ 2 / (q * (1 - q)) := by
  refine (pmfKL_map_le (bernoulliPMF_support_subset hp0 hp1 hq0 hq1) _).trans ?_
  have hp_t : ((bernoulliPMF p hp0 hp1) true).toReal = p := by
    rw [bernoulliPMF_true hp0 hp1, ENNReal.toReal_ofReal hp0]
  have hq_t : ((bernoulliPMF q hq0.le hq1.le) true).toReal = q := by
    rw [bernoulliPMF_true hq0.le hq1.le, ENNReal.toReal_ofReal hq0.le]
  rw [pmfKL_bool_eq_binaryKL, hp_t, hq_t]
  exact binaryKL_le_sq_div hp0 hp1 hq0 hq1

/-- **Theorem 4.5 (Black-Box Verifier Sample Lower Bound)**
(`\label{thm:black-box-sample-lower-bound}`, `weighted_hamming_weight.tex:209-350`): fix
`δ ∈ (0, 1 / 4)` and `α ∈ (0, 1 / 2)`, and suppose there exists `ξ ∈ {-1, 1}` such that
`p_Y := σ + ξ ε_c` and `p_N := σ + ξ (ε_c + 2 g)` both lie in `[α, 1 - α]`. On any finite domain
`X` with any non-constant `f : X → Bool` (`f x₀ = false`, `f x₁ = true`), every `(ε_c, ε_f)`-IPP
`P` for black-box DWHW with completeness and soundness errors at most `2 δ` and verifier sample
bound `s` requires `s ≥ α (1 - α) (1 - 4 δ)² / (2 g²)`, regardless of rounds, communication,
queries to `f`, and honest-prover sample access. -/
theorem blackBox_sample_lower_bound {X : Type} [Finite X] {x₀ x₁ : X} {f : X → Bool}
    (hf0 : f x₀ = false) (hf1 : f x₁ = true)
    {σ ε_c ε_f δ α ξ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (hξ : ξ = -1 ∨ ξ = 1)
    (hpY : σ + ξ * ε_c ∈ Set.Icc α (1 - α))
    (hpN : σ + ξ * (ε_c + 2 * toleranceGap ε_c ε_f) ∈ Set.Icc α (1 - α))
    (P : OracleProtocol X Bool X Bool X) {s : ℕ}
    (hipp : IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P)
    (hS : P.VerifierSamplesAtMost f s) :
    α * (1 - α) * (1 - 4 * δ) ^ 2 / (2 * (toleranceGap ε_c ε_f) ^ 2) ≤ (s : ℝ) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hεc := hipp.1
  set g := toleranceGap ε_c ε_f
  have hg0 : 0 < g := toleranceGap_pos hipp.2.1
  set pY := σ + ξ * ε_c
  set pN := σ + ξ * (ε_c + 2 * g)
  have hξ_abs : |ξ| = 1 := by rcases hξ with rfl | rfl <;> norm_num
  let DY := twoPointPMF x₀ x₁ pY (by linarith [hpY.1]) (by linarith [hpY.2])
  let DN := twoPointPMF x₀ x₁ pN (by linarith [hpN.1]) (by linarith [hpN.2])
  have hclose : dwHWDist DY f σ ≤ ε_c := by
    rw [dwHWDist_le_iff, weightedHammingWeight_twoPointPMF hf0 hf1,
      show pY - σ = ξ * ε_c by dsimp [pY]; ring, abs_mul, hξ_abs, one_mul, abs_of_nonneg hεc]
  have hfar : ε_f < dwHWDist DN f σ := by
    rw [lt_dwHWDist_iff, weightedHammingWeight_twoPointPMF hf0 hf1,
      show pN - σ = ξ * (ε_c + 2 * g) by dsimp [pN]; ring, abs_mul, hξ_abs, one_mul,
      abs_of_nonneg (by positivity)]
    have : ε_c + g = ε_f := add_toleranceGap ε_c ε_f
    linarith
  let C := P.honestStrategy f DY
  obtain ⟨K, hK⟩ := P.exists_preSample_kernel f hS C
  have haccY : 1 - 2 * δ ≤ (((iidSamples DY s).bind K).toOuterMeasure {true}).toReal := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hK DY]
    exact hipp.2.2.2.1 (DY, f) hclose
  have haccN : (((iidSamples DN s).bind K).toOuterMeasure {true}).toReal ≤ 2 * δ := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hK DN]
    exact hipp.2.2.2.2 (DN, f) hfar C
  have hsupp : DY.support ⊆ DN.support :=
    twoPointPMF_support_subset x₀ x₁ (p := pY) (q := pN) (by linarith [hpY.1]) (by linarith [hpY.2])
      (by linarith [hpN.1]) (by linarith [hpN.2])
  have hpinsker := postprocess_iidSamples_pinsker hsupp s K {true}
  have hkl : pmfKL DY DN ≤ 4 * g ^ 2 / (α * (1 - α)) := by
    refine (pmfKL_twoPointPMF_le x₀ x₁ (by linarith [hpY.1]) (by linarith [hpY.2])
      (by linarith [hpN.1]) (by linarith [hpN.2])).trans ?_
    have hdiff : (pY - pN) ^ 2 = 4 * g ^ 2 := by
      have : pY - pN = -2 * ξ * g := by dsimp [pY, pN]; ring
      rw [this]; rcases hξ with rfl | rfl <;> ring
    have hden : α * (1 - α) ≤ pN * (1 - pN) := by
      have : pN * (1 - pN) - α * (1 - α) = (pN - α) * ((1 - α) - pN) := by ring
      nlinarith [hpN.1, hpN.2]
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden
  have hstep : 2 * (1 - 4 * δ) ^ 2 ≤ (s : ℝ) * (4 * g ^ 2 / (α * (1 - α))) := by
    have hgap : 1 - 4 * δ ≤ (((iidSamples DY s).bind K).toOuterMeasure {true}).toReal -
        (((iidSamples DN s).bind K).toOuterMeasure {true}).toReal := by linarith
    have h1 : 2 * (1 - 4 * δ) ^ 2 ≤ (s : ℝ) * pmfKL DY DN := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg s))
  have hαp : 0 < α * (1 - α) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hstep hαp.le
  rw [mul_div_assoc', div_mul_cancel₀ _ hαp.ne'] at this
  nlinarith

/-- Specialization of **Theorem 4.5** to `X = Bool`, `f = id` (`weighted_hamming_weight.tex:234`).
-/
theorem blackBox_sample_lower_bound_bool {σ ε_c ε_f δ α ξ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (hξ : ξ = -1 ∨ ξ = 1)
    (hpY : σ + ξ * ε_c ∈ Set.Icc α (1 - α))
    (hpN : σ + ξ * (ε_c + 2 * toleranceGap ε_c ε_f) ∈ Set.Icc α (1 - α))
    (P : OracleProtocol Bool Bool Bool Bool Bool) {s : ℕ}
    (hipp : IsBlackBoxDWHWIPPWithErrors Bool σ ε_c ε_f (2 * δ) (2 * δ) P)
    (hS : ∀ f, P.VerifierSamplesAtMost f s) :
    α * (1 - α) * (1 - 4 * δ) ^ 2 / (2 * (toleranceGap ε_c ε_f) ^ 2) ≤ (s : ℝ) :=
  blackBox_sample_lower_bound (f := id) rfl rfl hδ0 hδ4 hα0 hα2 hξ hpY hpN P hipp (hS id)

/-- **Remark 4.6 (Boundary Regime `σ = ε_c = 0` Standalone Tester)**
(`\label{rem:black-box-boundary}`, `weighted_hamming_weight.tex:404-415`): draws `s` independent
samples from `D`, queries `f` on each, and accepts iff every answer is `false`. -/
noncomputable def blackBoxBoundaryTester (X : Type) (s : ℕ) :
    OracleProtocol X Bool X Bool X where
  rounds := 0
  VState := PUnit
  PState := PUnit
  vInit := PMF.pure PUnit.unit
  pInit := PMF.pure PUnit.unit
  vSend := fun k ↦ k.elim0
  vRecv := fun k ↦ k.elim0
  pRespond := fun k ↦ k.elim0
  vDecide := fun _ ↦
    (OracleProg.drawSamples s).andThen fun samp ↦
      (OracleProg.queryVec samp).andThen fun ans ↦
        .ret (decide (∀ j : Fin s, ans j = false))

/-- **Remark 4.6 Verification**: at `σ = ε_c = 0` and `g = ε_f ∈ (0, 1]`, `s = ⌈ln(1 / δ) / g⌉₊`
black-box samples suffice for perfect completeness (`δ_c = 0`) and soundness error `δ` with zero
prover interaction (`O(ln(1 / δ) / g)` samples rather than `Ω(1 / g²)`). -/
theorem blackBox_boundary_tester_spec (X : Type) {g δ : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hδ0 : 0 < δ) :
    let s := ⌈Real.log (1 / δ) / g⌉₊
    let P := blackBoxBoundaryTester X s
    IsPropertyTester P ∧
      IsBlackBoxDWHWIPPWithErrors X 0 0 g 0 δ P ∧
      (∀ f, P.VerifierSamplesAtMost f s) ∧
      (∀ f, P.VerifierQueriesAtMost f s) ∧
      (∀ f, P.CommBitsAtMost f f 0) := by
  intro s P
  have hiid_false : ∀ (D : PMF X) (f : X → Bool) (k : ℕ),
      (((iidSamples D k).map fun samp : Fin k → X ↦
        decide (∀ j : Fin k, f (samp j) = false)) true).toReal =
        (1 - weightedHammingWeight D f) ^ k := by
    intro D f k
    have h1f : (D.toOuterMeasure {x | f x = false}).toReal = 1 - weightedHammingWeight D f := by
      have hadd : D.toOuterMeasure {x | f x = false} + D.toOuterMeasure {x | f x = true} = 1 := by
        simp_rw [PMF.toOuterMeasure_apply]
        rw [← tsum_add]
        refine (tsum_congr fun x ↦ ?_).trans D.tsum_coe
        cases hfx : f x <;> simp [hfx]
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _)),
        ENNReal.toReal_one] at htr
      rw [← weightedHammingWeight_eq_toReal_event D f rfl] at htr; linarith
    induction k with
    | zero => simp [iidSamples_zero, PMF.pure_map]
    | succ k ih =>
      rw [pow_succ, ← ih, ← h1f, iidSamples_succ, pmf_bool_true_eq_outerMeasure,
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
      classical
      have hsnoc_iff : ∀ (h : Fin k → X) (x : X),
          (∀ j : Fin (k + 1), f (Fin.snoc (α := fun _ ↦ X) h x j) = false) ↔
            (∀ j : Fin k, f (h j) = false) ∧ f x = false := fun h x ↦
        ⟨fun hall ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using hall j.castSucc,
           by simpa [Fin.snoc_last] using hall (Fin.last k)⟩,
         fun ⟨hh, hx⟩ j ↦ j.lastCases (by simpa [Fin.snoc_last] using hx)
           (fun i ↦ by simpa [Fin.snoc_castSucc] using hh i)⟩
      have hstep : ∀ h : Fin k → X,
          (D.map (Fin.snoc h)).toOuterMeasure
            ((fun samp : Fin (k + 1) → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true}) =
          Set.indicator ((fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true})
            (fun _ ↦ D.toOuterMeasure {x | f x = false}) h := by
        intro h; rw [PMF.toOuterMeasure_map_apply]
        by_cases hh : ∀ j : Fin k, f (h j) = false
        · have hm : h ∈ (fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true} := by
            simp [hh]
          rw [Set.indicator_of_mem hm]; congr 1; ext x; simp [hsnoc_iff, hh]
        · have hm : h ∉ (fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true} := by
            simp [hh]
          rw [Set.indicator_of_notMem hm]
          have : (Fin.snoc h ⁻¹' ((fun samp : Fin (k + 1) → X ↦
              decide (∀ j, f (samp j) = false)) ⁻¹' {true})) = ∅ := by
            ext x; simp [hsnoc_iff, hh]
          simp [this]
      have hmul : ∀ h, iidSamples D k h *
          Set.indicator ((fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true})
            (fun _ ↦ D.toOuterMeasure {x | f x = false}) h =
          Set.indicator ((fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true})
            (iidSamples D k) h * D.toOuterMeasure {x | f x = false} := fun h ↦ by
        by_cases hh : h ∈ (fun samp : Fin k → X ↦ decide (∀ j, f (samp j) = false)) ⁻¹' {true} <;>
          simp [hh]
      simp_rw [hstep, hmul]
      rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_map_apply,
        ENNReal.toReal_mul, ← pmf_bool_true_eq_outerMeasure]
  have hrun : ∀ (D : PMF X) (f : X → Bool) (C : CheatingProver P.rounds),
      (P.acceptProbAgainst f D C) = (1 - weightedHammingWeight D f) ^ s := by
    intro D f C
    have h0ge : ¬ (0 < P.rounds) := by change ¬ (0 < 0); omega
    have hev : ∀ sc : C.State, P.runFrom f D C 0 PUnit.unit sc =
        (iidSamples D s).map fun samp ↦ decide (∀ j, f (samp j) = false) := fun sc ↦ by
      refine (P.runFrom_ge f D C h0ge _ _).trans ?_
      dsimp only [P, blackBoxBoundaryTester]
      simp only [OracleProg.eval_andThen, OracleProg.eval_drawSamples, OracleProg.eval_queryVec,
        PMF.pure_bind, OracleProg.eval_ret]; rfl
    rw [P.acceptProbAgainst_eq_true_toReal, P.runAgainst_eq_bind]
    dsimp only [P, blackBoxBoundaryTester]; rw [PMF.pure_bind]
    have hbind : (C.init.bind fun sc ↦ P.runFrom f D C 0 PUnit.unit sc) =
        (iidSamples D s).map fun samp ↦ decide (∀ j, f (samp j) = false) := by
      simp_rw [hev]; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change ((C.init.bind fun sc ↦ P.runFrom f D C 0 PUnit.unit sc) true).toReal = _
    rw [hbind, hiid_false]
  refine ⟨rfl, ⟨le_rfl, hg0, hg1, fun ⟨D, f⟩ hc ↦ ?_, fun ⟨D, f⟩ hf C ↦ ?_⟩,
    fun f _ _ ↦ ?_, fun f _ _ ↦ ?_, fun f _ _ _ _ ↦ ?_⟩
  · have hw0 : weightedHammingWeight D f = 0 := by
      have hnn := (weightedHammingWeight_mem_Icc D f).1
      have : |weightedHammingWeight D f - 0| ≤ 0 := hc
      linarith [abs_nonneg (weightedHammingWeight D f - 0), le_abs_self (weightedHammingWeight D f -
        0)]
    dsimp only; rw [P.honestAcceptProb_eq_acceptProbAgainst, hrun, hw0]; simp
  · have hwg : g < weightedHammingWeight D f := by
      have hnn := (weightedHammingWeight_mem_Icc D f).1
      have : g < |weightedHammingWeight D f - 0| := hf
      rwa [sub_zero, abs_of_nonneg hnn] at this
    have hw1 := (weightedHammingWeight_mem_Icc D f).2
    have hgs : Real.log (1 / δ) ≤ g * (s : ℝ) := by
      have := (div_le_iff₀ hg0).mp (Nat.le_ceil (Real.log (1 / δ) / g)); linarith
    dsimp only; rw [hrun]
    calc (1 - weightedHammingWeight D f) ^ s
        ≤ (1 - g) ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
      _ ≤ Real.exp (-g) ^ s := pow_le_pow_left₀ (by linarith)
          (by linarith [Real.add_one_le_exp (-g)]) s
      _ = Real.exp (-(g * (s : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  · refine (P.vSampleFrom_iff f 0 _ s).mpr ?_
    have h0ge : ¬ (0 < P.rounds) := by change ¬ (0 < 0); omega
    simp only [h0ge, ↓reduceDIte]; dsimp only [P, blackBoxBoundaryTester]
    rw [show s = s + 0 by omega]
    exact OracleProg.sampleBudget_andThen (OracleProg.sampleBudget_drawSamples f s 0 fun samp ↦
      OracleProg.sampleBudget_andThen (OracleProg.sampleBudget_queryVec f samp 0 trivial))
  · refine (P.vQueryFrom_iff (fun _ ↦ true) f 0 _ s).mpr ?_
    have h0ge : ¬ (0 < P.rounds) := by change ¬ (0 < 0); omega
    simp only [h0ge, ↓reduceDIte]; dsimp only [P, blackBoxBoundaryTester]
    exact OracleProg.queryBudget_andThen (OracleProg.queryBudget_drawSamples _ f s s fun samp ↦
      OracleProg.queryBudget_andThen (q := s + 0)
        (OracleProg.queryBudget_queryVec (fun _ ↦ true) f samp 0 fun _ _ ↦ trivial))
  · refine (P.commFrom_iff f f 0 _ _ 0).mpr ?_
    have h0ge : ¬ (0 < P.rounds) := by change ¬ (0 < 0); omega
    simp only [h0ge, ↓reduceDIte]

/-- **Remark 4.7 (Optimal `ln(1 / δ)` Error Dependence via Bretagnolle–Huber)**
(`\label{rem:black-box-error-dependence}`, `weighted_hamming_weight.tex:417-429`): under the
interior condition of Theorem 4.5, for every `δ ∈ (0, 1 / 8)`, every `(ε_c, ε_f)`-IPP for
black-box DWHW with completeness and soundness errors at most `2 δ` requires at least
`(α (1 - α) / (4 g²)) · ln(1 / (8 δ))` black-box verifier samples. -/
theorem blackBox_sample_lower_bound_log_delta {X : Type} [Finite X] {x₀ x₁ : X} {f : X → Bool}
    (hf0 : f x₀ = false) (hf1 : f x₁ = true)
    {σ ε_c ε_f δ α ξ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (hξ : ξ = -1 ∨ ξ = 1)
    (hpY : σ + ξ * ε_c ∈ Set.Icc α (1 - α))
    (hpN : σ + ξ * (ε_c + 2 * toleranceGap ε_c ε_f) ∈ Set.Icc α (1 - α))
    (P : OracleProtocol X Bool X Bool X) {s : ℕ}
    (hipp : IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P)
    (hS : P.VerifierSamplesAtMost f s) :
    (α * (1 - α) / (4 * (toleranceGap ε_c ε_f) ^ 2)) * Real.log (1 / (8 * δ)) ≤ (s : ℝ) := by
  let _ : Fintype X := Fintype.ofFinite X
  set g := toleranceGap ε_c ε_f
  have hg0 : 0 < g := toleranceGap_pos hipp.2.1
  have hξ_abs : |ξ| = 1 := by rcases hξ with rfl | rfl <;> norm_num
  set pY := σ + ξ * ε_c
  set pN := σ + ξ * (ε_c + 2 * g)
  let DY := twoPointPMF x₀ x₁ pY (by linarith [hpY.1]) (by linarith [hpY.2])
  let DN := twoPointPMF x₀ x₁ pN (by linarith [hpN.1]) (by linarith [hpN.2])
  have hclose : dwHWDist DY f σ ≤ ε_c := by
    rw [dwHWDist_le_iff, weightedHammingWeight_twoPointPMF hf0 hf1,
      show pY - σ = ξ * ε_c by dsimp [pY]; ring, abs_mul, hξ_abs, one_mul, abs_of_nonneg hipp.1]
  have hfar : ε_f < dwHWDist DN f σ := by
    rw [lt_dwHWDist_iff, weightedHammingWeight_twoPointPMF hf0 hf1,
      show pN - σ = ξ * (ε_c + 2 * g) by dsimp [pN]; ring, abs_mul, hξ_abs, one_mul,
      abs_of_nonneg (by linarith [hipp.1])]
    have : ε_c + g = ε_f := add_toleranceGap ε_c ε_f
    linarith
  let C := P.honestStrategy f DY
  obtain ⟨K, hK⟩ := P.exists_preSample_kernel f hS C
  have haccY : 1 - 2 * δ ≤ (((iidSamples DY s).bind K).toOuterMeasure {true}).toReal := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hK DY]; exact hipp.2.2.2.1 (DY, f) hclose
  have haccN : (((iidSamples DN s).bind K).toOuterMeasure {true}).toReal ≤ 2 * δ := by
    rw [← pmf_bool_true_eq_outerMeasure, ← hK DN]; exact hipp.2.2.2.2 (DN, f) hfar C
  have hsupp : DY.support ⊆ DN.support :=
    twoPointPMF_support_subset x₀ x₁ (p := pY) (q := pN) (by linarith [hpY.1]) (by linarith [hpY.2])
      (by linarith [hpN.1]) (by linarith [hpN.2])
  have hbh := postprocess_iidSamples_bretagnolle_huber hsupp s K {true}
  have hexp_le : Real.exp (-((s : ℝ) * pmfKL DY DN)) ≤ 8 * δ := by
    set aY : ℝ := (((iidSamples DY s).bind K).toOuterMeasure {true}).toReal
    set aN : ℝ := (((iidSamples DN s).bind K).toOuterMeasure {true}).toReal
    have hgap : 1 - 4 * δ ≤ aY - aN := by linarith
    have hsq : (1 - 4 * δ) ^ 2 ≤ (aY - aN) ^ 2 := pow_le_pow_left₀ (by linarith) hgap 2
    have hbh' : (aY - aN) ^ 2 ≤ 1 - Real.exp (-((s : ℝ) * pmfKL DY DN)) := hbh
    linarith [show (1 - 4 * δ) ^ 2 = 1 - 8 * δ + 16 * δ ^ 2 by ring, sq_nonneg δ]
  have hlog_le : Real.log (1 / (8 * δ)) ≤ (s : ℝ) * pmfKL DY DN := by
    have h2 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]; linarith
  have hkl : pmfKL DY DN ≤ 4 * g ^ 2 / (α * (1 - α)) := by
    refine (pmfKL_twoPointPMF_le x₀ x₁ (by linarith [hpY.1]) (by linarith [hpY.2])
      (by linarith [hpN.1]) (by linarith [hpN.2])).trans ?_
    have hdiff : (pY - pN) ^ 2 = 4 * g ^ 2 := by
      have : pY - pN = -2 * ξ * g := by dsimp [pY, pN]; ring
      rw [this]; rcases hξ with rfl | rfl <;> ring
    have hden : α * (1 - α) ≤ pN * (1 - pN) := by nlinarith [hpN.1, hpN.2]
    rw [hdiff]; exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden
  have hstep : Real.log (1 / (8 * δ)) ≤ (s : ℝ) * (4 * g ^ 2 / (α * (1 - α))) :=
    hlog_le.trans (mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg s))
  have hαp : 0 < α * (1 - α) := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hmul_le := mul_le_mul_of_nonneg_left hstep hαp.le
  have hcancel : α * (1 - α) * ((s : ℝ) * (4 * g ^ 2 / (α * (1 - α)))) = (s : ℝ) * (4 * g ^ 2) := by
    rw [mul_left_comm, mul_div_cancel₀ _ hαp.ne']
  linarith

/-- **Corollary 4.8 (Constant-Factor Optimality of `Θ(1 / g²)` Black-Box Verifier Samples)**
(`\label{cor:black-box-sample-optimal}`, `weighted_hamming_weight.tex:431-434`): for every fixed
`δ ∈ (0, 1 / 6]` and `α ∈ (0, 1 / 2)` and every interior parameter tuple `(σ, ε_c, ε_f)`, Protocol
`Π_WM^BB` achieves `(m : ℝ) ≤ (8 ln(2 / δ) + 1) / g²` samples while *every* black-box DWHW IPP with
errors `≤ 2 δ` requires `s ≥ (α (1 - α) (1 - 4 δ)² / 2) / g²` samples (matching up to a positive
constant factor depending only on `(α, δ)`). -/
theorem blackBox_sample_complexity_optimal {X : Type} [Finite X]
    {x₀ x₁ : X} {f₀ : X → Bool} (hf0 : f₀ x₀ = false) (hf1 : f₀ x₁ = true)
    {σ ε_c ε_f δ α ξ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 6) (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (hξ : ξ = -1 ∨ ξ = 1)
    (hpY : σ + ξ * ε_c ∈ Set.Icc α (1 - α))
    (hpN : σ + ξ * (ε_c + 2 * toleranceGap ε_c ε_f) ∈ Set.Icc α (1 - α)) :
    let g := toleranceGap ε_c ε_f
    let c_lo := α * (1 - α) * (1 - 4 * δ) ^ 2 / 2
    let c_hi := 8 * Real.log (2 / δ) + 1
    0 < c_lo ∧ c_lo ≤ c_hi ∧
      (∃ (P : OracleProtocol X Bool X Bool X) (m : ℕ),
        IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P ∧
        IsBlackBoxDWHWIPP X σ ε_c ε_f P ∧
        (∀ f, P.VerifierSamplesAtMost f m) ∧
        (m : ℝ) ≤ c_hi / g ^ 2) ∧
      (∀ (P : OracleProtocol X Bool X Bool X) (s : ℕ),
        IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P →
        (∀ f, P.VerifierSamplesAtMost f s) →
        c_lo / g ^ 2 ≤ (s : ℝ)) := by
  intro g c_lo c_hi
  let _ : Fintype X := Fintype.ofFinite X
  classical
  have hg0 : 0 < g := toleranceGap_pos hε
  have hg1 : g ≤ 1 := toleranceGap_le_one hεc hεf
  have hc_lo_pos : 0 < c_lo := by
    have : 0 < α * (1 - α) := by nlinarith
    have : 0 < 1 - 4 * δ := by linarith
    dsimp [c_lo]; positivity
  have hup_ex : ∃ (P : OracleProtocol X Bool X Bool X) (m : ℕ),
      IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P ∧
      IsBlackBoxDWHWIPP X σ ε_c ε_f P ∧
      (∀ f, P.VerifierSamplesAtMost f m) ∧ (m : ℝ) ≤ c_hi / g ^ 2 := by
    obtain ⟨P, h1, h2, _, hsV, _, _, _, _⟩ :=
      piWMBB_isBlackBoxDWHWIPP (X := X) (σ := σ) hεc hε hεf hδ0 hδ6
    refine ⟨P, ⌈8 * Real.log (2 / δ) / g ^ 2⌉₊, h1, h2, hsV, ?_⟩
    have hlog0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    have hlt := (Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.log (2 / δ) / g ^ 2 by positivity)).le
    have h1g2 : 1 ≤ 1 / g ^ 2 := (one_le_div (sq_pos_of_pos hg0)).mpr (by nlinarith)
    have : c_hi / g ^ 2 = 8 * Real.log (2 / δ) / g ^ 2 + 1 / g ^ 2 := by dsimp [c_hi]; ring
    linarith
  have hlb : ∀ (P : OracleProtocol X Bool X Bool X) (s : ℕ),
      IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (2 * δ) (2 * δ) P →
      (∀ f, P.VerifierSamplesAtMost f s) → c_lo / g ^ 2 ≤ (s : ℝ) := by
    intro P s hipp hs
    have h := blackBox_sample_lower_bound hf0 hf1 hδ0 (by linarith) hα0 hα2 hξ hpY hpN P hipp
      (hs f₀)
    simpa [c_lo, div_div] using h
  rcases hup_ex with ⟨P₀, m₀, h1₀, h2₀, hs₀, hub₀⟩
  have hle_c : c_lo ≤ c_hi := by
    have := (hlb P₀ m₀ h1₀ hs₀).trans hub₀
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hg0)).mp this
  exact ⟨hc_lo_pos, hle_c, ⟨P₀, m₀, h1₀, h2₀, hs₀, hub₀⟩, hlb⟩

end Papers.arxiv_2609_32007
