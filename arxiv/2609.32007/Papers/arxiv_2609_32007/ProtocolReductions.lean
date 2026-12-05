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

public import Papers.arxiv_2609_32007.Protocol
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Pre-Sampling and Decision-Tree Reductions for Interactive Proofs of Proximity

This module proves the protocol-to-channel and protocol-to-decision-tree simulation theorems used
in the lower bounds of `arXiv:2609.32007` (Propositions 3.5 and 3.6, Theorem 4.5, Remark 4.7,
Theorem B.3, Proposition B.4, and Theorem B.5).

## Main results

* `OracleProtocol.exists_preSample_kernel`: reduces a verifier making at most `sV` adaptive
  black-box sampling calls against any fixed prover strategy to a distribution-independent
  post-processing of `iidSamples D sV`.
* `OracleProtocol.exists_verifier_queryTree`: simulates a verifier making at most `qV` adaptive
  queries (filtered by `pred`) against any fixed prover strategy as a mixture of depth-`qV`
  decision trees `QueryTree QV AV Bool`.
* `OracleProtocol.exists_combined_queryTree`: simulates the honest interaction of a `qV`-query
  verifier and a `qP`-distinct-query designated prover as a mixture of depth-`(qV + qP)` decision
  trees `QueryTree Q A Bool`.
* `queryTree_pullback`, `queryTree_pullback_depth`, `queryTree_pullback_eval`: depth-preserving
  pullback of adaptive decision trees along structured oracle families.
* `mix_acceptProb_eq_queryTree`: expresses expected acceptance probability under a random oracle as
  a `QueryTree` mixture outer measure.
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

/-! ### Pre-sampling coupling theorem -/

private noncomputable def evalProgTape {Q A X γ δ : Type} (orc : Q → A) :
    ∀ (prog : OracleProg Q A X γ) (s : ℕ) {post : γ → ℕ → Prop},
      prog.SampleBudget orc s post →
      (Fin s → X) →
      (∀ (v : γ) (r : ℕ), post v r → (Fin r → X) → PMF δ) →
      PMF δ
  | .ret v, s, _, h, tape, cont => cont v s h tape
  | .query q next, s, _, h, tape, cont => evalProgTape orc (next (orc q)) s h tape cont
  | .sample _, 0, _, h, _, _ => False.elim h
  | .sample next, s + 1, _, h, tape, cont =>
    evalProgTape orc (next (tape (Fin.last s))) s (h (tape (Fin.last s))) (Fin.init tape) cont

private lemma bind_iidSamples_evalProgTape {Q A X γ δ : Type} (orc : Q → A) (D : PMF X)
    (prog : OracleProg Q A X γ) (s : ℕ) {post : γ → ℕ → Prop}
    (h : prog.SampleBudget orc s post)
    (cont : ∀ (v : γ) (r : ℕ), post v r → (Fin r → X) → PMF δ)
    (target : γ → PMF δ)
    (hcont : ∀ (v : γ) (r : ℕ) (hp : post v r),
      (iidSamples D r).bind (cont v r hp) = target v) :
    (iidSamples D s).bind (fun tape ↦ evalProgTape orc prog s h tape cont) =
      (prog.eval orc D).bind target := by
  induction prog generalizing s with
  | ret v =>
    simp only [evalProgTape, OracleProg.eval_ret, PMF.pure_bind]
    exact hcont v s h
  | query q next ih =>
    simp only [evalProgTape, OracleProg.eval_query]
    exact ih (orc q) s h
  | sample next ih =>
    cases s with
    | zero => exact False.elim h
    | succ s =>
      simp only [evalProgTape, iidSamples_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def,
        Fin.snoc_last, Fin.init_snoc, OracleProg.eval_sample]
      rw [PMF.bind_comm]
      congr 1; funext x
      exact ih x s (h x)

private noncomputable def runFromTape {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (C : CheatingProver P.rounds) :
    ∀ (idx : ℕ) (sv : P.VState), C.State → ∀ (s : ℕ),
      P.vSampleFrom orcV idx sv s → (Fin s → X) → PMF Bool
  | idx, sv, sc, s, hS, tape =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      have hSend : (P.vSend k sv).SampleBudget orcV s (fun resV s' ↦
          ∀ mp : List Bool, P.vSampleFrom orcV (idx + 1) (P.vRecv k resV.2 mp) s') := by
        have h' := (P.vSampleFrom_iff orcV idx sv s).mp hS
        simpa [h] using h'
      evalProgTape orcV (P.vSend k sv) s hSend tape fun resV s' hNext tape' ↦
        (C.respond k sc resV.1).bind fun resP ↦
          runFromTape P orcV C (idx + 1) (P.vRecv k resV.2 resP.1) resP.2 s'
            (hNext resP.1) tape'
    else
      have hDec : (P.vDecide sv).SampleBudget orcV s (fun _ _ ↦ True) := by
        have h' := (P.vSampleFrom_iff orcV idx sv s).mp hS
        simpa [h] using h'
      evalProgTape orcV (P.vDecide sv) s hDec tape fun b _ _ _ ↦ PMF.pure b
termination_by idx => P.rounds - idx

private lemma bind_iidSamples_runFromTape {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) :
    ∀ (idx : ℕ) (sv : P.VState) (sc : C.State) (s : ℕ) (hS : P.vSampleFrom orcV idx sv s),
      (iidSamples D s).bind (runFromTape P orcV C idx sv sc s hS) =
        P.runFrom orcV D C idx sv sc := by
  intro idx sv sc s hS
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv sc s with
  | _ _ ih =>
    by_cases h : idx < P.rounds
    · rw [P.runFrom_lt orcV D C h]
      have hSend : (P.vSend ⟨idx, h⟩ sv).SampleBudget orcV s (fun resV s' ↦
          ∀ mp : List Bool, P.vSampleFrom orcV (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 mp) s') := by
        have h' := (P.vSampleFrom_iff orcV idx sv s).mp hS
        simpa [h] using h'
      have hlhs : runFromTape P orcV C idx sv sc s hS = fun tape ↦
          evalProgTape orcV (P.vSend ⟨idx, h⟩ sv) s hSend tape
            fun resV s' hNext tape' ↦
              (C.respond ⟨idx, h⟩ sc resV.1).bind fun resP ↦
                runFromTape P orcV C (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 s'
                  (hNext resP.1) tape' := by
        funext tape; rw [runFromTape]; simp [h]
      rw [hlhs]
      refine bind_iidSamples_evalProgTape orcV D (P.vSend ⟨idx, h⟩ sv) s hSend _ _ ?_
      intro resV s' hNext
      rw [PMF.bind_comm]
      congr 1; funext resP
      exact ih (P.rounds - (idx + 1)) (by omega) (idx + 1)
        (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 s' (hNext resP.1) rfl
    · rw [P.runFrom_ge orcV D C h]
      have hDec : (P.vDecide sv).SampleBudget orcV s (fun _ _ ↦ True) := by
        have h' := (P.vSampleFrom_iff orcV idx sv s).mp hS
        simpa [h] using h'
      have hlhs : runFromTape P orcV C idx sv sc s hS = fun tape ↦
          evalProgTape orcV (P.vDecide sv) s hDec tape fun b _ _ _ ↦ PMF.pure b := by
        funext tape; rw [runFromTape]; simp [h]
      rw [hlhs]
      refine (bind_iidSamples_evalProgTape orcV D (P.vDecide sv) s hDec _ PMF.pure ?_).trans
        (PMF.bind_pure _)
      intro b r _
      ext c
      rw [PMF.bind_apply, PMF.pure_apply]
      by_cases hbc : c = b
      · subst hbc
        simp only [↓reduceIte, mul_one]
        exact (iidSamples D r).tsum_coe
      · simp [hbc]

/-- **Pre-sampling coupling theorem** (`weighted_hamming_weight.tex:263-275`,
`optimality_disagreement.tex:159-165`): if a verifier makes at most `sV` adaptive black-box
sampling calls on oracle `orcV`, then against any fixed prover strategy `C` there is a single
distribution-independent kernel `K : (Fin sV → X) → PMF Bool` such that
`P.runAgainst orcV D C = (iidSamples D sV).bind K` for every distribution `D : PMF X`. -/
theorem OracleProtocol.exists_preSample_kernel {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) {sV : ℕ}
    (hS : P.VerifierSamplesAtMost orcV sV) (C : CheatingProver P.rounds) :
    ∃ K : (Fin sV → X) → PMF Bool,
      ∀ D : PMF X, P.runAgainst orcV D C = (iidSamples D sV).bind K := by
  classical
  let K : (Fin sV → X) → PMF Bool := fun tape ↦
    P.vInit.bind fun sv ↦
      if hsv : sv ∈ P.vInit.support then
        C.init.bind fun sc ↦ runFromTape P orcV C 0 sv sc sV (hS sv hsv) tape
      else
        PMF.pure false
  refine ⟨K, fun D ↦ ?_⟩
  symm
  rw [P.runAgainst_eq_bind]
  dsimp only [K]
  rw [PMF.bind_comm]
  refine pmf_bind_congr P.vInit fun sv hsv ↦ ?_
  simp only [hsv, ↓reduceDIte]
  rw [PMF.bind_comm]
  congr 1; funext sc
  exact bind_iidSamples_runFromTape P orcV D C 0 sv sc sV (hS sv hsv)

/-! ### Adaptive decision-tree simulation theorems -/

private lemma pmf_map_const {α β : Type*} (ν : PMF α) (b : β) :
    ν.map (fun _ ↦ b) = PMF.pure b := by
  ext c
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hc : c = b
  · subst hc; simp only [↓reduceIte]; exact ν.tsum_coe
  · simp [hc]

private lemma pmf_bind_const {α β : Type*} (ν : PMF α) (μ : PMF β) :
    ν.bind (fun _ ↦ μ) = μ := by
  ext c; rw [PMF.bind_apply, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]

private noncomputable def piFinPMF {α : Type*} : ∀ {k : ℕ}, (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, fs =>
    (piFinPMF (Fin.init fs)).bind fun h ↦ (fs (Fin.last _)).map (Fin.snoc h)

private lemma piFinPMF_map_apply {α β : Type*} :
    ∀ {k : ℕ} (fs : Fin k → PMF α) (i : Fin k) (g : α → β),
      (piFinPMF fs).map (fun v ↦ g (v i)) = (fs i).map g
  | 0, _, i, _ => i.elim0
  | k + 1, fs, i, g => by
    simp only [piFinPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact pmf_bind_const _ _
    · simp only [Fin.snoc_castSucc]
      have hdrop : ∀ h : Fin k → α,
          (fs (Fin.last k)).map (fun _ ↦ g (h j)) = PMF.pure (g (h j)) :=
        fun _ ↦ pmf_map_const _ _
      simp_rw [hdrop]
      exact piFinPMF_map_apply (Fin.init fs) j g

private lemma mem_support_piFinPMF {α : Type*} :
    ∀ {k : ℕ} {fs : Fin k → PMF α} {v : Fin k → α},
      v ∈ (piFinPMF fs).support → ∀ i : Fin k, v i ∈ (fs i).support
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, hv, i => by
    simp only [piFinPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
    obtain ⟨h, hh, a, ha, rfl⟩ := hv
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using ha
    · simpa [Fin.init] using mem_support_piFinPMF hh j

private noncomputable def piFintypePMF {ι α : Type*} [Fintype ι] (fs : ι → PMF α) :
    PMF (ι → α) :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  (piFinPMF (fun i ↦ fs (e i))).map (fun v x ↦ v (e.symm x))

private lemma piFintypePMF_map_apply {ι α β : Type*} [Fintype ι] (fs : ι → PMF α) (x : ι)
    (g : α → β) :
    (piFintypePMF fs).map (fun v ↦ g (v x)) = (fs x).map g := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  dsimp only [piFintypePMF]
  rw [PMF.map_comp]
  have h := piFinPMF_map_apply (fun i ↦ fs (e i)) (e.symm x) g
  simpa [e, Function.comp_def] using h

private lemma mem_support_piFintypePMF {ι α : Type*} [Fintype ι] {fs : ι → PMF α} {v : ι → α}
    (hv : v ∈ (piFintypePMF fs).support) (x : ι) :
    v x ∈ (fs x).support := by
  simp only [piFintypePMF, PMF.mem_support_map_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  simpa using mem_support_piFinPMF hu (Fintype.equivFin ι x)

private lemma queryTree_depth_mono {Q A γ : Type*} {T : QueryTree Q A γ} {d₁ d₂ : ℕ}
    (hd : T.HasDepthAtMost d₁) (hle : d₁ ≤ d₂) : T.HasDepthAtMost d₂ := by
  induction T generalizing d₁ d₂ with
  | leaf _ => trivial
  | query _ _ ih =>
    cases d₁ with
    | zero => exact False.elim hd
    | succ r₁ =>
      cases d₂ with
      | zero => omega
      | succ r₂ => exact fun a ↦ ih a (hd a) (by omega)

private noncomputable def progToVTree {Q A X γ δ : Type} [Fintype A] (a₀ : A)
    (pred : Q → Bool) (base : Q → A) (D : PMF X) :
    OracleProg Q A X γ → ℕ → (γ → ℕ → PMF (QueryTree Q A δ)) → PMF (QueryTree Q A δ)
  | .ret v, q, cont => cont v q
  | .sample next, q, cont => D.bind fun x ↦ progToVTree a₀ pred base D (next x) q cont
  | .query idx next, q, cont =>
    if pred idx then
      match q with
      | 0 => progToVTree a₀ pred base D (next a₀) 0 cont
      | q' + 1 =>
        (piFintypePMF fun a : A ↦ progToVTree a₀ pred base D (next a) q' cont).map
          (QueryTree.query idx)
    else
      progToVTree a₀ pred base D (next (base idx)) q cont

private lemma progToVTree_depth_add {Q A X γ δ : Type} [Fintype A] (a₀ : A)
    (pred : Q → Bool) (base : Q → A) (D : PMF X) (extra : ℕ) (prog : OracleProg Q A X γ) (q : ℕ)
    (cont : γ → ℕ → PMF (QueryTree Q A δ))
    (hcont : ∀ v r, ∀ T ∈ (cont v r).support, T.HasDepthAtMost (r + extra)) :
    ∀ T ∈ (progToVTree a₀ pred base D prog q cont).support, T.HasDepthAtMost (q + extra) := by
  induction prog generalizing q with
  | ret v => exact hcont v q
  | sample next ih =>
    intro T hT
    rw [progToVTree, PMF.mem_support_bind_iff] at hT
    obtain ⟨x, _, hT'⟩ := hT
    exact ih x q T hT'
  | query idx next ih =>
    intro T hT
    unfold progToVTree at hT
    by_cases hc : pred idx = true
    · simp only [hc, ↓reduceIte] at hT
      cases q with
      | zero => exact ih a₀ 0 T hT
      | succ q' =>
        rw [PMF.mem_support_map_iff] at hT
        obtain ⟨br, hbr, rfl⟩ := hT
        rw [show q' + 1 + extra = (q' + extra) + 1 by omega]
        exact fun a ↦ ih a q' (br a) (mem_support_piFintypePMF hbr a)
    · simp only [hc] at hT
      exact ih (base idx) q T hT

private lemma progToVTree_eval {Q A X γ δ : Type} [Fintype A] (a₀ : A)
    (pred : Q → Bool) (base orc : Q → A) (hbase : ∀ idx, pred idx = false → orc idx = base idx)
    (D : PMF X) (prog : OracleProg Q A X γ) (q : ℕ) {post : γ → ℕ → Prop}
    (hq : prog.QueryBudget pred orc q post)
    (cont : γ → ℕ → PMF (QueryTree Q A δ)) (target : γ → PMF δ)
    (hcont : ∀ v r, post v r → (cont v r).map (fun T ↦ T.eval orc) = target v) :
    (progToVTree a₀ pred base D prog q cont).map (fun T ↦ T.eval orc) =
      (prog.eval orc D).bind target := by
  induction prog generalizing q with
  | ret v =>
    simp only [progToVTree, OracleProg.eval_ret, PMF.pure_bind]
    exact hcont v q hq
  | sample next ih =>
    simp only [progToVTree, PMF.map_bind, OracleProg.eval_sample, PMF.bind_bind]
    congr 1; funext x
    exact ih x q (hq x)
  | query idx next ih =>
    unfold progToVTree
    rw [OracleProg.eval_query, OracleProg.queryBudget_query] at *
    by_cases hc : pred idx = true
    · simp only [hc, ↓reduceIte] at hq ⊢
      cases q with
      | zero => exact False.elim hq
      | succ q' =>
        rw [PMF.map_comp]
        have hcomp : ((fun T : QueryTree Q A δ ↦ T.eval orc) ∘ QueryTree.query idx) =
            fun br : A → QueryTree Q A δ ↦ (br (orc idx)).eval orc := by
          funext br; simp
        rw [hcomp, piFintypePMF_map_apply
          (fun a ↦ progToVTree a₀ pred base D (next a) q' cont) (orc idx)
          (fun T : QueryTree Q A δ ↦ T.eval orc)]
        exact ih (orc idx) q' hq
    · have hcf : pred idx = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      rw [← hbase idx hcf]
      exact ih (orc idx) q hq

private noncomputable def runFromVTree {QV AV QP AP X : Type} [Fintype AV] (a₀ : AV)
    (P : OracleProtocol QV AV QP AP X) (pred : QV → Bool) (base : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) :
    ℕ → P.VState → C.State → ℕ → PMF (QueryTree QV AV Bool)
  | idx, sv, sc, q =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      progToVTree a₀ pred base D (P.vSend k sv) q fun resV q' ↦
        (C.respond k sc resV.1).bind fun resP ↦
          runFromVTree a₀ P pred base D C (idx + 1) (P.vRecv k resV.2 resP.1) resP.2 q'
    else
      progToVTree a₀ pred base D (P.vDecide sv) q fun b _ ↦ PMF.pure (QueryTree.leaf b)
termination_by idx => P.rounds - idx

/-- **Verifier adaptive decision-tree simulation**: if `P`'s verifier makes at most `qV` queries
satisfying `pred : QV → Bool` on every oracle `orcV` agreeing with `base` outside `pred`, then for
any fixed prover strategy `C` and distribution `D` there is a single distribution
`ν : PMF (QueryTree QV AV Bool)` supported on trees of depth at most `qV` such that
`P.runAgainst orcV D C = ν.map (fun T ↦ T.eval orcV)` for every such `orcV`. -/
theorem OracleProtocol.exists_verifier_queryTree {QV AV QP AP X : Type} [Finite AV] [Nonempty AV]
    (P : OracleProtocol QV AV QP AP X) (pred : QV → Bool) (base : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) (qV : ℕ)
    (hV : ∀ orcV : QV → AV, (∀ idx, pred idx = false → orcV idx = base idx) →
      P.VerifierQueriesFilteredAtMost pred orcV qV) :
    ∃ ν : PMF (QueryTree QV AV Bool),
      (∀ T ∈ ν.support, T.HasDepthAtMost qV) ∧
        ∀ orcV : QV → AV, (∀ idx, pred idx = false → orcV idx = base idx) →
          P.runAgainst orcV D C = ν.map (fun T ↦ T.eval orcV) := by
  cases nonempty_fintype AV
  let a₀ : AV := Classical.arbitrary AV
  have hdepth : ∀ idx sv sc q T,
      T ∈ (runFromVTree a₀ P pred base D C idx sv sc q).support → T.HasDepthAtMost q := by
    intro idx sv sc q
    induction hrem : P.rounds - idx using Nat.strong_induction_on
      generalizing idx sv sc q with
    | _ _ ih =>
      intro T hT
      rw [runFromVTree] at hT
      by_cases h : idx < P.rounds
      · simp only [h, ↓reduceDIte] at hT
        simpa using progToVTree_depth_add a₀ pred base D 0 (P.vSend ⟨idx, h⟩ sv) q _
          (fun resV q' T' hT' ↦ by
            rw [PMF.mem_support_bind_iff] at hT'
            obtain ⟨resP, _, hT''⟩ := hT'
            simpa using ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ q' rfl T' hT'') T hT
      · simp only [h, ↓reduceDIte] at hT
        simpa using progToVTree_depth_add a₀ pred base D 0 (P.vDecide sv) q _
          (fun b r T' hT' ↦ by rw [PMF.mem_support_pure_iff] at hT'; subst hT'; trivial) T hT
  have heval : ∀ (orcV : QV → AV), (∀ idx, pred idx = false → orcV idx = base idx) →
      ∀ idx sv sc q, P.vQueryFrom pred orcV idx sv q →
        (runFromVTree a₀ P pred base D C idx sv sc q).map (fun T ↦ T.eval orcV) =
          P.runFrom orcV D C idx sv sc := by
    intro orcV hbase idx sv sc q hq
    induction hrem : P.rounds - idx using Nat.strong_induction_on
      generalizing idx sv sc q with
    | _ _ ih =>
      rw [runFromVTree]
      rw [P.vQueryFrom_iff] at hq
      by_cases h : idx < P.rounds
      · simp only [h, ↓reduceDIte] at hq ⊢
        rw [P.runFrom_lt orcV D C h]
        refine progToVTree_eval a₀ pred base orcV hbase D (P.vSend ⟨idx, h⟩ sv) q hq _ _ ?_
        intro resV q' hNext
        rw [PMF.map_bind]
        congr 1; funext resP
        exact ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ q' (hNext resP.1) rfl
      · simp only [h, ↓reduceDIte] at hq ⊢
        rw [P.runFrom_ge orcV D C h]
        refine (progToVTree_eval a₀ pred base orcV hbase D (P.vDecide sv) q hq _ PMF.pure ?_).trans
          (PMF.bind_pure _)
        intro b _ _
        rw [PMF.pure_map, QueryTree.eval_leaf]
  let ν : PMF (QueryTree QV AV Bool) :=
    P.vInit.bind fun sv ↦ C.init.bind fun sc ↦ runFromVTree a₀ P pred base D C 0 sv sc qV
  refine ⟨ν, fun T hT ↦ ?_, fun orcV hbase ↦ ?_⟩
  · simp only [ν, PMF.mem_support_bind_iff] at hT
    obtain ⟨sv, _, sc, _, hT'⟩ := hT
    exact hdepth 0 sv sc qV T hT'
  · simp only [ν, P.runAgainst_eq_bind, PMF.map_bind]
    refine pmf_bind_congr P.vInit fun sv hsv ↦ ?_
    congr 1; funext sc
    exact (heval orcV hbase 0 sv sc qV (hV orcV hbase sv hsv)).symm

private noncomputable def progToPCombTree {Q A X γ δ : Type} [DecidableEq Q] [Fintype A]
    (a₀ : A) (D : PMF X) (qP : ℕ) :
    OracleProg Q A X γ → List (Q × A) → Finset Q →
      (γ → List (Q × A) → Finset Q → PMF (QueryTree Q A δ)) → PMF (QueryTree Q A δ)
  | .ret v, cache, seen, cont => cont v cache seen
  | .sample next, cache, seen, cont =>
    D.bind fun x ↦ progToPCombTree a₀ D qP (next x) cache seen cont
  | .query idx next, cache, seen, cont =>
    match cache.lookup idx with
    | some a => progToPCombTree a₀ D qP (next a) cache seen cont
    | none =>
      if #seen < qP then
        (piFintypePMF fun a : A ↦
          progToPCombTree a₀ D qP (next a) ((idx, a) :: cache) (insert idx seen) cont).map
          (QueryTree.query idx)
      else
        progToPCombTree a₀ D qP (next a₀) cache seen cont

private lemma cache_lookup_notMem {Q A : Type} [DecidableEq Q] {cache : List (Q × A)}
    {seen : Finset Q} (hdom : ∀ idx, idx ∈ seen ↔ (cache.lookup idx).isSome)
    {idx : Q} (hnone : cache.lookup idx = none) : idx ∉ seen := by
  intro hmem
  have := (hdom idx).mp hmem
  simp [hnone] at this

private lemma cache_dom_cons {Q A : Type} [DecidableEq Q] {cache : List (Q × A)}
    {seen : Finset Q} (hdom : ∀ j, j ∈ seen ↔ (cache.lookup j).isSome) (idx : Q) (a : A) :
    ∀ j, j ∈ insert idx seen ↔ (((idx, a) :: cache).lookup j).isSome := by
  intro j
  rw [mem_insert, List.lookup_cons]
  by_cases hj : j = idx
  · subst hj; simp
  · have hbeq : (j == idx) = false := beq_eq_false_iff_ne.mpr hj
    simp [hj, hbeq, hdom j]

private lemma progToPCombTree_depth {Q A X γ δ : Type} [DecidableEq Q] [Fintype A]
    (a₀ : A) (D : PMF X) (qP vRem : ℕ) (prog : OracleProg Q A X γ)
    (cache : List (Q × A)) (seen : Finset Q)
    (hdom : ∀ j, j ∈ seen ↔ (cache.lookup j).isSome)
    (cont : γ → List (Q × A) → Finset Q → PMF (QueryTree Q A δ))
    (hcont : ∀ v c' s', (∀ j, j ∈ s' ↔ (c'.lookup j).isSome) →
      ∀ T ∈ (cont v c' s').support, T.HasDepthAtMost (vRem + (qP - #s'))) :
    ∀ T ∈ (progToPCombTree a₀ D qP prog cache seen cont).support,
      T.HasDepthAtMost (vRem + (qP - #seen)) := by
  induction prog generalizing cache seen with
  | ret v => exact hcont v cache seen hdom
  | sample next ih =>
    intro T hT
    rw [progToPCombTree, PMF.mem_support_bind_iff] at hT
    obtain ⟨x, _, hT'⟩ := hT
    exact ih x cache seen hdom T hT'
  | query idx next ih =>
    intro T hT
    unfold progToPCombTree at hT
    cases hlk : cache.lookup idx with
    | some a =>
      rw [hlk] at hT
      exact ih a cache seen hdom T hT
    | none =>
      rw [hlk] at hT
      by_cases hlt : #seen < qP
      · simp only [hlt, ↓reduceIte, PMF.mem_support_map_iff] at hT
        obtain ⟨br, hbr, rfl⟩ := hT
        have hnot : idx ∉ seen := cache_lookup_notMem hdom hlk
        have hcard : #(insert idx seen) = #seen + 1 := card_insert_of_notMem hnot
        have hrem_eq : vRem + (qP - #seen) = (vRem + (qP - #(insert idx seen))) + 1 := by omega
        rw [hrem_eq]
        exact fun a ↦ ih a ((idx, a) :: cache) (insert idx seen) (cache_dom_cons hdom idx a)
          (br a) (mem_support_piFintypePMF hbr a)
      · simp only [hlt] at hT
        exact ih a₀ cache seen hdom T hT

private lemma distinctQueryPost_card_le {Q A X γ : Type} [DecidableEq Q] (x₀ : X) {orc : Q → A}
    {prog : OracleProg Q A X γ} {seen : Finset Q} {post : γ → Finset Q → Prop} {qP : ℕ}
    (hd : prog.DistinctQueryPost orc seen post)
    (hpost : ∀ v s', post v s' → #s' ≤ qP) : #seen ≤ qP := by
  induction prog generalizing seen with
  | ret v => exact hpost v seen hd
  | query idx next ih => exact (card_le_card (subset_insert idx seen)).trans (ih (orc idx) hd)
  | sample next ih => exact ih x₀ (hd x₀)

private lemma progToPCombTree_eval {Q A X γ δ : Type} [DecidableEq Q] [Fintype A]
    (a₀ : A) (orc : Q → A) (D : PMF X) (qP : ℕ) (prog : OracleProg Q A X γ)
    (cache : List (Q × A)) (seen : Finset Q)
    (hdom : ∀ j, j ∈ seen ↔ (cache.lookup j).isSome)
    (hcache : ∀ j a, cache.lookup j = some a → orc j = a)
    {post : γ → Finset Q → Prop} (hd : prog.DistinctQueryPost orc seen post)
    (hbound : ∀ v s', post v s' → #s' ≤ qP)
    (cont : γ → List (Q × A) → Finset Q → PMF (QueryTree Q A δ))
    (target : γ → PMF δ)
    (hcont : ∀ v c' s',
      (∀ j, j ∈ s' ↔ (c'.lookup j).isSome) →
      (∀ j a, c'.lookup j = some a → orc j = a) →
      post v s' → (cont v c' s').map (fun T ↦ T.eval orc) = target v) :
    (progToPCombTree a₀ D qP prog cache seen cont).map (fun T ↦ T.eval orc) =
      (prog.eval orc D).bind target := by
  obtain ⟨x₀, _⟩ := D.support_nonempty
  induction prog generalizing cache seen with
  | ret v =>
    simp only [progToPCombTree, OracleProg.eval_ret, PMF.pure_bind]
    exact hcont v cache seen hdom hcache hd
  | sample next ih =>
    simp only [progToPCombTree, PMF.map_bind, OracleProg.eval_sample, PMF.bind_bind]
    congr 1; funext x
    exact ih x cache seen hdom hcache (hd x)
  | query idx next ih =>
    unfold progToPCombTree
    rw [OracleProg.eval_query]
    rw [OracleProg.distinctQueryPost_query] at hd
    cases hlk : cache.lookup idx with
    | some a =>
      dsimp only
      have ha : orc idx = a := hcache idx a hlk
      have hins : insert idx seen = seen := insert_eq_of_mem ((hdom idx).mpr (by simp [hlk]))
      rw [hins] at hd
      rw [← ha]
      exact ih (orc idx) cache seen hdom hcache hd
    | none =>
      dsimp only
      have hnot : idx ∉ seen := cache_lookup_notMem hdom hlk
      have hle : #(insert idx seen) ≤ qP := distinctQueryPost_card_le x₀ hd hbound
      have hlt : #seen < qP := by rw [card_insert_of_notMem hnot] at hle; omega
      simp only [hlt, ↓reduceIte, PMF.map_comp]
      have hcomp : ((fun T : QueryTree Q A δ ↦ T.eval orc) ∘ QueryTree.query idx) =
          fun br : A → QueryTree Q A δ ↦ (br (orc idx)).eval orc := by
        funext br; simp
      rw [hcomp, piFintypePMF_map_apply _ (orc idx) (fun T : QueryTree Q A δ ↦ T.eval orc)]
      refine ih (orc idx) ((idx, orc idx) :: cache) (insert idx seen)
        (cache_dom_cons hdom idx (orc idx)) ?_ hd
      intro j a hja
      rw [List.lookup_cons] at hja
      by_cases hj : j = idx
      · subst hj; simpa using hja
      · have hbeq : (j == idx) = false := beq_eq_false_iff_ne.mpr hj
        simp only [hbeq] at hja
        exact hcache j a hja

private noncomputable def runFromCombTree {Q A X : Type} [DecidableEq Q] [Fintype A]
    (a₀ : A) (P : OracleProtocol Q A Q A X) (D : PMF X) (qP : ℕ) :
    ℕ → P.VState → P.PState → ℕ → List (Q × A) → Finset Q → PMF (QueryTree Q A Bool)
  | idx, sv, sp, vRem, cache, seen =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      progToVTree a₀ (fun _ ↦ true) (fun _ ↦ a₀) D (P.vSend k sv) vRem fun resV vRem' ↦
        progToPCombTree a₀ D qP (P.pRespond k sp resV.1) cache seen fun resP cache' seen' ↦
          runFromCombTree a₀ P D qP (idx + 1) (P.vRecv k resV.2 resP.1) resP.2
            vRem' cache' seen'
    else
      progToVTree a₀ (fun _ ↦ true) (fun _ ↦ a₀) D (P.vDecide sv) vRem
        fun b _ ↦ PMF.pure (QueryTree.leaf b)
termination_by idx => P.rounds - idx

private lemma pDistinctFrom_card_le {Q A X : Type} [DecidableEq Q] (x₀ : X)
    (P : OracleProtocol Q A Q A X) (orc : Q → A) (qP : ℕ) :
    ∀ idx sv sp seen, P.pDistinctFrom orc orc qP idx sv sp seen → #seen ≤ qP := by
  intro idx sv sp seen hd
  have hfo : ∀ {γ : Type} (prog : OracleProg Q A X γ) (post : γ → Prop),
      prog.ForallOutcomes orc post → ∃ v, post v := by
    intro γ prog post hp
    induction prog with
    | ret v => exact ⟨v, hp⟩
    | query idx next ih => exact ih (orc idx) hp
    | sample _ ih => exact ih x₀ (hp x₀)
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv sp seen with
  | _ _ ih =>
    rw [P.pDistinctFrom_iff] at hd
    by_cases h : idx < P.rounds
    · simp only [h, ↓reduceDIte] at hd
      obtain ⟨resV, hres⟩ := hfo _ _ hd
      exact distinctQueryPost_card_le x₀ hres fun resP s' hp ↦
        ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ s' hp rfl
    · simpa [h] using hd

/-- **Combined verifier + honest-prover adaptive decision-tree simulation**
(`hamming_weight.tex:333-345, 405-413`): if on every oracle `orc : Q → A` the verifier makes at
most `qV` queries and the designated honest prover queries at most `qP` distinct coordinates, then
there is a single distribution `ν : PMF (QueryTree Q A Bool)` supported on deterministic decision
trees of depth at most `qV + qP` such that for every `orc : Q → A`,
`P.runAgainst orc D (P.honestStrategy orc D) = ν.map (fun T ↦ T.eval orc)`. -/
theorem OracleProtocol.exists_combined_queryTree {Q A X : Type} [DecidableEq Q] [Finite A]
    [Nonempty A] (P : OracleProtocol Q A Q A X) (D : PMF X) (qV qP : ℕ)
    (hV : ∀ orc : Q → A, P.VerifierQueriesAtMost orc qV)
    (hP : ∀ orc : Q → A, P.ProverDistinctQueriesAtMost orc orc qP) :
    ∃ ν : PMF (QueryTree Q A Bool),
      (∀ T ∈ ν.support, T.HasDepthAtMost (qV + qP)) ∧
        ∀ orc : Q → A,
          P.runAgainst orc D (P.honestStrategy orc D) = ν.map (fun T ↦ T.eval orc) := by
  cases nonempty_fintype A
  let a₀ : A := Classical.arbitrary A
  obtain ⟨x₀, _⟩ := D.support_nonempty
  have hdepth : ∀ idx sv sp vRem cache seen,
      (∀ j, j ∈ seen ↔ (cache.lookup j).isSome) →
      ∀ T ∈ (runFromCombTree a₀ P D qP idx sv sp vRem cache seen).support,
        T.HasDepthAtMost (vRem + (qP - #seen)) := by
    intro idx sv sp vRem cache seen hdom
    induction hrem : P.rounds - idx using Nat.strong_induction_on
      generalizing idx sv sp vRem cache seen with
    | _ _ ih =>
      intro T hT
      rw [runFromCombTree] at hT
      by_cases h : idx < P.rounds
      · simp only [h, ↓reduceDIte] at hT
        exact progToVTree_depth_add a₀ (fun _ ↦ true) (fun _ ↦ a₀) D (qP - #seen)
          (P.vSend ⟨idx, h⟩ sv) vRem _
          (fun resV vRem' T' hT' ↦
            progToPCombTree_depth a₀ D qP vRem' (P.pRespond ⟨idx, h⟩ sp resV.1)
              cache seen hdom _ (fun resP c' s' hd' T'' hT'' ↦
                ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ vRem' c' s' hd' rfl T'' hT'')
              T' hT') T hT
      · simp only [h, ↓reduceDIte] at hT
        exact progToVTree_depth_add a₀ (fun _ ↦ true) (fun _ ↦ a₀) D (qP - #seen)
          (P.vDecide sv) vRem _
          (fun b r T' hT' ↦ by rw [PMF.mem_support_pure_iff] at hT'; subst hT'; trivial) T hT
  have heval : ∀ (orc : Q → A) idx sv sp vRem cache seen,
      (∀ j, j ∈ seen ↔ (cache.lookup j).isSome) →
      (∀ j a, cache.lookup j = some a → orc j = a) →
      P.vQueryFrom (fun _ ↦ true) orc idx sv vRem →
      P.pDistinctFrom orc orc qP idx sv sp seen →
      (runFromCombTree a₀ P D qP idx sv sp vRem cache seen).map (fun T ↦ T.eval orc) =
        P.runFrom orc D (P.honestStrategy orc D) idx sv sp := by
    intro orc idx sv sp vRem cache seen hdom hcache hv hp
    induction hrem : P.rounds - idx using Nat.strong_induction_on
      generalizing idx sv sp vRem cache seen with
    | _ _ ih =>
      rw [runFromCombTree]
      rw [P.vQueryFrom_iff] at hv
      rw [P.pDistinctFrom_iff] at hp
      by_cases h : idx < P.rounds
      · simp only [h, ↓reduceDIte] at hv hp ⊢
        refine (?_ : _ = _).trans (P.runFrom_lt orc D (P.honestStrategy orc D) h sv sp).symm
        have hjoint : ∀ {γ : Type} (p : OracleProg Q A X γ) (r : ℕ)
            (P₁ : γ → ℕ → Prop) (P₂ : γ → Prop),
            p.QueryBudget (fun _ ↦ true) orc r P₁ → p.ForallOutcomes orc P₂ →
            p.QueryBudget (fun _ ↦ true) orc r (fun v r' ↦ P₁ v r' ∧ P₂ v) := by
          intro γ p r P₁ P₂ h1 h2
          induction p generalizing r with
          | ret v => exact ⟨h1, h2⟩
          | query q next ihq =>
            simp only [OracleProg.queryBudget_query, ↓reduceIte] at h1 ⊢
            cases r with
            | zero => exact False.elim h1
            | succ r' => exact ihq (orc q) r' h1 h2
          | sample next ihs => exact fun x ↦ ihs x r (h1 x) (h2 x)
        refine progToVTree_eval a₀ (fun _ ↦ true) (fun _ ↦ a₀) orc (by simp) D
          (P.vSend ⟨idx, h⟩ sv) vRem (hjoint _ _ _ _ hv hp) _ _ ?_
        rintro resV vRem' ⟨hvNext, hpResp⟩
        refine progToPCombTree_eval a₀ orc D qP (P.pRespond ⟨idx, h⟩ sp resV.1)
          cache seen hdom hcache hpResp
          (fun resP s' hpd ↦ pDistinctFrom_card_le x₀ P orc qP (idx + 1) _ _ s' hpd)
          _ _ ?_
        intro resP cache' seen' hdom' hcache' hpNext
        exact ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ vRem' cache' seen'
          hdom' hcache' (hvNext resP.1) hpNext rfl
      · simp only [h, ↓reduceDIte] at hv ⊢
        refine ((progToVTree_eval a₀ (fun _ ↦ true) (fun _ ↦ a₀) orc (by simp) D
          (P.vDecide sv) vRem hv _ PMF.pure ?_).trans (PMF.bind_pure _)).trans
          (P.runFrom_ge orc D (P.honestStrategy orc D) h sv sp).symm
        intro b _ _
        rw [PMF.pure_map, QueryTree.eval_leaf]
  let ν : PMF (QueryTree Q A Bool) :=
    P.vInit.bind fun sv ↦ P.pInit.bind fun sp ↦ runFromCombTree a₀ P D qP 0 sv sp qV [] ∅
  refine ⟨ν, fun T hT ↦ ?_, fun orc ↦ ?_⟩
  · simp only [ν, PMF.mem_support_bind_iff] at hT
    obtain ⟨sv, _, sp, _, hT'⟩ := hT
    simpa using hdepth 0 sv sp qV [] ∅ (by simp) T hT'
  · simp only [ν, P.runAgainst_honestStrategy_eq_bind, PMF.map_bind]
    refine pmf_bind_congr P.vInit fun sv hsv ↦ ?_
    refine pmf_bind_congr P.pInit fun sp hsp ↦ ?_
    exact (heval orc 0 sv sp qV [] ∅ (by simp) (by simp)
      (hV orc sv hsv) (hP orc sv hsv sp hsp)).symm

/-- Pull back a decision tree `T : QueryTree Q A γ` along a coordinate-wise oracle family
`mkOrc : (Q' → A') → (Q → A)`. -/
def queryTree_pullback {Q A Q' A' γ : Type} (locate : Q → Option Q') (decode : Q → A' → A)
    (fixed : Q → A) : QueryTree Q A γ → QueryTree Q' A' γ
  | .leaf out => .leaf out
  | .query q next =>
    match locate q with
    | none => queryTree_pullback locate decode fixed (next (fixed q))
    | some i => .query i fun a' ↦ queryTree_pullback locate decode fixed (next (decode q a'))

/-- `queryTree_pullback` preserves `HasDepthAtMost`. -/
theorem queryTree_pullback_depth {Q A Q' A' γ : Type} (locate : Q → Option Q')
    (decode : Q → A' → A) (fixed : Q → A) (T : QueryTree Q A γ) {d : ℕ}
    (hT : T.HasDepthAtMost d) :
    (queryTree_pullback locate decode fixed T).HasDepthAtMost d := by
  induction T generalizing d with
  | leaf _ => trivial
  | query q next ih =>
    cases d with
    | zero => exact False.elim hT
    | succ d' =>
      rw [queryTree_pullback]
      cases locate q with
      | none => exact queryTree_depth_mono (ih (fixed q) (hT (fixed q))) (Nat.le_succ d')
      | some i => exact fun a' ↦ ih (decode q a') (hT (decode q a'))

/-- `queryTree_pullback` evaluates identically to `T.eval (mkOrc z)`. -/
theorem queryTree_pullback_eval {Q A Q' A' γ : Type} (locate : Q → Option Q')
    (decode : Q → A' → A) (fixed : Q → A) (mkOrc : (Q' → A') → Q → A)
    (hnone : ∀ z q, locate q = none → mkOrc z q = fixed q)
    (hsome : ∀ z q i, locate q = some i → mkOrc z q = decode q (z i))
    (T : QueryTree Q A γ) (z : Q' → A') :
    (queryTree_pullback locate decode fixed T).eval z = T.eval (mkOrc z) := by
  induction T with
  | leaf _ => simp [queryTree_pullback]
  | query q next ih =>
    rw [queryTree_pullback, QueryTree.eval_query]
    cases hlk : locate q with
    | none => simp only [hnone z q hlk, ih]
    | some i => simp only [QueryTree.eval_query, hsome z q i hlk, ih]

/-- For any `ν : PMF (QueryTree Q A Bool)` simulating `run`, the expected acceptance probability
under `μ : PMF (Q → A)` equals `((ν.bind fun T ↦ μ.map T.eval).toOuterMeasure {true}).toReal`. -/
theorem mix_acceptProb_eq_queryTree {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]
    (μ : PMF (Q → A)) (ν : PMF (QueryTree Q A Bool)) (run : (Q → A) → PMF Bool)
    (hsim : ∀ orc : Q → A, run orc = ν.map (fun T ↦ T.eval orc)) :
    ∑ orc : Q → A, (μ orc).toReal * ((run orc) true).toReal =
      ((ν.bind fun T ↦ μ.map T.eval).toOuterMeasure {true}).toReal := by
  have hlhs : ((μ.bind run) true).toReal =
      ∑ orc : Q → A, (μ orc).toReal * ((run orc) true).toReal := by
    rw [PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x) ((run x).apply_ne_top _)]
    exact sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  rw [← hlhs, pmf_bool_true_eq_outerMeasure]
  congr 2
  have h1 : μ.bind run = μ.bind (fun orc ↦ ν.bind fun T ↦ PMF.pure (T.eval orc)) := by
    congr 1; funext orc; rw [hsim orc]; rfl
  rw [h1, PMF.bind_comm]
  rfl

end Papers.arxiv_2609_32007
