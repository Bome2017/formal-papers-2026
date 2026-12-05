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

public import Papers.arxiv_2609_32007.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card

/-!
# Interactive Proof of Proximity Execution Model (`arXiv:2609.32007`, Section 2.2)

This module formalizes the designated-honest-prover tolerant Interactive Proof of Proximity (IPP)
execution model of Couteau, Melissaris, and Paris (`arXiv:2609.32007`, Section 2.2 `prelims.tex`
and Section 4 `unified-4-5.tex`).

## Main definitions

* `OracleProg`, `CheatingProver`, `OracleProtocol`: executable multi-round interactive oracle
  protocols with adaptive oracle queries, adaptive black-box sampling calls, binary-string
  messages, designated honest prover, computationally unbounded adaptive randomized cheating
  provers, and pathwise worst-case query, distinct-query, sample, communication, and round
  complexity predicates (`prelims.tex:42-111`, `unified-4-5.tex:35-36`).
* `IsTolerantIPP`, `toleranceGap`, `IsNonTolerantIPP`, `HasPerfectCompleteness`,
  `IsPropertyTester`, `IsDoublySublinear`: Definition 2.2 (`\label{def:tolerant-ipp}`,
  `prelims.tex:52-111`).
* `IsHWIPPWithErrors`, `IsHWIPP`, `IsBlackBoxDWHWIPPWithErrors`, `IsBlackBoxDWHWIPP`,
  `IsGrayBoxDWHWIPPWithErrors`, `IsGrayBoxDWHWIPP`: concrete tolerant IPP specifications for
  Sections 3 and 4.1.

## Main results

* `OracleProtocol.runAgainst_mapOracles`, `OracleProtocol.honestAcceptProb_mapOracles`,
  `OracleProtocol.mapOracles_complexity`: exact soundness, completeness, and complexity transfer
  under oracle-interface pullbacks (used in Lemma 4.9 and gray-box reductions).
-/

public section

namespace Papers.arxiv_2609_32007

open Finset Filter PaperLib PaperLib.Probability
open scoped Asymptotics ENNReal

/-! ### Adaptive oracle and black-box sampling computations -/

/-- A single-phase adaptive oracle and black-box sampling computation making index queries in `Q`
(receiving answers in `A`) and black-box sampling calls returning fresh independent draws from an
unknown distribution over `X`, terminating with a value in `γ`. -/
inductive OracleProg (Q A X γ : Type) : Type
  /-- Terminate and return `val`. -/
  | ret (val : γ) : OracleProg Q A X γ
  /-- Query the oracle at `q : Q` and branch on the returned answer in `A`. -/
  | query (q : Q) (next : A → OracleProg Q A X γ) : OracleProg Q A X γ
  /-- Draw a fresh independent black-box sample `x ~ D` and continue with `next x`. -/
  | sample (next : X → OracleProg Q A X γ) : OracleProg Q A X γ

/-- Monadic sequencing of adaptive oracle programs. -/
@[expose]
def OracleProg.andThen {Q A X γ δ : Type} :
    OracleProg Q A X γ → (γ → OracleProg Q A X δ) → OracleProg Q A X δ
  | .ret v, k => k v
  | .query q next, k => .query q fun a ↦ (next a).andThen k
  | .sample next, k => .sample fun x ↦ (next x).andThen k

@[simp]
theorem OracleProg.ret_andThen {Q A X γ δ : Type} (v : γ) (k : γ → OracleProg Q A X δ) :
    (OracleProg.ret v : OracleProg Q A X γ).andThen k = k v := rfl

@[simp]
theorem OracleProg.query_andThen {Q A X γ δ : Type} (q : Q)
    (next : A → OracleProg Q A X γ) (k : γ → OracleProg Q A X δ) :
    (OracleProg.query q next).andThen k = .query q (fun a ↦ (next a).andThen k) := rfl

@[simp]
theorem OracleProg.sample_andThen {Q A X γ δ : Type}
    (next : X → OracleProg Q A X γ) (k : γ → OracleProg Q A X δ) :
    (OracleProg.sample next).andThen k = .sample (fun x ↦ (next x).andThen k) := rfl

/-- Execute an `OracleProg` against deterministic oracle `orc : Q → A` and sampling distribution
`D : PMF X`. -/
@[expose]
noncomputable def OracleProg.eval {Q A X γ : Type} (orc : Q → A) (D : PMF X) :
    OracleProg Q A X γ → PMF γ
  | .ret v => PMF.pure v
  | .query q next => (next (orc q)).eval orc D
  | .sample next => D.bind fun x ↦ (next x).eval orc D

@[simp]
theorem OracleProg.eval_ret {Q A X γ : Type} (orc : Q → A) (D : PMF X) (v : γ) :
    (OracleProg.ret v : OracleProg Q A X γ).eval orc D = PMF.pure v := by
  unfold eval; rfl

@[simp]
theorem OracleProg.eval_query {Q A X γ : Type} (orc : Q → A) (D : PMF X) (q : Q)
    (next : A → OracleProg Q A X γ) :
    (OracleProg.query q next).eval orc D = (next (orc q)).eval orc D := by
  rw [eval]

@[simp]
theorem OracleProg.eval_sample {Q A X γ : Type} (orc : Q → A) (D : PMF X)
    (next : X → OracleProg Q A X γ) :
    (OracleProg.sample next).eval orc D = D.bind fun x ↦ (next x).eval orc D := by
  rw [eval]

/-- Draw `m` fresh independent black-box samples from `D` and return them as `Fin m → X`. -/
@[expose]
def OracleProg.drawSamples {Q A X : Type} : ∀ m : ℕ, OracleProg Q A X (Fin m → X)
  | 0 => .ret Fin.elim0
  | m + 1 => (drawSamples m).andThen fun h ↦ .sample fun x ↦ .ret (Fin.snoc h x)

/-- Query the oracle on every entry of `pts : Fin m → Q` and return the answers `Fin m → A`. -/
@[expose]
def OracleProg.queryVec {Q A X : Type} : ∀ {m : ℕ}, (Fin m → Q) → OracleProg Q A X (Fin m → A)
  | 0, _ => .ret Fin.elim0
  | _ + 1, pts =>
    (queryVec (Fin.init pts)).andThen fun h ↦
      .query (pts (Fin.last _)) fun a ↦ .ret (Fin.snoc h a)

/-- `eval` distributes over `andThen`. -/
theorem OracleProg.eval_andThen {Q A X γ δ : Type} (orc : Q → A) (D : PMF X)
    (prog : OracleProg Q A X γ) (k : γ → OracleProg Q A X δ) :
    (prog.andThen k).eval orc D = (prog.eval orc D).bind fun v ↦ (k v).eval orc D := by
  induction prog with
  | ret v => simp [andThen]
  | query q next ih => simp [andThen, ih]
  | sample next ih => simp [andThen, ih, PMF.bind_bind]

/-- Evaluating `drawSamples m` produces exact distribution `iidSamples D m`. -/
@[simp]
theorem OracleProg.eval_drawSamples {Q A X : Type} (orc : Q → A) (D : PMF X) (m : ℕ) :
    (OracleProg.drawSamples (Q := Q) (A := A) m).eval orc D = iidSamples D m := by
  induction m with
  | zero => simp [drawSamples]
  | succ m ih =>
    simp only [drawSamples, eval_andThen, ih, eval_sample, eval_ret, iidSamples_succ]
    rfl

/-- Evaluating `queryVec pts` deterministically returns `fun j ↦ orc (pts j)`. -/
@[simp]
theorem OracleProg.eval_queryVec {Q A X : Type} (orc : Q → A) (D : PMF X) {m : ℕ}
    (pts : Fin m → Q) :
    (OracleProg.queryVec (X := X) pts).eval orc D = PMF.pure (fun j ↦ orc (pts j)) := by
  induction m with
  | zero =>
    simp only [queryVec, eval_ret]
    congr 1; exact Subsingleton.elim _ _
  | succ m ih =>
    simp only [queryVec, eval_andThen, ih, PMF.pure_bind, eval_query, eval_ret]
    exact congrArg PMF.pure (Fin.snoc_init_self (fun j ↦ orc (pts j)))

/-- Continuation-passing worst-case sample budget along `prog` on oracle `orc`. -/
@[expose]
def OracleProg.SampleBudget {Q A X γ : Type} (orc : Q → A) :
    OracleProg Q A X γ → ℕ → (γ → ℕ → Prop) → Prop
  | .ret v, s, post => post v s
  | .query q next, s, post => (next (orc q)).SampleBudget orc s post
  | .sample _, 0, _ => False
  | .sample next, s + 1, post => ∀ x : X, (next x).SampleBudget orc s post

/-- Continuation-passing worst-case query budget filtered by `pred : Q → Bool` on `orc`. -/
@[expose]
def OracleProg.QueryBudget {Q A X γ : Type} (pred : Q → Bool) (orc : Q → A) :
    OracleProg Q A X γ → ℕ → (γ → ℕ → Prop) → Prop
  | .ret v, q, post => post v q
  | .query idx next, q, post =>
    if pred idx then
      match q with
      | 0 => False
      | q' + 1 => (next (orc idx)).QueryBudget pred orc q' post
    else (next (orc idx)).QueryBudget pred orc q post
  | .sample next, q, post => ∀ x : X, (next x).QueryBudget pred orc q post

/-- Continuation-passing accumulator of distinct queried indices along `prog` on `orc`. -/
@[expose]
def OracleProg.DistinctQueryPost {Q A X γ : Type} [DecidableEq Q] (orc : Q → A) :
    OracleProg Q A X γ → Finset Q → (γ → Finset Q → Prop) → Prop
  | .ret v, seen, post => post v seen
  | .query idx next, seen, post => (next (orc idx)).DistinctQueryPost orc (insert idx seen) post
  | .sample next, seen, post => ∀ x : X, (next x).DistinctQueryPost orc seen post

/-- Universal pathwise postcondition (over all sample draws) on oracle `orc`. -/
@[expose]
def OracleProg.ForallOutcomes {Q A X γ : Type} (orc : Q → A) :
    OracleProg Q A X γ → (γ → Prop) → Prop
  | .ret v, post => post v
  | .query idx next, post => (next (orc idx)).ForallOutcomes orc post
  | .sample next, post => ∀ x : X, (next x).ForallOutcomes orc post

@[simp]
theorem OracleProg.sampleBudget_ret {Q A X γ : Type} (orc : Q → A) (v : γ) (s : ℕ)
    (post : γ → ℕ → Prop) :
    (OracleProg.ret v : OracleProg Q A X γ).SampleBudget orc s post = post v s := rfl

@[simp]
theorem OracleProg.sampleBudget_query {Q A X γ : Type} (orc : Q → A) (q : Q)
    (next : A → OracleProg Q A X γ) (s : ℕ) (post : γ → ℕ → Prop) :
    (OracleProg.query q next).SampleBudget orc s post = (next (orc q)).SampleBudget orc s post :=
  rfl

@[simp]
theorem OracleProg.sampleBudget_sample_zero {Q A X γ : Type} (orc : Q → A)
    (next : X → OracleProg Q A X γ) (post : γ → ℕ → Prop) :
    (OracleProg.sample next).SampleBudget orc 0 post = False := rfl

@[simp]
theorem OracleProg.sampleBudget_sample_succ {Q A X γ : Type} (orc : Q → A)
    (next : X → OracleProg Q A X γ) (s : ℕ) (post : γ → ℕ → Prop) :
    (OracleProg.sample next).SampleBudget orc (s + 1) post =
      ∀ x : X, (next x).SampleBudget orc s post := rfl

@[simp]
theorem OracleProg.queryBudget_ret {Q A X γ : Type} (pred : Q → Bool) (orc : Q → A) (v : γ)
    (q : ℕ) (post : γ → ℕ → Prop) :
    (OracleProg.ret v : OracleProg Q A X γ).QueryBudget pred orc q post = post v q := rfl

theorem OracleProg.queryBudget_query {Q A X γ : Type} (pred : Q → Bool) (orc : Q → A) (idx : Q)
    (next : A → OracleProg Q A X γ) (q : ℕ) (post : γ → ℕ → Prop) :
    (OracleProg.query idx next).QueryBudget pred orc q post =
      if pred idx then
        match q with
        | 0 => False
        | q' + 1 => (next (orc idx)).QueryBudget pred orc q' post
      else (next (orc idx)).QueryBudget pred orc q post := rfl

@[simp]
theorem OracleProg.queryBudget_sample {Q A X γ : Type} (pred : Q → Bool) (orc : Q → A)
    (next : X → OracleProg Q A X γ) (q : ℕ) (post : γ → ℕ → Prop) :
    (OracleProg.sample next).QueryBudget pred orc q post =
      ∀ x : X, (next x).QueryBudget pred orc q post := rfl

@[simp]
theorem OracleProg.distinctQueryPost_ret {Q A X γ : Type} [DecidableEq Q] (orc : Q → A) (v : γ)
    (seen : Finset Q) (post : γ → Finset Q → Prop) :
    (OracleProg.ret v : OracleProg Q A X γ).DistinctQueryPost orc seen post = post v seen := rfl

@[simp]
theorem OracleProg.distinctQueryPost_query {Q A X γ : Type} [DecidableEq Q] (orc : Q → A)
    (idx : Q) (next : A → OracleProg Q A X γ) (seen : Finset Q) (post : γ → Finset Q → Prop) :
    (OracleProg.query idx next).DistinctQueryPost orc seen post =
      (next (orc idx)).DistinctQueryPost orc (insert idx seen) post := rfl

@[simp]
theorem OracleProg.distinctQueryPost_sample {Q A X γ : Type} [DecidableEq Q] (orc : Q → A)
    (next : X → OracleProg Q A X γ) (seen : Finset Q) (post : γ → Finset Q → Prop) :
    (OracleProg.sample next).DistinctQueryPost orc seen post =
      ∀ x : X, (next x).DistinctQueryPost orc seen post := rfl

@[simp]
theorem OracleProg.forallOutcomes_ret {Q A X γ : Type} (orc : Q → A) (v : γ) (post : γ → Prop) :
    (OracleProg.ret v : OracleProg Q A X γ).ForallOutcomes orc post = post v := rfl

@[simp]
theorem OracleProg.forallOutcomes_query {Q A X γ : Type} (orc : Q → A) (idx : Q)
    (next : A → OracleProg Q A X γ) (post : γ → Prop) :
    (OracleProg.query idx next).ForallOutcomes orc post =
      (next (orc idx)).ForallOutcomes orc post := rfl

@[simp]
theorem OracleProg.forallOutcomes_sample {Q A X γ : Type} (orc : Q → A)
    (next : X → OracleProg Q A X γ) (post : γ → Prop) :
    (OracleProg.sample next).ForallOutcomes orc post =
      ∀ x : X, (next x).ForallOutcomes orc post := rfl

/-- Monotonicity of `ForallOutcomes` in the postcondition. -/
theorem OracleProg.ForallOutcomes.mono {Q A X γ : Type} {orc : Q → A}
    {prog : OracleProg Q A X γ} {P₁ P₂ : γ → Prop}
    (h : prog.ForallOutcomes orc P₁) (hP : ∀ v, P₁ v → P₂ v) :
    prog.ForallOutcomes orc P₂ := by
  induction prog with
  | ret v => exact hP v h
  | query idx next ih => exact ih (orc idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- Monotonicity of `DistinctQueryPost` in the postcondition. -/
theorem OracleProg.DistinctQueryPost.mono {Q A X γ : Type} [DecidableEq Q] {orc : Q → A}
    {prog : OracleProg Q A X γ} {seen : Finset Q} {P₁ P₂ : γ → Finset Q → Prop}
    (h : prog.DistinctQueryPost orc seen P₁) (hP : ∀ v s', P₁ v s' → P₂ v s') :
    prog.DistinctQueryPost orc seen P₂ := by
  induction prog generalizing seen with
  | ret v => exact hP v seen h
  | query idx next ih => exact ih (orc idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- Every outcome in `(prog.eval orc D).support` satisfies any `ForallOutcomes` postcondition. -/
theorem OracleProg.forallOutcomes_mem_support {Q A X γ : Type} {orc : Q → A} {D : PMF X}
    {prog : OracleProg Q A X γ} {post : γ → Prop} (h : prog.ForallOutcomes orc post)
    {v : γ} (hv : v ∈ (prog.eval orc D).support) : post v := by
  induction prog with
  | ret u =>
    rw [eval_ret, PMF.mem_support_pure_iff] at hv
    subst hv; exact h
  | query idx next ih => exact ih (orc idx) h hv
  | sample next ih =>
    rw [eval_sample, PMF.mem_support_bind_iff] at hv
    obtain ⟨x, _, hv'⟩ := hv
    exact ih x (h x) hv'

/-- Monotonicity alias `OracleProg.forallOutcomes_mono`. -/
theorem OracleProg.forallOutcomes_mono {Q A X γ : Type} {orc : Q → A}
    {prog : OracleProg Q A X γ} {P₁ P₂ : γ → Prop}
    (h : prog.ForallOutcomes orc P₁) (hP : ∀ v, P₁ v → P₂ v) :
    prog.ForallOutcomes orc P₂ :=
  h.mono hP

/-- Universal validity of `ForallOutcomes` when `post` holds for all outcomes. -/
theorem OracleProg.forallOutcomes_true {Q A X γ : Type} (orc : Q → A)
    (prog : OracleProg Q A X γ) {post : γ → Prop} (hpost : ∀ v, post v) :
    prog.ForallOutcomes orc post := by
  induction prog with
  | ret v => exact hpost v
  | query idx next ih => exact ih (orc idx)
  | sample next ih => exact fun x ↦ ih x

/-- Sequencing rule for `ForallOutcomes` on `andThen`. -/
theorem OracleProg.forallOutcomes_andThen {Q A X γ δ : Type} {orc : Q → A}
    {prog : OracleProg Q A X γ} {k : γ → OracleProg Q A X δ} {post : δ → Prop}
    (h : prog.ForallOutcomes orc fun v ↦ (k v).ForallOutcomes orc post) :
    (prog.andThen k).ForallOutcomes orc post := by
  induction prog with
  | ret v => exact h
  | query idx next ih => exact ih (orc idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- `drawSamples m` satisfies `post` for every sample vector. -/
theorem OracleProg.forallOutcomes_drawSamples {Q A X : Type} (orc : Q → A) (m : ℕ)
    {post : (Fin m → X) → Prop} (hpost : ∀ v, post v) :
    (OracleProg.drawSamples (Q := Q) (A := A) m).ForallOutcomes orc post := by
  induction m with
  | zero => exact hpost Fin.elim0
  | succ m ih => exact forallOutcomes_andThen (ih fun h x ↦ hpost (Fin.snoc h x))

/-- `queryVec pts` satisfies `post (fun j ↦ orc (pts j))`. -/
theorem OracleProg.forallOutcomes_queryVec {Q A X : Type} (orc : Q → A) :
    ∀ {m : ℕ} (pts : Fin m → Q) {post : (Fin m → A) → Prop},
      post (fun j ↦ orc (pts j)) → (OracleProg.queryVec (X := X) pts).ForallOutcomes orc post
  | 0, pts, _, hpost => by
    have h0 : (fun j : Fin 0 ↦ orc (pts j)) = Fin.elim0 := Subsingleton.elim _ _
    rwa [h0] at hpost
  | m + 1, pts, post, hpost => by
    refine forallOutcomes_andThen (forallOutcomes_queryVec orc (Fin.init pts) ?_)
    change post (Fin.snoc (Fin.init fun j ↦ orc (pts j)) (orc (pts (Fin.last m))))
    rwa [Fin.snoc_init_self (fun j ↦ orc (pts j))]

/-- Monotonicity of `SampleBudget` in budget and continuation. -/
theorem OracleProg.SampleBudget.mono {Q A X γ : Type} {orc : Q → A}
    {prog : OracleProg Q A X γ} {s s' : ℕ} {post post' : γ → ℕ → Prop}
    (h : prog.SampleBudget orc s post) (hs : s ≤ s')
    (hpost : ∀ v r r', post v r → r ≤ r' → post' v r') :
    prog.SampleBudget orc s' post' := by
  induction prog generalizing s s' with
  | ret v => exact hpost v s s' h hs
  | query idx next ih => exact ih (orc idx) h hs
  | sample next ih =>
    cases s with
    | zero => exact False.elim h
    | succ s =>
      cases s' with
      | zero => omega
      | succ s' => exact fun x ↦ ih x (h x) (by omega)

/-- Monotonicity of `QueryBudget` in budget and continuation. -/
theorem OracleProg.QueryBudget.mono {Q A X γ : Type} {pred : Q → Bool} {orc : Q → A}
    {prog : OracleProg Q A X γ} {q q' : ℕ} {post post' : γ → ℕ → Prop}
    (h : prog.QueryBudget pred orc q post) (hq : q ≤ q')
    (hpost : ∀ v r r', post v r → r ≤ r' → post' v r') :
    prog.QueryBudget pred orc q' post' := by
  induction prog generalizing q q' with
  | ret v => exact hpost v q q' h hq
  | query idx next ih =>
    unfold QueryBudget at h ⊢
    by_cases hc : pred idx = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases q with
      | zero => exact False.elim h
      | succ r =>
        cases q' with
        | zero => omega
        | succ r' => exact ih (orc idx) h (by omega)
    · simp only [hc] at h ⊢
      exact ih (orc idx) h hq
  | sample next ih => exact fun x ↦ ih x (h x) hq

/-- Sequencing rule for `SampleBudget` on `andThen`. -/
theorem OracleProg.sampleBudget_andThen {Q A X γ δ : Type} {orc : Q → A}
    {prog : OracleProg Q A X γ} {k : γ → OracleProg Q A X δ} {s : ℕ} {post : δ → ℕ → Prop}
    (h : prog.SampleBudget orc s fun v r ↦ (k v).SampleBudget orc r post) :
    (prog.andThen k).SampleBudget orc s post := by
  induction prog generalizing s with
  | ret v => exact h
  | query idx next ih => exact ih (orc idx) h
  | sample next ih =>
    cases s with
    | zero => exact False.elim h
    | succ s => exact fun x ↦ ih x (h x)

/-- Sequencing rule for `QueryBudget` on `andThen`. -/
theorem OracleProg.queryBudget_andThen {Q A X γ δ : Type} {pred : Q → Bool} {orc : Q → A}
    {prog : OracleProg Q A X γ} {k : γ → OracleProg Q A X δ} {q : ℕ} {post : δ → ℕ → Prop}
    (h : prog.QueryBudget pred orc q fun v r ↦ (k v).QueryBudget pred orc r post) :
    (prog.andThen k).QueryBudget pred orc q post := by
  induction prog generalizing q with
  | ret v => exact h
  | query idx next ih =>
    rw [andThen]; unfold QueryBudget; unfold QueryBudget at h
    by_cases hc : pred idx = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases q with
      | zero => exact h
      | succ r => exact ih (orc idx) h
    · simp only [hc] at h ⊢
      exact ih (orc idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- Sequencing rule for `DistinctQueryPost` on `andThen`. -/
theorem OracleProg.distinctQueryPost_andThen {Q A X γ δ : Type} [DecidableEq Q] {orc : Q → A}
    {prog : OracleProg Q A X γ} {k : γ → OracleProg Q A X δ} {seen : Finset Q}
    {post : δ → Finset Q → Prop}
    (h : prog.DistinctQueryPost orc seen fun v s' ↦ (k v).DistinctQueryPost orc s' post) :
    (prog.andThen k).DistinctQueryPost orc seen post := by
  induction prog generalizing seen with
  | ret v => exact h
  | query idx next ih => exact ih (orc idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- `drawSamples m` consumes `m` from the sample budget. -/
theorem OracleProg.sampleBudget_drawSamples {Q A X : Type} (orc : Q → A) (m rem : ℕ)
    {post : (Fin m → X) → ℕ → Prop} (hpost : ∀ v, post v rem) :
    (OracleProg.drawSamples (Q := Q) (A := A) m).SampleBudget orc (m + rem) post := by
  induction m generalizing rem with
  | zero => simpa [drawSamples, SampleBudget] using hpost Fin.elim0
  | succ m ih =>
    rw [show m + 1 + rem = m + (rem + 1) by omega]
    exact sampleBudget_andThen (ih (rem + 1) fun h x ↦ hpost (Fin.snoc h x))

/-- `drawSamples m` issues zero oracle queries. -/
theorem OracleProg.queryBudget_drawSamples {Q A X : Type} (pred : Q → Bool) (orc : Q → A)
    (m q : ℕ) {post : (Fin m → X) → ℕ → Prop} (hpost : ∀ v, post v q) :
    (OracleProg.drawSamples (Q := Q) (A := A) m).QueryBudget pred orc q post := by
  induction m with
  | zero => exact hpost Fin.elim0
  | succ m ih => exact queryBudget_andThen (ih fun h x ↦ hpost (Fin.snoc h x))

/-- `drawSamples m` adds zero distinct oracle queries. -/
theorem OracleProg.distinctQueryPost_drawSamples {Q A X : Type} [DecidableEq Q] (orc : Q → A)
    (m : ℕ) (seen : Finset Q) {post : (Fin m → X) → Finset Q → Prop}
    (hpost : ∀ v, post v seen) :
    (OracleProg.drawSamples (Q := Q) (A := A) m).DistinctQueryPost orc seen post := by
  induction m with
  | zero => exact hpost Fin.elim0
  | succ m ih => exact distinctQueryPost_andThen (ih fun h x ↦ hpost (Fin.snoc h x))

/-- `queryVec pts` inserts only elements of `univ.image pts` into the distinct-query set. -/
theorem OracleProg.distinctQueryPost_queryVec {Q A X : Type} [DecidableEq Q] (orc : Q → A) :
    ∀ {m : ℕ} (pts : Fin m → Q) (seen : Finset Q) {post : (Fin m → A) → Finset Q → Prop},
      post (fun j ↦ orc (pts j)) (seen ∪ univ.image pts) →
      (OracleProg.queryVec (X := X) pts).DistinctQueryPost orc seen post
  | 0, pts, seen, _, hpost => by
    have h0 : (fun j : Fin 0 ↦ orc (pts j)) = Fin.elim0 := Subsingleton.elim _ _
    have hs : seen ∪ univ.image pts = seen := by simp
    rwa [h0, hs] at hpost
  | m + 1, pts, seen, post, hpost => by
    refine distinctQueryPost_andThen (distinctQueryPost_queryVec orc (Fin.init pts) seen ?_)
    change post (Fin.snoc (Fin.init fun j ↦ orc (pts j)) (orc (pts (Fin.last m))))
      (insert (pts (Fin.last m)) (seen ∪ univ.image (Fin.init pts)))
    have hset : insert (pts (Fin.last m)) (seen ∪ univ.image (Fin.init pts)) =
        seen ∪ univ.image pts := by
      ext q
      simp only [mem_insert, mem_union, mem_image, mem_univ, true_and, Fin.init]
      constructor
      · rintro (rfl | hq | ⟨i, rfl⟩)
        · exact Or.inr ⟨Fin.last m, rfl⟩
        · exact Or.inl hq
        · exact Or.inr ⟨i.castSucc, rfl⟩
      · rintro (hq | ⟨i, rfl⟩)
        · exact Or.inr (Or.inl hq)
        · exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr (Or.inr ⟨j, rfl⟩)) i
    rwa [hset, Fin.snoc_init_self (fun j ↦ orc (pts j))]

/-- `queryVec pts` consumes at most `m` queries from `QueryBudget`. -/
theorem OracleProg.queryBudget_queryVec {Q A X : Type} (pred : Q → Bool) (orc : Q → A) :
    ∀ {m : ℕ} (pts : Fin m → Q) (rem : ℕ) {post : (Fin m → A) → ℕ → Prop},
      (∀ r, rem ≤ r → post (fun j ↦ orc (pts j)) r) →
      (OracleProg.queryVec (X := X) pts).QueryBudget pred orc (m + rem) post
  | 0, pts, rem, _, hpost => by
    have h0 : (fun j : Fin 0 ↦ orc (pts j)) = Fin.elim0 := Subsingleton.elim _ _
    simpa [queryVec, QueryBudget, h0] using hpost rem le_rfl
  | m + 1, pts, rem, post, hpost => by
    rw [show m + 1 + rem = m + (rem + 1) by omega]
    refine queryBudget_andThen
      (queryBudget_queryVec pred orc (Fin.init pts) (rem + 1) fun r hr ↦ ?_)
    unfold QueryBudget
    have hval : Fin.snoc (fun j : Fin m ↦ orc (Fin.init pts j)) (orc (pts (Fin.last m))) =
        fun j : Fin (m + 1) ↦ orc (pts j) :=
      Fin.snoc_init_self (fun j ↦ orc (pts j))
    by_cases hc : pred (pts (Fin.last m)) = true
    · simp only [hc, ↓reduceIte]
      cases r with
      | zero => omega
      | succ r' => simpa [QueryBudget, hval] using hpost r' (by omega)
    · simp only [hc, QueryBudget, hval]
      exact hpost r (by omega)

/-- `queryVec pts` consumes zero samples. -/
theorem OracleProg.sampleBudget_queryVec {Q A X : Type} (orc : Q → A) :
    ∀ {m : ℕ} (pts : Fin m → Q) (s : ℕ) {post : (Fin m → A) → ℕ → Prop},
      post (fun j ↦ orc (pts j)) s →
      (OracleProg.queryVec (X := X) pts).SampleBudget orc s post
  | 0, pts, _, _, hpost => by
    have h0 : (fun j : Fin 0 ↦ orc (pts j)) = Fin.elim0 := Subsingleton.elim _ _
    rwa [h0] at hpost
  | m + 1, pts, s, post, hpost => by
    refine sampleBudget_andThen (sampleBudget_queryVec orc (Fin.init pts) s ?_)
    change post (Fin.snoc (Fin.init fun j ↦ orc (pts j)) (orc (pts (Fin.last m)))) s
    rwa [Fin.snoc_init_self (fun j ↦ orc (pts j))]

/-- Translate the oracle query interface of an `OracleProg` along `(fQ, fA)`. -/
@[expose]
def OracleProg.mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂) (fA : Q₁ → A₂ → A₁) :
    OracleProg Q₁ A₁ X γ → OracleProg Q₂ A₂ X γ
  | .ret v => .ret v
  | .query q next => .query (fQ q) fun a₂ ↦ (next (fA q a₂)).mapOracle fQ fA
  | .sample next => .sample fun x ↦ (next x).mapOracle fQ fA

@[simp]
theorem OracleProg.eval_mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc₂ : Q₂ → A₂) (D : PMF X) (prog : OracleProg Q₁ A₁ X γ) :
    (prog.mapOracle fQ fA).eval orc₂ D = prog.eval (fun q₁ ↦ fA q₁ (orc₂ (fQ q₁))) D := by
  induction prog with
  | ret v => simp [mapOracle]
  | query q next ih => exact ih _
  | sample next ih => simp [mapOracle, ih]

/-- Preserves `SampleBudget` under `mapOracle`. -/
theorem OracleProg.sampleBudget_mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc₂ : Q₂ → A₂) {prog : OracleProg Q₁ A₁ X γ} {s : ℕ}
    {post : γ → ℕ → Prop}
    (h : prog.SampleBudget (fun q₁ ↦ fA q₁ (orc₂ (fQ q₁))) s post) :
    (prog.mapOracle fQ fA).SampleBudget orc₂ s post := by
  induction prog generalizing s with
  | ret v => exact h
  | query q next ih => exact ih (fA q (orc₂ (fQ q))) h
  | sample next ih =>
    cases s with
    | zero => exact h
    | succ s => exact fun x ↦ ih x (h x)

/-- Preserves filtered `QueryBudget` under `mapOracle`. -/
theorem OracleProg.queryBudget_mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc₂ : Q₂ → A₂) (pred₂ : Q₂ → Bool)
    {prog : OracleProg Q₁ A₁ X γ} {q : ℕ} {post : γ → ℕ → Prop}
    (h : prog.QueryBudget (fun q₁ ↦ pred₂ (fQ q₁)) (fun q₁ ↦ fA q₁ (orc₂ (fQ q₁))) q post) :
    (prog.mapOracle fQ fA).QueryBudget pred₂ orc₂ q post := by
  induction prog generalizing q with
  | ret v => exact h
  | query idx next ih =>
    rw [mapOracle]; unfold QueryBudget; unfold QueryBudget at h
    by_cases hc : pred₂ (fQ idx) = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases q with
      | zero => exact h
      | succ r => exact ih _ h
    · simp only [hc] at h ⊢
      exact ih _ h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- Preserves `ForallOutcomes` under `mapOracle`. -/
theorem OracleProg.forallOutcomes_mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type} (fQ : Q₁ → Q₂)
    (fA : Q₁ → A₂ → A₁) (orc₂ : Q₂ → A₂) {prog : OracleProg Q₁ A₁ X γ} {post : γ → Prop}
    (h : prog.ForallOutcomes (fun q₁ ↦ fA q₁ (orc₂ (fQ q₁))) post) :
    (prog.mapOracle fQ fA).ForallOutcomes orc₂ post := by
  induction prog with
  | ret v => exact h
  | query q next ih => exact ih _ h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- Maps distinct queried coordinates through `fQ` under `mapOracle`. -/
theorem OracleProg.distinctQueryPost_mapOracle {Q₁ A₁ Q₂ A₂ X γ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] (fQ : Q₁ → Q₂) (fA : Q₁ → A₂ → A₁) (orc₂ : Q₂ → A₂)
    {prog : OracleProg Q₁ A₁ X γ} {seen₁ : Finset Q₁} {seen₂ : Finset Q₂}
    {post : γ → Finset Q₂ → Prop} (hsub : seen₂ ⊆ seen₁.image fQ)
    (h : prog.DistinctQueryPost (fun q₁ ↦ fA q₁ (orc₂ (fQ q₁))) seen₁
      fun v s₁' ↦ ∀ s₂', s₂' ⊆ s₁'.image fQ → post v s₂') :
    (prog.mapOracle fQ fA).DistinctQueryPost orc₂ seen₂ post := by
  induction prog generalizing seen₁ seen₂ with
  | ret v => exact h seen₂ hsub
  | query idx next ih =>
    refine ih _ ?_ h
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact mem_image_of_mem fQ (mem_insert_self idx seen₁)
    · exact image_subset_image (subset_insert idx seen₁) (hsub hy')
  | sample next ih => exact fun x ↦ ih x hsub (h x)

/-- Answer all queries in an `OracleProg` from a local lookup table `tbl : Q → A` without issuing
any external oracle queries. -/
@[expose]
def OracleProg.fromCache {Q A Q' A' X γ : Type} (tbl : Q → A) :
    OracleProg Q A X γ → OracleProg Q' A' X γ
  | .ret v => .ret v
  | .query q next => (next (tbl q)).fromCache tbl
  | .sample next => .sample fun x ↦ (next x).fromCache tbl

@[simp]
theorem OracleProg.eval_fromCache {Q A Q' A' X γ : Type} (tbl : Q → A) (orc' : Q' → A')
    (D : PMF X) (prog : OracleProg Q A X γ) :
    (prog.fromCache tbl).eval orc' D = prog.eval tbl D := by
  induction prog with
  | ret v => simp [fromCache]
  | query q next ih => exact ih (tbl q)
  | sample next ih => simp [fromCache, ih]

/-- `fromCache` issues zero external oracle queries (`DistinctQueryPost`). -/
theorem OracleProg.distinctQueryPost_fromCache {Q A Q' A' X γ : Type} [DecidableEq Q']
    (tbl : Q → A) (orc' : Q' → A') {prog : OracleProg Q A X γ} (seen : Finset Q')
    {post : γ → Finset Q' → Prop} (h : prog.ForallOutcomes tbl fun v ↦ post v seen) :
    (prog.fromCache tbl).DistinctQueryPost orc' seen post := by
  induction prog with
  | ret v => exact h
  | query q next ih => exact ih (tbl q) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- `fromCache` issues zero external oracle queries (`QueryBudget`). -/
theorem OracleProg.queryBudget_fromCache {Q A Q' A' X γ : Type} (pred : Q' → Bool)
    (tbl : Q → A) (orc' : Q' → A') {prog : OracleProg Q A X γ} (q : ℕ)
    {post : γ → ℕ → Prop} (h : prog.ForallOutcomes tbl fun v ↦ post v q) :
    (prog.fromCache tbl).QueryBudget pred orc' q post := by
  induction prog with
  | ret v => exact h
  | query idx next ih => exact ih (tbl idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-- `fromCache` preserves `SampleBudget`. -/
theorem OracleProg.sampleBudget_fromCache {Q A Q' A' X γ : Type} (tbl : Q → A) (orc' : Q' → A')
    {prog : OracleProg Q A X γ} {s : ℕ} {post : γ → ℕ → Prop}
    (h : prog.SampleBudget tbl s post) :
    (prog.fromCache tbl).SampleBudget orc' s post := by
  induction prog generalizing s with
  | ret v => exact h
  | query idx next ih => exact ih (tbl idx) h
  | sample next ih =>
    cases s with
    | zero => exact h
    | succ s => exact fun x ↦ ih x (h x)

/-- `fromCache` preserves `ForallOutcomes`. -/
theorem OracleProg.forallOutcomes_fromCache {Q A Q' A' X γ : Type} (tbl : Q → A) (orc' : Q' → A')
    {prog : OracleProg Q A X γ} {post : γ → Prop} (h : prog.ForallOutcomes tbl post) :
    (prog.fromCache tbl).ForallOutcomes orc' post := by
  induction prog with
  | ret v => exact h
  | query idx next ih => exact ih (tbl idx) h
  | sample next ih => exact fun x ↦ ih x (h x)

/-! ### Multi-round interactive oracle protocols and worst-case complexity bounds -/

/-- An arbitrary computationally unbounded, adaptive, randomized cheating prover for an `r`-round
interactive protocol (`prelims.tex:78-86`). -/
structure CheatingProver (r : ℕ) : Type 1 where
  /-- Internal state space of the cheating prover (may encode full transcript and instance). -/
  State : Type
  /-- Distribution over initial states (private randomness). -/
  init : PMF State
  /-- Round-`k` response distribution `(prover_msg, next_state)` to a verifier message. -/
  respond : Fin r → State → List Bool → PMF (List Bool × State)

/-- A designated-honest-prover multi-round interactive oracle protocol (`prelims.tex:42-94`). -/
structure OracleProtocol (QV AV QP AP X : Type) : Type 1 where
  /-- Number of interaction rounds (`V → P` followed by `P → V`). -/
  rounds : ℕ
  /-- Verifier internal state space (encodes private coins and transcript state). -/
  VState : Type
  /-- Designated honest prover internal state space. -/
  PState : Type
  /-- Verifier initial state distribution. -/
  vInit : PMF VState
  /-- Designated honest prover initial state distribution. -/
  pInit : PMF PState
  /-- Verifier round-`k` adaptive action returning `(msg_V, next_vstate)`. -/
  vSend : Fin rounds → VState → OracleProg QV AV X (List Bool × VState)
  /-- Verifier state update upon receiving `msg_P`. -/
  vRecv : Fin rounds → VState → List Bool → VState
  /-- Designated honest prover round-`k` adaptive response returning `(msg_P, next_pstate)`. -/
  pRespond : Fin rounds → PState → List Bool → OracleProg QP AP X (List Bool × PState)
  /-- Verifier final adaptive decision returning `true` (accept) or `false` (reject). -/
  vDecide : VState → OracleProg QV AV X Bool

/-- The designated honest prover with oracle `orcP` and sampling distribution `D`, viewed as a
`CheatingProver P.rounds`. -/
@[expose]
noncomputable def OracleProtocol.honestStrategy {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcP : QP → AP) (D : PMF X) : CheatingProver P.rounds where
  State := P.PState
  init := P.pInit
  respond := fun k sp mv ↦ (P.pRespond k sp mv).eval orcP D

/-- Execute rounds `idx, ..., P.rounds - 1` followed by `P.vDecide` against `C`. -/
noncomputable def OracleProtocol.runFrom {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) : ℕ → P.VState → C.State → PMF Bool
  | idx, sv, sc =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      ((P.vSend k sv).eval orcV D).bind fun resV ↦
        (C.respond k sc resV.1).bind fun resP ↦
          P.runFrom orcV D C (idx + 1) (P.vRecv k resV.2 resP.1) resP.2
    else
      (P.vDecide sv).eval orcV D
termination_by idx => P.rounds - idx

/-- Step equation for `OracleProtocol.runFrom` when `idx < P.rounds`. -/
theorem OracleProtocol.runFrom_lt {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) {idx : ℕ} (h : idx < P.rounds) (sv : P.VState) (sc : C.State) :
    P.runFrom orcV D C idx sv sc =
      ((P.vSend ⟨idx, h⟩ sv).eval orcV D).bind fun resV ↦
        (C.respond ⟨idx, h⟩ sc resV.1).bind fun resP ↦
          P.runFrom orcV D C (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 := by
  rw [runFrom]; simp [h]

/-- Base equation for `OracleProtocol.runFrom` when `¬ idx < P.rounds`. -/
theorem OracleProtocol.runFrom_ge {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) {idx : ℕ} (h : ¬idx < P.rounds) (sv : P.VState) (sc : C.State) :
    P.runFrom orcV D C idx sv sc = (P.vDecide sv).eval orcV D := by
  rw [runFrom]; simp [h]

/-- Full verdict distribution (`PMF Bool`) against cheating prover `C`. -/
@[expose]
noncomputable def OracleProtocol.runAgainst {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) : PMF Bool :=
  P.vInit.bind fun sv ↦ C.init.bind fun sc ↦ P.runFrom orcV D C 0 sv sc

/-- Acceptance probability `Pr[⟨C, V^{orcV, D}⟩ accepts]` against `C`. -/
@[expose]
noncomputable def OracleProtocol.acceptProbAgainst {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) : ℝ :=
  ((P.runAgainst orcV D C) true).toReal

/-- Honest acceptance probability `Pr[⟨P_h^{orcP, D}, V^{orcV, D}⟩ accepts]`. -/
@[expose]
noncomputable def OracleProtocol.honestAcceptProb {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X) : ℝ :=
  P.acceptProbAgainst orcV D (P.honestStrategy orcP D)

@[simp]
theorem OracleProtocol.honestStrategy_init {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcP : QP → AP) (D : PMF X) :
    (P.honestStrategy orcP D).init = P.pInit := rfl

@[simp]
theorem OracleProtocol.honestStrategy_respond {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcP : QP → AP) (D : PMF X)
    (k : Fin P.rounds) (sp : P.PState) (mv : List Bool) :
    (P.honestStrategy orcP D).respond k sp mv = (P.pRespond k sp mv).eval orcP D := rfl

/-- Bind decomposition of `P.runAgainst` over `P.vInit` and `C.init`. -/
theorem OracleProtocol.runAgainst_eq_bind {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) :
    P.runAgainst orcV D C =
      P.vInit.bind fun sv ↦ C.init.bind fun sc ↦ P.runFrom orcV D C 0 sv sc := rfl

/-- Bind decomposition of `P.runAgainst` against the designated honest prover. -/
theorem OracleProtocol.runAgainst_honestStrategy_eq_bind {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X) :
    P.runAgainst orcV D (P.honestStrategy orcP D) =
      P.vInit.bind fun sv ↦ P.pInit.bind fun sp ↦
        P.runFrom orcV D (P.honestStrategy orcP D) 0 sv sp := rfl

/-- Step equation for `OracleProtocol.runFrom` against `P.honestStrategy` when `idx < P.rounds`. -/
theorem OracleProtocol.runFrom_honest_lt {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X)
    {idx : ℕ} (h : idx < P.rounds) (sv : P.VState) (sp : P.PState) :
    P.runFrom orcV D (P.honestStrategy orcP D) idx sv sp =
      ((P.vSend ⟨idx, h⟩ sv).eval orcV D).bind fun resV ↦
        ((P.pRespond ⟨idx, h⟩ sp resV.1).eval orcP D).bind fun resP ↦
          P.runFrom orcV D (P.honestStrategy orcP D) (idx + 1)
            (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 :=
  P.runFrom_lt orcV D (P.honestStrategy orcP D) h sv sp

/-- `acceptProbAgainst` as the real probability of verdict `true`. -/
theorem OracleProtocol.acceptProbAgainst_eq_true_toReal {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) :
    P.acceptProbAgainst orcV D C = ((P.runAgainst orcV D C) true).toReal := rfl

/-- `acceptProbAgainst` as the outer-measure probability of `{true}`. -/
theorem OracleProtocol.acceptProbAgainst_eq_outerMeasure {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (D : PMF X)
    (C : CheatingProver P.rounds) :
    P.acceptProbAgainst orcV D C = ((P.runAgainst orcV D C).toOuterMeasure {true}).toReal := by
  rw [acceptProbAgainst_eq_true_toReal, pmf_bool_true_eq_outerMeasure]

/-- `honestAcceptProb` equals `acceptProbAgainst` on `honestStrategy`. -/
theorem OracleProtocol.honestAcceptProb_eq_acceptProbAgainst {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X) :
    P.honestAcceptProb orcV orcP D = P.acceptProbAgainst orcV D (P.honestStrategy orcP D) := rfl

/-- `honestAcceptProb` as the real probability of verdict `true` under `honestStrategy`. -/
theorem OracleProtocol.honestAcceptProb_eq_true_toReal {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X) :
    P.honestAcceptProb orcV orcP D =
      ((P.runAgainst orcV D (P.honestStrategy orcP D)) true).toReal := rfl

/-- `honestAcceptProb` as the outer-measure probability of `{true}` under `honestStrategy`. -/
theorem OracleProtocol.honestAcceptProb_eq_outerMeasure {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X) :
    P.honestAcceptProb orcV orcP D =
      ((P.runAgainst orcV D (P.honestStrategy orcP D)).toOuterMeasure {true}).toReal := by
  rw [honestAcceptProb_eq_true_toReal, pmf_bool_true_eq_outerMeasure]

/-- Perfect acceptance probability when `runAgainst` equals `PMF.pure true`. -/
theorem OracleProtocol.honestAcceptProb_eq_one_of_pure {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (D : PMF X)
    (h : P.runAgainst orcV D (P.honestStrategy orcP D) = PMF.pure true) :
    P.honestAcceptProb orcV orcP D = 1 := by
  rw [honestAcceptProb_eq_true_toReal, h, PMF.pure_apply_self, ENNReal.toReal_one]

/-- Transform the verifier and prover oracles of a protocol via `(fQV, fAV)` and `(fQP, fAP)`. -/
@[expose]
def OracleProtocol.mapOracles {QV₁ AV₁ QP₁ AP₁ QV₂ AV₂ QP₂ AP₂ X : Type}
    (P : OracleProtocol QV₁ AV₁ QP₁ AP₁ X)
    (fQV : QV₁ → QV₂) (fAV : QV₁ → AV₂ → AV₁)
    (fQP : QP₁ → QP₂) (fAP : QP₁ → AP₂ → AP₁) :
    OracleProtocol QV₂ AV₂ QP₂ AP₂ X where
  rounds := P.rounds
  VState := P.VState
  PState := P.PState
  vInit := P.vInit
  pInit := P.pInit
  vSend := fun k sv ↦ (P.vSend k sv).mapOracle fQV fAV
  vRecv := P.vRecv
  pRespond := fun k sp mv ↦ (P.pRespond k sp mv).mapOracle fQP fAP
  vDecide := fun sv ↦ (P.vDecide sv).mapOracle fQV fAV

/-- `mapOracles` preserves the exact verdict distribution against every cheating prover. -/
theorem OracleProtocol.runAgainst_mapOracles {QV₁ AV₁ QP₁ AP₁ QV₂ AV₂ QP₂ AP₂ X : Type}
    (P : OracleProtocol QV₁ AV₁ QP₁ AP₁ X)
    (fQV : QV₁ → QV₂) (fAV : QV₁ → AV₂ → AV₁)
    (fQP : QP₁ → QP₂) (fAP : QP₁ → AP₂ → AP₁)
    (orcV₂ : QV₂ → AV₂) (D : PMF X) (C : CheatingProver P.rounds) :
    (P.mapOracles fQV fAV fQP fAP).runAgainst orcV₂ D C =
      P.runAgainst (fun q ↦ fAV q (orcV₂ (fQV q))) D C := by
  let P' := P.mapOracles fQV fAV fQP fAP
  have hfrom : ∀ idx (sv : P.VState) (sc : C.State),
      P'.runFrom orcV₂ D C idx sv sc =
        P.runFrom (fun q ↦ fAV q (orcV₂ (fQV q))) D C idx sv sc := by
    intro idx sv sc
    induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx sv sc with
    | _ _ ih =>
      by_cases h : idx < P.rounds
      · refine (P'.runFrom_lt orcV₂ D C h sv sc).trans ?_
        rw [P.runFrom_lt _ D C h sv sc]
        dsimp only [P', mapOracles]
        rw [OracleProg.eval_mapOracle]
        congr 1; funext resV; congr 1; funext resP
        exact ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ rfl
      · exact (P'.runFrom_ge orcV₂ D C h sv sc).trans
          ((OracleProg.eval_mapOracle _ _ _ _ _).trans (P.runFrom_ge _ D C h sv sc).symm)
  simp only [runAgainst]
  congr 1; funext sv; congr 1; funext sc
  exact hfrom 0 sv sc

/-- `mapOracles` preserves honest acceptance probability. -/
theorem OracleProtocol.honestAcceptProb_mapOracles {QV₁ AV₁ QP₁ AP₁ QV₂ AV₂ QP₂ AP₂ X : Type}
    (P : OracleProtocol QV₁ AV₁ QP₁ AP₁ X)
    (fQV : QV₁ → QV₂) (fAV : QV₁ → AV₂ → AV₁)
    (fQP : QP₁ → QP₂) (fAP : QP₁ → AP₂ → AP₁)
    (orcV₂ : QV₂ → AV₂) (orcP₂ : QP₂ → AP₂) (D : PMF X) :
    (P.mapOracles fQV fAV fQP fAP).honestAcceptProb orcV₂ orcP₂ D =
      P.honestAcceptProb (fun q ↦ fAV q (orcV₂ (fQV q))) (fun q ↦ fAP q (orcP₂ (fQP q))) D := by
  unfold honestAcceptProb acceptProbAgainst
  have hstrat : (P.mapOracles fQV fAV fQP fAP).honestStrategy orcP₂ D =
      P.honestStrategy (fun q ↦ fAP q (orcP₂ (fQP q))) D := by
    simp [honestStrategy, mapOracles]
  rw [hstrat, runAgainst_mapOracles]

/-- Worst-case verifier sample bound from round `idx` onward. -/
def OracleProtocol.vSampleFrom {QV AV QP AP X : Type} (P : OracleProtocol QV AV QP AP X)
    (orcV : QV → AV) : ℕ → P.VState → ℕ → Prop
  | idx, sv, s =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).SampleBudget orcV s fun resV s' ↦
        ∀ mp : List Bool, P.vSampleFrom orcV (idx + 1) (P.vRecv k resV.2 mp) s'
    else
      (P.vDecide sv).SampleBudget orcV s fun _ _ ↦ True
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.vSampleFrom`. -/
theorem OracleProtocol.vSampleFrom_iff {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (idx : ℕ) (sv : P.VState) (s : ℕ) :
    P.vSampleFrom orcV idx sv s ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).SampleBudget orcV s fun resV s' ↦
          ∀ mp : List Bool, P.vSampleFrom orcV (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 mp) s'
      else
        (P.vDecide sv).SampleBudget orcV s fun _ _ ↦ True := by
  conv_lhs => rw [vSampleFrom]

/-- Worst-case verifier sample complexity at most `sV` on `orcV` (`prelims.tex:111`). -/
@[expose]
def OracleProtocol.VerifierSamplesAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (sV : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, P.vSampleFrom orcV 0 sv sV

/-- Worst-case verifier query bound (filtered by `pred : QV → Bool`) from round `idx` onward. -/
def OracleProtocol.vQueryFrom {QV AV QP AP X : Type} (P : OracleProtocol QV AV QP AP X)
    (pred : QV → Bool) (orcV : QV → AV) : ℕ → P.VState → ℕ → Prop
  | idx, sv, q =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).QueryBudget pred orcV q fun resV q' ↦
        ∀ mp : List Bool, P.vQueryFrom pred orcV (idx + 1) (P.vRecv k resV.2 mp) q'
    else
      (P.vDecide sv).QueryBudget pred orcV q fun _ _ ↦ True
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.vQueryFrom`. -/
theorem OracleProtocol.vQueryFrom_iff {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QV → Bool) (orcV : QV → AV)
    (idx : ℕ) (sv : P.VState) (q : ℕ) :
    P.vQueryFrom pred orcV idx sv q ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).QueryBudget pred orcV q fun resV q' ↦
          ∀ mp : List Bool, P.vQueryFrom pred orcV (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 mp) q'
      else
        (P.vDecide sv).QueryBudget pred orcV q fun _ _ ↦ True := by
  conv_lhs => rw [vQueryFrom]

/-- Worst-case verifier query complexity at most `qV` (filtered by `pred`) on `orcV`. -/
@[expose]
def OracleProtocol.VerifierQueriesFilteredAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QV → Bool) (orcV : QV → AV) (qV : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, P.vQueryFrom pred orcV 0 sv qV

/-- Worst-case total verifier oracle query complexity at most `qV` on `orcV` (`prelims.tex:111`). -/
@[expose]
def OracleProtocol.VerifierQueriesAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (qV : ℕ) : Prop :=
  P.VerifierQueriesFilteredAtMost (fun _ ↦ true) orcV qV

/-- Worst-case honest-prover distinct-query accumulation from round `idx` onward. -/
def OracleProtocol.pDistinctFrom {QV AV QP AP X : Type} [DecidableEq QP]
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (qP : ℕ) :
    ℕ → P.VState → P.PState → Finset QP → Prop
  | idx, sv, sp, seen =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).ForallOutcomes orcV fun resV ↦
        (P.pRespond k sp resV.1).DistinctQueryPost orcP seen fun resP seen' ↦
          P.pDistinctFrom orcV orcP qP (idx + 1) (P.vRecv k resV.2 resP.1) resP.2 seen'
    else
      #seen ≤ qP
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.pDistinctFrom`. -/
theorem OracleProtocol.pDistinctFrom_iff {QV AV QP AP X : Type} [DecidableEq QP]
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (qP idx : ℕ)
    (sv : P.VState) (sp : P.PState) (seen : Finset QP) :
    P.pDistinctFrom orcV orcP qP idx sv sp seen ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).ForallOutcomes orcV fun resV ↦
          (P.pRespond ⟨idx, h⟩ sp resV.1).DistinctQueryPost orcP seen fun resP seen' ↦
            P.pDistinctFrom orcV orcP qP (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 seen'
      else
        #seen ≤ qP := by
  conv_lhs => rw [pDistinctFrom]

/-- Worst-case honest-prover distinct oracle query complexity at most `qP` on `(orcV, orcP)`. -/
@[expose]
def OracleProtocol.ProverDistinctQueriesAtMost {QV AV QP AP X : Type} [DecidableEq QP]
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (qP : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, ∀ sp ∈ P.pInit.support,
    P.pDistinctFrom orcV orcP qP 0 sv sp ∅

/-- Worst-case honest-prover query count filtered by `pred : QP → Bool` from round `idx` onward. -/
def OracleProtocol.pQueryFilteredFrom {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QP → Bool) (orcV : QV → AV) (orcP : QP → AP) :
    ℕ → P.VState → P.PState → ℕ → Prop
  | idx, sv, sp, q =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).ForallOutcomes orcV fun resV ↦
        (P.pRespond k sp resV.1).QueryBudget pred orcP q fun resP q' ↦
          P.pQueryFilteredFrom pred orcV orcP (idx + 1) (P.vRecv k resV.2 resP.1) resP.2 q'
    else
      True
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.pQueryFilteredFrom`. -/
theorem OracleProtocol.pQueryFilteredFrom_iff {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QP → Bool) (orcV : QV → AV) (orcP : QP → AP)
    (idx : ℕ) (sv : P.VState) (sp : P.PState) (q : ℕ) :
    P.pQueryFilteredFrom pred orcV orcP idx sv sp q ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).ForallOutcomes orcV fun resV ↦
          (P.pRespond ⟨idx, h⟩ sp resV.1).QueryBudget pred orcP q fun resP q' ↦
            P.pQueryFilteredFrom pred orcV orcP (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1)
              resP.2 q'
      else
        True := by
  conv_lhs => rw [pQueryFilteredFrom]

/-- Worst-case honest-prover filtered query count at most `qP` on `(orcV, orcP)`. -/
@[expose]
def OracleProtocol.ProverQueriesFilteredAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QP → Bool) (orcV : QV → AV) (orcP : QP → AP)
    (qP : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, ∀ sp ∈ P.pInit.support,
    P.pQueryFilteredFrom pred orcV orcP 0 sv sp qP

/-- Worst-case honest-prover sample complexity from round `idx` onward. -/
def OracleProtocol.pSampleFrom {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) :
    ℕ → P.VState → P.PState → ℕ → Prop
  | idx, sv, sp, s =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).ForallOutcomes orcV fun resV ↦
        (P.pRespond k sp resV.1).SampleBudget orcP s fun resP s' ↦
          P.pSampleFrom orcV orcP (idx + 1) (P.vRecv k resV.2 resP.1) resP.2 s'
    else
      True
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.pSampleFrom`. -/
theorem OracleProtocol.pSampleFrom_iff {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP)
    (idx : ℕ) (sv : P.VState) (sp : P.PState) (s : ℕ) :
    P.pSampleFrom orcV orcP idx sv sp s ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).ForallOutcomes orcV fun resV ↦
          (P.pRespond ⟨idx, h⟩ sp resV.1).SampleBudget orcP s fun resP s' ↦
            P.pSampleFrom orcV orcP (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2 s'
      else
        True := by
  conv_lhs => rw [pSampleFrom]

/-- Worst-case honest-prover sample complexity at most `sP` on `(orcV, orcP)`. -/
@[expose]
def OracleProtocol.ProverSamplesAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (sP : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, ∀ sp ∈ P.pInit.support,
    P.pSampleFrom orcV orcP 0 sv sp sP

/-- Worst-case total communication bits (`∑ (|msg_V| + |msg_P|)`) from round `idx` onward. -/
def OracleProtocol.commFrom {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) :
    ℕ → P.VState → P.PState → ℕ → Prop
  | idx, sv, sp, budget =>
    if h : idx < P.rounds then
      let k : Fin P.rounds := ⟨idx, h⟩
      (P.vSend k sv).ForallOutcomes orcV fun resV ↦
        (P.pRespond k sp resV.1).ForallOutcomes orcP fun resP ↦
          resV.1.length + resP.1.length ≤ budget ∧
            P.commFrom orcV orcP (idx + 1) (P.vRecv k resV.2 resP.1) resP.2
              (budget - (resV.1.length + resP.1.length))
    else
      True
termination_by idx => P.rounds - idx

/-- Unfolding lemma for `OracleProtocol.commFrom`. -/
theorem OracleProtocol.commFrom_iff {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP)
    (idx : ℕ) (sv : P.VState) (sp : P.PState) (budget : ℕ) :
    P.commFrom orcV orcP idx sv sp budget ↔
      if h : idx < P.rounds then
        (P.vSend ⟨idx, h⟩ sv).ForallOutcomes orcV fun resV ↦
          (P.pRespond ⟨idx, h⟩ sp resV.1).ForallOutcomes orcP fun resP ↦
            resV.1.length + resP.1.length ≤ budget ∧
              P.commFrom orcV orcP (idx + 1) (P.vRecv ⟨idx, h⟩ resV.2 resP.1) resP.2
                (budget - (resV.1.length + resP.1.length))
      else
        True := by
  conv_lhs => rw [commFrom]

/-- Worst-case total communication complexity at most `c` bits in honest executions. -/
@[expose]
def OracleProtocol.CommBitsAtMost {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) (c : ℕ) : Prop :=
  ∀ sv ∈ P.vInit.support, ∀ sp ∈ P.pInit.support,
    P.commFrom orcV orcP 0 sv sp c

/-- Monotonicity of `vQueryFrom` in the query budget. -/
theorem OracleProtocol.vQueryFrom_mono {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (pred : QV → Bool) (orcV : QV → AV) :
    ∀ idx sv {q q'}, P.vQueryFrom pred orcV idx sv q → q ≤ q' →
      P.vQueryFrom pred orcV idx sv q' := by
  intro idx sv q q' hq hle
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv q q' with
  | _ _ ih =>
    rw [P.vQueryFrom_iff] at hq ⊢
    by_cases hlt : idx < P.rounds
    · simp only [hlt, ↓reduceDIte] at hq ⊢
      exact hq.mono hle fun resV r r' hr hrr' mp ↦
        ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ (hr mp) hrr' rfl
    · simp only [hlt, ↓reduceDIte] at hq ⊢
      exact hq.mono hle fun _ _ _ _ _ ↦ trivial

/-- Monotonicity of `vSampleFrom` in the sample budget. -/
theorem OracleProtocol.vSampleFrom_mono {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) :
    ∀ idx sv {s s'}, P.vSampleFrom orcV idx sv s → s ≤ s' → P.vSampleFrom orcV idx sv s' := by
  intro idx sv s s' hs hle
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv s s' with
  | _ _ ih =>
    rw [P.vSampleFrom_iff] at hs ⊢
    by_cases hlt : idx < P.rounds
    · simp only [hlt, ↓reduceDIte] at hs ⊢
      exact hs.mono hle fun resV r r' hr hrr' mp ↦
        ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ (hr mp) hrr' rfl
    · simp only [hlt, ↓reduceDIte] at hs ⊢
      exact hs.mono hle fun _ _ _ _ _ ↦ trivial

/-- Monotonicity of `pSampleFrom` in the sample budget. -/
theorem OracleProtocol.pSampleFrom_mono {QV AV QP AP X : Type}
    (P : OracleProtocol QV AV QP AP X) (orcV : QV → AV) (orcP : QP → AP) :
    ∀ idx sv sp {s s'}, P.pSampleFrom orcV orcP idx sv sp s → s ≤ s' →
      P.pSampleFrom orcV orcP idx sv sp s' := by
  intro idx sv sp s s' hs hle
  induction hrem : P.rounds - idx using Nat.strong_induction_on
    generalizing idx sv sp s s' with
  | _ _ ih =>
    rw [P.pSampleFrom_iff] at hs ⊢
    by_cases hlt : idx < P.rounds
    · simp only [hlt, ↓reduceDIte] at hs ⊢
      exact hs.mono fun resV hres ↦ hres.mono hle fun resP r r' hr hrr' ↦
        ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ hr hrr' rfl
    · simp [hlt]

/-- `mapOracles` preserves verifier query, verifier sample, prover distinct-query, prover sample,
and communication bounds (Lemma 4.9 and gray-box reductions). -/
theorem OracleProtocol.mapOracles_complexity {QV₁ AV₁ QP₁ AP₁ QV₂ AV₂ QP₂ AP₂ X : Type}
    [DecidableEq QP₁] [DecidableEq QP₂]
    (P : OracleProtocol QV₁ AV₁ QP₁ AP₁ X)
    (fQV : QV₁ → QV₂) (fAV : QV₁ → AV₂ → AV₁)
    (fQP : QP₁ → QP₂) (fAP : QP₁ → AP₂ → AP₁)
    (orcV₂ : QV₂ → AV₂) (orcP₂ : QP₂ → AP₂) :
    let orcV₁ := fun q ↦ fAV q (orcV₂ (fQV q))
    let orcP₁ := fun q ↦ fAP q (orcP₂ (fQP q))
    let P' := P.mapOracles fQV fAV fQP fAP
    (∀ qV, P.VerifierQueriesAtMost orcV₁ qV → P'.VerifierQueriesAtMost orcV₂ qV) ∧
      (∀ sV, P.VerifierSamplesAtMost orcV₁ sV → P'.VerifierSamplesAtMost orcV₂ sV) ∧
      (∀ qP, P.ProverDistinctQueriesAtMost orcV₁ orcP₁ qP →
        P'.ProverDistinctQueriesAtMost orcV₂ orcP₂ qP) ∧
      (∀ sP, P.ProverSamplesAtMost orcV₁ orcP₁ sP → P'.ProverSamplesAtMost orcV₂ orcP₂ sP) ∧
      (∀ c, P.CommBitsAtMost orcV₁ orcP₁ c → P'.CommBitsAtMost orcV₂ orcP₂ c) := by
  intro orcV₁ orcP₁ P'
  refine ⟨fun qV h sv hsv ↦ ?_, fun sV h sv hsv ↦ ?_, fun qP h sv hsv sp hsp ↦ ?_,
    fun sP h sv hsv sp hsp ↦ ?_, fun c h sv hsv sp hsp ↦ ?_⟩
  · have haux : ∀ idx (sv : P.VState) q, P.vQueryFrom (fun _ ↦ true) orcV₁ idx sv q →
        P'.vQueryFrom (fun _ ↦ true) orcV₂ idx sv q := by
      intro idx sv q hq
      induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx sv q with
      | _ _ ih =>
        rw [P.vQueryFrom_iff] at hq
        refine (P'.vQueryFrom_iff (fun _ ↦ true) orcV₂ idx sv q).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hq ⊢
          exact OracleProg.queryBudget_mapOracle fQV fAV orcV₂ (fun _ ↦ true)
            (hq.mono le_rfl fun resV r r' hr hrr' mp ↦
              P'.vQueryFrom_mono (fun _ ↦ true) orcV₂ (idx + 1) _
                (ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ r (hr mp) rfl) hrr')
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hq ⊢
          exact OracleProg.queryBudget_mapOracle fQV fAV orcV₂ (fun _ ↦ true) hq
    exact haux 0 sv qV (h sv hsv)
  · have haux : ∀ idx (sv : P.VState) s, P.vSampleFrom orcV₁ idx sv s →
        P'.vSampleFrom orcV₂ idx sv s := by
      intro idx sv s hs
      induction hrem : P.rounds - idx using Nat.strong_induction_on generalizing idx sv s with
      | _ _ ih =>
        rw [P.vSampleFrom_iff] at hs
        refine (P'.vSampleFrom_iff orcV₂ idx sv s).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hs ⊢
          exact OracleProg.sampleBudget_mapOracle fQV fAV orcV₂
            (hs.mono le_rfl fun resV r r' hr hrr' mp ↦
              P'.vSampleFrom_mono orcV₂ (idx + 1) _
                (ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ r (hr mp) rfl) hrr')
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hs ⊢
          exact OracleProg.sampleBudget_mapOracle fQV fAV orcV₂ hs
    exact haux 0 sv sV (h sv hsv)
  · have haux : ∀ idx (sv : P.VState) (sp : P.PState) (s₁ : Finset QP₁) (s₂ : Finset QP₂),
        s₂ ⊆ s₁.image fQP →
        P.pDistinctFrom orcV₁ orcP₁ qP idx sv sp s₁ →
        P'.pDistinctFrom orcV₂ orcP₂ qP idx sv sp s₂ := by
      intro idx sv sp s₁ s₂ hsub hd
      induction hrem : P.rounds - idx using Nat.strong_induction_on
        generalizing idx sv sp s₁ s₂ with
      | _ _ ih =>
        rw [P.pDistinctFrom_iff] at hd
        refine (P'.pDistinctFrom_iff orcV₂ orcP₂ qP idx sv sp s₂).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hd ⊢
          refine OracleProg.forallOutcomes_mapOracle fQV fAV orcV₂ (hd.mono fun resV hres ↦ ?_)
          exact OracleProg.distinctQueryPost_mapOracle fQP fAP orcP₂ hsub
            (hres.mono fun resP s₁' hp s₂' hs₂' ↦
              ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ s₁' s₂' hs₂' hp rfl)
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hd ⊢
          exact (card_le_card hsub).trans (card_image_le.trans hd)
    exact haux 0 sv sp ∅ ∅ (by simp) (h sv hsv sp hsp)
  · have haux : ∀ idx (sv : P.VState) (sp : P.PState) s, P.pSampleFrom orcV₁ orcP₁ idx sv sp s →
        P'.pSampleFrom orcV₂ orcP₂ idx sv sp s := by
      intro idx sv sp s hs
      induction hrem : P.rounds - idx using Nat.strong_induction_on
        generalizing idx sv sp s with
      | _ _ ih =>
        rw [P.pSampleFrom_iff] at hs
        refine (P'.pSampleFrom_iff orcV₂ orcP₂ idx sv sp s).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hs ⊢
          refine OracleProg.forallOutcomes_mapOracle fQV fAV orcV₂ (hs.mono fun resV hres ↦ ?_)
          exact OracleProg.sampleBudget_mapOracle fQP fAP orcP₂
            (hres.mono le_rfl fun resP r r' hr hrr' ↦
              P'.pSampleFrom_mono orcV₂ orcP₂ (idx + 1) _ _
                (ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ r hr rfl) hrr')
        · simp [P', mapOracles, hlt]
    exact haux 0 sv sp sP (h sv hsv sp hsp)
  · have haux : ∀ idx (sv : P.VState) (sp : P.PState) b, P.commFrom orcV₁ orcP₁ idx sv sp b →
        P'.commFrom orcV₂ orcP₂ idx sv sp b := by
      intro idx sv sp b hc
      induction hrem : P.rounds - idx using Nat.strong_induction_on
        generalizing idx sv sp b with
      | _ _ ih =>
        rw [P.commFrom_iff] at hc
        refine (P'.commFrom_iff orcV₂ orcP₂ idx sv sp b).mpr ?_
        by_cases hlt : idx < P.rounds
        · simp only [P', mapOracles, hlt, ↓reduceDIte] at hc ⊢
          exact OracleProg.forallOutcomes_mapOracle fQV fAV orcV₂ (hc.mono fun resV hres ↦
            OracleProg.forallOutcomes_mapOracle fQP fAP orcP₂ (hres.mono fun resP hp ↦
              ⟨hp.1, ih (P.rounds - (idx + 1)) (by omega) (idx + 1) _ _ _ hp.2 rfl⟩))
        · simp [P', mapOracles, hlt]
    exact haux 0 sv sp c (h sv hsv sp hsp)

/-! ### Definition 2.2: Tolerant Interactive Proofs of Proximity and Concrete Instances -/

/-- Tolerance gap `g := ε_f - ε_c` of an `(ε_c, ε_f)`-tolerant IPP (Definition 2.2,
`prelims.tex:89`). -/
@[expose]
def toleranceGap (ε_c ε_f : ℝ) : ℝ :=
  ε_f - ε_c

/-- Strict positivity `0 < toleranceGap ε_c ε_f` when `ε_c < ε_f`. -/
theorem toleranceGap_pos {ε_c ε_f : ℝ} (h : ε_c < ε_f) : 0 < toleranceGap ε_c ε_f :=
  sub_pos.mpr h

/-- Nonnegativity `0 ≤ toleranceGap ε_c ε_f` when `ε_c ≤ ε_f`. -/
theorem toleranceGap_nonneg {ε_c ε_f : ℝ} (h : ε_c ≤ ε_f) : 0 ≤ toleranceGap ε_c ε_f :=
  sub_nonneg.mpr h

/-- Upper bound `toleranceGap ε_c ε_f ≤ b` when `0 ≤ ε_c` and `ε_f ≤ b`. -/
theorem toleranceGap_le_of_le {ε_c ε_f b : ℝ} (h0 : 0 ≤ ε_c) (h1 : ε_f ≤ b) :
    toleranceGap ε_c ε_f ≤ b := by
  unfold toleranceGap; linarith

/-- Upper bound `toleranceGap ε_c ε_f ≤ 1` when `0 ≤ ε_c` and `ε_f ≤ 1`. -/
theorem toleranceGap_le_one {ε_c ε_f : ℝ} (h0 : 0 ≤ ε_c) (h1 : ε_f ≤ 1) :
    toleranceGap ε_c ε_f ≤ 1 :=
  toleranceGap_le_of_le h0 h1

/-- Additive recovery `ε_f = ε_c + toleranceGap ε_c ε_f`. -/
theorem eps_f_eq_add_toleranceGap (ε_c ε_f : ℝ) :
    ε_f = ε_c + toleranceGap ε_c ε_f := by
  unfold toleranceGap; ring

@[simp]
theorem add_toleranceGap (ε_c ε_f : ℝ) : ε_c + toleranceGap ε_c ε_f = ε_f := by
  unfold toleranceGap; ring

@[simp]
theorem sub_toleranceGap (ε_c ε_f : ℝ) : ε_f - toleranceGap ε_c ε_f = ε_c := by
  unfold toleranceGap; ring

/-- **Definition 2.2** (`\label{def:tolerant-ipp}`, `prelims.tex:52-111`): an `(ε_c, ε_f)`-tolerant
Interactive Proof of Proximity with completeness error `δ_c` and soundness error `δ_s`. -/
@[expose]
def IsTolerantIPPWithErrors {Inst : Type*} {QV AV QP AP X : Type}
    (distFn : Inst → ℝ) (orcV : Inst → QV → AV) (orcP : Inst → QP → AP) (sampD : Inst → PMF X)
    (ε_c ε_f δ_c δ_s : ℝ) (P : OracleProtocol QV AV QP AP X) : Prop :=
  0 ≤ ε_c ∧ ε_c < ε_f ∧ ε_f ≤ 1 ∧
    (∀ I : Inst, distFn I ≤ ε_c → 1 - δ_c ≤ P.honestAcceptProb (orcV I) (orcP I) (sampD I)) ∧
    (∀ I : Inst, ε_f < distFn I →
      ∀ C : CheatingProver P.rounds, P.acceptProbAgainst (orcV I) (sampD I) C ≤ δ_s)

/-- Standard `(ε_c, ε_f)`-tolerant IPP with completeness `≥ 2 / 3` and soundness `≤ 1 / 3`
(Definition 2.2, `prelims.tex:66-86`). -/
@[expose]
def IsTolerantIPP {Inst : Type*} {QV AV QP AP X : Type}
    (distFn : Inst → ℝ) (orcV : Inst → QV → AV) (orcP : Inst → QP → AP) (sampD : Inst → PMF X)
    (ε_c ε_f : ℝ) (P : OracleProtocol QV AV QP AP X) : Prop :=
  IsTolerantIPPWithErrors distFn orcV orcP sampD ε_c ε_f (1 / 3) (1 / 3) P

/-- Non-tolerant `ε_f`-IPP (`ε_c = 0`, `prelims.tex:96`). -/
@[expose]
def IsNonTolerantIPP {Inst : Type*} {QV AV QP AP X : Type}
    (distFn : Inst → ℝ) (orcV : Inst → QV → AV) (orcP : Inst → QP → AP) (sampD : Inst → PMF X)
    (ε_f : ℝ) (P : OracleProtocol QV AV QP AP X) : Prop :=
  IsTolerantIPP distFn orcV orcP sampD 0 ε_f P

/-- Perfect completeness (`Pr[⟨P_h, V⟩ accepts] = 1` on all `ε_c`-close instances,
`prelims.tex:98`). -/
@[expose]
def HasPerfectCompleteness {Inst : Type*} {QV AV QP AP X : Type}
    (distFn : Inst → ℝ) (orcV : Inst → QV → AV) (orcP : Inst → QP → AP) (sampD : Inst → PMF X)
    (ε_c : ℝ) (P : OracleProtocol QV AV QP AP X) : Prop :=
  ∀ I : Inst, distFn I ≤ ε_c → P.honestAcceptProb (orcV I) (orcP I) (sampD I) = 1

/-- Standalone property tester (`0` rounds of prover interaction, `prelims.tex:100`). -/
@[expose]
def IsPropertyTester {QV AV QP AP X : Type} (P : OracleProtocol QV AV QP AP X) : Prop :=
  P.rounds = 0

/-- A complexity family `(qV, qP, sV, sP, comm) : ℕ → ℕ` is **doubly sublinear (dsIPP)** in the
input size `n` if each component is `o(n)` as `n → ∞` (`prelims.tex:104-109`). -/
@[expose]
def IsDoublySublinear (qV qP sV sP comm : ℕ → ℕ) : Prop :=
  (fun n ↦ (qV n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n ↦ (qP n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n ↦ (sV n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n ↦ (sP n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n ↦ (comm n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))

/-- `(ε_c, ε_f)`-tolerant IPP with errors `(δ_c, δ_s)` for `HW_n(σ)` (Section 3). -/
@[expose]
def IsHWIPPWithErrors (n σ : ℕ) (ε_c ε_f δ_c δ_s : ℝ)
    (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit) : Prop :=
  IsTolerantIPPWithErrors
    (fun x : Fin n → Bool ↦ stringPropDist x (hammingWeightSet n σ))
    id id (fun _ ↦ unitPMF) ε_c ε_f δ_c δ_s P

/-- Standard `(ε_c, ε_f)`-tolerant IPP (completeness `≥ 2/3`, soundness `≤ 1/3`) for `HW_n(σ)`. -/
@[expose]
def IsHWIPP (n σ : ℕ) (ε_c ε_f : ℝ)
    (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit) : Prop :=
  IsHWIPPWithErrors n σ ε_c ε_f (1 / 3) (1 / 3) P

/-- `(ε_c, ε_f)`-tolerant IPP with errors `(δ_c, δ_s)` for black-box distributional weighted
Hamming-weight verification on domain `X` with public claim `σ` (Section 4.1). -/
@[expose]
def IsBlackBoxDWHWIPPWithErrors (X : Type) (σ ε_c ε_f δ_c δ_s : ℝ)
    (P : OracleProtocol X Bool X Bool X) : Prop :=
  IsTolerantIPPWithErrors
    (fun I : PMF X × (X → Bool) ↦ dwHWDist I.1 I.2 σ)
    Prod.snd Prod.snd Prod.fst ε_c ε_f δ_c δ_s P

/-- Standard `(2/3, 1/3)` black-box tolerant IPP for distributional weighted Hamming weight. -/
@[expose]
def IsBlackBoxDWHWIPP (X : Type) (σ ε_c ε_f : ℝ) (P : OracleProtocol X Bool X Bool X) : Prop :=
  IsBlackBoxDWHWIPPWithErrors X σ ε_c ε_f (1 / 3) (1 / 3) P

/-- Combined gray-box oracle query type `(Fin R → Bool) ⊕ X` (Definition 4.3). -/
abbrev GrayBoxQuery (R : ℕ) (X : Type) : Type :=
  (Fin R → Bool) ⊕ X

/-- Combined gray-box oracle answer type `X ⊕ Bool`. -/
abbrev GrayBoxAns (X : Type) : Type :=
  X ⊕ Bool

/-- Combined gray-box oracle answering `.inl r` with `.inl (G r)` and `.inr x` with `.inr (f x)`. -/
@[expose]
def grayBoxOracle {R : ℕ} {X : Type} (G : (Fin R → Bool) → X) (f : X → Bool) :
    GrayBoxQuery R X → GrayBoxAns X
  | .inl r => .inl (G r)
  | .inr x => .inr (f x)

/-- Valid `R`-bit gray-box weighted Hamming-weight instance `(D, G, f)` with `G(U_R) = D`. -/
structure GrayBoxInstance (R : ℕ) (X : Type) where
  /-- Unknown input distribution `D`. -/
  D : PMF X
  /-- Deterministic chosen-randomness sampling oracle `G : {0, 1}^R → X`. -/
  G : (Fin R → Bool) → X
  /-- Boolean evaluation oracle `f : X → Bool`. -/
  f : X → Bool
  /-- Gray-box sampling property `G(U_R) = D` (Definition 4.3). -/
  isSampler : IsGrayBoxSampler R D G

/-- `(ε_c, ε_f)`-tolerant IPP with errors `(δ_c, δ_s)` for `R`-bit gray-box weighted Hamming-weight
verification with public claim `σ` (Theorem 4.10). -/
@[expose]
def IsGrayBoxDWHWIPPWithErrors (R : ℕ) (X : Type) (σ ε_c ε_f δ_c δ_s : ℝ)
    (P : OracleProtocol (GrayBoxQuery R X) (GrayBoxAns X) (GrayBoxQuery R X) (GrayBoxAns X)
      PUnit) : Prop :=
  IsTolerantIPPWithErrors
    (fun I : GrayBoxInstance R X ↦ dwHWDist I.D I.f σ)
    (fun I ↦ grayBoxOracle I.G I.f) (fun I ↦ grayBoxOracle I.G I.f) (fun _ ↦ unitPMF)
    ε_c ε_f δ_c δ_s P

/-- Standard `(2/3, 1/3)` `R`-bit gray-box tolerant IPP for distributional weighted Hamming weight.
-/
@[expose]
def IsGrayBoxDWHWIPP (R : ℕ) (X : Type) (σ ε_c ε_f : ℝ)
    (P : OracleProtocol (GrayBoxQuery R X) (GrayBoxAns X) (GrayBoxQuery R X) (GrayBoxAns X)
      PUnit) : Prop :=
  IsGrayBoxDWHWIPPWithErrors R X σ ε_c ε_f (1 / 3) (1 / 3) P

end Papers.arxiv_2609_32007
