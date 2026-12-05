module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Böhler, Simon Daniel, David Richter,
   Pascal Weisenburger, Mira Mezini, "Mechanizing Choreographic Programs and Hoare Logic with
   State Transformers", arXiv:2608.16346, https://arxiv.org/abs/2608.16346. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16346.Defs

/-!
# Fuel-Based Interpreter: Partial Correctness and Monotonicity

Formalization of Section 3.6 (`sec:interp`) of *Mechanizing Choreographic Programs and
Hoare Logic with State Transformers* (`arXiv:2608.16346`).

## Main results

- `Papers.arxiv_2608_16346.seq_assoc`: Associativity of choreography sequencing
  (`lem:assoc`).
- `Papers.arxiv_2608_16346.step_seq_right`: Single-step compatibility with sequencing
  (`lemma:lift1`).
- `Papers.arxiv_2608_16346.stepStar_seq_right`: Multi-step compatibility with sequencing
  (`lemma:lift`).
- `Papers.arxiv_2608_16346.interp_sound`: Partial correctness of the fuel-based
  interpreter (Section 3.6, Theorem).
- `Papers.arxiv_2608_16346.interp_mono`: Monotonicity of the fuel-based interpreter in
  fuel (Section 3.6, Theorem).
-/

public section

namespace Papers.arxiv_2608_16346

universe u

variable {sig : Sig.{u}}

/-- Sequential composition of choreographies is associative
(Section 3.6, Lemma `lem:assoc`). -/
theorem seq_assoc (c₁ c₂ c₃ : Chor sig) :
    (c₁.seq c₂).seq c₃ = c₁.seq (c₂.seq c₃) := by
  induction c₁ with
  | run p e c ih => simp [ih]
  | com p q h v u c ih => simp [ih]
  | bcast p v c ih => simp [ih]
  | call f c ih => simp [ih]
  | done => rfl

/-- Single-step choreography transitions are preserved when sequencing a continuation on the
right (Section 3.6, Lemma `lemma:lift1`). -/
theorem step_seq_right {d : ProcEnv sig} {c c' : Chor sig} (c'' : Chor sig)
    {g g' : GState sig} {l : Label sig} (h : ChorStep d c g l c' g') :
    ChorStep d (c.seq c'') g l (c'.seq c'') g' := by
  induction h with
  | crun hg => exact ChorStep.crun hg
  | ccom hg => exact ChorStep.ccom hg
  | cdelayRun hdisj _ ih => exact ChorStep.cdelayRun hdisj ih
  | cdelayCom hdisj _ ih => exact ChorStep.cdelayCom hdisj ih
  | cbcast => exact ChorStep.cbcast
  | @ccall f c₀ g =>
    simp only [Chor.seq_call, seq_assoc]
    exact ChorStep.ccall

/-- Multi-step choreography transitions are preserved when sequencing a continuation on the
right (Section 3.6, Lemma `lemma:lift`). -/
theorem stepStar_seq_right {d : ProcEnv sig} {c c' : Chor sig} (c'' : Chor sig)
    {g g' : GState sig} (h : ChorStepStar d c g c' g') :
    ChorStepStar d (c.seq c'') g (c'.seq c'') g' := by
  have hmap : ∀ s₁ s₂ : Chor sig × GState sig,
      Relation.ReflTransGen (chorLTS d).UnlabelledTr s₁ s₂ →
      Relation.ReflTransGen (chorLTS d).UnlabelledTr (s₁.1.seq c'', s₁.2)
        (s₂.1.seq c'', s₂.2) := by
    intro s₁ s₂ hstar
    induction hstar with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨l, hst⟩
      exact Relation.ReflTransGen.tail ih ⟨l, step_seq_right c'' hst⟩
  exact hmap (c, g) (c', g') h

/-- Partial correctness of the fuel-based interpreter: whenever `c.interp d g n = some g'`,
the final state `g'` is reachable from `(c, g)` in the choreography operational semantics
(Section 3.6, Theorem "Partial Correctness of Interpreter"). -/
theorem interp_sound {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig} {n : ℕ}
    (h : c.interp d g n = some g') : ChorStepStar d c g .done g' := by
  induction n generalizing c g g' with
  | zero =>
    simp at h
  | succ m ih =>
    cases c with
    | run p e c₀ =>
      simp only [Chor.interp_run_succ] at h
      exact ChorStepStar.head (ChorStep.crun rfl) (ih h)
    | com p q hpq v u c₀ =>
      simp only [Chor.interp_com_succ] at h
      exact ChorStepStar.head (ChorStep.ccom rfl) (ih h)
    | bcast p v c₀ =>
      simp only [Chor.interp_bcast_succ] at h
      exact ChorStepStar.head ChorStep.cbcast (ih h)
    | call x c₀ =>
      simp only [Chor.interp_call_succ] at h
      cases hdx : (d x).interp d g m with
      | none => simp [hdx] at h
      | some g₁ =>
        rw [hdx] at h
        change c₀.interp d g₁ m = some g' at h
        have hbody : ChorStepStar d ((d x).seq c₀) g c₀ g₁ := by
          simpa only [Chor.seq_done_left] using stepStar_seq_right c₀ (ih hdx)
        exact ChorStepStar.head ChorStep.ccall (hbody.trans (ih h))
    | done =>
      simp only [Chor.interp_done_succ, Option.some.injEq] at h
      subst h
      exact Relation.ReflTransGen.refl

/-- Monotonicity of the fuel-based interpreter: if evaluation succeeds with fuel `n`, it
evaluates to the same state with fuel `n + 1` (Section 3.6, Theorem "Interpreter is
Monotonous"). -/
theorem interp_mono {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig} {n : ℕ}
    (h : c.interp d g n = some g') : c.interp d g (n + 1) = some g' := by
  induction n generalizing c g g' with
  | zero =>
    simp at h
  | succ m ih =>
    cases c with
    | run p e c₀ =>
      simp only [Chor.interp_run_succ] at h ⊢
      exact ih h
    | com p q hpq v u c₀ =>
      simp only [Chor.interp_com_succ] at h ⊢
      exact ih h
    | bcast p v c₀ =>
      simp only [Chor.interp_bcast_succ] at h ⊢
      exact ih h
    | call x c₀ =>
      simp only [Chor.interp_call_succ] at h ⊢
      cases hdx : (d x).interp d g m with
      | none => simp [hdx] at h
      | some g₁ =>
        rw [hdx] at h
        change c₀.interp d g₁ m = some g' at h
        rw [ih hdx]
        exact ih h
    | done =>
      simpa only [Chor.interp_done_succ] using h

/-- Monotonicity of the fuel-based interpreter for any larger fuel budget `m ≤ n`. -/
theorem interp_mono_le {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig} {m n : ℕ}
    (hmn : m ≤ n) (h : c.interp d g m = some g') : c.interp d g n = some g' := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact interp_mono ih

end Papers.arxiv_2608_16346
