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
import Papers.arxiv_2608_16346.Confluence
import Papers.arxiv_2608_16346.Interpreter
import Papers.arxiv_2608_16346.Projection

/-!
# Semantic Partial-Correctness Hoare Logic for Choreographies

Formalization of Section 3.8 (`sec:hoare`) of *Mechanizing Choreographic Programs and Hoare
Logic with State Transformers* (`arXiv:2608.16346`).

## Main results

- `Papers.arxiv_2608_16346.stepStar_seq_split`: Splitting a terminating execution of
  `c.seq c'` into terminating executions of `c` and `c'` (`lem:split`).
- `Papers.arxiv_2608_16346.hoare_conseq`, `Papers.arxiv_2608_16346.hoare_done`,
  `Papers.arxiv_2608_16346.hoare_seq`, `Papers.arxiv_2608_16346.hoare_run`,
  `Papers.arxiv_2608_16346.hoare_com`, `Papers.arxiv_2608_16346.hoare_bcast`,
  `Papers.arxiv_2608_16346.hoare_call`: Soundness of all seven Hoare logic rules in
  Figure 9 (`fig:hoare`, Section 3.8 Theorem).
-/

public section

namespace Papers.arxiv_2608_16346

universe u

variable {sig : Sig.{u}}

private theorem nstep_seq_split {d : ProcEnv sig} :
    ∀ n {c c' : Chor sig} {g g'' : GState sig},
      ChorNStep d n (c.seq c') g .done g'' →
      ∃ g', ChorStepStar d c g .done g' ∧ ChorStepStar d c' g' .done g'' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c c' g g'' hn
    rcases chor_progress d c g with rfl | ⟨c₁, l, g₁, hstep⟩
    · exact ⟨g, Relation.ReflTransGen.refl, hn.to_star⟩
    · have hlift : ChorStep d (c.seq c') g l (c₁.seq c') g₁ :=
        step_seq_right c' hstep
      rcases nstep_step_done hlift hn with ⟨k, rfl, hk⟩
      rcases ih k (Nat.lt_succ_self k) hk with ⟨g', hc₁, hc'⟩
      exact ⟨g', ChorStepStar.head hstep hc₁, hc'⟩

/-- Split lemma for `→⋆`: if `c.seq c'` terminates in state `g''`, then there exists an
intermediate state `g'` such that `c` terminates in `g'` and `c'` terminates from `g'` in
`g''` (Section 3.8, Lemma `lem:split`). -/
theorem stepStar_seq_split {d : ProcEnv sig} {c c' : Chor sig} {g g'' : GState sig}
    (h : ChorStepStar d (c.seq c') g .done g'') :
    ∃ g', ChorStepStar d c g .done g' ∧ ChorStepStar d c' g' .done g'' := by
  rcases h.exists_nstep with ⟨n, hn⟩
  exact nstep_seq_split n hn

/-- Rule `Hoare-Conseq`: strengthening the precondition and weakening the postcondition
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_conseq {d : ProcEnv sig} {P P' Q Q' : GState sig → Prop} {c : Chor sig}
    (h : HoareTriple d P' c Q') (hP : ∀ g, P g → P' g) (hQ : ∀ g, Q' g → Q g) :
    HoareTriple d P c Q := by
  rw [hoareTriple_iff] at h ⊢
  intro g g' hPg hstar
  exact hQ g' (h g g' (hP g hPg) hstar)

/-- Rule `Hoare-Done`: the terminated choreography preserves any state predicate
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_done {d : ProcEnv sig} (P : GState sig → Prop) :
    HoareTriple d P .done P := by
  rw [hoareTriple_iff]
  intro g g' hPg hstar
  rcases ChorStepStar.done_eq hstar with ⟨_, rfl⟩
  exact hPg

/-- Rule `Hoare-Seq`: sequential composition of Hoare triples
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_seq {d : ProcEnv sig} {P Q R : GState sig → Prop} {c c' : Chor sig}
    (hc : HoareTriple d P c Q) (hc' : HoareTriple d Q c' R) :
    HoareTriple d P (c.seq c') R := by
  rw [hoareTriple_iff] at hc hc' ⊢
  intro g g'' hPg hstar
  rcases stepStar_seq_split hstar with ⟨g', h₁, h₂⟩
  exact hc' g' g'' (hc g g' hPg h₁) h₂

/-- Rule `Hoare-Run`: weakest-precondition rule for local method execution
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_run {d : ProcEnv sig} {P Q : GState sig → Prop}
    (p : sig.Role) (e : sig.Method p) {c : Chor sig}
    (hc : HoareTriple d P c Q) :
    HoareTriple d (fun g ↦ P (g.update p (sig.I p e (g p)))) (.run p e c) Q := by
  rw [hoareTriple_iff] at hc ⊢
  intro g g' hPg hstar
  have hstep : ChorStep d (.run p e c) g (.run p) c (g.update p (sig.I p e (g p))) :=
    ChorStep.crun rfl
  exact hc _ g' hPg (step_done hstep hstar)

/-- Rule `Hoare-Com`: weakest-precondition rule for point-to-point communication
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_com {d : ProcEnv sig} {m : Type u} {M Q : GState sig → Prop}
    (p q : sig.Role) (hpq : p ≠ q) (v : sig.LState p → m)
    (u : sig.LState q → m → sig.LState q) {c : Chor sig}
    (hc : HoareTriple d M c Q) :
    HoareTriple d (fun g ↦ M (g.update q (u (g q) (v (g p))))) (.com p q hpq v u c) Q := by
  rw [hoareTriple_iff] at hc ⊢
  intro g g' hMg hstar
  have hstep : ChorStep d (.com p q hpq v u c) g (.com p q) c
      (g.update q (u (g q) (v (g p)))) :=
    ChorStep.ccom rfl
  exact hc _ g' hMg (step_done hstep hstar)

/-- Rule `Hoare-Bcast`: branching rule for broadcasts
(Figure 9, Section 3.8 Theorem). -/
theorem hoare_bcast {d : ProcEnv sig} {m : Type u} {M : m → GState sig → Prop}
    {Q : GState sig → Prop} (p : sig.Role) (v : sig.LState p → m) {c : m → Chor sig}
    (hc : ∀ x, HoareTriple d (M x) (c x) Q) :
    HoareTriple d (fun g ↦ M (v (g p)) g) (.bcast p v c) Q := by
  rw [hoareTriple_iff]
  intro g g' hMg hstar
  have hstep : ChorStep d (.bcast p v c) g (.bcast p) (c (v (g p))) g :=
    ChorStep.cbcast
  exact (hoareTriple_iff.mp (hc (v (g p)))) g g' hMg (step_done hstep hstar)

/-- Rule `Hoare-Call`: procedure call rule (Figure 9, Section 3.8 Theorem). -/
theorem hoare_call {d : ProcEnv sig} {P M Q : GState sig → Prop}
    (f : sig.Func) {c : Chor sig}
    (hf : HoareTriple d P (d f) M) (hc : HoareTriple d M c Q) :
    HoareTriple d P (.call f c) Q := by
  rw [hoareTriple_iff]
  intro g g' hPg hstar
  have hstep : ChorStep d (.call f c) g .call ((d f).seq c) g := ChorStep.ccall
  exact (hoareTriple_iff.mp (hoare_seq hf hc)) g g' hPg (step_done hstep hstar)

end Papers.arxiv_2608_16346
