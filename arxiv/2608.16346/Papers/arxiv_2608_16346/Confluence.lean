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

public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2608_16346.Defs
import Cslib.Foundations.Relation.Confluence

/-!
# Confluence of the Choreography Operational Semantics

Formalization of Section 3.7 (`sec:confluence`) of *Mechanizing Choreographic Programs and
Hoare Logic with State Transformers* (`arXiv:2608.16346`), reusing
`Cslib.Foundations.Relation.Confluence` (`Relation.Confluent`,
`Relation.StronglyConfluent.to_confluent`) and `Cslib.LTS.Deterministic`.

## Main results

- `Papers.arxiv_2608_16346.chorStep_diamond`: Diamond property for distinct-label steps
  (Section 3.7, Lemma "Diamond").
- `Papers.arxiv_2608_16346.chorStep_deterministic`,
  `Papers.arxiv_2608_16346.chorLTS_deterministic`: Label determinism of choreography
  steps (Section 3.7, Lemma).
- `Papers.arxiv_2608_16346.chorStep_eq_or_disjoint`: Any two steps from a common
  configuration have equal or disjoint labels (Section 3.7, Lemma).
- `Papers.arxiv_2608_16346.chorLTS_confluent`,
  `Papers.arxiv_2608_16346.confluence`: Confluence of the choreography semantics
  (Section 3.7, Theorem "Confluence").
- `Papers.arxiv_2608_16346.step_done`: Single-step preservation of termination and final
  state (`lem:stepdone`).
-/

public section

namespace Papers.arxiv_2608_16346

universe u

variable {sig : Sig.{u}}

private theorem chorStep_preserves_disjoint_state {d : ProcEnv sig} {c c' : Chor sig}
    {g g' : GState sig} {p : sig.Role} {l : Label sig}
    (hdisj : (Label.run p).disjoint l) (hstep : ChorStep d c g l c' g') :
    g' p = g p := by
  induction hstep with
  | @crun q _ _ _ _ hg =>
    have hpq : p ≠ q := (Label.disjoint_run_run p q).mp hdisj
    rw [hg, GState.update_of_ne hpq]
  | @ccom _ q r _ _ _ _ _ _ hg =>
    rw [Label.disjoint_run_com_iff] at hdisj
    rw [hg, GState.update_of_ne hdisj.2]
  | cdelayRun _ _ ih => exact ih hdisj
  | cdelayCom _ _ ih => exact ih hdisj
  | cbcast => exact False.elim (Label.not_disjoint_bcast_right _ _ hdisj)
  | ccall => exact False.elim (Label.not_disjoint_call_right _ hdisj)

private theorem chorStep_update_disjoint {d : ProcEnv sig} {c c' : Chor sig}
    {g g' : GState sig} {p : sig.Role} {l : Label sig} (x : sig.LState p)
    (hdisj : (Label.run p).disjoint l) (hstep : ChorStep d c g l c' g') :
    ChorStep d c (g.update p x) l c' (g'.update p x) := by
  induction hstep with
  | @crun q e c₀ g₀ g₀' hg =>
    have hpq : p ≠ q := (Label.disjoint_run_run p q).mp hdisj
    refine ChorStep.crun ?_
    rw [hg, GState.update_of_ne hpq.symm, GState.update_comm hpq.symm]
  | @ccom m q r hqr v u c₀ g₀ g₀' hg =>
    rw [Label.disjoint_run_com_iff] at hdisj
    refine ChorStep.ccom ?_
    rw [hg, GState.update_of_ne hdisj.1.symm, GState.update_of_ne hdisj.2.symm,
      GState.update_comm hdisj.2.symm]
  | cdelayRun hdisj' _ ih =>
    exact ChorStep.cdelayRun hdisj' (ih hdisj)
  | cdelayCom hdisj' _ ih =>
    exact ChorStep.cdelayCom hdisj' (ih hdisj)
  | cbcast => exact False.elim (Label.not_disjoint_bcast_right _ _ hdisj)
  | ccall => exact False.elim (Label.not_disjoint_call_right _ hdisj)

/-- Diamond property: two choreography steps from the same configuration with distinct labels
can be joined in one step each (Section 3.7, Lemma "Diamond"). -/
theorem chorStep_diamond {d : ProcEnv sig} {c c₁ c₂ : Chor sig} {g g₁ g₂ : GState sig}
    {l₁ l₂ : Label sig} (h₁ : ChorStep d c g l₁ c₁ g₁) (h₂ : ChorStep d c g l₂ c₂ g₂)
    (hne : l₁ ≠ l₂) :
    ∃ c₃ g₃, ChorStep d c₁ g₁ l₂ c₃ g₃ ∧ ChorStep d c₂ g₂ l₁ c₃ g₃ := by
  induction c generalizing c₁ c₂ g g₁ g₂ l₁ l₂ with
  | done => exact False.elim h₁.not_done
  | bcast p v c₀ _ =>
    cases h₁
    cases h₂
    exact False.elim (hne rfl)
  | call f c₀ _ =>
    cases h₁
    cases h₂
    exact False.elim (hne rfl)
  | run p e c₀ ih =>
    cases h₁ with
    | crun hg₁ =>
      cases h₂ with
      | crun => exact False.elim (hne rfl)
      | @cdelayRun _ _ _ c₂' _ _ _ hdisj₂ hstep₂ =>
        have hgp : g₂ p = g p := chorStep_preserves_disjoint_state hdisj₂ hstep₂
        refine ⟨c₂', g₂.update p (sig.I p e (g p)), ?_, ?_⟩
        · rw [hg₁]
          exact chorStep_update_disjoint (sig.I p e (g p)) hdisj₂ hstep₂
        · exact ChorStep.crun (by rw [hgp])
    | @cdelayRun _ _ _ c₁' _ _ _ hdisj₁ hstep₁ =>
      cases h₂ with
      | crun hg₂ =>
        have hgp : g₁ p = g p := chorStep_preserves_disjoint_state hdisj₁ hstep₁
        refine ⟨c₁', g₁.update p (sig.I p e (g p)), ?_, ?_⟩
        · exact ChorStep.crun (by rw [hgp])
        · rw [hg₂]
          exact chorStep_update_disjoint (sig.I p e (g p)) hdisj₁ hstep₁
      | cdelayRun hdisj₂ hstep₂ =>
        rcases ih hstep₁ hstep₂ hne with ⟨c₃, g₃, h₁₃, h₂₃⟩
        exact ⟨.run p e c₃, g₃, ChorStep.cdelayRun hdisj₂ h₁₃, ChorStep.cdelayRun hdisj₁ h₂₃⟩
  | com p q hpq v u c₀ ih =>
    cases h₁ with
    | ccom hg₁ =>
      cases h₂ with
      | ccom => exact False.elim (hne rfl)
      | @cdelayCom _ _ _ _ _ _ _ c₂' _ _ _ hdisj₂ hstep₂ =>
        have hdp : (Label.run p).disjoint l₂ := Label.disjoint_run_left_of_com hdisj₂
        have hdq : (Label.run q).disjoint l₂ := Label.disjoint_run_right_of_com hdisj₂
        have hgp : g₂ p = g p := chorStep_preserves_disjoint_state hdp hstep₂
        have hgq : g₂ q = g q := chorStep_preserves_disjoint_state hdq hstep₂
        refine ⟨c₂', g₂.update q (u (g q) (v (g p))), ?_, ?_⟩
        · rw [hg₁]
          exact chorStep_update_disjoint (u (g q) (v (g p))) hdq hstep₂
        · exact ChorStep.ccom (by rw [hgp, hgq])
    | @cdelayCom _ _ _ _ _ _ _ c₁' _ _ _ hdisj₁ hstep₁ =>
      cases h₂ with
      | ccom hg₂ =>
        have hdp : (Label.run p).disjoint l₁ := Label.disjoint_run_left_of_com hdisj₁
        have hdq : (Label.run q).disjoint l₁ := Label.disjoint_run_right_of_com hdisj₁
        have hgp : g₁ p = g p := chorStep_preserves_disjoint_state hdp hstep₁
        have hgq : g₁ q = g q := chorStep_preserves_disjoint_state hdq hstep₁
        refine ⟨c₁', g₁.update q (u (g q) (v (g p))), ?_, ?_⟩
        · exact ChorStep.ccom (by rw [hgp, hgq])
        · rw [hg₂]
          exact chorStep_update_disjoint (u (g q) (v (g p))) hdq hstep₁
      | cdelayCom hdisj₂ hstep₂ =>
        rcases ih hstep₁ hstep₂ hne with ⟨c₃, g₃, h₁₃, h₂₃⟩
        exact ⟨.com p q hpq v u c₃, g₃,
          ChorStep.cdelayCom hdisj₂ h₁₃, ChorStep.cdelayCom hdisj₁ h₂₃⟩

/-- Label determinism: two steps from the same configuration with the same label reach the
same choreography and global state (Section 3.7, Lemma). -/
theorem chorStep_deterministic {d : ProcEnv sig} {c c' c'' : Chor sig}
    {g g' g'' : GState sig} {l : Label sig}
    (h₁ : ChorStep d c g l c' g') (h₂ : ChorStep d c g l c'' g'') :
    c' = c'' ∧ g' = g'' := by
  induction h₁ generalizing c'' g'' with
  | crun hg₁ =>
    cases h₂ with
    | crun hg₂ => exact ⟨rfl, hg₁.trans hg₂.symm⟩
    | cdelayRun hdisj => exact False.elim (Label.not_disjoint_self _ hdisj)
  | ccom hg₁ =>
    cases h₂ with
    | ccom hg₂ => exact ⟨rfl, hg₁.trans hg₂.symm⟩
    | cdelayCom hdisj => exact False.elim (Label.not_disjoint_self _ hdisj)
  | cdelayRun hdisj₁ _ ih =>
    cases h₂ with
    | crun => exact False.elim (Label.not_disjoint_self _ hdisj₁)
    | cdelayRun _ hstep₂ =>
      rcases ih hstep₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cdelayCom hdisj₁ _ ih =>
    cases h₂ with
    | ccom => exact False.elim (Label.not_disjoint_self _ hdisj₁)
    | cdelayCom _ hstep₂ =>
      rcases ih hstep₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cbcast =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | ccall =>
    cases h₂
    exact ⟨rfl, rfl⟩

/-- The choreography labelled transition system `chorLTS d` is deterministic in the sense
of `Cslib.LTS.Deterministic`. -/
theorem chorLTS_deterministic (d : ProcEnv sig) : (chorLTS d).Deterministic := by
  refine ⟨fun ⟨c, g⟩ l ⟨c₁, g₁⟩ ⟨c₂, g₂⟩ h₁ h₂ ↦ ?_⟩
  rcases chorStep_deterministic h₁ h₂ with ⟨rfl, rfl⟩
  rfl

/-- Any two steps enabled from the same configuration have either equal or disjoint labels
(Section 3.7, Lemma). -/
theorem chorStep_eq_or_disjoint {d : ProcEnv sig} {c c' c'' : Chor sig}
    {g g' g'' : GState sig} {l₁ l₂ : Label sig}
    (h₁ : ChorStep d c g l₁ c' g') (h₂ : ChorStep d c g l₂ c'' g'') :
    l₁ = l₂ ∨ l₁.disjoint l₂ := by
  induction h₁ generalizing c'' g'' l₂ with
  | crun =>
    cases h₂ with
    | crun => exact Or.inl rfl
    | cdelayRun hdisj => exact Or.inr hdisj
  | ccom =>
    cases h₂ with
    | ccom => exact Or.inl rfl
    | cdelayCom hdisj => exact Or.inr hdisj
  | cdelayRun hdisj₁ _ ih =>
    cases h₂ with
    | crun => exact Or.inr (Label.disjoint_symm hdisj₁)
    | cdelayRun _ hstep₂ => exact ih hstep₂
  | cdelayCom hdisj₁ _ ih =>
    cases h₂ with
    | ccom => exact Or.inr (Label.disjoint_symm hdisj₁)
    | cdelayCom _ hstep₂ => exact ih hstep₂
  | cbcast =>
    cases h₂
    exact Or.inl rfl
  | ccall =>
    cases h₂
    exact Or.inl rfl

/-- The unlabelled choreography step relation is strongly confluent, hence confluent via
`Cslib.Foundations.Relation.Confluence`. -/
theorem chorLTS_confluent (d : ProcEnv sig) :
    Relation.Confluent (chorLTS d).UnlabelledTr := by
  apply Relation.StronglyConfluent.to_confluent
  rintro ⟨c, g⟩ ⟨c₁, g₁⟩ ⟨c₂, g₂⟩ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
  classical
  by_cases heq : l₁ = l₂
  · subst heq
    rcases chorStep_deterministic h₁ h₂ with ⟨rfl, rfl⟩
    exact ⟨(c₁, g₁), Relation.ReflGen.refl, Relation.ReflTransGen.refl⟩
  · rcases chorStep_diamond h₁ h₂ heq with ⟨c₃, g₃, h₁₃, h₂₃⟩
    exact ⟨(c₃, g₃), Relation.ReflGen.single ⟨l₂, h₁₃⟩, Relation.ReflTransGen.single ⟨l₁, h₂₃⟩⟩

/-- Confluence of the choreography operational semantics: any two multi-step reductions
from a common configuration can be joined (Section 3.7, Theorem "Confluence"). -/
theorem confluence {d : ProcEnv sig} {c c₁ c₂ : Chor sig} {g g₁ g₂ : GState sig}
    (h₁ : ChorStepStar d c g c₁ g₁) (h₂ : ChorStepStar d c g c₂ g₂) :
    ∃ c₃ g₃, ChorStepStar d c₁ g₁ c₃ g₃ ∧ ChorStepStar d c₂ g₂ c₃ g₃ := by
  rcases chorLTS_confluent d h₁ h₂ with ⟨⟨c₃, g₃⟩, h₁₃, h₂₃⟩
  exact ⟨c₃, g₃, h₁₃, h₂₃⟩

/-- If a configuration terminates in state `g''`, then taking any single step leads to a
configuration that still terminates in the same state `g''`
(Section 3.7, Lemma `lem:stepdone`). -/
theorem step_done {d : ProcEnv sig} {c c' : Chor sig} {g g' g'' : GState sig}
    {l : Label sig} (hstep : ChorStep d c g l c' g')
    (hstar : ChorStepStar d c g .done g'') : ChorStepStar d c' g' .done g'' := by
  rcases confluence (Relation.ReflTransGen.single ⟨l, hstep⟩) hstar with
    ⟨c₃, g₃, h₁₃, h₂₃⟩
  rcases ChorStepStar.done_eq h₂₃ with ⟨rfl, rfl⟩
  exact h₁₃

/-- Length-tracking analogue of `step_done`: if `(c, g)` terminates in `n` steps and can take
a single step to `(c', g')`, then `n = k + 1` and `(c', g')` terminates in `k` steps. -/
theorem nstep_step_done {d : ProcEnv sig} {n : ℕ} {c c' : Chor sig}
    {g g' g'' : GState sig} {l : Label sig}
    (hstep : ChorStep d c g l c' g') (hn : ChorNStep d n c g .done g'') :
    ∃ k, n = k + 1 ∧ ChorNStep d k c' g' .done g'' := by
  induction n generalizing c c' g g' l with
  | zero =>
    have heq := Relation.RelatesInSteps.zero hn
    cases heq
    exact False.elim hstep.not_done
  | succ k ih =>
    rcases hn.succ' with ⟨⟨c₂, g₂⟩, ⟨l₂, h₂⟩, hk⟩
    classical
    by_cases heq : l = l₂
    · subst heq
      rcases chorStep_deterministic hstep h₂ with ⟨rfl, rfl⟩
      exact ⟨k, rfl, hk⟩
    · rcases chorStep_diamond hstep h₂ heq with ⟨c₃, g₃, h₁₃, h₂₃⟩
      rcases ih h₂₃ hk with ⟨m, rfl, hm⟩
      exact ⟨m + 1, rfl, ChorNStep.step h₁₃ hm⟩

end Papers.arxiv_2608_16346
