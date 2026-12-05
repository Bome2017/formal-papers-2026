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
# Endpoint Projection Correctness, Progress, and Deadlock Freedom

Formalization of Section 3.5 of *Mechanizing Choreographic Programs and Hoare Logic with
State Transformers* (`arXiv:2608.16346`).

## Main results

- `Papers.arxiv_2608_16346.proj_seq`: Projection distributes over sequential composition
  (Section 3.5, Lemma).
- `Papers.arxiv_2608_16346.completeness`: Completeness of endpoint projection
  (`thm-completeness`).
- `Papers.arxiv_2608_16346.soundness`: Soundness of endpoint projection (Section 3.5,
  Theorem).
- `Papers.arxiv_2608_16346.chor_progress`: Choreography progress (`thm-chor-progress`).
- `Papers.arxiv_2608_16346.net_progress`: Network progress (`thm-net-progress`).
- `Papers.arxiv_2608_16346.deadlock_freedom`: Deadlock freedom for projected networks
  (Section 3.5, Theorem).
-/

public section

namespace Papers.arxiv_2608_16346

universe u

variable {sig : Sig.{u}}

private theorem proj_run_update {p q : sig.Role} (hqp : q ≠ p) (e : sig.Method p)
    {c₀ c₀' : Chor sig} {b : Proc sig q} (hproj : c₀'.proj = c₀.proj.update q b) :
    (Chor.run p e c₀').proj = (Chor.run p e c₀).proj.update q b := by
  let _ := sig.decRole
  funext r
  by_cases hrq : r = q
  · subst hrq
    have hq := congrFun hproj r
    rw [Netw.update_self] at hq
    rw [Chor.proj_run_ne hqp, Netw.update_self, hq]
  · by_cases hrp : r = p
    · subst hrp
      have hp := congrFun hproj r
      rw [Netw.update_of_ne hqp.symm] at hp
      rw [Chor.proj_run_self, Netw.update_of_ne hrq, Chor.proj_run_self, hp]
    · have hr := congrFun hproj r
      rw [Netw.update_of_ne hrq] at hr
      rw [Chor.proj_run_ne hrp, Netw.update_of_ne hrq, Chor.proj_run_ne hrp, hr]

private theorem proj_run_update2 {p q r : sig.Role} (hqp : q ≠ p) (hrp : r ≠ p)
    (e : sig.Method p) {c₀ c₀' : Chor sig} {b₁ : Proc sig q} {b₂ : Proc sig r}
    (hproj : c₀'.proj = (c₀.proj.update q b₁).update r b₂) :
    (Chor.run p e c₀').proj = ((Chor.run p e c₀).proj.update q b₁).update r b₂ := by
  let _ := sig.decRole
  funext s
  by_cases hsr : s = r
  · subst hsr
    have hr := congrFun hproj s
    rw [Netw.update_self] at hr
    rw [Chor.proj_run_ne hrp, Netw.update_self, hr]
  · by_cases hsq : s = q
    · subst hsq
      have hq := congrFun hproj s
      rw [Netw.update_of_ne hsr, Netw.update_self] at hq
      rw [Chor.proj_run_ne hqp, Netw.update_of_ne hsr, Netw.update_self, hq]
    · by_cases hsp : s = p
      · subst hsp
        have hp := congrFun hproj s
        rw [Netw.update_of_ne hrp.symm, Netw.update_of_ne hqp.symm] at hp
        rw [Chor.proj_run_self, Netw.update_of_ne hsr, Netw.update_of_ne hsq,
          Chor.proj_run_self, hp]
      · have hs := congrFun hproj s
        rw [Netw.update_of_ne hsr, Netw.update_of_ne hsq] at hs
        rw [Chor.proj_run_ne hsp, Netw.update_of_ne hsr, Netw.update_of_ne hsq,
          Chor.proj_run_ne hsp, hs]

private theorem proj_com_update {m : Type u} {p q r : sig.Role} (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (v : sig.LState p → m)
    (u : sig.LState q → m → sig.LState q) {c₀ c₀' : Chor sig} {b : Proc sig r}
    (hproj : c₀'.proj = c₀.proj.update r b) :
    (Chor.com p q hpq v u c₀').proj = (Chor.com p q hpq v u c₀).proj.update r b := by
  let _ := sig.decRole
  funext s
  by_cases hsr : s = r
  · subst hsr
    have hr := congrFun hproj s
    rw [Netw.update_self] at hr
    rw [Chor.proj_com_other hpq hrp hrq, Netw.update_self, hr]
  · by_cases hsp : s = p
    · subst hsp
      have hp := congrFun hproj s
      rw [Netw.update_of_ne hrp.symm] at hp
      rw [Chor.proj_com_sender, Netw.update_of_ne hsr, Chor.proj_com_sender, hp]
    · by_cases hsq : s = q
      · subst hsq
        have hq := congrFun hproj s
        rw [Netw.update_of_ne hrq.symm] at hq
        rw [Chor.proj_com_receiver, Netw.update_of_ne hsr, Chor.proj_com_receiver, hq]
      · have hs := congrFun hproj s
        rw [Netw.update_of_ne hsr] at hs
        rw [Chor.proj_com_other hpq hsp hsq, Netw.update_of_ne hsr,
          Chor.proj_com_other hpq hsp hsq, hs]

private theorem proj_com_update2 {m : Type u} {p q r s : sig.Role} (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (v : sig.LState p → m) (u : sig.LState q → m → sig.LState q)
    {c₀ c₀' : Chor sig} {b₁ : Proc sig r} {b₂ : Proc sig s}
    (hproj : c₀'.proj = (c₀.proj.update r b₁).update s b₂) :
    (Chor.com p q hpq v u c₀').proj =
      ((Chor.com p q hpq v u c₀).proj.update r b₁).update s b₂ := by
  let _ := sig.decRole
  funext t
  by_cases hts : t = s
  · subst hts
    have hs := congrFun hproj t
    rw [Netw.update_self] at hs
    rw [Chor.proj_com_other hpq hsp hsq, Netw.update_self, hs]
  · by_cases htr : t = r
    · subst htr
      have hr := congrFun hproj t
      rw [Netw.update_of_ne hts, Netw.update_self] at hr
      rw [Chor.proj_com_other hpq hrp hrq, Netw.update_of_ne hts, Netw.update_self, hr]
    · by_cases htp : t = p
      · subst htp
        have hp := congrFun hproj t
        rw [Netw.update_of_ne hsp.symm, Netw.update_of_ne hrp.symm] at hp
        rw [Chor.proj_com_sender, Netw.update_of_ne hts, Netw.update_of_ne htr,
          Chor.proj_com_sender, hp]
      · by_cases htq : t = q
        · subst htq
          have hq := congrFun hproj t
          rw [Netw.update_of_ne hsq.symm, Netw.update_of_ne hrq.symm] at hq
          rw [Chor.proj_com_receiver, Netw.update_of_ne hts, Netw.update_of_ne htr,
            Chor.proj_com_receiver, hq]
        · have ht := congrFun hproj t
          rw [Netw.update_of_ne hts, Netw.update_of_ne htr] at ht
          rw [Chor.proj_com_other hpq htp htq, Netw.update_of_ne hts,
            Netw.update_of_ne htr, Chor.proj_com_other hpq htp htq, ht]

/-- Endpoint projection distributes over sequential composition
(Section 3.5, Lemma "Projection distributes over composition"). -/
theorem proj_seq (c c' : Chor sig) (p : sig.Role) :
    (c.seq c').proj p = (c.proj p).seq (c'.proj p) := by
  let _ := sig.decRole
  induction c with
  | run q e c₀ ih =>
    by_cases hpq : p = q
    · subst hpq
      simp [ih]
    · simp [hpq, ih]
  | com q r hqr v u c₀ ih =>
    by_cases hpq : p = q
    · subst hpq
      simp [ih]
    · by_cases hpr : p = r
      · subst hpr
        simp [ih]
      · simp [hpq, hpr, ih]
  | bcast q v c₀ ih =>
    by_cases hpq : p = q
    · subst hpq
      simp [ih]
    · simp [hpq, ih]
  | call f c₀ ih =>
    simp [ih]
  | done =>
    simp

/-- Completeness of endpoint projection: every choreography step is matched by a network
step between the projected networks (Section 3.5, Theorem `thm-completeness`). -/
theorem completeness {d : ProcEnv sig} {c c' : Chor sig} {g g' : GState sig} {l : Label sig}
    (h : ChorStep d c g l c' g') : NetStep d c.proj g l c'.proj g' := by
  let _ := sig.decRole
  induction h with
  | @crun p e c₀ g g' hg =>
    refine NetStep.nrun hg (Chor.proj_run_self p e c₀) ?_
    funext r
    by_cases hrp : r = p
    · subst hrp
      simp
    · simp [hrp]
  | @ccom m p q hpq v u c₀ g g' hg =>
    refine NetStep.ncom (Chor.proj_com_sender p q hpq v u c₀)
      (Chor.proj_com_receiver p q hpq v u c₀) ?_ hg
    funext r
    by_cases hrq : r = q
    · subst hrq
      simp
    · by_cases hrp : r = p
      · subst hrp
        simp [hrq]
      · simp [hrp, hrq]
  | @cdelayRun p e c₀ c₀' g g' l hdisj _ ih =>
    cases ih with
    | @nrun q e' b _ _ _ _ hg hn hm =>
      have hqp : q ≠ p := Ne.symm ((Label.disjoint_run_run p q).mp hdisj)
      exact NetStep.nrun hg (by rw [Chor.proj_run_ne hqp, hn]) (proj_run_update hqp e hm)
    | @ncom ty q r v' u' b₁ b₂ _ _ _ _ hnp hnq hm hg =>
      rw [Label.disjoint_run_com_iff] at hdisj
      have hqp : q ≠ p := hdisj.1.symm
      have hrp : r ≠ p := hdisj.2.symm
      exact NetStep.ncom (by rw [Chor.proj_run_ne hqp, hnp])
        (by rw [Chor.proj_run_ne hrp, hnq]) (proj_run_update2 hqp hrp e hm) hg
    | nbcast =>
      exact False.elim (Label.not_disjoint_bcast_right _ _ hdisj)
    | ncall =>
      exact False.elim (Label.not_disjoint_call_right _ hdisj)
  | @cdelayCom m p q hpq v u c₀ c₀' g g' l hdisj _ ih =>
    cases ih with
    | @nrun r e' b _ _ _ _ hg hn hm =>
      rw [Label.disjoint_com_run_iff] at hdisj
      have hrp : r ≠ p := hdisj.1.symm
      have hrq : r ≠ q := hdisj.2.symm
      exact NetStep.nrun hg (by rw [Chor.proj_com_other hpq hrp hrq, hn])
        (proj_com_update hpq hrp hrq v u hm)
    | @ncom ty r s v' u' b₁ b₂ _ _ _ _ hnp hnq hm hg =>
      rw [Label.disjoint_com_com_iff] at hdisj
      have hrp : r ≠ p := hdisj.1.symm
      have hsp : s ≠ p := hdisj.2.1.symm
      have hrq : r ≠ q := hdisj.2.2.1.symm
      have hsq : s ≠ q := hdisj.2.2.2.symm
      exact NetStep.ncom (by rw [Chor.proj_com_other hpq hrp hrq, hnp])
        (by rw [Chor.proj_com_other hpq hsp hsq, hnq])
        (proj_com_update2 hpq hrp hrq hsp hsq v u hm) hg
    | nbcast =>
      exact False.elim (Label.not_disjoint_bcast_right _ _ hdisj)
    | ncall =>
      exact False.elim (Label.not_disjoint_call_right _ hdisj)
  | @cbcast m p v c₀ g =>
    exact NetStep.nbcast (Chor.proj_bcast_self p v c₀)
      (fun q hqp ↦ ⟨fun x ↦ (c₀ x).proj q, Chor.proj_bcast_ne hqp v c₀⟩)
      rfl (fun _ _ ↦ rfl)
  | @ccall f c₀ g =>
    exact NetStep.ncall (b := c₀.proj) (fun r ↦ Chor.proj_call f c₀ r)
      (fun r ↦ proj_seq (d f) c₀ r)

/-- Soundness of endpoint projection: every step taken by a projected network corresponds
to a choreography step whose projection equals the target network (Section 3.5, Theorem). -/
theorem soundness {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig} {l : Label sig}
    {n : Netw sig} (h : NetStep d c.proj g l n g') :
    ∃ c' : Chor sig, n = c'.proj ∧ ChorStep d c g l c' g' := by
  let _ := sig.decRole
  induction c generalizing n g g' l with
  | done =>
    cases h with
    | nrun _ hn => simp at hn
    | ncall hn =>
      have hdef := hn sig.inhRole.default
      simp at hdef
    | ncom hnp => simp at hnp
    | nbcast hnp => simp at hnp
  | call f c₀ _ =>
    cases h with
    | nrun _ hn => simp at hn
    | ncom hnp => simp at hnp
    | nbcast hnp => simp at hnp
    | @ncall f' b _ _ _ hn hm =>
      have hdef := hn sig.inhRole.default
      simp only [Chor.proj_call, Proc.call.injEq] at hdef
      rcases hdef with ⟨hf, _⟩
      subst hf
      have hb : ∀ p, b p = c₀.proj p := by
        intro p
        have hp := hn p
        simp only [Chor.proj_call, Proc.call.injEq] at hp
        exact hp.2.symm
      refine ⟨(d f).seq c₀, ?_, ChorStep.ccall⟩
      funext p
      rw [hm p, hb p, proj_seq]
  | bcast p v c₀ _ =>
    cases h with
    | @nrun q _ _ _ _ _ _ _ hn =>
      by_cases hqp : q = p
      · subst hqp
        simp at hn
      · simp [hqp] at hn
    | ncall hn =>
      have hp := hn p
      simp at hp
    | @ncom _ q _ _ _ _ _ _ _ _ _ hnp =>
      by_cases hqp : q = p
      · subst hqp
        simp at hnp
      · simp [hqp] at hnp
    | @nbcast ty q v' b _ _ _ hnp fsub hmp hmq =>
      by_cases hqp : q = p
      · subst hqp
        rw [Chor.proj_bcast_self] at hnp
        cases hnp
        refine ⟨c₀ (v (g q)), ?_, ChorStep.cbcast⟩
        funext r
        by_cases hrq : r = q
        · subst hrq
          exact hmp
        · have hmr := hmq r hrq
          rcases hfr : fsub r hrq with ⟨b', hb'⟩
          rw [hfr] at hmr
          have hlisten : Proc.listen q (fun x ↦ (c₀ x).proj r) = Proc.listen q b' :=
            (Chor.proj_bcast_ne hrq v c₀).symm.trans hb'
          cases hlisten
          exact hmr
      · simp [hqp] at hnp
  | run p e c₀ ih =>
    cases h with
    | ncall hn =>
      have hp := hn p
      simp at hp
    | @nbcast _ q _ _ _ _ _ hnp fsub =>
      by_cases hpq : p = q
      · subst hpq
        simp at hnp
      · have hp := (fsub p hpq).2
        simp at hp
    | @nrun q e' b _ _ _ _ hg hn hm =>
      by_cases hqp : q = p
      · subst hqp
        rw [Chor.proj_run_self] at hn
        cases hn
        refine ⟨c₀, ?_, ChorStep.crun hg⟩
        funext r
        rw [hm]
        by_cases hrq : r = q
        · subst hrq
          simp
        · simp [hrq]
      · rw [Chor.proj_run_ne hqp] at hn
        have hsub : NetStep d c₀.proj g (.run q) (c₀.proj.update q b) g' :=
          NetStep.nrun hg hn rfl
        rcases ih hsub with ⟨c₀', hproj, hstep⟩
        have hdisj : (Label.run p).disjoint (.run q) :=
          (Label.disjoint_run_run p q).mpr (Ne.symm hqp)
        exact ⟨.run p e c₀', hm.trans (proj_run_update hqp e hproj.symm).symm,
          ChorStep.cdelayRun hdisj hstep⟩
    | @ncom ty q r v' u' b₁ b₂ _ _ _ _ hnp hnq hm hg =>
      by_cases hqp : q = p
      · subst hqp
        simp at hnp
      · by_cases hrp : r = p
        · subst hrp
          simp at hnq
        · rw [Chor.proj_run_ne hqp] at hnp
          rw [Chor.proj_run_ne hrp] at hnq
          have hsub : NetStep d c₀.proj g (.com q r)
              ((c₀.proj.update q b₁).update r b₂) g' :=
            NetStep.ncom hnp hnq rfl hg
          rcases ih hsub with ⟨c₀', hproj, hstep⟩
          have hdisj : (Label.run p).disjoint (.com q r) :=
            (Label.disjoint_run_com_iff p q r).mpr ⟨Ne.symm hqp, Ne.symm hrp⟩
          exact ⟨.run p e c₀', hm.trans (proj_run_update2 hqp hrp e hproj.symm).symm,
            ChorStep.cdelayRun hdisj hstep⟩
  | com p q hpq v u c₀ ih =>
    cases h with
    | ncall hn =>
      have hp := hn p
      simp at hp
    | @nbcast _ r _ _ _ _ _ hnp fsub =>
      by_cases hpr : p = r
      · subst hpr
        simp at hnp
      · have hp := (fsub p hpr).2
        simp at hp
    | @nrun r e' b _ _ _ _ hg hn hm =>
      by_cases hrp : r = p
      · subst hrp
        simp at hn
      · by_cases hrq : r = q
        · subst hrq
          simp at hn
        · rw [Chor.proj_com_other hpq hrp hrq] at hn
          have hsub : NetStep d c₀.proj g (.run r) (c₀.proj.update r b) g' :=
            NetStep.nrun hg hn rfl
          rcases ih hsub with ⟨c₀', hproj, hstep⟩
          have hdisj : (Label.com p q).disjoint (.run r) :=
            (Label.disjoint_com_run_iff p q r).mpr ⟨Ne.symm hrp, Ne.symm hrq⟩
          exact ⟨.com p q hpq v u c₀',
            hm.trans (proj_com_update hpq hrp hrq v u hproj.symm).symm,
            ChorStep.cdelayCom hdisj hstep⟩
    | @ncom ty r s v' u' b₁ b₂ _ _ _ _ hnp hnq hm hg =>
      by_cases hrp : r = p
      · subst hrp
        rw [Chor.proj_com_sender] at hnp
        cases hnp
        rw [Chor.proj_com_receiver] at hnq
        cases hnq
        refine ⟨c₀, ?_, ChorStep.ccom hg⟩
        funext t
        rw [hm]
        by_cases htq : t = q
        · subst htq
          simp
        · by_cases htr : t = r
          · subst htr
            simp [htq]
          · simp [htq, htr]
      · by_cases hrq : r = q
        · subst hrq
          simp at hnp
        · by_cases hsp : s = p
          · subst hsp
            simp at hnq
          · by_cases hsq : s = q
            · subst hsq
              rw [Chor.proj_com_receiver] at hnq
              cases hnq
              exact absurd rfl hrp
            · rw [Chor.proj_com_other hpq hrp hrq] at hnp
              rw [Chor.proj_com_other hpq hsp hsq] at hnq
              have hsub : NetStep d c₀.proj g (.com r s)
                  ((c₀.proj.update r b₁).update s b₂) g' :=
                NetStep.ncom hnp hnq rfl hg
              rcases ih hsub with ⟨c₀', hproj, hstep⟩
              have hdisj : (Label.com p q).disjoint (.com r s) :=
                (Label.disjoint_com_com_iff p q r s).mpr
                  ⟨Ne.symm hrp, Ne.symm hsp, Ne.symm hrq, Ne.symm hsq⟩
              exact ⟨.com p q hpq v u c₀',
                hm.trans (proj_com_update2 hpq hrp hrq hsp hsq v u hproj.symm).symm,
                ChorStep.cdelayCom hdisj hstep⟩

/-- Choreography progress: every choreography is either `.done` or can take a step
(Section 3.5, Lemma `thm-chor-progress`). -/
theorem chor_progress (d : ProcEnv sig) (c : Chor sig) (g : GState sig) :
    c = .done ∨ ∃ c' l g', ChorStep d c g l c' g' := by
  cases c with
  | done => exact Or.inl rfl
  | run p e c₀ =>
    exact Or.inr ⟨c₀, .run p, g.update p (sig.I p e (g p)), ChorStep.crun rfl⟩
  | com p q hpq v u c₀ =>
    exact Or.inr ⟨c₀, .com p q, g.update q (u (g q) (v (g p))), ChorStep.ccom rfl⟩
  | bcast p v c₀ =>
    exact Or.inr ⟨c₀ (v (g p)), .bcast p, g, ChorStep.cbcast⟩
  | call f c₀ =>
    exact Or.inr ⟨(d f).seq c₀, .call, g, ChorStep.ccall⟩

/-- Network progress: the projection of any choreography either has every process `.done`
or can take a network step to a projected choreography
(Section 3.5, Lemma `thm-net-progress`). -/
theorem net_progress (d : ProcEnv sig) (c : Chor sig) (g : GState sig) :
    (∀ p, c.proj p = .done) ∨ ∃ (c' : Chor sig) (l : Label sig) (g' : GState sig),
      NetStep d c.proj g l c'.proj g' := by
  rcases chor_progress d c g with rfl | ⟨c', l, g', hstep⟩
  · exact Or.inl fun _ ↦ rfl
  · exact Or.inr ⟨c', l, g', completeness hstep⟩

/-- Reachability invariant: every network reachable from a projected choreography is itself
the projection of some choreography (strengthened invariant used in the proof of Deadlock
Freedom, Section 3.5). -/
theorem net_star_is_projected {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig}
    {n : Netw sig} (h : NetStepStar d c.proj g n g') : ∃ c' : Chor sig, n = c'.proj := by
  have hinv : ∀ s₁ s₂ : Netw sig × GState sig,
      Relation.ReflTransGen (netLTS d).UnlabelledTr s₁ s₂ →
      (∃ c₁ : Chor sig, s₁.1 = c₁.proj) → ∃ c₂ : Chor sig, s₂.1 = c₂.proj := by
    intro s₁ s₂ hstar
    induction hstar with
    | refl => exact id
    | tail _ hstep ih =>
      intro h₁
      rcases ih h₁ with ⟨cmid, hmid⟩
      rcases hstep with ⟨l, hnet⟩
      rw [netLTS_Tr] at hnet
      rw [hmid] at hnet
      rcases soundness hnet with ⟨c₂, hc₂, _⟩
      exact ⟨c₂, hc₂⟩
  exact hinv (c.proj, g) (n, g') h ⟨c, rfl⟩

/-- Deadlock freedom: any network configuration reachable from a projected choreography
either has all processes terminated or can take a further step to a projected choreography
(Section 3.5, Theorem "Deadlock Freedom"). -/
theorem deadlock_freedom {d : ProcEnv sig} {c : Chor sig} {g g' : GState sig}
    {n : Netw sig} (h : NetStepStar d c.proj g n g') :
    (∀ p, n p = .done) ∨ ∃ (c' : Chor sig) (l : Label sig) (g'' : GState sig),
      NetStep d n g' l c'.proj g'' := by
  rcases net_star_is_projected h with ⟨cmid, rfl⟩
  exact net_progress d cmid g'

end Papers.arxiv_2608_16346
