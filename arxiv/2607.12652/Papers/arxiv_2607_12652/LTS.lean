module

/- Source paper attribution (adapted work):
   Adapted from: Lea Trogni, Gabriele Cecilia, and Alberto Momigliano,
   "Barbed Similarity for the pi-Calculus in Beluga: A Case Study in Coinductive Reasoning",
   arXiv:2607.12652 (v1), https://arxiv.org/abs/2607.12652v1, EPTCS 448, 2026, pp. 1-17,
   DOI: 10.4204/EPTCS.448.1.
   Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2607_12652.Contexts

/-!
# Late Labelled Transition System and Basic LTS Properties (`arXiv:2607.12652v1`)

This module formalizes the late labelled transition system (`Step`) of the replication-extended
$\pi$-calculus from Figure 2 of Trogni, Cecilia, and Momigliano (*Barbed Similarity for the
$\pi$-Calculus in Beluga: A Case Study in Coinductive Reasoning*, `arXiv:2607.12652v1`,
Section 2.2), together with equivariance under name swaps, bound-name freshness invariants,
bound-name renaming, structural inversion lemmas, and Lemmas 2.1.1 and 2.1.3.

## Main declarations

- `PiCalculus.Step`: late operational semantics (all 13 rules of Figure 2: `S-In`, `S-Out`,
  `S-Par-L`, `S-Par-R`, `S-Com-L`, `S-Com-R`, `S-Res`, `S-Open`, `S-Close-L`, `S-Close-R`,
  `S-Rep`, `S-Rep-Com`, `S-Rep-Close`).
- `PiCalculus.Step.swap`: equivariance of transitions under name transpositions.
- `PiCalculus.Step.disjoint_boundNames_freeNames`, `PiCalculus.Step.freeNames_action_subset`,
  `PiCalculus.Step.freeNames_target_subset`: freshness and free-name invariants.
- `PiCalculus.Step.rename_inp`, `PiCalculus.Step.rename_bout`: $\alpha$-renaming of bound names
  on input and bound-output transitions.
- `PiCalculus.step_res_of_out`, `PiCalculus.step_res_out_counterexample`: repaired sharp
  Lemma 2.1.1 (`lts:one`) with the missing side condition $z \neq x$ made explicit, together with
  a counterexample when $z = x$.
- `PiCalculus.step_notMem_freeNames_sdiff`, `PiCalculus.step_notMem_freeNames`,
  `PiCalculus.step_notMem_freeNames_counterexample`: Lemma 2.1.3 (`lts:three`) formulated both for
  abstraction free names $\mathrm{fn}(P') \setminus \mathrm{bn}(\alpha)$ and with explicit
  bound-name freshness $x \notin \mathrm{bn}(\alpha)$, together with a counterexample to the
  literal bound-action reading without $x \notin \mathrm{bn}(\alpha)$.
- `PiCalculus.Step.inv_zero`, `PiCalculus.Step.inv_inp`, `PiCalculus.Step.inv_out`,
  `PiCalculus.Step.inv_par`, `PiCalculus.Step.inv_res`, `PiCalculus.Step.inv_rep`: structural
  inversion lemmas for transitions.

## Source correspondence

Corresponds to `sections/pi.tex` (Section 2.2, `fig:lts`;
Section 2.4, Lemma 2.1 items 1 and 3):
- Late LTS transition relation `P --[α]--> P'` (`fig:lts`): `PiCalculus.Step`.
- Lemma 2.1.1 (`lts:one`): `PiCalculus.step_res_of_out` (repaired with `z ≠ x`) and
  `PiCalculus.step_res_out_counterexample`.
- Lemma 2.1.3 (`lts:three`): `PiCalculus.step_notMem_freeNames_sdiff`,
  `PiCalculus.step_notMem_freeNames`, and `PiCalculus.step_notMem_freeNames_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-- Late labelled transition relation `Step P α P'` (`P --[α]--> P'`).
In `S-In`, the bound input name `z` is taken distinct from the channel subject `x` (harmless modulo
$\alpha$-equivalence on `Proc`), ensuring `Disjoint α.boundNames P.freeNames` as an inductive
invariant across all 13 rules. -/
inductive Step : Proc → Action → Proc → Prop where
  | inp (x z : Name) (P : Proc) (hzx : z ≠ x) :
      Step (.inp x z P) (.inp x z) P
  | out (x y : Name) (P : Proc) :
      Step (.out x y P) (.out x y) P
  | parL {P P' : Proc} (Q : Proc) {α : Action}
      (h : Step P α P') (hdisj : Disjoint α.boundNames Q.freeNames) :
      Step (.par P Q) α (.par P' Q)
  | parR (P : Proc) {Q Q' : Proc} {α : Action}
      (h : Step Q α Q') (hdisj : Disjoint α.boundNames P.freeNames) :
      Step (.par P Q) α (.par P Q')
  | comL {P P' Q Q' : Proc} {x y z : Name}
      (hP : Step P (.out x y) P') (hQ : Step Q (.inp x z) Q') :
      Step (.par P Q) .tau (.par P' (Q'.subst (Subst.single z y)))
  | comR {P P' Q Q' : Proc} {x y z : Name}
      (hP : Step P (.inp x z) P') (hQ : Step Q (.out x y) Q') :
      Step (.par P Q) .tau (.par (P'.subst (Subst.single z y)) Q')
  | res {P P' : Proc} {α : Action} (z : Name)
      (h : Step P α P') (hz : z ∉ α.names) :
      Step (.res z P) α (.res z P')
  | openOut {P P' : Proc} {x z : Name}
      (h : Step P (.out x z) P') (hzx : z ≠ x) :
      Step (.res z P) (.bout x z) P'
  | closeL {P P' Q Q' : Proc} {x z : Name}
      (hP : Step P (.bout x z) P') (hQ : Step Q (.inp x z) Q') :
      Step (.par P Q) .tau (.res z (.par P' Q'))
  | closeR {P P' Q Q' : Proc} {x z : Name}
      (hP : Step P (.inp x z) P') (hQ : Step Q (.bout x z) Q') :
      Step (.par P Q) .tau (.res z (.par P' Q'))
  | rep {P P' : Proc} {α : Action} (h : Step P α P') :
      Step (.rep P) α (.par P' (.rep P))
  | repCom {P P' P'' : Proc} {x y z : Name}
      (hOut : Step P (.out x y) P') (hIn : Step P (.inp x z) P'') :
      Step (.rep P) .tau (.par (.par P' (P''.subst (Subst.single z y))) (.rep P))
  | repClose {P P' P'' : Proc} {x z : Name}
      (hBout : Step P (.bout x z) P') (hIn : Step P (.inp x z) P'') :
      Step (.rep P) .tau (.par (.res z (.par P' P'')) (.rep P))

namespace Step

private lemma swap_subst_single (a b z y : Name) (P : Proc) :
    (P.subst (Subst.single z y)).swap a b =
      (P.swap a b).subst (Subst.single (Equiv.swap a b z) (Equiv.swap a b y)) := by
  rw [Proc.swap_subst, Proc.subst_swap]
  refine Proc.subst_congr ?_
  intro u _
  simp only [Subst.comp_apply, Subst.ofSwap_apply, Subst.single_apply]
  by_cases huz : u = z
  · subst huz; simp
  · have hne : Equiv.swap a b u ≠ Equiv.swap a b z :=
      fun heq ↦ huz ((Equiv.swap a b).injective heq)
    simp [huz, hne]

private lemma disjoint_boundNames_swap {α : Action} {Q : Proc} {a b : Name}
    (h : Disjoint α.boundNames Q.freeNames) :
    Disjoint (α.swap a b).boundNames (Q.swap a b).freeNames := by
  rw [Finset.disjoint_left] at h ⊢
  intro u hu huQ
  rw [Action.swap_def, Action.mem_boundNames_perm] at hu
  rw [Proc.swap_def, Proc.mem_freeNames_perm] at huQ
  exact h hu huQ

/-- Equivariance of the LTS under name transpositions. -/
lemma swap {P P' : Proc} {α : Action} (a b : Name) (h : Step P α P') :
    Step (P.swap a b) (α.swap a b) (P'.swap a b) := by
  induction h with
  | inp x z P hzx =>
      simp only [Proc.swap_inp, Action.swap_inp]
      exact .inp _ _ _ (fun heq ↦ hzx ((Equiv.swap a b).injective heq))
  | out x y P =>
      simp only [Proc.swap_out, Action.swap_out]
      exact .out _ _ _
  | parL Q _ hdisj ih =>
      simp only [Proc.swap_par]
      exact .parL _ ih (disjoint_boundNames_swap hdisj)
  | parR P _ hdisj ih =>
      simp only [Proc.swap_par]
      exact .parR _ ih (disjoint_boundNames_swap hdisj)
  | comL _ _ ihP ihQ =>
      simp only [Proc.swap_par, Action.swap_tau, swap_subst_single]
      exact .comL (by simpa using ihP) (by simpa using ihQ)
  | comR _ _ ihP ihQ =>
      simp only [Proc.swap_par, Action.swap_tau, swap_subst_single]
      exact .comR (by simpa using ihP) (by simpa using ihQ)
  | res z _ hz ih =>
      simp only [Proc.swap_res]
      refine .res _ ih ?_
      rw [Action.swap_def, Action.mem_names_perm]
      simpa using hz
  | openOut _ hzx ih =>
      simp only [Proc.swap_res, Action.swap_bout]
      exact .openOut (by simpa using ih) (fun heq ↦ hzx ((Equiv.swap a b).injective heq))
  | closeL _ _ ihP ihQ =>
      simp only [Proc.swap_par, Proc.swap_res, Action.swap_tau]
      exact .closeL (by simpa using ihP) (by simpa using ihQ)
  | closeR _ _ ihP ihQ =>
      simp only [Proc.swap_par, Proc.swap_res, Action.swap_tau]
      exact .closeR (by simpa using ihP) (by simpa using ihQ)
  | rep _ ih =>
      simp only [Proc.swap_rep, Proc.swap_par]
      exact .rep ih
  | repCom _ _ ihOut ihIn =>
      simp only [Proc.swap_rep, Proc.swap_par, Action.swap_tau, swap_subst_single]
      exact .repCom (by simpa using ihOut) (by simpa using ihIn)
  | repClose _ _ ihBout ihIn =>
      simp only [Proc.swap_rep, Proc.swap_par, Proc.swap_res, Action.swap_tau]
      exact .repClose (by simpa using ihBout) (by simpa using ihIn)

/-- Bound names of any transition label are disjoint from the free names of the source process. -/
lemma disjoint_boundNames_freeNames {P P' : Proc} {α : Action} (h : Step P α P') :
    Disjoint α.boundNames P.freeNames := by
  induction h with
  | inp x z P hzx =>
      rw [Finset.disjoint_left]
      intro u hu
      simp only [Action.boundNames_inp, Finset.mem_singleton] at hu
      subst hu
      simp [hzx]
  | out x y P => simp
  | parL Q _ hdisj ih =>
      simp only [Proc.freeNames_par]
      exact Finset.disjoint_union_right.mpr ⟨ih, hdisj⟩
  | parR P _ hdisj ih =>
      simp only [Proc.freeNames_par]
      exact Finset.disjoint_union_right.mpr ⟨hdisj, ih⟩
  | comL => simp
  | comR => simp
  | res z _ _ ih =>
      simp only [Proc.freeNames_res]
      exact ih.mono_right (Finset.erase_subset z _)
  | openOut _ _ =>
      rw [Finset.disjoint_left]
      intro u hu
      simp only [Action.boundNames_bout, Finset.mem_singleton] at hu
      subst hu
      simp
  | closeL => simp
  | closeR => simp
  | rep _ ih => simpa using ih
  | repCom => simp
  | repClose => simp

lemma notMem_freeNames_of_inp {P P' : Proc} {x z : Name} (h : Step P (.inp x z) P') :
    z ∉ P.freeNames :=
  Finset.disjoint_left.mp h.disjoint_boundNames_freeNames (by simp)

lemma notMem_freeNames_of_bout {P P' : Proc} {x z : Name} (h : Step P (.bout x z) P') :
    z ∉ P.freeNames :=
  Finset.disjoint_left.mp h.disjoint_boundNames_freeNames (by simp)

/-- Every free name of a transition label occurs free in the source process. -/
lemma freeNames_action_subset {P P' : Proc} {α : Action} (h : Step P α P') :
    α.freeNames ⊆ P.freeNames := by
  induction h with
  | inp x z P _ =>
      intro u hu
      simp only [Action.freeNames_inp, Finset.mem_singleton] at hu
      subst hu; simp
  | out x y P =>
      intro u hu
      simp only [Action.freeNames_out, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp
  | parL Q _ _ ih =>
      exact ih.trans (by simp)
  | parR P _ _ ih =>
      exact ih.trans (by simp)
  | comL => simp
  | comR => simp
  | res z _ hz ih =>
      intro u hu
      have huz : u ≠ z := fun heq ↦ hz (heq ▸ Finset.mem_union_left _ hu)
      simp [huz, ih hu]
  | @openOut _ _ x z _ hzx ih =>
      intro u hu
      simp only [Action.freeNames_bout, Finset.mem_singleton] at hu
      subst hu
      have hx : u ∈ _ := ih (by simp)
      simp [Ne.symm hzx, hx]
  | closeL => simp
  | closeR => simp
  | rep _ ih => simpa using ih
  | repCom => simp
  | repClose => simp

/-- Every free name of a transition target occurs free in the source process or bound in the
action label. -/
lemma freeNames_target_subset {P P' : Proc} {α : Action} (h : Step P α P') :
    P'.freeNames ⊆ P.freeNames ∪ α.boundNames := by
  induction h with
  | inp x z P _ =>
      intro u hu
      simp only [Proc.freeNames_inp, Action.boundNames_inp, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      by_cases huz : u = z
      · right; exact huz
      · left; right; exact ⟨huz, hu⟩
  | out x y P =>
      intro u hu
      simp [hu]
  | parL Q _ _ ih =>
      intro u hu
      simp only [Proc.freeNames_par, Finset.mem_union] at hu ⊢
      rcases hu with huP' | huQ
      · rcases Finset.mem_union.mp (ih huP') with huP | hub
        · exact Or.inl (Or.inl huP)
        · exact Or.inr hub
      · exact Or.inl (Or.inr huQ)
  | parR P _ _ ih =>
      intro u hu
      simp only [Proc.freeNames_par, Finset.mem_union] at hu ⊢
      rcases hu with huP | huQ'
      · exact Or.inl (Or.inl huP)
      · rcases Finset.mem_union.mp (ih huQ') with huQ | hub
        · exact Or.inl (Or.inr huQ)
        · exact Or.inr hub
  | @comL _ _ _ _ x y z hP _ ihP ihQ =>
      intro u hu
      simp only [Proc.freeNames_par, Proc.freeNames_subst, Action.boundNames_tau,
        Finset.union_empty, Finset.mem_union, Finset.mem_image] at hu ⊢
      rcases hu with huP' | ⟨v, hvQ', rfl⟩
      · left
        have := ihP huP'
        simpa using this
      · simp only [Subst.single_apply]
        by_cases hvz : v = z
        · simp only [hvz, ↓reduceIte]
          left
          exact hP.freeNames_action_subset (by simp)
        · simp only [hvz, ↓reduceIte]
          right
          have hv := ihQ hvQ'
          simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hv
          exact hv.resolve_right hvz
  | @comR _ _ _ _ x y z _ hQ ihP ihQ =>
      intro u hu
      simp only [Proc.freeNames_par, Proc.freeNames_subst, Action.boundNames_tau,
        Finset.union_empty, Finset.mem_union, Finset.mem_image] at hu ⊢
      rcases hu with ⟨v, hvP', rfl⟩ | huQ'
      · simp only [Subst.single_apply]
        by_cases hvz : v = z
        · simp only [hvz, ↓reduceIte]
          right
          exact hQ.freeNames_action_subset (by simp)
        · simp only [hvz, ↓reduceIte]
          left
          have hv := ihP hvP'
          simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hv
          exact hv.resolve_right hvz
      · right
        have := ihQ huQ'
        simpa using this
  | res z _ _ ih =>
      intro u hu
      simp only [Proc.freeNames_res, Finset.mem_erase, Finset.mem_union] at hu ⊢
      rcases hu with ⟨huz, huP'⟩
      rcases Finset.mem_union.mp (ih huP') with huP | hub
      · left; exact ⟨huz, huP⟩
      · right; exact hub
  | @openOut P₀ _ x z _ _ ih =>
      intro u hu
      have huP : u ∈ P₀.freeNames := by simpa using ih hu
      simp only [Proc.freeNames_res, Action.boundNames_bout, Finset.mem_union,
        Finset.mem_erase, Finset.mem_singleton]
      by_cases huz : u = z
      · right; exact huz
      · left; exact ⟨huz, huP⟩
  | closeL _ _ ihP ihQ =>
      intro u hu
      simp only [Proc.freeNames_res, Proc.freeNames_par, Action.boundNames_tau,
        Finset.union_empty, Finset.mem_erase, Finset.mem_union] at hu ⊢
      rcases hu with ⟨huz, huP' | huQ'⟩
      · left
        have := ihP huP'
        simp only [Action.boundNames_bout, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
      · right
        have := ihQ huQ'
        simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
  | closeR _ _ ihP ihQ =>
      intro u hu
      simp only [Proc.freeNames_res, Proc.freeNames_par, Action.boundNames_tau,
        Finset.union_empty, Finset.mem_erase, Finset.mem_union] at hu ⊢
      rcases hu with ⟨huz, huP' | huQ'⟩
      · left
        have := ihP huP'
        simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
      · right
        have := ihQ huQ'
        simp only [Action.boundNames_bout, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
  | rep _ ih =>
      intro u hu
      simp only [Proc.freeNames_par, Proc.freeNames_rep, Finset.mem_union] at hu ⊢
      rcases hu with huP' | huP
      · exact Finset.mem_union.mp (ih huP')
      · exact Or.inl huP
  | @repCom _ _ _ x y z hOut _ ihOut ihIn =>
      intro u hu
      simp only [Proc.freeNames_par, Proc.freeNames_rep, Proc.freeNames_subst,
        Action.boundNames_tau, Finset.union_empty, Finset.mem_union, Finset.mem_image] at hu ⊢
      rcases hu with (huP' | ⟨v, hvP'', rfl⟩) | huP
      · simpa using ihOut huP'
      · simp only [Subst.single_apply]
        by_cases hvz : v = z
        · simp only [hvz, ↓reduceIte]
          exact hOut.freeNames_action_subset (by simp)
        · simp only [hvz, ↓reduceIte]
          have hv := ihIn hvP''
          simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hv
          exact hv.resolve_right hvz
      · exact huP
  | repClose _ _ ihBout ihIn =>
      intro u hu
      simp only [Proc.freeNames_par, Proc.freeNames_rep, Proc.freeNames_res,
        Action.boundNames_tau, Finset.union_empty, Finset.mem_union, Finset.mem_erase] at hu ⊢
      rcases hu with ⟨huz, huP' | huP''⟩ | huP
      · have := ihBout huP'
        simp only [Action.boundNames_bout, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
      · have := ihIn huP''
        simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at this
        exact this.resolve_right huz
      · exact huP

/-- Renaming the bound name of an input transition to any fresh name avoiding `fn(P)`. -/
lemma rename_inp {P P' : Proc} {x z w : Name} (h : Step P (.inp x z) P') (hw : w ∉ P.freeNames) :
    Step P (.inp x w) (P'.swap z w) := by
  by_cases hwz : w = z
  · subst hwz; simpa using h
  · have hz : z ∉ P.freeNames := h.notMem_freeNames_of_inp
    have hx : x ∈ P.freeNames := h.freeNames_action_subset (by simp)
    have hxz : x ≠ z := fun heq ↦ hz (heq ▸ hx)
    have hxw : x ≠ w := fun heq ↦ hw (heq ▸ hx)
    have hsw := h.swap z w
    rw [Proc.swap_fresh hz hw, Action.swap_inp, Equiv.swap_apply_of_ne_of_ne hxz hxw,
      Equiv.swap_apply_left] at hsw
    exact hsw

/-- Renaming the bound name of a bound-output transition to any fresh name avoiding `fn(P)`. -/
lemma rename_bout {P P' : Proc} {x z w : Name} (h : Step P (.bout x z) P') (hw : w ∉ P.freeNames) :
    Step P (.bout x w) (P'.swap z w) := by
  by_cases hwz : w = z
  · subst hwz; simpa using h
  · have hz : z ∉ P.freeNames := h.notMem_freeNames_of_bout
    have hx : x ∈ P.freeNames := h.freeNames_action_subset (by simp)
    have hxz : x ≠ z := fun heq ↦ hz (heq ▸ hx)
    have hxw : x ≠ w := fun heq ↦ hw (heq ▸ hx)
    have hsw := h.swap z w
    rw [Proc.swap_fresh hz hw, Action.swap_bout, Equiv.swap_apply_of_ne_of_ne hxz hxw,
      Equiv.swap_apply_left] at hsw
    exact hsw

/-- Input prefix transition with any bound name `z` fresh for `x` and `fn(P) \ {y}`. -/
lemma inp_alpha_step {x y z : Name} {P : Proc} (hzx : z ≠ x) (hz : z = y ∨ z ∉ P.freeNames) :
    Step (.inp x y P) (.inp x z) (P.swap y z) := by
  have heq : Proc.inp x y P = Proc.inp x z (P.swap y z) :=
    Proc.inp_eq_inp_iff.mpr ⟨rfl, hz, rfl⟩
  rw [heq]
  exact .inp x z (P.swap y z) hzx

/-- Every input-prefixed process `x(y).P` admits at least one input transition on `x`. -/
lemma exists_inp (x y : Name) (P : Proc) : ∃ z P', Step (.inp x y P) (.inp x z) P' := by
  obtain ⟨z, hz⟩ := exists_freshName (P.freeNames ∪ {x})
  have hzx : z ≠ x := fun heq ↦ hz (by simp [heq])
  have hzP : z ∉ P.freeNames := fun hmem ↦ hz (by simp [hmem])
  exact ⟨z, P.swap y z, inp_alpha_step hzx (Or.inr hzP)⟩

/-! ### Structural inversion lemmas for `Step` -/

lemma inv_zero {α : Action} {Q : Proc} (h : Step .zero α Q) : False := by
  generalize hP : Proc.zero = P at h
  cases h with
  | inp => exact Proc.zero_ne_inp _ _ _ hP
  | out => exact Proc.zero_ne_out _ _ _ hP
  | parL => exact Proc.zero_ne_par _ _ hP
  | parR => exact Proc.zero_ne_par _ _ hP
  | comL => exact Proc.zero_ne_par _ _ hP
  | comR => exact Proc.zero_ne_par _ _ hP
  | res => exact Proc.zero_ne_res _ _ hP
  | openOut => exact Proc.zero_ne_res _ _ hP
  | closeL => exact Proc.zero_ne_par _ _ hP
  | closeR => exact Proc.zero_ne_par _ _ hP
  | rep => exact Proc.zero_ne_rep _ hP
  | repCom => exact Proc.zero_ne_rep _ hP
  | repClose => exact Proc.zero_ne_rep _ hP

lemma inv_inp {x y : Name} {P Q : Proc} {α : Action} (h : Step (.inp x y P) α Q) :
    ∃ z, α = .inp x z ∧ z ≠ x ∧ (z = y ∨ z ∉ P.freeNames) ∧ Q = P.swap y z := by
  generalize hsrc : Proc.inp x y P = S at h
  cases h with
  | inp x' z P' hzx' =>
      rcases Proc.inp_eq_inp_iff.mp hsrc with ⟨rfl, hz, rfl⟩
      exact ⟨z, rfl, hzx', hz, rfl⟩
  | out => exact False.elim (Proc.inp_ne_out _ _ _ _ _ _ hsrc)
  | parL => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | parR => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | comL => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | comR => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | res => exact False.elim (Proc.inp_ne_res _ _ _ _ _ hsrc)
  | openOut => exact False.elim (Proc.inp_ne_res _ _ _ _ _ hsrc)
  | closeL => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | closeR => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc)
  | rep => exact False.elim (Proc.inp_ne_rep _ _ _ _ hsrc)
  | repCom => exact False.elim (Proc.inp_ne_rep _ _ _ _ hsrc)
  | repClose => exact False.elim (Proc.inp_ne_rep _ _ _ _ hsrc)

lemma inv_out {x y : Name} {P Q : Proc} {α : Action} (h : Step (.out x y P) α Q) :
    α = .out x y ∧ Q = P := by
  generalize hsrc : Proc.out x y P = S at h
  cases h with
  | inp => exact False.elim (Proc.inp_ne_out _ _ _ _ _ _ hsrc.symm)
  | out x' y' P' =>
      rcases Proc.out_inj.mp hsrc with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | parL => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | parR => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | comL => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | comR => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | res => exact False.elim (Proc.out_ne_res _ _ _ _ _ hsrc)
  | openOut => exact False.elim (Proc.out_ne_res _ _ _ _ _ hsrc)
  | closeL => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | closeR => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc)
  | rep => exact False.elim (Proc.out_ne_rep _ _ _ _ hsrc)
  | repCom => exact False.elim (Proc.out_ne_rep _ _ _ _ hsrc)
  | repClose => exact False.elim (Proc.out_ne_rep _ _ _ _ hsrc)

lemma inv_par {P Q R : Proc} {α : Action} (h : Step (.par P Q) α R) :
    (∃ P', Step P α P' ∧ Disjoint α.boundNames Q.freeNames ∧ R = .par P' Q) ∨
    (∃ Q', Step Q α Q' ∧ Disjoint α.boundNames P.freeNames ∧ R = .par P Q') ∨
    (∃ x y z P' Q', α = .tau ∧ Step P (.out x y) P' ∧ Step Q (.inp x z) Q' ∧
      R = .par P' (Q'.subst (Subst.single z y))) ∨
    (∃ x y z P' Q', α = .tau ∧ Step P (.inp x z) P' ∧ Step Q (.out x y) Q' ∧
      R = .par (P'.subst (Subst.single z y)) Q') ∨
    (∃ x z P' Q', α = .tau ∧ Step P (.bout x z) P' ∧ Step Q (.inp x z) Q' ∧
      R = .res z (.par P' Q')) ∨
    (∃ x z P' Q', α = .tau ∧ Step P (.inp x z) P' ∧ Step Q (.bout x z) Q' ∧
      R = .res z (.par P' Q')) := by
  generalize hsrc : Proc.par P Q = S at h
  cases h with
  | inp => exact False.elim (Proc.inp_ne_par _ _ _ _ _ hsrc.symm)
  | out => exact False.elim (Proc.out_ne_par _ _ _ _ _ hsrc.symm)
  | parL Q' hstep hdisj =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, hstep, hdisj, rfl⟩
  | parR P' hstep hdisj =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨_, hstep, hdisj, rfl⟩)
  | comL hP hQ =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, hP, hQ, rfl⟩))
  | comR hP hQ =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, hP, hQ, rfl⟩)))
  | res => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc)
  | openOut => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc)
  | closeL hP hQ =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, hP, hQ, rfl⟩))))
  | closeR hP hQ =>
      rcases Proc.par_inj.mp hsrc with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, hP, hQ, rfl⟩))))
  | rep => exact False.elim (Proc.par_ne_rep _ _ _ hsrc)
  | repCom => exact False.elim (Proc.par_ne_rep _ _ _ hsrc)
  | repClose => exact False.elim (Proc.par_ne_rep _ _ _ hsrc)

lemma inv_res {x : Name} {P R : Proc} {α : Action} (h : Step (.res x P) α R) :
    (∃ w P', w ∉ α.names ∧ (w = x ∨ w ∉ P.freeNames) ∧
      Step (P.swap x w) α P' ∧ R = .res w P') ∨
    (∃ a z, α = .bout a z ∧ z ≠ a ∧ (z = x ∨ z ∉ P.freeNames) ∧
      Step (P.swap x z) (.out a z) R) := by
  generalize hsrc : Proc.res x P = S at h
  cases h with
  | inp => exact False.elim (Proc.inp_ne_res _ _ _ _ _ hsrc.symm)
  | out => exact False.elim (Proc.out_ne_res _ _ _ _ _ hsrc.symm)
  | parL => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | parR => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | comL => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | comR => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | res w hstep hw =>
      rcases Proc.res_eq_res_iff.mp hsrc with ⟨hwx, rfl⟩
      exact Or.inl ⟨w, _, hw, hwx, hstep, rfl⟩
  | openOut hstep hzx =>
      rcases Proc.res_eq_res_iff.mp hsrc with ⟨hzx', rfl⟩
      exact Or.inr ⟨_, _, rfl, hzx, hzx', hstep⟩
  | closeL => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | closeR => exact False.elim (Proc.par_ne_res _ _ _ _ hsrc.symm)
  | rep => exact False.elim (Proc.res_ne_rep _ _ _ hsrc)
  | repCom => exact False.elim (Proc.res_ne_rep _ _ _ hsrc)
  | repClose => exact False.elim (Proc.res_ne_rep _ _ _ hsrc)

/-- Specialized inversion for `S-Res` when `x ∉ α.names` and `α` is not a bound output. -/
lemma inv_res_of_not_bout {x : Name} {P R : Proc} {α : Action}
    (h : Step (.res x P) α R) (hx : x ∉ α.names) (hbout : ∀ a z, α ≠ .bout a z) :
    ∃ P', Step P α P' ∧ R = .res x P' := by
  rcases h.inv_res with ⟨w, P', hw, hwx, hstep, rfl⟩ | ⟨a, z, rfl, _, _, _⟩
  · have hsw := hstep.swap x w
    have hα : α.swap x w = α := by
      cases α with
      | inp a b =>
          simp only [Action.names_inp, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hw
          simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hw.1),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hw.2)]
      | out a b =>
          simp only [Action.names_out, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hw
          simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hw.1),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hw.2)]
      | bout a b => exact False.elim (hbout a b rfl)
      | tau => rfl
    rw [Proc.swap_swap, hα] at hsw
    refine ⟨P'.swap x w, hsw, ?_⟩
    have hwP' : w = x ∨ w ∉ (P'.swap x w).freeNames := by
      rcases hwx with rfl | hwP
      · exact Or.inl rfl
      · right
        intro hmem
        have hsub := hsw.freeNames_target_subset hmem
        rcases Finset.mem_union.mp hsub with hP | hbn
        · exact hwP hP
        · exact hw (Finset.mem_union_right _ hbn)
    exact (Proc.res_eq_res_iff.mpr ⟨hwP', by simp⟩).symm
  · exact False.elim (hbout a z rfl)

lemma inv_res_tau {x : Name} {P R : Proc} (h : Step (.res x P) .tau R) :
    ∃ P', Step P .tau P' ∧ R = .res x P' :=
  h.inv_res_of_not_bout (by simp) (fun _ _ h ↦ by cases h)

lemma inv_res_out {x a b : Name} {P R : Proc} (h : Step (.res x P) (.out a b) R) :
    x ≠ a ∧ x ≠ b ∧ ∃ P', Step P (.out a b) P' ∧ R = .res x P' := by
  have ha : x ≠ a := by
    rintro rfl
    have := h.freeNames_action_subset (by simp : x ∈ (Action.out x b).freeNames)
    simp at this
  have hb : x ≠ b := by
    rintro rfl
    have := h.freeNames_action_subset (by simp : x ∈ (Action.out a x).freeNames)
    simp at this
  refine ⟨ha, hb, h.inv_res_of_not_bout (by simp [ha, hb]) (fun _ _ h ↦ by cases h)⟩

lemma inv_res_inp_of_ne {x a z : Name} {P R : Proc}
    (h : Step (.res x P) (.inp a z) R) (hxz : x ≠ z) :
    x ≠ a ∧ ∃ P', Step P (.inp a z) P' ∧ R = .res x P' := by
  have ha : x ≠ a := by
    rintro rfl
    have := h.freeNames_action_subset (by simp : x ∈ (Action.inp x z).freeNames)
    simp at this
  refine ⟨ha, h.inv_res_of_not_bout (by simp [ha, hxz]) (fun _ _ h ↦ by cases h)⟩

lemma inv_rep {P R : Proc} {α : Action} (h : Step (.rep P) α R) :
    (∃ P', Step P α P' ∧ R = .par P' (.rep P)) ∨
    (∃ x y z P' P'', α = .tau ∧ Step P (.out x y) P' ∧ Step P (.inp x z) P'' ∧
      R = .par (.par P' (P''.subst (Subst.single z y))) (.rep P)) ∨
    (∃ x z P' P'', α = .tau ∧ Step P (.bout x z) P' ∧ Step P (.inp x z) P'' ∧
      R = .par (.res z (.par P' P'')) (.rep P)) := by
  generalize hsrc : Proc.rep P = S at h
  cases h with
  | inp => exact False.elim (Proc.inp_ne_rep _ _ _ _ hsrc.symm)
  | out => exact False.elim (Proc.out_ne_rep _ _ _ _ hsrc.symm)
  | parL => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | parR => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | comL => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | comR => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | res => exact False.elim (Proc.res_ne_rep _ _ _ hsrc.symm)
  | openOut => exact False.elim (Proc.res_ne_rep _ _ _ hsrc.symm)
  | closeL => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | closeR => exact False.elim (Proc.par_ne_rep _ _ _ hsrc.symm)
  | rep hstep =>
      rcases Proc.rep_inj.mp hsrc with rfl
      exact Or.inl ⟨_, hstep, rfl⟩
  | repCom hOut hIn =>
      rcases Proc.rep_inj.mp hsrc with rfl
      exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl, hOut, hIn, rfl⟩)
  | repClose hBout hIn =>
      rcases Proc.rep_inj.mp hsrc with rfl
      exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hBout, hIn, rfl⟩)

lemma inv_rep_of_ne_tau {P R : Proc} {α : Action} (h : Step (.rep P) α R) (hne : α ≠ .tau) :
    ∃ P', Step P α P' ∧ R = .par P' (.rep P) := by
  rcases h.inv_rep with h1 | ⟨_, _, _, _, _, rfl, _, _, _⟩ | ⟨_, _, _, _, rfl, _, _, _⟩
  · exact h1
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)

end Step

/-! ### Lemma 2.1.1 (`lts:one`) and Lemma 2.1.3 (`lts:three`) -/

/-- Under restriction `(\nu z)P` with `z ≠ x`, a free output `P --[\bar{x}y]--> P'` either opens
the scope (`z = y`) or passes through restriction (`z ≠ y`). -/
theorem step_res_of_out {P P' : Proc} {x y z : Name}
    (h : Step P (.out x y) P') (hzx : z ≠ x) :
    (z = y ∧ Step (.res z P) (.bout x z) P') ∨
    (z ≠ y ∧ Step (.res z P) (.out x y) (.res z P')) := by
  by_cases hzy : z = y
  · subst hzy
    exact Or.inl ⟨rfl, Step.openOut h hzx⟩
  · refine Or.inr ⟨hzy, Step.res z h ?_⟩
    simp [hzx, hzy]

/-- Sharpness counterexample for `step_res_of_out`: without `z ≠ x`, `P = \bar{0}1.\mathbf{0}`
and `z = 0 = x` satisfy `Step P (.out 0 1) .zero`, yet `(\nu 0)P` performs neither `\bar{0}(0)`
nor `\bar{0}1`. -/
theorem step_res_out_counterexample :
    ∃ (P P' : Proc) (x y z : Name),
      Step P (.out x y) P' ∧
      ¬ (z = y ∧ Step (.res z P) (.bout x z) P') ∧
      ¬ Step (.res z P) (.out x y) (.res z P') := by
  refine ⟨.out 0 1 .zero, .zero, 0, 1, 0, Step.out 0 1 .zero, ?_, ?_⟩
  · rintro ⟨heq, _⟩
    exact Nat.zero_ne_one heq
  · intro hstep
    rcases hstep.inv_res_out with ⟨hne, _, _⟩
    exact hne rfl

/-- Sharpness counterexample for `step_res_of_out` with `z = y = x`: for `P = \bar{0}0.\mathbf{0}`,
`(\nu 0)P` performs neither `\bar{0}(0)` nor `\bar{0}0`. -/
theorem step_res_out_counterexample_self :
    ∃ (P P' : Proc) (x : Name),
      Step P (.out x x) P' ∧
      ¬ Step (.res x P) (.bout x x) P' ∧
      ¬ Step (.res x P) (.out x x) (.res x P') := by
  refine ⟨.out 0 0 .zero, .zero, 0, Step.out 0 0 .zero, ?_, ?_⟩
  · intro hstep
    have hmem := hstep.freeNames_action_subset (by simp : (0 : Name) ∈ (Action.bout 0 0).freeNames)
    simp at hmem
  · intro hstep
    rcases hstep.inv_res_out with ⟨hne, _, _⟩
    exact hne rfl

/-- Freshness preservation for transition abstractions: if `x ∉ fn(P)` and `P --[α]--> P'`, then
`x ∉ fn(α) ∪ (fn(P') \ bn(α))`. -/
theorem step_notMem_freeNames_sdiff {P P' : Proc} {α : Action} {x : Name}
    (hx : x ∉ P.freeNames) (h : Step P α P') :
    x ∉ α.freeNames ∪ (P'.freeNames \ α.boundNames) := by
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and]
  refine ⟨fun hα ↦ hx (h.freeNames_action_subset hα), fun hP' hbn ↦ ?_⟩
  rcases Finset.mem_union.mp (h.freeNames_target_subset hP') with hP | hmem
  · exact hx hP
  · exact hbn hmem

/-- Freshness preservation for transitions: if `x ∉ fn(P)`, `x ∉ bn(α)`, and `P --[α]--> P'`,
then `x ∉ fn(α) ∪ fn(P')`. -/
theorem step_notMem_freeNames {P P' : Proc} {α : Action} {x : Name}
    (hx : x ∉ P.freeNames) (hx_bn : x ∉ α.boundNames) (h : Step P α P') :
    x ∉ α.freeNames ∪ P'.freeNames := by
  have hsd := step_notMem_freeNames_sdiff hx h
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and] at hsd ⊢
  exact ⟨hsd.1, fun hP' ↦ hsd.2 hP' hx_bn⟩

/-- Freshness preservation for free-action transitions (`bn(α) = ∅`): if `x ∉ fn(P)` and
`P --[α]--> P'`, then `x ∉ fn(α) ∪ fn(P')`. -/
theorem step_notMem_freeNames_of_free {P P' : Proc} {α : Action} {x : Name}
    (hx : x ∉ P.freeNames) (hfree : α.boundNames = ∅) (h : Step P α P') :
    x ∉ α.freeNames ∪ P'.freeNames :=
  step_notMem_freeNames hx (by simp [hfree]) h

/-- Sharpness counterexample for `step_notMem_freeNames`: without `x ∉ bn(α)`, the process
`P = 0(1).\bar{1}1.\mathbf{0}` satisfies `1 ∉ fn(P)` and `P --[0(1)]--> \bar{1}1.\mathbf{0}`, yet
`1 ∈ fn(\bar{1}1.\mathbf{0})`. -/
theorem step_notMem_freeNames_counterexample :
    ∃ (P P' : Proc) (α : Action) (x : Name),
      x ∉ P.freeNames ∧ Step P α P' ∧ x ∈ α.freeNames ∪ P'.freeNames := by
  refine ⟨.inp 0 1 (.out 1 1 .zero), .out 1 1 .zero, .inp 0 1, 1, ?_, ?_, ?_⟩
  · simp
  · exact Step.inp 0 1 (.out 1 1 .zero) (by decide)
  · simp

end Papers.arxiv_2607_12652.PiCalculus
