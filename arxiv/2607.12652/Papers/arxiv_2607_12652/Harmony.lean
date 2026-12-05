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

public import Papers.arxiv_2607_12652.LTS

/-!
# Replication Unfolding and the Harmony Lemma (`arXiv:2607.12652v1`)

This module formalizes Lemmas 2.1.2 (`lts:two`) and 2.1.4 (`strength`, the Harmony Lemma) of
Trogni, Cecilia, and Momigliano (*Barbed Similarity for the $\pi$-Calculus in Beluga: A Case Study
in Coinductive Reasoning*, `arXiv:2607.12652v1`, Section 2.4).

## Main declarations

- `PiCalculus.step_par_rep_tau`: Lemma 2.1.2 (`lts:two`), showing that every internal transition
  $S \mid !P \xrightarrow{\tau} R$ is matched by an internal transition
  $S \mid (P \mid P) \xrightarrow{\tau} Q$ with $R \equiv Q \mid !P$.
- `PiCalculus.structCong_step_left`, `PiCalculus.structCong_step_right`: Lemma 2.1.4 (`strength`,
  Harmony Lemma), showing that structurally congruent processes $P \equiv Q$ simulate each other's
  labelled transitions up to structural congruence.

## Source correspondence

Corresponds to `sections/pi.tex` (Section 2.4, Lemma 2.1 items 2
and 4):
- Lemma 2.1.2 (`lts:two`): `PiCalculus.step_par_rep_tau`.
- Lemma 2.1.4 (`strength`): `PiCalculus.structCong_step_left`, `PiCalculus.structCong_step_right`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-! ### Auxiliary substitution and structural congruence helpers -/

private lemma subst_single_swap_of_notMem {P : Proc} {z w y : Name} (hw : w ∉ P.freeNames) :
    (P.swap z w).subst (Subst.single w y) = P.subst (Subst.single z y) := by
  rw [Proc.subst_swap]
  refine Proc.subst_congr ?_
  intro u hu
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
  simp only [Subst.comp_apply, Subst.ofSwap_apply, Subst.single_apply]
  by_cases huz : u = z
  · subst huz; simp
  · rw [Equiv.swap_apply_of_ne_of_ne huz huw]
    simp [huz, huw]

private lemma subst_res_single_of_ne {x z y : Name} {P : Proc} (hxz : x ≠ z) (hxy : x ≠ y) :
    (Proc.res x P).subst (Subst.single z y) = .res x (P.subst (Subst.single z y)) := by
  refine Proc.subst_res_fresh (w := x) ?_ |>.trans ?_
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hueq⟩
    have hux : u ≠ x := (Finset.mem_erase.mp hu).1
    simp only [Subst.single_apply] at hueq
    by_cases huz : u = z
    · simp only [huz, ↓reduceIte] at hueq
      exact hxy hueq.symm
    · simp only [huz, ↓reduceIte] at hueq
      exact hux hueq
  · congr 1
    refine Proc.subst_congr ?_
    intro u _
    simp only [Subst.update_apply, Subst.single_apply]
    by_cases hux : u = x
    · subst hux; simp [hxz]
    · simp [hux]

private lemma subst_single_eq_swap_or_eq {P : Proc} {z w : Name} (hw : w = z ∨ w ∉ P.freeNames) :
    P.subst (Subst.single z w) = P.swap z w := by
  rcases hw with rfl | hw
  · simp
  · exact Proc.subst_single_eq_swap hw

private lemma notMem_freeNames_subst_single {Q Q' : Proc} {a z b x : Name}
    (hQ : Step Q (.inp a z) Q') (hxQ : x ∉ Q.freeNames) (hxb : x ≠ b) :
    x ∉ (Q'.subst (Subst.single z b)).freeNames := by
  rw [Proc.freeNames_subst]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨u, hu, hueq⟩
  simp only [Subst.single_apply] at hueq
  by_cases huz : u = z
  · simp only [huz, ↓reduceIte] at hueq
    exact hxb hueq.symm
  · simp only [huz, ↓reduceIte] at hueq
    subst hueq
    have hsub := hQ.freeNames_target_subset hu
    simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hsub
    exact hxQ (hsub.resolve_right huz)

private lemma res_swap_eq_of_notMem {x w u : Name} {P : Proc}
    (hw : w = x ∨ w ∉ P.freeNames) (hu : u ∉ P.freeNames) :
    (P.swap x w).swap w u = P.swap x u := by
  have h1 : Proc.res w (P.swap x w) = Proc.res x P :=
    (Proc.res_eq_res_iff.mpr ⟨hw, rfl⟩).symm
  have h2 : Proc.res x P = Proc.res u (P.swap x u) :=
    Proc.res_eq_res_iff.mpr ⟨Or.inr hu, rfl⟩
  have h3 : Proc.res w (P.swap x w) = Proc.res u (P.swap x u) := h1.trans h2
  exact (Proc.res_eq_res_iff.mp h3).2.symm

private lemma action_swap_of_notMem {α : Action} {a b : Name}
    (ha : a ∉ α.names) (hb : b ∉ α.names) : α.swap a b = α := by
  cases α with
  | inp x y =>
      simp only [Action.names_inp, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2)]
  | out x y =>
      simp only [Action.names_out, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2)]
  | bout x y =>
      simp only [Action.names_bout, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2) (Ne.symm hb.2)]
  | tau => rfl

private lemma structCong_par_rep_unfold (P : Proc) :
    StructCong (.rep P) (.par (.par P P) (.rep P)) :=
  (StructCong.rep_unfold P).trans
    ((StructCong.par_right P (StructCong.rep_unfold P)).trans
      (StructCong.par_assoc P P (.rep P)))

/-! ### Lemma 2.1.2 (`lts:two`) -/

/-- Replication unfolding for internal transitions: if `S | !P --[τ]--> R`, then there exists `Q`
such that `S | (P | P) --[τ]--> Q` and `R ≡ Q | !P`. -/
theorem step_par_rep_tau {S P R : Proc} (h : Step (.par S (.rep P)) .tau R) :
    ∃ Q, Step (.par S (.par P P)) .tau Q ∧ StructCong R (.par Q (.rep P)) := by
  rcases h.inv_par with
    ⟨S', hS, _, rfl⟩ |
    ⟨R', hRep, _, rfl⟩ |
    ⟨x, y, z, S', R', _, hS, hRep, rfl⟩ |
    ⟨x, y, z, S', R', _, hS, hRep, rfl⟩ |
    ⟨x, z, S', R', _, hS, hRep, rfl⟩ |
    ⟨x, z, S', R', _, hS, hRep, rfl⟩
  · refine ⟨.par S' (.par P P), Step.parL (.par P P) hS (by simp), ?_⟩
    exact (StructCong.par_right S' (structCong_par_rep_unfold P)).trans
      (StructCong.par_assoc S' (.par P P) (.rep P))
  · rcases hRep.inv_rep with
      ⟨P', hP, rfl⟩ |
      ⟨x, y, z, P', P'', _, hOut, hIn, rfl⟩ |
      ⟨x, z, P', P'', _, hBout, hIn, rfl⟩
    · refine ⟨.par S (.par P' P),
        Step.parR S (Step.parL P hP (by simp)) (by simp), ?_⟩
      exact (StructCong.par_right S (StructCong.par_right P' (StructCong.rep_unfold P))).trans
        ((StructCong.par_right S (StructCong.par_assoc P' P (.rep P))).trans
          (StructCong.par_assoc S (.par P' P) (.rep P)))
    · refine ⟨.par S (.par P' (P''.subst (Subst.single z y))),
        Step.parR S (Step.comL hOut hIn) (by simp), ?_⟩
      exact StructCong.par_assoc S (.par P' (P''.subst (Subst.single z y))) (.rep P)
    · refine ⟨.par S (.res z (.par P' P'')),
        Step.parR S (Step.closeL hBout hIn) (by simp), ?_⟩
      exact StructCong.par_assoc S (.res z (.par P' P'')) (.rep P)
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP, rfl⟩
    have hzP : z ∉ P.freeNames := hP.notMem_freeNames_of_inp
    have hdisj : Disjoint (Action.inp x z).boundNames P.freeNames := by
      simp [hzP]
    have hsubP : P.subst (Subst.single z y) = P := Proc.subst_single_of_notMem hzP
    have hsubRep : (Proc.rep P).subst (Subst.single z y) = .rep P := by
      simp [hsubP]
    refine ⟨.par S' (.par (P'.subst (Subst.single z y)) P), ?_, ?_⟩
    · have hcom := Step.comL hS (Step.parL P hP hdisj)
      simpa [Proc.subst_par, hsubP] using hcom
    · simp only [Proc.subst_par, hsubRep]
      exact (StructCong.par_right S' (StructCong.par_right _ (StructCong.rep_unfold P))).trans
        ((StructCong.par_right S' (StructCong.par_assoc _ P (.rep P))).trans
          (StructCong.par_assoc S' _ (.rep P)))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP, rfl⟩
    refine ⟨.par (S'.subst (Subst.single z y)) (.par P' P),
      Step.comR hS (Step.parL P hP (by simp)), ?_⟩
    exact (StructCong.par_right _ (StructCong.par_right P' (StructCong.rep_unfold P))).trans
      ((StructCong.par_right _ (StructCong.par_assoc P' P (.rep P))).trans
        (StructCong.par_assoc _ (.par P' P) (.rep P)))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP, rfl⟩
    have hzP : z ∉ P.freeNames := hP.notMem_freeNames_of_inp
    have hdisj : Disjoint (Action.inp x z).boundNames P.freeNames := by
      simp [hzP]
    refine ⟨.res z (.par S' (.par P' P)),
      Step.closeL hS (Step.parL P hP hdisj), ?_⟩
    have h1 : StructCong (.res z (.par S' (.par P' (.rep P))))
        (.res z (.par (.par S' (.par P' P)) (.rep P))) :=
      StructCong.res z <|
        (StructCong.par_right S' (StructCong.par_right P' (StructCong.rep_unfold P))).trans <|
        (StructCong.par_right S' (StructCong.par_assoc P' P (.rep P))).trans
          (StructCong.par_assoc S' (.par P' P) (.rep P))
    exact h1.trans (StructCong.symm (StructCong.ext_par z _ (.rep P) (by simpa using hzP)))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP, rfl⟩
    have hzP : z ∉ P.freeNames := hP.notMem_freeNames_of_bout
    have hdisj : Disjoint (Action.bout x z).boundNames P.freeNames := by
      simp [hzP]
    refine ⟨.res z (.par S' (.par P' P)),
      Step.closeR hS (Step.parL P hP hdisj), ?_⟩
    have h1 : StructCong (.res z (.par S' (.par P' (.rep P))))
        (.res z (.par (.par S' (.par P' P)) (.rep P))) :=
      StructCong.res z <|
        (StructCong.par_right S' (StructCong.par_right P' (StructCong.rep_unfold P))).trans <|
        (StructCong.par_right S' (StructCong.par_assoc P' P (.rep P))).trans
          (StructCong.par_assoc S' (.par P' P) (.rep P))
    exact h1.trans (StructCong.symm (StructCong.ext_par z _ (.rep P) (by simpa using hzP)))

/-! ### Axiom simulation lemmas for Lemma 2.1.4 (`strength`) -/

private lemma step_par_comm {P Q R : Proc} {α : Action} (h : Step (.par P Q) α R) :
    ∃ R', Step (.par Q P) α R' ∧ StructCong R R' := by
  rcases h.inv_par with
    ⟨P', hP, hdisj, rfl⟩ |
    ⟨Q', hQ, hdisj, rfl⟩ |
    ⟨x, y, z, P', Q', rfl, hP, hQ, rfl⟩ |
    ⟨x, y, z, P', Q', rfl, hP, hQ, rfl⟩ |
    ⟨x, z, P', Q', rfl, hP, hQ, rfl⟩ |
    ⟨x, z, P', Q', rfl, hP, hQ, rfl⟩
  · exact ⟨.par Q P', Step.parR Q hP hdisj, StructCong.par_comm P' Q⟩
  · exact ⟨.par Q' P, Step.parL P hQ hdisj, StructCong.par_comm P Q'⟩
  · exact ⟨.par (Q'.subst (Subst.single z y)) P', Step.comR hQ hP, StructCong.par_comm _ _⟩
  · exact ⟨.par Q' (P'.subst (Subst.single z y)), Step.comL hQ hP, StructCong.par_comm _ _⟩
  · exact ⟨.res z (.par Q' P'), Step.closeR hQ hP, StructCong.res z (StructCong.par_comm _ _)⟩
  · exact ⟨.res z (.par Q' P'), Step.closeL hQ hP, StructCong.res z (StructCong.par_comm _ _)⟩

private lemma step_par_assoc_fwd_right {P Q R QR' : Proc} {α : Action}
    (hQR : Step (.par Q R) α QR') (hdisj : Disjoint α.boundNames P.freeNames) :
    ∃ T', Step (.par (.par P Q) R) α T' ∧ StructCong (.par P QR') T' := by
  rcases hQR.inv_par with
    ⟨Q', hQ, hdisjR, rfl⟩ |
    ⟨R', hR, hdisjQ, rfl⟩ |
    ⟨x, y, z, Q', R', rfl, hQ, hR, rfl⟩ |
    ⟨x, y, z, Q', R', rfl, hQ, hR, rfl⟩ |
    ⟨x, z, Q', R', rfl, hQ, hR, rfl⟩ |
    ⟨x, z, Q', R', rfl, hQ, hR, rfl⟩
  · exact ⟨.par (.par P Q') R, Step.parL R (Step.parR P hQ hdisj) hdisjR,
      StructCong.par_assoc P Q' R⟩
  · have hdisjPQ : Disjoint α.boundNames (Proc.par P Q).freeNames := by
      simp [hdisj, hdisjQ]
    exact ⟨.par (.par P Q) R', Step.parR (.par P Q) hR hdisjPQ,
      StructCong.par_assoc P Q R'⟩
  · exact ⟨.par (.par P Q') (R'.subst (Subst.single z y)),
      Step.comL (Step.parR P hQ (by simp)) hR, StructCong.par_assoc _ _ _⟩
  · obtain ⟨w, hw⟩ := exists_freshName (P.freeNames ∪ Q.freeNames ∪ Q'.freeNames)
    have hwP : w ∉ P.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ : w ∉ Q.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ' : w ∉ Q'.freeNames := fun hm ↦ hw (by simp [hm])
    have hQw : Step Q (.inp x w) (Q'.swap z w) := hQ.rename_inp hwQ
    have hPQw : Step (.par P Q) (.inp x w) (.par P (Q'.swap z w)) :=
      Step.parR P hQw (by simp [hwP])
    have hsub : (Proc.par P (Q'.swap z w)).subst (Subst.single w y) =
        .par P (Q'.subst (Subst.single z y)) := by
      rw [Proc.subst_par, Proc.subst_single_of_notMem hwP,
        subst_single_swap_of_notMem hwQ']
    refine ⟨.par (.par P (Q'.subst (Subst.single z y))) R', ?_, StructCong.par_assoc _ _ _⟩
    simpa [hsub] using Step.comR hPQw hR
  · obtain ⟨w, hw⟩ := exists_freshName (P.freeNames ∪ Q.freeNames ∪ R.freeNames ∪
      Q'.freeNames ∪ R'.freeNames)
    have hwP : w ∉ P.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ : w ∉ Q.freeNames := fun hm ↦ hw (by simp [hm])
    have hwR : w ∉ R.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ' : w ∉ Q'.freeNames := fun hm ↦ hw (by simp [hm])
    have hwR' : w ∉ R'.freeNames := fun hm ↦ hw (by simp [hm])
    have hQw : Step Q (.bout x w) (Q'.swap z w) := hQ.rename_bout hwQ
    have hRw : Step R (.inp x w) (R'.swap z w) := hR.rename_inp hwR
    refine ⟨.res w (.par (.par P (Q'.swap z w)) (R'.swap z w)),
      Step.closeL (Step.parR P hQw (by simp [hwP])) hRw, ?_⟩
    have hres_eq : Proc.res z (.par Q' R') = Proc.res w (.par (Q'.swap z w) (R'.swap z w)) := by
      have : w ∉ (Proc.par Q' R').freeNames := by simp [hwQ', hwR']
      simpa [Proc.swap_par] using Proc.res_eq_res_iff.mpr ⟨Or.inr this, rfl⟩
    rw [hres_eq]
    have h1 : StructCong (.par P (.res w (.par (Q'.swap z w) (R'.swap z w))))
        (.res w (.par P (.par (Q'.swap z w) (R'.swap z w)))) :=
      (StructCong.par_comm _ _).trans <|
        (StructCong.ext_par w _ P hwP).trans (StructCong.res w (StructCong.par_comm _ _))
    exact h1.trans (StructCong.res w (StructCong.par_assoc _ _ _))
  · obtain ⟨w, hw⟩ := exists_freshName (P.freeNames ∪ Q.freeNames ∪ R.freeNames ∪
      Q'.freeNames ∪ R'.freeNames)
    have hwP : w ∉ P.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ : w ∉ Q.freeNames := fun hm ↦ hw (by simp [hm])
    have hwR : w ∉ R.freeNames := fun hm ↦ hw (by simp [hm])
    have hwQ' : w ∉ Q'.freeNames := fun hm ↦ hw (by simp [hm])
    have hwR' : w ∉ R'.freeNames := fun hm ↦ hw (by simp [hm])
    have hQw : Step Q (.inp x w) (Q'.swap z w) := hQ.rename_inp hwQ
    have hRw : Step R (.bout x w) (R'.swap z w) := hR.rename_bout hwR
    refine ⟨.res w (.par (.par P (Q'.swap z w)) (R'.swap z w)),
      Step.closeR (Step.parR P hQw (by simp [hwP])) hRw, ?_⟩
    have hres_eq : Proc.res z (.par Q' R') = Proc.res w (.par (Q'.swap z w) (R'.swap z w)) := by
      have : w ∉ (Proc.par Q' R').freeNames := by simp [hwQ', hwR']
      simpa [Proc.swap_par] using Proc.res_eq_res_iff.mpr ⟨Or.inr this, rfl⟩
    rw [hres_eq]
    have h1 : StructCong (.par P (.res w (.par (Q'.swap z w) (R'.swap z w))))
        (.res w (.par P (.par (Q'.swap z w) (R'.swap z w)))) :=
      (StructCong.par_comm _ _).trans <|
        (StructCong.ext_par w _ P hwP).trans (StructCong.res w (StructCong.par_comm _ _))
    exact h1.trans (StructCong.res w (StructCong.par_assoc _ _ _))

private lemma step_par_assoc_fwd {P Q R T : Proc} {α : Action}
    (h : Step (.par P (.par Q R)) α T) :
    ∃ T', Step (.par (.par P Q) R) α T' ∧ StructCong T T' := by
  rcases h.inv_par with
    ⟨P', hP, hdisj, rfl⟩ |
    ⟨QR', hQR, hdisj, rfl⟩ |
    ⟨x, y, z, P', QR', rfl, hP, hQR, rfl⟩ |
    ⟨x, y, z, P', QR', rfl, hP, hQR, rfl⟩ |
    ⟨x, z, P', QR', rfl, hP, hQR, rfl⟩ |
    ⟨x, z, P', QR', rfl, hP, hQR, rfl⟩
  · simp only [Proc.freeNames_par, Finset.disjoint_union_right] at hdisj
    exact ⟨.par (.par P' Q) R, Step.parL R (Step.parL Q hP hdisj.1) hdisj.2,
      StructCong.par_assoc P' Q R⟩
  · exact step_par_assoc_fwd_right hQR hdisj
  · rcases hQR.inv_par with
      ⟨Q', hQ, hdisjR, rfl⟩ |
      ⟨R', hR, hdisjQ, rfl⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩
    · have hzR : z ∉ R.freeNames := Finset.disjoint_left.mp hdisjR (by simp)
      refine ⟨.par (.par P' (Q'.subst (Subst.single z y))) R,
        Step.parL R (Step.comL hP hQ) (by simp), ?_⟩
      rw [Proc.subst_par, Proc.subst_single_of_notMem hzR]
      exact StructCong.par_assoc _ _ _
    · have hzQ : z ∉ Q.freeNames := Finset.disjoint_left.mp hdisjQ (by simp)
      refine ⟨.par (.par P' Q) (R'.subst (Subst.single z y)),
        Step.comL (Step.parL Q hP (by simp)) hR, ?_⟩
      rw [Proc.subst_par, Proc.subst_single_of_notMem hzQ]
      exact StructCong.par_assoc _ _ _
    · cases htau
    · cases htau
    · cases htau
    · cases htau
  · rcases hQR.inv_par with
      ⟨Q', hQ, _, rfl⟩ |
      ⟨R', hR, _, rfl⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩
    · exact ⟨.par (.par (P'.subst (Subst.single z y)) Q') R,
        Step.parL R (Step.comR hP hQ) (by simp), StructCong.par_assoc _ _ _⟩
    · obtain ⟨w, hw⟩ := exists_freshName (P.freeNames ∪ Q.freeNames ∪ P'.freeNames)
      have hwP : w ∉ P.freeNames := fun hm ↦ hw (by simp [hm])
      have hwQ : w ∉ Q.freeNames := fun hm ↦ hw (by simp [hm])
      have hwP' : w ∉ P'.freeNames := fun hm ↦ hw (by simp [hm])
      have hPw : Step P (.inp x w) (P'.swap z w) := hP.rename_inp hwP
      have hPQw : Step (.par P Q) (.inp x w) (.par (P'.swap z w) Q) :=
        Step.parL Q hPw (by simp [hwQ])
      have hsub : (Proc.par (P'.swap z w) Q).subst (Subst.single w y) =
          .par (P'.subst (Subst.single z y)) Q := by
        rw [Proc.subst_par, Proc.subst_single_of_notMem hwQ,
          subst_single_swap_of_notMem hwP']
      refine ⟨.par (.par (P'.subst (Subst.single z y)) Q) R', ?_, StructCong.par_assoc _ _ _⟩
      simpa [hsub] using Step.comR hPQw hR
    · cases htau
    · cases htau
    · cases htau
    · cases htau
  · rcases hQR.inv_par with
      ⟨Q', hQ, hdisjR, rfl⟩ |
      ⟨R', hR, hdisjQ, rfl⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩
    · have hzR : z ∉ R.freeNames := Finset.disjoint_left.mp hdisjR (by simp)
      refine ⟨.par (.res z (.par P' Q')) R, Step.parL R (Step.closeL hP hQ) (by simp), ?_⟩
      exact (StructCong.res z (StructCong.par_assoc P' Q' R)).trans
        (StructCong.symm (StructCong.ext_par z (.par P' Q') R hzR))
    · refine ⟨.res z (.par (.par P' Q) R'),
        Step.closeL (Step.parL Q hP hdisjQ) hR,
        StructCong.res z (StructCong.par_assoc P' Q R')⟩
    · cases htau
    · cases htau
    · cases htau
    · cases htau
  · rcases hQR.inv_par with
      ⟨Q', hQ, hdisjR, rfl⟩ |
      ⟨R', hR, hdisjQ, rfl⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩
    · have hzR : z ∉ R.freeNames := Finset.disjoint_left.mp hdisjR (by simp)
      refine ⟨.par (.res z (.par P' Q')) R, Step.parL R (Step.closeR hP hQ) (by simp), ?_⟩
      exact (StructCong.res z (StructCong.par_assoc P' Q' R)).trans
        (StructCong.symm (StructCong.ext_par z (.par P' Q') R hzR))
    · refine ⟨.res z (.par (.par P' Q) R'),
        Step.closeR (Step.parL Q hP hdisjQ) hR,
        StructCong.res z (StructCong.par_assoc P' Q R')⟩
    · cases htau
    · cases htau
    · cases htau
    · cases htau

private lemma step_par_assoc_bwd {P Q R T : Proc} {α : Action}
    (h : Step (.par (.par P Q) R) α T) :
    ∃ T', Step (.par P (.par Q R)) α T' ∧ StructCong T T' := by
  obtain ⟨T₁, h1, hc1⟩ := step_par_comm h
  have h1' : ∃ T₂, Step (.par R (.par Q P)) α T₂ ∧ StructCong T₁ T₂ := by
    rcases h1.inv_par with
      ⟨R', hR, hdisj, rfl⟩ |
      ⟨PQ', hPQ, hdisj, rfl⟩ |
      ⟨x, y, z, R', PQ', rfl, hR, hPQ, rfl⟩ |
      ⟨x, y, z, R', PQ', rfl, hR, hPQ, rfl⟩ |
      ⟨x, z, R', PQ', rfl, hR, hPQ, rfl⟩ |
      ⟨x, z, R', PQ', rfl, hR, hPQ, rfl⟩
    · exact ⟨.par R' (.par Q P), Step.parL (.par Q P) hR
        (by simpa [Proc.freeNames_par, Finset.union_comm] using hdisj),
        StructCong.par_right R' (StructCong.par_comm P Q)⟩
    · obtain ⟨QP', hQP, hcong⟩ := step_par_comm hPQ
      exact ⟨.par R QP', Step.parR R hQP hdisj, StructCong.par_right R hcong⟩
    · obtain ⟨QP', hQP, hcong⟩ := step_par_comm hPQ
      exact ⟨.par R' (QP'.subst (Subst.single z y)), Step.comL hR hQP,
        StructCong.par_right R' (hcong.subst _)⟩
    · obtain ⟨QP', hQP, hcong⟩ := step_par_comm hPQ
      exact ⟨.par (R'.subst (Subst.single z y)) QP', Step.comR hR hQP,
        StructCong.par_right _ hcong⟩
    · obtain ⟨QP', hQP, hcong⟩ := step_par_comm hPQ
      exact ⟨.res z (.par R' QP'), Step.closeL hR hQP,
        StructCong.res z (StructCong.par_right R' hcong)⟩
    · obtain ⟨QP', hQP, hcong⟩ := step_par_comm hPQ
      exact ⟨.res z (.par R' QP'), Step.closeR hR hQP,
        StructCong.res z (StructCong.par_right R' hcong)⟩
  obtain ⟨T₂, h2, hc2⟩ := h1'
  obtain ⟨T₃, h3, hc3⟩ := step_par_assoc_fwd h2
  obtain ⟨T₄, h4, hc4⟩ := step_par_comm h3
  have h4' : ∃ T₅, Step (.par P (.par Q R)) α T₅ ∧ StructCong T₄ T₅ := by
    rcases h4.inv_par with
      ⟨P', hP, hdisj, rfl⟩ |
      ⟨RQ', hRQ, hdisj, rfl⟩ |
      ⟨x, y, z, P', RQ', rfl, hP, hRQ, rfl⟩ |
      ⟨x, y, z, P', RQ', rfl, hP, hRQ, rfl⟩ |
      ⟨x, z, P', RQ', rfl, hP, hRQ, rfl⟩ |
      ⟨x, z, P', RQ', rfl, hP, hRQ, rfl⟩
    · exact ⟨.par P' (.par Q R), Step.parL (.par Q R) hP
        (by simpa [Proc.freeNames_par, Finset.union_comm] using hdisj),
        StructCong.par_right P' (StructCong.par_comm R Q)⟩
    · obtain ⟨QR', hQR, hcong⟩ := step_par_comm hRQ
      exact ⟨.par P QR', Step.parR P hQR hdisj, StructCong.par_right P hcong⟩
    · obtain ⟨QR', hQR, hcong⟩ := step_par_comm hRQ
      exact ⟨.par P' (QR'.subst (Subst.single z y)), Step.comL hP hQR,
        StructCong.par_right P' (hcong.subst _)⟩
    · obtain ⟨QR', hQR, hcong⟩ := step_par_comm hRQ
      exact ⟨.par (P'.subst (Subst.single z y)) QR', Step.comR hP hQR,
        StructCong.par_right _ hcong⟩
    · obtain ⟨QR', hQR, hcong⟩ := step_par_comm hRQ
      exact ⟨.res z (.par P' QR'), Step.closeL hP hQR,
        StructCong.res z (StructCong.par_right P' hcong)⟩
    · obtain ⟨QR', hQR, hcong⟩ := step_par_comm hRQ
      exact ⟨.res z (.par P' QR'), Step.closeR hP hQR,
        StructCong.res z (StructCong.par_right P' hcong)⟩
  obtain ⟨T₅, h5, hc5⟩ := h4'
  exact ⟨T₅, h5, ((hc1.trans hc2).trans hc3).trans (hc4.trans hc5)⟩

private lemma step_ext_par_fwd_closeL {x a z : Name} {P Q T Q' : Proc}
    (hx : x ∉ Q.freeNames) (hT : Step (.res x P) (.bout a z) T) (hQ : Step Q (.inp a z) Q') :
    ∃ R', Step (.res x (.par P Q)) .tau R' ∧ StructCong (.res z (.par T Q')) R' := by
  rcases hT.inv_res with
    ⟨w, P', hw, hwx, hstep, rfl⟩ |
    ⟨a', z', heq, hza, hzx, hstep⟩
  · obtain ⟨u, hu⟩ := exists_freshName
      (P.freeNames ∪ Q.freeNames ∪ P'.freeNames ∪ Q'.freeNames ∪ {x, w, a, z})
    have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
    have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
    have huP' : u ∉ P'.freeNames := fun hm ↦ hu (by simp [hm])
    have huQ' : u ∉ Q'.freeNames := fun hm ↦ hu (by simp [hm])
    have huα : u ∉ (Action.bout a z).names := by
      simp only [Action.names_bout, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hm ↦ hu (by simp [hm]), fun hm ↦ hu (by simp [hm])⟩
    have hsw := hstep.swap w u
    rw [res_swap_eq_of_notMem hwx huP, action_swap_of_notMem hw huα] at hsw
    have hres_src : Proc.res x (.par P Q) = .res u (.par (P.swap x u) Q) := by
      have huPQ : u ∉ (Proc.par P Q).freeNames := by simp [huP, huQ]
      simpa [Proc.swap_par, Proc.swap_fresh hx huQ] using
        (Proc.res_eq_res_iff (y₁ := x)).mpr ⟨Or.inr huPQ, rfl⟩
    refine ⟨.res u (.res z (.par (P'.swap w u) Q')), ?_, ?_⟩
    · rw [hres_src]
      exact Step.res u (Step.closeL hsw hQ) (by simp)
    · have hres_P' : Proc.res w P' = Proc.res u (P'.swap w u) :=
        Proc.res_eq_res_iff.mpr ⟨Or.inr huP', rfl⟩
      rw [hres_P']
      exact (StructCong.res z (StructCong.ext_par u (P'.swap w u) Q' huQ')).trans
        (StructCong.ext_res z u _)
  · cases heq
    have hzQ : z ∉ Q.freeNames := hQ.notMem_freeNames_of_inp
    have hres_src : Proc.res x (.par P Q) = .res z (.par (P.swap x z) Q) := by
      have hzPQ : z = x ∨ z ∉ (Proc.par P Q).freeNames := by
        rcases hzx with rfl | hzP
        · exact Or.inl rfl
        · exact Or.inr (by simp [hzP, hzQ])
      simpa [Proc.swap_par, Proc.swap_fresh hx hzQ] using
        Proc.res_eq_res_iff.mpr ⟨hzPQ, rfl⟩
    refine ⟨.res z (.par T Q'), ?_, StructCong.refl _⟩
    rw [hres_src]
    simpa using Step.res z (Step.comL hstep hQ) (by simp)

private lemma step_ext_par_fwd_closeR {x a z : Name} {P Q T Q' : Proc}
    (hx : x ∉ Q.freeNames) (hT : Step (.res x P) (.inp a z) T) (hQ : Step Q (.bout a z) Q') :
    ∃ R', Step (.res x (.par P Q)) .tau R' ∧ StructCong (.res z (.par T Q')) R' := by
  obtain ⟨u, hu⟩ := exists_freshName
    (P.freeNames ∪ Q.freeNames ∪ T.freeNames ∪ Q'.freeNames ∪ {x, a, z})
  have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
  have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
  have huT : u ∉ T.freeNames := fun hm ↦ hu (by simp [hm])
  have huQ' : u ∉ Q'.freeNames := fun hm ↦ hu (by simp [hm])
  have hux : u ≠ x := fun hm ↦ hu (by simp [hm])
  have hTu : Step (.res x P) (.inp a u) (T.swap z u) := hT.rename_inp (by simp [huP])
  have hQu : Step Q (.bout a u) (Q'.swap z u) := hQ.rename_bout huQ
  rcases hTu.inv_res_inp_of_ne (Ne.symm hux) with ⟨_, P', hP, hTeq⟩
  have hxQ'u : x ∉ (Q'.swap z u).freeNames := by
    intro hm
    have hsub := hQu.freeNames_target_subset hm
    simp only [Action.boundNames_bout, Finset.mem_union, Finset.mem_singleton] at hsub
    exact hx (hsub.resolve_right (Ne.symm hux))
  refine ⟨.res x (.res u (.par P' (Q'.swap z u))),
    Step.res x (Step.closeR hP hQu) (by simp), ?_⟩
  have hres_R : Proc.res z (.par T Q') = Proc.res u (.par (T.swap z u) (Q'.swap z u)) := by
    have : u ∉ (Proc.par T Q').freeNames := by simp [huT, huQ']
    simpa [Proc.swap_par] using Proc.res_eq_res_iff.mpr ⟨Or.inr this, rfl⟩
  rw [hres_R, hTeq]
  exact (StructCong.res u (StructCong.ext_par x P' (Q'.swap z u) hxQ'u)).trans
    (StructCong.ext_res u x _)

private lemma step_ext_par_fwd {x : Name} {P Q R : Proc} {α : Action}
    (hx : x ∉ Q.freeNames) (h : Step (.par (.res x P) Q) α R) :
    ∃ R', Step (.res x (.par P Q)) α R' ∧ StructCong R R' := by
  rcases h.inv_par with
    ⟨T, hT, hdisj, rfl⟩ |
    ⟨Q', hQ, hdisj, rfl⟩ |
    ⟨a, b, z, T, Q', rfl, hT, hQ, rfl⟩ |
    ⟨a, b, z, T, Q', rfl, hT, hQ, rfl⟩ |
    ⟨a, z, T, Q', rfl, hT, hQ, rfl⟩ |
    ⟨a, z, T, Q', rfl, hT, hQ, rfl⟩
  · rcases hT.inv_res with
      ⟨w, P', hw, hwx, hstep, rfl⟩ |
      ⟨a, z, rfl, hza, hzx, hstep⟩
    · obtain ⟨u, hu⟩ := exists_freshName
        (α.names ∪ P.freeNames ∪ Q.freeNames ∪ P'.freeNames ∪ {x, w})
      have huα : u ∉ α.names := fun hm ↦ hu (by simp [hm])
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      have huP' : u ∉ P'.freeNames := fun hm ↦ hu (by simp [hm])
      have hsw := hstep.swap w u
      rw [res_swap_eq_of_notMem hwx huP, action_swap_of_notMem hw huα] at hsw
      have hres_src : Proc.res x (.par P Q) = .res u (.par (P.swap x u) Q) := by
        have huPQ : u ∉ (Proc.par P Q).freeNames := by simp [huP, huQ]
        simpa [Proc.swap_par, Proc.swap_fresh hx huQ] using
          (Proc.res_eq_res_iff (y₁ := x)).mpr ⟨Or.inr huPQ, rfl⟩
      refine ⟨.res u (.par (P'.swap w u) Q), ?_, ?_⟩
      · rw [hres_src]
        exact Step.res u (Step.parL Q hsw hdisj) huα
      · have hres_P' : Proc.res w P' = Proc.res u (P'.swap w u) :=
          Proc.res_eq_res_iff.mpr ⟨Or.inr huP', rfl⟩
        rw [hres_P']
        exact StructCong.ext_par u (P'.swap w u) Q huQ
    · have hzQ : z ∉ Q.freeNames := Finset.disjoint_left.mp hdisj (by simp)
      have hres_src : Proc.res x (.par P Q) = .res z (.par (P.swap x z) Q) := by
        have hzPQ : z = x ∨ z ∉ (Proc.par P Q).freeNames := by
          rcases hzx with rfl | hzP
          · exact Or.inl rfl
          · exact Or.inr (by simp [hzP, hzQ])
        simpa [Proc.swap_par, Proc.swap_fresh hx hzQ] using
          Proc.res_eq_res_iff.mpr ⟨hzPQ, rfl⟩
      refine ⟨.par T Q, ?_, StructCong.refl _⟩
      rw [hres_src]
      exact Step.openOut (Step.parL Q hstep (by simp)) hza
  · obtain ⟨u, hu⟩ := exists_freshName
      (α.names ∪ P.freeNames ∪ Q.freeNames ∪ Q'.freeNames ∪ {x})
    have huα : u ∉ α.names := fun hm ↦ hu (by simp [hm])
    have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
    have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
    have huQ' : u ∉ Q'.freeNames := fun hm ↦ hu (by simp [hm])
    have hdisj' : Disjoint α.boundNames (P.swap x u).freeNames := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro b hb hbP
      rw [Proc.swap_def, Proc.mem_freeNames_perm] at hbP
      have hbu : b ≠ u := fun heq ↦ huα (heq ▸ Finset.mem_union_right _ hb)
      by_cases hbx : b = x
      · subst hbx
        simp only [Equiv.swap_inv, Equiv.swap_apply_left] at hbP
        exact huP hbP
      · simp only [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hbx hbu] at hbP
        exact hdisj hb (by simp [hbx, hbP])
    have hres_src : Proc.res x (.par P Q) = .res u (.par (P.swap x u) Q) := by
      have huPQ : u ∉ (Proc.par P Q).freeNames := by simp [huP, huQ]
      simpa [Proc.swap_par, Proc.swap_fresh hx huQ] using
        (Proc.res_eq_res_iff (y₁ := x)).mpr ⟨Or.inr huPQ, rfl⟩
    refine ⟨.res u (.par (P.swap x u) Q'), ?_, ?_⟩
    · rw [hres_src]
      exact Step.res u (Step.parR (P.swap x u) hQ hdisj') huα
    · have hres_P : Proc.res x P = Proc.res u (P.swap x u) :=
        Proc.res_eq_res_iff.mpr ⟨Or.inr huP, rfl⟩
      rw [hres_P]
      exact StructCong.ext_par u (P.swap x u) Q' huQ'
  · rcases hT.inv_res_out with ⟨hxa, hxb, P', hP, rfl⟩
    refine ⟨.res x (.par P' (Q'.subst (Subst.single z b))),
      Step.res x (Step.comL hP hQ) (by simp), ?_⟩
    exact StructCong.ext_par x P' _ (notMem_freeNames_subst_single hQ hx hxb)
  · have hxa : x ≠ a := fun heq ↦ hx (heq ▸ hQ.freeNames_action_subset (by simp))
    have hxb : x ≠ b := fun heq ↦ hx (heq ▸ hQ.freeNames_action_subset (by simp))
    obtain ⟨w, hw⟩ := exists_freshName (P.freeNames ∪ T.freeNames ∪ {x, a, b})
    have hwP : w ∉ P.freeNames := fun hm ↦ hw (by simp [hm])
    have hwT : w ∉ T.freeNames := fun hm ↦ hw (by simp [hm])
    have hwx : w ≠ x := fun hm ↦ hw (by simp [hm])
    have hTw : Step (.res x P) (.inp a w) (T.swap z w) :=
      hT.rename_inp (by simp [hwP])
    rcases hTw.inv_res_inp_of_ne (Ne.symm hwx) with ⟨_, P', hP, hTeq⟩
    have hxQ' : x ∉ Q'.freeNames := fun hm ↦ hx (by simpa using hQ.freeNames_target_subset hm)
    refine ⟨.res x (.par (P'.subst (Subst.single w b)) Q'),
      Step.res x (Step.comR hP hQ) (by simp), ?_⟩
    have hsub : T.subst (Subst.single z b) = .res x (P'.subst (Subst.single w b)) := by
      rw [← subst_single_swap_of_notMem hwT, hTeq,
        subst_res_single_of_ne (Ne.symm hwx) hxb]
    rw [hsub]
    exact StructCong.ext_par x (P'.subst (Subst.single w b)) Q' hxQ'
  · exact step_ext_par_fwd_closeL hx hT hQ
  · exact step_ext_par_fwd_closeR hx hT hQ

private lemma step_ext_par_bwd {x : Name} {P Q R : Proc} {α : Action}
    (hx : x ∉ Q.freeNames) (h : Step (.res x (.par P Q)) α R) :
    ∃ R', Step (.par (.res x P) Q) α R' ∧ StructCong R R' := by
  rcases h.inv_res with
    ⟨w, S, hw, hwx, hstep, rfl⟩ |
    ⟨a, z, rfl, hza, hzx, hstep⟩
  · have hwQ : w ∉ Q.freeNames := by
      rcases hwx with rfl | hnot
      · exact hx
      · intro hm; exact hnot (by simp [hm])
    have hQsw : Q.swap x w = Q := Proc.swap_fresh hx hwQ
    have hres_P : Proc.res x P = Proc.res w (P.swap x w) := by
      refine Proc.res_eq_res_iff.mpr ⟨?_, rfl⟩
      rcases hwx with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr (fun hm ↦ hnot (by simp [hm]))
    rw [Proc.swap_par, hQsw] at hstep
    rcases hstep.inv_par with
      ⟨P', hP, hdisj, rfl⟩ |
      ⟨Q', hQ, hdisj, rfl⟩ |
      ⟨a, b, z, P', Q', rfl, hP, hQ, rfl⟩ |
      ⟨a, b, z, P', Q', rfl, hP, hQ, rfl⟩ |
      ⟨a, z, P', Q', rfl, hP, hQ, rfl⟩ |
      ⟨a, z, P', Q', rfl, hP, hQ, rfl⟩
    · refine ⟨.par (.res w P') Q, ?_, StructCong.symm (StructCong.ext_par w P' Q hwQ)⟩
      rw [hres_P]
      exact Step.parL Q (Step.res w hP hw) hdisj
    · have hdisj' : Disjoint α.boundNames (Proc.res x P).freeNames := by
        rw [hres_P, Proc.freeNames_res]
        exact hdisj.mono_right (Finset.erase_subset w _)
      have hwQ' : w ∉ Q'.freeNames := by
        intro hm
        rcases Finset.mem_union.mp (hQ.freeNames_target_subset hm) with h1 | h2
        · exact hwQ h1
        · exact hw (Finset.mem_union_right _ h2)
      refine ⟨.par (.res x P) Q', Step.parR (.res x P) hQ hdisj', ?_⟩
      rw [hres_P]
      exact StructCong.symm (StructCong.ext_par w (P.swap x w) Q' hwQ')
    · have hwa : w ≠ a := fun heq ↦ hwQ (heq ▸ hQ.freeNames_action_subset (by simp))
      by_cases hwb : w = b
      · subst hwb
        have hQw : Step Q (.inp a w) (Q'.swap z w) := hQ.rename_inp hwQ
        have hQeq : Q'.subst (Subst.single z w) = Q'.swap z w := by
          refine subst_single_eq_swap_or_eq ?_
          by_cases hwz : w = z
          · exact Or.inl hwz
          · right
            intro hm
            have hsub := hQ.freeNames_target_subset hm
            simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hsub
            exact hwQ (hsub.resolve_right hwz)
        refine ⟨.res w (.par P' (Q'.swap z w)), ?_, by rw [hQeq]; exact StructCong.refl _⟩
        rw [hres_P]
        exact Step.closeL (Step.openOut hP hwa) hQw
      · refine ⟨.par (.res w P') (Q'.subst (Subst.single z b)), ?_, ?_⟩
        · rw [hres_P]
          exact Step.comL (Step.res w hP (by simp [hwa, hwb])) hQ
        · exact StructCong.symm (StructCong.ext_par w P' _
            (notMem_freeNames_subst_single hQ hwQ hwb))
    · have hwa : w ≠ a := fun heq ↦ hwQ (heq ▸ hQ.freeNames_action_subset (by simp))
      have hwb : w ≠ b := fun heq ↦ hwQ (heq ▸ hQ.freeNames_action_subset (by simp))
      obtain ⟨u, hu⟩ := exists_freshName ((P.swap x w).freeNames ∪ P'.freeNames ∪ {w, a, b})
      have huP : u ∉ (P.swap x w).freeNames := fun hm ↦ hu (by simp [hm])
      have huP' : u ∉ P'.freeNames := fun hm ↦ hu (by simp [hm])
      have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
      have hPu : Step (P.swap x w) (.inp a u) (P'.swap z u) := hP.rename_inp huP
      have hwQ' : w ∉ Q'.freeNames := fun hm ↦ hwQ (by simpa using hQ.freeNames_target_subset hm)
      refine ⟨.par ((Proc.res w (P'.swap z u)).subst (Subst.single u b)) Q', ?_, ?_⟩
      · rw [hres_P]
        exact Step.comR (Step.res w hPu (by simp [hwa, Ne.symm huw])) hQ
      · rw [subst_res_single_of_ne (Ne.symm huw) hwb, subst_single_swap_of_notMem huP']
        exact StructCong.symm (StructCong.ext_par w (P'.subst (Subst.single z b)) Q' hwQ')
    · have hwa : w ≠ a := fun heq ↦ hwQ (heq ▸ hQ.freeNames_action_subset (by simp))
      obtain ⟨u, hu⟩ := exists_freshName
        ((P.swap x w).freeNames ∪ Q.freeNames ∪ P'.freeNames ∪ Q'.freeNames ∪ {w, a, z})
      have huP : u ∉ (P.swap x w).freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      have huP' : u ∉ P'.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ' : u ∉ Q'.freeNames := fun hm ↦ hu (by simp [hm])
      have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
      have hPu : Step (P.swap x w) (.bout a u) (P'.swap z u) := hP.rename_bout huP
      have hQu : Step Q (.inp a u) (Q'.swap z u) := hQ.rename_inp huQ
      have hwQ'u : w ∉ (Q'.swap z u).freeNames := by
        intro hm
        have hsub := hQu.freeNames_target_subset hm
        simp only [Action.boundNames_inp, Finset.mem_union, Finset.mem_singleton] at hsub
        exact hwQ (hsub.resolve_right (Ne.symm huw))
      refine ⟨.res u (.par (.res w (P'.swap z u)) (Q'.swap z u)), ?_, ?_⟩
      · rw [hres_P]
        exact Step.closeL (Step.res w hPu (by simp [hwa, Ne.symm huw])) hQu
      · have hres_eq : Proc.res z (.par P' Q') = Proc.res u (.par (P'.swap z u) (Q'.swap z u)) := by
          have : u ∉ (Proc.par P' Q').freeNames := by simp [huP', huQ']
          simpa [Proc.swap_par] using Proc.res_eq_res_iff.mpr ⟨Or.inr this, rfl⟩
        rw [hres_eq]
        exact (StructCong.ext_res w u _).trans
          (StructCong.res u (StructCong.symm (StructCong.ext_par w _ _ hwQ'u)))
    · have hwa : w ≠ a := fun heq ↦ hwQ (heq ▸ hQ.freeNames_action_subset (by simp))
      obtain ⟨u, hu⟩ := exists_freshName
        ((P.swap x w).freeNames ∪ Q.freeNames ∪ P'.freeNames ∪ Q'.freeNames ∪ {w, a, z})
      have huP : u ∉ (P.swap x w).freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      have huP' : u ∉ P'.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ' : u ∉ Q'.freeNames := fun hm ↦ hu (by simp [hm])
      have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
      have hPu : Step (P.swap x w) (.inp a u) (P'.swap z u) := hP.rename_inp huP
      have hQu : Step Q (.bout a u) (Q'.swap z u) := hQ.rename_bout huQ
      have hwQ'u : w ∉ (Q'.swap z u).freeNames := by
        intro hm
        have hsub := hQu.freeNames_target_subset hm
        simp only [Action.boundNames_bout, Finset.mem_union, Finset.mem_singleton] at hsub
        exact hwQ (hsub.resolve_right (Ne.symm huw))
      refine ⟨.res u (.par (.res w (P'.swap z u)) (Q'.swap z u)), ?_, ?_⟩
      · rw [hres_P]
        exact Step.closeR (Step.res w hPu (by simp [hwa, Ne.symm huw])) hQu
      · have hres_eq : Proc.res z (.par P' Q') = Proc.res u (.par (P'.swap z u) (Q'.swap z u)) := by
          have : u ∉ (Proc.par P' Q').freeNames := by simp [huP', huQ']
          simpa [Proc.swap_par] using Proc.res_eq_res_iff.mpr ⟨Or.inr this, rfl⟩
        rw [hres_eq]
        exact (StructCong.ext_res w u _).trans
          (StructCong.res u (StructCong.symm (StructCong.ext_par w _ _ hwQ'u)))
  · have hzQ : z ∉ Q.freeNames := by
      rcases hzx with rfl | hnot
      · exact hx
      · intro hm; exact hnot (by simp [hm])
    have hres_P : Proc.res x P = Proc.res z (P.swap x z) := by
      refine Proc.res_eq_res_iff.mpr ⟨?_, rfl⟩
      rcases hzx with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr (fun hm ↦ hnot (by simp [hm]))
    rw [Proc.swap_par, Proc.swap_fresh hx hzQ] at hstep
    rcases hstep.inv_par with
      ⟨P', hP, _, rfl⟩ |
      ⟨Q', hQ, _, rfl⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩ |
      ⟨_, _, _, _, htau, _, _, _⟩
    · refine ⟨.par P' Q, ?_, StructCong.refl _⟩
      rw [hres_P]
      exact Step.parL Q (Step.openOut hP hza) (by simp [hzQ])
    · exact False.elim (hzQ (hQ.freeNames_action_subset (by simp)))
    · cases htau
    · cases htau
    · cases htau
    · cases htau

private lemma step_ext_res {x y : Name} {P R : Proc} {α : Action}
    (h : Step (.res x (.res y P)) α R) :
    ∃ R', Step (.res y (.res x P)) α R' ∧ StructCong R R' := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨R, h, StructCong.refl R⟩
  · rcases h.inv_res with
      ⟨w, S, hw, hwx, hstep, rfl⟩ |
      ⟨a, z, rfl, hza, hzx, hstep⟩
    · obtain ⟨u, hu⟩ := exists_freshName (α.names ∪ P.freeNames ∪ S.freeNames ∪ {x, y, w})
      have huα : u ∉ α.names := fun hm ↦ hu (by simp [hm])
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huS : u ∉ S.freeNames := fun hm ↦ hu (by simp [hm])
      have hux : u ≠ x := fun hm ↦ hu (by simp [hm])
      have huy : u ≠ y := fun hm ↦ hu (by simp [hm])
      have hsw := hstep.swap w u
      rw [res_swap_eq_of_notMem hwx (by simp [huP]), action_swap_of_notMem hw huα] at hsw
      rw [Proc.swap_res, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm huy)] at hsw
      rcases hsw.inv_res with
        ⟨v, P', hv, hvy, hstep2, hSeq⟩ |
        ⟨a, z, rfl, hza, hzy, hstep2⟩
      · obtain ⟨t, ht⟩ := exists_freshName
          (α.names ∪ P.freeNames ∪ P'.freeNames ∪ {x, y, u, v})
        have htα : t ∉ α.names := fun hm ↦ ht (by simp [hm])
        have htP : t ∉ P.freeNames := fun hm ↦ ht (by simp [hm])
        have htP' : t ∉ P'.freeNames := fun hm ↦ ht (by simp [hm])
        have htx : t ≠ x := fun hm ↦ ht (by simp [hm])
        have hty : t ≠ y := fun hm ↦ ht (by simp [hm])
        have htu : t ≠ u := fun hm ↦ ht (by simp [hm])
        have htPu : t ∉ (P.swap x u).freeNames := by
          rw [Proc.swap_def, Proc.mem_freeNames_perm]
          simp [Equiv.swap_apply_of_ne_of_ne htx htu, htP]
        have hsw2 := hstep2.swap v t
        rw [res_swap_eq_of_notMem hvy htPu, action_swap_of_notMem hv htα] at hsw2
        have hcomm : (P.swap x u).swap y t = (P.swap y t).swap x u := by
          rw [Proc.swap_def, Proc.swap_def, Proc.swap_def, Proc.swap_def, ← Proc.perm_mul,
            ← Proc.perm_mul]
          congr 1
          ext b
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hbx : b = x
          · subst hbx
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huy (Ne.symm htu),
              Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm htx), Equiv.swap_apply_left]
          · by_cases hbu : b = u
            · subst hbu
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm htx),
                Equiv.swap_apply_of_ne_of_ne huy (Ne.symm htu), Equiv.swap_apply_right]
            · by_cases hby : b = y
              · subst hby
                rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm huy),
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne htx htu]
              · by_cases hbt : b = t
                · subst hbt
                  rw [Equiv.swap_apply_of_ne_of_ne htx htu, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm huy)]
                · rw [Equiv.swap_apply_of_ne_of_ne hbx hbu,
                    Equiv.swap_apply_of_ne_of_ne hby hbt,
                    Equiv.swap_apply_of_ne_of_ne hbx hbu]
        have hres_src : Proc.res y (.res x P) = .res t (.res u ((P.swap y t).swap x u)) := by
          have h1 : Proc.res y (.res x P) = .res t ((Proc.res x P).swap y t) :=
            Proc.res_eq_res_iff.mpr ⟨Or.inr (by simp [htP]), rfl⟩
          rw [h1, Proc.swap_res, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm htx)]
          congr 1
          have huPt : u ∉ (P.swap y t).freeNames := by
            rw [Proc.swap_def, Proc.mem_freeNames_perm]
            simp [Equiv.swap_apply_of_ne_of_ne huy htu.symm, huP]
          exact Proc.res_eq_res_iff.mpr ⟨Or.inr huPt, rfl⟩
        refine ⟨.res t (.res u (P'.swap v t)), ?_, ?_⟩
        · rw [hres_src, ← hcomm]
          exact Step.res t (Step.res u hsw2 huα) htα
        · have hR1 : Proc.res w S = Proc.res u (S.swap w u) :=
            Proc.res_eq_res_iff.mpr ⟨Or.inr huS, rfl⟩
          have hR2 : Proc.res v P' = Proc.res t (P'.swap v t) :=
            Proc.res_eq_res_iff.mpr ⟨Or.inr htP', rfl⟩
          rw [hR1, hSeq, hR2]
          exact StructCong.ext_res u t (P'.swap v t)
      · have hzu : z ≠ u := fun heq ↦ huα (heq ▸ by simp)
        have hres_src : Proc.res y (.res x P) = .res z (.res u ((P.swap x u).swap y z)) := by
          have h1 : Proc.res y (.res x P) = Proc.res y (.res u (P.swap x u)) := by
            congr 1; exact Proc.res_eq_res_iff.mpr ⟨Or.inr huP, rfl⟩
          rw [h1]
          have h2 : Proc.res y (.res u (P.swap x u)) =
              Proc.res z ((Proc.res u (P.swap x u)).swap y z) := by
            refine Proc.res_eq_res_iff.mpr ⟨?_, rfl⟩
            rcases hzy with rfl | hnot
            · exact Or.inl rfl
            · exact Or.inr (fun hm ↦ hnot (Finset.mem_of_mem_erase (by simpa using hm)))
          rw [h2, Proc.swap_res, Equiv.swap_apply_of_ne_of_ne huy (Ne.symm hzu)]
        refine ⟨.res u (S.swap w u), ?_, ?_⟩
        · rw [hres_src]
          have hua : u ≠ a := fun heq ↦ huα (heq ▸ by simp)
          exact Step.openOut (Step.res u hstep2 (by simp [hua, Ne.symm hzu])) hza
        · have hR1 : Proc.res w S = Proc.res u (S.swap w u) :=
            Proc.res_eq_res_iff.mpr ⟨Or.inr huS, rfl⟩
          rw [hR1]
          exact StructCong.refl _
    · -- S-Open on outer `res x`: `α = bout a z`, `z ≠ a`, `(z = x ∨ z ∉ fn(res y P))`,
      -- `(res y P).swap x z --[out a z]--> R`.
      obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ R.freeNames ∪ {x, y, a, z})
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have hux : u ≠ x := fun hm ↦ hu (by simp [hm])
      have hua : u ≠ a := fun hm ↦ hu (by simp [hm])
      have huz : u ≠ z := fun hm ↦ hu (by simp [hm])
      have hres_y : Proc.res y P = Proc.res u (P.swap y u) :=
        Proc.res_eq_res_iff.mpr ⟨Or.inr huP, rfl⟩
      rw [hres_y, Proc.swap_res, Equiv.swap_apply_of_ne_of_ne hux huz] at hstep
      rcases hstep.inv_res_out with ⟨_, _, P', hP', rfl⟩
      have hres_src : Proc.res y (.res x P) = .res u (.res z ((P.swap y u).swap x z)) := by
        have h1 : Proc.res y (.res x P) = Proc.res u ((Proc.res x P).swap y u) :=
          Proc.res_eq_res_iff.mpr ⟨Or.inr (by simp [huP]), rfl⟩
        rw [h1, Proc.swap_res, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hux)]
        congr 1
        refine Proc.res_eq_res_iff.mpr ⟨?_, rfl⟩
        rcases hzx with rfl | hnot
        · exact Or.inl rfl
        · right
          rw [Proc.swap_def, Proc.mem_freeNames_perm]
          intro hm
          by_cases hzy : z = y
          · subst hzy
            simp only [Equiv.swap_inv, Equiv.swap_apply_left] at hm
            exact huP hm
          · simp only [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hzy (Ne.symm huz)] at hm
            exact hnot (by simp [hzy, hm])
      refine ⟨.res u P', ?_, StructCong.refl _⟩
      rw [hres_src]
      exact Step.res u (Step.openOut hP' hza) (by simp [hua, huz])

private lemma step_rep_unfold_fwd {P R : Proc} {α : Action} (h : Step (.rep P) α R) :
    ∃ R', Step (.par P (.rep P)) α R' ∧ StructCong R R' := by
  rcases h.inv_rep with
    ⟨P', hP, rfl⟩ |
    ⟨x, y, z, P', P'', rfl, hOut, hIn, rfl⟩ |
    ⟨x, z, P', P'', rfl, hBout, hIn, rfl⟩
  · exact ⟨.par P' (.rep P),
      Step.parL (.rep P) hP (by simpa using hP.disjoint_boundNames_freeNames), StructCong.refl _⟩
  · have hzP : z ∉ P.freeNames := hIn.notMem_freeNames_of_inp
    have hsub : (Proc.par P'' (.rep P)).subst (Subst.single z y) =
        .par (P''.subst (Subst.single z y)) (.rep P) := by
      rw [Proc.subst_par, Proc.subst_rep, Proc.subst_single_of_notMem hzP]
    refine ⟨.par P' (.par (P''.subst (Subst.single z y)) (.rep P)), ?_,
      StructCong.symm (StructCong.par_assoc _ _ _)⟩
    simpa [hsub] using Step.comL hOut (Step.rep hIn)
  · have hzP : z ∉ P.freeNames := hIn.notMem_freeNames_of_inp
    refine ⟨.res z (.par P' (.par P'' (.rep P))),
      Step.closeL hBout (Step.rep hIn), ?_⟩
    exact (StructCong.ext_par z (.par P' P'') (.rep P) (by simpa using hzP)).trans
      (StructCong.res z (StructCong.symm (StructCong.par_assoc _ _ _)))

private lemma step_rep_unfold_bwd {P R : Proc} {α : Action} (h : Step (.par P (.rep P)) α R) :
    ∃ R', Step (.rep P) α R' ∧ StructCong R R' := by
  rcases h.inv_par with
    ⟨P', hP, _, rfl⟩ |
    ⟨R', hRep, _, rfl⟩ |
    ⟨x, y, z, P', R', rfl, hP, hRep, rfl⟩ |
    ⟨x, y, z, P', R', rfl, hP, hRep, rfl⟩ |
    ⟨x, z, P', R', rfl, hP, hRep, rfl⟩ |
    ⟨x, z, P', R', rfl, hP, hRep, rfl⟩
  · exact ⟨.par P' (.rep P), Step.rep hP, StructCong.refl _⟩
  · rcases hRep.inv_rep with
      ⟨P', hP, rfl⟩ |
      ⟨x, y, z, P', P'', rfl, hOut, hIn, rfl⟩ |
      ⟨x, z, P', P'', rfl, hBout, hIn, rfl⟩
    · refine ⟨.par P' (.rep P), Step.rep hP, ?_⟩
      exact (StructCong.par_assoc P P' (.rep P)).trans <|
        (StructCong.par_left (.rep P) (StructCong.par_comm P P')).trans <|
        (StructCong.symm (StructCong.par_assoc P' P (.rep P))).trans
          (StructCong.par_right P' (StructCong.symm (StructCong.rep_unfold P)))
    · refine ⟨.par (.par P' (P''.subst (Subst.single z y))) (.rep P), Step.repCom hOut hIn, ?_⟩
      exact (StructCong.par_assoc P _ (.rep P)).trans <|
        (StructCong.par_left (.rep P) (StructCong.par_comm P _)).trans <|
        (StructCong.symm (StructCong.par_assoc _ P (.rep P))).trans
          (StructCong.par_right _ (StructCong.symm (StructCong.rep_unfold P)))
    · refine ⟨.par (.res z (.par P' P'')) (.rep P), Step.repClose hBout hIn, ?_⟩
      exact (StructCong.par_assoc P _ (.rep P)).trans <|
        (StructCong.par_left (.rep P) (StructCong.par_comm P _)).trans <|
        (StructCong.symm (StructCong.par_assoc _ P (.rep P))).trans
          (StructCong.par_right _ (StructCong.symm (StructCong.rep_unfold P)))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P'', hIn, rfl⟩
    have hzP : z ∉ P.freeNames := hIn.notMem_freeNames_of_inp
    refine ⟨.par (.par P' (P''.subst (Subst.single z y))) (.rep P), Step.repCom hP hIn, ?_⟩
    rw [Proc.subst_par, Proc.subst_rep, Proc.subst_single_of_notMem hzP]
    exact StructCong.par_assoc _ _ _
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P'', hOut, rfl⟩
    refine ⟨.par (.par P'' (P'.subst (Subst.single z y))) (.rep P), Step.repCom hOut hP, ?_⟩
    exact (StructCong.par_assoc _ P'' (.rep P)).trans
      (StructCong.par_left (.rep P) (StructCong.par_comm _ P''))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P'', hIn, rfl⟩
    have hzP : z ∉ P.freeNames := hIn.notMem_freeNames_of_inp
    refine ⟨.par (.res z (.par P' P'')) (.rep P), Step.repClose hP hIn, ?_⟩
    exact (StructCong.res z (StructCong.par_assoc P' P'' (.rep P))).trans
      (StructCong.symm (StructCong.ext_par z (.par P' P'') (.rep P) (by simpa using hzP)))
  · rcases hRep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P'', hBout, rfl⟩
    have hzP : z ∉ P.freeNames := hBout.notMem_freeNames_of_bout
    refine ⟨.par (.res z (.par P'' P')) (.rep P), Step.repClose hBout hP, ?_⟩
    exact (StructCong.res z ((StructCong.par_assoc P' P'' (.rep P)).trans
      (StructCong.par_left (.rep P) (StructCong.par_comm P' P'')))).trans
      (StructCong.symm (StructCong.ext_par z (.par P'' P') (.rep P) (by simpa using hzP)))

/-! ### Lemma 2.1.4 (`strength`, Harmony Lemma) -/

private lemma step_cong_par {P P' Q Q' R : Proc} {α : Action}
    (hP : StructCong P P') (hQ : StructCong Q Q')
    (ihP : ∀ β P₁, Step P β P₁ → ∃ P₁', Step P' β P₁' ∧ StructCong P₁ P₁')
    (ihQ : ∀ β Q₁, Step Q β Q₁ → ∃ Q₁', Step Q' β Q₁' ∧ StructCong Q₁ Q₁')
    (hstep : Step (.par P Q) α R) :
    ∃ R', Step (.par P' Q') α R' ∧ StructCong R R' := by
  have hfnP := hP.freeNames_eq
  have hfnQ := hQ.freeNames_eq
  rcases hstep.inv_par with
    ⟨P₁, h1, hdisj, rfl⟩ | ⟨Q₁, h1, hdisj, rfl⟩ |
    ⟨x, y, z, P₁, Q₁, rfl, h1, h2, rfl⟩ | ⟨x, y, z, P₁, Q₁, rfl, h1, h2, rfl⟩ |
    ⟨x, z, P₁, Q₁, rfl, h1, h2, rfl⟩ | ⟨x, z, P₁, Q₁, rfl, h1, h2, rfl⟩
  · obtain ⟨P₁', h1', hc1⟩ := ihP α P₁ h1
    exact ⟨.par P₁' Q', Step.parL Q' h1' (hfnQ ▸ hdisj), StructCong.par hc1 hQ⟩
  · obtain ⟨Q₁', h1', hc1⟩ := ihQ α Q₁ h1
    exact ⟨.par P' Q₁', Step.parR P' h1' (hfnP ▸ hdisj), StructCong.par hP hc1⟩
  · obtain ⟨P₁', h1', hc1⟩ := ihP _ P₁ h1
    obtain ⟨Q₁', h2', hc2⟩ := ihQ _ Q₁ h2
    exact ⟨.par P₁' (Q₁'.subst (Subst.single z y)), Step.comL h1' h2',
      StructCong.par hc1 (hc2.subst _)⟩
  · obtain ⟨P₁', h1', hc1⟩ := ihP _ P₁ h1
    obtain ⟨Q₁', h2', hc2⟩ := ihQ _ Q₁ h2
    exact ⟨.par (P₁'.subst (Subst.single z y)) Q₁', Step.comR h1' h2',
      StructCong.par (hc1.subst _) hc2⟩
  · obtain ⟨P₁', h1', hc1⟩ := ihP _ P₁ h1
    obtain ⟨Q₁', h2', hc2⟩ := ihQ _ Q₁ h2
    exact ⟨.res z (.par P₁' Q₁'), Step.closeL h1' h2',
      StructCong.res z (StructCong.par hc1 hc2)⟩
  · obtain ⟨P₁', h1', hc1⟩ := ihP _ P₁ h1
    obtain ⟨Q₁', h2', hc2⟩ := ihQ _ Q₁ h2
    exact ⟨.res z (.par P₁' Q₁'), Step.closeR h1' h2',
      StructCong.res z (StructCong.par hc1 hc2)⟩

private lemma step_cong_res {x : Name} {P Q R : Proc} {α : Action}
    (h : StructCong P Q)
    (ih : ∀ β P₁, Step P β P₁ → ∃ Q₁, Step Q β Q₁ ∧ StructCong P₁ Q₁)
    (hstep : Step (.res x P) α R) :
    ∃ R', Step (.res x Q) α R' ∧ StructCong R R' := by
  have hfn := h.freeNames_eq
  rcases hstep.inv_res with
    ⟨w, P', hw, hwx, h1, rfl⟩ | ⟨a, z, rfl, hza, hzx, h1⟩
  · have h1sw := h1.swap x w
    rw [Proc.swap_swap] at h1sw
    obtain ⟨Q₁, hQ₁, hc⟩ := ih _ _ h1sw
    have hQ₁sw := hQ₁.swap x w
    rw [Action.swap_swap] at hQ₁sw
    have hresQ : Proc.res x Q = Proc.res w (Q.swap x w) :=
      Proc.res_eq_res_iff.mpr ⟨hfn ▸ hwx, rfl⟩
    refine ⟨.res w (Q₁.swap x w), ?_, StructCong.res w (by simpa using hc.swap x w)⟩
    rw [hresQ]
    exact Step.res w hQ₁sw hw
  · have h1sw := h1.swap x z
    rw [Proc.swap_swap] at h1sw
    obtain ⟨Q₁, hQ₁, hc⟩ := ih _ _ h1sw
    have hQ₁sw := hQ₁.swap x z
    rw [Action.swap_swap] at hQ₁sw
    have hresQ : Proc.res x Q = Proc.res z (Q.swap x z) :=
      Proc.res_eq_res_iff.mpr ⟨hfn ▸ hzx, rfl⟩
    refine ⟨Q₁.swap x z, ?_, by simpa using hc.swap x z⟩
    rw [hresQ]
    exact Step.openOut hQ₁sw hza

private lemma step_cong_rep {P Q R : Proc} {α : Action}
    (h : StructCong P Q)
    (ih : ∀ β P₁, Step P β P₁ → ∃ Q₁, Step Q β Q₁ ∧ StructCong P₁ Q₁)
    (hstep : Step (.rep P) α R) :
    ∃ R', Step (.rep Q) α R' ∧ StructCong R R' := by
  rcases hstep.inv_rep with
    ⟨P', h1, rfl⟩ |
    ⟨x, y, z, P', P'', rfl, hOut, hIn, rfl⟩ |
    ⟨x, z, P', P'', rfl, hBout, hIn, rfl⟩
  · obtain ⟨Q', hQ', hc⟩ := ih α P' h1
    exact ⟨.par Q' (.rep Q), Step.rep hQ', StructCong.par hc (StructCong.rep h)⟩
  · obtain ⟨Q', hQ', hc1⟩ := ih _ P' hOut
    obtain ⟨Q'', hQ'', hc2⟩ := ih _ P'' hIn
    exact ⟨.par (.par Q' (Q''.subst (Subst.single z y))) (.rep Q),
      Step.repCom hQ' hQ'',
      StructCong.par (StructCong.par hc1 (hc2.subst _)) (StructCong.rep h)⟩
  · obtain ⟨Q', hQ', hc1⟩ := ih _ P' hBout
    obtain ⟨Q'', hQ'', hc2⟩ := ih _ P'' hIn
    exact ⟨.par (.res z (.par Q' Q'')) (.rep Q),
      Step.repClose hQ' hQ'',
      StructCong.par (StructCong.res z (StructCong.par hc1 hc2)) (StructCong.rep h)⟩

private theorem structCong_step_both {P Q : Proc} (hcong : StructCong P Q) :
    (∀ α P', Step P α P' → ∃ Q', Step Q α Q' ∧ StructCong P' Q') ∧
    (∀ α Q', Step Q α Q' → ∃ P', Step P α P' ∧ StructCong P' Q') := by
  induction hcong with
  | refl P =>
      exact ⟨fun _ P' h ↦ ⟨P', h, .refl P'⟩, fun _ Q' h ↦ ⟨Q', h, .refl Q'⟩⟩
  | symm _ ih =>
      exact ⟨fun α P' h ↦ let ⟨Q', hQ, hc⟩ := ih.2 α P' h; ⟨Q', hQ, hc.symm⟩,
        fun α Q' h ↦ let ⟨P', hP, hc⟩ := ih.1 α Q' h; ⟨P', hP, hc.symm⟩⟩
  | trans _ _ ih₁ ih₂ =>
      refine ⟨fun α P' h ↦ ?_, fun α R' h ↦ ?_⟩
      · obtain ⟨Q', hQ, hc1⟩ := ih₁.1 α P' h
        obtain ⟨R', hR, hc2⟩ := ih₂.1 α Q' hQ
        exact ⟨R', hR, hc1.trans hc2⟩
      · obtain ⟨Q', hQ, hc2⟩ := ih₂.2 α R' h
        obtain ⟨P', hP, hc1⟩ := ih₁.2 α Q' hQ
        exact ⟨P', hP, hc1.trans hc2⟩
  | @inp x y P Q h _ =>
      have hfn := h.freeNames_eq
      refine ⟨fun α R hstep ↦ ?_, fun α R hstep ↦ ?_⟩
      · rcases hstep.inv_inp with ⟨z, rfl, hzx, hz, rfl⟩
        exact ⟨Q.swap y z, Step.inp_alpha_step hzx (hfn ▸ hz), h.swap y z⟩
      · rcases hstep.inv_inp with ⟨z, rfl, hzx, hz, rfl⟩
        exact ⟨P.swap y z, Step.inp_alpha_step hzx (hfn.symm ▸ hz), h.swap y z⟩
  | @out x y P Q h _ =>
      refine ⟨fun α R hstep ↦ ?_, fun α R hstep ↦ ?_⟩
      · rcases hstep.inv_out with ⟨rfl, rfl⟩
        exact ⟨Q, Step.out x y Q, h⟩
      · rcases hstep.inv_out with ⟨rfl, rfl⟩
        exact ⟨P, Step.out x y P, h⟩
  | @par P P' Q Q' hP hQ ihP ihQ =>
      refine ⟨fun _ _ hstep ↦ step_cong_par hP hQ ihP.1 ihQ.1 hstep,
        fun _ _ hstep ↦ ?_⟩
      obtain ⟨R', hR', hc⟩ := step_cong_par hP.symm hQ.symm
        (fun β P₁ h ↦ let ⟨P₁', hP₁', hc⟩ := ihP.2 β P₁ h; ⟨P₁', hP₁', hc.symm⟩)
        (fun β Q₁ h ↦ let ⟨Q₁', hQ₁', hc⟩ := ihQ.2 β Q₁ h; ⟨Q₁', hQ₁', hc.symm⟩)
        hstep
      exact ⟨R', hR', hc.symm⟩
  | @res x P Q h ih =>
      refine ⟨fun _ _ hstep ↦ step_cong_res h ih.1 hstep, fun _ _ hstep ↦ ?_⟩
      obtain ⟨R', hR', hc⟩ := step_cong_res h.symm
        (fun β P₁ h₁ ↦ let ⟨Q₁, hQ₁, hc⟩ := ih.2 β P₁ h₁; ⟨Q₁, hQ₁, hc.symm⟩) hstep
      exact ⟨R', hR', hc.symm⟩
  | @rep P Q h ih =>
      refine ⟨fun _ _ hstep ↦ step_cong_rep h ih.1 hstep, fun _ _ hstep ↦ ?_⟩
      obtain ⟨R', hR', hc⟩ := step_cong_rep h.symm
        (fun β P₁ h₁ ↦ let ⟨Q₁, hQ₁, hc⟩ := ih.2 β P₁ h₁; ⟨Q₁, hQ₁, hc.symm⟩) hstep
      exact ⟨R', hR', hc.symm⟩
  | par_assoc P Q R =>
      exact ⟨fun _ _ h ↦ step_par_assoc_fwd h,
        fun _ _ h ↦ let ⟨T', hT', hc⟩ := step_par_assoc_bwd h; ⟨T', hT', hc.symm⟩⟩
  | par_unit P =>
      refine ⟨fun α R h ↦ ?_, fun α R h ↦ ?_⟩
      · rcases h.inv_par with
          ⟨P', hP, _, rfl⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩ |
          ⟨_, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, h0, _⟩
        · exact ⟨P', hP, StructCong.par_unit P'⟩
        · exact False.elim h0.inv_zero
        · exact False.elim h0.inv_zero
        · exact False.elim h0.inv_zero
        · exact False.elim h0.inv_zero
        · exact False.elim h0.inv_zero
      · exact ⟨.par R .zero, Step.parL .zero h (by simp), StructCong.par_unit R⟩
  | par_comm P Q =>
      exact ⟨fun _ _ h ↦ step_par_comm h,
        fun _ _ h ↦ let ⟨R', hR', hc⟩ := step_par_comm h; ⟨R', hR', hc.symm⟩⟩
  | ext_zero x =>
      refine ⟨fun α R h ↦ ?_, fun α R h ↦ False.elim h.inv_zero⟩
      rcases h.inv_res with ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, h0⟩
      · rw [Proc.swap_zero] at h0; exact False.elim h0.inv_zero
      · rw [Proc.swap_zero] at h0; exact False.elim h0.inv_zero
  | ext_par x P Q hx =>
      exact ⟨fun _ _ h ↦ step_ext_par_fwd hx h,
        fun _ _ h ↦ let ⟨R', hR', hc⟩ := step_ext_par_bwd hx h; ⟨R', hR', hc.symm⟩⟩
  | ext_res x y P =>
      exact ⟨fun _ _ h ↦ step_ext_res h,
        fun _ _ h ↦ let ⟨R', hR', hc⟩ := step_ext_res h; ⟨R', hR', hc.symm⟩⟩
  | rep_unfold P =>
      exact ⟨fun _ _ h ↦ step_rep_unfold_fwd h,
        fun _ _ h ↦ let ⟨R', hR', hc⟩ := step_rep_unfold_bwd h; ⟨R', hR', hc.symm⟩⟩

/-- Left-to-right Harmony Lemma: if `P ≡ Q` and `P --[α]--> P'`, then there exists `Q'` such
that `Q --[α]--> Q'` and `P' ≡ Q'`. -/
theorem structCong_step_left {P Q P' : Proc} {α : Action}
    (hcong : StructCong P Q) (hstep : Step P α P') :
    ∃ Q', Step Q α Q' ∧ StructCong P' Q' :=
  (structCong_step_both hcong).1 α P' hstep

/-- Right-to-left Harmony Lemma: if `P ≡ Q` and `Q --[α]--> Q'`, then there exists `P'` such
that `P --[α]--> P'` and `P' ≡ Q'`. -/
theorem structCong_step_right {P Q Q' : Proc} {α : Action}
    (hcong : StructCong P Q) (hstep : Step Q α Q') :
    ∃ P', Step P α P' ∧ StructCong P' Q' :=
  (structCong_step_both hcong).2 α Q' hstep

end Papers.arxiv_2607_12652.PiCalculus
