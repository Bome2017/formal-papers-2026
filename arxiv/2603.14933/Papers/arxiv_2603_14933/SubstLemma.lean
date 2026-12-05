module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.TermTransformerSubst

/-!
# The Substitution Lemma for Term Transformers (Proposition 5)

This module formalizes Proposition 5 (`p:subst-lemma`, `main.tex:1259-1262`) of Sebastian
Enqvist-Pyk, *From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`):

- `termTransformer_substInd_general`: general commutation of individual-variable substitution
  `[t/β]` with `termTransformer` on regular proofs whose eigenvariables avoid `t` and `u`.
- `termTransformer_substInd`: **Proposition 5** (`p:subst-lemma`), specializing to arguments `u`
  not containing `β` free (in particular closed arguments): `(F^p_i u)[t/β] = F^{p[t/β]}_i u`.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Proposition 5: The Substitution Lemma (`p:subst-lemma`, `main.tex:1259-1262`) -/

private theorem castTy_lam_inhabitant (c : L.Constants) {Ω : List Ty} {U₁ U₂ V₁ V₂ : Ty}
    (hU : U₁ = U₂) (hV : V₁ = V₂) (hArr : Ty.arrow U₁ V₁ = Ty.arrow U₂ V₂) :
    (Term.lam (Γ := Ω) (U := U₁) (Term.inhabitant c V₁)).castTy hArr =
      Term.lam (Γ := Ω) (U := U₂) (Term.inhabitant c V₂) := by
  cases hU; cases hV; rfl

/-- Generalized **Proposition 5** (`p:subst-lemma`, `main.tex:1259-1262`): individual-variable
substitution commutes with `termTransformer` for any regular proof `p` whose eigenvariables do not
occur free in `t` or `u`. -/
theorem termTransformer_substInd_general (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) (hreg : p.IsRegular) (t : Term L [] .iota) (β : ℕ)
    (ht : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars)
    {Ω : List Ty} (u : ∀ j : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[j]))
    (hu : ∀ α ∈ p.eigenVars, ∀ j : Fin Γ.length, α ∉ (u j).freeIndVars)
    (i : Fin Γ.length) :
    (termTransformer c p u i).substInd t.liftClosed β =
      (termTransformer c (p.substProof t β ht) (substIndArgs t β u)
        ⟨i.val, by simp⟩).castTy (by
          change evidenceTy (Γ.map (fun C ↦ C.substInd t β))[i.val] = evidenceTy Γ[i.val]
          rw [List.getElem_map]; exact evidenceTy_substInd Γ[i] t β) := by
  induction p generalizing Ω with
  | lem A =>
    rw [OneSidedProof.substProof_lem, termTransformer_lem]
    have hlemR := termTransformer_lem c (A.substInd t β) (substIndArgs t β u) ⟨i.val, by simp⟩
    change _ = (termTransformer c (.lem (A.substInd t β)) (substIndArgs t β u)
      ⟨i.val, by simp⟩).castTy _
    rw [hlemR]
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by
      simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    split_ifs with h0
    · have hi0 : i = ⟨0, by simp⟩ := Fin.ext h0
      subst hi0
      have hlam := Term.castTy_lam_const hNA2 hA2 hNA1
        (((u ⟨1, by simp⟩).substInd t.liftClosed β).castTy hA2.symm)
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      change (Term.lam ((u ⟨1, by simp⟩).weaken.substInd
        (t.liftClosed (Δ := Ω)).weaken β)).castTy _ = _
      rw [Term.substInd_weaken]
      have h1 : (u ⟨1, by simp⟩).substInd t.liftClosed β =
          (((u ⟨1, by simp⟩).substInd t.liftClosed β).castTy hA2.symm).castTy hA2 :=
        ((Term.castTy_castTy hA2.symm hA2 _).trans (Term.castTy_rfl _)).symm
      refine (congrArg (Term.castTy _) ((congrArg (fun x ↦ Term.lam x.weaken) h1).trans
        hlam.symm)).trans ?_
      simp only [substIndArgs_apply, Term.castTy_weaken]
      exact castTy_castTy_eq _ _ _ _ _
    · have h1 : i.val = 1 := by
        have := i.isLt
        simp only [List.length_cons, List.length_nil] at this
        omega
      have hi1 : i = ⟨1, by simp⟩ := Fin.ext h1
      subst hi1
      have happ := Term.castTy_app hA2 hA1 hNA2
        (((u ⟨0, by simp⟩).substInd t.liftClosed β).castTy hNA2.symm)
        (((u ⟨1, by simp⟩).substInd t.liftClosed β).castTy hA2.symm)
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      change (((u ⟨0, by simp⟩).substInd t.liftClosed β).app
        ((u ⟨1, by simp⟩).substInd t.liftClosed β)).castTy _ = _
      have h0' : (u ⟨0, by simp⟩).substInd t.liftClosed β =
          (((u ⟨0, by simp⟩).substInd t.liftClosed β).castTy hNA2.symm).castTy hNA2 :=
        ((Term.castTy_castTy hNA2.symm hNA2 _).trans (Term.castTy_rfl _)).symm
      have h1' : (u ⟨1, by simp⟩).substInd t.liftClosed β =
          (((u ⟨1, by simp⟩).substInd t.liftClosed β).castTy hA2.symm).castTy hA2 :=
        ((Term.castTy_castTy hA2.symm hA2 _).trans (Term.castTy_rfl _)).symm
      refine (congrArg (Term.castTy _) ((congrArg₂ Term.app h0' h1').trans happ)).trans ?_
      simp only [substIndArgs_apply]
      exact (Term.castTy_castTy _ _ _).trans (Term.castTy_castTy _ _ _).symm |>.trans
        (congrArg (Term.castTy _) (congrArg (Term.castTy _)
          (congrArg₂ Term.app (Term.castTy_castTy _ _ _).symm (Term.castTy_castTy _ _ _).symm)))
  | @weak Γ A p0 ih =>
    rcases hreg with ⟨hr0, _⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β] := by simp
    simp only [OneSidedProof.substProof_weak, termTransformer_cast, Term.castTy_castTy,
      termTransformer_weak]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      rw [ih hr0 ht (prefixArgs u) hu0 ⟨i.val, h1⟩]
      simp only [Term.castTy_castTy]
      congr 1
      have harg : prefixArgs (castArgs hseq (substIndArgs t β u)) =
          substIndArgs t β (prefixArgs u) := by
        funext j; exact prefixArgs_cast_substInd t β u hseq j
      rw [harg]
    · omega
    · omega
    · simp only [Term.substInd_inhabitant, Term.castTy_inhabitant]
  | @cut Γ Δ A p1 p2 ih1 ih2 =>
    rcases hreg with ⟨hr1, hr2, _, hd1, hd2⟩
    have hdisj1 := p1.disjoint_eigenVars_freeVars hr1
    have ht1 : ∀ α ∈ p1.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ ht α (Finset.mem_union_left _ hα)
    have ht2 : ∀ α ∈ p2.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ ht α (Finset.mem_union_right _ hα)
    have hu1 : ∀ α ∈ p1.eigenVars, ∀ j, α ∉ (leftArgs u j).freeIndVars :=
      fun α hα j ↦ by
        simpa using hu α (Finset.mem_union_left _ hα) ⟨j.val, by simp; omega⟩
    have hu2 : ∀ α ∈ p2.eigenVars, ∀ j, α ∉ (rightArgs u j).freeIndVars :=
      fun α hα j ↦ by
        simpa using hu α (Finset.mem_union_right _ hα) ⟨Γ.length + j.val, by simp⟩
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hseq : (Γ ++ Δ).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β) := by simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p1' := (p1.substProof t β ht1).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]) (by simp)
    let p2' := (p2.substProof t β ht2).cast
      (Δ := Δ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).not]) (by simp)
    let hL : Term L _ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (leftArgs u j).weaken) (.bvar .vz))
        (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
    let hR : Term L _ (counterEvidenceTy (A.substInd t β).not) :=
      .lam ((termTransformer c p1' (snocArgs (fun j ↦ (leftArgs u' j).weaken) (.bvar .vz))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
        (V := evidenceTy (A.substInd t β)) (by simp))
    have hh_eq : hL.substInd t.liftClosed β = hR.castTy hNA2 :=
      lamLast_substInd_of_ih p1 t β ht1 (leftArgs u) (leftArgs u')
        (fun j ↦ leftArgs_cast_substInd t β u hseq j) hu1
        (fun w hw j ↦ ih1 hr1 ht1 w hw j) (by simp) hNA2
    have hhL_fv : ∀ α ∈ p2.eigenVars, α ∉ hL.freeIndVars := fun α hα ↦
      lamLast_not_mem_freeIndVars p1 (leftArgs u)
        (fun hp ↦ Finset.disjoint_left.mp hd2 hα (Finset.mem_union_left _ hp))
        (fun j hj ↦ hu α (Finset.mem_union_right _ hα) ⟨j.val, by simp; omega⟩
          (by simpa using hj))
    let p2L : Term L _ (evidenceTy A.not) :=
      (termTransformer c p2 (snocArgs (rightArgs u) hL) (lastIdx Δ A.not)).castTy
        (V := evidenceTy A.not) (by simp)
    let p2R : Term L _ (evidenceTy (A.substInd t β).not) :=
      (termTransformer c p2' (snocArgs (rightArgs u') hR)
        (lastIdx (Δ.map (fun C ↦ C.substInd t β)) (A.substInd t β).not)).castTy
        (V := evidenceTy (A.substInd t β).not) (by simp)
    have hseq2 : (Δ ++ [A.not]).map (fun C ↦ C.substInd t β) =
        Δ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).not] := by simp
    have hp2_eq : ∀ (j : Fin (Δ ++ [A.not]).length),
        (termTransformer c p2 (snocArgs (rightArgs u) hL) j).substInd t.liftClosed β =
          (termTransformer c p2' (snocArgs (rightArgs u') hR)
            ⟨j.val, by simp; have := j.isLt; simp at this; omega⟩).castTy
            (evidenceTy_getElem_substInd t β hseq2 j _ rfl) := by
      intro j
      rw [ih2 hr2 ht2 (snocArgs (rightArgs u) hL)
        (fun α hα ↦ not_mem_biUnion_snocArgs (hu2 α hα) (hhL_fv α hα)) j]
      rw [termTransformer_cast c hseq2 (p2.substProof t β ht2)]
      have harg : castArgs hseq2 (substIndArgs t β (snocArgs (rightArgs u) hL)) =
          snocArgs (rightArgs u') hR := by
        funext k
        by_cases hlt : k.val < (Δ.map (fun C ↦ C.substInd t β)).length
        · have hlt' : k.val < Δ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_lt _ _ _ hlt,
            snocArgs_of_lt _ _ _ hlt']
          have h := (rightArgs_cast_substInd t β u hseq ⟨k.val, hlt⟩).symm
          simp only [substIndArgs_apply] at h
          refine (congrArg (Term.castTy _) (castTy_substInd_eq _ _ _ _ _)).trans ?_
          rw [Term.castTy_castTy]
          exact (Term.castTy_castTy _ _ _).symm.trans (congrArg (Term.castTy _) h)
        · have hnlt' : ¬ k.val < Δ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_ge _ _ _ hlt,
            snocArgs_of_ge _ _ _ hnlt']
          refine (congrArg (Term.castTy _) (castTy_substInd_eq _ _ _ _ _)).trans ?_
          rw [Term.castTy_castTy]
          exact (congrArg (Term.castTy _) hh_eq).trans (Term.castTy_castTy _ _ _)
      rw [← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq2 _ _ _ _ rfl _ _
    have hp2L_eq : p2L.substInd t.liftClosed β = p2R.castTy hNA1 := by
      simp only [p2L, p2R, Term.castTy_substInd]
      rw [hp2_eq (lastIdx Δ A.not)]
      simp only [Term.castTy_castTy]
      exact castTy_eq_of_val_eq
        (termTransformer c p2' (snocArgs (rightArgs u') hR)) (List.length_map _).symm _ _
    have hp2L_fv : ∀ α ∈ p1.eigenVars, α ∉ (p2L.app hL).freeIndVars := by
      intro α hα hmem
      have hh1 : α ∉ hL.freeIndVars :=
        lamLast_not_mem_freeIndVars p1 (leftArgs u) (Finset.disjoint_left.mp hdisj1 hα) (hu1 α hα)
      rcases Finset.mem_union.mp hmem with h2 | h1
      · have h2' : α ∈ (termTransformer c p2 (snocArgs (rightArgs u) hL)
            (lastIdx Δ A.not)).freeIndVars :=
          Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) h2
        rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p2 _ _ h2') with hp | hu'
        · exact Finset.disjoint_left.mp hd1 hα (Finset.mem_union_left _ hp)
        · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
          · rw [Finset.mem_biUnion] at ha
            rcases ha with ⟨j, _, hj⟩
            exact hu α (Finset.mem_union_left _ hα) ⟨Γ.length + j.val, by simp⟩
              (by simpa using hj)
          · exact hh1 hb
      · exact hh1 h1
    rw [OneSidedProof.substProof_cut, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_cut]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with hi1 hi2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      rw [ih1 hr1 ht1 (snocArgs (leftArgs u) (p2L.app hL))
        (fun α hα ↦ not_mem_biUnion_snocArgs (hu1 α hα) (hp2L_fv α hα)) ⟨i.val, by simp; omega⟩]
      have hseq1 : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β] := by simp
      rw [termTransformer_cast c hseq1 (p1.substProof t β ht1)]
      have harg : castArgs hseq1 (substIndArgs t β (snocArgs (leftArgs u) (p2L.app hL))) =
          snocArgs (leftArgs u') (p2R.app hR) := by
        funext k
        rw [← castArgs_substInd_snoc t β (leftArgs u) (p2L.app hL) hseq1 k]
        congr 1
        · funext m; exact (leftArgs_cast_substInd t β u hseq m).symm
        · change ((p2L.substInd t.liftClosed β).app (hL.substInd t.liftClosed β)).castTy _ = _
          rw [hp2L_eq, hh_eq]
          exact (congrArg (Term.castTy _) (Term.castTy_app hNA2 hA2 hNA1 p2R hR)).trans
            (Term.castTy_castTy _ _ _)
      rw [← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq1 _ _ _ _ rfl _ _
    · omega
    · omega
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have hj : i.val - Γ.length < Δ.length := by have := i.isLt; simp at this; omega
      rw [hp2_eq ⟨i.val - Γ.length, by simp; omega⟩]
      simp only [Term.castTy_castTy]
      exact castTy_eq_of_val_eq
        (termTransformer c p2' (snocArgs (rightArgs u') hR)) (by dsimp; rw [hlen]) _ _
  | @contr Γ A p0 ih =>
    rcases hreg with ⟨hr0, _⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hv : ∀ α ∈ p0.eigenVars, α ∉ (lastArg u).freeIndVars :=
      fun α hα ↦ by simpa using hu α hα (lastIdx Γ A)
    have hA1 := evidenceTy_substInd A t β
    have hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β] := by simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p0' := (p0.substProof t β ht).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β, A.substInd t β]) (by simp)
    have harg : castArgs (by simp)
        (substIndArgs t β (snoc2Args (prefixArgs u) (lastArg u) (lastArg u))) =
        snoc2Args (prefixArgs u') (lastArg u') (lastArg u') := by
      funext k
      rw [← castArgs_substInd_snoc2 t β (prefixArgs u) (lastArg u) (lastArg u) (by simp) k]
      congr 1
      · funext m; exact (prefixArgs_cast_substInd t β u hseq m).symm
      · exact (lastArg_cast_substInd t β u hseq).symm
      · exact (lastArg_cast_substInd t β u hseq).symm
    have hseq0 : (Γ ++ [A, A]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β, A.substInd t β] := by simp
    have hstep : ∀ (j : Fin (Γ ++ [A, A]).length),
        (termTransformer c p0 (snoc2Args (prefixArgs u) (lastArg u) (lastArg u)) j).substInd
          t.liftClosed β =
        (termTransformer c p0' (snoc2Args (prefixArgs u') (lastArg u') (lastArg u'))
          ⟨j.val, by simp; have := j.isLt; simp at this; omega⟩).castTy
          (evidenceTy_getElem_substInd t β hseq0 j _ rfl) := by
      intro j
      rw [ih hr0 ht _ (fun α hα ↦ not_mem_biUnion_snoc2Args (hu0 α hα) (hv α hα) (hv α hα)) j]
      rw [termTransformer_cast c hseq0 (p0.substProof t β ht), ← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq0 _ _ _ _ rfl _ _
    rw [OneSidedProof.substProof_contr, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_contr]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      rw [hstep ⟨i.val, by simp; omega⟩]; simp only [Term.castTy_castTy]; rfl
    · omega
    · omega
    · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx Γ A := Fin.ext heq
      subst hi
      simp only [Term.castTy_substInd, Term.substInd, Term.castTy_castTy, winForm_substInd,
        Term.castTy_ite]
      have ha1 := hstep ⟨Γ.length, by simp⟩
      have ha2 := hstep ⟨Γ.length + 1, by simp⟩
      congr 1
      · congr 1
        · rw [ha1, Term.castTy_castTy]
          exact castTy_eq_of_val_eq
            (termTransformer c p0' (snoc2Args (prefixArgs u') (lastArg u') (lastArg u')))
            hlen.symm _ _
        · exact (lastArg_cast_substInd t β u hseq).symm
      · rw [ha1, Term.castTy_castTy]
        exact castTy_eq_of_val_eq
          (termTransformer c p0' (snoc2Args (prefixArgs u') (lastArg u') (lastArg u')))
          hlen.symm _ _
      · rw [ha2, Term.castTy_castTy]
        exact castTy_eq_of_val_eq
          (termTransformer c p0' (snoc2Args (prefixArgs u') (lastArg u') (lastArg u')))
          (by dsimp; rw [hlen]) _ _
  | @ex Γ A s p0 ih =>
    rcases hreg with ⟨hr0, hdisj_ex⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hv : ∀ α ∈ p0.eigenVars, α ∉ (lastArg u).freeIndVars :=
      fun α hα ↦ by simpa using hu α hα (lastIdx Γ A.ex)
    have hsub : (A.subst0 s).substInd t β = (A.substInd t.weaken β).subst0 (s.substInd t β) :=
      Formula.substInd_subst0 A s t β
    have hA1 := evidenceTy_substInd A t.weaken β
    have hA2 := counterEvidenceTy_substInd A t.weaken β
    have hNA1 : evidenceTy (A.substInd t.weaken β).not = evidenceTy A.not := by
      simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t.weaken β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hEx1 : evidenceTy (A.substInd t.weaken β).ex = evidenceTy A.ex := by
      simp [evidenceTy, hA1, hA2]
    have hEx2 : counterEvidenceTy (A.substInd t.weaken β).ex = counterEvidenceTy A.ex := by
      simp [counterEvidenceTy, hA1, hA2]
    have hseq : (Γ ++ [A.ex]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).ex] := by
      simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p0' := (p0.substProof t β ht).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).subst0 (s.substInd t β)])
      (by simp [hsub])
    let hL : Term L _ (counterEvidenceTy A.not) :=
      .lam (((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A s).symm))
        (lastIdx Γ (A.subst0 s))).castTy (V := evidenceTy (A.subst0 s))
        (by simp)).castTy (evidenceTy_subst0 A s))
    let hR : Term L _ (counterEvidenceTy (A.substInd t.weaken β).not) :=
      .lam (((termTransformer c p0'
        (snocArgs (fun j ↦ (prefixArgs u' j).weaken)
          ((Term.bvar .vz).castTy
            (counterEvidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)).symm))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β))
          ((A.substInd t.weaken β).subst0 (s.substInd t β)))).castTy
          (V := evidenceTy ((A.substInd t.weaken β).subst0 (s.substInd t β)))
          (by simp)).castTy
          (evidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)))
    have hh_eq : hL.substInd t.liftClosed β = hR.castTy hNA2 := by
      have hbody := ih hr0 ht
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A s).symm))
        (fun α hα ↦ not_mem_biUnion_snocArgs
          (fun j ↦ by rw [Term.freeIndVars_weaken]; exact hu0 α hα j)
          (by simp [Term.castTy_freeIndVars, Term.freeIndVars]))
        (lastIdx Γ (A.subst0 s))
      have harg : castArgs (by simp [hsub])
          (substIndArgs t β (snocArgs (fun j ↦ (prefixArgs u j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A s).symm))) =
          snocArgs (fun j ↦ (prefixArgs u' j).weaken)
            (((Term.bvar .vz : Term L (counterEvidenceTy A :: Ω) (counterEvidenceTy A)).castTy
              hA2.symm).castTy
              (counterEvidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)).symm) := by
        funext j
        by_cases hlt : j.val < (Γ.map (fun C ↦ C.substInd t β)).length
        · have hlt' : j.val < Γ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_lt _ _ _ hlt,
            snocArgs_of_lt _ _ _ hlt']
          simp only [u', prefixArgs_apply, castArgs_apply, substIndArgs_apply,
            Term.castTy_weaken, Term.castTy_substInd, Term.castTy_castTy,
            ← Term.weaken_liftClosed t, Term.substInd_weaken]
        · have hnlt' : ¬ j.val < Γ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_ge _ _ _ hlt,
            snocArgs_of_ge _ _ _ hnlt']
          simp only [Term.castTy_substInd, Term.substInd, Term.castTy_castTy]
      have hstep : hL.substInd t.liftClosed β =
          Term.lam (U := counterEvidenceTy A)
            ((((termTransformer c p0'
              (snocArgs (fun j ↦ (prefixArgs u' j).weaken)
                (((Term.bvar .vz : Term L (counterEvidenceTy A :: Ω) (counterEvidenceTy A)).castTy
                  hA2.symm).castTy
                  (counterEvidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)).symm))
              (lastIdx (Γ.map (fun C ↦ C.substInd t β))
                ((A.substInd t.weaken β).subst0 (s.substInd t β)))).castTy
              (V := evidenceTy ((A.substInd t.weaken β).subst0 (s.substInd t β)))
              (by simp)).castTy
              (evidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β))).castTy hA1) := by
        refine congrArg Term.lam ?_
        rw [Term.weaken_liftClosed t, Term.castTy_substInd, Term.castTy_substInd, hbody]
        have hseq0 : (Γ ++ [A.subst0 s]).map (fun C ↦ C.substInd t β) =
            Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).subst0 (s.substInd t β)] :=
          by simp [hsub]
        rw [termTransformer_cast c hseq0 (p0.substProof t β ht), ← harg]
        simp only [Term.castTy_castTy]
        exact termTransformer_castArgs_cancel hseq0 _ _ _ _ (by simp) _ _
      rw [hstep]
      exact cast_lam_subst hA2 hA1 hNA2 (fun x ↦
        ((termTransformer c p0'
          (snocArgs (fun j ↦ (prefixArgs u' j).weaken)
            (x.castTy (counterEvidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)).symm))
          (lastIdx (Γ.map (fun C ↦ C.substInd t β))
            ((A.substInd t.weaken β).subst0 (s.substInd t β)))).castTy
          (V := evidenceTy ((A.substInd t.weaken β).subst0 (s.substInd t β))) (by simp)).castTy
          (evidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)))
    let wpL : Term L _ (evidenceTy A.ex) := .pair s.liftClosed hL
    let wpR : Term L _ (evidenceTy (A.substInd t.weaken β).ex) :=
      .pair (s.substInd t β).liftClosed hR
    have hwp_eq : wpL.substInd t.liftClosed β = wpR.castTy hEx1 := by
      change Term.pair (s.liftClosed.substInd t.liftClosed β) (hL.substInd t.liftClosed β) = _
      rw [Term.liftClosed_substInd, hh_eq]
      exact (Term.castTy_pair rfl hNA2 hEx1 (s.substInd t β).liftClosed hR).symm
    have harg_fv : ∀ α ∈ p0.eigenVars,
        α ∉ ((((lastArg u).app wpL).app hL).castTy
          (counterEvidenceTy_subst0 A s).symm).freeIndVars := by
      intro α hα hmem
      have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
      have hhL_fv : α ∉ hL.freeIndVars := by
        intro hhmem
        have hhmem' : α ∈ (termTransformer c p0
            (snocArgs (fun j ↦ (prefixArgs u j).weaken)
              ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A s).symm))
            (lastIdx Γ (A.subst0 s))).freeIndVars :=
          Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _))
            (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hhmem)
        rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p0 _ _ hhmem') with
          hp | hu'
        · exact Finset.disjoint_left.mp hdisj0 hα hp
        · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
          · rw [Finset.mem_biUnion] at ha
            rcases ha with ⟨j, _, hj⟩
            rw [Term.freeIndVars_weaken] at hj
            exact hu0 α hα j hj
          · exact Finset.notMem_empty α (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hb)
      have hmem' := Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hmem
      rcases Finset.mem_union.mp hmem' with h1 | hh'
      · rcases Finset.mem_union.mp h1 with hv' | hwp'
        · exact hv α hα hv'
        · rcases Finset.mem_union.mp hwp' with hs' | hh''
          · exact Finset.disjoint_left.mp hdisj_ex hα (Finset.mem_union_right _
              (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_liftClosed s)) hs'))
          · exact hhL_fv hh''
      · exact hhL_fv hh'
    rw [OneSidedProof.substProof_ex, termTransformer_cast]
    simp only [termTransformer_ex]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · refine (Term.castTy_substInd _ _ _ _).trans ?_
      have hseq0 : (Γ ++ [A.subst0 s]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).subst0 (s.substInd t β)] := by
        simp [hsub]
      have hih := ih hr0 ht
        (snocArgs (prefixArgs u) ((((lastArg u).app wpL).app hL).castTy
          (counterEvidenceTy_subst0 A s).symm))
        (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (harg_fv α hα))
        ⟨i.val, by simp; omega⟩
      have harg : castArgs hseq0
          (substIndArgs t β (snocArgs (prefixArgs u)
            ((((lastArg u).app wpL).app hL).castTy (counterEvidenceTy_subst0 A s).symm))) =
          snocArgs (prefixArgs u')
            ((((lastArg u').app wpR).app hR).castTy
              (counterEvidenceTy_subst0 (A.substInd t.weaken β) (s.substInd t β)).symm) := by
        funext j
        by_cases hlt : j.val < (Γ.map (fun C ↦ C.substInd t β)).length
        · have hlt' : j.val < Γ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_lt _ _ _ hlt,
            snocArgs_of_lt _ _ _ hlt']
          simp only [u', prefixArgs_apply, castArgs_apply, substIndArgs_apply,
            Term.castTy_substInd, Term.castTy_castTy]
        · have hnlt' : ¬ j.val < Γ.length := by simpa using hlt
          rw [castArgs_apply, substIndArgs_apply, snocArgs_of_ge _ _ _ hlt,
            snocArgs_of_ge _ _ _ hnlt']
          have hlast := lastArg_cast_substInd t β u hseq
          have hlast' : (lastArg u).substInd t.liftClosed β = (lastArg u').castTy hEx2 := by
            have h := (congrArg (Term.castTy hEx2) hlast).trans (Term.castTy_castTy _ _ _)
            exact h.symm
          refine (congrArg (Term.castTy _) (castTy_substInd_eq _ _ _ _ _)).trans ?_
          rw [Term.castTy_castTy]
          refine (castTy_substInd_eq _ _ _ _ _).trans ?_
          have h1 : ((lastArg u).app wpL).substInd t.liftClosed β =
              ((lastArg u').app wpR).castTy hNA1 := by
            change ((lastArg u).substInd t.liftClosed β).app (wpL.substInd t.liftClosed β) = _
            rw [hlast', hwp_eq]
            exact Term.castTy_app hEx1 hNA1 hEx2 (lastArg u') wpR
          have h2 : (((lastArg u).app wpL).app hL).substInd t.liftClosed β =
              (((lastArg u').app wpR).app hR).castTy hA2 := by
            change (((lastArg u).app wpL).substInd t.liftClosed β).app
              (hL.substInd t.liftClosed β) = _
            rw [h1, hh_eq]
            exact Term.castTy_app hNA2 hA2 hNA1 ((lastArg u').app wpR) hR
          exact (congrArg (Term.castTy _) h2).trans (castTy_castTy_eq _ _ _ _ _)
      refine (congrArg (Term.castTy _) hih).trans ?_
      rw [termTransformer_cast c hseq0 (p0.substProof t β ht), ← harg, castArgs_symm_self hseq0]
      exact (Term.castTy_castTy _ _ _).trans
        ((congrArg (Term.castTy _)
          ((congrArg (Term.castTy _) (Term.castTy_castTy _ _ _)).trans
            (Term.castTy_castTy _ _ _))).trans (Term.castTy_castTy _ _ _)).symm
    · omega
    · omega
    · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx Γ A.ex := Fin.ext heq
      subst hi
      change (wpL.castTy (V := evidenceTy (Γ ++ [A.ex])[lastIdx Γ A.ex]) (by simp)).substInd
        t.liftClosed β = _
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      refine (congrArg (Term.castTy _) hwp_eq).trans ?_
      exact (Term.castTy_castTy _ _ _).trans
        ((congrArg (Term.castTy _) (Term.castTy_castTy _ _ _)).trans
          (Term.castTy_castTy _ _ _)).symm
  | @notEx Γ A α hΓ hA p0 ih =>
    rcases hreg with ⟨hr0, hαp0, hdA⟩
    have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
    by_cases hαβ : α = β
    · subst hαβ
      have hseq_eq : Γ ++ [A.ex.not] = (Γ ++ [A.ex.not]).map (fun C ↦ C.substInd t α) := by
        rw [List.map_append, List.map_singleton,
          List.map_congr_left (fun B hB ↦ Formula.substInd_not_mem B t α (hΓ B hB)),
          List.map_id', Formula.substInd_not_mem A.ex.not t α hA]
      rw [OneSidedProof.substProof_notEx_eq A α hΓ hA p0 t ht hseq_eq]
      have huα : ∀ j, α ∉ (u j).freeIndVars :=
        fun j ↦ hu α (Finset.mem_insert_self α p0.eigenVars) j
      have hnot_free :
          α ∉ (termTransformer c (OneSidedProof.notEx A α hΓ hA p0) u i).freeIndVars := by
        intro hmem
        rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c _ u i hmem) with hp | hu'
        · simp only [OneSidedProof.freeVars_notEx, Finset.mem_union, Finset.mem_erase] at hp
          rcases hp with ⟨hne, _⟩ | hA'
          · exact hne rfl
          · exact hA hA'
        · rw [Finset.mem_biUnion] at hu'
          rcases hu' with ⟨j, _, hj⟩
          exact huα j hj
      rw [Term.substInd_not_mem _ t.liftClosed α hnot_free, termTransformer_cast]
      have hu_eq : castArgs hseq_eq.symm (substIndArgs t α u) = u := by
        funext j
        simp only [castArgs_apply, substIndArgs_apply, Term.castTy_castTy]
        rw [Term.substInd_not_mem (u j) t.liftClosed α (huα j)]
        rfl
      rw [hu_eq, Term.castTy_castTy]; rfl
    · have hαt : α ∉ t.freeIndVars := ht α (Finset.mem_insert_self α p0.eigenVars)
      have ht0 : ∀ γ ∈ p0.eigenVars, γ ∉ t.freeIndVars :=
        fun γ hγ ↦ ht γ (Finset.mem_insert_of_mem hγ)
      have hu0 : ∀ γ ∈ p0.eigenVars, ∀ j, γ ∉ (prefixArgs u j).freeIndVars :=
        fun γ hγ j ↦ by
          simpa using hu γ (Finset.mem_insert_of_mem hγ) ⟨j.val, by simp; omega⟩
      have hv : ∀ γ ∈ p0.eigenVars, γ ∉ (lastArg u).freeIndVars :=
        fun γ hγ ↦ by
          simpa using hu γ (Finset.mem_insert_of_mem hγ) (lastIdx Γ A.ex.not)
      have hsub : ((A.subst0 (.fvar α)).not).substInd t β =
          ((A.substInd t.weaken β).subst0 (.fvar α)).not := by
        simp [Formula.substInd_subst0_fvar_ne A t α β hαβ]
      have hΓ' : ∀ B ∈ Γ.map (fun C ↦ C.substInd t β), α ∉ B.freeIndVars := by
        intro B hB hαB
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
        rcases Finset.mem_union.mp (Formula.freeIndVars_substInd_subset C t β hαB) with h1 | h2
        · exact hΓ C hC (Finset.mem_erase.mp h1).2
        · exact hαt h2
      have hA' : α ∉ (A.substInd t.weaken β).ex.freeIndVars := by
        intro hαA
        rcases Finset.mem_union.mp
            (Formula.freeIndVars_substInd_subset A t.weaken β hαA) with h1 | h2
        · exact hA (Finset.mem_erase.mp h1).2
        · exact hαt (by simpa using h2)
      have hA1 := evidenceTy_substInd A t.weaken β
      have hA2 := counterEvidenceTy_substInd A t.weaken β
      have hNA1 : evidenceTy (A.substInd t.weaken β).not = evidenceTy A.not := by
        simp [evidenceTy, hA1, hA2]
      have hNA2 : counterEvidenceTy (A.substInd t.weaken β).not = counterEvidenceTy A.not := by
        simp [counterEvidenceTy, hA1, hA2]
      have hEx1 : evidenceTy (A.substInd t.weaken β).ex = evidenceTy A.ex := by
        simp [evidenceTy, hA1, hA2]
      have hEx2 : counterEvidenceTy (A.substInd t.weaken β).ex = counterEvidenceTy A.ex := by
        simp [counterEvidenceTy, hA1, hA2]
      have hNEx1 : evidenceTy (A.substInd t.weaken β).ex.not = evidenceTy A.ex.not := by
        simp only [evidenceTy, counterEvidenceTy, hA1, hA2]
      have hNEx2 :
          counterEvidenceTy (A.substInd t.weaken β).ex.not = counterEvidenceTy A.ex.not := by
        simp only [evidenceTy, counterEvidenceTy, hA1, hA2]
      have hCE_L : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
        simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hE_L : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
        simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hCE_R : counterEvidenceTy (A.substInd t.weaken β).not =
          counterEvidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not := by
        simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hE_R : evidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not =
          evidenceTy (A.substInd t.weaken β).not := by
        simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hseq : (Γ ++ [A.ex.not]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).ex.not] := by
        simp
      rw [OneSidedProof.substProof_notEx_ne A α hΓ hA p0 t β hαβ ht hΓ' hA'
        (by simp [hsub]) hseq.symm]
      let p0' := (p0.substProof t β ht0).cast
        (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [((A.substInd t.weaken β).subst0 (.fvar α)).not])
        (by simp [hsub])
      let yL : Term L (evidenceTy A.ex :: Ω) (evidenceTy A.ex) := .bvar .vz
      let bodyL : Term L (evidenceTy A.ex :: Ω) (evidenceTy A.not) :=
        ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (yL.snd.castTy hCE_L))
          (lastIdx Γ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE_L
      let hL : Term L Ω (counterEvidenceTy A.ex) := .lam (bodyL.substInd yL.fst α)
      let u' := castArgs hseq (substIndArgs t β u)
      let yR : Term L (evidenceTy (A.substInd t.weaken β).ex :: Ω)
          (evidenceTy (A.substInd t.weaken β).ex) := .bvar .vz
      let bodyR : Term L (evidenceTy (A.substInd t.weaken β).ex :: Ω)
          (evidenceTy (A.substInd t.weaken β).not) :=
        ((termTransformer c p0'
          (snocArgs (fun j ↦ (prefixArgs u' j).weaken) (yR.snd.castTy hCE_R))
          (lastIdx (Γ.map (fun C ↦ C.substInd t β))
            ((A.substInd t.weaken β).subst0 (.fvar α)).not)).castTy
          (V := evidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not) (by simp)).castTy hE_R
      let hR : Term L Ω (counterEvidenceTy (A.substInd t.weaken β).ex) :=
        .lam (bodyR.substInd yR.fst α)
      have hh_eq : hL.substInd t.liftClosed β = hR.castTy hEx2 := by
        have hbody := ih hr0 ht0
          (snocArgs (fun j ↦ (prefixArgs u j).weaken) (yL.snd.castTy hCE_L))
          (fun γ hγ ↦ not_mem_biUnion_snocArgs
            (fun j ↦ by rw [Term.freeIndVars_weaken]; exact hu0 γ hγ j)
            (fun hmem ↦ Finset.notMem_empty γ
              (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) hmem)))
          (lastIdx Γ (A.subst0 (.fvar α)).not)
        have harg : castArgs (by simp [hsub])
            (substIndArgs t β (snocArgs (fun j ↦ (prefixArgs u j).weaken) (yL.snd.castTy hCE_L))) =
            snocArgs (fun j ↦ (prefixArgs u' j).weaken)
              (((yL.castTy hEx1.symm).snd).castTy hCE_R) := by
          funext j
          by_cases hlt : j.val < (Γ.map (fun C ↦ C.substInd t β)).length
          · have hlt' : j.val < Γ.length := by simpa using hlt
            rw [castArgs_apply, substIndArgs_apply, snocArgs_of_lt _ _ _ hlt,
              snocArgs_of_lt _ _ _ hlt']
            simp only [u', prefixArgs_apply, castArgs_apply, substIndArgs_apply,
              Term.castTy_weaken, Term.castTy_substInd, Term.castTy_castTy,
              ← Term.weaken_liftClosed t, Term.substInd_weaken]
          · have hnlt' : ¬ j.val < Γ.length := by simpa using hlt
            rw [castArgs_apply, substIndArgs_apply, snocArgs_of_ge _ _ _ hlt,
              snocArgs_of_ge _ _ _ hnlt']
            simp only [yL]
            refine (congrArg (Term.castTy _) (castTy_substInd_eq _ _ _ _ _)).trans ?_
            rw [Term.castTy_castTy]
            refine (castTy_substInd_eq _ _ _ _ _).trans ?_
            have hsnd' : (((Term.bvar .vz : Term L (evidenceTy A.ex :: Ω) (evidenceTy A.ex)).castTy
                hEx1.symm).snd).castTy hNA2 =
                (Term.bvar .vz : Term L (evidenceTy A.ex :: Ω) (evidenceTy A.ex)).snd :=
              (congrArg (Term.castTy hNA2)
                (Term.castTy_snd rfl hNA2.symm hEx1.symm (.bvar .vz))).trans
                ((Term.castTy_castTy _ _ _).trans (Term.castTy_rfl _))
            exact (congrArg (Term.castTy _) hsnd'.symm).trans (castTy_castTy_eq _ _ _ _ _)
        have hbody' : bodyL.substInd (t.liftClosed (Δ := evidenceTy A.ex :: Ω)) β =
            (((termTransformer c p0'
              (snocArgs (fun j ↦ (prefixArgs u' j).weaken)
                (((yL.castTy hEx1.symm).snd).castTy hCE_R))
              (lastIdx (Γ.map (fun C ↦ C.substInd t β))
                ((A.substInd t.weaken β).subst0 (.fvar α)).not)).castTy
              (V := evidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not)
              (by simp)).castTy hE_R).castTy hNA1 := by
          refine (Term.castTy_substInd _ _ _ _).trans ?_
          refine (congrArg (Term.castTy hE_L) (Term.castTy_substInd _ _ _ _)).trans ?_
          refine (congrArg (Term.castTy hE_L) (congrArg (Term.castTy _) hbody)).trans ?_
          have hseq0 : (Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd t β) =
              Γ.map (fun C ↦ C.substInd t β) ++
                [((A.substInd t.weaken β).subst0 (.fvar α)).not] := by simp [hsub]
          rw [termTransformer_cast c hseq0 (p0.substProof t β ht0), ← harg]
          simp only [Term.castTy_castTy]
          exact termTransformer_castArgs_cancel hseq0 _ _ _ _ (by simp) _ _
        have hstep : hL.substInd t.liftClosed β =
            Term.lam (U := evidenceTy A.ex)
              (((((termTransformer c p0'
                (snocArgs (fun j ↦ (prefixArgs u' j).weaken)
                  (((yL.castTy hEx1.symm).snd).castTy hCE_R))
                (lastIdx (Γ.map (fun C ↦ C.substInd t β))
                  ((A.substInd t.weaken β).subst0 (.fvar α)).not)).castTy
                (V := evidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not)
                (by simp)).castTy hE_R).substInd (yL.castTy hEx1.symm).fst α).castTy
                hNA1) := by
          refine congrArg Term.lam ?_
          rw [Term.weaken_liftClosed t]
          refine (Term.substInd_comm bodyL yL.fst t.liftClosed α β hαβ
            (by rw [Term.freeIndVars_liftClosed]; exact hαt)).trans ?_
          have hy1 : yL.fst.substInd (t.liftClosed (Δ := evidenceTy A.ex :: Ω)) β =
              (yL.castTy hEx1.symm).fst :=
            (Term.castTy_fst rfl hNA2.symm hEx1.symm (.bvar .vz)).symm
          exact (congrArg₂ (fun a b ↦ Term.substInd a b α) hbody' hy1).trans
            (Term.castTy_substInd _ _ _ _)
        rw [hstep]
        exact cast_lam_subst hEx1 hNA1 hEx2 (fun x ↦
          (((termTransformer c p0'
            (snocArgs (fun j ↦ (prefixArgs u' j).weaken) (x.snd.castTy hCE_R))
            (lastIdx (Γ.map (fun C ↦ C.substInd t β))
              ((A.substInd t.weaken β).subst0 (.fvar α)).not)).castTy
            (V := evidenceTy ((A.substInd t.weaken β).subst0 (.fvar α)).not)
            (by simp)).castTy hE_R).substInd x.fst α)
      have hhL_fv : ∀ γ ∈ p0.eigenVars, γ ∉ hL.freeIndVars := by
        intro γ hγ hmem
        rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset _ _ α hmem) with h1 | h2
        · rw [Finset.mem_erase] at h1
          have h1' : γ ∈ (termTransformer c p0
              (snocArgs (fun j ↦ (prefixArgs u j).weaken) (yL.snd.castTy hCE_L))
              (lastIdx Γ (A.subst0 (.fvar α)).not)).freeIndVars :=
            Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _))
              (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) h1.2)
          rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p0 _ _ h1') with
            hp | hu'
          · exact Finset.disjoint_left.mp hdisj0 hγ hp
          · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
            · rw [Finset.mem_biUnion] at ha
              rcases ha with ⟨j, _, hj⟩
              rw [Term.freeIndVars_weaken] at hj
              exact hu0 γ hγ j hj
            · exact Finset.notMem_empty γ
                (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) hb)
        · exact Finset.notMem_empty γ h2
      have hlam_eq : (Term.lam (U := counterEvidenceTy A.ex.not) hL.weaken).substInd
          t.liftClosed β =
          (Term.lam (U := counterEvidenceTy (A.substInd t.weaken β).ex.not) hR.weaken).castTy
            hNEx1 := by
        have hlam := Term.castTy_lam_const hNEx2 hEx2 hNEx1 hR
        change Term.lam (hL.weaken.substInd (t.liftClosed (Δ := Ω)).weaken β) = _
        rw [Term.substInd_weaken, hh_eq]
        exact hlam.symm
      rw [termTransformer_cast]
      simp only [termTransformer_notEx]
      have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
      split_ifs with h1 h2
      · refine (Term.castTy_substInd _ _ _ _).trans ?_
        refine (congrArg (Term.castTy _)
          (Term.substInd_comm _ _ t.liftClosed α β hαβ
            (by rw [Term.freeIndVars_liftClosed]; exact hαt))).trans ?_
        have hvh : ∀ γ ∈ p0.eigenVars,
            γ ∉ (((lastArg u).app hL).snd.castTy hCE_L).freeIndVars := by
          intro γ hγ hmem
          rcases Finset.mem_union.mp (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) hmem)
            with hv' | hh'
          · exact hv γ hγ hv'
          · exact hhL_fv γ hγ hh'
        have hlast := lastArg_cast_substInd t β u hseq
        have hlast' : (lastArg u).substInd t.liftClosed β = (lastArg u').castTy hNEx2 :=
          ((congrArg (Term.castTy hNEx2) hlast).trans (Term.castTy_castTy _ _ _)).symm
        have hvh_eq : ((lastArg u).app hL).substInd t.liftClosed β =
            ((lastArg u').app hR).castTy hEx1 := by
          change ((lastArg u).substInd t.liftClosed β).app (hL.substInd t.liftClosed β) = _
          rw [hlast', hh_eq]
          exact Term.castTy_app hEx2 hEx1 hNEx2 (lastArg u') hR
        have hvh_fst : ((lastArg u).app hL).fst.substInd t.liftClosed β =
            ((lastArg u').app hR).fst :=
          (congrArg Term.fst hvh_eq).trans (Term.castTy_fst rfl hNA2 hEx1 ((lastArg u').app hR))
        have hseq0 : (Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd t β) =
            Γ.map (fun C ↦ C.substInd t β) ++
              [((A.substInd t.weaken β).subst0 (.fvar α)).not] := by simp [hsub]
        have harg : castArgs hseq0
            (substIndArgs t β (snocArgs (prefixArgs u)
              (((lastArg u).app hL).snd.castTy hCE_L))) =
            snocArgs (prefixArgs u') (((lastArg u').app hR).snd.castTy hCE_R) := by
          funext j
          by_cases hlt : j.val < (Γ.map (fun C ↦ C.substInd t β)).length
          · have hlt' : j.val < Γ.length := by simpa using hlt
            rw [castArgs_apply, substIndArgs_apply, snocArgs_of_lt _ _ _ hlt,
              snocArgs_of_lt _ _ _ hlt']
            simp only [u', prefixArgs_apply, castArgs_apply, substIndArgs_apply,
              Term.castTy_substInd, Term.castTy_castTy]
          · have hnlt' : ¬ j.val < Γ.length := by simpa using hlt
            rw [castArgs_apply, substIndArgs_apply, snocArgs_of_ge _ _ _ hlt,
              snocArgs_of_ge _ _ _ hnlt']
            refine (congrArg (Term.castTy _) (castTy_substInd_eq _ _ _ _ _)).trans ?_
            rw [Term.castTy_castTy]
            refine (castTy_substInd_eq _ _ _ _ _).trans ?_
            have hvh_snd : ((lastArg u).app hL).snd.substInd t.liftClosed β =
                ((lastArg u').app hR).snd.castTy hNA2 :=
              (congrArg Term.snd hvh_eq).trans (Term.castTy_snd rfl hNA2 hEx1 ((lastArg u').app hR))
            exact (congrArg (Term.castTy _) hvh_snd).trans (castTy_castTy_eq _ _ _ _ _)
        have hih := ih hr0 ht0 (snocArgs (prefixArgs u) (((lastArg u).app hL).snd.castTy hCE_L))
          (fun γ hγ ↦ not_mem_biUnion_snocArgs (hu0 γ hγ) (hvh γ hγ)) ⟨i.val, by simp; omega⟩
        have hih' : (termTransformer c p0
            (snocArgs (prefixArgs u) (((lastArg u).app hL).snd.castTy hCE_L))
            ⟨i.val, by simp; omega⟩).substInd t.liftClosed β =
            (termTransformer c p0'
              (snocArgs (prefixArgs u') (((lastArg u').app hR).snd.castTy hCE_R))
              ⟨i.val, by simp; omega⟩).castTy
              (evidenceTy_getElem_substInd t β hseq0 ⟨i.val, by simp; omega⟩ _ rfl) := by
          refine hih.trans ?_
          rw [termTransformer_cast c hseq0 (p0.substProof t β ht0), ← harg]
          simp only [Term.castTy_castTy]
          exact termTransformer_castArgs_cancel hseq0 _ _ _ _ rfl _ _
        have hcomb := congrArg₂ (fun (a : Term L Ω _) (b : Term L Ω .iota) ↦ a.substInd b α)
          hih' hvh_fst
        refine (congrArg (Term.castTy _) (hcomb.trans (Term.castTy_substInd _ _ _ _))).trans ?_
        exact (Term.castTy_castTy _ _ _).trans
          ((congrArg (Term.castTy _) (Term.castTy_castTy _ _ _)).trans
            (Term.castTy_castTy _ _ _)).symm
      · omega
      · omega
      · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
        have hi : i = lastIdx Γ A.ex.not := Fin.ext heq
        subst hi
        change ((Term.lam (U := counterEvidenceTy A.ex.not) hL.weaken).castTy
          (V := evidenceTy (Γ ++ [A.ex.not])[lastIdx Γ A.ex.not])
          (by simp [evidenceTy, counterEvidenceTy])).substInd t.liftClosed β = _
        refine (Term.castTy_substInd _ _ _ _).trans ?_
        refine (congrArg (Term.castTy _) hlam_eq).trans ?_
        exact (Term.castTy_castTy _ _ _).trans
          ((congrArg (Term.castTy _) (Term.castTy_castTy _ _ _)).trans
            (Term.castTy_castTy _ _ _)).symm
  | @or₁ Γ A B p0 ih =>
    rcases hreg with ⟨hr0, _⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hv : ∀ α ∈ p0.eigenVars, α ∉ (lastArg u).freeIndVars :=
      fun α hα ↦ by simpa using hu α hα (lastIdx Γ (A.or B))
    have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hB1 := evidenceTy_substInd B t β
    have hB2 := counterEvidenceTy_substInd B t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hNB1 : evidenceTy (B.substInd t β).not = evidenceTy B.not := by simp [evidenceTy, hB1, hB2]
    have hNB2 : counterEvidenceTy (B.substInd t β).not = counterEvidenceTy B.not := by
      simp [counterEvidenceTy, hB1, hB2]
    have hOr1 : evidenceTy ((A.substInd t β).or (B.substInd t β)) = evidenceTy (A.or B) := by
      simp [evidenceTy, hA1, hA2, hB1, hB2]
    have hOr2 : counterEvidenceTy ((A.substInd t β).or (B.substInd t β)) =
        counterEvidenceTy (A.or B) := by
      simp [counterEvidenceTy, hA1, hA2, hB1, hB2]
    have hseq : (Γ ++ [A.or B]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).or (B.substInd t β)] := by
      simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p0' := (p0.substProof t β ht).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]) (by simp)
    let q1L : Term L _ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
    let q1R : Term L _ (counterEvidenceTy (A.substInd t β).not) :=
      .lam ((termTransformer c p0' (snocArgs (fun j ↦ (prefixArgs u' j).weaken) (.bvar .vz))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
        (V := evidenceTy (A.substInd t β)) (by simp))
    have hq1_eq : q1L.substInd t.liftClosed β = q1R.castTy hNA2 :=
      lamLast_substInd_of_ih p0 t β ht (prefixArgs u) (prefixArgs u')
        (fun j ↦ prefixArgs_cast_substInd t β u hseq j) hu0
        (fun w hw j ↦ ih hr0 ht w hw j) (by simp) hNA2
    have hq2_eq : (Term.lam (Γ := Ω) (U := counterEvidenceTy B)
        (Term.inhabitant c (evidenceTy B))).substInd t.liftClosed β =
        (Term.lam (Γ := Ω) (U := counterEvidenceTy (B.substInd t β))
          (Term.inhabitant c (evidenceTy (B.substInd t β)))).castTy hNB2 :=
      (congrArg Term.lam (Term.substInd_inhabitant _ _ _ _)).trans
        (castTy_lam_inhabitant c hB2 hB1 hNB2).symm
    let qL : Term L _ (evidenceTy (A.or B)) :=
      .pair q1L (.lam (Term.inhabitant c (evidenceTy B)))
    let qR : Term L _ (evidenceTy ((A.substInd t β).or (B.substInd t β))) :=
      .pair q1R (.lam (Term.inhabitant c (evidenceTy (B.substInd t β))))
    have hq_eq : qL.substInd t.liftClosed β = qR.castTy hOr1 := by
      change Term.pair (q1L.substInd t.liftClosed β) _ = _
      rw [hq1_eq, hq2_eq]; exact (Term.castTy_pair hNA2 hNB2 hOr1 _ _).symm
    have hqL_fv : ∀ α ∈ p0.eigenVars, α ∉ qL.freeIndVars := by
      intro α hα hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact lamLast_not_mem_freeIndVars p0 (prefixArgs u)
          (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα) h1
      · simp [Term.freeIndVars, Term.freeIndVars_inhabitant] at h2
    rw [OneSidedProof.substProof_or₁, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_or₁]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have harg_fv : ∀ α ∈ p0.eigenVars,
          α ∉ (((lastArg u).fst.app qL.fst).app qL.fst).freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hq'
        · rcases Finset.mem_union.mp h1 with hv' | hq'
          · exact hv α hα hv'
          · exact hqL_fv α hα hq'
        · exact hqL_fv α hα hq'
      have hseq0 : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β] := by simp
      have hih := ih hr0 ht _ (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (harg_fv α hα))
        ⟨i.val, by simp; omega⟩
      have harg : castArgs hseq0
          (substIndArgs t β (snocArgs (prefixArgs u) (((lastArg u).fst.app qL.fst).app qL.fst))) =
          snocArgs (prefixArgs u') (((lastArg u').fst.app qR.fst).app qR.fst) := by
        funext j
        rw [← castArgs_substInd_snoc t β _ _ hseq0 j]
        congr 1
        · funext k; exact (prefixArgs_cast_substInd t β u hseq k).symm
        · have hlast := lastArg_cast_substInd t β u hseq
          have hlast' : (lastArg u).substInd t.liftClosed β = (lastArg u').castTy hOr2 :=
            ((congrArg (Term.castTy hOr2) hlast).trans (Term.castTy_castTy _ _ _)).symm
          have hvf : (lastArg u).fst.substInd t.liftClosed β =
              (lastArg u').fst.castTy (by rw [hA1, hA2]) :=
            (congrArg Term.fst hlast').trans
              (Term.castTy_fst (by rw [hA1, hA2]) (by rw [hB1, hB2]) hOr2 (lastArg u'))
          have hqf : qL.fst.substInd t.liftClosed β = qR.fst.castTy hNA2 :=
            (congrArg Term.fst hq_eq).trans (Term.castTy_fst hNA2 hNB2 hOr1 qR)
          have h1 : ((lastArg u).fst.app qL.fst).substInd t.liftClosed β =
              ((lastArg u').fst.app qR.fst).castTy hNA1 := by
            change ((lastArg u).fst.substInd t.liftClosed β).app
              (qL.fst.substInd t.liftClosed β) = _
            rw [hvf, hqf]
            exact Term.castTy_app hNA2 hNA1 (by rw [hNA2, hNA1]) (lastArg u').fst qR.fst
          have h2 : (((lastArg u).fst.app qL.fst).app qL.fst).substInd t.liftClosed β =
              (((lastArg u').fst.app qR.fst).app qR.fst).castTy hA2 := by
            change (((lastArg u).fst.app qL.fst).substInd t.liftClosed β).app
              (qL.fst.substInd t.liftClosed β) = _
            rw [h1, hqf]
            exact Term.castTy_app hNA2 hA2 hNA1 ((lastArg u').fst.app qR.fst) qR.fst
          exact (congrArg (Term.castTy _) h2).trans (Term.castTy_castTy _ _ _)
      refine (congrArg (Term.castTy _) hih).trans ?_
      rw [termTransformer_cast c hseq0 (p0.substProof t β ht), ← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq0 _ _ _ _ rfl _ _
    · omega
    · omega
    · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx Γ (A.or B) := Fin.ext heq
      subst hi
      change (qL.castTy (V := evidenceTy (Γ ++ [A.or B])[lastIdx Γ (A.or B)])
        (by simp)).substInd t.liftClosed β = _
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      refine (congrArg (Term.castTy _) hq_eq).trans ?_
      exact castTy_castTy_eq _ _ _ _ qR
  | @or₂ Γ A B p0 ih =>
    rcases hreg with ⟨hr0, _⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hv : ∀ α ∈ p0.eigenVars, α ∉ (lastArg u).freeIndVars :=
      fun α hα ↦ by simpa using hu α hα (lastIdx Γ (A.or B))
    have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hB1 := evidenceTy_substInd B t β
    have hB2 := counterEvidenceTy_substInd B t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hNB1 : evidenceTy (B.substInd t β).not = evidenceTy B.not := by simp [evidenceTy, hB1, hB2]
    have hNB2 : counterEvidenceTy (B.substInd t β).not = counterEvidenceTy B.not := by
      simp [counterEvidenceTy, hB1, hB2]
    have hOr1 : evidenceTy ((A.substInd t β).or (B.substInd t β)) = evidenceTy (A.or B) := by
      simp [evidenceTy, hA1, hA2, hB1, hB2]
    have hOr2 : counterEvidenceTy ((A.substInd t β).or (B.substInd t β)) =
        counterEvidenceTy (A.or B) := by
      simp [counterEvidenceTy, hA1, hA2, hB1, hB2]
    have hseq : (Γ ++ [A.or B]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).or (B.substInd t β)] := by
      simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p0' := (p0.substProof t β ht).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [B.substInd t β]) (by simp)
    let q2L : Term L _ (counterEvidenceTy B.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx Γ B)).castTy (V := evidenceTy B) (by simp))
    let q2R : Term L _ (counterEvidenceTy (B.substInd t β).not) :=
      .lam ((termTransformer c p0' (snocArgs (fun j ↦ (prefixArgs u' j).weaken) (.bvar .vz))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (B.substInd t β))).castTy
        (V := evidenceTy (B.substInd t β)) (by simp))
    have hq2_eq : q2L.substInd t.liftClosed β = q2R.castTy hNB2 :=
      lamLast_substInd_of_ih p0 t β ht (prefixArgs u) (prefixArgs u')
        (fun j ↦ prefixArgs_cast_substInd t β u hseq j) hu0
        (fun w hw j ↦ ih hr0 ht w hw j) (by simp) hNB2
    have hq1_eq : (Term.lam (Γ := Ω) (U := counterEvidenceTy A)
        (Term.inhabitant c (evidenceTy A))).substInd t.liftClosed β =
        (Term.lam (Γ := Ω) (U := counterEvidenceTy (A.substInd t β))
          (Term.inhabitant c (evidenceTy (A.substInd t β)))).castTy hNA2 :=
      (congrArg Term.lam (Term.substInd_inhabitant _ _ _ _)).trans
        (castTy_lam_inhabitant c hA2 hA1 hNA2).symm
    let qL : Term L _ (evidenceTy (A.or B)) :=
      .pair (.lam (Term.inhabitant c (evidenceTy A))) q2L
    let qR : Term L _ (evidenceTy ((A.substInd t β).or (B.substInd t β))) :=
      .pair (.lam (Term.inhabitant c (evidenceTy (A.substInd t β)))) q2R
    have hq_eq : qL.substInd t.liftClosed β = qR.castTy hOr1 := by
      change Term.pair _ (q2L.substInd t.liftClosed β) = _
      rw [hq1_eq, hq2_eq]; exact (Term.castTy_pair hNA2 hNB2 hOr1 _ _).symm
    have hqL_fv : ∀ α ∈ p0.eigenVars, α ∉ qL.freeIndVars := by
      intro α hα hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · simp [Term.freeIndVars, Term.freeIndVars_inhabitant] at h1
      · exact lamLast_not_mem_freeIndVars p0 (prefixArgs u)
          (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα) h2
    rw [OneSidedProof.substProof_or₂, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_or₂]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have harg_fv : ∀ α ∈ p0.eigenVars,
          α ∉ (((lastArg u).snd.app qL.snd).app qL.snd).freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hq'
        · rcases Finset.mem_union.mp h1 with hv' | hq'
          · exact hv α hα hv'
          · exact hqL_fv α hα hq'
        · exact hqL_fv α hα hq'
      have hseq0 : (Γ ++ [B]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [B.substInd t β] := by simp
      have hih := ih hr0 ht _ (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (harg_fv α hα))
        ⟨i.val, by simp; omega⟩
      have harg : castArgs hseq0
          (substIndArgs t β (snocArgs (prefixArgs u) (((lastArg u).snd.app qL.snd).app qL.snd))) =
          snocArgs (prefixArgs u') (((lastArg u').snd.app qR.snd).app qR.snd) := by
        funext j
        rw [← castArgs_substInd_snoc t β _ _ hseq0 j]
        congr 1
        · funext k; exact (prefixArgs_cast_substInd t β u hseq k).symm
        · have hlast := lastArg_cast_substInd t β u hseq
          have hlast' : (lastArg u).substInd t.liftClosed β = (lastArg u').castTy hOr2 :=
            ((congrArg (Term.castTy hOr2) hlast).trans (Term.castTy_castTy _ _ _)).symm
          have hvs : (lastArg u).snd.substInd t.liftClosed β =
              (lastArg u').snd.castTy (by rw [hB1, hB2]) :=
            (congrArg Term.snd hlast').trans
              (Term.castTy_snd (by rw [hA1, hA2]) (by rw [hB1, hB2]) hOr2 (lastArg u'))
          have hqs : qL.snd.substInd t.liftClosed β = qR.snd.castTy hNB2 :=
            (congrArg Term.snd hq_eq).trans (Term.castTy_snd hNA2 hNB2 hOr1 qR)
          have h1 : ((lastArg u).snd.app qL.snd).substInd t.liftClosed β =
              ((lastArg u').snd.app qR.snd).castTy hNB1 := by
            change ((lastArg u).snd.substInd t.liftClosed β).app
              (qL.snd.substInd t.liftClosed β) = _
            rw [hvs, hqs]
            exact Term.castTy_app hNB2 hNB1 (by rw [hNB2, hNB1]) (lastArg u').snd qR.snd
          have h2 : (((lastArg u).snd.app qL.snd).app qL.snd).substInd t.liftClosed β =
              (((lastArg u').snd.app qR.snd).app qR.snd).castTy hB2 := by
            change (((lastArg u).snd.app qL.snd).substInd t.liftClosed β).app
              (qL.snd.substInd t.liftClosed β) = _
            rw [h1, hqs]
            exact Term.castTy_app hNB2 hB2 hNB1 ((lastArg u').snd.app qR.snd) qR.snd
          exact (congrArg (Term.castTy _) h2).trans (Term.castTy_castTy _ _ _)
      refine (congrArg (Term.castTy _) hih).trans ?_
      rw [termTransformer_cast c hseq0 (p0.substProof t β ht), ← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq0 _ _ _ _ rfl _ _
    · omega
    · omega
    · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx Γ (A.or B) := Fin.ext heq
      subst hi
      change (qL.castTy (V := evidenceTy (Γ ++ [A.or B])[lastIdx Γ (A.or B)])
        (by simp)).substInd t.liftClosed β = _
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      refine (congrArg (Term.castTy _) hq_eq).trans ?_
      exact castTy_castTy_eq _ _ _ _ qR
  | @notOr Γ Δ A B p1 p2 ih1 ih2 =>
    rcases hreg with ⟨hr1, hr2, _, hd1, hd2⟩
    have hdisj1 := p1.disjoint_eigenVars_freeVars hr1
    have hdisj2 := p2.disjoint_eigenVars_freeVars hr2
    have ht1 : ∀ α ∈ p1.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ ht α (Finset.mem_union_left _ hα)
    have ht2 : ∀ α ∈ p2.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ ht α (Finset.mem_union_right _ hα)
    have hu1 : ∀ α ∈ p1.eigenVars, ∀ j, α ∉ (left3Args u j).freeIndVars :=
      fun α hα j ↦ by
        simpa using hu α (Finset.mem_union_left _ hα) ⟨j.val, by simp; omega⟩
    have hu2 : ∀ α ∈ p2.eigenVars, ∀ j, α ∉ (mid3Args u j).freeIndVars :=
      fun α hα j ↦ by
        simpa using hu α (Finset.mem_union_right _ hα) ⟨Γ.length + j.val, by simp; omega⟩
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hB1 := evidenceTy_substInd B t β
    have hB2 := counterEvidenceTy_substInd B t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hNB1 : evidenceTy (B.substInd t β).not = evidenceTy B.not := by simp [evidenceTy, hB1, hB2]
    have hNB2 : counterEvidenceTy (B.substInd t β).not = counterEvidenceTy B.not := by
      simp [counterEvidenceTy, hB1, hB2]
    have hOr1 : evidenceTy ((A.substInd t β).or (B.substInd t β)) = evidenceTy (A.or B) := by
      simp [evidenceTy, hA1, hA2, hB1, hB2]
    have hOr2 : counterEvidenceTy ((A.substInd t β).or (B.substInd t β)) =
        counterEvidenceTy (A.or B) := by
      simp [counterEvidenceTy, hA1, hA2, hB1, hB2]
    have hNOr1 : evidenceTy ((A.substInd t β).or (B.substInd t β)).not =
        evidenceTy (A.or B).not := by
      simp only [evidenceTy, counterEvidenceTy, hA1, hA2, hB1, hB2]
    have hNOr2 : counterEvidenceTy ((A.substInd t β).or (B.substInd t β)).not =
        counterEvidenceTy (A.or B).not := by
      simp only [evidenceTy, counterEvidenceTy, hA1, hA2, hB1, hB2]
    have hseq : (Γ ++ Δ ++ [(A.or B).not]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ Δ.map (fun C ↦ C.substInd t β) ++
          [((A.substInd t β).or (B.substInd t β)).not] := by
      simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p1' := (p1.substProof t β ht1).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).not]) (by simp)
    let p2' := (p2.substProof t β ht2).cast
      (Δ := Δ.map (fun C ↦ C.substInd t β) ++ [(B.substInd t β).not]) (by simp)
    have hleft3 : ∀ j, left3Args u' j = substIndArgs t β (left3Args u) j :=
      fun j ↦ left3Args_cast_substInd t β u hseq j
    have hmid3 : ∀ j, mid3Args u' j = substIndArgs t β (mid3Args u) j :=
      fun j ↦ mid3Args_cast_substInd t β u hseq j
    have hlast3 : last3Arg u' = ((last3Arg u).substInd t.liftClosed β).castTy hNOr2.symm :=
      last3Arg_cast_substInd t β u hseq
    let q1L : Term L _ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz))
        (lastIdx Γ A.not)).castTy (V := evidenceTy A.not) (by simp))
    let q1R : Term L _ (.arrow (counterEvidenceTy (A.substInd t β).not)
        (evidenceTy (A.substInd t β).not)) :=
      .lam ((termTransformer c p1' (snocArgs (fun j ↦ (left3Args u' j).weaken) (.bvar .vz))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β).not)).castTy
        (V := evidenceTy (A.substInd t β).not) (by simp))
    let q2L : Term L _ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
      .lam ((termTransformer c p2 (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz))
        (lastIdx Δ B.not)).castTy (V := evidenceTy B.not) (by simp))
    let q2R : Term L _ (.arrow (counterEvidenceTy (B.substInd t β).not)
        (evidenceTy (B.substInd t β).not)) :=
      .lam ((termTransformer c p2' (snocArgs (fun j ↦ (mid3Args u' j).weaken) (.bvar .vz))
        (lastIdx (Δ.map (fun C ↦ C.substInd t β)) (B.substInd t β).not)).castTy
        (V := evidenceTy (B.substInd t β).not) (by simp))
    have hq1_eq : q1L.substInd t.liftClosed β = q1R.castTy (by rw [hNA2, hNA1]) :=
      lamLast_substInd_of_ih p1 t β ht1 (left3Args u) (left3Args u') hleft3 hu1
        (fun w hw j ↦ ih1 hr1 ht1 w hw j) (by simp)
        (by simp only [Formula.substInd_not]; rw [hNA2, hNA1])
    have hq2_eq : q2L.substInd t.liftClosed β = q2R.castTy (by rw [hNB2, hNB1]) :=
      lamLast_substInd_of_ih p2 t β ht2 (mid3Args u) (mid3Args u') hmid3 hu2
        (fun w hw j ↦ ih2 hr2 ht2 w hw j) (by simp)
        (by simp only [Formula.substInd_not]; rw [hNB2, hNB1])
    let qL : Term L _ (evidenceTy (A.or B).not) := .lam (.pair q1L.weaken q2L.weaken)
    let qR : Term L _ (evidenceTy ((A.substInd t β).or (B.substInd t β)).not) :=
      .lam (.pair q1R.weaken q2R.weaken)
    have hq_eq : qL.substInd t.liftClosed β = qR.castTy hNOr1 := by
      have hpair := Term.castTy_pair (by rw [hA1, hA2]) (by rw [hB1, hB2]) hOr2 q1R q2R
      have hlam := Term.castTy_lam_const hNOr2 hOr2 hNOr1 (.pair q1R q2R)
      change Term.lam (Term.pair
        (q1L.weaken.substInd (t.liftClosed (Δ := Ω)).weaken β)
        (q2L.weaken.substInd (t.liftClosed (Δ := Ω)).weaken β)) = _
      rw [Term.substInd_weaken, Term.substInd_weaken, hq1_eq, hq2_eq]
      refine (congrArg Term.lam ?_).trans hlam.symm
      exact congrArg Term.weaken hpair.symm
    have hlast3' : (last3Arg u).substInd t.liftClosed β = (last3Arg u').castTy hNOr2 := by
      rw [hlast3, Term.castTy_castTy]; rfl
    have hwqw_eq : ((last3Arg u).app (qL.app (last3Arg u))).substInd t.liftClosed β =
        ((last3Arg u').app (qR.app (last3Arg u'))).castTy hOr1 := by
      have h1 : (qL.app (last3Arg u)).substInd t.liftClosed β =
          (qR.app (last3Arg u')).castTy hOr2 := by
        change (qL.substInd t.liftClosed β).app ((last3Arg u).substInd t.liftClosed β) = _
        rw [hq_eq, hlast3']
        exact Term.castTy_app hNOr2 hOr2 hNOr1 qR (last3Arg u')
      change ((last3Arg u).substInd t.liftClosed β).app
        ((qL.app (last3Arg u)).substInd t.liftClosed β) = _
      rw [hlast3', h1]
      exact Term.castTy_app hOr2 hOr1 hNOr2 (last3Arg u') (qR.app (last3Arg u'))
    have hqL_fv1 : ∀ α ∈ p1.eigenVars, α ∉ qL.freeIndVars := by
      intro α hα hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact lamLast_not_mem_freeIndVars p1 (left3Args u)
          (Finset.disjoint_left.mp hdisj1 hα) (hu1 α hα)
          (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h1)
      · exact lamLast_not_mem_freeIndVars p2 (mid3Args u)
          (fun hp ↦ Finset.disjoint_left.mp hd1 hα
            (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
          (fun j hj ↦ hu α (Finset.mem_union_left _ hα) ⟨Γ.length + j.val, by simp; omega⟩
            (by simpa using hj))
          (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h2)
    have hqL_fv2 : ∀ α ∈ p2.eigenVars, α ∉ qL.freeIndVars := by
      intro α hα hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact lamLast_not_mem_freeIndVars p1 (left3Args u)
          (fun hp ↦ Finset.disjoint_left.mp hd2 hα
            (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
          (fun j hj ↦ hu α (Finset.mem_union_right _ hα) ⟨j.val, by simp; omega⟩
            (by simpa using hj))
          (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h1)
      · exact lamLast_not_mem_freeIndVars p2 (mid3Args u)
          (Finset.disjoint_left.mp hdisj2 hα) (hu2 α hα)
          (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h2)
    rw [OneSidedProof.substProof_notOr, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_notOr]
    have hlen1 : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    have hlen2 : (Δ.map (fun C ↦ C.substInd t β)).length = Δ.length := List.length_map _
    split_ifs with hi1 hi2 hi3 hi4
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have hw1 : ∀ α ∈ p1.eigenVars,
          α ∉ ((last3Arg u).app (qL.app (last3Arg u))).fst.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with hw | h2
        · exact hu α (Finset.mem_union_left _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
            (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
        · rcases Finset.mem_union.mp h2 with hq | hw
          · exact hqL_fv1 α hα hq
          · exact hu α (Finset.mem_union_left _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
              (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
      have hih := ih1 hr1 ht1 _ (fun α hα ↦ not_mem_biUnion_snocArgs (hu1 α hα) (hw1 α hα))
        ⟨i.val, by simp; omega⟩
      have hseq1 : (Γ ++ [A.not]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).not] := by simp
      have harg : castArgs hseq1
          (substIndArgs t β (snocArgs (A := A.not) (left3Args u)
            ((last3Arg u).app (qL.app (last3Arg u))).fst)) =
          snocArgs (A := (A.substInd t β).not) (left3Args u')
            ((last3Arg u').app (qR.app (last3Arg u'))).fst := by
        funext j
        refine (castArgs_substInd_snoc (A := A.not) t β (left3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).fst hseq1 j).symm.trans ?_
        have hlu : substIndArgs t β (left3Args u) = left3Args u' := funext fun k ↦ (hleft3 k).symm
        have hfst : (((last3Arg u).app (qL.app (last3Arg u))).fst.substInd t.liftClosed β).castTy
            (counterEvidenceTy_substInd A.not t β).symm =
            ((last3Arg u').app (qR.app (last3Arg u'))).fst := by
          have h1 := (congrArg Term.fst hwqw_eq).trans (Term.castTy_fst hNA2 hNB2 hOr1 _)
          exact (congrArg (Term.castTy _) h1).trans
            ((Term.castTy_castTy _ _ _).trans (Term.castTy_rfl _))
        exact congrFun (congrArg₂ (snocArgs (A := (A.substInd t β).not)) hlu hfst) j
      refine (congrArg (Term.castTy _) hih).trans ?_
      rw [termTransformer_cast c hseq1 (p1.substProof t β ht1), ← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq1 _ _ _ _ rfl _ _
    · omega
    · omega
    · omega
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have hw2 : ∀ α ∈ p2.eigenVars,
          α ∉ ((last3Arg u).app (qL.app (last3Arg u))).snd.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with hw | h2
        · exact hu α (Finset.mem_union_right _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
            (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
        · rcases Finset.mem_union.mp h2 with hq | hw
          · exact hqL_fv2 α hα hq
          · exact hu α (Finset.mem_union_right _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
              (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
      have hih := ih2 hr2 ht2 _ (fun α hα ↦ not_mem_biUnion_snocArgs (hu2 α hα) (hw2 α hα))
        ⟨i.val - Γ.length, by simp; omega⟩
      have hseq2 : (Δ ++ [B.not]).map (fun C ↦ C.substInd t β) =
          Δ.map (fun C ↦ C.substInd t β) ++ [(B.substInd t β).not] := by simp
      have harg : castArgs hseq2
          (substIndArgs t β (snocArgs (A := B.not) (mid3Args u)
            ((last3Arg u).app (qL.app (last3Arg u))).snd)) =
          snocArgs (A := (B.substInd t β).not) (mid3Args u')
            ((last3Arg u').app (qR.app (last3Arg u'))).snd := by
        funext j
        refine (castArgs_substInd_snoc (A := B.not) t β (mid3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).snd hseq2 j).symm.trans ?_
        have hmu : substIndArgs t β (mid3Args u) = mid3Args u' := funext fun k ↦ (hmid3 k).symm
        have hsnd : (((last3Arg u).app (qL.app (last3Arg u))).snd.substInd t.liftClosed β).castTy
            (counterEvidenceTy_substInd B.not t β).symm =
            ((last3Arg u').app (qR.app (last3Arg u'))).snd := by
          have h1 := (congrArg Term.snd hwqw_eq).trans (Term.castTy_snd hNA2 hNB2 hOr1 _)
          exact (congrArg (Term.castTy _) h1).trans
            ((Term.castTy_castTy _ _ _).trans (Term.castTy_rfl _))
        exact congrFun (congrArg₂ (snocArgs (A := (B.substInd t β).not)) hmu hsnd) j
      refine (congrArg (Term.castTy _) hih).trans ?_
      rw [termTransformer_cast c hseq2 (p2.substProof t β ht2), ← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq2 _ _ _ _ (by simp [hlen1]) _ _
    · omega
    · omega
    · omega
    · have heq : i.val = Γ.length + Δ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx (Γ ++ Δ) (A.or B).not := Fin.ext (by simp [heq])
      subst hi
      change (qL.castTy (V := evidenceTy (Γ ++ Δ ++ [(A.or B).not])[lastIdx (Γ ++ Δ) (A.or B).not])
        (by simp)).substInd t.liftClosed β = _
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      refine (congrArg (Term.castTy _) hq_eq).trans ?_
      exact castTy_castTy_eq _ _ _ _ qR
  | @notNot Γ A p0 ih =>
    rcases hreg with ⟨hr0, _⟩
    have hu0 : ∀ α ∈ p0.eigenVars, ∀ j, α ∉ (prefixArgs u j).freeIndVars :=
      fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
    have hv : ∀ α ∈ p0.eigenVars, α ∉ (lastArg u).freeIndVars :=
      fun α hα ↦ by simpa using hu α hα (lastIdx Γ A.not.not)
    have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
    have hA1 := evidenceTy_substInd A t β
    have hA2 := counterEvidenceTy_substInd A t β
    have hNA1 : evidenceTy (A.substInd t β).not = evidenceTy A.not := by simp [evidenceTy, hA1, hA2]
    have hNA2 : counterEvidenceTy (A.substInd t β).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, hA1, hA2]
    have hNNA1 : evidenceTy (A.substInd t β).not.not = evidenceTy A.not.not := by
      simp only [evidenceTy, counterEvidenceTy, hA1, hA2]
    have hNNA2 : counterEvidenceTy (A.substInd t β).not.not = counterEvidenceTy A.not.not := by
      simp only [evidenceTy, counterEvidenceTy, hA1, hA2]
    have hseq : (Γ ++ [A.not.not]).map (fun C ↦ C.substInd t β) =
        Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t β).not.not] := by
      simp
    let u' := castArgs hseq (substIndArgs t β u)
    let p0' := (p0.substProof t β ht).cast
      (Δ := Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β]) (by simp)
    let qL : Term L _ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
    let qR : Term L _ (counterEvidenceTy (A.substInd t β).not) :=
      .lam ((termTransformer c p0' (snocArgs (fun j ↦ (prefixArgs u' j).weaken) (.bvar .vz))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
        (V := evidenceTy (A.substInd t β)) (by simp))
    have hq_eq : qL.substInd t.liftClosed β = qR.castTy hNA2 :=
      lamLast_substInd_of_ih p0 t β ht (prefixArgs u) (prefixArgs u')
        (fun j ↦ prefixArgs_cast_substInd t β u hseq j) hu0
        (fun w hw j ↦ ih hr0 ht w hw j) (by simp) hNA2
    have hqL_fv : ∀ α ∈ p0.eigenVars, α ∉ qL.freeIndVars := fun α hα ↦
      lamLast_not_mem_freeIndVars p0 (prefixArgs u) (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα)
    have hlam_eq : (Term.lam (U := counterEvidenceTy A.not.not) qL.weaken).substInd
        t.liftClosed β =
        (Term.lam (U := counterEvidenceTy (A.substInd t β).not.not) qR.weaken).castTy hNNA1 := by
      have hlam := Term.castTy_lam_const hNNA2 hNA2 hNNA1 qR
      change Term.lam (qL.weaken.substInd (t.liftClosed (Δ := Ω)).weaken β) = _
      rw [Term.substInd_weaken, hq_eq]
      exact hlam.symm
    rw [OneSidedProof.substProof_notNot, termTransformer_cast]
    simp only [Term.castTy_castTy, termTransformer_notNot]
    have hlen : (Γ.map (fun C ↦ C.substInd t β)).length = Γ.length := List.length_map _
    split_ifs with h1 h2
    · simp only [Term.castTy_substInd, Term.castTy_castTy]
      have harg_fv : ∀ α ∈ p0.eigenVars, α ∉ (((lastArg u).app qL).app qL).freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hq'
        · rcases Finset.mem_union.mp h1 with hv' | hq'
          · exact hv α hα hv'
          · exact hqL_fv α hα hq'
        · exact hqL_fv α hα hq'
      rw [ih hr0 ht _ (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (harg_fv α hα))
        ⟨i.val, by simp; omega⟩]
      have hseq0 : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
          Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β] := by simp
      rw [termTransformer_cast c hseq0 (p0.substProof t β ht)]
      have harg : castArgs hseq0
          (substIndArgs t β (snocArgs (prefixArgs u) (((lastArg u).app qL).app qL))) =
          snocArgs (prefixArgs u') (((lastArg u').app qR).app qR) := by
        funext j
        rw [← castArgs_substInd_snoc t β _ _ hseq0 j]
        congr 1
        · funext k; exact (prefixArgs_cast_substInd t β u hseq k).symm
        · have hlast := lastArg_cast_substInd t β u hseq
          have hlast' : (lastArg u).substInd t.liftClosed β = (lastArg u').castTy hNNA2 :=
            ((congrArg (Term.castTy hNNA2) hlast).trans (Term.castTy_castTy _ _ _)).symm
          have h1 : ((lastArg u).app qL).substInd t.liftClosed β =
              ((lastArg u').app qR).castTy hNA1 := by
            change ((lastArg u).substInd t.liftClosed β).app (qL.substInd t.liftClosed β) = _
            rw [hlast', hq_eq]
            exact Term.castTy_app hNA2 hNA1 hNNA2 (lastArg u') qR
          have h2 : (((lastArg u).app qL).app qL).substInd t.liftClosed β =
              (((lastArg u').app qR).app qR).castTy hA2 := by
            change (((lastArg u).app qL).substInd t.liftClosed β).app
              (qL.substInd t.liftClosed β) = _
            rw [h1, hq_eq]
            exact Term.castTy_app hNA2 hA2 hNA1 ((lastArg u').app qR) qR
          exact (congrArg (Term.castTy _) h2).trans (Term.castTy_castTy _ _ _)
      rw [← harg]
      simp only [Term.castTy_castTy]
      exact termTransformer_castArgs_cancel hseq0 _ _ _ _ rfl _ _
    · omega
    · omega
    · have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
      have hi : i = lastIdx Γ A.not.not := Fin.ext heq
      subst hi
      change ((Term.lam (U := counterEvidenceTy A.not.not) qL.weaken).castTy
        (V := evidenceTy (Γ ++ [A.not.not])[lastIdx Γ A.not.not])
        (by simp [evidenceTy, counterEvidenceTy])).substInd t.liftClosed β = _
      refine (Term.castTy_substInd _ _ _ _).trans ?_
      refine (congrArg (Term.castTy _) hlam_eq).trans ?_
      exact castTy_castTy_eq _ _ _ _ (Term.lam qR.weaken)
  | @exch Γ Δ σ hσ p0 ih =>
    have hσ' : ∀ j : Fin (Γ.map (fun C ↦ C.substInd t β)).length,
        (Δ.map (fun C ↦ C.substInd t β))[(((finCongr (List.length_map _)).trans σ).trans
          (finCongr (List.length_map _).symm)) j] = (Γ.map (fun C ↦ C.substInd t β))[j] := by
      intro j
      simp only [Fin.getElem_fin, List.getElem_map, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      exact congrArg (fun A ↦ A.substInd t β) (hσ (Fin.cast (List.length_map _) j))
    rw [OneSidedProof.substProof_exch σ hσ p0 t β ht hσ']
    simp only [termTransformer_exch, Term.castTy_substInd, Term.castTy_castTy]
    rw [ih hreg ht (fun j ↦ (u (σ j)).castTy (by rw [hσ j]))
      (fun α hα j ↦ by simpa using hu α hα (σ j)) (σ.symm i)]
    simp only [Term.castTy_castTy]
    have harg : substIndArgs t β (fun j ↦ (u (σ j)).castTy (by rw [hσ j])) =
        fun j ↦ (substIndArgs t β u (((finCongr (List.length_map _)).trans σ |>.trans
          (finCongr (List.length_map _).symm)) j)).castTy (by
          change counterEvidenceTy (Δ.map (fun C ↦ C.substInd t β))[_] =
            counterEvidenceTy (Γ.map (fun C ↦ C.substInd t β))[_]
          simp only [Fin.getElem_fin, List.getElem_map]
          exact congrArg (fun X ↦ counterEvidenceTy (X.substInd t β))
            (hσ (Fin.cast (List.length_map _) j))) := by
      funext j
      simp only [substIndArgs_apply, Equiv.trans_apply, Term.castTy_substInd, Term.castTy_castTy]
      exact (castTy_eq_of_val_eq (fun k ↦ (u k).substInd t.liftClosed β) rfl _ _).trans
        (Term.castTy_castTy _ _ _).symm
    rw [harg]
    have hidx : (⟨(σ.symm i).val, by simp⟩ : Fin (Γ.map (fun C ↦ C.substInd t β)).length) =
        ((finCongr (List.length_map (fun C ↦ C.substInd t β))).trans σ |>.trans
          (finCongr (List.length_map (fun C ↦ C.substInd t β)).symm)).symm
          ⟨i.val, by simp⟩ := by
      ext; simp [Equiv.trans_apply, finCongr_apply]
    cases hidx; rfl

/-- **Proposition 5** (`p:subst-lemma`, `main.tex:1259-1262`): when `p` is regular and neither `β`
nor any eigenvariable of `p` occurs free in the arguments `u` (in particular, when `u` consists of
closed terms), substituting `[t/β]` commutes with `termTransformer`:
`(F^p_i u)[t/β] = F^{p[t/β]}_i u`. -/
theorem termTransformer_substInd (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) (hreg : p.IsRegular) (t : Term L [] .iota) (β : ℕ)
    (ht : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars)
    {Δ : List Ty} (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (hu_eig : ∀ α ∈ p.eigenVars, ∀ j : Fin Γ.length, α ∉ (u j).freeIndVars)
    (hu_β : ∀ j : Fin Γ.length, β ∉ (u j).freeIndVars)
    (i : Fin Γ.length) :
    (termTransformer c p u i).substInd t.liftClosed β =
      (termTransformer c (p.substProof t β ht)
        (fun j ↦
          let j0 : Fin Γ.length := ⟨j.val, by simpa using j.isLt⟩
          (u j0).castTy (by
            change counterEvidenceTy Γ[j.val] =
              counterEvidenceTy (Γ.map (fun C ↦ C.substInd t β))[j.val]
            rw [List.getElem_map]; exact (counterEvidenceTy_substInd Γ[j0] t β).symm))
        ⟨i.val, by simp⟩).castTy (by
          change evidenceTy (Γ.map (fun C ↦ C.substInd t β))[i.val] = evidenceTy Γ[i.val]
          rw [List.getElem_map]; exact evidenceTy_substInd Γ[i] t β) := by
  rw [termTransformer_substInd_general c p hreg t β ht u hu_eig i]
  have harg : substIndArgs t β u = fun j ↦
      let j0 : Fin Γ.length := ⟨j.val, by simpa using j.isLt⟩
      (u j0).castTy (by
        change counterEvidenceTy Γ[j.val] =
          counterEvidenceTy (Γ.map (fun C ↦ C.substInd t β))[j.val]
        rw [List.getElem_map]; exact (counterEvidenceTy_substInd Γ[j0] t β).symm) := by
    funext j
    simp only [substIndArgs_apply]
    rw [Term.substInd_not_mem (u ⟨j.val, by simpa using j.isLt⟩) t.liftClosed β (hu_β _)]
  rw [harg]

end Papers.arxiv_2603_14933
