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

public import Papers.arxiv_2603_14933.SubstLemma

/-!
# Soundness of the Functional Interpretation (Theorem 1)

This module formalizes Theorem 1 (`t:soundness`, `main.tex:1281-1285`) and Section 5
(`main.tex:1290-1626`) of Sebastian Enqvist-Pyk, *From Herbrand schemes to functional
interpretation* (`arXiv:2603.14933`):

- `soundness`: **Theorem 1** (`t:soundness`): for any regular proof `p : OneSidedProof L Γ` and
  closed counter-evidence arguments `u_i : ⟨Γ_i⟩`, the disjunction of winning formulas
  `⋁_i |Γ_i|^{F^p_i u}_{u_i}` is provable in `QF`.
- `soundness_regularized`: corollary for arbitrary (not necessarily pre-regularized) proofs via
  eigenvariable regularization.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Private `Qfs`, Disjunction, and `Conv` Helpers -/

private theorem convStep {Γ : List Ty} {U : Ty} {s t : Term L Γ U} (h : Step s t) : Conv s t :=
  Relation.EqvGen.rel _ _ h

private theorem convRefl {Γ : List Ty} {U : Ty} {s : Term L Γ U} : Conv s s :=
  Relation.EqvGen.refl s

private theorem convSymm {Γ : List Ty} {U : Ty} {s t : Term L Γ U} (h : Conv s t) : Conv t s :=
  Relation.EqvGen.symm _ _ h

private theorem convTrans {Γ : List Ty} {U : Ty} {r s t : Term L Γ U}
    (h₁ : Conv r s) (h₂ : Conv s t) : Conv r t :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

private theorem forall₂_ofFn {α : Type*} {R : α → α → Prop} :
    ∀ {n : ℕ} {f g : Fin n → α}, (∀ i, R (f i) (g i)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => .nil
  | _ + 1, f, g, h => by
      rw [List.ofFn_succ, List.ofFn_succ]
      exact .cons (h 0) (forall₂_ofFn fun i ↦ h i.succ)

private theorem Qfs.disj_ofFn_congr_equiv {n : ℕ} {f g : Fin n → QfProp L []}
    (h : ∀ i, Qfs.Equiv (f i) (g i)) :
    Qfs.Equiv (QfProp.disj (List.ofFn f)) (QfProp.disj (List.ofFn g)) :=
  Qfs.disj_equiv_of_forall₂ (forall₂_ofFn h)

private theorem Qfs.disj_ofFn_snoc {Γ : List (Formula L [])} {A : Formula L []}
    (f : Fin (Γ ++ [A]).length → QfProp L []) :
    Qfs.Equiv (QfProp.disj (List.ofFn f))
      ((QfProp.disj (List.ofFn fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩)).or
        (f (lastIdx Γ A))) := by
  have hlist : List.ofFn f =
      List.ofFn (fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩) ++ [f (lastIdx Γ A)] := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · have heq : k = Γ.length := by simp at hk₁; omega
      subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero]
  rw [hlist]
  exact Qfs.disj_append _ [f (lastIdx Γ A)]

private theorem Qfs.disj_ofFn_snoc2 {Γ : List (Formula L [])} {A : Formula L []}
    (f : Fin (Γ ++ [A, A]).length → QfProp L []) :
    Qfs.Equiv (QfProp.disj (List.ofFn f))
      (((QfProp.disj (List.ofFn fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩)).or
        (f ⟨Γ.length, by simp⟩)).or (f ⟨Γ.length + 1, by simp⟩)) := by
  have hlist : List.ofFn f =
      (List.ofFn (fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩) ++
        [f ⟨Γ.length, by simp⟩]) ++ [f ⟨Γ.length + 1, by simp⟩] := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
      List.length_singleton]
    split_ifs with h1 h2
    · rfl
    · have heq : k = Γ.length := by omega
      subst heq; simp
    · have heq : k = Γ.length + 1 := by simp at hk₁; omega
      subst heq; simp
  rw [hlist]
  refine Qfs.equiv_trans (Qfs.disj_append _ [f ⟨Γ.length + 1, by simp⟩]) ?_
  exact Qfs.equiv_or (Qfs.disj_append _ [f ⟨Γ.length, by simp⟩]) (Qfs.equiv_refl _)

private theorem Qfs.disj_ofFn_pair (f : Fin 2 → QfProp L []) :
    Qfs.Equiv (QfProp.disj (List.ofFn f)) ((f ⟨0, by omega⟩).or (f ⟨1, by omega⟩)) := by
  have hlist : List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn]
    match k with
    | 0 => rfl
    | 1 => rfl
  rw [hlist]; exact Qfs.equiv_refl _

private theorem Qfs.disj_ofFn_append3 {Γ Δ : List (Formula L [])} {C : Formula L []}
    (f : Fin (Γ ++ Δ ++ [C]).length → QfProp L []) :
    Qfs.Equiv (QfProp.disj (List.ofFn f))
      (((QfProp.disj (List.ofFn fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩)).or
        (QfProp.disj (List.ofFn fun j : Fin Δ.length ↦ f ⟨Γ.length + j.val, by simp; omega⟩))).or
        (f (lastIdx (Γ ++ Δ) C))) := by
  have hlist : List.ofFn f =
      (List.ofFn (fun j : Fin Γ.length ↦ f ⟨j.val, by simp; omega⟩) ++
        List.ofFn (fun j : Fin Δ.length ↦ f ⟨Γ.length + j.val, by simp; omega⟩)) ++
        [f (lastIdx (Γ ++ Δ) C)] := by
    refine List.ext_getElem (by simp [Nat.add_assoc]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; dsimp; omega
    · have heq : k = Γ.length + Δ.length := by simp at hk₁; omega
      subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero]
      congr 1; ext; simp
  rw [hlist]
  refine Qfs.equiv_trans (Qfs.disj_append _ [f (lastIdx (Γ ++ Δ) C)]) ?_
  exact Qfs.equiv_or (Qfs.disj_append _ _) (Qfs.equiv_refl _)

private theorem Qfs.or_left_of_imp {D A B : QfProp L []}
    (h1 : Qfs (D.or A)) (h2 : Qfs (A.imp B)) : Qfs (D.or B) :=
  Qfs.mp h2 (Qfs.mp h1 (Qfs.taut fun val ↦ by
    simp only [propEval_imp, propEval_or]
    cases propEval val D <;> cases propEval val A <;> cases propEval val B <;> rfl))

private theorem Qfs.or_right_of_left {D A : QfProp L []} (h : Qfs D) : Qfs (D.or A) :=
  Qfs.mp h (Qfs.taut fun val ↦ by
    simp only [propEval_imp, propEval_or]
    cases propEval val D <;> cases propEval val A <;> rfl)

private theorem Qfs.contr_elim {D W X Y : QfProp L []}
    (h : Qfs ((D.or W).or Y)) (hT : Qfs (W.imp (X.iff W))) (hF : Qfs (W.not.imp (X.iff Y))) :
    Qfs (D.or X) :=
  Qfs.mp hF (Qfs.mp hT (Qfs.mp h (Qfs.taut fun val ↦ by
    simp only [propEval_imp, propEval_iff, propEval_or, propEval_not]
    cases propEval val D <;> cases propEval val W <;>
      cases propEval val X <;> cases propEval val Y <;> rfl)))

private theorem Qfs.notOr_combine {D₁ D₂ X Y : QfProp L []}
    (h1 : Qfs (D₁.or X)) (h2 : Qfs (D₂.or Y)) : Qfs ((D₁.or D₂).or (X.and Y)) :=
  Qfs.mp h2 (Qfs.mp h1 (Qfs.taut fun val ↦ by
    simp only [propEval_imp, propEval_and, propEval_or]
    cases propEval val D₁ <;> cases propEval val D₂ <;>
      cases propEval val X <;> cases propEval val Y <;> rfl))

private theorem Qfs.equiv_not_or {A B : QfProp L []} :
    Qfs.Equiv (A.or B).not (A.not.and B.not) :=
  Qfs.taut fun val ↦ by
    simp only [propEval_iff, propEval_and, propEval_or, propEval_not]
    cases propEval val A <;> cases propEval val B <;> rfl

private theorem Qfs.equiv_not_not {A : QfProp L []} : Qfs.Equiv A.not.not A :=
  Qfs.taut fun val ↦ by
    simp only [propEval_iff, propEval_not]
    cases propEval val A <;> rfl

private theorem winForm_cast_eq {A B : Formula L []} (h : B = A)
    (u : Term L [] (evidenceTy B)) (v : Term L [] (counterEvidenceTy A)) :
    winForm A (u.castTy (by rw [h])) v = winForm B u (v.castTy (by rw [h])) := by
  cases h; rfl

private theorem lamConst_beta {U V : Ty} (t : Term L [] V) (w : Term L [] U) :
    Conv ((Term.lam (U := U) t.weaken).app w) t := by
  have h := convStep (Step.beta (U := U) t.weaken w)
  rwa [Term.subst0_weaken] at h

private theorem lamLast_beta {c : L.Constants} {Γ : List (Formula L [])} {A : Formula L []}
    (p : OneSidedProof L (Γ ++ [A]))
    (u : ∀ j : Fin Γ.length, Term L [] (counterEvidenceTy Γ[j]))
    (w : Term L [] (counterEvidenceTy A))
    (hw : ∀ α ∈ p.eigenVars, α ∉ w.freeIndVars) :
    Conv ((Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).app w)
      ((termTransformer c p (snocArgs u w) (lastIdx Γ A)).castTy
        (V := evidenceTy A) (by simp)) := by
  have hbeta := convStep (Step.beta
    ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp)) w)
  have heq : (((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp)).subst0 w) =
      (termTransformer c p (snocArgs u w) (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp) := by
    rw [Term.castTy_subst0, termTransformer_subst0 c p w hw]
    congr 1
    have hargs : (fun j ↦ (snocArgs (fun k ↦ (u k).weaken) (.bvar .vz) j).subst0 w) =
        snocArgs u w := by
      funext j
      rw [snocArgs_subst0]
      congr 1
      · funext k; exact Term.subst0_weaken (u k) w
    rw [hargs]
  rw [← heq]; exact hbeta

private theorem winForm_not_or_equiv (A B : Formula L [])
    (u : Term L [] (evidenceTy (A.or B).not))
    (v : Term L [] (counterEvidenceTy (A.or B).not)) :
    Qfs.Equiv (winForm (A.or B).not u v)
      ((winForm A.not ((u.app v).fst.app (v.app (u.app v)).fst) (v.app (u.app v)).fst).and
        (winForm B.not ((u.app v).snd.app (v.app (u.app v)).snd) (v.app (u.app v)).snd)) := by
  rw [winForm_not, winForm_or]
  exact Qfs.equiv_not_or

/-! ### Factored `notEx` and `notOr` Cases and Main Proof of Theorem 1 (`main.tex:1290-1626`) -/

private theorem soundness_notEx_last (A : Formula L [.iota])
    (v : Term L [] (counterEvidenceTy A.ex.not))
    (h : Term L [] (counterEvidenceTy A.ex))
    (vh : Term L [] (evidenceTy A.ex)) (hvh : vh = v.app h)
    (hlam_const : Conv ((Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).app v) h)
    (tlast : Term L [] (evidenceTy (A.subst0 vh.fst).not))
    (hh_beta : Conv (h.app vh)
      (tlast.castTy (by simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]))) :
    Qfs.Equiv
      (winForm (A.subst0 vh.fst).not tlast
        (vh.snd.castTy (by
          simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0])))
      (winForm A.ex.not (.lam h.weaken) v) := by
  subst hvh
  let vh : Term L [] (evidenceTy A.ex) := v.app h
  change Qfs.Equiv _ (winForm A.ex
    (v.app ((Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).app v))
    ((Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).app v)).not
  have hstep1 : Qfs.Equiv
      (winForm A.ex (v.app ((Term.lam h.weaken).app v)) ((Term.lam h.weaken).app v)).not
      (winForm A.ex vh h).not :=
    Qfs.equiv_not (winForm_equiv_of_conv A.ex (Conv.app convRefl hlam_const) hlam_const)
  refine Qfs.equiv_trans ?_ (Qfs.equiv_symm hstep1)
  rw [winForm_ex, winForm_not]
  refine Qfs.equiv_not ?_
  have hCE_sub : counterEvidenceTy (A.subst0 vh.fst).not = counterEvidenceTy A.not := by
    simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
  have hE_sub : evidenceTy (A.subst0 vh.fst).not = evidenceTy A.not := by
    simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
  have hvv : (vh.snd.castTy hCE_sub.symm).castTy hCE_sub = vh.snd :=
    (Term.castTy_castTy hCE_sub.symm hCE_sub vh.snd).trans (Term.castTy_rfl vh.snd)
  have h1 : (tlast.app (vh.snd.castTy hCE_sub.symm)).castTy
      (counterEvidenceTy_subst0 A vh.fst) = (tlast.castTy hE_sub).app vh.snd :=
    (Term.castTy_app hCE_sub (counterEvidenceTy_subst0 A vh.fst) hE_sub
      tlast (vh.snd.castTy hCE_sub.symm)).symm.trans (congrArg _ hvv)
  have h2 : (((vh.snd.castTy hCE_sub.symm).app
      (tlast.app (vh.snd.castTy hCE_sub.symm))).castTy (evidenceTy_subst0 A vh.fst)) =
      vh.snd.app ((tlast.castTy hE_sub).app vh.snd) :=
    (Term.castTy_app (counterEvidenceTy_subst0 A vh.fst)
      (evidenceTy_subst0 A vh.fst) hCE_sub (vh.snd.castTy hCE_sub.symm)
      (tlast.app (vh.snd.castTy hCE_sub.symm))).symm.trans
      (congr (congrArg Term.app hvv) h1)
  have hconv_u : Conv
      (((vh.snd.castTy hCE_sub.symm).app
        (tlast.app (vh.snd.castTy hCE_sub.symm))).castTy (evidenceTy_subst0 A vh.fst))
      (vh.snd.app ((h.app vh).app vh.snd)) :=
    Eq.mpr (congrArg (fun x ↦ Conv x _) h2)
      (Conv.app convRefl (Conv.app (convSymm hh_beta) convRefl))
  have hconv_v : Conv
      ((tlast.app (vh.snd.castTy hCE_sub.symm)).castTy (counterEvidenceTy_subst0 A vh.fst))
      ((h.app vh).app vh.snd) :=
    Eq.mpr (congrArg (fun x ↦ Conv x _) h1) (Conv.app (convSymm hh_beta) convRefl)
  refine winForm_subst0_equiv_of_conv A convRefl ?_ ?_
  · exact Eq.mpr (congrArg (fun x ↦ Conv _ x)
      ((Term.castTy_castTy _ _ _).trans (Term.castTy_rfl _))) hconv_u
  · exact Eq.mpr (congrArg (fun x ↦ Conv _ x)
      ((Term.castTy_castTy _ _ _).trans (Term.castTy_rfl _))) hconv_v

private theorem soundness_notEx_prefix (c : L.Constants)
    {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p0 : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not]))
    (u : ∀ i : Fin (Γ ++ [A.ex.not]).length, Term L [] (counterEvidenceTy (Γ ++ [A.ex.not])[i]))
    (hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not)
    (vh : Term L [] (evidenceTy A.ex))
    (hfst_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ vh.fst.freeIndVars)
    (hu0_α : ∀ j : Fin Γ.length, α ∉ (prefixArgs u j).freeIndVars)
    (j : Fin Γ.length)
    (hsubst_j : (termTransformer c p0 (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
        ⟨j.val, by simp; omega⟩).substInd vh.fst α =
      (termTransformer c (p0.substProof vh.fst α hfst_fv0)
        (substIndArgs vh.fst α (snocArgs (prefixArgs u) (vh.snd.castTy hCE)))
        ⟨j.val, by simp; omega⟩).castTy (by
          change evidenceTy ((Γ ++ [(A.subst0 (.fvar α)).not]).map
            (fun C ↦ C.substInd vh.fst α))[j.val] =
            evidenceTy (Γ ++ [(A.subst0 (.fvar α)).not])[j.val]
          rw [List.getElem_map]
          exact evidenceTy_substInd _ vh.fst α))
    (hpref_j : termTransformer c (.notEx A α hΓ hA p0) u ⟨j.val, by simp; omega⟩ =
      ((termTransformer c p0 (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
        ⟨j.val, by simp; omega⟩).substInd vh.fst α).castTy
        (by simp [List.getElem_append_left j.isLt])) :
    Qfs.Equiv
      (winForm (((Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd vh.fst α))[j.val]'(by
          simp; omega))
        (termTransformer c (p0.substProof vh.fst α hfst_fv0)
          (substIndArgs vh.fst α (snocArgs (prefixArgs u) (vh.snd.castTy hCE)))
          ⟨j.val, by simp; omega⟩)
        (substIndArgs vh.fst α (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
          ⟨j.val, by simp; omega⟩))
      (winForm (Γ ++ [A.ex.not])[(⟨j.val, by simp; omega⟩ : Fin (Γ ++ [A.ex.not]).length)]
        (termTransformer c (.notEx A α hΓ hA p0) u ⟨j.val, by simp; omega⟩)
        (u ⟨j.val, by simp; omega⟩)) := by
  have hget_j : ((Γ ++ [(A.subst0 (.fvar α)).not]).map
      (fun C ↦ C.substInd vh.fst α))[j.val]'(by simp; omega) = Γ[j.val] := by
    simp only [List.getElem_map, List.getElem_append_left j.isLt]
    exact Formula.substInd_not_mem Γ[j.val] vh.fst α (hΓ Γ[j.val] (List.getElem_mem j.isLt))
  have hEq_j : ((Γ ++ [(A.subst0 (.fvar α)).not]).map
      (fun C ↦ C.substInd vh.fst α))[j.val]'(by simp; omega) =
      (Γ ++ [A.ex.not])[(⟨j.val, by simp; omega⟩ : Fin (Γ ++ [A.ex.not]).length)] :=
    hget_j.trans (List.getElem_append_left j.isLt).symm
  have harg_j : substIndArgs vh.fst α (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
        ⟨j.val, by simp; omega⟩ =
      (u ⟨j.val, by simp; omega⟩).castTy (congrArg counterEvidenceTy hEq_j.symm) := by
    simp only [substIndArgs_apply, snocArgs_of_lt _ _ ⟨j.val, by simp; omega⟩ j.isLt,
      Term.castTy_substInd, prefixArgs_apply, Term.castTy_castTy]
    exact congrArg (Term.castTy _) (Term.substInd_not_mem _ _ α (by simpa using hu0_α j))
  refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
  have hty_j : evidenceTy ((Γ ++ [(A.subst0 (.fvar α)).not])[j.val]'(by simp; omega)) =
      evidenceTy (Γ ++ [A.ex.not])[(⟨j.val, by simp; omega⟩ : Fin (Γ ++ [A.ex.not]).length)] := by
    simp [Fin.getElem_fin, List.getElem_append_left j.isLt]
  have hterm : termTransformer c (.notEx A α hΓ hA p0) u ⟨j.val, by simp; omega⟩ =
      (termTransformer c (p0.substProof vh.fst α hfst_fv0)
        (substIndArgs vh.fst α (snocArgs (prefixArgs u) (vh.snd.castTy hCE)))
        ⟨j.val, by simp; omega⟩).castTy (congrArg evidenceTy hEq_j) :=
    hpref_j.trans
      ((congrArg (Term.castTy hty_j) hsubst_j).trans (Term.castTy_castTy _ _ _))
  exact (congrArg (fun x ↦ winForm _ x (u ⟨j.val, by simp; omega⟩)) hterm).trans
    ((winForm_cast_eq hEq_j _ (u ⟨j.val, by simp; omega⟩)).trans
      (congrArg (winForm _ _) harg_j.symm))

private theorem soundness_notEx_step (c : L.Constants)
    {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p0 : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not])) (hr0 : p0.IsRegular)
    (u : ∀ i : Fin (Γ ++ [A.ex.not]).length, Term L [] (counterEvidenceTy (Γ ++ [A.ex.not])[i]))
    (hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not)
    (hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not)
    (h : Term L [] (counterEvidenceTy A.ex))
    (vh : Term L [] (evidenceTy A.ex)) (hvh : vh = (lastArg u).app h)
    (hu0 : ∀ γ ∈ p0.eigenVars, ∀ j : Fin Γ.length, γ ∉ (prefixArgs u j).freeIndVars)
    (hu0_α : ∀ j : Fin Γ.length, α ∉ (prefixArgs u j).freeIndVars)
    (hvh_fv_α : α ∉ vh.freeIndVars)
    (hvh_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ vh.freeIndVars)
    (hlam_const : Conv ((Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).app (lastArg u)) h)
    (hbeta_raw : Conv (h.app vh)
      ((((termTransformer c p0 (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
        (lastIdx Γ (A.subst0 (.fvar α)).not)).substInd vh.fst α).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE))
    (hpref_eq : ∀ j : Fin Γ.length,
      termTransformer c (.notEx A α hΓ hA p0) u ⟨j.val, by simp; omega⟩ =
        ((termTransformer c p0 (snocArgs (prefixArgs u) (vh.snd.castTy hCE))
          ⟨j.val, by simp; omega⟩).substInd vh.fst α).castTy
          (by simp [List.getElem_append_left j.isLt]))
    (hlast_tm : termTransformer c (.notEx A α hΓ hA p0) u (lastIdx Γ A.ex.not) =
      (Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).castTy
        (by rw [show (Γ ++ [A.ex.not])[lastIdx Γ A.ex.not] = A.ex.not by simp]; rfl))
    (ih : ∀ {Δ : List (Formula L [])} (q : OneSidedProof L Δ),
      q.size ≤ p0.size → q.IsRegular →
      ∀ (w : ∀ i : Fin Δ.length, Term L [] (counterEvidenceTy Δ[i])),
        (∀ γ ∈ q.eigenVars, ∀ i : Fin Δ.length, γ ∉ (w i).freeIndVars) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin Δ.length ↦
          winForm Δ[i] (termTransformer c q w i) (w i)))) :
    Qfs (QfProp.disj (List.ofFn fun i : Fin (Γ ++ [A.ex.not]).length ↦
      winForm (Γ ++ [A.ex.not])[i] (termTransformer c (.notEx A α hΓ hA p0) u i) (u i))) := by
  let u0 := prefixArgs u
  let v := lastArg u
  have hfst_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ vh.fst.freeIndVars := hvh_fv0
  have hsnd_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ (vh.snd.castTy hCE).freeIndVars := fun γ hγ hm ↦
    hvh_fv0 γ hγ (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars hCE vh.snd)) hm)
  have hsnd_fv_α : α ∉ (vh.snd.castTy hCE).freeIndVars := fun hm ↦
    hvh_fv_α (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars hCE vh.snd)) hm)
  let pSub := p0.substProof vh.fst α hfst_fv0
  have hSub_sz : pSub.size ≤ p0.size := by rw [OneSidedProof.substProof_size]
  have hSub_reg : pSub.IsRegular := p0.substProof_isRegular hr0 vh.fst α hfst_fv0
  let args0 := snocArgs u0 (vh.snd.castTy hCE)
  let argsSub := substIndArgs vh.fst α args0
  have hargs0_fv0 : ∀ γ ∈ p0.eigenVars, ∀ j, γ ∉ (args0 j).freeIndVars :=
    fun γ hγ ↦ not_mem_biUnion_snocArgs (hu0 γ hγ) (hsnd_fv0 γ hγ)
  have hargs0_fv_α : ∀ j, α ∉ (args0 j).freeIndVars :=
    not_mem_biUnion_snocArgs hu0_α hsnd_fv_α
  have hargsSub_fv : ∀ γ ∈ pSub.eigenVars, ∀ j, γ ∉ (argsSub j).freeIndVars := by
    intro γ hγ j hmem
    rw [OneSidedProof.substProof_eigenVars] at hγ
    have hmem' : γ ∈ ((args0 ⟨j.val, by simpa using j.isLt⟩).substInd
        vh.fst.liftClosed α).freeIndVars :=
      Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) hmem
    rw [Term.substInd_not_mem _ _ α (hargs0_fv_α _)] at hmem'
    exact hargs0_fv0 γ hγ _ hmem'
  have hih := ih pSub hSub_sz hSub_reg argsSub hargsSub_fv
  have hih_snoc : Qfs ((QfProp.disj (List.ofFn fun j : Fin Γ.length ↦
      winForm (((Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd vh.fst α))[j.val]'(by
          simp; omega))
        (termTransformer c pSub argsSub ⟨j.val, by simp; omega⟩)
        (argsSub ⟨j.val, by simp; omega⟩))).or
      (winForm (((Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd vh.fst α))[
          Γ.length]'(by simp))
        (termTransformer c pSub argsSub ⟨Γ.length, by simp⟩)
        (argsSub ⟨Γ.length, by simp⟩))) := by
    have hlist : List.ofFn (fun j : Fin ((Γ ++ [(A.subst0 (.fvar α)).not]).map
          (fun C ↦ C.substInd vh.fst α)).length ↦
        winForm _ (termTransformer c pSub argsSub j) (argsSub j)) =
        List.ofFn (fun j : Fin Γ.length ↦
          winForm _ (termTransformer c pSub argsSub ⟨j.val, by simp; omega⟩)
            (argsSub ⟨j.val, by simp; omega⟩)) ++
        [winForm _ (termTransformer c pSub argsSub ⟨Γ.length, by simp⟩)
          (argsSub ⟨Γ.length, by simp⟩)] := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · rfl
      · have heq : k = Γ.length := by simp at hk₁; omega
        subst heq; simp
    exact Qfs.of_equiv_left (by rw [hlist]; exact Qfs.disj_append _ _) hih
  have hsubst_prop : ∀ j : Fin (Γ ++ [(A.subst0 (.fvar α)).not]).length,
      (termTransformer c p0 args0 j).substInd vh.fst α =
        (termTransformer c pSub argsSub ⟨j.val, by simpa using j.isLt⟩).castTy (by
          change evidenceTy ((Γ ++ [(A.subst0 (.fvar α)).not]).map
            (fun C ↦ C.substInd vh.fst α))[j.val] =
            evidenceTy (Γ ++ [(A.subst0 (.fvar α)).not])[j.val]
          rw [List.getElem_map]
          exact evidenceTy_substInd (Γ ++ [(A.subst0 (.fvar α)).not])[j] vh.fst α) := fun j ↦ by
    have h := termTransformer_substInd_general c p0 hr0 vh.fst α hfst_fv0 args0 hargs0_fv0 j
    rwa [Term.liftClosed_nil] at h
  let lastSub : Fin ((Γ ++ [(A.subst0 (.fvar α)).not]).map
      (fun C ↦ C.substInd vh.fst α)).length := ⟨Γ.length, by simp⟩
  have hsub_ty : evidenceTy ((Γ ++ [(A.subst0 (.fvar α)).not]).map
        (fun C ↦ C.substInd vh.fst α))[lastSub] =
      evidenceTy (Γ ++ [(A.subst0 (.fvar α)).not])[lastIdx Γ (A.subst0 (.fvar α)).not] := by
    simp only [Fin.getElem_fin, lastSub, List.getElem_map]
    exact evidenceTy_substInd _ vh.fst α
  have hh_beta : Conv (h.app vh)
      ((((termTransformer c pSub argsSub lastSub).castTy hsub_ty).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE) := by
    rw [hsubst_prop (lastIdx Γ (A.subst0 (.fvar α)).not)] at hbeta_raw
    exact hbeta_raw
  have hlast_eq : Qfs.Equiv
      (winForm (((Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd vh.fst α))[lastSub])
        (termTransformer c pSub argsSub lastSub)
        (argsSub lastSub))
      (winForm A.ex.not (.lam h.weaken) v) := by
    have hCE_sub : counterEvidenceTy (A.subst0 vh.fst).not = counterEvidenceTy A.not := by
      simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hE_sub : evidenceTy (A.subst0 vh.fst).not = evidenceTy A.not := by
      simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hget : ((Γ ++ [(A.subst0 (.fvar α)).not]).map
        (fun C ↦ C.substInd vh.fst α))[lastSub] = (A.subst0 vh.fst).not := by
      simp only [lastSub, Fin.getElem_fin, List.getElem_map, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_cons_zero, Formula.substInd_not,
        Formula.substInd_subst0_fvar A vh.fst α hA]
    let tlast : Term L [] (evidenceTy (A.subst0 vh.fst).not) :=
      (termTransformer c pSub argsSub lastSub).castTy (by rw [hget])
    have harg_last : argsSub lastSub =
        (vh.snd.castTy hCE_sub.symm).castTy (by rw [hget]) := by
      simp only [lastSub, argsSub, substIndArgs_apply, args0,
        snocArgs_of_ge _ _ ⟨Γ.length, by simp⟩ (lt_irrefl _), Term.castTy_substInd]
      have hnd : vh.snd.substInd vh.fst.liftClosed α = vh.snd :=
        Term.substInd_not_mem vh.snd vh.fst.liftClosed α hvh_fv_α
      exact (congrArg (Term.castTy _) (congrArg (Term.castTy _)
        ((Term.castTy_substInd hCE vh.snd vh.fst.liftClosed α).trans
          (congrArg (Term.castTy hCE) hnd)))).trans
        ((Term.castTy_castTy _ _ _).trans ((Term.castTy_castTy _ _ _).trans
          (Term.castTy_castTy _ _ _).symm))
    have hEq_lhs : winForm (((Γ ++ [(A.subst0 (.fvar α)).not]).map
        (fun C ↦ C.substInd vh.fst α))[lastSub])
        (termTransformer c pSub argsSub lastSub)
        (argsSub lastSub) =
        winForm (A.subst0 vh.fst).not tlast (vh.snd.castTy hCE_sub.symm) := by
      rw [harg_last]
      exact (winForm_cast_eq hget _ _).symm
    have hcast_eq : tlast.castTy hE_sub =
        ((((termTransformer c pSub argsSub lastSub).castTy hsub_ty).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE) := by
      simp only [tlast, Term.castTy_castTy]
    rw [hEq_lhs]
    exact soundness_notEx_last A v h vh hvh hlam_const tlast
      (Eq.mpr (congrArg (Conv (h.app vh)) hcast_eq) hh_beta)
  refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
  refine Qfs.of_equiv_left (Qfs.equiv_or
    (Qfs.disj_ofFn_congr_equiv fun j ↦
      soundness_notEx_prefix c A α hΓ hA p0 u hCE vh hfst_fv0 hu0_α j
        (hsubst_prop ⟨j.val, by simp; omega⟩) (hpref_eq j))
    ?_) hih_snoc
  have hlast : winForm (Γ ++ [A.ex.not])[lastIdx Γ A.ex.not]
      (termTransformer c (.notEx A α hΓ hA p0) u (lastIdx Γ A.ex.not))
      (u (lastIdx Γ A.ex.not)) =
      winForm A.ex.not (.lam h.weaken) v := by
    have hget : A.ex.not = (Γ ++ [A.ex.not])[lastIdx Γ A.ex.not] := by simp
    exact (congrArg (fun x ↦ winForm _ x (u (lastIdx Γ A.ex.not))) hlast_tm).trans
      (winForm_cast_eq hget (.lam h.weaken) (u (lastIdx Γ A.ex.not)))
  rw [hlast]; exact hlast_eq

private theorem soundness_notEx (c : L.Constants)
    {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p0 : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not]))
    (hreg : (OneSidedProof.notEx A α hΓ hA p0).IsRegular)
    (u : ∀ i : Fin (Γ ++ [A.ex.not]).length, Term L [] (counterEvidenceTy (Γ ++ [A.ex.not])[i]))
    (hu : ∀ γ ∈ (OneSidedProof.notEx A α hΓ hA p0).eigenVars,
      ∀ i : Fin (Γ ++ [A.ex.not]).length, γ ∉ (u i).freeIndVars)
    (ih : ∀ {Δ : List (Formula L [])} (q : OneSidedProof L Δ),
      q.size ≤ p0.size → q.IsRegular →
      ∀ (w : ∀ i : Fin Δ.length, Term L [] (counterEvidenceTy Δ[i])),
        (∀ γ ∈ q.eigenVars, ∀ i : Fin Δ.length, γ ∉ (w i).freeIndVars) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin Δ.length ↦
          winForm Δ[i] (termTransformer c q w i) (w i)))) :
    Qfs (QfProp.disj (List.ofFn fun i : Fin (Γ ++ [A.ex.not]).length ↦
      winForm (Γ ++ [A.ex.not])[i] (termTransformer c (.notEx A α hΓ hA p0) u i) (u i))) := by
  rcases hreg with ⟨hr0, _, _⟩
  have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
  let u0 := prefixArgs u
  let v := lastArg u
  have hu0 : ∀ γ ∈ p0.eigenVars, ∀ j : Fin Γ.length, γ ∉ (u0 j).freeIndVars :=
    fun γ hγ j ↦ by
      simpa [u0] using hu γ (Finset.mem_insert_of_mem hγ) ⟨j.val, by simp; omega⟩
  have hv : ∀ γ ∈ p0.eigenVars, γ ∉ v.freeIndVars := fun γ hγ ↦ by
    simpa [v] using hu γ (Finset.mem_insert_of_mem hγ) (lastIdx Γ A.ex.not)
  have hu0_α : ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars := fun j ↦ by
    simpa [u0] using hu α (Finset.mem_insert_self α _) ⟨j.val, by simp; omega⟩
  have hv_α : α ∉ v.freeIndVars := by
    simpa [v] using hu α (Finset.mem_insert_self α _) (lastIdx Γ A.ex.not)
  have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
    simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
  have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
    simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
  let y : Term L [evidenceTy A.ex] (evidenceTy A.ex) := .bvar .vz
  let body : Term L [evidenceTy A.ex] (evidenceTy A.not) :=
    ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (y.snd.castTy hCE))
      (lastIdx Γ (A.subst0 (.fvar α)).not)).castTy
      (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE
  let h : Term L [] (counterEvidenceTy A.ex) := .lam (body.substInd y.fst α)
  let vh : Term L [] (evidenceTy A.ex) := v.app h
  have hh_fv_α : α ∉ h.freeIndVars := by
    intro hmem
    rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset _ _ α hmem) with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact Finset.notMem_empty α h2
  have hh_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ h.freeIndVars := by
    intro γ hγ hmem
    rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset _ _ α hmem) with h1 | h2
    · have h1' : γ ∈ (termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (y.snd.castTy hCE))
          (lastIdx Γ (A.subst0 (.fvar α)).not)).freeIndVars :=
        Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _))
          (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) (Finset.mem_erase.mp h1).2)
      rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p0 _ _ h1')
        with hp | hu'
      · exact Finset.disjoint_left.mp hdisj0 hγ hp
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
        · rw [Finset.mem_biUnion] at ha
          rcases ha with ⟨j, _, hj⟩
          rw [Term.freeIndVars_weaken] at hj
          exact hu0 γ hγ j hj
        · exact Finset.notMem_empty γ
            (Eq.mp (congrArg (γ ∈ ·) (Term.castTy_freeIndVars _ _)) hb)
    · exact Finset.notMem_empty γ h2
  have hvh_fv_α : α ∉ vh.freeIndVars := fun hmem ↦
    (Finset.mem_union.mp hmem).elim hv_α hh_fv_α
  have hvh_fv0 : ∀ γ ∈ p0.eigenVars, γ ∉ vh.freeIndVars := fun γ hγ hmem ↦
    (Finset.mem_union.mp hmem).elim (hv γ hγ) (hh_fv0 γ hγ)
  have hbody_sub : (body.substInd y.fst α).subst0 vh =
      (((termTransformer c p0 (snocArgs u0 (vh.snd.castTy hCE))
        (lastIdx Γ (A.subst0 (.fvar α)).not)).substInd vh.fst α).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE := by
    rw [Term.subst0_substInd body vh y.fst α hvh_fv_α]
    have hy1 : y.fst.subst0 vh = vh.fst := rfl
    rw [hy1]
    have hbody0 : body.subst0 vh =
        ((termTransformer c p0 (snocArgs u0 (vh.snd.castTy hCE))
          (lastIdx Γ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE := by
      simp only [body, Term.castTy_subst0]
      rw [termTransformer_subst0 c p0 vh hvh_fv0]
      congr 2
      have hargs : (fun j ↦ (snocArgs (fun k ↦ (u0 k).weaken) (y.snd.castTy hCE) j).subst0
          vh) = snocArgs u0 (vh.snd.castTy hCE) := by
        funext j
        rw [snocArgs_subst0]
        congr 1
        · funext k; exact Term.subst0_weaken (u0 k) vh
        · exact Term.castTy_subst0 hCE y.snd vh
      rw [hargs]
    rw [hbody0, Term.castTy_substInd, Term.castTy_substInd]
  have hbeta_raw : Conv (h.app vh)
      ((((termTransformer c p0 (snocArgs u0 (vh.snd.castTy hCE))
        (lastIdx Γ (A.subst0 (.fvar α)).not)).substInd vh.fst α).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE) := by
    have hb := convStep (Step.beta (body.substInd y.fst α) vh)
    rwa [hbody_sub] at hb
  exact soundness_notEx_step c A α hΓ hA p0 hr0 u hCE hE h vh rfl hu0 hu0_α hvh_fv_α hvh_fv0
    (lamConst_beta h v) hbeta_raw
    (fun j ↦ by simp only [termTransformer_notEx, j.isLt, ↓reduceDIte]; rfl)
    (by simp only [termTransformer_notEx, lt_self_iff_false, ↓reduceDIte]; rfl) ih

private theorem soundness_notOr (c : L.Constants)
    {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p1 : OneSidedProof L (Γ ++ [A.not])) (p2 : OneSidedProof L (Δ ++ [B.not]))
    (hreg : (OneSidedProof.notOr A B p1 p2).IsRegular)
    (u : ∀ i : Fin (Γ ++ Δ ++ [(A.or B).not]).length,
      Term L [] (counterEvidenceTy (Γ ++ Δ ++ [(A.or B).not])[i]))
    (hu : ∀ α ∈ (OneSidedProof.notOr A B p1 p2).eigenVars,
      ∀ i : Fin (Γ ++ Δ ++ [(A.or B).not]).length, α ∉ (u i).freeIndVars)
    (ih1 : p1.IsRegular →
      ∀ (w : ∀ i : Fin (Γ ++ [A.not]).length, Term L [] (counterEvidenceTy (Γ ++ [A.not])[i])),
        (∀ α ∈ p1.eigenVars, ∀ i : Fin (Γ ++ [A.not]).length, α ∉ (w i).freeIndVars) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin (Γ ++ [A.not]).length ↦
          winForm (Γ ++ [A.not])[i] (termTransformer c p1 w i) (w i))))
    (ih2 : p2.IsRegular →
      ∀ (w : ∀ i : Fin (Δ ++ [B.not]).length, Term L [] (counterEvidenceTy (Δ ++ [B.not])[i])),
        (∀ α ∈ p2.eigenVars, ∀ i : Fin (Δ ++ [B.not]).length, α ∉ (w i).freeIndVars) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin (Δ ++ [B.not]).length ↦
          winForm (Δ ++ [B.not])[i] (termTransformer c p2 w i) (w i)))) :
    Qfs (QfProp.disj (List.ofFn fun i : Fin (Γ ++ Δ ++ [(A.or B).not]).length ↦
      winForm (Γ ++ Δ ++ [(A.or B).not])[i]
        (termTransformer c (.notOr A B p1 p2) u i) (u i))) := by
  rcases hreg with ⟨hr1, hr2, _, hd1, hd2⟩
  have hdisj1 := p1.disjoint_eigenVars_freeVars hr1
  have hdisj2 := p2.disjoint_eigenVars_freeVars hr2
  let u1 := left3Args u
  let u2 := mid3Args u
  let w := last3Arg u
  have hu1 : ∀ α ∈ p1.eigenVars, ∀ j : Fin Γ.length, α ∉ (u1 j).freeIndVars :=
    fun α hα j ↦ by
      simpa [u1] using
        hu α (Finset.mem_union_left _ hα) ⟨j.val, by simp; omega⟩
  have hu2 : ∀ α ∈ p2.eigenVars, ∀ j : Fin Δ.length, α ∉ (u2 j).freeIndVars :=
    fun α hα j ↦ by
      simpa [u2] using
        hu α (Finset.mem_union_right _ hα) ⟨Γ.length + j.val, by simp; omega⟩
  let q1 : Term L [] (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
    .lam ((termTransformer c p1 (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz))
      (lastIdx Γ A.not)).castTy (V := evidenceTy A.not) (by simp))
  let q2 : Term L [] (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
    .lam ((termTransformer c p2 (snocArgs (fun j ↦ (u2 j).weaken) (.bvar .vz))
      (lastIdx Δ B.not)).castTy (V := evidenceTy B.not) (by simp))
  let q : Term L [] (evidenceTy (A.or B).not) := .lam (.pair q1.weaken q2.weaken)
  let r1 : Term L [] (counterEvidenceTy A.not) := (w.app (q.app w)).fst
  let r2 : Term L [] (counterEvidenceTy B.not) := (w.app (q.app w)).snd
  have hq_fv1 : ∀ α ∈ p1.eigenVars, α ∉ q.freeIndVars := by
    intro α hα hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact lamLast_not_mem_freeIndVars p1 u1 (Finset.disjoint_left.mp hdisj1 hα) (hu1 α hα)
        (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h1)
    · exact lamLast_not_mem_freeIndVars p2 u2
        (fun hp ↦ Finset.disjoint_left.mp hd1 hα
          (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
        (fun j hj ↦ hu α (Finset.mem_union_left _ hα) ⟨Γ.length + j.val, by simp; omega⟩
          (by simpa [u2] using hj))
        (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h2)
  have hq_fv2 : ∀ α ∈ p2.eigenVars, α ∉ q.freeIndVars := by
    intro α hα hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact lamLast_not_mem_freeIndVars p1 u1
        (fun hp ↦ Finset.disjoint_left.mp hd2 hα
          (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
        (fun j hj ↦ hu α (Finset.mem_union_right _ hα) ⟨j.val, by simp; omega⟩
          (by simpa [u1] using hj))
        (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h1)
    · exact lamLast_not_mem_freeIndVars p2 u2 (Finset.disjoint_left.mp hdisj2 hα) (hu2 α hα)
        (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_weaken _)) h2)
  have hr1_fv : ∀ α ∈ p1.eigenVars, α ∉ r1.freeIndVars := by
    intro α hα hmem
    rcases Finset.mem_union.mp hmem with hw | h2
    · exact hu α (Finset.mem_union_left _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
        (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
    · rcases Finset.mem_union.mp h2 with hq | hw
      · exact hq_fv1 α hα hq
      · exact hu α (Finset.mem_union_left _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
          (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
  have hr2_fv : ∀ α ∈ p2.eigenVars, α ∉ r2.freeIndVars := by
    intro α hα hmem
    rcases Finset.mem_union.mp hmem with hw | h2
    · exact hu α (Finset.mem_union_right _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
        (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
    · rcases Finset.mem_union.mp h2 with hq | hw
      · exact hq_fv2 α hα hq
      · exact hu α (Finset.mem_union_right _ hα) (lastIdx (Γ ++ Δ) (A.or B).not)
          (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hw)
  have hih1 := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
    (ih1 hr1 (snocArgs u1 r1)
      (fun α hα ↦ not_mem_biUnion_snocArgs (hu1 α hα) (hr1_fv α hα)))
  have hih2 := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
    (ih2 hr2 (snocArgs u2 r2)
      (fun α hα ↦ not_mem_biUnion_snocArgs (hu2 α hα) (hr2_fv α hα)))
  have hlast1 : winForm (Γ ++ [A.not])[lastIdx Γ A.not]
      (termTransformer c p1 (snocArgs u1 r1) (lastIdx Γ A.not))
      (snocArgs u1 r1 (lastIdx Γ A.not)) =
      winForm A.not ((termTransformer c p1 (snocArgs u1 r1) (lastIdx Γ A.not)).castTy
        (V := evidenceTy A.not) (by simp)) r1 := by
    have hs : snocArgs u1 r1 (lastIdx Γ A.not) = r1.castTy (by simp) := by simp
    rw [hs]
    exact (winForm_cast_eq (by simp) _ _).symm
  have hlast2 : winForm (Δ ++ [B.not])[lastIdx Δ B.not]
      (termTransformer c p2 (snocArgs u2 r2) (lastIdx Δ B.not))
      (snocArgs u2 r2 (lastIdx Δ B.not)) =
      winForm B.not ((termTransformer c p2 (snocArgs u2 r2) (lastIdx Δ B.not)).castTy
        (V := evidenceTy B.not) (by simp)) r2 := by
    have hs : snocArgs u2 r2 (lastIdx Δ B.not) = r2.castTy (by simp) := by simp
    rw [hs]
    exact (winForm_cast_eq (by simp) _ _).symm
  rw [hlast1] at hih1
  rw [hlast2] at hih2
  have hcomb := Qfs.notOr_combine hih1 hih2
  have hqw : Conv (q.app w) (.pair q1 q2) := lamConst_beta (.pair q1 q2) w
  have hbeta1 : Conv ((q.app w).fst.app r1)
      ((termTransformer c p1 (snocArgs u1 r1) (lastIdx Γ A.not)).castTy
        (V := evidenceTy A.not) (by simp)) :=
    convTrans (Conv.app (convTrans (Conv.fst hqw) (convStep (Step.fstPair q1 q2))) convRefl)
      (lamLast_beta p1 u1 r1 hr1_fv)
  have hbeta2 : Conv ((q.app w).snd.app r2)
      ((termTransformer c p2 (snocArgs u2 r2) (lastIdx Δ B.not)).castTy
        (V := evidenceTy B.not) (by simp)) :=
    convTrans (Conv.app (convTrans (Conv.snd hqw) (convStep (Step.sndPair q1 q2))) convRefl)
      (lamLast_beta p2 u2 r2 hr2_fv)
  have hlast_eq : Qfs.Equiv
      ((winForm A.not ((termTransformer c p1 (snocArgs u1 r1) (lastIdx Γ A.not)).castTy
        (V := evidenceTy A.not) (by simp)) r1).and
      (winForm B.not ((termTransformer c p2 (snocArgs u2 r2) (lastIdx Δ B.not)).castTy
        (V := evidenceTy B.not) (by simp)) r2))
      (winForm (A.or B).not q w) :=
    Qfs.equiv_trans
      (Qfs.equiv_and
        (winForm_equiv_of_conv A.not (convSymm hbeta1) convRefl)
        (winForm_equiv_of_conv B.not (convSymm hbeta2) convRefl))
      (Qfs.equiv_symm (winForm_not_or_equiv A B q w))
  refine Qfs.of_equiv_right (Qfs.disj_ofFn_append3 _) ?_
  refine Qfs.of_equiv_left (Qfs.equiv_or
    (Qfs.equiv_or
      (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_)
      (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_))
    ?_) hcomb
  · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
    simp only [termTransformer_notOr, j.isLt, ↓reduceDIte]
    have hs : snocArgs u1 r1 ⟨j.val, by simp; omega⟩ =
        (u ⟨j.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left j.isLt]) := by
      simp [u1, left3Args_apply, leftArgs_apply, prefixArgs_apply, j.isLt]
    rw [hs]
    exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
  · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
    have hnot : ¬ Γ.length + j.val < Γ.length := by omega
    have hlt2 : Γ.length + j.val < Γ.length + Δ.length := by omega
    simp only [termTransformer_notOr, hnot, hlt2, ↓reduceDIte]
    have hs : snocArgs u2 r2 ⟨j.val, by simp; omega⟩ =
        (u ⟨Γ.length + j.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left j.isLt,
            List.getElem_append_right (Nat.le_add_right _ _)]) := by
      simp [u2, mid3Args_apply, rightArgs_apply, prefixArgs_apply, j.isLt]
    rw [hs]
    have hidx : (⟨Γ.length + j.val - Γ.length, by simp; omega⟩ :
        Fin (Δ ++ [B.not]).length) = ⟨j.val, by simp; omega⟩ := by
      ext; simp
    have hcast : ∀ (idx : Fin (Δ ++ [B.not]).length)
        (hidx' : idx = ⟨j.val, by simp; omega⟩),
        winForm (Γ ++ Δ ++ [(A.or B).not])[(⟨Γ.length + j.val, by simp; omega⟩ :
            Fin (Γ ++ Δ ++ [(A.or B).not]).length)]
          ((termTransformer c p2 (snocArgs u2 r2) idx).castTy
            (by rw [hidx']; simp [Fin.getElem_fin,
              List.getElem_append_right (Nat.le_add_right _ _),
              List.getElem_append_left j.isLt]))
          (u ⟨Γ.length + j.val, by simp; omega⟩) =
        winForm ((Δ ++ [B.not])[j.val]'(by simp; omega))
          (termTransformer c p2 (snocArgs u2 r2) ⟨j.val, by simp; omega⟩)
          ((u ⟨Γ.length + j.val, by simp; omega⟩).castTy
            (by simp [List.getElem_append_left j.isLt,
              List.getElem_append_right (Nat.le_add_right _ _)])) := by
      rintro idx rfl
      exact winForm_cast_eq
        (by simp [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_left j.isLt]) _ _
    exact hcast _ hidx
  · have hlast : winForm (Γ ++ Δ ++ [(A.or B).not])[lastIdx (Γ ++ Δ) (A.or B).not]
        (termTransformer c (.notOr A B p1 p2) u (lastIdx (Γ ++ Δ) (A.or B).not))
        (u (lastIdx (Γ ++ Δ) (A.or B).not)) = winForm (A.or B).not q w := by
      have hn1 : ¬ (Γ ++ Δ).length < Γ.length := by simp
      have hn2 : ¬ (Γ ++ Δ).length < Γ.length + Δ.length := by simp
      have hget : (A.or B).not =
          (Γ ++ Δ ++ [(A.or B).not])[lastIdx (Γ ++ Δ) (A.or B).not] := by
        simp
      simp only [termTransformer_notOr, hn1, hn2, ↓reduceDIte]
      exact winForm_cast_eq hget q (u (lastIdx (Γ ++ Δ) (A.or B).not))
    rw [hlast]; exact hlast_eq

private theorem soundness_aux (c : L.Constants) :
    ∀ n : ℕ, ∀ {Γ : List (Formula L [])} (p : OneSidedProof L Γ),
      p.size ≤ n → p.IsRegular →
      ∀ (u : ∀ i : Fin Γ.length, Term L [] (counterEvidenceTy Γ[i])),
        (∀ α ∈ p.eigenVars, ∀ i : Fin Γ.length, α ∉ (u i).freeIndVars) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin Γ.length ↦
          winForm Γ[i] (termTransformer c p u i) (u i))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ p hsize hreg u hu
    cases p with
    | lem A =>
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_pair _) ?_
      let u0 : Term L [] (counterEvidenceTy A.not) := (u ⟨0, by simp⟩).castTy rfl
      let u1 : Term L [] (counterEvidenceTy A) := (u ⟨1, by simp⟩).castTy rfl
      change Qfs ((winForm A (u0.app ((Term.lam (U := counterEvidenceTy A.not) u1.weaken).app u0))
        ((Term.lam (U := counterEvidenceTy A.not) u1.weaken).app u0)).not.or
        (winForm A (u0.app u1) u1))
      have hconv : Conv ((Term.lam (U := counterEvidenceTy A.not) u1.weaken).app u0) u1 :=
        lamConst_beta u1 u0
      have heq0 : Qfs.Equiv
          (winForm A (u0.app ((Term.lam u1.weaken).app u0)) ((Term.lam u1.weaken).app u0)).not
          (winForm A (u0.app u1) u1).not :=
        Qfs.equiv_not (winForm_equiv_of_conv A (Conv.app convRefl hconv) hconv)
      refine Qfs.of_equiv_right (Qfs.equiv_or heq0 (Qfs.equiv_refl _)) ?_
      exact Qfs.taut fun val ↦ by
        simp only [propEval_or, propEval_not]
        cases propEval val (winForm A (u0.app u1) u1) <;> rfl
    | @weak Γ A p0 =>
      rcases hreg with ⟨hr0, _⟩
      have hsz : p0.size < n := by simp at hsize; omega
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (prefixArgs u j).freeIndVars :=
        fun α hα j ↦ by simpa using hu α hα ⟨j.val, by simp; omega⟩
      have hih := ih p0.size hsz p0 (le_refl _) hr0 (prefixArgs u) hu0
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.or_right_of_left ?_
      refine Qfs.of_equiv_left (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) hih
      refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
      simp only [termTransformer_weak, j.isLt, ↓reduceDIte]
      exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
    | @cut Γ Δ A p1 p2 =>
      rcases hreg with ⟨hr1, hr2, _, hd1, hd2⟩
      have hsz1 : p1.size < n := by simp at hsize; omega
      have hsz2 : p2.size < n := by simp at hsize; omega
      have hdisj1 := p1.disjoint_eigenVars_freeVars hr1
      let u1 := leftArgs u
      let u2 := rightArgs u
      have hu1 : ∀ α ∈ p1.eigenVars, ∀ j : Fin Γ.length, α ∉ (u1 j).freeIndVars :=
        fun α hα j ↦ by
          simpa [u1] using hu α (Finset.mem_union_left _ hα) ⟨j.val, by simp; omega⟩
      have hu2 : ∀ α ∈ p2.eigenVars, ∀ j : Fin Δ.length, α ∉ (u2 j).freeIndVars :=
        fun α hα j ↦ by
          simpa [u2] using
            hu α (Finset.mem_union_right _ hα) ⟨Γ.length + j.val, by simp⟩
      let h : Term L [] (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p1 (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz))
          (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
      let p2Last : Term L [] (evidenceTy A.not) :=
        (termTransformer c p2 (snocArgs u2 h) (lastIdx Δ A.not)).castTy
          (V := evidenceTy A.not) (by simp)
      have hh_fv1 : ∀ α ∈ p1.eigenVars, α ∉ h.freeIndVars := fun α hα ↦
        lamLast_not_mem_freeIndVars p1 u1 (Finset.disjoint_left.mp hdisj1 hα) (hu1 α hα)
      have hh_fv2 : ∀ α ∈ p2.eigenVars, α ∉ h.freeIndVars := fun α hα ↦
        lamLast_not_mem_freeIndVars p1 u1
          (fun hp ↦ Finset.disjoint_left.mp hd2 hα (Finset.mem_union_left _ hp))
          (fun j hj ↦ hu α (Finset.mem_union_right _ hα) ⟨j.val, by simp; omega⟩
            (by simpa [u1] using hj))
      have hp2h_fv1 : ∀ α ∈ p1.eigenVars, α ∉ (p2Last.app h).freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h2 | h1
        · have h2' : α ∈ (termTransformer c p2 (snocArgs u2 h)
              (lastIdx Δ A.not)).freeIndVars :=
            Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) h2
          rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p2 _ _ h2')
            with hp | hu'
          · exact Finset.disjoint_left.mp hd1 hα (Finset.mem_union_left _ hp)
          · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
            · rw [Finset.mem_biUnion] at ha
              rcases ha with ⟨j, _, hj⟩
              exact hu α (Finset.mem_union_left _ hα) ⟨Γ.length + j.val, by simp⟩
                (by simpa [u2] using hj)
            · exact hh_fv1 α hα hb
        · exact hh_fv1 α hα h1
      have hih1 := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p1.size hsz1 p1 (le_refl _) hr1 (snocArgs u1 (p2Last.app h))
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu1 α hα) (hp2h_fv1 α hα)))
      have hih2 := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p2.size hsz2 p2 (le_refl _) hr2 (snocArgs u2 h)
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu2 α hα) (hh_fv2 α hα)))
      have hlast1 : winForm (Γ ++ [A])[lastIdx Γ A]
          (termTransformer c p1 (snocArgs u1 (p2Last.app h)) (lastIdx Γ A))
          (snocArgs u1 (p2Last.app h) (lastIdx Γ A)) =
          winForm A ((termTransformer c p1 (snocArgs u1 (p2Last.app h)) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) (p2Last.app h) := by
        have hs : snocArgs u1 (p2Last.app h) (lastIdx Γ A) =
            (p2Last.app h).castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      have hlast2 : winForm (Δ ++ [A.not])[lastIdx Δ A.not]
          (termTransformer c p2 (snocArgs u2 h) (lastIdx Δ A.not))
          (snocArgs u2 h (lastIdx Δ A.not)) =
          winForm A.not p2Last h := by
        have hs : snocArgs u2 h (lastIdx Δ A.not) = h.castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      rw [hlast1] at hih1
      rw [hlast2, winForm_not] at hih2
      have hbeta : Conv (h.app (p2Last.app h))
          ((termTransformer c p1 (snocArgs u1 (p2Last.app h)) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) :=
        lamLast_beta p1 u1 (p2Last.app h) hp2h_fv1
      have hcut2 : Qfs ((QfProp.disj (List.ofFn fun j : Fin Δ.length ↦
          winForm ((Δ ++ [A.not])[j.val]'(by simp; omega))
            (termTransformer c p2 (snocArgs u2 h) ⟨j.val, by simp; omega⟩)
            (snocArgs u2 h ⟨j.val, by simp; omega⟩))).or
          (winForm A ((termTransformer c p1 (snocArgs u1 (p2Last.app h)) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) (p2Last.app h)).not) :=
        Qfs.of_equiv_left
          (Qfs.equiv_or (Qfs.equiv_refl _)
            (Qfs.equiv_not (winForm_equiv_of_conv A hbeta convRefl))) hih2
      have hcut := Qfs.propositional_cut hih1 hcut2
      have hsplit : Qfs.Equiv
          (QfProp.disj (List.ofFn fun i : Fin (Γ ++ Δ).length ↦
            winForm (Γ ++ Δ)[i] (termTransformer c (.cut A p1 p2) u i) (u i)))
          ((QfProp.disj (List.ofFn fun j : Fin Γ.length ↦
            winForm ((Γ ++ Δ)[j.val]'(by simp; omega))
              (termTransformer c (.cut A p1 p2) u ⟨j.val, by simp; omega⟩)
              (u ⟨j.val, by simp; omega⟩))).or
            (QfProp.disj (List.ofFn fun j : Fin Δ.length ↦
              winForm ((Γ ++ Δ)[Γ.length + j.val]'(by simp))
                (termTransformer c (.cut A p1 p2) u ⟨Γ.length + j.val, by simp⟩)
                (u ⟨Γ.length + j.val, by simp⟩)))) := by
        have hlist : List.ofFn (fun i : Fin (Γ ++ Δ).length ↦
            winForm (Γ ++ Δ)[i] (termTransformer c (.cut A p1 p2) u i) (u i)) =
            List.ofFn (fun j : Fin Γ.length ↦
              winForm ((Γ ++ Δ)[j.val]'(by simp; omega))
                (termTransformer c (.cut A p1 p2) u ⟨j.val, by simp; omega⟩)
                (u ⟨j.val, by simp; omega⟩)) ++
            List.ofFn (fun j : Fin Δ.length ↦
              winForm ((Γ ++ Δ)[Γ.length + j.val]'(by simp))
                (termTransformer c (.cut A p1 p2) u ⟨Γ.length + j.val, by simp⟩)
                (u ⟨Γ.length + j.val, by simp⟩)) := by
          refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · rfl
          · have haux : ∀ (m : ℕ) (hm₁ : m < (Γ ++ Δ).length) (hm₂ : k < (Γ ++ Δ).length),
                m = k →
                winForm (Γ ++ Δ)[(⟨k, hm₂⟩ : Fin _)] (termTransformer c (.cut A p1 p2) u ⟨k, hm₂⟩)
                  (u ⟨k, hm₂⟩) =
                winForm ((Γ ++ Δ)[m]'hm₁) (termTransformer c (.cut A p1 p2) u ⟨m, hm₁⟩)
                  (u ⟨m, hm₁⟩) := by
              rintro m _ _ rfl; rfl
            exact haux (Γ.length + (k - Γ.length)) _ _ (by omega)
        rw [hlist]; exact Qfs.disj_append _ _
      refine Qfs.of_equiv_right hsplit ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_)
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_)) hcut
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_cut, j.isLt, ↓reduceDIte]
        have hs : snocArgs u1 (p2Last.app h) ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left j.isLt]) := by
          simp [u1, leftArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        have hnot : ¬ Γ.length + j.val < Γ.length := by omega
        simp only [termTransformer_cut, hnot, ↓reduceDIte]
        have hs : snocArgs u2 h ⟨j.val, by simp; omega⟩ =
            (u ⟨Γ.length + j.val, by simp⟩).castTy
              (by simp [List.getElem_append_right (Nat.le_add_right _ _),
                List.getElem_append_left j.isLt]) := by
          simp [u2, rightArgs_apply, j.isLt]
        rw [hs]
        have hidx : (⟨Γ.length + j.val - Γ.length, by simp; omega⟩ :
            Fin (Δ ++ [A.not]).length) = ⟨j.val, by simp; omega⟩ := by
          ext; simp
        have hcast : ∀ (idx : Fin (Δ ++ [A.not]).length)
            (hidx' : idx = ⟨j.val, by simp; omega⟩),
            winForm (Γ ++ Δ)[(⟨Γ.length + j.val, by simp⟩ : Fin _)]
              ((termTransformer c p2 (snocArgs u2 h) idx).castTy
                (by rw [hidx']; simp [Fin.getElem_fin,
                  List.getElem_append_right (Nat.le_add_right _ _),
                  List.getElem_append_left j.isLt]))
              (u ⟨Γ.length + j.val, by simp⟩) =
            winForm ((Δ ++ [A.not])[j.val]'(by simp; omega))
              (termTransformer c p2 (snocArgs u2 h) ⟨j.val, by simp; omega⟩)
              ((u ⟨Γ.length + j.val, by simp⟩).castTy
                (by simp [List.getElem_append_right (Nat.le_add_right _ _),
                  List.getElem_append_left j.isLt])) := by
          rintro idx rfl
          exact winForm_cast_eq
            (by simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem_append_left j.isLt]) _ _
        exact hcast _ hidx
    | @contr Γ A p0 =>
      rcases hreg with ⟨hr0, _⟩
      have hsz : p0.size < n := by simp at hsize; omega
      let u0 := prefixArgs u
      let v := lastArg u
      let args := snoc2Args u0 v v
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα ⟨j.val, by simp; omega⟩
      have hv : ∀ α ∈ p0.eigenVars, α ∉ v.freeIndVars :=
        fun α hα ↦ by simpa [v] using hu α hα (lastIdx Γ A)
      have hih := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc2 _)
        (ih p0.size hsz p0 (le_refl _) hr0 args
          (fun α hα ↦ not_mem_biUnion_snoc2Args (hu0 α hα) (hv α hα) (hv α hα)))
      let a1 : Term L [] (evidenceTy A) :=
        (termTransformer c p0 args ⟨Γ.length, by simp⟩).castTy (V := evidenceTy A) (by simp)
      let a2 : Term L [] (evidenceTy A) :=
        (termTransformer c p0 args ⟨Γ.length + 1, by simp⟩).castTy (V := evidenceTy A) (by simp)
      let W := winForm A a1 v
      have h1_eq : winForm (Γ ++ [A, A])[(⟨Γ.length, by simp⟩ : Fin _)]
          (termTransformer c p0 args ⟨Γ.length, by simp⟩) (args ⟨Γ.length, by simp⟩) = W := by
        have hs : args ⟨Γ.length, by simp⟩ = v.castTy (by simp) := by simp [args]
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      have h2_eq : winForm (Γ ++ [A, A])[(⟨Γ.length + 1, by simp⟩ : Fin _)]
          (termTransformer c p0 args ⟨Γ.length + 1, by simp⟩)
          (args ⟨Γ.length + 1, by simp⟩) = winForm A a2 v := by
        have hs : args ⟨Γ.length + 1, by simp⟩ =
            v.castTy (by simp [Nat.add_sub_cancel_left]) := by
          simp [args]
        rw [hs]
        exact (winForm_cast_eq (by simp [Nat.add_sub_cancel_left]) _ _).symm
      rw [h1_eq, h2_eq] at hih
      let B : QfProp L [evidenceTy A] := winForm A (.bvar .vz) v.weaken
      have hB_sub : ∀ s : Term L [] (evidenceTy A), B.subst0 s = winForm A s v := fun s ↦ by
        simp only [B, winForm_subst0_env, Term.subst0_weaken]; rfl
      have hT : Qfs (W.imp ((winForm A (.ite W a1 a2) v).iff W)) := by
        have h := Qfs.ite_true_iff W B a1 a2
        rwa [hB_sub, hB_sub] at h
      have hF : Qfs (W.not.imp ((winForm A (.ite W a1 a2) v).iff (winForm A a2 v))) := by
        have h := Qfs.ite_false_iff W B a1 a2
        rwa [hB_sub, hB_sub] at h
      have hcomb := Qfs.contr_elim hih hT hF
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) ?_) hcomb
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_contr, j.isLt, ↓reduceDIte]
        have hs : args ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy
              (by simp [List.getElem_append_left j.isLt]) := by
          simp [args, u0, prefixArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · have hlast : winForm (Γ ++ [A])[lastIdx Γ A]
            (termTransformer c (.contr A p0) u (lastIdx Γ A)) (u (lastIdx Γ A)) =
            winForm A (.ite W a1 a2) v := by
          simp only [termTransformer_contr, lt_self_iff_false, ↓reduceDIte]
          exact winForm_cast_eq (by simp) _ _
        rw [hlast]; exact Qfs.equiv_refl _
    | @ex Γ A t p0 =>
      rcases hreg with ⟨hr0, hdisj_ex⟩
      have hsz : p0.size < n := by simp at hsize; omega
      have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
      let u0 := prefixArgs u
      let v := lastArg u
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα ⟨j.val, by simp; omega⟩
      have hv : ∀ α ∈ p0.eigenVars, α ∉ v.freeIndVars :=
        fun α hα ↦ by simpa [v] using hu α hα (lastIdx Γ A.ex)
      let h : Term L [] (counterEvidenceTy A.not) :=
        .lam (((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
          (lastIdx Γ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
          (by simp)).castTy (evidenceTy_subst0 A t))
      let wp : Term L [] (evidenceTy A.ex) := .pair t.liftClosed h
      let arg : Term L [] (counterEvidenceTy (A.subst0 t)) :=
        ((v.app wp).app h).castTy (counterEvidenceTy_subst0 A t).symm
      have hh_fv : ∀ α ∈ p0.eigenVars, α ∉ h.freeIndVars := by
        intro α hα hmem
        have hmem' : α ∈ (termTransformer c p0
            (snocArgs (fun j ↦ (u0 j).weaken)
              ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
            (lastIdx Γ (A.subst0 t))).freeIndVars :=
          Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _))
            (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hmem)
        rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p0 _ _ hmem')
          with hp | hu'
        · exact Finset.disjoint_left.mp hdisj0 hα hp
        · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
          · rw [Finset.mem_biUnion] at ha
            rcases ha with ⟨j, _, hj⟩
            rw [Term.freeIndVars_weaken] at hj
            exact hu0 α hα j hj
          · exact Finset.notMem_empty α
              (Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hb)
      have harg_fv : ∀ α ∈ p0.eigenVars, α ∉ arg.freeIndVars := by
        intro α hα hmem
        have hmem' := Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hmem
        rcases Finset.mem_union.mp hmem' with h1 | hh'
        · rcases Finset.mem_union.mp h1 with hv' | hwp'
          · exact hv α hα hv'
          · rcases Finset.mem_union.mp hwp' with ht' | hh''
            · exact Finset.disjoint_left.mp hdisj_ex hα (Finset.mem_union_right _
                (Eq.mp (congrArg (α ∈ ·) (Term.freeIndVars_liftClosed t)) ht'))
            · exact hh_fv α hα hh''
        · exact hh_fv α hα hh'
      have hih := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p0.size hsz p0 (le_refl _) hr0 (snocArgs u0 arg)
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (harg_fv α hα)))
      have hlast_ih : winForm (Γ ++ [A.subst0 t])[lastIdx Γ (A.subst0 t)]
          (termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t)))
          (snocArgs u0 arg (lastIdx Γ (A.subst0 t))) =
          winForm (A.subst0 t)
            ((termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t))).castTy
              (V := evidenceTy (A.subst0 t)) (by simp)) arg := by
        have hs : snocArgs u0 arg (lastIdx Γ (A.subst0 t)) = arg.castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      rw [hlast_ih] at hih
      have hbeta : Conv (h.app ((v.app wp).app h))
          (((termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t))).castTy
            (V := evidenceTy (A.subst0 t)) (by simp)).castTy (evidenceTy_subst0 A t)) := by
        have heq : ((((termTransformer c p0
            (snocArgs (fun j ↦ (u0 j).weaken)
              ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
            (lastIdx Γ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
            (by simp)).castTy (evidenceTy_subst0 A t)).subst0 ((v.app wp).app h)) =
            (((termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t))).castTy
              (V := evidenceTy (A.subst0 t)) (by simp)).castTy (evidenceTy_subst0 A t)) := by
          have hw_fv : ∀ α ∈ p0.eigenVars, α ∉ ((v.app wp).app h).freeIndVars := fun α hα hm ↦
            harg_fv α hα (Eq.mpr (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hm)
          rw [Term.castTy_subst0, Term.castTy_subst0, termTransformer_subst0 c p0 _ hw_fv]
          congr 2
          have hargs : (fun j ↦ (snocArgs (fun k ↦ (u0 k).weaken)
              ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm) j).subst0
              ((v.app wp).app h)) = snocArgs u0 arg := by
            funext j
            rw [snocArgs_subst0]
            congr 1
            · funext k; exact Term.subst0_weaken (u0 k) _
            · rw [Term.castTy_subst0]; rfl
          rw [hargs]
        rw [← heq]
        exact convStep (Step.beta _ ((v.app wp).app h))
      have hfst : Conv wp.fst t := Term.liftClosed_nil t ▸ convStep (Step.fstPair t.liftClosed h)
      have hsnd : Conv wp.snd h := convStep (Step.sndPair t.liftClosed h)
      have harg_conv : Conv ((v.app wp).app wp.snd) ((v.app wp).app h) :=
        Conv.app convRefl hsnd
      have happ_conv : Conv (wp.snd.app ((v.app wp).app wp.snd))
          (((termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t))).castTy
            (V := evidenceTy (A.subst0 t)) (by simp)).castTy (evidenceTy_subst0 A t)) :=
        convTrans (Conv.app hsnd harg_conv) hbeta
      have hlast_eq : Qfs.Equiv
          (winForm (A.subst0 t)
            ((termTransformer c p0 (snocArgs u0 arg) (lastIdx Γ (A.subst0 t))).castTy
              (V := evidenceTy (A.subst0 t)) (by simp)) arg)
          (winForm A.ex wp v) := by
        rw [winForm_ex]
        refine Qfs.equiv_symm (winForm_subst0_equiv_of_conv A hfst ?_ ?_)
        · rw [Term.castTy_castTy]; exact happ_conv
        · rw [Term.castTy_castTy, Term.castTy_castTy]; exact harg_conv
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) ?_) hih
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_ex, j.isLt, ↓reduceDIte]
        have hs : snocArgs u0 arg ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy
              (by simp [List.getElem_append_left j.isLt]) := by
          simp [u0, prefixArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · have hlast : winForm (Γ ++ [A.ex])[lastIdx Γ A.ex]
            (termTransformer c (.ex A t p0) u (lastIdx Γ A.ex)) (u (lastIdx Γ A.ex)) =
            winForm A.ex wp v := by
          have hget : A.ex = (Γ ++ [A.ex])[lastIdx Γ A.ex] := by simp
          simp only [termTransformer_ex, lt_self_iff_false, ↓reduceDIte]
          exact winForm_cast_eq hget wp (u (lastIdx Γ A.ex))
        rw [hlast]; exact hlast_eq
    | @notEx Γ A α hΓ hA p0 =>
      have hsz : p0.size < n := by simp at hsize; omega
      exact soundness_notEx c A α hΓ hA p0 hreg u hu (fun q hq ↦ ih p0.size hsz q hq)
    | @or₁ Γ A B p0 =>
      rcases hreg with ⟨hr0, _⟩
      have hsz : p0.size < n := by simp at hsize; omega
      have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
      let u0 := prefixArgs u
      let v := lastArg u
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα ⟨j.val, by simp; omega⟩
      have hv : ∀ α ∈ p0.eigenVars, α ∉ v.freeIndVars :=
        fun α hα ↦ by simpa [v] using hu α hα (lastIdx Γ (A.or B))
      let q1 : Term L [] (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz))
          (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
      let q2 : Term L [] (counterEvidenceTy B.not) := .lam (Term.inhabitant c (evidenceTy B))
      let q : Term L [] (evidenceTy (A.or B)) := .pair q1 q2
      let w := (v.fst.app q.fst).app q.fst
      have hq_fv : ∀ α ∈ p0.eigenVars, α ∉ q.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lamLast_not_mem_freeIndVars p0 u0 (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα) h1
        · simp [q2, Term.freeIndVars, Term.freeIndVars_inhabitant] at h2
      have hw_fv : ∀ α ∈ p0.eigenVars, α ∉ w.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hq'
        · rcases Finset.mem_union.mp h1 with hv' | hq'
          · exact hv α hα hv'
          · exact hq_fv α hα hq'
        · exact hq_fv α hα hq'
      have hih := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p0.size hsz p0 (le_refl _) hr0 (snocArgs u0 w)
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (hw_fv α hα)))
      have hlast_ih : winForm (Γ ++ [A])[lastIdx Γ A]
          (termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)) (snocArgs u0 w (lastIdx Γ A)) =
          winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) w := by
        have hs : snocArgs u0 w (lastIdx Γ A) = w.castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      rw [hlast_ih] at hih
      have hfst : Conv q.fst q1 := convStep (Step.fstPair q1 q2)
      have hbeta : Conv (q.fst.app w)
          ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) :=
        convTrans (Conv.app hfst convRefl) (lamLast_beta p0 u0 w hw_fv)
      have hA_eq : Qfs.Equiv
          (winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) w)
          (winForm A (q.fst.app w) w) :=
        winForm_equiv_of_conv A (convSymm hbeta) convRefl
      have himp : Qfs ((winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp)) w).imp (winForm (A.or B) q v)) := by
        rw [winForm_or]
        let X1 := winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp)) w
        let X2 := winForm A (q.fst.app w) w
        let Y2 := winForm B (q.snd.app ((v.snd.app q.snd).app q.snd)) ((v.snd.app q.snd).app q.snd)
        exact Qfs.imp_trans
          (Qfs.mp hA_eq (Qfs.taut (A := (X1.iff X2).imp (X1.imp X2)) fun val ↦ by
            simp only [propEval_imp, propEval_iff]
            cases propEval val X1 <;> cases propEval val X2 <;> rfl))
          (Qfs.taut (A := X2.imp (X2.or Y2)) fun val ↦ by
            simp only [propEval_imp, propEval_or]
            cases propEval val X2 <;> cases propEval val Y2 <;> rfl)
      have hstep := Qfs.or_left_of_imp hih himp
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) ?_) hstep
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_or₁, j.isLt, ↓reduceDIte]
        have hs : snocArgs u0 w ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy
              (by simp [List.getElem_append_left j.isLt]) := by
          simp [u0, prefixArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · have hlast : winForm (Γ ++ [A.or B])[lastIdx Γ (A.or B)]
            (termTransformer c (.or₁ A B p0) u (lastIdx Γ (A.or B)))
            (u (lastIdx Γ (A.or B))) = winForm (A.or B) q v := by
          have hget : A.or B = (Γ ++ [A.or B])[lastIdx Γ (A.or B)] := by simp
          simp only [termTransformer_or₁, lt_self_iff_false, ↓reduceDIte]
          exact winForm_cast_eq hget q (u (lastIdx Γ (A.or B)))
        rw [hlast]; exact Qfs.equiv_refl _
    | @or₂ Γ A B p0 =>
      rcases hreg with ⟨hr0, _⟩
      have hsz : p0.size < n := by simp at hsize; omega
      have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
      let u0 := prefixArgs u
      let v := lastArg u
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα ⟨j.val, by simp; omega⟩
      have hv : ∀ α ∈ p0.eigenVars, α ∉ v.freeIndVars :=
        fun α hα ↦ by simpa [v] using hu α hα (lastIdx Γ (A.or B))
      let q1 : Term L [] (counterEvidenceTy A.not) := .lam (Term.inhabitant c (evidenceTy A))
      let q2 : Term L [] (counterEvidenceTy B.not) :=
        .lam ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz))
          (lastIdx Γ B)).castTy (V := evidenceTy B) (by simp))
      let q : Term L [] (evidenceTy (A.or B)) := .pair q1 q2
      let w := (v.snd.app q.snd).app q.snd
      have hq_fv : ∀ α ∈ p0.eigenVars, α ∉ q.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · simp [q1, Term.freeIndVars, Term.freeIndVars_inhabitant] at h1
        · exact lamLast_not_mem_freeIndVars p0 u0 (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα) h2
      have hw_fv : ∀ α ∈ p0.eigenVars, α ∉ w.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hq'
        · rcases Finset.mem_union.mp h1 with hv' | hq'
          · exact hv α hα hv'
          · exact hq_fv α hα hq'
        · exact hq_fv α hα hq'
      have hih := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p0.size hsz p0 (le_refl _) hr0 (snocArgs u0 w)
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (hw_fv α hα)))
      have hlast_ih : winForm (Γ ++ [B])[lastIdx Γ B]
          (termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)) (snocArgs u0 w (lastIdx Γ B)) =
          winForm B ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)).castTy
            (V := evidenceTy B) (by simp)) w := by
        have hs : snocArgs u0 w (lastIdx Γ B) = w.castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      rw [hlast_ih] at hih
      have hsnd : Conv q.snd q2 := convStep (Step.sndPair q1 q2)
      have hbeta : Conv (q.snd.app w)
          ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)).castTy
            (V := evidenceTy B) (by simp)) :=
        convTrans (Conv.app hsnd convRefl) (lamLast_beta p0 u0 w hw_fv)
      have hB_eq : Qfs.Equiv
          (winForm B ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)).castTy
            (V := evidenceTy B) (by simp)) w)
          (winForm B (q.snd.app w) w) :=
        winForm_equiv_of_conv B (convSymm hbeta) convRefl
      have himp : Qfs ((winForm B ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)).castTy
          (V := evidenceTy B) (by simp)) w).imp (winForm (A.or B) q v)) := by
        rw [winForm_or]
        let Y1 := winForm B ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ B)).castTy
          (V := evidenceTy B) (by simp)) w
        let X2 := winForm A (q.fst.app ((v.fst.app q.fst).app q.fst)) ((v.fst.app q.fst).app q.fst)
        let Y2 := winForm B (q.snd.app w) w
        exact Qfs.imp_trans
          (Qfs.mp hB_eq (Qfs.taut (A := (Y1.iff Y2).imp (Y1.imp Y2)) fun val ↦ by
            simp only [propEval_imp, propEval_iff]
            cases propEval val Y1 <;> cases propEval val Y2 <;> rfl))
          (Qfs.taut (A := Y2.imp (X2.or Y2)) fun val ↦ by
            simp only [propEval_imp, propEval_or]
            cases propEval val X2 <;> cases propEval val Y2 <;> rfl)
      have hstep := Qfs.or_left_of_imp hih himp
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) ?_) hstep
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_or₂, j.isLt, ↓reduceDIte]
        have hs : snocArgs u0 w ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy
              (by simp [List.getElem_append_left j.isLt]) := by
          simp [u0, prefixArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · have hlast : winForm (Γ ++ [A.or B])[lastIdx Γ (A.or B)]
            (termTransformer c (.or₂ A B p0) u (lastIdx Γ (A.or B)))
            (u (lastIdx Γ (A.or B))) = winForm (A.or B) q v := by
          have hget : A.or B = (Γ ++ [A.or B])[lastIdx Γ (A.or B)] := by simp
          simp only [termTransformer_or₂, lt_self_iff_false, ↓reduceDIte]
          exact winForm_cast_eq hget q (u (lastIdx Γ (A.or B)))
        rw [hlast]; exact Qfs.equiv_refl _
    | @notOr Γ Δ A B p1 p2 =>
      have hsz1 : p1.size < n := by simp at hsize; omega
      have hsz2 : p2.size < n := by simp at hsize; omega
      exact soundness_notOr c A B p1 p2 hreg u hu
        (ih p1.size hsz1 p1 (le_refl _)) (ih p2.size hsz2 p2 (le_refl _))
    | @notNot Γ A p0 =>
      rcases hreg with ⟨hr0, _⟩
      have hsz : p0.size < n := by simp at hsize; omega
      have hdisj0 := p0.disjoint_eigenVars_freeVars hr0
      let u0 := prefixArgs u
      let v := lastArg u
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα ⟨j.val, by simp; omega⟩
      have hv : ∀ α ∈ p0.eigenVars, α ∉ v.freeIndVars :=
        fun α hα ↦ by simpa [v] using hu α hα (lastIdx Γ A.not.not)
      let f : Term L [] (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz))
          (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))
      let w := (v.app f).app f
      have hf_fv : ∀ α ∈ p0.eigenVars, α ∉ f.freeIndVars := fun α hα ↦
        lamLast_not_mem_freeIndVars p0 u0 (Finset.disjoint_left.mp hdisj0 hα) (hu0 α hα)
      have hw_fv : ∀ α ∈ p0.eigenVars, α ∉ w.freeIndVars := by
        intro α hα hmem
        rcases Finset.mem_union.mp hmem with h1 | hf'
        · rcases Finset.mem_union.mp h1 with hv' | hf'
          · exact hv α hα hv'
          · exact hf_fv α hα hf'
        · exact hf_fv α hα hf'
      have hih := Qfs.of_equiv_left (Qfs.disj_ofFn_snoc _)
        (ih p0.size hsz p0 (le_refl _) hr0 (snocArgs u0 w)
          (fun α hα ↦ not_mem_biUnion_snocArgs (hu0 α hα) (hw_fv α hα)))
      have hlast_ih : winForm (Γ ++ [A])[lastIdx Γ A]
          (termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)) (snocArgs u0 w (lastIdx Γ A)) =
          winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) w := by
        have hs : snocArgs u0 w (lastIdx Γ A) = w.castTy (by simp) := by simp
        rw [hs]
        exact (winForm_cast_eq (by simp) _ _).symm
      rw [hlast_ih] at hih
      have hlam : Conv ((Term.lam (U := counterEvidenceTy A.not.not) f.weaken).app v) f :=
        lamConst_beta f v
      have hbeta : Conv (f.app w)
          ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) :=
        lamLast_beta p0 u0 w hw_fv
      have hlast_eq : Qfs.Equiv
          (winForm A ((termTransformer c p0 (snocArgs u0 w) (lastIdx Γ A)).castTy
            (V := evidenceTy A) (by simp)) w)
          (winForm A.not.not (.lam f.weaken) v) := by
        change Qfs.Equiv _
          (winForm A.not (v.app ((Term.lam (U := counterEvidenceTy A.not.not) f.weaken).app v))
            ((Term.lam (U := counterEvidenceTy A.not.not) f.weaken).app v)).not
        have hstep1 : Qfs.Equiv
            (winForm A.not (v.app ((Term.lam f.weaken).app v)) ((Term.lam f.weaken).app v)).not
            (winForm A.not (v.app f) f).not :=
          Qfs.equiv_not (winForm_equiv_of_conv A.not (Conv.app convRefl hlam) hlam)
        refine Qfs.equiv_trans ?_ (Qfs.equiv_symm hstep1)
        rw [winForm_not]
        exact Qfs.equiv_trans (Qfs.equiv_symm Qfs.equiv_not_not)
          (Qfs.equiv_not (Qfs.equiv_not (winForm_equiv_of_conv A (convSymm hbeta) convRefl)))
      refine Qfs.of_equiv_right (Qfs.disj_ofFn_snoc _) ?_
      refine Qfs.of_equiv_left (Qfs.equiv_or
        (Qfs.disj_ofFn_congr_equiv fun j ↦ ?_) ?_) hih
      · refine Eq.mpr (congrArg (Qfs.Equiv _) ?_) (Qfs.equiv_refl _)
        simp only [termTransformer_notNot, j.isLt, ↓reduceDIte]
        have hs : snocArgs u0 w ⟨j.val, by simp; omega⟩ =
            (u ⟨j.val, by simp; omega⟩).castTy
              (by simp [List.getElem_append_left j.isLt]) := by
          simp [u0, prefixArgs_apply, j.isLt]
        rw [hs]
        exact winForm_cast_eq (by simp [List.getElem_append_left j.isLt]) _ _
      · have hlast : winForm (Γ ++ [A.not.not])[lastIdx Γ A.not.not]
            (termTransformer c (.notNot A p0) u (lastIdx Γ A.not.not))
            (u (lastIdx Γ A.not.not)) = winForm A.not.not (.lam f.weaken) v := by
          have hget : A.not.not = (Γ ++ [A.not.not])[lastIdx Γ A.not.not] := by simp
          simp only [termTransformer_notNot, lt_self_iff_false, ↓reduceDIte]
          exact winForm_cast_eq hget (.lam f.weaken) (u (lastIdx Γ A.not.not))
        rw [hlast]; exact hlast_eq
    | @exch Γ₀ _ σ hσ p0 =>
      have hsz : p0.size < n := by simp at hsize; omega
      let u0 : ∀ j : Fin Γ₀.length, Term L [] (counterEvidenceTy Γ₀[j]) :=
        fun j ↦ (u (σ j)).castTy (by rw [hσ j])
      have hu0 : ∀ α ∈ p0.eigenVars, ∀ j : Fin Γ₀.length, α ∉ (u0 j).freeIndVars :=
        fun α hα j ↦ by simpa [u0] using hu α hα (σ j)
      have hih := ih p0.size hsz p0 (le_refl _) hreg u0 hu0
      let fΔ : Fin Γ.length → QfProp L [] := fun i ↦
        winForm Γ[i] (termTransformer c (.exch σ hσ p0) u i) (u i)
      let fΓ : Fin Γ₀.length → QfProp L [] := fun j ↦
        winForm Γ₀[j] (termTransformer c p0 u0 j) (u0 j)
      have hf_eq : ∀ j : Fin Γ₀.length, fΔ (σ j) = fΓ j := fun j ↦ by
        simp only [fΔ, fΓ, termTransformer_exch]
        have haux : ∀ (k : Fin Γ₀.length) (hk : k = j),
            winForm Γ[σ j]
              ((termTransformer c p0 u0 k).castTy (by rw [hk, hσ j])) (u (σ j)) =
            winForm Γ₀[j] (termTransformer c p0 u0 j) (u0 j) := by
          rintro k rfl
          exact winForm_cast_eq (hσ k).symm _ _
        exact haux (σ.symm (σ j)) (σ.symm_apply_apply j)
      have hperm : (List.ofFn fΓ).Perm (List.ofFn fΔ) := by
        have heq1 : List.ofFn fΓ = (List.finRange Γ₀.length).map (fΔ ∘ σ) := by
          rw [List.ofFn_eq_map]; exact List.map_congr_left fun j _ ↦ (hf_eq j).symm
        have heq2 : List.ofFn fΔ = (List.finRange Γ.length).map fΔ := List.ofFn_eq_map
        rw [heq1, heq2, ← List.map_map]
        refine List.Perm.map fΔ ?_
        rw [List.perm_ext_iff_of_nodup
          ((List.nodup_finRange _).map σ.injective) (List.nodup_finRange _)]
        intro k
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm k, σ.apply_symm_apply k⟩
      exact Qfs.of_equiv_left (Qfs.disj_perm hperm) hih

/-! ### Theorem 1 (`t:soundness`, `main.tex:1281-1285`) -/

/-- **Theorem 1** (`t:soundness`, `main.tex:1281-1285`): for any regular proof
`p : OneSidedProof L Γ` of the sequent `Γ = A_1, ..., A_n` and any closed terms
`u_1 : ⟨A_1⟩, ..., u_n : ⟨A_n⟩`, the disjunction of winning formulas
`|A_1|^{F^p_1 u}_{u_1} ∨ ... ∨ |A_n|^{F^p_n u}_{u_n}` is provable in `QF`. -/
theorem soundness (c : L.Constants) {Γ : List (Formula L [])} (p : OneSidedProof L Γ)
    (hreg : p.IsRegular)
    (u : ∀ i : Fin Γ.length, Term L [] (counterEvidenceTy Γ[i]))
    (hu : ∀ i : Fin Γ.length, (u i).IsClosed) :
    Qfs (QfProp.disj (List.ofFn fun i : Fin Γ.length ↦
      winForm Γ[i] (termTransformer c p u i) (u i))) :=
  soundness_aux c p.size p (le_refl _) hreg u fun α _ i hmem ↦ by
    rw [hu i] at hmem; exact Finset.notMem_empty α hmem

/-- Regularized form of **Theorem 1** (`t:soundness`): every proof `p : OneSidedProof L Γ` can be
regularized (preserving `freeVars ⊆ p.freeVars`) to a proof `q` whose extracted term transformers
satisfy Theorem 1 for all closed counter-evidence arguments. -/
theorem soundness_regularized (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) :
    ∃ q : OneSidedProof L Γ, q.IsRegular ∧ q.freeVars ⊆ p.freeVars ∧
      ∀ (u : ∀ i : Fin Γ.length, Term L [] (counterEvidenceTy Γ[i])),
        (∀ i : Fin Γ.length, (u i).IsClosed) →
        Qfs (QfProp.disj (List.ofFn fun i : Fin Γ.length ↦
          winForm Γ[i] (termTransformer c q u i) (u i))) := by
  obtain ⟨q, hreg, hsub⟩ := p.regularize
  exact ⟨q, hreg, hsub, fun u hu ↦ soundness c q hreg u hu⟩

end Papers.arxiv_2603_14933
