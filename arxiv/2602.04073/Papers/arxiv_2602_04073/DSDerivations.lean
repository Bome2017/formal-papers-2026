module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.QSTEquivalence

/-!
# Admissibility of Nested Generalization and Syntactic Derivations of $\neg\mathsf{DS}$

Formalizes Footnote 16 (admissibility of Rule 16 in $\mathsf{QC2}_{(=)}$), Section 5.2
($\mathsf{QC2} + E(x) \vdash \mathsf{QC2^v_E}$), and direct syntactic Hilbert derivations of
$\neg\mathsf{DS}$ in $\mathsf{QC2}$, $\mathsf{QC2_=}$, $\mathsf{QC2^c_{E/=}}$, and literal
$\mathsf{QC2^v_{E/=}}$ under $\forall x_0\,\Box E(x_0)$.

## Main declarations

* `Papers.arxiv_2602_04073.QC2Proves.genNestedWould`,
  `Papers.arxiv_2602_04073.QC2EqProves.genNestedWould`: Footnote 16.
* `Papers.arxiv_2602_04073.QC2WithEProves`, `QC2vProves.toQC2WithE`: $\mathsf{QC2} + E(x) \vdash
  \mathsf{QC2^v_E}$.
* `Papers.arxiv_2602_04073.qc2Proves_neg_dsFormula`, `qc2EqProves_neg_dsFormula`,
  `qc2cProves_neg_dsFormula`, `qc2cLiteralProves_neg_dsFormula`,
  `qc2vLiteralProves_imp_neg_dsFormula`: syntactic derivations of $\neg\mathsf{DS}$.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 673, 677 (Footnote 16), and 1416.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Footnote 16 and $\mathsf{QC2} + E(x) \vdash \mathsf{QC2^v_E}$ -/

private theorem C2Sys.barcanNestedWould {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hbarcan : ∀ {x : ℕ} {α β : Formula s},
      x ∉ α.freeVars → P (.imp (.all x (.would α β)) (.would α (.all x β))))
    {x : ℕ} : ∀ {αs : List (Formula s)}, (∀ α ∈ αs, x ∉ α.freeVars) → (φ : Formula s) →
      P (.imp (.all x (Formula.nestedWould αs φ)) (Formula.nestedWould αs (.all x φ)))
  | [], _, φ => by simp only [Formula.nestedWould_nil]; exact C.id (.all x φ)
  | α :: αs, hx, φ => by
      simp only [Formula.nestedWould_cons]
      exact C.tr (hbarcan (hx α List.mem_cons_self))
        (C.mono α (C.barcanNestedWould hbarcan (fun β hβ ↦ hx β (List.mem_cons_of_mem α hβ)) φ))

private theorem C2Sys.genNestedWouldOf {s : LangSig} {P : Formula s → Prop} (C : C2Sys P)
    (hbarcan : ∀ {x : ℕ} {α β : Formula s},
      x ∉ α.freeVars → P (.imp (.all x (.would α β)) (.would α (.all x β))))
    (hallIntro : ∀ {x y : ℕ} {ψ φ : Formula s},
      y ∉ ψ.freeVars → y ∉ (Formula.all x φ).freeVars →
      P (.imp ψ (φ.substSingle x y)) → P (.imp ψ (.all x φ)))
    {x : ℕ} {αs : List (Formula s)} {φ : Formula s}
    (hx : ∀ α ∈ αs, x ∉ α.freeVars) (h : P (Formula.nestedWould αs φ)) :
    P (Formula.nestedWould αs (.all x φ)) := by
  have h1 : P (.imp .top ((Formula.nestedWould αs φ).substSingle x x)) := by
    rw [Formula.substSingle_self]; exact C.wk .top h
  have hall := C.mp C.top (hallIntro
    (by rw [Formula.freeVars_top]; exact Finset.notMem_empty _) (by simp) h1)
  exact C.mp hall (C.barcanNestedWould hbarcan hx φ)

private theorem qc2Sys : C2Sys QC2Proves :=
  ⟨⟨QC2Proves.pl, QC2Proves.mp⟩, C2Proves.toQC2, QC2Proves.cnec⟩

private theorem qc2EqSys : C2Sys QC2EqProves :=
  ⟨⟨QC2EqProves.pl, QC2EqProves.mp⟩, C2Proves.toQC2Eq, QC2EqProves.cnec⟩

/-- Footnote 16 (`main.tex` line 677): Rule 16 (`genNestedWould`) is admissible in $\mathsf{QC2}$
using `barcan` (`ax:barcan-gc`) and `allIntro` (`rule:uintro-c`). -/
theorem QC2Proves.genNestedWould {x : ℕ} {αs : List (Formula .base)} {φ : Formula .base}
    (hx : ∀ α ∈ αs, x ∉ α.freeVars) (h : QC2Proves (Formula.nestedWould αs φ)) :
    QC2Proves (Formula.nestedWould αs (.all x φ)) :=
  qc2Sys.genNestedWouldOf QC2Proves.barcan QC2Proves.allIntro hx h

/-- Footnote 16 (`main.tex` line 677): Rule 16 (`genNestedWould`) is admissible in
$\mathsf{QC2_=}$ using `barcan` and `allIntro`. -/
theorem QC2EqProves.genNestedWould {x : ℕ} {αs : List (Formula .withEq)} {φ : Formula .withEq}
    (hx : ∀ α ∈ αs, x ∉ α.freeVars) (h : QC2EqProves (Formula.nestedWould αs φ)) :
    QC2EqProves (Formula.nestedWould αs (.all x φ)) :=
  qc2EqSys.genNestedWouldOf QC2EqProves.barcan QC2EqProves.allIntro hx h

/-- Globally constant quantified conditional logic $\mathsf{QC2} + E(x)$ in $\mathcal{L}_E$
(`main.tex` lines 673 and 1416). -/
inductive QC2WithEProves : Formula .withE → Prop
  | pl {φ : Formula .withE} (h : φ.IsTautologyInstance) : QC2WithEProves φ
  | idAx (φ : Formula .withE) : QC2WithEProves (.would φ φ)
  | cso (φ ψ χ : Formula .withE) :
      QC2WithEProves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula .withE) : QC2WithEProves (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula .withE) : QC2WithEProves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | allElim (x y : ℕ) (φ : Formula .withE) : QC2WithEProves (.imp (.all x φ) (φ.substSingle x y))
  | barcan {x : ℕ} {φ ψ : Formula .withE} (hx : x ∉ φ.freeVars) :
      QC2WithEProves (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ)))
  /-- Universal existence axiom $E(x)$ (`main.tex` lines 673 and 1416). -/
  | exAx (x : ℕ) : QC2WithEProves (.exPred x)
  | mp {φ ψ : Formula .withE} : QC2WithEProves φ → QC2WithEProves (.imp φ ψ) → QC2WithEProves ψ
  | cnec (φ : Formula .withE) (ψs : List (Formula .withE)) (χ : Formula .withE) :
      QC2WithEProves (.imp (Formula.conjList ψs) χ) →
        QC2WithEProves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ φ : Formula .withE}
      (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2WithEProves (.imp ψ (φ.substSingle x y)) → QC2WithEProves (.imp ψ (.all x φ))

private theorem qc2WithEC2 : C2Sys QC2WithEProves where
  pl := QC2WithEProves.pl
  mp := QC2WithEProves.mp
  c2 h := by
    induction h with
    | pl hp => exact .pl hp
    | idAx α => exact .idAx α
    | cso α β γ => exact .cso α β γ
    | cen α β => exact .cen α β
    | cem α β => exact .cem α β
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | cnec α ψs χ _ ih => exact .cnec α ψs χ ih
  cnec := QC2WithEProves.cnec

/-- Section 5.2 remark (`main.tex` line 1416): $\mathsf{QC2} + E(x) \vdash \mathsf{QC2^v_E}$. -/
theorem QC2vProves.toQC2WithE {φ : Formula .withE} (h : QC2vProves .withE φ) :
    QC2WithEProves φ := by
  have himp : ∀ {vs : VarDomSig} {ψ : Formula vs.toLangSig},
      QC2vProves vs ψ → ∀ (hvs : vs = .withE),
      QC2WithEProves (cast (congrArg (fun x ↦ Formula x.toLangSig) hvs) ψ) := by
    intro vs ψ h'
    induction h' with
    | pl hp => intro hvs; subst hvs; exact .pl hp
    | idAx α => intro hvs; subst hvs; exact .idAx α
    | cso α β γ => intro hvs; subst hvs; exact .cso α β γ
    | cen α β => intro hvs; subst hvs; exact .cen α β
    | cem α β => intro hvs; subst hvs; exact .cem α β
    | allElim x y α =>
        intro hvs; subst hvs; let α' : Formula .withE := α
        change QC2WithEProves
          (.imp ((Formula.all x α').and (VarDomSig.withE.exForm y : Formula .withE))
            (α'.substSingle x y))
        rw [VarDomSig.exForm_withE]
        exact .mp (.allElim x y α') (qc2WithEC2.taut
          (.imp (.imp .v0 .v2) (.imp (.and .v0 .v1) .v2))
          (.all x α') (.exPred y) (α'.substSingle x y))
    | idExtra hex => intro hvs; subst hvs; nomatch hex
    | mp _ _ ih₁ ih₂ => intro hvs; subst hvs; exact .mp (ih₁ rfl) (ih₂ rfl)
    | cnec α ψs χ _ ih => intro hvs; subst hvs; exact .cnec α ψs χ (ih rfl)
    | @allIntro x y χ αs α hyα hyχ hyφ _ ih =>
        intro hvs; subst hvs
        let χ' : Formula .withE := χ; let αs' : List (Formula .withE) := αs
        let α' : Formula .withE := α
        have hprem : QC2WithEProves
            (.imp χ' (Formula.nestedWould αs'
              (.imp (VarDomSig.withE.exForm y : Formula .withE) (α'.substSingle x y)))) := ih rfl
        rw [VarDomSig.exForm_withE] at hprem
        have hyα' : ∀ β ∈ αs', y ∉ β.freeVars := hyα
        have hyχ' : y ∉ χ'.freeVars := hyχ
        have hyφ' : y ∉ (Formula.all x α').freeVars := hyφ
        change QC2WithEProves (.imp χ' (Formula.nestedWould αs' (.all x α')))
        have hdrop : QC2WithEProves (.imp (.imp (.exPred y) (α'.substSingle x y))
            (α'.substSingle x y)) :=
          QC2WithEProves.mp (.exAx y) (qc2WithEC2.taut
            (.imp .v0 (.imp (.imp .v0 .v1) .v1)) (.exPred y) (α'.substSingle x y))
        have h1 : QC2WithEProves
            (.imp χ' ((Formula.nestedWould αs' (α'.substSingle x y)).substSingle y y)) := by
          rw [Formula.substSingle_self]
          exact qc2WithEC2.tr hprem (qc2WithEC2.nestedWouldMono αs' hdrop)
        have h2 := QC2WithEProves.allIntro (x := y) (y := y) hyχ' (by simp) h1
        have h3 := qc2WithEC2.barcanNestedWould QC2WithEProves.barcan hyα' (α'.substSingle x y)
        have helim : QC2WithEProves (.imp (.all y (α'.substSingle x y))
            ((α'.substSingle x y).substSingle y y)) := QC2WithEProves.allElim y y _
        rw [Formula.substSingle_self] at helim
        have h4 := qc2WithEC2.nestedWouldMono αs' (QC2WithEProves.allIntro (by simp) hyφ' helim)
        exact qc2WithEC2.tr h2 (qc2WithEC2.tr h3 h4)
  exact himp h rfl

/-! ### Syntactic Derivability of $\neg\mathsf{DS}$ -/

private theorem c2_pos_mono {s : LangSig} (A B : Formula s) :
    C2Proves (.imp (.would A B) (.imp A.pos B.pos)) := by
  have hb : C2Proves (.imp (.would B .bot) (.nec (.neg B))) := by
    rw [Formula.nec_def]
    exact c2Sys.wouldImpOfIff (c2Sys.taut (.iff .v0 (.neg (.neg .v0))) B) (c2Sys.id .bot)
  have hm := c2Sys.tr hb (.mod (.neg B) A)
  have hag := C2Proves.would_map2 A (c2Sys.taut (.imp (.and .v0 (.neg .v0)) .bot) B)
  rw [Formula.pos_def, Formula.pos_def]
  exact .mp hag (.mp hm (c2Sys.taut
    (.imp (.imp .v1 .v2) (.imp (.imp (.and .v0 .v2) .v3) (.imp .v0 (.imp (.neg .v3) (.neg .v1)))))
    (.would A B) (.would B .bot) (.would A (.neg B)) (.would A .bot)))

private theorem c2_ds_step {s : LangSig} (FY FZ P : Formula s) :
    C2Proves (.imp (.would (FY.or FZ) P)
      (.imp (.would (FY.or FZ) (.neg FY)) (.would P (.neg FY)))) := by
  have hm := C2Proves.would_mono P (c2Sys.taut (.imp .v0 (.or .v0 .v1)) FY FZ)
  have h1 : C2Proves (.imp (.would P (FY.or FZ))
      (.imp (.would (FY.or FZ) P) (.imp (.would (FY.or FZ) (.neg FY)) (.would P (.neg FY))))) :=
    C2Proves.mp (.cso (FY.or FZ) P (.neg FY)) (c2Sys.taut
      (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp .v1 (.imp .v0 (.imp .v2 .v3))))
      (.would (FY.or FZ) P) (.would P (FY.or FZ)) (.would (FY.or FZ) (.neg FY))
      (.would P (.neg FY)))
  exact c2Sys.swap (c2Sys.swap (c2Sys.mp (.cem P FY) (c2Sys.orElim (c2Sys.tr hm h1)
    (c2Sys.taut (.imp .v2 (.imp .v0 (.imp .v1 .v2)))
      (.would (FY.or FZ) P) (.would (FY.or FZ) (.neg FY)) (.would P (.neg FY))))))

private theorem c2_would_ex_contradiction {s : LangSig} (Q : Formula s) :
    C2Proves (.imp (.would (.neg Q) Q) (.imp (.pos (.neg Q)) .bot)) := by
  have h1 := c2Sys.iffMp1 (.necST_iff_nec Q)
  rw [Formula.necST_def, Formula.nec_def] at h1; rw [Formula.pos_def]
  exact .mp h1 (c2Sys.taut (.imp (.imp .v0 .v1) (.imp .v0 (.imp (.neg .v1) .bot)))
    (.would (.neg Q) Q) (.would (.neg Q) .bot))

private theorem ext_barcan_neg_dsFormula {s : LangSig} {D : Formula s → Prop} (C : C2Sys D)
    (hcnec0 : ∀ (α : Formula s) {β : Formula s}, D β → D (.would α β))
    (hallElim : ∀ x y φ, D (.imp (.all x φ) (φ.substSingle x y)))
    (hbarcan : ∀ {x : ℕ} {φ ψ : Formula s},
      x ∉ φ.freeVars → D (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ))))
    (hallIntro : ∀ {x y : ℕ} {ψ φ : Formula s},
      y ∉ ψ.freeVars → y ∉ (Formula.all x φ).freeVars →
      D (.imp ψ (φ.substSingle x y)) → D (.imp ψ (.all x φ))) :
    D (.neg dsFormula) := by
  let Q : Formula s := .all 0 (.neg (.predF 0)); let P : Formula s := .neg Q
  have hfP : ∀ v : ℕ, D (.imp (.predF v) P) := fun v ↦ by
    have he := hallElim 0 v (.neg (.predF 0))
    have hs : (Formula.neg (.predF 0 : Formula s)).substSingle 0 v = .neg (.predF v) := by
      simp [Formula.substSingle_def]
    rw [hs] at he
    exact C.mp he (C.taut (.imp (.imp .v0 (.neg .v1)) (.imp .v1 (.neg .v0))) Q (.predF v))
  have hw_imp : ∀ α {β : Formula s}, D (.imp α β) → D (.would α β) := fun α {β} h ↦
    C.mp (by rw [Formula.necST_def]; exact hcnec0 _ h) (C.c2 (c2_necImpWould α β))
  have hpos1 := C.mp (hw_imp (.predF 0) (hfP 0)) (C.c2 (c2_pos_mono (.predF 0) P))
  have hel0 := hallElim 0 0 (Formula.predF 0).pos; rw [Formula.substSingle_self] at hel0
  have hds_pos : D (.imp dsFormula P.pos) := by
    rw [dsFormula_def]
    exact C.tr (C.taut (.imp (.and .v0 (.and .v1 .v2)) .v1)
      (Formula.ex 0 .top) (.all 0 (Formula.predF 0).pos) _) (C.tr hel0 hpos1)
  let θ : Formula s := .would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0))
  have hθ_step := C.mp (hw_imp _ (C.orElim (hfP 0) (hfP 1)))
    (C.c2 (c2_ds_step (.predF 0) (.predF 1) P))
  have hθ_neg : D (.imp (.neg (.would P (.neg (.predF 0)))) ((Formula.neg θ).substSingle 1 1)) := by
    rw [Formula.substSingle_self]; exact C.contra hθ_step
  have hex_step : D (.imp (.ex 1 θ) (.would P (.neg (.predF 0)))) := by
    rw [Formula.ex_def]
    exact C.mp (hallIntro (x := 1) (y := 1) (by simp [P, Q]) (by simp [θ]) hθ_neg)
      (C.taut (.imp (.imp (.neg .v1) .v0) (.imp (.neg .v0) .v1))
        (.all 1 (.neg θ)) (.would P (.neg (.predF 0))))
  have hel_θ := hallElim 0 0 (.ex 1 θ); rw [Formula.substSingle_self] at hel_θ
  have hbody := C.tr hel_θ hex_step
  rw [← Formula.substSingle_self (.would P (.neg (.predF 0))) 0] at hbody
  have hall_w := C.tr (hallIntro (x := 0) (y := 0) (by simp [θ]) (by simp [P, Q]) hbody)
    (hbarcan (by simp [P, Q]))
  have hds_w : D (.imp dsFormula (.would P Q)) := by
    rw [dsFormula_def]
    exact C.tr (C.taut (.imp (.and .v0 (.and .v1 .v2)) .v2)
      (Formula.ex 0 .top) (.all 0 (Formula.predF 0).pos) (.all 0 (.ex 1 θ))) hall_w
  exact C.mp (C.c2 (c2_would_ex_contradiction Q)) (C.mp hds_pos (C.mp hds_w (C.taut
    (.imp (.imp .v0 .v1) (.imp (.imp .v0 .v2) (.imp (.imp .v1 (.imp .v2 .bot)) (.neg .v0))))
    dsFormula (.would P Q) P.pos)))

/-- Under `ax:barcan-gc`, $\mathsf{QC2} \vdash \neg\mathsf{DS}$. -/
theorem qc2Proves_neg_dsFormula : QC2Proves (.neg dsFormula) :=
  ext_barcan_neg_dsFormula qc2Sys (fun α {β} h ↦ by
    have hc : QC2Proves (.imp (Formula.conjList []) β) := by
      rw [Formula.conjList_nil]; exact qc2Sys.wk .top h
    have hm := QC2Proves.cnec α [] β hc; rw [List.map_nil, Formula.conjList_nil] at hm
    exact .mp qc2Sys.top hm)
    QC2Proves.allElim QC2Proves.barcan QC2Proves.allIntro

/-- Under `ax:barcan-gc`, $\mathsf{QC2_=} \vdash \neg\mathsf{DS}$. -/
theorem qc2EqProves_neg_dsFormula : QC2EqProves (.neg dsFormula) :=
  ext_barcan_neg_dsFormula qc2EqSys (fun α {β} h ↦ by
    have hc : QC2EqProves (.imp (Formula.conjList []) β) := by
      rw [Formula.conjList_nil]; exact qc2EqSys.wk .top h
    have hm := QC2EqProves.cnec α [] β hc; rw [List.map_nil, Formula.conjList_nil] at hm
    exact .mp qc2EqSys.top hm)
    QC2EqProves.allElim QC2EqProves.barcan QC2EqProves.allIntro

private theorem qc2v_ex_elim {vs : VarDomSig} {x y : ℕ} {χ φ β : Formula vs.toLangSig}
    (hyχ : y ∉ χ.freeVars) (hyβ : y ∉ β.freeVars) (hyφ : y ∉ (Formula.ex x φ).freeVars)
    (h : QC2vProves vs (.imp (χ.and ((vs.exForm y).and (φ.substSingle x y))) β)) :
    QC2vProves vs (.imp (χ.and (.ex x φ)) β) := by
  let S := qc2vSys vs
  have h1 : QC2vProves vs
      (.imp (χ.and (.neg β)) (Formula.nestedWould [] (.imp (vs.exForm y)
        ((Formula.neg φ).substSingle x y)))) := by
    rw [Formula.nestedWould_nil]
    have hneg : (Formula.neg φ).substSingle x y = .neg (φ.substSingle x y) := by
      simp [Formula.substSingle_def]
    rw [hneg]
    exact QC2vProves.mp h (S.taut
      (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp (.and .v0 (.neg .v3)) (.imp .v1 (.neg .v2))))
      χ (vs.exForm y) (φ.substSingle x y) β)
  have h2 := QC2vProves.allIntro (x := x) (y := y) (by simp) (by simp [hyχ, hyβ])
    (by simpa using hyφ) h1
  rw [Formula.nestedWould_nil] at h2; rw [Formula.ex_def]
  exact .mp h2 (S.taut (.imp (.imp (.and .v0 (.neg .v2)) .v1) (.imp (.and .v0 (.neg .v1)) .v2))
    χ (.all x (.neg φ)) β)

private theorem qc2v_H_ex_nec (vs : VarDomSig) (v : ℕ) :
    QC2vProves vs (.imp ((Formula.all 0 (.nec (vs.exForm 0))).and (vs.exForm v))
      (.nec (vs.exForm v))) := by
  let S := qc2vSys vs
  have he := QC2vProves.allElim (vs := vs) 0 v (.nec (vs.exForm 0))
  rw [Formula.substSingle_def, Formula.subst_nec] at he
  have hae : Formula.AlphaEquiv ((vs.exForm 0).subst (Function.update id 0 v)).nec
      (vs.exForm v).nec := by
    rw [Formula.nec_def, Formula.nec_def]
    exact .would (.neg (by simpa using vs.alphaEquiv_subst_exForm (Function.update id 0 v) 0))
      (.refl .bot)
  exact S.tr he (S.iffMp1 hae.qc2v_iff)

private theorem qc2v_f_ex_imp_P (vs : VarDomSig) (v : ℕ) :
    QC2vProves vs (.imp ((Formula.predF v).and (vs.exForm v))
      (.neg (.all 0 (.neg (.predF 0))))) := by
  let S := qc2vSys vs
  have he := QC2vProves.allElim (vs := vs) 0 v (.neg (.predF 0))
  have hs : (Formula.neg (.predF 0 : Formula vs.toLangSig)).substSingle 0 v = .neg (.predF v) := by
    simp [Formula.substSingle_def]
  rw [hs] at he
  exact .mp he (S.taut (.imp (.imp (.and .v0 .v1) (.neg .v2)) (.imp (.and .v2 .v1) (.neg .v0)))
    (.all 0 (.neg (.predF 0))) (vs.exForm v) (.predF v))

private theorem qc2v_ds_pos_P (vs : VarDomSig) :
    QC2vProves vs (.imp ((Formula.all 0 (.nec (vs.exForm 0))).and dsFormula)
      (.pos (.neg (.all 0 (.neg (.predF 0)))))) := by
  let S := qc2vSys vs; let H := Formula.all 0 (.nec (vs.exForm 0))
  let P : Formula vs.toLangSig := .neg (.all 0 (.neg (.predF 0)))
  have hmod := S.tr (qc2v_H_ex_nec vs 0) ((C2Proves.mod (vs.exForm 0) (.predF 0)).toQC2v vs)
  have hwP := S.wouldMP (S.wk _ (.idAx (.predF 0))) (S.tr hmod (S.mono (.predF 0)
    (S.swap (S.andImp (qc2v_f_ex_imp_P vs 0)))))
  have hpos := S.tr hwP ((c2_pos_mono (.predF 0) P).toQC2v vs)
  have hel := QC2vProves.allElim (vs := vs) 0 0 (Formula.predF 0).pos
  rw [Formula.substSingle_self] at hel
  have hs1 := QC2vProves.mp hel (S.taut (.imp (.imp (.and .v1 .v2) .v3)
      (.imp (.and (.and .v0 .v1) (.and .v2 .top)) (.and (.and .v0 .v2) .v3)))
    H (.all 0 (Formula.predF 0).pos) (vs.exForm 0) (Formula.predF 0).pos)
  have hcomb : QC2vProves vs (.imp ((H.and (.all 0 (Formula.predF 0).pos)).and
      ((vs.exForm 0).and ((Formula.top : Formula vs.toLangSig).substSingle 0 0))) P.pos) := by
    rw [Formula.substSingle_self]; exact S.tr hs1 (S.impAnd hpos)
  have hex := qc2v_ex_elim (x := 0) (y := 0) (by simp [H]) (by simp [P]) (by simp) hcomb
  have hds12 : QC2vProves vs (.imp dsFormula
      ((Formula.ex 0 .top).and (.all 0 (Formula.predF 0).pos))) := by
    rw [dsFormula_def]
    exact S.taut (.imp (.and .v0 (.and .v1 .v2)) (.and .v0 .v1))
      (Formula.ex 0 .top) (.all 0 (Formula.predF 0).pos) _
  have hmid := QC2vProves.mp hex (S.taut
    (.imp (.imp (.and (.and .v0 .v2) .v1) .v3) (.imp (.and .v0 (.and .v1 .v2)) .v3))
    H (.ex 0 .top) (.all 0 (Formula.predF 0).pos) P.pos)
  exact .mp hmid (.mp hds12 (S.taut
    (.imp (.imp .v1 .v2) (.imp (.imp (.and .v0 .v2) .v3) (.imp (.and .v0 .v1) .v3)))
    H dsFormula ((Formula.ex 0 .top).and (.all 0 (Formula.predF 0).pos)) P.pos))

private theorem qc2v_ds_would_notF (vs : VarDomSig) :
    QC2vProves vs (.imp (((Formula.all 0 (.nec (vs.exForm 0))).and dsFormula).and (vs.exForm 2))
      (.would (.neg (.all 0 (.neg (.predF 0)))) (.neg (.predF 2)))) := by
  let S := qc2vSys vs; let H := Formula.all 0 (.nec (vs.exForm 0))
  let P : Formula vs.toLangSig := .neg (.all 0 (.neg (.predF 0)))
  let A : Formula vs.toLangSig := (Formula.predF 2).or (.predF 3)
  have hm2 := S.tr (qc2v_H_ex_nec vs 2) ((C2Proves.mod (vs.exForm 2) A).toQC2v vs)
  have hm3 := S.tr (qc2v_H_ex_nec vs 3) ((C2Proves.mod (vs.exForm 3) A).toQC2v vs)
  have hdisj : QC2vProves vs (.imp A (.imp ((vs.exForm 2).and (vs.exForm 3)) P)) :=
    S.orElim
      (S.tr (S.andImp (qc2v_f_ex_imp_P vs 2))
        (S.taut (.imp (.imp .v0 .v2) (.imp (.and .v0 .v1) .v2)) (vs.exForm 2) (vs.exForm 3) P))
      (S.tr (S.andImp (qc2v_f_ex_imp_P vs 3))
        (S.taut (.imp (.imp .v1 .v2) (.imp (.and .v0 .v1) .v2)) (vs.exForm 2) (vs.exForm 3) P))
  have hwP1 : QC2vProves vs
      (.imp ((Formula.would A (vs.exForm 2)).and (.would A (vs.exForm 3))) (.would A P)) :=
    S.wouldMP (S.wouldMap2 A (S.id ((vs.exForm 2).and (vs.exForm 3))))
      (S.wk _ (S.mp (.idAx A) (S.mono A hdisj)))
  have hm23 := S.andIntro (S.tr (S.taut (.imp (.and .v0 .v1) .v0) _ _) hm2)
    (S.tr (S.taut (.imp (.and .v0 .v1) .v1) _ _) hm3)
  let φ₂ : Formula vs.toLangSig := .would ((Formula.predF 2).or (.predF 1)) (.neg (.predF 2))
  have hstep1 := QC2vProves.mp ((c2_ds_step (.predF 2) (.predF 3) P).toQC2v vs)
    (.mp (S.tr hm23 hwP1) (S.taut
      (.imp (.imp .v0 .v1) (.imp (.imp .v1 (.imp .v2 .v3)) (.imp (.and .v0 .v2) .v3)))
      ((H.and (vs.exForm 2)).and (H.and (vs.exForm 3))) (.would A P)
      (.would A (.neg (.predF 2))) (.would P (.neg (.predF 2)))))
  have hstep2 : QC2vProves vs (.imp ((H.and (vs.exForm 2)).and
      ((vs.exForm 3).and (φ₂.substSingle 1 3))) (.would P (.neg (.predF 2)))) := by
    have hs : φ₂.substSingle 1 3 = .would A (.neg (.predF 2)) := by
      simp [φ₂, A, Formula.substSingle_def]
    rw [hs]
    exact S.tr (S.taut
      (.imp (.and (.and .v0 .v1) (.and .v2 .v3)) (.and (.and (.and .v0 .v1) (.and .v0 .v2)) .v3))
      H (vs.exForm 2) (vs.exForm 3) (.would A (.neg (.predF 2)))) hstep1
  have hex3 := qc2v_ex_elim (x := 1) (y := 3) (by simp [H]) (by simp [P]) (by simp [φ₂]) hstep2
  let φ₁ : Formula vs.toLangSig := .would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0))
  have hsub2 : (Formula.ex 1 φ₁).substSingle 0 2 = .ex 1 φ₂ := by
    rw [Formula.ex_def, Formula.ex_def, Formula.substSingle_def, Formula.subst_neg,
      Formula.subst_all]
    have hfb : Formula.freshBoundVar (Function.update id 0 2) 1 (.neg φ₁) = 1 :=
      Formula.freshBoundVar_eq_self (by
        simp only [Formula.freeVars_neg, Finset.mem_image, Finset.mem_erase, ne_eq, not_exists,
          not_and, and_imp, φ₁, Formula.freeVars_would, Formula.freeVars_or,
          Formula.freeVars_predF, Finset.mem_union, Finset.mem_singleton]
        intro u hne hu heq; rcases hu with (rfl | rfl) | rfl <;> simp_all)
    rw [hfb]
    have hupd : Function.update (Function.update (id : ℕ → ℕ) 0 2) 1 1 =
        Function.update id 0 2 := by
      funext u; by_cases hu1 : u = 1 <;> simp [Function.update_of_ne, hu1]
    simp [hupd, φ₁, φ₂]
  have hel2 := QC2vProves.allElim (vs := vs) 0 2 (.ex 1 φ₁); rw [hsub2] at hel2
  have hds3 : QC2vProves vs (.imp dsFormula (.all 0 (.ex 1 φ₁))) := by
    rw [dsFormula_def]
    exact S.taut (.imp (.and .v0 (.and .v1 .v2)) .v2)
      (Formula.ex 0 .top) (.all 0 (Formula.predF 0).pos) (.all 0 (.ex 1 φ₁))
  have hel_ds := QC2vProves.mp hel2 (.mp hds3 (S.taut
    (.imp (.imp .v0 .v1) (.imp (.imp (.and .v1 .v2) .v3) (.imp (.and .v0 .v2) .v3)))
    dsFormula (.all 0 (.ex 1 φ₁)) (vs.exForm 2) (.ex 1 φ₂)))
  have ha := S.taut (.imp (.and (.and .v0 .v1) .v2) (.and (.and .v0 .v2) (.and .v1 .v2)))
    H dsFormula (vs.exForm 2)
  have hb := QC2vProves.mp hex3 (.mp hel_ds (S.taut
    (.imp (.imp .v1 .v2) (.imp (.imp (.and .v0 .v2) .v3) (.imp (.and .v0 .v1) .v3)))
    (H.and (vs.exForm 2)) (dsFormula.and (vs.exForm 2)) (.ex 1 φ₂) (.would P (.neg (.predF 2)))))
  exact S.tr ha hb

/-- In locally constant domain logics $\mathsf{QC2^c_{E/=}}$, $\vdash \neg\mathsf{DS}$. -/
theorem qc2cProves_neg_dsFormula (vs : VarDomSig) : QC2cProves vs (.neg dsFormula) := by
  let S : C2Sys (QC2cProves vs) :=
    ⟨⟨QC2cProves.pl, QC2cProves.mp⟩, C2Proves.toQC2c vs, QC2cProves.cnec⟩
  let Q : Formula vs.toLangSig := .all 0 (.neg (.predF 0)); let P : Formula vs.toLangSig := .neg Q
  have hnd : QC2cProves vs (.imp .top (Formula.nestedWould [] (.imp (vs.exForm 0)
      ((vs.exForm 0).nec.substSingle 0 0)))) := by
    rw [Formula.nestedWould_nil, Formula.substSingle_self]
    exact S.wk .top (QC2cProves.nondec (vs := vs) 0)
  have hH0 := QC2cProves.allIntro (x := 0) (y := 0)
    (by simp) (by rw [Formula.freeVars_top]; exact Finset.notMem_empty _) (by simp) hnd
  rw [Formula.nestedWould_nil] at hH0; have hH := S.mp S.top hH0
  have hpos : QC2cProves vs (.imp dsFormula P.pos) :=
    S.mp hH (.mp (qc2v_ds_pos_P vs).toQC2c (S.taut
      (.imp (.imp (.and .v0 .v1) .v2) (.imp .v0 (.imp .v1 .v2)))
      (Formula.all 0 (.nec (vs.exForm 0))) dsFormula P.pos))
  have hw1 : QC2cProves vs (.imp (dsFormula.and (vs.exForm 2)) (.would P (.neg (.predF 2)))) :=
    S.mp hH (.mp (qc2v_ds_would_notF vs).toQC2c (S.taut
      (.imp (.imp (.and (.and .v0 .v1) .v2) .v3) (.imp .v0 (.imp (.and .v1 .v2) .v3)))
      (Formula.all 0 (.nec (vs.exForm 0))) dsFormula (vs.exForm 2) (.would P (.neg (.predF 2)))))
  have hc1 := S.tr hw1
    (S.mono P (S.taut (.imp .v1 (.imp .v0 .v1)) (vs.exForm 2) (.neg (.predF 2))))
  have hc2 := S.tr (.noninc 2) (S.tr ((C2Proves.mod (.neg (vs.exForm 2)) P).toQC2c vs)
    (S.mono P (S.taut (.imp (.neg .v0) (.imp .v0 .v1)) (vs.exForm 2) (.neg (.predF 2)))))
  have hprem : QC2cProves vs (.imp dsFormula (Formula.nestedWould [P]
      (.imp (vs.exForm 2) ((Formula.neg (.predF 0)).substSingle 0 2)))) := by
    have hs : (Formula.neg (.predF 2 : Formula vs.toLangSig)) =
        (Formula.neg (.predF 0)).substSingle 0 2 := by simp [Formula.substSingle_def]
    rw [Formula.nestedWould_cons, Formula.nestedWould_nil, ← hs]
    exact S.mp hc2 (.mp hc1 (S.taut
      (.imp (.imp (.and .v0 .v1) .v2) (.imp (.imp (.neg .v1) .v2) (.imp .v0 .v2)))
      dsFormula (vs.exForm 2) (.would P (.imp (vs.exForm 2) (.neg (.predF 2))))))
  have hall := QC2cProves.allIntro (x := 0) (y := 2) (by simp [P, Q]) (by simp) (by simp) hprem
  rw [Formula.nestedWould_cons, Formula.nestedWould_nil] at hall
  exact .mp ((c2_would_ex_contradiction Q).toQC2c vs) (.mp hpos (.mp hall (S.taut
    (.imp (.imp .v0 .v1) (.imp (.imp .v0 .v2) (.imp (.imp .v1 (.imp .v2 .bot)) (.neg .v0))))
    dsFormula (.would P Q) P.pos)))

/-- In literal $\mathsf{QC2^c_{E/=}}$, $\vdash \neg\mathsf{DS}$. -/
theorem qc2cLiteralProves_neg_dsFormula (vs : VarDomSig) :
    QC2cLiteralProves vs (.neg dsFormula) := .ofQC2c (qc2cProves_neg_dsFormula vs)

/-- In literal $\mathsf{QC2^v_{E/=}}$ (retaining `ax:barcan-gc` without `ax:nondec`),
$\vdash \forall x_0\,\Box E(x_0) \supset \neg\mathsf{DS}$. -/
theorem qc2vLiteralProves_imp_neg_dsFormula (vs : VarDomSig) :
    QC2vLiteralProves vs (.imp (.all 0 (.nec (vs.exForm 0))) (.neg dsFormula)) := by
  let S : HSys (QC2vLiteralProves vs) := ⟨fun hp ↦ .ofQC2v (.pl hp), QC2vLiteralProves.mp⟩
  let H := Formula.all 0 (.nec (vs.exForm 0))
  let Q : Formula vs.toLangSig := .all 0 (.neg (.predF 0)); let P : Formula vs.toLangSig := .neg Q
  have hpos : QC2vLiteralProves vs (.imp (H.and dsFormula) P.pos) := .ofQC2v (qc2v_ds_pos_P vs)
  have hw0 : QC2vLiteralProves vs (.imp ((H.and dsFormula).and (vs.exForm 2))
      (.would P (.neg (.predF 2)))) := .ofQC2v (qc2v_ds_would_notF vs)
  have hw1 : QC2vLiteralProves vs (.imp (H.and dsFormula)
      (Formula.nestedWould [] (.imp (vs.exForm 2)
        ((Formula.would P (.neg (.predF 0))).substSingle 0 2)))) := by
    have hs : (Formula.would P (.neg (.predF 2))) =
        (Formula.would P (.neg (.predF 0))).substSingle 0 2 := by
      rw [Formula.substSingle_def, Formula.subst_would]
      have hp_sub : P.subst (Function.update id 0 2) = P :=
        (Formula.subst_congr fun u hu ↦ by simp [P, Q] at hu).trans (Formula.subst_id P)
      simp [hp_sub]
    rw [Formula.nestedWould_nil, ← hs]
    exact S.andImp hw0
  have hall := QC2vLiteralProves.allIntro (x := 0) (y := 2) (by simp) (by simp [H])
    (by simp [P, Q]) hw1
  rw [Formula.nestedWould_nil] at hall
  have hwQ := S.tr hall (.barcan (by simp [P, Q]))
  exact .mp (.ofQC2v ((c2_would_ex_contradiction Q).toQC2v vs)) (.mp hpos (.mp hwQ
    (S.taut (.imp (.imp (.and .v0 .v1) .v2) (.imp (.imp (.and .v0 .v1) .v3)
      (.imp (.imp .v2 (.imp .v3 .bot)) (.imp .v0 (.neg .v1))))) H dsFormula (.would P Q) P.pos)))


end Papers.arxiv_2602_04073
