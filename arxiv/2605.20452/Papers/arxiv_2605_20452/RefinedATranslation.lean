module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20452.FormulaClasses
public import Papers.arxiv_2605_20452.ProofTerms

/-!
# Refined $A$-Translation and Combined Decision-and-Proof Extractors

Theorem 4.1 (`Thm:ATrans`), Corollary 4.2 (`cor:ATrans`), Remark 4.3 generalized multi-formula
form using `Formula.multiImp` and `Formula.multiAnd`, and combined `Option ProofTerm`
extractors implementing Definition 3.4 and Lemma 3.5 in one specification (Section 5.1.2).

## Main declarations

- `Papers.arxiv_2605_20452.derives_refined_a_translation`,
  `Papers.arxiv_2605_20452.refined_a_translation`: Theorem 4.1 (`Thm:ATrans`).
- `Papers.arxiv_2605_20452.corollary_refined_a_translation`: Corollary 4.2 (`cor:ATrans`) for
  $D \in \mathcal{D}$ and $G \in \mathcal{G}$.
- `Papers.arxiv_2605_20452.remark_refined_a_translation_multi`: Remark 4.3 generalized form
  using `Formula.multiImp` and `Formula.multiAnd`.
- `Papers.arxiv_2605_20452.extractDGRI`, `extractDefinite`, `extractGoal`, `extractRelevant`,
  `extractIrrelevant`: Section 5.1.2 `Option ProofTerm` combined decision-and-proof extractors,
  with completeness (`extractDGRI_isSome_iff`) and soundness (`extractDGRI_sound`).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v1`, Section 4.1, Theorem 4.1,
  Corollary 4.2, Remark 4.3; Section 5.1.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Refined $A$-Translation (Theorem 4.1, Corollary 4.2, Remark 4.3) -/

private lemma noLooseBVar_substBot0 {S A : Formula}
    (hS : S.noLooseBVar 0 = true) {k : ℕ} (hA : A.noLooseBVar k = true) :
    (A.substBot S).noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp only [Formula.substBot_bot]; exact Formula.noLooseBVar_mono (Nat.zero_le k) S hS
  | _ => simp_all

private lemma wellTyped_substBot0 {S A : Formula}
    (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) (hA : A.WellTyped = true) :
    (A.substBot S).WellTyped = true := by
  induction A with
  | bot => simp [hSwt]
  | all _ _ ih | ex _ _ ih =>
    simp only [Formula.wellTyped_all, Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA.1, ih hA.2]
  | _ => simp_all

private lemma bvarHasType_substBot0 {S A : Formula} (hSnl : S.noLooseBVar 0 = true)
    {k : ℕ} {τ : Ty} (hA : A.bvarHasType k τ = true) :
    (A.substBot S).bvarHasType k τ = true :=
  Formula.bvarHasType_substBot (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA

private lemma isNAForm_substBot_ff {A : Formula} (hA : A.isMAForm = true) :
    (A.substBot .falsehood).isNAForm = true :=
  Formula.isNAForm_substBot (Formula.isNAForm_falsehood) hA

private lemma substBot_of_isNAForm (S : Formula) {A : Formula} (hA : A.isNAForm = true) :
    A.substBot S = A := by
  induction A with
  | bot => simp at hA
  | atom _ => simp
  | imp _ _ ih1 ih2 =>
    simp only [Formula.isNAForm_imp, Bool.and_eq_true] at hA
    simp [ih1 hA.1, ih2 hA.2]
  | and _ _ ih1 ih2 =>
    simp only [Formula.isNAForm_and, Bool.and_eq_true] at hA
    simp [ih1 hA.1, ih2 hA.2]
  | all _ _ ih =>
    simp only [Formula.isNAForm_all] at hA
    simp [ih hA]
  | or _ _ => simp at hA
  | ex _ _ => simp at hA

private lemma validMA_open0 {τ : Ty} {A : Formula} {u : Term} (hu : u.typeOf = some τ)
    (hunl : u.noLooseBVar 0 = true) (hMA : A.isMAForm = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys .MA (A.openFormula 0 u) :=
  ⟨System.hasFormula_openFormula hu hbv (by simpa using hMA),
    noLooseBVar_openFormula hunl hnl, wellTyped_openFormula hunl hwt⟩

private lemma ma_bot_goal_of_thm_hyps {Γ : List Formula} {τ : Ty} {D G : Formula}
    (hDF_imp_D : Derives .MA Γ (.imp (D.substBot .falsehood) D))
    (hG_prop : Derives .MA Γ (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Derives .MA Γ (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Derives .MA Γ (.imp (D.substBot .falsehood)
      (.imp (.all τ (.imp (G.substBot .falsehood) .bot)) .bot)) := by
  obtain ⟨vDF, _⟩ := valid_imp_iff.mp (Derives.valid_of_derives hDF_imp_D)
  obtain ⟨_, vAllImpBot⟩ := valid_imp_iff.mp (Derives.valid_of_derives hMain)
  obtain ⟨vAllGbot, vBot⟩ := valid_imp_iff.mp vAllImpBot
  have hGbv : G.bvarHasType 0 τ = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Formula.bvarHasType_imp,
      Bool.and_eq_true] at hw
    exact hw.1.1
  have hGnl : G.noLooseBVar 1 = true := by
    have hn := (Derives.valid_of_derives hG_prop).nl
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp, Bool.and_eq_true] at hn
    exact hn.1
  have hGwt : G.WellTyped = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Bool.and_eq_true] at hw
    exact hw.2.1
  have hGma : G.isMAForm = true := by
    have hh := (Derives.valid_of_derives hG_prop).has
    simp only [System.hasFormula_MA, Formula.isMAForm_all, Formula.isMAForm_imp,
      Bool.and_eq_true] at hh
    exact hh.1
  have hGFma := System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hGma
  have hGFbv : (G.substBot .falsehood).bvarHasType 0 τ = true :=
    bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv
  have hGFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl
  have hGFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
    (ValidSys.ff (sys := .MA)).wt hGwt
  have vAllGFbot : ValidSys .MA (.all τ (.imp (G.substBot .falsehood) .bot)) :=
    ValidSys.all (hasFormula_imp_iff.mpr ⟨hGFma, vBot.has⟩)
      (by simp [hGFbv]) (by simp [hGFnl]) (by simp [hGFwt])
  let Δ := (.all τ (.imp (G.substBot .falsehood) .bot)) :: (D.substBot .falsehood) :: Γ
  refine vDF.impIntro (vAllGFbot.impIntro (.impElim (.impElim (Derives.dWeak hMain)
    (.impElim (Derives.dWeak hDF_imp_D) vDF.assume)) ?_))
  refine vAllGbot.allI (freshVar_spec List.mem_cons_self τ)
    (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
  let x := freshVar ((.imp G .bot) :: Δ)
  have vGx : ValidSys .MA (G.openFormula 0 (.fvar x τ)) :=
    validMA_open0 (u := .fvar x τ) (by simp) (by simp) hGma hGbv hGnl hGwt
  rw [Formula.openFormula_imp, Formula.openFormula_bot]
  refine vGx.impIntro ?_
  have hGx_prop := dAllE (t := .fvar x τ) (Derives.dWeak hG_prop
    (Γ := Γ) (Δ := (G.openFormula 0 (.fvar x τ)) :: Δ)
    (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  simp only [Formula.openFormula_imp, Formula.openFormula_bot] at hGx_prop
  have hAllGF_x := dAllE (t := .fvar x τ) (vAllGFbot.assume
    (Γ := (G.openFormula 0 (.fvar x τ)) :: Δ) (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Formula.openFormula_imp, Formula.openFormula_bot] at hAllGF_x
  exact .impElim (.impElim hGx_prop vGx.assume) hAllGF_x

/-- Context-generalized **Theorem 4.1 (`Thm:ATrans`)**: refined $A$-translation from
$\mathsf{MA}^\omega$ into $\mathsf{HA}^\omega$. -/
theorem derives_refined_a_translation {Γ : List Formula} {τ : Ty} {D G : Formula}
    (hDF_imp_D : Derives .MA Γ (.imp (D.substBot .falsehood) D))
    (hG_prop : Derives .MA Γ (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Derives .MA Γ (.imp D (.imp (.all τ (.imp G .bot)) .bot)))
    (hDma : D.isMAForm = true) :
    Derives .HA (Γ.map (·.substBot (.ex τ (G.substBot .falsehood))))
      (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) := by
  have hMA_goal := ma_bot_goal_of_thm_hyps hDF_imp_D hG_prop hMain
  have hGma : G.isMAForm = true := by
    have hh := (Derives.valid_of_derives hG_prop).has
    simp only [System.hasFormula_MA, Formula.isMAForm_all, Formula.isMAForm_imp,
      Bool.and_eq_true] at hh
    exact hh.1
  have hGbv : G.bvarHasType 0 τ = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Formula.bvarHasType_imp,
      Bool.and_eq_true] at hw
    exact hw.1.1
  have hGnl : G.noLooseBVar 1 = true := by
    have hn := (Derives.valid_of_derives hG_prop).nl
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp, Bool.and_eq_true] at hn
    exact hn.1
  have hGwt : G.WellTyped = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Bool.and_eq_true] at hw
    exact hw.2.1
  have hGFna : (G.substBot .falsehood).isNAForm = true := isNAForm_substBot_ff hGma
  have hGFha : System.HA.HasFormula (G.substBot .falsehood) = true := by
    simpa using Formula.isNAForm_imp_isHAForm hGFna
  have hGFbv : (G.substBot .falsehood).bvarHasType 0 τ = true :=
    bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv
  have hGFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl
  have hGFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
    (ValidSys.ff (sys := .MA)).wt hGwt
  let S : Formula := .ex τ (G.substBot .falsehood)
  have hSha : System.HA.HasFormula S = true := by simpa [S] using hGFha
  have hSnl : S.noLooseBVar 0 = true := by simpa [S] using hGFnl
  have hSwt : S.WellTyped = true := by simpa [S, hGFbv] using hGFwt
  have hGoalMA : (Formula.imp (D.substBot .falsehood)
      (.imp (.all τ (.imp (G.substBot .falsehood) .bot)) .bot)).isMAForm = true := by
    simpa [Formula.isMAForm_imp, Formula.isMAForm_all] using
      ⟨Formula.isMAForm_substBot Formula.isMAForm_falsehood hDma,
        Formula.isMAForm_substBot Formula.isMAForm_falsehood hGma⟩
  have hSubst := substBot (sys := .HA) (S := S) hSha hSnl hSwt hGoalMA hMA_goal
  have hDF_fix : (D.substBot .falsehood).substBot S = D.substBot .falsehood :=
    substBot_of_isNAForm S (isNAForm_substBot_ff hDma)
  have hGF_fix : (G.substBot .falsehood).substBot S = G.substBot .falsehood :=
    substBot_of_isNAForm S hGFna
  simp only [Formula.substBot_imp, Formula.substBot_all, Formula.substBot_bot, hDF_fix, hGF_fix]
    at hSubst
  have hDFnl : (D.substBot .falsehood).noLooseBVar 0 = true :=
    (valid_imp_iff.mp (Derives.valid_of_derives hMA_goal)).1.nl
  have hDFwt : (D.substBot .falsehood).WellTyped = true :=
    (valid_imp_iff.mp (Derives.valid_of_derives hMA_goal)).1.wt
  have hDFha : System.HA.HasFormula (D.substBot .falsehood) = true := by
    simpa using Formula.isNAForm_imp_isHAForm (isNAForm_substBot_ff hDma)
  have hAllEx : Derives .HA (Γ.map (·.substBot S)) (.all τ (.imp (G.substBot .falsehood) S)) := by
    let Δ := Γ.map (·.substBot S)
    have hGFimpS_ha : System.HA.HasFormula (.imp (G.substBot .falsehood) S) = true :=
      hasFormula_imp_iff.mpr ⟨hGFha, hSha⟩
    have hGFimpS_bv : (Formula.imp (G.substBot .falsehood) S).bvarHasType 0 τ = true := by
      simp [hGFbv, formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) hSnl]
    have hGFimpS_nl : (Formula.imp (G.substBot .falsehood) S).noLooseBVar 1 = true := by
      simp [hGFnl, Formula.noLooseBVar_mono (Nat.zero_le 1) S hSnl]
    have hGFimpS_wt : (Formula.imp (G.substBot .falsehood) S).WellTyped = true := by
      simp [hGFwt, hSwt]
    let x := freshVar ((.imp (G.substBot .falsehood) S) :: Δ)
    refine .allIntro hGFimpS_ha hGFimpS_bv hGFimpS_nl hGFimpS_wt
      (freshVar_spec List.mem_cons_self τ)
      (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
    rw [Formula.openFormula_imp, Formula.openFormula_of_noLooseBVar hSnl]
    have vGFx : ValidSys .HA ((G.substBot .falsehood).openFormula 0 (.fvar x τ)) :=
      ⟨System.hasFormula_openFormula (sys := .HA) (u := .fvar x τ) (by simp) hGFbv hGFha,
        noLooseBVar_openFormula (by simp) hGFnl, wellTyped_openFormula (by simp) hGFwt⟩
    exact vGFx.impIntro (.existsIntro (Or.inl rfl) (t := .fvar x τ) (by simp) (by simp)
      hGFha hGFbv hGFnl hGFwt vGFx.assume)
  have vDFha : ValidSys .HA (D.substBot .falsehood) := ⟨hDFha, hDFnl, hDFwt⟩
  exact vDFha.impIntro (.impElim (.impElim
    (Derives.dWeak hSubst (fun B hB ↦ List.mem_cons_of_mem _ (by simpa [S] using hB)))
    vDFha.assume) (Derives.dWeak hAllEx (fun B hB ↦ List.mem_cons_of_mem _
      (by simpa [S] using hB))))

/-- **Theorem 4.1 (`Thm:ATrans`)**: For any formulas $D, G \in \mathsf{Form}_{\mathsf{MA}^\omega}$
with $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$, $\mathsf{MA}^\omega \vdash \forall_x
(G \to (G^{\mathbf{F}} \to \bot) \to \bot)$, and $\mathsf{MA}^\omega \vdash D \to
\forall_x (G \to \bot) \to \bot$, we have $\mathsf{HA}^\omega \vdash D^{\mathbf{F}} \to
\exists_x G^{\mathbf{F}}$. -/
theorem refined_a_translation {τ : Ty} {D G : Formula}
    (hDma : D.isMAForm = true)
    (hDF_imp_D : Provable .MA (.imp (D.substBot .falsehood) D))
    (hG_prop : Provable .MA (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Provable .HA (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) :=
  (provable_iff _ _).mpr (by
    simpa using derives_refined_a_translation ((provable_iff _ _).mp hDF_imp_D)
      ((provable_iff _ _).mp hG_prop) ((provable_iff _ _).mp hMain) hDma)

/-- **Corollary 4.2 (`cor:ATrans`, Refined $A$-Translation)**: If $D \in \mathcal{D}$ is closed and
well-typed, $G \in \mathcal{G}$ is well-typed with at most bound variable `0 : τ`, and
$\mathsf{MA}^\omega \vdash D \to \forall_x (G \to \bot) \to \bot$, then
$\mathsf{HA}^\omega \vdash D^{\mathbf{F}} \to \exists_x G^{\mathbf{F}}$. -/
theorem corollary_refined_a_translation {τ : Ty} {D G : Formula}
    (hD : D.isDefinite = true) (hDnl : D.noLooseBVar 0 = true) (hDwt : D.WellTyped = true)
    (hG : G.isGoal = true) (hGbv : G.bvarHasType 0 τ = true)
    (hGnl : G.noLooseBVar 1 = true) (hGwt : G.WellTyped = true)
    (hMain : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Provable .HA (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) := by
  have hDma := Formula.isDefinite_imp_isMAForm hD
  have hGma := Formula.isGoal_imp_isMAForm hG
  have hDF_imp_D : Provable .MA (.imp (D.substBot .falsehood) D) :=
    provable_definite_prop hD hDnl hDwt
  let x := freshVar [G]
  have hxG : G.hasFVar x τ = false := freshVar_spec List.mem_cons_self τ
  have hGx_goal : (G.openFormula 0 (.fvar x τ)).isGoal = true := by
    rw [← Formula.inDGRI_goal, Formula.inDGRI_openFormula_fvar .goal hGbv, Formula.inDGRI_goal]
    exact hG
  have hGx_prop : Derives .MA []
      ((Formula.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)).openFormula 0
        (.fvar x τ)) := by
    simp only [Formula.openFormula_imp, Formula.openFormula_bot]
    rw [← Formula.openFormula_substBot (by simp [Formula.falsehood_def] :
      Formula.falsehood.isClosedAt 0 = true)]
    exact derives_goal_prop hGx_goal (noLooseBVar_openFormula (by simp) hGnl)
      (wellTyped_openFormula (by simp) hGwt)
  have hGprop : Provable .MA (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))) :=
    (provable_iff _ _).mpr <| by
      have hxGF : (G.substBot .falsehood).hasFVar x τ = false :=
        Formula.substBot_of_isMAForm_hasFVar hxG (by simp [Formula.falsehood_def])
      refine .allIntro (hasFormula_imp_iff.mpr ⟨by simpa using hGma,
        hasFormula_imp_iff.mpr ⟨hasFormula_imp_iff.mpr
          ⟨System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hGma, by simp⟩, by simp⟩⟩)
        (by simp [hGbv, bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv])
        (by simp [hGnl, noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl])
        (by simp [hGwt, wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
          (ValidSys.ff (sys := .MA)).wt hGwt])
        (by simp [hxG, hxGF]) (fun _ hC ↦ by cases hC) hGx_prop
  exact refined_a_translation hDma hDF_imp_D hGprop hMain

/-! ### Generalized Multi-Formula Form (Remark 4.3) -/

private lemma isDefinite_multiAnd {Ds : List Formula}
    (hDs : ∀ D ∈ Ds, D.isDefinite = true) : (Formula.multiAnd Ds).isDefinite = true := by
  induction Ds with
  | nil => simp
  | cons D Ds ih =>
    cases Ds with
    | nil => simpa using hDs D List.mem_cons_self
    | cons D' Ds' =>
      simp only [Formula.multiAnd_cons_cons, Formula.isDefinite_and, Bool.and_eq_true]
      exact ⟨hDs D List.mem_cons_self, ih fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)⟩

private lemma isGoal_multiAnd {Gs : List Formula}
    (hGs : ∀ G ∈ Gs, G.isGoal = true) : (Formula.multiAnd Gs).isGoal = true := by
  induction Gs with
  | nil => simp
  | cons G Gs ih =>
    cases Gs with
    | nil => simpa using hGs G List.mem_cons_self
    | cons G' Gs' =>
      simp only [Formula.multiAnd_cons_cons, Formula.isGoal_and, Bool.and_eq_true]
      exact ⟨hGs G List.mem_cons_self, ih fun E hE ↦ hGs E (List.mem_cons_of_mem _ hE)⟩

private lemma noLooseBVar_multiAnd {k : ℕ} {As : List Formula}
    (hAs : ∀ A ∈ As, A.noLooseBVar k = true) : (Formula.multiAnd As).noLooseBVar k = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.noLooseBVar_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma wellTyped_multiAnd {As : List Formula}
    (hAs : ∀ A ∈ As, A.WellTyped = true) : (Formula.multiAnd As).WellTyped = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.wellTyped_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma bvarHasType_multiAnd {k : ℕ} {τ : Ty} {As : List Formula}
    (hAs : ∀ A ∈ As, A.bvarHasType k τ = true) :
    (Formula.multiAnd As).bvarHasType k τ = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.bvarHasType_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma substBot_multiAnd (S : Formula) : ∀ As : List Formula,
    (Formula.multiAnd As).substBot S = Formula.multiAnd (As.map (·.substBot S))
  | [] => by simp [Formula.top_def]
  | [_] => by simp
  | A :: B :: As => by
    simp only [Formula.multiAnd_cons_cons, Formula.substBot_and, List.map_cons]
    exact congrArg (Formula.and (A.substBot S)) (substBot_multiAnd S (B :: As))

private lemma derives_multiImp_elim {sys : System} {Γ : List Formula} (Ds : List Formula)
    (C : Formula) (h : Derives sys Γ (Formula.multiImp Ds C))
    (hDs : ∀ D ∈ Ds, Derives sys Γ D) : Derives sys Γ C := by
  induction Ds generalizing C with
  | nil => simpa using h
  | cons D Ds ih =>
    exact ih C (.impElim (by simpa using h) (hDs D List.mem_cons_self))
      fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)

private lemma derives_multiImp_intro {sys : System} {Γ : List Formula} (Ds : List Formula)
    {C : Formula} (hDs : ∀ D ∈ Ds, ValidSys sys D) (h : Derives sys (Ds.reverse ++ Γ) C) :
    Derives sys Γ (Formula.multiImp Ds C) := by
  induction Ds generalizing Γ with
  | nil => simpa using h
  | cons D Ds ih =>
    simp only [Formula.multiImp_cons]
    refine (hDs D List.mem_cons_self).impIntro
      (ih (fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)) ?_)
    simpa [List.reverse_cons, List.append_assoc] using h

private lemma derives_multiAnd_elim {sys : System} {Γ : List Formula} (As : List Formula)
    (h : Derives sys Γ (Formula.multiAnd As)) : ∀ A ∈ As, Derives sys Γ A := by
  induction As with
  | nil => intro _ hmem; cases hmem
  | cons A As ih =>
    cases As with
    | nil =>
      intro B hmem; simp only [List.mem_singleton] at hmem; subst hmem; simpa using h
    | cons A' As' =>
      intro B hmem; rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact .andElim0 (by simpa using h)
      · exact ih (.andElim1 (by simpa using h)) B hmem'

private lemma derives_multiAnd_intro {sys : System} {Γ : List Formula} (As : List Formula)
    (hAs : ∀ A ∈ As, Derives sys Γ A) : Derives sys Γ (Formula.multiAnd As) := by
  induction As with
  | nil => rw [Formula.multiAnd_nil]; exact .truth
  | cons A As ih =>
    cases As with
    | nil => rw [Formula.multiAnd_singleton]; exact hAs A List.mem_cons_self
    | cons A' As' =>
      rw [Formula.multiAnd_cons_cons]
      exact .andIntro (hAs A List.mem_cons_self) (ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE))

private lemma openFormula_multiAnd (k : ℕ) (u : Term) : ∀ As : List Formula,
    (Formula.multiAnd As).openFormula k u = Formula.multiAnd (As.map (·.openFormula k u))
  | [] => by simp [Formula.top_def]
  | [_] => by simp
  | A :: B :: As => by
    simp only [Formula.multiAnd_cons_cons, Formula.openFormula_and, List.map_cons]
    exact congrArg (Formula.and (A.openFormula k u)) (openFormula_multiAnd k u (B :: As))

private lemma openFormula_multiImp (k : ℕ) (u : Term) (Gs : List Formula) (C : Formula) :
    (Formula.multiImp Gs C).openFormula k u =
      Formula.multiImp (Gs.map (·.openFormula k u)) (C.openFormula k u) := by
  induction Gs with
  | nil => simp
  | cons G Gs ih => simp [ih]

private lemma valid_multiImp_bot_MA {τ : Ty} {Gs : List Formula}
    (hGs : ∀ G ∈ Gs, G.isGoal = true) (hGbv : ∀ G ∈ Gs, G.bvarHasType 0 τ = true)
    (hGnl : ∀ G ∈ Gs, G.noLooseBVar 1 = true) (hGwt : ∀ G ∈ Gs, G.WellTyped = true) :
    System.MA.HasFormula (Formula.multiImp Gs .bot) = true ∧
      (Formula.multiImp Gs .bot).bvarHasType 0 τ = true ∧
      (Formula.multiImp Gs .bot).noLooseBVar 1 = true ∧
      (Formula.multiImp Gs .bot).WellTyped = true := by
  induction Gs with
  | nil => simp
  | cons g gs ih =>
    have ih' := ih (fun e he ↦ hGs e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGbv e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGnl e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGwt e (List.mem_cons_of_mem _ he))
    simp only [Formula.multiImp_cons, Formula.bvarHasType_imp, Formula.noLooseBVar_imp,
      Formula.wellTyped_imp, Bool.and_eq_true]
    exact ⟨hasFormula_imp_iff.mpr
        ⟨by simpa using Formula.isGoal_imp_isMAForm (hGs g List.mem_cons_self), ih'.1⟩,
      ⟨hGbv g List.mem_cons_self, ih'.2.1⟩, ⟨hGnl g List.mem_cons_self, ih'.2.2.1⟩,
      ⟨hGwt g List.mem_cons_self, ih'.2.2.2⟩⟩

/-- **Remark 4.3**: Generalized multi-formula refined $A$-translation using `Formula.multiImp`
and `Formula.multiAnd`: from $\mathsf{MA}^\omega \vdash D_0 \to \dots \to D_{n-1} \to
\forall_x (G_0 \to \dots \to G_{m-1} \to \bot) \to \bot$ with $D_i \in \mathcal{D}$ and
$G_j \in \mathcal{G}$, deduce $\mathsf{HA}^\omega \vdash D_0^{\mathbf{F}} \to \dots \to
D_{n-1}^{\mathbf{F}} \to \exists_x (G_0^{\mathbf{F}} \wedge \dots \wedge G_{m-1}^{\mathbf{F}})$.
-/
theorem remark_refined_a_translation_multi {τ : Ty} {Ds Gs : List Formula}
    (hDs : ∀ D ∈ Ds, D.isDefinite = true) (hDnl : ∀ D ∈ Ds, D.noLooseBVar 0 = true)
    (hDwt : ∀ D ∈ Ds, D.WellTyped = true)
    (hGs : ∀ G ∈ Gs, G.isGoal = true) (hGbv : ∀ G ∈ Gs, G.bvarHasType 0 τ = true)
    (hGnl : ∀ G ∈ Gs, G.noLooseBVar 1 = true) (hGwt : ∀ G ∈ Gs, G.WellTyped = true)
    (hMain : Provable .MA (Formula.multiImp Ds (.imp (.all τ (Formula.multiImp Gs .bot)) .bot))) :
    Provable .HA (Formula.multiImp (Ds.map (·.substBot .falsehood))
      (.ex τ (Formula.multiAnd (Gs.map (·.substBot .falsehood))))) := by
  let D : Formula := Formula.multiAnd Ds
  let G : Formula := Formula.multiAnd Gs
  have hD : D.isDefinite = true := isDefinite_multiAnd hDs
  have hDnl' : D.noLooseBVar 0 = true := noLooseBVar_multiAnd hDnl
  have hDwt' : D.WellTyped = true := wellTyped_multiAnd hDwt
  have hG : G.isGoal = true := isGoal_multiAnd hGs
  have hGbv' : G.bvarHasType 0 τ = true := bvarHasType_multiAnd hGbv
  have hGnl' : G.noLooseBVar 1 = true := noLooseBVar_multiAnd hGnl
  have hGwt' : G.WellTyped = true := wellTyped_multiAnd hGwt
  have vD : ValidSys .MA D := ⟨by simpa using Formula.isDefinite_imp_isMAForm hD, hDnl', hDwt'⟩
  have hGma : G.isMAForm = true := Formula.isGoal_imp_isMAForm hG
  have hGimpBot_ma : System.MA.HasFormula (.imp G .bot) = true :=
    hasFormula_imp_iff.mpr ⟨by simpa using hGma, by simp⟩
  have vAllGbot : ValidSys .MA (.all τ (.imp G .bot)) :=
    ValidSys.all hGimpBot_ma (by simp [hGbv']) (by simp [hGnl']) (by simp [hGwt'])
  have hMain1 : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot)) := by
    rw [provable_iff] at hMain ⊢
    refine vD.impIntro (vAllGbot.impIntro ?_)
    refine .impElim (derives_multiImp_elim Ds (.imp (.all τ (Formula.multiImp Gs .bot)) .bot)
      (Derives.dWeak hMain) fun E hE ↦ derives_multiAnd_elim Ds vD.assume E hE) ?_
    obtain ⟨hGsMa, hGsBv, hGsNl, hGsWt⟩ := valid_multiImp_bot_MA hGs hGbv hGnl hGwt
    refine (ValidSys.all hGsMa hGsBv hGsNl hGsWt).allI
      (freshVar_spec List.mem_cons_self τ)
      (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
    let x := freshVar ((Formula.multiImp Gs .bot) :: [.all τ (.imp G .bot), D])
    rw [openFormula_multiImp, Formula.openFormula_bot]
    refine derives_multiImp_intro (Gs.map (·.openFormula 0 (.fvar x τ))) (fun E hE ↦ ?_) ?_
    · rcases List.mem_map.mp hE with ⟨g, hg, rfl⟩
      exact validMA_open0 (u := .fvar x τ) (by simp) (by simp)
        (Formula.isGoal_imp_isMAForm (hGs g hg)) (hGbv g hg) (hGnl g hg) (hGwt g hg)
    · have hAllx := dAllE (t := .fvar x τ) (vAllGbot.assume (Γ :=
        (Gs.map (·.openFormula 0 (.fvar x τ))).reverse ++ [.all τ (.imp G .bot), D])
        (hmem := by simp))
      rw [Formula.openFormula_imp, Formula.openFormula_bot] at hAllx
      refine .impElim hAllx ?_
      rw [show G.openFormula 0 (.fvar x τ) = Formula.multiAnd (Gs.map (·.openFormula 0 (.fvar x τ)))
        from openFormula_multiAnd 0 (.fvar x τ) Gs]
      exact derives_multiAnd_intro _ fun E hE ↦ by
        rcases List.mem_map.mp hE with ⟨g, hg, rfl⟩
        have vgx := validMA_open0 (u := .fvar x τ) (by simp) (by simp)
          (Formula.isGoal_imp_isMAForm (hGs g hg)) (hGbv g hg) (hGnl g hg) (hGwt g hg)
        exact vgx.assume (hmem := List.mem_append_left _
          (List.mem_reverse.mpr (List.mem_map_of_mem hg)))
  have hCor := corollary_refined_a_translation hD hDnl' hDwt' hG hGbv' hGnl' hGwt' hMain1
  rw [provable_iff] at hCor ⊢
  rw [substBot_multiAnd .falsehood Gs, substBot_multiAnd .falsehood Ds] at hCor
  refine derives_multiImp_intro (Ds.map (·.substBot .falsehood)) (fun E hE ↦ ?_) ?_
  · rcases List.mem_map.mp hE with ⟨d, hd, rfl⟩
    have hdna := isNAForm_substBot_ff (Formula.isDefinite_imp_isMAForm (hDs d hd))
    exact ⟨by simpa using Formula.isNAForm_imp_isHAForm hdna,
      noLooseBVar_substBot0 (ValidSys.ff (sys := .HA)).nl (hDnl d hd),
      wellTyped_substBot0 (ValidSys.ff (sys := .HA)).nl (ValidSys.ff (sys := .HA)).wt (hDwt d hd)⟩
  · refine .impElim (Derives.dWeak hCor) (derives_multiAnd_intro _ fun E hE ↦ ?_)
    rcases List.mem_map.mp hE with ⟨d, hd, rfl⟩
    have hdna := isNAForm_substBot_ff (Formula.isDefinite_imp_isMAForm (hDs d hd))
    have vdf : ValidSys .HA (d.substBot .falsehood) :=
      ⟨by simpa using Formula.isNAForm_imp_isHAForm hdna,
        noLooseBVar_substBot0 (ValidSys.ff (sys := .HA)).nl (hDnl d hd),
        wellTyped_substBot0 (ValidSys.ff (sys := .HA)).nl (ValidSys.ff (sys := .HA)).wt (hDwt d hd)⟩
    exact vdf.assume (hmem := List.mem_append_left _
      (List.mem_reverse.mpr (List.mem_map_of_mem hd)))

/-! ### Section 5.1.2 `Option ProofTerm` Combined Decision-and-Proof Extractors -/

/-- Target $\mathsf{MA}^\omega$-formula of Lemma 3.5 (`lem:set_props`) indexed by `DGRIKind`. -/
def dgriTarget : DGRIKind → Formula → Formula
  | .definite, D => .imp (D.substBot .falsehood) D
  | .goal, G => .imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)
  | .relevant, R => .imp (.imp (.neg (R.substBot .falsehood)) .bot) R
  | .irrelevant, I => .imp I (I.substBot .falsehood)

private lemma derives_dgriTarget_of_inDGRI (k : DGRIKind) {A : Formula}
    (hk : A.inDGRI k = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .MA [] (dgriTarget k A) := by
  cases k with
  | definite => exact derives_definite_prop (by simpa using hk) hnl hwt
  | goal => exact derives_goal_prop (by simpa using hk) hnl hwt
  | relevant => exact derives_relevant_prop (by simpa using hk) hnl hwt
  | irrelevant => exact derives_irrelevant_prop (by simpa using hk) hnl hwt

/-- Combined decision-and-proof extractor for $\mathcal{D}, \mathcal{G}, \mathcal{R}, \mathcal{I}$
(Section 5.1.2): decides `A.inDGRI k` (when `A` is locally closed and well-typed) and returns a
closed $\mathsf{MA}^\omega$-proof term `M : ProofTerm` proving the corresponding property from
Lemma 3.5 (`lem:set_props`). -/
noncomputable def extractDGRI (k : DGRIKind) (A : Formula) : Option ProofTerm :=
  if h : A.inDGRI k = true ∧ A.noLooseBVar 0 = true ∧ A.WellTyped = true then
    some (Classical.choose (derives_dgriTarget_of_inDGRI k h.1 h.2.1 h.2.2).exists_proofTerm)
  else none

/-- Combined decision-and-proof extractor for definite formulas $\mathcal{D}$
($D^{\mathbf{F}} \to D$). -/
noncomputable def extractDefinite (D : Formula) : Option ProofTerm := extractDGRI .definite D
/-- Combined decision-and-proof extractor for goal formulas $\mathcal{G}$
($G \to (G^{\mathbf{F}} \to \bot) \to \bot$). -/
noncomputable def extractGoal (G : Formula) : Option ProofTerm := extractDGRI .goal G
/-- Combined decision-and-proof extractor for relevant formulas $\mathcal{R}$
($(\neg R^{\mathbf{F}} \to \bot) \to R$). -/
noncomputable def extractRelevant (R : Formula) : Option ProofTerm := extractDGRI .relevant R
/-- Combined decision-and-proof extractor for irrelevant formulas $\mathcal{I}$
($I \to I^{\mathbf{F}}$). -/
noncomputable def extractIrrelevant (I : Formula) : Option ProofTerm := extractDGRI .irrelevant I

/-- Completeness of `extractDGRI`: it returns `some M` if and only if `A.inDGRI k = true` (and `A`
is locally closed and well-typed). -/
theorem extractDGRI_isSome_iff (k : DGRIKind) {A : Formula}
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    (extractDGRI k A).isSome = true ↔ A.inDGRI k = true := by
  rw [extractDGRI]; split <;> simp_all

/-- Soundness of `extractDGRI`: whenever `extractDGRI k A = some M`, `M` is a closed
$\mathsf{MA}^\omega$-proof term deriving the Lemma 3.5 formula for `(k, A)`. -/
theorem extractDGRI_sound (k : DGRIKind) {A : Formula} {M : ProofTerm}
    (h : extractDGRI k A = some M) :
    M.Proves .MA (dgriTarget k A) ∧ A.inDGRI k = true := by
  rw [extractDGRI] at h; split at h
  · next hk =>
    cases h
    have hex := (derives_dgriTarget_of_inDGRI k hk.1 hk.2.1 hk.2.2).exists_proofTerm
    have hSpec := Classical.choose_spec hex
    rw [ProofTerm.proves_iff]
    exact ⟨by simpa using hSpec, hk.1⟩
  · cases h

/-- Soundness of `extractDefinite`: returning `some M` certifies $D \in \mathcal{D}$ and
`M.Proves .MA (D^F → D)`. -/
theorem extractDefinite_sound {D : Formula} {M : ProofTerm} (h : extractDefinite D = some M) :
    M.Proves .MA (.imp (D.substBot .falsehood) D) ∧ D.isDefinite = true := by
  simpa [extractDefinite, dgriTarget] using extractDGRI_sound .definite h

/-- Soundness of `extractGoal`: returning `some M` certifies $G \in \mathcal{G}$ and
`M.Proves .MA (G → (G^F → ⊥) → ⊥)`. -/
theorem extractGoal_sound {G : Formula} {M : ProofTerm} (h : extractGoal G = some M) :
    M.Proves .MA (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) ∧ G.isGoal = true := by
  simpa [extractGoal, dgriTarget] using extractDGRI_sound .goal h

/-- Soundness of `extractRelevant`: returning `some M` certifies $R \in \mathcal{R}$ and
`M.Proves .MA ((¬R^F → ⊥) → R)`. -/
theorem extractRelevant_sound {R : Formula} {M : ProofTerm} (h : extractRelevant R = some M) :
    M.Proves .MA (.imp (.imp (.neg (R.substBot .falsehood)) .bot) R) ∧ R.isRelevant = true := by
  simpa [extractRelevant, dgriTarget] using extractDGRI_sound .relevant h

/-- Soundness of `extractIrrelevant`: returning `some M` certifies $I \in \mathcal{I}$ and
`M.Proves .MA (I → I^F)`. -/
theorem extractIrrelevant_sound {I : Formula} {M : ProofTerm} (h : extractIrrelevant I = some M) :
    M.Proves .MA (.imp I (I.substBot .falsehood)) ∧ I.isIrrelevant = true := by
  simpa [extractIrrelevant, dgriTarget] using extractDGRI_sound .irrelevant h

end Papers.arxiv_2605_20452
