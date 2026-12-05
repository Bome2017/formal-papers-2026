module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.Logics

/-!
# Frame Correspondence and Refutation of Descending-Sequence Formulas

Formalizes the Section 2.1 contrast between globally and locally constant domains for universal
instantiation, the correspondence between $\mathsf{MOD}$ and the Weak Limit Assumption,
Proposition 1, and Proposition 2
together with Remark 3 refuting $\mathsf{DS}$, $\mathsf{DS}_G$, and the infinite propositional
descending-sequence set over weakly Stalnakerian selection frames under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.SelectionFrame.validOnFrame_allElim_of_isGloballyConstant` and
  `Papers.arxiv_2602_04073.exists_stalnakerian_locallyConstant_not_validOnFrame_allElim`.
* `Papers.arxiv_2602_04073.SelectionFrame.validOnFrame_mod_iff_weakLimitAssumption` and
  `Papers.arxiv_2602_04073.SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian`.
* `Papers.arxiv_2602_04073.SelectionFrame.validSetOnFrame_qc2_iff`, `validSetOnFrame_qc2Eq_iff`,
  `validSetOnFrame_qc2vE_iff`, `validSetOnFrame_qc2vEq_iff`, `validSetOnFrame_qc2cE_iff`, and
  `validSetOnFrame_qc2cEq_iff`.
* `Papers.arxiv_2602_04073.SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian`,
  `validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian`, and `remark3PropSet_finite_satisfiable`.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 475, 732, 739–782, and 838–868 (`\label{prop:DS}`,
  Remark 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Set-Validity API and Universal Instantiation on Globally vs. Locally Constant Domains -/

/-- Unfolding characterization of `SelectionModel.ValidSetInModel`. -/
theorem SelectionModel.validSetInModel_iff {s : LangSig}
    {M : ConditionalLogic.SelectionStructure.{u, v}} {Γ : Set (Formula s)} :
    SelectionModel.ValidSetInModel M Γ ↔ ∀ φ ∈ Γ, SelectionModel.ValidInModel M φ := by
  rw [SelectionModel.validSetInModel_def]

/-- Unfolding characterization of `SelectionFrame.ValidSetOnFrame`. -/
theorem SelectionFrame.validSetOnFrame_iff {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} {Γ : Set (Formula s)} :
    SelectionFrame.ValidSetOnFrame F Γ ↔ ∀ φ ∈ Γ, SelectionFrame.ValidOnFrame F φ := by
  rw [SelectionFrame.validSetOnFrame_def]

/-- Unfolding characterization of `ValidInClass`. -/
theorem validInClass_iff {s : LangSig} {C : Set (ConditionalLogic.SelectionFrame.{u, v})}
    {Γ : Set (Formula s)} :
    ValidInClass C Γ ↔ ∀ F ∈ C, SelectionFrame.ValidSetOnFrame F Γ := by
  rw [validInClass_def]

private theorem validOnFrame_iff_all {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} {φ : Formula s} :
    SelectionFrame.ValidOnFrame F φ ↔
      ∀ (interp : PredicateInterp F.World F.Domain) (w : F.World)
        (g : VarAssignment F.Domain), SelectionModel.Satisfies ⟨F, interp⟩ w g φ := by
  simp only [SelectionFrame.validOnFrame_def, SelectionModel.validInModel_def]

/-- Classical universal instantiation $\forall x\,\phi \supset \phi[y/x]$ is valid on every
globally constant selection frame (`main.tex` line 475). -/
theorem SelectionFrame.validOnFrame_allElim_of_isGloballyConstant {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hgc : F.IsConstantDomain)
    (x y : ℕ) (φ : Formula s) :
    SelectionFrame.ValidOnFrame F (.imp (.all x φ) (φ.substSingle x y)) := by
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all,
    SelectionModel.satisfies_substSingle]
  exact fun hall ↦ hall (g y) (by rw [F.isConstantDomain_iff.mp hgc w]; trivial)

private theorem isGloballyConstant_of_validOnFrame_allElim {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (h : SelectionFrame.ValidOnFrame F
      (.imp (.all 0 (.predF 0)) ((Formula.predF 0 : Formula s).substSingle 0 1))) :
    F.IsConstantDomain := by
  rw [F.isConstantDomain_iff]; intro w; ext a; simp only [Set.mem_univ, iff_true]
  let interp : PredicateInterp F.World F.Domain
    | 1, _, u => {t | t 0 ∈ F.localDomain u}
    | _, _, _ => ∅
  let g : VarAssignment F.Domain := fun _ ↦ a
  have hval := validOnFrame_iff_all.mp h interp w g
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all,
    SelectionModel.satisfies_substSingle] at hval
  have hinst := hval fun b hb ↦ by
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred]
    simpa [interp] using hb
  rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hinst
  simpa [interp, g] using hinst

/-- There exists a Stalnakerian locally constant selection frame (`World := Bool`,
`Domain := Bool`, `localDomain _ := {true}`) on which $\forall x_0\,F(x_0) \supset F(x_0)[x_1/x_0]$
is not valid (`main.tex` line 475). -/
theorem exists_stalnakerian_locallyConstant_not_validOnFrame_allElim :
    ∃ F : ConditionalLogic.SelectionFrame.{0, 0},
      F.IsStalnakerian ∧ SelectionFrame.IsLocallyConstant F ∧
        ¬ SelectionFrame.ValidOnFrame F
          (.imp (.all 0 (.predF 0)) ((Formula.predF 0 : Formula .base).substSingle 0 1)) := by
  rcases exists_isLocallyConstant_not_isConstantDomain with ⟨F, hS, hLC, hnotGC⟩
  exact ⟨F, hS, hLC, fun hval ↦ hnotGC (isGloballyConstant_of_validOnFrame_allElim hval)⟩

/-! ### Shared Evaluation Helpers and $\mathsf{MOD}$ Correspondence -/

private noncomputable def defaultAssign (F : ConditionalLogic.SelectionFrame.{u, v}) :
    VarAssignment F.Domain :=
  fun _ ↦ Classical.choice F.nonemptyDomain

private def nullaryInterp (F : ConditionalLogic.SelectionFrame.{u, v}) (P : ℕ → Set F.World) :
    PredicateInterp F.World F.Domain :=
  fun n i u ↦ {_t : Fin n → F.Domain | n = 0 ∧ u ∈ P i}

private theorem truthSet_nullaryInterp {s : LangSig} (F : ConditionalLogic.SelectionFrame.{u, v})
    (P : ℕ → Set F.World) (i : ℕ) (g : VarAssignment F.Domain) :
    SelectionModel.truthSet ⟨F, nullaryInterp F P⟩ (.nullaryPred i : Formula s) g = P i := by
  ext u; rw [SelectionModel.mem_truthSet_iff, Formula.nullaryPred_def,
    SelectionModel.satisfies_pred]; simp [nullaryInterp]

private theorem truthSet_neg_eq {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (φ : Formula s) (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (.neg φ) g = (SelectionModel.truthSet M φ g)ᶜ := by ext u; simp

private theorem truthSet_or_eq {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (φ ψ : Formula s) (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (φ.or ψ) g =
      SelectionModel.truthSet M φ g ∪ SelectionModel.truthSet M ψ g := by ext u; simp

private theorem satisfies_nec_iff_sel_neg_eq_empty {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g (.nec φ) ↔
      M.frame.sel (SelectionModel.truthSet M (.neg φ) g) w = ∅ := by
  rw [Formula.nec_def, SelectionModel.satisfies_would, SelectionModel.truthSet_bot,
    Set.subset_empty_iff]

private theorem satisfies_pos_iff_sel_nonempty {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (w : M.frame.World)
    (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    SelectionModel.Satisfies M w g (.pos φ) ↔
      (M.frame.sel (SelectionModel.truthSet M φ g) w).Nonempty := by
  rw [Formula.pos_def, SelectionModel.satisfies_neg, SelectionModel.satisfies_would,
    SelectionModel.truthSet_bot, Set.subset_empty_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty]

private theorem notMem_of_wla {F : ConditionalLogic.SelectionFrame.{u, v}}
    (hwla : F.HasWeakLimitAssumption) {A P : Set F.World} {w v : F.World}
    (hemp : F.sel A w = ∅) (hvP : v ∈ F.sel P w) (hvA : v ∈ A) : False := by
  have hmem : v ∈ A ∩ F.sel P w := ⟨hvA, hvP⟩
  rwa [F.hasWeakLimitAssumption_iff.mp hwla A P w hemp] at hmem

/-- Frame correspondence for $\mathsf{MOD}$ (`main.tex` line 732): a selection frame validates
$\Box\phi \supset (\psi > \phi)$ for all $\phi, \psi$ iff it satisfies `HasWeakLimitAssumption`.
-/
theorem SelectionFrame.validOnFrame_mod_iff_weakLimitAssumption {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    (∀ φ ψ : Formula s, SelectionFrame.ValidOnFrame F (.imp (.nec φ) (.would ψ φ))) ↔
      F.HasWeakLimitAssumption := by
  rw [F.hasWeakLimitAssumption_iff]
  refine ⟨fun hmod P Q w hP ↦ ?_, fun hwla φ ψ ↦ validOnFrame_iff_all.mpr fun interp w g ↦ ?_⟩
  · let Pseq : ℕ → Set F.World := fun i ↦ if i = 0 then Pᶜ else Q
    let g := defaultAssign F
    have hinst := validOnFrame_iff_all.mp (hmod (.nullaryPred 0) (.nullaryPred 1))
      (nullaryInterp F Pseq) w g
    rw [SelectionModel.satisfies_imp, satisfies_nec_iff_sel_neg_eq_empty,
      SelectionModel.satisfies_would, truthSet_neg_eq,
      truthSet_nullaryInterp F Pseq 0 g, truthSet_nullaryInterp F Pseq 1 g] at hinst
    simp only [Pseq, ↓reduceIte, compl_compl] at hinst
    ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun huP huQ ↦ hinst hP huQ huP
  · rw [SelectionModel.satisfies_imp, satisfies_nec_iff_sel_neg_eq_empty,
      SelectionModel.satisfies_would]
    intro hempty u huQ; by_contra huφ
    exact notMem_of_wla (F.hasWeakLimitAssumption_iff.mpr hwla) hempty huQ
      (by rwa [truthSet_neg_eq])

/-! ### Frame Correspondence -/

private theorem satisfies_conjList_iff {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (ψs : List (Formula s)) :
    SelectionModel.Satisfies M w g (Formula.conjList ψs) ↔
      ∀ ψ ∈ ψs, SelectionModel.Satisfies M w g ψ := by
  induction ψs <;> simp [*]

private theorem validOnFrame_mp {s : LangSig} {F : ConditionalLogic.SelectionFrame.{u, v}}
    {φ ψ : Formula s} (hφ : SelectionFrame.ValidOnFrame F φ)
    (himp : SelectionFrame.ValidOnFrame F (.imp φ ψ)) : SelectionFrame.ValidOnFrame F ψ :=
  validOnFrame_iff_all.mpr fun interp w g ↦
    (SelectionModel.satisfies_imp ⟨F, interp⟩ w g φ ψ).mp
      (validOnFrame_iff_all.mp himp interp w g) (validOnFrame_iff_all.mp hφ interp w g)

private theorem validOnFrame_cnec {s : LangSig} {F : ConditionalLogic.SelectionFrame.{u, v}}
    (φ : Formula s) (ψs : List (Formula s)) (χ : Formula s)
    (h : SelectionFrame.ValidOnFrame F (.imp (Formula.conjList ψs) χ)) :
    SelectionFrame.ValidOnFrame F
      (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ)) := by
  rw [validOnFrame_iff_all] at h ⊢; intro interp w g
  rw [SelectionModel.satisfies_imp, satisfies_conjList_iff, SelectionModel.satisfies_would]
  intro hmap u hu
  refine (SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mpr ?_
  refine (SelectionModel.satisfies_imp ⟨F, interp⟩ u g _ χ).mp (h interp u g) ?_
  rw [satisfies_conjList_iff]
  exact fun ψ hψ ↦ (SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mp
    ((SelectionModel.satisfies_would ⟨F, interp⟩ w g φ ψ).mp
      (hmap (.would φ ψ) (List.mem_map_of_mem hψ)) hu)

/-- Frame correspondence for the propositional conditional fragment $\mathsf{C2}$
(`\label{Proposition:FrameCorrespondence}`, `main.tex` lines 767–781). -/
theorem SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian {s : LangSig}
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    (∀ φ : Formula s, C2Proves φ → SelectionFrame.ValidOnFrame F φ) ↔
      F.IsWeaklyStalnakerian := by
  refine ⟨fun hc2 ↦ ?_, fun hWS φ hprov ↦ ?_⟩
  · rw [F.isWeaklyStalnakerian_iff]; let g := defaultAssign F
    have hsuc : F.HasSuccess := F.hasSuccess_iff.mpr fun P w ↦ by
      have h := validOnFrame_iff_all.mp (hc2 _ (.idAx (.nullaryPred 0)))
        (nullaryInterp F (fun _ ↦ P)) w g
      simpa [SelectionModel.satisfies_would, truthSet_nullaryInterp] using h
    have hwc : F.HasWeakCentering := F.hasWeakCentering_iff.mpr fun P w hwP ↦ by
      by_contra hwnot
      let Pseq : ℕ → Set F.World := fun i ↦ if i = 0 then P else ({w} : Set F.World)ᶜ
      have h := validOnFrame_iff_all.mp (hc2 _ (.cen (.nullaryPred 0) (.nullaryPred 1)))
        (nullaryInterp F Pseq) w g
      rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_would,
        SelectionModel.satisfies_imp, ← SelectionModel.mem_truthSet_iff,
        ← SelectionModel.mem_truthSet_iff, truthSet_nullaryInterp F Pseq 0 g,
        truthSet_nullaryInterp F Pseq 1 g] at h
      simp only [Pseq, ↓reduceIte, one_ne_zero] at h
      exact h (fun u hu hwu ↦ hwnot (hwu ▸ hu)) hwP rfl
    have hcso_step : ∀ (P Q : Set F.World) (w : F.World),
        F.sel P w ⊆ Q → F.sel Q w ⊆ P → F.sel Q w ⊆ F.sel P w := fun P Q w hPQ hQP ↦ by
      let Pseq : ℕ → Set F.World | 0 => P | 1 => Q | _ => F.sel P w
      have h := validOnFrame_iff_all.mp
        (hc2 _ (.cso (.nullaryPred 0) (.nullaryPred 1) (.nullaryPred 2)))
        (nullaryInterp F Pseq) w g
      simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_and,
        SelectionModel.satisfies_would, truthSet_nullaryInterp] at h
      exact h ⟨hPQ, hQP, Set.Subset.rfl⟩
    have hunif : F.HasUniformity := F.hasUniformity_iff.mpr fun P Q w hPQ hQP ↦
      Set.Subset.antisymm (hcso_step Q P w hQP hPQ) (hcso_step P Q w hPQ hQP)
    have huniq : F.HasUniqueness := F.hasUniqueness_iff.mpr fun P w {u₁ u₂} hu₁ hu₂ ↦ by
      let Pseq : ℕ → Set F.World := fun i ↦ if i = 0 then P else {u₂}
      have h := validOnFrame_iff_all.mp (hc2 _ (.cem (.nullaryPred 0) (.nullaryPred 1)))
        (nullaryInterp F Pseq) w g
      rw [SelectionModel.satisfies_or, SelectionModel.satisfies_would,
        SelectionModel.satisfies_would, truthSet_neg_eq,
        truthSet_nullaryInterp F Pseq 0 g, truthSet_nullaryInterp F Pseq 1 g] at h
      simp only [Pseq, ↓reduceIte, one_ne_zero] at h
      exact h.elim (fun hpos ↦ hpos hu₁) (fun hneg ↦ False.elim (hneg hu₂ rfl))
    exact ⟨hsuc, hwc, hunif, huniq⟩
  · rw [F.isWeaklyStalnakerian_iff, F.hasSuccess_iff, F.hasWeakCentering_iff,
      F.hasUniformity_iff, F.hasUniqueness_iff] at hWS
    rcases hWS with ⟨hsuc, hwc, hunif, huniq⟩
    exact hprov.rec
      (fun hp ↦ validOnFrame_iff_all.mpr fun interp w g ↦
        SelectionModel.satisfies_of_isTautologyInstance ⟨F, interp⟩ w g hp)
      (fun _ ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        rw [SelectionModel.satisfies_would]; exact hsuc _ w)
      (fun _ _ _ ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_and,
          SelectionModel.satisfies_would]
        exact fun ⟨h1, h2, h3⟩ ↦ hunif _ _ w h1 h2 ▸ h3)
      (fun _ _ ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_would]
        exact fun hsub hα ↦ (SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mp
          (hsub (hwc _ w ((SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mpr hα))))
      (fun α β ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        rw [SelectionModel.satisfies_or, SelectionModel.satisfies_would,
          SelectionModel.satisfies_would, truthSet_neg_eq]
        by_cases hsub : F.sel (SelectionModel.truthSet ⟨F, interp⟩ α g) w ⊆
            SelectionModel.truthSet ⟨F, interp⟩ β g
        · exact Or.inl hsub
        · rw [Set.not_subset] at hsub; rcases hsub with ⟨u, huα, huβ⟩
          exact Or.inr fun u' hu'α ↦ huniq _ w hu'α huα ▸ huβ)
      (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)

private theorem truthSet_update_of_notMem {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) {φ : Formula s}
    {g : VarAssignment M.frame.Domain} {x : ℕ} (hx : x ∉ φ.freeVars)
    (a : M.frame.Domain) :
    SelectionModel.truthSet M φ (Function.update g x a) = SelectionModel.truthSet M φ g :=
  SelectionModel.truthSet_congr M fun z hz ↦ by
    have hzx : z ≠ x := fun h ↦ hx (h ▸ hz); simp [Function.update_of_ne hzx]

private theorem satisfies_update_of_notMem {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) {w : M.frame.World} {φ : Formula s}
    {g : VarAssignment M.frame.Domain} {x : ℕ} (hx : x ∉ φ.freeVars) (a : M.frame.Domain) :
    SelectionModel.Satisfies M w (Function.update g x a) φ ↔
      SelectionModel.Satisfies M w g φ := by
  rw [← SelectionModel.mem_truthSet_iff, truthSet_update_of_notMem M hx a,
    SelectionModel.mem_truthSet_iff]

private theorem validOnFrame_barcan_of_isGloballyConstant {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hgc : F.IsConstantDomain)
    {x : ℕ} {φ ψ : Formula s} (hx : x ∉ φ.freeVars) :
    SelectionFrame.ValidOnFrame F (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ))) := by
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all, SelectionModel.satisfies_would]
  intro hall u hu; rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_all]; intro a _
  have haw : a ∈ F.localDomain w := by rw [F.isConstantDomain_iff.mp hgc w]; trivial
  have hw_sub := (SelectionModel.satisfies_would ⟨F, interp⟩ w _ φ ψ).mp (hall a haw)
  rw [truthSet_update_of_notMem ⟨F, interp⟩ hx a] at hw_sub
  exact (SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mp (hw_sub hu)

private theorem validOnFrame_modalBarcan_of_isWeaklyStalnakerian_isGloballyConstant {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hWS : F.IsWeaklyStalnakerian)
    (hgc : F.IsConstantDomain) (x : ℕ) (φ : Formula s) :
    SelectionFrame.ValidOnFrame F (.imp (.all x (.nec φ)) (.nec (.all x φ))) := by
  have hwla := SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS
  have hsuc : ∀ P w, F.sel P w ⊆ P :=
    F.hasSuccess_iff.mp (F.isWeaklyStalnakerian_iff.mp hWS).1
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all,
    satisfies_nec_iff_sel_neg_eq_empty]
  intro hall; ext w'; simp only [Set.mem_empty_iff_false, iff_false]; intro hw'
  have hw'_neg : ¬ SelectionModel.Satisfies ⟨F, interp⟩ w' g (.all x φ) := by
    have hmem := hsuc (SelectionModel.truthSet ⟨F, interp⟩ (.neg (.all x φ)) g) w hw'
    rwa [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg] at hmem
  rw [SelectionModel.satisfies_all] at hw'_neg; push Not at hw'_neg
  rcases hw'_neg with ⟨a, _, hnφ⟩
  have haw : a ∈ F.localDomain w := by rw [F.isConstantDomain_iff.mp hgc w]; trivial
  exact notMem_of_wla hwla ((satisfies_nec_iff_sel_neg_eq_empty ⟨F, interp⟩ w _ φ).mp (hall a haw))
    hw' ((SelectionModel.mem_truthSet_iff ⟨F, interp⟩).mpr
      ((SelectionModel.satisfies_neg ⟨F, interp⟩ w' _ φ).mpr hnφ))

private theorem update_update_congr_on_body {s : LangSig} {D : Type v} (g : VarAssignment D)
    {x y : ℕ} {φ : Formula s} (hyφ : y ∉ (Formula.all x φ).freeVars) (a : D) :
    ∀ u ∈ φ.freeVars,
      Function.update (Function.update g y a) x a u = Function.update g x a u := by
  intro u hu; by_cases hux : u = x
  · subst hux; simp
  · have huy : u ≠ y := fun h ↦ hyφ (by
      rw [Formula.freeVars_all]; exact Finset.mem_erase.mpr ⟨h ▸ hux, h ▸ hu⟩)
    simp [Function.update_of_ne hux, Function.update_of_ne huy]

private theorem validOnFrame_allIntro_const {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} {x y : ℕ} {ψ φ : Formula s}
    (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars)
    (ih : SelectionFrame.ValidOnFrame F (.imp ψ (φ.substSingle x y))) :
    SelectionFrame.ValidOnFrame F (.imp ψ (.all x φ)) := by
  rw [validOnFrame_iff_all] at ih ⊢; intro interp w g
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all]; intro hψ a _
  have hsub := (SelectionModel.satisfies_imp ⟨F, interp⟩ w _ ψ _).mp
    (ih interp w (Function.update g y a)) ((satisfies_update_of_notMem ⟨F, interp⟩ hyψ a).mpr hψ)
  rw [SelectionModel.satisfies_substSingle, Function.update_self] at hsub
  exact (SelectionModel.satisfies_congr ⟨F, interp⟩ (update_update_congr_on_body g hyφ a)).mp hsub

private theorem validOnFrame_eqRefl {F : ConditionalLogic.SelectionFrame.{u, v}} (x : ℕ) :
    SelectionFrame.ValidOnFrame F (.eqPred x x) :=
  validOnFrame_iff_all.mpr fun interp w g ↦
    (SelectionModel.satisfies_eqPred ⟨F, interp⟩ w g x x).mpr rfl

private theorem validOnFrame_eqSubst {F : ConditionalLogic.SelectionFrame.{u, v}} (x y : ℕ)
    (φ : Formula .withEq) :
    SelectionFrame.ValidOnFrame F (.imp (.eqPred x y) (φ.iff (φ.substSingle x y))) := by
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_eqPred,
    SelectionModel.satisfies_iff, SelectionModel.satisfies_substSingle]; intro hxy
  have hupd : Function.update g x (g y) = g := by funext z; by_cases hzx : z = x <;> simp [hzx, hxy]
  rw [hupd]

private theorem validOnFrame_necNeq_of_success {F : ConditionalLogic.SelectionFrame.{u, v}}
    (hsuc : F.HasSuccess) (x y : ℕ) :
    SelectionFrame.ValidOnFrame F (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))) := by
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_neg, SelectionModel.satisfies_eqPred,
    satisfies_nec_iff_sel_neg_eq_empty]
  intro hne; ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
  have hmem := F.hasSuccess_iff.mp hsuc _ w hu
  rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg, SelectionModel.satisfies_neg,
    SelectionModel.satisfies_eqPred, not_not] at hmem; exact hne hmem

private theorem validOnFrame_identityAxiom_of_success {vs : VarDomSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess) {φ : Formula vs.toLangSig}
    (h : IdentityAxiom vs φ) : SelectionFrame.ValidOnFrame F φ :=
  h.rec validOnFrame_eqRefl validOnFrame_eqSubst (validOnFrame_necNeq_of_success hsuc)

private theorem validOnFrame_allElim_var (vs : VarDomSig)
    {F : ConditionalLogic.SelectionFrame.{u, v}} (x y : ℕ) (φ : Formula vs.toLangSig) :
    SelectionFrame.ValidOnFrame F
      (.imp ((Formula.all x φ).and (vs.exForm y)) (φ.substSingle x y)) := by
  refine validOnFrame_iff_all.mpr fun interp w g ↦ ?_
  rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_and, SelectionModel.satisfies_all,
    SelectionModel.satisfies_exForm, SelectionModel.satisfies_substSingle]
  exact fun ⟨hall, hgy⟩ ↦ hall (g y) hgy

private theorem satisfies_nestedWould_all_of_exForm (vs : VarDomSig)
    (M : ConditionalLogic.SelectionStructure.{u, v})
    {x y : ℕ} {αs : List (Formula vs.toLangSig)} {φ : Formula vs.toLangSig}
    (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
    ∀ (u : M.frame.World) (g : VarAssignment M.frame.Domain),
      (∀ a : M.frame.Domain, SelectionModel.Satisfies M u (Function.update g y a)
        (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
      SelectionModel.Satisfies M u g (Formula.nestedWould αs (.all x φ)) := by
  induction αs with
  | nil =>
      intro u g hall; simp only [Formula.nestedWould_nil, SelectionModel.satisfies_all] at hall ⊢
      intro a ha; have ha' := hall a
      rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_exForm,
        SelectionModel.satisfies_substSingle, Function.update_self] at ha'
      exact (SelectionModel.satisfies_congr M (update_update_congr_on_body g hyφ a)).mp (ha' ha)
  | cons α αs ih =>
      intro u g hall; simp only [Formula.nestedWould_cons, SelectionModel.satisfies_would] at hall ⊢
      intro u' hu'; rw [SelectionModel.mem_truthSet_iff]
      refine ih (fun β hβ ↦ hyα β (List.mem_cons_of_mem α hβ)) u' g fun a ↦ ?_
      exact (SelectionModel.mem_truthSet_iff M).mp
        (hall a ((truthSet_update_of_notMem M (hyα α List.mem_cons_self) a).symm ▸ hu'))

private theorem validOnFrame_allIntro_var (vs : VarDomSig)
    {F : ConditionalLogic.SelectionFrame.{u, v}}
    {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
    {φ : Formula vs.toLangSig} (hyα : ∀ α ∈ αs, y ∉ α.freeVars)
    (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars)
    (ih : SelectionFrame.ValidOnFrame F
      (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y))))) :
    SelectionFrame.ValidOnFrame F (.imp ψ (Formula.nestedWould αs (.all x φ))) := by
  rw [validOnFrame_iff_all] at ih ⊢; intro interp w g; rw [SelectionModel.satisfies_imp]
  exact fun hψ ↦ satisfies_nestedWould_all_of_exForm vs ⟨F, interp⟩ hyα hyφ w g fun a ↦
    (SelectionModel.satisfies_imp ⟨F, interp⟩ w _ ψ _).mp
      (ih interp w (Function.update g y a)) ((satisfies_update_of_notMem ⟨F, interp⟩ hyψ a).mpr hψ)

/-- Frame correspondence for $\mathsf{QC2}$ (`\label{Proposition:FrameCorrespondence}`,
`main.tex` line 742). -/
theorem SelectionFrame.validSetOnFrame_qc2_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2Logic ↔
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2Logic_iff]
  refine ⟨fun hval ↦
      ⟨(SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .base)).mp
        fun φ hφ ↦ hval φ hφ.toQC2,
      isGloballyConstant_of_validOnFrame_allElim (hval _ (.allElim 0 1 (.predF 0)))⟩, ?_⟩
  rintro ⟨hWS, hGC⟩ φ hprov
  have hc2 := (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .base)).mpr hWS
  exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
    (SelectionFrame.validOnFrame_allElim_of_isGloballyConstant hGC)
    (fun hx ↦ validOnFrame_barcan_of_isGloballyConstant hGC hx)
    (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ validOnFrame_allIntro_const hyψ hyφ)

/-- Frame correspondence for the outer-modal Barcan repair $\mathsf{QC2}_{\Box\mathrm{BF}}$. -/
theorem SelectionFrame.validSetOnFrame_qc2ModalBF_iff
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2ModalBFLogic ↔
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2ModalBFLogic_iff]
  refine ⟨fun hval ↦
      ⟨(SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .base)).mp
        fun φ hφ ↦ hval φ hφ.toQC2ModalBF,
      isGloballyConstant_of_validOnFrame_allElim (hval _ (.allElim 0 1 (.predF 0)))⟩, ?_⟩
  rintro ⟨hWS, hGC⟩ φ hprov
  have hc2 := (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .base)).mpr hWS
  exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
    (SelectionFrame.validOnFrame_allElim_of_isGloballyConstant hGC)
    (validOnFrame_modalBarcan_of_isWeaklyStalnakerian_isGloballyConstant hWS hGC)
    (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ validOnFrame_allIntro_const hyψ hyφ)

/-- Frame correspondence for $\mathsf{QC2_=}$ (`\label{Proposition:FrameCorrespondence}`,
`main.tex` line 742). -/
theorem SelectionFrame.validSetOnFrame_qc2Eq_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2EqLogic ↔
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2EqLogic_iff]
  refine ⟨fun hval ↦
      ⟨(SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .withEq)).mp
        fun φ hφ ↦ hval φ hφ.toQC2Eq,
      isGloballyConstant_of_validOnFrame_allElim (hval _ (.allElim 0 1 (.predF 0)))⟩, ?_⟩
  rintro ⟨hWS, hGC⟩ φ hprov
  have hc2 := (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .withEq)).mpr hWS
  have hsuc : F.HasSuccess := (F.isWeaklyStalnakerian_iff.mp hWS).1
  exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
    (SelectionFrame.validOnFrame_allElim_of_isGloballyConstant hGC)
    (fun hx ↦ validOnFrame_barcan_of_isGloballyConstant hGC hx)
    validOnFrame_eqRefl validOnFrame_eqSubst (validOnFrame_necNeq_of_success hsuc)
    (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ validOnFrame_allIntro_const hyψ hyφ)

/-- Frame correspondence for $\mathsf{QC2}_{=,\Box\mathrm{BF}}$. -/
theorem SelectionFrame.validSetOnFrame_qc2EqModalBF_iff
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2EqModalBFLogic ↔
      F.IsWeaklyStalnakerian ∧ F.IsConstantDomain := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2EqModalBFLogic_iff]
  refine ⟨fun hval ↦
      ⟨(SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .withEq)).mp
        fun φ hφ ↦ hval φ hφ.toQC2EqModalBF,
      isGloballyConstant_of_validOnFrame_allElim (hval _ (.allElim 0 1 (.predF 0)))⟩, ?_⟩
  rintro ⟨hWS, hGC⟩ φ hprov
  have hc2 := (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := .withEq)).mpr hWS
  have hsuc : F.HasSuccess := (F.isWeaklyStalnakerian_iff.mp hWS).1
  exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
    (SelectionFrame.validOnFrame_allElim_of_isGloballyConstant hGC)
    (validOnFrame_modalBarcan_of_isWeaklyStalnakerian_isGloballyConstant hWS hGC)
    validOnFrame_eqRefl validOnFrame_eqSubst (validOnFrame_necNeq_of_success hsuc)
    (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ validOnFrame_allIntro_const hyψ hyφ)

/-- Parametric frame correspondence for the variable-domain systems $\mathsf{QC2^v_{E/=}}$. -/
theorem SelectionFrame.validOnFrame_qc2v_iff (vs : VarDomSig)
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    (∀ φ : Formula vs.toLangSig, QC2vProves vs φ → SelectionFrame.ValidOnFrame F φ) ↔
      F.IsWeaklyStalnakerian := by
  refine ⟨fun hval ↦
      (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := vs.toLangSig)).mp
        fun φ hφ ↦ hval φ (hφ.toQC2v vs),
    fun hWS φ hprov ↦ ?_⟩
  have hc2 :=
    (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := vs.toLangSig)).mpr hWS
  have hsuc : F.HasSuccess := (F.isWeaklyStalnakerian_iff.mp hWS).1
  exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
    (validOnFrame_allElim_var vs) (validOnFrame_identityAxiom_of_success hsuc)
    (fun _ _ ↦ validOnFrame_mp) (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
    (fun hyα hyψ hyφ _ ↦ validOnFrame_allIntro_var vs hyα hyψ hyφ)

/-- Frame correspondence for $\mathsf{QC2^v_E}$ (`main.tex` line 743). -/
theorem SelectionFrame.validSetOnFrame_qc2vE_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2vELogic ↔ F.IsWeaklyStalnakerian := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2vELogic_iff]
  exact SelectionFrame.validOnFrame_qc2v_iff .withE F

/-- Frame correspondence for $\mathsf{QC2^v_=}$ (`main.tex` line 743). -/
theorem SelectionFrame.validSetOnFrame_qc2vEq_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2vEqLogic ↔ F.IsWeaklyStalnakerian := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2vEqLogic_iff]
  exact SelectionFrame.validOnFrame_qc2v_iff .withEq F

/-- Parametric frame correspondence for the locally constant systems $\mathsf{QC2^c_{E/=}}$. -/
theorem SelectionFrame.validOnFrame_qc2c_iff (vs : VarDomSig)
    (F : ConditionalLogic.SelectionFrame.{u, v}) :
    (∀ φ : Formula vs.toLangSig, QC2cProves vs φ → SelectionFrame.ValidOnFrame F φ) ↔
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F := by
  refine ⟨fun hval ↦ ?_, fun ⟨hWS, hSLC⟩ φ hprov ↦ ?_⟩
  · have hWS : F.IsWeaklyStalnakerian :=
      (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := vs.toLangSig)).mp
        fun φ hφ ↦ hval φ (hφ.toQC2c vs)
    have hwla := SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS
    let interp0 : PredicateInterp F.World F.Domain := fun _ _ _ ↦ ∅
    rw [SelectionFrame.isSelLocallyConstant_def, SelectionFrame.isSelNonDecreasing_def,
      SelectionFrame.isSelNonIncreasing_def]
    refine ⟨hWS, fun w v hv a haw ↦ ?_, fun w v hv a hav ↦ ?_⟩
    · rcases (SelectionFrame.selReach_iff F).mp hv with ⟨P, hvP⟩
      by_contra hav; let g : VarAssignment F.Domain := fun _ ↦ a
      have h := validOnFrame_iff_all.mp (hval _ (.nondec 0)) interp0 w g
      rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_exForm,
        satisfies_nec_iff_sel_neg_eq_empty] at h
      exact notMem_of_wla hwla (h haw) hvP ((SelectionModel.mem_truthSet_iff ⟨F, interp0⟩).mpr
        ((SelectionModel.satisfies_neg ⟨F, interp0⟩ v g _).mpr
          (mt (SelectionModel.satisfies_exForm ⟨F, interp0⟩ v g vs 0).mp hav)))
    · rcases (SelectionFrame.selReach_iff F).mp hv with ⟨P, hvP⟩
      by_contra haw; let g : VarAssignment F.Domain := fun _ ↦ a
      have h := validOnFrame_iff_all.mp (hval _ (.noninc 0)) interp0 w g
      rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_neg,
        SelectionModel.satisfies_exForm, satisfies_nec_iff_sel_neg_eq_empty] at h
      exact notMem_of_wla hwla (h haw) hvP ((SelectionModel.mem_truthSet_iff ⟨F, interp0⟩).mpr
        ((SelectionModel.satisfies_neg ⟨F, interp0⟩ v g _).mpr fun hn ↦
          ((SelectionModel.satisfies_neg ⟨F, interp0⟩ v g _).mp hn)
            ((SelectionModel.satisfies_exForm ⟨F, interp0⟩ v g vs 0).mpr hav)))
  · have hc2 :=
      (SelectionFrame.validOnFrame_c2_iff_isWeaklyStalnakerian F (s := vs.toLangSig)).mpr hWS
    have hsuc : F.HasSuccess := (F.isWeaklyStalnakerian_iff.mp hWS).1
    have hsuc_apply := F.hasSuccess_iff.mp hsuc
    rw [SelectionFrame.isSelLocallyConstant_def, SelectionFrame.isSelNonDecreasing_def,
      SelectionFrame.isSelNonIncreasing_def] at hSLC
    rcases hSLC with ⟨hnd, hni⟩
    exact hprov.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
      (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β)) (fun α β ↦ hc2 _ (.cem α β))
      (validOnFrame_allElim_var vs)
      (fun x ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_exForm,
          satisfies_nec_iff_sel_neg_eq_empty]
        intro hgx; ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
        have hmem := hsuc_apply _ w hv
        rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
          SelectionModel.satisfies_exForm] at hmem
        exact hmem (hnd w v ((SelectionFrame.selReach_iff F).mpr ⟨_, hv⟩) hgx))
      (fun x ↦ validOnFrame_iff_all.mpr fun interp w g ↦ by
        rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_neg,
          SelectionModel.satisfies_exForm, satisfies_nec_iff_sel_neg_eq_empty]
        intro hgx; ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
        have hmem := hsuc_apply _ w hv
        rw [SelectionModel.mem_truthSet_iff, SelectionModel.satisfies_neg,
          SelectionModel.satisfies_neg, SelectionModel.satisfies_exForm, not_not] at hmem
        exact hgx (hni w v ((SelectionFrame.selReach_iff F).mpr ⟨_, hv⟩) hmem))
      (validOnFrame_identityAxiom_of_success hsuc) (fun _ _ ↦ validOnFrame_mp)
      (fun α ψs χ _ ↦ validOnFrame_cnec α ψs χ)
      (fun hyα hyψ hyφ _ ↦ validOnFrame_allIntro_var vs hyα hyψ hyφ)

/-- Frame correspondence for $\mathsf{QC2^c_E}$ (`main.tex` line 743). -/
theorem SelectionFrame.validSetOnFrame_qc2cE_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2cELogic ↔
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2cELogic_iff]
  exact SelectionFrame.validOnFrame_qc2c_iff .withE F

/-- Frame correspondence for $\mathsf{QC2^c_=}$ (`main.tex` line 743). -/
theorem SelectionFrame.validSetOnFrame_qc2cEq_iff (F : ConditionalLogic.SelectionFrame.{u, v}) :
    SelectionFrame.ValidSetOnFrame F qc2cEqLogic ↔
      F.IsWeaklyStalnakerian ∧ SelectionFrame.IsSelLocallyConstant F := by
  simp only [SelectionFrame.validSetOnFrame_iff, mem_qc2cEqLogic_iff]
  exact SelectionFrame.validOnFrame_qc2c_iff .withEq F

/-- Over any Stalnakerian selection frame, $\mathsf{QC2^c_E}$ characterizes `IsLocallyConstant`. -/
theorem SelectionFrame.validSetOnFrame_qc2cE_iff_of_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hS : F.IsStalnakerian) :
    SelectionFrame.ValidSetOnFrame F qc2cELogic ↔ SelectionFrame.IsLocallyConstant F := by
  rw [SelectionFrame.validSetOnFrame_qc2cE_iff,
    SelectionFrame.isSelLocallyConstant_iff_isLocallyConstant_of_isStalnakerian hS]
  exact ⟨And.right, fun hLC ↦
    ⟨SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian hS, hLC⟩⟩

/-- Over any Stalnakerian selection frame, $\mathsf{QC2^c_=}$ characterizes `IsLocallyConstant`. -/
theorem SelectionFrame.validSetOnFrame_qc2cEq_iff_of_isStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hS : F.IsStalnakerian) :
    SelectionFrame.ValidSetOnFrame F qc2cEqLogic ↔ SelectionFrame.IsLocallyConstant F := by
  rw [SelectionFrame.validSetOnFrame_qc2cEq_iff,
    SelectionFrame.isSelLocallyConstant_iff_isLocallyConstant_of_isStalnakerian hS]
  exact ⟨And.right, fun hLC ↦
    ⟨SelectionFrame.isWeaklyStalnakerian_of_isStalnakerian hS, hLC⟩⟩

/-! ### Refutation of $\mathsf{DS}$, $\mathsf{DS}_G$, and Propositional Non-Compactness -/

private theorem no_descending_family_of_success_wla_rm {ι : Type*}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F)
    (w : F.World) {Gset : Set ι} (hGne : Gset.Nonempty) (Q : ι → Set F.World)
    (hpos : ∀ a ∈ Gset, (F.sel (Q a) w).Nonempty)
    (hstep : ∀ a ∈ Gset, ∃ b ∈ Gset, F.sel (Q a ∪ Q b) w ⊆ (Q a)ᶜ) : False := by
  have hsuc' := F.hasSuccess_iff.mp hsuc
  have hrm' := SelectionFrame.rationalMonotonicity_def F ▸ hrm
  let P : Set F.World := {u | ∃ a ∈ Gset, u ∈ Q a}
  have hPne : (F.sel P w).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hempty
    rcases hGne with ⟨a₀, ha₀⟩; rcases hpos a₀ ha₀ with ⟨u₀, hu₀⟩
    exact notMem_of_wla hwla hempty hu₀ ⟨a₀, ha₀, hsuc' (Q a₀) w hu₀⟩
  rcases hPne with ⟨v, hvSel⟩
  rcases hsuc' P w hvSel with ⟨a, haG, hva⟩
  rcases hstep a haG with ⟨b, hbG, hab_sub⟩
  have hsubP : Q a ∪ Q b ⊆ P := fun u h ↦ h.elim (⟨a, haG, ·⟩) (⟨b, hbG, ·⟩)
  have hsel_eq := hrm' (Q a ∪ Q b) P w hsubP ⟨v, hvSel, Or.inl hva⟩
  exact hab_sub (hsel_eq ▸ ⟨hvSel, Or.inl hva⟩) hva

private theorem truthSet_predF_eq {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (x : ℕ) (g : VarAssignment M.frame.Domain) :
    SelectionModel.truthSet M (.predF x : Formula s) g =
      {u | (fun _ : Fin 1 ↦ g x) ∈ M.interp 1 0 u} := by
  ext u; rw [SelectionModel.mem_truthSet_iff, Formula.predF_def, Formula.unaryPred_def,
    SelectionModel.satisfies_pred]; rfl

private theorem satisfies_predG_iff {s : LangSig} (M : ConditionalLogic.SelectionStructure.{u, v})
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (x : ℕ) :
    SelectionModel.Satisfies M w g (.predG x : Formula s) ↔
      (fun _ : Fin 1 ↦ g x) ∈ M.interp 1 1 w := by
  rw [Formula.predG_def, Formula.unaryPred_def, SelectionModel.satisfies_pred]

/-- Remark 3 strengthening of `\label{prop:DS}` (`main.tex` lines 862–867): no model over a
selection frame satisfying `HasSuccess`, `HasWeakLimitAssumption`, and `RationalMonotonicity`
satisfies $\mathsf{DS}$. -/
theorem SelectionFrame.not_satisfies_dsFormula_of_success_wla_rationalMonotonicity {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F)
    (interp : PredicateInterp F.World F.Domain) (w : F.World) (g : VarAssignment F.Domain) :
    ¬ SelectionModel.Satisfies ⟨F, interp⟩ w g (dsFormula : Formula s) := by
  intro hds; rw [dsFormula_def, SelectionModel.satisfies_and, SelectionModel.satisfies_and,
    SelectionModel.satisfies_ex, SelectionModel.satisfies_all, SelectionModel.satisfies_all] at hds
  rcases hds with ⟨⟨a₀, ha₀, _⟩, hpos, hstep⟩
  refine no_descending_family_of_success_wla_rm hsuc hwla hrm w ⟨a₀, ha₀⟩
    (fun a ↦ {u | (fun _ : Fin 1 ↦ a) ∈ interp 1 0 u}) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · have hp := (satisfies_pos_iff_sel_nonempty ⟨F, interp⟩ w (Function.update g 0 a) (.predF 0)).mp
      (hpos a ha)
    rwa [truthSet_predF_eq, Function.update_self] at hp
  · rcases (SelectionModel.satisfies_ex ⟨F, interp⟩ w _ 1 _).mp (hstep a ha) with ⟨b, hb, hw_ab⟩
    rw [SelectionModel.satisfies_would, truthSet_or_eq, truthSet_neg_eq,
      truthSet_predF_eq, truthSet_predF_eq] at hw_ab
    exact ⟨b, hb, by simpa using hw_ab⟩

/-- Every selection frame satisfying `HasSuccess`, `HasWeakLimitAssumption`, and
`RationalMonotonicity` validates $\neg\mathsf{DS}$ (`main.tex` lines 862–867). -/
theorem SelectionFrame.validOnFrame_neg_dsFormula_of_success_wla_rationalMonotonicity
    {s : LangSig} {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F) :
    SelectionFrame.ValidOnFrame F (.neg (dsFormula : Formula s)) :=
  validOnFrame_iff_all.mpr fun interp w g ↦ (SelectionModel.satisfies_neg ⟨F, interp⟩ w g _).mpr
    (SelectionFrame.not_satisfies_dsFormula_of_success_wla_rationalMonotonicity
      hsuc hwla hrm interp w g)

/-- Remark 3 strengthening for the relativized sentence $\mathsf{DS}_G$. -/
theorem SelectionFrame.not_satisfies_dsRelFormula_of_success_wla_rationalMonotonicity {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F)
    (interp : PredicateInterp F.World F.Domain) (w : F.World) (g : VarAssignment F.Domain) :
    ¬ SelectionModel.Satisfies ⟨F, interp⟩ w g (dsRelFormula : Formula s) := by
  intro hds; rw [dsRelFormula_def, SelectionModel.satisfies_and, SelectionModel.satisfies_and,
    SelectionModel.satisfies_ex, SelectionModel.satisfies_all, SelectionModel.satisfies_all] at hds
  rcases hds with ⟨⟨a₀, ha₀_dom, ha₀G⟩, hpos, hstep⟩; rw [satisfies_predG_iff] at ha₀G
  refine no_descending_family_of_success_wla_rm hsuc hwla hrm w
    (Gset := {a ∈ F.localDomain w | (fun _ : Fin 1 ↦ a) ∈ interp 1 1 w})
    ⟨a₀, ha₀_dom, by simpa using ha₀G⟩ (fun a ↦ {u | (fun _ : Fin 1 ↦ a) ∈ interp 1 0 u})
    (fun a ⟨ha_dom, haG⟩ ↦ ?_) (fun a ⟨ha_dom, haG⟩ ↦ ?_)
  · have himp := hpos a ha_dom; rw [SelectionModel.satisfies_imp, satisfies_predG_iff] at himp
    have hp := (satisfies_pos_iff_sel_nonempty ⟨F, interp⟩ w (Function.update g 0 a) (.predF 0)).mp
      (himp (by simpa using haG))
    rwa [truthSet_predF_eq, Function.update_self] at hp
  · have himp := hstep a ha_dom; rw [SelectionModel.satisfies_imp, satisfies_predG_iff] at himp
    rcases (SelectionModel.satisfies_ex ⟨F, interp⟩ w _ 1 _).mp (himp (by simpa using haG)) with
      ⟨b, hb_dom, hband⟩
    rw [SelectionModel.satisfies_and, satisfies_predG_iff, SelectionModel.satisfies_would,
      truthSet_or_eq, truthSet_neg_eq, truthSet_predF_eq, truthSet_predF_eq] at hband
    exact ⟨b, ⟨hb_dom, by simpa using hband.1⟩, by simpa using hband.2⟩

/-- Every selection frame satisfying `HasSuccess`, `HasWeakLimitAssumption`, and
`RationalMonotonicity` validates $\neg\mathsf{DS}_G$. -/
theorem SelectionFrame.validOnFrame_neg_dsRelFormula_of_success_wla_rationalMonotonicity
    {s : LangSig} {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F) :
    SelectionFrame.ValidOnFrame F (.neg (dsRelFormula : Formula s)) :=
  validOnFrame_iff_all.mpr fun interp w g ↦ (SelectionModel.satisfies_neg ⟨F, interp⟩ w g _).mpr
    (SelectionFrame.not_satisfies_dsRelFormula_of_success_wla_rationalMonotonicity
      hsuc hwla hrm interp w g)

private theorem ws_success {F : ConditionalLogic.SelectionFrame.{u, v}}
    (hWS : F.IsWeaklyStalnakerian) : F.HasSuccess :=
  (F.isWeaklyStalnakerian_iff.mp hWS).1

/-- Pointwise form of Proposition 2 (`\label{prop:DS}`, `main.tex` line 840). -/
theorem SelectionModel.not_satisfies_dsFormula_of_isWeaklyStalnakerian {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (hWS : M.frame.IsWeaklyStalnakerian)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    ¬ SelectionModel.Satisfies M w g (dsFormula : Formula s) :=
  SelectionFrame.not_satisfies_dsFormula_of_success_wla_rationalMonotonicity (ws_success hWS)
    (SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS)
    (SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian hWS) M.interp w g

/-- Frame-validity form of Proposition 2 (`\label{prop:DS}`, `main.tex` lines 827 and 840). -/
theorem SelectionFrame.validOnFrame_neg_dsFormula_of_isWeaklyStalnakerian {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hWS : F.IsWeaklyStalnakerian) :
    SelectionFrame.ValidOnFrame F (.neg (dsFormula : Formula s)) :=
  SelectionFrame.validOnFrame_neg_dsFormula_of_success_wla_rationalMonotonicity (ws_success hWS)
    (SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS)
    (SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian hWS)

/-- Pointwise refutation of $\mathsf{DS}_G$ over weakly Stalnakerian selection frames. -/
theorem SelectionModel.not_satisfies_dsRelFormula_of_isWeaklyStalnakerian {s : LangSig}
    (M : ConditionalLogic.SelectionStructure.{u, v}) (hWS : M.frame.IsWeaklyStalnakerian)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) :
    ¬ SelectionModel.Satisfies M w g (dsRelFormula : Formula s) :=
  SelectionFrame.not_satisfies_dsRelFormula_of_success_wla_rationalMonotonicity (ws_success hWS)
    (SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS)
    (SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian hWS) M.interp w g

/-- $\neg\mathsf{DS}_G$ is valid on every weakly Stalnakerian selection frame. -/
theorem SelectionFrame.validOnFrame_neg_dsRelFormula_of_isWeaklyStalnakerian {s : LangSig}
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hWS : F.IsWeaklyStalnakerian) :
    SelectionFrame.ValidOnFrame F (.neg (dsRelFormula : Formula s)) :=
  SelectionFrame.validOnFrame_neg_dsRelFormula_of_success_wla_rationalMonotonicity (ws_success hWS)
    (SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS)
    (SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian hWS)

/-- Propositional descending-sequence set (Remark 3, `main.tex` lines 859–860). -/
def remark3PropSet : Set (Formula .base) :=
  {.pos (.nullaryPred i) | i : ℕ} ∪
    {.would ((Formula.nullaryPred i).or (.nullaryPred (i + 1))) (.neg (.nullaryPred i)) | i : ℕ}

/-- Definitional unfolding of `remark3PropSet`. -/
theorem remark3PropSet_def :
    remark3PropSet = {.pos (.nullaryPred i) | i : ℕ} ∪
      {.would ((Formula.nullaryPred i).or (.nullaryPred (i + 1)))
        (.neg (.nullaryPred i)) | i : ℕ} := by rfl

/-- `remark3PropSet` is unsatisfiable under `HasSuccess`, `HasWeakLimitAssumption`, and
`RationalMonotonicity` (`main.tex` lines 859–866). -/
theorem SelectionFrame.not_satisfies_remark3PropSet_of_success_wla_rationalMonotonicity
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hsuc : F.HasSuccess)
    (hwla : F.HasWeakLimitAssumption) (hrm : SelectionFrame.RationalMonotonicity F)
    (interp : PredicateInterp F.World F.Domain) (w : F.World) (g : VarAssignment F.Domain) :
    ¬ ∀ φ ∈ remark3PropSet, SelectionModel.Satisfies ⟨F, interp⟩ w g φ := by
  intro hsat
  refine no_descending_family_of_success_wla_rm hsuc hwla hrm w (Gset := Set.univ) ⟨0, trivial⟩
    (fun i ↦ SelectionModel.truthSet ⟨F, interp⟩ (.nullaryPred i : Formula .base) g)
    (fun i _ ↦ (satisfies_pos_iff_sel_nonempty ⟨F, interp⟩ w g (.nullaryPred i)).mp
      (hsat _ (Or.inl ⟨i, rfl⟩))) fun i _ ↦ ?_
  have hw := hsat _ (Or.inr ⟨i, rfl⟩)
  rw [SelectionModel.satisfies_would, truthSet_or_eq, truthSet_neg_eq] at hw
  exact ⟨i + 1, trivial, hw⟩

/-- `remark3PropSet` is unsatisfiable on every weakly Stalnakerian selection frame (`main.tex`
line 860). -/
theorem SelectionFrame.not_satisfies_remark3PropSet_of_isWeaklyStalnakerian
    {F : ConditionalLogic.SelectionFrame.{u, v}} (hWS : F.IsWeaklyStalnakerian)
    (interp : PredicateInterp F.World F.Domain) (w : F.World) (g : VarAssignment F.Domain) :
    ¬ ∀ φ ∈ remark3PropSet, SelectionModel.Satisfies ⟨F, interp⟩ w g φ :=
  SelectionFrame.not_satisfies_remark3PropSet_of_success_wla_rationalMonotonicity (ws_success hWS)
    (SelectionFrame.hasWeakLimitAssumption_of_isWeaklyStalnakerian hWS)
    (SelectionFrame.rationalMonotonicity_of_isWeaklyStalnakerian hWS) interp w g

private def maxPredIdx : Formula .base → ℕ
  | .pred _ i _ => i | .extra a => nomatch a | .neg φ => maxPredIdx φ
  | .imp φ ψ | .would φ ψ => max (maxPredIdx φ) (maxPredIdx ψ)
  | .all _ φ => maxPredIdx φ

private abbrev natStalnakerianOrderFrame : OrderFrame.{0, 0} :=
  { World := ℕ, Domain := Bool, nonempty_world := ⟨0⟩, nonempty_domain := ⟨false⟩
    rel := fun _ _ ↦ True, leWorld := fun w x y ↦ x = w ∨ (y ≠ w ∧ x ≤ y)
    localDomain := fun _ ↦ Set.univ, leWorld_sub_rel := fun _ _ _ _ ↦ ⟨trivial, trivial⟩ }

private theorem natStalnakerianOrderFrame_isStalnakerian :
    natStalnakerianOrderFrame.IsStalnakerian := by
  classical
  rw [OrderFrame.isStalnakerian_def, OrderFrame.strongLimitAssumption_def]
  refine ⟨⟨fun _ ↦ trivial, ?_, ?_, fun _ ↦ Or.inl rfl,
      fun h ↦ h.elim id fun h' ↦ False.elim (h'.1 rfl)⟩, ?_⟩
  · intro w x y z _ _ _ hxy hyz; dsimp [natStalnakerianOrderFrame] at *; omega
  · intro w x y _ _; dsimp [natStalnakerianOrderFrame] at *; omega
  · intro S w; by_cases hne : ∃ n : ℕ, n ∈ S
    · by_cases hw : w ∈ S
      · exact Or.inr ⟨w, ⟨hw, natStalnakerianOrderFrame.mem_relSet_iff.mpr trivial⟩,
          fun _ _ h ↦ h.elim Eq.symm fun h' ↦ False.elim (h'.1 rfl)⟩
      · refine Or.inr ⟨Nat.find hne,
          ⟨Nat.find_spec hne, natStalnakerianOrderFrame.mem_relSet_iff.mpr trivial⟩, ?_⟩
        exact fun y hyS h ↦ h.elim (fun hy ↦ (hw (hy ▸ hyS)).elim) fun ⟨_, hle⟩ ↦
          Nat.le_antisymm (Nat.find_min' hne hyS) hle
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, _⟩ ↦ hne ⟨x, hxS⟩)

/-- Every finite subset `Γ₀` of `remark3PropSet` is satisfiable at a world of a Stalnakerian
globally constant selection model (`main.tex` line 859). -/
theorem remark3PropSet_finite_satisfiable (Γ₀ : Finset (Formula .base))
    (hsub : (↑Γ₀ : Set (Formula .base)) ⊆ remark3PropSet) :
    ∃ (M : ConditionalLogic.SelectionStructure.{0, 0}) (w : M.frame.World)
      (g : VarAssignment M.frame.Domain),
      M.frame.IsStalnakerian ∧ M.frame.IsConstantDomain ∧
        ∀ φ ∈ Γ₀, SelectionModel.Satisfies M w g φ := by
  let N : ℕ := (insert 0 (Γ₀.image maxPredIdx)).max' (Finset.insert_nonempty _ _) + 1
  let F := natStalnakerianOrderFrame.toSelectionFrame
  let Pseq : ℕ → Set F.World := fun i ↦ {N + 2 - i}
  refine ⟨⟨F, nullaryInterp F Pseq⟩, (0 : F.World), fun _ ↦ false,
    natStalnakerianOrderFrame_isStalnakerian.toSelectionFrame_isStalnakerian,
    F.isConstantDomain_iff.mpr fun _ ↦ rfl, ?_⟩
  have hle_N : ∀ φ ∈ Γ₀, maxPredIdx φ ≤ N := fun φ hφ ↦
    Nat.le_succ_of_le (Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem maxPredIdx hφ)))
  intro φ hφ; rcases hsub hφ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [satisfies_pos_iff_sel_nonempty, truthSet_nullaryInterp]
    have hi : i ≤ N := by
      simpa [Formula.pos_def, Formula.bot_def, Formula.top_def, Formula.nullaryPred_def,
        maxPredIdx] using hle_N _ hφ
    refine ⟨(N + 2 - i : ℕ),
      OrderFrame.mem_minWorlds_iff _ |>.mpr ⟨rfl, trivial, fun (y : ℕ) hy _ ↦ ?_⟩⟩
    simp only [Pseq, Set.mem_singleton_iff] at hy
    change (N + 2 - i : ℕ) = 0 ∨ (y ≠ 0 ∧ N + 2 - i ≤ y); omega
  · rw [SelectionModel.satisfies_would, truthSet_or_eq, truthSet_neg_eq,
      truthSet_nullaryInterp, truthSet_nullaryInterp]
    have hi : i ≤ N := by
      have h := hle_N _ hφ; simp only [Formula.or_def, Formula.nullaryPred_def, maxPredIdx] at h
      omega
    intro (u : ℕ) hu; rw [OrderFrame.mem_minWorlds_iff] at hu
    have hmin := hu.2.2 (N + 2 - (i + 1)) (Or.inr rfl) trivial
    change u = 0 ∨ (N + 2 - (i + 1) ≠ 0 ∧ u ≤ N + 2 - (i + 1)) at hmin
    change u ≠ N + 2 - i
    have hmem := hu.1; simp only [Pseq, Set.mem_union, Set.mem_singleton_iff] at hmem; omega

end Papers.arxiv_2602_04073
