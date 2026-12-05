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

public import Papers.arxiv_2602_04073.CanonicalQuasiModel

/-!
# Soundness and Completeness on Stalnakerian Quasi-Selection Models

Formalizes soundness and completeness of $\mathsf{QST}$, $\mathsf{QC2}$, $\mathsf{QC2_=}$,
$\mathsf{QC2^v_{E/=}}$, and $\mathsf{QC2^c_{E/=}}$ (plus soundness of the outer-modal Barcan
systems $\mathsf{QC2}_{\Box\mathrm{BF}}$ and $\mathsf{QC2}_{=,\Box\mathrm{BF}}$) with respect to
Stalnakerian quasi-selection models at arbitrary universe levels under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.C2Proves.valid_of_isStalnakerian`,
  `QC2vProves.valid_of_isStalnakerian`, `QC2cProves.valid_of_isStalnakerian`,
  `QC2Proves.valid_of_isStalnakerian`, `QC2EqProves.valid_of_isStalnakerian`,
  `QSTProves.valid_of_isStalnakerian`, `QC2ModalBFProves.valid_of_isStalnakerian`,
  `QC2EqModalBFProves.valid_of_isStalnakerian`: soundness theorems.
* `Papers.arxiv_2602_04073.QuasiSelectionFrame.ulift`,
  `Papers.arxiv_2602_04073.QuasiSelectionModel.ulift`: universe-lifting constructions
  preserving satisfaction, `IsStalnakerian`, `IsGloballyConstant`, and `IsLocallyConstant`.
* `Papers.arxiv_2602_04073.qstProves_iff_validIn_stalnakerian_quasi`,
  `qc2Proves_iff_validIn_globallyConstant_stalnakerian_quasi`,
  `qc2EqProves_iff_validIn_globallyConstant_stalnakerian_quasi`,
  `qc2vProves_iff_validIn_stalnakerian_quasi`,
  `qc2cProves_iff_validIn_locallyConstant_stalnakerian_quasi`: soundness and completeness
  biconditionals.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 633–636.
* `arXiv:2602.04073v1`, `main.tex` lines 680–683.
* `arXiv:2602.04073v1`, `main.tex` lines 719–723.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Soundness on Stalnakerian Quasi-Selection Models -/

private theorem qs_satisfies_conjList_iff {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (ψs : List (Formula s)) :
    M.Satisfies w g (Formula.conjList ψs) ↔ ∀ ψ ∈ ψs, M.Satisfies w g ψ := by
  induction ψs <;> simp [*]

private theorem qs_satisfies_nec_iff {s : LangSig} (M : QuasiSelectionModel.{u, v} s)
    (w : M.frame.World) (g : VarAssignment M.frame.Domain) (φ : Formula s) :
    M.Satisfies w g (.nec φ) ↔ M.frame.sel (.neg φ) w g = ∅ := by
  rw [Formula.nec_def, QuasiSelectionModel.satisfies_would, QuasiSelectionModel.truthSet_bot,
    Set.subset_empty_iff]

private theorem qs_validInModel_mp {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    {φ ψ : Formula s} (hφ : M.ValidInModel φ) (himp : M.ValidInModel (.imp φ ψ)) :
    M.ValidInModel ψ := by
  rw [M.validInModel_def] at hφ himp ⊢
  exact fun w g ↦ (M.satisfies_imp w g φ ψ).mp (himp w g) (hφ w g)

private theorem qs_validInModel_cnec {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (φ : Formula s) (ψs : List (Formula s)) (χ : Formula s)
    (h : M.ValidInModel (.imp (Formula.conjList ψs) χ)) :
    M.ValidInModel (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ)) := by
  rw [M.validInModel_def] at h ⊢
  intro w g
  rw [M.satisfies_imp, qs_satisfies_conjList_iff, M.satisfies_would]
  intro hmap v hv
  rw [M.mem_truthSet_iff]
  refine (M.satisfies_imp v g (Formula.conjList ψs) χ).mp (h v g) ?_
  rw [qs_satisfies_conjList_iff]
  exact fun ψ hψ ↦ M.mem_truthSet_iff.mp ((M.satisfies_would w g φ ψ).mp
    (hmap (.would φ ψ) (List.mem_map_of_mem hψ)) hv)

/-- Soundness of the propositional conditional fragment $\mathsf{C2}$ on any Stalnakerian
quasi-selection model. -/
theorem C2Proves.valid_of_isStalnakerian {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {φ : Formula s} (h : C2Proves φ) : M.ValidInModel φ := by
  induction h with
  | pl hp =>
      rw [M.validInModel_def]
      exact fun w g ↦ M.satisfies_of_isTautologyInstance w g hp
  | idAx α =>
      rw [M.validInModel_def]
      exact fun w g ↦ by rw [M.satisfies_would]; exact hS.success α w g
  | cso α β γ =>
      rw [M.validInModel_def]
      intro w g
      simp only [QuasiSelectionModel.satisfies_imp, QuasiSelectionModel.satisfies_and,
        QuasiSelectionModel.satisfies_would]
      exact fun ⟨h1, h2, h3⟩ ↦ hS.uniformity α β w g h1 h2 ▸ h3
  | cen α β =>
      rw [M.validInModel_def]
      intro w g
      simp only [QuasiSelectionModel.satisfies_imp, QuasiSelectionModel.satisfies_would]
      exact fun hsub hα ↦
        M.mem_truthSet_iff.mp (hsub (hS.weakCentering α w g (M.mem_truthSet_iff.mpr hα)))
  | cem α β =>
      rw [M.validInModel_def]
      intro w g
      rw [M.satisfies_or, M.satisfies_would, M.satisfies_would]
      by_cases hsub : M.frame.sel α w g ⊆ M.truthSet β g
      · exact Or.inl hsub
      · rw [Set.not_subset] at hsub
        rcases hsub with ⟨w', hw'α, hw'β⟩
        exact Or.inr fun w'' hw''α ↦ by
          rw [M.mem_truthSet_iff, M.satisfies_neg, ← M.mem_truthSet_iff]
          exact (hS.uniqueness α w g hw''α hw'α).symm ▸ hw'β
  | mp _ _ ih₁ ih₂ => exact qs_validInModel_mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact qs_validInModel_cnec α ψs χ ih

private theorem qs_truthSet_update_of_notMem {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {φ : Formula s} {g : VarAssignment M.frame.Domain} {x : ℕ}
    (hx : x ∉ φ.freeVars) (a : M.frame.Domain) :
    M.truthSet φ (Function.update g x a) = M.truthSet φ g :=
  M.truthSet_congr hS fun z hz ↦ by
    have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
    simp [Function.update_of_ne hzx]

private theorem qs_satisfies_update_of_notMem {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {w : M.frame.World} {φ : Formula s}
    {g : VarAssignment M.frame.Domain} {x : ℕ} (hx : x ∉ φ.freeVars) (a : M.frame.Domain) :
    M.Satisfies w (Function.update g x a) φ ↔ M.Satisfies w g φ := by
  rw [← M.mem_truthSet_iff, qs_truthSet_update_of_notMem hS hx a, M.mem_truthSet_iff]

private theorem qs_update_update_congr_on_body {s : LangSig} {D : Type v} (g : VarAssignment D)
    {x y : ℕ} {φ : Formula s} (hyφ : y ∉ (Formula.all x φ).freeVars) (a : D) :
    ∀ u ∈ φ.freeVars,
      Function.update (Function.update g y a) x a u = Function.update g x a u := by
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · have huy : u ≠ y := fun h ↦ hyφ (by
      rw [Formula.freeVars_all]
      exact Finset.mem_erase.mpr ⟨h ▸ hux, h ▸ hu⟩)
    simp [Function.update_of_ne hux, Function.update_of_ne huy]

private theorem qs_validInModel_allElim_gc {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) (x y : ℕ) (φ : Formula s) :
    M.ValidInModel (.imp (.all x φ) (φ.substSingle x y)) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_all, M.satisfies_substSingle hS]
  exact fun hall ↦ hall (g y) (by rw [M.frame.isGloballyConstant_def.mp hgc w]; trivial)

private theorem qs_validInModel_barcan_gc {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) {x : ℕ} {φ ψ : Formula s}
    (hx : x ∉ φ.freeVars) :
    M.ValidInModel (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ))) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_all, M.satisfies_would]
  intro hall v hv
  rw [M.mem_truthSet_iff, M.satisfies_all]
  intro a _
  have haw : a ∈ M.frame.localDomain w := by
    rw [M.frame.isGloballyConstant_def.mp hgc w]; trivial
  have hw_sub := (M.satisfies_would w (Function.update g x a) φ ψ).mp (hall a haw)
  have hsel : M.frame.sel φ w (Function.update g x a) = M.frame.sel φ w g :=
    hS.sel_congr w fun z hz ↦ by
      have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
      simp [Function.update_of_ne hzx]
  rw [hsel] at hw_sub
  exact M.mem_truthSet_iff.mp (hw_sub hv)

private theorem qs_validInModel_modalBarcan_gc {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) (x : ℕ) (φ : Formula s) :
    M.ValidInModel (.imp (.all x (.nec φ)) (.nec (.all x φ))) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_all, qs_satisfies_nec_iff]
  intro hall
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  have hv_neg : ¬ M.Satisfies v g (.all x φ) := by
    have hmem := hS.success (.neg (.all x φ)) w g hv
    rwa [M.mem_truthSet_iff, M.satisfies_neg] at hmem
  rw [M.satisfies_all] at hv_neg
  push Not at hv_neg
  rcases hv_neg with ⟨a, _, hnφ⟩
  have haw : a ∈ M.frame.localDomain w := by
    rw [M.frame.isGloballyConstant_def.mp hgc w]; trivial
  have hempty : M.frame.sel (.neg φ) w (Function.update g x a) = ∅ :=
    (qs_satisfies_nec_iff M w (Function.update g x a) φ).mp (hall a haw)
  have hinter := hS.limitAssumption (.neg φ) w (Function.update g x a) hempty
  have hmem : v ∈ M.truthSet (.neg φ) (Function.update g x a) ∩ {u | M.frame.rel w u} :=
    ⟨(M.mem_truthSet_iff).mpr ((M.satisfies_neg v _ φ).mpr hnφ),
      M.frame.sel_subset_rel (.neg (.all x φ)) w g hv⟩
  rw [hinter] at hmem
  exact hmem

private theorem qs_validInModel_allIntro_gc {s : LangSig} {M : QuasiSelectionModel.{u, v} s}
    (hS : M.IsStalnakerian) {x y : ℕ} {ψ φ : Formula s}
    (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars)
    (ih : M.ValidInModel (.imp ψ (φ.substSingle x y))) :
    M.ValidInModel (.imp ψ (.all x φ)) := by
  rw [M.validInModel_def] at ih ⊢
  intro w g
  rw [M.satisfies_imp, M.satisfies_all]
  intro hψ a _
  have hsub := (M.satisfies_imp w (Function.update g y a) ψ (φ.substSingle x y)).mp
    (ih w (Function.update g y a)) ((qs_satisfies_update_of_notMem hS hyψ a).mpr hψ)
  rw [M.satisfies_substSingle hS, Function.update_self] at hsub
  exact (M.satisfies_congr hS (qs_update_update_congr_on_body g hyφ a)).mp hsub

private theorem qs_validInModel_eqRefl {M : QuasiSelectionModel.{u, v} .withEq} (x : ℕ) :
    M.ValidInModel (.eqPred x x) := by
  rw [M.validInModel_def]
  exact fun w g ↦ (M.satisfies_eqPred w g x x).mpr rfl

private theorem qs_validInModel_eqSubst {M : QuasiSelectionModel.{u, v} .withEq}
    (hS : M.IsStalnakerian) (x y : ℕ) (ψ : Formula .withEq) :
    M.ValidInModel (.imp (.eqPred x y) (ψ.iff (ψ.substSingle x y))) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_eqPred, M.satisfies_iff, M.satisfies_substSingle hS]
  intro hxy
  have hupd : Function.update g x (g y) = g := by
    funext z; by_cases hzx : z = x <;> simp [hzx, hxy]
  rw [hupd]

private theorem qs_validInModel_necNeq {M : QuasiSelectionModel.{u, v} .withEq}
    (hS : M.IsStalnakerian) (x y : ℕ) :
    M.ValidInModel (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_neg, M.satisfies_eqPred, qs_satisfies_nec_iff]
  intro hne
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  have hmem := hS.success (.neg (.neg (.eqPred x y))) w g hv
  rw [M.mem_truthSet_iff, M.satisfies_neg, M.satisfies_neg, M.satisfies_eqPred, not_not] at hmem
  exact hne hmem

private theorem qs_validInModel_identityAxiom {vs : VarDomSig}
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    {φ : Formula vs.toLangSig} (h : IdentityAxiom vs φ) : M.ValidInModel φ := by
  cases vs with
  | withE => nomatch h
  | withEq =>
      cases h with
      | eqRefl x => exact qs_validInModel_eqRefl x
      | eqSubst x y ψ => exact qs_validInModel_eqSubst hS x y ψ
      | necNeq x y => exact qs_validInModel_necNeq hS x y

private theorem qs_validInModel_allElim_var (vs : VarDomSig)
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    (x y : ℕ) (φ : Formula vs.toLangSig) :
    M.ValidInModel (.imp ((Formula.all x φ).and (vs.exForm y)) (φ.substSingle x y)) := by
  rw [M.validInModel_def]
  intro w g
  rw [M.satisfies_imp, M.satisfies_and, M.satisfies_all, M.satisfies_exForm,
    M.satisfies_substSingle hS]
  exact fun ⟨hall, hgy⟩ ↦ hall (g y) hgy

private theorem qs_satisfies_nestedWould_all_of_exForm (vs : VarDomSig)
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    {x y : ℕ} {αs : List (Formula vs.toLangSig)} {φ : Formula vs.toLangSig}
    (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
    ∀ (w : M.frame.World) (g : VarAssignment M.frame.Domain),
      (∀ a : M.frame.Domain, M.Satisfies w (Function.update g y a)
        (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
      M.Satisfies w g (Formula.nestedWould αs (.all x φ)) := by
  induction αs with
  | nil =>
      intro w g hall
      simp only [Formula.nestedWould_nil, QuasiSelectionModel.satisfies_all] at hall ⊢
      intro a ha
      have ha' := hall a
      rw [M.satisfies_imp, M.satisfies_exForm, M.satisfies_substSingle hS,
        Function.update_self] at ha'
      exact (M.satisfies_congr hS (qs_update_update_congr_on_body g hyφ a)).mp (ha' ha)
  | cons α αs ih =>
      intro w g hall
      simp only [Formula.nestedWould_cons, QuasiSelectionModel.satisfies_would] at hall ⊢
      intro v hv
      rw [M.mem_truthSet_iff]
      refine ih (fun β hβ ↦ hyα β (List.mem_cons_of_mem α hβ)) v g fun a ↦ ?_
      have hsel : M.frame.sel α w (Function.update g y a) = M.frame.sel α w g :=
        hS.sel_congr w fun z hz ↦ by
          have hzy : z ≠ y := fun h ↦ hyα α List.mem_cons_self (h ▸ hz)
          simp [Function.update_of_ne hzy]
      exact (M.mem_truthSet_iff).mp (hall a (hsel.symm ▸ hv))

private theorem qs_validInModel_allIntro_var (vs : VarDomSig)
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
    {φ : Formula vs.toLangSig} (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyψ : y ∉ ψ.freeVars)
    (hyφ : y ∉ (Formula.all x φ).freeVars)
    (ih : M.ValidInModel
      (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y))))) :
    M.ValidInModel (.imp ψ (Formula.nestedWould αs (.all x φ))) := by
  rw [M.validInModel_def] at ih ⊢
  intro w g
  rw [M.satisfies_imp]
  exact fun hψ ↦ qs_satisfies_nestedWould_all_of_exForm vs hS hyα hyφ w g fun a ↦
    (M.satisfies_imp w (Function.update g y a) ψ _).mp (ih w (Function.update g y a))
      ((qs_satisfies_update_of_notMem hS hyψ a).mpr hψ)

/-- Soundness of $\mathsf{QC2^v_{E/=}}$ on Stalnakerian quasi-selection models. -/
theorem QC2vProves.valid_of_isStalnakerian {vs : VarDomSig}
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    {φ : Formula vs.toLangSig} (h : QC2vProves vs φ) : M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_var vs hS)
    (fun hex ↦ qs_validInModel_identityAxiom hS hex) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyα hyψ hyφ _ ↦ qs_validInModel_allIntro_var vs hS hyα hyψ hyφ)

/-- Soundness of $\mathsf{QC2^c_{E/=}}$ on locally constant Stalnakerian quasi-selection
models. -/
theorem QC2cProves.valid_of_isStalnakerian {vs : VarDomSig}
    {M : QuasiSelectionModel.{u, v} vs.toLangSig} (hS : M.IsStalnakerian)
    (hlc : M.frame.IsLocallyConstant) {φ : Formula vs.toLangSig} (h : QC2cProves vs φ) :
    M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  have hloc := M.frame.isLocallyConstant_def.mp hlc
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_var vs hS)
    (fun x ↦ (M.validInModel_def _).mpr fun w g ↦ by
      rw [M.satisfies_imp, M.satisfies_exForm, qs_satisfies_nec_iff]
      intro hgx
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have hmem := hS.success (.neg (vs.exForm x)) w g hv
      rw [M.mem_truthSet_iff, M.satisfies_neg, M.satisfies_exForm] at hmem
      exact hmem (hloc w v (M.frame.sel_subset_rel _ w g hv) ▸ hgx))
    (fun x ↦ (M.validInModel_def _).mpr fun w g ↦ by
      rw [M.satisfies_imp, M.satisfies_neg, M.satisfies_exForm, qs_satisfies_nec_iff]
      intro hgx
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have hmem := hS.success (.neg (.neg (vs.exForm x))) w g hv
      rw [M.mem_truthSet_iff, M.satisfies_neg, M.satisfies_neg, M.satisfies_exForm,
        not_not] at hmem
      exact hgx (hloc w v (M.frame.sel_subset_rel _ w g hv) ▸ hmem))
    (fun hex ↦ qs_validInModel_identityAxiom hS hex) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyα hyψ hyφ _ ↦ qs_validInModel_allIntro_var vs hS hyα hyψ hyφ)

/-- Soundness of $\mathsf{QC2}$ on globally constant Stalnakerian quasi-selection models. -/
theorem QC2Proves.valid_of_isStalnakerian {M : QuasiSelectionModel.{u, v} .base}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) {φ : Formula .base}
    (h : QC2Proves φ) : M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_gc hS hgc)
    (fun hx ↦ qs_validInModel_barcan_gc hS hgc hx) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ qs_validInModel_allIntro_gc hS hyψ hyφ)

/-- Soundness of $\mathsf{QC2_=}$ on globally constant Stalnakerian quasi-selection models. -/
theorem QC2EqProves.valid_of_isStalnakerian {M : QuasiSelectionModel.{u, v} .withEq}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) {φ : Formula .withEq}
    (h : QC2EqProves φ) : M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_gc hS hgc)
    (fun hx ↦ qs_validInModel_barcan_gc hS hgc hx)
    (fun x ↦ qs_validInModel_eqRefl x) (fun x y ψ ↦ qs_validInModel_eqSubst hS x y ψ)
    (fun x y ↦ qs_validInModel_necNeq hS x y) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ qs_validInModel_allIntro_gc hS hyψ hyφ)

/-- Soundness of $\mathsf{QST}$ on Stalnakerian quasi-selection models. -/
theorem QSTProves.valid_of_isStalnakerian {M : QuasiSelectionModel.{u, v} .withEq}
    (hS : M.IsStalnakerian) {φ : Formula .withEq} (h : QSTProves φ) : M.ValidInModel φ :=
  QC2vProves.valid_of_isStalnakerian hS h.toQC2vEq

/-- Soundness of $\mathsf{QC2}_{\Box\mathrm{BF}}$ on globally constant Stalnakerian
quasi-selection models. -/
theorem QC2ModalBFProves.valid_of_isStalnakerian {M : QuasiSelectionModel.{u, v} .base}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) {φ : Formula .base}
    (h : QC2ModalBFProves φ) : M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_gc hS hgc)
    (qs_validInModel_modalBarcan_gc hS hgc) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ qs_validInModel_allIntro_gc hS hyψ hyφ)

/-- Soundness of $\mathsf{QC2}_{=,\Box\mathrm{BF}}$ on globally constant Stalnakerian
quasi-selection models. -/
theorem QC2EqModalBFProves.valid_of_isStalnakerian {M : QuasiSelectionModel.{u, v} .withEq}
    (hS : M.IsStalnakerian) (hgc : M.frame.IsGloballyConstant) {φ : Formula .withEq}
    (h : QC2EqModalBFProves φ) : M.ValidInModel φ := by
  have hc2 := fun ψ hp ↦ C2Proves.valid_of_isStalnakerian hS (φ := ψ) hp
  exact h.rec (fun hp ↦ hc2 _ (.pl hp)) (fun α ↦ hc2 _ (.idAx α))
    (fun α β γ ↦ hc2 _ (.cso α β γ)) (fun α β ↦ hc2 _ (.cen α β))
    (fun α β ↦ hc2 _ (.cem α β)) (qs_validInModel_allElim_gc hS hgc)
    (qs_validInModel_modalBarcan_gc hS hgc)
    (fun x ↦ qs_validInModel_eqRefl x) (fun x y ψ ↦ qs_validInModel_eqSubst hS x y ψ)
    (fun x y ↦ qs_validInModel_necNeq hS x y) (fun _ _ ↦ qs_validInModel_mp)
    (fun α ψs χ _ ↦ qs_validInModel_cnec α ψs χ)
    (fun hyψ hyφ _ ↦ qs_validInModel_allIntro_gc hS hyψ hyφ)

/-! ### Universe Lifting for Quasi-Selection Frames and Models -/

/-- Universe-lifted quasi-selection frame from `{0, 0}` to `{u, v}`. -/
abbrev QuasiSelectionFrame.ulift {s : LangSig} (F : QuasiSelectionFrame.{0, 0} s) :
    QuasiSelectionFrame.{u, v} s where
  World := ULift.{u, 0} F.World
  Domain := ULift.{v, 0} F.Domain
  nonempty_world := ⟨ULift.up (Classical.choice F.nonempty_world)⟩
  nonempty_domain := ⟨ULift.up (Classical.choice F.nonempty_domain)⟩
  rel w v := F.rel w.down v.down
  sel φ w g := ULift.down ⁻¹' F.sel φ w.down (fun x ↦ (g x).down)
  localDomain w := ULift.down ⁻¹' F.localDomain w.down
  sel_subset_rel φ w g _ hv := F.sel_subset_rel φ w.down (fun x ↦ (g x).down) hv

/-- Universe-lifted quasi-selection model from `{0, 0}` to `{u, v}`. -/
abbrev QuasiSelectionModel.ulift {s : LangSig} (M : QuasiSelectionModel.{0, 0} s) :
    QuasiSelectionModel.{u, v} s where
  frame := M.frame.ulift.{u, v}
  interp n i w := {t | (fun k ↦ (t k).down) ∈ M.interp n i w.down}

/-- `QuasiSelectionFrame.ulift` preserves `IsGloballyConstant`. -/
theorem QuasiSelectionFrame.isGloballyConstant_ulift {s : LangSig}
    {F : QuasiSelectionFrame.{0, 0} s} (hgc : F.IsGloballyConstant) :
    F.ulift.{u, v}.IsGloballyConstant := by
  rw [QuasiSelectionFrame.isGloballyConstant_def] at hgc ⊢
  intro w
  change ULift.down ⁻¹' F.localDomain w.down = Set.univ
  rw [hgc w.down]
  rfl

/-- `QuasiSelectionFrame.ulift` preserves `IsLocallyConstant`. -/
theorem QuasiSelectionFrame.isLocallyConstant_ulift {s : LangSig}
    {F : QuasiSelectionFrame.{0, 0} s} (hlc : F.IsLocallyConstant) :
    F.ulift.{u, v}.IsLocallyConstant := by
  rw [QuasiSelectionFrame.isLocallyConstant_def] at hlc ⊢
  intro w v hrel
  change ULift.down ⁻¹' F.localDomain w.down = ULift.down ⁻¹' F.localDomain v.down
  rw [hlc w.down v.down hrel]

/-- Truth sets in `M.ulift` are preimages of truth sets in `M` along `ULift.down`. -/
theorem QuasiSelectionModel.truthSet_ulift {s : LangSig} (M : QuasiSelectionModel.{0, 0} s)
    (φ : Formula s) (g : VarAssignment M.ulift.{u, v}.frame.Domain) :
    M.ulift.{u, v}.truthSet φ g = ULift.down ⁻¹' M.truthSet φ (fun x ↦ (g x).down) := by
  let U := M.ulift.{u, v}
  change U.truthSet φ g = _
  induction φ generalizing g with
  | pred n i xs =>
      ext w
      rw [U.mem_truthSet_iff, U.satisfies_pred, Set.mem_preimage, M.mem_truthSet_iff,
        M.satisfies_pred]
      rfl
  | extra a =>
      cases a with
      | exAtom x =>
          ext w
          rw [U.mem_truthSet_iff, U.satisfies_extra_exAtom]
          simp only [Set.mem_preimage, M.mem_truthSet_iff, M.satisfies_extra_exAtom]
          rfl
      | eqAtom x y =>
          ext w
          rw [U.mem_truthSet_iff, U.satisfies_extra_eqAtom, Set.mem_preimage, M.mem_truthSet_iff,
            M.satisfies_extra_eqAtom]
          exact ⟨congrArg ULift.down, fun h ↦ ULift.ext h⟩
  | neg φ ih =>
      ext w
      rw [U.mem_truthSet_iff, U.satisfies_neg, ← U.mem_truthSet_iff, ih g]
      simp only [Set.mem_preimage, M.mem_truthSet_iff, M.satisfies_neg]
  | imp φ ψ ih₁ ih₂ =>
      ext w
      rw [U.mem_truthSet_iff, U.satisfies_imp, ← U.mem_truthSet_iff, ← U.mem_truthSet_iff,
        ih₁ g, ih₂ g]
      simp only [Set.mem_preimage, M.mem_truthSet_iff, M.satisfies_imp]
  | would φ ψ _ ih₂ =>
      ext w
      rw [U.mem_truthSet_iff, U.satisfies_would, Set.mem_preimage, M.mem_truthSet_iff,
        M.satisfies_would, ih₂ g]
      refine ⟨fun hsub v' hv' ↦ hsub (a := ULift.up v') hv', fun hsub v hv ↦ hsub hv⟩
  | all x φ ih =>
      ext w
      rw [U.mem_truthSet_iff, U.satisfies_all, Set.mem_preimage, M.mem_truthSet_iff,
        M.satisfies_all]
      constructor
      · intro hall b hb
        have hmem := hall (ULift.up b) hb
        rw [← U.mem_truthSet_iff, ih] at hmem
        have hfun : (fun z ↦ (Function.update g x (ULift.up b) z).down) =
            Function.update (fun z ↦ (g z).down) x b := by
          funext z; by_cases hzx : z = x <;> simp [hzx]
        rwa [Set.mem_preimage, hfun, M.mem_truthSet_iff] at hmem
      · intro hall a ha
        have hmem := hall a.down ha
        rw [← U.mem_truthSet_iff, ih, Set.mem_preimage]
        have hfun : (fun z ↦ (Function.update g x a z).down) =
            Function.update (fun z ↦ (g z).down) x a.down := by
          funext z; by_cases hzx : z = x <;> simp [hzx]
        rwa [hfun, M.mem_truthSet_iff]

/-- Pointwise satisfaction in `M.ulift` reduces to satisfaction in `M`. -/
theorem QuasiSelectionModel.satisfies_ulift {s : LangSig} (M : QuasiSelectionModel.{0, 0} s)
    (w : M.ulift.{u, v}.frame.World) (g : VarAssignment M.ulift.{u, v}.frame.Domain)
    (φ : Formula s) :
    M.ulift.{u, v}.Satisfies w g φ ↔ M.Satisfies w.down (fun x ↦ (g x).down) φ := by
  rw [satisfies_def, M.truthSet_ulift, Set.mem_preimage, ← satisfies_def]

/-- `QuasiSelectionModel.ulift` preserves `IsStalnakerian`. -/
theorem QuasiSelectionModel.isStalnakerian_ulift {s : LangSig}
    {M : QuasiSelectionModel.{0, 0} s} (hS : M.IsStalnakerian) :
    M.ulift.{u, v}.IsStalnakerian where
  success φ w g v hv := by
    rw [M.truthSet_ulift, Set.mem_preimage]
    exact hS.success φ w.down (fun x ↦ (g x).down) hv
  weakCentering φ w g hw := by
    rw [M.truthSet_ulift, Set.mem_preimage] at hw
    exact hS.weakCentering φ w.down (fun x ↦ (g x).down) hw
  limitAssumption φ w g hempty := by
    have hempty' : M.frame.sel φ w.down (fun x ↦ (g x).down) = ∅ := by
      ext v'
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv'
      have hv : ULift.up v' ∈ M.ulift.{u, v}.frame.sel φ w g := hv'
      rw [hempty] at hv
      exact hv
    have hinter := hS.limitAssumption φ w.down (fun x ↦ (g x).down) hempty'
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv1 hv2
    rw [M.truthSet_ulift, Set.mem_preimage] at hv1
    have hmem : v.down ∈ M.truthSet φ (fun x ↦ (g x).down) ∩ {x | M.frame.rel w.down x} :=
      ⟨hv1, hv2⟩
    rw [hinter] at hmem
    exact hmem
  uniformity φ ψ w g h1 h2 := by
    have h1' : M.frame.sel φ w.down (fun x ↦ (g x).down) ⊆
        M.truthSet ψ (fun x ↦ (g x).down) := fun v' hv' ↦ by
      have hv := h1 (a := ULift.up v') hv'
      rwa [M.truthSet_ulift, Set.mem_preimage] at hv
    have h2' : M.frame.sel ψ w.down (fun x ↦ (g x).down) ⊆
        M.truthSet φ (fun x ↦ (g x).down) := fun v' hv' ↦ by
      have hv := h2 (a := ULift.up v') hv'
      rwa [M.truthSet_ulift, Set.mem_preimage] at hv
    ext v
    change v.down ∈ M.frame.sel φ w.down (fun x ↦ (g x).down) ↔
      v.down ∈ M.frame.sel ψ w.down (fun x ↦ (g x).down)
    rw [hS.uniformity φ ψ w.down (fun x ↦ (g x).down) h1' h2']
  uniqueness φ w g v₁ hv₁ v₂ hv₂ :=
    ULift.ext (hS.uniqueness φ w.down (fun x ↦ (g x).down) hv₁ hv₂)
  sel_congr {_} w {g₁ g₂} h := by
    ext v
    change v.down ∈ M.frame.sel _ w.down (fun x ↦ (g₁ x).down) ↔
      v.down ∈ M.frame.sel _ w.down (fun x ↦ (g₂ x).down)
    rw [hS.sel_congr w.down fun x hx ↦ congrArg ULift.down (h x hx)]

/-! ### Completeness and Equivalence Theorems -/

private theorem CanSys.provable_of_valid_ulift {s : LangSig} {P : Formula s → Prop}
    (S : CanSys s P) {φ : Formula s}
    (h : ∀ M : QuasiSelectionModel.{u, v} s,
      M.IsStalnakerian →
      (S.isGlobConst = true → M.frame.IsGloballyConstant) →
      (S.isLocConst → M.frame.IsLocallyConstant) →
      M.ValidInModel φ) : P φ := by
  by_contra hnot
  rcases S.canonicalModel_completeness hnot with ⟨M, w, g, hS, hGC, hLC, hnsat⟩
  have hval := h (M.ulift.{u, v}) (M.isStalnakerian_ulift hS)
    (fun hgc ↦ M.frame.isGloballyConstant_ulift (hGC hgc))
    (fun hlc ↦ M.frame.isLocallyConstant_ulift (hLC hlc))
  rw [QuasiSelectionModel.validInModel_def] at hval
  exact hnsat ((M.satisfies_ulift ⟨w⟩ (fun x ↦ ⟨g x⟩) φ).mp (hval ⟨w⟩ (fun x ↦ ⟨g x⟩)))

/-- Soundness and completeness of $\mathsf{QST}$ for Stalnakerian quasi-selection models
(`\label{thm:QST-comp}`, `main.tex` lines 633–636). -/
theorem qstProves_iff_validIn_stalnakerian_quasi {φ : Formula .withEq} :
    QSTProves φ ↔
      ∀ M : QuasiSelectionModel.{u, v} .withEq, M.IsStalnakerian → M.ValidInModel φ :=
  ⟨fun h _ hS ↦ h.valid_of_isStalnakerian hS,
    fun h ↦ ((qc2vCanSys .withEq).provable_of_valid_ulift fun M hS _ _ ↦ h M hS).toQST⟩

/-- Soundness and completeness of $\mathsf{QC2}$ for globally constant Stalnakerian
quasi-selection models (`\label{thm:QC2-comp}`, `main.tex` lines 680–683). -/
theorem qc2Proves_iff_validIn_globallyConstant_stalnakerian_quasi {φ : Formula .base} :
    QC2Proves φ ↔
      ∀ M : QuasiSelectionModel.{u, v} .base,
        M.IsStalnakerian → M.frame.IsGloballyConstant → M.ValidInModel φ :=
  ⟨fun h _ hS hgc ↦ h.valid_of_isStalnakerian hS hgc,
    fun h ↦ qc2CanSys.provable_of_valid_ulift fun M hS hgc _ ↦
      h M hS (hgc qc2CanSys_isGlobConst)⟩

/-- Soundness and completeness of $\mathsf{QC2_=}$ for globally constant Stalnakerian
quasi-selection models (`\label{thm:QC2-comp}`, `main.tex` lines 680–683). -/
theorem qc2EqProves_iff_validIn_globallyConstant_stalnakerian_quasi {φ : Formula .withEq} :
    QC2EqProves φ ↔
      ∀ M : QuasiSelectionModel.{u, v} .withEq,
        M.IsStalnakerian → M.frame.IsGloballyConstant → M.ValidInModel φ :=
  ⟨fun h _ hS hgc ↦ h.valid_of_isStalnakerian hS hgc,
    fun h ↦ qc2EqCanSys.provable_of_valid_ulift fun M hS hgc _ ↦
      h M hS (hgc qc2EqCanSys_isGlobConst)⟩

/-- Soundness and completeness of $\mathsf{QC2^v_{E/=}}$ for variable-domain Stalnakerian
quasi-selection models (`\label{thm:QC2v-comp}`, `main.tex` lines 719–723). -/
theorem qc2vProves_iff_validIn_stalnakerian_quasi (vs : VarDomSig)
    {φ : Formula vs.toLangSig} :
    QC2vProves vs φ ↔
      ∀ M : QuasiSelectionModel.{u, v} vs.toLangSig, M.IsStalnakerian → M.ValidInModel φ :=
  ⟨fun h _ hS ↦ h.valid_of_isStalnakerian hS,
    fun h ↦ (qc2vCanSys vs).provable_of_valid_ulift fun M hS _ _ ↦ h M hS⟩

/-- Soundness and completeness of $\mathsf{QC2^c_{E/=}}$ for locally constant Stalnakerian
quasi-selection models (`\label{thm:QC2v-comp}`, `main.tex` lines 719–723). -/
theorem qc2cProves_iff_validIn_locallyConstant_stalnakerian_quasi (vs : VarDomSig)
    {φ : Formula vs.toLangSig} :
    QC2cProves vs φ ↔
      ∀ M : QuasiSelectionModel.{u, v} vs.toLangSig,
        M.IsStalnakerian → M.frame.IsLocallyConstant → M.ValidInModel φ :=
  ⟨fun h _ hS hlc ↦ h.valid_of_isStalnakerian hS hlc,
    fun h ↦ (qc2cCanSys vs).provable_of_valid_ulift fun M hS _ hlc ↦
      h M hS (hlc (qc2cCanSys_isLocConst vs))⟩

end Papers.arxiv_2602_04073
