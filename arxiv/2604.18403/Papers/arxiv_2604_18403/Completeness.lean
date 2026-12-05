module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.Countermodel

/-!
# Completeness of `NQ°.K(C)`

Formalization of the truth lemma `countermodel_truth`, root sequent refutation
`countermodel_refutes_root`, and the Completeness Theorem (`thm_completeness_nested`,
`thm_completeness_formula`) for `NQ°.K(C)` (`body-nested-systems2.tex:479-480`,
`app-proofs.tex:194-218`).

## Main declarations

- `Papers.arxiv_2604_18403.countermodel_truth`: falsification along `unprovableBranch`.
- `Papers.arxiv_2604_18403.countermodel_refutes_root`: `countermodel` falsifies `G₀`.
- `Papers.arxiv_2604_18403.thm_completeness_nested`: completeness for well-named nested
  sequents (`thm:completeness-nested`).
- `Papers.arxiv_2604_18403.thm_completeness_formula`: completeness corollary for formulas in
  `Q°.K(C)`.

## Source correspondence

- `body-nested-systems2.tex:479-480`, `app-proofs.tex:194-218`:
  `countermodel_truth`, `countermodel_refutes_root`, `thm_completeness_nested`,
  `thm_completeness_formula`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section Completeness

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]

public section

/-- Truth lemma for `countermodel`: every formula occurring at component `u` along
`unprovableBranch` is false at world `u` under `countermodelAssign`. -/
theorem countermodel_truth {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    ∀ (n : ℕ) {k : ℕ} {u : (countermodel C mode G₀).W} {φ : Formula Var Con Rel 0},
      φ.length ≤ n → HasFormAt (unprovableBranch C mode G₀ k) (countermodelWorldName u) φ →
      ¬ (countermodel C mode G₀).Satisfies u (countermodelAssign C mode G₀) φ
  | 0, _, _, φ, hlen, _ =>
    False.elim (Nat.not_le_of_gt φ.length_pos hlen)
  | n + 1, k, u, φ, hlen, hφ => by
    cases φ with
    | pred P ts =>
      let t0 : Fin _ → Term Var Con := fun i ↦
        match ts i with | .inl j => Fin.elim0 j | .inr t => t
      have hts : ts = fun i ↦ .free (t0 i) := by
        funext i
        cases h : ts i with
        | inl j => exact Fin.elim0 j
        | inr t => simp [t0, h]
      rw [hts] at hφ
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_pred] at hsat
      have hev : (fun i ↦ (countermodel C mode G₀).evalScopedTerm u Fin.elim0
            (countermodelAssign C mode G₀) (ts i)) =
          fun i ↦ countermodelQuot C mode G₀ (t0 i) := by
        funext i
        rw [hts, Model.evalScopedTerm_inr, countermodel_evalTerm]
      rw [hev] at hsat
      exact countermodel_pred_not_mem hwn hunp P hφ hsat
    | npred P ts =>
      let t0 : Fin _ → Term Var Con := fun i ↦
        match ts i with | .inl j => Fin.elim0 j | .inr t => t
      have hts : ts = fun i ↦ .free (t0 i) := by
        funext i
        cases h : ts i with
        | inl j => exact Fin.elim0 j
        | inr t => simp [t0, h]
      rw [hts] at hφ
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_npred] at hsat
      have hev : (fun i ↦ (countermodel C mode G₀).evalScopedTerm u Fin.elim0
            (countermodelAssign C mode G₀) (ts i)) =
          fun i ↦ countermodelQuot C mode G₀ (t0 i) := by
        funext i
        rw [hts, Model.evalScopedTerm_inr, countermodel_evalTerm]
      rw [hev] at hsat
      exact hsat (countermodel_npred_mem P hφ)
    | eq t s =>
      cases t with
      | inl j => exact Fin.elim0 j
      | inr t =>
        cases s with
        | inl j => exact Fin.elim0 j
        | inr s =>
          intro hsat
          rw [Model.satisfies_def, Model.satisfiesAux_eq, Model.evalScopedTerm_inr,
            Model.evalScopedTerm_inr, countermodel_evalTerm, countermodel_evalTerm,
            countermodelQuot_eq_iff hwn hunp, branchTermRel_iff] at hsat
          obtain ⟨_, _, hneq⟩ := hsat
          obtain ⟨k₂, hneq'⟩ := branch_idrig_sat hwn hunp hneq hφ.mem_names
          let kmax := max k k₂
          have h1 := branch_hasForm_mono hwn hunp (Nat.le_max_left k k₂) trivial hφ
          have h2 := branch_hasForm_mono hwn hunp (Nat.le_max_right k k₂) trivial hneq'
          have h2' : HasFormAt (unprovableBranch C mode G₀ kmax) (countermodelWorldName u)
              (Formula.eq (.free t) (.free s)).neg := by
            rw [Formula.neg_eq]
            exact h2
          exact branch_not_ax hwn hunp kmax (countermodelWorldName u)
            (Formula.isLiteral_eq (.free t) (.free s)) h1 h2'
    | neq t s =>
      cases t with
      | inl j => exact Fin.elim0 j
      | inr t =>
        cases s with
        | inl j => exact Fin.elim0 j
        | inr s =>
          intro hsat
          rw [Model.satisfies_def, Model.satisfiesAux_neq, Model.evalScopedTerm_inr,
            Model.evalScopedTerm_inr, countermodel_evalTerm, countermodel_evalTerm] at hsat
          exact hsat ((countermodelQuot_eq_iff hwn hunp).mpr
            ((branchTermRel_iff C mode G₀ t s).mpr ⟨countermodelWorldName u, k, hφ⟩))
    | or φ₁ φ₂ =>
      simp only [Formula.length_or] at hlen
      obtain ⟨_, h₁, h₂⟩ := branch_or_sat hwn hunp hφ
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_or] at hsat
      rcases hsat with hsat₁ | hsat₂
      · rw [← Model.satisfies_def] at hsat₁
        exact countermodel_truth hwn hunp n (by omega) h₁ hsat₁
      · rw [← Model.satisfies_def] at hsat₂
        exact countermodel_truth hwn hunp n (by omega) h₂ hsat₂
    | and φ₁ φ₂ =>
      simp only [Formula.length_and] at hlen
      obtain ⟨_, h₁ | h₂⟩ := branch_and_sat hwn hunp hφ
      · intro hsat
        rw [Model.satisfies_def, Model.satisfiesAux_and] at hsat
        have hsat₁ := hsat.1
        rw [← Model.satisfies_def] at hsat₁
        exact countermodel_truth hwn hunp n (by omega) h₁ hsat₁
      · intro hsat
        rw [Model.satisfies_def, Model.satisfiesAux_and] at hsat
        have hsat₂ := hsat.2
        rw [← Model.satisfies_def] at hsat₂
        exact countermodel_truth hwn hunp n (by omega) h₂ hsat₂
    | ex ψ =>
      simp only [Formula.length_ex] at hlen
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_ex] at hsat
      obtain ⟨o, ho, hψ⟩ := hsat
      obtain ⟨t, _, ht, rfl⟩ := countermodel_mem_D_iff.mp ho
      obtain ⟨_, hopen⟩ := branch_ex_sat hwn hunp hφ ht
      have hlen' : (ψ.open0 t).length ≤ n := by rw [Formula.length_openAt]; omega
      refine countermodel_truth hwn hunp n hlen' hopen ?_
      rw [Model.satisfies_open0, countermodel_evalTerm]
      exact hψ
    | all ψ =>
      simp only [Formula.length_all] at hlen
      obtain ⟨_, y, hy, hopen⟩ := branch_all_sat hwn hunp hφ
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_all] at hsat
      have hlen' : (ψ.open0 (.fvar y)).length ≤ n := by rw [Formula.length_openAt]; omega
      refine countermodel_truth hwn hunp n hlen' hopen ?_
      rw [Model.satisfies_open0, countermodel_evalTerm]
      exact hsat _ (countermodel_hasTermAt_mem_D hy)
    | dia ψ =>
      simp only [Formula.length_dia] at hlen
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_dia] at hsat
      obtain ⟨v, huv, hv⟩ := hsat
      rw [← Model.satisfies_def] at hv
      obtain ⟨_, hp⟩ := countermodel_R_iff.mp huv
      obtain ⟨_, hψ⟩ := branch_dia_sat hwn hunp hφ hp
      exact countermodel_truth hwn hunp n (by omega) hψ hv
    | box ψ =>
      simp only [Formula.length_box] at hlen
      obtain ⟨k', vName, hedge, hψ⟩ := branch_box_sat hwn hunp hφ
      have hvName : vName ∈ (unprovableBranch C mode G₀ k').names :=
        ((unprovableBranch C mode G₀ k').mem_names_of_mem_edges hedge).2
      let v := countermodelMkWorld (C := C) (mode := mode) (G₀ := G₀) vName ⟨k', hvName⟩
      have huv : (u, v) ∈ (countermodel C mode G₀).R := by
        refine countermodel_R_iff.mpr ⟨k', ?_⟩
        rw [NestedSequent.propPathLang_def]
        refine ⟨[.fwd], fwd_mem_ofGpcSet_lang C, ?_⟩
        rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd,
          countermodelWorldName_mkWorld]
        exact hedge
      intro hsat
      rw [Model.satisfies_def, Model.satisfiesAux_box] at hsat
      have hvsat := hsat v huv
      rw [← Model.satisfies_def] at hvsat
      rw [← countermodelWorldName_mkWorld (C := C) (mode := mode) (G₀ := G₀)
        vName ⟨k', hvName⟩] at hψ
      exact countermodel_truth hwn hunp n (by omega) hψ hvsat

/-- Root refutation: `countermodel` falsifies the root nested sequent `G₀` under
`countermodelAssign` and `countermodelRootInterp`. -/
theorem countermodel_refutes_root {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    ¬ (countermodel C mode G₀).SeqSatisfies
      (countermodelAssign C mode G₀) (countermodelRootInterp C mode G₀) G₀ := by
  let ι := countermodelRootInterp C mode G₀
  rw [Model.not_seqSatisfies_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨ha, hb⟩ := G₀.mem_names_of_mem_edges hab
    refine countermodel_R_iff.mpr ⟨0, ?_⟩
    rw [NestedSequent.propPathLang_def]
    refine ⟨[.fwd], fwd_mem_ofGpcSet_lang C, ?_⟩
    rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd, unprovableBranch_zero,
      countermodelRootInterp_name_of_mem ha, countermodelRootInterp_name_of_mem hb]
    exact hab
  · intro a sg fs t hv ht
    have ha : a ∈ G₀.names := G₀.fst_mem_names_of_mem_vertices hv
    have hta : HasTermAt (unprovableBranch C mode G₀ 0) (countermodelWorldName (ι a)) t := by
      rw [unprovableBranch_zero, countermodelRootInterp_name_of_mem ha, hasTermAt_iff]
      exact ⟨sg, fs, hv, ht⟩
    rw [countermodel_evalTerm]
    exact countermodel_hasTermAt_mem_D hta
  · intro a sg fs φ hv hφ
    have ha : a ∈ G₀.names := G₀.fst_mem_names_of_mem_vertices hv
    have hfa : HasFormAt (unprovableBranch C mode G₀ 0) (countermodelWorldName (ι a)) φ := by
      rw [unprovableBranch_zero, countermodelRootInterp_name_of_mem ha, hasFormAt_iff]
      exact ⟨sg, fs, hv, hφ⟩
    exact countermodel_truth hwn hunp φ.length le_rfl hfa

end

end Completeness

section CompletenessTheorems

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Completeness Theorem (`thm:completeness-nested`, `body-nested-systems2.tex:479-480`):
every well-named nested sequent valid on `FrameClass.{u₄, max u₁ u₂} C` is provable in
`NQ°.K(C)`. -/
theorem thm_completeness_nested [DecidableEq Name] [Infinite Name] [Countable Name]
    [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]
    (C : Set FrameCond) (mode : DpMode) {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed)
    (hval : SeqValid.{u₁, u₂, u₃, u₄, u₄, max u₁ u₂} C G) :
    Provable C mode G := by
  by_contra hunp
  have hm := countermodel_in_frameClass (Name := Name) (Var := Var) (Con := Con) (Rel := Rel)
    hwn hunp
  have hsat := (seqValid_iff C G).mp hval (countermodel C mode G) hm
    (countermodelAssign C mode G) (countermodelRootInterp C mode G)
  exact countermodel_refutes_root hwn hunp hsat

/-- Formula-level completeness (`body-nested-systems2.tex:183, 479-480`): every formula valid on
`FrameClass.{u₄, max u₁ u₂} C` has a provable singleton nested sequent `[φ]_{w₀}` in
`NQ°.K(C)`. -/
theorem thm_completeness_formula [DecidableEq Name] [Infinite Name] [Countable Name]
    [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]
    (C : Set FrameCond) (mode : DpMode) (w₀ : Name) {φ : Formula Var Con Rel 0}
    (hval : ValidOnFrameClass (FrameClass.{u₄, max u₁ u₂} C) φ) :
    Provable C mode (.node w₀ [] [φ] []) := by
  let G : NestedSequent Name Var Con Rel := .node w₀ [] [φ] []
  have hwn : G.WellNamed := by rw [NestedSequent.wellNamed_iff]; simp [G]
  have hfm : G.fm = φ := by rw [NestedSequent.fm_node]; simp
  have hseq : SeqValid.{u₁, u₂, u₃, u₄, u₄, max u₁ u₂} C G :=
    (seqValid_iff_valid_fm C hwn).mpr (hfm ▸ hval)
  exact thm_completeness_nested C mode hwn hseq

end

end CompletenessTheorems

end Papers.arxiv_2604_18403
