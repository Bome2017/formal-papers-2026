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

public import Papers.arxiv_2604_18403.ShiftAndEBR

/-!
# Case Analysis and Reduction Lemmas for Syntactic Cut-Elimination

Helper lemmas for syntactic cut-elimination (`thm:cut-elim`, `body-proof-prop2.tex:417-721`) in
`NQ°.K(C)` under `DpMode.repaired` (`arXiv:2604.18403v1`, Section 4.2): Case 1 (`ax`), Case 2
(upward non-principal permutation via `PrincipalForm` and `cut_classify_step`), and Case 3
(principal-principal reductions `cut_principal_*` and `not_principalForm_neg_of_isNegLiteral`).

## Main declarations

- `Papers.arxiv_2604_18403.cut_ax_left`, `cut_ax_right`: Case 1 axiom cut reductions.
- `Papers.arxiv_2604_18403.PrincipalForm`: unpacked principal-formula classification at `(w, α)`.
- `Papers.arxiv_2604_18403.cut_classify_step`: Case 2 non-principal permutation or principal
  classification.
- `Papers.arxiv_2604_18403.not_principalForm_neg_of_isNegLiteral`: positive literals cannot be
  principal.
- `Papers.arxiv_2604_18403.cut_principal_or_and`, `cut_principal_and_or`,
  `cut_principal_ex_all`, `cut_principal_all_ex`, `cut_principal_dia_box`,
  `cut_principal_box_dia`: Case 3 principal-principal reductions.

## Source correspondence

- `body-proof-prop2.tex:449-721` (`thm:cut-elim`): Cases (1), (2), and (3) of syntactic
  cut-elimination in `NQ°.K(C)`.

## Formalization Notes

None in cut-elimination reduction cases; Case 3 modal reduction relies on the repaired
`lem_shift_admiss_box_child` from `ShiftAndEBR.lean` (Erratum 3a).
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section PrincipalAndVertexHelpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private def InVertex (G : NestedSequent Name Var Con Rel) (w' : Name)
    (χ : Formula Var Con Rel 0) : Prop :=
  ∃ sg₀ fs₀, (w', sg₀, fs₀) ∈ G.vertices ∧ χ ∈ fs₀

private theorem mem_vertices_addForm_inv [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {α : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α).vertices) :
    (w' ≠ w ∧ (w', sg, fs) ∈ G.vertices) ∨
      (w' = w ∧ ∃ fs₀, (w, sg, fs₀) ∈ G.vertices ∧ fs = α :: fs₀) := by
  rw [NestedSequent.addForm_def] at hv
  rcases (G.mem_vertices_mapLocal_iff _ hwn).mp hv with
    ⟨hne, hvG⟩ | ⟨rfl, _, fs₀, hvG, rfl, rfl⟩
  · exact Or.inl ⟨hne, hvG⟩
  · exact Or.inr ⟨rfl, fs₀, hvG, rfl⟩

private theorem mem_vertices_addForm_sg [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {α : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α).vertices) :
    ∃ fs₀, (w', sg, fs₀) ∈ G.vertices := by
  rcases mem_vertices_addForm_inv hwn hv with ⟨_, hvG⟩ | ⟨rfl, fs₀, hvG, _⟩ <;> exact ⟨_, hvG⟩

private theorem mem_vertices_addForm_of_inVertex [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {α χ : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α).vertices)
    (hm : InVertex G w' χ) :
    ∃ fs₀, (w', sg, fs₀) ∈ G.vertices ∧ χ ∈ fs₀ := by
  obtain ⟨_, fs₀, hv₀, hχ₀⟩ := hm
  obtain ⟨_, hv₁⟩ := mem_vertices_addForm_sg hwn hv
  obtain ⟨rfl, rfl⟩ := hwn.vertices_inj hv₀ hv₁
  exact ⟨fs₀, hv₀, hχ₀⟩

private theorem eq_addForm_of_not_inVertex [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w w' : Name} {α χ : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α).vertices)
    (hχ : χ ∈ fs) (hnot : ¬ InVertex G w' χ) :
    w' = w ∧ χ = α ∧ ∃ fs₀, (w, sg, fs₀) ∈ G.vertices := by
  rcases mem_vertices_addForm_inv hwn hv with ⟨_, hvG⟩ | ⟨rfl, fs₀, hvG, rfl⟩
  · exact False.elim (hnot ⟨sg, fs, hvG, hχ⟩)
  · rcases List.mem_cons.mp hχ with rfl | hχ₀
    · exact ⟨rfl, rfl, fs₀, hvG⟩
    · exact False.elim (hnot ⟨sg, fs₀, hvG, hχ₀⟩)

private theorem not_mem_freeVars_neg_addForm [DecidableEq Name]
    {G : NestedSequent Name Var Con Rel} {w : Name} {α : Formula Var Con Rel 0} {y : Var}
    (hw : w ∈ G.names) (hy : y ∉ (G.addForm w α).freeVars) :
    y ∉ (G.addForm w α.neg).freeVars := by
  rwa [NestedSequent.freeVars_addForm_eq α.neg hw, Formula.freeVars_neg,
    ← NestedSequent.freeVars_addForm_eq α hw]

private theorem addForm_comm_step [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w v : Name}
    {α χ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (ih : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name},
      G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired h₁ (G'.addForm w' α) →
      Derivable C .repaired h₂ (G'.addForm w' α.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired h₁ ((G.addForm w α).addForm v χ))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired (G.addForm v χ) :=
  ih ((G.wellNamed_addForm_iff v χ).mpr hwn) (by simp [hw])
    (d₁.nodeEqv (NestedSequent.addForm_comm w v α χ G))
    ((lem_wk_admiss v χ d₂).nodeEqv (NestedSequent.addForm_comm w v α.neg χ G))

private theorem addTerm_comm_step [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w v : Name}
    {α : Formula Var Con Rel 0} {t : Term Var Con}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (ih : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name},
      G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired h₁ (G'.addForm w' α) →
      Derivable C .repaired h₂ (G'.addForm w' α.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired h₁ ((G.addForm w α).addTerm v t))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired (G.addTerm v t) :=
  ih (w' := w) ((G.wellNamed_addTerm_iff v t).mpr hwn) (by simp [hw])
    (by rwa [← NestedSequent.addForm_addTerm_comm])
    (by rw [← NestedSequent.addForm_addTerm_comm]; exact lem_tw_admiss v t d₂)

end PrincipalAndVertexHelpers

section PrincipalClassification

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

@[expose] public section

/-- Proof-state classification when the last rule of `Derivable C .repaired (h + 1) (G.addForm w α)`
cannot be permuted away from `(w, α)`: either `α` is the principal connective, quantifier, or
modality with unpacked premise derivation(s), or `α` is a negative literal (`IsNegLiteral`). -/
inductive PrincipalForm {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}
    [DecidableEq Name] (C : Set FrameCond) (h : ℕ) (G : NestedSequent Name Var Con Rel)
    (w : Name) : Formula Var Con Rel 0 → Prop
  /-- Principal `∨` at `(w, φ.or ψ)`. -/
  | or (φ ψ : Formula Var Con Rel 0) :
      Derivable C .repaired h ((G.addForm w φ).addForm w ψ) →
      PrincipalForm C h G w (φ.or ψ)
  /-- Principal `∧` at `(w, φ.and ψ)`. -/
  | and (φ ψ : Formula Var Con Rel 0) :
      Derivable C .repaired h (G.addForm w φ) →
      Derivable C .repaired h (G.addForm w ψ) →
      PrincipalForm C h G w (φ.and ψ)
  /-- Principal `∃` at `(w, ψ.ex)` with witness `t ∈ sg` at `(w, sg, fs) ∈ G.vertices`. -/
  | ex (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0)) (t : Term Var Con)
      (ψ : Formula Var Con Rel 1) :
      (w, sg, fs) ∈ G.vertices → t ∈ sg →
      Derivable C .repaired h ((G.addForm w ψ.ex).addForm w (ψ.open0 t)) →
      PrincipalForm C h G w ψ.ex
  /-- Principal `∀` at `(w, ψ.all)` with eigen-variable `y ∉ (G.addForm w ψ.all).freeVars`. -/
  | all (y : Var) (ψ : Formula Var Con Rel 1) :
      y ∉ (G.addForm w ψ.all).freeVars →
      Derivable C .repaired h ((G.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))) →
      PrincipalForm C h G w ψ.all
  /-- Principal `◇` at `(w, φ.dia)` reaching component `u ∈ G.names`. -/
  | dia (u : Name) (φ : Formula Var Con Rel 0) :
      u ∈ G.names → G.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u →
      Derivable C .repaired h ((G.addForm w φ.dia).addForm u φ) →
      PrincipalForm C h G w φ.dia
  /-- Principal `□` at `(w, φ.box)` introducing fresh child `u ∉ G.names`. -/
  | box (u : Name) (φ : Formula Var Con Rel 0) :
      u ∉ G.names →
      Derivable C .repaired h (G.addChild w (.node u [] [φ] [])) →
      PrincipalForm C h G w φ.box
  /-- Principal negative-literal equality step (`rep_≠`, `rep_d`, or `rig_≠`). -/
  | negLit (α : Formula Var Con Rel 0) :
      α.IsNegLiteral → PrincipalForm C h G w α

end

end PrincipalClassification

section Case1AndCase2

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- **Case 1 (`thm:cut-elim`, left `ax`)**: if `G.addForm w α` closes by `ax` at `(w', sg, fs)`,
then either `G` already contains complementary literals `(ξ, ξ.neg)` at `w'`, or `w' = w` and
`α.neg` already belongs to `G` at `w`, so `lem_ctr_admiss_of_mem` contracts `dOther` on
`G.addForm w α.neg` directly to `G`. -/
theorem cut_ax_left [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w w' : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {α ξ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α).vertices)
    (hξ : ξ ∈ fs) (hlit : ξ.IsLiteral) (hneg : ξ.neg ∈ fs)
    (dOther : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G := by
  rcases mem_vertices_addForm_inv hwn hv with ⟨_, hvG⟩ | ⟨rfl, fs₀, hvG, rfl⟩
  · exact ⟨0, Derivable.ax w' sg fs ξ hwn hvG hξ hlit hneg⟩
  · rcases List.mem_cons.mp hξ with rfl | hξ₀ <;> rcases List.mem_cons.mp hneg with hne | hneg₀
    · exact False.elim (Formula.neg_ne_self ξ hne)
    · exact ⟨h₂, lem_ctr_admiss_of_mem hwn hvG hneg₀ dOther⟩
    · have hmem : α.neg ∈ fs₀ := by rwa [← hne, Formula.neg_neg]
      exact ⟨h₂, lem_ctr_admiss_of_mem hwn hvG hmem dOther⟩
    · exact ⟨0, Derivable.ax w' sg fs₀ ξ hwn hvG hξ₀ hlit hneg₀⟩

/-- **Case 1 (`thm:cut-elim`, right `ax`)**: symmetric `ax` elimination when `G.addForm w α.neg`
closes by `ax`. -/
theorem cut_ax_right [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ : ℕ} {G : NestedSequent Name Var Con Rel} {w w' : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {α ξ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ (G.addForm w α.neg).vertices)
    (hξ : ξ ∈ fs) (hlit : ξ.IsLiteral) (hneg : ξ.neg ∈ fs)
    (dOther : Derivable C .repaired h₁ (G.addForm w α)) :
    Provable C .repaired G :=
  cut_ax_left hwn hv hξ hlit hneg (by rwa [Formula.neg_neg])

/-- If `α` is a negative literal (`¬P(t⃗)` or `t ≠ s`), then `α.neg` is a positive literal and
cannot be principal in `PrincipalForm`. -/
theorem not_principalForm_neg_of_isNegLiteral [DecidableEq Name] {C : Set FrameCond} {h : ℕ}
    {G : NestedSequent Name Var Con Rel} {w : Name} {α : Formula Var Con Rel 0}
    (hlit : α.IsNegLiteral) (hp : PrincipalForm C h G w α.neg) : False := by
  cases α with
  | npred P ts =>
    rw [Formula.neg_npred] at hp; cases hp with
    | negLit _ hneg => exact Formula.not_isNegLiteral_pred P ts hneg
  | neq t s =>
    rw [Formula.neg_neq] at hp; cases hp with
    | negLit _ hneg => exact Formula.not_isNegLiteral_eq t s hneg
  | pred _ _ | eq _ _ | or _ _ | and _ _ | ex _ | all _ | dia _ | box _ =>
    exact absurd hlit (by simp)

end

private theorem cut_nonprincipal_or [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G G' base : NestedSequent Name Var Con Rel}
    {w w' : Name} {α φ ψ : Formula Var Con Rel 0}
    (hw' : w' ∈ base.names) (hwnG' : G'.WellNamed) (hnamesG' : G'.names = base.names)
    (hw_G' : w ∈ G'.names)
    (hbase_eqv : NodeEqv base (G'.addForm w α)) (hbaseG : NodeEqv G (G'.addForm w' (φ.or ψ)))
    (ih : ∀ {G'' : NestedSequent Name Var Con Rel} {w'' : Name},
      G''.WellNamed → w'' ∈ G''.names →
      Derivable C .repaired h₁ (G''.addForm w'' α) →
      Derivable C .repaired h₂ (G''.addForm w'' α.neg) → Provable C .repaired G'')
    (dprem : Derivable C .repaired h₁ ((base.addForm w' φ).addForm w' ψ))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G := by
  have hw'_G' : w' ∈ G'.names := hnamesG' ▸ hw'
  have heqv₂ : NodeEqv (G.addForm w α.neg) ((G'.addForm w α.neg).addForm w' (φ.or ψ)) :=
    (NodeEqv.addForm w α.neg hbaseG).trans (NestedSequent.addForm_comm w' w (φ.or ψ) α.neg G')
  have d₂'' := (lem_or_inver (by simp [hw'_G']) heqv₂ d₂).nodeEqv
    ((NodeEqv.addForm w' ψ (NestedSequent.addForm_comm w w' α.neg φ G')).trans
      (NestedSequent.addForm_comm w w' α.neg ψ (G'.addForm w' φ)))
  have d₁' := dprem.nodeEqv (((NodeEqv.addForm w' φ hbase_eqv).addForm w' ψ).trans
    ((NodeEqv.addForm w' ψ (NestedSequent.addForm_comm w w' α φ G')).trans
      (NestedSequent.addForm_comm w w' α ψ (G'.addForm w' φ))))
  obtain ⟨h', dh'⟩ := ih (by simp [hwnG']) (by simp [hw_G']) d₁' d₂''
  exact ⟨h' + 1, Derivable.or w' φ ψ G' G hw'_G' hbaseG dh'⟩

private theorem cut_nonprincipal_and [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G G' base : NestedSequent Name Var Con Rel}
    {w w' : Name} {α φ ψ : Formula Var Con Rel 0}
    (hw' : w' ∈ base.names) (hwnG' : G'.WellNamed) (hnamesG' : G'.names = base.names)
    (hw_G' : w ∈ G'.names)
    (hbase_eqv : NodeEqv base (G'.addForm w α)) (hbaseG : NodeEqv G (G'.addForm w' (φ.and ψ)))
    (ih : ∀ {G'' : NestedSequent Name Var Con Rel} {w'' : Name},
      G''.WellNamed → w'' ∈ G''.names →
      Derivable C .repaired h₁ (G''.addForm w'' α) →
      Derivable C .repaired h₂ (G''.addForm w'' α.neg) → Provable C .repaired G'')
    (d₁L : Derivable C .repaired h₁ (base.addForm w' φ))
    (d₁R : Derivable C .repaired h₁ (base.addForm w' ψ))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G := by
  have hw'_G' : w' ∈ G'.names := hnamesG' ▸ hw'
  have heqv₂ : NodeEqv (G.addForm w α.neg) ((G'.addForm w α.neg).addForm w' (φ.and ψ)) :=
    (NodeEqv.addForm w α.neg hbaseG).trans (NestedSequent.addForm_comm w' w (φ.and ψ) α.neg G')
  have d₂L := (lem_and_inver_left (by simp [hw'_G']) heqv₂ d₂).nodeEqv
    (NestedSequent.addForm_comm w w' α.neg φ G')
  have d₂R := (lem_and_inver_right (by simp [hw'_G']) heqv₂ d₂).nodeEqv
    (NestedSequent.addForm_comm w w' α.neg ψ G')
  have d₁L' := d₁L.nodeEqv ((NodeEqv.addForm w' φ hbase_eqv).trans
    (NestedSequent.addForm_comm w w' α φ G'))
  have d₁R' := d₁R.nodeEqv ((NodeEqv.addForm w' ψ hbase_eqv).trans
    (NestedSequent.addForm_comm w w' α ψ G'))
  obtain ⟨hl, pL⟩ := ih (by simp [hwnG']) (by simp [hw_G']) d₁L' d₂L
  obtain ⟨hr, pR⟩ := ih (by simp [hwnG']) (by simp [hw_G']) d₁R' d₂R
  exact ⟨max hl hr + 1, Derivable.and w' φ ψ G' G hw'_G' hbaseG
    (pL.weaken_height (le_max_left hl hr)) (pR.weaken_height (le_max_right hl hr))⟩

private theorem cut_nonprincipal_all [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G G' base : NestedSequent Name Var Con Rel}
    {w w' : Name} {y : Var} {α : Formula Var Con Rel 0} {ψ : Formula Var Con Rel 1}
    (hw : w ∈ G.names) (hw' : w' ∈ base.names) (hwnG' : G'.WellNamed)
    (hnamesG' : G'.names = base.names) (hw_G' : w ∈ G'.names)
    (hy : y ∉ (G.addForm w α).freeVars)
    (hbase_eqv : NodeEqv base (G'.addForm w α)) (hbaseG : NodeEqv G (G'.addForm w' ψ.all))
    (ih : ∀ {G'' : NestedSequent Name Var Con Rel} {w'' : Name},
      G''.WellNamed → w'' ∈ G''.names →
      Derivable C .repaired h₁ (G''.addForm w'' α) →
      Derivable C .repaired h₂ (G''.addForm w'' α.neg) → Provable C .repaired G'')
    (dprem : Derivable C .repaired h₁ ((base.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y))))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G := by
  have hw'_G' : w' ∈ G'.names := hnamesG' ▸ hw'
  have heqv₂ : NodeEqv (G.addForm w α.neg) ((G'.addForm w α.neg).addForm w' ψ.all) :=
    (NodeEqv.addForm w α.neg hbaseG).trans (NestedSequent.addForm_comm w' w ψ.all α.neg G')
  have d₂' := lem_all_inver (by simp [hw'_G']) heqv₂ (not_mem_freeVars_neg_addForm hw hy) d₂
  rw [NestedSequent.addForm_addTerm_comm] at d₂'
  have d₂'' := d₂'.nodeEqv
    (NestedSequent.addForm_comm w w' α.neg (ψ.open0 (.fvar y)) (G'.addTerm w' (.fvar y)))
  have d₁' : Derivable C .repaired h₁
      (((G'.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y))).addForm w α) := by
    refine dprem.nodeEqv ?_
    have h := NodeEqv.addForm w' (ψ.open0 (.fvar y)) (NodeEqv.addTerm w' (.fvar y) hbase_eqv)
    rw [NestedSequent.addForm_addTerm_comm] at h
    exact h.trans (NestedSequent.addForm_comm w w' α (ψ.open0 (.fvar y)) (G'.addTerm w' (.fvar y)))
  obtain ⟨h', dh'⟩ := ih (by simp [hwnG']) (by simp [hw_G']) d₁' d₂''
  have hyG : y ∉ G.freeVars := fun hm ↦ hy (by
    rw [NestedSequent.freeVars_addForm_eq α hw]; exact Or.inl hm)
  exact ⟨h' + 1, Derivable.all w' y ψ G' G hw'_G' hbaseG hyG dh'⟩

private theorem cut_nonprincipal_box [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G G' base : NestedSequent Name Var Con Rel}
    {w w' u : Name} {α φ : Formula Var Con Rel 0}
    (hw' : w' ∈ base.names) (hwnG' : G'.WellNamed) (hnamesG' : G'.names = base.names)
    (hw_G' : w ∈ G'.names) (hu : u ∉ base.names)
    (hbase_eqv : NodeEqv base (G'.addForm w α)) (hbaseG : NodeEqv G (G'.addForm w' φ.box))
    (ih : ∀ {G'' : NestedSequent Name Var Con Rel} {w'' : Name},
      G''.WellNamed → w'' ∈ G''.names →
      Derivable C .repaired h₁ (G''.addForm w'' α) →
      Derivable C .repaired h₂ (G''.addForm w'' α.neg) → Provable C .repaired G'')
    (dprem : Derivable C .repaired h₁ (base.addChild w' (.node u [] [φ] [])))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G := by
  have hw'_G' : w' ∈ G'.names := hnamesG' ▸ hw'
  have hu_G' : u ∉ G'.names := hnamesG' ▸ hu
  have hw_not_u : w ∉ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names := by
    have hwu : w ≠ u := fun heq ↦ hu_G' (heq ▸ hw_G')
    simp [hwu]
  have heqv₂ : NodeEqv (G.addForm w α.neg) ((G'.addForm w α.neg).addForm w' φ.box) :=
    (NodeEqv.addForm w α.neg hbaseG).trans (NestedSequent.addForm_comm w' w φ.box α.neg G')
  have d₂' := lem_box_inver (u := u) (by simp [hw'_G']) heqv₂ (by simpa using hu_G') d₂
  rw [← NestedSequent.addChild_addForm_comm hw_not_u] at d₂'
  have d₁' : Derivable C .repaired h₁ ((G'.addChild w' (.node u [] [φ] [])).addForm w α) := by
    refine dprem.nodeEqv ?_
    rw [NestedSequent.addChild_addForm_comm hw_not_u]
    exact NodeEqv.addChild w' hbase_eqv (.refl _)
  have hwn_ch : (G'.addChild w' (.node u [] [φ] [])).WellNamed := by
    refine NestedSequent.WellNamed.addChild hwnG' (by rw [NestedSequent.wellNamed_iff]; simp) ?_
    intro z hz; simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
    exact hz ▸ hu_G'
  obtain ⟨h', dh'⟩ := ih hwn_ch ((NestedSequent.mem_names_addChild w' _ G').mpr (Or.inl hw_G'))
    d₁' d₂'
  exact ⟨h' + 1, Derivable.box w' u φ G' G hw'_G' hbaseG hu_G' dh'⟩

private theorem wellNamed_base_of_eqv [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w w' : Name} {α P : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (heqv : NodeEqv (G.addForm w α) (base.addForm w' P)) :
    base.WellNamed :=
  (base.wellNamed_addForm_iff w' P).mp (heqv.wellNamed_iff.mp (by simp [hwn]))

private theorem mem_names_split_right [DecidableEq Name]
    {G base G' : NestedSequent Name Var Con Rel} {w w' : Name} {α P : Formula Var Con Rel 0}
    (hw : w ∈ G.names) (heqv : NodeEqv (G.addForm w α) (base.addForm w' P))
    (hnames : G'.names = base.names) : w ∈ G'.names := by
  have hm : w ∈ (base.addForm w' P).names := heqv.names_perm.mem_iff.mp (by simpa using hw)
  simpa [hnames] using hm

public section

/-- **Case 2 (`thm:cut-elim`, permutation / classification)**: given a derivation `d₁` of
`G.addForm w α` at height `h₁ + 1` and `d₂` of `G.addForm w α.neg` at height `h₂`, together with
the height-sum cut induction hypothesis `ih` at left height `h₁`, either eliminates the cut
directly (`ax` or upward non-principal permutation preserving `α`) or returns `PrincipalForm`
certifying that `α` is principal at `(w, α)`. -/
theorem cut_classify_step [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {α : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (ih : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name},
      G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired h₁ (G'.addForm w' α) →
      Derivable C .repaired h₂ (G'.addForm w' α.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired (h₁ + 1) (G.addForm w α))
    (d₂ : Derivable C .repaired h₂ (G.addForm w α.neg)) :
    Provable C .repaired G ∨ PrincipalForm C h₁ G w α := by
  classical
  cases d₁ with
  | ax _ sg fs ξ _ hv hξ hlit hneg => exact Or.inl (cut_ax_left hwn hv hξ hlit hneg d₂)
  | or w' φ ψ base _ hw' heqv dprem =>
    rcases NodeEqv.split_addForm (wellNamed_base_of_eqv hwn heqv) hw' hw heqv.symm with
      ⟨rfl, rfl, hbb⟩ | ⟨G', hwnG', hnamesG', _, _, hbase_eqv, hbaseG⟩
    · exact Or.inr (PrincipalForm.or φ ψ
        (dprem.nodeEqv ((NodeEqv.addForm w' φ hbb).addForm w' ψ)))
    · exact Or.inl (cut_nonprincipal_or hw' hwnG' hnamesG'
        (mem_names_split_right hw heqv hnamesG') hbase_eqv hbaseG ih dprem d₂)
  | and w' φ ψ base _ hw' heqv d₁L d₁R =>
    rcases NodeEqv.split_addForm (wellNamed_base_of_eqv hwn heqv) hw' hw heqv.symm with
      ⟨rfl, rfl, hbb⟩ | ⟨G', hwnG', hnamesG', _, _, hbase_eqv, hbaseG⟩
    · exact Or.inr (PrincipalForm.and φ ψ
        (d₁L.nodeEqv (NodeEqv.addForm w' φ hbb)) (d₁R.nodeEqv (NodeEqv.addForm w' ψ hbb)))
    · exact Or.inl (cut_nonprincipal_and hw' hwnG' hnamesG'
        (mem_names_split_right hw heqv hnamesG') hbase_eqv hbaseG ih d₁L d₁R d₂)
  | ex w' sg fs t ψ _ hv ht hex dprem =>
    by_cases hmem : InVertex G w' ψ.ex
    · obtain ⟨fs₀, hv₀, hex₀⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem
      obtain ⟨h', dh'⟩ := addForm_comm_step hwn hw ih dprem d₂
      exact Or.inl ⟨h' + 1, Derivable.ex w' sg fs₀ t ψ G hv₀ ht hex₀ dh'⟩
    · obtain ⟨rfl, rfl, fs₀, hv₀⟩ := eq_addForm_of_not_inVertex hwn hv hex hmem
      exact Or.inr (PrincipalForm.ex sg fs₀ t ψ hv₀ ht dprem)
  | all w' y ψ base _ hw' heqv hy dprem =>
    rcases NodeEqv.split_addForm (wellNamed_base_of_eqv hwn heqv) hw' hw heqv.symm with
      ⟨rfl, rfl, hbb⟩ | ⟨G', hwnG', hnamesG', _, _, hbase_eqv, hbaseG⟩
    · exact Or.inr (PrincipalForm.all y ψ hy
        (dprem.nodeEqv ((NodeEqv.addTerm w' (.fvar y) hbb).addForm w' (ψ.open0 (.fvar y)))))
    · exact Or.inl (cut_nonprincipal_all hw hw' hwnG' hnamesG'
        (mem_names_split_right hw heqv hnamesG') hy hbase_eqv hbaseG ih dprem d₂)
  | dia w' u sg fs φ _ hv hdia hu hpath dprem =>
    have hu_G : u ∈ G.names := by simpa using hu
    have hpath_G : G.PropPathLang w'
        ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
      rwa [NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal] at hpath
    by_cases hmem : InVertex G w' φ.dia
    · obtain ⟨fs₀, hv₀, hdia₀⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem
      obtain ⟨h', dh'⟩ := addForm_comm_step hwn hw ih dprem d₂
      exact Or.inl ⟨h' + 1, Derivable.dia w' u sg fs₀ φ G hv₀ hdia₀ hu_G hpath_G dh'⟩
    · obtain ⟨rfl, rfl, _, _⟩ := eq_addForm_of_not_inVertex hwn hv hdia hmem
      exact Or.inr (PrincipalForm.dia u φ hu_G hpath_G dprem)
  | box w' u φ base _ hw' heqv hu dprem =>
    rcases NodeEqv.split_addForm (wellNamed_base_of_eqv hwn heqv) hw' hw heqv.symm with
      ⟨rfl, rfl, hbb⟩ | ⟨G', hwnG', hnamesG', _, _, hbase_eqv, hbaseG⟩
    · have hu_G : u ∉ G.names := fun hm ↦ hu (hbb.names_perm.mem_iff.mpr hm)
      exact Or.inr
        (PrincipalForm.box u φ hu_G (dprem.nodeEqv (NodeEqv.addChild w' hbb (.refl _))))
    · exact Or.inl (cut_nonprincipal_box hw' hwnG' hnamesG'
        (mem_names_split_right hw heqv hnamesG') hu hbase_eqv hbaseG ih dprem d₂)
  | nidref w' t _ hw' dprem =>
    obtain ⟨h', dh'⟩ := addForm_comm_step hwn hw ih dprem d₂
    exact Or.inl ⟨h' + 1, Derivable.nidref w' t G (by simpa using hw') dh'⟩
  | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
    by_cases hmem : InVertex G w' (.neq (.free t) (.free s)) ∧ InVertex G w' (N.open0 t)
    · obtain ⟨fs₀, hv₀, hneq₀⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem.1
      obtain ⟨fs₁, hv₁, hN₁⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem.2
      obtain ⟨_, rfl⟩ := hwn.vertices_inj hv₀ hv₁
      obtain ⟨h', dh'⟩ := addForm_comm_step hwn hw ih dprem d₂
      exact Or.inl ⟨h' + 1, Derivable.idrep w' sg fs₀ t s N G hv₀ hneq₀ hneg hN₁ dh'⟩
    · rcases not_and_or.mp hmem with hnot | hnot
      · obtain ⟨_, rfl, _⟩ := eq_addForm_of_not_inVertex hwn hv hneq hnot
        exact Or.inr (PrincipalForm.negLit _ (by simp))
      · obtain ⟨_, rfl, _⟩ := eq_addForm_of_not_inVertex hwn hv hN hnot
        exact Or.inr (PrincipalForm.negLit _ (hneg.openAt 0 t))
  | drep w' sg fs t s _ hv ht hneq dprem =>
    by_cases hmem : InVertex G w' (.neq (.free t) (.free s))
    · obtain ⟨fs₀, hv₀, hneq₀⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem
      obtain ⟨h', dh'⟩ := addTerm_comm_step hwn hw ih dprem d₂
      exact Or.inl ⟨h' + 1, Derivable.drep w' sg fs₀ t s G hv₀ ht hneq₀ dh'⟩
    · obtain ⟨_, rfl, _⟩ := eq_addForm_of_not_inVertex hwn hv hneq hmem
      exact Or.inr (PrincipalForm.negLit _ (by simp))
  | idrig w' u sg fs s t _ hv hneq hu hne dprem =>
    by_cases hmem : InVertex G w' (.neq (.free s) (.free t))
    · obtain ⟨fs₀, hv₀, hneq₀⟩ := mem_vertices_addForm_of_inVertex hwn hv hmem
      obtain ⟨h', dh'⟩ := addForm_comm_step hwn hw ih dprem d₂
      exact Or.inl ⟨h' + 1, Derivable.idrig w' u sg fs₀ s t G hv₀ hneq₀ (by simpa using hu) hne dh'⟩
    · obtain ⟨_, rfl, _⟩ := eq_addForm_of_not_inVertex hwn hv hneq hmem
      exact Or.inr (PrincipalForm.negLit _ (by simp))
  | dp w' u sg fs t _ hdom hv ht hu hne hsc dprem =>
    obtain ⟨fs₀, hv₀⟩ := mem_vertices_addForm_sg hwn hv
    rw [NestedSequent.addForm_def, dpSideCond_mapLocal] at hsc
    obtain ⟨h', dh'⟩ := addTerm_comm_step hwn hw ih dprem d₂
    exact Or.inl ⟨h' + 1, Derivable.dp w' u sg fs₀ t G hdom hv₀ ht (by simpa using hu) hne hsc dh'⟩
  | d w' u _ hser hw' hu dprem =>
    have hw'_G : w' ∈ G.names := by simpa using hw'
    have hu_G : u ∉ G.names := by simpa using hu
    have hwu : w ≠ u := fun heq ↦ hu_G (heq ▸ hw)
    have hw_not_u : w ∉ (NestedSequent.node u [] [] [] : NestedSequent Name Var Con Rel).names := by
      simp [hwu]
    have d₂' := lem_d_inver (w := w') (u := u) d₂ (by simpa using hw'_G) (by simpa using hu_G)
    rw [← NestedSequent.addChild_addForm_comm hw_not_u] at dprem d₂'
    have hwn_ch : (G.addChild w' (.node u [] [] [])).WellNamed := by
      refine NestedSequent.WellNamed.addChild hwn (by rw [NestedSequent.wellNamed_iff]; simp) ?_
      intro z hz; simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
      exact hz ▸ hu_G
    obtain ⟨h', dh'⟩ := ih hwn_ch ((NestedSequent.mem_names_addChild w' _ G).mpr (Or.inl hw))
      dprem d₂'
    exact Or.inl ⟨h' + 1, Derivable.d w' u G hser hw'_G hu_G dh'⟩
  | ne w' y _ hne hw' hy dprem =>
    have hy_G : y ∉ G.freeVars :=
      fun hm ↦ hy (by rw [NestedSequent.freeVars_addForm_eq α hw]; exact Or.inl hm)
    obtain ⟨h', dh'⟩ := addTerm_comm_step hwn hw ih dprem d₂
    exact Or.inl ⟨h' + 1, Derivable.ne w' y G hne (by simpa using hw') hy_G dh'⟩
  | cd w' t _ hcd hw' dprem =>
    obtain ⟨h', dh'⟩ := addTerm_comm_step hwn hw ih dprem d₂
    exact Or.inl ⟨h' + 1, Derivable.cd w' t G hcd (by simpa using hw') dh'⟩

end

end Case1AndCase2

section Case3PrincipalReductions

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- **Case 3 (`thm:cut-elim`, `∨` vs. `∧`)**: principal disjunction vs. conjunction cut reduces
to two cuts on the strictly shorter subformulas `φ` and `ψ`. -/
theorem cut_principal_or_and [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ h₃ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ ψ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < (φ.or ψ).length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired h₁ ((G.addForm w φ).addForm w ψ))
    (d₂L : Derivable C .repaired h₂ (G.addForm w φ.neg))
    (d₂R : Derivable C .repaired h₃ (G.addForm w ψ.neg)) :
    Provable C .repaired G := by
  have hlen_φ : φ.length < (φ.or ψ).length := by
    have := Formula.length_pos ψ; simp only [Formula.length_or]; omega
  have hlen_ψ : ψ.length < (φ.or ψ).length := by
    have := Formula.length_pos φ; simp only [Formula.length_or]; omega
  have d₁' := d₁.nodeEqv (NestedSequent.addForm_comm w w φ ψ G)
  have d₂L' := (lem_wk_admiss w ψ d₂L).nodeEqv (NestedSequent.addForm_comm w w φ.neg ψ G)
  obtain ⟨_, dψ⟩ := ih_len hlen_φ ((G.wellNamed_addForm_iff w ψ).mpr hwn) (by simp [hw]) d₁' d₂L'
  exact ih_len hlen_ψ hwn hw dψ d₂R

/-- **Case 3 (`thm:cut-elim`, `∧` vs. `∨`)**: symmetric conjunction vs. disjunction principal
cut, reduced to `cut_principal_or_and` via `Formula.neg_neg`. -/
theorem cut_principal_and_or [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ h₃ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {φ ψ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < (φ.and ψ).length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁L : Derivable C .repaired h₁ (G.addForm w φ))
    (d₁R : Derivable C .repaired h₂ (G.addForm w ψ))
    (d₂ : Derivable C .repaired h₃ ((G.addForm w φ.neg).addForm w ψ.neg)) :
    Provable C .repaired G := by
  refine cut_principal_or_and (h₁ := h₃) (h₂ := h₁) (h₃ := h₂) (φ := φ.neg) (ψ := ψ.neg)
    hwn hw ?_ d₂ (by rwa [Formula.neg_neg]) (by rwa [Formula.neg_neg])
  intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
  exact ih_len (by simpa [Formula.length_or, Formula.length_and, Formula.length_neg] using hlt)
    hwn' hw' d'₁ d'₂

/-- **Case 3 (`thm:cut-elim`, `∃` vs. `∀`)**: principal existential vs. universal cut reduces via
`lem_wk_admiss`, height-sum cut on `ψ.ex`, substitution `lem_ps_admiss`, term contraction
`lem_tc_admiss_of_mem`, and a shorter cut on `ψ.open0 t`. -/
theorem cut_principal_ex_all [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {t : Term Var Con}
    {y : Var} {ψ : Formula Var Con Rel 1}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (hv : (w, sg, fs) ∈ G.vertices) (ht : t ∈ sg)
    (hy : y ∉ (G.addForm w ψ.neg.all).freeVars)
    (ih_sum : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
      k₁ + k₂ < (h₁ + 1) + (h₂ + 1) → G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired k₁ (G'.addForm w' ψ.ex) →
      Derivable C .repaired k₂ (G'.addForm w' ψ.ex.neg) → Provable C .repaired G')
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < ψ.ex.length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁_prem : Derivable C .repaired h₁ ((G.addForm w ψ.ex).addForm w (ψ.open0 t)))
    (d₂ : Derivable C .repaired (h₂ + 1) (G.addForm w ψ.neg.all))
    (d₂_prem :
      Derivable C .repaired h₂ ((G.addTerm w (.fvar y)).addForm w (ψ.neg.open0 (.fvar y)))) :
    Provable C .repaired G := by
  have d₁' := d₁_prem.nodeEqv (NestedSequent.addForm_comm w w ψ.ex (ψ.open0 t) G)
  have d₂' : Derivable C .repaired (h₂ + 1) ((G.addForm w (ψ.open0 t)).addForm w ψ.ex.neg) := by
    rw [Formula.neg_ex]
    exact (lem_wk_admiss w (ψ.open0 t) d₂).nodeEqv
      (NestedSequent.addForm_comm w w ψ.neg.all (ψ.open0 t) G)
  obtain ⟨_, dL⟩ := ih_sum (by omega) ((G.wellNamed_addForm_iff w (ψ.open0 t)).mpr hwn)
    (by simp [hw]) d₁' d₂'
  rw [NestedSequent.freeVars_addForm_eq ψ.neg.all hw, Formula.freeVars_all, Formula.freeVars_neg,
    Set.mem_union, not_or] at hy
  have hy_neg : y ∉ ψ.neg.freeVars := by simpa using hy.2
  have d_sub := lem_ps_admiss y t d₂_prem
  rw [NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
    G.subst_eq_self_of_notMem t hy.1, Term.subst_fvar_self, Formula.subst_openAt,
    Formula.subst_eq_self_of_notMem t ψ.neg hy_neg, Term.subst_fvar_self,
    ← NestedSequent.addForm_addTerm_comm] at d_sub
  obtain ⟨_, hv', _⟩ := NestedSequent.mem_vertices_addForm_subset w (ψ.neg.open0 t) hwn hv
  have dR := lem_tc_admiss_of_mem ((G.wellNamed_addForm_iff w (ψ.neg.open0 t)).mpr hwn)
    hv' ht d_sub
  exact ih_len (by rw [Formula.length_openAt, Formula.length_ex]; omega) hwn hw dL
    (by rwa [Formula.neg_openAt])

/-- **Case 3 (`thm:cut-elim`, `∀` vs. `∃`)**: symmetric universal vs. existential principal cut,
reduced to `cut_principal_ex_all` via `Formula.neg_neg`. -/
theorem cut_principal_all_ex [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)} {t : Term Var Con}
    {y : Var} {ψ : Formula Var Con Rel 1}
    (hwn : G.WellNamed) (hw : w ∈ G.names)
    (hv : (w, sg, fs) ∈ G.vertices) (ht : t ∈ sg)
    (hy : y ∉ (G.addForm w ψ.all).freeVars)
    (ih_sum : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
      k₁ + k₂ < (h₁ + 1) + (h₂ + 1) → G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired k₁ (G'.addForm w' ψ.all) →
      Derivable C .repaired k₂ (G'.addForm w' ψ.all.neg) → Provable C .repaired G')
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < ψ.all.length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired (h₁ + 1) (G.addForm w ψ.all))
    (d₁_prem : Derivable C .repaired h₁ ((G.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))))
    (d₂_prem : Derivable C .repaired h₂ ((G.addForm w ψ.neg.ex).addForm w (ψ.neg.open0 t))) :
    Provable C .repaired G := by
  refine cut_principal_ex_all (ψ := ψ.neg) (h₁ := h₂) (h₂ := h₁) hwn hw hv ht
    (by rwa [Formula.neg_neg]) ?_ ?_ d₂_prem (by rwa [Formula.neg_neg]) (by rwa [Formula.neg_neg])
  · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
    rw [Formula.neg_ex, Formula.neg_neg] at d'₂
    exact ih_sum (k₁ := k₂) (k₂ := k₁) (by omega) hwn' hw' d'₂ (by rwa [Formula.neg_all])
  · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
    exact ih_len (by simpa [Formula.length_ex, Formula.length_all, Formula.length_neg] using hlt)
      hwn' hw' d'₁ d'₂

/-- **Case 3 (`thm:cut-elim`, `◇` vs. `□`)**: principal diamond vs. box cut reduces via
`lem_wk_admiss`, height-sum cut on `φ.dia`, repaired shift `lem_shift_admiss_box_child`, and a
shorter cut on `φ` at reachable component `u`. -/
theorem cut_principal_dia_box [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w u u' : Name}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (hu : u ∈ G.names) (hu' : u' ∉ G.names)
    (hpath : G.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u)
    (ih_sum : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
      k₁ + k₂ < (h₁ + 1) + (h₂ + 1) → G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired k₁ (G'.addForm w' φ.dia) →
      Derivable C .repaired k₂ (G'.addForm w' φ.dia.neg) → Provable C .repaired G')
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < φ.dia.length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁_prem : Derivable C .repaired h₁ ((G.addForm w φ.dia).addForm u φ))
    (d₂ : Derivable C .repaired (h₂ + 1) (G.addForm w φ.neg.box))
    (d₂_prem : Derivable C .repaired h₂ (G.addChild w (.node u' [] [φ.neg] []))) :
    Provable C .repaired G := by
  have d₁' := d₁_prem.nodeEqv (NestedSequent.addForm_comm w u φ.dia φ G)
  have d₂' : Derivable C .repaired (h₂ + 1) ((G.addForm u φ).addForm w φ.dia.neg) := by
    rw [Formula.neg_dia]
    exact (lem_wk_admiss u φ d₂).nodeEqv (NestedSequent.addForm_comm w u φ.neg.box φ G)
  obtain ⟨_, dL⟩ := ih_sum (by omega) ((G.wellNamed_addForm_iff u φ).mpr hwn) (by simp [hw]) d₁' d₂'
  have dR := lem_shift_admiss_box_child hw hu' hu hpath d₂_prem
  exact ih_len (by simp only [Formula.length_dia]; omega) hwn hu dL dR

/-- **Case 3 (`thm:cut-elim`, `□` vs. `◇`)**: symmetric box vs. diamond principal cut, reduced to
`cut_principal_dia_box` via `Formula.neg_neg`. -/
theorem cut_principal_box_dia [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {h₁ h₂ : ℕ} {G : NestedSequent Name Var Con Rel} {w u u' : Name}
    {φ : Formula Var Con Rel 0}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (hu : u ∈ G.names) (hu' : u' ∉ G.names)
    (hpath : G.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u)
    (ih_sum : ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
      k₁ + k₂ < (h₁ + 1) + (h₂ + 1) → G'.WellNamed → w' ∈ G'.names →
      Derivable C .repaired k₁ (G'.addForm w' φ.box) →
      Derivable C .repaired k₂ (G'.addForm w' φ.box.neg) → Provable C .repaired G')
    (ih_len : ∀ {χ : Formula Var Con Rel 0}, χ.length < φ.box.length →
      ∀ {G' : NestedSequent Name Var Con Rel} {w' : Name} {k₁ k₂ : ℕ},
        G'.WellNamed → w' ∈ G'.names →
        Derivable C .repaired k₁ (G'.addForm w' χ) →
        Derivable C .repaired k₂ (G'.addForm w' χ.neg) → Provable C .repaired G')
    (d₁ : Derivable C .repaired (h₁ + 1) (G.addForm w φ.box))
    (d₁_prem : Derivable C .repaired h₁ (G.addChild w (.node u' [] [φ] [])))
    (d₂_prem : Derivable C .repaired h₂ ((G.addForm w φ.neg.dia).addForm u φ.neg)) :
    Provable C .repaired G := by
  refine cut_principal_dia_box (φ := φ.neg) (h₁ := h₂) (h₂ := h₁) hwn hw hu hu' hpath ?_ ?_
    d₂_prem (by rwa [Formula.neg_neg]) (by rwa [Formula.neg_neg])
  · intro G' w' k₁ k₂ hlt hwn' hw' d'₁ d'₂
    rw [Formula.neg_dia, Formula.neg_neg] at d'₂
    exact ih_sum (k₁ := k₂) (k₂ := k₁) (by omega) hwn' hw' d'₂ (by rwa [Formula.neg_box])
  · intro χ hlt G' w' k₁ k₂ hwn' hw' d'₁ d'₂
    exact ih_len (by simpa [Formula.length_dia, Formula.length_box, Formula.length_neg] using hlt)
      hwn' hw' d'₁ d'₂

end

end Case3PrincipalReductions

end Papers.arxiv_2604_18403
