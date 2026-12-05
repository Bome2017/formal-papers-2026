module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourEightDefs

/-!
# Frame Characterizations in the $(8\text{-}4)$ Modal Logic: Traditional and Out-of-Bubble Frames

This module formalizes the first half of the frame-correspondence theory for $(8\text{-}4)$ modal
frames (`FourEightFrame`) under standard Lean axioms, connecting classical relational Kripke
validity (`ModalFormula.ValidOnFrame`) with many-logics validity (`MLFrame.Valid` and
`MLFrame.ValidFourEight`), resolving the transitivity discrepancy on heterogeneous three-world
chains, and establishing the characterization of out-of-the-bubble frames:

1. **Two-valued Kripke bridge and one-way preservation**: every classical Kripke valuation
   `V : Var → Set W` induces a `{⊥, ⊤}`-valued model `kripkeToFourEightModel F V` whose evaluation
   agrees with classical satisfaction (`evalModal_kripkeToFourEightModel`,
   `satisfies_kripkeToFourEightModel_iff`), yielding one-way frame-property preservation from
   $(8\text{-}4)$ validity to Kripke frame properties (`valid_imp_prop_of_validOnFrame_iff`,
   `validFourEight_imp_prop_of_validOnFrame_iff`).
2. **Reflexivity**: $R$ is reflexive if and only if $\Box \varphi \to \varphi$ is valid on $F$ for
   all $\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$
   (`isRefl_iff_forall_validFourEight_axiomT`).
3. **Transitivity counterexamples and two sharp characterizations**: explicit three-world
   transitive counterexamples on `EightFourVal`
   (`exists_isTrans_not_validFourEight_axiomFour`) and `LiteralB8`
   (`exists_literalB8_isTrans_not_valid_axiomFour`) show that $\Box p_0 \to \Box \Box p_0$ fails
   when an intermediate world changes subalgebra. Transitivity alone is characterized by
   $\Box \circ \varphi \to \Box \Box \circ \varphi$
   (`isTrans_iff_forall_validFourEight_ball_axiomFour`), while
   $\Box \varphi \to \Box \Box \varphi$ characterizes transitivity conjoined with
   $(w, w') \in R \to (w', u) \in R \to I(w) = I(u) \to I(w') = I(w)$
   (`forall_validFourEight_axiomFour_iff`).
4. **Euclidean frames and two-way $\circ$-substitution preservation**: the universal three-world
   frame with two subalgebras refutes $\Diamond p_0 \to \Box \Diamond p_0$
   (`exists_isEuclidean_not_validFourEight_axiomFive`), Euclideanity is characterized by axiom
   $5^\circ$ ($\Diamond \circ \varphi \to \Box \Diamond \circ \varphi$,
   `isEuclidean_iff_forall_validFourEight_ball_axiomFive`), and `ballSubst` preserves and reflects
   Kripke frame validity (`validFourEight_ballSubst_iff_validOnFrame`,
   `validFourEight_ballSubst_iff_prop`).
5. **Out-of-the-bubble frames**: definition of `MLFrame.IsOutOfBubble`, verification of the three
   six-world example frames `figExampleF1`, `figExampleF2`, and `figExampleF3`, characterization
   by $\Diamond \top \to (\Box \neg \circ \varphi \to \neg \Box \varphi)$ on `EightFourVal`
   (`isOutOfBubble_iff_forall_validFourEight`), and refutation on `LiteralB8`
   (`exists_literalB8_isOutOfBubble_not_valid`).

## Main declarations

- `Papers.arxiv_2602_20287.kripkeToFourEightModel`,
  `Papers.arxiv_2602_20287.valid_imp_prop_of_validOnFrame_iff`,
  `Papers.arxiv_2602_20287.validFourEight_imp_prop_of_validOnFrame_iff`
- `Papers.arxiv_2602_20287.isRefl_iff_forall_validFourEight_axiomT`
- `Papers.arxiv_2602_20287.exists_isTrans_not_validFourEight_axiomFour`,
  `Papers.arxiv_2602_20287.exists_literalB8_isTrans_not_valid_axiomFour`,
  `Papers.arxiv_2602_20287.isTrans_iff_forall_validFourEight_ball_axiomFour`,
  `Papers.arxiv_2602_20287.forall_validFourEight_axiomFour_iff`
- `Papers.arxiv_2602_20287.exists_isEuclidean_not_validFourEight_axiomFive`,
  `Papers.arxiv_2602_20287.isEuclidean_iff_forall_validFourEight_ball_axiomFive`
- `Papers.arxiv_2602_20287.validFourEight_ballSubst_iff_validOnFrame`,
  `Papers.arxiv_2602_20287.validFourEight_ballSubst_iff_prop`
- `Papers.arxiv_2602_20287.MLFrame.IsOutOfBubble`, `Papers.arxiv_2602_20287.figExampleF1`,
  `Papers.arxiv_2602_20287.figExampleF2`, `Papers.arxiv_2602_20287.figExampleF3`,
  `Papers.arxiv_2602_20287.isOutOfBubble_iff_forall_validFourEight`,
  `Papers.arxiv_2602_20287.exists_literalB8_isOutOfBubble_not_valid`

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 5 `\label{sec_prop}`,
  lines 605–860):
  - Theorem 5.1 (`\label{one-direction-preservation}`, lines 613–621): `kripkeVal`,
    `kripkeToFourEightModel`, `evalModal_kripkeToFourEightModel`,
    `satisfies_kripkeToFourEightModel_iff`, `validOnFrame_of_valid_eightFour`,
    `validOnFrame_of_validFourEight_toModalBallFormula`, `valid_imp_prop_of_validOnFrame_iff`,
    `validFourEight_imp_prop_of_validOnFrame_iff`.
  - Theorem 5.2 (lines 625–631): `validFourEight_axiomT_of_isRefl`,
    `isRefl_iff_forall_validFourEight_axiomT`.
  - Theorem 5.3 (lines 633–639): `exists_isTrans_not_validFourEight_axiomFour`,
    `exists_literalB8_isTrans_not_valid_axiomFour`, `validFourEight_ball_axiomFour_of_isTrans`,
    `isTrans_iff_forall_validFourEight_ball_axiomFour`,
    `validFourEight_axiomFour_of_isTrans_of_lat_eq`, `forall_validFourEight_axiomFour_iff`.
  - Theorem 5.4 (`\label{Euc_no}`, lines 641–647):
    `exists_isEuclidean_not_validFourEight_axiomFive`.
  - Theorem 5.5 (`\label{Euc_yes}`, lines 651–656):
    `validFourEight_ball_axiomFive_of_isEuclidean`,
    `isEuclidean_iff_forall_validFourEight_ball_axiomFive`.
  - Theorem 5.6 (`\label{two-direction-preservation}`, lines 660–677):
    `validFourEight_ballSubst_iff_validOnFrame`, `validFourEight_ballSubst_iff_prop`.
  - Out-of-the-bubble definition and Figure 2 (`\label{fig-example}`, lines 682–845):
    `MLFrame.IsOutOfBubble`, `figExampleF1`, `figExampleF2`, `figExampleF3`,
    `isOutOfBubble_figExampleF1`, `not_isOutOfBubble_figExampleF2`,
    `not_isOutOfBubble_figExampleF3`.
  - Theorem 5.7 (`\label{outofbubble}`, lines 846–859): `isOutOfBubble_iff_forall_validFourEight`,
    `isOutOfBubble_iff_forall_validFourEight_ballVerum`,
    `exists_literalB8_isOutOfBubble_not_valid`.

## Formalization Notes

- Theorem 5.3 (`main.tex`, lines 633–639): the forward proof treats $v_w(\Box \Box \varphi)$ as a
  single infimum over two-step reachable worlds, omitting the intermediate down-interpretation
  into $I(w')$. On the transitive frame $0 \to 1 \to 2$ ($0 \to 2$) with $I(0) = I(2) = B_0$ and
  $I(1) = B_1$, $v_2(p_0) = z_0$ gives $v_0(\Box p_0) = z_0 \in D$ whereas $v_1(\Box p_0) = \bot$
  and $v_0(\Box \Box p_0) = \bot \notin D$ (`exists_isTrans_not_validFourEight_axiomFour`,
  `exists_literalB8_isTrans_not_valid_axiomFour`). Transitivity is characterized by
  $\Box \circ \varphi \to \Box \Box \circ \varphi$
  (`isTrans_iff_forall_validFourEight_ball_axiomFour`), and $\Box \varphi \to \Box \Box \varphi$
  characterizes transitivity together with intermediate-lattice interpolation
  (`forall_validFourEight_axiomFour_iff`).
- Theorem 5.7 (`main.tex`, lines 850–859): holds on `EightFourVal`
  (`isOutOfBubble_iff_forall_validFourEight`), while on `LiteralB8` (`Fin 3 → Bool`) the coatom
  witness from `literalB8_downInterp_coatom_mem_ultrafilter` refutes the forward implication
  (`exists_literalB8_isOutOfBubble_not_valid`).
-/

public section

namespace Papers.arxiv_2602_20287

universe u v w

/-! ### Internal algebraic and modal evaluation helpers -/

private theorem top_mem_eightFourDesignated : (⊤ : EightFourVal) ∈ eightFourDesignated :=
  mem_eightFourDesignated_iff.mpr (Or.inl EightFourVal.top_def)

private theorem bot_notMem_eightFourDesignated : (⊥ : EightFourVal) ∉ eightFourDesignated := by
  rw [EightFourVal.bot_def, mem_eightFourDesignated_iff]
  rintro (h | ⟨_, h⟩) <;> cases h

private theorem mid_true_mem_eightFourDesignated (i : Fin 3) :
    EightFourVal.mid i true ∈ eightFourDesignated :=
  mem_eightFourDesignated_iff.mpr (Or.inr ⟨i, rfl⟩)

private theorem eightFourDesignated_upward {x y : EightFourVal}
    (hx : x ∈ eightFourDesignated) (hxy : x ≤ y) :
    y ∈ eightFourDesignated := by
  rcases (EightFourVal.le_iff x y).mp hxy with rfl | rfl | rfl
  · exact absurd hx bot_notMem_eightFourDesignated
  · exact top_mem_eightFourDesignated
  · exact hx

private theorem compl_mem_eightFourDesignated_iff {x : EightFourVal} :
    xᶜ ∈ eightFourDesignated ↔ x ∉ eightFourDesignated := by
  rcases x with _ | _ | ⟨i, _ | _⟩
  · rw [EightFourVal.compl_bot, mem_eightFourDesignated_iff, mem_eightFourDesignated_iff]
    exact ⟨fun _ h ↦ (by rcases h with h | ⟨_, h⟩ <;> cases h), fun _ ↦ Or.inl rfl⟩
  · rw [EightFourVal.compl_top, mem_eightFourDesignated_iff, mem_eightFourDesignated_iff]
    exact ⟨fun h _ ↦ (by rcases h with h | ⟨_, h⟩ <;> cases h), fun h ↦ absurd (Or.inl rfl) h⟩
  · rw [EightFourVal.compl_mid, Bool.not_false, mem_eightFourDesignated_iff,
      mem_eightFourDesignated_iff]
    exact ⟨fun _ h ↦ (by rcases h with h | ⟨_, h⟩ <;> cases h), fun _ ↦ Or.inr ⟨i, rfl⟩⟩
  · rw [EightFourVal.compl_mid, Bool.not_true, mem_eightFourDesignated_iff,
      mem_eightFourDesignated_iff]
    exact ⟨fun h _ ↦ (by rcases h with h | ⟨_, h⟩ <;> cases h),
      fun h ↦ absurd (Or.inr ⟨i, rfl⟩) h⟩

private theorem sup_mem_eightFourDesignated_iff_of_subalg {i : Fin 3} {x y : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hy : y ∈ eightFourSubalg i) :
    x ⊔ y ∈ eightFourDesignated ↔ x ∈ eightFourDesignated ∨ y ∈ eightFourDesignated := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (eightFourDesignated_upward · le_sup_left)
    (eightFourDesignated_upward · le_sup_right)⟩
  by_contra hnot
  rw [not_or] at hnot
  rcases mem_eightFourSubalg_iff.mp hx with rfl | rfl | ⟨_ | _, rfl⟩
  · rw [EightFourVal.bot_sup] at hxy; exact hnot.2 hxy
  · exact hnot.1 top_mem_eightFourDesignated
  · rcases mem_eightFourSubalg_iff.mp hy with rfl | rfl | ⟨_ | _, rfl⟩
    · rw [EightFourVal.sup_bot] at hxy; exact hnot.1 hxy
    · exact hnot.2 top_mem_eightFourDesignated
    · have hsup : (EightFourVal.mid i false ⊔ .mid i false) = .mid i false := by simp
      rw [hsup, mem_eightFourDesignated_iff] at hxy
      rcases hxy with h | ⟨_, h⟩ <;> cases h
    · exact hnot.2 (mid_true_mem_eightFourDesignated i)
  · exact hnot.1 (mid_true_mem_eightFourDesignated i)

private theorem satisfies_neg_iff {W : Type w} {Var : Type u} (M : FourEightModel W Var)
    (w : W) (α : ModalBallFormula Var) :
    FourEightModel.Satisfies M w α.neg ↔ ¬ FourEightModel.Satisfies M w α := by
  simp only [FourEightModel.satisfies_iff, FourEightModel.evalModalBall_neg_eq,
    compl_mem_eightFourDesignated_iff]

private theorem satisfies_imp_iff {W : Type w} {Var : Type u} (M : FourEightModel W Var)
    (w : W) (α β : ModalBallFormula Var) :
    FourEightModel.Satisfies M w (α.imp β) ↔
      (FourEightModel.Satisfies M w α → FourEightModel.Satisfies M w β) := by
  have hα : (M.evalModalBall w α)ᶜ ∈ eightFourSubalg (M.toMLFrame.latIdx w) := by
    refine compl_mem_eightFourSubalg ?_
    rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w α
  have hβ : M.evalModalBall w β ∈ eightFourSubalg (M.toMLFrame.latIdx w) := by
    rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w β
  simp only [FourEightModel.satisfies_iff, FourEightModel.evalModalBall_imp_eq,
    sup_mem_eightFourDesignated_iff_of_subalg hα hβ, compl_mem_eightFourDesignated_iff]
  refine ⟨fun h h1 ↦ h.resolve_left (fun hn ↦ hn h1), fun h ↦ ?_⟩
  classical
  exact if h1 : M.evalModalBall w α ∈ eightFourDesignated then Or.inr (h h1) else Or.inl h1

private theorem validFourEight_iff {W : Type w} {Var : Type u} {F : FourEightFrame W}
    {φ : ModalBallFormula Var} :
    F.ValidFourEight φ ↔
      ∀ (v : W → Var → EightFourVal) (hv : ∀ w p, v w p ∈ F.lat w) (w : W),
        FourEightModel.Satisfies (MLModel.mk F v hv) w φ := by
  simp only [MLFrame.validFourEight_def, MLFrame.validBall_def, MLModel.validBall_iff,
    FourEightModel.satisfies_iff]

private theorem evalModalBall_box_le {L : Type v} [CompleteLattice L] [Compl L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (M : MLModel LAT W Var) {w u : W} (hwu : (w, u) ∈ M.rel) (α : ModalBallFormula Var) :
    M.evalModalBall w α.box ≤ downInterp (M.lat w) (M.evalModalBall u α) := by
  rw [MLModel.evalModalBall_box]
  exact sInf_le ⟨u, hwu, rfl⟩

private theorem evalModalBall_box_eq_bot_of_mem {L : Type v} [CompleteLattice L] [Compl L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (M : MLModel LAT W Var) {w u : W} (hwu : (w, u) ∈ M.rel) {α : ModalBallFormula Var}
    (hu : downInterp (M.lat w) (M.evalModalBall u α) = ⊥) :
    M.evalModalBall w α.box = ⊥ :=
  le_bot_iff.mp (hu ▸ evalModalBall_box_le M hwu α)

private theorem le_evalModalBall_box {L : Type v} [CompleteLattice L] [Compl L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (M : MLModel LAT W Var) {w : W} {α : ModalBallFormula Var} {x : L}
    (h : ∀ u, (w, u) ∈ M.rel → x ≤ downInterp (M.lat w) (M.evalModalBall u α)) :
    x ≤ M.evalModalBall w α.box := by
  rw [MLModel.evalModalBall_box]
  refine le_sInf ?_
  rintro _ ⟨u, hwu, rfl⟩
  exact h u hwu

private theorem evalModalBall_box_eq_top {L : Type v} [CompleteLattice L] [Compl L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} {Var : Type u}
    (M : MLModel LAT W Var) {w : W} {α : ModalBallFormula Var}
    (h : ∀ u, (w, u) ∈ M.rel → downInterp (M.lat w) (M.evalModalBall u α) = ⊤) :
    M.evalModalBall w α.box = ⊤ :=
  top_le_iff.mp (le_evalModalBall_box M fun u hwu ↦ (h u hwu).ge)

private theorem mid_true_le_of_mem_subalg_designated {i : Fin 3} {x : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hxD : x ∈ eightFourDesignated) :
    EightFourVal.mid i true ≤ x := by
  rcases mem_eightFourSubalg_iff.mp hx with rfl | rfl | ⟨_ | _, rfl⟩
  · exact absurd hxD bot_notMem_eightFourDesignated
  · exact EightFourVal.le_top_eq _
  · rw [mem_eightFourDesignated_iff] at hxD
    rcases hxD with h | ⟨_, h⟩ <;> cases h
  · exact le_rfl

/-- `ballSubst p₀` commutes with derived material implication `ModalFormula.imp`. -/
@[simp]
theorem ballSubst_imp {Var : Type u} (p₀ : Var) (φ ψ : ModalFormula Var) :
    ballSubst p₀ (φ.imp ψ) = (ballSubst p₀ φ).imp (ballSubst p₀ ψ) := by
  rw [ModalFormula.imp_def, ModalBallFormula.imp_def, ballSubst_or, ballSubst_neg]

/-! ### Boolean `{⊥, ⊤}` Kripke valuation bridge and one-way preservation -/

section OneDirectionPreservation

variable {W : Type w} {Var : Type u}

/-- Two-valued `{⊥, ⊤}` atomic valuation on `EightFourVal` induced by a classical Kripke valuation
`V : Var → Set W`. -/
noncomputable def kripkeVal (V : Var → Set W) (w : W) (p : Var) : EightFourVal := by
  classical exact if w ∈ V p then ⊤ else ⊥

/-- Every value of `kripkeVal V` lies in the world sublattice `F.lat w`. -/
theorem kripkeVal_mem (F : FourEightFrame W) (V : Var → Set W) (w : W) (p : Var) :
    kripkeVal V w p ∈ F.lat w := by
  classical
  simp only [kripkeVal]
  split_ifs
  · exact (F.lat w).top_mem
  · exact (F.lat w).bot_mem

/-- Two-valued `(8-4)`-model induced on a `FourEightFrame` by a classical Kripke valuation
`V : Var → Set W`. -/
noncomputable def kripkeToFourEightModel (F : FourEightFrame W) (V : Var → Set W) :
    FourEightModel W Var :=
  MLModel.mk F (kripkeVal V) (kripkeVal_mem F V)

/-- Evaluation of any $\circ$-free modal formula in `kripkeToFourEightModel F V` yields $\top$ at
worlds satisfying the formula classically and $\bot$ otherwise. -/
theorem evalModal_kripkeToFourEightModel (F : FourEightFrame W) (V : Var → Set W)
    (φ : ModalFormula Var) (w : W) :
    (φ.Satisfies F.rel V w → (kripkeToFourEightModel F V).evalModal w φ = ⊤) ∧
      (¬ φ.Satisfies F.rel V w → (kripkeToFourEightModel F V).evalModal w φ = ⊥) := by
  let M := kripkeToFourEightModel F V
  change (φ.Satisfies M.rel V w → M.evalModal w φ = ⊤) ∧
    (¬ φ.Satisfies M.rel V w → M.evalModal w φ = ⊥)
  induction φ generalizing w with
  | var p =>
    rw [ModalFormula.satisfies_var, MLModel.evalModal_var]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · classical simp [M, kripkeToFourEightModel, kripkeVal, h]
  | top => simp
  | bot => simp
  | neg α ih =>
    simp only [ModalFormula.satisfies_neg, MLModel.evalModal_neg]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [(ih w).2 h, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def,
        downInterp_top]
    · have hα : α.Satisfies M.rel V w := by classical exact Classical.not_not.mp h
      rw [(ih w).1 hα, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def,
        downInterp_bot]
  | and α β ihα ihβ =>
    simp only [ModalFormula.satisfies_and, MLModel.evalModal_and]
    refine ⟨fun ⟨hα, hβ⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [(ihα w).1 hα, (ihβ w).1 hβ, top_inf_eq, downInterp_top]
    · classical
      by_cases hα : α.Satisfies M.rel V w
      · rw [(ihβ w).2 (fun hβ ↦ h ⟨hα, hβ⟩), inf_bot_eq, downInterp_bot]
      · rw [(ihα w).2 hα, bot_inf_eq, downInterp_bot]
  | or α β ihα ihβ =>
    simp only [ModalFormula.satisfies_or, MLModel.evalModal_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hα | hβ
      · rw [(ihα w).1 hα, top_sup_eq, downInterp_top]
      · rw [(ihβ w).1 hβ, sup_top_eq, downInterp_top]
    · rw [not_or] at h
      rw [(ihα w).2 h.1, (ihβ w).2 h.2, bot_sup_eq, downInterp_bot]
  | box α ih =>
    simp only [ModalFormula.satisfies_box, MLModel.evalModal_box]
    refine ⟨fun h ↦ top_le_iff.mp (le_sInf ?_), fun h ↦ le_bot_iff.mp ?_⟩
    · rintro _ ⟨u, hwu, rfl⟩
      dsimp only
      rw [(ih u).1 (h u hwu), downInterp_top]
    · push Not at h
      rcases h with ⟨u, hwu, hu⟩
      refine sInf_le ⟨u, hwu, ?_⟩
      dsimp only
      rw [(ih u).2 hu, downInterp_bot]
  | dia α ih =>
    simp only [ModalFormula.satisfies_dia, MLModel.evalModal_dia, MLModel.evalModal_box,
      MLModel.evalModal_neg]
    refine ⟨fun ⟨u, hwu, hu⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hbot :
          sInf ((fun v ↦ downInterp (M.lat w) (downInterp (M.lat v) (M.evalModal v α)ᶜ)) ''
            {v : W | (w, v) ∈ M.rel}) = ⊥ := by
        refine le_bot_iff.mp (sInf_le ⟨u, hwu, ?_⟩)
        dsimp only
        rw [(ih u).1 hu, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def,
          downInterp_bot, downInterp_bot]
      rw [hbot, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def,
        downInterp_top]
    · push Not at h
      have htop :
          sInf ((fun v ↦ downInterp (M.lat w) (downInterp (M.lat v) (M.evalModal v α)ᶜ)) ''
            {v : W | (w, v) ∈ M.rel}) = ⊤ := by
        refine top_le_iff.mp (le_sInf ?_)
        rintro _ ⟨u, hwu, rfl⟩
        dsimp only
        rw [(ih u).2 (h u hwu), EightFourVal.bot_def, EightFourVal.compl_bot,
          ← EightFourVal.top_def, downInterp_top, downInterp_top]
      rw [htop, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def,
        downInterp_bot]

/-- World satisfaction in `kripkeToFourEightModel F V` agrees with classical Kripke satisfaction
on `F.rel`. -/
theorem satisfies_kripkeToFourEightModel_iff (F : FourEightFrame W) (V : Var → Set W)
    (w : W) (φ : ModalFormula Var) :
    MLModel.Satisfies eightFourDesignated (kripkeToFourEightModel F V) w φ ↔
      φ.Satisfies F.rel V w := by
  rw [MLModel.satisfies_iff]
  refine ⟨fun hD ↦ ?_, fun hS ↦ ?_⟩
  · by_contra hnot
    rw [(evalModal_kripkeToFourEightModel F V φ w).2 hnot] at hD
    exact bot_notMem_eightFourDesignated hD
  · rw [(evalModal_kripkeToFourEightModel F V φ w).1 hS]
    exact top_mem_eightFourDesignated

/-- Frame validity of a $\circ$-free formula in $(8\text{-}4)$ semantics implies classical Kripke
validity on the underlying accessibility relation. -/
theorem validOnFrame_of_valid_eightFour {F : FourEightFrame W} {φ : ModalFormula Var}
    (hF : F.Valid eightFourDesignated φ) :
    φ.ValidOnFrame F.rel := by
  simp only [MLFrame.valid_def, MLModel.valid_def] at hF
  intro V w
  rw [← satisfies_kripkeToFourEightModel_iff F V w φ]
  exact hF (kripkeVal V) (kripkeVal_mem F V) w

/-- Frame validity of `toModalBallFormula p₀ φ` in $(8\text{-}4)$ semantics is equivalent to
`F.Valid eightFourDesignated φ`. -/
theorem validFourEight_toModalBallFormula_iff_valid (p₀ : Var) (F : FourEightFrame W)
    (φ : ModalFormula Var) :
    F.ValidFourEight (toModalBallFormula p₀ φ) ↔ F.Valid eightFourDesignated φ := by
  simp only [MLFrame.validFourEight_def, MLFrame.validBall_def, MLFrame.valid_def,
    MLModel.validBall_iff, MLModel.valid_iff]
  refine ⟨fun h v hv w ↦ ?_, fun h v hv w ↦ ?_⟩
  · rw [← FourEightModel.evalModalBall_toModalBallFormula (MLModel.mk F v hv) w p₀ φ]
    exact h v hv w
  · rw [FourEightModel.evalModalBall_toModalBallFormula (MLModel.mk F v hv) w p₀ φ]
    exact h v hv w

/-- Frame validity of `toModalBallFormula p₀ φ` on a `FourEightFrame` implies classical Kripke
validity of `φ` on `F.rel`. -/
theorem validOnFrame_of_validFourEight_toModalBallFormula {p₀ : Var} {F : FourEightFrame W}
    {φ : ModalFormula Var} (hF : F.ValidFourEight (toModalBallFormula p₀ φ)) :
    φ.ValidOnFrame F.rel := by
  exact validOnFrame_of_valid_eightFour
    ((validFourEight_toModalBallFormula_iff_valid p₀ F φ).mp hF)

/-- One-way preservation of Kripke-definable relational properties: if $\varphi$ characterizes a
relational frame property $P$ in classical modal logic, then $(8\text{-}4)$ validity of $\varphi$
on $F$ implies $P(F.\mathrm{rel})$. -/
theorem valid_imp_prop_of_validOnFrame_iff {P : SetRel W W → Prop} {φ : ModalFormula Var}
    (hP : ∀ R : SetRel W W, φ.ValidOnFrame R ↔ P R) (F : FourEightFrame W)
    (hF : F.Valid eightFourDesignated φ) :
    P F.rel := by
  exact (hP F.rel).mp (validOnFrame_of_valid_eightFour hF)

/-- One-way preservation of Kripke-definable relational properties along
`toModalBallFormula p₀`. -/
theorem validFourEight_imp_prop_of_validOnFrame_iff {P : SetRel W W → Prop} (p₀ : Var)
    {φ : ModalFormula Var} (hP : ∀ R : SetRel W W, φ.ValidOnFrame R ↔ P R)
    (F : FourEightFrame W) (hF : F.ValidFourEight (toModalBallFormula p₀ φ)) :
    P F.rel := by
  exact (hP F.rel).mp (validOnFrame_of_validFourEight_toModalBallFormula hF)

end OneDirectionPreservation

/-! ### Two-way $\circ$-substitution bridge (`ballSubst`) -/

section TwoDirectionPreservation

variable {W : Type w} {Var : Type u}

private def ballKripkeVal (M : FourEightModel W Var) (p : Var) : Set W :=
  {w : W | latticeBallOp (M.val w p) = ⊤}

private theorem evalModalBall_ballSubst_eq (M : FourEightModel W Var) (p₀ : Var)
    (φ : ModalFormula Var) (w : W) :
    (φ.Satisfies M.rel (ballKripkeVal M) w → M.evalModalBall w (ballSubst p₀ φ) = ⊤) ∧
      (¬ φ.Satisfies M.rel (ballKripkeVal M) w → M.evalModalBall w (ballSubst p₀ φ) = ⊥) := by
  induction φ generalizing w with
  | var p =>
    simp only [ModalFormula.satisfies_var, ballKripkeVal, Set.mem_ofPred_eq, ballSubst_var,
      MLModel.evalModalBall_ball, MLModel.evalModalBall_var]
    refine ⟨fun h ↦ h, fun h ↦ ?_⟩
    rcases latticeBallOp_eq_top_or_bot (M.val w p) with htop | hbot
    · exact absurd htop h
    · exact hbot
  | top => simp
  | bot => simp
  | neg α ih =>
    simp only [ModalFormula.satisfies_neg, ballSubst_neg, FourEightModel.evalModalBall_neg_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [(ih w).2 h, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def]
    · have hα : α.Satisfies M.rel (ballKripkeVal M) w := by classical exact Classical.not_not.mp h
      rw [(ih w).1 hα, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def]
  | and α β ihα ihβ =>
    simp only [ModalFormula.satisfies_and, ballSubst_and, FourEightModel.evalModalBall_and_eq]
    refine ⟨fun ⟨hα, hβ⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [(ihα w).1 hα, (ihβ w).1 hβ, top_inf_eq]
    · classical
      by_cases hα : α.Satisfies M.rel (ballKripkeVal M) w
      · rw [(ihβ w).2 (fun hβ ↦ h ⟨hα, hβ⟩), inf_bot_eq]
      · rw [(ihα w).2 hα, bot_inf_eq]
  | or α β ihα ihβ =>
    simp only [ModalFormula.satisfies_or, ballSubst_or, FourEightModel.evalModalBall_or_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with hα | hβ
      · rw [(ihα w).1 hα, top_sup_eq]
      · rw [(ihβ w).1 hβ, sup_top_eq]
    · rw [not_or] at h
      rw [(ihα w).2 h.1, (ihβ w).2 h.2, bot_sup_eq]
  | box α ih =>
    simp only [ModalFormula.satisfies_box, ballSubst_box]
    refine ⟨fun h ↦ evalModalBall_box_eq_top M fun u hwu ↦ ?_, fun h ↦ ?_⟩
    · rw [(ih u).1 (h u hwu), downInterp_top]
    · push Not at h
      rcases h with ⟨u, hwu, hu⟩
      refine evalModalBall_box_eq_bot_of_mem M hwu ?_
      rw [(ih u).2 hu, downInterp_bot]
  | dia α ih =>
    simp only [ModalFormula.satisfies_dia, ballSubst_dia, FourEightModel.evalModalBall_dia_eq]
    refine ⟨fun ⟨u, hwu, hu⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hbot : M.evalModalBall w (ballSubst p₀ α).neg.box = ⊥ := by
        refine evalModalBall_box_eq_bot_of_mem M hwu ?_
        rw [FourEightModel.evalModalBall_neg_eq, (ih u).1 hu, EightFourVal.top_def,
          EightFourVal.compl_top, ← EightFourVal.bot_def, downInterp_bot]
      rw [hbot, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def]
    · push Not at h
      have htop : M.evalModalBall w (ballSubst p₀ α).neg.box = ⊤ := by
        refine evalModalBall_box_eq_top M fun u hwu ↦ ?_
        rw [FourEightModel.evalModalBall_neg_eq, (ih u).2 (h u hwu), EightFourVal.bot_def,
          EightFourVal.compl_bot, ← EightFourVal.top_def, downInterp_top]
      rw [htop, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def]

/-- Replacing every propositional variable $x$ of a $\circ$-free modal formula $\varphi$ by
$\circ x$ (`ballSubst p₀ φ`) yields a formula whose $(8\text{-}4)$ frame validity is equivalent to
classical Kripke frame validity of $\varphi$. -/
theorem validFourEight_ballSubst_iff_validOnFrame (p₀ : Var) (F : FourEightFrame W)
    (φ : ModalFormula Var) :
    F.ValidFourEight (ballSubst p₀ φ) ↔ φ.ValidOnFrame F.rel := by
  simp only [MLFrame.validFourEight_def, MLFrame.validBall_def, MLModel.validBall_iff,
    ModalFormula.validOnFrame_iff]
  refine ⟨fun h V w ↦ ?_, fun h v hv w ↦ ?_⟩
  · classical
    let v : W → Var → EightFourVal :=
      fun u p ↦ if u ∈ V p then .top else .mid (F.latIdx u) true
    have hv : ∀ u p, v u p ∈ F.lat u := fun u p ↦ by
      simp only [v, ← F.eightFourSubalg_latIdx u, mem_eightFourSubalg_iff]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨true, rfl⟩)
    let M : FourEightModel W Var := MLModel.mk F v hv
    have hV : ballKripkeVal M = V := by
      funext p
      ext u
      simp only [ballKripkeVal, M, v, Set.mem_ofPred_eq]
      split_ifs with hu
      · simp [hu]
      · simp only [latticeBallOp_eightFour_mid, EightFourVal.top_def, hu, iff_false]
        intro hc; cases hc
    have hD : M.evalModalBall w (ballSubst p₀ φ) ∈ eightFourDesignated := h v hv w
    by_contra hnot
    have hnot' : ¬ φ.Satisfies M.rel (ballKripkeVal M) w := by rwa [hV]
    rw [(evalModalBall_ballSubst_eq M p₀ φ w).2 hnot'] at hD
    exact bot_notMem_eightFourDesignated hD
  · let M : FourEightModel W Var := MLModel.mk F v hv
    rw [(evalModalBall_ballSubst_eq M p₀ φ w).1 (h (ballKripkeVal M) w)]
    exact top_mem_eightFourDesignated

/-- Two-way preservation of Kripke-definable relational properties: if $\varphi$ characterizes a
relational frame property $P$ in classical modal logic, then `ballSubst p₀ φ` characterizes $P$ on
every `FourEightFrame`. -/
theorem validFourEight_ballSubst_iff_prop {P : SetRel W W → Prop} (p₀ : Var)
    {φ : ModalFormula Var} (hP : ∀ R : SetRel W W, φ.ValidOnFrame R ↔ P R)
    (F : FourEightFrame W) :
    F.ValidFourEight (ballSubst p₀ φ) ↔ P F.rel := by
  exact (validFourEight_ballSubst_iff_validOnFrame p₀ F φ).trans (hP F.rel)

end TwoDirectionPreservation

/-! ### Reflexive, transitive, and Euclidean frame characterizations -/

section TraditionalProperties

variable {W : Type w} {Var : Type u}

/-- Soundness of $\Box \varphi \to \varphi$ on every reflexive `FourEightFrame`. -/
theorem validFourEight_axiomT_of_isRefl (F : FourEightFrame W) [F.rel.IsRefl]
    (φ : ModalBallFormula Var) :
    F.ValidFourEight (φ.box.imp φ) := by
  rw [validFourEight_iff]
  intro v hv w
  let M : FourEightModel W Var := MLModel.mk F v hv
  rw [satisfies_imp_iff, FourEightModel.satisfies_iff, FourEightModel.satisfies_iff]
  intro hbox
  have hle : M.evalModalBall w φ.box ≤ M.evalModalBall w φ :=
    (evalModalBall_box_le M (F.rel.refl w) φ).trans
      (by rw [downInterp_eq_self (M.evalModalBall_mem w φ)])
  exact eightFourDesignated_upward hbox hle

/-- A `FourEightFrame` is reflexive if and only if $\Box \varphi \to \varphi$ is valid on $F$ for
every $\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$. -/
theorem isRefl_iff_forall_validFourEight_axiomT [Nonempty Var] (F : FourEightFrame W) :
    F.rel.IsRefl ↔ ∀ φ : ModalBallFormula Var, F.ValidFourEight (φ.box.imp φ) := by
  obtain ⟨p₀⟩ := ‹Nonempty Var›
  refine ⟨fun hR φ ↦ @validFourEight_axiomT_of_isRefl W Var F hR φ, fun h ↦ ?_⟩
  refine validFourEight_imp_prop_of_validOnFrame_iff p₀
    (fun R ↦ (SetRel.isRefl_iff_validOnFrame_axiomT_var (R := R) p₀).symm) F ?_
  simpa using h (.var p₀)

/-- Explicit three-world transitive `FourEightFrame` refuting $\Box p_0 \to \Box \Box p_0$ when an
intermediate world has a distinct Boolean subalgebra ($B_0 \to B_1 \to B_0$). -/
theorem exists_isTrans_not_validFourEight_axiomFour (p₀ : Var) :
    ∃ F : FourEightFrame (Fin 3),
      F.rel.IsTrans ∧
        ¬ F.ValidFourEight
          ((ModalBallFormula.var p₀).box.imp (ModalBallFormula.var p₀).box.box) := by
  let latFun : Fin 3 → CompleteSublattice EightFourVal
    | 0 => eightFourSubalg 0
    | 1 => eightFourSubalg 1
    | 2 => eightFourSubalg 0
  let F : FourEightFrame (Fin 3) :=
    { nonempty_worlds := ⟨0⟩
      rel := {(0, 1), (1, 2), (0, 2)}
      lat := latFun
      lat_mem := fun w ↦ by fin_cases w <;> exact mem_eightFourLAT_iff.mpr ⟨_, rfl⟩ }
  refine ⟨F, ⟨?_⟩, fun hValid ↦ ?_⟩
  · intro x y z hxy hyz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [F]
  · rw [validFourEight_iff] at hValid
    let v : Fin 3 → Var → EightFourVal
      | 0, _ => .top
      | 1, _ => .top
      | 2, _ => .mid 0 true
    have hv : ∀ w p, v w p ∈ F.lat w := fun w p ↦ by
      fin_cases w <;> simp [F, latFun, v]
    let M : FourEightModel (Fin 3) Var := MLModel.mk F v hv
    have h0 := (satisfies_imp_iff M 0 _ _).mp (hValid v hv 0)
    have hbox0 : FourEightModel.Satisfies M 0 (ModalBallFormula.var p₀).box := by
      rw [FourEightModel.satisfies_iff]
      refine eightFourDesignated_upward (mid_true_mem_eightFourDesignated 0)
        (le_evalModalBall_box M fun u hu ↦ ?_)
      fin_cases u <;> simp [M, F, latFun, v] at hu ⊢
    have hbox1 : M.evalModalBall 1 (ModalBallFormula.var p₀).box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M (u := 2) (by simp [M, F]) (by simp [M, F, latFun, v])
    have hboxbox0 : M.evalModalBall 0 (ModalBallFormula.var p₀).box.box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M (u := 1) (by simp [M, F]) (by rw [hbox1, downInterp_bot])
    have hD := FourEightModel.satisfies_iff.mp (h0 hbox0)
    rw [hboxbox0] at hD
    exact bot_notMem_eightFourDesignated hD

/-- Explicit three-world transitive frame over `LiteralB8` (`Fin 3 → Bool`) refuting
$\Box p_0 \to \Box \Box p_0$ under `literalB8Ultrafilter`. -/
theorem exists_literalB8_isTrans_not_valid_axiomFour (p₀ : Var) :
    ∃ F : MLFrame literalB8LAT (Fin 3),
      F.rel.IsTrans ∧
        ¬ F.Valid (literalB8Ultrafilter : Set LiteralB8)
          ((ModalFormula.var p₀).box.imp (ModalFormula.var p₀).box.box) := by
  let latFun : Fin 3 → CompleteSublattice LiteralB8
    | 0 => literalB8Subalg 0
    | 1 => literalB8Subalg 1
    | 2 => literalB8Subalg 0
  let F : MLFrame literalB8LAT (Fin 3) :=
    { nonempty_worlds := ⟨0⟩
      rel := {(0, 1), (1, 2), (0, 2)}
      lat := latFun
      lat_mem := fun w ↦ by fin_cases w <;> exact mem_literalB8LAT_iff.mpr ⟨_, rfl⟩ }
  refine ⟨F, ⟨?_⟩, fun hValid ↦ ?_⟩
  · intro x y z hxy hyz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [F]
  · simp only [MLFrame.valid_def, MLModel.valid_def] at hValid
    let v : Fin 3 → Var → LiteralB8
      | 0, _ => ⊤
      | 1, _ => ⊤
      | 2, _ => literalB8Atom 0
    have hv : ∀ w p, v w p ∈ F.lat w := fun w p ↦ by
      fin_cases w <;> simp [F, latFun, v]
    let M : MLModel literalB8LAT (Fin 3) Var := MLModel.mk F v hv
    have hdown1 : downInterp (literalB8Subalg 1) (literalB8Atom 0) = ⊥ := by
      rw [downInterp_eq_sSup]
      refine le_bot_iff.mp (sSup_le fun y ⟨hy, hle⟩ ↦ ?_)
      rcases mem_literalB8Subalg_iff.mp hy with rfl | rfl | rfl | rfl
      · exact le_rfl
      · have h1 := hle 1; rw [Pi.top_apply, literalB8Atom_apply] at h1
        exact absurd h1 (by decide)
      · have h1 := hle 1; rw [literalB8Atom_apply, literalB8Atom_apply] at h1
        exact absurd h1 (by decide)
      · have h2 := hle 2; rw [Pi.compl_apply, literalB8Atom_apply, literalB8Atom_apply] at h2
        exact absurd h2 (by decide)
    have hbox1 : M.evalModal 1 (ModalFormula.var p₀).box = ⊥ := by
      rw [MLModel.evalModal_box]
      refine le_bot_iff.mp (sInf_le ⟨2, by simp [M, F], ?_⟩)
      dsimp only
      simpa [M, F, latFun, v] using hdown1
    have hboxbox0 : M.evalModal 0 (ModalFormula.var p₀).box.box = ⊥ := by
      rw [MLModel.evalModal_box]
      refine le_bot_iff.mp (sInf_le ⟨1, by simp [M, F], ?_⟩)
      dsimp only
      rw [hbox1, downInterp_bot]
    have hmem0 : literalB8Atom 0 ∈ literalB8Subalg 0 :=
      mem_literalB8Subalg_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hbox0 : M.evalModal 0 (ModalFormula.var p₀).box = literalB8Atom 0 := by
      rw [MLModel.evalModal_box]
      apply le_antisymm
      · refine sInf_le ⟨2, by simp [M, F], ?_⟩
        dsimp only
        simp [M, F, latFun, v]
      · refine le_sInf ?_
        rintro _ ⟨u, hu, rfl⟩
        dsimp only
        fin_cases u <;> simp [M, F, latFun, v] at hu ⊢
    have hmem_compl : (literalB8Atom 0)ᶜ ∈ literalB8Subalg 0 :=
      mem_literalB8Subalg_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
    have heval0 :
        M.evalModal 0 ((ModalFormula.var p₀).box.imp (ModalFormula.var p₀).box.box) =
          (literalB8Atom 0)ᶜ := by
      rw [ModalFormula.imp_def, MLModel.evalModal_or, MLModel.evalModal_neg, hbox0, hboxbox0]
      change downInterp (literalB8Subalg 0)
        (downInterp (literalB8Subalg 0) (literalB8Atom 0)ᶜ ⊔ ⊥) = (literalB8Atom 0)ᶜ
      rw [downInterp_eq_self hmem_compl, sup_bot_eq, downInterp_eq_self hmem_compl]
    have h0 : M.evalModal 0 ((ModalFormula.var p₀).box.imp (ModalFormula.var p₀).box.box) ∈
        literalB8Ultrafilter :=
      MLModel.satisfies_iff.mp (hValid v hv 0)
    rw [heval0, mem_literalB8Ultrafilter_iff] at h0
    simp [literalB8Atom_apply] at h0

/-- Soundness of $\Box \circ \varphi \to \Box \Box \circ \varphi$ on every transitive
`FourEightFrame`. -/
theorem validFourEight_ball_axiomFour_of_isTrans (F : FourEightFrame W) [F.rel.IsTrans]
    (φ : ModalBallFormula Var) :
    F.ValidFourEight (φ.ball.box.imp φ.ball.box.box) := by
  rw [validFourEight_iff]
  intro v hv w
  let M : FourEightModel W Var := MLModel.mk F v hv
  rw [satisfies_imp_iff, FourEightModel.satisfies_iff, FourEightModel.satisfies_iff]
  intro hbox
  have hall_top : ∀ u : W, (w, u) ∈ F.rel → M.evalModalBall u φ.ball = ⊤ := by
    intro u hwu
    rcases latticeBallOp_eq_top_or_bot (M.evalModalBall u φ) with htop | hbot
    · simpa using htop
    · exfalso
      have hbot_box : M.evalModalBall w φ.ball.box = ⊥ :=
        evalModalBall_box_eq_bot_of_mem M hwu
          (by rw [MLModel.evalModalBall_ball, hbot, downInterp_bot])
      rw [hbot_box] at hbox
      exact bot_notMem_eightFourDesignated hbox
  have hboxbox : M.evalModalBall w φ.ball.box.box = ⊤ := by
    refine evalModalBall_box_eq_top M fun w' hww' ↦ ?_
    have hw'_top : M.evalModalBall w' φ.ball.box = ⊤ :=
      evalModalBall_box_eq_top M fun u hw'u ↦ by
        rw [hall_top u (F.rel.trans hww' hw'u), downInterp_top]
    rw [hw'_top, downInterp_top]
  rw [hboxbox]
  exact top_mem_eightFourDesignated

/-- First sharp transitivity characterization: a `FourEightFrame` is transitive if and only if
$\Box \circ \varphi \to \Box \Box \circ \varphi$ is valid on $F$ for every
$\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$. -/
theorem isTrans_iff_forall_validFourEight_ball_axiomFour [Nonempty Var] (F : FourEightFrame W) :
    F.rel.IsTrans ↔
      ∀ φ : ModalBallFormula Var, F.ValidFourEight (φ.ball.box.imp φ.ball.box.box) := by
  obtain ⟨p₀⟩ := ‹Nonempty Var›
  refine ⟨fun hR φ ↦ @validFourEight_ball_axiomFour_of_isTrans W Var F hR φ, fun h ↦ ?_⟩
  rw [SetRel.isTrans_iff_validOnFrame_axiomFour_var p₀,
    ← validFourEight_ballSubst_iff_validOnFrame p₀ F]
  simpa using h (.var p₀)

/-- Soundness of $\Box \varphi \to \Box \Box \varphi$ on any transitive `FourEightFrame`
satisfying the intermediate-lattice interpolation condition. -/
theorem validFourEight_axiomFour_of_isTrans_of_lat_eq (F : FourEightFrame W)
    (hTrans : F.rel.IsTrans)
    (hLat : ∀ w w' u : W, (w, w') ∈ F.rel → (w', u) ∈ F.rel → F.lat w = F.lat u →
      F.lat w' = F.lat w)
    (φ : ModalBallFormula Var) :
    F.ValidFourEight (φ.box.imp φ.box.box) := by
  rw [validFourEight_iff]
  intro v hv w
  let M : FourEightModel W Var := MLModel.mk F v hv
  rw [satisfies_imp_iff, FourEightModel.satisfies_iff, FourEightModel.satisfies_iff]
  intro hbox
  let i : Fin 3 := F.latIdx w
  have hlat_w : F.lat w = eightFourSubalg i := (F.eightFourSubalg_latIdx w).symm
  have hmem_box : M.evalModalBall w φ.box ∈ eightFourSubalg i := by
    rw [← hlat_w]; exact M.evalModalBall_mem w φ.box
  have hge : EightFourVal.mid i true ≤ M.evalModalBall w φ.box :=
    mid_true_le_of_mem_subalg_designated hmem_box hbox
  refine eightFourDesignated_upward (mid_true_mem_eightFourDesignated i)
    (le_evalModalBall_box M fun w' hww' ↦ ?_)
  by_cases hlat_eq : F.lat w' = F.lat w
  · have hge_w' : EightFourVal.mid i true ≤ M.evalModalBall w' φ.box :=
      le_evalModalBall_box M fun u hw'u ↦ by
        change EightFourVal.mid i true ≤ downInterp (F.lat w') (M.evalModalBall u φ)
        rw [hlat_eq]
        exact hge.trans (evalModalBall_box_le M (hTrans.trans w w' u hww' hw'u) φ)
    change EightFourVal.mid i true ≤ downInterp (F.lat w) (M.evalModalBall w' φ.box)
    rw [← hlat_eq, downInterp_eq_self (M.evalModalBall_mem w' φ.box)]
    exact hge_w'
  · have hw'_top : M.evalModalBall w' φ.box = ⊤ := by
      refine evalModalBall_box_eq_top M fun u hw'u ↦ ?_
      have hstep :
          EightFourVal.mid i true ≤ downInterp (eightFourSubalg i) (M.evalModalBall u φ) := by
        rw [← hlat_w]
        exact hge.trans (evalModalBall_box_le M (hTrans.trans w w' u hww' hw'u) φ)
      have hu_mem_i : M.evalModalBall u φ ∈ eightFourSubalg i := by
        by_contra hnotMem
        rw [downInterp_eightFourSubalg_of_notMem hnotMem] at hstep
        rcases (EightFourVal.le_iff _ _).mp hstep with h | h | h <;> cases h
      rw [downInterp_eq_self hu_mem_i] at hstep
      have hu_top : M.evalModalBall u φ = ⊤ := by
        rcases (EightFourVal.le_iff _ _).mp hstep with h | h | h
        · cases h
        · exact h
        · exfalso
          have hmem_u : EightFourVal.mid i true ∈ eightFourSubalg (F.latIdx u) := by
            rw [F.eightFourSubalg_latIdx u, h]; exact M.evalModalBall_mem u φ
          rcases mem_eightFourSubalg_iff.mp hmem_u with hc | hc | ⟨_, hc⟩
          · cases hc
          · cases hc
          · injection hc with hij _
            have hlat_wu : F.lat w = F.lat u := by
              rw [hlat_w, ← F.eightFourSubalg_latIdx u, hij]
            exact hlat_eq (hLat w w' u hww' hw'u hlat_wu)
      rw [hu_top, downInterp_top]
    rw [hw'_top, downInterp_top]
    exact le_top

/-- Second sharp transitivity characterization: $\Box \varphi \to \Box \Box \varphi$ is valid on a
`FourEightFrame` for all $\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$ if and only if $R$
is transitive and whenever $(w, w'), (w', u) \in R$ with $I(w) = I(u)$, one also has
$I(w') = I(w)$. -/
theorem forall_validFourEight_axiomFour_iff [Nonempty Var] (F : FourEightFrame W) :
    (∀ φ : ModalBallFormula Var, F.ValidFourEight (φ.box.imp φ.box.box)) ↔
      F.rel.IsTrans ∧
        ∀ w w' u : W, (w, w') ∈ F.rel → (w', u) ∈ F.rel → F.lat w = F.lat u →
          F.lat w' = F.lat w := by
  obtain ⟨p₀⟩ := ‹Nonempty Var›
  refine ⟨fun h ↦ ?_, fun ⟨hTrans, hLat⟩ φ ↦
    validFourEight_axiomFour_of_isTrans_of_lat_eq F hTrans hLat φ⟩
  have hTrans : F.rel.IsTrans := by
    refine validFourEight_imp_prop_of_validOnFrame_iff p₀
      (fun R ↦ (SetRel.isTrans_iff_validOnFrame_axiomFour_var (R := R) p₀).symm) F ?_
    simpa using h (.var p₀)
  refine ⟨hTrans, fun w w' u hww' hw'u hlat_wu ↦ ?_⟩
  by_contra hne
  classical
  let i : Fin 3 := F.latIdx w
  have hlat_w : F.lat w = eightFourSubalg i := (F.eightFourSubalg_latIdx w).symm
  have hlat_u : F.lat u = eightFourSubalg i := hlat_wu.symm.trans hlat_w
  let j : Fin 3 := F.latIdx w'
  have hlat_w' : F.lat w' = eightFourSubalg j := (F.eightFourSubalg_latIdx w').symm
  have hij : i ≠ j := fun heq ↦ hne (by rw [hlat_w', hlat_w, heq])
  let v : W → Var → EightFourVal := fun x _ ↦ if x = u then .mid i true else .top
  have hv : ∀ x p, v x p ∈ F.lat x := fun x p ↦ by
    simp only [v]
    split_ifs with hxu
    · subst hxu; rw [hlat_u, mem_eightFourSubalg_iff]; exact Or.inr (Or.inr ⟨true, rfl⟩)
    · exact (F.lat x).top_mem
  let M : FourEightModel W Var := MLModel.mk F v hv
  have hbox_w : FourEightModel.Satisfies M w (ModalBallFormula.var p₀).box := by
    rw [FourEightModel.satisfies_iff]
    refine eightFourDesignated_upward (mid_true_mem_eightFourDesignated i)
      (le_evalModalBall_box M fun y _ ↦ ?_)
    rw [MLModel.evalModalBall_var]
    change EightFourVal.mid i true ≤ downInterp (F.lat w) (v y p₀)
    rw [hlat_w]; simp only [v]
    split_ifs
    · simp
    · rw [← EightFourVal.top_def, downInterp_top]; exact le_top
  have hbox_w' : M.evalModalBall w' (ModalBallFormula.var p₀).box = ⊥ :=
    evalModalBall_box_eq_bot_of_mem M hw'u (by
      rw [MLModel.evalModalBall_var]
      change downInterp (F.lat w') (v u p₀) = ⊥
      rw [hlat_w']; simp [v, hij])
  have hboxbox_w : M.evalModalBall w (ModalBallFormula.var p₀).box.box = ⊥ :=
    evalModalBall_box_eq_bot_of_mem M hww' (by rw [hbox_w', downInterp_bot])
  have hw_imp := (satisfies_imp_iff M w _ _).mp ((validFourEight_iff.mp (h (.var p₀))) v hv w)
  have hD := FourEightModel.satisfies_iff.mp (hw_imp hbox_w)
  rw [hboxbox_w] at hD
  exact bot_notMem_eightFourDesignated hD

/-- Explicit three-world Euclidean (universal) `FourEightFrame` refuting
$\Diamond p_0 \to \Box \Diamond p_0$. -/
theorem exists_isEuclidean_not_validFourEight_axiomFive (p₀ : Var) :
    ∃ F : FourEightFrame (Fin 3),
      F.rel.IsEuclidean ∧
        ¬ F.ValidFourEight
          ((ModalBallFormula.var p₀).dia.imp (ModalBallFormula.var p₀).dia.box) := by
  let latFun : Fin 3 → CompleteSublattice EightFourVal
    | 0 => eightFourSubalg 0
    | 1 => eightFourSubalg 0
    | 2 => eightFourSubalg 1
  let F : FourEightFrame (Fin 3) :=
    { nonempty_worlds := ⟨0⟩
      rel := Set.univ
      lat := latFun
      lat_mem := fun w ↦ by fin_cases w <;> exact mem_eightFourLAT_iff.mpr ⟨_, rfl⟩ }
  refine ⟨F, fun _ _ _ _ _ ↦ Set.mem_univ _, fun hValid ↦ ?_⟩
  rw [validFourEight_iff] at hValid
  let v : Fin 3 → Var → EightFourVal
    | 0, _ => .bot
    | 1, _ => .bot
    | 2, _ => .mid 1 true
  have hv : ∀ w p, v w p ∈ F.lat w := fun w p ↦ by
    fin_cases w <;> simp [F, latFun, v]
  let M : FourEightModel (Fin 3) Var := MLModel.mk F v hv
  have hdia0 : FourEightModel.Satisfies M 0 (ModalBallFormula.var p₀).dia := by
    rw [FourEightModel.satisfies_iff, FourEightModel.evalModalBall_dia_eq]
    have hbox_neg0 : M.evalModalBall 0 (ModalBallFormula.var p₀).neg.box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M (u := 2) (Set.mem_univ _) (by simp [M, F, latFun, v])
    rw [hbox_neg0, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def]
    exact top_mem_eightFourDesignated
  have hdia2 : M.evalModalBall 2 (ModalBallFormula.var p₀).dia = .mid 1 true := by
    rw [FourEightModel.evalModalBall_dia_eq]
    have hbox_neg2 : M.evalModalBall 2 (ModalBallFormula.var p₀).neg.box = .mid 1 false := by
      apply le_antisymm
      · refine (evalModalBall_box_le M (u := 2) (Set.mem_univ _) _).trans ?_
        simp [M, F, latFun, v]
      · refine le_evalModalBall_box M fun u _ ↦ ?_
        fin_cases u <;> simp [M, F, latFun, v]
    rw [hbox_neg2, EightFourVal.compl_mid, Bool.not_false]
  have hbox_dia0 : M.evalModalBall 0 (ModalBallFormula.var p₀).dia.box = ⊥ :=
    evalModalBall_box_eq_bot_of_mem M (u := 2) (Set.mem_univ _) (by
      rw [hdia2]; simp [M, F, latFun])
  have h0 := (satisfies_imp_iff M 0 _ _).mp (hValid v hv 0)
  have hD := FourEightModel.satisfies_iff.mp (h0 hdia0)
  rw [hbox_dia0] at hD
  exact bot_notMem_eightFourDesignated hD

/-- Soundness of $\Diamond \circ \varphi \to \Box \Diamond \circ \varphi$ on every Euclidean
`FourEightFrame`. -/
theorem validFourEight_ball_axiomFive_of_isEuclidean {F : FourEightFrame W}
    (hEuc : F.rel.IsEuclidean) (φ : ModalBallFormula Var) :
    F.ValidFourEight (φ.ball.dia.imp φ.ball.dia.box) := by
  rw [validFourEight_iff]
  intro v hv w
  let M : FourEightModel W Var := MLModel.mk F v hv
  rw [satisfies_imp_iff, FourEightModel.satisfies_iff, FourEightModel.satisfies_iff]
  intro hdia
  have hex_top : ∃ u : W, (w, u) ∈ F.rel ∧ M.evalModalBall u φ.ball = ⊤ := by
    by_contra hall
    push Not at hall
    simp only [MLModel.evalModalBall_ball] at hall
    have hbox_top : M.evalModalBall w φ.ball.neg.box = ⊤ := by
      refine evalModalBall_box_eq_top M fun u hwu ↦ ?_
      rcases latticeBallOp_eq_top_or_bot (M.evalModalBall u φ) with htop | hbot
      · exact absurd htop (hall u hwu)
      · rw [FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball, hbot,
          EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def, downInterp_top]
    rw [FourEightModel.evalModalBall_dia_eq, hbox_top, EightFourVal.top_def,
      EightFourVal.compl_top, ← EightFourVal.bot_def] at hdia
    exact bot_notMem_eightFourDesignated hdia
  rcases hex_top with ⟨u, hwu, hu_top⟩
  have hbox_dia : M.evalModalBall w φ.ball.dia.box = ⊤ := by
    refine evalModalBall_box_eq_top M fun u' hwu' ↦ ?_
    have hbot : M.evalModalBall u' φ.ball.neg.box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M (hEuc hwu' hwu) (by
        rw [FourEightModel.evalModalBall_neg_eq, hu_top, EightFourVal.top_def,
          EightFourVal.compl_top, ← EightFourVal.bot_def, downInterp_bot])
    rw [FourEightModel.evalModalBall_dia_eq, hbot, EightFourVal.bot_def, EightFourVal.compl_bot,
      ← EightFourVal.top_def, downInterp_top]
  rw [hbox_dia]
  exact top_mem_eightFourDesignated

/-- A `FourEightFrame` is Euclidean if and only if axiom $5^\circ$
($\Diamond \circ \varphi \to \Box \Diamond \circ \varphi$) is valid on $F$ for every
$\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$. -/
theorem isEuclidean_iff_forall_validFourEight_ball_axiomFive [Nonempty Var]
    (F : FourEightFrame W) :
    F.rel.IsEuclidean ↔
      ∀ φ : ModalBallFormula Var, F.ValidFourEight (φ.ball.dia.imp φ.ball.dia.box) := by
  obtain ⟨p₀⟩ := ‹Nonempty Var›
  refine ⟨fun hEuc φ ↦ validFourEight_ball_axiomFive_of_isEuclidean hEuc φ, fun h ↦ ?_⟩
  rw [SetRel.isEuclidean_iff_validOnFrame_axiomFive_var p₀,
    ← validFourEight_ballSubst_iff_validOnFrame p₀ F]
  simpa using h (.var p₀)

end TraditionalProperties

/-! ### Out-of-the-bubble frames, six-world examples, and frame correspondence -/

section OutOfBubble

/-- A many-logics modal frame is *out of the bubble* if every world with at least one accessible
successor also accesses a world assigned a distinct sublattice. -/
def MLFrame.IsOutOfBubble {L : Type v} [CompleteLattice L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} (F : MLFrame LAT W) : Prop :=
  ∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w'

/-- Definitional expansion of `MLFrame.IsOutOfBubble`. -/
lemma MLFrame.isOutOfBubble_def {L : Type v} [CompleteLattice L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} (F : MLFrame LAT W) :
    F.IsOutOfBubble =
      ∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w' := by
  rfl

/-- Unfolding characterization of `MLFrame.IsOutOfBubble`. -/
@[simp, grind =]
theorem MLFrame.isOutOfBubble_iff {L : Type v} [CompleteLattice L]
    {LAT : Set (CompleteSublattice L)} {W : Type w} {F : MLFrame LAT W} :
    F.IsOutOfBubble ↔
      ∀ w : W, (∃ u : W, (w, u) ∈ F.rel) → ∃ w' : W, (w, w') ∈ F.rel ∧ F.lat w ≠ F.lat w' := by
  rfl

private theorem eightFourSubalg_zero_ne_one : eightFourSubalg 0 ≠ eightFourSubalg 1 :=
  fun h ↦ absurd (eightFourSubalg_injective h) (by decide)

/-- First six-world example `FourEightFrame` (`a = 0, b = 1, c = 2, d = 3, e = 4, f = 5`), with
subalgebra $B_1$ at $\{c, f\}$, $B_0$ elsewhere, and edges
$\{(a, f), (a, e), (a, b), (b, c), (c, d), (e, d), (e, f)\}$. -/
noncomputable def figExampleF1 : FourEightFrame (Fin 6) where
  nonempty_worlds := ⟨0⟩
  rel := {(0, 5), (0, 4), (0, 1), (1, 2), (2, 3), (4, 3), (4, 5)}
  lat w := if w = 2 ∨ w = 5 then eightFourSubalg 1 else eightFourSubalg 0
  lat_mem w := by split_ifs <;> exact mem_eightFourLAT_iff.mpr ⟨_, rfl⟩

/-- Second six-world example `FourEightFrame`, obtained from `figExampleF1` by omitting edge
$(e, f) = (4, 5)$. -/
noncomputable def figExampleF2 : FourEightFrame (Fin 6) where
  nonempty_worlds := ⟨0⟩
  rel := {(0, 5), (0, 4), (0, 1), (1, 2), (2, 3), (4, 3)}
  lat w := if w = 2 ∨ w = 5 then eightFourSubalg 1 else eightFourSubalg 0
  lat_mem w := by split_ifs <;> exact mem_eightFourLAT_iff.mpr ⟨_, rfl⟩

/-- Third six-world example `FourEightFrame`, sharing the edges of `figExampleF1` and assigning
$B_1$ to $\{c, d, f\} = \{2, 3, 5\}$ and $B_0$ to $\{a, b, e\} = \{0, 1, 4\}$. -/
noncomputable def figExampleF3 : FourEightFrame (Fin 6) where
  nonempty_worlds := ⟨0⟩
  rel := {(0, 5), (0, 4), (0, 1), (1, 2), (2, 3), (4, 3), (4, 5)}
  lat w := if w = 2 ∨ w = 3 ∨ w = 5 then eightFourSubalg 1 else eightFourSubalg 0
  lat_mem w := by split_ifs <;> exact mem_eightFourLAT_iff.mpr ⟨_, rfl⟩

/-- The six-world frame `figExampleF1` is out of the bubble. -/
theorem isOutOfBubble_figExampleF1 : figExampleF1.IsOutOfBubble := by
  intro w ⟨u, hwu⟩
  fin_cases w
  · exact ⟨5, by simp [figExampleF1], by simpa [figExampleF1] using eightFourSubalg_zero_ne_one⟩
  · exact ⟨2, by simp [figExampleF1], by simpa [figExampleF1] using eightFourSubalg_zero_ne_one⟩
  · exact ⟨3, by simp [figExampleF1],
      by simpa [figExampleF1] using eightFourSubalg_zero_ne_one.symm⟩
  · fin_cases u <;> simp [figExampleF1] at hwu
  · exact ⟨5, by simp [figExampleF1], by simpa [figExampleF1] using eightFourSubalg_zero_ne_one⟩
  · fin_cases u <;> simp [figExampleF1] at hwu

/-- The six-world frame `figExampleF2` is not out of the bubble because world $e = 4$ accesses
only world $d = 3$ of the same subalgebra $B_0$. -/
theorem not_isOutOfBubble_figExampleF2 : ¬ figExampleF2.IsOutOfBubble := by
  intro h
  obtain ⟨w', hw', hne⟩ := h 4 ⟨3, by simp [figExampleF2]⟩
  fin_cases w' <;> simp [figExampleF2] at hw' hne

/-- The six-world frame `figExampleF3` is not out of the bubble because world $c = 2$ accesses
only world $d = 3$ of the same subalgebra $B_1$. -/
theorem not_isOutOfBubble_figExampleF3 : ¬ figExampleF3.IsOutOfBubble := by
  intro h
  obtain ⟨w', hw', hne⟩ := h 2 ⟨3, by simp [figExampleF3]⟩
  fin_cases w' <;> simp [figExampleF3] at hw' hne

private theorem satisfies_dia_verum_iff {W : Type w} {Var : Type u} (M : FourEightModel W Var)
    (w : W) (p₀ : Var) :
    FourEightModel.Satisfies M w (ModalBallFormula.verum p₀).dia ↔
      ∃ u : W, (w, u) ∈ M.rel := by
  rw [FourEightModel.satisfies_iff, FourEightModel.evalModalBall_dia_eq]
  refine ⟨fun hD ↦ ?_, fun ⟨u, hwu⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have htop : M.evalModalBall w (ModalBallFormula.verum p₀).neg.box = ⊤ :=
      evalModalBall_box_eq_top M fun u hwu ↦ absurd hwu (hno u)
    rw [htop, EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def] at hD
    exact bot_notMem_eightFourDesignated hD
  · have hbot : M.evalModalBall w (ModalBallFormula.verum p₀).neg.box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M hwu (by
        rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_verum,
          EightFourVal.top_def, EightFourVal.compl_top, ← EightFourVal.bot_def, downInterp_bot])
    rw [hbot, EightFourVal.bot_def, EightFourVal.compl_bot, ← EightFourVal.top_def]
    exact top_mem_eightFourDesignated

/-- A `FourEightFrame` is out of the bubble if and only if
$\Diamond \top \to (\Box \neg \circ \varphi \to \neg \Box \varphi)$ is valid on $F$ for every
$\varphi \in \mathrm{Form}(\mathcal{L}^{\Box,\circ})$. -/
theorem isOutOfBubble_iff_forall_validFourEight {W : Type w} {Var : Type u} (p₀ : Var)
    (F : FourEightFrame W) :
    F.IsOutOfBubble ↔
      ∀ φ : ModalBallFormula Var,
        F.ValidFourEight
          ((ModalBallFormula.verum p₀).dia.imp (φ.ball.neg.box.imp φ.box.neg)) := by
  refine ⟨fun hOOB φ ↦ ?_, fun hValid w hsucc ↦ ?_⟩
  · rw [validFourEight_iff]
    intro v hv w
    let M : FourEightModel W Var := MLModel.mk F v hv
    rw [satisfies_imp_iff, satisfies_imp_iff, satisfies_neg_iff, satisfies_dia_verum_iff]
    intro hsucc hbox_nball hbox_φ
    obtain ⟨w', hww', hlat_ne⟩ := hOOB w hsucc
    rw [FourEightModel.satisfies_iff] at hbox_nball hbox_φ
    have hw'_ball_ne_top : M.evalModalBall w' φ.ball ≠ ⊤ := by
      intro htop
      have hbot : M.evalModalBall w φ.ball.neg.box = ⊥ :=
        evalModalBall_box_eq_bot_of_mem M hww' (by
          rw [FourEightModel.evalModalBall_neg_eq, htop, EightFourVal.top_def,
            EightFourVal.compl_top, ← EightFourVal.bot_def, downInterp_bot])
      rw [hbot] at hbox_nball
      exact bot_notMem_eightFourDesignated hbox_nball
    have hw'_mem : M.evalModalBall w' φ ∈ eightFourSubalg (F.latIdx w') := by
      rw [F.eightFourSubalg_latIdx w']; exact M.evalModalBall_mem w' φ
    have hw'_mid : ∃ b : Bool, M.evalModalBall w' φ = .mid (F.latIdx w') b := by
      rcases mem_eightFourSubalg_iff.mp hw'_mem with hbot | htop | ⟨b, hb⟩
      · exfalso; apply hw'_ball_ne_top
        rw [MLModel.evalModalBall_ball, hbot, ← EightFourVal.bot_def, latticeBallOp_bot]
      · exfalso; apply hw'_ball_ne_top
        rw [MLModel.evalModalBall_ball, htop, ← EightFourVal.top_def, latticeBallOp_top]
      · exact ⟨b, hb⟩
    rcases hw'_mid with ⟨b, hb⟩
    have hidx_ne : F.latIdx w' ≠ F.latIdx w := fun heq ↦
      hlat_ne (by rw [← F.eightFourSubalg_latIdx w, ← F.eightFourSubalg_latIdx w', heq])
    have hbox_bot : M.evalModalBall w φ.box = ⊥ :=
      evalModalBall_box_eq_bot_of_mem M hww' (by
        change downInterp (F.lat w) (M.evalModalBall w' φ) = ⊥
        rw [← F.eightFourSubalg_latIdx w, hb]
        simp only [downInterp_eightFourSubalg_mid, hidx_ne, ↓reduceIte, EightFourVal.bot_def])
    rw [hbox_bot] at hbox_φ
    exact bot_notMem_eightFourDesignated hbox_φ
  · by_contra hno
    push Not at hno
    let i : Fin 3 := F.latIdx w
    have hlat_w : F.lat w = eightFourSubalg i := (F.eightFourSubalg_latIdx w).symm
    let v : W → Var → EightFourVal := fun x _ ↦ .mid (F.latIdx x) true
    have hv : ∀ x p, v x p ∈ F.lat x := fun x p ↦ by
      rw [← F.eightFourSubalg_latIdx x, mem_eightFourSubalg_iff]
      exact Or.inr (Or.inr ⟨true, rfl⟩)
    let M : FourEightModel W Var := MLModel.mk F v hv
    have hdia : FourEightModel.Satisfies M w (ModalBallFormula.verum p₀).dia :=
      (satisfies_dia_verum_iff M w p₀).mpr hsucc
    have hbox_nball : FourEightModel.Satisfies M w (ModalBallFormula.var p₀).ball.neg.box := by
      rw [FourEightModel.satisfies_iff]
      have htop : M.evalModalBall w (ModalBallFormula.var p₀).ball.neg.box = ⊤ :=
        evalModalBall_box_eq_top M fun w' _ ↦ by
          rw [FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball,
            MLModel.evalModalBall_var]
          change downInterp (F.lat w) (latticeBallOp (v w' p₀))ᶜ = ⊤
          simp [v, ← EightFourVal.top_def]
      rw [htop]
      exact top_mem_eightFourDesignated
    have hbox_var : FourEightModel.Satisfies M w (ModalBallFormula.var p₀).box := by
      rw [FourEightModel.satisfies_iff]
      refine eightFourDesignated_upward (mid_true_mem_eightFourDesignated i)
        (le_evalModalBall_box M fun w' hww' ↦ ?_)
      have hlat_eq : F.lat w' = eightFourSubalg i := (hno w' hww').symm.trans hlat_w
      have hidx_eq : F.latIdx w' = i := (F.latIdx_eq_iff w' i).mpr hlat_eq
      rw [MLModel.evalModalBall_var]
      change EightFourVal.mid i true ≤ downInterp (F.lat w) (v w' p₀)
      rw [hlat_w]
      simp [v, hidx_eq]
    have hw_valid := (validFourEight_iff.mp (hValid (.var p₀))) v hv w
    rw [satisfies_imp_iff, satisfies_imp_iff, satisfies_neg_iff] at hw_valid
    exact hw_valid hdia hbox_nball hbox_var

/-- Variant of `isOutOfBubble_iff_forall_validFourEight` writing the verum constant as
$\circ p_0 \lor \neg \circ p_0$. -/
theorem isOutOfBubble_iff_forall_validFourEight_ballVerum {W : Type w} {Var : Type u} (p₀ : Var)
    (F : FourEightFrame W) :
    F.IsOutOfBubble ↔
      ∀ φ : ModalBallFormula Var,
        F.ValidFourEight
          (((ModalBallFormula.var p₀).ball.or (ModalBallFormula.var p₀).ball.neg).dia.imp
            (φ.ball.neg.box.imp φ.box.neg)) := by
  have heval_eq : ∀ (M : FourEightModel W Var) (w : W),
      M.evalModalBall w
          ((ModalBallFormula.var p₀).ball.or (ModalBallFormula.var p₀).ball.neg).dia =
        M.evalModalBall w (ModalBallFormula.verum p₀).dia := by
    intro M w
    simp only [FourEightModel.evalModalBall_dia_eq, MLModel.evalModalBall_box,
      FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_or_eq,
      EightFourVal.sup_compl_eq_top, FourEightModel.evalModalBall_verum]
  rw [isOutOfBubble_iff_forall_validFourEight p₀ F]
  refine ⟨fun h φ ↦ validFourEight_iff.mpr fun v hv w ↦ ?_,
    fun h φ ↦ validFourEight_iff.mpr fun v hv w ↦ ?_⟩
  · have hw := (validFourEight_iff.mp (h φ)) v hv w
    rw [FourEightModel.satisfies_iff] at hw ⊢
    simpa only [FourEightModel.evalModalBall_imp_eq, heval_eq (MLModel.mk F v hv) w] using hw
  · have hw := (validFourEight_iff.mp (h φ)) v hv w
    rw [FourEightModel.satisfies_iff] at hw ⊢
    simpa only [FourEightModel.evalModalBall_imp_eq, heval_eq (MLModel.mk F v hv) w] using hw

/-- Two-world out-of-the-bubble frame over `LiteralB8` (`Fin 3 → Bool`) on which
$\Diamond \top \to (\Box \neg \circ p_0 \to \neg \Box p_0)$ fails under `literalB8Ultrafilter`
because the coatom $z_1 = (\mathrm{literalB8Atom}\,1)ᶜ \in B_1$ down-interprets into $B_0$ as the
designated atom $z_0 = \mathrm{literalB8Atom}\,0 \in U$. -/
theorem exists_literalB8_isOutOfBubble_not_valid {Var : Type u} (p₀ : Var) :
    ∃ F : MLFrame literalB8LAT (Fin 2),
      F.IsOutOfBubble ∧
        ¬ F.ValidBall (literalB8Ultrafilter : Set LiteralB8)
          ((ModalBallFormula.verum p₀).dia.imp
            ((ModalBallFormula.var p₀).ball.neg.box.imp (ModalBallFormula.var p₀).box.neg)) := by
  obtain ⟨hz1_mem1, hz1_notMem0, -, hdown_z1, -⟩ := literalB8_downInterp_coatom_mem_ultrafilter
  have hsub_ne : literalB8Subalg 0 ≠ literalB8Subalg 1 := fun h ↦ hz1_notMem0 (h ▸ hz1_mem1)
  let latFun : Fin 2 → CompleteSublattice LiteralB8
    | 0 => literalB8Subalg 0
    | 1 => literalB8Subalg 1
  let F : MLFrame literalB8LAT (Fin 2) :=
    { nonempty_worlds := ⟨0⟩
      rel := {(0, 1)}
      lat := latFun
      lat_mem := fun w ↦ by fin_cases w <;> exact mem_literalB8LAT_iff.mpr ⟨_, rfl⟩ }
  refine ⟨F, ?_, fun hValid ↦ ?_⟩
  · intro w ⟨u, hwu⟩
    fin_cases w
    · exact ⟨1, by simp [F], hsub_ne⟩
    · fin_cases u <;> simp [F] at hwu
  · simp only [MLFrame.validBall_def, MLModel.validBall_def] at hValid
    let z₁ : LiteralB8 := (literalB8Atom 1)ᶜ
    let v : Fin 2 → Var → LiteralB8
      | 0, _ => ⊤
      | 1, _ => z₁
    have hv : ∀ w p, v w p ∈ F.lat w := fun w p ↦ by
      fin_cases w
      · exact (literalB8Subalg 0).top_mem
      · exact hz1_mem1
    let M : MLModel literalB8LAT (Fin 2) Var := MLModel.mk F v hv
    have hsucc0 : {u : Fin 2 | (0, u) ∈ F.rel} = {1} := by
      ext u; fin_cases u <;> simp [F]
    have hverum1 : M.evalModalBall 1 (.verum p₀) = ⊤ := by
      rw [ModalBallFormula.verum_def, MLModel.evalModalBall_or, MLModel.evalModalBall_neg,
        MLModel.evalModalBall_var]
      have hc_mem : (M.val 1 p₀)ᶜ ∈ M.lat 1 := by
        change z₁ᶜ ∈ literalB8Subalg 1
        rw [compl_compl]
        exact mem_literalB8Subalg_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      rw [downInterp_eq_self hc_mem, sup_compl_eq_top, downInterp_top]
    have hdia0 : M.evalModalBall 0 (ModalBallFormula.verum p₀).dia = ⊤ := by
      rw [ModalBallFormula.dia_def, MLModel.evalModalBall_neg, MLModel.evalModalBall_box, hsucc0]
      simp [hverum1]
    have hz1_ball : latticeBallOp z₁ = ⊥ :=
      latticeBallOp_of_ne
        (fun ht ↦ by have h1 := congr_fun ht 1; simp [z₁, literalB8Atom_apply] at h1)
        (fun hb ↦ by have h0 := congr_fun hb 0; simp [z₁, literalB8Atom_apply] at h0)
    have hbox_nball0 : M.evalModalBall 0 (ModalBallFormula.var p₀).ball.neg.box = ⊤ := by
      rw [MLModel.evalModalBall_box, hsucc0]
      simp [M, v, hz1_ball]
    have hmem_compl0 : (literalB8Atom 0)ᶜ ∈ literalB8Subalg 0 :=
      mem_literalB8Subalg_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hneg_box0 :
        M.evalModalBall 0 (ModalBallFormula.var p₀).box.neg = (literalB8Atom 0)ᶜ := by
      rw [MLModel.evalModalBall_neg, MLModel.evalModalBall_box, hsucc0]
      simp only [Set.image_singleton, sInf_singleton, MLModel.evalModalBall_var]
      change downInterp (literalB8Subalg 0) (downInterp (literalB8Subalg 0) z₁)ᶜ =
        (literalB8Atom 0)ᶜ
      rw [hdown_z1, downInterp_eq_self hmem_compl0]
    have heval0 :
        M.evalModalBall 0 ((ModalBallFormula.verum p₀).dia.imp
          ((ModalBallFormula.var p₀).ball.neg.box.imp (ModalBallFormula.var p₀).box.neg)) =
          (literalB8Atom 0)ᶜ := by
      simp only [ModalBallFormula.imp_def, MLModel.evalModalBall_or, MLModel.evalModalBall_neg,
        hdia0, hbox_nball0, hneg_box0, compl_top, downInterp_bot, bot_sup_eq]
      change downInterp (literalB8Subalg 0) (downInterp (literalB8Subalg 0) (literalB8Atom 0)ᶜ) =
        (literalB8Atom 0)ᶜ
      rw [downInterp_eq_self hmem_compl0, downInterp_eq_self hmem_compl0]
    have h0 : M.evalModalBall 0 ((ModalBallFormula.verum p₀).dia.imp
        ((ModalBallFormula.var p₀).ball.neg.box.imp (ModalBallFormula.var p₀).box.neg)) ∈
        literalB8Ultrafilter :=
      MLModel.satisfiesBall_iff.mp (hValid v hv 0)
    rw [heval0, mem_literalB8Ultrafilter_iff] at h0
    simp [literalB8Atom_apply] at h0

end OutOfBubble

end Papers.arxiv_2602_20287
