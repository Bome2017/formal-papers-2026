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

public import Papers.arxiv_2602_20287.FourEightSoundness

/-!
# Countermodels and Non-Normality Witnesses for Four-Eight Modal Logic

This module constructs explicit finite countermodels establishing three structural properties of
Section 4 under standard Lean axioms:

1. On the atomic eight-element Boolean algebra `LiteralB8 = (Fin 3 → Bool)` with its three
   four-element Boolean subalgebras `literalB8LAT` and ultrafilter `literalB8Ultrafilter`, a serial
   two-world model validates $\neg \circ \Box p$ globally while refuting the existence rule `(EA)`
   conclusion $\Diamond(p \land \neg \circ p) \veebar \Diamond(\neg p \land \neg \circ p)$.
2. In `FourEightModel` over $M_6$ (`EightFourVal`), the literal rule `(FC)`
   ($\Diamond \varphi, \Diamond \neg \varphi \vdash \circ \Box \varphi$) and the global-premise rule
   `(IN)` fail global semantic soundness (`GlobalEntails`).
3. Global semantic consequence is non-normal with respect to global hypotheses: $\{p\} \not\vDash
   \Box p$ (`not_globalEntails_var_box`), even though $\emptyset$-theorems are closed under
   necessitation (`IsModalBallTheorem.nec`).

## Main declarations

- `Papers.arxiv_2602_20287.exists_literalB8Model_not_validBall_existenceAx`: serial two-world
  `MLModel literalB8LAT (Fin 2) Var` refuting `(EA)` under `literalB8Ultrafilter`.
- `Papers.arxiv_2602_20287.literalModalProves_literalFC`,
  `Papers.arxiv_2602_20287.not_globalEntails_literalFC`: derivability in `LiteralModalProves` vs
  semantic failure of $\Diamond p, \Diamond \neg p \vDash \circ \Box p$.
- `Papers.arxiv_2602_20287.not_globalEntails_literalIN_rule`: semantic failure of global-premise
  `(IN)` on $\Lambda = \emptyset$, $\Gamma = \{p\}$, and
  $\varphi = (\Box p \land \neg \circ \Box p) \lor (\circ \Box p \land p)$.
- `Papers.arxiv_2602_20287.not_globalEntails_var_box`: $\{p\} \not\vDash \Box p$.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}`, lines 339–455 & 586–596).

## Formalization Notes

- Documented in `README.md#formalization-notes` (Items 2, 3a, and 3b):
  - `exists_literalB8Model_not_validBall_existenceAx` (Item 2),
  - `not_globalEntails_literalFC` (Item 3a),
  - `not_globalEntails_literalIN_rule` (Item 3b).
-/

public section

namespace Papers.arxiv_2602_20287

universe u

/-! ### Failure of `(EA)` on the atomic eight-element Boolean algebra `LiteralB8` -/

section LiteralB8ExistenceCounterexample

private lemma downInterp_literalB8Subalg1_coatom2 :
    downInterp (literalB8Subalg 1) (literalB8Atom 2)ᶜ = literalB8Atom 1 := by
  apply le_antisymm
  · rw [downInterp_eq_sSup]
    refine sSup_le fun y ⟨hy, hle⟩ ↦ ?_
    rw [mem_literalB8Subalg_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact bot_le
    · exact absurd (by simpa using hle 2 : true ≤ false) (by decide)
    · exact le_rfl
    · exact absurd (by simpa using hle 2 : true ≤ false) (by decide)
  · refine le_downInterp ?_ ?_
    · rw [mem_literalB8Subalg_iff]; exact Or.inr (Or.inr (Or.inl rfl))
    · intro j; fin_cases j <;> simp

private lemma downInterp_literalB8Subalg1_atom2 :
    downInterp (literalB8Subalg 1) (literalB8Atom 2) = ⊥ := by
  apply le_antisymm
  · rw [downInterp_eq_sSup]
    refine sSup_le fun y ⟨hy, hle⟩ ↦ ?_
    rw [mem_literalB8Subalg_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact absurd (by simpa using hle 0 : true ≤ false) (by decide)
    · exact absurd (by simpa using hle 1 : true ≤ false) (by decide)
    · exact absurd (by simpa using hle 0 : true ≤ false) (by decide)
  · exact bot_le

private lemma literalB8_coatom_ne_top (i : Fin 3) : (literalB8Atom i)ᶜ ≠ ⊤ := by
  intro h
  have hi := congr_fun h i
  simp at hi

private lemma literalB8_coatom_ne_bot (i : Fin 3) : (literalB8Atom i)ᶜ ≠ ⊥ := by
  intro h
  fin_cases i
  · have h1 := congr_fun h 1; simp at h1
  · have h0 := congr_fun h 0; simp at h0
  · have h0 := congr_fun h 0; simp at h0

private lemma literalB8_atom_ne_top (i : Fin 3) : literalB8Atom i ≠ ⊤ := by
  intro h
  fin_cases i
  · have h1 := congr_fun h 1; simp at h1
  · have h0 := congr_fun h 0; simp at h0
  · have h0 := congr_fun h 0; simp at h0

private lemma literalB8_atom_ne_bot (i : Fin 3) : literalB8Atom i ≠ ⊥ := by
  intro h
  have hi := congr_fun h i
  simp at hi

/-- On the atomic eight-element Boolean algebra `LiteralB8 = (Fin 3 → Bool)` with its three
four-element Boolean subalgebras `literalB8LAT` and ultrafilter `literalB8Ultrafilter`, there
exists a serial two-world model in which $\neg \circ \Box p$ is valid at every world, while both
the conclusion of `(EA)` and its implication form fail at world `0`. -/
theorem exists_literalB8Model_not_validBall_existenceAx {Var : Type u} (p₀ : Var) :
    let p : ModalBallFormula Var := .var p₀
    let eaConc : ModalBallFormula Var :=
      (p.and p.ball.neg).dia.xor (p.neg.and p.ball.neg).dia
    ∃ M : MLModel literalB8LAT (Fin 2) Var,
      M.rel.IsSerial ∧
      M.ValidBall (literalB8Ultrafilter : Set LiteralB8) p.box.ball.neg ∧
      ¬ M.ValidBall (literalB8Ultrafilter : Set LiteralB8) eaConc ∧
      ¬ M.ValidBall (literalB8Ultrafilter : Set LiteralB8) (p.box.ball.neg.imp eaConc) := by
  intro p eaConc
  let F : MLFrame literalB8LAT (Fin 2) :=
    { nonempty_worlds := ⟨0⟩
      rel := {q | q.2 = 1}
      lat := fun w ↦ if w = 0 then literalB8Subalg 1 else literalB8Subalg 2
      lat_mem := fun w ↦ by
        rw [mem_literalB8LAT_iff]
        split_ifs
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩ }
  let M : MLModel literalB8LAT (Fin 2) Var :=
    { toMLFrame := F
      val := fun w _ ↦ if w = 0 then ⊤ else (literalB8Atom 2)ᶜ
      val_mem := fun w _ ↦ by
        dsimp only [F]
        split_ifs
        · exact (literalB8Subalg 1).top_mem
        · rw [mem_literalB8Subalg_iff]; exact Or.inr (Or.inr (Or.inr rfl)) }
  have hser : M.rel.IsSerial := fun _ ↦ ⟨1, rfl⟩
  have himg_eq : ∀ θ : ModalBallFormula Var, ∀ w : Fin 2,
      (fun u : Fin 2 ↦ downInterp (M.lat w) (M.evalModalBall u θ)) '' {u | (w, u) ∈ M.rel} =
        {downInterp (M.lat w) (M.evalModalBall 1 θ)} := by
    intro θ w
    ext x
    simp [M, F]
  have hmem0_e1 : literalB8Atom 1 ∈ M.lat 0 := by simp [M, F]
  have hmem1_e2 : literalB8Atom 2 ∈ M.lat 1 := by simp [M, F]
  have hmem1_e2c : (literalB8Atom 2)ᶜ ∈ M.lat 1 := by simp [M, F]
  have hval1_p : M.evalModalBall 1 p = (literalB8Atom 2)ᶜ := by simp [M, p]
  have hball1_p : M.evalModalBall 1 p.ball = ⊥ := by
    rw [MLModel.evalModalBall_ball, hval1_p]
    exact latticeBallOp_of_ne (literalB8_coatom_ne_top 2) (literalB8_coatom_ne_bot 2)
  have hnegball1_p : M.evalModalBall 1 p.ball.neg = ⊤ := by
    rw [MLModel.evalModalBall_neg, hball1_p, compl_bot]
    exact downInterp_eq_self (M.lat 1).top_mem
  have hbox0 : M.evalModalBall 0 p.box = literalB8Atom 1 := by
    rw [MLModel.evalModalBall_box, himg_eq, sInf_singleton, hval1_p]
    simpa [M, F] using downInterp_literalB8Subalg1_coatom2
  have hbox1 : M.evalModalBall 1 p.box = (literalB8Atom 2)ᶜ := by
    rw [MLModel.evalModalBall_box, himg_eq, sInf_singleton, hval1_p]
    exact downInterp_eq_self hmem1_e2c
  have hprem0 : M.evalModalBall 0 p.box.ball.neg = ⊤ := by
    have hb : M.evalModalBall 0 p.box.ball = ⊥ := by
      rw [MLModel.evalModalBall_ball, hbox0]
      exact latticeBallOp_of_ne (literalB8_atom_ne_top 1) (literalB8_atom_ne_bot 1)
    rw [MLModel.evalModalBall_neg, hb, compl_bot]
    exact downInterp_eq_self (M.lat 0).top_mem
  have hprem1 : M.evalModalBall 1 p.box.ball.neg = ⊤ := by
    have hb : M.evalModalBall 1 p.box.ball = ⊥ := by
      rw [MLModel.evalModalBall_ball, hbox1]
      exact latticeBallOp_of_ne (literalB8_coatom_ne_top 2) (literalB8_coatom_ne_bot 2)
    rw [MLModel.evalModalBall_neg, hb, compl_bot]
    exact downInterp_eq_self (M.lat 1).top_mem
  have hprem_valid : M.ValidBall (literalB8Ultrafilter : Set LiteralB8) p.box.ball.neg := by
    rw [MLModel.validBall_iff]
    intro w
    fin_cases w
    · change M.evalModalBall 0 p.box.ball.neg ∈ literalB8Ultrafilter
      rw [hprem0, mem_literalB8Ultrafilter_iff]; rfl
    · change M.evalModalBall 1 p.box.ball.neg ∈ literalB8Ultrafilter
      rw [hprem1, mem_literalB8Ultrafilter_iff]; rfl
  have hdia1 : M.evalModalBall 0 (p.and p.ball.neg).dia = ⊤ := by
    have hand1 : M.evalModalBall 1 (p.and p.ball.neg) = (literalB8Atom 2)ᶜ := by
      rw [MLModel.evalModalBall_and, hval1_p, hnegball1_p, inf_top_eq]
      exact downInterp_eq_self hmem1_e2c
    have hneg1 : M.evalModalBall 1 (p.and p.ball.neg).neg = literalB8Atom 2 := by
      rw [MLModel.evalModalBall_neg, hand1, compl_compl]
      exact downInterp_eq_self hmem1_e2
    have hbox_neg1 : M.evalModalBall 0 (p.and p.ball.neg).neg.box = ⊥ := by
      rw [MLModel.evalModalBall_box, himg_eq, sInf_singleton, hneg1]
      simpa [M, F] using downInterp_literalB8Subalg1_atom2
    rw [ModalBallFormula.dia_def, MLModel.evalModalBall_neg, hbox_neg1, compl_bot]
    exact downInterp_eq_self (M.lat 0).top_mem
  have hdia2 : M.evalModalBall 0 (p.neg.and p.ball.neg).dia = (literalB8Atom 1)ᶜ := by
    have hneg_p1 : M.evalModalBall 1 p.neg = literalB8Atom 2 := by
      rw [MLModel.evalModalBall_neg, hval1_p, compl_compl]
      exact downInterp_eq_self hmem1_e2
    have hand2 : M.evalModalBall 1 (p.neg.and p.ball.neg) = literalB8Atom 2 := by
      rw [MLModel.evalModalBall_and, hneg_p1, hnegball1_p, inf_top_eq]
      exact downInterp_eq_self hmem1_e2
    have hneg2 : M.evalModalBall 1 (p.neg.and p.ball.neg).neg = (literalB8Atom 2)ᶜ := by
      rw [MLModel.evalModalBall_neg, hand2]
      exact downInterp_eq_self hmem1_e2c
    have hbox_neg2 : M.evalModalBall 0 (p.neg.and p.ball.neg).neg.box = literalB8Atom 1 := by
      rw [MLModel.evalModalBall_box, himg_eq, sInf_singleton, hneg2]
      simpa [M, F] using downInterp_literalB8Subalg1_coatom2
    rw [ModalBallFormula.dia_def, MLModel.evalModalBall_neg, hbox_neg2]
    exact downInterp_eq_self (by simp [M, F])
  have hconc0 : M.evalModalBall 0 eaConc = literalB8Atom 1 := by
    dsimp only [eaConc]
    rw [ModalBallFormula.xor_def, MLModel.evalModalBall_or,
      MLModel.evalModalBall_and, MLModel.evalModalBall_and,
      MLModel.evalModalBall_neg, MLModel.evalModalBall_neg, hdia1, hdia2, compl_compl, compl_top,
      downInterp_eq_self hmem0_e1, downInterp_eq_self (M.lat 0).bot_mem,
      top_inf_eq, bot_inf_eq, downInterp_eq_self hmem0_e1, downInterp_eq_self (M.lat 0).bot_mem,
      sup_bot_eq, downInterp_eq_self hmem0_e1]
  have hnot_mem : literalB8Atom 1 ∉ (literalB8Ultrafilter : Set LiteralB8) := by
    change literalB8Atom 1 ∉ literalB8Ultrafilter
    rw [mem_literalB8Ultrafilter_iff]
    simp
  refine ⟨M, hser, hprem_valid, ?_, ?_⟩
  · rw [MLModel.validBall_iff]
    intro hall
    have h0 := hall 0
    rw [hconc0] at h0
    exact hnot_mem h0
  · rw [MLModel.validBall_iff]
    intro hall
    have h0 := hall 0
    have himp0 : M.evalModalBall 0 (p.box.ball.neg.imp eaConc) = literalB8Atom 1 := by
      rw [ModalBallFormula.imp_def, MLModel.evalModalBall_or, MLModel.evalModalBall_neg,
        hprem0, hconc0, compl_top, downInterp_eq_self (M.lat 0).bot_mem, bot_sup_eq]
      exact downInterp_eq_self hmem0_e1
    rw [himp0] at h0
    exact hnot_mem h0

end LiteralB8ExistenceCounterexample

/-! ### Countermodels to literal `(FC)`, global-premise `(IN)`, and global necessitation -/

section FourEightRuleCounterexamples

variable {Var : Type u}

/-- Literal `(FC)` derives $\circ \Box \varphi$ from $\{\Diamond \varphi, \Diamond \neg \varphi\}$
in `LiteralModalProves`. -/
theorem literalModalProves_literalFC (φ : ModalBallFormula Var) :
    LiteralModalProves {φ.dia, φ.neg.dia} φ.box.ball :=
  .literalFC (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Countermodel to literal `(FC)`: $\{\Diamond p, \Diamond \neg p\} \not\vDash \circ \Box p$ in
`GlobalEntails`. -/
theorem not_globalEntails_literalFC (p₀ : Var) :
    let p : ModalBallFormula Var := .var p₀
    ¬ GlobalEntails {p.dia, p.neg.dia} p.box.ball := by
  intro p hglob
  rw [globalEntails_def] at hglob
  let F : FourEightFrame (ULift.{u} Bool) :=
    { nonempty_worlds := ⟨⟨false⟩⟩
      rel := Set.univ
      lat := fun _ ↦ eightFourSubalg 0
      lat_mem := fun _ ↦ mem_eightFourLAT_iff.mpr ⟨0, rfl⟩ }
  let M : FourEightModel (ULift.{u} Bool) Var :=
    { toMLFrame := F
      val := fun w _ ↦ if w.down then .top else .mid 0 false
      val_mem := fun w _ ↦ by
        dsimp only [F]
        split_ifs <;> simp }
  have hlatIdx : ∀ w : ULift.{u} Bool, M.toMLFrame.latIdx w = 0 := fun w ↦
    (M.toMLFrame.latIdx_eq_iff w 0).mpr rfl
  have hbox_p : ∀ w : ULift.{u} Bool, M.evalModalBall w p.box = .mid 0 false := by
    intro w
    refine le_antisymm ?_ ?_
    · have hle := M.evalModalBall_box_le (w := w) (u := ⟨false⟩) trivial p
      rw [hlatIdx w] at hle
      simpa [M, p] using hle
    · refine M.le_evalModalBall_box w p fun u _ ↦ ?_
      rw [hlatIdx w]
      rcases u with ⟨_ | _⟩ <;> simp [M, p, EightFourVal.le_iff]
  have hbox_neg_p : ∀ w : ULift.{u} Bool, M.evalModalBall w p.neg.box = .bot := by
    intro w
    refine le_bot_iff.mp ?_
    have hle := M.evalModalBall_box_le (w := w) (u := ⟨true⟩) trivial p.neg
    rw [hlatIdx w, FourEightModel.evalModalBall_neg_eq] at hle
    simpa [M, p] using hle
  have hvalid_dia : FourEightModel.Valid M p.dia := by
    rw [FourEightModel.valid_iff]
    intro w
    rw [FourEightModel.evalModalBall_dia_eq, hbox_neg_p w]
    simp [mem_eightFourDesignated_iff]
  have hvalid_dia_neg : FourEightModel.Valid M p.neg.dia := by
    rw [FourEightModel.valid_iff]
    intro w
    have hbox_nnp : M.evalModalBall w p.neg.neg.box = M.evalModalBall w p.box := by
      rw [MLModel.evalModalBall_box, MLModel.evalModalBall_box]
      congr 1; ext x
      simp only [Set.mem_image]
      refine ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩⟩
      · rwa [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq] at hx
      · rwa [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq]
    rw [FourEightModel.evalModalBall_dia_eq, hbox_nnp, hbox_p w]
    simp [mem_eightFourDesignated_iff]
  have hconc := hglob (ULift.{u} Bool) M (by
    intro γ hγ
    rcases hγ with rfl | hsingle
    · exact hvalid_dia
    · rcases Set.mem_singleton_iff.mp hsingle with rfl
      exact hvalid_dia_neg)
  rw [FourEightModel.valid_iff] at hconc
  have h0 := hconc ⟨false⟩
  rw [MLModel.evalModalBall_ball, hbox_p ⟨false⟩] at h0
  simp [mem_eightFourDesignated_iff] at h0

/-- Countermodel to the global-premise rule `(IN)`: for $\Lambda = \emptyset$, $\Gamma = \{p\}$,
and $\varphi = (\Box p \land \neg \circ \Box p) \lor (\circ \Box p \land p)$, both semantic
premises $\Gamma \cup \circ \Gamma \vDash \varphi \land \circ \varphi$ and $\Gamma \vDash \varphi$
hold globally across all `FourEightModel`s, yet $\Box \Gamma \not\vDash \Box \varphi$. -/
theorem not_globalEntails_literalIN_rule (p₀ : Var) :
    let p : ModalBallFormula Var := .var p₀
    let φ : ModalBallFormula Var := (p.box.and p.box.ball.neg).or (p.box.ball.and p)
    GlobalEntails ({p} ∪ ballSet {p}) (φ.and φ.ball) ∧
      GlobalEntails {p} φ ∧
      ¬ GlobalEntails (boxSet {p}) φ.box := by
  intro p φ
  refine ⟨?_, ?_, ?_⟩
  · rw [globalEntails_def]
    intro W M hS
    have hp_val : ∀ u : W, M.evalModalBall u p = .top := by
      intro u
      have hp_des : M.evalModalBall u p ∈ eightFourDesignated :=
        (FourEightModel.valid_iff.mp (hS p (Or.inl (Set.mem_singleton p)))) u
      have hbp_des : M.evalModalBall u p.ball ∈ eightFourDesignated :=
        (FourEightModel.valid_iff.mp
          (hS p.ball (Or.inr (mem_ballSet_iff.mpr ⟨p, Set.mem_singleton p, rfl⟩)))) u
      have hmem : M.evalModalBall u p ∈ eightFourSubalg (M.toMLFrame.latIdx u) := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u p
      rw [MLModel.evalModalBall_ball] at hbp_des
      rcases mem_eightFourSubalg_iff.mp hmem with h | h | ⟨_ | _, h⟩
      · rw [h] at hp_des; simp [mem_eightFourDesignated_iff] at hp_des
      · exact h
      · rw [h] at hp_des; simp [mem_eightFourDesignated_iff] at hp_des
      · rw [h] at hbp_des; simp [mem_eightFourDesignated_iff] at hbp_des
    have hbox_top : ∀ w : W, M.evalModalBall w p.box = .top := by
      intro w
      refine le_antisymm le_top (M.le_evalModalBall_box w p fun u _ ↦ ?_)
      rw [hp_val u, downInterp_eq_self (mem_eightFourSubalg_iff.mpr (Or.inr (Or.inl rfl)))]
    rw [FourEightModel.valid_iff]
    intro w
    have hφ_top : M.evalModalBall w φ = .top := by
      dsimp only [φ]
      rw [FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_and_eq,
        FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_neg_eq,
        MLModel.evalModalBall_ball, hbox_top w, hp_val w]
      simp
    rw [FourEightModel.evalModalBall_and_eq, MLModel.evalModalBall_ball, hφ_top]
    simp [mem_eightFourDesignated_iff]
  · rw [globalEntails_def]
    intro W M hS
    have hp_valid := FourEightModel.valid_iff.mp (hS p (Set.mem_singleton p))
    rw [FourEightModel.valid_iff]
    intro w
    let i := M.toMLFrame.latIdx w
    have hnot_mid_false : M.evalModalBall w p.box ≠ .mid i false := by
      intro hbf
      have hs₀_mem : ∀ x ∈ (fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u p)) ''
          {u : W | (w, u) ∈ M.rel}, x ∈ eightFourSubalg i := by
        rintro _ ⟨u, -, rfl⟩; exact downInterp_mem _ _
      have hb' : sInf ((fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u p)) ''
          {u : W | (w, u) ∈ M.rel}) = .mid i false := by
        have h := hbf
        rw [MLModel.evalModalBall_box, ← M.toMLFrame.eightFourSubalg_latIdx w] at h
        exact h
      obtain ⟨-, ⟨u, -, hvu⟩⟩ := (sInf_mem_eightFourSubalg_cases hs₀_mem).2.2.mp hb'
      dsimp only at hvu
      have hu_mem : M.evalModalBall u p ∈ eightFourSubalg (M.toMLFrame.latIdx u) := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u p
      by_cases hji : M.toMLFrame.latIdx u = i
      · have hu_i : M.evalModalBall u p ∈ eightFourSubalg i := hji ▸ hu_mem
        rw [downInterp_eq_self hu_i] at hvu
        have hdes := hp_valid u
        rw [hvu] at hdes
        simp [mem_eightFourDesignated_iff] at hdes
      · rw [downInterp_eightFourSubalg_eq_of_ne hji hu_mem] at hvu
        split_ifs at hvu
    have hmem_box : M.evalModalBall w p.box ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w p.box
    have hmem_p : M.evalModalBall w p ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w p
    have hp_w := hp_valid w
    dsimp only [φ]
    rw [FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_and_eq,
      FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_neg_eq,
      MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp hmem_box with hb | hb | ⟨_ | _, hb⟩
    · rw [hb]
      rcases mem_eightFourSubalg_iff.mp hmem_p with hpv | hpv | ⟨_ | _, hpv⟩ <;>
      · rw [hpv] at hp_w ⊢
        simp [mem_eightFourDesignated_iff] at hp_w ⊢
    · rw [hb]
      rcases mem_eightFourSubalg_iff.mp hmem_p with hpv | hpv | ⟨_ | _, hpv⟩ <;>
      · rw [hpv] at hp_w ⊢
        simp [mem_eightFourDesignated_iff] at hp_w ⊢
    · exact absurd hb hnot_mid_false
    · rw [hb]
      rcases mem_eightFourSubalg_iff.mp hmem_p with hpv | hpv | ⟨_ | _, hpv⟩ <;>
      · rw [hpv] at hp_w ⊢
        simp [mem_eightFourDesignated_iff] at hp_w ⊢
  · intro hglob
    rw [globalEntails_def] at hglob
    let F : FourEightFrame (ULift.{u} (Fin 3)) :=
      { nonempty_worlds := ⟨⟨0⟩⟩
        rel := {q | (q.1.down = 0 ∧ q.2.down = 1) ∨
          (q.1.down = 1 ∧ q.2.down = 2) ∨ (q.1.down = 2 ∧ q.2.down = 2)}
        lat := fun w ↦ if w.down = 0 then eightFourSubalg 0 else eightFourSubalg 1
        lat_mem := fun w ↦ by
          rw [mem_eightFourLAT_iff]
          split_ifs
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩ }
    let M : FourEightModel (ULift.{u} (Fin 3)) Var :=
      { toMLFrame := F
        val := fun w _ ↦ if w.down = 2 then .mid 1 true else .top
        val_mem := fun w _ ↦ by
          dsimp only [F]
          by_cases h2 : w.down = 2
          · simp [h2]
          · split_ifs <;> simp }
    have himg0 : ∀ θ : ModalBallFormula Var,
        (fun u : ULift.{u} (Fin 3) ↦ downInterp (M.lat ⟨0⟩) (M.evalModalBall u θ)) ''
          {u | (⟨0⟩, u) ∈ M.rel} =
          {downInterp (eightFourSubalg 0) (M.evalModalBall ⟨1⟩ θ)} := by
      intro θ; ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨1⟩, by simp [M, F], hx.symm⟩⟩
      rintro ⟨⟨u⟩, hu, rfl⟩
      have hu1 : u = 1 := by simpa [M, F] using hu
      subst hu1
      simp [M, F]
    have himg1 : ∀ θ : ModalBallFormula Var,
        (fun u : ULift.{u} (Fin 3) ↦ downInterp (M.lat ⟨1⟩) (M.evalModalBall u θ)) ''
          {u | (⟨1⟩, u) ∈ M.rel} =
          {downInterp (eightFourSubalg 1) (M.evalModalBall ⟨2⟩ θ)} := by
      intro θ; ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨2⟩, by simp [M, F], hx.symm⟩⟩
      rintro ⟨⟨u⟩, hu, rfl⟩
      have hu2 : u = 2 := by simpa [M, F] using hu
      subst hu2
      simp [M, F]
    have himg2 : ∀ θ : ModalBallFormula Var,
        (fun u : ULift.{u} (Fin 3) ↦ downInterp (M.lat ⟨2⟩) (M.evalModalBall u θ)) ''
          {u | (⟨2⟩, u) ∈ M.rel} =
          {downInterp (eightFourSubalg 1) (M.evalModalBall ⟨2⟩ θ)} := by
      intro θ; ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨2⟩, by simp [M, F], hx.symm⟩⟩
      rintro ⟨⟨u⟩, hu, rfl⟩
      have hu2 : u = 2 := by simpa [M, F] using hu
      subst hu2
      simp [M, F]
    have hbox0 : M.evalModalBall ⟨0⟩ p.box = .top := by
      rw [MLModel.evalModalBall_box, himg0, sInf_singleton]
      simp [M, p]
    have hbox1 : M.evalModalBall ⟨1⟩ p.box = .mid 1 true := by
      rw [MLModel.evalModalBall_box, himg1, sInf_singleton]
      simp [M, p]
    have hbox2 : M.evalModalBall ⟨2⟩ p.box = .mid 1 true := by
      rw [MLModel.evalModalBall_box, himg2, sInf_singleton]
      simp [M, p]
    have hvalid_box_p : FourEightModel.Valid M p.box := by
      rw [FourEightModel.valid_iff]
      rintro ⟨w⟩
      fin_cases w
      · change M.evalModalBall ⟨0⟩ p.box ∈ eightFourDesignated
        rw [hbox0]; simp [mem_eightFourDesignated_iff]
      · change M.evalModalBall ⟨1⟩ p.box ∈ eightFourDesignated
        rw [hbox1]; simp [mem_eightFourDesignated_iff]
      · change M.evalModalBall ⟨2⟩ p.box ∈ eightFourDesignated
        rw [hbox2]; simp [mem_eightFourDesignated_iff]
    have hφ1 : M.evalModalBall ⟨1⟩ φ = .mid 1 true := by
      dsimp only [φ]
      rw [FourEightModel.evalModalBall_or_eq, FourEightModel.evalModalBall_and_eq,
        FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_neg_eq,
        MLModel.evalModalBall_ball, hbox1]
      simp [M, p]
    have hconc := hglob (ULift.{u} (Fin 3)) M (by
      intro δ hδ
      obtain ⟨γ, hγ, rfl⟩ := mem_boxSet_iff.mp hδ
      rcases Set.mem_singleton_iff.mp hγ with rfl
      exact hvalid_box_p)
    rw [FourEightModel.valid_iff] at hconc
    have h0 := hconc ⟨0⟩
    rw [MLModel.evalModalBall_box, himg0, sInf_singleton, hφ1,
      downInterp_eightFourSubalg_mid] at h0
    simp [mem_eightFourDesignated_iff] at h0

/-- Non-normality of global semantic consequence in $(8\text{-}4)$ modal logic:
$\{p\} \not\vDash \Box p$. -/
theorem not_globalEntails_var_box (p₀ : Var) :
    ¬ GlobalEntails {ModalBallFormula.var p₀} (ModalBallFormula.var p₀).box := by
  intro hglob
  rw [globalEntails_def] at hglob
  let p : ModalBallFormula Var := .var p₀
  let F : FourEightFrame (ULift.{u} Bool) :=
    { nonempty_worlds := ⟨⟨false⟩⟩
      rel := {q | q.2.down = true}
      lat := fun w ↦ if w.down then eightFourSubalg 1 else eightFourSubalg 0
      lat_mem := fun w ↦ by
        rw [mem_eightFourLAT_iff]
        split_ifs
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩ }
  let M : FourEightModel (ULift.{u} Bool) Var :=
    { toMLFrame := F
      val := fun w _ ↦ if w.down then .mid 1 true else .top
      val_mem := fun w _ ↦ by
        dsimp only [F]
        split_ifs <;> simp }
  have hvalid_p : FourEightModel.Valid M p := by
    rw [FourEightModel.valid_iff]
    rintro ⟨_ | _⟩ <;> simp [M, p, mem_eightFourDesignated_iff]
  have hconc := hglob (ULift.{u} Bool) M (by
    intro γ hγ
    rcases Set.mem_singleton_iff.mp hγ with rfl
    exact hvalid_p)
  rw [FourEightModel.valid_iff] at hconc
  have h0 := hconc ⟨false⟩
  have himg : (fun u : ULift.{u} Bool ↦ downInterp (M.lat ⟨false⟩) (M.evalModalBall u p)) ''
      {u | (⟨false⟩, u) ∈ M.rel} =
      {downInterp (eightFourSubalg 0) (.mid 1 true)} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨⟨true⟩, by simp [M, F], by simpa [M, F, p] using hx.symm⟩⟩
    rintro ⟨⟨_ | _⟩, hu, rfl⟩
    · simp [M, F] at hu
    · simp [M, F, p]
  rw [MLModel.evalModalBall_box, himg, sInf_singleton,
    downInterp_eightFourSubalg_mid] at h0
  simp [mem_eightFourDesignated_iff] at h0

end FourEightRuleCounterexamples

end Papers.arxiv_2602_20287
