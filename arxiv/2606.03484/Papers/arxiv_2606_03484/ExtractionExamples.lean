module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.Extraction
public import Mathlib.Data.Fintype.Basic

/-!
# Worked Proof-Search, Proof-Extraction, and Counter-Model Examples

This module formalizes the worked examples accompanying the linearized Gödel–Löb proof-search
procedure `prove`: the two-premise $\Box_{\mathsf{DB}}$ computation-tree step, the successful
computation-tree search and extracted line-like end-active $\mathsf{CSGL}$ proof for
$\vdash x : \Box(p \to q), x : \Box(\neg \Box(p \to p) \to \Box q)$, and the failed proof-search
stable leaves, sequent composition, and 3-world counter-model refuting
$\neg \Box \neg p \to \Box((p \to q) \to q)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.egBoxDBConclusion`,
  `Papers.arxiv_2606_03484.isSaturated_egBoxDBConclusion_iff`,
  `Papers.arxiv_2606_03484.compRuleStep_boxDB_example`, and
  `Papers.arxiv_2606_03484.compRuleStep_boxDB_nat_witness`: cumulative computation-tree
  $\Box_{\mathsf{DB}}$ instance complementing `boxDBSchematicRule_example`.
- `Papers.arxiv_2606_03484.egExtractRootSequent`,
  `Papers.arxiv_2606_03484.egExtractFailedLeftLeaf_isStable`,
  `Papers.arxiv_2606_03484.prove_egExtractRootSequent_eq_true`,
  `Papers.arxiv_2606_03484.egExtractCSGLProof`,
  `Papers.arxiv_2606_03484.egExtractCSGLProof_isLineLike`, and
  `Papers.arxiv_2606_03484.egExtractCSGLProof_isEndActive`: worked computation-tree search and
  extracted line-like, end-active $\mathsf{CSGL}$ proof.
- `Papers.arxiv_2606_03484.egFailFormula`,
  `Papers.arxiv_2606_03484.egFailLeftStable_isStable`,
  `Papers.arxiv_2606_03484.egFailRightStable_isStable`,
  `Papers.arxiv_2606_03484.egFailComposedSequent`,
  `Papers.arxiv_2606_03484.egFailCounterModel`,
  `Papers.arxiv_2606_03484.not_satisfies_egFailCounterModel_root`, and
  `Papers.arxiv_2606_03484.prove_initSequent_egFailFormula_eq_false`: worked failed proof-search
  example and 3-world counter-model.

## Source correspondence

- `sec-proof-search.tex` (two-premise $\Box_{\mathsf{DB}}$ example):
  `egBoxDBConclusion`, `isSaturated_egBoxDBConclusion_iff`, `compRuleStep_boxDB_example`, and
  `compRuleStep_boxDB_nat_witness` (paired with `boxDBSchematicRule_example` in `ProofSearch.lean`).
- `sec-proof-search.tex`: `egExtractPhi`, `egExtractPsi`, `egExtractRootSequent`,
  `egExtractFailedLeftLeaf`, `egExtractFailedLeftLeaf_isStable`,
  `prove_egExtractRootSequent_eq_true`, `egExtractCSGLProof`, `egExtractCSGLProof_isLineLike`,
  and `egExtractCSGLProof_isEndActive`.
- `sec-proof-search.tex`: `egFailFormula`, `egFailLeftStable`,
  `egFailRightStable`, `egFailLeftStable_isStable`, `egFailRightStable_isStable`,
  `egFailComposedSequent`, `egFailCounterModel`, `not_satisfies_egFailCounterModel_root`, and
  `prove_initSequent_egFailFormula_eq_false`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v

section BoxDBCompStepExample

/-- Conclusion sequent $xRy, x : A \vdash x : \Box B, y : \Box C, y : \Box D$ of the two-premise
$\Box_{\mathsf{DB}}$ example. -/
@[expose] noncomputable def egBoxDBConclusion {Atm : Type u} {Lab : Type v} {x y : Lab}
    (hxy : x ≠ y) (A B C D : Formula Atm) : TreeSequent Atm Lab where
  rel := {(x, y)}
  ant := {(x, A)}
  con := insertForm x B.box (insertForm y C.box {(y, D.box)})
  isRelTree_rel := isRelTree_singleton hxy
  formLabels_subset _ z hz := by
    simp only [mem_seqFormLabels_iff, mem_formLabels_iff, Finset.mem_singleton,
      mem_insertForm_iff] at hz
    rcases hz with ⟨_, h⟩ | ⟨_, h | h | h⟩ <;> rw [(Prod.mk.inj h).1]
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
  card_formLabels_eq_one hemp := False.elim (Finset.singleton_ne_empty _ hemp)

/-- The sequent $xRy, x : A \vdash x : \Box B, y : \Box C, y : \Box D$ is saturated if and only if
$A$ is either a propositional variable or an implication with antecedent $\Box B$. -/
theorem isSaturated_egBoxDBConclusion_iff {Atm : Type u} {Lab : Type v} {x y : Lab}
    (hxy : x ≠ y) (A B C D : Formula Atm) :
    (egBoxDBConclusion hxy A B C D).IsSaturated ↔
      (∃ p : Atm, A = .var p) ∨ ∃ ψ : Formula Atm, A = B.box.imp ψ := by
  refine ⟨fun hSat ↦ ?_, ?_⟩
  · cases A with
    | var p => exact Or.inl ⟨p, rfl⟩
    | bot => exact False.elim (hSat.2.2.1 x (Finset.mem_singleton_self _))
    | imp φ ψ =>
        rcases hSat.2.2.2.1 x φ ψ (Finset.mem_singleton_self _) with ha | hc
        · simp only [egBoxDBConclusion, Finset.mem_singleton, Prod.mk.injEq, true_and] at ha
          have hlen := congrArg Formula.symbolLength ha
          have hpos := φ.symbolLength_pos
          simp at hlen; omega
        · simp only [egBoxDBConclusion, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq,
            hxy, false_and, or_self, or_false, true_and] at hc
          exact Or.inr ⟨ψ, by rw [hc]⟩
    | box φ =>
        have hy := (hSat.2.2.2.2.2 x y φ (Finset.mem_singleton_self _)
          (Finset.mem_singleton_self _)).1
        exact False.elim (hxy (Prod.mk.inj (Finset.mem_singleton.mp hy)).1.symm)
  · rintro (⟨p, rfl⟩ | ⟨ψ₀, rfl⟩)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u q ha hc; simp [egBoxDBConclusion, mem_insertForm_iff] at ha hc
      · intro u φ ha; simp [egBoxDBConclusion] at ha
      · intro u ha; simp [egBoxDBConclusion] at ha
      · intro u φ ψ ha; simp [egBoxDBConclusion] at ha
      · intro u φ ψ hc; simp [egBoxDBConclusion, mem_insertForm_iff] at hc
      · intro u v φ _ ha; simp [egBoxDBConclusion] at ha
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u q ha hc; simp [egBoxDBConclusion] at ha hc
      · intro u φ ha; simp [egBoxDBConclusion] at ha
      · intro u ha; simp [egBoxDBConclusion] at ha
      · intro u φ ψ ha
        simp only [egBoxDBConclusion, Finset.mem_singleton, Prod.mk.injEq, Formula.imp.injEq] at ha
        rcases ha with ⟨rfl, rfl, rfl⟩
        exact Or.inr (mem_insertForm_self _ _ _)
      · intro u φ ψ hc; simp [egBoxDBConclusion, mem_insertForm_iff] at hc
      · intro u v φ _ ha; simp [egBoxDBConclusion] at ha

/-- Verification of the cumulative computation-tree $\Box_{\mathsf{DB}}$ step on
$xRy, x : p_A \vdash x : \Box B, y : \Box C, y : \Box D$ with principal formulas $y : \Box C$
and $y : \Box D$ unpacked at fresh labels $z_1, z_2$. -/
theorem compRuleStep_boxDB_example {Atm : Type u} {Lab : Type v} {x y z₁ z₂ : Lab}
    (hxy : x ≠ y) (hxz₁ : x ≠ z₁) (hyz₁ : y ≠ z₁) (hxz₂ : x ≠ z₂) (hyz₂ : y ≠ z₂)
    (hz₁₂ : z₁ ≠ z₂) (pA : Atm) (B C D : Formula Atm) (hCD : C ≠ D) :
    let S := egBoxDBConclusion hxy (.var pA) B C D
    have hy : y ∈ S.labels := S.snd_mem_labels_of_mem_rel (Finset.mem_singleton_self (x, y))
    have hz₁ : z₁ ∉ S.labels := by
      rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, y), Finset.mem_singleton_self _⟩]
      intro hz; rcases mem_relLabels_iff.mp hz with ⟨_, h | h⟩
      · exact hxz₁ (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
      · exact hyz₁ (Prod.mk.inj (Finset.mem_singleton.mp h)).2.symm
    have hz₂ : z₂ ∉ S.labels := by
      rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, y), Finset.mem_singleton_self _⟩]
      intro hz; rcases mem_relLabels_iff.mp hz with ⟨_, h | h⟩
      · exact hxz₂ (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
      · exact hyz₂ (Prod.mk.inj (Finset.mem_singleton.mp h)).2.symm
    CompRuleStep.Matches S
      [S.extendBoxDB y z₁ hy hz₁ C, S.extendBoxDB y z₂ hy hz₂ D]
      (.boxDB [(y, C, z₁), (y, D, z₂)]) := by
  intro S hy hz₁ hz₂
  have hyLeaf : S.IsLeaf y :=
    ⟨hy, fun _ hwy ↦ hxy (Prod.mk.inj (Finset.mem_singleton.mp hwy)).1.symm⟩
  have hSat : S.IsSaturated :=
    (isSaturated_egBoxDBConclusion_iff hxy (.var pA) B C D).mpr (Or.inl ⟨pA, rfl⟩)
  have hNoStab : ¬ S.IsStable := fun hst ↦
    hst.2 y C hyLeaf (by simp [S, egBoxDBConclusion, mem_insertForm_iff])
  refine ⟨hSat, hNoStab, by simp [hCD], by simp [hz₁₂], ?_, ?_, rfl, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hyLeaf, by simp [S, egBoxDBConclusion, mem_insertForm_iff], hz₁⟩
    · rw [List.mem_singleton.mp ht']
      exact ⟨hyLeaf, by simp [S, egBoxDBConclusion, mem_insertForm_iff], hz₂⟩
  · intro u φ huLeaf hcon
    have hux : u ≠ x := fun h ↦ huLeaf.2 y (h ▸ Finset.mem_singleton_self (x, y))
    simp only [S, egBoxDBConclusion, mem_insertForm_iff, Finset.mem_singleton,
      Prod.mk.injEq, Formula.box.injEq, hux, false_and, false_or] at hcon
    rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z₁, List.mem_cons_self⟩
    · exact ⟨z₂, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro i hi
    match i, hi with
    | 0, _ => exact ⟨hy, hz₁, rfl⟩
    | 1, _ => exact ⟨hy, hz₂, rfl⟩

/-- Concrete `ℕ`-labeled witness of `compRuleStep_boxDB_example`. -/
theorem compRuleStep_boxDB_nat_witness :
    let S := egBoxDBConclusion (Atm := ℕ) (Lab := ℕ) (x := 0) (y := 1) (by decide)
      (.var 0) (.var 1) (.var 2) (.var 3)
    ∃ children, CompRuleStep.Matches S children
      (.boxDB [(1, .var 2, 2), (1, .var 3, 3)]) :=
  ⟨_, compRuleStep_boxDB_example (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) 0 (.var 1) (.var 2) (.var 3) (by decide)⟩

end BoxDBCompStepExample

section ProofExtractionExample

/-- Formula $\varphi := \Box(p \to q)$ in the proof-extraction example. -/
@[expose] def egExtractPhi {Atm : Type u} (p q : Atm) : Formula Atm :=
  ((Formula.var p).imp (.var q)).box

/-- Formula $\psi := \Box(\neg \Box(p \to p) \to \Box q)$ in the proof-extraction example. -/
@[expose] def egExtractPsi {Atm : Type u} (p q : Atm) : Formula Atm :=
  ((((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box).box

/-- Definitional expansion of `egExtractPhi`. -/
theorem egExtractPhi_def {Atm : Type u} (p q : Atm) :
    egExtractPhi p q = ((Formula.var p).imp (.var q)).box := rfl

/-- Definitional expansion of `egExtractPsi`. -/
theorem egExtractPsi_def {Atm : Type u} (p q : Atm) :
    egExtractPsi p q = ((((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box).box :=
  rfl

/-- Flat root sequent $\vdash x : \Box(p \to q), x : \Box(\neg \Box(p \to p) \to \Box q)$ of the
worked proof-extraction example. -/
@[expose] noncomputable def egExtractRootSequent {Atm : Type u} {Lab : Type v} (x : Lab)
    (p q : Atm) : TreeSequent Atm Lab where
  rel := ∅
  ant := ∅
  con := insertForm x (egExtractPsi p q) {(x, egExtractPhi p q)}
  isRelTree_rel := isRelTree_empty
  formLabels_subset h := False.elim (Finset.not_nonempty_empty h)
  card_formLabels_eq_one _ := by
    have heq : seqFormLabels (∅ : Finset (Lab × Formula Atm))
        (insertForm x (egExtractPsi p q) {(x, egExtractPhi p q)}) = {x} := by
      ext z
      simp only [mem_seqFormLabels_iff, mem_formLabels_iff, Finset.notMem_empty,
        exists_false, false_or, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim And.left And.left, fun h ↦ ⟨_, Or.inl ⟨h, rfl⟩⟩⟩
    rw [heq, Finset.card_singleton]

/-- Labels of `egExtractRootSequent x p q` reduce to $\{x\}$. -/
@[simp] theorem labels_egExtractRootSequent {Atm : Type u} {Lab : Type v} (x : Lab) (p q : Atm) :
    (egExtractRootSequent x p q).labels = {x} := by
  ext z
  simp only [egExtractRootSequent, TreeSequent.mem_labels_iff, mem_relLabels_iff,
    Finset.notMem_empty, or_self, exists_false, false_or, mem_seqFormLabels_iff,
    mem_formLabels_iff, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim And.left And.left, fun h ↦ ⟨_, Or.inl ⟨h, rfl⟩⟩⟩

/-- Left branch leaf sequent $xRy, y : \varphi, y : p \vdash y : q, x : \psi$ explored first by
$\mathsf{prove}$ before backtracking to the second $\Box_{\mathsf{DB}}$ branch. -/
@[expose] noncomputable def egExtractFailedLeftLeaf {Atm : Type u} {Lab : Type v} {x y : Lab}
    (hxy : x ≠ y) (p q : Atm) : TreeSequent Atm Lab where
  rel := {(x, y)}
  ant := insertForm y (.var p) {(y, egExtractPhi p q)}
  con := insertForm y (.var q) {(x, egExtractPsi p q)}
  isRelTree_rel := isRelTree_singleton hxy
  formLabels_subset _ z hz := by
    simp only [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff,
      Finset.mem_singleton] at hz
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> rw [(Prod.mk.inj h).1]
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
  card_formLabels_eq_one hemp := False.elim (Finset.singleton_ne_empty _ hemp)

/-- When $p \ne q$, the left branch leaf $xRy, y : \varphi, y : p \vdash y : q, x : \psi$ is
stable, so `prove` halts with `false` on that branch. -/
theorem egExtractFailedLeftLeaf_isStable {Atm : Type u} {Lab : Type v} {x y : Lab}
    (hxy : x ≠ y) {p q : Atm} (hpq : p ≠ q) :
    (egExtractFailedLeftLeaf hxy p q).IsStable := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u r ha hc
    simp only [egExtractFailedLeftLeaf, egExtractPhi, egExtractPsi, mem_insertForm_iff,
      Finset.mem_singleton, Prod.mk.injEq, Formula.var.injEq, reduceCtorEq, and_false,
      or_false] at ha hc
    rcases hc with ⟨rfl, rfl⟩
    exact hpq ha.2.symm
  · intro u χ ha hc
    simp only [egExtractFailedLeftLeaf, egExtractPhi, egExtractPsi, mem_insertForm_iff,
      Finset.mem_singleton, Prod.mk.injEq, Formula.box.injEq, reduceCtorEq, and_false,
      false_or] at ha hc
    exact hxy (hc.1.symm.trans ha.1)
  · intro u ha; simp [egExtractFailedLeftLeaf, egExtractPhi, mem_insertForm_iff] at ha
  · intro u χ θ ha; simp [egExtractFailedLeftLeaf, egExtractPhi, mem_insertForm_iff] at ha
  · intro u χ θ hc; simp [egExtractFailedLeftLeaf, egExtractPsi, mem_insertForm_iff] at hc
  · intro u v χ huv ha
    have hu : u = x := (Prod.mk.inj (Finset.mem_singleton.mp huv)).1
    subst hu
    simp only [egExtractFailedLeftLeaf, mem_insertForm_iff, Finset.mem_singleton,
      Prod.mk.injEq, hxy, false_and, or_self] at ha
  · intro u χ huLeaf hcon
    have hux : u ≠ x := fun h ↦ huLeaf.2 y (h ▸ Finset.mem_singleton_self (x, y))
    simp only [egExtractFailedLeftLeaf, egExtractPsi, mem_insertForm_iff, Finset.mem_singleton,
      Prod.mk.injEq, reduceCtorEq, and_false, false_or, hux, false_and] at hcon

/-- Proof-search succeeds on $\vdash x : \Box(p \to q), x : \Box(\neg \Box(p \to p) \to \Box q)$. -/
theorem prove_egExtractRootSequent_eq_true {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (p q : Atm) :
    prove (egExtractRootSequent x p q) = true := by
  rw [prove_eq_true_iff_canProve]
  let S₀ := egExtractRootSequent x p q
  have hxLeaf₀ : S₀.IsLeaf x :=
    ⟨by simp [S₀], fun z hz ↦ by simp [S₀, egExtractRootSequent] at hz⟩
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S₀.labels
  refine .boxDB hxLeaf₀ (show (x, ((((Formula.var p).imp (.var p)).box).neg.imp
      (Formula.var q).box).box) ∈ S₀.con from mem_insertForm_self _ _ _) hz ?_
  set S₁ := S₀.extendBoxDB x z hxLeaf₀.1 hz
    ((((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box)
  refine .impR (show (z, (((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box) ∈
      S₁.con from mem_insertForm_self _ _ _) ?_
  set S₂ := (S₁.insertAnt z (S₁.mem_labels_of_mem_con (mem_insertForm_self _ _ _))
    (((Formula.var p).imp (.var p)).box).neg).insertCon z
    (by rw [TreeSequent.labels_insertAnt]
        exact S₁.mem_labels_of_mem_con (mem_insertForm_self _ _ _))
    (Formula.var q).box
  have hneg_ant : (z, (((Formula.var p).imp (.var p)).box).imp .bot) ∈ S₂.ant :=
    mem_insertForm_self _ _ _
  refine .impL hneg_ant
    (.init (Or.inr (Or.inr ⟨z, mem_insertForm_self _ _ _⟩))) ?_
  set S₃R := S₂.insertCon z (S₂.mem_labels_of_mem_ant hneg_ant)
    ((Formula.var p).imp (.var p)).box
  have hzLeaf₃ : S₃R.IsLeaf z := by
    rw [TreeSequent.isLeaf_insertCon_iff, TreeSequent.isLeaf_insertCon_iff,
      TreeSequent.isLeaf_insertAnt_iff]
    exact S₀.isLeaf_extendBoxDB_self x z hxLeaf₀.1 hz _
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset S₃R.labels
  refine .boxDB hzLeaf₃ (mem_insertForm_self _ _ _) hw ?_
  set S₄ := S₃R.extendBoxDB z w hzLeaf₃.1 hw ((Formula.var p).imp (.var p))
  refine .impR (show (w, (Formula.var p).imp (.var p)) ∈ S₄.con from mem_insertForm_self _ _ _) ?_
  exact .init (Or.inl ⟨w, p, mem_insertForm_self _ _ _, mem_insertForm_self _ _ _⟩)

private noncomputable def egExtractCSGLProofBundle {Atm : Type u} {Lab : Type v} {x z w : Lab}
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) (p q : Atm) :
    { d : CSGLProof (egExtractRootSequent x p q) // d.IsLineLike ∧ d.IsEndActive } := by
  let S₀ := egExtractRootSequent x p q
  have hL₀ : S₀.IsLine := TreeSequent.IsFlat.isLine rfl
  have hxLeaf₀ : S₀.IsLeaf x :=
    ⟨by simp [S₀], fun u hu ↦ by simp [S₀, egExtractRootSequent] at hu⟩
  have hz₀ : z ∉ S₀.labels := by simp [S₀, Ne.symm hxz]
  have hcon₀ : (x, ((((Formula.var p).imp (.var p)).box).neg.imp
      (Formula.var q).box).box) ∈ S₀.con := mem_insertForm_self _ _ _
  let S₁ := S₀.extendBoxDB x z (S₀.mem_labels_of_mem_con hcon₀) hz₀
    ((((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box)
  have hL₁ : S₁.IsLine := hL₀.extendBoxDB hxLeaf₀ hz₀ _
  have hzLeaf₁ : S₁.IsLeaf z := S₀.isLeaf_extendBoxDB_self x z _ hz₀ _
  have hcon₁ : (z, (((Formula.var p).imp (.var p)).box).neg.imp (Formula.var q).box) ∈ S₁.con :=
    mem_insertForm_self _ _ _
  let S₂ := (S₁.insertAnt z (S₁.mem_labels_of_mem_con hcon₁)
    (((Formula.var p).imp (.var p)).box).neg).insertCon z
    (by rw [TreeSequent.labels_insertAnt]; exact S₁.mem_labels_of_mem_con hcon₁)
    (Formula.var q).box
  have hL₂ : S₂.IsLine :=
    (TreeSequent.isLine_insertCon_iff _ _ _ _).mpr
      ((TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hL₁)
  have hzLeaf₂ : S₂.IsLeaf z :=
    (TreeSequent.isLeaf_insertCon_iff _ _ _ _).mpr
      ((TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hzLeaf₁)
  have hant₂ : (z, (((Formula.var p).imp (.var p)).box).imp .bot) ∈ S₂.ant :=
    mem_insertForm_self _ _ _
  let S₃L := S₂.insertAnt z (S₂.mem_labels_of_mem_ant hant₂) .bot
  have hL₃L : S₃L.IsLine := (TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hL₂
  have hzLeaf₃L : S₃L.IsLeaf z := (TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hzLeaf₂
  let S₃R := S₂.insertCon z (S₂.mem_labels_of_mem_ant hant₂)
    ((Formula.var p).imp (.var p)).box
  have hL₃R : S₃R.IsLine := (TreeSequent.isLine_insertCon_iff _ _ _ _).mpr hL₂
  have hzLeaf₃R : S₃R.IsLeaf z := (TreeSequent.isLeaf_insertCon_iff _ _ _ _).mpr hzLeaf₂
  have hw₃ : w ∉ S₃R.labels := by
    simp only [S₃R, S₂, S₁, TreeSequent.labels_insertCon, TreeSequent.labels_insertAnt,
      S₀.mem_labels_extendBoxDB_iff, S₀, labels_egExtractRootSequent, Finset.mem_singleton]
    rintro (rfl | rfl) <;> [exact hzw rfl; exact hxw rfl]
  have hcon₃ : (z, ((Formula.var p).imp (.var p)).box) ∈ S₃R.con := mem_insertForm_self _ _ _
  let S₄ := S₃R.extendBoxDB z w (S₃R.mem_labels_of_mem_con hcon₃) hw₃
    ((Formula.var p).imp (.var p))
  have hL₄ : S₄.IsLine := hL₃R.extendBoxDB hzLeaf₃R hw₃ _
  have hwLeaf₄ : S₄.IsLeaf w := S₃R.isLeaf_extendBoxDB_self z w _ hw₃ _
  have hcon₄ : (w, (Formula.var p).imp (.var p)) ∈ S₄.con := mem_insertForm_self _ _ _
  let S₅ := (S₄.insertAnt w (S₄.mem_labels_of_mem_con hcon₄) (.var p)).insertCon w
    (by rw [TreeSequent.labels_insertAnt]; exact S₄.mem_labels_of_mem_con hcon₄) (.var p)
  have hL₅ : S₅.IsLine :=
    (TreeSequent.isLine_insertCon_iff _ _ _ _).mpr
      ((TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hL₄)
  have hwLeaf₅ : S₅.IsLeaf w :=
    (TreeSequent.isLeaf_insertCon_iff _ _ _ _).mpr
      ((TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hwLeaf₄)
  let d₅ : CSGLProof S₅ := .id1 w p (mem_insertForm_self _ _ _) (mem_insertForm_self _ _ _)
  let d₄ : CSGLProof S₄ := CSGLProof.impR_cum hcon₄ d₅
  let d₃R : CSGLProof S₃R := CSGLProof.boxR_cum hcon₃ hw₃ d₄
  let d₃L : CSGLProof S₃L := .botL z (mem_insertForm_self _ _ _)
  let d₂ : CSGLProof S₂ := CSGLProof.impL_cum hant₂ d₃L d₃R
  let d₁ : CSGLProof S₁ := CSGLProof.impR_cum hcon₁ d₂
  let d₀ : CSGLProof S₀ := CSGLProof.boxR_cum hcon₀ hz₀ d₁
  have hdL : d₀.IsLineLike :=
    CSGLProof.isLineLike_boxR_cum hcon₀ hz₀ hL₀
      (CSGLProof.isLineLike_impR_cum hcon₁
        (CSGLProof.isLineLike_impL_cum hant₂ hL₃L
          (CSGLProof.isLineLike_boxR_cum hcon₃ hw₃ hL₃R
            (CSGLProof.isLineLike_impR_cum hcon₄ hL₅))))
  have hdE : d₀.IsEndActive :=
    CSGLProof.isEndActive_boxR_cum hcon₀ hz₀
      (CSGLProof.isEndActive_impR_cum hcon₁ hzLeaf₁
        (CSGLProof.isEndActive_impL_cum hant₂ hzLeaf₂ hzLeaf₃L
          (CSGLProof.isEndActive_boxR_cum hcon₃ hw₃
            (CSGLProof.isEndActive_impR_cum hcon₄ hwLeaf₄ hwLeaf₅))))
  exact ⟨d₀, hdL, hdE⟩

/-- Explicit 6-step line-like, end-active $\mathsf{CSGL}$ proof extracted from the computation
tree of $\vdash x : \Box(p \to q), x : \Box(\neg \Box(p \to p) \to \Box q)$ using fresh labels
$z, w$. -/
noncomputable def egExtractCSGLProof {Atm : Type u} {Lab : Type v} {x z w : Lab}
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) (p q : Atm) :
    CSGLProof (egExtractRootSequent x p q) :=
  (egExtractCSGLProofBundle hxz hxw hzw p q).1

/-- `egExtractCSGLProof` is line-like. -/
theorem egExtractCSGLProof_isLineLike {Atm : Type u} {Lab : Type v} {x z w : Lab}
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) (p q : Atm) :
    (egExtractCSGLProof hxz hxw hzw p q).IsLineLike :=
  (egExtractCSGLProofBundle hxz hxw hzw p q).2.1

/-- `egExtractCSGLProof` is end-active. -/
theorem egExtractCSGLProof_isEndActive {Atm : Type u} {Lab : Type v} {x z w : Lab}
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) (p q : Atm) :
    (egExtractCSGLProof hxz hxw hzw p q).IsEndActive :=
  (egExtractCSGLProofBundle hxz hxw hzw p q).2.2

end ProofExtractionExample

section CounterModelExample

/-- Formula $\neg \Box \neg p \to \Box((p \to q) \to q)$ refuted in the failed proof-search
example. -/
@[expose] def egFailFormula {Atm : Type u} (p q : Atm) : Formula Atm :=
  (((Formula.var p).neg).box).neg.imp ((((Formula.var p).imp (.var q)).imp (.var q)).box)

/-- Definitional expansion of `egFailFormula`. -/
theorem egFailFormula_def {Atm : Type u} (p q : Atm) :
    egFailFormula p q =
      (((Formula.var p).neg).box).neg.imp ((((Formula.var p).imp (.var q)).imp (.var q)).box) :=
  rfl

/-- Left stable line sequent $xRy, y : \Box \neg p, y : p \vdash y : \bot, x : \Box((p \to q) \to
q)$ of the failed proof-search example. -/
@[expose] noncomputable def egFailLeftStable {Atm : Type u} {Lab : Type v} {x y : Lab}
    (hxy : x ≠ y) (p q : Atm) : TreeSequent Atm Lab where
  rel := {(x, y)}
  ant := insertForm y (.var p) {(y, ((Formula.var p).neg).box)}
  con := insertForm y .bot {(x, (((Formula.var p).imp (.var q)).imp (.var q)).box)}
  isRelTree_rel := isRelTree_singleton hxy
  formLabels_subset _ u hu := by
    simp only [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff,
      Finset.mem_singleton] at hu
    rcases hu with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> rw [(Prod.mk.inj h).1]
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
  card_formLabels_eq_one hemp := False.elim (Finset.singleton_ne_empty _ hemp)

/-- Right stable line sequent $xRz, z : \Box((p \to q) \to q) \vdash x : \Box \neg p, z : q, z : p$
of the failed proof-search example. -/
@[expose] noncomputable def egFailRightStable {Atm : Type u} {Lab : Type v} {x z : Lab}
    (hxz : x ≠ z) (p q : Atm) : TreeSequent Atm Lab where
  rel := {(x, z)}
  ant := {(z, (((Formula.var p).imp (.var q)).imp (.var q)).box)}
  con := insertForm z (.var p) (insertForm z (.var q) {(x, ((Formula.var p).neg).box)})
  isRelTree_rel := isRelTree_singleton hxz
  formLabels_subset _ u hu := by
    simp only [mem_seqFormLabels_iff, mem_formLabels_iff, mem_insertForm_iff,
      Finset.mem_singleton] at hu
    rcases hu with ⟨_, h⟩ | ⟨_, h | h | h⟩ <;> rw [(Prod.mk.inj h).1]
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact snd_mem_relLabels (Finset.mem_singleton_self _)
    · exact fst_mem_relLabels (Finset.mem_singleton_self _)
  card_formLabels_eq_one hemp := False.elim (Finset.singleton_ne_empty _ hemp)

/-- The left terminal line sequent `egFailLeftStable` is stable. -/
theorem egFailLeftStable_isStable {Atm : Type u} {Lab : Type v} {x y : Lab} (hxy : x ≠ y)
    (p q : Atm) : (egFailLeftStable hxy p q).IsStable := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u r ha hc; simp [egFailLeftStable, mem_insertForm_iff] at hc
  · intro u χ ha hc
    simp only [egFailLeftStable, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq,
      reduceCtorEq, and_false, false_or] at ha hc
    exact hxy (hc.1.symm.trans ha.1)
  · intro u ha; simp [egFailLeftStable, mem_insertForm_iff] at ha
  · intro u χ θ ha; simp [egFailLeftStable, mem_insertForm_iff] at ha
  · intro u χ θ hc; simp [egFailLeftStable, mem_insertForm_iff] at hc
  · intro u v χ huv ha
    have hu : u = x := (Prod.mk.inj (Finset.mem_singleton.mp huv)).1
    subst hu
    simp only [egFailLeftStable, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq, hxy,
      false_and, or_self] at ha
  · intro u χ huLeaf hcon
    have hux : u ≠ x := fun h ↦ huLeaf.2 y (h ▸ Finset.mem_singleton_self (x, y))
    simp [egFailLeftStable, mem_insertForm_iff, hux] at hcon

/-- The right terminal line sequent `egFailRightStable` is stable. -/
theorem egFailRightStable_isStable {Atm : Type u} {Lab : Type v} {x z : Lab} (hxz : x ≠ z)
    (p q : Atm) : (egFailRightStable hxz p q).IsStable := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u r ha hc; simp [egFailRightStable] at ha
  · intro u χ ha hc
    simp only [egFailRightStable, mem_insertForm_iff, Finset.mem_singleton, Prod.mk.injEq,
      reduceCtorEq, and_false, false_or] at ha hc
    exact hxz (hc.1.symm.trans ha.1)
  · intro u ha; simp [egFailRightStable] at ha
  · intro u χ θ ha; simp [egFailRightStable] at ha
  · intro u χ θ hc; simp [egFailRightStable, mem_insertForm_iff] at hc
  · intro u v χ huv ha
    have hu : u = x := (Prod.mk.inj (Finset.mem_singleton.mp huv)).1
    subst hu
    simp [egFailRightStable, hxz] at ha
  · intro u χ huLeaf hcon
    have hux : u ≠ x := fun h ↦ huLeaf.2 z (h ▸ Finset.mem_singleton_self (x, z))
    simp [egFailRightStable, mem_insertForm_iff, hux] at hcon

private lemma mem_rel_scomp_iff {Atm : Type u} {Lab : Type v} {S₁ S₂ : TreeSequent Atm Lab}
    {hroot : S₁.root = S₂.root} {hTree : IsRelTree (TreeSequent.unionRel S₁.rel S₂.rel)}
    {e : Lab × Lab} :
    e ∈ (S₁.scomp S₂ hroot hTree).rel ↔ e ∈ S₁.rel ∨ e ∈ S₂.rel := by
  change e ∈ TreeSequent.biUnionRel ({true, false} : Finset Bool) (fun b ↦ (cond b S₁ S₂).rel) ↔ _
  simp [or_comm]

private lemma mem_ant_scomp_iff {Atm : Type u} {Lab : Type v} {S₁ S₂ : TreeSequent Atm Lab}
    {hroot : S₁.root = S₂.root} {hTree : IsRelTree (TreeSequent.unionRel S₁.rel S₂.rel)}
    {q : Lab × Formula Atm} :
    q ∈ (S₁.scomp S₂ hroot hTree).ant ↔ q ∈ S₁.ant ∨ q ∈ S₂.ant := by
  change q ∈ TreeSequent.biUnionForm ({true, false} : Finset Bool) (fun b ↦ (cond b S₁ S₂).ant) ↔ _
  simp [or_comm]

/-- Composed 3-world tree sequent
$S = xRy, xRz, y : \Box \neg p, y : p, z : \Box((p \to q) \to q) \vdash y : \bot, x : \psi, x :
\varphi, z : q, z : p$ obtained via binary sequent composition `TreeSequent.scomp`. -/
@[expose] noncomputable def egFailComposedSequent {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm) : TreeSequent Atm Lab :=
  let S₁ := egFailLeftStable hxy p q
  let S₂ := egFailRightStable hxz p q
  have hroot₁ : S₁.root = x := by
    symm; rw [← TreeSequent.eq_root_iff_forall_existsUnique_walk]
    have hlab₁ : ∀ u, u ∈ S₁.labels ↔ u = x ∨ u = y := fun u ↦ by
      rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, y), Finset.mem_singleton_self _⟩]
      simp only [S₁, egFailLeftStable, mem_relLabels_iff, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.right,
        fun h ↦ h.elim (· ▸ ⟨y, Or.inl ⟨rfl, rfl⟩⟩) (· ▸ ⟨x, Or.inr ⟨rfl, rfl⟩⟩)⟩
    refine ⟨(hlab₁ x).mpr (Or.inl rfl), fun u hu ↦ ?_⟩
    rcases (hlab₁ u).mp hu with rfl | rfl
    · refine ⟨[u], .nil u, fun w hw ↦ ?_⟩
      cases hw with
      | nil => rfl
      | cons he hw' =>
          have hyeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hyeq
          cases hw' with
          | nil => exact False.elim (hxy rfl)
          | cons he₂ _ => exact False.elim (hxy (Prod.mk.inj (Finset.mem_singleton.mp he₂)).1.symm)
    · refine ⟨[x, u], .cons (Finset.mem_singleton_self _) (.nil u), fun w hw ↦ ?_⟩
      cases hw with
      | nil => exact False.elim (hxy rfl)
      | cons he hw' =>
          have hyeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hyeq
          cases hw' with
          | nil => rfl
          | cons he₂ _ => exact False.elim (hxy (Prod.mk.inj (Finset.mem_singleton.mp he₂)).1.symm)
  have hroot₂ : S₂.root = x := by
    symm; rw [← TreeSequent.eq_root_iff_forall_existsUnique_walk]
    have hlab₂ : ∀ u, u ∈ S₂.labels ↔ u = x ∨ u = z := fun u ↦ by
      rw [TreeSequent.labels_eq_relLabels_of_nonempty ⟨(x, z), Finset.mem_singleton_self _⟩]
      simp only [S₂, egFailRightStable, mem_relLabels_iff, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.right,
        fun h ↦ h.elim (· ▸ ⟨z, Or.inl ⟨rfl, rfl⟩⟩) (· ▸ ⟨x, Or.inr ⟨rfl, rfl⟩⟩)⟩
    refine ⟨(hlab₂ x).mpr (Or.inl rfl), fun u hu ↦ ?_⟩
    rcases (hlab₂ u).mp hu with rfl | rfl
    · refine ⟨[u], .nil u, fun w hw ↦ ?_⟩
      cases hw with
      | nil => rfl
      | cons he hw' =>
          have hzeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hzeq
          cases hw' with
          | nil => exact False.elim (hxz rfl)
          | cons he₂ _ => exact False.elim (hxz (Prod.mk.inj (Finset.mem_singleton.mp he₂)).1.symm)
    · refine ⟨[x, u], .cons (Finset.mem_singleton_self _) (.nil u), fun w hw ↦ ?_⟩
      cases hw with
      | nil => exact False.elim (hxz rfl)
      | cons he hw' =>
          have hzeq := (Prod.mk.inj (Finset.mem_singleton.mp he)).2; subst hzeq
          cases hw' with
          | nil => rfl
          | cons he₂ _ => exact False.elim (hxz (Prod.mk.inj (Finset.mem_singleton.mp he₂)).1.symm)
  have hTree : IsRelTree (TreeSequent.unionRel S₁.rel S₂.rel) := by
    have heq : TreeSequent.unionRel S₁.rel S₂.rel = insertEdge x z {(x, y)} := by
      ext e; simp [S₁, S₂, egFailLeftStable, egFailRightStable, or_comm]
    rw [heq]
    refine (isRelTree_singleton hxy).insert_fresh_leaf ⟨(x, y), Finset.mem_singleton_self _⟩
      (fst_mem_relLabels (Finset.mem_singleton_self _)) fun hz ↦ ?_
    rcases mem_relLabels_iff.mp hz with ⟨_, h | h⟩
    · exact hxz (Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm
    · exact hyz (Prod.mk.inj (Finset.mem_singleton.mp h)).2.symm
  S₁.scomp S₂ (hroot₁.trans hroot₂.symm) hTree

private lemma mem_rel_egFailComposedSequent_iff {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm) {e : Lab × Lab} :
    e ∈ (egFailComposedSequent hxy hxz hyz p q).rel ↔ e = (x, y) ∨ e = (x, z) := by
  rw [egFailComposedSequent, mem_rel_scomp_iff]
  simp [egFailLeftStable, egFailRightStable]

private lemma mem_ant_egFailComposedSequent_iff {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm) {r : Lab × Formula Atm} :
    r ∈ (egFailComposedSequent hxy hxz hyz p q).ant ↔
      r ∈ (egFailLeftStable hxy p q).ant ∨ r ∈ (egFailRightStable hxz p q).ant := by
  rw [egFailComposedSequent, mem_ant_scomp_iff]

/-- Labels of `egFailComposedSequent` are $\{x, y, z\}$. -/
theorem labels_egFailComposedSequent {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm) {u : Lab} :
    u ∈ (egFailComposedSequent hxy hxz hyz p q).labels ↔ u = x ∨ u = y ∨ u = z := by
  have hne : (egFailComposedSequent hxy hxz hyz p q).rel.Nonempty :=
    ⟨(x, y), (mem_rel_egFailComposedSequent_iff hxy hxz hyz p q).mpr (Or.inl rfl)⟩
  rw [TreeSequent.labels_eq_relLabels_of_nonempty hne]
  simp only [mem_relLabels_iff, mem_rel_egFailComposedSequent_iff, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨y, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨x, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨x, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Acyclicity of `(egFailComposedSequent hxy hxz hyz p q).rel` restricted to its label subtype. -/
theorem egFailComposedSequent_rel_acyclic {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm)
    (w : { u : Lab // u ∈ (egFailComposedSequent hxy hxz hyz p q).labels }) :
    ¬ Relation.TransGen
        (fun a b : { u : Lab // u ∈ (egFailComposedSequent hxy hxz hyz p q).labels } ↦
          (a.1, b.1) ∈ (egFailComposedSequent hxy hxz hyz p q).rel) w w := by
  intro hww
  have hto : ∀ {a b : { u : Lab // u ∈ (egFailComposedSequent hxy hxz hyz p q).labels }},
      Relation.TransGen (fun u v ↦ (u.1, v.1) ∈ (egFailComposedSequent hxy hxz hyz p q).rel) a b →
      Relation.TransGen (fun u v : Lab ↦ (u, v) ∈ (egFailComposedSequent hxy hxz hyz p q).rel)
        a.1 b.1 := by
    intro a b hab
    induction hab with
    | single he => exact .single he
    | tail _ he ih => exact ih.tail he
  exact (egFailComposedSequent hxy hxz hyz p q).isRelTree_rel.transGen_irrefl w.1 (hto hww)

/-- Explicit 3-world counter-model $\mathcal{M} = (\{x, y, z\}, \{(x, y), (x, z)\}, V)$ extracted
from `egFailComposedSequent`. -/
@[expose] noncomputable def egFailCounterModel {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p q : Atm) : GLModel.{u, v} Atm :=
  @GLModel.ofTransClosure Atm
    { u : Lab // u ∈ (egFailComposedSequent hxy hxz hyz p q).labels }
    ⟨⟨x, (labels_egFailComposedSequent hxy hxz hyz p q).mpr (Or.inl rfl)⟩⟩
    (Finite.of_fintype { u : Lab // u ∈ (egFailComposedSequent hxy hxz hyz p q).labels })
    (fun a b ↦ (a.1, b.1) ∈ (egFailComposedSequent hxy hxz hyz p q).rel)
    (egFailComposedSequent_rel_acyclic hxy hxz hyz p q)
    (fun r ↦ { w | (w.1, .var r) ∈ (egFailComposedSequent hxy hxz hyz p q).ant })

/-- For distinct atoms $p \ne q$, the 3-world model `egFailCounterModel` refutes
$\neg \Box \neg p \to \Box((p \to q) \to q)$ at root world $x$. -/
theorem not_satisfies_egFailCounterModel_root {Atm : Type u} {Lab : Type v} {x y z : Lab}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p q : Atm} (hpq : p ≠ q) :
    ¬ (egFailCounterModel hxy hxz hyz p q).Satisfies
      ⟨x, (labels_egFailComposedSequent hxy hxz hyz p q).mpr (Or.inl rfl)⟩
      (egFailFormula p q) := by
  let S := egFailComposedSequent hxy hxz hyz p q
  let M := egFailCounterModel hxy hxz hyz p q
  let xW : M.World := ⟨x, (labels_egFailComposedSequent hxy hxz hyz p q).mpr (Or.inl rfl)⟩
  let yW : M.World :=
    ⟨y, (labels_egFailComposedSequent hxy hxz hyz p q).mpr (Or.inr (Or.inl rfl))⟩
  let zW : M.World :=
    ⟨z, (labels_egFailComposedSequent hxy hxz hyz p q).mpr (Or.inr (Or.inr rfl))⟩
  have hxy_rel : (xW, yW) ∈ M.rel := Relation.TransGen.single
    ((mem_rel_egFailComposedSequent_iff hxy hxz hyz p q).mpr (Or.inl rfl))
  have hxz_rel : (xW, zW) ∈ M.rel := Relation.TransGen.single
    ((mem_rel_egFailComposedSequent_iff hxy hxz hyz p q).mpr (Or.inr rfl))
  have hy_sat_p : M.Satisfies yW (.var p) :=
    (mem_ant_egFailComposedSequent_iff hxy hxz hyz p q).mpr
      (Or.inl (mem_insertForm_self y (.var p) _))
  have hz_not_p : ¬ M.Satisfies zW (.var p) := by
    change (z, .var p) ∉ S.ant
    rw [mem_ant_egFailComposedSequent_iff]
    simp [egFailLeftStable, egFailRightStable, mem_insertForm_iff, hyz.symm]
  have hz_not_q : ¬ M.Satisfies zW (.var q) := by
    change (z, .var q) ∉ S.ant
    rw [mem_ant_egFailComposedSequent_iff]
    simp [egFailLeftStable, egFailRightStable, mem_insertForm_iff, hyz.symm, hpq.symm]
  intro hsat
  have hx_ant : M.Satisfies xW (((Formula.var p).neg).box).neg :=
    fun hbox ↦ hbox yW hxy_rel hy_sat_p
  have hx_box := hsat hx_ant
  exact hz_not_q (hx_box zW hxz_rel (fun hp ↦ False.elim (hz_not_p hp)))

/-- When $p \ne q$, `prove` evaluates to `false` on
$\vdash x : \neg \Box \neg p \to \Box((p \to q) \to q)$. -/
theorem prove_initSequent_egFailFormula_eq_false {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) {p q : Atm} (hpq : p ≠ q) :
    prove (TreeSequent.initSequent x (egFailFormula p q)) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hval : (egFailFormula p q).IsValid := isValid_of_prove_eq_true x _ htrue
  let M := egFailCounterModel (Lab := ℕ) (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide) p q
  have : Finite M.World :=
    (egFailComposedSequent (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide) p q).labels.finite_toSet
  have hnotM : ¬ M.Models (egFailFormula p q) := fun hM ↦
    not_satisfies_egFailCounterModel_root (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide) hpq (hM _)
  obtain ⟨M₀, hM₀⟩ := M.exists_glModel_zero_not_models_of_finite hnotM
  exact hM₀ (hval M₀)

end CounterModelExample

end Papers.arxiv_2606_03484
