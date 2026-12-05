module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Ding, "Preservation and definability
   for the fluted fragment", arXiv:2607.12970, https://arxiv.org/abs/2607.12970. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12970.Defs

/-!
# Failure of the Łoś–Tarski Theorem in the Fluted Fragment

This module constructs the rank-three fluted sentence `phiSentence` over the single binary
relation signature `BinRelLang` (`σ = {R}`), proves that `phiSentence` is preserved under
extensions over all structures and over finite structures, constructs the finite separating
structures `SepA` and `SepB` together with rank-`k` fluted simulations `SepA ≼_k^FL SepB` for
all `k`, and deduces that no existential fluted sentence is equivalent to `phiSentence` either
over all structures or over finite structures (using only standard Lean axioms).

## Main declarations

- `BinRelLang`, `binRelSym`, `binRelAt`: signature `σ = {R}` with a single binary relation.
- `RowLabel`, `labelFormula`, `eFormula`, `splitSentence`, `diverseSentence`, `phiSentence`:
  row labels, row profiles, and the counterexample sentence `Φ`.
- `phi_quantifierRank`, `phi_maxVar`: syntactic properties of `Φ` (`prop:phi-syntax`).
- `split_not_preservedUnderExt`: necessity of `Diverse` on a 4-element structure.
- `label_matrix_iff`: block-matrix characterization of `¬Φ` (`lem:label-matrix`).
- `not_phi_hereditary`, `phi_extension_preserved`, `phi_fin_extension_preserved`:
  hereditary closure of `¬Φ` and extension preservation (`lem:hereditary`,
  `thm:extension-preserved`).
- `SepA`, `SepB`, `sepA_realize_phi`, `sepB_not_realize_phi`: separating pair (`lem:Phi-values`).
- `SepPairS`, `sepInit`, `sepTrans`, `sep_transition_ok`, `sepSimRel`, `concrete_simulation`:
  rank-bounded fluted simulations from `SepA` to `SepB` (`lem:transition`,
  `lem:concrete-simulation`).
- `los_tarski_failure`, `finite_los_tarski_failure`: failure of Łoś–Tarski preservation in
  the fluted fragment over all structures and over finite structures
  (`thm:los-tarski-failure`, `cor:finite-los-tarski`).

## Source correspondence

- `main.tex` (`arXiv:2607.12970`), Section 4 (`sec:los-tarski`,
  L1262–1817).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12970

open FirstOrder FirstOrder.Language

universe w

/-! ### Single Binary Relation Signature `σ = {R}` -/

/-- The single binary relation symbol `R` of the signature `σ = {R}`. -/
inductive BinRelSymbol
  | rel
  deriving DecidableEq

/-- The single binary relation signature `σ = {R}`. -/
@[expose] def BinRelLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => BinRelSymbol
    | _ => PEmpty

instance instIsRelationalBinRelLang : BinRelLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

instance instIsEmptyBinRelLangRelationsZero : IsEmpty (BinRelLang.Relations 0) :=
  inferInstanceAs (IsEmpty PEmpty)

private def sigmaBinRelEquivUnit : (Σ n, BinRelLang.Relations n) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨2, .rel⟩
  left_inv
    | ⟨2, .rel⟩ => rfl
    | ⟨0, r⟩ => PEmpty.elim r
    | ⟨1, r⟩ => PEmpty.elim r
    | ⟨_ + 3, r⟩ => PEmpty.elim r
  right_inv _ := rfl

instance instFiniteSigmaBinRelLangRelations : Finite (Σ n, BinRelLang.Relations n) :=
  Finite.of_equiv Unit sigmaBinRelEquivUnit.symm

/-- The unique binary relation symbol `R` in `BinRelLang`. -/
def binRelSym : BinRelLang.Relations 2 := .rel

/-- Evaluation of the binary relation `R` at `(x, y)` in a `BinRelLang`-structure `C`. -/
def binRelAt (C : Type w) [BinRelLang.Structure C] (x y : C) : Prop :=
  Structure.RelMap binRelSym ![x, y]

theorem binRelAt_def (C : Type w) [BinRelLang.Structure C] :
    binRelAt C = fun x y : C ↦ Structure.RelMap binRelSym ![x, y] := by rfl

theorem binRelAt_iff (C : Type w) [BinRelLang.Structure C] (x y : C) :
    binRelAt C x y ↔ Structure.RelMap binRelSym ![x, y] := by rfl

private lemma binRelAt_subtype {D : Type w} [BinRelLang.Structure D]
    (S : BinRelLang.Substructure D) (c d : S) :
    binRelAt S c d ↔ binRelAt D (c : D) (d : D) := by
  have hcomp : (⇑S.subtype ∘ ![c, d] : Fin 2 → D) = ![(c : D), (d : D)] := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  rw [binRelAt_iff, binRelAt_iff, ← S.subtype.map_rel binRelSym ![c, d], hcomp]

/-! ### Row Labels, Profiles, and the Sentence `Φ` -/

/-- Three exhaustive and mutually exclusive `R`-row behaviours: zero (`Z`), one (`O`),
and mixed (`M`). -/
inductive RowLabel
  | zt
  | ot
  | mt
  deriving DecidableEq

instance instFintypeRowLabel : Fintype RowLabel :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => .zt | 1 => .ot | 2 => .mt
      invFun := fun | .zt => 0 | .ot => 1 | .mt => 2
      left_inv := fun | 0 => rfl | 1 => rfl | 2 => rfl
      right_inv := fun | .zt => rfl | .ot => rfl | .mt => rfl }

/-- The level-2 fluted formula `T(x_2)` expressing that `x_2` has row label `T`. -/
def labelFormula : RowLabel → FlutedFormula BinRelLang 2
  | .zt => .all (.not (.rel (by omega : 2 ≤ 3) binRelSym))
  | .ot => .all (.rel (by omega : 2 ≤ 3) binRelSym)
  | .mt =>
      .and (.ex (.rel (by omega : 2 ≤ 3) binRelSym))
        (.ex (.not (.rel (by omega : 2 ≤ 3) binRelSym)))

/-- The level-1 fluted formula `M(x_1)` expressing that `x_1` has a mixed row. -/
def mtFormula1 : FlutedFormula BinRelLang 1 :=
  .and (.ex (.rel (by omega : 2 ≤ 2) binRelSym))
    (.ex (.not (.rel (by omega : 2 ≤ 2) binRelSym)))

private def relLit2 (ε : Bool) : FlutedFormula BinRelLang 2 :=
  match ε with
  | true => .rel (by omega : 2 ≤ 2) binRelSym
  | false => .not (.rel (by omega : 2 ≤ 2) binRelSym)

/-- The level-1 fluted formula `E_{ε, T}(x_1)` (`eq:E`). -/
def eFormula (ε : Bool) (T : RowLabel) : FlutedFormula BinRelLang 1 :=
  .ex (.and (relLit2 ε) (labelFormula T))

private def splitDisj (T : RowLabel) : FlutedSentence BinRelLang :=
  .ex (.and (eFormula false T) (eFormula true T))

/-- The disjunct `Split` asserting that some row takes both `0` and `1` on a label class
(`eq:split`). -/
def splitSentence : FlutedSentence BinRelLang :=
  .or (splitDisj .zt) (.or (splitDisj .ot) (splitDisj .mt))

private def diverseDisj (ε : Bool) (T : RowLabel) : FlutedSentence BinRelLang :=
  .and (.ex (.and mtFormula1 (eFormula ε T))) (.ex (.and mtFormula1 (.not (eFormula ε T))))

private def diverseForBool (ε : Bool) : FlutedSentence BinRelLang :=
  .or (diverseDisj ε .zt) (.or (diverseDisj ε .ot) (diverseDisj ε .mt))

/-- The disjunct `Diverse` asserting that two `M`-labelled elements have distinct row profiles
(`eq:diverse`). -/
def diverseSentence : FlutedSentence BinRelLang :=
  .or (diverseForBool false) (diverseForBool true)

/-- The rank-three fluted counterexample sentence `Φ := Split ∨ Diverse` (`eq:Phi`). -/
def phiSentence : FlutedSentence BinRelLang :=
  .or splitSentence diverseSentence

theorem phiSentence_def : phiSentence = .or splitSentence diverseSentence := by rfl

/-- Semantic predicate stating that element `c` has `R`-row behaviour `T` in `C`. -/
def HasRowLabel {C : Type w} [BinRelLang.Structure C] (c : C) : RowLabel → Prop
  | .zt => ∀ d : C, ¬ binRelAt C c d
  | .ot => ∀ d : C, binRelAt C c d
  | .mt => (∃ d : C, binRelAt C c d) ∧ (∃ d : C, ¬ binRelAt C c d)

@[simp]
theorem hasRowLabel_zt {C : Type w} [BinRelLang.Structure C] (c : C) :
    HasRowLabel c .zt ↔ ∀ d : C, ¬ binRelAt C c d := by rfl

@[simp]
theorem hasRowLabel_ot {C : Type w} [BinRelLang.Structure C] (c : C) :
    HasRowLabel c .ot ↔ ∀ d : C, binRelAt C c d := by rfl

@[simp]
theorem hasRowLabel_mt {C : Type w} [BinRelLang.Structure C] (c : C) :
    HasRowLabel c .mt ↔ (∃ d : C, binRelAt C c d) ∧ (∃ d : C, ¬ binRelAt C c d) := by rfl

private lemma exists_unique_hasRowLabel {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (c : C) : ∃! T : RowLabel, HasRowLabel c T := by
  classical
  have hEx : ∃ T : RowLabel, HasRowLabel c T := by
    by_cases h1 : ∃ d : C, binRelAt C c d
    · by_cases h2 : ∃ d : C, ¬ binRelAt C c d
      · exact ⟨.mt, h1, h2⟩
      · exact ⟨.ot, fun d ↦ not_not.mp (fun hn ↦ h2 ⟨d, hn⟩)⟩
    · exact ⟨.zt, fun d hd ↦ h1 ⟨d, hd⟩⟩
  obtain ⟨T, hT⟩ := hEx
  refine ⟨T, hT, ?_⟩
  intro T' hT'
  cases T <;> cases T' <;> simp only [hasRowLabel_zt, hasRowLabel_ot, hasRowLabel_mt] at hT hT'
  · rfl
  · exfalso
    have d := Classical.arbitrary C
    exact hT d (hT' d)
  · obtain ⟨d, hd⟩ := hT'.1
    exact (hT d hd).elim
  · exfalso
    have d := Classical.arbitrary C
    exact hT' d (hT d)
  · rfl
  · obtain ⟨_, d, hd⟩ := hT'
    exact (hd (hT d)).elim
  · obtain ⟨d, hd⟩ := hT.1
    exact (hT' d hd).elim
  · obtain ⟨_, d, hd⟩ := hT
    exact (hd (hT' d)).elim
  · rfl

/-- The unique row label `λ_C(c) ∈ {Z, O, M}` of element `c` in a non-empty structure `C`. -/
noncomputable def rowLabel {C : Type w} [BinRelLang.Structure C] [Nonempty C] (c : C) :
    RowLabel :=
  Classical.choose (exists_unique_hasRowLabel c).exists

theorem hasRowLabel_rowLabel {C : Type w} [BinRelLang.Structure C] [Nonempty C] (c : C) :
    HasRowLabel c (rowLabel c) :=
  Classical.choose_spec (exists_unique_hasRowLabel c).exists

theorem rowLabel_eq_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (c : C) (T : RowLabel) :
    rowLabel c = T ↔ HasRowLabel c T := by
  constructor
  · intro h
    subst h
    exact hasRowLabel_rowLabel c
  · intro hT
    exact ((exists_unique_hasRowLabel c).unique (hasRowLabel_rowLabel c) hT)

/-- The row profile `prof_C(c) ⊆ {0, 1} × {Z, O, M}` (`eq:profile`). -/
def rowProfile {C : Type w} [BinRelLang.Structure C] [Nonempty C] (c : C) :
    Set (Bool × RowLabel) :=
  {p | ∃ d : C, rowLabel d = p.2 ∧ (binRelAt C c d ↔ p.1 = true)}

@[simp]
theorem mem_rowProfile_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (c : C) (ε : Bool) (T : RowLabel) :
    (ε, T) ∈ rowProfile c ↔ ∃ d : C, rowLabel d = T ∧ (binRelAt C c d ↔ ε = true) := by rfl

private lemma suffixTuple_three_two {C : Type w} (h : 2 ≤ 3) (e c d : C) :
    suffixTuple h ![e, c, d] = ![c, d] := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rw [suffixTuple_apply]
    rfl
  · rw [suffixTuple_apply]
    rfl
  · omega

private lemma fin_snoc_one {C : Type w} (c d : C) :
    Fin.snoc ![c] d = ![c, d] := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · have hidx : (⟨0, hi⟩ : Fin 2) = (0 : Fin 1).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
    rfl
  · have hidx : (⟨1, hi⟩ : Fin 2) = Fin.last 1 := rfl
    rw [hidx, Fin.snoc_last]
    rfl
  · omega

private lemma suffixTuple_two_self {C : Type w} (h : 2 ≤ 2) (x : Fin 2 → C) :
    suffixTuple h x = x :=
  suffixTuple_self x

/-- Satisfaction of `labelFormula T` at `![e, c]` matches `HasRowLabel c T`. -/
theorem labelFormula_realize_iff {C : Type w} [BinRelLang.Structure C]
    (T : RowLabel) (e c : C) :
    (labelFormula T).Realize ![e, c] ↔ HasRowLabel c T := by
  cases T <;>
    simp [labelFormula, suffixTuple_three_two, ← binRelAt_iff]

/-- Satisfaction of `mtFormula1` at `![c]` matches `HasRowLabel c .mt`. -/
theorem mtFormula1_realize_iff {C : Type w} [BinRelLang.Structure C] (c : C) :
    mtFormula1.Realize ![c] ↔ HasRowLabel c .mt := by
  simp [mtFormula1, suffixTuple_two_self, ← binRelAt_iff]

/-- Satisfaction of `eFormula ε T` characterizes membership in `rowProfile c` (`eq:E`). -/
theorem eFormula_realize_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (ε : Bool) (T : RowLabel) (c : C) :
    (eFormula ε T).Realize ![c] ↔ (ε, T) ∈ rowProfile c := by
  simp only [eFormula, FlutedFormula.realize_ex, FlutedFormula.realize_and,
    mem_rowProfile_iff]
  constructor
  · rintro ⟨d, hlit, hlab⟩
    refine ⟨d, (rowLabel_eq_iff d T).2 ?_, ?_⟩
    · rw [fin_snoc_one] at hlab
      exact (labelFormula_realize_iff T c d).1 hlab
    · cases ε
      · simp [relLit2, suffixTuple_two_self, ← binRelAt_iff] at hlit
        simp [hlit]
      · simp [relLit2, suffixTuple_two_self, ← binRelAt_iff] at hlit
        simp [hlit]
  · rintro ⟨d, hTd, hrel⟩
    refine ⟨d, ?_, ?_⟩
    · rw [fin_snoc_one]
      cases ε
      · simp only [relLit2, FlutedFormula.realize_not, FlutedFormula.realize_rel,
          suffixTuple_two_self, ← binRelAt_iff]
        intro h
        exact Bool.false_ne_true (hrel.1 h)
      · simp only [relLit2, FlutedFormula.realize_rel, suffixTuple_two_self, ← binRelAt_iff]
        exact hrel.2 rfl
    · rw [fin_snoc_one]
      exact (labelFormula_realize_iff T c d).2 ((rowLabel_eq_iff d T).1 hTd)

private lemma splitDisj_realizeStruct_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (T : RowLabel) :
    (splitDisj T).RealizeStruct C ↔
      ∃ c : C, (false, T) ∈ rowProfile c ∧ (true, T) ∈ rowProfile c := by
  simp [splitDisj, eFormula_realize_iff]

theorem splitSentence_realizeStruct_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C] :
    splitSentence.RealizeStruct C ↔
      ∃ (c : C) (T : RowLabel), (false, T) ∈ rowProfile c ∧ (true, T) ∈ rowProfile c := by
  simp only [splitSentence, FlutedFormula.realizeStruct_or, splitDisj_realizeStruct_iff]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, .zt, hc⟩
    · exact ⟨c, .ot, hc⟩
    · exact ⟨c, .mt, hc⟩
  · rintro ⟨c, T, hT⟩
    cases T
    · exact Or.inl ⟨c, hT⟩
    · exact Or.inr (Or.inl ⟨c, hT⟩)
    · exact Or.inr (Or.inr ⟨c, hT⟩)

private lemma diverseDisj_realizeStruct_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (ε : Bool) (T : RowLabel) :
    (diverseDisj ε T).RealizeStruct C ↔
      ∃ c₁ c₂ : C,
        rowLabel c₁ = .mt ∧ rowLabel c₂ = .mt ∧
        (ε, T) ∈ rowProfile c₁ ∧ (ε, T) ∉ rowProfile c₂ := by
  simp only [diverseDisj, FlutedFormula.realizeStruct_and, FlutedFormula.realizeStruct_ex,
    FlutedFormula.realize_and, FlutedFormula.realize_not, mtFormula1_realize_iff,
    eFormula_realize_iff, ← rowLabel_eq_iff]
  constructor
  · rintro ⟨⟨c₁, hm₁, he₁⟩, ⟨c₂, hm₂, he₂⟩⟩
    exact ⟨c₁, c₂, hm₁, hm₂, he₁, he₂⟩
  · rintro ⟨c₁, c₂, hm₁, hm₂, he₁, he₂⟩
    exact ⟨⟨c₁, hm₁, he₁⟩, ⟨c₂, hm₂, he₂⟩⟩

private lemma diverseForBool_realizeStruct_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C]
    (ε : Bool) :
    (diverseForBool ε).RealizeStruct C ↔
      ∃ (T : RowLabel) (c₁ c₂ : C),
        rowLabel c₁ = .mt ∧ rowLabel c₂ = .mt ∧
        (ε, T) ∈ rowProfile c₁ ∧ (ε, T) ∉ rowProfile c₂ := by
  simp only [diverseForBool, FlutedFormula.realizeStruct_or, diverseDisj_realizeStruct_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨.zt, h⟩
    · exact ⟨.ot, h⟩
    · exact ⟨.mt, h⟩
  · rintro ⟨T, h⟩
    cases T
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem diverseSentence_realizeStruct_iff {C : Type w} [BinRelLang.Structure C] [Nonempty C] :
    diverseSentence.RealizeStruct C ↔
      ∃ (ε : Bool) (T : RowLabel) (c₁ c₂ : C),
        rowLabel c₁ = .mt ∧ rowLabel c₂ = .mt ∧
        (ε, T) ∈ rowProfile c₁ ∧ (ε, T) ∉ rowProfile c₂ := by
  simp only [diverseSentence, FlutedFormula.realizeStruct_or, diverseForBool_realizeStruct_iff]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨ε, h⟩
    cases ε
    · exact Or.inl h
    · exact Or.inr h

/-! ### Syntax of `Φ` (`prop:phi-syntax`) -/

/-- The sentence `Φ` has quantifier rank `3` (`prop:phi-syntax`). -/
theorem phi_quantifierRank : phiSentence.quantifierRank = 3 := by
  simp [phiSentence, splitSentence, splitDisj, diverseSentence, diverseForBool,
    diverseDisj, eFormula, relLit2, labelFormula, mtFormula1]

/-- The sentence `Φ` uses only variables `x_1, x_2, x_3` (`prop:phi-syntax`). -/
theorem phi_maxVar : phiSentence.maxVar = 3 := by
  simp [phiSentence, splitSentence, splitDisj, diverseSentence, diverseForBool,
    diverseDisj, eFormula, relLit2, labelFormula, mtFormula1]

/-! ### Necessity of `Diverse` on a 4-Element Structure -/

private structure SplitCounterexample : Type w where
  val : ULift.{w} (Fin 4)

private def SplitCounterexample.ofFin (i : Fin 4) : SplitCounterexample.{w} :=
  ⟨ULift.up i⟩

private instance instNonemptySplitCounterexample : Nonempty SplitCounterexample.{w} :=
  ⟨SplitCounterexample.ofFin 0⟩

private def splitMatrix (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 1, 3 => true
  | 2, 1 => true
  | 2, 2 => true
  | 3, _ => true
  | _, _ => false

private instance instStructureSplitCounterexample :
    BinRelLang.Structure SplitCounterexample.{w} where
  funMap f := isEmptyElim f
  RelMap {n} R x :=
    match n, R with
    | 2, .rel => splitMatrix (x 0).val.down (x 1).val.down = true

private lemma splitCounterexample_binRelAt (x y : SplitCounterexample.{w}) :
    binRelAt SplitCounterexample.{w} x y ↔ splitMatrix x.val.down y.val.down = true := by rfl

private lemma splitCounterexample_rowLabel (x : SplitCounterexample.{w}) :
    rowLabel x =
      match x.val.down.1 with
      | 0 => .zt
      | 1 => .mt
      | 2 => .mt
      | _ => .ot := by
  rcases x with ⟨⟨⟨i, hi⟩⟩⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · change rowLabel _ = .zt
    rw [rowLabel_eq_iff, hasRowLabel_zt]
    rintro ⟨⟨⟨j, hj⟩⟩⟩
    simp [splitCounterexample_binRelAt, splitMatrix]
  · change rowLabel _ = .mt
    rw [rowLabel_eq_iff, hasRowLabel_mt]
    refine ⟨⟨SplitCounterexample.ofFin 3, ?_⟩, ⟨SplitCounterexample.ofFin 0, ?_⟩⟩ <;>
      simp [splitCounterexample_binRelAt, SplitCounterexample.ofFin, splitMatrix]
  · change rowLabel _ = .mt
    rw [rowLabel_eq_iff, hasRowLabel_mt]
    refine ⟨⟨SplitCounterexample.ofFin 1, ?_⟩, ⟨SplitCounterexample.ofFin 0, ?_⟩⟩ <;>
      simp [splitCounterexample_binRelAt, SplitCounterexample.ofFin, splitMatrix]
  · change rowLabel _ = .ot
    rw [rowLabel_eq_iff, hasRowLabel_ot]
    rintro ⟨⟨⟨j, hj⟩⟩⟩
    simp [splitCounterexample_binRelAt, splitMatrix]

private def splitSub : BinRelLang.Substructure SplitCounterexample.{w} where
  carrier := {x | x.val.down.1 < 3}
  fun_mem f := isEmptyElim f

private instance instNonemptySplitSub : Nonempty splitSub.{w} :=
  ⟨⟨SplitCounterexample.ofFin 0, show (0 : Fin 4).1 < 3 from by decide⟩⟩

private lemma splitSub_rowLabel (x : splitSub.{w}) :
    rowLabel x =
      match x.1.val.down.1 with
      | 0 => .zt
      | 1 => .zt
      | _ => .mt := by
  rcases x with ⟨⟨⟨⟨i, hi⟩⟩⟩, hsub⟩
  have hsubNat : i < 3 := hsub
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · change rowLabel _ = .zt
    rw [rowLabel_eq_iff, hasRowLabel_zt]
    rintro ⟨⟨⟨⟨j, hj⟩⟩⟩, _⟩
    simp [binRelAt_subtype, splitCounterexample_binRelAt, splitMatrix]
  · change rowLabel _ = .zt
    rw [rowLabel_eq_iff, hasRowLabel_zt]
    rintro ⟨⟨⟨⟨j, hj⟩⟩⟩, hjSub⟩
    have hjNat : j < 3 := hjSub
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [binRelAt_subtype, splitCounterexample_binRelAt, splitMatrix]
  · change rowLabel _ = .mt
    rw [rowLabel_eq_iff, hasRowLabel_mt]
    refine ⟨⟨⟨SplitCounterexample.ofFin 1, show (1 : Fin 4).1 < 3 from by decide⟩, ?_⟩,
        ⟨⟨SplitCounterexample.ofFin 0, show (0 : Fin 4).1 < 3 from by decide⟩, ?_⟩⟩ <;>
      simp [binRelAt_subtype, splitCounterexample_binRelAt, SplitCounterexample.ofFin, splitMatrix]

/-- The `Split` disjunct alone is not preserved under extensions. -/
theorem split_not_preservedUnderExt : ¬ splitSentence.PreservedUnderExt.{0, 0, w} := by
  rw [FlutedFormula.preservedUnderExt_iff]
  intro hPres
  have hSub : splitSentence.RealizeStruct splitSub.{w} := by
    rw [splitSentence_realizeStruct_iff]
    refine ⟨⟨SplitCounterexample.ofFin 2, show (2 : Fin 4).1 < 3 from by decide⟩, .zt, ?_, ?_⟩
    · refine ⟨⟨SplitCounterexample.ofFin 0, show (0 : Fin 4).1 < 3 from by decide⟩, ?_, ?_⟩
      · exact splitSub_rowLabel
          ⟨SplitCounterexample.ofFin 0, show (0 : Fin 4).1 < 3 from by decide⟩
      · simp [binRelAt_subtype, splitCounterexample_binRelAt,
          SplitCounterexample.ofFin, splitMatrix]
    · refine ⟨⟨SplitCounterexample.ofFin 1, show (1 : Fin 4).1 < 3 from by decide⟩, ?_, ?_⟩
      · exact splitSub_rowLabel
          ⟨SplitCounterexample.ofFin 1, show (1 : Fin 4).1 < 3 from by decide⟩
      · simp [binRelAt_subtype, splitCounterexample_binRelAt,
          SplitCounterexample.ofFin, splitMatrix]
  have hFull : splitSentence.RealizeStruct SplitCounterexample.{w} := hPres splitSub.{w} hSub
  rw [splitSentence_realizeStruct_iff] at hFull
  obtain ⟨c, T, ⟨d₀, hT₀, hR₀⟩, ⟨d₁, hT₁, hR₁⟩⟩ := hFull
  have hL : rowLabel d₀ = rowLabel d₁ := hT₀.trans hT₁.symm
  rw [splitCounterexample_rowLabel, splitCounterexample_rowLabel] at hL
  rcases c with ⟨⟨⟨ic, hic⟩⟩⟩
  rcases d₀ with ⟨⟨⟨i₀, hi₀⟩⟩⟩
  rcases d₁ with ⟨⟨⟨i₁, hi₁⟩⟩⟩
  simp only [splitCounterexample_binRelAt] at hR₀ hR₁
  rcases (by omega : ic = 0 ∨ ic = 1 ∨ ic = 2 ∨ ic = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3) with rfl | rfl | rfl | rfl <;>
    simp_all [splitMatrix]

/-! ### Label-Matrix Characterization and Extension Preservation -/

private theorem label_matrix_iff_total (C : Type w) [BinRelLang.Structure C] [Nonempty C] :
    ¬ phiSentence.RealizeStruct C ↔
      ∃ μ : RowLabel → RowLabel → Bool,
        ∀ c d : C, binRelAt C c d ↔ μ (rowLabel c) (rowLabel d) = true := by
  constructor
  · intro hNotPhi
    rw [phiSentence_def, FlutedFormula.realizeStruct_or] at hNotPhi
    have hNotSplit : ¬ splitSentence.RealizeStruct C := fun h ↦ hNotPhi (Or.inl h)
    have hNotDiv : ¬ diverseSentence.RealizeStruct C := fun h ↦ hNotPhi (Or.inr h)
    have hTarget : ∀ c d₁ d₂ : C, rowLabel d₁ = rowLabel d₂ →
        (binRelAt C c d₁ ↔ binRelAt C c d₂) := by
      intro c d₁ d₂ hEq
      by_contra hDiff
      have hBoth : (false, rowLabel d₁) ∈ rowProfile c ∧
          (true, rowLabel d₁) ∈ rowProfile c := by
        by_cases h1 : binRelAt C c d₁
        · have h2 : ¬ binRelAt C c d₂ := fun h2 ↦ hDiff (iff_of_true h1 h2)
          exact ⟨⟨d₂, hEq.symm, by simp [h2]⟩, ⟨d₁, rfl, by simp [h1]⟩⟩
        · have h2 : binRelAt C c d₂ := by_contra fun h2 ↦ hDiff (iff_of_false h1 h2)
          exact ⟨⟨d₁, rfl, by simp [h1]⟩, ⟨d₂, hEq.symm, by simp [h2]⟩⟩
      exact hNotSplit (splitSentence_realizeStruct_iff.2 ⟨c, rowLabel d₁, hBoth⟩)
    have hSource : ∀ c₁ c₂ d : C, rowLabel c₁ = rowLabel c₂ →
        (binRelAt C c₁ d ↔ binRelAt C c₂ d) := by
      intro c₁ c₂ d hEq
      cases hLab : rowLabel c₁ with
      | zt =>
          have h1 := (rowLabel_eq_iff c₁ .zt).1 hLab
          have h2 := (rowLabel_eq_iff c₂ .zt).1 (hEq.symm.trans hLab)
          exact iff_of_false ((hasRowLabel_zt c₁).1 h1 d) ((hasRowLabel_zt c₂).1 h2 d)
      | ot =>
          have h1 := (rowLabel_eq_iff c₁ .ot).1 hLab
          have h2 := (rowLabel_eq_iff c₂ .ot).1 (hEq.symm.trans hLab)
          exact iff_of_true ((hasRowLabel_ot c₁).1 h1 d) ((hasRowLabel_ot c₂).1 h2 d)
      | mt =>
          have hLab₂ : rowLabel c₂ = .mt := hEq.symm.trans hLab
          have hProf : ∀ ε T, (ε, T) ∈ rowProfile c₁ ↔ (ε, T) ∈ rowProfile c₂ := by
            intro ε T
            constructor
            · intro h1
              by_contra h2
              exact hNotDiv (diverseSentence_realizeStruct_iff.2
                ⟨ε, T, c₁, c₂, hLab, hLab₂, h1, h2⟩)
            · intro h2
              by_contra h1
              exact hNotDiv (diverseSentence_realizeStruct_iff.2
                ⟨ε, T, c₂, c₁, hLab₂, hLab, h2, h1⟩)
          constructor
          · intro hc₁
            have hmem : (true, rowLabel d) ∈ rowProfile c₂ :=
              (hProf true (rowLabel d)).1 ⟨d, rfl, by simp [hc₁]⟩
            obtain ⟨d', hd', hc₂⟩ := hmem
            exact (hTarget c₂ d' d hd').1 (hc₂.2 rfl)
          · intro hc₂
            have hmem : (true, rowLabel d) ∈ rowProfile c₁ :=
              (hProf true (rowLabel d)).2 ⟨d, rfl, by simp [hc₂]⟩
            obtain ⟨d', hd', hc₁⟩ := hmem
            exact (hTarget c₁ d' d hd').1 (hc₁.2 rfl)
    classical
    refine ⟨fun S T ↦
      if hS : ∃ c : C, rowLabel c = S then
        if hT : ∃ d : C, rowLabel d = T then
          decide (binRelAt C hS.choose hT.choose)
        else false
      else false, ?_⟩
    intro c d
    have hSc : ∃ x : C, rowLabel x = rowLabel c := ⟨c, rfl⟩
    have hTd : ∃ y : C, rowLabel y = rowLabel d := ⟨d, rfl⟩
    dsimp only
    split_ifs
    simp only [decide_eq_true_eq]
    exact (hSource c hSc.choose d hSc.choose_spec.symm).trans
      (hTarget hSc.choose d hTd.choose hTd.choose_spec.symm)
  · rintro ⟨μ, hμ⟩ hPhi
    rw [phiSentence_def, FlutedFormula.realizeStruct_or] at hPhi
    rcases hPhi with hSplit | hDiv
    · obtain ⟨c, T, ⟨d₀, hT₀, hR₀⟩, ⟨d₁, hT₁, hR₁⟩⟩ :=
        splitSentence_realizeStruct_iff.1 hSplit
      have hd₀ : ¬ binRelAt C c d₀ := fun h ↦ Bool.false_ne_true (hR₀.1 h)
      have hd₁ : binRelAt C c d₁ := hR₁.2 rfl
      rw [hμ, hT₀] at hd₀
      rw [hμ, hT₁] at hd₁
      exact hd₀ hd₁
    · obtain ⟨ε, T, c₁, c₂, hLab₁, hLab₂, h1, h2⟩ :=
        diverseSentence_realizeStruct_iff.1 hDiv
      obtain ⟨d, hTd, hRel⟩ := h1
      apply h2
      refine ⟨d, hTd, ?_⟩
      have hEquiv : binRelAt C c₂ d ↔ binRelAt C c₁ d := by
        rw [hμ, hμ, hLab₁, hLab₂]
      exact hEquiv.trans hRel

/-- Label-matrix characterization of `¬Φ` (`lem:label-matrix`, `eq:label-matrix`). -/
theorem label_matrix_iff (C : Type w) [BinRelLang.Structure C] [Nonempty C] :
    ¬ phiSentence.RealizeStruct C ↔
      ∃ μ : {T // T ∈ Set.range (rowLabel (C := C))} →
          {T // T ∈ Set.range (rowLabel (C := C))} → Bool,
        ∀ c d : C, binRelAt C c d ↔
          μ ⟨rowLabel c, ⟨c, rfl⟩⟩ ⟨rowLabel d, ⟨d, rfl⟩⟩ = true := by
  rw [label_matrix_iff_total]
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨fun S T ↦ μ S.1 T.1, fun c d ↦ hμ c d⟩
  · rintro ⟨μ, hμ⟩
    classical
    refine ⟨fun S T ↦
      if hS : S ∈ Set.range (rowLabel (C := C)) then
        if hT : T ∈ Set.range (rowLabel (C := C)) then
          μ ⟨S, hS⟩ ⟨T, hT⟩
        else false
      else false, ?_⟩
    intro c d
    have hc : rowLabel c ∈ Set.range (rowLabel (C := C)) := ⟨c, rfl⟩
    have hd : rowLabel d ∈ Set.range (rowLabel (C := C)) := ⟨d, rfl⟩
    dsimp only
    split_ifs
    exact hμ c d

/-- The class of structures satisfying `¬Φ` is closed under induced substructures
(`lem:hereditary`). -/
theorem not_phi_hereditary {D : Type w} [BinRelLang.Structure D] [Nonempty D]
    (S : BinRelLang.Substructure D) [Nonempty S]
    (hD : ¬ phiSentence.RealizeStruct D) :
    ¬ phiSentence.RealizeStruct S := by
  obtain ⟨μD, hμD⟩ := (label_matrix_iff_total D).1 hD
  have hZ : ∀ c : S, rowLabel (c : D) = .zt → rowLabel c = .zt := by
    intro c hcz
    rw [rowLabel_eq_iff, hasRowLabel_zt]
    intro d
    rw [binRelAt_subtype]
    exact (hasRowLabel_zt (c : D)).1 ((rowLabel_eq_iff (c : D) .zt).1 hcz) (d : D)
  have hO : ∀ c : S, rowLabel (c : D) = .ot → rowLabel c = .ot := by
    intro c hco
    rw [rowLabel_eq_iff, hasRowLabel_ot]
    intro d
    rw [binRelAt_subtype]
    exact (hasRowLabel_ot (c : D)).1 ((rowLabel_eq_iff (c : D) .ot).1 hco) (d : D)
  have hMEq : ∀ c c' : S, rowLabel (c : D) = .mt → rowLabel (c' : D) = .mt →
      rowLabel c = rowLabel c' := by
    intro c c' hc hc'
    have hSameRow : ∀ d : S, binRelAt S c d ↔ binRelAt S c' d := by
      intro d
      rw [binRelAt_subtype, binRelAt_subtype, hμD, hμD, hc, hc']
    cases hLab : rowLabel c' with
    | zt =>
        rw [rowLabel_eq_iff, hasRowLabel_zt]
        have hc'z := (hasRowLabel_zt c').1 ((rowLabel_eq_iff c' .zt).1 hLab)
        intro d
        rw [hSameRow d]
        exact hc'z d
    | ot =>
        rw [rowLabel_eq_iff, hasRowLabel_ot]
        have hc'o := (hasRowLabel_ot c').1 ((rowLabel_eq_iff c' .ot).1 hLab)
        intro d
        rw [hSameRow d]
        exact hc'o d
    | mt =>
        rw [rowLabel_eq_iff, hasRowLabel_mt]
        obtain ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ :=
          (hasRowLabel_mt c').1 ((rowLabel_eq_iff c' .mt).1 hLab)
        exact ⟨⟨d₁, (hSameRow d₁).2 hd₁⟩, ⟨d₂, mt (hSameRow d₂).1 hd₂⟩⟩
  rw [label_matrix_iff_total]
  by_cases hM : ∃ c₀ : S, rowLabel (c₀ : D) = .mt ∧ rowLabel c₀ = .mt
  · obtain ⟨c₀, hD₀, hS₀⟩ := hM
    refine ⟨μD, ?_⟩
    intro c d
    have hLab : ∀ x : S, rowLabel x = rowLabel (x : D) := by
      intro x
      cases hx : rowLabel (x : D) with
      | zt => exact hZ x hx
      | ot => exact hO x hx
      | mt => exact (hMEq x c₀ hx hD₀).trans hS₀
    rw [binRelAt_subtype, hμD (c : D) (d : D), hLab c, hLab d]
  · refine ⟨fun U _ ↦ match U with | .ot => true | _ => false, ?_⟩
    intro c d
    have hNotM : rowLabel c ≠ .mt := by
      cases hx : rowLabel (c : D) with
      | zt => rw [hZ c hx]; decide
      | ot => rw [hO c hx]; decide
      | mt => exact fun hcm ↦ hM ⟨c, hx, hcm⟩
    cases hc : rowLabel c with
    | zt =>
        have hRel := (hasRowLabel_zt c).1 ((rowLabel_eq_iff c .zt).1 hc) d
        simp [hRel]
    | ot =>
        have hRel := (hasRowLabel_ot c).1 ((rowLabel_eq_iff c .ot).1 hc) d
        simp [hRel]
    | mt => exact (hNotM hc).elim

/-- The sentence `Φ` is preserved under extensions (`thm:extension-preserved`). -/
theorem phi_extension_preserved : phiSentence.PreservedUnderExt.{0, 0, w} := by
  rw [FlutedFormula.preservedUnderExt_iff]
  intro B _ _ S _ hS
  by_contra hB
  exact not_phi_hereditary S hB hS

/-- The sentence `Φ` is preserved under extensions over finite structures. -/
theorem phi_fin_extension_preserved : phiSentence.FinPreservedUnderExt.{0, 0, w} := by
  rw [FlutedFormula.finPreservedUnderExt_iff]
  intro B _ _ _ S _ hS
  exact (FlutedFormula.preservedUnderExt_iff.1 phi_extension_preserved) S hS

/-! ### Separating Structures `A` and `B` (`lem:Phi-values`) -/

/-- Underlying 3-element domain `{p, q, r}` for the separating structure `A`. -/
inductive SepAElem
  | p
  | q
  | r
  deriving DecidableEq

instance instFintypeSepAElem : Fintype SepAElem :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => .p | 1 => .q | 2 => .r
      invFun := fun | .p => 0 | .q => 1 | .r => 2
      left_inv := fun | 0 => rfl | 1 => rfl | 2 => rfl
      right_inv := fun | .p => rfl | .q => rfl | .r => rfl }

/-- Underlying 2-element domain `{u, v}` for the separating structure `B`. -/
inductive SepBElem
  | u
  | v
  deriving DecidableEq

instance instFintypeSepBElem : Fintype SepBElem :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun | 0 => .u | 1 => .v
      invFun := fun | .u => 0 | .v => 1
      left_inv := fun | 0 => rfl | 1 => rfl
      right_inv := fun | .u => rfl | .v => rfl }

/-- Universe-lifted separating structure `A` with domain `{p, q, r}` and `R^A = {(p, q)}`. -/
structure SepA : Type w where
  /-- Lifted element of `SepAElem`. -/
  up : ULift.{w} SepAElem
  deriving DecidableEq

/-- Universe-lifted separating structure `B` with domain `{u, v}` and `R^B = {(u, v)}`. -/
structure SepB : Type w where
  /-- Lifted element of `SepBElem`. -/
  up : ULift.{w} SepBElem
  deriving DecidableEq

/-- Underlying element of `SepA` in `{p, q, r}`. -/
def SepA.elem (x : SepA.{w}) : SepAElem := x.up.down

/-- Constructor of `SepA` from `SepAElem`. -/
def SepA.ofElem (e : SepAElem) : SepA.{w} := ⟨ULift.up e⟩

/-- Underlying element of `SepB` in `{u, v}`. -/
def SepB.elem (x : SepB.{w}) : SepBElem := x.up.down

/-- Constructor of `SepB` from `SepBElem`. -/
def SepB.ofElem (e : SepBElem) : SepB.{w} := ⟨ULift.up e⟩

@[simp]
theorem SepA.elem_ofElem (e : SepAElem) : (SepA.ofElem.{w} e).elem = e := by rfl

@[simp]
theorem SepA.ofElem_elem (x : SepA.{w}) : SepA.ofElem x.elem = x := by
  cases x
  rfl

@[simp]
theorem SepB.elem_ofElem (e : SepBElem) : (SepB.ofElem.{w} e).elem = e := by rfl

@[simp]
theorem SepB.ofElem_elem (x : SepB.{w}) : SepB.ofElem x.elem = x := by
  cases x
  rfl

instance instFiniteSepA : Finite SepA.{w} :=
  Finite.of_equiv SepAElem
    { toFun := SepA.ofElem
      invFun := SepA.elem
      left_inv := fun _ ↦ rfl
      right_inv := SepA.ofElem_elem }

instance instFiniteSepB : Finite SepB.{w} :=
  Finite.of_equiv SepBElem
    { toFun := SepB.ofElem
      invFun := SepB.elem
      left_inv := fun _ ↦ rfl
      right_inv := SepB.ofElem_elem }

instance instNonemptySepA : Nonempty SepA.{w} :=
  ⟨SepA.ofElem .p⟩

instance instNonemptySepB : Nonempty SepB.{w} :=
  ⟨SepB.ofElem .u⟩

instance instStructureSepA : BinRelLang.Structure SepA.{w} where
  funMap f := isEmptyElim f
  RelMap {n} R x :=
    match n, R with
    | 2, .rel => (x 0).elem = .p ∧ (x 1).elem = .q

instance instStructureSepB : BinRelLang.Structure SepB.{w} where
  funMap f := isEmptyElim f
  RelMap {n} R x :=
    match n, R with
    | 2, .rel => (x 0).elem = .u ∧ (x 1).elem = .v

@[simp]
theorem sepA_binRelAt_iff (x y : SepA.{w}) :
    binRelAt SepA.{w} x y ↔ x.elem = .p ∧ y.elem = .q := by rfl

@[simp]
theorem sepB_binRelAt_iff (x y : SepB.{w}) :
    binRelAt SepB.{w} x y ↔ x.elem = .u ∧ y.elem = .v := by rfl

private lemma sepA_rowLabel (x : SepA.{w}) :
    rowLabel x = match x.elem with | .p => .mt | .q => .zt | .r => .zt := by
  cases hx : x.elem
  · rw [rowLabel_eq_iff, hasRowLabel_mt]
    refine ⟨⟨SepA.ofElem .q, ?_⟩, ⟨SepA.ofElem .p, ?_⟩⟩ <;> simp [hx]
  · rw [rowLabel_eq_iff, hasRowLabel_zt]
    intro d
    simp [hx]
  · rw [rowLabel_eq_iff, hasRowLabel_zt]
    intro d
    simp [hx]

private lemma sepB_rowLabel (x : SepB.{w}) :
    rowLabel x = match x.elem with | .u => .mt | .v => .zt := by
  cases hx : x.elem
  · rw [rowLabel_eq_iff, hasRowLabel_mt]
    refine ⟨⟨SepB.ofElem .v, ?_⟩, ⟨SepB.ofElem .u, ?_⟩⟩ <;> simp [hx]
  · rw [rowLabel_eq_iff, hasRowLabel_zt]
    intro d
    simp [hx]

/-- The structure `SepA` satisfies `Φ` (`lem:Phi-values`). -/
theorem sepA_realize_phi : phiSentence.RealizeStruct SepA.{w} := by
  rw [phiSentence_def, FlutedFormula.realizeStruct_or]
  refine Or.inl ?_
  rw [splitSentence_realizeStruct_iff]
  refine ⟨SepA.ofElem .p, .zt, ?_, ?_⟩
  · refine ⟨SepA.ofElem .r, ?_, ?_⟩
    · simp [sepA_rowLabel]
    · simp
  · refine ⟨SepA.ofElem .q, ?_, ?_⟩
    · simp [sepA_rowLabel]
    · simp

/-- The structure `SepB` does not satisfy `Φ` (`lem:Phi-values`). -/
theorem sepB_not_realize_phi : ¬ phiSentence.RealizeStruct SepB.{w} := by
  rw [label_matrix_iff_total]
  refine ⟨fun S T ↦ match S, T with | .mt, .zt => true | _, _ => false, ?_⟩
  intro c d
  rw [sepB_binRelAt_iff, sepB_rowLabel c, sepB_rowLabel d]
  cases c.elem <;> cases d.elem <;> simp

/-! ### Transition Table and Concrete Simulation (`lem:transition`, `lem:concrete-simulation`) -/

/-- The invariant relation `S = {(p, u), (q, u), (r, u), (q, v), (r, v)} ⊆ A × B`. -/
def SepPairS : SepAElem → SepBElem → Prop
  | .p, .u => True
  | .q, .u => True
  | .r, .u => True
  | .q, .v => True
  | .r, .v => True
  | .p, .v => False

@[simp]
theorem sepPairS_iff (a : SepAElem) (b : SepBElem) :
    SepPairS a b ↔ ¬ (a = .p ∧ b = .v) := by
  cases a <;> cases b <;> simp [SepPairS]

/-- Initial move map `ι : A → B` sending `p ↦ u` and `q, r ↦ v`. -/
def sepInit : SepAElem → SepBElem
  | .p => .u
  | .q => .v
  | .r => .v

theorem sepInit_mem_sepPairS (a : SepAElem) : SepPairS a (sepInit a) := by
  cases a <;> simp [sepInit]

/-- History-dependent transition table `δ((a, b), a')` (`eq:transition-table`). -/
def sepTrans : SepAElem → SepBElem → SepAElem → SepBElem
  | .p, .u, .p => .u
  | .p, .u, .q => .v
  | .p, .u, .r => .u
  | .q, .u, _ => .u
  | .r, .u, _ => .u
  | .q, .v, .p => .u
  | .q, .v, .q => .v
  | .q, .v, .r => .v
  | .r, .v, .p => .u
  | .r, .v, .q => .v
  | .r, .v, .r => .v
  | .p, .v, _ => .u

theorem sepTrans_def (a : SepAElem) (b : SepBElem) (a' : SepAElem) :
    sepTrans a b a' =
      match a, b, a' with
      | .p, .u, .p => .u
      | .p, .u, .q => .v
      | .p, .u, .r => .u
      | .q, .u, _ => .u
      | .r, .u, _ => .u
      | .q, .v, .p => .u
      | .q, .v, .q => .v
      | .q, .v, .r => .v
      | .r, .v, .p => .u
      | .r, .v, .q => .v
      | .r, .v, .r => .v
      | .p, .v, _ => .u := by rfl

/-- Closure in `S` and single-step edge matching for `sepTrans` (`lem:transition`,
`eq:edge-match`). -/
theorem sep_transition_ok (a : SepAElem) (b : SepBElem) (a' : SepAElem)
    (hab : SepPairS a b) :
    SepPairS a' (sepTrans a b a') ∧ ((a = .p ∧ a' = .q) ↔ (b = .u ∧ sepTrans a b a' = .v)) := by
  cases a <;> cases b <;> cases a' <;> simp_all [SepPairS, sepTrans]

/-- Tuple relation `Z` on equal-length histories in `SepA` and `SepB`. -/
def sepSimRel (m : ℕ) (a : Fin m → SepA.{w}) (b : Fin m → SepB.{w}) : Prop :=
  (∀ i : Fin m, SepPairS (a i).elem (b i).elem) ∧
  (∀ (i : ℕ) (hi : i + 1 < m),
    binRelAt SepA.{w} (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩) ↔
      binRelAt SepB.{w} (b ⟨i, by omega⟩) (b ⟨i + 1, hi⟩))

theorem sepSimRel_def (m : ℕ) (a : Fin m → SepA.{w}) (b : Fin m → SepB.{w}) :
    sepSimRel m a b =
      ((∀ i : Fin m, SepPairS (a i).elem (b i).elem) ∧
      (∀ (i : ℕ) (hi : i + 1 < m),
        binRelAt SepA.{w} (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩) ↔
          binRelAt SepB.{w} (b ⟨i, by omega⟩) (b ⟨i + 1, hi⟩))) := by rfl

private lemma suffixTuple_two_eq {C : Type w} {m : ℕ} (hm : 2 ≤ m) (x : Fin m → C) :
    suffixTuple hm x = ![x ⟨m - 2, by omega⟩, x ⟨m - 2 + 1, by omega⟩] := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | i
  · rw [suffixTuple_apply]
    rfl
  · rw [suffixTuple_apply]
    rfl
  · omega

/-- The constant sequence `Z_j := sepSimRel` (`0 ≤ j ≤ k`) forms a rank-`k` fluted simulation
from `SepA` to `SepB` (`lem:concrete-simulation`). -/
def sepSim (k : ℕ) : RankSimulation BinRelLang SepA.{w} SepB.{w} k where
  rel _ m a b := sepSimRel m a b
  nonempty_top := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ hi ↦ by omega⟩
  atomic_harmony _ m a b hab {r} hr R := by
    cases r with
    | zero => exact PEmpty.elim R
    | succ r' =>
        cases r' with
        | zero => exact PEmpty.elim R
        | succ r'' =>
            cases r'' with
            | zero =>
                cases R
                change Structure.RelMap binRelSym (suffixTuple hr a) ↔
                  Structure.RelMap binRelSym (suffixTuple hr b)
                rw [suffixTuple_two_eq hr a, suffixTuple_two_eq hr b,
                  ← binRelAt_iff SepA.{w}, ← binRelAt_iff SepB.{w}]
                exact hab.2 (m - 2) (by omega)
            | succ _ => exact PEmpty.elim R
  forth j hj m a b hab a' := by
    cases m with
    | zero =>
        refine ⟨SepB.ofElem (sepInit a'.elem), ?_, fun _ hi ↦ by omega⟩
        intro i
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        have hsnocA : (Fin.snoc a a' : Fin 1 → SepA.{w}) 0 = a' := by
          rw [h0, Fin.snoc_last]
        have hsnocB : (Fin.snoc b (SepB.ofElem (sepInit a'.elem)) : Fin 1 → SepB.{w}) 0 =
            SepB.ofElem (sepInit a'.elem) := by
          rw [h0, Fin.snoc_last]
        rw [hsnocA, hsnocB, SepB.elem_ofElem]
        exact sepInit_mem_sepPairS a'.elem
    | succ n =>
        let lastA := a (Fin.last n)
        let lastB := b (Fin.last n)
        have hLastS : SepPairS lastA.elem lastB.elem := hab.1 (Fin.last n)
        let b' : SepB.{w} := SepB.ofElem (sepTrans lastA.elem lastB.elem a'.elem)
        have hStep := sep_transition_ok lastA.elem lastB.elem a'.elem hLastS
        refine ⟨b', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, SepB.elem_ofElem, b']
            exact hStep.1
          · intro k
            simp only [Fin.snoc_castSucc]
            exact hab.1 k
        · intro i hi
          by_cases hin : i + 1 < n + 1
          · have hi0 : i < n + 1 := by omega
            have ha1 : (Fin.snoc a a' : Fin (n + 2) → SepA.{w}) ⟨i, by omega⟩ = a ⟨i, hi0⟩ := by
              have hidx : (⟨i, by omega⟩ : Fin (n + 2)) = (⟨i, hi0⟩ : Fin (n + 1)).castSucc :=
                rfl
              rw [hidx, Fin.snoc_castSucc]
            have ha2 : (Fin.snoc a a' : Fin (n + 2) → SepA.{w}) ⟨i + 1, hi⟩ =
                a ⟨i + 1, hin⟩ := by
              have hidx : (⟨i + 1, hi⟩ : Fin (n + 2)) =
                  (⟨i + 1, hin⟩ : Fin (n + 1)).castSucc := rfl
              rw [hidx, Fin.snoc_castSucc]
            have hb1 : (Fin.snoc b b' : Fin (n + 2) → SepB.{w}) ⟨i, by omega⟩ = b ⟨i, hi0⟩ := by
              have hidx : (⟨i, by omega⟩ : Fin (n + 2)) = (⟨i, hi0⟩ : Fin (n + 1)).castSucc :=
                rfl
              rw [hidx, Fin.snoc_castSucc]
            have hb2 : (Fin.snoc b b' : Fin (n + 2) → SepB.{w}) ⟨i + 1, hi⟩ =
                b ⟨i + 1, hin⟩ := by
              have hidx : (⟨i + 1, hi⟩ : Fin (n + 2)) =
                  (⟨i + 1, hin⟩ : Fin (n + 1)).castSucc := rfl
              rw [hidx, Fin.snoc_castSucc]
            rw [ha1, ha2, hb1, hb2]
            exact hab.2 i hin
          · have hinEq : i = n := by omega
            have ha1 : (Fin.snoc a a' : Fin (n + 2) → SepA.{w}) ⟨i, by omega⟩ = lastA := by
              have hidx : (⟨i, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc :=
                Fin.ext (by simp [hinEq])
              rw [hidx, Fin.snoc_castSucc]
            have ha2 : (Fin.snoc a a' : Fin (n + 2) → SepA.{w}) ⟨i + 1, hi⟩ = a' := by
              have hidx : (⟨i + 1, hi⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
                Fin.ext (by simp [hinEq])
              rw [hidx, Fin.snoc_last]
            have hb1 : (Fin.snoc b b' : Fin (n + 2) → SepB.{w}) ⟨i, by omega⟩ = lastB := by
              have hidx : (⟨i, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc :=
                Fin.ext (by simp [hinEq])
              rw [hidx, Fin.snoc_castSucc]
            have hb2 : (Fin.snoc b b' : Fin (n + 2) → SepB.{w}) ⟨i + 1, hi⟩ = b' := by
              have hidx : (⟨i + 1, hi⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
                Fin.ext (by simp [hinEq])
              rw [hidx, Fin.snoc_last]
            rw [ha1, ha2, hb1, hb2, sepA_binRelAt_iff, sepB_binRelAt_iff]
            simpa only [SepB.elem_ofElem, b'] using hStep.2

@[simp]
theorem sepSim_rel (k : ℕ) (j : Fin (k + 1)) (m : ℕ)
    (a : Fin m → SepA.{w}) (b : Fin m → SepB.{w}) :
    (sepSim k).rel j m a b ↔ sepSimRel m a b := by rfl

/-- For every `k`, there is a rank-`k` fluted simulation from `SepA` to `SepB`
(`lem:concrete-simulation`). -/
theorem concrete_simulation (k : ℕ) :
    FlutedSimulates (L := BinRelLang) k (A := SepA.{w}) (B := SepB.{w}) Fin.elim0 Fin.elim0 := by
  rw [flutedSimulates_iff]
  exact ⟨sepSim k, fun i ↦ Fin.elim0 i, fun _ hi ↦ by omega⟩

/-! ### Failure of Łoś–Tarski Preservation (`thm:los-tarski-failure`, `cor:finite-los-tarski`) -/

/-- Failure of the Łoś–Tarski theorem in the fluted fragment over all structures
(`thm:los-tarski-failure`). -/
theorem los_tarski_failure :
    phiSentence.quantifierRank = 3 ∧
    phiSentence.PreservedUnderExt.{0, 0, w} ∧
    ¬ ∃ ψ : FlutedSentence BinRelLang, ψ.IsExistential ∧ phiSentence.Equiv.{0, 0, w} ψ := by
  refine ⟨phi_quantifierRank, phi_extension_preserved.{w}, ?_⟩
  rintro ⟨ψ, hEx, hEq⟩
  rw [FlutedFormula.equiv_iff] at hEq
  have hA : ψ.RealizeStruct SepA.{w} := (hEq SepA.{w}).1 sepA_realize_phi.{w}
  have hB : ψ.RealizeStruct SepB.{w} :=
    existential_sentence_transfer (concrete_simulation.{w}) hEx hA
  exact sepB_not_realize_phi.{w} ((hEq SepB.{w}).2 hB)

/-- Failure of the Łoś–Tarski theorem in the fluted fragment over finite structures
(`cor:finite-los-tarski`). -/
theorem finite_los_tarski_failure :
    phiSentence.FinPreservedUnderExt.{0, 0, w} ∧
    ¬ ∃ ψ : FlutedSentence BinRelLang, ψ.IsExistential ∧ phiSentence.FinEquiv.{0, 0, w} ψ := by
  refine ⟨phi_fin_extension_preserved.{w}, ?_⟩
  rintro ⟨ψ, hEx, hEq⟩
  rw [FlutedFormula.finEquiv_iff] at hEq
  have hA : ψ.RealizeStruct SepA.{w} := (hEq SepA.{w}).1 sepA_realize_phi.{w}
  have hB : ψ.RealizeStruct SepB.{w} :=
    existential_sentence_transfer (concrete_simulation.{w}) hEx hA
  exact sepB_not_realize_phi.{w} ((hEq SepB.{w}).2 hB)

end Papers.arxiv_2607_12970
