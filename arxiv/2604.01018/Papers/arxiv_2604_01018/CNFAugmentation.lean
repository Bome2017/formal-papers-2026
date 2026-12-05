module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Papers.arxiv_2604_01018.SACP

/-!
# CNF Boolean Networks and Phenotype Gene Augmentation (`arXiv:2604.01018`)

Formalizes disjunctive CNF clauses (`CNFClause`), CNF-encoded Boolean networks with complementary
positive and negated clause families (`CNFBooleanNetwork`), the auxiliary uncontrollable phenotype
gene construction (`augmentWithPhenGene`), and exact preservation/reflection of feasible and minimal
controls from Section 2.1 of Moon, Lee, and Paulevé, *A Bilevel Integer
Programming Approach for the Synchronous Attractor Control Problem*
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **CNF clauses & evaluation**: `CNFClause`, `CNFClause.equivProd`, `CNFClause.eval`,
  `cnfClause_eval_fin_eq_booleanFunction_evalClause`, `evalCNF`.
- **CNF Boolean networks**: `CNFBooleanNetwork`, `CNFBooleanNetwork.posClauseSet`,
  `CNFBooleanNetwork.negClauseSet`, `CNFBooleanNetwork.toBooleanNetwork`,
  `forall_phenGene_eq_true_iff_forall_phenotype_eq_true`.
- **Phenotype gene augmentation**: `assignmentClause`, `cnfOfBoolFun`, `augmentWithPhenGene`,
  `augmentCtrlEquiv`, `augmentControlEquiv`, `isFeasibleControl_augmentWithPhenGene_iff`,
  `isMinimalControl_augmentWithPhenGene_iff`, `isFeasibleControlInf_augmentWithPhenGene_iff`,
  `isMinimalControlInf_augmentWithPhenGene_iff`, `isMinimalControlInf_augment_figOneMinimalCtrl`.

## Source correspondence

Compiled sections of `ijoc_main.tex` (`arXiv:2604.01018`):

- Section 2.1 (`\label{sec:model}`, lines 882–890): `CNFClause`, `CNFClause.eval`,
  `cnfClause_eval_fin_eq_booleanFunction_evalClause`, `evalCNF`, `CNFBooleanNetwork`,
  `CNFBooleanNetwork.posClauseSet`, `CNFBooleanNetwork.negClauseSet`,
  `CNFBooleanNetwork.toBooleanNetwork`, `forall_phenGene_eq_true_iff_forall_phenotype_eq_true`,
  `augmentWithPhenGene`, `augmentCtrlEquiv`, `augmentControlEquiv`,
  `isFeasibleControl_augmentWithPhenGene_iff`, `isMinimalControl_augmentWithPhenGene_iff`,
  `isFeasibleControlInf_augmentWithPhenGene_iff`, `isMinimalControlInf_augmentWithPhenGene_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

/-! ### CNF Boolean Networks and Phenotype Gene Augmentation -/

section CNFBooleanNetworks

/-- A disjunctive CNF clause over `Gene` with positive literals `pos` and negative literals `neg`.
-/
@[ext]
structure CNFClause (Gene : Type*) where
  /-- Finset of genes occurring positively in the clause. -/
  pos : Finset Gene
  /-- Finset of genes occurring negatively in the clause. -/
  neg : Finset Gene

instance {Gene : Type*} [DecidableEq Gene] : DecidableEq (CNFClause Gene)
  | ⟨p₁, n₁⟩, ⟨p₂, n₂⟩ =>
    if hp : p₁ = p₂ then
      if hn : n₁ = n₂ then isTrue (hp ▸ hn ▸ rfl)
      else isFalse fun h ↦ hn (by cases h; rfl)
    else isFalse fun h ↦ hp (by cases h; rfl)

namespace CNFClause

variable {Gene : Type*}

/-- Canonical equivalence between `CNFClause Gene` and `Finset Gene × Finset Gene`. -/
def equivProd : CNFClause Gene ≃ Finset Gene × Finset Gene where
  toFun c := (c.pos, c.neg)
  invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by cases p; rfl
lemma equivProd_def :
    (equivProd : CNFClause Gene ≃ Finset Gene × Finset Gene) =
      ⟨fun c ↦ (c.pos, c.neg), fun p ↦ ⟨p.1, p.2⟩,
        fun c ↦ by cases c; rfl, fun p ↦ by cases p; rfl⟩ := rfl
@[simp, grind =] lemma equivProd_apply (c : CNFClause Gene) : equivProd c = (c.pos, c.neg) := rfl
@[simp, grind =] lemma equivProd_symm_apply (p : Finset Gene × Finset Gene) :
    (equivProd : CNFClause Gene ≃ Finset Gene × Finset Gene).symm p = ⟨p.1, p.2⟩ := rfl

instance instFintype [Fintype Gene] : Fintype (CNFClause Gene) :=
  Fintype.ofEquiv (Finset Gene × Finset Gene) equivProd.symm

/-- Evaluates a disjunctive clause `c : CNFClause Gene` at Boolean state `x : Gene → Bool`. -/
def eval (c : CNFClause Gene) (x : Gene → Bool) : Bool :=
  decide ((∃ l ∈ c.pos, x l = true) ∨ (∃ l ∈ c.neg, x l = false))
lemma eval_def (c : CNFClause Gene) :
    c.eval = fun x ↦ decide ((∃ l ∈ c.pos, x l = true) ∨ (∃ l ∈ c.neg, x l = false)) := rfl
lemma eval_apply (c : CNFClause Gene) (x : Gene → Bool) :
    c.eval x = decide ((∃ l ∈ c.pos, x l = true) ∨ (∃ l ∈ c.neg, x l = false)) := rfl
@[simp, grind =] lemma eval_eq_true_iff {c : CNFClause Gene} {x : Gene → Bool} :
    c.eval x = true ↔ (∃ l ∈ c.pos, x l = true) ∨ (∃ l ∈ c.neg, x l = false) := decide_eq_true_iff
@[simp, grind =] lemma eval_eq_false_iff {c : CNFClause Gene} {x : Gene → Bool} :
    c.eval x = false ↔ (∀ l ∈ c.pos, x l = false) ∧ (∀ l ∈ c.neg, x l = true) := by
  simp [eval_apply]
@[simp] lemma eval_empty (x : Gene → Bool) :
    (⟨∅, ∅⟩ : CNFClause Gene).eval x = false := by simp

end CNFClause

/-- Bridge to `BooleanFunction.evalClause` on `Gene = Fin n`. -/
theorem cnfClause_eval_fin_eq_booleanFunction_evalClause {n : ℕ}
    (c : CNFClause (Fin n)) (x : Fin n → Bool) :
    c.eval x =
      BooleanFunction.evalClause
        (c.pos.image (fun i ↦ BooleanFunction.Literal.mk i true) ∪
          c.neg.image (fun i ↦ BooleanFunction.Literal.mk i false)) x := by
  apply Bool.eq_iff_iff.mpr
  rw [CNFClause.eval_eq_true_iff, BooleanFunction.evalClause_eq_true_iff]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩)
    · exact ⟨⟨l, true⟩, Or.inl ⟨l, hl, rfl⟩, by simp [hxl]⟩
    · exact ⟨⟨l, false⟩, Or.inr ⟨l, hl, rfl⟩, by simp [hxl]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hx⟩
    · exact Or.inl ⟨a, ha, by simpa using hx⟩
    · exact Or.inr ⟨a, ha, by simpa using hx⟩

/-- Evaluates a finite conjunction `C : Finset (CNFClause Gene)` at Boolean state `x`. -/
def evalCNF {Gene : Type*} (C : Finset (CNFClause Gene)) (x : Gene → Bool) : Bool :=
  decide (∀ c ∈ C, c.eval x = true)

section EvalCNF

variable {Gene : Type*}

lemma evalCNF_def (C : Finset (CNFClause Gene)) :
    evalCNF C = fun x ↦ decide (∀ c ∈ C, c.eval x = true) := rfl
lemma evalCNF_apply (C : Finset (CNFClause Gene)) (x : Gene → Bool) :
    evalCNF C x = decide (∀ c ∈ C, c.eval x = true) := rfl
@[simp, grind =] lemma evalCNF_eq_true_iff {C : Finset (CNFClause Gene)} {x : Gene → Bool} :
    evalCNF C x = true ↔ ∀ c ∈ C, c.eval x = true := decide_eq_true_iff
@[simp, grind =] lemma evalCNF_eq_false_iff {C : Finset (CNFClause Gene)} {x : Gene → Bool} :
    evalCNF C x = false ↔ ∃ c ∈ C, c.eval x = false := by simp [evalCNF_apply]
@[simp] lemma evalCNF_empty (x : Gene → Bool) :
    evalCNF (∅ : Finset (CNFClause Gene)) x = true := by simp
@[simp] lemma evalCNF_singleton (c : CNFClause Gene) (x : Gene → Bool) :
    evalCNF ({c} : Finset (CNFClause Gene)) x = c.eval x := by
  apply Bool.eq_iff_iff.mpr; simp
lemma evalCNF_union [DecidableEq Gene] (C₁ C₂ : Finset (CNFClause Gene)) (x : Gene → Bool) :
    evalCNF (C₁ ∪ C₂) x = (evalCNF C₁ x && evalCNF C₂ x) := by
  apply Bool.eq_iff_iff.mpr; simp [or_imp, forall_and]

end EvalCNF

/-- A synchronous Boolean network given in CNF form, with an uncontrollable auxiliary phenotype gene
`phenGene` and complementary CNF encodings `posClauses` (for $f_i$) and `negClauses` (for
$\neg f_i$). -/
@[ext]
structure CNFBooleanNetwork (Gene : Type*) [DecidableEq Gene] where
  /-- Finset of controllable genes. -/
  ctrl : Finset Gene
  /-- Auxiliary uncontrollable gene whose transition formula equals the phenotype. -/
  phenGene : Gene
  /-- The auxiliary phenotype gene cannot be controlled. -/
  phenGene_not_mem_ctrl : phenGene ∉ ctrl
  /-- Clauses in a CNF encoding of $f_i$ for each gene $i$. -/
  posClauses : Gene → Finset (CNFClause Gene)
  /-- Clauses in a CNF encoding of $\neg f_i$ for each gene $i$. -/
  negClauses : Gene → Finset (CNFClause Gene)
  /-- Complementarity specification: `negClauses i` evaluates to the negation of `posClauses i`. -/
  negClauses_spec : ∀ i x, evalCNF (negClauses i) x = !(evalCNF (posClauses i) x)

namespace CNFBooleanNetwork

variable {Gene : Type*} [DecidableEq Gene]

/-- The union $\mathfrak{C}^1 = \bigcup_{i} C^1_i$ of all positive transition clauses in `N`. -/
def posClauseSet [Fintype Gene] (N : CNFBooleanNetwork Gene) : Finset (CNFClause Gene) :=
  Finset.univ.biUnion N.posClauses
lemma posClauseSet_def [Fintype Gene] (N : CNFBooleanNetwork Gene) :
    N.posClauseSet = Finset.univ.biUnion N.posClauses := rfl
@[simp, grind =] lemma mem_posClauseSet_iff [Fintype Gene]
    {N : CNFBooleanNetwork Gene} {c : CNFClause Gene} :
    c ∈ N.posClauseSet ↔ ∃ i : Gene, c ∈ N.posClauses i := by simp [posClauseSet]

/-- The union $\mathfrak{C}^0 = \bigcup_{i} C^0_i$ of all negated transition clauses in `N`. -/
def negClauseSet [Fintype Gene] (N : CNFBooleanNetwork Gene) : Finset (CNFClause Gene) :=
  Finset.univ.biUnion N.negClauses
lemma negClauseSet_def [Fintype Gene] (N : CNFBooleanNetwork Gene) :
    N.negClauseSet = Finset.univ.biUnion N.negClauses := rfl
@[simp, grind =] lemma mem_negClauseSet_iff [Fintype Gene]
    {N : CNFBooleanNetwork Gene} {c : CNFClause Gene} :
    c ∈ N.negClauseSet ↔ ∃ i : Gene, c ∈ N.negClauses i := by simp [negClauseSet]

/-- The underlying `BooleanNetwork Gene` of `N`. -/
def toBooleanNetwork (N : CNFBooleanNetwork Gene) : BooleanNetwork Gene where
  ctrl := N.ctrl
  update x i := evalCNF (N.posClauses i) x
  phenotype x := evalCNF (N.posClauses N.phenGene) x
lemma toBooleanNetwork_def (N : CNFBooleanNetwork Gene) :
    N.toBooleanNetwork =
      ⟨N.ctrl, fun x i ↦ evalCNF (N.posClauses i) x, fun x ↦ evalCNF (N.posClauses N.phenGene) x⟩ :=
  rfl
lemma toBooleanNetwork_ctrl (N : CNFBooleanNetwork Gene) :
    N.toBooleanNetwork.ctrl = N.ctrl := rfl
@[simp] lemma toBooleanNetwork_update (N : CNFBooleanNetwork Gene) (x : Gene → Bool) (i : Gene) :
    N.toBooleanNetwork.update x i = evalCNF (N.posClauses i) x := rfl
@[simp] lemma toBooleanNetwork_phenotype (N : CNFBooleanNetwork Gene) (x : Gene → Bool) :
    N.toBooleanNetwork.phenotype x = evalCNF (N.posClauses N.phenGene) x := rfl

end CNFBooleanNetwork

/-- On any attractor orbit of `N.toBooleanNetwork.controlledUpdate d`, `y N.phenGene = true` on
all states of the attractor iff `N.toBooleanNetwork.phenotype y = true` on all states of the
attractor. -/
theorem forall_phenGene_eq_true_iff_forall_phenotype_eq_true {Gene : Type*} [DecidableEq Gene]
    (N : CNFBooleanNetwork Gene) (d : {j : Gene // j ∈ N.toBooleanNetwork.ctrl} → Bool → ℝ)
    {x : Gene → Bool}
    (hx : x ∈ Function.periodicPts (N.toBooleanNetwork.controlledUpdate d)) :
    (∀ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x, y N.phenGene = true) ↔
      (∀ y ∈ attractorOrbit (N.toBooleanNetwork.controlledUpdate d) x,
        N.toBooleanNetwork.phenotype y = true) := by
  have hstep : ∀ z : Gene → Bool,
      N.toBooleanNetwork.controlledUpdate d z N.phenGene = N.toBooleanNetwork.phenotype z := by
    intro z
    rw [BooleanNetwork.controlledUpdate_of_not_mem N.phenGene_not_mem_ctrl]
    simp
  constructor
  · intro hy z hz
    rw [← hstep z]
    exact hy _ (attractorOrbit_mapsTo hx hz)
  · intro hp y hy
    obtain ⟨z, hz, rfl⟩ := exists_apply_eq_of_mem_attractorOrbit hx hy
    rw [hstep z]
    exact hp z hz

section AugmentWithPhenGene

variable {Gene₀ : Type*} [Fintype Gene₀] [DecidableEq Gene₀]

/-- Blocking clause on `Option Gene₀` falsified exclusively by states extending `a : Gene₀ → Bool`.
-/
def assignmentClause (a : Gene₀ → Bool) : CNFClause (Option Gene₀) where
  pos := (Finset.univ.filter (fun i : Gene₀ ↦ a i = false)).image Option.some
  neg := (Finset.univ.filter (fun i : Gene₀ ↦ a i = true)).image Option.some

lemma assignmentClause_eval_eq_true_iff (a : Gene₀ → Bool) (x : Option Gene₀ → Bool) :
    (assignmentClause a).eval x = true ↔ (fun i ↦ x (some i)) ≠ a := by
  simp only [assignmentClause, CNFClause.eval_eq_true_iff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_exists_and_eq_and, ne_eq, funext_iff, not_forall]
  constructor
  · rintro (⟨i, hai, hxi⟩ | ⟨i, hai, hxi⟩)
    · exact ⟨i, by rw [hai, hxi]; exact Bool.false_ne_true.symm⟩
    · exact ⟨i, by rw [hai, hxi]; exact Bool.false_ne_true⟩
  · rintro ⟨i, hne⟩
    cases hai : a i <;> cases hxi : x (some i)
    · exfalso; exact hne (hai ▸ hxi)
    · exact Or.inl ⟨i, hai, hxi⟩
    · exact Or.inr ⟨i, hai, hxi⟩
    · exfalso; exact hne (hai ▸ hxi)

/-- Canonical CNF encoding on `Option Gene₀` of `φ : (Gene₀ → Bool) → Bool`. -/
def cnfOfBoolFun (φ : (Gene₀ → Bool) → Bool) : Finset (CNFClause (Option Gene₀)) :=
  (Finset.univ.filter (fun a : Gene₀ → Bool ↦ φ a = false)).image assignmentClause

@[simp]
lemma evalCNF_cnfOfBoolFun (φ : (Gene₀ → Bool) → Bool) (x : Option Gene₀ → Bool) :
    evalCNF (cnfOfBoolFun φ) x = φ (fun i ↦ x (some i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCNF_eq_true_iff, cnfOfBoolFun, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    assignmentClause_eval_eq_true_iff]
  constructor
  · intro h
    cases hφ : φ (fun i ↦ x (some i))
    · exfalso; exact h _ hφ rfl
    · rfl
  · intro h a ha heq
    rw [← heq, h] at ha
    exact Bool.noConfusion ha

/-- Augments `bn : BooleanNetwork Gene₀` with an auxiliary uncontrollable phenotype gene
`none : Option Gene₀` and canonical CNF representations of all transition functions and their
negations. -/
def augmentWithPhenGene (bn : BooleanNetwork Gene₀) : CNFBooleanNetwork (Option Gene₀) where
  ctrl := bn.ctrl.image Option.some
  phenGene := none
  phenGene_not_mem_ctrl := by simp
  posClauses
    | none => cnfOfBoolFun bn.phenotype
    | some i => cnfOfBoolFun (fun a ↦ bn.update a i)
  negClauses
    | none => cnfOfBoolFun (fun a ↦ !(bn.phenotype a))
    | some i => cnfOfBoolFun (fun a ↦ !(bn.update a i))
  negClauses_spec i x := by cases i <;> simp

lemma augmentWithPhenGene_toBooleanNetwork_update (bn : BooleanNetwork Gene₀)
    (x : Option Gene₀ → Bool) (i : Gene₀) :
    (augmentWithPhenGene bn).toBooleanNetwork.update x (some i) = bn.update (x ∘ Option.some) i :=
  evalCNF_cnfOfBoolFun (fun a ↦ bn.update a i) x

lemma augmentWithPhenGene_toBooleanNetwork_phenotype (bn : BooleanNetwork Gene₀)
    (x : Option Gene₀ → Bool) :
    (augmentWithPhenGene bn).toBooleanNetwork.phenotype x = bn.phenotype (x ∘ Option.some) :=
  evalCNF_cnfOfBoolFun bn.phenotype x

lemma augmentWithPhenGene_toBooleanNetwork_ctrl (bn : BooleanNetwork Gene₀) :
    (augmentWithPhenGene bn).toBooleanNetwork.ctrl = bn.ctrl.image Option.some := rfl

/-- Canonical bijection between controllable genes of `bn` and controllable genes of
`(augmentWithPhenGene bn).toBooleanNetwork`. -/
def augmentCtrlEquiv (bn : BooleanNetwork Gene₀) :
    {j : Gene₀ // j ∈ bn.ctrl} ≃
      {j : Option Gene₀ // j ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl} where
  toFun j := ⟨some j.1, Finset.mem_image_of_mem Option.some j.2⟩
  invFun j := match hj : j.1 with
    | some j₀ => ⟨j₀, by
        have hm : some j₀ ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl := hj ▸ j.2
        simpa [augmentWithPhenGene_toBooleanNetwork_ctrl] using hm⟩
    | none => False.elim (by
        have hm : none ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl := hj ▸ j.2
        simp [augmentWithPhenGene_toBooleanNetwork_ctrl] at hm)
  left_inv j := by ext; rfl
  right_inv j := by
    rcases j with ⟨_ | j₀, ho⟩
    · exfalso; simp [augmentWithPhenGene_toBooleanNetwork_ctrl] at ho
    · ext; rfl

@[simp, grind =]
lemma augmentCtrlEquiv_apply (bn : BooleanNetwork Gene₀) (j : {j : Gene₀ // j ∈ bn.ctrl}) :
    (augmentCtrlEquiv bn j).1 = some j.1 := rfl

@[simp, grind =]
lemma augmentCtrlEquiv_symm_apply_some (bn : BooleanNetwork Gene₀) {j : Gene₀}
    (hj : some j ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl) :
    ((augmentCtrlEquiv bn).symm ⟨some j, hj⟩).1 = j := rfl

/-- Canonical bijection between control vectors on `bn` and control vectors on
`(augmentWithPhenGene bn).toBooleanNetwork`. -/
def augmentControlEquiv (bn : BooleanNetwork Gene₀) :
    ({j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) ≃
      ({j : Option Gene₀ // j ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl} → Bool → ℝ) where
  toFun d j k := d ((augmentCtrlEquiv bn).symm j) k
  invFun d' j k := d' (augmentCtrlEquiv bn j) k
  left_inv d := by ext j k; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv d' := by ext j k; dsimp only; rw [Equiv.apply_symm_apply]

lemma augmentControlEquiv_def (bn : BooleanNetwork Gene₀) :
    augmentControlEquiv bn =
      ⟨fun d j k ↦ d ((augmentCtrlEquiv bn).symm j) k,
        fun d' j k ↦ d' (augmentCtrlEquiv bn j) k,
        fun d ↦ by ext j k; dsimp only; rw [Equiv.symm_apply_apply],
        fun d' ↦ by ext j k; dsimp only; rw [Equiv.apply_symm_apply]⟩ := rfl

@[simp, grind =]
lemma augmentControlEquiv_apply (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ)
    (j : {j : Option Gene₀ // j ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl}) (k : Bool) :
    augmentControlEquiv bn d j k = d ((augmentCtrlEquiv bn).symm j) k := rfl

@[simp, grind =]
lemma augmentControlEquiv_symm_apply (bn : BooleanNetwork Gene₀)
    (d' : {j : Option Gene₀ // j ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl} → Bool → ℝ)
    (j : {j : Gene₀ // j ∈ bn.ctrl}) (k : Bool) :
    (augmentControlEquiv bn).symm d' j k = d' (augmentCtrlEquiv bn j) k := rfl

lemma isBinaryControl_augmentControlEquiv_iff (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsBinaryControl (augmentControlEquiv bn d) ↔ IsBinaryControl d := by
  refine ⟨fun h j k ↦ ?_, fun h j k ↦ h ((augmentCtrlEquiv bn).symm j) k⟩
  have hj := h (augmentCtrlEquiv bn j) k
  rwa [augmentControlEquiv_apply, Equiv.symm_apply_apply] at hj

lemma isExclusiveControl_augmentControlEquiv_iff (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsExclusiveControl (augmentControlEquiv bn d) ↔ IsExclusiveControl d := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ h ((augmentCtrlEquiv bn).symm j)⟩
  have hj := h (augmentCtrlEquiv bn j)
  rwa [augmentControlEquiv_apply, augmentControlEquiv_apply, Equiv.symm_apply_apply] at hj

lemma isControl_augmentControlEquiv_iff (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsControl (augmentControlEquiv bn d) ↔ IsControl d := by
  rw [isControl_iff, isControl_iff, isBinaryControl_augmentControlEquiv_iff,
    isExclusiveControl_augmentControlEquiv_iff]

lemma isSubcontrol_augmentControlEquiv_iff (bn : BooleanNetwork Gene₀)
    (d₁ d₂ : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsSubcontrol (augmentControlEquiv bn d₁) (augmentControlEquiv bn d₂) ↔ IsSubcontrol d₁ d₂ := by
  refine ⟨fun h j k ↦ ?_, fun h j k ↦ h ((augmentCtrlEquiv bn).symm j) k⟩
  have hj := h (augmentCtrlEquiv bn j) k
  rwa [augmentControlEquiv_apply, augmentControlEquiv_apply, Equiv.symm_apply_apply] at hj

lemma controlSize_augmentControlEquiv (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    controlSize (augmentControlEquiv bn d) = controlSize d := by
  simp only [controlSize_apply, augmentControlEquiv_apply]
  exact Fintype.sum_equiv (augmentCtrlEquiv bn).symm _ _ fun j ↦ rfl

@[simp]
lemma augmentControlEquiv_zeroControl (bn : BooleanNetwork Gene₀) :
    augmentControlEquiv bn zeroControl = zeroControl := by ext j k; rfl

/-- Semiconjugacy from `(augmentWithPhenGene bn).toBooleanNetwork` to `bn` via `x ↦ x ∘ some`.
-/
lemma semiconj_controlledUpdate_augmentWithPhenGene (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    Function.Semiconj (fun x : Option Gene₀ → Bool ↦ x ∘ Option.some)
      ((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d))
      (bn.controlledUpdate d) := by
  intro x
  ext i
  change (augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d) x
      (some i) = bn.controlledUpdate d (x ∘ Option.some) i
  by_cases hi : i ∈ bn.ctrl
  · have hi' : some i ∈ (augmentWithPhenGene bn).toBooleanNetwork.ctrl :=
      Finset.mem_image_of_mem Option.some hi
    have hsymm : (augmentCtrlEquiv bn).symm ⟨some i, hi'⟩ = ⟨i, hi⟩ :=
      Subtype.ext (augmentCtrlEquiv_symm_apply_some bn hi')
    have hfalse : augmentControlEquiv bn d ⟨some i, hi'⟩ false = d ⟨i, hi⟩ false := by
      rw [augmentControlEquiv_apply, hsymm]
    have htrue : augmentControlEquiv bn d ⟨some i, hi'⟩ true = d ⟨i, hi⟩ true := by
      rw [augmentControlEquiv_apply, hsymm]
    rw [BooleanNetwork.controlledUpdate_def, BooleanNetwork.controlledUpdate_def,
      dite_eq_left_of_eq_true (eq_true hi'), dite_eq_left_of_eq_true (eq_true hi)]
    simp only [htrue, hfalse, augmentWithPhenGene_toBooleanNetwork_update]
  · have hi' : some i ∉ (augmentWithPhenGene bn).toBooleanNetwork.ctrl := by
      rw [augmentWithPhenGene_toBooleanNetwork_ctrl]
      simpa using hi
    rw [BooleanNetwork.controlledUpdate_of_not_mem hi',
      BooleanNetwork.controlledUpdate_of_not_mem hi,
      augmentWithPhenGene_toBooleanNetwork_update]

private lemma controlledUpdate_augmentWithPhenGene_none (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) (x : Option Gene₀ → Bool) :
    (augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d) x none =
      bn.phenotype (x ∘ Option.some) := by
  have hnot : none ∉ (augmentWithPhenGene bn).toBooleanNetwork.ctrl := by
    rw [augmentWithPhenGene_toBooleanNetwork_ctrl]; simp
  rw [BooleanNetwork.controlledUpdate_of_not_mem hnot, CNFBooleanNetwork.toBooleanNetwork_update]
  exact evalCNF_cnfOfBoolFun bn.phenotype x

private lemma iterate_controlledUpdate_augmentWithPhenGene_none (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) (x : Option Gene₀ → Bool) {k : ℕ}
    (hk : 0 < k) :
    (((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate
      (augmentControlEquiv bn d))^[k]) x none =
      bn.phenotype (((bn.controlledUpdate d)^[k - 1]) (x ∘ Option.some)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hiter : (((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate
      (augmentControlEquiv bn d))^[m] x) ∘ Option.some =
      ((bn.controlledUpdate d)^[m]) (x ∘ Option.some) :=
    (semiconj_controlledUpdate_augmentWithPhenGene bn d).iterate_right m x
  rw [Nat.succ_sub_one, Function.iterate_succ_apply',
    controlledUpdate_augmentWithPhenGene_none, hiter]

private lemma minimalPeriod_augmentWithPhenGene_eq (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) {x : Option Gene₀ → Bool}
    (hx : x ∈ Function.periodicPts
      ((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d))) :
    Function.minimalPeriod
        ((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d)) x =
      Function.minimalPeriod (bn.controlledUpdate d) (x ∘ Option.some) := by
  set g' := (augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d)
  set g := bn.controlledUpdate d
  have hsemi := semiconj_controlledUpdate_augmentWithPhenGene bn d
  obtain ⟨n, hn, hper⟩ := hx
  have hy_per : x ∘ Option.some ∈ Function.periodicPts g := ⟨n, hn, hper.map hsemi⟩
  have hp_pos : 0 < Function.minimalPeriod g (x ∘ Option.some) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hy_per
  have hdiv₁ : Function.minimalPeriod g (x ∘ Option.some) ∣ Function.minimalPeriod g' x :=
    ((Function.isPeriodicPt_minimalPeriod g' x).map hsemi).minimalPeriod_dvd
  have hdiv₂ : Function.minimalPeriod g' x ∣ Function.minimalPeriod g (x ∘ Option.some) := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext (_ | i)
    · obtain ⟨q, hq⟩ := (hper.map hsemi).minimalPeriod_dvd
      have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hn.ne' hq
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      have hnone_x : x none =
          bn.phenotype
            ((g^[Function.minimalPeriod g (x ∘ Option.some) - 1]) (x ∘ Option.some)) := by
        calc x none = (g'^[n]) x none := congr_fun hper.eq.symm none
          _ = bn.phenotype ((g^[n - 1]) (x ∘ Option.some)) :=
            iterate_controlledUpdate_augmentWithPhenGene_none bn d x hn
          _ = bn.phenotype
              ((g^[Function.minimalPeriod g (x ∘ Option.some) - 1]) (x ∘ Option.some)) := by
            congr 1
            have hmul : g^[Function.minimalPeriod g (x ∘ Option.some) * Nat.succ q' - 1]
                (x ∘ Option.some) =
                g^[Function.minimalPeriod g (x ∘ Option.some) * q' +
                  (Function.minimalPeriod g (x ∘ Option.some) - 1)] (x ∘ Option.some) := by
              rw [Nat.succ_eq_add_one, mul_add, mul_one, ← Nat.add_sub_assoc hp_pos]
            rw [hq, hmul, add_comm, Function.iterate_add_apply,
              ((Function.isPeriodicPt_minimalPeriod g (x ∘ Option.some)).mul_const q').eq]
      rw [iterate_controlledUpdate_augmentWithPhenGene_none bn d x hp_pos, hnone_x]
    · have hpi := congr_fun (hsemi.iterate_right (Function.minimalPeriod g (x ∘ Option.some)) x) i
      dsimp only [Function.comp_apply] at hpi
      rw [hpi, Function.iterate_minimalPeriod]; rfl
  exact Nat.dvd_antisymm hdiv₂ hdiv₁

private lemma exists_lift_periodicPt_augmentWithPhenGene (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) {y : Gene₀ → Bool}
    (hy : y ∈ Function.periodicPts (bn.controlledUpdate d)) :
    ∃ x : Option Gene₀ → Bool, x ∘ Option.some = y ∧
      x ∈ Function.periodicPts
        ((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate
          (augmentControlEquiv bn d)) := by
  set g := bn.controlledUpdate d
  set p := Function.minimalPeriod g y
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hy
  let x : Option Gene₀ → Bool
    | none => bn.phenotype ((g^[p - 1]) y)
    | some i => y i
  have hxy : x ∘ Option.some = y := rfl
  refine ⟨x, hxy, p, hp_pos, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  ext (_ | i)
  · rw [iterate_controlledUpdate_augmentWithPhenGene_none bn d x hp_pos, hxy]
  · have hpi := congr_fun ((semiconj_controlledUpdate_augmentWithPhenGene bn d).iterate_right p x) i
    dsimp only [Function.comp_apply] at hpi
    rw [hpi, hxy, Function.iterate_minimalPeriod]

/-- `augmentWithPhenGene` preserves and reflects `IsFeasibleControl`. -/
theorem isFeasibleControl_augmentWithPhenGene_iff (bn : BooleanNetwork Gene₀) (Tmax : ℕ)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControl (augmentWithPhenGene bn).toBooleanNetwork Tmax (augmentControlEquiv bn d) ↔
      IsFeasibleControl bn Tmax d := by
  rw [isFeasibleControl_iff, isFeasibleControl_iff, isControl_augmentControlEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h' y hy hper ↦ ?_, fun h x hx hper ↦ ?_⟩
  · obtain ⟨x, rfl, hx⟩ := exists_lift_periodicPt_augmentWithPhenGene bn d hy
    have hper' : Function.minimalPeriod
        ((augmentWithPhenGene bn).toBooleanNetwork.controlledUpdate (augmentControlEquiv bn d))
        x ≤ Tmax := by
      rw [minimalPeriod_augmentWithPhenGene_eq bn d hx]; exact hper
    have hp := h' x hx hper'
    rwa [augmentWithPhenGene_toBooleanNetwork_phenotype] at hp
  · rcases hx with ⟨n, hn, hperx⟩
    have hy : x ∘ Option.some ∈ Function.periodicPts (bn.controlledUpdate d) :=
      ⟨n, hn, hperx.map (semiconj_controlledUpdate_augmentWithPhenGene bn d)⟩
    have hper' : Function.minimalPeriod (bn.controlledUpdate d) (x ∘ Option.some) ≤ Tmax := by
      rwa [← minimalPeriod_augmentWithPhenGene_eq bn d ⟨n, hn, hperx⟩]
    rw [augmentWithPhenGene_toBooleanNetwork_phenotype]
    exact h (x ∘ Option.some) hy hper'

/-- `augmentWithPhenGene` preserves and reflects `IsMinimalControl`. -/
theorem isMinimalControl_augmentWithPhenGene_iff (bn : BooleanNetwork Gene₀) (Tmax : ℕ)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsMinimalControl (augmentWithPhenGene bn).toBooleanNetwork Tmax (augmentControlEquiv bn d) ↔
      IsMinimalControl bn Tmax d := by
  simp only [isMinimalControl_iff, isFeasibleControl_augmentWithPhenGene_iff]
  refine and_congr_right fun _ ↦ ⟨fun h d' hd' hsub ↦ ?_, fun h d' hd' hsub ↦ ?_⟩
  · exact (augmentControlEquiv bn).injective
      (h _ ((isFeasibleControl_augmentWithPhenGene_iff bn Tmax d').mpr hd')
        ((isSubcontrol_augmentControlEquiv_iff bn d' d).mpr hsub))
  · obtain ⟨d₀, rfl⟩ := (augmentControlEquiv bn).surjective d'
    rw [isFeasibleControl_augmentWithPhenGene_iff] at hd'
    rw [isSubcontrol_augmentControlEquiv_iff] at hsub
    rw [h d₀ hd' hsub]

/-- `augmentWithPhenGene` preserves and reflects `IsFeasibleControlInf`. -/
theorem isFeasibleControlInf_augmentWithPhenGene_iff (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsFeasibleControlInf (augmentWithPhenGene bn).toBooleanNetwork (augmentControlEquiv bn d) ↔
      IsFeasibleControlInf bn d := by
  rw [isFeasibleControlInf_iff, isFeasibleControlInf_iff, isControl_augmentControlEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h' y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl, hx⟩ := exists_lift_periodicPt_augmentWithPhenGene bn d hy
    have hp := h' x hx
    rwa [augmentWithPhenGene_toBooleanNetwork_phenotype] at hp
  · obtain ⟨n, hn, hperx⟩ := hx
    have hy : x ∘ Option.some ∈ Function.periodicPts (bn.controlledUpdate d) :=
      ⟨n, hn, hperx.map (semiconj_controlledUpdate_augmentWithPhenGene bn d)⟩
    rw [augmentWithPhenGene_toBooleanNetwork_phenotype]
    exact h (x ∘ Option.some) hy

/-- `augmentWithPhenGene` preserves and reflects `IsMinimalControlInf`. -/
theorem isMinimalControlInf_augmentWithPhenGene_iff (bn : BooleanNetwork Gene₀)
    (d : {j : Gene₀ // j ∈ bn.ctrl} → Bool → ℝ) :
    IsMinimalControlInf (augmentWithPhenGene bn).toBooleanNetwork (augmentControlEquiv bn d) ↔
      IsMinimalControlInf bn d := by
  simp only [isMinimalControlInf_iff, isFeasibleControlInf_augmentWithPhenGene_iff]
  refine and_congr_right fun _ ↦ ⟨fun h d' hd' hsub ↦ ?_, fun h d' hd' hsub ↦ ?_⟩
  · exact (augmentControlEquiv bn).injective
      (h _ ((isFeasibleControlInf_augmentWithPhenGene_iff bn d').mpr hd')
        ((isSubcontrol_augmentControlEquiv_iff bn d' d).mpr hsub))
  · obtain ⟨d₀, rfl⟩ := (augmentControlEquiv bn).surjective d'
    rw [isFeasibleControlInf_augmentWithPhenGene_iff] at hd'
    rw [isSubcontrol_augmentControlEquiv_iff] at hsub
    rw [h d₀ hd' hsub]

end AugmentWithPhenGene

end CNFBooleanNetworks

/-! ### Figure 1 Augmented Minimality Check -/

section Examples

/-- The augmented 3-gene network `augmentWithPhenGene figOneBooleanNetwork` preserves minimality
of `figOneMinimalCtrl`. -/
theorem isMinimalControlInf_augment_figOneMinimalCtrl :
    IsMinimalControlInf (augmentWithPhenGene figOneBooleanNetwork).toBooleanNetwork
      (augmentControlEquiv figOneBooleanNetwork figOneMinimalCtrl) :=
  (isMinimalControlInf_augmentWithPhenGene_iff figOneBooleanNetwork figOneMinimalCtrl).mpr
    isMinimalControlInf_figOneMinimalCtrl

end Examples

end Papers.arxiv_2604_01018
