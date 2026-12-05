module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Huvar, Martin Jonáš, Samuel Pastva,
   "SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology",
   arXiv:2604.07496, https://arxiv.org/abs/2604.07496. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07496.Inference
public import Papers.arxiv_2604_07496.Lazy
public import Papers.arxiv_2604_07496.Quantified

import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Intended-Domain Non-Vacuity Witnesses (`arXiv:2604.07496`)

This module formalizes all concrete mathematical examples from Ondřej Huvar, Martin Jonáš, and
Samuel Pastva, *"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems
Biology"* (`arXiv:2604.07496`), together with joint-hypothesis non-vacuity witnesses on the
intended domain `ℤ`:

- **Example 1 (`ex:running`, Section 3)**, **Example 3 (Section 5.1)**, and **Example 4
  (Section 5.2)**: the LIA formula `(f(c₁, 2) = 4) ∧ (f(c₁ + 5, 0) = c₂) ∧ (g(c₂) < g(4))`
  under both `M` (unsatisfiable) and `M'` (satisfiable), including the explicit non-monotone
  model of `φ^inst_{M'}` proving non-equivalence with `φ^quant_{M'}` (lines 716–720, 749–754)
  and the globally monotonized model `A^↑` (lines 755–770).
- **Figure 1 & Example 2 (`ex:inference-encoding`, Sections 1 & 4)**: the three-gene systems
  biology inference problem (`a`, `b`, `c`) and verification that the admissible update functions
  from Section 1 satisfy all monotonicity, essentiality, fixed-point, and bounded-domain
  `{0, ..., 3}` constraints as well as the corresponding SMT sentences.
- **Joint non-vacuity witness**: demonstrates that all hypotheses of Theorem 1, Theorem 2,
  `SolveEager`, and Algorithm 1 (`SolveLazy`) are jointly inhabited on the non-degenerate LIA
  theory over `ℤ`.
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

/-! ### Running LIA Example (`ex:running`, Sections 3, 5.1, and 5.2) -/

/-- Function symbols for the LIA running example (`ex:running`): integer literals `num z`,
addition `add`, uninterpreted constants `c₁, c₂`, binary uninterpreted function `f`, and unary
uninterpreted function `g`. -/
inductive RunningFunc : ℕ → Type
  | num (z : ℤ) : RunningFunc 0
  | add : RunningFunc 2
  | c₁ : RunningFunc 0
  | c₂ : RunningFunc 0
  | f : RunningFunc 2
  | g : RunningFunc 1

/-- Ordered first-order language for `ex:running`. -/
abbrev runningLang : Language.{0, 0} := ⟨RunningFunc, Language.order.Relations⟩

instance : runningLang.IsOrdered where
  leSymb := orderRel.le

/-- Standard `ℤ`-structure on `runningLang` determined by choices of `c₁, c₂ ∈ ℤ`,
`f : ℤ → ℤ → ℤ`, and `g : ℤ → ℤ`. -/
@[instance_reducible]
def runningIntStructure (c₁ c₂ : ℤ) (fv : ℤ → ℤ → ℤ) (gv : ℤ → ℤ) :
    runningLang.Structure ℤ where
  funMap fn xs :=
    match fn with
    | RunningFunc.num z => z
    | RunningFunc.add => xs 0 + xs 1
    | RunningFunc.c₁ => c₁
    | RunningFunc.c₂ => c₂
    | RunningFunc.f => fv (xs 0) (xs 1)
    | RunningFunc.g => gv (xs 0)
  RelMap R xs :=
    match R with
    | orderRel.le => xs 0 ≤ xs 1

/-- Semantic LIA theory for `ex:running`: structures isomorphic to `(ℤ, +, ≤)` with all integer
numerals interpreted standardly and `c₁, c₂, f, g` completely uninterpreted. -/
def liaRunningTheory : SemTheory.{0, 0, 0} runningLang where
  mem A _ S := ∃ (e : A ≃ ℤ),
    (∀ x : Fin 2 → A, @Structure.RelMap runningLang A S 2 orderRel.le x ↔ e (x 0) ≤ e (x 1)) ∧
    (∀ z : ℤ, @Structure.funMap runningLang A S 0 (RunningFunc.num z) Fin.elim0 = e.symm z) ∧
    (∀ x : Fin 2 → A,
      e (@Structure.funMap runningLang A S 2 RunningFunc.add x) = e (x 0) + e (x 1))
  nonempty :=
    ⟨ℤ, ⟨0⟩, runningIntStructure 0 0 (fun _ _ ↦ 0) (fun _ ↦ 0), Equiv.refl ℤ,
      fun _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem mem_liaRunningTheory_iff {A : Type} [Nonempty A] {S : runningLang.Structure A} :
    liaRunningTheory.mem A S ↔ ∃ (e : A ≃ ℤ),
      (∀ x : Fin 2 → A, @Structure.RelMap runningLang A S 2 orderRel.le x ↔ e (x 0) ≤ e (x 1)) ∧
      (∀ z : ℤ, @Structure.funMap runningLang A S 0 (RunningFunc.num z) Fin.elim0 = e.symm z) ∧
      (∀ x : Fin 2 → A,
        e (@Structure.funMap runningLang A S 2 RunningFunc.add x) = e (x 0) + e (x 1)) :=
  Iff.rfl

private theorem runningIntStructure_mem_lia (c₁ c₂ : ℤ) (fv : ℤ → ℤ → ℤ) (gv : ℤ → ℤ) :
    liaRunningTheory.mem ℤ (runningIntStructure c₁ c₂ fv gv) :=
  mem_liaRunningTheory_iff.mpr ⟨Equiv.refl ℤ, fun _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `liaRunningTheory` is a totally ordered theory. -/
theorem liaRunningTheory_totallyOrdered : IsTotallyOrderedTheory liaRunningTheory := by
  rw [isTotallyOrderedTheory_iff]
  intro A _ S hAS
  rcases mem_liaRunningTheory_iff.mp hAS with ⟨e, hRel, _, _⟩
  let _ : runningLang.Structure A := S
  let _ : LinearOrder A := LinearOrder.lift' e e.injective
  have : runningLang.OrderedStructure A := ⟨fun x ↦ hRel x⟩
  exact Language.model_linearOrder

/-- The finite set `{f, g}` of constrained uninterpreted function symbols in `ex:running`. -/
noncomputable def runningFGSet : Finset (Σ n, runningLang.Functions n) := by
  classical
  exact {⟨2, RunningFunc.f⟩, ⟨1, RunningFunc.g⟩}

/-- The formula `φ ≡ (f(c₁, 2) = 4) ∧ (f(c₁ + 5, 0) = c₂) ∧ (g(c₂) < g(4))` from `ex:running`
(`main.tex:479`). -/
def runningFormula : runningLang.Sentence :=
  let tC1 : runningLang.Term Empty := Term.func RunningFunc.c₁ Fin.elim0
  let tC2 : runningLang.Term Empty := Term.func RunningFunc.c₂ Fin.elim0
  let t0 : runningLang.Term Empty := Term.func (RunningFunc.num 0) Fin.elim0
  let t2 : runningLang.Term Empty := Term.func (RunningFunc.num 2) Fin.elim0
  let t4 : runningLang.Term Empty := Term.func (RunningFunc.num 4) Fin.elim0
  let t5 : runningLang.Term Empty := Term.func (RunningFunc.num 5) Fin.elim0
  let tC1Add5 : runningLang.Term Empty := Term.func RunningFunc.add ![tC1, t5]
  let eq1 : runningLang.Sentence := Term.equal (Term.func RunningFunc.f ![tC1, t2]) t4
  let eq2 : runningLang.Sentence := Term.equal (Term.func RunningFunc.f ![tC1Add5, t0]) tC2
  let lt3 : runningLang.Sentence :=
    Term.lt ((Term.func RunningFunc.g ![tC2]).relabel Sum.inl)
      ((Term.func RunningFunc.g ![t4]).relabel Sum.inl)
  eq1 ⊓ eq2 ⊓ lt3

/-- `runningFormula` is quantifier-free. -/
theorem isQF_runningFormula : runningFormula.IsQF := by
  refine BoundedFormula.IsQF.inf (BoundedFormula.IsQF.inf ?_ ?_) ?_
  · exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
  · exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
  · exact BoundedFormula.IsQF.inf (Relations.isQF leSymb _)
      ((Relations.isQF leSymb _).imp BoundedFormula.IsQF.falsum)

/-- Monotonicity specification `M` from `ex:running` (`main.tex:483–484`):
`M(f) = ({1}, {2})` (0-indexed: `({0}, {1})`) and `M(g) = ({1}, ∅)` (0-indexed: `({0}, ∅)`). -/
def runningSpecM : MonoSpec runningLang where
  spec fn :=
    match fn with
    | RunningFunc.num _ => ArgMonoSpec.empty 0
    | RunningFunc.add => ArgMonoSpec.empty 2
    | RunningFunc.c₁ => ArgMonoSpec.empty 0
    | RunningFunc.c₂ => ArgMonoSpec.empty 0
    | RunningFunc.f => ⟨{0}, {1}⟩
    | RunningFunc.g => ⟨{0}, ∅⟩

/-- Monotonicity specification `M'` from `ex:running` (`main.tex:497`):
`M'(f) = ({1}, ∅)` (0-indexed: `({0}, ∅)`) and `M'(g) = ({1}, ∅)` (0-indexed: `({0}, ∅)`). -/
def runningSpecM' : MonoSpec runningLang where
  spec fn :=
    match fn with
    | RunningFunc.num _ => ArgMonoSpec.empty 0
    | RunningFunc.add => ArgMonoSpec.empty 2
    | RunningFunc.c₁ => ArgMonoSpec.empty 0
    | RunningFunc.c₂ => ArgMonoSpec.empty 0
    | RunningFunc.f => ⟨{0}, ∅⟩
    | RunningFunc.g => ⟨{0}, ∅⟩

theorem runningSpecM_isDisjoint : runningSpecM.IsDisjoint := by
  rw [MonoSpec.isDisjoint_iff]
  intro n fn
  cases fn with
  | num _ => exact ArgMonoSpec.isDisjoint_empty 0
  | add => exact ArgMonoSpec.isDisjoint_empty 2
  | c₁ => exact ArgMonoSpec.isDisjoint_empty 0
  | c₂ => exact ArgMonoSpec.isDisjoint_empty 0
  | f =>
    rw [ArgMonoSpec.isDisjoint_iff]
    change Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    decide
  | g =>
    rw [ArgMonoSpec.isDisjoint_iff]
    exact Finset.disjoint_empty_right _

theorem runningSpecM'_isDisjoint : runningSpecM'.IsDisjoint := by
  rw [MonoSpec.isDisjoint_iff]
  intro n fn
  cases fn with
  | num _ => exact ArgMonoSpec.isDisjoint_empty 0
  | add => exact ArgMonoSpec.isDisjoint_empty 2
  | c₁ => exact ArgMonoSpec.isDisjoint_empty 0
  | c₂ => exact ArgMonoSpec.isDisjoint_empty 0
  | f => rw [ArgMonoSpec.isDisjoint_iff]; exact Finset.disjoint_empty_right _
  | g => rw [ArgMonoSpec.isDisjoint_iff]; exact Finset.disjoint_empty_right _

theorem runningSpecM_support_subset : runningSpecM.support ⊆ (runningFGSet : Set _) := by
  rintro ⟨n, fn⟩ hMem
  rw [MonoSpec.mem_support_iff] at hMem
  cases fn with
  | num _ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | add => exact (ArgMonoSpec.not_isConstrained_empty 2 hMem).elim
  | c₁ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | c₂ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | f => simp [runningFGSet]
  | g => simp [runningFGSet]

theorem runningSpecM'_support_subset : runningSpecM'.support ⊆ (runningFGSet : Set _) := by
  rintro ⟨n, fn⟩ hMem
  rw [MonoSpec.mem_support_iff] at hMem
  cases fn with
  | num _ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | add => exact (ArgMonoSpec.not_isConstrained_empty 2 hMem).elim
  | c₁ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | c₂ => exact (ArgMonoSpec.not_isConstrained_empty 0 hMem).elim
  | f => simp [runningFGSet]
  | g => simp [runningFGSet]

/-- `{f, g}` is jointly uninterpreted in `liaRunningTheory`. -/
theorem liaRunningTheory_uninterpreted_fg :
    IsJointlyUninterpreted liaRunningTheory (runningFGSet : Set _) := by
  rw [isJointlyUninterpreted_iff]
  intro A _ S S' hAg
  rw [agreeOutside_iff] at hAg
  rw [mem_liaRunningTheory_iff, mem_liaRunningTheory_iff]
  have hNotNum : ∀ z : ℤ,
      (⟨0, RunningFunc.num z⟩ : Σ n, runningLang.Functions n) ∉ (runningFGSet : Set _) := by
    intro z h; simp [runningFGSet] at h
  have hNotAdd :
      (⟨2, RunningFunc.add⟩ : Σ n, runningLang.Functions n) ∉ (runningFGSet : Set _) := by
    intro h; simp [runningFGSet] at h
  constructor <;> rintro ⟨e, hRel, hNum, hAdd⟩
  · refine ⟨e, fun x ↦ (hAg.1 orderRel.le x).symm.trans (hRel x), fun z ↦ ?_, fun x ↦ ?_⟩
    · rw [← hAg.2 (RunningFunc.num z) (hNotNum z)]; exact hNum z
    · rw [← hAg.2 RunningFunc.add hNotAdd]; exact hAdd x
  · refine ⟨e, fun x ↦ (hAg.1 orderRel.le x).trans (hRel x), fun z ↦ ?_, fun x ↦ ?_⟩
    · rw [hAg.2 (RunningFunc.num z) (hNotNum z)]; exact hNum z
    · rw [hAg.2 RunningFunc.add hNotAdd]; exact hAdd x

theorem liaRunningTheory_uninterpreted_M :
    IsJointlyUninterpreted liaRunningTheory runningSpecM.support := by
  rw [isJointlyUninterpreted_iff]
  intro A _ S S' hAg
  exact (isJointlyUninterpreted_iff.mp liaRunningTheory_uninterpreted_fg) A S S'
    (agreeOutside_mono runningSpecM_support_subset hAg)

theorem liaRunningTheory_uninterpreted_M' :
    IsJointlyUninterpreted liaRunningTheory runningSpecM'.support := by
  rw [isJointlyUninterpreted_iff]
  intro A _ S S' hAg
  exact (isJointlyUninterpreted_iff.mp liaRunningTheory_uninterpreted_fg) A S S'
    (agreeOutside_mono runningSpecM'_support_subset hAg)

private theorem realize_runningFormula_int (c₁ c₂ : ℤ) (fv : ℤ → ℤ → ℤ) (gv : ℤ → ℤ) :
    @Formula.Realize runningLang ℤ (runningIntStructure c₁ c₂ fv gv) Empty
        runningFormula Empty.elim ↔
      fv c₁ 2 = 4 ∧ fv (c₁ + 5) 0 = c₂ ∧ gv c₂ < gv 4 := by
  let _ : runningLang.Structure ℤ := runningIntStructure c₁ c₂ fv gv
  have hOrdZ : runningLang.OrderedStructure ℤ := ⟨fun _ ↦ Iff.rfl⟩
  simp only [runningFormula, Formula.realize_inf, Formula.realize_equal, and_assoc]
  have hLt : @Formula.Realize runningLang ℤ (runningIntStructure c₁ c₂ fv gv) Empty
      (Term.lt
        ((Term.func RunningFunc.g ![Term.func RunningFunc.c₂ Fin.elim0]).relabel Sum.inl)
        ((Term.func RunningFunc.g ![Term.func (RunningFunc.num 4) Fin.elim0]).relabel Sum.inl))
      Empty.elim ↔ gv c₂ < gv 4 := by
    rw [← Formula.boundedFormula_realize_eq_realize _ Empty.elim Fin.elim0,
        Term.realize_lt, Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl]
    rfl
  rw [hLt]
  rfl

/-- **Example 1 (`ex:running`, Part 1, `main.tex:488–493`)**:
`φ` is NOT `(LIA, M)`-satisfiable. -/
theorem running_example_M_unsat :
    ¬ IsTMSatisfiable liaRunningTheory runningSpecM runningFormula := by
  rw [isTMSatisfiable_iff]
  rintro ⟨A, hne, S, v, hAS, hM, hφ⟩
  rcases mem_liaRunningTheory_iff.mp hAS with ⟨e, hRel, hNum, hAdd⟩
  let _ : runningLang.Structure A := S
  let _ : LE A := runningLang.leOfStructure A
  rw [satisfiesMonoSpec_iff] at hM
  dsimp only at hM
  have hFSpec := satisfiesArgSpec_iff.mp (hM RunningFunc.f)
  have hGSpec := satisfiesArgSpec_iff.mp (hM RunningFunc.g)
  have hFMono := monotoneInArg_iff.mp (hFSpec.1 0 (by simp [runningSpecM]))
  have hFAnti := antitoneInArg_iff.mp (hFSpec.2 1 (by simp [runningSpecM]))
  have hGMono := monotoneInArg_iff.mp (hGSpec.1 0 (by simp [runningSpecM]))
  let c1 : A := @Structure.funMap runningLang A S 0 RunningFunc.c₁ Fin.elim0
  let c2 : A := @Structure.funMap runningLang A S 0 RunningFunc.c₂ Fin.elim0
  let a0 : A := e.symm 0
  let a2 : A := e.symm 2
  let a4 : A := e.symm 4
  let a5 : A := e.symm 5
  let c1Plus5 : A := @Structure.funMap runningLang A S 2 RunningFunc.add ![c1, a5]
  have hSub0 : (fun i : Fin 0 ↦ @Term.realize runningLang A S Empty v (Fin.elim0 i)) =
      Fin.elim0 := Subsingleton.elim _ _
  have htNum : ∀ z : ℤ,
      @Term.realize runningLang A S Empty v (Term.func (RunningFunc.num z) Fin.elim0) =
        e.symm z := fun z ↦ by
    change @Structure.funMap runningLang A S 0 (RunningFunc.num z) _ = _
    rw [hSub0]
    exact hNum z
  have htC1 : @Term.realize runningLang A S Empty v (Term.func RunningFunc.c₁ Fin.elim0) = c1 := by
    change @Structure.funMap runningLang A S 0 RunningFunc.c₁ _ = _; rw [hSub0]
  have htC2 : @Term.realize runningLang A S Empty v (Term.func RunningFunc.c₂ Fin.elim0) = c2 := by
    change @Structure.funMap runningLang A S 0 RunningFunc.c₂ _ = _; rw [hSub0]
  have htAdd : @Term.realize runningLang A S Empty v
      (Term.func RunningFunc.add ![Term.func RunningFunc.c₁ Fin.elim0,
        Term.func (RunningFunc.num 5) Fin.elim0]) = c1Plus5 := by
    change @Structure.funMap runningLang A S 2 RunningFunc.add _ = _
    congr 1
    funext i; fin_cases i
    · exact htC1
    · exact htNum 5
  have hEq1 : @Structure.funMap runningLang A S 2 RunningFunc.f ![c1, a2] = a4 := by
    have h1 := ((Formula.realize_inf.mp (Formula.realize_inf.mp hφ).1).1)
    rw [Formula.realize_equal, htNum 4, Term.realize_func] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext i; fin_cases i
    · exact htC1.symm
    · exact (htNum 2).symm
  have hEq2 : @Structure.funMap runningLang A S 2 RunningFunc.f ![c1Plus5, a0] = c2 := by
    have h2 := ((Formula.realize_inf.mp (Formula.realize_inf.mp hφ).1).2)
    rw [Formula.realize_equal, htC2, Term.realize_func] at h2
    rw [← h2]
    congr 1
    funext i; fin_cases i
    · exact htAdd.symm
    · exact (htNum 0).symm
  have hNotLeG : ¬ (@Structure.funMap runningLang A S 1 RunningFunc.g ![a4] ≤
      @Structure.funMap runningLang A S 1 RunningFunc.g ![c2]) := by
    have h3 := (Formula.realize_inf.mp hφ).2
    change (Term.lt _ _).Realize v default at h3
    rw [Term.lt, BoundedFormula.realize_inf, BoundedFormula.realize_not] at h3
    have h3r := h3.2
    simp only [Term.le, BoundedFormula.realize_rel₂, Term.realize_relabel, Sum.elim_comp_inl,
      Term.realize_func] at h3r
    have hArg4 : (fun i : Fin 1 ↦
        @Term.realize runningLang A S Empty v (![Term.func (RunningFunc.num 4) Fin.elim0] i)) =
        ![a4] := by funext i; fin_cases i; exact htNum 4
    have hArgC2 : (fun i : Fin 1 ↦
        @Term.realize runningLang A S Empty v (![Term.func RunningFunc.c₂ Fin.elim0] i)) =
        ![c2] := by funext i; fin_cases i; exact htC2
    rw [hArg4, hArgC2] at h3r
    exact h3r
  have hLe_c1 : c1 ≤ c1Plus5 := by
    change @Structure.RelMap runningLang A S 2 orderRel.le ![c1, c1Plus5]
    rw [hRel]
    have hAddEq : e c1Plus5 = e c1 + 5 := by
      have := hAdd ![c1, a5]
      simpa [c1Plus5, a5] using this
    change e c1 ≤ e c1Plus5
    omega
  have hLe_02 : a0 ≤ a2 := by
    change @Structure.RelMap runningLang A S 2 orderRel.le ![a0, a2]
    rw [hRel]
    simp [a0, a2]
  have hStep1 : @Structure.funMap runningLang A S 2 RunningFunc.f ![c1, a2] ≤
      @Structure.funMap runningLang A S 2 RunningFunc.f ![c1Plus5, a2] := by
    have hUpd : Function.update (![c1, a2] : Fin 2 → A) 0 c1Plus5 = ![c1Plus5, a2] := by
      funext i; fin_cases i <;> simp
    simpa [hUpd] using hFMono ![c1, a2] c1Plus5 hLe_c1
  have hStep2 : @Structure.funMap runningLang A S 2 RunningFunc.f ![c1Plus5, a2] ≤
      @Structure.funMap runningLang A S 2 RunningFunc.f ![c1Plus5, a0] := by
    have hUpd : Function.update (![c1Plus5, a0] : Fin 2 → A) 1 a2 = ![c1Plus5, a2] := by
      funext i; fin_cases i <;> simp
    simpa [hUpd] using hFAnti ![c1Plus5, a0] a2 hLe_02
  have hLe_4c2 : a4 ≤ c2 := by
    rw [← hEq1, ← hEq2]
    change @Structure.RelMap runningLang A S 2 orderRel.le _
    rw [hRel]
    have h1Z := (hRel _).mp hStep1
    have h2Z := (hRel _).mp hStep2
    exact le_trans h1Z h2Z
  have hLeG : @Structure.funMap runningLang A S 1 RunningFunc.g ![a4] ≤
      @Structure.funMap runningLang A S 1 RunningFunc.g ![c2] := by
    have hUpd : Function.update (![a4] : Fin 1 → A) 0 c2 = ![c2] := by
      funext i; fin_cases i; simp
    simpa [hUpd] using hGMono ![a4] c2 hLe_4c2
  exact hNotLeG hLeG

/-- **Example 1 (`ex:running`, Part 2, `main.tex:495–505`)**:
`φ` IS `(LIA, M')`-satisfiable, witnessed by the exact model from lines 499–501:
`c₁ = 4`, `c₂ = 0`, `g(x) = x`, and `f(x, y) = if y = 2 then x else 0`. -/
theorem running_example_M'_sat :
    IsTMSatisfiable liaRunningTheory runningSpecM' runningFormula := by
  let fv : ℤ → ℤ → ℤ := fun x y ↦ if y = 2 then x else 0
  let gv : ℤ → ℤ := id
  let S : runningLang.Structure ℤ := runningIntStructure 4 0 fv gv
  have hOrdZ : @Language.OrderedStructure runningLang ℤ _ _ S := ⟨fun _ ↦ Iff.rfl⟩
  rw [isTMSatisfiable_iff]
  refine ⟨ℤ, ⟨0⟩, S, Empty.elim, runningIntStructure_mem_lia 4 0 fv gv, ?_, ?_⟩
  · rw [@satisfiesMonoSpec_iff_of_orderedStructure runningLang _ runningSpecM' ℤ _ S hOrdZ]
    intro n fn
    cases fn with
    | num _ => exact satisfiesArgSpec_empty _
    | add => exact satisfiesArgSpec_empty _
    | c₁ => exact satisfiesArgSpec_empty _
    | c₂ => exact satisfiesArgSpec_empty _
    | f =>
      rw [satisfiesArgSpec_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [runningSpecM'] at hi⟩
      have hi0 : i = 0 := by simpa [runningSpecM'] using hi
      subst hi0
      rw [monotoneInArg_iff]
      intro a b hab
      change fv (a 0) (a 1) ≤ fv (Function.update a 0 b 0) (Function.update a 0 b 1)
      have hU0 : Function.update a 0 b 0 = b := Function.update_self 0 b a
      have hU1 : Function.update a 0 b 1 = a 1 := Function.update_of_ne (by decide) b a
      rw [hU0, hU1]
      dsimp only [fv]
      split_ifs
      · exact hab
      · exact le_refl 0
    | g =>
      rw [satisfiesArgSpec_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [runningSpecM'] at hi⟩
      have hi0 : i = 0 := by simpa [runningSpecM'] using hi
      subst hi0
      rw [monotoneInArg_iff]
      intro a b hab
      change gv (a 0) ≤ gv (Function.update a 0 b 0)
      simpa [gv] using hab
  · rw [realize_runningFormula_int]
    refine ⟨by simp [fv], by simp [fv], by simp [gv]⟩

/-- **Example 3 (`sec:quantified-encoding`, `main.tex:632–650`)**:
The quantified encoding `φ^quant_M` is `LIA`-unsatisfiable, whereas `φ^quant_{M'}` is
`LIA`-satisfiable. -/
theorem running_example_quant_verdicts :
    ¬ IsTSatisfiable liaRunningTheory
        (quantifiedEncoding runningSpecM runningFGSet runningFormula) ∧
    IsTSatisfiable liaRunningTheory
        (quantifiedEncoding runningSpecM' runningFGSet runningFormula) := by
  rw [← isTSatisfiable_quantifiedEncoding_iff runningSpecM_support_subset,
      ← isTSatisfiable_quantifiedEncoding_iff runningSpecM'_support_subset]
  exact ⟨running_example_M_unsat, running_example_M'_sat⟩

/-- **Example 4 (`sec:solving`, `main.tex:726–749`)**:
The eagerly instantiated formula `φ^inst_M` is `LIA`-unsatisfiable, whereas `φ^inst_{M'}` is
`LIA`-satisfiable. -/
theorem running_example_eager_verdicts :
    ¬ IsTSatisfiable liaRunningTheory (eagerInstFormula runningSpecM runningFormula) ∧
    IsTSatisfiable liaRunningTheory (eagerInstFormula runningSpecM' runningFormula) := by
  rw [← eager_equisatisfiable liaRunningTheory_totallyOrdered runningSpecM_isDisjoint
        liaRunningTheory_uninterpreted_M isQF_runningFormula,
      ← eager_equisatisfiable liaRunningTheory_totallyOrdered runningSpecM'_isDisjoint
        liaRunningTheory_uninterpreted_M' isQF_runningFormula]
  exact ⟨running_example_M_unsat, running_example_M'_sat⟩

/-- **Non-equivalence remark & Example 4 (`main.tex:716–720, 749–754`)**:
The structure `A` with `c₁ = 6`, `c₂ = 0`, `f(6, 2) = 4`, `f(11, 0) = 0`, `g(0) = 1`, `g(4) = 2`
(and non-monotone values `0` elsewhere) satisfies `φ^inst_{M'}` yet does NOT satisfy `M'` (nor
`φ^quant_{M'}`), demonstrating that `φ^inst_{M'}` is equisatisfiable with, but not logically
equivalent to, `φ^quant_{M'}`. -/
theorem running_example_eager_not_equiv_quant :
    let fv : ℤ → ℤ → ℤ := fun x y ↦ if x = 6 ∧ y = 2 then 4 else 0
    let gv : ℤ → ℤ := fun x ↦ if x = 0 then 1 else if x = 4 then 2 else 0
    let S : runningLang.Structure ℤ := runningIntStructure 6 0 fv gv
    liaRunningTheory.mem ℤ S ∧
    @Formula.Realize runningLang ℤ S Empty (eagerInstFormula runningSpecM' runningFormula)
      Empty.elim ∧
    ¬ SatisfiesMonoSpec runningSpecM' S ∧
    ¬ @Formula.Realize runningLang ℤ S Empty
        (quantifiedEncoding runningSpecM' runningFGSet runningFormula) Empty.elim := by
  intro fv gv S
  have hOrdZ : @Language.OrderedStructure runningLang ℤ _ _ S := ⟨fun _ ↦ Iff.rfl⟩
  have hNotM : ¬ SatisfiesMonoSpec runningSpecM' S := by
    intro hM
    rw [@satisfiesMonoSpec_iff_of_orderedStructure runningLang _ runningSpecM' ℤ _ S hOrdZ] at hM
    have hGMono := monotoneInArg_iff.mp
      ((satisfiesArgSpec_iff.mp (hM RunningFunc.g)).1 0 (by simp [runningSpecM']))
    have h45 := hGMono (fun _ ↦ (4 : ℤ)) 5 (by omega)
    change gv 4 ≤ gv (Function.update (fun _ : Fin 1 ↦ (4 : ℤ)) 0 5 0) at h45
    simp [gv] at h45
  refine ⟨runningIntStructure_mem_lia 6 0 fv gv, ?_, hNotM, ?_⟩
  · rw [realize_eagerInstFormula_iff]
    refine ⟨?_, ?_⟩
    · rw [realize_runningFormula_int]
      refine ⟨by simp [fv], by simp [fv], by simp [gv]⟩
    · intro n fn ts ss hC hts hss
      rw [realize_jointMonoFormula_iff]
      dsimp only
      intro hArg
      have hSubF : ∀ t ∈ formulaSubterms runningFormula,
          ∀ (us : Fin 2 → runningLang.Term Empty), t = Term.func RunningFunc.f us →
            (@Term.realize runningLang ℤ S Empty Empty.elim (us 0) = 6 ∧
              @Term.realize runningLang ℤ S Empty Empty.elim (us 1) = 2) ∨
            (@Term.realize runningLang ℤ S Empty Empty.elim (us 0) = 11 ∧
              @Term.realize runningLang ℤ S Empty Empty.elim (us 1) = 0) := by
        intro t ht us hus
        subst hus
        simp only [runningFormula, mem_formulaSubterms_inf_iff, mem_formulaSubterms_equal_iff,
          mem_formulaSubterms_lt_iff, mem_termSubterms_func_iff, Fin.exists_fin_two,
          Fin.exists_fin_one, Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, or_false] at ht
        rcases ht with (((h | h) | (h | h)) | (h | h))
        · rcases h with hEq | h0 | h1
          · cases hEq; left; exact ⟨rfl, rfl⟩
          · cases h0
          · cases h1
        · cases h
        · rcases h with hEq | (h0 | h0 | h0) | h1
          · cases hEq; right; exact ⟨rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · cases h1
        · cases h
        · rcases h with h | h <;> cases h
        · rcases h with h | h <;> cases h
      have hSubG : ∀ t ∈ formulaSubterms runningFormula,
          ∀ (us : Fin 1 → runningLang.Term Empty), t = Term.func RunningFunc.g us →
            @Term.realize runningLang ℤ S Empty Empty.elim (us 0) = 0 ∨
            @Term.realize runningLang ℤ S Empty Empty.elim (us 0) = 4 := by
        intro t ht us hus
        subst hus
        simp only [runningFormula, mem_formulaSubterms_inf_iff, mem_formulaSubterms_equal_iff,
          mem_formulaSubterms_lt_iff, mem_termSubterms_func_iff, Fin.exists_fin_two,
          Fin.exists_fin_one, Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, or_false] at ht
        rcases ht with (((h | h) | (h | h)) | (h | h))
        · rcases h with h | h | h <;> cases h
        · cases h
        · rcases h with h | (h | h | h) | h <;> cases h
        · cases h
        · rcases h with hEq | h0
          · cases hEq; left; rfl
          · cases h0
        · rcases h with hEq | h0
          · cases hEq; right; rfl
          · cases h0
      rw [argLe_iff] at hArg
      cases fn with
      | num _ => exact (ArgMonoSpec.not_isConstrained_empty 0 hC).elim
      | add => exact (ArgMonoSpec.not_isConstrained_empty 2 hC).elim
      | c₁ => exact (ArgMonoSpec.not_isConstrained_empty 0 hC).elim
      | c₂ => exact (ArgMonoSpec.not_isConstrained_empty 0 hC).elim
      | f =>
        have hEq1 : @Term.realize runningLang ℤ S Empty Empty.elim (ts 1) =
            @Term.realize runningLang ℤ S Empty Empty.elim (ss 1) :=
          hArg.2.2 1 (by simp [runningSpecM']) (by simp [runningSpecM'])
        rcases hSubF _ hts ts rfl with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩ <;>
        rcases hSubF _ hss ss rfl with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · change fv (@Term.realize runningLang ℤ S Empty Empty.elim (ts 0))
              (@Term.realize runningLang ℤ S Empty Empty.elim (ts 1)) ≤
            fv (@Term.realize runningLang ℤ S Empty Empty.elim (ss 0))
              (@Term.realize runningLang ℤ S Empty Empty.elim (ss 1))
          rw [ht0, ht1, hs0, hs1]
        · omega
        · omega
        · change fv (@Term.realize runningLang ℤ S Empty Empty.elim (ts 0))
              (@Term.realize runningLang ℤ S Empty Empty.elim (ts 1)) ≤
            fv (@Term.realize runningLang ℤ S Empty Empty.elim (ss 0))
              (@Term.realize runningLang ℤ S Empty Empty.elim (ss 1))
          rw [ht0, ht1, hs0, hs1]
      | g =>
        have hLe0 : @Term.realize runningLang ℤ S Empty Empty.elim (ts 0) ≤
            @Term.realize runningLang ℤ S Empty Empty.elim (ss 0) :=
          hArg.1 0 (by simp [runningSpecM'])
        rcases hSubG _ hts ts rfl with ht0 | ht0 <;>
        rcases hSubG _ hss ss rfl with hs0 | hs0
        · change gv (@Term.realize runningLang ℤ S Empty Empty.elim (ts 0)) ≤
            gv (@Term.realize runningLang ℤ S Empty Empty.elim (ss 0))
          rw [ht0, hs0]
        · change gv (@Term.realize runningLang ℤ S Empty Empty.elim (ts 0)) ≤
            gv (@Term.realize runningLang ℤ S Empty Empty.elim (ss 0))
          rw [ht0, hs0]; decide
        · omega
        · change gv (@Term.realize runningLang ℤ S Empty Empty.elim (ts 0)) ≤
            gv (@Term.realize runningLang ℤ S Empty Empty.elim (ss 0))
          rw [ht0, hs0]
  · intro hQuant
    exact hNotM ((realize_quantifiedEncoding_iff runningSpecM'_support_subset S
      runningFormula Empty.elim).mp hQuant).2

/-- **Globally monotonized model `A^↑` from Example 4 (`main.tex:755–770`)**:
The paper's explicit monotonized interpretation `f^{A^↑}` and `g^{A^↑}` lies in `liaRunningTheory`,
satisfies `M'`, and satisfies `φ`. -/
theorem running_example_monotonized_model :
    let fvUp : ℤ → ℤ → ℤ := fun x y ↦
      if 11 ≤ x ∧ y = 0 then 0 else if 6 ≤ x ∧ y = 2 then 4 else 0
    let gvUp : ℤ → ℤ := fun x ↦ if 4 ≤ x then 2 else 1
    let SUp : runningLang.Structure ℤ := runningIntStructure 6 0 fvUp gvUp
    liaRunningTheory.mem ℤ SUp ∧
    SatisfiesMonoSpec runningSpecM' SUp ∧
    @Formula.Realize runningLang ℤ SUp Empty runningFormula Empty.elim := by
  intro fvUp gvUp SUp
  have hOrdZ : @Language.OrderedStructure runningLang ℤ _ _ SUp := ⟨fun _ ↦ Iff.rfl⟩
  refine ⟨runningIntStructure_mem_lia 6 0 fvUp gvUp, ?_, ?_⟩
  · rw [@satisfiesMonoSpec_iff_of_orderedStructure runningLang _ runningSpecM' ℤ _ SUp hOrdZ]
    intro n fn
    cases fn with
    | num _ => exact satisfiesArgSpec_empty _
    | add => exact satisfiesArgSpec_empty _
    | c₁ => exact satisfiesArgSpec_empty _
    | c₂ => exact satisfiesArgSpec_empty _
    | f =>
      rw [satisfiesArgSpec_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [runningSpecM'] at hi⟩
      have hi0 : i = 0 := by simpa [runningSpecM'] using hi
      subst hi0
      rw [monotoneInArg_iff]
      intro a b hab
      change fvUp (a 0) (a 1) ≤ fvUp (Function.update a 0 b 0) (Function.update a 0 b 1)
      have hU0 : Function.update a 0 b 0 = b := Function.update_self 0 b a
      have hU1 : Function.update a 0 b 1 = a 1 := Function.update_of_ne (by decide) b a
      rw [hU0, hU1]
      dsimp only [fvUp]
      split_ifs <;> omega
    | g =>
      rw [satisfiesArgSpec_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [runningSpecM'] at hi⟩
      have hi0 : i = 0 := by simpa [runningSpecM'] using hi
      subst hi0
      rw [monotoneInArg_iff]
      intro a b hab
      change gvUp (a 0) ≤ gvUp (Function.update a 0 b 0)
      rw [Function.update_self]
      dsimp only [gvUp]
      split_ifs <;> omega
  · rw [realize_runningFormula_int]
    refine ⟨by simp [fvUp], by simp [fvUp], by simp [gvUp]⟩

/-! ### Biological Model Inference Example (Figure 1 & `ex:inference-encoding`) -/

/-- The three genes `{a, b, c}` of the systems biology inference example (Figure 1 &
Example `ex:inference-encoding`, `main.tex:182–281, 559–596`). -/
inductive BioGene : Type
  | a : BioGene
  | b : BioGene
  | c : BioGene
  deriving DecidableEq

instance : Finite BioGene := by
  refine Finite.of_equiv (Fin 3)
    ⟨fun i ↦ match i with | 0 => .a | 1 => .b | 2 => .c,
     fun g ↦ match g with | .a => 0 | .b => 1 | .c => 2,
     fun i ↦ by fin_cases i <;> rfl,
     fun g ↦ by cases g <;> rfl⟩

/-- Influence graph of Figure 1 and Example `ex:inference-encoding`:
`f_a(a, b, c)` with `M(f_a) = ({3}, {2})` (0-indexed `({2}, {1})`),
`f_b(a, c)` with `M(f_b) = ({1, 2}, ∅)` (0-indexed `({0, 1}, ∅)`),
`f_c(b)` with `M(f_c) = ({1}, ∅)` (0-indexed `({0}, ∅)`), and all 6 regulations essential. -/
abbrev bioInfluenceGraph : InfluenceGraph BioGene where
  arity
    | .a => 3
    | .b => 2
    | .c => 1
  regulators
    | .a => ![BioGene.a, BioGene.b, BioGene.c]
    | .b => ![BioGene.a, BioGene.c]
    | .c => ![BioGene.b]
  monoSpec
    | .a => ⟨{2}, {1}⟩
    | .b => ⟨{0, 1}, ∅⟩
    | .c => ⟨{0}, ∅⟩
  essential
    | .a => {0, 1, 2}
    | .b => {0, 1}
    | .c => {0}

/-- Fixed-point observations `(0, 0, 0)`, `(0, 1, 1)`, `(1, 2, 2)` from Figure 1 and
Example `ex:inference-encoding` (`main.tex:574–583`). -/
def bioFixedState1 : BioGene → ℤ | .a => 0 | .b => 0 | .c => 0

/-- Second fixed-point state `(0, 1, 1)`. -/
def bioFixedState2 : BioGene → ℤ | .a => 0 | .b => 1 | .c => 1

/-- Third fixed-point state `(1, 2, 2)`. -/
def bioFixedState3 : BioGene → ℤ | .a => 1 | .b => 2 | .c => 2

/-- Unbounded integer version of the inference problem in Figure 1 &
Example `ex:inference-encoding`. -/
abbrev bioInferenceProblemInt : InferenceProblem BioGene ℤ where
  graph := bioInfluenceGraph
  domain _ := Set.univ
  fixedPoints :=
    [fun g ↦ some (bioFixedState1 g),
     fun g ↦ some (bioFixedState2 g),
     fun g ↦ some (bioFixedState3 g)]

/-- Bounded domain `{0, 1, 2, 3}` version of Example `ex:inference-encoding`
(`main.tex:591–595`). -/
abbrev bioInferenceProblemBounded : InferenceProblem BioGene ℤ where
  graph := bioInfluenceGraph
  domain _ := {z : ℤ | 0 ≤ z ∧ z ≤ 3}
  fixedPoints :=
    [fun g ↦ some (bioFixedState1 g),
     fun g ↦ some (bioFixedState2 g),
     fun g ↦ some (bioFixedState3 g)]

/-- Admissible update-function solution from Section 1 (`main.tex:263–269`):
- `f_a(a, b, c) = max(0, 3 - b)` if `a = 1`, else `max(0, c - b)`;
- `f_b(a, c) = max(a, c)`;
- `f_c(b) = b`. -/
def bioSolution : ∀ g : BioGene, (Fin (bioInfluenceGraph.arity g) → ℤ) → ℤ
  | .a => fun xs ↦ if xs 0 = 1 then max 0 (3 - xs 1) else max 0 (xs 2 - xs 1)
  | .b => fun xs ↦ max (xs 0) (xs 1)
  | .c => fun xs ↦ xs 0

private theorem bioSolution_mono :
    ∀ g : BioGene, SatisfiesArgSpec (bioInfluenceGraph.monoSpec g) (bioSolution g) := by
  intro g
  cases g with
  | a =>
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi2 : i = 2 := by simpa [bioInfluenceGraph] using hi
      subst hi2
      rw [monotoneInArg_iff]
      intro xs y hxy
      change (if xs 0 = 1 then max 0 (3 - xs 1) else max 0 (xs 2 - xs 1)) ≤
        (if Function.update xs 2 y 0 = 1 then max 0 (3 - Function.update xs 2 y 1)
         else max 0 (Function.update xs 2 y 2 - Function.update xs 2 y 1))
      have h0 : Function.update xs 2 y 0 = xs 0 := Function.update_of_ne (by decide) y xs
      have h1 : Function.update xs 2 y 1 = xs 1 := Function.update_of_ne (by decide) y xs
      have h2 : Function.update xs 2 y 2 = y := Function.update_self 2 y xs
      rw [h0, h1, h2]
      split_ifs
      · exact le_refl _
      · exact max_le_max_left 0 (Int.sub_le_sub_right hxy _)
    · have hi1 : i = 1 := by simpa [bioInfluenceGraph] using hi
      subst hi1
      rw [antitoneInArg_iff]
      intro xs y hxy
      change (if Function.update xs 1 y 0 = 1 then max 0 (3 - Function.update xs 1 y 1)
          else max 0 (Function.update xs 1 y 2 - Function.update xs 1 y 1)) ≤
        (if xs 0 = 1 then max 0 (3 - xs 1) else max 0 (xs 2 - xs 1))
      have h0 : Function.update xs 1 y 0 = xs 0 := Function.update_of_ne (by decide) y xs
      have h1 : Function.update xs 1 y 1 = y := Function.update_self 1 y xs
      have h2 : Function.update xs 1 y 2 = xs 2 := Function.update_of_ne (by decide) y xs
      rw [h0, h1, h2]
      split_ifs
      · exact max_le_max_left 0 (Int.sub_le_sub_left hxy 3)
      · exact max_le_max_left 0 (Int.sub_le_sub_left hxy (xs 2))
  | b =>
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [bioInfluenceGraph] at hi⟩
    rw [monotoneInArg_iff]
    intro xs y hxy
    fin_cases i
    · change max (xs 0) (xs 1) ≤ max (Function.update xs 0 y 0) (Function.update xs 0 y 1)
      have h0 : Function.update xs 0 y 0 = y := Function.update_self 0 y xs
      have h1 : Function.update xs 0 y 1 = xs 1 := Function.update_of_ne (by decide) y xs
      rw [h0, h1]
      exact max_le_max_right (xs 1) hxy
    · change max (xs 0) (xs 1) ≤ max (Function.update xs 1 y 0) (Function.update xs 1 y 1)
      have h0 : Function.update xs 1 y 0 = xs 0 := Function.update_of_ne (by decide) y xs
      have h1 : Function.update xs 1 y 1 = y := Function.update_self 1 y xs
      rw [h0, h1]
      exact max_le_max_left (xs 0) hxy
  | c =>
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [bioInfluenceGraph] at hi⟩
    have hi0 : i = 0 := by simpa [bioInfluenceGraph] using hi
    subst hi0
    rw [monotoneInArg_iff]
    intro xs y hxy
    simpa [bioSolution] using hxy

private theorem bioSolution_fixedPoints :
    (∀ g, bioFixedState1 g =
      bioSolution g (fun i ↦ bioFixedState1 (bioInfluenceGraph.regulators g i))) ∧
    (∀ g, bioFixedState2 g =
      bioSolution g (fun i ↦ bioFixedState2 (bioInfluenceGraph.regulators g i))) ∧
    (∀ g, bioFixedState3 g =
      bioSolution g (fun i ↦ bioFixedState3 (bioInfluenceGraph.regulators g i))) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩ <;> cases g <;>
    simp [bioFixedState1, bioFixedState2, bioFixedState3, bioSolution]

/-- **Figure 1 & Example `ex:inference-encoding` (`main.tex:260–281, 559–596`, bounded domain
`{0, ..., 3}`)**: The update-function family `bioSolution` is a valid inference solution over
the bounded integer domain `{0, 1, 2, 3}`, satisfying domain closure, monotonicity, all 6
essentiality constraints, and all 3 fixed points. -/
theorem bio_example_is_solution_bounded :
    IsInferenceSolution bioInferenceProblemBounded bioSolution := by
  rw [isInferenceSolution_iff]
  refine ⟨?_, bioSolution_mono, ?_, ?_⟩
  · intro g xs hDom
    cases g with
    | a =>
      have h1 : 0 ≤ xs 1 ∧ xs 1 ≤ 3 := hDom 1
      have h2 : 0 ≤ xs 2 ∧ xs 2 ≤ 3 := hDom 2
      change 0 ≤ (if xs 0 = 1 then max 0 (3 - xs 1) else max 0 (xs 2 - xs 1)) ∧
        (if xs 0 = 1 then max 0 (3 - xs 1) else max 0 (xs 2 - xs 1)) ≤ 3
      split_ifs <;> omega
    | b =>
      have h0 : 0 ≤ xs 0 ∧ xs 0 ≤ 3 := hDom 0
      have h1 : 0 ≤ xs 1 ∧ xs 1 ≤ 3 := hDom 1
      change 0 ≤ max (xs 0) (xs 1) ∧ max (xs 0) (xs 1) ≤ 3
      omega
    | c =>
      exact hDom 0
  · intro g p _
    rw [isEssentialAt_iff]
    cases g with
    | a =>
      fin_cases p
      · refine ⟨1, 0, ![0, 0, 0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
        · fin_cases j <;> simp
        · decide
      · refine ⟨0, 1, ![1, 0, 0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
        · fin_cases j <;> simp
        · decide
      · refine ⟨1, 0, ![0, 0, 0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
        · fin_cases j <;> simp
        · decide
    | b =>
      fin_cases p
      · refine ⟨1, 0, ![0, 0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
        · fin_cases j <;> simp
        · decide
      · refine ⟨1, 0, ![0, 0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
        · fin_cases j <;> simp
        · decide
    | c =>
      fin_cases p
      refine ⟨1, 0, ![0], by simp, by simp, fun j _ ↦ ?_, ?_⟩
      · fin_cases j; simp
      · decide
  · intro obs hObs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hObs
    rcases hObs with rfl | rfl | rfl
    · rw [complete_fixedPoint_propagation]
      exact ⟨fun g ↦ by cases g <;> simp [bioFixedState1], bioSolution_fixedPoints.1⟩
    · rw [complete_fixedPoint_propagation]
      exact ⟨fun g ↦ by cases g <;> simp [bioFixedState2], bioSolution_fixedPoints.2.1⟩
    · rw [complete_fixedPoint_propagation]
      exact ⟨fun g ↦ by cases g <;> simp [bioFixedState3], bioSolution_fixedPoints.2.2⟩

/-- **Figure 1 & Example `ex:inference-encoding` (`main.tex:260–281, 559–588`, integer domain
`ℤ`)**: `bioSolution` is a valid inference solution over `ℤ`. -/
theorem bio_example_is_solution_int :
    IsInferenceSolution bioInferenceProblemInt bioSolution := by
  have hB := isInferenceSolution_iff.mp bio_example_is_solution_bounded
  rw [isInferenceSolution_iff]
  refine ⟨fun _ _ _ ↦ trivial, hB.2.1, fun g p hp ↦ ?_, fun obs hObs ↦ ?_⟩
  · rcases isEssentialAt_iff.mp (hB.2.2.1 g p hp) with ⟨x, y, z, _, _, _, hne⟩
    exact isEssentialAt_iff.mpr ⟨x, y, z, trivial, trivial, fun _ _ ↦ trivial, hne⟩
  · rcases satisfiesFixedPointObs_iff.mp (hB.2.2.2 obs hObs) with ⟨x, _, hFix, hObs'⟩
    exact satisfiesFixedPointObs_iff.mpr ⟨x, fun _ ↦ trivial, hFix, hObs'⟩

/-- **SMT encoding verification for Example `ex:inference-encoding` (`main.tex:568–588`)**:
The canonical first-order structure induced by `bioSolution` satisfies `inferenceMonoSpec`, all 6
essentiality sentences `η`, and all 3 complete quantifier-free fixed-point sentences `τ_{F_i}`. -/
theorem bio_example_satisfies_smt_encoding :
    let S := inferenceStructure bioInfluenceGraph bioSolution
    SatisfiesMonoSpec (inferenceMonoSpec bioInfluenceGraph ℤ) S ∧
    (∀ g : BioGene, ∀ p ∈ bioInfluenceGraph.essential g,
      @Sentence.Realize (inferenceLang bioInfluenceGraph ℤ) ℤ S
        (essentialitySentence bioInfluenceGraph ℤ g p)) ∧
    @Sentence.Realize (inferenceLang bioInfluenceGraph ℤ) ℤ S
      (completeFixedPointSentence bioInfluenceGraph bioFixedState1) ∧
    @Sentence.Realize (inferenceLang bioInfluenceGraph ℤ) ℤ S
      (completeFixedPointSentence bioInfluenceGraph bioFixedState2) ∧
    @Sentence.Realize (inferenceLang bioInfluenceGraph ℤ) ℤ S
      (completeFixedPointSentence bioInfluenceGraph bioFixedState3) := by
  intro S
  have hInt := isInferenceSolution_iff.mp bio_example_is_solution_int
  refine ⟨(satisfiesMonoSpec_inferenceStructure_iff bioInfluenceGraph bioSolution).mpr hInt.2.1,
    fun g p hp ↦ (realize_essentialitySentence_iff bioInfluenceGraph bioSolution g p).mpr
      (hInt.2.2.1 g p hp),
    (realize_completeFixedPointSentence_iff bioInfluenceGraph bioSolution bioFixedState1).mpr
      bioSolution_fixedPoints.1,
    (realize_completeFixedPointSentence_iff bioInfluenceGraph bioSolution bioFixedState2).mpr
      bioSolution_fixedPoints.2.1,
    (realize_completeFixedPointSentence_iff bioInfluenceGraph bioSolution bioFixedState3).mpr
      bioSolution_fixedPoints.2.2⟩

/-! ### Intended-Domain Joint-Hypothesis Non-Vacuity Witness -/

/-- **Intended-domain joint-hypothesis non-vacuity witness**:
On the non-degenerate integer arithmetic theory `liaRunningTheory` (carrier `ℤ`, infinite linear
order with binary and unary uninterpreted functions), all standing hypotheses of Theorem 1
(`reformulation_theorem_of_mem_theory`), Theorem 2 (`eager_equisatisfiable`), `SolveEager`, and
Algorithm 1 (`SolveLazy`) are jointly inhabited, and both `solveEager` and `solveLazy` return
`true` on `(runningFormula, runningSpecM')` and `false` on `(runningFormula, runningSpecM)` within
the quadratic iteration bound `|runningFormula|²`. -/
theorem main_theorems_nonvacuous_on_lia :
    IsTotallyOrderedTheory liaRunningTheory ∧
    runningSpecM.IsDisjoint ∧
    runningSpecM'.IsDisjoint ∧
    IsJointlyUninterpreted liaRunningTheory runningSpecM.support ∧
    IsJointlyUninterpreted liaRunningTheory runningSpecM'.support ∧
    runningFormula.IsQF ∧
    ∃ solver : QFSolver liaRunningTheory Empty,
      solveEager solver runningSpecM runningFormula = false ∧
      solveEager solver runningSpecM' runningFormula = true ∧
      (solveLazy solver runningSpecM isQF_runningFormula).1 = false ∧
      (solveLazy solver runningSpecM' isQF_runningFormula).1 = true ∧
      (solveLazy solver runningSpecM isQF_runningFormula).2 ≤
        (formulaSize runningFormula) ^ 2 ∧
      (solveLazy solver runningSpecM' isQF_runningFormula).2 ≤
        (formulaSize runningFormula) ^ 2 := by
  rcases QFSolver.exists_of_theory liaRunningTheory Empty with ⟨solver⟩
  refine ⟨liaRunningTheory_totallyOrdered, runningSpecM_isDisjoint, runningSpecM'_isDisjoint,
    liaRunningTheory_uninterpreted_M, liaRunningTheory_uninterpreted_M', isQF_runningFormula,
    solver, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : solveEager solver runningSpecM runningFormula with
    | false => rfl
    | true =>
      exact (running_example_M_unsat
        ((solveEager_eq_true_iff liaRunningTheory_totallyOrdered runningSpecM_isDisjoint
          liaRunningTheory_uninterpreted_M solver isQF_runningFormula).mp h)).elim
  · exact (solveEager_eq_true_iff liaRunningTheory_totallyOrdered runningSpecM'_isDisjoint
      liaRunningTheory_uninterpreted_M' solver isQF_runningFormula).mpr running_example_M'_sat
  · cases h : (solveLazy solver runningSpecM isQF_runningFormula).1 with
    | false => rfl
    | true =>
      exact (running_example_M_unsat
        (solveLazy_sound_sat liaRunningTheory_totallyOrdered runningSpecM_isDisjoint
          liaRunningTheory_uninterpreted_M solver isQF_runningFormula h)).elim
  · exact (solveLazy_eq_true_iff liaRunningTheory_totallyOrdered runningSpecM'_isDisjoint
      liaRunningTheory_uninterpreted_M' solver isQF_runningFormula).mpr
      running_example_M'_sat
  · exact solveLazy_iterations_le_size_sq solver runningSpecM isQF_runningFormula
  · exact solveLazy_iterations_le_size_sq solver runningSpecM' isQF_runningFormula

end Papers.arxiv_2604_07496

end
