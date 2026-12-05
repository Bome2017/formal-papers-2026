module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19475.Induction

/-!
# Section 5 Case Study: `TOY-COMPILER` (`main.tex`, Listing `lst:toy_compiler`)

This module formalizes the Section 5 expression-compiler case study from
Sanabria–Varela–Rocha–Cardozo (`arXiv:2604.19475`, `main.tex:1606-1806`):

- The order-sorted Maude functional module `TOY-COMPILER` (`Int < Exp`, `Instr < Program`,
  isolated `Stack`, with `_++_` carrying `assoc` and `id: nil`).
- Strict sensibility (`toyCompilerSig_strictlySensible`) and kind tops (`toySort_hasKindTop`).
- The exact `tr_S` sort classification (`main.tex:1713-1725`): `Stack` translates to an Athena
  `datatype` (`toyCompiler_trSort_stack`), whereas `Int`, `Exp`, `Instr`, and `Program` translate
  to Athena `domain`s (`toyCompiler_trSort_domains`).
- The exact `exp-induction` effective constructor set (`main.tex:1770-1780`): `plus`, `minus`,
  `mult` together with the subsort cast `Cast_{Int → Exp}` (`toyCompiler_exp_effectiveCtors`).
- The semantic compiler verification theorem (`main.tex:1736-1738`):
  `exec (compile e ++ p) s = exec p (I e :: s)` (`toyCompiler_exec_append`) and its main
  correctness corollary `exec (compile e) [] = [I e]` (`toyCompiler_correct`).
-/

namespace Papers.arxiv_2604_19475

public section

/-- Sorts of the Section 5 `TOY-COMPILER` Maude module (`Int < Exp`, `Instr < Program`, and
isolated `Stack`). -/
public inductive ToySort : Type where
  | int
  | exp
  | instr
  | program
  | stack
  deriving DecidableEq

/-- Subsort relation on `ToySort`: reflexive closure of `int < exp` and `instr < program`. -/
@[expose]
public def ToySort.le : ToySort → ToySort → Prop
  | .int, .int => True
  | .int, .exp => True
  | .exp, .exp => True
  | .instr, .instr => True
  | .instr, .program => True
  | .program, .program => True
  | .stack, .stack => True
  | _, _ => False

/-- `PartialOrder` instance on `ToySort`. -/
public instance instPartialOrderToySort : PartialOrder ToySort where
  le := ToySort.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [ToySort.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [ToySort.le]

private theorem toySort_sameKind_iff (a b : ToySort) :
    SameKind a b ↔
      ((a = .int ∨ a = .exp) ∧ (b = .int ∨ b = .exp)) ∨
      ((a = .instr ∨ a = .program) ∧ (b = .instr ∨ b = .program)) ∨
      (a = .stack ∧ b = .stack) := by
  constructor
  · intro h
    induction h with
    | refl x => cases x <;> simp
    | rel x y hxy => cases x <;> cases y <;> simp_all [LE.le, ToySort.le]
    | symm _ _ _ ih => rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
    | trans _ y _ _ _ ih₁ ih₂ =>
      cases y <;> rcases ih₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases ih₂ with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp_all
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨rfl, rfl⟩)
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact sameKind_refl _
      · exact sameKind_of_le (by trivial : ToySort.int ≤ .exp)
      · exact sameKind_of_ge (by trivial : ToySort.int ≤ .exp)
      · exact sameKind_refl _
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact sameKind_refl _
      · exact sameKind_of_le (by trivial : ToySort.instr ≤ .program)
      · exact sameKind_of_ge (by trivial : ToySort.instr ≤ .program)
      · exact sameKind_refl _
    · exact sameKind_refl _

/-- `ToySort` satisfies `HasKindTop` with component tops `exp`, `program`, and `stack`. -/
public theorem toySort_hasKindTop : HasKindTop ToySort := by
  intro s
  cases s with
  | int =>
    refine ⟨.exp, sameKind_of_le (by trivial : ToySort.int ≤ .exp), fun t ht ↦ ?_⟩
    rcases (toySort_sameKind_iff .int t).mp ht with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · trivial
    · trivial
    · rcases h with h | h <;> cases h
    · cases h
  | exp =>
    refine ⟨.exp, sameKind_refl _, fun t ht ↦ ?_⟩
    rcases (toySort_sameKind_iff .exp t).mp ht with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · trivial
    · trivial
    · rcases h with h | h <;> cases h
    · cases h
  | instr =>
    refine ⟨.program, sameKind_of_le (by trivial : ToySort.instr ≤ .program), fun t ht ↦ ?_⟩
    rcases (toySort_sameKind_iff .instr t).mp ht with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩
    · rcases h with h | h <;> cases h
    · trivial
    · trivial
    · cases h
  | program =>
    refine ⟨.program, sameKind_refl _, fun t ht ↦ ?_⟩
    rcases (toySort_sameKind_iff .program t).mp ht with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩
    · rcases h with h | h <;> cases h
    · trivial
    · trivial
    · cases h
  | stack =>
    refine ⟨.stack, sameKind_refl _, fun t ht ↦ ?_⟩
    rcases (toySort_sameKind_iff .stack t).mp ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · trivial

/-- Operator symbols of the Section 5 `TOY-COMPILER` specification (`lst:toy_compiler`). -/
public inductive ToyOp : Type where
  | intLit (z : ℤ)
  | intAdd
  | intSub
  | intMul
  | plus
  | minus
  | mult
  | push
  | add
  | sub
  | multInstr
  | nil
  | append
  | empty
  | cons
  | interp
  | compile
  | exec
  deriving DecidableEq

/-- Operator declaration `_plus_ : Exp Exp -> Exp [ctor]`. -/
public abbrev toyDeclPlus : OpDecl ToySort ToyOp := ⟨.plus, [.exp, .exp], .exp⟩

/-- Operator declaration `_minus_ : Exp Exp -> Exp [ctor]`. -/
public abbrev toyDeclMinus : OpDecl ToySort ToyOp := ⟨.minus, [.exp, .exp], .exp⟩

/-- Operator declaration `_mult_ : Exp Exp -> Exp [ctor]`. -/
public abbrev toyDeclMult : OpDecl ToySort ToyOp := ⟨.mult, [.exp, .exp], .exp⟩

/-- Operator declaration `push : Int -> Instr [ctor]`. -/
public abbrev toyDeclPush : OpDecl ToySort ToyOp := ⟨.push, [.int], .instr⟩

/-- Operator declaration `add : -> Instr [ctor]`. -/
public abbrev toyDeclAdd : OpDecl ToySort ToyOp := ⟨.add, [], .instr⟩

/-- Operator declaration `sub : -> Instr [ctor]`. -/
public abbrev toyDeclSub : OpDecl ToySort ToyOp := ⟨.sub, [], .instr⟩

/-- Operator declaration `mult : -> Instr [ctor]`. -/
public abbrev toyDeclMultInstr : OpDecl ToySort ToyOp := ⟨.multInstr, [], .instr⟩

/-- Operator declaration `nil : -> Program [ctor]`. -/
public abbrev toyDeclNil : OpDecl ToySort ToyOp := ⟨.nil, [], .program⟩

/-- Operator declaration `_++_ : Program Program -> Program [ctor assoc id: nil]`. -/
public abbrev toyDeclAppend : OpDecl ToySort ToyOp := ⟨.append, [.program, .program], .program⟩

/-- Operator declaration `empty : -> Stack [ctor]`. -/
public abbrev toyDeclEmpty : OpDecl ToySort ToyOp := ⟨.empty, [], .stack⟩

/-- Operator declaration `_::_ : Int Stack -> Stack [ctor]`. -/
public abbrev toyDeclCons : OpDecl ToySort ToyOp := ⟨.cons, [.int, .stack], .stack⟩

/-- Operator declaration `I : Exp -> Int`. -/
public abbrev toyDeclInterp : OpDecl ToySort ToyOp := ⟨.interp, [.exp], .int⟩

/-- Operator declaration `compile : Exp -> Program`. -/
public abbrev toyDeclCompile : OpDecl ToySort ToyOp := ⟨.compile, [.exp], .program⟩

/-- Operator declaration `exec : Program Stack -> Stack`. -/
public abbrev toyDeclExec : OpDecl ToySort ToyOp := ⟨.exec, [.program, .stack], .stack⟩

/-- Mapping each `ToyOp` to its unique `OpDecl` in `TOY-COMPILER`. -/
public abbrev toyOpDecl : ToyOp → OpDecl ToySort ToyOp
  | .intLit z => ⟨.intLit z, [], .int⟩
  | .intAdd => ⟨.intAdd, [.int, .int], .int⟩
  | .intSub => ⟨.intSub, [.int, .int], .int⟩
  | .intMul => ⟨.intMul, [.int, .int], .int⟩
  | .plus => toyDeclPlus
  | .minus => toyDeclMinus
  | .mult => toyDeclMult
  | .push => toyDeclPush
  | .add => toyDeclAdd
  | .sub => toyDeclSub
  | .multInstr => toyDeclMultInstr
  | .nil => toyDeclNil
  | .append => toyDeclAppend
  | .empty => toyDeclEmpty
  | .cons => toyDeclCons
  | .interp => toyDeclInterp
  | .compile => toyDeclCompile
  | .exec => toyDeclExec

/-- Full signature of `TOY-COMPILER` (`lst:toy_compiler`). -/
public abbrev toyCompilerSig : OSSignature ToySort ToyOp where
  ops := { d | ∃ op : ToyOp, d = toyOpDecl op }

/-- Constructor subsignature `Ω` of `TOY-COMPILER` (`plus`, `minus`, `mult`, `push`, `add`, `sub`,
`multInstr`, `nil`, `append`, `empty`, `cons`). Note `int` has no constructors in `Ω` (matching
`Int ∉ C` in `exp-induction`, `main.tex:1770-1780`). -/
public abbrev toyCompilerCtors : OSSignature ToySort ToyOp where
  ops := { d | d = toyDeclPlus ∨ d = toyDeclMinus ∨ d = toyDeclMult ∨ d = toyDeclPush ∨
    d = toyDeclAdd ∨ d = toyDeclSub ∨ d = toyDeclMultInstr ∨ d = toyDeclNil ∨
    d = toyDeclAppend ∨ d = toyDeclEmpty ∨ d = toyDeclCons }

private theorem toyOpDecl_name (op : ToyOp) : (toyOpDecl op).name = op := by
  cases op <;> rfl

private theorem toyList_le_refl : ∀ l : List ToySort, List.Forall₂ (· ≤ ·) l l
  | [] => .nil
  | _ :: l => .cons (le_refl _) (toyList_le_refl l)

/-- `toyCompilerSig` is strictly sensible. -/
public theorem toyCompilerSig_strictlySensible : toyCompilerSig.StrictlySensible := by
  refine ⟨?_, ?_⟩
  · intro d₁ ⟨op₁, h₁⟩ d₂ ⟨op₂, h₂⟩ hc
    subst h₁ h₂
    have hop : op₁ = op₂ := by simpa only [toyOpDecl_name] using hc.1
    subst hop; rfl
  · intro d ⟨op, hd⟩
    subst hd
    refine ⟨toyOpDecl op, ⟨op, rfl⟩, argCompatible_refl _, fun d' ⟨op', hd'⟩ hc ↦ ?_⟩
    subst hd'
    have hop : op = op' := by simpa only [toyOpDecl_name] using hc.1
    subst hop
    exact toyList_le_refl _

/-- `toyDeclAppend` is the unique maximal representative of `_++_` in `toyCompilerSig`. -/
public theorem toyDeclAppend_isMaxRep : toyCompilerSig.IsMaxRep toyDeclAppend := by
  refine ⟨⟨.append, rfl⟩, fun d' ⟨op', hd'⟩ hc ↦ ?_⟩
  subst hd'
  have hop : ToyOp.append = op' := by simpa only [toyOpDecl_name] using hc.1
  subst hop
  exact toyList_le_refl _

/-- Order-sorted `TOY-COMPILER` theory carrying the structural attributes `assoc` and `id: nil`
on `_++_` (`lst:toy_compiler`, `main.tex:1636, 1698-1711`). -/
public abbrev toyCompilerTheory : OSTheory ToySort ToyOp Empty where
  sig := toyCompilerSig
  ctors := toyCompilerCtors
  ctors_sub := fun d hd ↦ by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.plus, rfl⟩
    · exact ⟨.minus, rfl⟩
    · exact ⟨.mult, rfl⟩
    · exact ⟨.push, rfl⟩
    · exact ⟨.add, rfl⟩
    · exact ⟨.sub, rfl⟩
    · exact ⟨.multInstr, rfl⟩
    · exact ⟨.nil, rfl⟩
    · exact ⟨.append, rfl⟩
    · exact ⟨.empty, rfl⟩
    · exact ⟨.cons, rfl⟩
  attrs := {
    StructAttr.assoc toyDeclAppend toyDeclAppend_isMaxRep .program rfl rfl,
    StructAttr.id toyDeclAppend toyDeclAppend_isMaxRep .program rfl rfl (.app .nil [])
      (RawTerm.HasSort.app (sig := toyCompilerSig) (d := toyDeclNil) ⟨.nil, rfl⟩ .nil (le_refl _))
  }
  eqs := ∅
  memberships := ∅

/-- Section 5 sort classification (`main.tex:1715-1720`): `Stack` is isolated and has constructors
`empty` and `_::_`, so `tr_S(Stack)` is an Athena `datatype`. -/
public theorem toyCompiler_trSort_stack :
    ∃ ctors, trSort toyCompilerTheory toyCompilerSig_strictlySensible .stack = .datatype ctors := by
  have hIso : IsIsolatedSort ToySort.stack := fun t ht ↦ by
    cases t <;> rcases ht with h | h <;> simp_all [LE.le, ToySort.le]
  have hCtor : ∃ c ∈ toyCompilerTheory.ctors.ops, c.cod = .stack :=
    ⟨toyDeclEmpty, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))), rfl⟩
  exact ⟨_, trSort_eq_datatype toyCompilerTheory toyCompilerSig_strictlySensible hIso hCtor⟩

/-- Section 5 sort classification (`main.tex:1722-1725`): `Int`, `Exp`, `Instr`, and `Program`
participate in subsorting, so `tr_S` maps each to an Athena `domain`. -/
public theorem toyCompiler_trSort_domains :
    trSort toyCompilerTheory toyCompilerSig_strictlySensible .int = .domain ∧
    trSort toyCompilerTheory toyCompilerSig_strictlySensible .exp = .domain ∧
    trSort toyCompilerTheory toyCompilerSig_strictlySensible .instr = .domain ∧
    trSort toyCompilerTheory toyCompilerSig_strictlySensible .program = .domain := by
  have hIE : ToySort.int < .exp := lt_iff_le_not_ge.mpr ⟨by trivial, by simp [LE.le, ToySort.le]⟩
  have hIP : ToySort.instr < .program :=
    lt_iff_le_not_ge.mpr ⟨by trivial, by simp [LE.le, ToySort.le]⟩
  refine ⟨trSort_eq_domain _ _ (fun ⟨h, _⟩ ↦ hIE.ne (h .exp (Or.inr hIE.le)).symm),
    trSort_eq_domain _ _ (fun ⟨h, _⟩ ↦ hIE.ne (h .int (Or.inl hIE.le))),
    trSort_eq_domain _ _ (fun ⟨h, _⟩ ↦ hIP.ne (h .program (Or.inr hIP.le)).symm),
    trSort_eq_domain _ _ (fun ⟨h, _⟩ ↦ hIP.ne (h .instr (Or.inl hIP.le)))⟩

/-- Section 5 `exp-induction` effective constructor classification (`main.tex:1770-1780`): every
element of `Ω_C⁺` for the `Exp` component is either one of the three binary expression
constructors (`plus`, `minus`, `mult`, each with domain `[exp, exp]`) or the subsort injection
cast `Cast_{Int → Exp}` (`basis_n`, domain `[int]`). -/
public theorem toyCompiler_exp_effectiveCtors (ec : EffectiveCtor toyCompilerTheory .exp) :
    (∃ c, ec.dom = [ToySort.exp, ToySort.exp] ∧
      (c = toyDeclPlus ∨ c = toyDeclMinus ∨ c = toyDeclMult)) ∨
    (ec.dom = [ToySort.int] ∧ ec.cod = ToySort.exp) := by
  cases ec with
  | ctor c hc hcod =>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨toyDeclPlus, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨toyDeclMinus, rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨toyDeclMult, rfl, Or.inr (Or.inr rfl)⟩
    · have h := (toySort_sameKind_iff .instr .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .instr .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .instr .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .instr .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .program .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .program .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .stack .exp).mp hcod.2; simp at h
    · have h := (toySort_sameKind_iff .stack .exp).mp hcod.2; simp at h
  | cast src dst _ hdst hlt =>
    have hdstE : dst = .exp := by
      rcases hdst.1 with ⟨c, hc, hcod⟩
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcod.symm
      · exact hcod.symm
      · exact hcod.symm
      · subst hcod; have h := (toySort_sameKind_iff .instr .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .instr .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .instr .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .instr .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .program .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .program .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .stack .exp).mp hdst.2; simp at h
      · subst hcod; have h := (toySort_sameKind_iff .stack .exp).mp hdst.2; simp at h
    subst hdstE
    have hsrcI : src = .int := by
      have h1 : src ≤ .exp ∧ ¬ .exp ≤ src := lt_iff_le_not_ge.mp hlt
      cases src <;> simp_all [LE.le, ToySort.le]
    subst hsrcI
    exact Or.inr ⟨rfl, rfl⟩

/-! ### Semantic inductive verification of `TOY-COMPILER` (`main.tex:1623-1806`) -/

/-- Source arithmetic expressions of `TOY-COMPILER` (`Int < Exp` with `plus`, `minus`, `mult`). -/
public inductive ToyExp : Type where
  | lit (n : ℤ)
  | plus (e₁ e₂ : ToyExp)
  | minus (e₁ e₂ : ToyExp)
  | mult (e₁ e₂ : ToyExp)
  deriving DecidableEq

/-- Target stack-machine instructions of `TOY-COMPILER` (`push`, `add`, `sub`, `mult`). -/
public inductive ToyInstr : Type where
  | push (n : ℤ)
  | add
  | sub
  | mult
  deriving DecidableEq

/-- Interpreter `I : Exp → Int` of `TOY-COMPILER` (`lst:toy_compiler`, lines 1644–1646). -/
public def toyInterp : ToyExp → ℤ
  | .lit n => n
  | .plus e₁ e₂ => toyInterp e₁ + toyInterp e₂
  | .minus e₁ e₂ => toyInterp e₁ - toyInterp e₂
  | .mult e₁ e₂ => toyInterp e₁ * toyInterp e₂

/-- Compiler `compile : Exp → Program` of `TOY-COMPILER` (`lst:toy_compiler`, lines 1647–1650). -/
public def toyCompile : ToyExp → List ToyInstr
  | .lit n => [.push n]
  | .plus e₁ e₂ => toyCompile e₂ ++ toyCompile e₁ ++ [.add]
  | .minus e₁ e₂ => toyCompile e₂ ++ toyCompile e₁ ++ [.sub]
  | .mult e₁ e₂ => toyCompile e₂ ++ toyCompile e₁ ++ [.mult]

/-- Stack-machine executor `exec : Program × Stack → Stack` (`lst:toy_compiler`,
lines 1651–1655). -/
public def toyExec : List ToyInstr → List ℤ → List ℤ
  | [], s => s
  | .push n :: p, s => toyExec p (n :: s)
  | .add :: p, n₁ :: n₂ :: s => toyExec p ((n₁ + n₂) :: s)
  | .sub :: p, n₁ :: n₂ :: s => toyExec p ((n₁ - n₂) :: s)
  | .mult :: p, n₁ :: n₂ :: s => toyExec p ((n₁ * n₂) :: s)
  | _ :: p, s => toyExec p s

/-- **Section 5 Case-Study Main Verification Goal (`main.tex:1736-1738`)**: compiling an
expression `e` followed by any program `p` executes identically to running `p` on the stack with
`I(e)` pushed onto `s`. -/
public theorem toyCompiler_exec_append (e : ToyExp) (p : List ToyInstr) (s : List ℤ) :
    toyExec (toyCompile e ++ p) s = toyExec p (toyInterp e :: s) := by
  induction e generalizing p s with
  | lit n => rfl
  | plus e₁ e₂ ih₁ ih₂ =>
    simp only [toyCompile, toyInterp, List.append_assoc, List.cons_append, List.nil_append]
    rw [ih₂, ih₁]; rfl
  | minus e₁ e₂ ih₁ ih₂ =>
    simp only [toyCompile, toyInterp, List.append_assoc, List.cons_append, List.nil_append]
    rw [ih₂, ih₁]; rfl
  | mult e₁ e₂ ih₁ ih₂ =>
    simp only [toyCompile, toyInterp, List.append_assoc, List.cons_append, List.nil_append]
    rw [ih₂, ih₁]; rfl

/-- **Section 5 Compiler Correctness Corollary (`main.tex:1731-1733`)**: executing `compile(e)` on
the empty stack produces the singleton stack `[I(e)]`. -/
public theorem toyCompiler_correct (e : ToyExp) :
    toyExec (toyCompile e) [] = [toyInterp e] := by
  simpa [toyExec] using toyCompiler_exec_append e [] []

end

end Papers.arxiv_2604_19475
