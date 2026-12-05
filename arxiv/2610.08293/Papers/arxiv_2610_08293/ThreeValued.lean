module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "On Three-Valued
   Dependence-Like Logics", arXiv:2610.08293 (v1), https://arxiv.org/abs/2610.08293, DOI:
   https://doi.org/10.12775/LLP.2026.016. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08293.Infectious

/-!
# Three-Valued Dependence-Like Logics $\mathbf{K_3^d}$ and $\mathbf{LP^d}$

Defines the logical matrices for classical logic ($\mathbf{CL}$), weak Kleene ($\mathbf{K_3^w}$),
paraconsistent weak Kleene ($\mathbf{PWK}$), strong Kleene ($\mathbf{K_3}$), the logic of paradox
($\mathbf{LP}$), and Petrukhin's three-valued dependence-like logics $\mathbf{K_3^d}$ and
$\mathbf{LP^d}$ on `KleeneThreeChain`, and proves all semantic characterizations, expressibility
identities, paracompleteness/paraconsistency/tautology theorems, and separation results of
Section 2.

## Main declarations

- `Papers.arxiv_2610_08293.classicalMatrix`, `Papers.arxiv_2610_08293.k3wMatrix`,
  `Papers.arxiv_2610_08293.pwkMatrix`, `Papers.arxiv_2610_08293.k3Matrix`,
  `Papers.arxiv_2610_08293.lpMatrix`, `Papers.arxiv_2610_08293.k3dMatrix`,
  `Papers.arxiv_2610_08293.lpdMatrix`: logical matrices on `Bool` and `KleeneThreeChain`.
- `Papers.arxiv_2610_08293.k3w_setSetRel_iff`, `Papers.arxiv_2610_08293.pwk_setSetRel_iff`:
  variable-inclusion characterization of $\mathbf{K_3^w}$ and $\mathbf{PWK}$ via $\mathbf{CL}$.
- `Papers.arxiv_2610_08293.wkImp_unique_infectious`,
  `Papers.arxiv_2610_08293.wkNeg_unique_infectious`: uniqueness of weak Kleene–Bochvar
  implication and negation among infectious three-valued connectives extending classical truth
  tables.
- `Papers.arxiv_2610_08293.dep3_and_expressible`,
  `Papers.arxiv_2610_08293.dep3_or_expressible`,
  `Papers.arxiv_2610_08293.dep3_imp_expressible`: interdefinability of $\wedge, \vee, \rightarrow$
  in $\mathbf{K_3^d}$ and $\mathbf{LP^d}$.
- `Papers.arxiv_2610_08293.k3d_isParacomplete`, `Papers.arxiv_2610_08293.k3d_no_tautologies`,
  `Papers.arxiv_2610_08293.lpd_isParaconsistent`,
  `Papers.arxiv_2610_08293.lpd_tautology_iff_classical`: fundamental meta-logical properties of
  $\mathbf{K_3^d}$ and $\mathbf{LP^d}$.
- `Papers.arxiv_2610_08293.k3_mp_like_valid`, `Papers.arxiv_2610_08293.k3d_mp_like_not_valid`,
  `Papers.arxiv_2610_08293.lp_neg_imp_valid`,
  `Papers.arxiv_2610_08293.lpd_neg_imp_not_valid`: consequence separations between
  $\mathbf{K_3}$ and $\mathbf{K_3^d}$ and between $\mathbf{LP}$ and $\mathbf{LP^d}$.

## Source correspondence

- `Dependence.tex` (`arXiv:2610.08293v1`), Section 2:
  - Matrices of $\mathbf{K_3^w}$ and $\mathbf{PWK}$ and their corollaries to Ciuni–Ferguson–Szmuc.
  - Rosser–Turquette standard classicality conditions and uniqueness of weak Kleene–Bochvar
    implication and negation.
  - Truth tables and entailment relations $\models_{\mathbf{K_3^d}}$ and $\models_{\mathbf{LP^d}}$.
  - Proposition 2.1, Proposition 2.2 (items 1–4), and Proposition 2.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

open FirstOrder FirstOrder.Language MatrixLogic

section ClassicalMatrix

/-- Classical Boolean algebraic structure for `propLang` on `Bool`. -/
@[instance_reducible]
def classicalStruct : propLang.Structure Bool where
  funMap := fun {n} f ts ↦
    match n, f, ts with
    | 0, f, _ => Empty.elim f
    | 1, PropUnaryOp.neg, ts => !(ts 0)
    | 2, PropBinaryOp.and, ts => ts 0 && ts 1
    | 2, PropBinaryOp.or, ts => ts 0 || ts 1
    | 2, PropBinaryOp.imp, ts => !(ts 0) || ts 1
    | _ + 3, f, _ => Empty.elim f
  RelMap _ _ := False

/-- Local `propLang.Structure Bool` instance using `classicalStruct`. -/
@[instance_reducible]
local instance instClassicalStruct : propLang.Structure Bool :=
  classicalStruct

/-- Classical two-valued logical matrix $\mathbf{CL} = \langle \{0, 1\}, \{\neg, \wedge, \vee,
\rightarrow\}, \{1\} \rangle$. -/
def classicalMatrix : LogicalMatrix propLang Bool where
  designated := {true}

variable {P : Type*}

/-- Classical realization of a variable `p`. -/
@[simp, grind =]
theorem realize_classical_var (v : P → Bool) (p : P) :
    (PropFormula.var p).realize (M := Bool) v = v p := rfl

/-- Classical realization of `neg A`. -/
@[simp, grind =]
theorem realize_classical_neg (v : P → Bool) (A : PropFormula P) :
    (PropFormula.neg A).realize (M := Bool) v = !(A.realize (M := Bool) v) := rfl

/-- Classical realization of `and A B`. -/
@[simp, grind =]
theorem realize_classical_and (v : P → Bool) (A B : PropFormula P) :
    (PropFormula.and A B).realize (M := Bool) v =
      (A.realize (M := Bool) v && B.realize (M := Bool) v) := rfl

/-- Classical realization of `or A B`. -/
@[simp, grind =]
theorem realize_classical_or (v : P → Bool) (A B : PropFormula P) :
    (PropFormula.or A B).realize (M := Bool) v =
      (A.realize (M := Bool) v || B.realize (M := Bool) v) := rfl

/-- Classical realization of `imp A B`. -/
@[simp, grind =]
theorem realize_classical_imp (v : P → Bool) (A B : PropFormula P) :
    (PropFormula.imp A B).realize (M := Bool) v =
      (!(A.realize (M := Bool) v) || B.realize (M := Bool) v) := rfl

end ClassicalMatrix

section ThreeValuedOperations

/-- Weak Kleene–Bochvar negation on `KleeneThreeChain` (`bot ↦ top`, `mid ↦ mid`, `top ↦ bot`). -/
def wkNeg (a : KleeneThreeChain) : KleeneThreeChain :=
  KleeneThreeChain.inv a

/-- Weak Kleene–Bochvar infectious conjunction on `KleeneThreeChain`. -/
def wkAnd : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid
  | _, .mid => .mid
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, .top => .top

/-- Weak Kleene–Bochvar infectious disjunction on `KleeneThreeChain`. -/
def wkOr : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid
  | _, .mid => .mid
  | .top, _ => .top
  | _, .top => .top
  | .bot, .bot => .bot

/-- Weak Kleene–Bochvar infectious implication on `KleeneThreeChain`. -/
def wkImp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .mid, _ => .mid
  | _, .mid => .mid
  | .bot, _ => .top
  | .top, .top => .top
  | .top, .bot => .bot

/-- Strong Kleene implication $\max(\neg a, b)$ on `KleeneThreeChain`. -/
def skImp (a b : KleeneThreeChain) : KleeneThreeChain :=
  KleeneThreeChain.sup (KleeneThreeChain.inv a) b

/-- Definitional expansion of `wkNeg`. -/
theorem wkNeg_def (a : KleeneThreeChain) : wkNeg a = KleeneThreeChain.inv a := rfl

/-- Definitional expansion of `skImp`. -/
theorem skImp_def (a b : KleeneThreeChain) :
    skImp a b = KleeneThreeChain.sup (KleeneThreeChain.inv a) b := rfl

/-- `wkAnd` returns `.mid` when its left argument is `.mid`. -/
@[simp, grind =]
theorem wkAnd_mid_left (b : KleeneThreeChain) : wkAnd .mid b = .mid := rfl

/-- `wkAnd` returns `.mid` when its right argument is `.mid`. -/
@[simp, grind =]
theorem wkAnd_mid_right (a : KleeneThreeChain) : wkAnd a .mid = .mid := by
  cases a <;> rfl

/-- `wkOr` returns `.mid` when its left argument is `.mid`. -/
@[simp, grind =]
theorem wkOr_mid_left (b : KleeneThreeChain) : wkOr .mid b = .mid := rfl

/-- `wkOr` returns `.mid` when its right argument is `.mid`. -/
@[simp, grind =]
theorem wkOr_mid_right (a : KleeneThreeChain) : wkOr a .mid = .mid := by
  cases a <;> rfl

/-- `wkImp` returns `.mid` when its left argument is `.mid`. -/
@[simp, grind =]
theorem wkImp_mid_left (b : KleeneThreeChain) : wkImp .mid b = .mid := rfl

/-- `wkImp` returns `.mid` when its right argument is `.mid`. -/
@[simp, grind =]
theorem wkImp_mid_right (a : KleeneThreeChain) : wkImp a .mid = .mid := by
  cases a <;> rfl

/-- Rosser–Turquette standard classicality conditions for connectives on a matrix with carrier
`V` and designated set `D`. -/
def IsRosserTurquetteClassical {V : Type*} (D : Set V)
    (fNeg : V → V) (fAnd fOr fImp : V → V → V) : Prop :=
  (∀ x y, fAnd x y ∈ D ↔ x ∈ D ∧ y ∈ D) ∧
  (∀ x y, fOr x y ∉ D ↔ x ∉ D ∧ y ∉ D) ∧
  (∀ x, fNeg x ∈ D ↔ x ∉ D) ∧
  (∀ x y, fImp x y ∉ D ↔ x ∈ D ∧ y ∉ D)

/-- `wkImp` is the unique three-valued infectious implication on `KleeneThreeChain` agreeing with
classical implication on `{.bot, .top}`. -/
theorem wkImp_unique_infectious (f : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain)
    (hinf_l : ∀ y, f .mid y = .mid) (hinf_r : ∀ x, f x .mid = .mid)
    (h00 : f .bot .bot = .top) (h01 : f .bot .top = .top)
    (h10 : f .top .bot = .bot) (h11 : f .top .top = .top) :
    f = wkImp := by
  funext x y
  cases x <;> cases y <;> simp only [wkImp, hinf_l, hinf_r, h00, h01, h10, h11]

/-- `wkNeg` is the unique three-valued infectious negation on `KleeneThreeChain` agreeing with
classical negation on `{.bot, .top}`. -/
theorem wkNeg_unique_infectious (f : KleeneThreeChain → KleeneThreeChain)
    (hinf : f .mid = .mid) (h0 : f .bot = .top) (h1 : f .top = .bot) :
    f = wkNeg := by
  funext x
  cases x <;> simp only [wkNeg_def, KleeneThreeChain.inv_bot, KleeneThreeChain.inv_mid,
    KleeneThreeChain.inv_top, hinf, h0, h1]

end ThreeValuedOperations

section WeakKleeneAndPWK

/-- Weak Kleene / PWK algebraic structure on `KleeneThreeChain` with infectious `.mid`. -/
@[instance_reducible]
def k3wStruct : propLang.Structure KleeneThreeChain where
  funMap := fun {n} f ts ↦
    match n, f, ts with
    | 0, f, _ => Empty.elim f
    | 1, PropUnaryOp.neg, ts => wkNeg (ts 0)
    | 2, PropBinaryOp.and, ts => wkAnd (ts 0) (ts 1)
    | 2, PropBinaryOp.or, ts => wkOr (ts 0) (ts 1)
    | 2, PropBinaryOp.imp, ts => wkImp (ts 0) (ts 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap _ _ := False

/-- Local `propLang.Structure KleeneThreeChain` instance using `k3wStruct`. -/
@[instance_reducible]
local instance instK3WStruct : propLang.Structure KleeneThreeChain :=
  k3wStruct

local instance instPropLangEmptyZero : IsEmpty (propLang.Functions 0) :=
  inferInstanceAs (IsEmpty Empty)

/-- Local `propLang.Structure (Option Bool)` instance using `infectiousStruct`. -/
@[instance_reducible]
local instance instOptBoolStruct : propLang.Structure (Option Bool) :=
  @infectiousStruct propLang Bool instPropLangEmptyZero classicalStruct

/-- Logical matrix for weak Kleene logic $\mathbf{K_3^w}$ with designated set `{.top}`. -/
def k3wMatrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top}

/-- Logical matrix for paraconsistent weak Kleene logic $\mathbf{PWK}$ with designated set
`{.top, .mid}`. -/
def pwkMatrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top, .mid}

/-- `.mid` is an infectious value of `k3wStruct`. -/
theorem isInfectiousValue_mid_k3w :
    IsInfectiousValue propLang KleeneThreeChain .mid := by
  intro n f ts ⟨j, hj⟩
  match n, f, ts with
  | 0, f, _ => exact Empty.elim f
  | 1, PropUnaryOp.neg, ts =>
    fin_cases j
    have hj0 : ts 0 = .mid := hj
    change wkNeg (ts 0) = KleeneThreeChain.mid
    rw [hj0]; rfl
  | 2, PropBinaryOp.and, ts =>
    fin_cases j
    · have hj0 : ts 0 = .mid := hj
      change wkAnd (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj0]; rfl
    · have hj1 : ts 1 = .mid := hj
      change wkAnd (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj1]; exact wkAnd_mid_right _
  | 2, PropBinaryOp.or, ts =>
    fin_cases j
    · have hj0 : ts 0 = .mid := hj
      change wkOr (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj0]; rfl
    · have hj1 : ts 1 = .mid := hj
      change wkOr (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj1]; exact wkOr_mid_right _
  | 2, PropBinaryOp.imp, ts =>
    fin_cases j
    · have hj0 : ts 0 = .mid := hj
      change wkImp (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj0]; rfl
    · have hj1 : ts 1 = .mid := hj
      change wkImp (ts 0) (ts 1) = KleeneThreeChain.mid; rw [hj1]; exact wkImp_mid_right _
  | _ + 3, f, _ => exact Empty.elim f

/-- $\mathbf{K_3^w}$ is an infectious logic. -/
theorem k3w_isInfectiousLogic (P : Type*) :
    IsInfectiousLogic propLang P (k3wMatrix.setSetRel P) :=
  ⟨KleeneThreeChain, k3wStruct, inferInstance, k3wMatrix, ⟨.mid, isInfectiousValue_mid_k3w⟩, rfl⟩

/-- $\mathbf{PWK}$ is an infectious logic. -/
theorem pwk_isInfectiousLogic (P : Type*) :
    IsInfectiousLogic propLang P (pwkMatrix.setSetRel P) :=
  ⟨KleeneThreeChain, k3wStruct, inferInstance, pwkMatrix, ⟨.mid, isInfectiousValue_mid_k3w⟩, rfl⟩

/-- Canonical bijection between `Option Bool` (with infectious `none`) and `KleeneThreeChain`. -/
def optionBoolEquivKleene : Option Bool ≃ KleeneThreeChain where
  toFun
    | none => .mid
    | some false => .bot
    | some true => .top
  invFun
    | .mid => none
    | .bot => some false
    | .top => some true
  left_inv x := by cases x with | none => rfl | some b => cases b <;> rfl
  right_inv x := by cases x <;> rfl

/-- `optionBoolEquivKleene` commutes with term realization between
`infectiousStruct propLang Bool` and `k3wStruct`. -/
theorem optionBoolEquivKleene_realize {P : Type*} (v : P → Option Bool) (A : PropFormula P) :
    optionBoolEquivKleene (A.realize (M := Option Bool) v) =
      A.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v) := by
  induction A using PropFormula.propInduction with
  | hvar p => rfl
  | hneg A ih =>
    have hL : (PropFormula.neg A).realize (M := Option Bool) v =
        @infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 1 PropUnaryOp.neg
          ![A.realize (M := Option Bool) v] :=
      congrArg (@infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 1
        PropUnaryOp.neg) (funext fun i ↦ by fin_cases i; rfl)
    have hR : (PropFormula.neg A).realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v) =
        wkNeg (A.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v)) := rfl
    rw [hL, hR, ← ih]
    cases A.realize (M := Option Bool) v with
    | none => rfl
    | some b => cases b <;> rfl
  | hand A B ihA ihB =>
    have hL : (PropFormula.and A B).realize (M := Option Bool) v =
        @infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2 PropBinaryOp.and
          ![A.realize (M := Option Bool) v, B.realize (M := Option Bool) v] :=
      congrArg (@infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2
        PropBinaryOp.and) (funext fun i ↦ by fin_cases i <;> rfl)
    have hR : (PropFormula.and A B).realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v) =
        wkAnd (A.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v))
          (B.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v)) := rfl
    rw [hL, hR, ← ihA, ← ihB]
    cases A.realize (M := Option Bool) v <;>
      cases B.realize (M := Option Bool) v <;>
      first | rfl | rename_i b₁; cases b₁ <;> rfl | rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> rfl
  | hor A B ihA ihB =>
    have hL : (PropFormula.or A B).realize (M := Option Bool) v =
        @infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2 PropBinaryOp.or
          ![A.realize (M := Option Bool) v, B.realize (M := Option Bool) v] :=
      congrArg (@infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2
        PropBinaryOp.or) (funext fun i ↦ by fin_cases i <;> rfl)
    have hR : (PropFormula.or A B).realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v) =
        wkOr (A.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v))
          (B.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v)) := rfl
    rw [hL, hR, ← ihA, ← ihB]
    cases A.realize (M := Option Bool) v <;>
      cases B.realize (M := Option Bool) v <;>
      first | rfl | rename_i b₁; cases b₁ <;> rfl | rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> rfl
  | himp A B ihA ihB =>
    have hL : (PropFormula.imp A B).realize (M := Option Bool) v =
        @infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2 PropBinaryOp.imp
          ![A.realize (M := Option Bool) v, B.realize (M := Option Bool) v] :=
      congrArg (@infectiousFunMap propLang Bool instPropLangEmptyZero classicalStruct 2
        PropBinaryOp.imp) (funext fun i ↦ by fin_cases i <;> rfl)
    have hR : (PropFormula.imp A B).realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v) =
        wkImp (A.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v))
          (B.realize (M := KleeneThreeChain) (optionBoolEquivKleene ∘ v)) := rfl
    rw [hL, hR, ← ihA, ← ihB]
    cases A.realize (M := Option Bool) v <;>
      cases B.realize (M := Option Bool) v <;>
      first | rfl | rename_i b₁; cases b₁ <;> rfl | rename_i b₁ b₂; cases b₁ <;> cases b₂ <;> rfl

/-- Consequence in $\mathbf{K_3^w}$ agrees with `infectiousMatrixS classicalMatrix`. -/
theorem k3w_setSetRel_iff_infectiousS {P : Type*} (Γ Δ : Set (PropFormula P)) :
    k3wMatrix.setSetRel P Γ Δ ↔
      (@infectiousMatrixS propLang Bool instPropLangEmptyZero classicalStruct inferInstance
        classicalMatrix).setSetRel P Γ Δ := by
  let : propLang.Structure Bool := classicalStruct
  rw [LogicalMatrix.setSetRel_iff, LogicalMatrix.setSetRel_iff]
  constructor
  · intro hK v hvΓ
    obtain ⟨δ, hδΔ, hδtop⟩ := hK (optionBoolEquivKleene ∘ v) fun γ hγ ↦ by
      have hγdes := hvΓ γ hγ
      rw [mem_infectiousMatrixS_designated_iff] at hγdes
      obtain ⟨d, hd, hγd⟩ := hγdes
      simp only [classicalMatrix, Set.mem_singleton_iff] at hd
      subst hd
      rw [← optionBoolEquivKleene_realize, hγd]
      rfl
    refine ⟨δ, hδΔ, ?_⟩
    rw [mem_infectiousMatrixS_designated_iff]
    rw [← optionBoolEquivKleene_realize] at hδtop
    exact ⟨true, rfl, optionBoolEquivKleene.injective hδtop⟩
  · intro hS v hvΓ
    let v' : P → Option Bool := fun p ↦ optionBoolEquivKleene.symm (v p)
    have hv_eq : optionBoolEquivKleene ∘ v' = v := by
      funext p; exact optionBoolEquivKleene.apply_symm_apply (v p)
    obtain ⟨δ, hδΔ, hδdes⟩ := hS v' fun γ hγ ↦ by
      have htop : γ.realize v = .top := hvΓ γ hγ
      rw [← hv_eq, ← optionBoolEquivKleene_realize] at htop
      rw [mem_infectiousMatrixS_designated_iff]
      exact ⟨true, rfl, optionBoolEquivKleene.injective htop⟩
    rw [mem_infectiousMatrixS_designated_iff] at hδdes
    obtain ⟨d, hd, hδd⟩ := hδdes
    simp only [classicalMatrix, Set.mem_singleton_iff] at hd
    subst hd
    refine ⟨δ, hδΔ, ?_⟩
    rw [← hv_eq, ← optionBoolEquivKleene_realize, hδd]
    rfl

/-- Consequence in $\mathbf{PWK}$ agrees with `infectiousMatrixT classicalMatrix`. -/
theorem pwk_setSetRel_iff_infectiousT {P : Type*} (Γ Δ : Set (PropFormula P)) :
    pwkMatrix.setSetRel P Γ Δ ↔
      (@infectiousMatrixT propLang Bool instPropLangEmptyZero classicalStruct inferInstance
        classicalMatrix).setSetRel P Γ Δ := by
  let : propLang.Structure Bool := classicalStruct
  rw [LogicalMatrix.setSetRel_iff, LogicalMatrix.setSetRel_iff]
  constructor
  · intro hP v hvΓ
    obtain ⟨δ, hδΔ, hδD⟩ := hP (optionBoolEquivKleene ∘ v) fun γ hγ ↦ by
      have hγdes := hvΓ γ hγ
      rw [mem_infectiousMatrixT_designated_iff] at hγdes
      rw [← optionBoolEquivKleene_realize]
      rcases hγdes with hnone | ⟨d, hd, hγd⟩
      · rw [hnone]; exact Or.inr rfl
      · simp only [classicalMatrix, Set.mem_singleton_iff] at hd
        subst hd
        rw [hγd]; exact Or.inl rfl
    refine ⟨δ, hδΔ, ?_⟩
    rw [mem_infectiousMatrixT_designated_iff]
    rw [← optionBoolEquivKleene_realize] at hδD
    rcases hδD with htop | hmid
    · exact Or.inr ⟨true, rfl, optionBoolEquivKleene.injective htop⟩
    · exact Or.inl (optionBoolEquivKleene.injective hmid)
  · intro hT v hvΓ
    let v' : P → Option Bool := fun p ↦ optionBoolEquivKleene.symm (v p)
    have hv_eq : optionBoolEquivKleene ∘ v' = v := by
      funext p; exact optionBoolEquivKleene.apply_symm_apply (v p)
    obtain ⟨δ, hδΔ, hδD⟩ := hT v' fun γ hγ ↦ by
      have hγD := hvΓ γ hγ
      rw [← hv_eq, ← optionBoolEquivKleene_realize] at hγD
      rw [mem_infectiousMatrixT_designated_iff]
      rcases hγD with htop | hmid
      · exact Or.inr ⟨true, rfl, optionBoolEquivKleene.injective htop⟩
      · exact Or.inl (optionBoolEquivKleene.injective hmid)
    rw [mem_infectiousMatrixT_designated_iff] at hδD
    refine ⟨δ, hδΔ, ?_⟩
    rw [← hv_eq, ← optionBoolEquivKleene_realize]
    rcases hδD with hnone | ⟨d, hd, hδd⟩
    · rw [hnone]; exact Or.inr rfl
    · simp only [classicalMatrix, Set.mem_singleton_iff] at hd
      subst hd
      rw [hδd]; exact Or.inl rfl

/-- **Corollary (Ciuni & Carrara 2016; Ciuni, Ferguson, & Szmuc 2019)**:
$\Gamma \models_{\mathbf{K_3^w}} \Delta$ iff there is $\Delta' \subseteq \Delta$ with
$\mathrm{var}(\Delta') \subseteq \mathrm{var}(\Gamma)$ and
$\Gamma \models_{\mathbf{CL}} \Delta'$. -/
theorem k3w_setSetRel_iff {P : Type*} (Γ Δ : Set (PropFormula P)) :
    k3wMatrix.setSetRel P Γ Δ ↔
      ∃ Δ' ⊆ Δ, (⋃ φ ∈ Δ', φ.vars) ⊆ (⋃ γ ∈ Γ, γ.vars) ∧
        @LogicalMatrix.setSetRel propLang Bool classicalStruct inferInstance
          classicalMatrix P Γ Δ' :=
  (k3w_setSetRel_iff_infectiousS Γ Δ).trans
    (@ciuni_ferguson_szmuc_S propLang Bool instPropLangEmptyZero classicalStruct
      inferInstance classicalMatrix P Γ Δ)

/-- **Corollary (Ciuni & Carrara 2016; Ciuni, Ferguson, & Szmuc 2019)**:
$\Gamma \models_{\mathbf{PWK}} \Delta$ iff there is $\Gamma' \subseteq \Gamma$ with
$\mathrm{var}(\Gamma') \subseteq \mathrm{var}(\Delta)$ and
$\Gamma' \models_{\mathbf{CL}} \Delta$. -/
theorem pwk_setSetRel_iff {P : Type*} (Γ Δ : Set (PropFormula P)) :
    pwkMatrix.setSetRel P Γ Δ ↔
      ∃ Γ' ⊆ Γ, (⋃ γ ∈ Γ', γ.vars) ⊆ (⋃ δ ∈ Δ, δ.vars) ∧
        @LogicalMatrix.setSetRel propLang Bool classicalStruct inferInstance
          classicalMatrix P Γ' Δ :=
  (pwk_setSetRel_iff_infectiousT Γ Δ).trans
    (@ciuni_ferguson_szmuc_T propLang Bool instPropLangEmptyZero classicalStruct
      inferInstance classicalMatrix P Γ Δ)

/-- Sufficient variable-inclusion condition for $\mathbf{K_3^w}$ consequence. -/
theorem k3w_setSetRel_of_vars_subset {P : Type*} {Γ Δ : Set (PropFormula P)}
    (hvars : (⋃ δ ∈ Δ, δ.vars) ⊆ (⋃ γ ∈ Γ, γ.vars))
    (hCL : @LogicalMatrix.setSetRel propLang Bool classicalStruct inferInstance
      classicalMatrix P Γ Δ) :
    k3wMatrix.setSetRel P Γ Δ :=
  (k3w_setSetRel_iff Γ Δ).mpr ⟨Δ, Set.Subset.rfl, hvars, hCL⟩

/-- Sufficient variable-inclusion condition for $\mathbf{PWK}$ consequence. -/
theorem pwk_setSetRel_of_vars_subset {P : Type*} {Γ Δ : Set (PropFormula P)}
    (hvars : (⋃ γ ∈ Γ, γ.vars) ⊆ (⋃ δ ∈ Δ, δ.vars))
    (hCL : @LogicalMatrix.setSetRel propLang Bool classicalStruct inferInstance
      classicalMatrix P Γ Δ) :
    pwkMatrix.setSetRel P Γ Δ :=
  (pwk_setSetRel_iff Γ Δ).mpr ⟨Γ, Set.Subset.rfl, hvars, hCL⟩

end WeakKleeneAndPWK

section StrongKleeneAndLP

/-- Strong Kleene / LP algebraic structure on `KleeneThreeChain`. -/
@[instance_reducible]
def k3Struct : propLang.Structure KleeneThreeChain where
  funMap := fun {n} f ts ↦
    match n, f, ts with
    | 0, f, _ => Empty.elim f
    | 1, PropUnaryOp.neg, ts => KleeneThreeChain.inv (ts 0)
    | 2, PropBinaryOp.and, ts => KleeneThreeChain.inf (ts 0) (ts 1)
    | 2, PropBinaryOp.or, ts => KleeneThreeChain.sup (ts 0) (ts 1)
    | 2, PropBinaryOp.imp, ts => skImp (ts 0) (ts 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap _ _ := False

/-- Local `propLang.Structure KleeneThreeChain` instance using `k3Struct`. -/
@[instance_reducible]
local instance instK3Struct : propLang.Structure KleeneThreeChain :=
  k3Struct

/-- Strong Kleene logical matrix $\mathbf{K_3}$ with designated set `{.top}`. -/
def k3Matrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top}

/-- Logic of Paradox matrix $\mathbf{LP}$ with designated set `{.top, .mid}`. -/
def lpMatrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top, .mid}

/-- **Proposition 2.3, Item (1)**: $\neg p_1 \vee p_2 \models_{\mathbf{K_3}} p_1 \rightarrow p_2$.
-/
theorem k3_mp_like_valid {P : Type*} (p₁ p₂ : P) :
    k3Matrix.setFmlaRel P
      {PropFormula.or (PropFormula.neg (PropFormula.var p₁)) (PropFormula.var p₂)}
      (PropFormula.imp (PropFormula.var p₁) (PropFormula.var p₂)) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v hΓ
  exact hΓ (PropFormula.or (PropFormula.neg (PropFormula.var p₁)) (PropFormula.var p₂))
    (Set.mem_singleton _)

/-- **Proposition 2.3, Item (3)**:
$\neg(p_1 \rightarrow p_2) \models_{\mathbf{LP}} \neg(\neg p_1 \vee p_2)$. -/
theorem lp_neg_imp_valid {P : Type*} (p₁ p₂ : P) :
    lpMatrix.setFmlaRel P
      {PropFormula.neg (PropFormula.imp (PropFormula.var p₁) (PropFormula.var p₂))}
      (PropFormula.neg (PropFormula.or (PropFormula.neg (PropFormula.var p₁))
        (PropFormula.var p₂))) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v hΓ
  exact hΓ (PropFormula.neg (PropFormula.imp (PropFormula.var p₁) (PropFormula.var p₂)))
    (Set.mem_singleton _)

end StrongKleeneAndLP

section DependenceLogics

/-- Petrukhin's three-valued dependence-like algebraic structure on `KleeneThreeChain`, combining
strong Kleene $\wedge, \vee$ with weak Kleene–Bochvar $\neg$ and $\rightarrow$. -/
@[instance_reducible]
def dep3Struct : propLang.Structure KleeneThreeChain where
  funMap := fun {n} f ts ↦
    match n, f, ts with
    | 0, f, _ => Empty.elim f
    | 1, PropUnaryOp.neg, ts => wkNeg (ts 0)
    | 2, PropBinaryOp.and, ts => KleeneThreeChain.inf (ts 0) (ts 1)
    | 2, PropBinaryOp.or, ts => KleeneThreeChain.sup (ts 0) (ts 1)
    | 2, PropBinaryOp.imp, ts => wkImp (ts 0) (ts 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap _ _ := False

/-- Local `propLang.Structure KleeneThreeChain` instance using `dep3Struct`. -/
@[instance_reducible]
local instance instDep3Struct : propLang.Structure KleeneThreeChain :=
  dep3Struct

/-- Logical matrix for $\mathbf{K_3^d}$ with designated set `{.top}`. -/
def k3dMatrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top}

/-- Logical matrix for $\mathbf{LP^d}$ with designated set `{.top, .mid}` (all values $\neq 0$). -/
def lpdMatrix : LogicalMatrix propLang KleeneThreeChain where
  designated := {.top, .mid}

variable {P : Type*}

/-- Realization of a variable under `dep3Struct`. -/
@[simp, grind =]
theorem realize_dep3_var (v : P → KleeneThreeChain) (p : P) :
    (PropFormula.var p).realize (M := KleeneThreeChain) v = v p := rfl

/-- Realization of `neg A` under `dep3Struct`. -/
@[simp, grind =]
theorem realize_dep3_neg (v : P → KleeneThreeChain) (A : PropFormula P) :
    (PropFormula.neg A).realize (M := KleeneThreeChain) v =
      wkNeg (A.realize (M := KleeneThreeChain) v) := rfl

/-- Realization of `and A B` under `dep3Struct`. -/
@[simp, grind =]
theorem realize_dep3_and (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.and A B).realize (M := KleeneThreeChain) v =
      KleeneThreeChain.inf (A.realize (M := KleeneThreeChain) v)
        (B.realize (M := KleeneThreeChain) v) := rfl

/-- Realization of `or A B` under `dep3Struct`. -/
@[simp, grind =]
theorem realize_dep3_or (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.or A B).realize (M := KleeneThreeChain) v =
      KleeneThreeChain.sup (A.realize (M := KleeneThreeChain) v)
        (B.realize (M := KleeneThreeChain) v) := rfl

/-- Realization of `imp A B` under `dep3Struct`. -/
@[simp, grind =]
theorem realize_dep3_imp (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.imp A B).realize (M := KleeneThreeChain) v =
      wkImp (A.realize (M := KleeneThreeChain) v)
        (B.realize (M := KleeneThreeChain) v) := rfl

/-- `dep3Struct` has no infectious truth value (unlike $\mathbf{K_3^w}$ and $\mathbf{PWK}$). -/
theorem not_hasInfectiousValue_dep3Struct :
    ¬ HasInfectiousValue propLang KleeneThreeChain := by
  rintro ⟨i, hi⟩
  cases i with
  | bot =>
    have h := hi 2 PropBinaryOp.or ![.bot, .top] ⟨0, rfl⟩
    cases h
  | mid =>
    have h := hi 2 PropBinaryOp.or ![.mid, .top] ⟨0, rfl⟩
    cases h
  | top =>
    have h := hi 2 PropBinaryOp.and ![.top, .bot] ⟨0, rfl⟩
    cases h

/-- **Proposition 2.1 (, Part 1)**:
$v(A \wedge B) = v(\neg(\neg A \vee \neg B))$ for every valuation in $\mathbf{K_3^d}$ and
$\mathbf{LP^d}$. -/
theorem dep3_and_expressible (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.and A B).realize (M := KleeneThreeChain) v =
      (PropFormula.neg (PropFormula.or (PropFormula.neg A) (PropFormula.neg B))).realize
        (M := KleeneThreeChain) v := by
  simp only [realize_dep3_and, realize_dep3_neg, realize_dep3_or, wkNeg]
  cases A.realize (M := KleeneThreeChain) v <;>
    cases B.realize (M := KleeneThreeChain) v <;> rfl

/-- **Proposition 2.1 (, Part 2)**:
$v(A \vee B) = v(\neg(\neg A \wedge \neg B))$ for every valuation in $\mathbf{K_3^d}$ and
$\mathbf{LP^d}$. -/
theorem dep3_or_expressible (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.or A B).realize (M := KleeneThreeChain) v =
      (PropFormula.neg (PropFormula.and (PropFormula.neg A) (PropFormula.neg B))).realize
        (M := KleeneThreeChain) v := by
  simp only [realize_dep3_or, realize_dep3_neg, realize_dep3_and, wkNeg]
  cases A.realize (M := KleeneThreeChain) v <;>
    cases B.realize (M := KleeneThreeChain) v <;> rfl

/-- **Proposition 2.1 (, Part 3)**:
$v(A \rightarrow B) = v((\neg A \vee B) \wedge (A \vee \neg A) \wedge (B \vee \neg B))$ for every
valuation in $\mathbf{K_3^d}$ and $\mathbf{LP^d}$. -/
theorem dep3_imp_expressible (v : P → KleeneThreeChain) (A B : PropFormula P) :
    (PropFormula.imp A B).realize (M := KleeneThreeChain) v =
      (PropFormula.and
        (PropFormula.and (PropFormula.or (PropFormula.neg A) B)
          (PropFormula.or A (PropFormula.neg A)))
        (PropFormula.or B (PropFormula.neg B))).realize (M := KleeneThreeChain) v := by
  simp only [realize_dep3_imp, realize_dep3_and, realize_dep3_or, realize_dep3_neg, wkNeg]
  cases A.realize (M := KleeneThreeChain) v <;>
    cases B.realize (M := KleeneThreeChain) v <;> rfl

/-- A consequence relation `R` is paraconsistent iff $A, \neg A \not\models_{\mathbf{R}} B$ for
some formulas $A$ and $B$ (Priest 2002). -/
def IsParaconsistent {P : Type*} (R : SetSetRelation propLang P) : Prop :=
  ∃ A B : PropFormula P, ¬ R {A, PropFormula.neg A} {B}

/-- A consequence relation `R` is paracomplete iff $\not\models_{\mathbf{R}} A \vee \neg A$ for
some formula $A$ (Sette & Carnielli 1995). -/
def IsParacomplete {P : Type*} (R : SetSetRelation propLang P) : Prop :=
  ∃ A : PropFormula P, ¬ R ∅ {PropFormula.or A (PropFormula.neg A)}

/-- **Proposition 2.2, Item (1)**: $\mathbf{K_3^d}$ is paracomplete. -/
theorem k3d_isParacomplete [Nonempty P] :
    IsParacomplete (k3dMatrix.setSetRel P) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  refine ⟨PropFormula.var p, ?_⟩
  rw [LogicalMatrix.setSetRel_iff]
  push Not
  refine ⟨fun _ ↦ .mid, fun _ h ↦ False.elim h, ?_⟩
  intro δ hδ
  simp only [Set.mem_singleton_iff] at hδ
  subst hδ
  intro htop
  cases htop

/-- Under the constant valuation assigning `.mid` to every variable, every formula evaluates to
`.mid` in `dep3Struct`. -/
theorem realize_dep3_const_mid (A : PropFormula P) :
    A.realize (M := KleeneThreeChain) (fun _ ↦ .mid) = .mid := by
  induction A using PropFormula.propInduction with
  | hvar _ => rfl
  | hneg _ ih => simp only [realize_dep3_neg, ih]; rfl
  | hand _ _ ihA ihB => simp only [realize_dep3_and, ihA, ihB]; rfl
  | hor _ _ ihA ihB => simp only [realize_dep3_or, ihA, ihB]; rfl
  | himp _ _ ihA ihB => simp only [realize_dep3_imp, ihA, ihB]; rfl

/-- **Proposition 2.2, Item (2)**: $\mathbf{K_3^d}$ has no tautologies. -/
theorem k3d_no_tautologies (A : PropFormula P) :
    ¬ k3dMatrix.setFmlaRel P ∅ A := by
  rw [LogicalMatrix.setFmlaRel_iff]
  push Not
  refine ⟨fun _ ↦ .mid, fun _ h ↦ False.elim h, ?_⟩
  rw [realize_dep3_const_mid]
  intro htop
  cases htop

/-- **Proposition 2.2, Item (3)**: $\mathbf{LP^d}$ is paraconsistent. -/
theorem lpd_isParaconsistent [Nontrivial P] :
    IsParaconsistent (lpdMatrix.setSetRel P) := by
  obtain ⟨p₁, p₂, hne⟩ := exists_pair_ne P
  refine ⟨PropFormula.var p₁, PropFormula.var p₂, ?_⟩
  rw [LogicalMatrix.setSetRel_iff]
  push Not
  classical
  refine ⟨fun p ↦ if p = p₁ then .mid else .bot, ?_, ?_⟩
  · intro γ hγ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · simp only [realize_dep3_var, ↓reduceIte]; exact Or.inr rfl
    · simp only [realize_dep3_neg, realize_dep3_var, ↓reduceIte]; exact Or.inr rfl
  · intro δ hδ
    simp only [Set.mem_singleton_iff] at hδ
    subst hδ
    simp only [realize_dep3_var, hne.symm, ↓reduceIte]
    rintro (h | h) <;> cases h

/-- Auxiliary collapse projection from `KleeneThreeChain` to `Bool` mapping `.top` and `.mid` to
`true` and `.bot` to `false` (Epstein's proof of tautology coincidence for $\mathbf{LP^d}$). -/
def kleeneToClassicalCollapse : KleeneThreeChain → Bool
  | .top => true
  | .mid => true
  | .bot => false

/-- Simultaneous structural induction step in Proposition 2.2 (4): if `v(A) = .bot` then
`w(A) = false`, and if `v(A) = .top` then `w(A) = true`. -/
theorem dep3_collapse_preserves_classical (v : P → KleeneThreeChain) (A : PropFormula P) :
    (A.realize (M := KleeneThreeChain) v = .bot →
      @Term.realize propLang Bool classicalStruct P (kleeneToClassicalCollapse ∘ v) A = false) ∧
    (A.realize (M := KleeneThreeChain) v = .top →
      @Term.realize propLang Bool classicalStruct P (kleeneToClassicalCollapse ∘ v) A = true) := by
  induction A using PropFormula.propInduction with
  | hvar p =>
    simp only [realize_dep3_var]
    cases hv : v p <;> constructor <;> intro h
    · change kleeneToClassicalCollapse (v p) = false; rw [hv]; rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · change kleeneToClassicalCollapse (v p) = true; rw [hv]; rfl
  | hneg A ih =>
    simp only [realize_dep3_neg, realize_classical_neg, wkNeg]
    cases hA : A.realize (M := KleeneThreeChain) v <;> constructor <;> intro h
    · cases h
    · rw [ih.1 hA]; rfl
    · cases h
    · cases h
    · rw [ih.2 hA]; rfl
    · cases h
  | hand A B ihA ihB =>
    simp only [realize_dep3_and, realize_classical_and]
    cases hA : A.realize (M := KleeneThreeChain) v <;>
      cases hB : B.realize (M := KleeneThreeChain) v <;> constructor <;> intro h
    · rw [ihA.1 hA]; rfl
    · cases h
    · rw [ihA.1 hA]; rfl
    · cases h
    · rw [ihA.1 hA]; rfl
    · cases h
    · rw [ihB.1 hB, Bool.and_false]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihB.1 hB, Bool.and_false]
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihA.2 hA, ihB.2 hB]; rfl
  | hor A B ihA ihB =>
    simp only [realize_dep3_or, realize_classical_or]
    cases hA : A.realize (M := KleeneThreeChain) v <;>
      cases hB : B.realize (M := KleeneThreeChain) v <;> constructor <;> intro h
    · rw [ihA.1 hA, ihB.1 hB]; rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihB.2 hB, Bool.or_true]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihB.2 hB, Bool.or_true]
    · cases h
    · rw [ihA.2 hA]; rfl
    · cases h
    · rw [ihA.2 hA]; rfl
    · cases h
    · rw [ihA.2 hA]; rfl
  | himp A B ihA ihB =>
    simp only [realize_dep3_imp, realize_classical_imp]
    cases hA : A.realize (M := KleeneThreeChain) v <;>
      cases hB : B.realize (M := KleeneThreeChain) v <;> constructor <;> intro h
    · cases h
    · rw [ihA.1 hA]; rfl
    · cases h
    · cases h
    · cases h
    · rw [ihB.2 hB, Bool.or_true]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihA.2 hA, ihB.1 hB]; rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [ihB.2 hB, Bool.or_true]

/-- **Proposition 2.2, Item (4)**: $\mathbf{LP^d}$ and $\mathbf{CL}$ have the exact same
tautologies. -/
theorem lpd_tautology_iff_classical (A : PropFormula P) :
    lpdMatrix.setFmlaRel P ∅ A ↔
      @LogicalMatrix.setFmlaRel propLang Bool classicalStruct inferInstance
        classicalMatrix P ∅ A := by
  let : propLang.Structure Bool := classicalStruct
  rw [LogicalMatrix.setFmlaRel_iff, LogicalMatrix.setFmlaRel_iff]
  constructor
  · intro hLP w _
    let v : P → KleeneThreeChain := fun p ↦ if w p then .top else .bot
    have hv_eq : ∀ B : PropFormula P,
        B.realize (M := KleeneThreeChain) v =
          if @Term.realize propLang Bool classicalStruct P w B then .top else .bot := by
      intro B
      induction B using PropFormula.propInduction with
      | hvar p => rfl
      | hneg B ih =>
        simp only [realize_dep3_neg, realize_classical_neg, ih]
        by_cases hB : @Term.realize propLang Bool classicalStruct P w B = true <;>
          simp only [hB, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> rfl
      | hand B C ihB ihC =>
        simp only [realize_dep3_and, realize_classical_and, ihB, ihC]
        by_cases hB : @Term.realize propLang Bool classicalStruct P w B = true <;>
          by_cases hC : @Term.realize propLang Bool classicalStruct P w C = true <;>
          simp only [hB, hC, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.and_false,
            Bool.false_eq_true] <;> rfl
      | hor B C ihB ihC =>
        simp only [realize_dep3_or, realize_classical_or, ihB, ihC]
        by_cases hB : @Term.realize propLang Bool classicalStruct P w B = true <;>
          by_cases hC : @Term.realize propLang Bool classicalStruct P w C = true <;>
          simp only [hB, hC, ↓reduceIte, Bool.true_or, Bool.false_or, Bool.or_true,
            Bool.false_eq_true] <;> rfl
      | himp B C ihB ihC =>
        simp only [realize_dep3_imp, realize_classical_imp, ihB, ihC]
        by_cases hB : @Term.realize propLang Bool classicalStruct P w B = true <;>
          by_cases hC : @Term.realize propLang Bool classicalStruct P w C = true <;>
          simp only [hB, hC, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.true_or,
            Bool.false_or, Bool.or_true, Bool.false_eq_true] <;> rfl
    have hA := hLP v (fun _ h ↦ False.elim h)
    rw [hv_eq A] at hA
    by_cases hAw : @Term.realize propLang Bool classicalStruct P w A = true
    · exact hAw
    · simp only [hAw, Bool.false_eq_true, ↓reduceIte] at hA
      rcases hA with h | h <;> cases h
  · intro hCL v _
    cases hAv : A.realize (M := KleeneThreeChain) v with
    | top => exact Or.inl rfl
    | mid => exact Or.inr rfl
    | bot =>
      have hfalse := (dep3_collapse_preserves_classical v A).1 hAv
      have htrue := hCL (kleeneToClassicalCollapse ∘ v) (fun _ h ↦ False.elim h)
      rw [hfalse] at htrue
      cases htrue

/-- **Proposition 2.3, Item (2)**:
$\neg p_1 \vee p_2 \not\models_{\mathbf{K_3^d}} p_1 \rightarrow p_2$ whenever $p_1 \neq p_2$. -/
theorem k3d_mp_like_not_valid {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    ¬ k3dMatrix.setFmlaRel P
      {PropFormula.or (PropFormula.neg (PropFormula.var p₁)) (PropFormula.var p₂)}
      (PropFormula.imp (PropFormula.var p₁) (PropFormula.var p₂)) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  push Not
  classical
  refine ⟨fun p ↦ if p = p₁ then .bot else .mid, ?_, ?_⟩
  · intro γ hγ
    simp only [Set.mem_singleton_iff] at hγ
    subst hγ
    simp only [realize_dep3_or, realize_dep3_neg, realize_dep3_var, ↓reduceIte, hne.symm]
    rfl
  · simp only [realize_dep3_imp, realize_dep3_var, ↓reduceIte, hne.symm]
    intro h
    cases h

/-- **Proposition 2.3, Item (4)**:
$\neg(p_1 \rightarrow p_2) \not\models_{\mathbf{LP^d}} \neg(\neg p_1 \vee p_2)$ whenever
$p_1 \neq p_2$. -/
theorem lpd_neg_imp_not_valid {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    ¬ lpdMatrix.setFmlaRel P
      {PropFormula.neg (PropFormula.imp (PropFormula.var p₁) (PropFormula.var p₂))}
      (PropFormula.neg (PropFormula.or (PropFormula.neg (PropFormula.var p₁))
        (PropFormula.var p₂))) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  push Not
  classical
  refine ⟨fun p ↦ if p = p₁ then .bot else .mid, ?_, ?_⟩
  · intro γ hγ
    simp only [Set.mem_singleton_iff] at hγ
    subst hγ
    simp only [realize_dep3_neg, realize_dep3_imp, realize_dep3_var, ↓reduceIte, hne.symm]
    exact Or.inr rfl
  · simp only [realize_dep3_neg, realize_dep3_or, realize_dep3_var, ↓reduceIte, hne.symm]
    rintro (h | h) <;> cases h

end DependenceLogics

end Papers.arxiv_2610_08293
