module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import PaperLib.GroupTheory.Perm.Bruhat
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Quotient
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Categories of Reduced Decompositions, Sonnet Equations, and Rational Correspondences

This module formalizes the combinatorial categories $\mathcal{A}(3,2)$, $\mathcal{A}(4,2)$, and
$\mathcal{B}(4,2)$ of reduced decompositions of the longest permutation $w_0(n) \in S_n$
(`TauCeti.permCoxeterSystem n`, `Fin.revPerm`), the equivalence $\mathcal{A}(4,2) \simeq
\mathcal{B}(4,2)$ between sonnet and tetrahedron equations, the category of correspondences
$\mathrm{Corr}$ (§6.5), good rational maps on schemes and birational coincidence in
`AlgebraicGeometry.affineZariskiTopology` (§1.3).

## Main declarations

* `Papers.arxiv_2601_18039.RedDecomp`: reduced decompositions
  `(TauCeti.permCoxeterSystem n).ReducedWord Fin.revPerm`.
* `Papers.arxiv_2601_18039.natCard_redDecomp_three` and
  `Papers.arxiv_2601_18039.natCard_redDecomp_four`: exact cardinalities $|A(3,2)| = 2$ and
  $|A(4,2)| = 16$.
* `Papers.arxiv_2601_18039.CatA32`, `Papers.arxiv_2601_18039.CatA42`,
  `Papers.arxiv_2601_18039.CatB42`, `Papers.arxiv_2601_18039.catA42EquivCatB42`, and
  `Papers.arxiv_2601_18039.projCatA42ToCatB42_isEquivalence`.
* `Papers.arxiv_2601_18039.SonnetEquation`, `Papers.arxiv_2601_18039.TetrahedronEquation`,
  and `Papers.arxiv_2601_18039.sonnetEquationEquivTetrahedronEquation`.
* `Papers.arxiv_2601_18039.corrComp`, `Papers.arxiv_2601_18039.corrId`, and
  `Papers.arxiv_2601_18039.CorrSpace`: category of correspondences (§6.5).
* `Papers.arxiv_2601_18039.GoodRationalMap`, `Papers.arxiv_2601_18039.GoodRationalCorr`,
  `Papers.arxiv_2601_18039.IsGoodAffineCorr`, `isGoodAffineCorr_corrComp_of_continuousOn`,
  and `Papers.arxiv_2601_18039.BirationalEq`: good rational maps/correspondences,
  Zariski-continuous affine correspondence composition, and birational equivalence in
  `AlgebraicGeometry.affineZariskiTopology` (§1.3).

## Source correspondence

* Section 1.2 (`bz-wronskians6.tex:232-358`): `RedDecomp`, `CatA32`, `CatA42`, `pathCPlus`,
  `pathCMinus`, `SonnetEquation`.
* Section 1.3 (`bz-wronskians6.tex:359-387`): `GoodRationalMap`, `IsGoodAffineCorr`,
  `BirationalEq`.
* Section 1.4 (`bz-wronskians6.tex:388-413`): `B42Obj`, `natCard_b42Obj`, `CatB42`,
  `projCatA42ToCatB42_isEquivalence`, `TetrahedronEquation`.
* Section 6.5 (`bz-wronskians6.tex:1065-1086`): `corrComp`, `corrId`, `CorrSpace`.

## Formalization Notes

* Sections 1.2 and 6.6 (`bz-wronskians6.tex:258, 340, 1088`) claim that $A(4,2)$ has $14$
  elements. In fact $|A(4,2)| = 16$ (`natCard_redDecomp_four`): the chains $C_+$ and $C_-$ cover
  $14$ decompositions, omitting $(213213)$ and $(312312)$, while $B(4,2)$ has $8$ elements
  (`natCard_b42Obj`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open CategoryTheory TauCeti

/-! ### 1. Reduced Decompositions of $w_0(n) \in S_n$ (§1.2) -/

section ReducedDecompositions

/-- The type $A(n, 2)$ of all reduced decompositions of the longest element `Fin.revPerm` in
`TauCeti.permCoxeterSystem n`. -/
abbrev RedDecomp (n : ℕ) : Type :=
  (TauCeti.permCoxeterSystem n).ReducedWord (Fin.revPerm : Equiv.Perm (Fin n))

/-- A word `u : List (Fin (n - 1))` lies in `RedDecomp n` iff its length is `n.choose 2` and its
transposition product equals `Fin.revPerm`. -/
theorem mem_redDecomp_iff {n : ℕ} (u : List (Fin (n - 1))) :
    ((TauCeti.permCoxeterSystem n).IsReduced u ∧
        (TauCeti.permCoxeterSystem n).wordProd u = Fin.revPerm) ↔
      u.length = n.choose 2 ∧
        (u.map TauCeti.BraidGroup.transposition).prod = Fin.revPerm := by
  rw [TauCeti.permCoxeterSystem_wordProd, CoxeterSystem.IsReduced]
  constructor
  · rintro ⟨hlen, hprod⟩
    refine ⟨?_, hprod⟩
    rw [TauCeti.permCoxeterSystem_wordProd, hprod, Equiv.Perm.length_revPerm] at hlen
    exact hlen.symm
  · rintro ⟨hlen, hprod⟩
    refine ⟨?_, hprod⟩
    rw [TauCeti.permCoxeterSystem_wordProd, hprod, Equiv.Perm.length_revPerm, hlen]

/-- Computable step evaluating adjacent transposition `s_i` on `x : Fin n`. -/
def swapAdj {n : ℕ} (i : Fin (n - 1)) (x : Fin n) : Fin n :=
  if x.val = i.val then ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  else if x.val = i.val + 1 then ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  else x

theorem swapAdj_eq {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    swapAdj i x = TauCeti.BraidGroup.transposition i x := by
  apply Fin.ext
  rw [TauCeti.BraidGroup.val_transposition_apply]
  dsimp [swapAdj]
  split_ifs <;> rfl

/-- Computable evaluation of a word product of adjacent transpositions on `x : Fin n`. -/
def applyWord {n : ℕ} (u : List (Fin (n - 1))) (x : Fin n) : Fin n :=
  u.foldr swapAdj x

theorem applyWord_eq {n : ℕ} (u : List (Fin (n - 1))) (x : Fin n) :
    applyWord u x = (u.map TauCeti.BraidGroup.transposition).prod x := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [applyWord, List.foldr_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [swapAdj_eq]
    exact congrArg (TauCeti.BraidGroup.transposition a) ih

theorem prod_transposition_eq_revPerm_iff {n : ℕ} (u : List (Fin (n - 1))) :
    (u.map TauCeti.BraidGroup.transposition).prod = Fin.revPerm ↔
      ∀ x : Fin n, applyWord u x = x.rev := by
  constructor
  · intro h x
    rw [applyWord_eq, h, Fin.revPerm_apply]
  · intro h
    ext x
    rw [← applyWord_eq, h x, Fin.revPerm_apply]

/-- Explicit reduced decomposition `(121)` in $A(3,2)$. -/
def red3_121 : RedDecomp 3 :=
  ⟨[0, 1, 0], (mem_redDecomp_iff [0, 1, 0]).mpr
    ⟨rfl, (prod_transposition_eq_revPerm_iff [0, 1, 0]).mpr (by decide)⟩⟩

/-- Explicit reduced decomposition `(212)` in $A(3,2)$. -/
def red3_212 : RedDecomp 3 :=
  ⟨[1, 0, 1], (mem_redDecomp_iff [1, 0, 1]).mpr
    ⟨rfl, (prod_transposition_eq_revPerm_iff [1, 0, 1]).mpr (by decide)⟩⟩

private theorem list_len_three_fin2 (u : List (Fin 2)) (hu : u.length = 3)
    (hp : ∀ x : Fin 3, applyWord u x = x.rev) :
    u = [0, 1, 0] ∨ u = [1, 0, 1] := by
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  all_goals simp at hu
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | (left; rfl)
    | (right; rfl)
    | exact absurd hp (by decide)

/-- Every reduced decomposition in $A(3,2)$ is either `(121)` or `(212)` (§1.2, L240–242). -/
theorem redDecomp_three_eq (u : RedDecomp 3) : u = red3_121 ∨ u = red3_212 := by
  have h := (mem_redDecomp_iff u.1).mp u.2
  rcases list_len_three_fin2 u.1 h.1
      ((prod_transposition_eq_revPerm_iff u.1).mp h.2) with h0 | h1
  · left; exact Subtype.ext h0
  · right; exact Subtype.ext h1

/-- Equivalence `Fin 2 ≃ RedDecomp 3`. -/
def fin2EquivRedDecompThree : Fin 2 ≃ RedDecomp 3 where
  toFun
    | 0 => red3_121
    | 1 => red3_212
  invFun u := if u = red3_121 then 0 else 1
  left_inv x := by
    fin_cases x
    · simp
    · have hne : red3_212 ≠ red3_121 := by
        intro h
        have := congrArg Subtype.val h
        simp [red3_212, red3_121] at this
      simp [hne]
  right_inv u := by
    rcases redDecomp_three_eq u with rfl | rfl
    · simp
    · have hne : red3_212 ≠ red3_121 := by
        intro h
        have := congrArg Subtype.val h
        simp [red3_212, red3_121] at this
      simp [hne]

/-- Exact cardinality $|A(3,2)| = 2$ (§1.2, L240–242). -/
theorem natCard_redDecomp_three : Nat.card (RedDecomp 3) = 2 := by
  simpa using (Nat.card_congr fin2EquivRedDecompThree).symm

/-- Object type of $\mathcal{A}(4,2)$ containing all $16$ reduced decompositions of
$w_0(4) \in S_4$. -/
inductive A42Obj : Type
  | w121321 | w212321 | w213231 | w231231 | w231213 | w232123 | w323123 | w321323
  | w123121 | w123212 | w132312 | w132132 | w312132 | w321232 | w213213 | w312312
  deriving DecidableEq

/-- Explicit enumeration of all $16$ objects of `A42Obj`. -/
def a42All : List A42Obj :=
  [.w121321, .w212321, .w213231, .w231231, .w231213, .w232123, .w323123, .w321323,
   .w123121, .w123212, .w132312, .w132132, .w312132, .w321232, .w213213, .w312312]

/-- Equivalence `A42Obj ≃ Fin 16`. -/
def a42ObjEquivFin16 : A42Obj ≃ Fin 16 where
  toFun
    | .w121321 => 0  | .w212321 => 1  | .w213231 => 2  | .w231231 => 3
    | .w231213 => 4  | .w232123 => 5  | .w323123 => 6  | .w321323 => 7
    | .w123121 => 8  | .w123212 => 9  | .w132312 => 10 | .w132132 => 11
    | .w312132 => 12 | .w321232 => 13 | .w213213 => 14 | .w312312 => 15
  invFun k := a42All[k.val]'(by simp [a42All])
  left_inv x := by cases x <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- The reduced word in `List (Fin 3)` associated to each object of `A42Obj`. -/
def A42Obj.word : A42Obj → List (Fin 3)
  | .w121321 => [0, 1, 0, 2, 1, 0]
  | .w212321 => [1, 0, 1, 2, 1, 0]
  | .w213231 => [1, 0, 2, 1, 2, 0]
  | .w231231 => [1, 2, 0, 1, 2, 0]
  | .w231213 => [1, 2, 0, 1, 0, 2]
  | .w232123 => [1, 2, 1, 0, 1, 2]
  | .w323123 => [2, 1, 2, 0, 1, 2]
  | .w321323 => [2, 1, 0, 2, 1, 2]
  | .w123121 => [0, 1, 2, 0, 1, 0]
  | .w123212 => [0, 1, 2, 1, 0, 1]
  | .w132312 => [0, 2, 1, 2, 0, 1]
  | .w132132 => [0, 2, 1, 0, 2, 1]
  | .w312132 => [2, 0, 1, 0, 2, 1]
  | .w321232 => [2, 1, 0, 1, 2, 1]
  | .w213213 => [1, 0, 2, 1, 0, 2]
  | .w312312 => [2, 0, 1, 2, 0, 1]

theorem a42Obj_word_injective : Function.Injective A42Obj.word := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem a42Obj_word_valid (x : A42Obj) :
    (TauCeti.permCoxeterSystem 4).IsReduced x.word ∧
      (TauCeti.permCoxeterSystem 4).wordProd x.word = Fin.revPerm := by
  rw [mem_redDecomp_iff, prod_transposition_eq_revPerm_iff]
  cases x <;> exact ⟨rfl, by decide⟩

private theorem list_len_six_fin3_mem (u : List (Fin 3)) (hu : u.length = 6)
    (hp : ∀ x : Fin 4, applyWord u x = x.rev) :
    ∃ x : A42Obj, u = x.word := by
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩
  all_goals simp at hu
  have hall : ∀ a b c d e f : Fin 3,
      (∀ x : Fin 4, applyWord [a, b, c, d, e, f] x = x.rev) →
      [a, b, c, d, e, f] ∈ a42All.map A42Obj.word := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      exact fun c d e f h ↦ by revert c d e f h; decide
  obtain ⟨x, _, hx⟩ := List.mem_map.mp (hall a b c d e f hp)
  exact ⟨x, hx.symm⟩

/-- Equivalence `A42Obj ≃ RedDecomp 4` realizing all $16$ elements of $A(4,2)$. -/
noncomputable def a42ObjEquivRedDecompFour : A42Obj ≃ RedDecomp 4 :=
  Equiv.ofBijective (fun x ↦ ⟨x.word, a42Obj_word_valid x⟩)
    ⟨fun _ _ h ↦ a42Obj_word_injective (congrArg Subtype.val h), fun r ↦ by
      have h := (mem_redDecomp_iff r.1).mp r.2
      obtain ⟨x, hx⟩ := list_len_six_fin3_mem r.1 h.1
        ((prod_transposition_eq_revPerm_iff r.1).mp h.2)
      exact ⟨x, Subtype.ext hx.symm⟩⟩

/-- Exact cardinality $|A(4,2)| = 16$ (correcting the claim of $14$ elements at
`bz-wronskians6.tex:258, 340, 1088`). -/
theorem natCard_redDecomp_four : Nat.card (RedDecomp 4) = 16 := by
  have h1 : Nat.card (RedDecomp 4) = Nat.card A42Obj :=
    (Nat.card_congr a42ObjEquivRedDecompFour).symm
  have h2 : Nat.card A42Obj = Nat.card (Fin 16) := Nat.card_congr a42ObjEquivFin16
  simpa using h1.trans h2

end ReducedDecompositions

/-! ### 2. Categories $\mathcal{A}(3,2)$, $\mathcal{A}(4,2)$, and $\mathcal{B}(4,2)$ (§1.2, §1.4) -/

section CategoriesAB

/-- Object type of $\mathcal{A}(3,2)$ (§1.2, L243). -/
inductive A32Obj : Type
  | w121 | w212
  deriving DecidableEq

/-- Equivalence between `A32Obj` and `RedDecomp 3`. -/
def a32ObjEquivRedDecompThree : A32Obj ≃ RedDecomp 3 where
  toFun
    | .w121 => red3_121
    | .w212 => red3_212
  invFun u := if u = red3_121 then .w121 else .w212
  left_inv x := by
    cases x
    · simp
    · have hne : red3_212 ≠ red3_121 := by
        intro h
        have := congrArg Subtype.val h
        simp [red3_212, red3_121] at this
      simp [hne]
  right_inv u := by
    rcases redDecomp_three_eq u with rfl | rfl
    · simp
    · have hne : red3_212 ≠ red3_121 := by
        intro h
        have := congrArg Subtype.val h
        simp [red3_212, red3_121] at this
      simp [hne]

/-- Elementary quiver of $\mathcal{A}(3,2)$ with a single arrow $R : (121) \to (212)$ (L244). -/
inductive GenA32 : A32Obj → A32Obj → Type
  | R : GenA32 .w121 .w212
  deriving DecidableEq

instance : Quiver A32Obj := ⟨GenA32⟩

/-- The category $\mathcal{A}(3,2)$ generated by $R : (121) \to (212)$ (§1.2, L243–244). -/
abbrev CatA32 : Type := Paths A32Obj

/-- Uniqueness of the generating arrow `(121) ⟶ (212)` in `CatA32`. -/
theorem catA32_hom_unique (f : Quiver.Path (V := A32Obj) .w121 .w212) :
    f = Quiver.Path.cons (V := A32Obj) Quiver.Path.nil GenA32.R := by
  cases f with
  | cons p e =>
    cases e
    cases p with
    | nil => rfl
    | cons _ e' => cases e'

/-- Elementary generators in $\mathcal{A}(4,2)$: the $8$ directed $R(k)$ moves along $C_+, C_-$ and
the directed $L(k)$ involutions ($1 \le k \le 5$). -/
inductive GenA42 : A42Obj → A42Obj → Type
  | R1_1 : GenA42 .w121321 .w212321
  | R3_1 : GenA42 .w212321 .w213231
  | R3_2 : GenA42 .w231213 .w232123
  | R1_2 : GenA42 .w232123 .w323123
  | R4_1 : GenA42 .w123121 .w123212
  | R2_1 : GenA42 .w123212 .w132312
  | R2_2 : GenA42 .w312132 .w321232
  | R4_2 : GenA42 .w321232 .w321323
  | L3_top_f : GenA42 .w121321 .w123121
  | L3_top_b : GenA42 .w123121 .w121321
  | L2_ul_f : GenA42 .w213231 .w231231
  | L2_ul_b : GenA42 .w231231 .w213231
  | L5_ur_f : GenA42 .w231231 .w231213
  | L5_ur_b : GenA42 .w231213 .w231231
  | L5_ul_f : GenA42 .w213231 .w213213
  | L5_ul_b : GenA42 .w213213 .w213231
  | L2_ur_f : GenA42 .w213213 .w231213
  | L2_ur_b : GenA42 .w231213 .w213213
  | L3_bot_f : GenA42 .w323123 .w321323
  | L3_bot_b : GenA42 .w321323 .w323123
  | L4_ll_f : GenA42 .w132312 .w132132
  | L4_ll_b : GenA42 .w132132 .w132312
  | L1_lr_f : GenA42 .w132132 .w312132
  | L1_lr_b : GenA42 .w312132 .w132132
  | L1_ll_f : GenA42 .w132312 .w312312
  | L1_ll_b : GenA42 .w312312 .w132312
  | L4_lr_f : GenA42 .w312312 .w312132
  | L4_lr_b : GenA42 .w312132 .w312312
  deriving DecidableEq

instance : Quiver A42Obj := ⟨GenA42⟩

/-- Embed a single generator into `Paths A42Obj`. -/
abbrev stepA42 {X Y : A42Obj} (e : GenA42 X Y) : Quiver.Path (V := A42Obj) X Y :=
  @Quiver.Hom.toPath A42Obj _ X Y e

/-- The upper chain $C_+ = L(3) R(1) R(3) L(5) L(2) R(3) R(1) : (121321) \to (321323)$ (L301). -/
def pathCPlus : Quiver.Path (V := A42Obj) .w121321 .w321323 :=
  stepA42 .R1_1 |>.comp (stepA42 .R3_1) |>.comp (stepA42 .L2_ul_f)
    |>.comp (stepA42 .L5_ur_f) |>.comp (stepA42 .R3_2)
    |>.comp (stepA42 .R1_2) |>.comp (stepA42 .L3_bot_f)

/-- The lower chain $C_- = R(4) R(2) L(1) L(4) R(2) R(4) L(3) : (121321) \to (321323)$ (L314). -/
def pathCMinus : Quiver.Path (V := A42Obj) .w121321 .w321323 :=
  stepA42 .L3_top_f |>.comp (stepA42 .R4_1) |>.comp (stepA42 .R2_1)
    |>.comp (stepA42 .L4_ll_f) |>.comp (stepA42 .L1_lr_f)
    |>.comp (stepA42 .R2_2) |>.comp (stepA42 .R4_2)

/-- Defining relations on $\mathcal{A}(4,2)$: $L(i)^2 = \mathrm{Id}$, $L(i)L(j) = L(j)L(i)$ for
$|i - j| \ge 2$, and the sonnet relation $C_+ = C_-$ (L316–326). -/
inductive RelA42 : HomRel (Paths A42Obj)
  | L3_top_fb : RelA42 ((stepA42 .L3_top_f).comp (stepA42 .L3_top_b))
      (Quiver.Path.nil (V := A42Obj))
  | L3_top_bf : RelA42 ((stepA42 .L3_top_b).comp (stepA42 .L3_top_f))
      (Quiver.Path.nil (V := A42Obj))
  | L2_ul_fb : RelA42 ((stepA42 .L2_ul_f).comp (stepA42 .L2_ul_b))
      (Quiver.Path.nil (V := A42Obj))
  | L2_ul_bf : RelA42 ((stepA42 .L2_ul_b).comp (stepA42 .L2_ul_f))
      (Quiver.Path.nil (V := A42Obj))
  | L5_ur_fb : RelA42 ((stepA42 .L5_ur_f).comp (stepA42 .L5_ur_b))
      (Quiver.Path.nil (V := A42Obj))
  | L5_ur_bf : RelA42 ((stepA42 .L5_ur_b).comp (stepA42 .L5_ur_f))
      (Quiver.Path.nil (V := A42Obj))
  | L5_ul_fb : RelA42 ((stepA42 .L5_ul_f).comp (stepA42 .L5_ul_b))
      (Quiver.Path.nil (V := A42Obj))
  | L5_ul_bf : RelA42 ((stepA42 .L5_ul_b).comp (stepA42 .L5_ul_f))
      (Quiver.Path.nil (V := A42Obj))
  | L2_ur_fb : RelA42 ((stepA42 .L2_ur_f).comp (stepA42 .L2_ur_b))
      (Quiver.Path.nil (V := A42Obj))
  | L2_ur_bf : RelA42 ((stepA42 .L2_ur_b).comp (stepA42 .L2_ur_f))
      (Quiver.Path.nil (V := A42Obj))
  | L3_bot_fb : RelA42 ((stepA42 .L3_bot_f).comp (stepA42 .L3_bot_b))
      (Quiver.Path.nil (V := A42Obj))
  | L3_bot_bf : RelA42 ((stepA42 .L3_bot_b).comp (stepA42 .L3_bot_f))
      (Quiver.Path.nil (V := A42Obj))
  | L4_ll_fb : RelA42 ((stepA42 .L4_ll_f).comp (stepA42 .L4_ll_b))
      (Quiver.Path.nil (V := A42Obj))
  | L4_ll_bf : RelA42 ((stepA42 .L4_ll_b).comp (stepA42 .L4_ll_f))
      (Quiver.Path.nil (V := A42Obj))
  | L1_lr_fb : RelA42 ((stepA42 .L1_lr_f).comp (stepA42 .L1_lr_b))
      (Quiver.Path.nil (V := A42Obj))
  | L1_lr_bf : RelA42 ((stepA42 .L1_lr_b).comp (stepA42 .L1_lr_f))
      (Quiver.Path.nil (V := A42Obj))
  | L1_ll_fb : RelA42 ((stepA42 .L1_ll_f).comp (stepA42 .L1_ll_b))
      (Quiver.Path.nil (V := A42Obj))
  | L1_ll_bf : RelA42 ((stepA42 .L1_ll_b).comp (stepA42 .L1_ll_f))
      (Quiver.Path.nil (V := A42Obj))
  | L4_lr_fb : RelA42 ((stepA42 .L4_lr_f).comp (stepA42 .L4_lr_b))
      (Quiver.Path.nil (V := A42Obj))
  | L4_lr_bf : RelA42 ((stepA42 .L4_lr_b).comp (stepA42 .L4_lr_f))
      (Quiver.Path.nil (V := A42Obj))
  | comm_upper : RelA42 ((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f))
      ((stepA42 .L5_ul_f).comp (stepA42 .L2_ur_f))
  | comm_lower : RelA42 ((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f))
      ((stepA42 .L1_ll_f).comp (stepA42 .L4_lr_f))
  | sonnet : RelA42 pathCPlus pathCMinus

/-- The category $\mathcal{A}(4,2)$ (§1.2, L257–330). -/
abbrev CatA42 : Type := CategoryTheory.Quotient RelA42

/-- The $8$ quotient objects $B(4,2) = A(4,2) / {\sim_L}$ (§1.4, L394–395). -/
inductive B42Obj : Type
  | b121321 | b212321 | b213231 | b232123 | b123212 | b132312 | b321232 | b321323
  deriving DecidableEq

/-- Explicit enumeration of all $8$ objects of `B42Obj`. -/
def b42All : List B42Obj :=
  [.b121321, .b212321, .b213231, .b232123, .b123212, .b132312, .b321232, .b321323]

/-- Equivalence `B42Obj ≃ Fin 8`. -/
def b42ObjEquivFin8 : B42Obj ≃ Fin 8 where
  toFun
    | .b121321 => 0 | .b212321 => 1 | .b213231 => 2 | .b232123 => 3
    | .b123212 => 4 | .b132312 => 5 | .b321232 => 6 | .b321323 => 7
  invFun k := b42All[k.val]'(by simp [b42All])
  left_inv x := by cases x <;> rfl
  right_inv k := by fin_cases k <;> rfl

theorem natCard_b42Obj : Nat.card B42Obj = 8 := by
  simpa using Nat.card_congr b42ObjEquivFin8

/-- Canonical projection $A(4,2) \to B(4,2)$ identifying $L$-equivalent words. -/
def A42Obj.toB42 : A42Obj → B42Obj
  | .w121321 | .w123121 => .b121321
  | .w212321 => .b212321
  | .w213231 | .w231231 | .w231213 | .w213213 => .b213231
  | .w232123 => .b232123
  | .w123212 => .b123212
  | .w132312 | .w132132 | .w312132 | .w312312 => .b132312
  | .w321232 => .b321232
  | .w323123 | .w321323 => .b321323

/-- Elementary generators in $\mathcal{B}(4,2)$ ($8$ $R$-arrows). -/
inductive GenB42 : B42Obj → B42Obj → Type
  | R1_1 : GenB42 .b121321 .b212321
  | R3_1 : GenB42 .b212321 .b213231
  | R3_2 : GenB42 .b213231 .b232123
  | R1_2 : GenB42 .b232123 .b321323
  | R4_1 : GenB42 .b121321 .b123212
  | R2_1 : GenB42 .b123212 .b132312
  | R2_2 : GenB42 .b132312 .b321232
  | R4_2 : GenB42 .b321232 .b321323
  deriving DecidableEq

instance : Quiver B42Obj := ⟨GenB42⟩

/-- Embed a single generator into `Paths B42Obj`. -/
abbrev stepB42 {X Y : B42Obj} (e : GenB42 X Y) : Quiver.Path (V := B42Obj) X Y :=
  @Quiver.Hom.toPath B42Obj _ X Y e

/-- Upper tetrahedron path $RRRR$ in `Paths B42Obj`. -/
def pathCPlusB : Quiver.Path (V := B42Obj) .b121321 .b321323 :=
  stepB42 .R1_1 |>.comp (stepB42 .R3_1) |>.comp (stepB42 .R3_2) |>.comp (stepB42 .R1_2)

/-- Lower tetrahedron path $RRRR$ in `Paths B42Obj`. -/
def pathCMinusB : Quiver.Path (V := B42Obj) .b121321 .b321323 :=
  stepB42 .R4_1 |>.comp (stepB42 .R2_1) |>.comp (stepB42 .R2_2) |>.comp (stepB42 .R4_2)

/-- Generating tetrahedron relation on `Paths B42Obj`. -/
inductive RelB42 : HomRel (Paths B42Obj)
  | tetra : RelB42 pathCPlusB pathCMinusB

/-- The quotient category $\mathcal{B}(4,2)$ (§1.4, L395). -/
abbrev CatB42 : Type := CategoryTheory.Quotient RelB42

private abbrev objA (x : A42Obj) : Paths A42Obj := (Paths.of A42Obj).obj x

private abbrev objB (b : B42Obj) : Paths B42Obj := (Paths.of B42Obj).obj b

private def unA (x : Paths A42Obj) : A42Obj := x

private def unB (b : Paths B42Obj) : B42Obj := b

private lemma unA_objA (x : A42Obj) : unA (objA x) = x := rfl

private lemma unB_objB (b : B42Obj) : unB (objB b) = b := rfl

private def genA42ToCatB {X Y : A42Obj} :
    GenA42 X Y →
      ((CategoryTheory.Quotient.functor RelB42).obj (objB X.toB42) ⟶
        (CategoryTheory.Quotient.functor RelB42).obj (objB Y.toB42))
  | .R1_1 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R1_1)
  | .R3_1 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R3_1)
  | .R3_2 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R3_2)
  | .R1_2 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R1_2)
  | .R4_1 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R4_1)
  | .R2_1 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R2_1)
  | .R2_2 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R2_2)
  | .R4_2 => (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R4_2)
  | .L3_top_f => 𝟙 _ | .L3_top_b => 𝟙 _
  | .L2_ul_f => 𝟙 _  | .L2_ul_b => 𝟙 _
  | .L5_ur_f => 𝟙 _  | .L5_ur_b => 𝟙 _
  | .L5_ul_f => 𝟙 _  | .L5_ul_b => 𝟙 _
  | .L2_ur_f => 𝟙 _  | .L2_ur_b => 𝟙 _
  | .L3_bot_f => 𝟙 _ | .L3_bot_b => 𝟙 _
  | .L4_ll_f => 𝟙 _  | .L4_ll_b => 𝟙 _
  | .L1_lr_f => 𝟙 _  | .L1_lr_b => 𝟙 _
  | .L1_ll_f => 𝟙 _  | .L1_ll_b => 𝟙 _
  | .L4_lr_f => 𝟙 _  | .L4_lr_b => 𝟙 _

private def pathsA42ToCatB42 : Paths A42Obj ⥤ CatB42 :=
  Paths.lift
    { obj := fun x ↦ (CategoryTheory.Quotient.functor RelB42).obj (objB x.toB42)
      map := fun e ↦ genA42ToCatB e }

private lemma pathsA42ToCatB42_comp {X Y Z : A42Obj}
    (f : Quiver.Path (V := A42Obj) X Y) (g : Quiver.Path (V := A42Obj) Y Z) :
    pathsA42ToCatB42.map (f.comp g : Quiver.Path (V := A42Obj) X Z) =
      pathsA42ToCatB42.map (f : Quiver.Path (V := A42Obj) X Y) ≫
        pathsA42ToCatB42.map (g : Quiver.Path (V := A42Obj) Y Z) :=
  pathsA42ToCatB42.map_comp
    (f : (Paths.of A42Obj).obj X ⟶ (Paths.of A42Obj).obj Y)
    (g : (Paths.of A42Obj).obj Y ⟶ (Paths.of A42Obj).obj Z)

private lemma pathsA42ToCatB42_cons {X Y Z : A42Obj}
    (p : Quiver.Path (V := A42Obj) X Y) (e : GenA42 Y Z) :
    pathsA42ToCatB42.map (p.cons e : Quiver.Path (V := A42Obj) X Z) =
      pathsA42ToCatB42.map (p : Quiver.Path (V := A42Obj) X Y) ≫ genA42ToCatB e :=
  rfl

private lemma pathsA42ToCatB42_step {X Y : A42Obj} (e : GenA42 X Y) :
    pathsA42ToCatB42.map (stepA42 e : Quiver.Path (V := A42Obj) X Y) = genA42ToCatB e := by
  dsimp [pathsA42ToCatB42, stepA42]
  rw [Paths.lift_toPath]

private lemma pathsA42ToCatB42_nil (X : A42Obj) :
    pathsA42ToCatB42.map (Quiver.Path.nil (V := A42Obj) : Quiver.Path (V := A42Obj) X X) =
      𝟙 ((CategoryTheory.Quotient.functor RelB42).obj (objB X.toB42)) :=
  rfl

private lemma qB_comp {X Y Z : B42Obj}
    (f : Quiver.Path (V := B42Obj) X Y) (g : Quiver.Path (V := B42Obj) Y Z) :
    (CategoryTheory.Quotient.functor RelB42).map (f.comp g : Quiver.Path (V := B42Obj) X Z) =
      (CategoryTheory.Quotient.functor RelB42).map (f : Quiver.Path (V := B42Obj) X Y) ≫
        (CategoryTheory.Quotient.functor RelB42).map (g : Quiver.Path (V := B42Obj) Y Z) :=
  (CategoryTheory.Quotient.functor RelB42).map_comp
    (f : (Paths.of B42Obj).obj X ⟶ (Paths.of B42Obj).obj Y)
    (g : (Paths.of B42Obj).obj Y ⟶ (Paths.of B42Obj).obj Z)

private theorem pathsA42ToCatB42_rel {X Y : Paths A42Obj} {f g : X ⟶ Y}
    (h : RelA42 f g) : pathsA42ToCatB42.map f = pathsA42ToCatB42.map g := by
  cases h with
  | sonnet =>
    have ht :
        (CategoryTheory.Quotient.functor RelB42).map
            (pathCPlusB : Quiver.Path (V := B42Obj) .b121321 .b321323) =
          (CategoryTheory.Quotient.functor RelB42).map
            (pathCMinusB : Quiver.Path (V := B42Obj) .b121321 .b321323) :=
      CategoryTheory.Quotient.sound RelB42 .tetra
    change
      ((((((CategoryTheory.Quotient.functor RelB42).map (stepB42 .R1_1) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R3_1)) ≫
        𝟙 _) ≫ 𝟙 _) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R3_2)) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R1_2)) ≫ 𝟙 _ =
      ((((((𝟙 _ ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R4_1)) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R2_1)) ≫
        𝟙 _) ≫ 𝟙 _) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R2_2)) ≫
        (CategoryTheory.Quotient.functor RelB42).map (stepB42 .R4_2))
    simp only [Category.id_comp, Category.comp_id]
    simpa only [pathCPlusB, pathCMinusB, qB_comp, Category.assoc] using ht
  | _ => exact rfl

/-- Canonical projection functor $\mathcal{A}(4,2) \to \mathcal{B}(4,2)$ (§1.4, L409). -/
@[no_expose] def projCatA42ToCatB42 : CatA42 ⥤ CatB42 :=
  CategoryTheory.Quotient.lift RelA42 pathsA42ToCatB42 fun _ _ _ _ h ↦ pathsA42ToCatB42_rel h

private lemma proj_map_of {X Y : A42Obj} (e : GenA42 X Y) :
    projCatA42ToCatB42.map
        ((CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e)) =
      genA42ToCatB e :=
  pathsA42ToCatB42_step e

private def repOfB42 : B42Obj → A42Obj
  | .b121321 => .w121321
  | .b212321 => .w212321
  | .b213231 => .w213231
  | .b232123 => .w232123
  | .b123212 => .w123212
  | .b132312 => .w132312
  | .b321232 => .w321232
  | .b321323 => .w321323

private theorem repOfB42_toB42 (b : B42Obj) : (repOfB42 b).toB42 = b := by
  cases b <;> rfl

private def toRepPath : ∀ x : A42Obj, Quiver.Path (V := A42Obj) x (repOfB42 x.toB42)
  | .w121321 => .nil
  | .w123121 => stepA42 .L3_top_b
  | .w212321 => .nil
  | .w213231 => .nil
  | .w231231 => stepA42 .L2_ul_b
  | .w231213 => (stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b)
  | .w213213 => stepA42 .L5_ul_b
  | .w232123 => .nil
  | .w123212 => .nil
  | .w132312 => .nil
  | .w132132 => stepA42 .L4_ll_b
  | .w312132 => (stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b)
  | .w312312 => stepA42 .L1_ll_b
  | .w321232 => .nil
  | .w321323 => .nil
  | .w323123 => stepA42 .L3_bot_f

private def fromRepPath : ∀ x : A42Obj, Quiver.Path (V := A42Obj) (repOfB42 x.toB42) x
  | .w121321 => .nil
  | .w123121 => stepA42 .L3_top_f
  | .w212321 => .nil
  | .w213231 => .nil
  | .w231231 => stepA42 .L2_ul_f
  | .w231213 => (stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)
  | .w213213 => stepA42 .L5_ul_f
  | .w232123 => .nil
  | .w123212 => .nil
  | .w132312 => .nil
  | .w132132 => stepA42 .L4_ll_f
  | .w312132 => (stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)
  | .w312312 => stepA42 .L1_ll_f
  | .w321232 => .nil
  | .w321323 => .nil
  | .w323123 => stepA42 .L3_bot_b

private theorem relA42_sound {X Y : A42Obj} {f g : Quiver.Path (V := A42Obj) X Y}
    (h : RelA42 f g) :
    (CategoryTheory.Quotient.functor RelA42).map (f : Quiver.Path (V := A42Obj) X Y) =
      (CategoryTheory.Quotient.functor RelA42).map (g : Quiver.Path (V := A42Obj) X Y) :=
  CategoryTheory.Quotient.sound RelA42 h

private lemma qA_nil (X : A42Obj) :
    (CategoryTheory.Quotient.functor RelA42).map
        (Quiver.Path.nil (V := A42Obj) : Quiver.Path (V := A42Obj) X X) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj X)) :=
  (CategoryTheory.Quotient.functor RelA42).map_id ((Paths.of A42Obj).obj X)

private lemma mapA42_comp {X Y Z : A42Obj}
    (f : Quiver.Path (V := A42Obj) X Y) (g : Quiver.Path (V := A42Obj) Y Z) :
    (CategoryTheory.Quotient.functor RelA42).map (f.comp g : Quiver.Path (V := A42Obj) X Z) =
      (CategoryTheory.Quotient.functor RelA42).map (f : Quiver.Path (V := A42Obj) X Y) ≫
        (CategoryTheory.Quotient.functor RelA42).map (g : Quiver.Path (V := A42Obj) Y Z) :=
  (CategoryTheory.Quotient.functor RelA42).map_comp
    (f : (Paths.of A42Obj).obj X ⟶ (Paths.of A42Obj).obj Y)
    (g : (Paths.of A42Obj).obj Y ⟶ (Paths.of A42Obj).obj Z)

private theorem cancel_two_step {A B C : A42Obj} {a : GenA42 A B} {b : GenA42 B C}
    {b' : GenA42 C B} {a' : GenA42 B A}
    (hb : RelA42 ((stepA42 b).comp (stepA42 b')) (Quiver.Path.nil (V := A42Obj)))
    (ha : RelA42 ((stepA42 a).comp (stepA42 a')) (Quiver.Path.nil (V := A42Obj))) :
    (CategoryTheory.Quotient.functor RelA42).map (stepA42 a) ≫
      (CategoryTheory.Quotient.functor RelA42).map (stepA42 b) ≫
      (CategoryTheory.Quotient.functor RelA42).map (stepA42 b') ≫
      (CategoryTheory.Quotient.functor RelA42).map (stepA42 a') =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj A)) := by
  have hmid :
      (CategoryTheory.Quotient.functor RelA42).map (stepA42 b) ≫
          (CategoryTheory.Quotient.functor RelA42).map (stepA42 b') =
        𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj B)) := by
    rw [← mapA42_comp]
    exact (relA42_sound hb).trans (qA_nil B)
  rw [← Category.assoc ((CategoryTheory.Quotient.functor RelA42).map (stepA42 b)), hmid]
  exact (congrArg ((CategoryTheory.Quotient.functor RelA42).map (stepA42 a) ≫ ·)
    (Category.id_comp _)).trans ((mapA42_comp _ _).symm.trans ((relA42_sound ha).trans (qA_nil A)))

private def genB42Path : ∀ {X Y : B42Obj}, GenB42 X Y →
    Quiver.Path (V := A42Obj) (repOfB42 X) (repOfB42 Y)
  | _, _, .R1_1 => stepA42 .R1_1
  | _, _, .R3_1 => stepA42 .R3_1
  | _, _, .R3_2 => (stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f) |>.comp (stepA42 .R3_2)
  | _, _, .R1_2 => (stepA42 .R1_2).comp (stepA42 .L3_bot_f)
  | _, _, .R4_1 => (stepA42 .L3_top_f).comp (stepA42 .R4_1)
  | _, _, .R2_1 => stepA42 .R2_1
  | _, _, .R2_2 => (stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f) |>.comp (stepA42 .R2_2)
  | _, _, .R4_2 => stepA42 .R4_2

private def genB42ToCatA {X Y : B42Obj} (e : GenB42 X Y) :
    ((CategoryTheory.Quotient.functor RelA42).obj (objA (repOfB42 X)) ⟶
      (CategoryTheory.Quotient.functor RelA42).obj (objA (repOfB42 Y))) :=
  (CategoryTheory.Quotient.functor RelA42).map (genB42Path e)

private def pathsB42ToCatA42 : Paths B42Obj ⥤ CatA42 :=
  Paths.lift
    { obj := fun b ↦ (CategoryTheory.Quotient.functor RelA42).obj (objA (repOfB42 b))
      map := fun e ↦ genB42ToCatA e }

private lemma pathsB42ToCatA42_comp {X Y Z : B42Obj}
    (f : Quiver.Path (V := B42Obj) X Y) (g : Quiver.Path (V := B42Obj) Y Z) :
    pathsB42ToCatA42.map (f.comp g : Quiver.Path (V := B42Obj) X Z) =
      pathsB42ToCatA42.map (f : Quiver.Path (V := B42Obj) X Y) ≫
        pathsB42ToCatA42.map (g : Quiver.Path (V := B42Obj) Y Z) :=
  pathsB42ToCatA42.map_comp
    (f : (Paths.of B42Obj).obj X ⟶ (Paths.of B42Obj).obj Y)
    (g : (Paths.of B42Obj).obj Y ⟶ (Paths.of B42Obj).obj Z)

private lemma pathsB42ToCatA42_step {X Y : B42Obj} (e : GenB42 X Y) :
    pathsB42ToCatA42.map (stepB42 e : Quiver.Path (V := B42Obj) X Y) = genB42ToCatA e := by
  dsimp [pathsB42ToCatA42, stepB42]
  rw [Paths.lift_toPath]

private theorem pathsB42ToCatA42_rel {X Y : Paths B42Obj} {f g : X ⟶ Y}
    (h : RelB42 f g) : pathsB42ToCatA42.map f = pathsB42ToCatA42.map g := by
  cases h with
  | tetra =>
    have hs := relA42_sound .sonnet
    simp only [pathCPlus, pathCMinus, mapA42_comp, Category.assoc] at hs
    simp only [pathCPlusB, pathCMinusB, pathsB42ToCatA42_comp, pathsB42ToCatA42_step,
      genB42ToCatA, genB42Path]
    exact hs

/-- Section functor $\mathcal{B}(4,2) \to \mathcal{A}(4,2)$ inverse up to natural isomorphism. -/
@[no_expose] def sectCatB42ToCatA42 : CatB42 ⥤ CatA42 :=
  CategoryTheory.Quotient.lift RelB42 pathsB42ToCatA42 fun _ _ _ _ h ↦ pathsB42ToCatA42_rel h

private lemma sect_map_of {X Y : B42Obj} (e : GenB42 X Y) :
    sectCatB42ToCatA42.map
        ((CategoryTheory.Quotient.functor RelB42).map ((Paths.of B42Obj).map e)) =
      genB42ToCatA e :=
  pathsB42ToCatA42_step e

private def toRep (x : Paths A42Obj) :
    ((CategoryTheory.Quotient.functor RelA42).obj x) ⟶
      ((projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).obj
        ((CategoryTheory.Quotient.functor RelA42).obj x)) :=
  (CategoryTheory.Quotient.functor RelA42).map (toRepPath (unA x))

private def fromRep (x : Paths A42Obj) :
    ((projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).obj
        ((CategoryTheory.Quotient.functor RelA42).obj x)) ⟶
      ((CategoryTheory.Quotient.functor RelA42).obj x) :=
  (CategoryTheory.Quotient.functor RelA42).map (fromRepPath (unA x))

private theorem qA_toRepPath_comp_fromRepPath (x : A42Obj) :
    (CategoryTheory.Quotient.functor RelA42).map ((toRepPath x).comp (fromRepPath x)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj x)) := by
  cases x with
  | w121321 | w212321 | w213231 | w232123 | w321323 | w123212 | w132312 | w321232 =>
    exact qA_nil _
  | w123121 => exact (relA42_sound .L3_top_bf).trans (qA_nil _)
  | w231231 => exact (relA42_sound .L2_ul_bf).trans (qA_nil _)
  | w231213 =>
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b)).comp
          ((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L2_ul_bf .L5_ur_bf
  | w213213 => exact (relA42_sound .L5_ul_bf).trans (qA_nil _)
  | w323123 => exact (relA42_sound .L3_bot_fb).trans (qA_nil _)
  | w132132 => exact (relA42_sound .L4_ll_bf).trans (qA_nil _)
  | w312132 =>
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b)).comp
          ((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L4_ll_bf .L1_lr_bf
  | w312312 => exact (relA42_sound .L1_ll_bf).trans (qA_nil _)

private theorem toRep_comp_fromRep (x : Paths A42Obj) :
    toRep x ≫ fromRep x = 𝟙 _ := by
  have h := qA_toRepPath_comp_fromRepPath (unA x)
  rw [mapA42_comp] at h
  exact h

private theorem qA_fromRepPath_comp_toRepPath (x : A42Obj) :
    (CategoryTheory.Quotient.functor RelA42).map ((fromRepPath x).comp (toRepPath x)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj
        ((Paths.of A42Obj).obj (repOfB42 x.toB42))) := by
  cases x with
  | w121321 | w212321 | w213231 | w232123 | w321323 | w123212 | w132312 | w321232 =>
    exact qA_nil _
  | w123121 => exact (relA42_sound .L3_top_fb).trans (qA_nil _)
  | w231231 => exact (relA42_sound .L2_ul_fb).trans (qA_nil _)
  | w231213 =>
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)).comp
          ((stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w213231))
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L5_ur_fb .L2_ul_fb
  | w213213 => exact (relA42_sound .L5_ul_fb).trans (qA_nil _)
  | w323123 => exact (relA42_sound .L3_bot_bf).trans (qA_nil _)
  | w132132 => exact (relA42_sound .L4_ll_fb).trans (qA_nil _)
  | w312132 =>
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)).comp
          ((stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w132312))
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L1_lr_fb .L4_ll_fb
  | w312312 => exact (relA42_sound .L1_ll_fb).trans (qA_nil _)

private theorem fromRep_comp_toRep (x : Paths A42Obj) :
    fromRep x ≫ toRep x = 𝟙 _ := by
  have h := qA_fromRepPath_comp_toRepPath (unA x)
  rw [mapA42_comp] at h
  exact h

private theorem comm_upper_step_f :
    (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L5_ul_f).comp (stepA42 .L2_ur_f)).comp
          ((stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w213231)) := by
  have hc :
      (CategoryTheory.Quotient.functor RelA42).map ((stepA42 .L5_ul_f).comp (stepA42 .L2_ur_f)) =
        (CategoryTheory.Quotient.functor RelA42).map
          ((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)) :=
    (relA42_sound .comm_upper).symm
  rw [mapA42_comp, hc, mapA42_comp, mapA42_comp, Category.assoc]
  exact cancel_two_step .L5_ur_fb .L2_ul_fb

private theorem comm_upper_step_b :
    (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)).comp
          ((stepA42 .L2_ur_b).comp (stepA42 .L5_ul_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w213231)) := by
  have hc :
      (CategoryTheory.Quotient.functor RelA42).map ((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)) =
        (CategoryTheory.Quotient.functor RelA42).map
          ((stepA42 .L5_ul_f).comp (stepA42 .L2_ur_f)) :=
    relA42_sound .comm_upper
  rw [mapA42_comp, hc, mapA42_comp, mapA42_comp, Category.assoc]
  exact cancel_two_step .L2_ur_fb .L5_ul_fb

private theorem comm_lower_step_f :
    (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L1_ll_f).comp (stepA42 .L4_lr_f)).comp
          ((stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w132312)) := by
  have hc :
      (CategoryTheory.Quotient.functor RelA42).map ((stepA42 .L1_ll_f).comp (stepA42 .L4_lr_f)) =
        (CategoryTheory.Quotient.functor RelA42).map
          ((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)) :=
    (relA42_sound .comm_lower).symm
  rw [mapA42_comp, hc, mapA42_comp, mapA42_comp, Category.assoc]
  exact cancel_two_step .L1_lr_fb .L4_ll_fb

private theorem comm_lower_step_b :
    (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)).comp
          ((stepA42 .L4_lr_b).comp (stepA42 .L1_ll_b))) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w132312)) := by
  have hc :
      (CategoryTheory.Quotient.functor RelA42).map ((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)) =
        (CategoryTheory.Quotient.functor RelA42).map
          ((stepA42 .L1_ll_f).comp (stepA42 .L4_lr_f)) :=
    relA42_sound .comm_lower
  rw [mapA42_comp, hc, mapA42_comp, mapA42_comp, Category.assoc]
  exact cancel_two_step .L4_lr_fb .L1_ll_fb

private lemma sect_id (b : B42Obj) :
    𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj (repOfB42 b))) =
      sectCatB42ToCatA42.map (𝟙 ((CategoryTheory.Quotient.functor RelB42).obj (objB b))) :=
  (sectCatB42ToCatA42.map_id ((CategoryTheory.Quotient.functor RelB42).obj (objB b))).symm

private theorem qA_fromRep_gen_toRep {X Y : A42Obj} (e : GenA42 X Y) :
    (CategoryTheory.Quotient.functor RelA42).map
        (((fromRepPath X).comp (stepA42 e)).comp (toRepPath Y)) =
      (projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).map
        ((CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e)) := by
  rw [Functor.comp_map, proj_map_of]
  cases e
  · exact (sect_map_of .R1_1).symm
  · exact (sect_map_of .R3_1).symm
  · change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)).comp (stepA42 .R3_2)) = _
    exact (sect_map_of .R3_2).symm
  · exact (sect_map_of .R1_2).symm
  · exact (sect_map_of .R4_1).symm
  · exact (sect_map_of .R2_1).symm
  · change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)).comp (stepA42 .R2_2)) = _
    exact (sect_map_of .R2_2).symm
  · exact (sect_map_of .R4_2).symm
  · exact ((relA42_sound .L3_top_fb).trans (qA_nil _)).trans (sect_id .b121321)
  · exact ((relA42_sound .L3_top_fb).trans (qA_nil _)).trans (sect_id .b121321)
  · exact ((relA42_sound .L2_ul_fb).trans (qA_nil _)).trans (sect_id .b213231)
  · exact ((relA42_sound .L2_ul_fb).trans (qA_nil _)).trans (sect_id .b213231)
  · refine (?_ : (CategoryTheory.Quotient.functor RelA42).map
        (((fromRepPath .w231231).comp (stepA42 .L5_ur_f)).comp (toRepPath .w231213)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w213231))).trans
        (sect_id .b213231)
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)).comp
          ((stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L5_ur_fb .L2_ul_fb
  · refine (?_ : (CategoryTheory.Quotient.functor RelA42).map
        (((fromRepPath .w231213).comp (stepA42 .L5_ur_b)).comp (toRepPath .w231231)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w213231))).trans
        (sect_id .b213231)
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L2_ul_f).comp (stepA42 .L5_ur_f)).comp
          ((stepA42 .L5_ur_b).comp (stepA42 .L2_ul_b))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L5_ur_fb .L2_ul_fb
  · exact ((relA42_sound .L5_ul_fb).trans (qA_nil _)).trans (sect_id .b213231)
  · exact ((relA42_sound .L5_ul_fb).trans (qA_nil _)).trans (sect_id .b213231)
  · exact comm_upper_step_f.trans (sect_id .b213231)
  · exact comm_upper_step_b.trans (sect_id .b213231)
  · exact ((relA42_sound .L3_bot_bf).trans (qA_nil _)).trans (sect_id .b321323)
  · exact ((relA42_sound .L3_bot_bf).trans (qA_nil _)).trans (sect_id .b321323)
  · exact ((relA42_sound .L4_ll_fb).trans (qA_nil _)).trans (sect_id .b132312)
  · exact ((relA42_sound .L4_ll_fb).trans (qA_nil _)).trans (sect_id .b132312)
  · refine (?_ : (CategoryTheory.Quotient.functor RelA42).map
        (((fromRepPath .w132132).comp (stepA42 .L1_lr_f)).comp (toRepPath .w312132)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w132312))).trans
        (sect_id .b132312)
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)).comp
          ((stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L1_lr_fb .L4_ll_fb
  · refine (?_ : (CategoryTheory.Quotient.functor RelA42).map
        (((fromRepPath .w312132).comp (stepA42 .L1_lr_b)).comp (toRepPath .w132132)) =
      𝟙 ((CategoryTheory.Quotient.functor RelA42).obj ((Paths.of A42Obj).obj .w132312))).trans
        (sect_id .b132312)
    change (CategoryTheory.Quotient.functor RelA42).map
        (((stepA42 .L4_ll_f).comp (stepA42 .L1_lr_f)).comp
          ((stepA42 .L1_lr_b).comp (stepA42 .L4_ll_b))) = _
    rw [mapA42_comp, mapA42_comp, mapA42_comp, Category.assoc]
    exact cancel_two_step .L1_lr_fb .L4_ll_fb
  · exact ((relA42_sound .L1_ll_fb).trans (qA_nil _)).trans (sect_id .b132312)
  · exact ((relA42_sound .L1_ll_fb).trans (qA_nil _)).trans (sect_id .b132312)
  · exact comm_lower_step_f.trans (sect_id .b132312)
  · exact comm_lower_step_b.trans (sect_id .b132312)

private theorem fromRep_natural_gen {X Y : A42Obj} (e : GenA42 X Y) :
    fromRep (objA X) ≫
        (CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e) ≫
        toRep (objA Y) =
      (projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).map
        ((CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e)) := by
  have h := qA_fromRep_gen_toRep e
  rw [mapA42_comp, mapA42_comp, Category.assoc] at h
  exact h

private theorem toRep_natural_gen {X Y : A42Obj} (e : GenA42 X Y) :
    (CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e) ≫
        toRep ((Paths.of A42Obj).obj Y) =
      toRep ((Paths.of A42Obj).obj X) ≫ (projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).map
        ((CategoryTheory.Quotient.functor RelA42).map ((Paths.of A42Obj).map e)) := by
  have h := congrArg (toRep ((Paths.of A42Obj).obj X) ≫ ·) (fromRep_natural_gen e)
  simpa only [← Category.assoc, toRep_comp_fromRep, Category.id_comp] using h

private theorem toRep_natural_path {X Y : Paths A42Obj} (p : X ⟶ Y) :
    (CategoryTheory.Quotient.functor RelA42).map p ≫ toRep Y =
      toRep X ≫ (projCatA42ToCatB42 ⋙ sectCatB42ToCatA42).map
        ((CategoryTheory.Quotient.functor RelA42).map p) := by
  induction p using Paths.induction_fixed_source with
  | id => simp
  | comp p e ih =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, toRep_natural_gen e,
      ← Category.assoc, ih, Category.assoc]

private theorem sect_proj_obj (b : Paths B42Obj) :
    (sectCatB42ToCatA42 ⋙ projCatA42ToCatB42).obj
        ((CategoryTheory.Quotient.functor RelB42).obj b) =
      (CategoryTheory.Quotient.functor RelB42).obj b :=
  congrArg (fun u ↦ (CategoryTheory.Quotient.functor RelB42).obj (objB u))
    (repOfB42_toB42 (unB b))

private theorem sect_proj_gen {X Y : B42Obj} (e : GenB42 X Y) :
    (sectCatB42ToCatA42 ⋙ projCatA42ToCatB42).map
        ((CategoryTheory.Quotient.functor RelB42).map ((Paths.of B42Obj).map e)) ≫
      eqToHom (sect_proj_obj (objB Y)) =
    eqToHom (sect_proj_obj (objB X)) ≫
      (CategoryTheory.Quotient.functor RelB42).map ((Paths.of B42Obj).map e) := by
  cases e <;> rfl

private theorem sect_proj_path {X Y : Paths B42Obj} (p : X ⟶ Y) :
    (sectCatB42ToCatA42 ⋙ projCatA42ToCatB42).map
        ((CategoryTheory.Quotient.functor RelB42).map p) ≫
      eqToHom (sect_proj_obj Y) =
    eqToHom (sect_proj_obj X) ≫
      (CategoryTheory.Quotient.functor RelB42).map p := by
  induction p using Paths.induction_fixed_source with
  | id => simp
  | comp p e ih =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, sect_proj_gen e,
      ← Category.assoc, ih, Category.assoc]

private def catA42UnitIso :
    𝟭 CatA42 ≅ projCatA42ToCatB42 ⋙ sectCatB42ToCatA42 :=
  CategoryTheory.Quotient.natIsoLift RelA42
    (NatIso.ofComponents
      (fun x ↦ ⟨toRep x, fromRep x, toRep_comp_fromRep x, fromRep_comp_toRep x⟩)
      fun f ↦ toRep_natural_path f)

private def catB42CounitIso :
    sectCatB42ToCatA42 ⋙ projCatA42ToCatB42 ≅ 𝟭 CatB42 :=
  CategoryTheory.Quotient.natIsoLift RelB42
    (NatIso.ofComponents (fun b ↦ eqToIso (sect_proj_obj b)) fun f ↦ sect_proj_path f)

/-- Equivalence of categories $\mathcal{A}(4,2) \simeq \mathcal{B}(4,2)$ (§1.4, L407–412). -/
@[no_expose] noncomputable def catA42EquivCatB42 : CatA42 ≌ CatB42 :=
  CategoryTheory.Equivalence.mk projCatA42ToCatB42 sectCatB42ToCatA42 catA42UnitIso catB42CounitIso

/-- The canonical projection functor $\mathcal{A}(4,2) \to \mathcal{B}(4,2)$ is an equivalence of
categories (§1.4, L409–412). -/
theorem projCatA42ToCatB42_isEquivalence : projCatA42ToCatB42.IsEquivalence :=
  Functor.IsEquivalence.mk' sectCatB42ToCatA42 catA42UnitIso catB42CounitIso

/-- A sonnet equation in a category $\mathcal{C}$ is a functor $\mathcal{A}(4,2) \to \mathcal{C}$
(§1.2, L339–340). -/
abbrev SonnetEquation (C : Type*) [Category* C] : Type _ :=
  CatA42 ⥤ C

/-- A tetrahedron equation in a category $\mathcal{C}$ is a functor $\mathcal{B}(4,2) \to
\mathcal{C}$ (§1.4, L399–402). -/
abbrev TetrahedronEquation (C : Type*) [Category* C] : Type _ :=
  CatB42 ⥤ C

/-- Every sonnet equation satisfies $F(C_+) = F(C_-)$ (§1.2, L343–348). -/
theorem sonnetEquation_sonnet {C : Type*} [Category* C] (F : SonnetEquation C) :
    F.map ((CategoryTheory.Quotient.functor RelA42).map
        (pathCPlus : Quiver.Path (V := A42Obj) .w121321 .w321323)) =
      F.map ((CategoryTheory.Quotient.functor RelA42).map
        (pathCMinus : Quiver.Path (V := A42Obj) .w121321 .w321323)) :=
  congrArg F.map (CategoryTheory.Quotient.sound RelA42 .sonnet)

/-- Tetrahedron equations are equivalent to sonnet equations (§1.4, L411–412). -/
noncomputable def sonnetEquationEquivTetrahedronEquation (C : Type*) [Category* C] :
    SonnetEquation C ≌ TetrahedronEquation C :=
  CategoryTheory.Equivalence.congrLeft catA42EquivCatB42

end CategoriesAB

/-! ### 3. Correspondences, Good Rational Maps, and Birational Coincidence (§1.3, §6.5) -/

section Correspondences

/-- Composition of correspondences $S R \subset X \times Z$ for $R \subset X \times Y$ and
$S \subset Y \times Z$ (§6.5, L1071–1079). -/
def corrComp {X Y Z : Type*} (S : Set (Y × Z)) (R : Set (X × Y)) : Set (X × Z) :=
  {p | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- Identity correspondence $\Delta_X \subset X \times X$ (§6.5, L1085). -/
def corrId (X : Type*) : Set (X × X) :=
  Set.diagonal X

@[simp]
theorem mem_corrComp_iff {X Y Z : Type*} (S : Set (Y × Z)) (R : Set (X × Y)) (p : X × Z) :
    p ∈ corrComp S R ↔ ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S :=
  Iff.rfl

@[simp]
theorem mem_corrId_iff {X : Type*} (p : X × X) :
    p ∈ corrId X ↔ p.1 = p.2 :=
  Iff.rfl

/-- Characterization $SR = p_{13}(R \times_Y S)$ (§6.5, L1073). -/
theorem corrComp_eq_image_fiberProd {X Y Z : Type*} (S : Set (Y × Z)) (R : Set (X × Y)) :
    corrComp S R =
      (fun t : X × Y × Z ↦ (t.1, t.2.2)) ''
        {t : X × Y × Z | (t.1, t.2.1) ∈ R ∧ (t.2.1, t.2.2) ∈ S} := by
  ext ⟨x, z⟩
  simp only [mem_corrComp_iff, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨y, hR, hS⟩
    exact ⟨x, y, z, ⟨hR, hS⟩, rfl⟩
  · rintro ⟨x', y, z', ⟨hR, hS⟩, h⟩
    cases h
    exact ⟨y, hR, hS⟩

/-- Associativity of correspondence composition (§6.5, L1082). -/
theorem corrComp_assoc {W X Y Z : Type*}
    (T : Set (Y × Z)) (S : Set (X × Y)) (R : Set (W × X)) :
    corrComp T (corrComp S R) = corrComp (corrComp T S) R := by
  ext ⟨w, z⟩
  simp only [mem_corrComp_iff]
  constructor
  · rintro ⟨y, ⟨x, hR, hS⟩, hT⟩
    exact ⟨x, hR, y, hS, hT⟩
  · rintro ⟨x, hR, y, hS, hT⟩
    exact ⟨y, ⟨x, hR, hS⟩, hT⟩

theorem corrId_corrComp {X Y : Type*} (R : Set (X × Y)) :
    corrComp (corrId Y) R = R := by
  ext ⟨x, y⟩
  simp

theorem corrComp_corrId {X Y : Type*} (R : Set (X × Y)) :
    corrComp R (corrId X) = R := by
  ext ⟨x, y⟩
  simp

section
universe u

/-- Wrapper type equipping sets/types with the category structure of correspondences `Corr`
(§6.5, L1084). -/
structure CorrSpace : Type (u + 1) where
  /-- Underlying carrier type of an object in `CorrSpace`. -/
  carrier : Type u

instance instCategoryCorrSpace : Category.{u, u + 1} CorrSpace.{u} where
  Hom X Y := Set (X.carrier × Y.carrier)
  id X := corrId X.carrier
  comp R S := corrComp S R
  id_comp R := corrComp_corrId R
  comp_id R := corrId_corrComp R
  assoc R S T := corrComp_assoc T S R
open scoped AlgebraicGeometry in
/-- A good (dominant) rational map between schemes (§1.3, L368–369). -/
abbrev GoodRationalMap (X Y : AlgebraicGeometry.Scheme.{u}) : Type _ :=
  {f : X ⤏ Y // f.IsDominant}

/-- Identity good rational map on a scheme (§1.3). -/
noncomputable def goodRationalMapId (X : AlgebraicGeometry.Scheme.{u}) :
    GoodRationalMap X X :=
  ⟨AlgebraicGeometry.Scheme.RationalMap.id X, inferInstance⟩

/-- Composition of good rational maps on irreducible schemes (§1.3, L369). -/
noncomputable def goodRationalMapComp {X Y Z : AlgebraicGeometry.Scheme.{u}}
    [PreirreducibleSpace X] [Nonempty Y] (f : GoodRationalMap X Y)
    (g : GoodRationalMap Y Z) : GoodRationalMap X Z :=
  let _ : f.1.IsDominant := f.2
  let _ : g.1.IsDominant := g.2
  ⟨f.1.comp g.1, inferInstance⟩

/-- Associativity of good rational map composition (§1.3, L369). -/
theorem goodRationalMapComp_assoc {X Y Z W : AlgebraicGeometry.Scheme.{u}}
    [PreirreducibleSpace X] [IrreducibleSpace Y] [Nonempty Z]
    (f : GoodRationalMap X Y) (g : GoodRationalMap Y Z) (h : GoodRationalMap Z W) :
    (goodRationalMapComp (goodRationalMapComp f g) h).1 =
      (goodRationalMapComp f (goodRationalMapComp g h)).1 := by
  let _ : f.1.IsDominant := f.2
  let _ : g.1.IsDominant := g.2
  exact AlgebraicGeometry.Scheme.RationalMap.comp_assoc f.1 g.1 h.1

/-- A rational correspondence between schemes $X_1$ and $X_2$ consists of a scheme `base`
together with good (dominant) rational projections `fst : base ⤏ X₁` and `snd : base ⤏ X₂`
(§1.3, L371–375). -/
structure GoodRationalCorr (X₁ X₂ : AlgebraicGeometry.Scheme.{u}) : Type (u + 1) where
  /-- Parametrizing scheme for the correspondence. -/
  base : AlgebraicGeometry.Scheme.{u}
  /-- Left dominant rational projection. -/
  fst : GoodRationalMap base X₁
  /-- Right dominant rational projection. -/
  snd : GoodRationalMap base X₂

/-- The diagonal identity correspondence $X \to X \times X$ (§1.3, L384–385). -/
noncomputable def GoodRationalCorr.id (X : AlgebraicGeometry.Scheme.{u}) :
    GoodRationalCorr X X :=
  ⟨X, goodRationalMapId X, goodRationalMapId X⟩
end

/-- An affine correspondence `R ⊂ (σ → K) × (τ → K)` is good when both coordinate projections
contain nonempty Zariski-open sets in `AlgebraicGeometry.affineZariskiTopology` (§1.3, L375). -/
def IsGoodAffineCorr (K : Type*) [Field K] {σ τ : Type*}
    (R : Set ((σ → K) × (τ → K))) : Prop :=
  (∃ U : Set (σ → K),
      @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) U ∧
        U.Nonempty ∧ U ⊆ Prod.fst '' R) ∧
  (∃ V : Set (τ → K),
      @IsOpen (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ) V ∧
        V.Nonempty ∧ V ⊆ Prod.snd '' R)

/-- The diagonal identity correspondence on affine space is good (§1.3, L384–385). -/
theorem isGoodAffineCorr_corrId (K : Type*) [Field K] (σ : Type*) :
    IsGoodAffineCorr K (corrId (σ → K)) := by
  refine ⟨⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K σ),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun x _ ↦ ⟨(x, x), rfl, rfl⟩⟩,
    ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K σ),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun x _ ↦ ⟨(x, x), rfl, rfl⟩⟩⟩

/-- Every good affine correspondence over an infinite field has Zariski-dense projections in both
factors. -/
theorem IsGoodAffineCorr.dense_proj {K : Type*} [Field K] [Infinite K] {σ τ : Type*}
    {R : Set ((σ → K) × (τ → K))} (hR : IsGoodAffineCorr K R) :
    MvPolynomial.zariskiClosure K (Prod.fst '' R) = Set.univ ∧
      MvPolynomial.zariskiClosure K (Prod.snd '' R) = Set.univ := by
  rcases hR with ⟨⟨U, hU, hUne, hUsub⟩, ⟨V, hV, hVne, hVsub⟩⟩
  have hUdense : MvPolynomial.zariskiClosure K U = Set.univ := by
    let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
    let _ : PreirreducibleSpace (σ → K) :=
      ⟨AlgebraicGeometry.isIrreducible_affineZariski_univ.2⟩
    rw [← AlgebraicGeometry.dense_affineZariski_iff_zariskiClosure_eq_univ]
    exact hU.dense hUne
  have hVdense : MvPolynomial.zariskiClosure K V = Set.univ := by
    let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
    let _ : PreirreducibleSpace (τ → K) :=
      ⟨AlgebraicGeometry.isIrreducible_affineZariski_univ.2⟩
    rw [← AlgebraicGeometry.dense_affineZariski_iff_zariskiClosure_eq_univ]
    exact hV.dense hVne
  exact ⟨Set.eq_univ_of_univ_subset (hUdense ▸ (MvPolynomial.zariskiClosure K).monotone hUsub),
    Set.eq_univ_of_univ_subset (hVdense ▸ (MvPolynomial.zariskiClosure K).monotone hVsub)⟩

/-- Two affine subsets $S_1, S_2 \subset \mathbb{A}^\sigma_K$ coincide birationally ($S_1
\overset{\sim}{=} S_2$) when they agree on a Zariski-open subset whose intersections are Zariski
dense in both (§1.3, §6.7 L1124, §7 L2164). -/
def BirationalEq (K : Type*) [Field K] {σ : Type*} (S₁ S₂ : Set (σ → K)) : Prop :=
  ∃ U : Set (σ → K),
    @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) U ∧
      S₁ ∩ U = S₂ ∩ U ∧
      S₁ ⊆ MvPolynomial.zariskiClosure K (S₁ ∩ U) ∧
      S₂ ⊆ MvPolynomial.zariskiClosure K (S₂ ∩ U)

/-- `BirationalEq K` is an equivalence relation on subsets of affine space. -/
theorem birationalEq_equivalence (K : Type*) [Field K] (σ : Type*) :
    Equivalence (BirationalEq K (σ := σ)) where
  refl S := ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K σ), rfl,
    by simpa using (MvPolynomial.zariskiClosure K).le_closure S,
    by simpa using (MvPolynomial.zariskiClosure K).le_closure S⟩
  symm := by
    rintro S₁ S₂ ⟨U, hU, heq, h1, h2⟩
    exact ⟨U, hU, heq.symm, h2, h1⟩
  trans := by
    rintro S₁ S₂ S₃ ⟨U, hU, heqU, hU1, hU2⟩ ⟨V, hV, heqV, hV2, hV3⟩
    refine ⟨U ∩ V, @IsOpen.inter _ (AlgebraicGeometry.affineZariskiTopology K σ) U V hU hV,
      ?_, ?_, ?_⟩
    · calc S₁ ∩ (U ∩ V) = (S₁ ∩ U) ∩ V := by rw [Set.inter_assoc]
        _ = (S₂ ∩ U) ∩ V := by rw [heqU]
        _ = (S₂ ∩ V) ∩ U := by simp only [Set.inter_assoc, Set.inter_comm U V]
        _ = (S₃ ∩ V) ∩ U := by rw [heqV]
        _ = S₃ ∩ (U ∩ V) := by simp only [Set.inter_assoc, Set.inter_comm V U]
    · have hcU : S₁ ∩ U ⊆ MvPolynomial.zariskiClosure K (S₁ ∩ (U ∩ V)) := by
        intro x hx
        have hx2 : x ∈ S₂ := (heqU ▸ hx).1
        have hxU : x ∈ U := hx.2
        have hcl : x ∈ MvPolynomial.zariskiClosure K (S₂ ∩ V) := hV2 hx2
        rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure] at hcl ⊢
        rw [@mem_closure_iff _ (AlgebraicGeometry.affineZariskiTopology K σ)] at hcl ⊢
        intro O hO hxO
        obtain ⟨y, hyO, hyS2V⟩ := hcl (O ∩ U)
          (@IsOpen.inter _ (AlgebraicGeometry.affineZariskiTopology K σ) O U hO hU) ⟨hxO, hxU⟩
        have hyS1U : y ∈ S₁ ∩ U := by
          rw [heqU]
          exact ⟨hyS2V.1, hyO.2⟩
        exact ⟨y, hyO.1, hyS1U.1, hyS1U.2, hyS2V.2⟩
      intro x hx
      have hc : MvPolynomial.zariskiClosure K (S₁ ∩ U) ⊆
          MvPolynomial.zariskiClosure K (S₁ ∩ (U ∩ V)) :=
        ((MvPolynomial.zariskiClosure K).monotone hcU).trans_eq
          ((MvPolynomial.zariskiClosure K).idempotent _)
      exact hc (hU1 hx)
    · have hcV : S₃ ∩ V ⊆ MvPolynomial.zariskiClosure K (S₃ ∩ (U ∩ V)) := by
        intro x hx
        have hx2 : x ∈ S₂ := (heqV.symm ▸ hx).1
        have hxV : x ∈ V := hx.2
        have hcl : x ∈ MvPolynomial.zariskiClosure K (S₂ ∩ U) := hU2 hx2
        rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure] at hcl ⊢
        rw [@mem_closure_iff _ (AlgebraicGeometry.affineZariskiTopology K σ)] at hcl ⊢
        intro O hO hxO
        obtain ⟨y, hyO, hyS2U⟩ := hcl (O ∩ V)
          (@IsOpen.inter _ (AlgebraicGeometry.affineZariskiTopology K σ) O V hO hV) ⟨hxO, hxV⟩
        have hyS3V : y ∈ S₃ ∩ V := by
          rw [← heqV]
          exact ⟨hyS2U.1, hyO.2⟩
        exact ⟨y, hyO.1, hyS3V.1, hyS2U.2, hyS3V.2⟩
      intro x hx
      have hc : MvPolynomial.zariskiClosure K (S₃ ∩ V) ⊆
          MvPolynomial.zariskiClosure K (S₃ ∩ (U ∩ V)) :=
        ((MvPolynomial.zariskiClosure K).monotone hcV).trans_eq
          ((MvPolynomial.zariskiClosure K).idempotent _)
      exact hc (hV3 hx)

/-- Birational equivalence implies $S_1 \cap S_2$ is Zariski dense in both $S_1$ and $S_2$
(§7, L2164). -/
theorem BirationalEq.inter_dense {K : Type*} [Field K] {σ : Type*} {S₁ S₂ : Set (σ → K)}
    (h : BirationalEq K S₁ S₂) :
    S₁ ⊆ MvPolynomial.zariskiClosure K (S₁ ∩ S₂) ∧
      S₂ ⊆ MvPolynomial.zariskiClosure K (S₁ ∩ S₂) := by
  rcases h with ⟨U, _, heq, h1, h2⟩
  have hsub1 : S₁ ∩ U ⊆ S₁ ∩ S₂ := fun x hx ↦ ⟨hx.1, (heq ▸ hx).1⟩
  have hsub2 : S₂ ∩ U ⊆ S₁ ∩ S₂ := fun x hx ↦ ⟨(heq.symm ▸ hx).1, hx.1⟩
  exact ⟨h1.trans ((MvPolynomial.zariskiClosure K).monotone hsub1),
    h2.trans ((MvPolynomial.zariskiClosure K).monotone hsub2)⟩

/-- Birational equivalence implies equality of Zariski closures. -/
theorem BirationalEq.zariskiClosure_eq {K : Type*} [Field K] {σ : Type*} {S₁ S₂ : Set (σ → K)}
    (h : BirationalEq K S₁ S₂) :
    MvPolynomial.zariskiClosure K S₁ = MvPolynomial.zariskiClosure K S₂ := by
  obtain ⟨h1, h2⟩ := h.inter_dense
  have hS1 : MvPolynomial.zariskiClosure K S₁ = MvPolynomial.zariskiClosure K (S₁ ∩ S₂) :=
    le_antisymm
      (((MvPolynomial.zariskiClosure K).monotone h1).trans_eq
        ((MvPolynomial.zariskiClosure K).idempotent _))
      ((MvPolynomial.zariskiClosure K).monotone Set.inter_subset_left)
  have hS2 : MvPolynomial.zariskiClosure K S₂ = MvPolynomial.zariskiClosure K (S₁ ∩ S₂) :=
    le_antisymm
      (((MvPolynomial.zariskiClosure K).monotone h2).trans_eq
        ((MvPolynomial.zariskiClosure K).idempotent _))
      ((MvPolynomial.zariskiClosure K).monotone Set.inter_subset_right)
  exact hS1.trans hS2.symm

private noncomputable def clearDenomRat {K σ τ : Type*} [Field K]
    (P Q : σ → MvPolynomial τ K) (r : MvPolynomial σ K) : MvPolynomial τ K :=
  ∑ d ∈ r.support, MvPolynomial.C (r.coeff d) *
    ∏ i ∈ r.vars, P i ^ d i * Q i ^ (r.totalDegree - d i)

private lemma aeval_clearDenomRat {K σ τ : Type*} [Field K]
    (P Q : σ → MvPolynomial τ K) (r : MvPolynomial σ K) (u : τ → K)
    (hQ : ∀ i, MvPolynomial.aeval u (Q i) ≠ 0) :
    MvPolynomial.aeval u (clearDenomRat P Q r) =
      (∏ i ∈ r.vars, MvPolynomial.aeval u (Q i) ^ r.totalDegree) *
        MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) r := by
  classical
  have hle (d : σ →₀ ℕ) (hd : d ∈ r.support) (i : σ) : d i ≤ r.totalDegree := by
    have hdeg : d.sum (fun _ e ↦ e) ≤ r.totalDegree :=
      Finset.le_sup (f := fun m ↦ m.sum fun _ e ↦ e) hd
    by_cases hi : i ∈ d.support
    · exact (Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi).trans hdeg
    · simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi]
  rw [clearDenomRat, map_sum]
  have hterm (d : σ →₀ ℕ) (hd : d ∈ r.support) :
      MvPolynomial.aeval u (MvPolynomial.C (r.coeff d) *
          ∏ i ∈ r.vars, P i ^ d i * Q i ^ (r.totalDegree - d i)) =
        (∏ i ∈ r.vars, MvPolynomial.aeval u (Q i) ^ r.totalDegree) *
          (r.coeff d * ∏ i ∈ r.vars,
            (MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) ^ d i) := by
    rw [map_mul, MvPolynomial.aeval_C, map_prod, Algebra.algebraMap_self, RingHom.id_apply]
    have hprod :
        ∏ i ∈ r.vars, MvPolynomial.aeval u (P i ^ d i * Q i ^ (r.totalDegree - d i)) =
          (∏ i ∈ r.vars, MvPolynomial.aeval u (Q i) ^ r.totalDegree) *
            ∏ i ∈ r.vars, (MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) ^ d i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hQi : MvPolynomial.aeval u (Q i) ≠ 0 := hQ i
      have hdi : d i ≤ r.totalDegree := hle d hd i
      rw [map_mul, map_pow, map_pow, div_pow,
        mul_comm (MvPolynomial.aeval u (Q i) ^ r.totalDegree)]
      have hpow : MvPolynomial.aeval u (Q i) ^ r.totalDegree =
          MvPolynomial.aeval u (Q i) ^ d i *
            MvPolynomial.aeval u (Q i) ^ (r.totalDegree - d i) := by
        rw [← pow_add, Nat.add_sub_of_le hdi]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hQi)]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hr_eq :
      r = ∑ d ∈ r.support, MvPolynomial.C (r.coeff d) * ∏ i ∈ r.vars, MvPolynomial.X i ^ d i := by
    conv_lhs => rw [r.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
    refine Finset.prod_subset
      (fun i hi ↦ by simp only [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hi⟩)
      (fun i _ hi ↦ by simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi])
  conv_rhs => rw [hr_eq]; rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [map_mul, map_prod, map_pow, MvPolynomial.aeval_X]

/-- Any rational map `u ↦ (fun i ↦ aeval u (P i) / aeval u (Q i))` is Zariski continuous on any
subset `U` where all denominators `Q i` are nonvanishing. -/
theorem continuousOn_affineZariski_rat {K σ τ : Type*} [Field K]
    (P Q : σ → MvPolynomial τ K) {U : Set (τ → K)}
    (hQ : ∀ u ∈ U, ∀ i, MvPolynomial.aeval u (Q i) ≠ 0) :
    @ContinuousOn (τ → K) (σ → K)
      (AlgebraicGeometry.affineZariskiTopology K τ)
      (AlgebraicGeometry.affineZariskiTopology K σ)
      (fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) U := by
  let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let Φ : (τ → K) → (σ → K) := fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)
  rw [continuousOn_iff]
  intro x hx s hs hfx
  obtain ⟨I, hI⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.1 hs.isClosed_compl
  have hfx_not : Φ x ∉ MvPolynomial.zeroLocus K I := by
    rw [hI, Set.mem_compl_iff, not_not]; exact hfx
  rw [MvPolynomial.mem_zeroLocus_iff, not_forall] at hfx_not
  rcases hfx_not with ⟨p, hp⟩; rw [not_imp] at hp; rcases hp with ⟨hpI, hpne⟩
  let W : Set (τ → K) := {u | MvPolynomial.aeval u (clearDenomRat P Q p) ≠ 0}
  have hW_open : IsOpen W := by
    refine AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span {clearDenomRat P Q p}, ?_⟩
    ext u; simp [W, MvPolynomial.zeroLocus_span]
  refine ⟨W, hW_open, ?_, fun u ⟨huW, huU⟩ ↦ ?_⟩
  · have hev := aeval_clearDenomRat P Q p x (hQ x hx)
    simp only [W, Set.mem_ofPred_eq, hev, mul_ne_zero_iff]
    exact ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hQ x hx i), hpne⟩
  · have hev := aeval_clearDenomRat P Q p u (hQ u huU)
    have hpu : MvPolynomial.aeval (Φ u) p ≠ 0 := fun h0 ↦ huW <| by
      dsimp only [Φ] at h0
      rw [hev, h0, mul_zero]
    have hnot : Φ u ∉ MvPolynomial.zeroLocus K I := fun h ↦ hpu (h p hpI)
    rw [hI, Set.mem_compl_iff, not_not] at hnot; exact hnot

/-- Composition criterion for good affine correspondences (`corrComp S R`) given Zariski-continuous
forward and backward sections landing in the respective open domains. -/
theorem isGoodAffineCorr_corrComp_of_continuousOn {K σ τ ρ : Type*} [Field K]
    {R : Set ((σ → K) × (τ → K))} {S : Set ((τ → K) × (ρ → K))}
    {U_R : Set (σ → K)} {U_S : Set (τ → K)} {V_R : Set (τ → K)} {V_S : Set (ρ → K)}
    {f : (σ → K) → (τ → K)} {g : (ρ → K) → (τ → K)}
    (hU_R : @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) U_R)
    (hU_S : @IsOpen (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ) U_S)
    (hf_cont : @ContinuousOn (σ → K) (τ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      (AlgebraicGeometry.affineZariskiTopology K τ) f U_R)
    (hf_mem : ∀ x ∈ U_R, (x, f x) ∈ R) (hU_S_sub : U_S ⊆ Prod.fst '' S)
    (hfx₀ : ∃ x₀ ∈ U_R, f x₀ ∈ U_S)
    (hV_S : @IsOpen (ρ → K) (AlgebraicGeometry.affineZariskiTopology K ρ) V_S)
    (hV_R : @IsOpen (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ) V_R)
    (hg_cont : @ContinuousOn (ρ → K) (τ → K) (AlgebraicGeometry.affineZariskiTopology K ρ)
      (AlgebraicGeometry.affineZariskiTopology K τ) g V_S)
    (hg_mem : ∀ z ∈ V_S, (g z, z) ∈ S) (hV_R_sub : V_R ⊆ Prod.snd '' R)
    (hgz₀ : ∃ z₀ ∈ V_S, g z₀ ∈ V_R) : IsGoodAffineCorr K (corrComp S R) := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
  let _ : TopologicalSpace (ρ → K) := AlgebraicGeometry.affineZariskiTopology K ρ
  refine ⟨⟨U_R ∩ f ⁻¹' U_S, hf_cont.isOpen_inter_preimage hU_R hU_S, hfx₀, ?_⟩,
    ⟨V_S ∩ g ⁻¹' V_R, hg_cont.isOpen_inter_preimage hV_S hV_R, hgz₀, ?_⟩⟩
  · rintro x ⟨hxR, hfxS⟩; obtain ⟨⟨y, z⟩, hyzS, rfl⟩ := hU_S_sub hfxS
    exact ⟨(x, z), ⟨f x, hf_mem x hxR, hyzS⟩, rfl⟩
  · rintro z ⟨hzS, hgzR⟩; obtain ⟨⟨x, y⟩, hxyR, rfl⟩ := hV_R_sub hgzR
    exact ⟨(x, z), ⟨g z, hxyR, hg_mem z hzS⟩, rfl⟩

/-- Any coordinate permutation `fun x ↦ x ∘ e` is continuous in the affine Zariski topology. -/
theorem continuous_affineZariski_comp_equiv {K σ τ : Type*} [Field K] (e : τ ≃ σ) :
    @Continuous (σ → K) (τ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
      (AlgebraicGeometry.affineZariskiTopology K τ) (fun x ↦ x ∘ e) := by
  simpa [Function.comp_def, MvPolynomial.aeval_X] using
    AlgebraicGeometry.continuous_affineZariski_poly
      (K := K) (σ := τ) (τ := σ) (fun i ↦ MvPolynomial.X (e i))

/-- The graph of a coordinate-equivalence map `x ↦ x ∘ e` is a good affine correspondence. -/
theorem isGoodAffineCorr_of_equiv {K σ τ : Type*} [Field K] (e : τ ≃ σ) :
    IsGoodAffineCorr K {p : (σ → K) × (τ → K) | p.2 = p.1 ∘ e} := by
  refine ⟨⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K σ),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun x _ ↦ ⟨(x, x ∘ e), rfl, rfl⟩⟩,
    ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K τ),
      ⟨fun _ ↦ 0, Set.mem_univ _⟩, fun y _ ↦ ⟨(y ∘ e.symm, y), by ext i; simp, rfl⟩⟩⟩

/-- Left-composition with a coordinate-equivalence graph preserves `IsGoodAffineCorr`. -/
theorem isGoodAffineCorr_corrComp_equiv_left {K σ τ ρ : Type*} [Field K]
    (e : ρ ≃ τ) {R : Set ((σ → K) × (τ → K))} (hR : IsGoodAffineCorr K R) :
    IsGoodAffineCorr K (corrComp {p : (τ → K) × (ρ → K) | p.2 = p.1 ∘ e} R) := by
  let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
  let _ : TopologicalSpace (ρ → K) := AlgebraicGeometry.affineZariskiTopology K ρ
  rcases hR with ⟨⟨U, hU, hUne, hUsub⟩, ⟨V, hV, ⟨v₀, hv₀⟩, hVsub⟩⟩
  refine ⟨⟨U, hU, hUne, fun x hx ↦ ?_⟩,
    ⟨(fun z : ρ → K ↦ z ∘ e.symm) ⁻¹' V,
      hV.preimage (continuous_affineZariski_comp_equiv e.symm),
      ⟨v₀ ∘ e, by simpa [Function.comp_def] using hv₀⟩, fun z hz ↦ ?_⟩⟩
  · obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hUsub hx; exact ⟨(x', y ∘ e), ⟨y, hxy, rfl⟩, rfl⟩
  · obtain ⟨⟨x, y⟩, hxy, hy⟩ := hVsub hz
    exact ⟨(x, z), ⟨y, hxy, by dsimp at hy ⊢; ext i; simp [hy]⟩, rfl⟩

/-- Right-composition with a coordinate-equivalence graph preserves `IsGoodAffineCorr`. -/
theorem isGoodAffineCorr_corrComp_equiv_right {K σ τ ρ : Type*} [Field K]
    (e : τ ≃ σ) {S : Set ((τ → K) × (ρ → K))} (hS : IsGoodAffineCorr K S) :
    IsGoodAffineCorr K (corrComp S {p : (σ → K) × (τ → K) | p.2 = p.1 ∘ e}) := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := AlgebraicGeometry.affineZariskiTopology K τ
  rcases hS with ⟨⟨U, hU, ⟨u₀, hu₀⟩, hUsub⟩, ⟨V, hV, hVne, hVsub⟩⟩
  refine ⟨⟨(fun x : σ → K ↦ x ∘ e) ⁻¹' U,
      hU.preimage (continuous_affineZariski_comp_equiv e),
      ⟨u₀ ∘ e.symm, by simpa [Function.comp_def] using hu₀⟩, fun x hx ↦ ?_⟩,
    ⟨V, hV, hVne, fun z hz ↦ ?_⟩⟩
  · obtain ⟨⟨y, z⟩, hyz, hy⟩ := hUsub hx
    exact ⟨(x, z), ⟨x ∘ e, rfl, by dsimp at hy; rw [← hy]; exact hyz⟩, rfl⟩
  · obtain ⟨⟨y, z'⟩, hyz, rfl⟩ := hVsub hz
    exact ⟨(y ∘ e.symm, z'), ⟨y, by ext i; simp, hyz⟩, rfl⟩

end Correspondences

end Papers.arxiv_2601_18039
