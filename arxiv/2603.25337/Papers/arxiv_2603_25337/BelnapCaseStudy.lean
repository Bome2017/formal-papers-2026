module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25337.Optimizations
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Belnap Bilattice Majority Function Case Study (Section 5, `main.tex:591-1135`)

This module formalizes the Section 5 case study of Matsuoka (`arXiv:2603.25337`):
1. **Section 5.1 (`main.tex:596-723`)**: the four-valued Belnap bilattice `Belnap = {⊥, f, t, ⊤}`
   with both the information ordering `≤_k` (`⊕`, `⊗`; `BelnapInfo`) and the truth ordering `≤_t`
   (`∨`, `∧`; `BelnapTruth`), each equipped with canonical Mathlib `DistribLattice` and
   `BoundedOrder` instances, plus the encoding equivalence `belnapEquivFin4 : Belnap ≃ Fin 4`.
2. **Section 5.2 (`main.tex:724-1023`)**: the four-argument majority function `belnapMajority`,
   all seven subfunction pairs `(f_i, g_i)` (`1 ≤ i ≤ 7`), Equation (1)
   (`belnapMajority_eq_decomposed`), and an explicit typed linear lambda combinator
   `belnapMajorityDecompComb : U_{4,4}` realizing Equation (1) via `StepBeta`.
3. **Section 5.3 (`main.tex:1024-1105`)**: the general pair-merging subfunction reduction
   (`subfunction_pair_reduction`), its instantiation on `(3, 4)` reducing the subfunction count by
   four (`belnap_pair34_reduction`, `belnapMajorityReducedComb`), and verification of the four
   additional reducible families `(1, i)` (`2 ≤ i ≤ 7`), `(5, 6)`, `(5, 7)`, and `(6, 7)`.
4. **Section 5.4 (`main.tex:1106-1135`)**: don't-care simplifications for `⊗` and `⊕`,
   **Discrepancy #7** (`otimesPrimeLiteral_counterexample` at `main.tex:1118, 1129`, where
   `⊥ ⊗' ⊤ = ⊤` breaks `f₁ ⊗' g₁ = f₁ ⊗ g₁`), the sharp repair `otimesPrimeRepaired` with a
   4-`const_f` `optBinaryComb` realization, `infoInfDontCare` (`7` `const_f`s) for all `f_i ⊗ g_i`,
   the partition property of `{f_i⁻¹(⊤)}` making all nine cells `{f, t, ⊤} × {f, t, ⊤}` don't cares
   for `⊕` (`infoSupDontCare`, `7` `const_f`s), and the fully don't-care-optimized linear lambda
   combinator `belnapMajorityOptComb : U_{4,4}`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Section 5.1: The Belnap bilattice -/

/-- The four truth/information values of the Belnap bilattice (`main.tex:597`). -/
public inductive Belnap : Type
  | bot
  | f
  | t
  | top
  deriving DecidableEq, Repr

/-- Explicit equivalence identifying `Belnap` with `Fin 4`: `⊥ ↦ 0, f ↦ 1, t ↦ 2, ⊤ ↦ 3`. -/
@[expose] public def belnapEquivFin4 : Belnap ≃ Fin 4 where
  toFun
    | .bot => ⟨0, by decide⟩
    | .f => ⟨1, by decide⟩
    | .t => ⟨2, by decide⟩
    | .top => ⟨3, by decide⟩
  invFun
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .f
    | ⟨2, _⟩ => .t
    | ⟨3, _⟩ => .top
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Information ordering `≤_k` on `Belnap` (`main.tex:608-620`): `⊥ ≤_k f, t ≤_k ⊤`. -/
@[expose] public def infoLe (x y : Belnap) : Prop :=
  x = .bot ∨ y = .top ∨ x = y

/-- Decidability of `infoLe`. -/
public instance instDecidableRelInfoLe : DecidableRel infoLe := fun x y ↦ by
  unfold infoLe
  infer_instance

/-- Information join `⊕` on `Belnap` (`main.tex:646-660`). -/
@[expose] public def infoSup : Belnap → Belnap → Belnap
  | .bot, y => y
  | .f, .bot => .f
  | .f, .f => .f
  | .f, .t => .top
  | .f, .top => .top
  | .t, .bot => .t
  | .t, .f => .top
  | .t, .t => .t
  | .t, .top => .top
  | .top, _ => .top

/-- Information meet `⊗` on `Belnap` (`main.tex:663-677`). -/
@[expose] public def infoInf : Belnap → Belnap → Belnap
  | .bot, _ => .bot
  | .f, .bot => .bot
  | .f, .f => .f
  | .f, .t => .bot
  | .f, .top => .f
  | .t, .bot => .bot
  | .t, .f => .bot
  | .t, .t => .t
  | .t, .top => .t
  | .top, y => y

/-- Truth ordering `≤_t` on `Belnap` (`main.tex:622-634`): `f ≤_t ⊥, ⊤ ≤_t t`. -/
@[expose] public def truthLe (x y : Belnap) : Prop :=
  x = .f ∨ y = .t ∨ x = y

/-- Decidability of `truthLe`. -/
public instance instDecidableRelTruthLe : DecidableRel truthLe := fun x y ↦ by
  unfold truthLe
  infer_instance

/-- Truth join `∨` on `Belnap` (`main.tex:685-699`). -/
@[expose] public def truthSup : Belnap → Belnap → Belnap
  | .bot, .bot => .bot
  | .bot, .f => .bot
  | .bot, .t => .t
  | .bot, .top => .t
  | .f, y => y
  | .t, _ => .t
  | .top, .bot => .t
  | .top, .f => .top
  | .top, .t => .t
  | .top, .top => .top

/-- Truth meet `∧` on `Belnap` (`main.tex:702-715`). -/
@[expose] public def truthInf : Belnap → Belnap → Belnap
  | .bot, .bot => .bot
  | .bot, .f => .f
  | .bot, .t => .bot
  | .bot, .top => .f
  | .f, _ => .f
  | .t, y => y
  | .top, .bot => .f
  | .top, .f => .f
  | .top, .t => .top
  | .top, .top => .top

/-- Wrapper carrying the information lattice `(Belnap, ≤_k, ⊕, ⊗, ⊥, ⊤)`. -/
@[ext] public structure BelnapInfo where
  /-- Underlying `Belnap` element. -/
  val : Belnap
  deriving DecidableEq, Repr

/-- Wrapper carrying the truth lattice `(Belnap, ≤_t, ∨, ∧, f, t)`. -/
@[ext] public structure BelnapTruth where
  /-- Underlying `Belnap` element. -/
  val : Belnap
  deriving DecidableEq, Repr

/-- The information ordering `(Belnap, ≤_k, ⊕, ⊗)` forms a distributive lattice (`main.tex:598`). -/
public instance instDistribLatticeBelnapInfo : DistribLattice BelnapInfo where
  le a b := infoLe a.val b.val
  le_refl a := by rcases a with ⟨x⟩; cases x <;> decide
  le_trans a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm a b := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    cases x <;> cases y <;> decide
  sup a b := ⟨infoSup a.val b.val⟩
  le_sup_left a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  le_sup_right a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  sup_le a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  inf a b := ⟨infoInf a.val b.val⟩
  inf_le_left a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  inf_le_right a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  le_inf a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  le_sup_inf a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide

/-- `⊥` is the least element and `⊤` is the greatest element of `(Belnap, ≤_k)` (`main.tex:638`). -/
public instance instBoundedOrderBelnapInfo : BoundedOrder BelnapInfo where
  top := ⟨.top⟩
  le_top _ := Or.inr (Or.inl rfl)
  bot := ⟨.bot⟩
  bot_le _ := Or.inl rfl

/-- The truth ordering `(Belnap, ≤_t, ∨, ∧)` forms a distributive lattice (`main.tex:598`). -/
public instance instDistribLatticeBelnapTruth : DistribLattice BelnapTruth where
  le a b := truthLe a.val b.val
  le_refl a := by rcases a with ⟨x⟩; cases x <;> decide
  le_trans a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm a b := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    cases x <;> cases y <;> decide
  sup a b := ⟨truthSup a.val b.val⟩
  le_sup_left a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  le_sup_right a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  sup_le a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  inf a b := ⟨truthInf a.val b.val⟩
  inf_le_left a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  inf_le_right a b := by rcases a with ⟨x⟩; rcases b with ⟨y⟩; cases x <;> cases y <;> decide
  le_inf a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide
  le_sup_inf a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    cases x <;> cases y <;> cases z <;> decide

/-- `f` is the least element and `t` is the greatest element of `(Belnap, ≤_t)` (`main.tex:624`). -/
public instance instBoundedOrderBelnapTruth : BoundedOrder BelnapTruth where
  top := ⟨.t⟩
  le_top _ := Or.inr (Or.inl rfl)
  bot := ⟨.f⟩
  bot_le _ := Or.inl rfl

/-! ### Section 5.2: Four-argument majority function and Equation (1) -/

/-- The four-argument majority function `F(x₁, x₂, x₃, x₄)` on `Belnap` (`main.tex:725-740`):
- `⊤` if at least one input is `⊤`;
- otherwise `t` if at least three inputs are `t`;
- otherwise `⊥` if at least three inputs are `⊥`;
- otherwise `f`. -/
@[expose] public def belnapMajority (x₁ x₂ x₃ x₄ : Belnap) : Belnap :=
  let xs := [x₁, x₂, x₃, x₄]
  if xs.any (· == .top) then .top
  else if 3 ≤ xs.count .t then .t
  else if 3 ≤ xs.count .bot then .bot
  else .f

/-- Subfunction `f₁` (`main.tex:758-772`): `⊤` iff `x₁ = ⊤ ∨ x₂ = ⊤`, else `⊥`. -/
@[expose] public def subF1 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | _, _ => .bot

/-- Subfunction `g₁` (`main.tex:775-789`): constantly `⊤`. -/
@[expose] public def subG1 : Belnap → Belnap → Belnap
  | _, _ => .top

/-- Subfunction `f₂` (`main.tex:796-810`): `⊤` iff `x₁ = t ∧ x₂ = t`, else `⊥`. -/
@[expose] public def subF2 : Belnap → Belnap → Belnap
  | .t, .t => .top
  | _, _ => .bot

/-- Subfunction `g₂` (`main.tex:813-826`). -/
@[expose] public def subG2 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .t, _ => .t
  | _, .t => .t
  | _, _ => .f

/-- Subfunction `f₃` (`main.tex:834-848`): `⊤` iff `{x₁, x₂} = {t, ⊥}`, else `⊥`. -/
@[expose] public def subF3 : Belnap → Belnap → Belnap
  | .bot, .t => .top
  | .t, .bot => .top
  | _, _ => .bot

/-- Subfunction `g₃` (`main.tex:851-865`). -/
@[expose] public def subG3 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .bot, .bot => .bot
  | .t, .t => .t
  | _, _ => .f

/-- Subfunction `f₄` (`main.tex:872-886`): `⊤` iff `{x₁, x₂} = {f, ⊥}`, else `⊥`. -/
@[expose] public def subF4 : Belnap → Belnap → Belnap
  | .bot, .f => .top
  | .f, .bot => .top
  | _, _ => .bot

/-- Subfunction `g₄` (`main.tex:889-903`). -/
@[expose] public def subG4 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .bot, .bot => .bot
  | _, _ => .f

/-- Subfunction `f₅` (`main.tex:911-925`): `⊤` iff `x₁ = f ∧ x₂ = f`, else `⊥`. -/
@[expose] public def subF5 : Belnap → Belnap → Belnap
  | .f, .f => .top
  | _, _ => .bot

/-- Subfunction `g₅` (`main.tex:928-942`). -/
@[expose] public def subG5 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | _, _ => .f

/-- Subfunction `f₆` (`main.tex:950-964`): `⊤` iff `{x₁, x₂} = {f, t}`, else `⊥`. -/
@[expose] public def subF6 : Belnap → Belnap → Belnap
  | .f, .t => .top
  | .t, .f => .top
  | _, _ => .bot

/-- Subfunction `g₆` (`main.tex:967-981`). -/
@[expose] public def subG6 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .t, .t => .t
  | _, _ => .f

/-- Subfunction `f₇` (`main.tex:989-1003`): `⊤` iff `x₁ = ⊥ ∧ x₂ = ⊥`, else `⊥`. -/
@[expose] public def subF7 : Belnap → Belnap → Belnap
  | .bot, .bot => .top
  | _, _ => .bot

/-- Subfunction `g₇` (`main.tex:1006-1020`). -/
@[expose] public def subG7 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .bot, _ => .bot
  | _, .bot => .bot
  | _, _ => .f

/-- Indexed family `f₁, ..., f₇` (`Fin 7`-indexed, `0 ↦ f₁`, ..., `6 ↦ f₇`). -/
@[expose] public def subF : Fin 7 → Belnap → Belnap → Belnap
  | ⟨0, _⟩ => subF1
  | ⟨1, _⟩ => subF2
  | ⟨2, _⟩ => subF3
  | ⟨3, _⟩ => subF4
  | ⟨4, _⟩ => subF5
  | ⟨5, _⟩ => subF6
  | ⟨6, _⟩ => subF7

/-- Indexed family `g₁, ..., g₇` (`Fin 7`-indexed, `0 ↦ g₁`, ..., `6 ↦ g₇`). -/
@[expose] public def subG : Fin 7 → Belnap → Belnap → Belnap
  | ⟨0, _⟩ => subG1
  | ⟨1, _⟩ => subG2
  | ⟨2, _⟩ => subG3
  | ⟨3, _⟩ => subG4
  | ⟨4, _⟩ => subG5
  | ⟨5, _⟩ => subG6
  | ⟨6, _⟩ => subG7

/-- **Equation (1) (`main.tex:751`)**: the four-argument majority function decomposes identically
as `⨁_{i=1}^7 (f_i(x₁, x₂) ⊗ g_i(x₃, x₄))`. -/
public theorem belnapMajority_eq_decomposed (x₁ x₂ x₃ x₄ : Belnap) :
    belnapMajority x₁ x₂ x₃ x₄ =
      infoSup (infoInf (subF1 x₁ x₂) (subG1 x₃ x₄))
        (infoSup (infoInf (subF2 x₁ x₂) (subG2 x₃ x₄))
          (infoSup (infoInf (subF3 x₁ x₂) (subG3 x₃ x₄))
            (infoSup (infoInf (subF4 x₁ x₂) (subG4 x₃ x₄))
              (infoSup (infoInf (subF5 x₁ x₂) (subG5 x₃ x₄))
                (infoSup (infoInf (subF6 x₁ x₂) (subG6 x₃ x₄))
                  (infoInf (subF7 x₁ x₂) (subG7 x₃ x₄))))))) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> rfl

/-- Equivalent `Fin 7`-fold formulation of Equation (1) (`main.tex:751`). -/
public theorem belnapMajority_eq_foldr (x₁ x₂ x₃ x₄ : Belnap) :
    belnapMajority x₁ x₂ x₃ x₄ =
      (List.finRange 7).foldr
        (fun i acc ↦ infoSup (infoInf (subF i x₁ x₂) (subG i x₃ x₄)) acc) .bot := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> rfl

/-! #### Explicit typed linear lambda combinators for four-variable Belnap decompositions -/

/-- Transport a binary function on `Belnap` to `Fin 4 → Fin 4 → Fin 4` via `belnapEquivFin4`. -/
@[expose] public def encodeBelnapBin (h : Belnap → Belnap → Belnap) : Fin 4 → Fin 4 → Fin 4 :=
  fun a b ↦ belnapEquivFin4 (h (belnapEquivFin4.symm a) (belnapEquivFin4.symm b))

/-- Encode four Belnap inputs as a tuple `Fin 4 → Fin 4` via `belnapEquivFin4`. -/
@[expose] public def belnapTuple4 (x₁ x₂ x₃ x₄ : Belnap) : Fin 4 → Fin 4
  | ⟨0, _⟩ => belnapEquivFin4 x₁
  | ⟨1, _⟩ => belnapEquivFin4 x₂
  | ⟨2, _⟩ => belnapEquivFin4 x₃
  | ⟨3, _⟩ => belnapEquivFin4 x₄

/-- Pure linear lambda combinator `λ x₁ x₂ x₃ x₄. op (f x₁ x₂) (g x₃ x₄)` combining disjoint
two-variable combinators `f(x₁, x₂)` and `g(x₃, x₄)` via `op`. -/
@[expose] public def splitPair4Comb (op f g : Term) : Term :=
  Term.absN 4
    (.app (.app op (.app (.app f (.bvar 3)) (.bvar 2)))
      (.app (.app g (.bvar 1)) (.bvar 0)))

/-- `splitPair4Comb op f g` is pure lambda whenever `op`, `f`, `g` are. -/
public theorem isPureLambda_splitPair4Comb {op f g : Term}
    (hop : op.IsPureLambda) (hf : f.IsPureLambda) (hg : g.IsPureLambda) :
    (splitPair4Comb op f g).IsPureLambda :=
  ⟨⟨hop, ⟨⟨hf, trivial⟩, trivial⟩⟩, ⟨⟨hg, trivial⟩, trivial⟩⟩

/-- `splitPair4Comb op f g` is locally closed whenever `op`, `f`, `g` are. -/
public theorem lc_splitPair4Comb {op f g : Term} (hop : op.LC) (hf : f.LC) (hg : g.LC) :
    (splitPair4Comb op f g).LC := by
  refine ⟨⟨Term.lcAt_mono hop (Nat.zero_le 4),
      ⟨⟨Term.lcAt_mono hf (Nat.zero_le 4), Term.lcAt_bvar_of_lt (by omega)⟩,
        Term.lcAt_bvar_of_lt (by omega)⟩⟩,
    ⟨⟨Term.lcAt_mono hg (Nat.zero_le 4), Term.lcAt_bvar_of_lt (by omega)⟩,
      Term.lcAt_bvar_of_lt (by omega)⟩⟩

/-- `splitPair4Comb op f g` has type `U_{4, r}` when `op, f, g : U_{2, r}`. -/
public theorem hasType_splitPair4Comb {r : ℕ} {op f g : Term}
    (hop : HasType [] op (Ty.arrowType 2 r))
    (hf : HasType [] f (Ty.arrowType 2 r))
    (hg : HasType [] g (Ty.arrowType 2 r)) :
    HasType [] (splitPair4Comb op f g) (Ty.arrowType 4 r) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hhop := hop.lc_term
  have hhf := hf.lc_term
  have hhg := hg.lc_term
  let As : List Ty := [Ty.baseType r, Ty.baseType r, Ty.baseType r, Ty.baseType r]
  change HasType [] (Term.absN As.length
    (.app (.app op (.app (.app f (.bvar 3)) (.bvar 2)))
      (.app (.app g (.bvar 1)) (.bvar 0)))) (arrowList As (Ty.baseType r))
  refine hasTypeGen_absN ∅ As (by
    intro A hA
    simp only [As, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> exact hlcT) ?_
  intro xs hlen hnd _
  match xs, hlen with
  | [x₁, x₂, x₃, x₄], _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, ⟨h34, _⟩⟩
    have hopen : openListDesc ([x₁, x₂, x₃, x₄].map Term.fvar)
        (.app (.app op (.app (.app f (.bvar 3)) (.bvar 2)))
          (.app (.app g (.bvar 1)) (.bvar 0))) =
        .app (.app op (.app (.app f (.fvar x₁)) (.fvar x₂)))
          (.app (.app g (.fvar x₃)) (.fvar x₄)) := by
      simp [Term.openTmRec_of_lc hhop, Term.openTmRec_of_lc hhf, Term.openTmRec_of_lc hhg]
    rw [hopen]
    have hf1 : HasType [(x₁, Ty.baseType r)] (.app f (.fvar x₁))
        (.arr (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l hf (HasTypeGen.id hlcT)
    have hf12 : HasType [(x₁, Ty.baseType r), (x₂, Ty.baseType r)]
        (.app (.app f (.fvar x₁)) (.fvar x₂)) (Ty.baseType r) := by
      refine HasTypeGen.app hf1 (HasTypeGen.id hlcT) ?_
      simp [ctxDom_cons, ctxDom_nil, h12]
    have hg3 : HasType [(x₃, Ty.baseType r)] (.app g (.fvar x₃))
        (.arr (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l hg (HasTypeGen.id hlcT)
    have hg34 : HasType [(x₃, Ty.baseType r), (x₄, Ty.baseType r)]
        (.app (.app g (.fvar x₃)) (.fvar x₄)) (Ty.baseType r) := by
      refine HasTypeGen.app hg3 (HasTypeGen.id hlcT) ?_
      simp [ctxDom_cons, ctxDom_nil, h34]
    have hopL : HasType [(x₁, Ty.baseType r), (x₂, Ty.baseType r)]
        (.app op (.app (.app f (.fvar x₁)) (.fvar x₂)))
        (.arr (Ty.baseType r) (Ty.baseType r)) :=
      HasTypeGen.app_closed_l hop hf12
    have hfull : HasType ([(x₁, Ty.baseType r), (x₂, Ty.baseType r)] ++
        [(x₃, Ty.baseType r), (x₄, Ty.baseType r)])
        (.app (.app op (.app (.app f (.fvar x₁)) (.fvar x₂)))
          (.app (.app g (.fvar x₃)) (.fvar x₄))) (Ty.baseType r) := by
      refine HasTypeGen.app hopL hg34 ?_
      simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left, Finset.disjoint_empty_left,
        Finset.mem_insert, Finset.notMem_empty, or_false, not_or, and_true]
      exact ⟨⟨h13, h14⟩, ⟨h23, h24⟩⟩
    have hperm : ([(x₁, Ty.baseType r), (x₂, Ty.baseType r)] ++
        [(x₃, Ty.baseType r), (x₄, Ty.baseType r)]).Perm
        (([x₁, x₂, x₃, x₄].zip As).reverse ++ []) := by
      simp only [As, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.append_nil]
      exact List.reverse_perm [(x₄, Ty.baseType r), (x₃, Ty.baseType r),
        (x₂, Ty.baseType r), (x₁, Ty.baseType r)]
    exact hfull.perm hperm

/-- `StepBeta1` reduction of `splitPair4Comb op f g` on four locally closed arguments. -/
public theorem splitPair4Comb_beta1 {op f g a b c d : Term}
    (hop : op.LC) (hf : f.LC) (hg : g.LC) (ha : a.LC) (hb : b.LC) (hc : c.LC) (hd : d.LC) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (splitPair4Comb op f g) [a, b, c, d])
      (.app (.app op (.app (.app f a) b)) (.app (.app g c) d)) := by
  have hbody : (Term.app (.app op (.app (.app f (.bvar 3)) (.bvar 2)))
      (.app (.app g (.bvar 1)) (.bvar 0))).LCAt 4 :=
    ⟨⟨Term.lcAt_mono hop (Nat.zero_le 4),
        ⟨⟨Term.lcAt_mono hf (Nat.zero_le 4), Term.lcAt_bvar_of_lt (by omega)⟩,
          Term.lcAt_bvar_of_lt (by omega)⟩⟩,
      ⟨⟨Term.lcAt_mono hg (Nat.zero_le 4), Term.lcAt_bvar_of_lt (by omega)⟩,
        Term.lcAt_bvar_of_lt (by omega)⟩⟩
  have hss : ∀ s ∈ ([a, b, c, d] : List Term), s.LC := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption
  have hsteps := (absN_appList_steps (n := 4) (ss := [a, b, c, d]) rfl hbody hss).reflTransGen
  have hopen : openListDesc [a, b, c, d]
      (.app (.app op (.app (.app f (.bvar 3)) (.bvar 2)))
        (.app (.app g (.bvar 1)) (.bvar 0))) =
      .app (.app op (.app (.app f a) b)) (.app (.app g c) d) := by
    simp [Term.openTmRec_of_lc hop, Term.openTmRec_of_lc hf, Term.openTmRec_of_lc hg,
      Term.openTmRec_of_lc ha, Term.openTmRec_of_lc hb, Term.openTmRec_of_lc hc]
  rw [hopen] at hsteps
  exact hsteps

private theorem lc_app {t s : Term} (ht : t.LC) (hs : s.LC) : (Term.app t s).LC :=
  ⟨ht, hs⟩

/-- Auxiliary tuple-of-4 evaluation lemma for `splitPair4Comb`. -/
private theorem splitPair4Comb_eval_beta {opTerm fTerm gTerm : Term}
    {opFn fFn gFn : Belnap → Belnap → Belnap}
    (hop_lc : opTerm.LC) (hf_lc : fTerm.LC) (hg_lc : gTerm.LC)
    (hop : ∀ a b : Belnap, Relation.ReflTransGen StepBeta
      (.app (.app opTerm (valComb 4 (belnapEquivFin4 a))) (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (opFn a b))))
    (hf : ∀ a b : Belnap, Relation.ReflTransGen StepBeta
      (.app (.app fTerm (valComb 4 (belnapEquivFin4 a))) (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (fFn a b))))
    (hg : ∀ a b : Belnap, Relation.ReflTransGen StepBeta
      (.app (.app gTerm (valComb 4 (belnapEquivFin4 a))) (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (gFn a b))))
    (x₁ x₂ x₃ x₄ : Belnap) :
    Relation.ReflTransGen StepBeta
      (Term.appList (splitPair4Comb opTerm fTerm gTerm) (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 (opFn (fFn x₁ x₂) (gFn x₃ x₄)))) := by
  have hvalArgs : valArgs (belnapTuple4 x₁ x₂ x₃ x₄) =
      [valComb 4 (belnapEquivFin4 x₁), valComb 4 (belnapEquivFin4 x₂),
        valComb 4 (belnapEquivFin4 x₃), valComb 4 (belnapEquivFin4 x₄)] := by
    simp [valArgs_eq_map_finRange, List.finRange_succ, belnapTuple4]
  rw [hvalArgs]
  have h1 := ReflTransGen.beta_of_beta1
    (splitPair4Comb_beta1 hop_lc hf_lc hg_lc
      (lc_valComb 4 (belnapEquivFin4 x₁)) (lc_valComb 4 (belnapEquivFin4 x₂))
      (lc_valComb 4 (belnapEquivFin4 x₃)) (lc_valComb 4 (belnapEquivFin4 x₄)))
  have h2 := ReflTransGen.cong_appL
    (ReflTransGen.cong_appR hop_lc (hf x₁ x₂))
    (lc_app (lc_app hg_lc (lc_valComb 4 (belnapEquivFin4 x₃))) (lc_valComb 4 (belnapEquivFin4 x₄)))
  have h3 := ReflTransGen.cong_appR
    (lc_app hop_lc (lc_valComb 4 (belnapEquivFin4 (fFn x₁ x₂)))) (hg x₃ x₄)
  exact h1.trans (h2.trans (h3.trans (hop (fFn x₁ x₂) (gFn x₃ x₄))))

/-- Pointwise right-fold of a list of 4-variable combinators of type `U_{4,4}` using a binary
combinator `opComb : U_{2,4}` (via `pointwiseBinComb 4 opComb 4`). -/
@[expose] public def foldPointwise4Comb (opComb fallback : Term) : List Term → Term
  | [] => fallback
  | [t] => t
  | t :: t' :: ts =>
    .app (.app (pointwiseBinComb 4 opComb 4) t) (foldPointwise4Comb opComb fallback (t' :: ts))

/-- `foldPointwise4Comb opComb fallback ts` has type `U_{4,4}` whenever `opComb : U_{2,4}`,
`fallback : U_{4,4}`, and every element of `ts` has type `U_{4,4}`. -/
public theorem hasType_foldPointwise4Comb {opComb fallback : Term}
    (hop : HasType [] opComb (Ty.arrowType 2 4))
    (hfb : HasType [] fallback (Ty.arrowType 4 4)) :
    ∀ {ts : List Term}, (∀ t ∈ ts, HasType [] t (Ty.arrowType 4 4)) →
      HasType [] (foldPointwise4Comb opComb fallback ts) (Ty.arrowType 4 4)
  | [], _ => hfb
  | [t], hts => hts t List.mem_cons_self
  | t :: t' :: ts, hts => by
    have hpw := hasType_pointwiseBinComb 4 hop 4
    have ht := hts t List.mem_cons_self
    have hrec := hasType_foldPointwise4Comb hop hfb
      (ts := t' :: ts) (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu))
    exact HasTypeGen.app_closed_r (HasTypeGen.app_closed_r hpw ht) hrec

/-- Binary combinator realization helper for `binaryComb 4 (encodeBelnapBin h)` via `StepBeta`. -/
private theorem binaryComb_belnap_beta (h : Belnap → Belnap → Belnap) (a b : Belnap) :
    Relation.ReflTransGen StepBeta
      (.app (.app (binaryComb 4 (encodeBelnapBin h)) (valComb 4 (belnapEquivFin4 a)))
        (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (h a b))) := by
  have h1 := ReflTransGen.beta_of_beta1
    (binaryComb_beta1 4 (encodeBelnapBin h) (belnapEquivFin4 a) (belnapEquivFin4 b))
  simpa [encodeBelnapBin] using h1

/-- Pointwise binary combination step for `foldPointwise4Comb`. -/
private theorem pointwiseBin4_eval_beta {opTerm t₁ t₂ : Term}
    {opFn : Belnap → Belnap → Belnap} {v₁ v₂ : Belnap}
    {x₁ x₂ x₃ x₄ : Belnap}
    (hop_lc : opTerm.LC) (ht₁_lc : t₁.LC) (ht₂_lc : t₂.LC)
    (hop : ∀ a b : Belnap, Relation.ReflTransGen StepBeta
      (.app (.app opTerm (valComb 4 (belnapEquivFin4 a))) (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (opFn a b))))
    (ht₁ : Relation.ReflTransGen StepBeta
      (Term.appList t₁ (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 v₁)))
    (ht₂ : Relation.ReflTransGen StepBeta
      (Term.appList t₂ (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 v₂))) :
    Relation.ReflTransGen StepBeta
      (Term.appList (.app (.app (pointwiseBinComb 4 opTerm 4) t₁) t₂)
        (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 (opFn v₁ v₂))) := by
  let xs : Fin 4 → Fin 4 := belnapTuple4 x₁ x₂ x₃ x₄
  have hargs_lc : ∀ s ∈ valArgs xs, s.LC := by
    intro s hs
    simp only [valArgs_eq_map_finRange, List.mem_map] at hs
    rcases hs with ⟨i, _, rfl⟩
    exact lc_valComb 4 _
  have h1 := pointwiseBinComb_beta 4 hop_lc 4 xs ht₁_lc ht₂_lc
  have h2 := ReflTransGen.cong_appL
    (ReflTransGen.cong_appR hop_lc ht₁) (lc_appList ht₂_lc hargs_lc)
  have h3 := ReflTransGen.cong_appR (lc_app hop_lc (lc_valComb 4 (belnapEquivFin4 v₁))) ht₂
  exact h1.trans (h2.trans (h3.trans (hop v₁ v₂)))

/-- Explicit Equation (1) combinator (`main.tex:751`) representing `belnapMajority` in the
decomposed circuit style using the seven subfunction pairs `(f_i, g_i)` (`1 ≤ i ≤ 7`), `⊗`,
and six occurrences of `⊕`. -/
@[expose] public def belnapMajorityDecompComb : Term :=
  foldPointwise4Comb (binaryComb 4 (encodeBelnapBin infoSup))
    (constNComb 4 4 (belnapEquivFin4 .bot))
    [ splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF1)) (binaryComb 4 (encodeBelnapBin subG1)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF2)) (binaryComb 4 (encodeBelnapBin subG2)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF3)) (binaryComb 4 (encodeBelnapBin subG3)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF4)) (binaryComb 4 (encodeBelnapBin subG4)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF5)) (binaryComb 4 (encodeBelnapBin subG5)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF6)) (binaryComb 4 (encodeBelnapBin subG6)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF7)) (binaryComb 4 (encodeBelnapBin subG7)) ]

/-- `belnapMajorityDecompComb` is well-typed with polymorphic linear type `U_{4,4}`. -/
public theorem hasType_belnapMajorityDecompComb :
    HasType [] belnapMajorityDecompComb (Ty.arrowType 4 4) := by
  refine hasType_foldPointwise4Comb
    (hasType_binaryComb 4 _) (hasType_constNComb 4 4 _) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasType_splitPair4Comb
      (hasType_binaryComb 4 _) (hasType_binaryComb 4 _) (hasType_binaryComb 4 _)

/-- `belnapMajorityDecompComb` represents `belnapMajority` via `StepBeta` on all `4⁴ = 256`
four-tuples of Belnap values (`main.tex:748-752`). -/
public theorem belnapMajorityDecompComb_beta (x₁ x₂ x₃ x₄ : Belnap) :
    Relation.ReflTransGen StepBeta
      (Term.appList belnapMajorityDecompComb (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 (belnapMajority x₁ x₂ x₃ x₄))) := by
  rw [belnapMajority_eq_decomposed]
  have hop_lc := lc_binaryComb 4 (encodeBelnapBin infoSup)
  have hinf_lc := lc_binaryComb 4 (encodeBelnapBin infoInf)
  have hop := binaryComb_belnap_beta infoSup
  have hinf := binaryComb_belnap_beta infoInf
  have hsp : ∀ f g : Belnap → Belnap → Belnap,
      (splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g))).LC :=
    fun f g ↦ lc_splitPair4Comb hinf_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
  have heval : ∀ f g : Belnap → Belnap → Belnap,
      Relation.ReflTransGen StepBeta
        (Term.appList (splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
          (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g)))
          (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
        (valComb 4 (belnapEquivFin4 (infoInf (f x₁ x₂) (g x₃ x₄)))) :=
    fun f g ↦ splitPair4Comb_eval_beta hinf_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
      hinf (binaryComb_belnap_beta f) (binaryComb_belnap_beta g) x₁ x₂ x₃ x₄
  have hpw_lc := lc_pointwiseBinComb 4 hop_lc 4
  have hlc67 := lc_app (lc_app hpw_lc (hsp subF6 subG6)) (hsp subF7 subG7)
  have hlc57 := lc_app (lc_app hpw_lc (hsp subF5 subG5)) hlc67
  have hlc47 := lc_app (lc_app hpw_lc (hsp subF4 subG4)) hlc57
  have hlc37 := lc_app (lc_app hpw_lc (hsp subF3 subG3)) hlc47
  have hlc27 := lc_app (lc_app hpw_lc (hsp subF2 subG2)) hlc37
  have h67 := pointwiseBin4_eval_beta hop_lc (hsp subF6 subG6) (hsp subF7 subG7) hop
    (heval subF6 subG6) (heval subF7 subG7)
  have h57 := pointwiseBin4_eval_beta hop_lc (hsp subF5 subG5) hlc67 hop (heval subF5 subG5) h67
  have h47 := pointwiseBin4_eval_beta hop_lc (hsp subF4 subG4) hlc57 hop (heval subF4 subG4) h57
  have h37 := pointwiseBin4_eval_beta hop_lc (hsp subF3 subG3) hlc47 hop (heval subF3 subG3) h47
  have h27 := pointwiseBin4_eval_beta hop_lc (hsp subF2 subG2) hlc37 hop (heval subF2 subG2) h37
  exact pointwiseBin4_eval_beta hop_lc (hsp subF1 subG1) hlc27 hop (heval subF1 subG1) h27

/-! ### Section 5.3: Subfunction pair reduction -/

/-- Merged selector `f₀` combining two `{⊥, ⊤}`-valued disjoint selectors `f_a, f_b`
(`main.tex:1058-1065`). -/
@[expose] public def mergedSelector (f_a f_b : Belnap → Belnap → Belnap)
    (x₁ x₂ : Belnap) : Belnap :=
  if f_a x₁ x₂ = .top then .f
  else if f_b x₁ x₂ = .top then .t
  else .bot

/-- Merged combiner `h₀` parameterized by `θ₁, θ₂ : Belnap → Belnap` (`main.tex:1068-1081`). -/
@[expose] public def mergedCombiner (θ₁ θ₂ : Belnap → Belnap) : Belnap → Belnap → Belnap
  | .bot, _ => .bot
  | .f, y => θ₁ y
  | .t, y => θ₂ y
  | .top, _ => .top

/-- **General subfunction pair-reduction theorem (`main.tex:1050-1088`)**: whenever `f_a, f_b` take
values in `{⊥, ⊤}` with disjoint `⊤`-supports, and `g_a = θ₁ ∘ g₀`, `g_b = θ₂ ∘ g₀`, the seven
two-argument subfunction applications `(f_a ⊗ g_a) ⊕ (f_b ⊗ g_b)` collapse to three:
`h₀(f₀(x₁, x₂), g₀(x₃, x₄))`. -/
public theorem subfunction_pair_reduction
    (f_a f_b g_a g_b g_0 : Belnap → Belnap → Belnap) (θ₁ θ₂ : Belnap → Belnap)
    (hfa : ∀ x y, f_a x y = .bot ∨ f_a x y = .top)
    (hfb : ∀ x y, f_b x y = .bot ∨ f_b x y = .top)
    (hdisj : ∀ x y, ¬ (f_a x y = .top ∧ f_b x y = .top))
    (hga : ∀ u v, g_a u v = θ₁ (g_0 u v))
    (hgb : ∀ u v, g_b u v = θ₂ (g_0 u v))
    (x₁ x₂ x₃ x₄ : Belnap) :
    mergedCombiner θ₁ θ₂ (mergedSelector f_a f_b x₁ x₂) (g_0 x₃ x₄) =
      infoSup (infoInf (f_a x₁ x₂) (g_a x₃ x₄)) (infoInf (f_b x₁ x₂) (g_b x₃ x₄)) := by
  rcases hfa x₁ x₂ with ha | ha <;> rcases hfb x₁ x₂ with hb | hb
  · simp [mergedSelector, mergedCombiner, ha, hb, infoInf, infoSup]
  · simp only [mergedSelector, ha, hb, mergedCombiner, reduceCtorEq, ↓reduceIte, hgb, infoInf]
    cases θ₂ (g_0 x₃ x₄) <;> rfl
  · simp only [mergedSelector, ha, hb, mergedCombiner, ↓reduceIte, hga, infoInf]
    cases θ₁ (g_0 x₃ x₄) <;> rfl
  · exact absurd ⟨ha, hb⟩ (hdisj x₁ x₂)

/-- Unary adapter `θ₁(x) = x` for the `(3, 4)` reduction (`main.tex:1037`). -/
@[expose] public def theta34Left (x : Belnap) : Belnap := x

/-- Unary adapter `θ₂` mapping `t ↦ f` and fixing all other values (`main.tex:1039-1045`). -/
@[expose] public def theta34Right : Belnap → Belnap
  | .t => .f
  | x => x

/-- Merged selector `f₀` for `(f₃, f₄)` (`main.tex:1058-1065`). -/
@[expose] public def subF0 : Belnap → Belnap → Belnap :=
  mergedSelector subF3 subF4

/-- Shared right subfunction `g₀ = g₃` for `(g₃, g₄)` (`main.tex:1047`). -/
@[expose] public def subG0 : Belnap → Belnap → Belnap :=
  subG3

/-- Merged combiner `h₀` for `(3, 4)` (`main.tex:1068-1081`). -/
@[expose] public def subH0 : Belnap → Belnap → Belnap :=
  mergedCombiner theta34Left theta34Right

/-- Note that `theta34Right .t = theta34Right .f = .f`, so the printed cell `θ₂(f)` in row `t`,
column `t` of `main.tex:1077` evaluates identically to `θ₂(t) = f`. -/
public theorem subH0_t_t_eq : subH0 .t .t = theta34Right .f := rfl

/-- **Section 5.3 `(3, 4)` reduction (`main.tex:1085`)**:
`h₀(f₀(x₁, x₂), g₀(x₃, x₄)) = (f₃(x₁, x₂) ⊗ g₃(x₃, x₄)) ⊕ (f₄(x₁, x₂) ⊗ g₄(x₃, x₄))`. -/
public theorem belnap_pair34_reduction (x₁ x₂ x₃ x₄ : Belnap) :
    subH0 (subF0 x₁ x₂) (subG0 x₃ x₄) =
      infoSup (infoInf (subF3 x₁ x₂) (subG3 x₃ x₄)) (infoInf (subF4 x₁ x₂) (subG4 x₃ x₄)) :=
  subfunction_pair_reduction subF3 subF4 subG3 subG4 subG0 theta34Left theta34Right
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun u v ↦ by cases u <;> cases v <;> rfl)
    (fun u v ↦ by cases u <;> cases v <;> rfl)
    x₁ x₂ x₃ x₄

/-- The `(3, 4)` reduction replaces `7` two-argument subfunctions (`f₃, g₃, f₄, g₄, ⊗, ⊗, ⊕`)
by `3` (`f₀, g₀, h₀`), saving `4` two-argument subfunctions (`main.tex:1087`). -/
public theorem belnapMajority_eq_reduced34 (x₁ x₂ x₃ x₄ : Belnap) :
    belnapMajority x₁ x₂ x₃ x₄ =
      infoSup (infoInf (subF1 x₁ x₂) (subG1 x₃ x₄))
        (infoSup (infoInf (subF2 x₁ x₂) (subG2 x₃ x₄))
          (infoSup (subH0 (subF0 x₁ x₂) (subG0 x₃ x₄))
            (infoSup (infoInf (subF5 x₁ x₂) (subG5 x₃ x₄))
              (infoSup (infoInf (subF6 x₁ x₂) (subG6 x₃ x₄))
                (infoInf (subF7 x₁ x₂) (subG7 x₃ x₄)))))) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> rfl

/-- Reduced 6-block linear lambda combinator for `belnapMajority` after merging `(3, 4)` into
`h₀(f₀(x₁, x₂), g₀(x₃, x₄))` (using `16` two-argument subfunction combinators instead of `20`,
a reduction of `4`, `main.tex:1087`). -/
@[expose] public def belnapMajorityReducedComb : Term :=
  foldPointwise4Comb (binaryComb 4 (encodeBelnapBin infoSup))
    (constNComb 4 4 (belnapEquivFin4 .bot))
    [ splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF1)) (binaryComb 4 (encodeBelnapBin subG1)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF2)) (binaryComb 4 (encodeBelnapBin subG2)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin subH0))
        (binaryComb 4 (encodeBelnapBin subF0)) (binaryComb 4 (encodeBelnapBin subG0)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF5)) (binaryComb 4 (encodeBelnapBin subG5)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF6)) (binaryComb 4 (encodeBelnapBin subG6)),
      splitPair4Comb (binaryComb 4 (encodeBelnapBin infoInf))
        (binaryComb 4 (encodeBelnapBin subF7)) (binaryComb 4 (encodeBelnapBin subG7)) ]

/-- `belnapMajorityReducedComb` has polymorphic linear type `U_{4,4}`. -/
public theorem hasType_belnapMajorityReducedComb :
    HasType [] belnapMajorityReducedComb (Ty.arrowType 4 4) := by
  refine hasType_foldPointwise4Comb
    (hasType_binaryComb 4 _) (hasType_constNComb 4 4 _) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasType_splitPair4Comb
      (hasType_binaryComb 4 _) (hasType_binaryComb 4 _) (hasType_binaryComb 4 _)

/-- `belnapMajorityReducedComb` represents `belnapMajority` via `StepBeta` on all `256` inputs. -/
public theorem belnapMajorityReducedComb_beta (x₁ x₂ x₃ x₄ : Belnap) :
    Relation.ReflTransGen StepBeta
      (Term.appList belnapMajorityReducedComb (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 (belnapMajority x₁ x₂ x₃ x₄))) := by
  rw [belnapMajority_eq_reduced34]
  have hop_lc := lc_binaryComb 4 (encodeBelnapBin infoSup)
  have hop := binaryComb_belnap_beta infoSup
  have hsp : ∀ op f g : Belnap → Belnap → Belnap,
      (splitPair4Comb (binaryComb 4 (encodeBelnapBin op))
        (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g))).LC :=
    fun op f g ↦ lc_splitPair4Comb (lc_binaryComb 4 _) (lc_binaryComb 4 _) (lc_binaryComb 4 _)
  have heval : ∀ op f g : Belnap → Belnap → Belnap,
      Relation.ReflTransGen StepBeta
        (Term.appList (splitPair4Comb (binaryComb 4 (encodeBelnapBin op))
          (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g)))
          (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
        (valComb 4 (belnapEquivFin4 (op (f x₁ x₂) (g x₃ x₄)))) :=
    fun op f g ↦ splitPair4Comb_eval_beta (lc_binaryComb 4 _) (lc_binaryComb 4 _)
      (lc_binaryComb 4 _) (binaryComb_belnap_beta op) (binaryComb_belnap_beta f)
      (binaryComb_belnap_beta g) x₁ x₂ x₃ x₄
  have hpw_lc := lc_pointwiseBinComb 4 hop_lc 4
  have hlc67 := lc_app (lc_app hpw_lc (hsp infoInf subF6 subG6)) (hsp infoInf subF7 subG7)
  have hlc57 := lc_app (lc_app hpw_lc (hsp infoInf subF5 subG5)) hlc67
  have hlc07 := lc_app (lc_app hpw_lc (hsp subH0 subF0 subG0)) hlc57
  have hlc27 := lc_app (lc_app hpw_lc (hsp infoInf subF2 subG2)) hlc07
  have h67 := pointwiseBin4_eval_beta hop_lc (hsp infoInf subF6 subG6) (hsp infoInf subF7 subG7) hop
    (heval infoInf subF6 subG6) (heval infoInf subF7 subG7)
  have h57 := pointwiseBin4_eval_beta hop_lc (hsp infoInf subF5 subG5) hlc67 hop
    (heval infoInf subF5 subG5) h67
  have h07 := pointwiseBin4_eval_beta hop_lc (hsp subH0 subF0 subG0) hlc57 hop
    (heval subH0 subF0 subG0) h57
  have h27 := pointwiseBin4_eval_beta hop_lc (hsp infoInf subF2 subG2) hlc07 hop
    (heval infoInf subF2 subG2) h07
  exact pointwiseBin4_eval_beta hop_lc (hsp infoInf subF1 subG1) hlc27 hop
    (heval infoInf subF1 subG1) h27

/-- **Additional reducible pair family `(1, i)` for `2 ≤ i ≤ 7` (`main.tex:1090-1092`)**:
since `g₁` is constantly `⊤`, we take `g₀ = g_i`, `θ₁(y) = ⊤`, and `θ₂(y) = y`. -/
public theorem belnap_pair1i_reduction (i : Fin 7) (hi : 1 ≤ i.val) (x₁ x₂ x₃ x₄ : Belnap) :
    mergedCombiner (fun _ ↦ .top) id (mergedSelector subF1 (subF i) x₁ x₂) (subG i x₃ x₄) =
      infoSup (infoInf (subF1 x₁ x₂) (subG1 x₃ x₄))
        (infoInf (subF i x₁ x₂) (subG i x₃ x₄)) := by
  refine subfunction_pair_reduction subF1 (subF i) subG1 (subG i) (subG i) (fun _ ↦ .top) id
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by fin_cases i <;> cases x <;> cases y <;> decide)
    (fun x y ↦ by fin_cases i <;> simp at hi <;> cases x <;> cases y <;> decide)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x₁ x₂ x₃ x₄

/-- **Additional reducible pair `(5, 6)` (`main.tex:1095-1097`)**:
`g₀ = g₆`, `θ₁(t) = f` (else identity), `θ₂ = id`. -/
public theorem belnap_pair56_reduction (x₁ x₂ x₃ x₄ : Belnap) :
    mergedCombiner theta34Right id (mergedSelector subF5 subF6 x₁ x₂) (subG6 x₃ x₄) =
      infoSup (infoInf (subF5 x₁ x₂) (subG5 x₃ x₄))
        (infoInf (subF6 x₁ x₂) (subG6 x₃ x₄)) :=
  subfunction_pair_reduction subF5 subF6 subG5 subG6 subG6 theta34Right id
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun u v ↦ by cases u <;> cases v <;> rfl)
    (fun _ _ ↦ rfl) x₁ x₂ x₃ x₄

/-- Unary adapter mapping `⊥ ↦ f` and fixing all other values. -/
@[expose] public def thetaBotToF : Belnap → Belnap
  | .bot => .f
  | x => x

/-- **Additional reducible pair `(5, 7)` (`main.tex:1099-1101`)**:
`g₀ = g₇`, `θ₁(⊥) = f` (else identity), `θ₂ = id`. -/
public theorem belnap_pair57_reduction (x₁ x₂ x₃ x₄ : Belnap) :
    mergedCombiner thetaBotToF id (mergedSelector subF5 subF7 x₁ x₂) (subG7 x₃ x₄) =
      infoSup (infoInf (subF5 x₁ x₂) (subG5 x₃ x₄))
        (infoInf (subF7 x₁ x₂) (subG7 x₃ x₄)) :=
  subfunction_pair_reduction subF5 subF7 subG5 subG7 subG7 thetaBotToF id
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun u v ↦ by cases u <;> cases v <;> rfl)
    (fun _ _ ↦ rfl) x₁ x₂ x₃ x₄

/-- Shared four-valued generator `g_{67}` for the `(6, 7)` reduction (`main.tex:1103-1105`). -/
@[expose] public def subG67 : Belnap → Belnap → Belnap
  | .top, _ => .top
  | _, .top => .top
  | .bot, _ => .bot
  | _, .bot => .bot
  | .t, .t => .t
  | _, _ => .f

/-- **Additional reducible pair `(6, 7)` (`main.tex:1103-1105`)**:
with `g₀ = subG67`, `g₆ = thetaBotToF ∘ g₀` and `g₇ = theta34Right ∘ g₀`. -/
public theorem belnap_pair67_reduction (x₁ x₂ x₃ x₄ : Belnap) :
    mergedCombiner thetaBotToF theta34Right (mergedSelector subF6 subF7 x₁ x₂) (subG67 x₃ x₄) =
      infoSup (infoInf (subF6 x₁ x₂) (subG6 x₃ x₄))
        (infoInf (subF7 x₁ x₂) (subG7 x₃ x₄)) :=
  subfunction_pair_reduction subF6 subF7 subG6 subG7 subG67 thetaBotToF theta34Right
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun x y ↦ by cases x <;> cases y <;> decide)
    (fun u v ↦ by cases u <;> cases v <;> rfl)
    (fun u v ↦ by cases u <;> cases v <;> rfl) x₁ x₂ x₃ x₄

/-! ### Section 5.4: Simplification of `⊗` and `⊕` using don't cares (and Discrepancy #7) -/

/-- General don't-care replacement principle (`main.tex:1106-1134`): any binary operation `op'`
agreeing with `op` on `Im(f) × Im(g)` may substitute for `op` in `op(f(x₁, x₂), g(x₃, x₄))`. -/
public theorem dontCare_replace {α β γ : Type*} (op op' : α → β → γ)
    (f : Belnap → Belnap → α) (g : Belnap → Belnap → β)
    (hagree : ∀ a b, (∃ x₁ x₂, f x₁ x₂ = a) → (∃ x₃ x₄, g x₃ x₄ = b) → op' a b = op a b)
    (x₁ x₂ x₃ x₄ : Belnap) :
    op' (f x₁ x₂) (g x₃ x₄) = op (f x₁ x₂) (g x₃ x₄) :=
  hagree (f x₁ x₂) (g x₃ x₄) ⟨x₁, x₂, rfl⟩ ⟨x₃, x₄, rfl⟩

/-- Exact transcription of the paper's `⊗'` table (`main.tex:1114-1126`), which places `⊤` in
the `(⊥, ⊤)` entry at `main.tex:1118`. -/
@[expose] public def otimesPrimeLiteral : Belnap → Belnap → Belnap
  | .bot, .bot => .bot
  | .bot, .f => .bot
  | .bot, .t => .bot
  | .bot, .top => .top
  | _, _ => .top

/-- **Discrepancy #7 (`main.tex:1118, 1129`)**: with the paper's literal `⊗'` table (having
`⊥ ⊗' ⊤ = ⊤`), `f₁(⊥, ⊥) ⊗' g₁(⊥, ⊥) = ⊤ ≠ ⊥ = f₁(⊥, ⊥) ⊗ g₁(⊥, ⊥)`, falsifying the claim
`f₁ ⊗' g₁ = f₁ ⊗ g₁` (both semantically and at the level of `valComb 4` normal forms). -/
public theorem otimesPrimeLiteral_counterexample :
    otimesPrimeLiteral (subF1 .bot .bot) (subG1 .bot .bot) = .top ∧
      infoInf (subF1 .bot .bot) (subG1 .bot .bot) = .bot ∧
      otimesPrimeLiteral (subF1 .bot .bot) (subG1 .bot .bot) ≠
        infoInf (subF1 .bot .bot) (subG1 .bot .bot) ∧
      valComb 4 (belnapEquivFin4 (otimesPrimeLiteral (subF1 .bot .bot) (subG1 .bot .bot))) ≠
        valComb 4 (belnapEquivFin4 (infoInf (subF1 .bot .bot) (subG1 .bot .bot))) := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro h
  have := valComb_injective 4 h
  exact absurd this (by decide)

/-- Repaired degenerate operation `⊗'_rep` (`⊥ ⊗'_rep y = ⊥`, and `x ⊗'_rep y = ⊤` for `x ≠ ⊥`). -/
@[expose] public def otimesPrimeRepaired : Belnap → Belnap → Belnap
  | .bot, _ => .bot
  | _, _ => .top

/-- Repaired `⊗'` satisfies `f₁ ⊗'_rep g₁ = f₁ ⊗ g₁` identically on all `256` inputs. -/
public theorem otimesPrimeRepaired_eq (x₁ x₂ x₃ x₄ : Belnap) :
    otimesPrimeRepaired (subF1 x₁ x₂) (subG1 x₃ x₄) =
      infoInf (subF1 x₁ x₂) (subG1 x₃ x₄) :=
  dontCare_replace infoInf otimesPrimeRepaired subF1 subG1
    (fun a b ha hb ↦ by
      rcases ha with ⟨u₁, u₂, rfl⟩
      rcases hb with ⟨v₁, v₂, rfl⟩
      cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> rfl)
    x₁ x₂ x₃ x₄

/-- Optimized `I`-substitution mask table for `otimesPrimeRepaired` using only `4` `const_f`
terms (one per constant row, vs `16` unoptimized). -/
@[expose] public def otimesPrimeRepairedMasks : Fin 4 → Fin 4 → Option (Fin 4)
  | ⟨0, _⟩, ⟨3, _⟩ => some (belnapEquivFin4 .bot)
  | ⟨1, _⟩, ⟨3, _⟩ => some (belnapEquivFin4 .top)
  | ⟨2, _⟩, ⟨3, _⟩ => some (belnapEquivFin4 .top)
  | ⟨3, _⟩, ⟨3, _⟩ => some (belnapEquivFin4 .top)
  | _, _ => none

/-- `otimesPrimeRepairedMasks` uses exactly `4` `const_f` terms (a `75%` reduction from `16`). -/
public theorem otimesPrimeRepairedMasks_constFCount :
    optBinaryConstFCount 4 otimesPrimeRepairedMasks = 4 := by
  decide

/-- The 4-`const_f` linear lambda combinator `optBinaryComb 4 otimesPrimeRepairedMasks` represents
`otimesPrimeRepaired` via `StepBeta1`. -/
public theorem otimesPrimeRepairedComb_beta1 (a b : Belnap) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optBinaryComb 4 otimesPrimeRepairedMasks) (valComb 4 (belnapEquivFin4 a)))
        (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (otimesPrimeRepaired a b))) := by
  have hmasks : ∀ i : Fin 4, ∃ k : Fin 4, (otimesPrimeRepairedMasks i k).isSome := by
    intro i; fin_cases i <;> exact ⟨⟨3, by decide⟩, rfl⟩
  have hval : firstSomeFrom 4 (otimesPrimeRepairedMasks (belnapEquivFin4 a)) (belnapEquivFin4 b) =
      belnapEquivFin4 (otimesPrimeRepaired a b) := by
    cases a <;> cases b <;> decide
  simpa [hval] using optBinaryComb_beta1 4 otimesPrimeRepairedMasks hmasks
    (belnapEquivFin4 a) (belnapEquivFin4 b)

/-- Don't-care simplification of `⊗` for all `f_i ⊗ g_i` (`1 ≤ i ≤ 7`, in particular `2 ≤ i ≤ 6`,
`main.tex:1130`): since `Im(f_i) = {⊥, ⊤}`, rows `f` and `t` may be set constantly to `⊥`. -/
@[expose] public def infoInfDontCare : Belnap → Belnap → Belnap
  | .top, y => y
  | _, _ => .bot

/-- `infoInfDontCare` agrees identically with `infoInf` on `f_i(x₁, x₂)` and `g_i(x₃, x₄)` for
every `i : Fin 7` (`main.tex:1130`). -/
public theorem infoInfDontCare_eq_infoInf (i : Fin 7) (x₁ x₂ x₃ x₄ : Belnap) :
    infoInfDontCare (subF i x₁ x₂) (subG i x₃ x₄) =
      infoInf (subF i x₁ x₂) (subG i x₃ x₄) := by
  refine dontCare_replace infoInf infoInfDontCare (subF i) (subG i) ?_ x₁ x₂ x₃ x₄
  intro a b ha _
  rcases ha with ⟨u₁, u₂, rfl⟩
  fin_cases i <;> cases u₁ <;> cases u₂ <;> cases b <;> rfl

/-- `I`-substitution mask table for `infoInfDontCare` using only `7` `const_f` terms (`1` each on
rows `⊥, f, t`, plus `4` on the identity row `⊤`). -/
@[expose] public def infoInfDontCareMasks : Fin 4 → Fin 4 → Option (Fin 4)
  | ⟨0, _⟩, ⟨3, _⟩ => some ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => some ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => some ⟨0, by decide⟩
  | ⟨3, _⟩, j => some j
  | _, _ => none

/-- `infoInfDontCareMasks` uses exactly `7` `const_f` terms (vs `16` unoptimized). -/
public theorem infoInfDontCareMasks_constFCount :
    optBinaryConstFCount 4 infoInfDontCareMasks = 7 := by
  decide

/-- `optBinaryComb 4 infoInfDontCareMasks` represents `infoInfDontCare` via `StepBeta1`. -/
public theorem infoInfDontCareComb_beta1 (a b : Belnap) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optBinaryComb 4 infoInfDontCareMasks) (valComb 4 (belnapEquivFin4 a)))
        (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (infoInfDontCare a b))) := by
  have hmasks : ∀ i : Fin 4, ∃ k : Fin 4, (infoInfDontCareMasks i k).isSome := by
    intro i; fin_cases i <;> exact ⟨⟨3, by decide⟩, rfl⟩
  have hval : firstSomeFrom 4 (infoInfDontCareMasks (belnapEquivFin4 a)) (belnapEquivFin4 b) =
      belnapEquivFin4 (infoInfDontCare a b) := by
    cases a <;> cases b <;> decide
  simpa [hval] using optBinaryComb_beta1 4 infoInfDontCareMasks hmasks
    (belnapEquivFin4 a) (belnapEquivFin4 b)

/-- **Partition property of `{f_i⁻¹(⊤)}`** (`main.tex:1131-1134`): every pair `(x₁, x₂)` makes
`f_i(x₁, x₂) = ⊤` for a unique index `i : Fin 7`, and `⊥` for all other six indices. -/
public theorem subF_partition (x₁ x₂ : Belnap) :
    ∃! i : Fin 7, subF i x₁ x₂ = .top := by
  cases x₁ <;> cases x₂
  · exact ⟨⟨6, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨3, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨2, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨3, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨4, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨5, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨2, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨5, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨1, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩
  · exact ⟨⟨0, by decide⟩, rfl, fun j hj ↦ by fin_cases j <;> simp_all [subF, subF1, subF2,
      subF3, subF4, subF5, subF6, subF7]⟩

/-- For any two disjoint subsets `S, T ⊆ Fin 7`, at least one of the partial `⊕`-sums over `S`
and `T` equals `⊥`; hence all nine pairs `(a, b) ∈ {f, t, ⊤} × {f, t, ⊤}` are don't cares for
every `⊕` gate in Equation (1) (`main.tex:1131-1134`). -/
public theorem infoSup_dontCare_of_disjoint {S T : List (Fin 7)}
    (hdisj : ∀ i ∈ S, i ∉ T) (x₁ x₂ x₃ x₄ : Belnap) :
    S.foldr (fun i acc ↦ infoSup (infoInf (subF i x₁ x₂) (subG i x₃ x₄)) acc) .bot = .bot ∨
      T.foldr (fun i acc ↦ infoSup (infoInf (subF i x₁ x₂) (subG i x₃ x₄)) acc) .bot = .bot := by
  have hfold_bot : ∀ (L : List (Fin 7)), (∀ i ∈ L, subF i x₁ x₂ ≠ .top) →
      L.foldr (fun i acc ↦ infoSup (infoInf (subF i x₁ x₂) (subG i x₃ x₄)) acc) .bot = .bot := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i is ih =>
      have hbot : subF i x₁ x₂ = .bot := by
        have hbin : subF i x₁ x₂ = .bot ∨ subF i x₁ x₂ = .top := by
          fin_cases i <;> cases x₁ <;> cases x₂ <;> decide
        exact hbin.resolve_right (hL i List.mem_cons_self)
      simp only [List.foldr_cons, hbot, infoInf, infoSup]
      exact ih (fun j hj ↦ hL j (List.mem_cons_of_mem _ hj))
  rcases subF_partition x₁ x₂ with ⟨i₀, hi₀, huniq⟩
  by_cases hmem : i₀ ∈ S
  · right
    refine hfold_bot T fun j hj htop ↦ ?_
    exact hdisj i₀ hmem (huniq j htop ▸ hj)
  · left
    refine hfold_bot S fun j hj htop ↦ ?_
    exact hmem (huniq j htop ▸ hj)

/-- Don't-care simplification of `⊕` (`main.tex:1131-1134`): whenever `x ≠ ⊥`, the second argument
is guaranteed to be `⊥`, so rows `f, t, ⊤` become constant `f, t, ⊤`. -/
@[expose] public def infoSupDontCare : Belnap → Belnap → Belnap
  | .bot, y => y
  | x, _ => x

/-- `I`-substitution mask table for `infoSupDontCare` using only `7` `const_f` terms (`4` on row
`⊥`, plus `1` each on the constant rows `f, t, ⊤`). -/
@[expose] public def infoSupDontCareMasks : Fin 4 → Fin 4 → Option (Fin 4)
  | ⟨0, _⟩, j => some j
  | ⟨1, _⟩, ⟨3, _⟩ => some ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => some ⟨2, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => some ⟨3, by decide⟩
  | _, _ => none

/-- `infoSupDontCareMasks` uses exactly `7` `const_f` terms (vs `16` unoptimized). -/
public theorem infoSupDontCareMasks_constFCount :
    optBinaryConstFCount 4 infoSupDontCareMasks = 7 := by
  decide

/-- `optBinaryComb 4 infoSupDontCareMasks` represents `infoSupDontCare` via `StepBeta1`. -/
public theorem infoSupDontCareComb_beta1 (a b : Belnap) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optBinaryComb 4 infoSupDontCareMasks) (valComb 4 (belnapEquivFin4 a)))
        (valComb 4 (belnapEquivFin4 b)))
      (valComb 4 (belnapEquivFin4 (infoSupDontCare a b))) := by
  have hmasks : ∀ i : Fin 4, ∃ k : Fin 4, (infoSupDontCareMasks i k).isSome := by
    intro i; fin_cases i <;> exact ⟨⟨3, by decide⟩, rfl⟩
  have hval : firstSomeFrom 4 (infoSupDontCareMasks (belnapEquivFin4 a)) (belnapEquivFin4 b) =
      belnapEquivFin4 (infoSupDontCare a b) := by
    cases a <;> cases b <;> decide
  simpa [hval] using optBinaryComb_beta1 4 infoSupDontCareMasks hmasks
    (belnapEquivFin4 a) (belnapEquivFin4 b)

/-- Replacing `⊗` by `⊗'_rep` (block 1) and `infoInfDontCare` (blocks 2–7) and every `⊕` by
`infoSupDontCare` preserves `belnapMajority` identically on all `256` inputs (`main.tex:1129-1134`).
-/
public theorem belnapMajority_eq_dontCare (x₁ x₂ x₃ x₄ : Belnap) :
    belnapMajority x₁ x₂ x₃ x₄ =
      infoSupDontCare (otimesPrimeRepaired (subF1 x₁ x₂) (subG1 x₃ x₄))
        (infoSupDontCare (infoInfDontCare (subF2 x₁ x₂) (subG2 x₃ x₄))
          (infoSupDontCare (infoInfDontCare (subF3 x₁ x₂) (subG3 x₃ x₄))
            (infoSupDontCare (infoInfDontCare (subF4 x₁ x₂) (subG4 x₃ x₄))
              (infoSupDontCare (infoInfDontCare (subF5 x₁ x₂) (subG5 x₃ x₄))
                (infoSupDontCare (infoInfDontCare (subF6 x₁ x₂) (subG6 x₃ x₄))
                  (infoInfDontCare (subF7 x₁ x₂) (subG7 x₃ x₄))))))) := by
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> rfl

/-- Fully don't-care-optimized linear lambda combinator for `belnapMajority` using
`optBinaryComb` for `⊗'_rep` (`4` `const_f`s), `infoInfDontCare` (`7` `const_f`s), and
`infoSupDontCare` (`7` `const_f`s). -/
@[expose] public def belnapMajorityOptComb : Term :=
  foldPointwise4Comb (optBinaryComb 4 infoSupDontCareMasks)
    (constNComb 4 4 (belnapEquivFin4 .bot))
    [ splitPair4Comb (optBinaryComb 4 otimesPrimeRepairedMasks)
        (binaryComb 4 (encodeBelnapBin subF1)) (binaryComb 4 (encodeBelnapBin subG1)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF2)) (binaryComb 4 (encodeBelnapBin subG2)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF3)) (binaryComb 4 (encodeBelnapBin subG3)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF4)) (binaryComb 4 (encodeBelnapBin subG4)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF5)) (binaryComb 4 (encodeBelnapBin subG5)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF6)) (binaryComb 4 (encodeBelnapBin subG6)),
      splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin subF7)) (binaryComb 4 (encodeBelnapBin subG7)) ]

/-- `belnapMajorityOptComb` has polymorphic linear type `U_{4,4}`. -/
public theorem hasType_belnapMajorityOptComb :
    HasType [] belnapMajorityOptComb (Ty.arrowType 4 4) := by
  refine hasType_foldPointwise4Comb
    (hasType_optBinaryComb 4 _) (hasType_constNComb 4 4 _) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hasType_splitPair4Comb
      (hasType_optBinaryComb 4 _) (hasType_binaryComb 4 _) (hasType_binaryComb 4 _)

/-- `belnapMajorityOptComb` represents `belnapMajority` via `StepBeta` on all `256` inputs. -/
public theorem belnapMajorityOptComb_beta (x₁ x₂ x₃ x₄ : Belnap) :
    Relation.ReflTransGen StepBeta
      (Term.appList belnapMajorityOptComb (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
      (valComb 4 (belnapEquivFin4 (belnapMajority x₁ x₂ x₃ x₄))) := by
  rw [belnapMajority_eq_dontCare]
  have hop_lc := lc_optBinaryComb 4 infoSupDontCareMasks
  have h1_lc := lc_optBinaryComb 4 otimesPrimeRepairedMasks
  have h2_lc := lc_optBinaryComb 4 infoInfDontCareMasks
  have hop := fun a b ↦ ReflTransGen.beta_of_beta1 (infoSupDontCareComb_beta1 a b)
  have h1op := fun a b ↦ ReflTransGen.beta_of_beta1 (otimesPrimeRepairedComb_beta1 a b)
  have h2op := fun a b ↦ ReflTransGen.beta_of_beta1 (infoInfDontCareComb_beta1 a b)
  have hsp1 : (splitPair4Comb (optBinaryComb 4 otimesPrimeRepairedMasks)
      (binaryComb 4 (encodeBelnapBin subF1)) (binaryComb 4 (encodeBelnapBin subG1))).LC :=
    lc_splitPair4Comb h1_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
  have hsp2 : ∀ f g : Belnap → Belnap → Belnap,
      (splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
        (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g))).LC :=
    fun f g ↦ lc_splitPair4Comb h2_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
  have heval1 := splitPair4Comb_eval_beta h1_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
    h1op (binaryComb_belnap_beta subF1) (binaryComb_belnap_beta subG1) x₁ x₂ x₃ x₄
  have heval2 : ∀ f g : Belnap → Belnap → Belnap,
      Relation.ReflTransGen StepBeta
        (Term.appList (splitPair4Comb (optBinaryComb 4 infoInfDontCareMasks)
          (binaryComb 4 (encodeBelnapBin f)) (binaryComb 4 (encodeBelnapBin g)))
          (valArgs (belnapTuple4 x₁ x₂ x₃ x₄)))
        (valComb 4 (belnapEquivFin4 (infoInfDontCare (f x₁ x₂) (g x₃ x₄)))) :=
    fun f g ↦ splitPair4Comb_eval_beta h2_lc (lc_binaryComb 4 _) (lc_binaryComb 4 _)
      h2op (binaryComb_belnap_beta f) (binaryComb_belnap_beta g) x₁ x₂ x₃ x₄
  have hpw_lc := lc_pointwiseBinComb 4 hop_lc 4
  have hlc67 := lc_app (lc_app hpw_lc (hsp2 subF6 subG6)) (hsp2 subF7 subG7)
  have hlc57 := lc_app (lc_app hpw_lc (hsp2 subF5 subG5)) hlc67
  have hlc47 := lc_app (lc_app hpw_lc (hsp2 subF4 subG4)) hlc57
  have hlc37 := lc_app (lc_app hpw_lc (hsp2 subF3 subG3)) hlc47
  have hlc27 := lc_app (lc_app hpw_lc (hsp2 subF2 subG2)) hlc37
  have h67 := pointwiseBin4_eval_beta hop_lc (hsp2 subF6 subG6) (hsp2 subF7 subG7) hop
    (heval2 subF6 subG6) (heval2 subF7 subG7)
  have h57 := pointwiseBin4_eval_beta hop_lc (hsp2 subF5 subG5) hlc67 hop (heval2 subF5 subG5) h67
  have h47 := pointwiseBin4_eval_beta hop_lc (hsp2 subF4 subG4) hlc57 hop (heval2 subF4 subG4) h57
  have h37 := pointwiseBin4_eval_beta hop_lc (hsp2 subF3 subG3) hlc47 hop (heval2 subF3 subG3) h47
  have h27 := pointwiseBin4_eval_beta hop_lc (hsp2 subF2 subG2) hlc37 hop (heval2 subF2 subG2) h37
  exact pointwiseBin4_eval_beta hop_lc hsp1 hlc27 hop heval1 h27

end Papers.arxiv_2603_25337
