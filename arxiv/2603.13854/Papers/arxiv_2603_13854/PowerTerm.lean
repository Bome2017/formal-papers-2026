module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Sansone, Armando Solar-Lezama,
   "Power Term Polynomial Algebra for Boolean Logic", arXiv:2603.13854,
   https://arxiv.org/abs/2603.13854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13854.BoolPoly
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
# Power Terms, Power Term Polynomials, Clause Encoding, and Shortening/Expansion

Formalization of power terms, atomic expressions, power term polynomials, their set-family and
Boolean-polynomial semantics, compact canonical encoding of disjunctive clauses (size at most 3),
and Proposition (Property 3: Shortening / Expanding Power Term Polynomials, `Appendix A`,
`app_shorten`, `main.tex:305-416`) from Emanuele Sansone and Armando Solar-Lezama,
*Power Term Polynomial Algebra for Boolean Logic* (`arXiv:2603.13854`).

## Main definitions

* `Papers.arxiv_2603_13854.PowerTerm`: well-formed power term `S.P_U` (`S ∩ U = ∅`, `|U| ≠ 1`,
  and `U = ∅ → S ≠ ∅`).
* `Papers.arxiv_2603_13854.AtomicExpr`: atomic expressions of the abstraction language
  (`zero` for `S_∅.P_∅`, `one` for `S_I.P_∅`, and `term t` for `S.P_U ∈ T`).
* `Papers.arxiv_2603_13854.PowerTermPoly`: finite exclusive disjunction (`⊎`) of atomic
  expressions, equipped with its characteristic-2 `AddCommGroup` structure, set-family semantics
  `family`, Boolean-polynomial semantics `eval`, and atomic count `size`.
* `Papers.arxiv_2603_13854.PowerTermPoly.ofClause`: canonical power term polynomial encoding of
  any propositional disjunctive clause.

## Main results

* `Papers.arxiv_2603_13854.PowerTermPoly.ofFamily_family`: equivalence between the set-family
  semantics (`Appendix A`) and Boolean-polynomial semantics (`Appendix B`).
* `Papers.arxiv_2603_13854.PowerTermPoly.size_ofClause_le_three`,
  `Papers.arxiv_2603_13854.PowerTermPoly.eval_ofClause`: every disjunctive clause admits a
  semantically faithful power term polynomial of size at most 3.
* `Papers.arxiv_2603_13854.shortenExpand_case1`,
  `Papers.arxiv_2603_13854.shortenExpand_case2`,
  `Papers.arxiv_2603_13854.shortenExpand_case3`,
  `Papers.arxiv_2603_13854.proposition_shorten_expand`: Proposition (Property 3: Shortening /
  Expanding Power Term Polynomials, `main.tex:305-315`).
-/

public section

namespace Papers.arxiv_2603_13854

open Finset Cslib.BitString Cslib.Logic.PL

/-- A well-formed power term `S.P_U ∈ T`:
- `base` (`S`) and `power` (`U`) are disjoint finite variable sets (`S ∩ U = ∅`),
- `power` never has cardinality 1 (`|U| ≠ 1`), and
- degree-0 terms (`U = ∅`) have non-empty base (`S ≠ ∅`; constants `0` and `1` are represented
  separately in `AtomicExpr`). -/
@[ext]
structure PowerTerm (ι : Type*) where
  /-- The base set of variables `S`. -/
  base : Finset ι
  /-- The power-part set of variables `U`. -/
  power : Finset ι
  /-- Disjointness of base and power part: `S ∩ U = ∅`. -/
  disjoint : Disjoint base power
  /-- Well-formedness: `|U| ≠ 1`. -/
  card_power_ne_one : power.card ≠ 1
  /-- Non-constant degree-0 terms have non-empty base. -/
  nonempty_of_power_empty : power = ∅ → base.Nonempty

namespace PowerTerm

variable {ι : Type*}

instance instDecidableEq [DecidableEq ι] : DecidableEq (PowerTerm ι) := fun a b =>
  decidable_of_iff (a.base = b.base ∧ a.power = b.power)
    ⟨fun ⟨h1, h2⟩ => PowerTerm.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Construct a degree-0 power term `S.P_∅` from a non-empty base `S`. -/
def ofBase (S : Finset ι) (hS : S.Nonempty) : PowerTerm ι where
  base := S
  power := ∅
  disjoint := Finset.disjoint_empty_right S
  card_power_ne_one := by simp
  nonempty_of_power_empty _ := hS

/-- Base of `ofBase S hS` is `S`. -/
@[simp] theorem ofBase_base (S : Finset ι) (hS : S.Nonempty) :
    (ofBase S hS).base = S := by
  unfold ofBase; rfl

/-- Power part of `ofBase S hS` is `∅`. -/
@[simp] theorem ofBase_power (S : Finset ι) (hS : S.Nonempty) :
    (ofBase S hS).power = ∅ := by
  unfold ofBase; rfl

/-- Construct a proper power term `S.P_U` from disjoint `S, U` with `|U| > 1`. -/
def ofPower (S U : Finset ι) (hSU : Disjoint S U) (hU : 1 < U.card) : PowerTerm ι where
  base := S
  power := U
  disjoint := hSU
  card_power_ne_one := Nat.ne_of_gt hU
  nonempty_of_power_empty h := by
    subst h
    simp at hU

/-- Base of `ofPower S U hSU hU` is `S`. -/
@[simp] theorem ofPower_base (S U : Finset ι) (hSU : Disjoint S U) (hU : 1 < U.card) :
    (ofPower S U hSU hU).base = S := by
  unfold ofPower; rfl

/-- Power part of `ofPower S U hSU hU` is `U`. -/
@[simp] theorem ofPower_power (S U : Finset ι) (hSU : Disjoint S U) (hU : 1 < U.card) :
    (ofPower S U hSU hU).power = U := by
  unfold ofPower; rfl

/-- Set-family semantics of a well-formed power term (`Appendix A`, lines 320–337):
`S.P_∅ = {S}`, and for `U ≠ ∅`, `S.P_U = {S ∪ W | ∅ ≠ W ⊆ U}`. -/
def family [DecidableEq ι] (t : PowerTerm ι) : Finset (Finset ι) :=
  if t.power.Nonempty then (t.power.powerset.erase ∅).image (t.base ∪ ·)
  else {t.base}

/-- Boolean-polynomial semantics of a well-formed power term (`Appendix B`, lines 475–503):
`⟦S.P_∅⟧ = m_S`, and for `U ≠ ∅`, `⟦S.P_U⟧ = m_S * F_U`. -/
noncomputable def eval (t : PowerTerm ι) : BoolPoly ι :=
  if t.power.Nonempty then BoolPoly.monomial t.base * BoolPoly.powerSum t.power
  else BoolPoly.monomial t.base

/-- Evaluation of a degree-0 power term `S.P_∅`. -/
@[simp] theorem eval_ofBase (S : Finset ι) (hS : S.Nonempty) :
    (ofBase S hS).eval = BoolPoly.monomial S := by
  unfold eval
  simp

/-- Evaluation of a proper power term `S.P_U` (`|U| > 1`). -/
@[simp] theorem eval_ofPower (S U : Finset ι) (hSU : Disjoint S U) (hU : 1 < U.card) :
    (ofPower S U hSU hU).eval = BoolPoly.monomial S * BoolPoly.powerSum U := by
  have hne : U.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hU)
  unfold eval
  simp [hne]

/-- Evaluation of a power term whose power part is empty. -/
theorem eval_of_power_eq_empty {t : PowerTerm ι} (h : t.power = ∅) :
    t.eval = BoolPoly.monomial t.base := by
  unfold eval
  simp [h]

/-- Evaluation of a power term whose power part is non-empty. -/
theorem eval_of_power_nonempty {t : PowerTerm ι} (h : t.power.Nonempty) :
    t.eval = BoolPoly.monomial t.base * BoolPoly.powerSum t.power := by
  unfold eval
  simp [h]

/-- Set-family semantics of a degree-0 power term `S.P_∅`. -/
@[simp] theorem family_ofBase [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) :
    (ofBase S hS).family = {S} := by
  unfold family
  simp

/-- Set-family semantics of a proper power term `S.P_U` (`|U| > 1`). -/
@[simp] theorem family_ofPower [DecidableEq ι] (S U : Finset ι) (hSU : Disjoint S U)
    (hU : 1 < U.card) :
    (ofPower S U hSU hU).family = (U.powerset.erase ∅).image (S ∪ ·) := by
  have hne : U.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hU)
  unfold family
  simp [hne]

/-- The set-family semantics and Boolean-polynomial semantics of a power term coincide. -/
theorem ofFamily_family [DecidableEq ι] (t : PowerTerm ι) :
    BoolPoly.ofFamily t.family = t.eval := by
  unfold family eval
  split_ifs with h
  · rw [BoolPoly.ofFamily_eq_sum, BoolPoly.powerSum_eq_sum_erase, Finset.sum_image]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun W _ => (BoolPoly.monomial_mul t.base W).symm
    · intro A hA B hB hAB
      have hAsub : A ⊆ t.power := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)
      have hBsub : B ⊆ t.power := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
      have hdisA : Disjoint t.base A := Disjoint.mono_right hAsub t.disjoint
      have hdisB : Disjoint t.base B := Disjoint.mono_right hBsub t.disjoint
      have h1 := congrArg (fun X => X \ t.base) hAB
      simpa only [Finset.union_sdiff_cancel_left hdisA,
        Finset.union_sdiff_cancel_left hdisB] using h1
  · exact BoolPoly.ofFamily_singleton t.base

end PowerTerm

/-- An atomic expression of the power term polynomial abstraction language (`Appendix B`,
lines 462–465): either the zero constant `S_∅.P_∅`, the identity constant `S_I.P_∅`, or a
well-formed power term `S.P_U ∈ T`. -/
inductive AtomicExpr (ι : Type*)
  /-- The additive zero constant `S_∅.P_∅`, with semantics `0`. -/
  | zero
  /-- The multiplicative identity constant `S_I.P_∅`, with semantics `1`. -/
  | one
  /-- A well-formed power term `S.P_U ∈ T`. -/
  | term (t : PowerTerm ι)

namespace AtomicExpr

variable {ι : Type*}

instance instDecidableEq [DecidableEq ι] : DecidableEq (AtomicExpr ι) := fun a b =>
  match a, b with
  | .zero, .zero => isTrue rfl
  | .zero, .one => isFalse fun h => by cases h
  | .zero, .term _ => isFalse fun h => by cases h
  | .one, .zero => isFalse fun h => by cases h
  | .one, .one => isTrue rfl
  | .one, .term _ => isFalse fun h => by cases h
  | .term _, .zero => isFalse fun h => by cases h
  | .term _, .one => isFalse fun h => by cases h
  | .term t₁, .term t₂ =>
    if h : t₁ = t₂ then isTrue (congrArg term h)
    else isFalse fun heq => h (by cases heq; rfl)

/-- Set-family semantics of an atomic expression (`0 ↦ ∅`, `1 ↦ {∅}`, `t ↦ t.family`). -/
def family [DecidableEq ι] : AtomicExpr ι → Finset (Finset ι)
  | .zero => ∅
  | .one => {∅}
  | .term t => t.family

/-- Boolean-polynomial semantics of an atomic expression (`Appendix B`, lines 475–484). -/
noncomputable def eval : AtomicExpr ι → BoolPoly ι
  | .zero => 0
  | .one => 1
  | .term t => t.eval

/-- Evaluation of `.zero` is `0`. -/
@[simp] theorem eval_zero : (zero : AtomicExpr ι).eval = 0 := by unfold eval; rfl

/-- Evaluation of `.one` is `1`. -/
@[simp] theorem eval_one : (one : AtomicExpr ι).eval = 1 := by unfold eval; rfl

/-- Evaluation of `.term t` is `t.eval`. -/
@[simp] theorem eval_term (t : PowerTerm ι) : (term t).eval = t.eval := by unfold eval; rfl

/-- Set-family semantics of `.zero` is `∅`. -/
@[simp] theorem family_zero [DecidableEq ι] : (zero : AtomicExpr ι).family = ∅ := by
  unfold family; rfl

/-- Set-family semantics of `.one` is `{∅}`. -/
@[simp] theorem family_one [DecidableEq ι] : (one : AtomicExpr ι).family = {∅} := by
  unfold family; rfl

/-- Set-family semantics of `.term t` is `t.family`. -/
@[simp] theorem family_term [DecidableEq ι] (t : PowerTerm ι) :
    (term t).family = t.family := by
  unfold family; rfl

/-- The set-family semantics and Boolean-polynomial semantics of an atomic expression coincide. -/
theorem ofFamily_family [DecidableEq ι] (e : AtomicExpr ι) :
    BoolPoly.ofFamily e.family = e.eval := by
  cases e with
  | zero => exact BoolPoly.ofFamily_empty
  | one =>
    rw [family_one, BoolPoly.ofFamily_singleton, BoolPoly.monomial_empty, eval_one]
  | term t => exact t.ofFamily_family

end AtomicExpr

/-- A power term polynomial: a finite set of atomic expressions combined by exclusive
disjunction (`⊎`), so duplicate atomic expressions cancel modulo 2. -/
@[ext]
structure PowerTermPoly (ι : Type*) where
  /-- The finite set of atomic expressions appearing in the polynomial. -/
  terms : Finset (AtomicExpr ι)

namespace PowerTermPoly

variable {ι : Type*}

instance instDecidableEq [DecidableEq ι] : DecidableEq (PowerTermPoly ι) := fun p q =>
  decidable_of_iff (p.terms = q.terms)
    ⟨fun h => PowerTermPoly.ext h, fun h => congrArg terms h⟩

instance instAddCommGroup [DecidableEq ι] : AddCommGroup (PowerTermPoly ι) where
  add p q := ⟨symmDiff p.terms q.terms⟩
  add_assoc a b c := PowerTermPoly.ext (symmDiff_assoc a.terms b.terms c.terms)
  zero := ⟨∅⟩
  zero_add a := PowerTermPoly.ext (by
    change symmDiff (⊥ : Finset (AtomicExpr ι)) a.terms = a.terms
    exact bot_symmDiff a.terms)
  add_zero a := PowerTermPoly.ext (by
    change symmDiff a.terms (⊥ : Finset (AtomicExpr ι)) = a.terms
    exact symmDiff_bot a.terms)
  nsmul n p := if n % 2 = 0 then ⟨∅⟩ else p
  nsmul_zero _ := rfl
  nsmul_succ n p := by
    change (if (n + 1) % 2 = 0 then (⟨∅⟩ : PowerTermPoly ι) else p) =
      ⟨symmDiff (if n % 2 = 0 then (⟨∅⟩ : PowerTermPoly ι) else p).terms p.terms⟩
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ite_true, ite_false]
      exact PowerTermPoly.ext (by
        change p.terms = symmDiff (⊥ : Finset (AtomicExpr ι)) p.terms
        exact (bot_symmDiff p.terms).symm)
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ite_true, ite_false]
      exact PowerTermPoly.ext (by
        change (⊥ : Finset (AtomicExpr ι)) = symmDiff p.terms p.terms
        exact (symmDiff_self p.terms).symm)
  zsmul n p := if n.natAbs % 2 = 0 then ⟨∅⟩ else p
  zsmul_zero' _ := rfl
  zsmul_succ' n p := by
    change (if (n + 1) % 2 = 0 then (⟨∅⟩ : PowerTermPoly ι) else p) =
      ⟨symmDiff (if n % 2 = 0 then (⟨∅⟩ : PowerTermPoly ι) else p).terms p.terms⟩
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ite_true, ite_false]
      exact PowerTermPoly.ext (by
        change p.terms = symmDiff (⊥ : Finset (AtomicExpr ι)) p.terms
        exact (bot_symmDiff p.terms).symm)
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ite_true, ite_false]
      exact PowerTermPoly.ext (by
        change (⊥ : Finset (AtomicExpr ι)) = symmDiff p.terms p.terms
        exact (symmDiff_self p.terms).symm)
  zsmul_neg' n p := by
    change (if (n + 1) % 2 = 0 then (⟨∅⟩ : PowerTermPoly ι) else p) =
      if (n + 1) % 2 = 0 then ⟨∅⟩ else p
    rfl
  neg p := p
  sub p q := ⟨symmDiff p.terms q.terms⟩
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := PowerTermPoly.ext (by
    change symmDiff a.terms a.terms = (⊥ : Finset (AtomicExpr ι))
    exact symmDiff_self a.terms)
  add_comm a b := PowerTermPoly.ext (symmDiff_comm a.terms b.terms)

/-- Number of atomic terms in a power term polynomial (`Size` column of Table `ex:multip2`). -/
def size (p : PowerTermPoly ι) : ℕ :=
  p.terms.card

/-- `size p` is the cardinality of `p.terms`. -/
theorem size_eq_card (p : PowerTermPoly ι) : p.size = p.terms.card := by
  unfold size; rfl

/-- Embed a single atomic expression as a size-1 power term polynomial. -/
def ofAtomic (e : AtomicExpr ι) : PowerTermPoly ι :=
  ⟨{e}⟩

/-- Embed a well-formed power term `S.P_U` as a size-1 power term polynomial. -/
def ofPowerTerm (t : PowerTerm ι) : PowerTermPoly ι :=
  ofAtomic (.term t)

/-- Addition cancels identical power term polynomials: `p + p = 0`. -/
@[simp] theorem add_self [DecidableEq ι] (p : PowerTermPoly ι) : p + p = 0 :=
  PowerTermPoly.ext (by
    change symmDiff p.terms p.terms = (⊥ : Finset (AtomicExpr ι))
    exact symmDiff_self p.terms)

/-- Negation is the identity on `PowerTermPoly ι`. -/
@[simp] theorem neg_eq [DecidableEq ι] (p : PowerTermPoly ι) : -p = p := by
  change p = p; rfl

/-- The terms of `0` are `∅`. -/
@[simp] theorem terms_zero [DecidableEq ι] : (0 : PowerTermPoly ι).terms = ∅ := by
  change (∅ : Finset (AtomicExpr ι)) = ∅; rfl

/-- The terms of `p + q` are `symmDiff p.terms q.terms`. -/
@[simp] theorem terms_add [DecidableEq ι] (p q : PowerTermPoly ι) :
    (p + q).terms = symmDiff p.terms q.terms := by
  change symmDiff p.terms q.terms = symmDiff p.terms q.terms; rfl

/-- The terms of `ofAtomic e` are `{e}`. -/
@[simp] theorem terms_ofAtomic (e : AtomicExpr ι) : (ofAtomic e).terms = {e} := by
  unfold ofAtomic; rfl

/-- The terms of `ofPowerTerm t` are `{.term t}`. -/
@[simp] theorem terms_ofPowerTerm (t : PowerTerm ι) : (ofPowerTerm t).terms = {.term t} := by
  unfold ofPowerTerm ofAtomic; rfl

/-- `ofAtomic e` has size 1. -/
@[simp] theorem size_ofAtomic (e : AtomicExpr ι) : (ofAtomic e).size = 1 := by
  unfold size ofAtomic
  exact Finset.card_singleton e

/-- `ofPowerTerm t` has size 1. -/
@[simp] theorem size_ofPowerTerm (t : PowerTerm ι) : (ofPowerTerm t).size = 1 :=
  size_ofAtomic (.term t)

/-- `0` has size 0. -/
@[simp] theorem size_zero [DecidableEq ι] : (0 : PowerTermPoly ι).size = 0 := by
  unfold size
  exact Finset.card_empty

/-- Subadditivity of `size` under exclusive disjunction: `(p + q).size ≤ p.size + q.size`. -/
theorem size_add_le [DecidableEq ι] (p q : PowerTermPoly ι) :
    (p + q).size ≤ p.size + q.size := by
  change (symmDiff p.terms q.terms).card ≤ p.terms.card + q.terms.card
  rw [Finset.symmDiff_def]
  calc (p.terms \ q.terms ∪ q.terms \ p.terms).card
      ≤ (p.terms \ q.terms).card + (q.terms \ p.terms).card := Finset.card_union_le _ _
    _ ≤ p.terms.card + q.terms.card :=
        Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset)

/-- Subadditivity of `size` over finite sums. -/
theorem size_sum_le {α : Type*} [DecidableEq ι] (s : Finset α) (f : α → PowerTermPoly ι) :
    (∑ a ∈ s, f a).size ≤ ∑ a ∈ s, (f a).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (size_add_le (f a) (∑ b ∈ s, f b)).trans (Nat.add_le_add_left ih _)

private theorem finset_symmDiff_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : symmDiff A B = A ∪ B := by
  rw [Finset.symmDiff_def, Finset.sdiff_eq_self_of_disjoint h,
    Finset.sdiff_eq_self_of_disjoint h.symm]

/-- Size of a sum of two distinct atomic expressions is 2. -/
theorem size_ofAtomic_add_ofAtomic [DecidableEq ι] {e₁ e₂ : AtomicExpr ι} (h : e₁ ≠ e₂) :
    (ofAtomic e₁ + ofAtomic e₂).size = 2 := by
  have hdis : Disjoint ({e₁} : Finset (AtomicExpr ι)) {e₂} := Finset.disjoint_singleton.mpr h
  unfold size
  rw [terms_add, terms_ofAtomic, terms_ofAtomic, finset_symmDiff_of_disjoint hdis,
    Finset.card_union_of_disjoint hdis, Finset.card_singleton, Finset.card_singleton]

/-- Size of a sum of three pairwise distinct atomic expressions is 3. -/
theorem size_ofAtomic_add_three [DecidableEq ι] {e₁ e₂ e₃ : AtomicExpr ι}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (ofAtomic e₁ + ofAtomic e₂ + ofAtomic e₃).size = 3 := by
  have hdis12 : Disjoint ({e₁} : Finset (AtomicExpr ι)) {e₂} := Finset.disjoint_singleton.mpr h12
  have h12eq : (ofAtomic e₁ + ofAtomic e₂).terms = {e₁, e₂} := by
    rw [terms_add, terms_ofAtomic, terms_ofAtomic, finset_symmDiff_of_disjoint hdis12]
    ext x
    simp
  have hdis123 : Disjoint ({e₁, e₂} : Finset (AtomicExpr ι)) {e₃} := by
    rw [Finset.disjoint_singleton_right]
    simp [h13.symm, h23.symm]
  unfold size
  rw [terms_add, h12eq, terms_ofAtomic, finset_symmDiff_of_disjoint hdis123,
    Finset.card_union_of_disjoint hdis123, Finset.card_pair h12, Finset.card_singleton]

/-- Size of a sum of three pairwise distinct power terms is 3. -/
theorem size_ofPowerTerm_add_three [DecidableEq ι] {t₁ t₂ t₃ : PowerTerm ι}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    (ofPowerTerm t₁ + ofPowerTerm t₂ + ofPowerTerm t₃).size = 3 :=
  size_ofAtomic_add_three
    (fun h => h12 (AtomicExpr.term.inj h))
    (fun h => h13 (AtomicExpr.term.inj h))
    (fun h => h23 (AtomicExpr.term.inj h))

/-- Set-family semantics of a power term polynomial (`Appendix A`): exclusive disjunction
(`symmDiff`) of the monomial families of its atomic terms. -/
def family [DecidableEq ι] (p : PowerTermPoly ι) : Finset (Finset ι) :=
  p.terms.fold symmDiff ∅ AtomicExpr.family

/-- Boolean-polynomial semantics of a power term polynomial (`Appendix B`). -/
noncomputable def eval (p : PowerTermPoly ι) : BoolPoly ι :=
  ∑ e ∈ p.terms, e.eval

/-- Sum formula for `PowerTermPoly.eval`. -/
theorem eval_eq_sum (p : PowerTermPoly ι) : p.eval = ∑ e ∈ p.terms, e.eval := by
  unfold eval; rfl

/-- Semantic equivalence of power term polynomials: equality of their Boolean polynomials. -/
def SemEquiv (p q : PowerTermPoly ι) : Prop :=
  p.eval = q.eval

/-- Characterization of `SemEquiv`: two power term polynomials are semantically equivalent iff they
have equal Boolean polynomials. -/
theorem semEquiv_iff {p q : PowerTermPoly ι} : p.SemEquiv q ↔ p.eval = q.eval :=
  Iff.rfl

/-- Evaluation of `0` is `0`. -/
@[simp] theorem eval_zero [DecidableEq ι] : (0 : PowerTermPoly ι).eval = 0 := by
  unfold eval
  exact Finset.sum_empty

/-- Evaluation of `ofAtomic e` is `e.eval`. -/
@[simp] theorem eval_ofAtomic (e : AtomicExpr ι) : (ofAtomic e).eval = e.eval := by
  unfold eval
  rw [terms_ofAtomic]
  exact Finset.sum_singleton AtomicExpr.eval e

/-- Evaluation of `ofPowerTerm t` is `t.eval`. -/
@[simp] theorem eval_ofPowerTerm (t : PowerTerm ι) : (ofPowerTerm t).eval = t.eval :=
  eval_ofAtomic (.term t)

/-- Evaluation respects exclusive disjunction: `(p + q).eval = p.eval + q.eval`. -/
@[simp] theorem eval_add [DecidableEq ι] (p q : PowerTermPoly ι) :
    (p + q).eval = p.eval + q.eval := by
  unfold eval
  rw [terms_add]
  exact BoolPoly.sum_symmDiff BoolPoly.add_self p.terms q.terms AtomicExpr.eval

/-- Evaluation of a power term polynomial as an additive group homomorphism into `BoolPoly ι`. -/
noncomputable def evalHom [DecidableEq ι] : PowerTermPoly ι →+ BoolPoly ι where
  toFun := eval
  map_zero' := eval_zero
  map_add' := eval_add

/-- Applying `evalHom` gives `eval`. -/
@[simp] theorem evalHom_apply [DecidableEq ι] (p : PowerTermPoly ι) :
    evalHom p = p.eval := by
  unfold evalHom; rfl

/-- Evaluation commutes with finite sums of power term polynomials. -/
theorem eval_sum {α : Type*} [DecidableEq ι] (s : Finset α) (f : α → PowerTermPoly ι) :
    (∑ a ∈ s, f a).eval = ∑ a ∈ s, (f a).eval := by
  simpa only [evalHom_apply] using map_sum evalHom f s

/-- Bridge lemma: `ofFamily` of a symmetric-difference fold equals the sum of `ofFamily`. -/
private theorem ofFamily_fold_symmDiff {α : Type*} [DecidableEq ι]
    (s : Finset α) (g : α → Finset (Finset ι)) :
    BoolPoly.ofFamily (s.fold symmDiff ∅ g) = ∑ a ∈ s, BoolPoly.ofFamily (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, BoolPoly.ofFamily_symmDiff, ih, Finset.sum_insert ha]

/-- The set-family semantics (`Appendix A`) and Boolean-polynomial semantics (`Appendix B`) of a
power term polynomial agree via `BoolPoly.ofFamily`. -/
theorem ofFamily_family [DecidableEq ι] (p : PowerTermPoly ι) :
    BoolPoly.ofFamily p.family = p.eval := by
  unfold family eval
  rw [ofFamily_fold_symmDiff]
  exact Finset.sum_congr rfl fun e _ => e.ofFamily_family

/-- Set-family equality and Boolean-polynomial equality coincide for power term polynomials. -/
theorem family_eq_iff_eval_eq [DecidableEq ι] {p q : PowerTermPoly ι} :
    p.family = q.family ↔ p.eval = q.eval := by
  rw [← ofFamily_family p, ← ofFamily_family q, BoolPoly.ofFamily_eq_iff]

/-- Set-family semantics of `p + q` is the symmetric difference of the families of `p` and `q`. -/
@[simp] theorem family_add [DecidableEq ι] (p q : PowerTermPoly ι) :
    (p + q).family = symmDiff p.family q.family := by
  apply BoolPoly.ofFamily_injective
  rw [ofFamily_family, BoolPoly.ofFamily_symmDiff, ofFamily_family, ofFamily_family, eval_add]

/-- Set-family semantics of `ofAtomic e` is `e.family`. -/
@[simp] theorem family_ofAtomic [DecidableEq ι] (e : AtomicExpr ι) :
    (ofAtomic e).family = e.family := by
  apply BoolPoly.ofFamily_injective
  rw [ofFamily_family, eval_ofAtomic, e.ofFamily_family]

/-- Set-family semantics of `ofPowerTerm t` is `t.family`. -/
@[simp] theorem family_ofPowerTerm [DecidableEq ι] (t : PowerTerm ι) :
    (ofPowerTerm t).family = t.family :=
  family_ofAtomic (.term t)

/-- Every Boolean polynomial is represented by a power term polynomial (surjectivity of `eval`). -/
theorem eval_surjective : Function.Surjective (eval (ι := ι)) := by
  classical
  intro p
  obtain ⟨F, rfl⟩ := BoolPoly.exists_ofFamily p
  refine ⟨∑ S ∈ F, if hS : S.Nonempty then ofPowerTerm (.ofBase S hS) else ofAtomic .one, ?_⟩
  rw [eval_sum, BoolPoly.ofFamily_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-! ### Compact Canonical Representation of Disjunctive Clauses (`Section 3`) -/

/-- The positive variables occurring in a propositional clause `c`. -/
def clausePosVars [DecidableEq ι] (c : Clause ι) : Finset ι :=
  (c.filter fun l => l.2).map Prod.fst |>.toFinset

/-- The negative variables occurring in a propositional clause `c`. -/
def clauseNegVars [DecidableEq ι] (c : Clause ι) : Finset ι :=
  (c.filter fun l => !l.2).map Prod.fst |>.toFinset

/-- Membership in `clausePosVars`. -/
theorem mem_clausePosVars [DecidableEq ι] {c : Clause ι} {v : ι} :
    v ∈ clausePosVars c ↔ (v, true) ∈ c := by
  simp only [clausePosVars, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨w, b⟩, ⟨hw, hb⟩, rfl⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(v, true), ⟨h, rfl⟩, rfl⟩

/-- Membership in `clauseNegVars`. -/
theorem mem_clauseNegVars [DecidableEq ι] {c : Clause ι} {v : ι} :
    v ∈ clauseNegVars c ↔ (v, false) ∈ c := by
  simp only [clauseNegVars, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨w, b⟩, ⟨hw, hb⟩, rfl⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(v, false), ⟨h, rfl⟩, rfl⟩

/-- Canonical power term polynomial representation of any disjunctive clause `c : Clause ι`,
using at most 3 atomic terms and zero auxiliary variables (`Abstract`, `Section 3`,
`Conclusion`). -/
def ofClause [DecidableEq ι] (c : Clause ι) : PowerTermPoly ι :=
  let S := clauseNegVars c
  let U := clausePosVars c
  if hdis : Disjoint S U then
    if hU0 : U = ∅ then
      if hS : S.Nonempty then
        ofAtomic .one + ofPowerTerm (.ofBase S hS)
      else
        ofAtomic .zero
    else if hU1 : U.card = 1 then
      if hS : S.Nonempty then
        ofAtomic .one + ofPowerTerm (.ofBase S hS) +
          ofPowerTerm (.ofBase (S ∪ U) (hS.mono Finset.subset_union_left))
      else
        ofPowerTerm (.ofBase U (Finset.card_pos.mp (by omega)))
    else
      have hUgt : 1 < U.card := by
        have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
        omega
      if hS : S.Nonempty then
        ofAtomic .one + ofPowerTerm (.ofBase S hS) +
          ofPowerTerm (.ofPower S U hdis hUgt)
      else
        ofPowerTerm (.ofPower ∅ U (Finset.disjoint_empty_left U) hUgt)
  else
    ofAtomic .one

/-- Every disjunctive clause is represented by a power term polynomial of size at most 3. -/
theorem size_ofClause_le_three [DecidableEq ι] (c : Clause ι) :
    (ofClause c).size ≤ 3 := by
  unfold ofClause
  dsimp only
  split_ifs with hdis hU0 hS hU1 hS2 hS3
  · exact (size_add_le _ _).trans (by simp)
  · simp
  · exact (size_add_le _ _).trans
      ((Nat.add_le_add_right (size_add_le _ _) _).trans (by simp))
  · simp
  · exact (size_add_le _ _).trans
      ((Nat.add_le_add_right (size_add_le _ _) _).trans (by simp))
  · simp
  · simp

/-- `ofClause c` is semantically equivalent to the Boolean polynomial `clauseANF c`. -/
theorem eval_ofClause [DecidableEq ι] (c : Clause ι) :
    (ofClause c).eval = clauseANF c := by
  have hformula :
      clauseANF c =
        if Disjoint (clauseNegVars c) (clausePosVars c) then
          1 + BoolPoly.monomial (clauseNegVars c) +
            BoolPoly.monomial (clauseNegVars c) * BoolPoly.powerSum (clausePosVars c)
        else 1 := by
    apply BoolPoly.toFunc_injective
    funext x
    simp only [BoolPoly.toFunc_apply, eval_clauseANF]
    split_ifs with hdis
    · rw [map_add, map_add, map_one, map_mul, BoolPoly.eval_monomial, BoolPoly.eval_powerSum,
        Cslib.BitString.monomial_apply]
      by_cases hneg : ∀ s ∈ clauseNegVars c, x s = true
      · by_cases hpos : ∃ u ∈ clausePosVars c, x u = true
        · have hsat : c.eval x = true := by
            rw [Clause.eval_eq_true_iff]
            obtain ⟨u, hu, hxu⟩ := hpos
            exact ⟨(u, true), mem_clausePosVars.mp hu, hxu⟩
          have h1 : (if ∀ i ∈ clauseNegVars c, x i = true then (1 : ZMod 2) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hnot => absurd hneg hnot
          have h2 : (if ∃ u ∈ clausePosVars c, x u = true then (1 : ZMod 2) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hnot => absurd hpos hnot
          rw [hsat, bitVal_true, h1, h2, mul_one]
          decide
        · have hunsat : c.eval x = false := by
            rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
            rintro ⟨⟨v, b⟩, hv, hxv⟩
            cases b
            · have hvneg : v ∈ clauseNegVars c := mem_clauseNegVars.mpr hv
              have := hneg v hvneg
              simp_all
            · exact hpos ⟨v, mem_clausePosVars.mpr hv, hxv⟩
          have h1 : (if ∀ i ∈ clauseNegVars c, x i = true then (1 : ZMod 2) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hnot => absurd hneg hnot
          have h2 : (if ∃ u ∈ clausePosVars c, x u = true then (1 : ZMod 2) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h hpos
          rw [hunsat, bitVal_false, h1, h2, mul_zero, add_zero]
          decide
      · have hsat : c.eval x = true := by
          rw [Clause.eval_eq_true_iff]
          push Not at hneg
          obtain ⟨s, hs, hxs⟩ := hneg
          exact ⟨(s, false), mem_clauseNegVars.mp hs, Bool.eq_false_iff.mpr hxs⟩
        have h1 : (if ∀ i ∈ clauseNegVars c, x i = true then (1 : ZMod 2) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hneg
        rw [hsat, bitVal_true, h1, add_zero, zero_mul, add_zero]
    · rw [map_one]
      rw [Finset.not_disjoint_iff] at hdis
      obtain ⟨v, hvneg, hvpos⟩ := hdis
      have hsat : c.eval x = true := by
        rw [Clause.eval_eq_true_iff]
        cases hxv : x v
        · exact ⟨(v, false), mem_clauseNegVars.mp hvneg, hxv⟩
        · exact ⟨(v, true), mem_clausePosVars.mp hvpos, hxv⟩
      rw [hsat, bitVal_true]
  rw [hformula]
  unfold ofClause
  dsimp only
  split_ifs with hdis hU0 hS hU1 hS2 hS3
  · simp [hU0]
  · have hSe : clauseNegVars c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hSe, hU0]
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hU1
    simp only [eval_add, eval_ofAtomic, eval_ofPowerTerm, AtomicExpr.eval_one,
      PowerTerm.eval_ofBase, hu, BoolPoly.powerSum_singleton]
    rw [← BoolPoly.monomial_singleton u, BoolPoly.monomial_mul]
  · have hSe : clauseNegVars c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS2
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hU1
    simp [hSe, hu]
  · simp
  · have hSe : clauseNegVars c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS3
    simp [hSe]
  · simp

/-- A purely positive clause over `U` with `|U| > 1` has power term polynomial of size 1
(compared to `2 ^ #U - 1` monomials in ANF, `positiveClause_anf_card`). -/
theorem size_ofClause_positive [DecidableEq ι] (U : Finset ι) (hU : 1 < U.card) :
    (ofClause (U.toList.map fun u => (u, true))).size = 1 := by
  have hneg : clauseNegVars (U.toList.map fun u => (u, true)) = ∅ := by
    ext v
    simp [mem_clauseNegVars]
  have hpos : clausePosVars (U.toList.map fun u => (u, true)) = U := by
    ext v
    simp [mem_clausePosVars]
  have hU0 : U ≠ ∅ := (Finset.card_pos.mp (Nat.zero_lt_of_lt hU)).ne_empty
  have hU1 : U.card ≠ 1 := Nat.ne_of_gt hU
  simp [ofClause, hneg, hpos, hU0, hU1]

/-- A clause with no negative variables and more than one positive variable has size 1. -/
theorem size_ofClause_pos_only [DecidableEq ι] {c : Clause ι}
    (hS : clauseNegVars c = ∅) (hU : 1 < (clausePosVars c).card) :
    (ofClause c).size = 1 := by
  have hU0 : clausePosVars c ≠ ∅ := (Finset.card_pos.mp (Nat.zero_lt_of_lt hU)).ne_empty
  have hU1 : (clausePosVars c).card ≠ 1 := Nat.ne_of_gt hU
  simp [ofClause, hS, hU0, hU1]

/-- A non-empty purely negative clause has size 2. -/
theorem size_ofClause_neg_only [DecidableEq ι] {c : Clause ι}
    (hS : (clauseNegVars c).Nonempty) (hU : clausePosVars c = ∅) :
    (ofClause c).size = 2 := by
  unfold ofClause
  dsimp only
  simp only [hU, hS, Finset.disjoint_empty_right, dite_true]
  exact size_ofAtomic_add_ofAtomic (by intro h; cases h)

/-- A non-tautological mixed clause (having both positive and negative literals) has size 3. -/
theorem size_ofClause_mixed [DecidableEq ι] {c : Clause ι}
    (hdis : Disjoint (clauseNegVars c) (clausePosVars c))
    (hS : (clauseNegVars c).Nonempty) (hU : (clausePosVars c).Nonempty) :
    (ofClause c).size = 3 := by
  have hU0 : clausePosVars c ≠ ∅ := hU.ne_empty
  unfold ofClause
  dsimp only
  simp only [hdis, hU0, hS, dite_true, dite_false]
  by_cases hU1 : (clausePosVars c).card = 1
  · simp only [hU1, dite_true]
    refine size_ofAtomic_add_three (by intro h; cases h) (by intro h; cases h) ?_
    intro h
    have hb := congrArg PowerTerm.base (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofBase_base] at hb
    obtain ⟨u, hu⟩ := hU
    have huS : u ∈ clauseNegVars c := hb ▸ Finset.mem_union_right _ hu
    exact Finset.disjoint_left.mp hdis huS hu
  · simp only [hU1, dite_false]
    refine size_ofAtomic_add_three (by intro h; cases h) (by intro h; cases h) ?_
    intro h
    have hp := congrArg PowerTerm.power (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofBase_power, PowerTerm.ofPower_power] at hp
    exact hU0 hp.symm

end PowerTermPoly

/-! ### Proposition (Property 3): Shortening / Expanding Power Term Polynomials (`Appendix A`) -/

section ShorteningExpansion

variable {ι : Type*} [DecidableEq ι]

/-- **Proposition (Property 3, Case 1; `main.tex:305-310`)**:
For pairwise disjoint `S, T, V` with `|T| = 1` and `|V| = 1`, setting `U := T ∪ V`:
`S.P_U = (S ∪ T).P_∅ ⊎ (S ∪ T ∪ V).P_∅ ⊎ (S ∪ V).P_∅`
(both as families of sets and as Boolean polynomials), and the right-hand side has size 3. -/
theorem shortenExpand_case1 (S T V : Finset ι)
    (hTV : Disjoint T V) (hSU : Disjoint S (T ∪ V))
    (hT : T.card = 1) (hV : V.card = 1) :
    have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hT, hV]; omega
    have hST : (S ∪ T).Nonempty :=
      (Finset.card_pos.mp (by omega : 0 < T.card)).mono Finset.subset_union_right
    have hSTV : (S ∪ T ∪ V).Nonempty := hST.mono Finset.subset_union_left
    have hSV : (S ∪ V).Nonempty :=
      (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
    let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
    let rhs :=
      PowerTermPoly.ofPowerTerm (.ofBase (S ∪ T) hST) +
      PowerTermPoly.ofPowerTerm (.ofBase (S ∪ T ∪ V) hSTV) +
      PowerTermPoly.ofPowerTerm (.ofBase (S ∪ V) hSV)
    lhs.family = rhs.family ∧ lhs.eval = rhs.eval ∧ rhs.size = 3 := by
  have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hT, hV]; omega
  have hST : (S ∪ T).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < T.card)).mono Finset.subset_union_right
  have hSTV : (S ∪ T ∪ V).Nonempty := hST.mono Finset.subset_union_left
  have hSV : (S ∪ V).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
  dsimp only
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hT
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hV
  have htv : t ≠ v := by
    intro h
    subst h
    exact (Finset.disjoint_singleton.mp hTV) rfl
  have htS : t ∉ S := fun ht =>
    Finset.disjoint_left.mp hSU ht (Finset.mem_union_left _ (Finset.mem_singleton_self t))
  have hvS : v ∉ S := fun hv =>
    Finset.disjoint_left.mp hSU hv (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have heval :
      (PowerTermPoly.ofPowerTerm (.ofPower S ({t} ∪ {v}) hSU hU)).eval =
      (PowerTermPoly.ofPowerTerm (.ofBase (S ∪ {t}) hST) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ {t} ∪ {v}) hSTV) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ {v}) hSV)).eval := by
    simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
      PowerTerm.eval_ofBase]
    rw [BoolPoly.powerSum_union, BoolPoly.powerSum_singleton, BoolPoly.powerSum_singleton]
    have hm1 : BoolPoly.monomial S * (BoolPoly.var t * BoolPoly.var v) =
        BoolPoly.monomial (S ∪ {t} ∪ {v}) := by
      rw [← mul_assoc, ← BoolPoly.monomial_singleton t, ← BoolPoly.monomial_singleton v,
        BoolPoly.monomial_mul, BoolPoly.monomial_mul]
    have hm2 : BoolPoly.monomial S * BoolPoly.var t = BoolPoly.monomial (S ∪ {t}) := by
      rw [← BoolPoly.monomial_singleton t, BoolPoly.monomial_mul]
    have hm3 : BoolPoly.monomial S * BoolPoly.var v = BoolPoly.monomial (S ∪ {v}) := by
      rw [← BoolPoly.monomial_singleton v, BoolPoly.monomial_mul]
    rw [mul_add, mul_add, hm1, hm2, hm3]
    abel
  have hfam := PowerTermPoly.family_eq_iff_eval_eq.mpr heval
  have hne1 : S ∪ {t} ≠ S ∪ {t} ∪ {v} := by
    intro h
    have hvmem : v ∈ S ∪ {t} := h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self v)
    rcases Finset.mem_union.mp hvmem with h1 | h2
    · exact hvS h1
    · exact htv (Finset.mem_singleton.mp h2).symm
  have hne2 : S ∪ {t} ≠ S ∪ {v} := by
    intro h
    have htmem : t ∈ S ∪ {v} := h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self t)
    rcases Finset.mem_union.mp htmem with h1 | h2
    · exact htS h1
    · exact htv (Finset.mem_singleton.mp h2)
  have hne3 : S ∪ {t} ∪ {v} ≠ S ∪ {v} := by
    intro h
    have htmem : t ∈ S ∪ {v} :=
      h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self t))
    rcases Finset.mem_union.mp htmem with h1 | h2
    · exact htS h1
    · exact htv (Finset.mem_singleton.mp h2)
  refine ⟨hfam, heval, PowerTermPoly.size_ofAtomic_add_three ?_ ?_ ?_⟩
  · intro h
    have hb := congrArg PowerTerm.base (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofBase_base] at hb
    exact hne1 hb
  · intro h
    have hb := congrArg PowerTerm.base (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofBase_base] at hb
    exact hne2 hb
  · intro h
    have hb := congrArg PowerTerm.base (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofBase_base] at hb
    exact hne3 hb

/-- **Proposition (Property 3, Case 2; `main.tex:305-311`)**:
For pairwise disjoint `S, T, V` with `|T| > 1` and `|V| = 1`, setting `U := T ∪ V`:
`S.P_U = S.P_T ⊎ (S ∪ V).P_T ⊎ (S ∪ V).P_∅`
(both as families of sets and as Boolean polynomials), and the right-hand side has size 3. -/
theorem shortenExpand_case2 (S T V : Finset ι)
    (hTV : Disjoint T V) (hSU : Disjoint S (T ∪ V))
    (hT : 1 < T.card) (hV : V.card = 1) :
    have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hV]; omega
    have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
    have hSVT : Disjoint (S ∪ V) T := Finset.disjoint_union_left.mpr ⟨hST, hTV.symm⟩
    have hSV : (S ∪ V).Nonempty :=
      (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
    let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
    let rhs :=
      PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
      PowerTermPoly.ofPowerTerm (.ofPower (S ∪ V) T hSVT hT) +
      PowerTermPoly.ofPowerTerm (.ofBase (S ∪ V) hSV)
    lhs.family = rhs.family ∧ lhs.eval = rhs.eval ∧ rhs.size = 3 := by
  have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hV]; omega
  have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
  have hSVT : Disjoint (S ∪ V) T := Finset.disjoint_union_left.mpr ⟨hST, hTV.symm⟩
  have hSV : (S ∪ V).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
  dsimp only
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hV
  have hvS : v ∉ S := fun hv =>
    Finset.disjoint_left.mp hSU hv (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have heval :
      (PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ {v}) hSU hU)).eval =
      (PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
        PowerTermPoly.ofPowerTerm (.ofPower (S ∪ {v}) T hSVT hT) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ {v}) hSV)).eval := by
    simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_ofPowerTerm, PowerTerm.eval_ofPower,
      PowerTerm.eval_ofBase]
    rw [BoolPoly.powerSum_union, BoolPoly.powerSum_singleton]
    have hm1 : BoolPoly.monomial S * (BoolPoly.powerSum T * BoolPoly.var v) =
        BoolPoly.monomial (S ∪ {v}) * BoolPoly.powerSum T := by
      rw [← BoolPoly.monomial_singleton v, ← BoolPoly.monomial_mul]
      ring
    have hm2 : BoolPoly.monomial S * BoolPoly.var v = BoolPoly.monomial (S ∪ {v}) := by
      rw [← BoolPoly.monomial_singleton v, BoolPoly.monomial_mul]
    rw [mul_add, mul_add, hm1, hm2]
    abel
  have hfam := PowerTermPoly.family_eq_iff_eval_eq.mpr heval
  have hTne : T ≠ ∅ := (Finset.card_pos.mp (Nat.zero_lt_of_lt hT)).ne_empty
  have hS_ne_SV : S ≠ S ∪ {v} := fun h =>
    hvS (h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self v))
  refine ⟨hfam, heval, PowerTermPoly.size_ofAtomic_add_three ?_ ?_ ?_⟩
  · intro h
    have hb := congrArg PowerTerm.base (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofPower_base] at hb
    exact hS_ne_SV hb
  · intro h
    have hp := congrArg PowerTerm.power (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofPower_power, PowerTerm.ofBase_power] at hp
    exact hTne hp
  · intro h
    have hp := congrArg PowerTerm.power (AtomicExpr.term.inj h)
    simp only [PowerTerm.ofPower_power, PowerTerm.ofBase_power] at hp
    exact hTne hp

/-- **Proposition (Property 3, Case 3; `main.tex:305-312`)**:
For pairwise disjoint `S, T, V` with `|T| > 1` and `|V| > 1`, setting `U := T ∪ V`:
`S.P_U = (⨄_{V' ∈ P_V} (S ∪ V').P_T) ⊎ S.P_T ⊎ S.P_V`
(both as families of sets and as Boolean polynomials). -/
theorem shortenExpand_case3 (S T V : Finset ι)
    (hTV : Disjoint T V) (hSU : Disjoint S (T ∪ V))
    (hT : 1 < T.card) (hV : 1 < V.card) :
    have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV]; omega
    have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
    have hSV : Disjoint S V := Disjoint.mono_right Finset.subset_union_right hSU
    let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
    let rhs :=
      (∑ W ∈ (V.powerset.erase ∅).attach,
        PowerTermPoly.ofPowerTerm (.ofPower (S ∪ W.1) T
          (Finset.disjoint_union_left.mpr
            ⟨hST, Disjoint.mono_left (Finset.mem_powerset.mp (Finset.mem_of_mem_erase W.2))
              hTV.symm⟩) hT)) +
      PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
      PowerTermPoly.ofPowerTerm (.ofPower S V hSV hV)
    lhs.family = rhs.family ∧ lhs.eval = rhs.eval := by
  have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV]; omega
  have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
  have hSV : Disjoint S V := Disjoint.mono_right Finset.subset_union_right hSU
  dsimp only
  have heval :
      (PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)).eval =
      ((∑ W ∈ (V.powerset.erase ∅).attach,
          PowerTermPoly.ofPowerTerm (.ofPower (S ∪ W.1) T
            (Finset.disjoint_union_left.mpr
              ⟨hST, Disjoint.mono_left (Finset.mem_powerset.mp (Finset.mem_of_mem_erase W.2))
                hTV.symm⟩) hT)) +
        PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
        PowerTermPoly.ofPowerTerm (.ofPower S V hSV hV)).eval := by
    simp only [PowerTermPoly.eval_add, PowerTermPoly.eval_sum, PowerTermPoly.eval_ofPowerTerm,
      PowerTerm.eval_ofPower]
    have hsum :
        (∑ W ∈ (V.powerset.erase ∅).attach,
          BoolPoly.monomial (S ∪ W.1) * BoolPoly.powerSum T) =
        BoolPoly.monomial S * (BoolPoly.powerSum T * BoolPoly.powerSum V) := by
      have h1 :
          (∑ W ∈ (V.powerset.erase ∅).attach,
            BoolPoly.monomial (S ∪ W.1) * BoolPoly.powerSum T) =
          ∑ W ∈ V.powerset.erase ∅, BoolPoly.monomial (S ∪ W) * BoolPoly.powerSum T :=
        Finset.sum_attach (V.powerset.erase ∅)
          (fun W => BoolPoly.monomial (S ∪ W) * BoolPoly.powerSum T)
      rw [h1, BoolPoly.powerSum_eq_sum_erase V, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [← BoolPoly.monomial_mul]
      ring
    rw [hsum, BoolPoly.powerSum_union, mul_add, mul_add]
  exact ⟨PowerTermPoly.family_eq_iff_eval_eq.mpr heval, heval⟩

/-- **Proposition (Property 3: Shortening / Expanding Power Term Polynomials, `Appendix A`,
`main.tex:305-315`)**: combined statement covering all three cardinality regimes
`(|T| = 1, |V| = 1)`, `(|T| > 1, |V| = 1)`, and `(|T| > 1, |V| > 1)`. -/
theorem proposition_shorten_expand (S T V : Finset ι)
    (hTV : Disjoint T V) (hSU : Disjoint S (T ∪ V)) :
    (∀ (hT : T.card = 1) (hV : V.card = 1),
      have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hT, hV]; omega
      have hST : (S ∪ T).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < T.card)).mono Finset.subset_union_right
      have hSTV : (S ∪ T ∪ V).Nonempty := hST.mono Finset.subset_union_left
      have hSV : (S ∪ V).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
      let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
      let rhs :=
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ T) hST) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ T ∪ V) hSTV) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ V) hSV)
      lhs.family = rhs.family ∧ lhs.eval = rhs.eval ∧ rhs.size = 3) ∧
    (∀ (hT : 1 < T.card) (hV : V.card = 1),
      have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV, hV]; omega
      have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
      have hSVT : Disjoint (S ∪ V) T := Finset.disjoint_union_left.mpr ⟨hST, hTV.symm⟩
      have hSV : (S ∪ V).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < V.card)).mono Finset.subset_union_right
      let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
      let rhs :=
        PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
        PowerTermPoly.ofPowerTerm (.ofPower (S ∪ V) T hSVT hT) +
        PowerTermPoly.ofPowerTerm (.ofBase (S ∪ V) hSV)
      lhs.family = rhs.family ∧ lhs.eval = rhs.eval ∧ rhs.size = 3) ∧
    (∀ (hT : 1 < T.card) (hV : 1 < V.card),
      have hU : 1 < (T ∪ V).card := by rw [Finset.card_union_of_disjoint hTV]; omega
      have hST : Disjoint S T := Disjoint.mono_right Finset.subset_union_left hSU
      have hSV : Disjoint S V := Disjoint.mono_right Finset.subset_union_right hSU
      let lhs := PowerTermPoly.ofPowerTerm (.ofPower S (T ∪ V) hSU hU)
      let rhs :=
        (∑ W ∈ (V.powerset.erase ∅).attach,
          PowerTermPoly.ofPowerTerm (.ofPower (S ∪ W.1) T
            (Finset.disjoint_union_left.mpr
              ⟨hST, Disjoint.mono_left (Finset.mem_powerset.mp (Finset.mem_of_mem_erase W.2))
                hTV.symm⟩) hT)) +
        PowerTermPoly.ofPowerTerm (.ofPower S T hST hT) +
        PowerTermPoly.ofPowerTerm (.ofPower S V hSV hV)
      lhs.family = rhs.family ∧ lhs.eval = rhs.eval) :=
  ⟨fun hT hV => shortenExpand_case1 S T V hTV hSU hT hV,
   fun hT hV => shortenExpand_case2 S T V hTV hSU hT hV,
   fun hT hV => shortenExpand_case3 S T V hTV hSU hT hV⟩

end ShorteningExpansion

end Papers.arxiv_2603_13854
