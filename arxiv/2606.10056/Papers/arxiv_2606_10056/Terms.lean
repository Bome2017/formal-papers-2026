module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scozzari, Gianluca Amato,
   "Experimental evaluation of optimal abstract operators for sharing and linearity analysis",
   arXiv:2606.10056, https://arxiv.org/abs/2606.10056. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# First-Order Terms, Linearity, Substitutions, and Sharing Groups (`arXiv:2606.10056`)

Builds the concrete domain of first-order terms, substitutions, variable multiplicity,
term linearity, sharing groups, unification, and concrete matching directly on Mathlib's
`FirstOrder.Language.Term` (`Mathlib.ModelTheory.Syntax`), following Sections 1–3 of
Scozzari and Amato (`arXiv:2606.10056`).

## Main definitions

* `Papers.arxiv_2606_10056.varCount`: number of occurrences of a variable `v` in a
  first-order term `t : L.Term V`.
* `Papers.arxiv_2606_10056.IsLinearTerm`: a term is linear iff every variable occurs
  at most once (`main.tex:118`).
* `Papers.arxiv_2606_10056.IsGroundTerm`: a term contains no variables.
* `Papers.arxiv_2606_10056.Subst`: first-order substitutions `V → L.Term V`.
* `Papers.arxiv_2606_10056.occ`: the sharing group `{ x ∈ U | v ∈ vars(θ x) }` of
  variables in `U` sharing variable `v` under substitution `θ` (`main.tex:114-116, 299`).
* `Papers.arxiv_2606_10056.IsConcreteMatch`: concrete matching relation between
  substitutions `θ₁` (over `U₁`, not further instantiated) and `θ₂` (over `U₂`,
  instantiated by `δ` to agree with `θ₁` on `U₁ ∩ U₂`) (`main.tex:450-452, 570-588`).

## Main results

* `Papers.arxiv_2606_10056.varCount_pos_iff_mem_varFinset`: positivity of `varCount`
  characterizes membership in `Term.varFinset`.
* `Papers.arxiv_2606_10056.varCount_subst`: exact multiplicity law under substitution,
  `varCount v (t.subst σ) = ∑ w ∈ t.varFinset, varCount w t * varCount v (σ w)`.
* `Papers.arxiv_2606_10056.isLinearTerm_func_iff`: structural characterization of
  linear compound terms.
* `Papers.arxiv_2606_10056.exists_fresh_var`: over an infinite variable set `V`,
  every finite domain `U` admits a fresh variable yielding the empty sharing group.
* Worked Section 1 examples (`main.tex:116, 118`): linearity of `f(x, f(y, z))`,
  non-linearity of `f(x, f(y, x))`, and sharing groups of `{x/f(u,v), y/g(u,u,u), z/v}`.
-/

public section

namespace Papers.arxiv_2606_10056

universe u v w w'

open FirstOrder

section TermMultiplicity

variable {L : Language.{u, v}} {V : Type w} {W : Type w'}

/-- Number of occurrences of variable `x` in a first-order term `t : L.Term V`. -/
def varCount [DecidableEq V] (x : V) : L.Term V → ℕ
  | .var y => if y = x then 1 else 0
  | .func _ ts => ∑ i, varCount x (ts i)

@[simp]
theorem varCount_var [DecidableEq V] (x y : V) :
    varCount (L := L) x (.var y) = if y = x then 1 else 0 := by
  rfl

/-- Occurrence count of a variable in itself is `1`. -/
theorem varCount_var_self [DecidableEq V] (x : V) :
    varCount (L := L) x (.var x) = 1 := by
  simp [varCount]

@[simp]
theorem varCount_func [DecidableEq V] {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term V)
    (x : V) :
    varCount x (.func f ts) = ∑ i, varCount x (ts i) := by
  rfl

/-- A variable occurs in `t.varFinset` if and only if its occurrence count is positive. -/
theorem varCount_pos_iff_mem_varFinset [DecidableEq V] (x : V) (t : L.Term V) :
    0 < varCount x t ↔ x ∈ t.varFinset := by
  induction t with
  | var y =>
    simp only [varCount_var, Language.Term.varFinset, Finset.mem_singleton]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  | func f ts ih =>
    simp only [varCount_func, Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
    simp only [Finset.mem_univ, true_and]
    exact exists_congr fun i ↦ ih i

/-- A variable has zero occurrences in `t` if and only if it is absent from `t.varFinset`. -/
theorem varCount_eq_zero_iff_not_mem_varFinset [DecidableEq V] (x : V) (t : L.Term V) :
    varCount x t = 0 ↔ x ∉ t.varFinset := by
  rw [← varCount_pos_iff_mem_varFinset]
  omega

/-- Variables occurring in a substituted term `t.subst σ` are precisely the union of the
variables of `σ w` over `w ∈ t.varFinset`. -/
theorem varFinset_subst [DecidableEq V] [DecidableEq W]
    (t : L.Term V) (σ : V → L.Term W) :
    (t.subst σ).varFinset = t.varFinset.biUnion (fun w ↦ (σ w).varFinset) := by
  induction t with
  | var y =>
    simp [Language.Term.subst, Language.Term.varFinset]
  | func f ts ih =>
    ext x
    simp only [Language.Term.subst, Language.Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      rw [ih i, Finset.mem_biUnion] at hi
      rcases hi with ⟨w, hw, hx⟩
      exact ⟨w, ⟨i, hw⟩, hx⟩
    · rintro ⟨w, ⟨i, hw⟩, hx⟩
      refine ⟨i, ?_⟩
      rw [ih i, Finset.mem_biUnion]
      exact ⟨w, hw, hx⟩

/-- Exact variable multiplicity law under substitution: the number of occurrences of `x`
in `t.subst σ` equals `∑ w ∈ t.varFinset, varCount w t * varCount x (σ w)`. -/
theorem varCount_subst [DecidableEq V] [DecidableEq W]
    (x : W) (t : L.Term V) (σ : V → L.Term W) :
    varCount x (t.subst σ) = ∑ w ∈ t.varFinset, varCount w t * varCount x (σ w) := by
  induction t with
  | var y =>
    simp [Language.Term.subst, Language.Term.varFinset]
  | func f ts ih =>
    simp only [Language.Term.subst, varCount_func]
    have hstep : ∀ i,
        varCount x ((ts i).subst σ) =
          ∑ w ∈ (Language.Term.func f ts).varFinset,
            varCount w (ts i) * varCount x (σ w) := by
      intro i
      rw [ih i]
      refine Finset.sum_subset ?_ ?_
      · intro w hw
        simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hw⟩
      · intro w _ hwnot
        have hzero : varCount w (ts i) = 0 :=
          (varCount_eq_zero_iff_not_mem_varFinset w (ts i)).2 hwnot
        simp [hzero]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_mul]

/-- A first-order term is linear if no variable occurs more than once in it
(`main.tex:118`). -/
def IsLinearTerm [DecidableEq V] (t : L.Term V) : Prop :=
  ∀ x : V, varCount x t ≤ 1

/-- Semantic characterization of `IsLinearTerm`. -/
theorem isLinearTerm_iff [DecidableEq V] {t : L.Term V} :
    IsLinearTerm t ↔ ∀ x : V, varCount x t ≤ 1 := by
  rfl

/-- Variable occurrence bound for a linear term. -/
theorem IsLinearTerm.varCount_le_one [DecidableEq V] {t : L.Term V} (h : IsLinearTerm t)
    (x : V) : varCount x t ≤ 1 :=
  h x

/-- A first-order term is ground if it contains no variables. -/
def IsGroundTerm [DecidableEq V] (t : L.Term V) : Prop :=
  t.varFinset = ∅

/-- Semantic characterization of `IsGroundTerm`. -/
theorem isGroundTerm_iff [DecidableEq V] {t : L.Term V} :
    IsGroundTerm t ↔ t.varFinset = ∅ := by
  rfl

/-- Every variable term is linear. -/
theorem isLinearTerm_var [DecidableEq V] (y : V) :
    IsLinearTerm (L := L) (.var y) := by
  intro x
  simp only [varCount_var]
  split_ifs <;> omega

/-- Every ground term is linear (`main.tex:309-314`). -/
theorem IsGroundTerm.isLinearTerm [DecidableEq V] {t : L.Term V} (hg : IsGroundTerm t) :
    IsLinearTerm t := by
  intro x
  have hzero : varCount x t = 0 := by
    rw [varCount_eq_zero_iff_not_mem_varFinset, hg]
    exact Finset.notMem_empty x
  omega

/-- A constant term (nullary function symbol) is ground. -/
theorem isGroundTerm_const [DecidableEq V] (c : L.Constants) :
    IsGroundTerm (c.term : L.Term V) := by
  simp [IsGroundTerm, Language.Constants.term, Language.Term.varFinset]

/-- Characterization of linearity for a compound term `f(t₁, ..., tₗ)`: every argument
is linear and distinct arguments have pairwise disjoint variable sets. -/
theorem isLinearTerm_func_iff [DecidableEq V] {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term V) :
    IsLinearTerm (.func f ts) ↔
      (∀ i, IsLinearTerm (ts i)) ∧
      ∀ i j, i ≠ j → Disjoint (ts i).varFinset (ts j).varFinset := by
  constructor
  · intro h
    refine ⟨fun i x ↦ ?_, fun i j hij ↦ ?_⟩
    · have hle : varCount x (ts i) ≤ ∑ k : Fin l, varCount x (ts k) :=
        Finset.single_le_sum (f := fun k ↦ varCount x (ts k)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      exact hle.trans (h x)
    · rw [Finset.disjoint_left]
      intro x hxi hxj
      have hi : 1 ≤ varCount x (ts i) := (varCount_pos_iff_mem_varFinset x (ts i)).2 hxi
      have hj : 1 ≤ varCount x (ts j) := (varCount_pos_iff_mem_varFinset x (ts j)).2 hxj
      have hpair : varCount x (ts i) + varCount x (ts j) ≤
          ∑ k : Fin l, varCount x (ts k) := by
        have hsub : ({i, j} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ varCount x (ts k)) hsub
        rwa [Finset.sum_pair hij] at hsum
      have hx := h x
      simp only [varCount_func] at hx
      omega
  · rintro ⟨hlin, hdisj⟩ x
    simp only [varCount_func]
    by_cases hex : ∃ i, x ∈ (ts i).varFinset
    · rcases hex with ⟨i, hi⟩
      have hother : ∀ j ∈ (Finset.univ : Finset (Fin l)), j ≠ i → varCount x (ts j) = 0 := by
        intro j _ hji
        rw [varCount_eq_zero_iff_not_mem_varFinset]
        exact Finset.disjoint_left.1 (hdisj i j hji.symm) hi
      rw [Finset.sum_eq_single i hother (fun h ↦ absurd (Finset.mem_univ i) h)]
      exact hlin i x
    · push Not at hex
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin l)), varCount x (ts i) = 0 := by
        intro i _
        exact (varCount_eq_zero_iff_not_mem_varFinset x (ts i)).2 (hex i)
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le 1

end TermMultiplicity

section Substitutions

variable {L : Language.{u, v}} {V : Type w}

/-- A first-order substitution mapping each variable in `V` to a term over `V`. -/
abbrev Subst (L : Language.{u, v}) (V : Type w) := V → L.Term V

/-- Identity substitution `x ↦ var x`. -/
def substId : Subst L V := Language.Term.var

@[simp]
theorem substId_apply (x : V) : substId (L := L) x = .var x := by
  rfl

/-- Composition of substitutions `(δ ∘ θ)(x) = (θ x).subst δ`. -/
def substComp (δ θ : Subst L V) : Subst L V :=
  fun x ↦ (θ x).subst δ

@[simp]
theorem substComp_apply (δ θ : Subst L V) (x : V) :
    substComp δ θ x = (θ x).subst δ := by
  rfl

/-- A substitution `θ` makes variable `x` ground iff `θ x` is a ground term. -/
def IsGroundVar [DecidableEq V] (θ : Subst L V) (x : V) : Prop :=
  IsGroundTerm (θ x)

/-- Semantic characterization of `IsGroundVar`. -/
theorem isGroundVar_iff [DecidableEq V] {θ : Subst L V} {x : V} :
    IsGroundVar θ x ↔ (θ x).varFinset = ∅ := by
  rfl

/-- A substitution `θ` makes variable `x` linear iff `θ x` is a linear term. -/
def IsLinearVar [DecidableEq V] (θ : Subst L V) (x : V) : Prop :=
  IsLinearTerm (θ x)

/-- Semantic characterization of `IsLinearVar`. -/
theorem isLinearVar_iff [DecidableEq V] {θ : Subst L V} {x : V} :
    IsLinearVar θ x ↔ IsLinearTerm (θ x) := by
  rfl

/-- Variable occurrence bound for a linear variable under `θ`. -/
theorem IsLinearVar.varCount_le_one [DecidableEq V] {θ : Subst L V} {x : V}
    (h : IsLinearVar θ x) (v : V) : varCount v (θ x) ≤ 1 :=
  h v

/-- Every ground variable under `θ` is linear. -/
theorem IsGroundVar.isLinearVar [DecidableEq V] {θ : Subst L V} {x : V}
    (h : IsGroundVar θ x) : IsLinearVar θ x :=
  IsGroundTerm.isLinearTerm h

/-- The sharing group (occurrence set) of variable `v` in substitution `θ` with respect
to variables of interest `U`: `{ x ∈ U | v ∈ vars(θ x) }` (`main.tex:114-116, 299`). -/
def occ [DecidableEq V] (θ : Subst L V) (U : Finset V) (v : V) : Finset V :=
  U.filter (fun x ↦ v ∈ (θ x).varFinset)

@[simp]
theorem mem_occ_iff [DecidableEq V] {θ : Subst L V} {U : Finset V} {v x : V} :
    x ∈ occ θ U v ↔ x ∈ U ∧ v ∈ (θ x).varFinset :=
  Finset.mem_filter

/-- Every sharing group over `U` is a subset of `U`. -/
theorem occ_subset [DecidableEq V] (θ : Subst L V) (U : Finset V) (v : V) :
    occ θ U v ⊆ U :=
  Finset.filter_subset _ U

/-- Sharing groups distribute over unions of variable scopes. -/
theorem occ_union [DecidableEq V] (θ : Subst L V) (U₁ U₂ : Finset V) (v : V) :
    occ θ (U₁ ∪ U₂) v = occ θ U₁ v ∪ occ θ U₂ v := by
  ext x
  simp only [mem_occ_iff, Finset.mem_union]
  tauto

/-- Sharing groups distribute over intersections of variable scopes. -/
theorem occ_inter [DecidableEq V] (θ : Subst L V) (U₁ U₂ : Finset V) (v : V) :
    occ θ (U₁ ∩ U₂) v = occ θ U₁ v ∩ occ θ U₂ v := by
  ext x
  simp only [mem_occ_iff, Finset.mem_inter]
  tauto

/-- If `θ` agrees with `θ'` on `U`, they induce identical sharing groups on `U`. -/
theorem occ_congr [DecidableEq V] {θ θ' : Subst L V} {U : Finset V}
    (h : ∀ x ∈ U, θ x = θ' x) (v : V) :
    occ θ U v = occ θ' U v := by
  ext x
  simp only [mem_occ_iff]
  constructor <;> rintro ⟨hx, hv⟩ <;> exact ⟨hx, by simpa [h x hx] using hv⟩

/-- Over an infinite set of variables `V` (`main.tex:291`), any substitution `θ` and finite
scope `U` admit a fresh variable `v` not occurring in any `θ x` (`x ∈ U`), whose sharing
group `occ θ U v` is empty. -/
theorem exists_fresh_var [DecidableEq V] [Infinite V] (θ : Subst L V) (U : Finset V) :
    ∃ v : V, (∀ x ∈ U, v ∉ (θ x).varFinset) ∧ occ θ U v = ∅ := by
  let used : Finset V := U.biUnion (fun x ↦ (θ x).varFinset)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset used
  refine ⟨v, ?_, ?_⟩
  · intro x hx hvx
    exact hv (Finset.mem_biUnion.2 ⟨x, hx, hvx⟩)
  · ext x
    simp only [mem_occ_iff, Finset.notMem_empty, iff_false, not_and]
    intro hx hvx
    exact hv (Finset.mem_biUnion.2 ⟨x, hx, hvx⟩)

/-- A substitution `θ` unifies a set of term equations `eqs` if `s.subst θ = t.subst θ`
for every `(s, t) ∈ eqs`. -/
def Unifies (θ : Subst L V) (eqs : Set (L.Term V × L.Term V)) : Prop :=
  ∀ e ∈ eqs, e.1.subst θ = e.2.subst θ

/-- Semantic characterization of `Unifies`. -/
theorem unifies_iff {θ : Subst L V} {eqs : Set (L.Term V × L.Term V)} :
    Unifies θ eqs ↔ ∀ e ∈ eqs, e.1.subst θ = e.2.subst θ := by
  rfl

/-- Substitution `θ` is a concrete matching of `θ₁` (over `U₁`, whose variables are not
further instantiated) and `θ₂` (over `U₂`, instantiated by matching substitution `δ` on
variables occurring in `θ₂(U₁ ∩ U₂)`), standardized apart from untouched variables of
`θ₂` (`main.tex:450-452, 570-588`). -/
structure IsConcreteMatch [DecidableEq V] (U₁ U₂ : Finset V)
    (θ₁ θ₂ δ θ : Subst L V) : Prop where
  /-- On `U₁`, `θ` coincides with `θ₁` (variables of `θ₁` are not further instantiated). -/
  agree_left : ∀ x ∈ U₁, θ x = θ₁ x
  /-- On `U₂`, `θ` is obtained by applying `δ` to `θ₂`. -/
  agree_right : ∀ x ∈ U₂, θ x = (θ₂ x).subst δ
  /-- The matching substitution `δ` only acts on variables occurring in `θ₂(U₁ ∩ U₂)`. -/
  dom_delta : ∀ w,
    w ∉ (U₁ ∩ U₂).biUnion (fun x ↦ (θ₂ x).varFinset) → δ w = .var w
  /-- Standardization apart: variables of `θ₁(U₁)` are disjoint from variables occurring
  only in `θ₂(U₂ \ U₁)` (outside `θ₂(U₁ ∩ U₂)`). -/
  apart : Disjoint
    (U₁.biUnion (fun x ↦ (θ₁ x).varFinset))
    ((U₂.biUnion (fun x ↦ (θ₂ x).varFinset)) \
      ((U₁ ∩ U₂).biUnion (fun x ↦ (θ₂ x).varFinset)))

end Substitutions

section SectionOneExamples

variable {V : Type w}

/-- Concrete first-order signature used across the paper's worked examples (`main.tex:116,
118, 299, 314, 325-339, 347, 358, 488-559`): constant `a`, unary `f₁`, binary `f₂`, and
ternary `g₃`. -/
inductive PaperFunc : ℕ → Type
  | a : PaperFunc 0
  | f1 : PaperFunc 1
  | f2 : PaperFunc 2
  | g3 : PaperFunc 3
  deriving DecidableEq

/-- First-order language generated by `PaperFunc` with no relation symbols. -/
@[expose]
def paperLang : Language.{0, 0} where
  Functions := PaperFunc
  Relations := fun _ ↦ Empty

/-- Constant term `a` in `paperLang`. -/
def paperConst : paperLang.Term V :=
  Language.Term.func PaperFunc.a Fin.elim0

/-- Unary application `f₁(t)` in `paperLang`. -/
def paperApp1 (t : paperLang.Term V) : paperLang.Term V :=
  Language.Term.func PaperFunc.f1 ![t]

/-- Binary application `f₂(t₁, t₂)` in `paperLang`. -/
def paperApp2 (t₁ t₂ : paperLang.Term V) : paperLang.Term V :=
  Language.Term.func PaperFunc.f2 ![t₁, t₂]

/-- Definitional equation for `paperApp2` as a `Language.Term.func` node. -/
theorem paperApp2_eq_func (t₁ t₂ : paperLang.Term V) :
    paperApp2 t₁ t₂ = Language.Term.func PaperFunc.f2 ![t₁, t₂] := by
  rfl

/-- Ternary application `g₃(t₁, t₂, t₃)` in `paperLang`. -/
def paperApp3 (t₁ t₂ t₃ : paperLang.Term V) : paperLang.Term V :=
  Language.Term.func PaperFunc.g3 ![t₁, t₂, t₃]

@[simp]
theorem varCount_paperConst [DecidableEq V] (x : V) :
    varCount x (paperConst : paperLang.Term V) = 0 := by
  simp [paperConst, varCount]

@[simp]
theorem varCount_paperApp1 [DecidableEq V] (x : V) (t : paperLang.Term V) :
    varCount x (paperApp1 t) = varCount x t := by
  simp [paperApp1, varCount]

@[simp]
theorem varCount_paperApp2 [DecidableEq V] (x : V) (t₁ t₂ : paperLang.Term V) :
    varCount x (paperApp2 t₁ t₂) = varCount x t₁ + varCount x t₂ := by
  simp [paperApp2, varCount, Fin.sum_univ_two]

@[simp]
theorem varCount_paperApp3 [DecidableEq V] (x : V) (t₁ t₂ t₃ : paperLang.Term V) :
    varCount x (paperApp3 t₁ t₂ t₃) =
      varCount x t₁ + varCount x t₂ + varCount x t₃ := by
  simp [paperApp3, varCount, Fin.sum_univ_three]

@[simp]
theorem varFinset_paperConst [DecidableEq V] :
    (paperConst : paperLang.Term V).varFinset = ∅ := by
  simp [paperConst, Language.Term.varFinset]

@[simp]
theorem varFinset_paperApp1 [DecidableEq V] (t : paperLang.Term V) :
    (paperApp1 t).varFinset = t.varFinset := by
  ext x
  simp [paperApp1, Language.Term.varFinset]

@[simp]
theorem varFinset_paperApp2 [DecidableEq V] (t₁ t₂ : paperLang.Term V) :
    (paperApp2 t₁ t₂).varFinset = t₁.varFinset ∪ t₂.varFinset := by
  ext x
  simp [paperApp2, Language.Term.varFinset, Fin.exists_fin_two]

@[simp]
theorem varFinset_paperApp3 [DecidableEq V] (t₁ t₂ t₃ : paperLang.Term V) :
    (paperApp3 t₁ t₂ t₃).varFinset =
      t₁.varFinset ∪ t₂.varFinset ∪ t₃.varFinset := by
  ext x
  simp only [paperApp3, Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨i, hi'⟩, hi⟩
    match i, hi' with
    | 0, _ => exact Or.inl (Or.inl hi)
    | 1, _ => exact Or.inl (Or.inr hi)
    | 2, _ => exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

@[simp]
theorem subst_paperConst {W : Type w'} (σ : V → paperLang.Term W) :
    (paperConst : paperLang.Term V).subst σ = paperConst := by
  simp only [paperConst, Language.Term.subst]
  congr 1
  ext i
  exact Fin.elim0 i

@[simp]
theorem subst_paperApp1 {W : Type w'} (t : paperLang.Term V) (σ : V → paperLang.Term W) :
    (paperApp1 t).subst σ = paperApp1 (t.subst σ) := by
  simp only [paperApp1, Language.Term.subst]
  congr 1
  ext i
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl

@[simp]
theorem subst_paperApp2 {W : Type w'} (t₁ t₂ : paperLang.Term V)
    (σ : V → paperLang.Term W) :
    (paperApp2 t₁ t₂).subst σ = paperApp2 (t₁.subst σ) (t₂.subst σ) := by
  simp only [paperApp2, Language.Term.subst]
  congr 1
  ext i
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

@[simp]
theorem subst_paperApp3 {W : Type w'} (t₁ t₂ t₃ : paperLang.Term V)
    (σ : V → paperLang.Term W) :
    (paperApp3 t₁ t₂ t₃).subst σ =
      paperApp3 (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) := by
  simp only [paperApp3, Language.Term.subst]
  congr 1
  ext i
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- Section 1 example (`main.tex:118`): for distinct variables `x, y, z`, the term
`f(x, f(y, z))` is linear. -/
theorem example_linear_term [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsLinearTerm (paperApp2 (.var x) (paperApp2 (.var y) (.var z))) := by
  intro w
  simp only [varCount_paperApp2, varCount_var]
  split_ifs <;> simp_all

/-- Section 1 example (`main.tex:118`): the term `f(x, f(y, x))` is not linear because
`x` occurs twice. -/
theorem example_nonlinear_term [DecidableEq V] (x y : V) :
    ¬ IsLinearTerm (paperApp2 (.var x) (paperApp2 (.var y) (.var x))) := by
  intro h
  have hx := h x
  simp only [varCount_paperApp2, varCount_var, ↓reduceIte] at hx
  omega

/-- Section 1 example (`main.tex:116`): in the substitution
`{x/f(u,v), y/g(u,u,u), z/v}`, `x` and `y` share `u`, `x` and `z` share `v`, and no
single variable is shared by all three of `x, y, z`. -/
theorem example_section1_sharing :
    let θ : Subst paperLang ℕ := fun n ↦
      match n with
      | 0 => paperApp2 (.var 3) (.var 4)
      | 1 => paperApp3 (.var 3) (.var 3) (.var 3)
      | 2 => .var 4
      | k => .var k
    let U : Finset ℕ := {0, 1, 2}
    occ θ U 3 = {0, 1} ∧ occ θ U 4 = {0, 2} ∧ ∀ w : ℕ, occ θ U w ≠ {0, 1, 2} := by
  intro θ U
  refine ⟨?_, ?_, ?_⟩
  · ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · left; rfl
      · right; rfl
      · simp [θ, Language.Term.varFinset] at hk
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [θ, Language.Term.varFinset]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [θ, Language.Term.varFinset]⟩
  · ext k
    simp only [mem_occ_iff, U, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hk⟩
      · left; rfl
      · simp [θ, Language.Term.varFinset] at hk
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [θ, Language.Term.varFinset]⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp [θ, Language.Term.varFinset]⟩
  · intro w hw
    have h1 : 1 ∈ occ θ U w := by rw [hw]; decide
    have h2 : 2 ∈ occ θ U w := by rw [hw]; decide
    have h1' : w = 3 := by
      have h1m := (mem_occ_iff.1 h1).2
      simpa [θ, Language.Term.varFinset] using h1m
    have h2' : w = 4 := by
      have h2m := (mem_occ_iff.1 h2).2
      simpa [θ, Language.Term.varFinset] using h2m
    omega

end SectionOneExamples

end Papers.arxiv_2606_10056
