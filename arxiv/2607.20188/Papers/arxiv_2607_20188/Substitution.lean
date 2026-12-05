module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "A Machine-checked
   Proof of Consistency for Impredicative Pure Type Systems", arXiv:2607.20188,
   https://arxiv.org/abs/2607.20188v1, DOI: https://doi.org/10.4204/EPTCS.449.15 (EPTCS 449,
   2026, pp. 239-257). Original paper copyright (c) 2026 Sebastián Urciuoli (© S. Urciuoli),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Denumerable
public import Mathlib.Logic.Relation

/-!
# Stoughton's Multiple Substitutions, Alpha-Conversion, and Beta-Reduction for PTS Syntax

This module formalizes under standard Lean axioms the untyped syntax of Pure Type Systems (PTS),
Stoughton's simultaneous capture-avoiding substitution via fresh-name selection over a denumerable
variable type, variable renamings, structural $\alpha$-conversion, and small-step $\beta$-reduction
and $\beta$-conversion closures.

## Main declarations

* `Papers.arxiv_2607_20188.Term`: Raw syntax of PTS $\lambda$-terms parameterized by constants
  `𝒞` and variables `𝒱`.
* `Papers.arxiv_2607_20188.fv`, `Papers.arxiv_2607_20188.Occurs`,
  `Papers.arxiv_2607_20188.Fresh`: Free-variable list, occurrence predicate, and freshness
  predicate on $\lambda$-terms.
* `Papers.arxiv_2607_20188.Sub`, `Papers.arxiv_2607_20188.idSub`,
  `Papers.arxiv_2607_20188.updateSub`, `Papers.arxiv_2607_20188.Res`,
  `Papers.arxiv_2607_20188.FreshRes`: Simultaneous substitutions, identity, point updates,
  domain restrictions, and restriction freshness.
* `Papers.arxiv_2607_20188.chiPrime`, `Papers.arxiv_2607_20188.chi`: Canonical minimum-index
  fresh variable choice functions for variable lists and substitution restrictions.
* `Papers.arxiv_2607_20188.sub`, `Papers.arxiv_2607_20188.unarySub`,
  `Papers.arxiv_2607_20188.sub_sub`, `Papers.arxiv_2607_20188.factorize_upd`,
  `Papers.arxiv_2607_20188.expand_upd`: Stoughton simultaneous and unary substitution and their
  composition, factorization, and expansion identities.
* `Papers.arxiv_2607_20188.IsVar`, `Papers.arxiv_2607_20188.IsRenaming`,
  `Papers.arxiv_2607_20188.isRenaming_updateSub_idSub`: Variable predicate and variable
  renamings.
* `Papers.arxiv_2607_20188.AlphaConv`, `Papers.arxiv_2607_20188.sub_eq_of_alphaConv`,
  `Papers.arxiv_2607_20188.equivalence_alphaConv`, `Papers.arxiv_2607_20188.alphaConv_unarySub`:
  Inductive $\alpha$-conversion, syntactic uniformization under substitution, equivalence relation
  structure, and substitution compatibility.
* `Papers.arxiv_2607_20188.Star`, `Papers.arxiv_2607_20188.SymClosure`,
  `Papers.arxiv_2607_20188.EqClosure`, `Papers.arxiv_2607_20188.CtxClosure`,
  `Papers.arxiv_2607_20188.BetaRedex`, `Papers.arxiv_2607_20188.BetaStep`,
  `Papers.arxiv_2607_20188.ManyStepBeta`, `Papers.arxiv_2607_20188.BetaConv`: Relational
  closures, one-step and many-step $\beta$-reduction, and $\beta$-conversion, together with
  `Papers.arxiv_2607_20188.betaConv_sub` and
  `Papers.arxiv_2607_20188.manyStepBeta_pi_inversion`.

## Source correspondence

* `main.tex`, `\label{sec:stoughton}` (Section 2.1–2.2): `Term`,
  `fv`, `Occurs`, `Fresh`, `Sub`, `idSub`, `updateSub`, `Res`, `FreshRes`, `chiPrime`, `chi`,
  `sub`, `unarySub`.
* `\label{lemma:chiPrime}` (Lemma 1(i)): `chiPrime_not_mem`.
* `\label{lemma:chi}` (Lemma 1(ii)): `chi_freshRes`.
* `\label{lemma:factorizeUpd}` (Lemma 2(i)): `factorize_upd`.
* `\label{lemma:expandUpd}` (Lemma 2(ii)): `expand_upd`.
* `\label{lemma:compatAlphaSubUnary}` (Lemma 3(i)): `alphaConv_unarySub`.
* `\label{lemma:alphaEquivalence}` (Lemma 3(ii)): `AlphaConv.refl`, `AlphaConv.symm`,
  `AlphaConv.trans`, `equivalence_alphaConv`.
* `\label{sec:beta}` (Section 2.4): `Star`, `SymClosure`, `EqClosure`, `CtxClosure`, `BetaRedex`,
  `BetaStep`, `ManyStepBeta`, `BetaConv`.
* `\label{lemma:compatConvSub}` (Lemma 4(ii)): `betaConv_sub`.
* `\label{lemma:key}` (Lemma 4(iii)): `manyStepBeta_pi_inversion`.
* `\label{lemma:updateRenaming}` (Lemma 15, Section 5.2): `IsVar`, `IsRenaming`,
  `isRenaming_updateSub_idSub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### Raw Syntax, Substitutions, and Renamings -/

/-- Untyped Pure Type System $\lambda$-terms over constants `𝒞` and variables `𝒱`. -/
inductive Term (𝒞 𝒱 : Type*)
  /-- Constant (sort) term $\mathsf{c}\ s$. -/
  | const : 𝒞 → Term 𝒞 𝒱
  /-- Variable term $\mathsf{v}\ x$. -/
  | var : 𝒱 → Term 𝒞 𝒱
  /-- Typed $\lambda$-abstraction $\lambda[x : A] M$. -/
  | lam : 𝒱 → Term 𝒞 𝒱 → Term 𝒞 𝒱 → Term 𝒞 𝒱
  /-- Dependent product $\Pi[x : A] B$. -/
  | pi : 𝒱 → Term 𝒞 𝒱 → Term 𝒞 𝒱 → Term 𝒞 𝒱
  /-- Application $M \cdot N$. -/
  | app : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Term 𝒞 𝒱

/-- Simultaneous substitutions mapping variables in `𝒱` to $\lambda$-terms in `Term 𝒞 𝒱`. -/
abbrev Sub (𝒞 𝒱 : Type*) : Type _ := 𝒱 → Term 𝒞 𝒱

/-- Domain-restricted substitutions represented as pairs $(\sigma, xs)$. -/
abbrev Res (𝒞 𝒱 : Type*) : Type _ := Sub 𝒞 𝒱 × List 𝒱

section Syntax

variable {𝒞 𝒱 : Type*}

/-- Number of syntax-tree nodes in a $\lambda$-term. -/
def termSize : Term 𝒞 𝒱 → ℕ
  | .const _ => 1
  | .var _ => 1
  | .lam _ A M => 1 + termSize A + termSize M
  | .pi _ A B => 1 + termSize A + termSize B
  | .app M N => 1 + termSize M + termSize N

@[simp, grind =] lemma termSize_const (k : 𝒞) : termSize (.const k : Term 𝒞 𝒱) = 1 := rfl
@[simp, grind =] lemma termSize_var (x : 𝒱) : termSize (.var x : Term 𝒞 𝒱) = 1 := rfl

@[simp, grind =]
lemma termSize_lam (x : 𝒱) (A M : Term 𝒞 𝒱) :
    termSize (.lam x A M) = 1 + termSize A + termSize M := rfl

@[simp, grind =]
lemma termSize_pi (x : 𝒱) (A B : Term 𝒞 𝒱) :
    termSize (.pi x A B) = 1 + termSize A + termSize B := rfl

@[simp, grind =]
lemma termSize_app (M N : Term 𝒞 𝒱) : termSize (.app M N) = 1 + termSize M + termSize N := rfl

/-- Every $\lambda$-term has strictly positive node size. -/
theorem termSize_pos (M : Term 𝒞 𝒱) : 0 < termSize M := by cases M <;> simp <;> omega

/-- Identity simultaneous substitution $\iota$, mapping every variable to itself as a term. -/
def idSub : Sub 𝒞 𝒱 := Term.var

/-- Definitional unfolding of `idSub`. -/
lemma idSub_def : idSub (𝒞 := 𝒞) (𝒱 := 𝒱) = Term.var := rfl

@[simp, grind =] lemma idSub_apply (x : 𝒱) : idSub (𝒞 := 𝒞) x = .var x := rfl

/-- Predicate characterizing $\lambda$-terms that are syntactically variables. -/
def IsVar : Term 𝒞 𝒱 → Prop
  | .var _ => True
  | _ => False

@[simp] lemma isVar_var (x : 𝒱) : IsVar (.var x : Term 𝒞 𝒱) := trivial
@[simp] lemma not_isVar_const (k : 𝒞) : ¬ IsVar (.const k : Term 𝒞 𝒱) := id
@[simp] lemma not_isVar_lam (x : 𝒱) (A M : Term 𝒞 𝒱) : ¬ IsVar (.lam x A M) := id
@[simp] lemma not_isVar_pi (x : 𝒱) (A B : Term 𝒞 𝒱) : ¬ IsVar (.pi x A B) := id
@[simp] lemma not_isVar_app (M N : Term 𝒞 𝒱) : ¬ IsVar (.app M N) := id

/-- A $\lambda$-term satisfies `IsVar` if and only if it has the form `Term.var x`. -/
theorem isVar_iff_exists {M : Term 𝒞 𝒱} : IsVar M ↔ ∃ x, M = .var x := by cases M <;> simp

/-- Predicate asserting that a substitution $\rho$ maps every variable to a variable term. -/
def IsRenaming (ρ : Sub 𝒞 𝒱) : Prop := ∀ x, IsVar (ρ x)

/-- Definitional characterization of `IsRenaming`. -/
lemma isRenaming_def (ρ : Sub 𝒞 𝒱) : IsRenaming ρ ↔ ∀ x, IsVar (ρ x) := Iff.rfl

/-- A substitution is a renaming if and only if every variable maps to some `Term.var y`. -/
theorem isRenaming_iff_exists_var {ρ : Sub 𝒞 𝒱} : IsRenaming ρ ↔ ∀ x, ∃ y, ρ x = .var y := by
  simp [IsRenaming, isVar_iff_exists]

/-- The identity substitution is a renaming. -/
theorem isRenaming_idSub : IsRenaming (idSub (𝒞 := 𝒞) (𝒱 := 𝒱)) := fun _ ↦ trivial

end Syntax

/-! ### Free Variables, Freshness, and Point Updates -/

section Encodable

variable {𝒞 𝒱 : Type*} [Encodable 𝒱]

/-- Removes all occurrences of `x` from `xs` using injective `ℕ`-encoding comparison. -/
def removeVar (x : 𝒱) (xs : List 𝒱) : List 𝒱 :=
  xs.filter (fun y ↦ Encodable.encode y != Encodable.encode x)

@[simp, grind =] lemma removeVar_nil (x : 𝒱) : removeVar x [] = [] := rfl

@[simp, grind =]
lemma mem_removeVar_iff {x y : 𝒱} {xs : List 𝒱} : y ∈ removeVar x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp [removeVar, Encodable.encode_inj]

/-- List of free variables occurring in a $\lambda$-term. -/
def fv : Term 𝒞 𝒱 → List 𝒱
  | .const _ => []
  | .var x => [x]
  | .app M N => fv M ++ fv N
  | .lam x A M => fv A ++ removeVar x (fv M)
  | .pi x A B => fv A ++ removeVar x (fv B)

@[simp, grind =] lemma fv_const (k : 𝒞) : fv (.const k : Term 𝒞 𝒱) = [] := rfl
@[simp, grind =] lemma fv_var (x : 𝒱) : fv (.var x : Term 𝒞 𝒱) = [x] := rfl
@[simp, grind =] lemma fv_app (M N : Term 𝒞 𝒱) : fv (.app M N) = fv M ++ fv N := rfl

@[simp, grind =]
lemma fv_lam (x : 𝒱) (A M : Term 𝒞 𝒱) : fv (.lam x A M) = fv A ++ removeVar x (fv M) := rfl

@[simp, grind =]
lemma fv_pi (x : 𝒱) (A B : Term 𝒞 𝒱) : fv (.pi x A B) = fv A ++ removeVar x (fv B) := rfl

/-- Constants have no free variables. -/
@[grind =] lemma mem_fv_const {z : 𝒱} {k : 𝒞} : z ∈ fv (.const k : Term 𝒞 𝒱) ↔ False := by simp

/-- The sole free variable of `Term.var x` is `x`. -/
@[grind =] lemma mem_fv_var {z x : 𝒱} : z ∈ fv (.var x : Term 𝒞 𝒱) ↔ z = x := by simp

/-- Free variables of an application are those of its function or its argument. -/
@[grind =]
lemma mem_fv_app {z : 𝒱} {M N : Term 𝒞 𝒱} : z ∈ fv (.app M N) ↔ z ∈ fv M ∨ z ∈ fv N := by simp

/-- Free variables of a $\lambda$-abstraction are free in its domain or non-bound in its body. -/
@[grind =]
lemma mem_fv_lam {z x : 𝒱} {A M : Term 𝒞 𝒱} :
    z ∈ fv (.lam x A M) ↔ z ∈ fv A ∨ z ∈ fv M ∧ z ≠ x := by simp

/-- Free variables of a $\Pi$-type are free in its domain or non-bound in its codomain. -/
@[grind =]
lemma mem_fv_pi {z x : 𝒱} {A B : Term 𝒞 𝒱} :
    z ∈ fv (.pi x A B) ↔ z ∈ fv A ∨ z ∈ fv B ∧ z ≠ x := by simp

/-- Free occurrence predicate $x * M$, holding when `x` belongs to `fv M`. -/
def Occurs (x : 𝒱) (M : Term 𝒞 𝒱) : Prop := x ∈ fv M

/-- Definitional unfolding of `Occurs`. -/
lemma occurs_def (x : 𝒱) (M : Term 𝒞 𝒱) : Occurs x M ↔ x ∈ fv M := Iff.rfl

@[simp, grind =] lemma occurs_iff {x : 𝒱} {M : Term 𝒞 𝒱} : Occurs x M ↔ x ∈ fv M := Iff.rfl

/-- Variable freshness predicate $x \# M$, holding when `x` does not belong to `fv M`. -/
def Fresh (x : 𝒱) (M : Term 𝒞 𝒱) : Prop := x ∉ fv M

/-- Definitional unfolding of `Fresh`. -/
lemma fresh_def (x : 𝒱) (M : Term 𝒞 𝒱) : Fresh x M ↔ x ∉ fv M := Iff.rfl

@[simp, grind =] lemma fresh_iff {x : 𝒱} {M : Term 𝒞 𝒱} : Fresh x M ↔ x ∉ fv M := Iff.rfl

/-- Point update $(\sigma, x := M)$ of a simultaneous substitution $\sigma$. -/
def updateSub (σ : Sub 𝒞 𝒱) (x : 𝒱) (M : Term 𝒞 𝒱) : Sub 𝒞 𝒱 :=
  fun y ↦ if Encodable.encode y == Encodable.encode x then M else σ y

/-- Pointwise evaluation formula for `updateSub`. -/
lemma updateSub_apply (σ : Sub 𝒞 𝒱) (x : 𝒱) (M : Term 𝒞 𝒱) (y : 𝒱) :
    updateSub σ x M y = if Encodable.encode y == Encodable.encode x then M else σ y := rfl

@[simp, grind =]
lemma updateSub_self (σ : Sub 𝒞 𝒱) (x : 𝒱) (M : Term 𝒞 𝒱) : updateSub σ x M x = M := by
  simp [updateSub]

@[simp, grind =]
lemma updateSub_of_ne (σ : Sub 𝒞 𝒱) {x y : 𝒱} (M : Term 𝒞 𝒱) (h : y ≠ x) :
    updateSub σ x M y = σ y := by simp [updateSub, Encodable.encode_inj, h]

@[simp, grind =]
lemma updateSub_idSub_self (x : 𝒱) : updateSub (idSub (𝒞 := 𝒞)) x (.var x) = idSub := by
  funext y; by_cases h : y = x <;> simp [h]

/-- Freshness of `x` with respect to a substitution restriction $x \#_\downharpoonright (\sigma,
xs)$. -/
def FreshRes (x : 𝒱) (r : Res 𝒞 𝒱) : Prop := ∀ y ∈ r.2, Fresh x (r.1 y)

/-- Definitional unfolding of `FreshRes`. -/
lemma freshRes_def (x : 𝒱) (r : Res 𝒞 𝒱) : FreshRes x r ↔ ∀ y ∈ r.2, Fresh x (r.1 y) := Iff.rfl

@[simp, grind =]
lemma freshRes_iff {x : 𝒱} {r : Res 𝒞 𝒱} : FreshRes x r ↔ ∀ y ∈ r.2, x ∉ fv (r.1 y) := by
  simp [FreshRes]

/-- Updating a renaming at `x` with `Term.var y` yields a renaming. -/
theorem isRenaming_updateSub_var {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) (x y : 𝒱) :
    IsRenaming (updateSub ρ x (.var y)) := by
  intro z; by_cases hz : z = x <;> simp [hz, hρ z]

/-- Updating the identity substitution at `x` with `Term.var y` yields a renaming. -/
theorem isRenaming_updateSub_idSub {x y : 𝒱} :
    IsRenaming (updateSub (idSub (𝒞 := 𝒞)) x (.var y)) :=
  isRenaming_updateSub_var isRenaming_idSub x y

end Encodable

/-! ### Constructive Minimum Fresh Name Selection (`chiPrime` and `chi`) -/

private lemma le_foldr_max_of_mem : ∀ {ns : List ℕ} {m : ℕ}, m ∈ ns → m ≤ ns.foldr max 0
  | [], _, hm => nomatch hm
  | a :: l, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hl
    · exact Nat.le_max_left _ (l.foldr max 0)
    · exact Nat.le_trans (le_foldr_max_of_mem hl) (Nat.le_max_right a (l.foldr max 0))

private lemma find_range_spec (p : ℕ → Bool) :
    ∀ K n, (List.range K).find? p = some n → p n = true ∧ ∀ m < n, p m = false
  | 0, _, h => by simp at h
  | K + 1, n, h => by
    rw [List.range_succ, List.find?_append] at h
    cases hK : (List.range K).find? p with
    | some k =>
      rw [hK] at h; injection h with hk; subst hk
      exact find_range_spec p K k hK
    | none =>
      rw [hK] at h; simp only [Option.none_or, List.find?_cons, List.find?_nil] at h
      split at h
      · next hpK =>
        injection h with hk; subst hk
        refine ⟨hpK, fun m hm ↦ Bool.eq_false_iff.mpr ?_⟩
        exact List.find?_eq_none.mp hK m (List.mem_range.mpr hm)
      · cases h

section Denumerable

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Selects `Denumerable.ofNat 𝒱 n₀` for the minimum natural number `n₀` whose decoded variable
does not belong to `xs`. -/
def chiPrime (xs : List 𝒱) : 𝒱 :=
  let bound := (xs.map Encodable.encode).foldr max 0 + 1
  Denumerable.ofNat 𝒱
    (((List.range (bound + 1)).find?
      (fun n ↦ !(xs.any (fun y ↦ Encodable.encode y == n)))).getD bound)

private lemma not_any_encode_iff (xs : List 𝒱) (n : ℕ) :
    (!(xs.any (fun y ↦ Encodable.encode y == n))) = true ↔ Denumerable.ofNat 𝒱 n ∉ xs := by
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true, beq_eq_false_iff_ne]
  constructor
  · intro h hmem
    exact h _ hmem (Denumerable.encode_ofNat n)
  · intro h y hy heq
    apply h
    rw [← heq, Denumerable.ofNat_encode]
    exact hy

private lemma chiPrime_index_spec (xs : List 𝒱) :
    ∃ n₀, chiPrime xs = Denumerable.ofNat 𝒱 n₀ ∧ Denumerable.ofNat 𝒱 n₀ ∉ xs ∧
      ∀ m < n₀, Denumerable.ofNat 𝒱 m ∈ xs := by
  let bound := (xs.map Encodable.encode).foldr max 0 + 1
  let p : ℕ → Bool := fun n ↦ !(xs.any (fun y ↦ Encodable.encode y == n))
  have hp_bound : p bound = true := by
    rw [not_any_encode_iff]
    intro hmem
    have hle := le_foldr_max_of_mem (List.mem_map_of_mem (f := Encodable.encode) hmem)
    rw [Denumerable.encode_ofNat] at hle
    omega
  cases hfind : (List.range (bound + 1)).find? p with
  | none =>
    exfalso
    exact List.find?_eq_none.mp hfind bound (List.mem_range.mpr (Nat.lt_succ_self bound)) hp_bound
  | some n₀ =>
    obtain ⟨hpn₀, hmin⟩ := find_range_spec p (bound + 1) n₀ hfind
    refine ⟨n₀, ?_, (not_any_encode_iff xs n₀).mp hpn₀, fun m hm ↦ ?_⟩
    · simp only [chiPrime, bound, p, hfind, Option.getD_some]
    · by_contra hnot
      have hpm : p m = true := (not_any_encode_iff xs m).mpr hnot
      have hfalse := hmin m hm
      rw [hpm] at hfalse; cases hfalse

/-- The variable selected by `chiPrime xs` never occurs in `xs`. -/
theorem chiPrime_not_mem (xs : List 𝒱) : chiPrime xs ∉ xs := by
  obtain ⟨n₀, heq, hnot, _⟩ := chiPrime_index_spec xs
  rwa [heq]

/-- `chiPrime` depends only on the underlying set of elements of `xs`, independent of multiplicity
or list order. -/
theorem chiPrime_congr {xs₁ xs₂ : List 𝒱} (h : ∀ z, z ∈ xs₁ ↔ z ∈ xs₂) :
    chiPrime xs₁ = chiPrime xs₂ := by
  obtain ⟨n₁, heq₁, hnot₁, hmin₁⟩ := chiPrime_index_spec xs₁
  obtain ⟨n₂, heq₂, hnot₂, hmin₂⟩ := chiPrime_index_spec xs₂
  rw [heq₁, heq₂]
  rcases Nat.lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd ((h _).mpr (hmin₂ n₁ hlt)) hnot₁
  · rfl
  · exact absurd ((h _).mp (hmin₁ n₂ hgt)) hnot₂

/-- Selects a fresh variable name for the image of a substitution restriction `r = (σ, xs)`. -/
def chi (r : Res 𝒞 𝒱) : 𝒱 := chiPrime (r.2.flatMap (fun y ↦ fv (r.1 y)))

/-- The variable `chi (σ, xs)` is fresh for `σ y` for every variable `y ∈ xs`. -/
theorem chi_freshRes (σ : Sub 𝒞 𝒱) (xs : List 𝒱) : FreshRes (chi (σ, xs)) (σ, xs) := by
  rw [freshRes_iff]
  intro y hy hmem
  exact chiPrime_not_mem _ (List.mem_flatMap.mpr ⟨y, hy, hmem⟩)

/-- Direct non-membership form of `chi_freshRes`. -/
lemma chi_not_mem_fv {σ : Sub 𝒞 𝒱} {xs : List 𝒱} {y : 𝒱} (hy : y ∈ xs) :
    chi (σ, xs) ∉ fv (σ y) :=
  (freshRes_iff.mp (chi_freshRes σ xs)) y hy

/-- `chi` depends only on the set of free variables occurring in the restricted image. -/
theorem chi_congr {σ₁ σ₂ : Sub 𝒞 𝒱} {xs₁ xs₂ : List 𝒱}
    (h : ∀ w, (∃ y ∈ xs₁, w ∈ fv (σ₁ y)) ↔ (∃ y ∈ xs₂, w ∈ fv (σ₂ y))) :
    chi (σ₁, xs₁) = chi (σ₂, xs₂) :=
  chiPrime_congr fun w ↦ by simp [List.mem_flatMap, h]

/-! ### Stoughton's Simultaneous and Unary Substitution -/

/-- Stoughton's simultaneous capture-avoiding substitution $M \bullet \sigma$. -/
def sub : Term 𝒞 𝒱 → Sub 𝒞 𝒱 → Term 𝒞 𝒱
  | .const k, _ => .const k
  | .var x, σ => σ x
  | .app M N, σ => .app (sub M σ) (sub N σ)
  | .lam x A M, σ =>
      let y := chi (σ, removeVar x (fv M))
      .lam y (sub A σ) (sub M (updateSub σ x (.var y)))
  | .pi x A B, σ =>
      let y := chi (σ, removeVar x (fv B))
      .pi y (sub A σ) (sub B (updateSub σ x (.var y)))

@[simp, grind =] lemma sub_const (k : 𝒞) (σ : Sub 𝒞 𝒱) : sub (.const k) σ = .const k := rfl
@[simp, grind =] lemma sub_var (x : 𝒱) (σ : Sub 𝒞 𝒱) : sub (.var x) σ = σ x := rfl

@[simp, grind =]
lemma sub_app (M N : Term 𝒞 𝒱) (σ : Sub 𝒞 𝒱) : sub (.app M N) σ = .app (sub M σ) (sub N σ) := rfl

/-- Unfolding formula for simultaneous substitution on a $\lambda$-abstraction. -/
lemma sub_lam (x : 𝒱) (A M : Term 𝒞 𝒱) (σ : Sub 𝒞 𝒱) :
    sub (.lam x A M) σ =
      let y := chi (σ, removeVar x (fv M))
      .lam y (sub A σ) (sub M (updateSub σ x (.var y))) := rfl

/-- Unfolding formula for simultaneous substitution on a $\Pi$-type. -/
lemma sub_pi (x : 𝒱) (A B : Term 𝒞 𝒱) (σ : Sub 𝒞 𝒱) :
    sub (.pi x A B) σ =
      let y := chi (σ, removeVar x (fv B))
      .pi y (sub A σ) (sub B (updateSub σ x (.var y))) := rfl

/-- Unary substitution $M[x := N]$, defined as $M \bullet (\iota, x := N)$. -/
def unarySub (M : Term 𝒞 𝒱) (x : 𝒱) (N : Term 𝒞 𝒱) : Term 𝒞 𝒱 := sub M (updateSub idSub x N)

/-- Definitional unfolding of `unarySub`. -/
lemma unarySub_def (M : Term 𝒞 𝒱) (x : 𝒱) (N : Term 𝒞 𝒱) :
    unarySub M x N = sub M (updateSub idSub x N) := rfl

@[simp, grind =]
lemma unarySub_const (k : 𝒞) (x : 𝒱) (N : Term 𝒞 𝒱) : unarySub (.const k) x N = .const k := rfl

@[simp, grind =]
lemma unarySub_var_self (x : 𝒱) (N : Term 𝒞 𝒱) : unarySub (.var x) x N = N := by simp [unarySub]

@[simp, grind =]
lemma unarySub_var_of_ne {x y : 𝒱} (N : Term 𝒞 𝒱) (h : y ≠ x) :
    unarySub (.var y) x N = .var y := by simp [unarySub, h]

@[simp, grind =]
lemma unarySub_app (M₁ M₂ : Term 𝒞 𝒱) (x : 𝒱) (N : Term 𝒞 𝒱) :
    unarySub (.app M₁ M₂) x N = .app (unarySub M₁ x N) (unarySub M₂ x N) := rfl

private lemma binder_congr_fv_aux {M : Term 𝒞 𝒱} {σ₁ σ₂ : Sub 𝒞 𝒱} (x : 𝒱)
    (h : ∀ u ∈ removeVar x (fv M), σ₁ u = σ₂ u)
    (ihM : ∀ {τ₁ τ₂ : Sub 𝒞 𝒱}, (∀ u ∈ fv M, τ₁ u = τ₂ u) → sub M τ₁ = sub M τ₂) :
    chi (σ₁, removeVar x (fv M)) = chi (σ₂, removeVar x (fv M)) ∧
      ∀ y, sub M (updateSub σ₁ x (.var y)) = sub M (updateSub σ₂ x (.var y)) := by
  refine ⟨chi_congr fun w ↦ ⟨fun ⟨u, hu, hw⟩ ↦ ⟨u, hu, h u hu ▸ hw⟩,
    fun ⟨u, hu, hw⟩ ↦ ⟨u, hu, (h u hu).symm ▸ hw⟩⟩, fun y ↦ ihM fun u hu ↦ ?_⟩
  by_cases hux : u = x
  · subst hux; simp
  · simp [hux, h u (mem_removeVar_iff.mpr ⟨hu, hux⟩)]

/-- Simultaneous substitution on `M` depends only on the values of `σ` on `fv M`. -/
theorem sub_congr_fv {M : Term 𝒞 𝒱} {σ₁ σ₂ : Sub 𝒞 𝒱} (h : ∀ x ∈ fv M, σ₁ x = σ₂ x) :
    sub M σ₁ = sub M σ₂ := by
  induction M generalizing σ₁ σ₂ with
  | const _ => rfl
  | var x => exact h x (by simp)
  | app M N ihM ihN =>
    simp [ihM fun u hu ↦ h u (by simp [hu]), ihN fun u hu ↦ h u (by simp [hu])]
  | lam x A M ihA ihM =>
    obtain ⟨hchi, hbody⟩ := binder_congr_fv_aux x (fun u hu ↦ h u (List.mem_append_right _ hu)) ihM
    dsimp only [sub_lam]
    rw [hchi, ihA fun u hu ↦ h u (List.mem_append_left _ hu), hbody]
  | pi x A B ihA ihB =>
    obtain ⟨hchi, hbody⟩ := binder_congr_fv_aux x (fun u hu ↦ h u (List.mem_append_right _ hu)) ihB
    dsimp only [sub_pi]
    rw [hchi, ihA fun u hu ↦ h u (List.mem_append_left _ hu), hbody]

private lemma binder_fv_sub_aux {M : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} {x y z : 𝒱}
    (hy : FreshRes y (σ, removeVar x (fv M)))
    (ihM : ∀ (τ : Sub 𝒞 𝒱) (w : 𝒱), w ∈ fv (sub M τ) ↔ ∃ u ∈ fv M, w ∈ fv (τ u)) :
    z ∈ removeVar y (fv (sub M (updateSub σ x (.var y)))) ↔
      ∃ u ∈ removeVar x (fv M), z ∈ fv (σ u) := by
  rw [mem_removeVar_iff, ihM]
  constructor
  · rintro ⟨⟨u, hu, hz⟩, hzy⟩
    by_cases hux : u = x
    · subst hux; simp only [updateSub_self, fv_var, List.mem_singleton] at hz
      exact absurd hz hzy
    · exact ⟨u, mem_removeVar_iff.mpr ⟨hu, hux⟩, by simpa [hux] using hz⟩
  · rintro ⟨u, hu, hz⟩
    have ⟨huM, hux⟩ := mem_removeVar_iff.mp hu
    refine ⟨⟨u, huM, by simpa [hux] using hz⟩, ?_⟩
    rintro rfl
    exact (freshRes_iff.mp hy) u hu hz

/-- Free variables of $M \bullet \sigma$ are precisely those occurring free in $\sigma x$ for some
free variable $x \in \mathrm{fv}(M)$. -/
theorem mem_fv_sub_iff {M : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} {z : 𝒱} :
    z ∈ fv (sub M σ) ↔ ∃ x ∈ fv M, z ∈ fv (σ x) := by
  induction M generalizing σ z with
  | const _ => simp
  | var _ => simp
  | app M N ihM ihN =>
    simp only [sub_app, fv_app, List.mem_append, ihM, ihN]
    exact ⟨fun h ↦ h.elim (fun ⟨x, hx, hz⟩ ↦ ⟨x, Or.inl hx, hz⟩)
      (fun ⟨x, hx, hz⟩ ↦ ⟨x, Or.inr hx, hz⟩),
      fun ⟨x, hx, hz⟩ ↦ hx.elim (fun hL ↦ Or.inl ⟨x, hL, hz⟩) (fun hR ↦ Or.inr ⟨x, hR, hz⟩)⟩
  | lam x A M ihA ihM =>
    simp only [sub_lam, fv_lam, List.mem_append, ihA]
    rw [binder_fv_sub_aux (chi_freshRes σ (removeVar x (fv M))) (fun τ w ↦ ihM (σ := τ) (z := w))]
    exact ⟨fun h ↦ h.elim (fun ⟨u, hu, hz⟩ ↦ ⟨u, Or.inl hu, hz⟩)
      (fun ⟨u, hu, hz⟩ ↦ ⟨u, Or.inr hu, hz⟩),
      fun ⟨u, hu, hz⟩ ↦ hu.elim (fun hL ↦ Or.inl ⟨u, hL, hz⟩) (fun hR ↦ Or.inr ⟨u, hR, hz⟩)⟩
  | pi x A B ihA ihB =>
    simp only [sub_pi, fv_pi, List.mem_append, ihA]
    rw [binder_fv_sub_aux (chi_freshRes σ (removeVar x (fv B))) (fun τ w ↦ ihB (σ := τ) (z := w))]
    exact ⟨fun h ↦ h.elim (fun ⟨u, hu, hz⟩ ↦ ⟨u, Or.inl hu, hz⟩)
      (fun ⟨u, hu, hz⟩ ↦ ⟨u, Or.inr hu, hz⟩),
      fun ⟨u, hu, hz⟩ ↦ hu.elim (fun hL ↦ Or.inl ⟨u, hL, hz⟩) (fun hR ↦ Or.inr ⟨u, hR, hz⟩)⟩

private lemma binder_sub_sub_aux {M : Term 𝒞 𝒱} (x : 𝒱) (σ τ : Sub 𝒞 𝒱)
    (ihM : ∀ (σ' τ' : Sub 𝒞 𝒱), sub (sub M σ') τ' = sub M (fun u ↦ sub (σ' u) τ')) :
    let y := chi (σ, removeVar x (fv M))
    let z₁ := chi (τ, removeVar y (fv (sub M (updateSub σ x (.var y)))))
    let ρ : Sub 𝒞 𝒱 := fun u ↦ sub (σ u) τ
    let z₂ := chi (ρ, removeVar x (fv M))
    z₁ = z₂ ∧
      sub (sub M (updateSub σ x (.var y))) (updateSub τ y (.var z₂)) =
        sub M (updateSub ρ x (.var z₂)) := by
  intro y z₁ ρ z₂
  have hfv : ∀ v, v ∈ removeVar y (fv (sub M (updateSub σ x (.var y)))) ↔
      ∃ u ∈ removeVar x (fv M), v ∈ fv (σ u) :=
    fun _ ↦ binder_fv_sub_aux (chi_freshRes σ (removeVar x (fv M)))
      (fun τ' w ↦ mem_fv_sub_iff (M := M) (σ := τ') (z := w))
  have hz : z₁ = z₂ := by
    apply chi_congr
    intro w
    simp only [hfv, ρ, mem_fv_sub_iff]
    exact ⟨fun ⟨v, ⟨u, hu, hv⟩, hw⟩ ↦ ⟨u, hu, v, hv, hw⟩,
      fun ⟨u, hu, v, hv, hw⟩ ↦ ⟨v, ⟨u, hu, hv⟩, hw⟩⟩
  refine ⟨hz, ?_⟩
  rw [ihM]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · simp only [updateSub_of_ne _ _ hux, ρ]
    apply sub_congr_fv
    intro v hv
    have hvy : v ≠ y := fun h ↦ chi_not_mem_fv (mem_removeVar_iff.mpr ⟨hu, hux⟩) (h ▸ hv)
    simp [hvy]

/-- Composition law for Stoughton simultaneous substitutions:
$(M \bullet \sigma) \bullet \tau = M \bullet (\lambda x.\, \sigma x \bullet \tau)$. -/
theorem sub_sub (M : Term 𝒞 𝒱) (σ τ : Sub 𝒞 𝒱) :
    sub (sub M σ) τ = sub M (fun x ↦ sub (σ x) τ) := by
  induction M generalizing σ τ with
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN => simp [ihM, ihN]
  | lam x A M ihA ihM =>
    simp only [sub_lam]
    obtain ⟨hz, hbody⟩ := binder_sub_sub_aux x σ τ ihM
    rw [ihA, hz, hbody]
  | pi x A B ihA ihB =>
    simp only [sub_pi]
    obtain ⟨hz, hbody⟩ := binder_sub_sub_aux x σ τ ihB
    rw [ihA, hz, hbody]

/-- Factorization of updated simultaneous substitution through unary substitution:
$M \bullet (\sigma, x := N \bullet \sigma) = (M \bullet (\iota, x := N)) \bullet \sigma$. -/
theorem factorize_upd {M N : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} {x : 𝒱} :
    sub M (updateSub σ x (sub N σ)) = sub (sub M (updateSub idSub x N)) σ := by
  rw [sub_sub]
  apply sub_congr_fv
  intro u _; by_cases hux : u = x <;> simp [hux]

/-- Pushing a simultaneous substitution `σ` inside a unary substitution `unarySub M x N`. -/
lemma sub_unarySub (M N : Term 𝒞 𝒱) (x : 𝒱) (σ : Sub 𝒞 𝒱) :
    sub (unarySub M x N) σ = sub M (updateSub σ x (sub N σ)) := factorize_upd.symm

/-- Expansion of an updated simultaneous substitution via a fresh intermediate variable `z`:
if `z ∉ removeVar x (fv M)`, then $M \bullet (\sigma, x := N) = M[x := \mathsf{v}\ z] \bullet
(\sigma, z := N)$. -/
theorem expand_upd {x z : 𝒱} {M N : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} (hz : z ∉ removeVar x (fv M)) :
    sub M (updateSub σ x N) = sub (unarySub M x (.var z)) (updateSub σ z N) := by
  rw [unarySub_def, sub_sub]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · have huz : u ≠ z := fun h ↦ hz (mem_removeVar_iff.mpr ⟨h ▸ hu, h ▸ hux⟩)
    simp [hux, huz]

/-- Substituting `Term.var x` for `x` in `M` equals applying the identity substitution `idSub`. -/
lemma unarySub_self_var_sub (M : Term 𝒞 𝒱) (x : 𝒱) : unarySub M x (.var x) = sub M idSub := by
  simp [unarySub_def]

/-- Applying `idSub` is idempotent under Stoughton's substitution. -/
@[simp]
theorem sub_idSub_idem (M : Term 𝒞 𝒱) : sub (sub M idSub) idSub = sub M idSub := by
  rw [sub_sub]; rfl

/-- Renaming a term preserves its node count `termSize`. -/
theorem termSize_sub_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) :
    termSize (sub M ρ) = termSize M := by
  induction M generalizing ρ with
  | const _ => rfl
  | var x => obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ x; simp [hy]
  | app _ _ ihM ihN => simp [ihM hρ, ihN hρ]
  | lam _ _ _ ihA ihM => rw [sub_lam]; simp [ihA hρ, ihM (isRenaming_updateSub_var hρ _ _)]
  | pi _ _ _ ihA ihB => rw [sub_pi]; simp [ihA hρ, ihB (isRenaming_updateSub_var hρ _ _)]

/-- Commutation of a renaming `ρ` with unary substitution when `w` is fresh for `ρ` on
`removeVar x (fv M)`. -/
theorem sub_unarySub_of_isRenaming {M N : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} {x w : 𝒱}
    (hρ : IsRenaming ρ) (hw : ∀ u ∈ removeVar x (fv M), w ∉ fv (ρ u)) :
    unarySub (sub M (updateSub ρ x (.var w))) w (sub N ρ) = sub (unarySub M x N) ρ := by
  rw [unarySub_def, sub_sub, sub_unarySub]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · obtain ⟨v, hv⟩ := isRenaming_iff_exists_var.mp hρ u
    have hvw : v ≠ w := fun h ↦ hw u (mem_removeVar_iff.mpr ⟨hu, hux⟩) (by simp [hv, h])
    simp [hux, hv, hvw]

/-! ### Alpha-Conversion -/

/-- Structural $\alpha$-conversion $M \sim_\alpha N$ on PTS $\lambda$-terms, equating binder bodies
after substituting a common fresh variable name. -/
inductive AlphaConv : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop
  /-- Every constant is $\alpha$-convertible to itself. -/
  | const (k : 𝒞) : AlphaConv (.const k) (.const k)
  /-- Every variable is $\alpha$-convertible to itself. -/
  | var (x : 𝒱) : AlphaConv (.var x) (.var x)
  /-- Congruence of $\alpha$-conversion under application. -/
  | app {M M' N N' : Term 𝒞 𝒱} :
      AlphaConv M M' → AlphaConv N N' → AlphaConv (.app M N) (.app M' N')
  /-- $\alpha$-conversion of $\lambda$-abstractions via a common fresh variable `y`. -/
  | lam {x x' : 𝒱} {A A' M M' : Term 𝒞 𝒱} (y : 𝒱) :
      AlphaConv A A' → y ∉ removeVar x (fv M) → y ∉ removeVar x' (fv M') →
      unarySub M x (.var y) = unarySub M' x' (.var y) →
      AlphaConv (.lam x A M) (.lam x' A' M')
  /-- $\alpha$-conversion of $\Pi$-types via a common fresh variable `y`. -/
  | pi {x x' : 𝒱} {A A' B B' : Term 𝒞 𝒱} (y : 𝒱) :
      AlphaConv A A' → y ∉ removeVar x (fv B) → y ∉ removeVar x' (fv B') →
      unarySub B x (.var y) = unarySub B' x' (.var y) →
      AlphaConv (.pi x A B) (.pi x' A' B')

@[simp, grind =]
theorem alphaConv_const_iff {k : 𝒞} {N : Term 𝒞 𝒱} : AlphaConv (.const k) N ↔ N = .const k :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .const k⟩

@[simp, grind =]
theorem alphaConv_var_iff {x : 𝒱} {N : Term 𝒞 𝒱} : AlphaConv (.var x) N ↔ N = .var x :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .var x⟩

/-- Inversion of $\alpha$-conversion for an application on the left. -/
theorem alphaConv_app_iff {M N P : Term 𝒞 𝒱} :
    AlphaConv (.app M N) P ↔ ∃ M' N', P = .app M' N' ∧ AlphaConv M M' ∧ AlphaConv N N' :=
  ⟨fun h ↦ by cases h with | app hM hN => exact ⟨_, _, rfl, hM, hN⟩,
    fun ⟨_, _, hP, hM, hN⟩ ↦ hP ▸ .app hM hN⟩

/-- Inversion of $\alpha$-conversion for a $\lambda$-abstraction on the left. -/
theorem alphaConv_lam_iff {x : 𝒱} {A M P : Term 𝒞 𝒱} :
    AlphaConv (.lam x A M) P ↔
      ∃ x' A' M' y, P = .lam x' A' M' ∧ AlphaConv A A' ∧
        y ∉ removeVar x (fv M) ∧ y ∉ removeVar x' (fv M') ∧
        unarySub M x (.var y) = unarySub M' x' (.var y) :=
  ⟨fun h ↦ by cases h with | lam y hA hy hy' heq => exact ⟨_, _, _, y, rfl, hA, hy, hy', heq⟩,
    fun ⟨_, _, _, y, hP, hA, hy, hy', heq⟩ ↦ hP ▸ .lam y hA hy hy' heq⟩

/-- Inversion of $\alpha$-conversion for a $\Pi$-type on the left. -/
theorem alphaConv_pi_iff {x : 𝒱} {A B P : Term 𝒞 𝒱} :
    AlphaConv (.pi x A B) P ↔
      ∃ x' A' B' y, P = .pi x' A' B' ∧ AlphaConv A A' ∧
        y ∉ removeVar x (fv B) ∧ y ∉ removeVar x' (fv B') ∧
        unarySub B x (.var y) = unarySub B' x' (.var y) :=
  ⟨fun h ↦ by cases h with | pi y hA hy hy' heq => exact ⟨_, _, _, y, rfl, hA, hy, hy', heq⟩,
    fun ⟨_, _, _, y, hP, hA, hy, hy', heq⟩ ↦ hP ▸ .pi y hA hy hy' heq⟩

private lemma sub_updateSub_eq_of_alphaConv_binder {x x' y : 𝒱} {M M' : Term 𝒞 𝒱}
    (hy : y ∉ removeVar x (fv M)) (hy' : y ∉ removeVar x' (fv M'))
    (heq : unarySub M x (.var y) = unarySub M' x' (.var y)) (σ : Sub 𝒞 𝒱) (W : Term 𝒞 𝒱) :
    sub M (updateSub σ x W) = sub M' (updateSub σ x' W) := by
  rw [expand_upd hy, heq, ← expand_upd hy']

/-- If `M` and `M'` become syntactically equal upon replacing `x` and `x'` with a common fresh
variable `y`, then `unarySub M x W = unarySub M' x' W` for every term `W`. -/
theorem unarySub_eq_of_alphaConv_binder {x x' y : 𝒱} {M M' : Term 𝒞 𝒱}
    (hy : y ∉ removeVar x (fv M)) (hy' : y ∉ removeVar x' (fv M'))
    (heq : unarySub M x (.var y) = unarySub M' x' (.var y)) (W : Term 𝒞 𝒱) :
    unarySub M x W = unarySub M' x' W :=
  sub_updateSub_eq_of_alphaConv_binder hy hy' heq idSub W

private lemma mem_removeVar_iff_of_eq_unarySub {x x' y : 𝒱} {M M' : Term 𝒞 𝒱}
    (hy : y ∉ removeVar x (fv M)) (hy' : y ∉ removeVar x' (fv M'))
    (heq : unarySub M x (.var y) = unarySub M' x' (.var y)) (z : 𝒱) :
    z ∈ removeVar x (fv M) ↔ z ∈ removeVar x' (fv M') := by
  have aux : ∀ {x₁ x₂ : 𝒱} {P₁ P₂ : Term 𝒞 𝒱},
      (∀ W, unarySub P₁ x₁ W = unarySub P₂ x₂ W) →
        z ∈ removeVar x₁ (fv P₁) → z ∈ removeVar x₂ (fv P₂) := by
    intro x₁ x₂ P₁ P₂ hW hz
    have hwz : z ≠ chiPrime [z] := fun h ↦ chiPrime_not_mem [z] (by simp [← h])
    have ⟨hzP₁, hzx₁⟩ := mem_removeVar_iff.mp hz
    have hmem : z ∈ fv (unarySub P₁ x₁ (.var (chiPrime [z]))) := by
      rw [unarySub_def, mem_fv_sub_iff]; exact ⟨z, hzP₁, by simp [hzx₁]⟩
    rw [hW (.var (chiPrime [z])), unarySub_def, mem_fv_sub_iff] at hmem
    rcases hmem with ⟨u, huP₂, hzu⟩
    by_cases hux₂ : u = x₂
    · subst hux₂; simp only [updateSub_self, fv_var, List.mem_singleton] at hzu
      exact absurd hzu hwz
    · simp only [updateSub_of_ne _ _ hux₂, idSub_apply, fv_var, List.mem_singleton] at hzu
      exact mem_removeVar_iff.mpr ⟨hzu ▸ huP₂, hzu ▸ hux₂⟩
  exact ⟨aux (unarySub_eq_of_alphaConv_binder hy hy' heq),
    aux fun W ↦ (unarySub_eq_of_alphaConv_binder hy hy' heq W).symm⟩

/-- $\alpha$-convertible terms have identical sets of free variables. -/
theorem mem_fv_iff_of_alphaConv {M N : Term 𝒞 𝒱} (h : AlphaConv M N) {z : 𝒱} :
    z ∈ fv M ↔ z ∈ fv N := by
  induction h generalizing z with
  | const _ => rfl
  | var _ => rfl
  | app _ _ ihM ihN => simp [ihM, ihN]
  | lam _ _ hy hy' heq ihA => simp [ihA, mem_removeVar_iff_of_eq_unarySub hy hy' heq z]
  | pi _ _ hy hy' heq ihA => simp [ihA, mem_removeVar_iff_of_eq_unarySub hy hy' heq z]

/-- Stoughton's substitution turns any two $\alpha$-convertible terms syntactically equal under
every simultaneous substitution $\sigma$. -/
theorem sub_eq_of_alphaConv {M M' : Term 𝒞 𝒱} (h : AlphaConv M M') (σ : Sub 𝒞 𝒱) :
    sub M σ = sub M' σ := by
  induction h generalizing σ with
  | const _ => rfl
  | var _ => rfl
  | app _ _ ihM ihN => simp [ihM σ, ihN σ]
  | @lam x x' _ _ D D' _ _ hy hy' heq ihA =>
    simp only [sub_lam]
    have hchi : chi (σ, removeVar x (fv D)) = chi (σ, removeVar x' (fv D')) :=
      chi_congr fun w ↦ by simp [mem_removeVar_iff_of_eq_unarySub hy hy' heq]
    rw [ihA σ, hchi, sub_updateSub_eq_of_alphaConv_binder hy hy' heq]
  | @pi x x' _ _ B B' _ _ hy hy' heq ihA =>
    simp only [sub_pi]
    have hchi : chi (σ, removeVar x (fv B)) = chi (σ, removeVar x' (fv B')) :=
      chi_congr fun w ↦ by simp [mem_removeVar_iff_of_eq_unarySub hy hy' heq]
    rw [ihA σ, hchi, sub_updateSub_eq_of_alphaConv_binder hy hy' heq]

/-- $\alpha$-conversion is reflexive. -/
theorem AlphaConv.refl (M : Term 𝒞 𝒱) : AlphaConv M M := by
  induction M with
  | const k => exact .const k
  | var x => exact .var x
  | app _ _ ihM ihN => exact .app ihM ihN
  | lam x _ M ihA _ =>
    have hy := chiPrime_not_mem (removeVar x (fv M))
    exact .lam (chiPrime (removeVar x (fv M))) ihA hy hy rfl
  | pi x _ B ihA _ =>
    have hy := chiPrime_not_mem (removeVar x (fv B))
    exact .pi (chiPrime (removeVar x (fv B))) ihA hy hy rfl

/-- $\alpha$-conversion is symmetric. -/
theorem AlphaConv.symm {M N : Term 𝒞 𝒱} (h : AlphaConv M N) : AlphaConv N M := by
  induction h with
  | const k => exact .const k
  | var x => exact .var x
  | app _ _ ihM ihN => exact .app ihM ihN
  | lam y _ hy hy' heq ihA => exact .lam y ihA hy' hy heq.symm
  | pi y _ hy hy' heq ihA => exact .pi y ihA hy' hy heq.symm

/-- $\alpha$-conversion is transitive. -/
theorem AlphaConv.trans {M N P : Term 𝒞 𝒱} (h₁ : AlphaConv M N) (h₂ : AlphaConv N P) :
    AlphaConv M P := by
  induction h₁ generalizing P with
  | const _ => exact h₂
  | var _ => exact h₂
  | app _ _ ihM ihN =>
    rcases alphaConv_app_iff.mp h₂ with ⟨_, _, rfl, hM₂, hN₂⟩
    exact .app (ihM hM₂) (ihN hN₂)
  | @lam x _ _ _ M _ _ _ hy₁ hy₁' heq₁ ihA =>
    rcases alphaConv_lam_iff.mp h₂ with ⟨x'', _, M'', _, rfl, hA₂, hy₂', hy₂'', heq₂⟩
    let y := chiPrime (removeVar x (fv M) ++ removeVar x'' (fv M''))
    have hnot := chiPrime_not_mem (removeVar x (fv M) ++ removeVar x'' (fv M''))
    exact .lam y (ihA hA₂) (fun h ↦ hnot (List.mem_append_left _ h))
      (fun h ↦ hnot (List.mem_append_right _ h))
      ((unarySub_eq_of_alphaConv_binder hy₁ hy₁' heq₁ (.var y)).trans
        (unarySub_eq_of_alphaConv_binder hy₂' hy₂'' heq₂ (.var y)))
  | @pi x _ _ _ B _ _ _ hy₁ hy₁' heq₁ ihA =>
    rcases alphaConv_pi_iff.mp h₂ with ⟨x'', _, B'', _, rfl, hA₂, hy₂', hy₂'', heq₂⟩
    let y := chiPrime (removeVar x (fv B) ++ removeVar x'' (fv B''))
    have hnot := chiPrime_not_mem (removeVar x (fv B) ++ removeVar x'' (fv B''))
    exact .pi y (ihA hA₂) (fun h ↦ hnot (List.mem_append_left _ h))
      (fun h ↦ hnot (List.mem_append_right _ h))
      ((unarySub_eq_of_alphaConv_binder hy₁ hy₁' heq₁ (.var y)).trans
        (unarySub_eq_of_alphaConv_binder hy₂' hy₂'' heq₂ (.var y)))

/-- $\alpha$-conversion is an equivalence relation on `Term 𝒞 𝒱`. -/
theorem equivalence_alphaConv : Equivalence (AlphaConv (𝒞 := 𝒞) (𝒱 := 𝒱)) :=
  ⟨AlphaConv.refl, AlphaConv.symm, AlphaConv.trans⟩

private lemma binder_idSub_alpha_aux (x : 𝒱) (M : Term 𝒞 𝒱) :
    let w := chi (idSub (𝒞 := 𝒞), removeVar x (fv M))
    let body := sub M (updateSub idSub x (.var w))
    ∃ y, y ∉ removeVar w (fv body) ∧ y ∉ removeVar x (fv M) ∧
      unarySub body w (.var y) = unarySub M x (.var y) := by
  intro w body
  have hw : w ∉ removeVar x (fv M) := fun hm ↦
    chi_not_mem_fv (σ := idSub (𝒞 := 𝒞)) hm (by simp [w])
  let y := chiPrime (removeVar w (fv body) ++ removeVar x (fv M))
  have hnot := chiPrime_not_mem (removeVar w (fv body) ++ removeVar x (fv M))
  refine ⟨y, fun h ↦ hnot (List.mem_append_left _ h),
    fun h ↦ hnot (List.mem_append_right _ h), ?_⟩
  simpa [unarySub_def, body] using (expand_upd (M := M) (N := .var y) (σ := idSub) hw).symm

/-- Applying the identity substitution `idSub` produces a term $\alpha$-convertible to `M`. -/
theorem alphaConv_sub_idSub (M : Term 𝒞 𝒱) : AlphaConv (sub M idSub) M := by
  induction M with
  | const k => exact .const k
  | var x => exact .var x
  | app _ _ ihM ihN => exact .app ihM ihN
  | lam x _ M ihA _ =>
    obtain ⟨y, hy₁, hy₂, heq⟩ := binder_idSub_alpha_aux x M
    exact .lam y ihA hy₁ hy₂ heq
  | pi x _ B ihA _ =>
    obtain ⟨y, hy₁, hy₂, heq⟩ := binder_idSub_alpha_aux x B
    exact .pi y ihA hy₁ hy₂ heq

/-- Two terms are $\alpha$-convertible if and only if they become syntactically identical under the
identity substitution `idSub`. -/
theorem alphaConv_iff_sub_idSub_eq {M N : Term 𝒞 𝒱} :
    AlphaConv M N ↔ sub M idSub = sub N idSub :=
  ⟨fun h ↦ sub_eq_of_alphaConv h idSub,
    fun h ↦ (alphaConv_sub_idSub M).symm.trans (h ▸ alphaConv_sub_idSub N)⟩

/-- If two binder bodies become equal after replacing `x` and `x'` by a common fresh `y`, then `x`
is fresh for `removeVar x' (fv M')` and `M` is $\alpha$-convertible to `M'[x' := v x]`. -/
theorem alphaConv_body_of_eq_unarySub {x x' y : 𝒱} {M M' : Term 𝒞 𝒱}
    (hy : y ∉ removeVar x (fv M)) (hy' : y ∉ removeVar x' (fv M'))
    (heq : unarySub M x (.var y) = unarySub M' x' (.var y)) :
    x ∉ removeVar x' (fv M') ∧ AlphaConv M (unarySub M' x' (.var x)) := by
  have hxnot : x ∉ removeVar x' (fv M') := by
    rw [← mem_removeVar_iff_of_eq_unarySub hy hy' heq]; simp
  have hsub : sub M idSub = unarySub M' x' (.var x) := by
    rw [← unarySub_self_var_sub M x]
    exact unarySub_eq_of_alphaConv_binder hy hy' heq (.var x)
  exact ⟨hxnot, hsub ▸ (alphaConv_sub_idSub M).symm⟩

/-- Congruence of $\alpha$-conversion under $\lambda$-abstraction with the same binder name. -/
theorem AlphaConv.lam_congr {x : 𝒱} {A A' M M' : Term 𝒞 𝒱}
    (hA : AlphaConv A A') (hM : AlphaConv M M') :
    AlphaConv (.lam x A M) (.lam x A' M') := by
  let y := chiPrime (removeVar x (fv M) ++ removeVar x (fv M'))
  have hnot := chiPrime_not_mem (removeVar x (fv M) ++ removeVar x (fv M'))
  exact .lam y hA (fun h ↦ hnot (List.mem_append_left _ h))
    (fun h ↦ hnot (List.mem_append_right _ h))
    (sub_eq_of_alphaConv hM (updateSub idSub x (.var y)))

/-- Congruence of $\alpha$-conversion under $\Pi$-type formation with the same binder name. -/
theorem AlphaConv.pi_congr {x : 𝒱} {A A' B B' : Term 𝒞 𝒱}
    (hA : AlphaConv A A') (hB : AlphaConv B B') :
    AlphaConv (.pi x A B) (.pi x A' B') := by
  let y := chiPrime (removeVar x (fv B) ++ removeVar x (fv B'))
  have hnot := chiPrime_not_mem (removeVar x (fv B) ++ removeVar x (fv B'))
  exact .pi y hA (fun h ↦ hnot (List.mem_append_left _ h))
    (fun h ↦ hnot (List.mem_append_right _ h))
    (sub_eq_of_alphaConv hB (updateSub idSub x (.var y)))

/-- Compatibility of $\alpha$-conversion with Stoughton simultaneous substitution. -/
theorem alphaConv_sub {M M' : Term 𝒞 𝒱} {σ σ' : Sub 𝒞 𝒱}
    (hM : AlphaConv M M') (hσ : ∀ x, AlphaConv (σ x) (σ' x)) :
    AlphaConv (sub M σ) (sub M' σ') := by
  rw [alphaConv_iff_sub_idSub_eq, sub_eq_of_alphaConv hM σ, sub_sub, sub_sub]
  congr 1; funext x
  exact sub_eq_of_alphaConv (hσ x) idSub

/-- Compatibility of $\alpha$-conversion with unary substitution:
if $M \sim_\alpha M'$ and $N \sim_\alpha N'$, then $M[x := N] \sim_\alpha M'[x := N']$. -/
theorem alphaConv_unarySub {M M' N N' : Term 𝒞 𝒱} {x : 𝒱}
    (hM : AlphaConv M M') (hN : AlphaConv N N') :
    AlphaConv (unarySub M x N) (unarySub M' x N') := by
  apply alphaConv_sub hM
  intro y; by_cases hyx : y = x
  · subst hyx; simpa using hN
  · simp [hyx, AlphaConv.refl]

end Denumerable

/-! ### Relational Closure Operators (`Star`, `SymClosure`, `EqClosure`, `CtxClosure`) -/

section Closures

variable {α : Type*}

/-- Reflexive-transitive (head-step) closure of a binary relation `R`. -/
inductive Star (R : α → α → Prop) : α → α → Prop
  /-- Reflexive zero-step reduction. -/
  | refl (M : α) : Star R M M
  /-- Prepending a single `R`-step to a `Star R` sequence. -/
  | step {M N P : α} : R M N → Star R N P → Star R M P

/-- Embedding of a single `R`-step into `Star R`. -/
theorem Star.single {R : α → α → Prop} {M N : α} (h : R M N) : Star R M N := .step h (.refl N)

/-- Transitivity of `Star R`. -/
theorem Star.trans {R : α → α → Prop} {M N P : α} (h₁ : Star R M N) (h₂ : Star R N P) :
    Star R M P := by
  induction h₁ with
  | refl _ => exact h₂
  | step hMN _ ih => exact .step hMN (ih h₂)

/-- Appending a single `R`-step at the end of a `Star R` sequence. -/
theorem Star.tail {R : α → α → Prop} {M N P : α} (h₁ : Star R M N) (h₂ : R N P) : Star R M P :=
  h₁.trans (.single h₂)

/-- Monotonicity of `Star` with respect to relation inclusion. -/
theorem Star.map {R S : α → α → Prop} (hRS : ∀ {x y}, R x y → S x y) {M N : α} (h : Star R M N) :
    Star S M N := by
  induction h with
  | refl M => exact .refl M
  | step hMN _ ih => exact .step (hRS hMN) ih

/-- Equivalence of head-step `Star R` with Mathlib's tail-step `Relation.ReflTransGen R`. -/
theorem star_iff_reflTransGen {R : α → α → Prop} {M N : α} :
    Star R M N ↔ Relation.ReflTransGen R M N := by
  constructor
  · intro h; induction h with
    | refl _ => exact .refl
    | step hMN _ ih => exact .head hMN ih
  · intro h; induction h with
    | refl => exact .refl M
    | tail _ hNP ih => exact ih.tail hNP

/-- Symmetric closure of a binary relation `R`, taking the union of `R` with its converse. -/
def SymClosure (R : α → α → Prop) (M N : α) : Prop := R M N ∨ R N M

/-- Definitional unfolding of `SymClosure`. -/
lemma symClosure_def (R : α → α → Prop) (M N : α) : SymClosure R M N ↔ R M N ∨ R N M := Iff.rfl

@[simp, grind =]
lemma symClosure_iff {R : α → α → Prop} {M N : α} : SymClosure R M N ↔ R M N ∨ R N M := Iff.rfl

/-- Symmetry of `SymClosure R`. -/
theorem SymClosure.symm {R : α → α → Prop} {M N : α} (h : SymClosure R M N) : SymClosure R N M :=
  Or.symm h

/-- Equivalence closure of `R`, defined as `Star (SymClosure R)`. -/
def EqClosure (R : α → α → Prop) : α → α → Prop := Star (SymClosure R)

/-- Definitional unfolding of `EqClosure`. -/
lemma eqClosure_def (R : α → α → Prop) : EqClosure R = Star (SymClosure R) := rfl

/-- Reflexivity of `EqClosure R`. -/
theorem EqClosure.refl {R : α → α → Prop} (M : α) : EqClosure R M M := Star.refl M

/-- Embedding of a single `R`-step into `EqClosure R`. -/
theorem EqClosure.single {R : α → α → Prop} {M N : α} (h : R M N) : EqClosure R M N :=
  Star.single (Or.inl h)

/-- Transitivity of `EqClosure R`. -/
theorem EqClosure.trans {R : α → α → Prop} {M N P : α}
    (h₁ : EqClosure R M N) (h₂ : EqClosure R N P) : EqClosure R M P :=
  Star.trans h₁ h₂

/-- Symmetry of `EqClosure R`. -/
theorem EqClosure.symm {R : α → α → Prop} {M N : α} (h : EqClosure R M N) : EqClosure R N M := by
  induction h with
  | refl M => exact .refl M
  | step hMN _ ih => exact ih.tail (Or.symm hMN)

/-- `EqClosure R` is an equivalence relation for every binary relation `R`. -/
theorem equivalence_eqClosure (R : α → α → Prop) : Equivalence (EqClosure R) :=
  ⟨EqClosure.refl, EqClosure.symm, EqClosure.trans⟩

/-- Equivalence of `EqClosure R` with Mathlib's `Relation.EqvGen R`. -/
theorem eqClosure_iff_eqvGen {R : α → α → Prop} {M N : α} :
    EqClosure R M N ↔ Relation.EqvGen R M N := by
  constructor
  · intro h; induction h with
    | refl x => exact .refl x
    | step hxy _ ih =>
      rcases hxy with hxy | hyx
      · exact .trans _ _ _ (.rel _ _ hxy) ih
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ hyx)) ih
  · intro h; induction h with
    | rel _ _ hxy => exact .single hxy
    | refl x => exact .refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Closures

/-- Contextual (compatible-with-syntax) closure of a binary relation `R` on `Term 𝒞 𝒱`. -/
inductive CtxClosure {𝒞 𝒱 : Type*} (R : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop) :
    Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop
  /-- Root step directly from `R`. -/
  | base {M N : Term 𝒞 𝒱} : R M N → CtxClosure R M N
  /-- Step in the function position of an application. -/
  | app_left {M M' N : Term 𝒞 𝒱} :
      CtxClosure R M M' → CtxClosure R (.app M N) (.app M' N)
  /-- Step in the argument position of an application. -/
  | app_right {M N N' : Term 𝒞 𝒱} :
      CtxClosure R N N' → CtxClosure R (.app M N) (.app M N')
  /-- Step in the domain type of a $\lambda$-abstraction. -/
  | lam_dom {x : 𝒱} {A A' M : Term 𝒞 𝒱} :
      CtxClosure R A A' → CtxClosure R (.lam x A M) (.lam x A' M)
  /-- Step in the body of a $\lambda$-abstraction. -/
  | lam_body {x : 𝒱} {A M M' : Term 𝒞 𝒱} :
      CtxClosure R M M' → CtxClosure R (.lam x A M) (.lam x A M')
  /-- Step in the domain type of a $\Pi$-type. -/
  | pi_dom {x : 𝒱} {A A' B : Term 𝒞 𝒱} :
      CtxClosure R A A' → CtxClosure R (.pi x A B) (.pi x A' B)
  /-- Step in the codomain body of a $\Pi$-type. -/
  | pi_body {x : 𝒱} {A B B' : Term 𝒞 𝒱} :
      CtxClosure R B B' → CtxClosure R (.pi x A B) (.pi x A B')

/-! ### Beta-Contraction, Beta-Reduction, and Beta-Conversion -/

section Beta

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Root $\beta$-contraction $(\lambda[x : A] M) \cdot N \triangleright_\beta M[x := N]$. -/
inductive BetaRedex : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop
  /-- Contraction of a $\beta$-redex to a unary substitution. -/
  | beta (x : 𝒱) (A M N : Term 𝒞 𝒱) : BetaRedex (.app (.lam x A M) N) (unarySub M x N)

/-- One-step $\beta$-reduction $M \rightarrow_\beta N$, defined as `CtxClosure BetaRedex`. -/
def BetaStep : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop := CtxClosure BetaRedex

/-- Definitional unfolding of `BetaStep`. -/
lemma betaStep_def : BetaStep (𝒞 := 𝒞) (𝒱 := 𝒱) = CtxClosure BetaRedex := rfl

/-- Root $\beta$-contraction as a one-step $\beta$-reduction. -/
theorem BetaStep.beta (x : 𝒱) (A M N : Term 𝒞 𝒱) :
    BetaStep (.app (.lam x A M) N) (unarySub M x N) := .base (.beta x A M N)

/-- Many-step $\beta$-reduction $M \rightarrow_{\beta^*_0} N$, defined as `Star BetaStep`. -/
def ManyStepBeta : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop := Star BetaStep

/-- Definitional unfolding of `ManyStepBeta`. -/
lemma manyStepBeta_def : ManyStepBeta (𝒞 := 𝒞) (𝒱 := 𝒱) = Star BetaStep := rfl

/-- $\beta$-conversion $M \simeq_\beta N$, defined as the equivalence closure of
$\alpha$-conversion union one-step $\beta$-reduction. -/
def BetaConv : Term 𝒞 𝒱 → Term 𝒞 𝒱 → Prop :=
  EqClosure (fun M N ↦ AlphaConv M N ∨ BetaStep M N)

/-- Definitional unfolding of `BetaConv`. -/
lemma betaConv_def :
    BetaConv (𝒞 := 𝒞) (𝒱 := 𝒱) = EqClosure (fun M N ↦ AlphaConv M N ∨ BetaStep M N) := rfl

private lemma manyStepBeta_lift (f : Term 𝒞 𝒱 → Term 𝒞 𝒱)
    (hf : ∀ {P Q : Term 𝒞 𝒱}, BetaStep P Q → BetaStep (f P) (f Q))
    {M N : Term 𝒞 𝒱} (h : ManyStepBeta M N) : ManyStepBeta (f M) (f N) := by
  induction h with
  | refl P => exact .refl (f P)
  | step hPQ _ ih => exact .step (hf hPQ) ih

/-- Reflexivity of many-step $\beta$-reduction. -/
theorem ManyStepBeta.refl (M : Term 𝒞 𝒱) : ManyStepBeta M M := Star.refl M

/-- Embedding of one-step $\beta$-reduction into `ManyStepBeta`. -/
theorem ManyStepBeta.single {M N : Term 𝒞 𝒱} (h : BetaStep M N) : ManyStepBeta M N := Star.single h

/-- Transitivity of many-step $\beta$-reduction. -/
theorem ManyStepBeta.trans {M N P : Term 𝒞 𝒱}
    (h₁ : ManyStepBeta M N) (h₂ : ManyStepBeta N P) : ManyStepBeta M P := Star.trans h₁ h₂

/-- Congruence of `ManyStepBeta` in both arguments of an application. -/
theorem ManyStepBeta.app {M₁ M₂ N₁ N₂ : Term 𝒞 𝒱}
    (hM : ManyStepBeta M₁ M₂) (hN : ManyStepBeta N₁ N₂) :
    ManyStepBeta (.app M₁ N₁) (.app M₂ N₂) :=
  (manyStepBeta_lift (fun M ↦ Term.app M N₁) CtxClosure.app_left hM).trans
    (manyStepBeta_lift (fun N ↦ Term.app M₂ N) CtxClosure.app_right hN)

/-- Congruence of `ManyStepBeta` in the domain and body of a $\lambda$-abstraction. -/
theorem ManyStepBeta.lam {x : 𝒱} {A₁ A₂ M₁ M₂ : Term 𝒞 𝒱}
    (hA : ManyStepBeta A₁ A₂) (hM : ManyStepBeta M₁ M₂) :
    ManyStepBeta (.lam x A₁ M₁) (.lam x A₂ M₂) :=
  (manyStepBeta_lift (fun A ↦ Term.lam x A M₁) CtxClosure.lam_dom hA).trans
    (manyStepBeta_lift (fun M ↦ Term.lam x A₂ M) CtxClosure.lam_body hM)

/-- Congruence of `ManyStepBeta` in the domain and codomain of a $\Pi$-type. -/
theorem ManyStepBeta.pi {x : 𝒱} {A₁ A₂ B₁ B₂ : Term 𝒞 𝒱}
    (hA : ManyStepBeta A₁ A₂) (hB : ManyStepBeta B₁ B₂) :
    ManyStepBeta (.pi x A₁ B₁) (.pi x A₂ B₂) :=
  (manyStepBeta_lift (fun A ↦ Term.pi x A B₁) CtxClosure.pi_dom hA).trans
    (manyStepBeta_lift (fun B ↦ Term.pi x A₂ B) CtxClosure.pi_body hB)

/-- Reflexivity of $\beta$-conversion. -/
theorem BetaConv.refl (M : Term 𝒞 𝒱) : BetaConv M M := EqClosure.refl M

/-- Symmetry of $\beta$-conversion. -/
theorem BetaConv.symm {M N : Term 𝒞 𝒱} (h : BetaConv M N) : BetaConv N M := EqClosure.symm h

/-- Transitivity of $\beta$-conversion. -/
theorem BetaConv.trans {M N P : Term 𝒞 𝒱} (h₁ : BetaConv M N) (h₂ : BetaConv N P) : BetaConv M P :=
  EqClosure.trans h₁ h₂

/-- `BetaConv` is an equivalence relation on `Term 𝒞 𝒱`. -/
theorem equivalence_betaConv : Equivalence (BetaConv (𝒞 := 𝒞) (𝒱 := 𝒱)) := equivalence_eqClosure _

/-- Embedding of $\alpha$-conversion into $\beta$-conversion. -/
theorem BetaConv.of_alphaConv {M N : Term 𝒞 𝒱} (h : AlphaConv M N) : BetaConv M N :=
  EqClosure.single (Or.inl h)

/-- Embedding of one-step $\beta$-reduction into $\beta$-conversion. -/
theorem BetaConv.of_betaStep {M N : Term 𝒞 𝒱} (h : BetaStep M N) : BetaConv M N :=
  EqClosure.single (Or.inr h)

/-- Embedding of many-step $\beta$-reduction into $\beta$-conversion. -/
theorem BetaConv.of_manyStepBeta {M N : Term 𝒞 𝒱} (h : ManyStepBeta M N) : BetaConv M N := by
  induction h with
  | refl M => exact .refl M
  | step hMN _ ih => exact (BetaConv.of_betaStep hMN).trans ih

private lemma betaConv_lift (f : Term 𝒞 𝒱 → Term 𝒞 𝒱)
    (hf : ∀ {P Q : Term 𝒞 𝒱}, AlphaConv P Q ∨ BetaStep P Q → BetaConv (f P) (f Q))
    {M N : Term 𝒞 𝒱} (h : BetaConv M N) : BetaConv (f M) (f N) := by
  induction h with
  | refl P => exact BetaConv.refl (f P)
  | step hPQ _ ih =>
    rcases hPQ with hPQ | hQP
    · exact (hf hPQ).trans ih
    · exact (hf hQP).symm.trans ih

/-- Congruence of `BetaConv` in both arguments of an application. -/
theorem BetaConv.app {M₁ M₂ N₁ N₂ : Term 𝒞 𝒱}
    (hM : BetaConv M₁ M₂) (hN : BetaConv N₁ N₂) :
    BetaConv (.app M₁ N₁) (.app M₂ N₂) :=
  (betaConv_lift (fun M ↦ Term.app M N₁)
    (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.app hα (.refl N₁)))
      (fun hβ ↦ BetaConv.of_betaStep (.app_left hβ))) hM).trans
  (betaConv_lift (fun N ↦ Term.app M₂ N)
    (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.app (.refl M₂) hα))
      (fun hβ ↦ BetaConv.of_betaStep (.app_right hβ))) hN)

/-- Congruence of `BetaConv` in the domain of a $\lambda$-abstraction. -/
theorem BetaConv.lam_dom {x : 𝒱} {A₁ A₂ : Term 𝒞 𝒱} (M : Term 𝒞 𝒱) (hA : BetaConv A₁ A₂) :
    BetaConv (.lam x A₁ M) (.lam x A₂ M) :=
  betaConv_lift (fun A ↦ Term.lam x A M)
    (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.lam_congr hα (.refl M)))
      (fun hβ ↦ BetaConv.of_betaStep (.lam_dom hβ))) hA

/-- Congruence of `BetaConv` in the domain and body of a $\lambda$-abstraction. -/
theorem BetaConv.lam {x : 𝒱} {A₁ A₂ M₁ M₂ : Term 𝒞 𝒱}
    (hA : BetaConv A₁ A₂) (hM : BetaConv M₁ M₂) :
    BetaConv (.lam x A₁ M₁) (.lam x A₂ M₂) :=
  (BetaConv.lam_dom M₁ hA).trans <|
    betaConv_lift (fun M ↦ Term.lam x A₂ M)
      (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.lam_congr (.refl A₂) hα))
        (fun hβ ↦ BetaConv.of_betaStep (.lam_body hβ))) hM

/-- Congruence of `BetaConv` in the domain and codomain of a $\Pi$-type. -/
theorem BetaConv.pi {x : 𝒱} {A₁ A₂ B₁ B₂ : Term 𝒞 𝒱}
    (hA : BetaConv A₁ A₂) (hB : BetaConv B₁ B₂) :
    BetaConv (.pi x A₁ B₁) (.pi x A₂ B₂) :=
  (betaConv_lift (fun A ↦ Term.pi x A B₁)
    (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.pi_congr hα (.refl B₁)))
      (fun hβ ↦ BetaConv.of_betaStep (.pi_dom hβ))) hA).trans
  (betaConv_lift (fun B ↦ Term.pi x A₂ B)
    (fun h ↦ h.elim (fun hα ↦ BetaConv.of_alphaConv (.pi_congr (.refl A₂) hα))
      (fun hβ ↦ BetaConv.of_betaStep (.pi_body hβ))) hB)

/-- One-step $\beta$-reduction never introduces new free variables. -/
theorem fv_subset_of_betaStep {M N : Term 𝒞 𝒱} (h : BetaStep M N) {z : 𝒱} (hz : z ∈ fv N) :
    z ∈ fv M := by
  induction h generalizing z with
  | base hred =>
    cases hred with
    | beta x _ P Q =>
      rw [unarySub_def, mem_fv_sub_iff] at hz
      rcases hz with ⟨u, huP, hzu⟩
      by_cases hux : u = x
      · subst hux; simp only [updateSub_self] at hzu; simp [hzu]
      · simp only [updateSub_of_ne _ _ hux, idSub_apply, fv_var, List.mem_singleton] at hzu
        subst hzu; simp [huP, hux]
  | app_left _ ih | lam_dom _ ih | pi_dom _ ih =>
    exact (List.mem_append.mp hz).elim (fun hL ↦ List.mem_append_left _ (ih hL))
      (List.mem_append_right _)
  | app_right _ ih =>
    exact (List.mem_append.mp hz).elim (List.mem_append_left _)
      (fun hR ↦ List.mem_append_right _ (ih hR))
  | lam_body _ ih | pi_body _ ih =>
    refine (List.mem_append.mp hz).elim (List.mem_append_left _) fun hR ↦ ?_
    have ⟨hB, hzx⟩ := mem_removeVar_iff.mp hR
    exact List.mem_append_right _ (mem_removeVar_iff.mpr ⟨ih hB, hzx⟩)

private lemma binder_sub_fresh_eq_idSub {D : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} {x w y : 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv D))) :
    unarySub (sub D (updateSub σ x (.var w))) w (.var y) =
      sub D (fun u ↦ if Encodable.encode u == Encodable.encode x then .var y
        else sub (σ u) idSub) := by
  rw [unarySub_def, sub_sub]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · have hwnot : w ∉ fv (σ u) := (freshRes_iff.mp hw) u (mem_removeVar_iff.mpr ⟨hu, hux⟩)
    simp only [updateSub_of_ne _ _ hux, beq_iff_eq, Encodable.encode_inj, hux, ↓reduceIte]
    exact sub_congr_fv fun v hv ↦ by
      have hvw : v ≠ w := fun h ↦ hwnot (h ▸ hv)
      simp [hvw]

private lemma alphaConv_lam_sub_of_freshRes {x w : 𝒱} {A D : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv D))) :
    AlphaConv (.lam w (sub A σ) (sub D (updateSub σ x (.var w)))) (sub (.lam x A D) σ) := by
  simp only [sub_lam]
  let w₂ := chi (σ, removeVar x (fv D))
  let D₁ := sub D (updateSub σ x (.var w))
  let D₂ := sub D (updateSub σ x (.var w₂))
  let y := chiPrime (removeVar w (fv D₁) ++ removeVar w₂ (fv D₂))
  have hnot := chiPrime_not_mem (removeVar w (fv D₁) ++ removeVar w₂ (fv D₂))
  exact .lam y (.refl (sub A σ)) (fun h ↦ hnot (List.mem_append_left _ h))
    (fun h ↦ hnot (List.mem_append_right _ h))
    ((binder_sub_fresh_eq_idSub hw).trans
      (binder_sub_fresh_eq_idSub (chi_freshRes σ (removeVar x (fv D)))).symm)

private lemma alphaConv_pi_sub_of_freshRes {x w : 𝒱} {A B : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hw : FreshRes w (σ, removeVar x (fv B))) :
    AlphaConv (.pi w (sub A σ) (sub B (updateSub σ x (.var w)))) (sub (.pi x A B) σ) := by
  simp only [sub_pi]
  let w₂ := chi (σ, removeVar x (fv B))
  let B₁ := sub B (updateSub σ x (.var w))
  let B₂ := sub B (updateSub σ x (.var w₂))
  let y := chiPrime (removeVar w (fv B₁) ++ removeVar w₂ (fv B₂))
  have hnot := chiPrime_not_mem (removeVar w (fv B₁) ++ removeVar w₂ (fv B₂))
  exact .pi y (.refl (sub A σ)) (fun h ↦ hnot (List.mem_append_left _ h))
    (fun h ↦ hnot (List.mem_append_right _ h))
    ((binder_sub_fresh_eq_idSub hw).trans
      (binder_sub_fresh_eq_idSub (chi_freshRes σ (removeVar x (fv B)))).symm)

/-- Every one-step $\beta$-reduction $M \rightarrow_\beta N$ lifts under an arbitrary simultaneous
substitution $\sigma$ to a single $\beta$-step from $M \bullet \sigma$ whose target is
$\alpha$-convertible to $N \bullet \sigma$. -/
theorem exists_betaStep_sub {σ : Sub 𝒞 𝒱} {M N : Term 𝒞 𝒱} (h : BetaStep M N) :
    ∃ Q, BetaStep (sub M σ) Q ∧ AlphaConv Q (sub N σ) := by
  induction h generalizing σ with
  | base hred =>
    cases hred with
    | beta x _ P R =>
      simp only [sub_app, sub_lam]
      let w := chi (σ, removeVar x (fv P))
      refine ⟨unarySub (sub P (updateSub σ x (.var w))) w (sub R σ), .beta w _ _ _, ?_⟩
      have heq : unarySub (sub P (updateSub σ x (.var w))) w (sub R σ) =
          sub P (fun u ↦ if Encodable.encode u == Encodable.encode x then sub R σ
            else sub (σ u) idSub) := by
        rw [unarySub_def, sub_sub]
        apply sub_congr_fv
        intro u hu
        by_cases hux : u = x
        · subst hux; simp
        · simp only [updateSub_of_ne _ _ hux, beq_iff_eq, Encodable.encode_inj, hux, ↓reduceIte]
          exact sub_congr_fv fun v hv ↦ by
            have hvw : v ≠ w := fun h ↦
              chi_not_mem_fv (mem_removeVar_iff.mpr ⟨hu, hux⟩) (h ▸ hv)
            simp [hvw]
      rw [heq, sub_unarySub]
      apply alphaConv_sub (.refl P)
      intro u; by_cases hux : u = x
      · subst hux; simp [AlphaConv.refl]
      · simp [hux, alphaConv_sub_idSub]
  | app_left _ ih =>
    obtain ⟨Q, hQ, hα⟩ := ih (σ := σ)
    exact ⟨.app Q _, .app_left hQ, .app hα (.refl _)⟩
  | app_right _ ih =>
    obtain ⟨Q, hQ, hα⟩ := ih (σ := σ)
    exact ⟨.app _ Q, .app_right hQ, .app (.refl _) hα⟩
  | lam_dom _ ih =>
    simp only [sub_lam]; obtain ⟨Q, hQ, hα⟩ := ih (σ := σ)
    exact ⟨.lam _ Q _, .lam_dom hQ, .lam_congr hα (.refl _)⟩
  | @lam_body x A D D' hD ih =>
    simp only [sub_lam]
    let w := chi (σ, removeVar x (fv D))
    obtain ⟨Q, hQ, hα⟩ := ih (σ := updateSub σ x (.var w))
    have hwD' : FreshRes w (σ, removeVar x (fv D')) := freshRes_iff.mpr fun u hu ↦ by
      have ⟨huD', hux⟩ := mem_removeVar_iff.mp hu
      exact chi_not_mem_fv (mem_removeVar_iff.mpr ⟨fv_subset_of_betaStep hD huD', hux⟩)
    exact ⟨.lam w (sub A σ) Q, .lam_body hQ,
      (AlphaConv.lam_congr (.refl _) hα).trans (alphaConv_lam_sub_of_freshRes hwD')⟩
  | pi_dom _ ih =>
    simp only [sub_pi]; obtain ⟨Q, hQ, hα⟩ := ih (σ := σ)
    exact ⟨.pi _ Q _, .pi_dom hQ, .pi_congr hα (.refl _)⟩
  | @pi_body x A B B' hB ih =>
    simp only [sub_pi]
    let w := chi (σ, removeVar x (fv B))
    obtain ⟨Q, hQ, hα⟩ := ih (σ := updateSub σ x (.var w))
    have hwB' : FreshRes w (σ, removeVar x (fv B')) := freshRes_iff.mpr fun u hu ↦ by
      have ⟨huB', hux⟩ := mem_removeVar_iff.mp hu
      exact chi_not_mem_fv (mem_removeVar_iff.mpr ⟨fv_subset_of_betaStep hB huB', hux⟩)
    exact ⟨.pi w (sub A σ) Q, .pi_body hQ,
      (AlphaConv.pi_congr (.refl _) hα).trans (alphaConv_pi_sub_of_freshRes hwB')⟩

/-- Compatibility of $\beta$-conversion with simultaneous substitution:
if $M \simeq_\beta N$, then $M \bullet \sigma \simeq_\beta N \bullet \sigma$. -/
theorem betaConv_sub {M N : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱} (h : BetaConv M N) :
    BetaConv (sub M σ) (sub N σ) := by
  refine betaConv_lift (fun P ↦ sub P σ) ?_ h
  rintro P Q (hα | hβ)
  · rw [sub_eq_of_alphaConv hα σ]; exact .refl _
  · obtain ⟨R, hR, hRα⟩ := exists_betaStep_sub (σ := σ) hβ
    exact (BetaConv.of_betaStep hR).trans (BetaConv.of_alphaConv hRα)

/-- Compatibility of $\beta$-conversion with unary substitution in both arguments. -/
theorem betaConv_unarySub {M₁ M₂ N₁ N₂ : Term 𝒞 𝒱} {x : 𝒱}
    (hM : BetaConv M₁ M₂) (hN : BetaConv N₁ N₂) :
    BetaConv (unarySub M₁ x N₁) (unarySub M₂ x N₂) :=
  (betaConv_sub (σ := updateSub idSub x N₁) hM).trans <|
    (BetaConv.of_betaStep (.beta x (.var x) M₂ N₁)).symm.trans <|
      (BetaConv.app (.refl _) hN).trans (BetaConv.of_betaStep (.beta x (.var x) M₂ N₂))

/-! ### Single-Step and Many-Step Constructor Inversions -/

/-- Constants have no outgoing one-step $\beta$-reductions. -/
@[simp]
theorem not_betaStep_const (s : 𝒞) (C : Term 𝒞 𝒱) : ¬ BetaStep (.const s) C := by
  intro h; cases h with | base hr => cases hr

/-- Variables have no outgoing one-step $\beta$-reductions. -/
@[simp]
theorem not_betaStep_var (x : 𝒱) (C : Term 𝒞 𝒱) : ¬ BetaStep (.var x) C := by
  intro h; cases h with | base hr => cases hr

/-- Inversion of one-step $\beta$-reduction on a $\lambda$-abstraction. -/
theorem betaStep_lam_iff {x : 𝒱} {A₁ M₁ C : Term 𝒞 𝒱} :
    BetaStep (.lam x A₁ M₁) C ↔
      (∃ A₂, C = .lam x A₂ M₁ ∧ BetaStep A₁ A₂) ∨ (∃ M₂, C = .lam x A₁ M₂ ∧ BetaStep M₁ M₂) := by
  constructor
  · intro h; cases h with
    | base hr => cases hr
    | lam_dom hA => exact Or.inl ⟨_, rfl, hA⟩
    | lam_body hM => exact Or.inr ⟨_, rfl, hM⟩
  · rintro (⟨_, rfl, hA⟩ | ⟨_, rfl, hM⟩)
    · exact .lam_dom hA
    · exact .lam_body hM

/-- Inversion of one-step $\beta$-reduction on a $\Pi$-type. -/
theorem betaStep_pi_iff {x : 𝒱} {A₁ B₁ C : Term 𝒞 𝒱} :
    BetaStep (.pi x A₁ B₁) C ↔
      (∃ A₂, C = .pi x A₂ B₁ ∧ BetaStep A₁ A₂) ∨ (∃ B₂, C = .pi x A₁ B₂ ∧ BetaStep B₁ B₂) := by
  constructor
  · intro h; cases h with
    | base hr => cases hr
    | pi_dom hA => exact Or.inl ⟨_, rfl, hA⟩
    | pi_body hB => exact Or.inr ⟨_, rfl, hB⟩
  · rintro (⟨_, rfl, hA⟩ | ⟨_, rfl, hB⟩)
    · exact .pi_dom hA
    · exact .pi_body hB

/-- Inversion of one-step $\beta$-reduction on an application. -/
theorem betaStep_app_iff {M₁ N₁ C : Term 𝒞 𝒱} :
    BetaStep (.app M₁ N₁) C ↔
      (∃ x A D, M₁ = .lam x A D ∧ C = unarySub D x N₁) ∨
        (∃ M₂, C = .app M₂ N₁ ∧ BetaStep M₁ M₂) ∨ (∃ N₂, C = .app M₁ N₂ ∧ BetaStep N₁ N₂) := by
  constructor
  · intro h; cases h with
    | base hr => cases hr with | beta x A D _ => exact Or.inl ⟨x, A, D, rfl, rfl⟩
    | app_left hM => exact Or.inr (Or.inl ⟨_, rfl, hM⟩)
    | app_right hN => exact Or.inr (Or.inr ⟨_, rfl, hN⟩)
  · rintro (⟨x, A, D, rfl, rfl⟩ | ⟨_, rfl, hM⟩ | ⟨_, rfl, hN⟩)
    · exact .beta x A D N₁
    · exact .app_left hM
    · exact .app_right hN

/-- If a renamed term $M \bullet \rho$ takes a $\beta$-step, then $M$ itself takes a
$\beta$-step. -/
theorem exists_betaStep_of_sub_isRenaming {ρ : Sub 𝒞 𝒱} {M P : Term 𝒞 𝒱}
    (hρ : IsRenaming ρ) (h : BetaStep (sub M ρ) P) : ∃ N, BetaStep M N := by
  induction M generalizing ρ P with
  | const s => exact absurd h (not_betaStep_const s P)
  | var x =>
    obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ x
    rw [sub_var, hy] at h; exact absurd h (not_betaStep_var y P)
  | app M₁ M₂ ih₁ ih₂ =>
    rw [sub_app, betaStep_app_iff] at h
    rcases h with ⟨_, _, _, hlam, _⟩ | ⟨_, _, hM₁⟩ | ⟨_, _, hM₂⟩
    · cases M₁ with
      | const _ => simp at hlam
      | var z => obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ z; simp [hy] at hlam
      | lam z A₀ D₀ => exact ⟨unarySub D₀ z M₂, .beta z A₀ D₀ M₂⟩
      | pi _ _ _ => simp [sub_pi] at hlam
      | app _ _ => simp at hlam
    · obtain ⟨N₁, hN₁⟩ := ih₁ hρ hM₁; exact ⟨.app N₁ M₂, .app_left hN₁⟩
    · obtain ⟨N₂, hN₂⟩ := ih₂ hρ hM₂; exact ⟨.app M₁ N₂, .app_right hN₂⟩
  | lam x A D ihA ihD =>
    rw [sub_lam, betaStep_lam_iff] at h
    rcases h with ⟨_, _, hA⟩ | ⟨_, _, hD⟩
    · obtain ⟨A', hA'⟩ := ihA hρ hA; exact ⟨.lam x A' D, .lam_dom hA'⟩
    · obtain ⟨D', hD'⟩ := ihD (isRenaming_updateSub_var hρ _ _) hD
      exact ⟨.lam x A D', .lam_body hD'⟩
  | pi x A B ihA ihB =>
    rw [sub_pi, betaStep_pi_iff] at h
    rcases h with ⟨_, _, hA⟩ | ⟨_, _, hB⟩
    · obtain ⟨A', hA'⟩ := ihA hρ hA; exact ⟨.pi x A' B, .pi_dom hA'⟩
    · obtain ⟨B', hB'⟩ := ihB (isRenaming_updateSub_var hρ _ _) hB
      exact ⟨.pi x A B', .pi_body hB'⟩

/-- A constant reduces in many $\beta$-steps to `C` if and only if `C` is that same constant. -/
@[simp]
theorem manyStepBeta_const_iff {s : 𝒞} {C : Term 𝒞 𝒱} : ManyStepBeta (.const s) C ↔ C = .const s :=
  ⟨fun h ↦ by cases h with
    | refl _ => rfl
    | step hs _ => exact absurd hs (not_betaStep_const s _),
    fun h ↦ h ▸ .refl _⟩

/-- A variable reduces in many $\beta$-steps to `C` if and only if `C` is that same variable. -/
@[simp]
theorem manyStepBeta_var_iff {x : 𝒱} {C : Term 𝒞 𝒱} : ManyStepBeta (.var x) C ↔ C = .var x :=
  ⟨fun h ↦ by cases h with
    | refl _ => rfl
    | step hs _ => exact absurd hs (not_betaStep_var x _),
    fun h ↦ h ▸ .refl _⟩

/-- Many-step $\beta$-reduction from a $\lambda$-abstraction decomposes into independent many-step
$\beta$-reductions of its domain and body with the binder name preserved. -/
theorem manyStepBeta_lam_inversion {x : 𝒱} {A₁ M₁ C : Term 𝒞 𝒱}
    (h : ManyStepBeta (.lam x A₁ M₁) C) :
    ∃ A₂ M₂, C = .lam x A₂ M₂ ∧ ManyStepBeta A₁ A₂ ∧ ManyStepBeta M₁ M₂ := by
  generalize hL : Term.lam x A₁ M₁ = L at h
  induction h generalizing A₁ M₁ with
  | refl _ => subst hL; exact ⟨A₁, M₁, rfl, .refl A₁, .refl M₁⟩
  | step hs _ ih =>
    subst hL
    rcases betaStep_lam_iff.mp hs with ⟨A', rfl, hA'⟩ | ⟨M', rfl, hM'⟩
    · obtain ⟨A₂, M₂, rfl, hA₂, hM₂⟩ := ih rfl; exact ⟨A₂, M₂, rfl, .step hA' hA₂, hM₂⟩
    · obtain ⟨A₂, M₂, rfl, hA₂, hM₂⟩ := ih rfl; exact ⟨A₂, M₂, rfl, hA₂, .step hM' hM₂⟩

/-- Many-step $\beta$-reduction from a $\Pi$-type decomposes into independent many-step
$\beta$-reductions of its domain and codomain with the binder name preserved. -/
theorem manyStepBeta_pi_inversion {x : 𝒱} {A₁ B₁ C : Term 𝒞 𝒱}
    (h : ManyStepBeta (.pi x A₁ B₁) C) :
    ∃ A₂ B₂, C = .pi x A₂ B₂ ∧ ManyStepBeta A₁ A₂ ∧ ManyStepBeta B₁ B₂ := by
  generalize hP : Term.pi x A₁ B₁ = P at h
  induction h generalizing A₁ B₁ with
  | refl _ => subst hP; exact ⟨A₁, B₁, rfl, .refl A₁, .refl B₁⟩
  | step hs _ ih =>
    subst hP
    rcases betaStep_pi_iff.mp hs with ⟨A', rfl, hA'⟩ | ⟨B', rfl, hB'⟩
    · obtain ⟨A₂, B₂, rfl, hA₂, hB₂⟩ := ih rfl; exact ⟨A₂, B₂, rfl, .step hA' hA₂, hB₂⟩
    · obtain ⟨A₂, B₂, rfl, hA₂, hB₂⟩ := ih rfl; exact ⟨A₂, B₂, rfl, hA₂, .step hB' hB₂⟩

end Beta

/-! ### Computable `ℕ` Benchmarks for `chiPrime` -/

/-- On `ℕ`, `chiPrime []` evaluates definitionally to `0`. -/
@[simp] theorem chiPrime_nil_nat : chiPrime ([] : List ℕ) = 0 := rfl

/-- On `ℕ`, `chiPrime [0]` evaluates definitionally to `1`. -/
@[simp] theorem chiPrime_singleton_zero_nat : chiPrime ([0] : List ℕ) = 1 := rfl

/-- On `ℕ`, `chiPrime [0, 1]` evaluates definitionally to `2`. -/
@[simp] theorem chiPrime_zero_one_nat : chiPrime ([0, 1] : List ℕ) = 2 := rfl

end Papers.arxiv_2607_20188
