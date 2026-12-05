module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03474.PolyPowerSeries

import Mathlib.Tactic.Ring

/-!
# Computable Sparse Seven-Variable Polynomial Engine

Computable `(x, p)`-bucketed sparse integer polynomials in `ℤ[x, p, q, u, v, s, t]` (`SparsePoly7`)
and certified homomorphisms into `StatSeries`, supporting fast kernel-decidable polynomial
equivalence proofs for the rational generating functions of Section 5 of `arXiv:2603.03474`.

## Main declarations

- **Monomials and association engine**: `Mono7`, `Mono5`, `Mono5.cmp`, `Mono5.eq_of_cmp_eq`,
  `SparsePoly7Engine.Assoc`, `mergeAssoc`, `normalizeAssoc`, `insertAssoc`, `mulAssoc`, `mapAssoc`.
- **Sparse polynomial ring and specializations**: `SparsePoly7`, `SparsePoly7.normalize`,
  `SparsePoly7.evalV1`, `SparsePoly7.evalU1`, `SparsePoly7.evalS1`, `SparsePoly7.evalT1`,
  `SparsePoly7.swapUSTV`, `SparsePoly7.evalAllOne`, `SparsePoly7.xZeroTerms`, `SparsePoly7.equiv`.
- **Series bridge and kernel-decidable certificates**: `SparsePoly7.toSeries`,
  `SparsePoly7.toSeries_eq_of_equiv`, `SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv`,
  `SparsePoly7.constantCoeff_toSeries_eq_neg_one`, `SparsePoly7.constantCoeff_toSeries_eq_one`,
  `SparsePoly7.constantCoeff_toSeries_eq_zero`.

## Source correspondence

Computational engine supporting the explicit rational formulas in Section 5 of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

/-! ### 1. Computable normalized 7-variable sparse polynomial engine `SparsePoly7` -/

section SparsePoly7Section

/-- Seven-variable monomial `(x, p, q, u, v, s, t)` represented by its `ℕ` exponents. -/
structure Mono7 where
  /-- Exponent of `x`. -/ x : ℕ
  /-- Exponent of `p`. -/ p : ℕ
  /-- Exponent of `q`. -/ q : ℕ
  /-- Exponent of `u`. -/ u : ℕ
  /-- Exponent of `v`. -/ v : ℕ
  /-- Exponent of `s`. -/ s : ℕ
  /-- Exponent of `t`. -/ t : ℕ
  deriving DecidableEq, Repr

/-- Five-variable monomial `(q, u, v, s, t)` inside `(x, p)`-bucketed `SparsePoly7`. -/
structure Mono5 where
  /-- Exponent of `q`. -/ q : ℕ
  /-- Exponent of `u`. -/ u : ℕ
  /-- Exponent of `v`. -/ v : ℕ
  /-- Exponent of `s`. -/ s : ℕ
  /-- Exponent of `t`. -/ t : ℕ
  deriving DecidableEq, Repr

/-- Kernel-reducible `ℕ` comparison returning `Ordering`. -/
def natCmp (a b : ℕ) : Ordering := if a < b then .lt else if b < a then .gt else .eq

lemma natCmp_eq_eq {a b : ℕ} (h : natCmp a b = .eq) : a = b := by
  dsimp [natCmp] at h; split_ifs at h; omega

private lemma match_ordering_eq {o r : Ordering}
    (h : (match o with
      | Ordering.lt => Ordering.lt | Ordering.gt => Ordering.gt | Ordering.eq => r) = Ordering.eq) :
    o = Ordering.eq ∧ r = Ordering.eq := by
  cases o <;> simp_all

namespace Mono5

/-- Constant five-variable monomial `1`. -/ def one : Mono5 := ⟨0, 0, 0, 0, 0⟩
/-- Product of two `Mono5` monomials. -/ def mul (a b : Mono5) : Mono5 :=
  ⟨a.q + b.q, a.u + b.u, a.v + b.v, a.s + b.s, a.t + b.t⟩
/-- Evaluate `v = 1` on `Mono5`. -/ def evalV1 (a : Mono5) : Mono5 := { a with v := 0 }
/-- Evaluate `u = 1` on `Mono5`. -/ def evalU1 (a : Mono5) : Mono5 := { a with u := 0 }
/-- Evaluate `s = 1` on `Mono5`. -/ def evalS1 (a : Mono5) : Mono5 := { a with s := 0 }
/-- Evaluate `t = 1` on `Mono5`. -/ def evalT1 (a : Mono5) : Mono5 := { a with t := 0 }
/-- Swap `(u, v, s, t) ↔ (t, s, v, u)` on `Mono5`. -/
def swapUSTV (a : Mono5) : Mono5 := { a with u := a.t, v := a.s, s := a.v, t := a.u }

/-- Fast lexicographic comparison on `Mono5`. -/
def cmp (a b : Mono5) : Ordering :=
  match natCmp a.q b.q with
  | .lt => .lt | .gt => .gt
  | .eq => match natCmp a.u b.u with
    | .lt => .lt | .gt => .gt
    | .eq => match natCmp a.v b.v with
      | .lt => .lt | .gt => .gt
      | .eq => match natCmp a.s b.s with
        | .lt => .lt | .gt => .gt | .eq => natCmp a.t b.t

/-- Equality characterization from `Mono5.cmp a b = .eq`. -/
theorem eq_of_cmp_eq {a b : Mono5} (h : a.cmp b = .eq) : a = b := by
  cases a; cases b; dsimp [cmp] at h
  obtain ⟨hq, h⟩ := match_ordering_eq h; obtain ⟨hu, h⟩ := match_ordering_eq h
  obtain ⟨hv, h⟩ := match_ordering_eq h; obtain ⟨hs, ht⟩ := match_ordering_eq h
  have h1 := natCmp_eq_eq hq; have h2 := natCmp_eq_eq hu; have h3 := natCmp_eq_eq hv
  have h4 := natCmp_eq_eq hs; have h5 := natCmp_eq_eq ht
  subst h1 h2 h3 h4 h5; rfl

/-- Interpret `m : Mono5` as `PowerSeries.C (q^m.q * u^m.u * v^m.v * s^m.s * t^m.t)`. -/
noncomputable def toSeries (m : Mono5) : StatSeries :=
  PowerSeries.C (monomial6 0 m.q m.u m.v m.s m.t)

theorem toSeries_def (m : Mono5) :
    m.toSeries = PowerSeries.C (monomial6 0 m.q m.u m.v m.s m.t) := rfl

@[simp, grind =] theorem toSeries_one : one.toSeries = 1 := by simp [one, toSeries_def]
@[simp, grind =] theorem toSeries_mul (a b : Mono5) :
    (a.mul b).toSeries = a.toSeries * b.toSeries := by
  simp only [mul, toSeries_def, ← map_mul]; rw [monomial6_mul]
@[simp, grind =] theorem seriesEvalV1_toSeries (m : Mono5) :
    seriesEvalV1 m.toSeries = m.evalV1.toSeries := by simp [toSeries_def, evalV1]
@[simp, grind =] theorem seriesEvalU1_toSeries (m : Mono5) :
    seriesEvalU1 m.toSeries = m.evalU1.toSeries := by simp [toSeries_def, evalU1]
@[simp, grind =] theorem seriesEvalS1_toSeries (m : Mono5) :
    seriesEvalS1 m.toSeries = m.evalS1.toSeries := by simp [toSeries_def, evalS1]
@[simp, grind =] theorem seriesEvalT1_toSeries (m : Mono5) :
    seriesEvalT1 m.toSeries = m.evalT1.toSeries := by simp [toSeries_def, evalT1]
@[simp, grind =] theorem seriesSwapUSTV_toSeries (m : Mono5) :
    seriesSwapUSTV m.toSeries = m.swapUSTV.toSeries := by simp [toSeries_def, swapUSTV]
@[simp, grind =] theorem seriesEvalAllOne_toSeries (m : Mono5) :
    seriesEvalAllOne m.toSeries = 1 := by simp [toSeries_def]

end Mono5

/-- Sorted association list indexed by `K` with values in `V`. -/
abbrev Assoc (K V : Type) := List (K × V)

namespace SparsePoly7Engine

/-- Generic structural-recursion merge of two `Assoc K V` lists using a fuel bound. -/
def mergeAssocFuel {K V : Type} (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool) :
    ℕ → Assoc K V → Assoc K V → Assoc K V
  | 0, xs, ys => xs ++ ys | _ + 1, [], ys => ys | _ + 1, xs, [] => xs
  | k + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    match cmp k1 k2 with
    | .lt => (k1, v1) :: mergeAssocFuel cmp addV isZeroV k xs ((k2, v2) :: ys)
    | .gt => (k2, v2) :: mergeAssocFuel cmp addV isZeroV k ((k1, v1) :: xs) ys
    | .eq =>
      let v := addV v1 v2
      if isZeroV v then mergeAssocFuel cmp addV isZeroV k xs ys
      else (k1, v) :: mergeAssocFuel cmp addV isZeroV k xs ys

/-- Merge two `Assoc K V` lists. -/
def mergeAssoc {K V : Type} (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (xs ys : Assoc K V) : Assoc K V :=
  mergeAssocFuel cmp addV isZeroV (xs.length + ys.length) xs ys

/-- Pairwise merge pass on `List (Assoc K V)`. -/
def mergePairsAssoc {K V : Type} (cmp : K → K → Ordering) (addV : V → V → V)
    (isZeroV : V → Bool) : List (Assoc K V) → List (Assoc K V)
  | [] => [] | [a] => [a]
  | a :: b :: rest => mergeAssoc cmp addV isZeroV a b :: mergePairsAssoc cmp addV isZeroV rest

/-- Structural-recursion merge-sort driver on `List (Assoc K V)`. -/
def mergeAllAssocFuel {K V : Type} (cmp : K → K → Ordering) (addV : V → V → V)
    (isZeroV : V → Bool) : ℕ → List (Assoc K V) → Assoc K V
  | 0, l => l.flatten | _ + 1, [] => [] | _ + 1, [a] => a
  | k + 1, a :: b :: rest =>
    mergeAllAssocFuel cmp addV isZeroV k (mergePairsAssoc cmp addV isZeroV (a :: b :: rest))

/-- Normalize an `Assoc K V` list by normalizing values, dropping zeros, and sorting/merging. -/
def normalizeAssoc {K V : Type} (cmp : K → K → Ordering) (normV : V → V) (addV : V → V → V)
    (isZeroV : V → Bool) (l : Assoc K V) : Assoc K V :=
  let singletons := l.filterMap fun (k, v) ↦
    let v' := normV v; if isZeroV v' then none else some [(k, v')]
  mergeAllAssocFuel cmp addV isZeroV singletons.length singletons

/-- Insert `(k, v)` directly into a sorted `Assoc K V` list. -/
def insertAssoc {K V : Type} (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (k : K) (v : V) : Assoc K V → Assoc K V
  | [] => if isZeroV v then [] else [(k, v)]
  | (k', v') :: xs =>
    if isZeroV v then (k', v') :: xs
    else match cmp k k' with
      | .lt => (k, v) :: (k', v') :: xs
      | .gt => (k', v') :: insertAssoc cmp addV isZeroV k v xs
      | .eq => let v'' := addV v v'; if isZeroV v'' then xs else (k, v'') :: xs

/-- Multiply two `Assoc K V` lists row-by-row with key multiplication and value multiplication. -/
def mulAssoc {K V : Type} (cmp : K → K → Ordering) (addK : K → K → K)
    (mulV : V → V → V) (addV : V → V → V) (isZeroV : V → Bool)
    (xs ys : Assoc K V) : Assoc K V :=
  xs.foldl (fun acc (k1, v1) ↦
    if isZeroV v1 then acc
    else
      let row := ys.filterMap fun (k2, v2) ↦
        let v := mulV v1 v2; if isZeroV v then none else some (addK k1 k2, v)
      mergeAssoc cmp addV isZeroV acc row) []

/-- Map keys and values over an `Assoc K V` list, dropping zero values. -/
def mapAssoc {K V : Type} (fk : K → K) (fv : V → V) (isZeroV : V → Bool)
    (xs : Assoc K V) : Assoc K V :=
  xs.filterMap fun (k, v) ↦ let v' := fv v; if isZeroV v' then none else some (fk k, v')

/-- Interpret `Assoc K V` in `StatSeries`. -/
noncomputable def assocToSeries {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries)
    (l : Assoc K V) : StatSeries := (l.map fun (k, v) ↦ keyS k * valS v).sum

/-- Interpret `List (Assoc K V)` in `StatSeries`. -/
noncomputable def listAssocToSeries {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries)
    (L : List (Assoc K V)) : StatSeries := (L.map (assocToSeries keyS valS)).sum

private lemma assocToSeries_nil {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries) :
    assocToSeries keyS valS [] = 0 := rfl
private lemma assocToSeries_cons {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries)
    (k : K) (v : V) (l : Assoc K V) :
    assocToSeries keyS valS ((k, v) :: l) = keyS k * valS v + assocToSeries keyS valS l := rfl
private lemma assocToSeries_append {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries)
    (xs ys : Assoc K V) :
    assocToSeries keyS valS (xs ++ ys) =
      assocToSeries keyS valS xs + assocToSeries keyS valS ys := by
  simp [assocToSeries, List.map_append, List.sum_append]
private lemma assocToSeries_flatten {K V : Type} (keyS : K → StatSeries) (valS : V → StatSeries)
    (L : List (Assoc K V)) : assocToSeries keyS valS L.flatten = listAssocToSeries keyS valS L := by
  induction L with
  | nil => simp [assocToSeries, listAssocToSeries]
  | cons a L ih => simp [listAssocToSeries, assocToSeries_append, ih]

private lemma assocToSeries_mergeAssocFuel {K V : Type}
    (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (n : ℕ) (xs ys : Assoc K V) :
    assocToSeries keyS valS (mergeAssocFuel cmp addV isZeroV n xs ys) =
      assocToSeries keyS valS xs + assocToSeries keyS valS ys := by
  induction n generalizing xs ys with
  | zero => exact assocToSeries_append keyS valS xs ys
  | succ n ih =>
    match xs, ys with
    | [], ys => simp [mergeAssocFuel, assocToSeries_nil]
    | (k1, v1) :: xs', [] => simp [mergeAssocFuel, assocToSeries_nil]
    | (k1, v1) :: xs', (k2, v2) :: ys' =>
      dsimp only [mergeAssocFuel]; cases hc : cmp k1 k2
      · rw [assocToSeries_cons, ih, assocToSeries_cons, assocToSeries_cons]; ring
      · obtain rfl := hcmp k1 k2 hc; dsimp only; by_cases hz : isZeroV (addV v1 v2) = true
        · rw [ite_eq_left hz, ih, assocToSeries_cons, assocToSeries_cons]
          have hv : valS v1 + valS v2 = 0 := by rw [← hadd, hzero _ hz]
          calc assocToSeries keyS valS xs' + assocToSeries keyS valS ys'
              = keyS k1 * (valS v1 + valS v2) + assocToSeries keyS valS xs' +
                  assocToSeries keyS valS ys' := by rw [hv, mul_zero, zero_add]
            _ = _ := by ring
        · rw [ite_eq_right hz, assocToSeries_cons, ih, hadd, assocToSeries_cons,
            assocToSeries_cons]; ring
      · rw [assocToSeries_cons, ih, assocToSeries_cons, assocToSeries_cons]; ring

lemma assocToSeries_mergeAssoc {K V : Type}
    (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (xs ys : Assoc K V) :
    assocToSeries keyS valS (mergeAssoc cmp addV isZeroV xs ys) =
      assocToSeries keyS valS xs + assocToSeries keyS valS ys :=
  assocToSeries_mergeAssocFuel cmp addV isZeroV keyS valS hcmp hadd hzero
    (xs.length + ys.length) xs ys

private lemma listAssocToSeries_mergePairs {K V : Type}
    (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (L : List (Assoc K V)) :
    listAssocToSeries keyS valS (mergePairsAssoc cmp addV isZeroV L) =
      listAssocToSeries keyS valS L := by
  match L with
  | [] => rfl | [a] => rfl
  | a :: b :: rest =>
    simp only [mergePairsAssoc, listAssocToSeries, List.map_cons, List.sum_cons,
      assocToSeries_mergeAssoc cmp addV isZeroV keyS valS hcmp hadd hzero]
    have ih := listAssocToSeries_mergePairs cmp addV isZeroV keyS valS hcmp hadd hzero rest
    simp only [listAssocToSeries] at ih; rw [ih]; ring
termination_by L.length

private lemma assocToSeries_mergeAllAssocFuel {K V : Type}
    (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (n : ℕ) (L : List (Assoc K V)) :
    assocToSeries keyS valS (mergeAllAssocFuel cmp addV isZeroV n L) =
      listAssocToSeries keyS valS L := by
  induction n generalizing L with
  | zero => exact assocToSeries_flatten keyS valS L
  | succ n ih =>
    match L with
    | [] => simp [mergeAllAssocFuel, listAssocToSeries, assocToSeries_nil]
    | [a] => simp [mergeAllAssocFuel, listAssocToSeries]
    | a :: b :: rest =>
      rw [mergeAllAssocFuel, ih,
        listAssocToSeries_mergePairs cmp addV isZeroV keyS valS hcmp hadd hzero]

lemma assocToSeries_normalizeAssoc {K V : Type}
    (cmp : K → K → Ordering) (normV : V → V) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hnorm : ∀ v, valS (normV v) = valS v)
    (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (l : Assoc K V) :
    assocToSeries keyS valS (normalizeAssoc cmp normV addV isZeroV l) =
      assocToSeries keyS valS l := by
  rw [normalizeAssoc, assocToSeries_mergeAllAssocFuel cmp addV isZeroV keyS valS hcmp hadd hzero]
  induction l with
  | nil => simp [listAssocToSeries, assocToSeries_nil]
  | cons x l ih =>
    rcases x with ⟨k, v⟩; dsimp only [List.filterMap_cons]
    by_cases hz : isZeroV (normV v) = true
    · rw [ite_eq_left hz, ih, assocToSeries_cons, ← hnorm v, hzero _ hz, mul_zero, zero_add]
    · simp only [ite_eq_right hz, listAssocToSeries, List.map_cons, List.sum_cons] at ih ⊢
      rw [assocToSeries_cons, assocToSeries_cons, assocToSeries_nil, add_zero, hnorm, ih]

lemma assocToSeries_insertAssoc {K V : Type}
    (cmp : K → K → Ordering) (addV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (hadd : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (k : K) (v : V) (xs : Assoc K V) :
    assocToSeries keyS valS (insertAssoc cmp addV isZeroV k v xs) =
      keyS k * valS v + assocToSeries keyS valS xs := by
  induction xs with
  | nil =>
    dsimp [insertAssoc]; by_cases hz : isZeroV v = true
    · rw [ite_eq_left hz, assocToSeries_nil, hzero _ hz, mul_zero, zero_add]
    · simp [ite_eq_right hz, assocToSeries_cons, assocToSeries_nil]
  | cons x xs ih =>
    rcases x with ⟨k', v'⟩; dsimp only [insertAssoc]; by_cases hz : isZeroV v = true
    · rw [ite_eq_left hz, assocToSeries_cons, hzero _ hz, mul_zero, zero_add]
    · rw [ite_eq_right hz]; cases hc : cmp k k'
      · simp [assocToSeries_cons]
      · obtain rfl := hcmp k k' hc; dsimp only; by_cases hz2 : isZeroV (addV v v') = true
        · rw [ite_eq_left hz2, assocToSeries_cons]
          have hv : valS v + valS v' = 0 := by rw [← hadd, hzero _ hz2]
          calc assocToSeries keyS valS xs
              = keyS k * (valS v + valS v') + assocToSeries keyS valS xs := by
                rw [hv, mul_zero, zero_add]
            _ = _ := by ring
        · simp only [ite_eq_right hz2, assocToSeries_cons, hadd]; ring
      · simp only [assocToSeries_cons, ih]; ring

private lemma assocToSeries_filterMap_mul {K V : Type}
    (addK : K → K → K) (mulV : V → V → V) (isZeroV : V → Bool)
    (keyS : K → StatSeries) (valS : V → StatSeries)
    (haddK : ∀ a b, keyS (addK a b) = keyS a * keyS b)
    (hmulV : ∀ a b, valS (mulV a b) = valS a * valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (k1 : K) (v1 : V) (ys : Assoc K V) :
    assocToSeries keyS valS (ys.filterMap fun (k2, v2) ↦
      let v := mulV v1 v2; if isZeroV v then none else some (addK k1 k2, v)) =
      (keyS k1 * valS v1) * assocToSeries keyS valS ys := by
  induction ys with
  | nil => simp [assocToSeries_nil]
  | cons y ys ih =>
    rcases y with ⟨k2, v2⟩; dsimp only [List.filterMap_cons]
    by_cases hz : isZeroV (mulV v1 v2) = true
    · rw [ite_eq_left hz, ih, assocToSeries_cons]
      have hmz : valS v1 * valS v2 = 0 := by rw [← hmulV, hzero _ hz]
      calc (keyS k1 * valS v1) * assocToSeries keyS valS ys
          = (keyS k1 * keyS k2) * (valS v1 * valS v2) +
              (keyS k1 * valS v1) * assocToSeries keyS valS ys := by rw [hmz, mul_zero, zero_add]
        _ = _ := by ring
    · rw [ite_eq_right hz, assocToSeries_cons, ih, assocToSeries_cons, haddK, hmulV]; ring

lemma assocToSeries_mulAssoc {K V : Type}
    (cmp : K → K → Ordering) (addK : K → K → K) (mulV : V → V → V) (addV : V → V → V)
    (isZeroV : V → Bool) (keyS : K → StatSeries) (valS : V → StatSeries)
    (hcmp : ∀ a b, cmp a b = .eq → a = b) (haddK : ∀ a b, keyS (addK a b) = keyS a * keyS b)
    (hmulV : ∀ a b, valS (mulV a b) = valS a * valS b)
    (haddV : ∀ a b, valS (addV a b) = valS a + valS b)
    (hzero : ∀ a, isZeroV a = true → valS a = 0) (xs ys : Assoc K V) :
    assocToSeries keyS valS (mulAssoc cmp addK mulV addV isZeroV xs ys) =
      assocToSeries keyS valS xs * assocToSeries keyS valS ys := by
  dsimp [mulAssoc]
  suffices h : ∀ (acc l : Assoc K V),
      assocToSeries keyS valS (l.foldl (fun acc (k1, v1) ↦
        if isZeroV v1 then acc
        else
          let row := ys.filterMap fun (k2, v2) ↦
            let v := mulV v1 v2; if isZeroV v then none else some (addK k1 k2, v)
          mergeAssoc cmp addV isZeroV acc row) acc) =
        assocToSeries keyS valS acc + assocToSeries keyS valS l * assocToSeries keyS valS ys by
    simpa [assocToSeries_nil] using h [] xs
  intro acc l; induction l generalizing acc with
  | nil => simp [assocToSeries_nil]
  | cons x l ih =>
    rcases x with ⟨k1, v1⟩; dsimp only [List.foldl_cons]; by_cases hz : isZeroV v1 = true
    · rw [ite_eq_left hz, ih, assocToSeries_cons, hzero _ hz, mul_zero, zero_add]
    · rw [ite_eq_right hz, ih, assocToSeries_mergeAssoc cmp addV isZeroV keyS valS hcmp haddV
        hzero, assocToSeries_filterMap_mul addK mulV isZeroV keyS valS haddK hmulV hzero,
        assocToSeries_cons]; ring

lemma assocToSeries_mapAssoc {K V : Type} {φ : StatSeries →+* StatSeries}
    (keyS : K → StatSeries) (valS : V → StatSeries) (fk : K → K) (fv : V → V)
    (isZeroV : V → Bool) (hfk : ∀ k, φ (keyS k) = keyS (fk k))
    (hfv : ∀ v, φ (valS v) = valS (fv v)) (hzero : ∀ v, isZeroV v = true → valS v = 0)
    (xs : Assoc K V) :
    φ (assocToSeries keyS valS xs) = assocToSeries keyS valS (mapAssoc fk fv isZeroV xs) := by
  dsimp only [mapAssoc]; induction xs with
  | nil => simp [assocToSeries_nil]
  | cons x xs ih =>
    rcases x with ⟨k, v⟩; dsimp only [List.filterMap_cons]; by_cases hz : isZeroV (fv v) = true
    · simp only [ite_eq_left hz, assocToSeries_cons, map_add, map_mul, hfk, hfv]
      rw [hzero _ hz, mul_zero, zero_add]; exact ih
    · simp only [ite_eq_right hz, assocToSeries_cons, map_add, map_mul, hfk, hfv] at ih ⊢; rw [ih]

lemma assocToSeries_mapVals {K V : Type}
    (keyS : K → StatSeries) (valS : V → StatSeries) (fv : V → V) (isZeroV : V → Bool)
    (c : StatSeries) (hfv : ∀ v, valS (fv v) = c * valS v)
    (hzero : ∀ v, isZeroV v = true → valS v = 0) (xs : Assoc K V) :
    assocToSeries keyS valS (mapAssoc id fv isZeroV xs) = c * assocToSeries keyS valS xs := by
  dsimp only [mapAssoc]; induction xs with
  | nil => simp [assocToSeries_nil]
  | cons x xs ih =>
    rcases x with ⟨k, v⟩; dsimp only [List.filterMap_cons]; by_cases hz : isZeroV (fv v) = true
    · simp only [ite_eq_left hz, id_eq] at ih ⊢; rw [ih, assocToSeries_cons]
      have hv : c * valS v = 0 := by rw [← hfv, hzero _ hz]
      calc c * assocToSeries keyS valS xs
          = keyS k * (c * valS v) + c * assocToSeries keyS valS xs := by rw [hv, mul_zero, zero_add]
        _ = _ := by ring
    · simp only [ite_eq_right hz, id_eq] at ih ⊢
      rw [assocToSeries_cons, ih, hfv, assocToSeries_cons]; ring

end SparsePoly7Engine

open SparsePoly7Engine in
/-- Computable `(x, p)`-bucketed sparse multivariate polynomial in `ℤ[x, p, q, u, v, s, t]`. -/
structure SparsePoly7 where
  /-- Outer list of `(x-exponent, p-bucket)` pairs, each `p`-bucket mapping `p`-exponents to
  `Assoc Mono5 ℤ` lists in `(q, u, v, s, t)`. -/
  buckets : Assoc ℕ (Assoc ℕ (Assoc Mono5 ℤ))
  deriving DecidableEq, Repr

namespace SparsePoly7

open SparsePoly7Engine

/-- Coefficient addition in `Assoc Mono5 ℤ`. -/
def add5 (xs ys : Assoc Mono5 ℤ) : Assoc Mono5 ℤ :=
  mergeAssoc Mono5.cmp (· + ·) (· == 0) xs ys
/-- Coefficient multiplication in `Assoc Mono5 ℤ`. -/
def mul5 (xs ys : Assoc Mono5 ℤ) : Assoc Mono5 ℤ :=
  mulAssoc Mono5.cmp Mono5.mul (· * ·) (· + ·) (· == 0) xs ys
/-- Normalize an `Assoc Mono5 ℤ` list. -/
def norm5 (xs : Assoc Mono5 ℤ) : Assoc Mono5 ℤ :=
  normalizeAssoc Mono5.cmp id (· + ·) (· == 0) xs
/-- Sum of integer coefficients in an `Assoc Mono5 ℤ` list. -/
def sum5 : Assoc Mono5 ℤ → ℤ
  | [] => 0 | (_, c) :: xs => c + sum5 xs
/-- Addition in `Assoc ℕ (Assoc Mono5 ℤ)`. -/
def addP (xs ys : Assoc ℕ (Assoc Mono5 ℤ)) : Assoc ℕ (Assoc Mono5 ℤ) :=
  mergeAssoc natCmp add5 List.isEmpty xs ys
/-- Multiplication in `Assoc ℕ (Assoc Mono5 ℤ)`. -/
def mulP (xs ys : Assoc ℕ (Assoc Mono5 ℤ)) : Assoc ℕ (Assoc Mono5 ℤ) :=
  mulAssoc natCmp (· + ·) mul5 add5 List.isEmpty xs ys
/-- Normalize an `Assoc ℕ (Assoc Mono5 ℤ)` list. -/
def normP (xs : Assoc ℕ (Assoc Mono5 ℤ)) : Assoc ℕ (Assoc Mono5 ℤ) :=
  normalizeAssoc natCmp norm5 add5 List.isEmpty xs
/-- Sum of integer coefficients in an `Assoc ℕ (Assoc Mono5 ℤ)` list. -/
def sumP : Assoc ℕ (Assoc Mono5 ℤ) → ℤ
  | [] => 0 | (_, l) :: xs => sum5 l + sumP xs

/-- Construct a single `(Mono7, ℤ)` term entry `(⟨x, p, q, u, v, s, t⟩, c)`. -/
def term (c : ℤ) (x p q u v s t : ℕ) : Mono7 × ℤ := (⟨x, p, q, u, v, s, t⟩, c)
/-- Single-monomial `SparsePoly7` with coefficient `c` and exponents `(x, p, q, u, v, s, t)`. -/
def monom (c : ℤ) (x p q u v s t : ℕ) : SparsePoly7 :=
  if c = 0 then ⟨[]⟩ else ⟨[(x, [(p, [(⟨q, u, v, s, t⟩, c)])])]⟩
/-- Constant polynomial `c : ℤ` in `SparsePoly7`. -/
def const (c : ℤ) : SparsePoly7 := monom c 0 0 0 0 0 0 0
/-- Insert a single `(c, x, p, q, u, v, s, t)` term directly into `A : SparsePoly7`. -/
def addTerm (c : ℤ) (x p q u v s t : ℕ) (A : SparsePoly7) : SparsePoly7 :=
  if c = 0 then A
  else ⟨insertAssoc natCmp addP List.isEmpty x [(p, [(⟨q, u, v, s, t⟩, c)])] A.buckets⟩
/-- Construct a `SparsePoly7` from a list of `(Mono7, ℤ)` terms. -/
def ofList (l : List (Mono7 × ℤ)) : SparsePoly7 :=
  l.foldl (fun acc (m, c) ↦ acc.addTerm c m.x m.p m.q m.u m.v m.s m.t) ⟨[]⟩

/-- Variable `x` in `SparsePoly7`. -/ def varX : SparsePoly7 := monom 1 1 0 0 0 0 0 0
/-- Variable `p` in `SparsePoly7`. -/ def varP : SparsePoly7 := monom 1 0 1 0 0 0 0 0
/-- Variable `q` in `SparsePoly7`. -/ def varQ : SparsePoly7 := monom 1 0 0 1 0 0 0 0
/-- Variable `u` in `SparsePoly7`. -/ def varU : SparsePoly7 := monom 1 0 0 0 1 0 0 0
/-- Variable `v` in `SparsePoly7`. -/ def varV : SparsePoly7 := monom 1 0 0 0 0 1 0 0
/-- Variable `s` in `SparsePoly7`. -/ def varS : SparsePoly7 := monom 1 0 0 0 0 0 1 0
/-- Variable `t` in `SparsePoly7`. -/ def varT : SparsePoly7 := monom 1 0 0 0 0 0 0 1

/-- Fully normalize all `(x, p, q, u, v, s, t)` buckets of `A : SparsePoly7`. -/
def normalize (A : SparsePoly7) : SparsePoly7 :=
  ⟨normalizeAssoc natCmp normP addP List.isEmpty A.buckets⟩
/-- Addition in `SparsePoly7`. -/
def add (A B : SparsePoly7) : SparsePoly7 :=
  ⟨mergeAssoc natCmp addP List.isEmpty A.buckets B.buckets⟩
/-- Scalar multiplication by `k : ℤ`. -/
def scale (k : ℤ) (A : SparsePoly7) : SparsePoly7 :=
  if k = 0 then ⟨[]⟩
  else ⟨mapAssoc id (mapAssoc id (fun l ↦ mapAssoc id (k * ·) (· == 0) l) List.isEmpty)
    List.isEmpty A.buckets⟩
/-- Negation in `SparsePoly7`. -/ def neg (A : SparsePoly7) : SparsePoly7 := scale (-1) A
/-- Subtraction in `SparsePoly7`. -/ def sub (A B : SparsePoly7) : SparsePoly7 := add A (neg B)
/-- Multiplication in `SparsePoly7`. -/
def mul (A B : SparsePoly7) : SparsePoly7 :=
  ⟨mulAssoc natCmp (· + ·) mulP addP List.isEmpty A.buckets B.buckets⟩
/-- Exponentiation by `ℕ` in `SparsePoly7`. -/
def pow : SparsePoly7 → ℕ → SparsePoly7
  | _, 0 => ⟨[(0, [(0, [(Mono5.one, 1)])])]⟩ | A, n + 1 => mul A (pow A n)

instance : Zero SparsePoly7 := ⟨⟨[]⟩⟩
instance : One SparsePoly7 := ⟨⟨[(0, [(0, [(Mono5.one, 1)])])]⟩⟩
@[nolint unusedArguments] instance (n : ℕ) [n.AtLeastTwo] : OfNat SparsePoly7 n :=
  ⟨⟨[(0, [(0, [(Mono5.one, (n : ℤ))])])]⟩⟩
instance : Add SparsePoly7 := ⟨add⟩
instance : Neg SparsePoly7 := ⟨neg⟩
instance : Sub SparsePoly7 := ⟨sub⟩
instance : Mul SparsePoly7 := ⟨mul⟩
instance : Pow SparsePoly7 ℕ := ⟨pow⟩

/-- Apply a `Mono5 → Mono5` map across `SparsePoly7` and renormalize inner lists. -/
def mapMono5 (f : Mono5 → Mono5) (A : SparsePoly7) : SparsePoly7 :=
  ⟨mapAssoc id (mapAssoc id (fun l ↦ norm5 (l.map fun (m, c) ↦ (f m, c))) List.isEmpty)
    List.isEmpty A.buckets⟩

/-- Evaluate `v = 1` on `SparsePoly7`. -/ def evalV1 (A : SparsePoly7) : SparsePoly7 :=
  mapMono5 Mono5.evalV1 A
/-- Evaluate `u = 1` on `SparsePoly7`. -/ def evalU1 (A : SparsePoly7) : SparsePoly7 :=
  mapMono5 Mono5.evalU1 A
/-- Evaluate `s = 1` on `SparsePoly7`. -/ def evalS1 (A : SparsePoly7) : SparsePoly7 :=
  mapMono5 Mono5.evalS1 A
/-- Evaluate `t = 1` on `SparsePoly7`. -/ def evalT1 (A : SparsePoly7) : SparsePoly7 :=
  mapMono5 Mono5.evalT1 A
/-- Swap `(u, v, s, t) ↔ (t, s, v, u)` on `SparsePoly7`. -/
def swapUSTV (A : SparsePoly7) : SparsePoly7 := mapMono5 Mono5.swapUSTV A

/-- Evaluate `p = q = u = v = s = t = 1` on `SparsePoly7`, leaving a polynomial in `x`. -/
def evalAllOne (A : SparsePoly7) : SparsePoly7 :=
  ⟨normalizeAssoc natCmp id List.append List.isEmpty
    (A.buckets.filterMap fun (x, px) ↦
      let c := sumP px; if c = 0 then none else some (x, [(0, [(Mono5.one, c)])]))⟩

/-- Extract the constant-in-`x` part of `A : SparsePoly7`. -/
def xZeroTerms (A : SparsePoly7) : SparsePoly7 := ⟨A.buckets.filter fun (x, _) ↦ x == 0⟩

/-- Computable kernel-decidable polynomial equivalence check
`(A - B).normalize.buckets.isEmpty`. -/
def equiv (A B : SparsePoly7) : Bool := (A - B).normalize.buckets.isEmpty

/-- Embed integer coefficient `c : ℤ` into `StatSeries`. -/
noncomputable def cS (c : ℤ) : StatSeries := PowerSeries.C (c : CoeffPoly)
/-- Embed `p`-power `p^e` into `StatSeries`. -/
noncomputable def pKey (p : ℕ) : StatSeries := (PowerSeries.C Papers.arxiv_2603_03474.varP) ^ p
/-- Embed `x`-power `x^e` into `StatSeries`. -/
noncomputable def xKey (x : ℕ) : StatSeries := xInd ^ x
/-- Embed `Assoc Mono5 ℤ` into `StatSeries`. -/
noncomputable def s5 (l : Assoc Mono5 ℤ) : StatSeries := assocToSeries Mono5.toSeries cS l
/-- Embed `Assoc ℕ (Assoc Mono5 ℤ)` into `StatSeries`. -/
noncomputable def sP (l : Assoc ℕ (Assoc Mono5 ℤ)) : StatSeries := assocToSeries pKey s5 l

/-- Interpret `A : SparsePoly7` in `StatSeries`. -/
noncomputable def toSeries (A : SparsePoly7) : StatSeries := assocToSeries xKey sP A.buckets

theorem toSeries_def (A : SparsePoly7) : A.toSeries = assocToSeries xKey sP A.buckets := rfl

private lemma zero_cS : ∀ c : ℤ, (c == 0) = true → cS c = 0 := by
  intro c hc; simp [beq_iff_eq.mp hc, cS]
private lemma zero_s5 : ∀ l : Assoc Mono5 ℤ, l.isEmpty = true → s5 l = 0 := by
  intro l hl; cases l with | nil => rfl | cons _ _ => simp at hl
private lemma zero_sP : ∀ l : Assoc ℕ (Assoc Mono5 ℤ), l.isEmpty = true → sP l = 0 := by
  intro l hl; cases l with | nil => rfl | cons _ _ => simp at hl
private lemma add_cS : ∀ a b : ℤ, cS (a + b) = cS a + cS b := by intro a b; simp [cS]
private lemma mul_cS : ∀ a b : ℤ, cS (a * b) = cS a * cS b := by intro a b; simp [cS]

private lemma add_s5 (a b : Assoc Mono5 ℤ) : s5 (add5 a b) = s5 a + s5 b :=
  assocToSeries_mergeAssoc Mono5.cmp (· + ·) (· == 0) Mono5.toSeries cS
    (fun _ _ h ↦ Mono5.eq_of_cmp_eq h) add_cS zero_cS a b
private lemma mul_s5 (a b : Assoc Mono5 ℤ) : s5 (mul5 a b) = s5 a * s5 b :=
  assocToSeries_mulAssoc Mono5.cmp Mono5.mul (· * ·) (· + ·) (· == 0) Mono5.toSeries cS
    (fun _ _ h ↦ Mono5.eq_of_cmp_eq h) Mono5.toSeries_mul mul_cS add_cS zero_cS a b
private lemma norm_s5 (a : Assoc Mono5 ℤ) : s5 (norm5 a) = s5 a :=
  assocToSeries_normalizeAssoc Mono5.cmp id (· + ·) (· == 0) Mono5.toSeries cS
    (fun _ _ h ↦ Mono5.eq_of_cmp_eq h) (fun _ ↦ rfl) add_cS zero_cS a
private lemma add_sP (a b : Assoc ℕ (Assoc Mono5 ℤ)) : sP (addP a b) = sP a + sP b :=
  assocToSeries_mergeAssoc natCmp add5 List.isEmpty pKey s5
    (fun _ _ h ↦ natCmp_eq_eq h) add_s5 zero_s5 a b
private lemma mul_sP (a b : Assoc ℕ (Assoc Mono5 ℤ)) : sP (mulP a b) = sP a * sP b :=
  assocToSeries_mulAssoc natCmp (· + ·) mul5 add5 List.isEmpty pKey s5
    (fun _ _ h ↦ natCmp_eq_eq h) (fun _ _ ↦ pow_add _ _ _) mul_s5 add_s5 zero_s5 a b
private lemma norm_sP (a : Assoc ℕ (Assoc Mono5 ℤ)) : sP (normP a) = sP a :=
  assocToSeries_normalizeAssoc natCmp norm5 add5 List.isEmpty pKey s5
    (fun _ _ h ↦ natCmp_eq_eq h) norm_s5 add_s5 zero_s5 a

@[simp, grind =] theorem toSeries_normalize (A : SparsePoly7) :
    A.normalize.toSeries = A.toSeries :=
  assocToSeries_normalizeAssoc natCmp normP addP List.isEmpty xKey sP
    (fun _ _ h ↦ natCmp_eq_eq h) norm_sP add_sP zero_sP A.buckets

@[simp, grind =] theorem toSeries_zero : (0 : SparsePoly7).toSeries = 0 := rfl
@[simp, grind =] theorem toSeries_one : (1 : SparsePoly7).toSeries = 1 := by
  rw [toSeries_def]; change xKey 0 * (pKey 0 * (Mono5.one.toSeries * cS 1 + 0) + 0) + 0 = 1
  simp [xKey, pKey, cS]

private lemma xKey_mul_sP_singleton (c : ℤ) (x p q u v s t : ℕ) :
    xKey x * sP [(p, [(⟨q, u, v, s, t⟩, c)])] =
      PowerSeries.C ((c : CoeffPoly) * monomial6 p q u v s t) * xInd ^ x := by
  change xKey x * (pKey p * (Mono5.toSeries ⟨q, u, v, s, t⟩ * cS c + 0) + 0) = _
  simp only [xKey, pKey, cS, Mono5.toSeries_def, add_zero, monomial6_def, pow_zero, one_mul,
    ← map_pow, ← map_mul]
  rw [mul_comm (xInd ^ x)]; congr 2; ring

@[simp, grind =] theorem toSeries_monom (c : ℤ) (x p q u v s t : ℕ) :
    (monom c x p q u v s t).toSeries =
      PowerSeries.C ((c : CoeffPoly) * monomial6 p q u v s t) * xInd ^ x := by
  dsimp [monom]; split_ifs with hc
  · subst hc; change 0 = _; simp
  · rw [toSeries_def, assocToSeries_cons, assocToSeries_nil, add_zero]
    exact xKey_mul_sP_singleton c x p q u v s t

@[simp, grind =] theorem toSeries_const (c : ℤ) :
    (const c).toSeries = PowerSeries.C (c : CoeffPoly) := by simp [const]

@[simp, grind =] theorem toSeries_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SparsePoly7).toSeries = (OfNat.ofNat n : StatSeries) := by
  rw [toSeries_def]; change xKey 0 * (pKey 0 * (Mono5.one.toSeries * cS (n : ℤ) + 0) + 0) + 0 = n
  simp [xKey, pKey, cS]

@[simp, grind =] theorem toSeries_varX : varX.toSeries = xInd := by simp [varX]
@[simp, grind =] theorem toSeries_varP :
    varP.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varP := by simp [varP, monomial6_def]
@[simp, grind =] theorem toSeries_varQ :
    varQ.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varQ := by simp [varQ, monomial6_def]
@[simp, grind =] theorem toSeries_varU :
    varU.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varU := by simp [varU, monomial6_def]
@[simp, grind =] theorem toSeries_varV :
    varV.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varV := by simp [varV, monomial6_def]
@[simp, grind =] theorem toSeries_varS :
    varS.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varS := by simp [varS, monomial6_def]
@[simp, grind =] theorem toSeries_varT :
    varT.toSeries = PowerSeries.C Papers.arxiv_2603_03474.varT := by simp [varT, monomial6_def]

@[simp, grind =] theorem toSeries_addTerm (c : ℤ) (x p q u v s t : ℕ) (A : SparsePoly7) :
    (A.addTerm c x p q u v s t).toSeries = (monom c x p q u v s t).toSeries + A.toSeries := by
  by_cases hc : c = 0
  · subst hc; simp [addTerm, monom, toSeries_def, assocToSeries]
  · rw [addTerm, ite_eq_right hc, toSeries_def { buckets := _ }, toSeries_def A,
      assocToSeries_insertAssoc natCmp addP List.isEmpty xKey sP
        (fun _ _ h ↦ natCmp_eq_eq h) add_sP zero_sP,
      xKey_mul_sP_singleton, toSeries_monom]

@[simp, grind =] theorem toSeries_add (A B : SparsePoly7) :
    (A + B).toSeries = A.toSeries + B.toSeries :=
  assocToSeries_mergeAssoc natCmp addP List.isEmpty xKey sP
    (fun _ _ h ↦ natCmp_eq_eq h) add_sP zero_sP A.buckets B.buckets

@[simp, grind =] theorem toSeries_scale (k : ℤ) (A : SparsePoly7) :
    (A.scale k).toSeries = PowerSeries.C (k : CoeffPoly) * A.toSeries := by
  dsimp [scale]; split_ifs with hk
  · subst hk; change 0 = _; simp
  · rw [toSeries_def, toSeries_def]
    refine assocToSeries_mapVals xKey sP _ List.isEmpty _ (fun px ↦ ?_) zero_sP A.buckets
    refine assocToSeries_mapVals pKey s5 _ List.isEmpty _ (fun l ↦ ?_) zero_s5 px
    exact assocToSeries_mapVals Mono5.toSeries cS (k * ·) (· == 0) _ (fun m ↦ by simp [cS])
      zero_cS l

@[simp, grind =] theorem toSeries_neg (A : SparsePoly7) : (-A).toSeries = -A.toSeries := by
  change (A.scale (-1)).toSeries = -A.toSeries; rw [toSeries_scale]; simp

@[simp, grind =] theorem toSeries_sub (A B : SparsePoly7) :
    (A - B).toSeries = A.toSeries - B.toSeries := by
  change (add A (neg B)).toSeries = _
  rw [show add A (neg B) = A + (-B) from rfl, toSeries_add, toSeries_neg, sub_eq_add_neg]

@[simp, grind =] theorem toSeries_mul (A B : SparsePoly7) :
    (A * B).toSeries = A.toSeries * B.toSeries :=
  assocToSeries_mulAssoc natCmp (· + ·) mulP addP List.isEmpty xKey sP
    (fun _ _ h ↦ natCmp_eq_eq h) (fun _ _ ↦ pow_add _ _ _) mul_sP add_sP zero_sP
    A.buckets B.buckets

@[simp, grind =] theorem toSeries_pow (A : SparsePoly7) (n : ℕ) :
    (A ^ n).toSeries = A.toSeries ^ n := by
  induction n with
  | zero => exact toSeries_one
  | succ n ih =>
    change (mul A (pow A n)).toSeries = A.toSeries ^ (n + 1)
    rw [show mul A (pow A n) = A * (A ^ n) from rfl, toSeries_mul, ih, pow_succ']

private lemma toSeries_mapMono5 {φ : StatSeries →+* StatSeries} (hX : φ xInd = xInd)
    (hP : φ (PowerSeries.C Papers.arxiv_2603_03474.varP) =
      PowerSeries.C Papers.arxiv_2603_03474.varP)
    (hC : ∀ c : ℤ, φ (PowerSeries.C (c : CoeffPoly)) = PowerSeries.C (c : CoeffPoly))
    (f : Mono5 → Mono5) (hf : ∀ m : Mono5, φ m.toSeries = (f m).toSeries) (A : SparsePoly7) :
    (mapMono5 f A).toSeries = φ A.toSeries := by
  rw [toSeries_def, toSeries_def]; symm
  refine assocToSeries_mapAssoc (φ := φ) xKey sP id _ List.isEmpty
    (fun x ↦ by simp [xKey, hX]) (fun px ↦ ?_) zero_sP A.buckets
  refine assocToSeries_mapAssoc (φ := φ) pKey s5 id _ List.isEmpty
    (fun p ↦ by simp [pKey, hP]) (fun l ↦ ?_) zero_s5 px
  rw [norm_s5]; induction l with
  | nil => simp [s5, assocToSeries_nil]
  | cons x xs ih =>
    rcases x with ⟨m, c⟩
    simp only [s5, List.map_cons, assocToSeries_cons, map_add, map_mul, hf, hC c, cS] at ih ⊢
    rw [ih]

@[simp, grind =] theorem toSeries_evalV1 (A : SparsePoly7) :
    A.evalV1.toSeries = seriesEvalV1 A.toSeries :=
  toSeries_mapMono5 seriesEvalV1_X (by simp) (fun _ ↦ by simp) Mono5.evalV1
    Mono5.seriesEvalV1_toSeries A
@[simp, grind =] theorem toSeries_evalU1 (A : SparsePoly7) :
    A.evalU1.toSeries = seriesEvalU1 A.toSeries :=
  toSeries_mapMono5 seriesEvalU1_X (by simp) (fun _ ↦ by simp) Mono5.evalU1
    Mono5.seriesEvalU1_toSeries A
@[simp, grind =] theorem toSeries_evalS1 (A : SparsePoly7) :
    A.evalS1.toSeries = seriesEvalS1 A.toSeries :=
  toSeries_mapMono5 seriesEvalS1_X (by simp) (fun _ ↦ by simp) Mono5.evalS1
    Mono5.seriesEvalS1_toSeries A
@[simp, grind =] theorem toSeries_evalT1 (A : SparsePoly7) :
    A.evalT1.toSeries = seriesEvalT1 A.toSeries :=
  toSeries_mapMono5 seriesEvalT1_X (by simp) (fun _ ↦ by simp) Mono5.evalT1
    Mono5.seriesEvalT1_toSeries A
@[simp, grind =] theorem toSeries_swapUSTV (A : SparsePoly7) :
    A.swapUSTV.toSeries = seriesSwapUSTV A.toSeries :=
  toSeries_mapMono5 seriesSwapUSTV_X (by simp) (fun _ ↦ by simp) Mono5.swapUSTV
    Mono5.seriesSwapUSTV_toSeries A

private lemma seriesEvalAllOne_s5 (l : Assoc Mono5 ℤ) :
    seriesEvalAllOne (s5 l) = (sum5 l : PowerSeries ℤ) := by
  induction l with
  | nil => simp [sum5, s5, assocToSeries_nil]
  | cons x xs ih =>
    rcases x with ⟨m, c⟩
    simp only [sum5, s5, assocToSeries_cons, map_add, map_mul, Mono5.seriesEvalAllOne_toSeries,
      one_mul, cS, seriesEvalAllOne_C, Int.cast_add] at ih ⊢
    rw [ih]; simp

private lemma seriesEvalAllOne_sP (px : Assoc ℕ (Assoc Mono5 ℤ)) :
    seriesEvalAllOne (sP px) = (sumP px : PowerSeries ℤ) := by
  induction px with
  | nil => simp [sumP, sP, assocToSeries_nil]
  | cons p xs ih =>
    rcases p with ⟨e, l⟩
    simp only [sumP, sP, assocToSeries_cons, map_add, map_mul, map_pow, pKey, seriesEvalAllOne_C,
      evalAllOne_varP, map_one, one_pow, one_mul, Int.cast_add] at ih ⊢
    rw [ih, seriesEvalAllOne_s5]

/-- Evaluating `evalAllOne` on `A : SparsePoly7` agrees with `seriesEvalAllOne` on
`A.toSeries`. -/
@[simp, grind =] theorem seriesEvalAllOne_toSeries_evalAllOne (A : SparsePoly7) :
    seriesEvalAllOne A.evalAllOne.toSeries = seriesEvalAllOne A.toSeries := by
  rw [evalAllOne, toSeries_def, toSeries_def]
  have hadd : ∀ a b : Assoc ℕ (Assoc Mono5 ℤ), sP (a ++ b) = sP a + sP b :=
    fun a b ↦ assocToSeries_append pKey s5 a b
  rw [assocToSeries_normalizeAssoc natCmp id List.append List.isEmpty xKey sP
    (fun _ _ h ↦ natCmp_eq_eq h) (fun _ ↦ rfl) hadd zero_sP]
  induction A.buckets with
  | nil => rfl
  | cons b xs ih =>
    rcases b with ⟨x, px⟩; dsimp only [List.filterMap_cons]; split_ifs with hc
    · rw [ih, assocToSeries_cons, map_add, map_mul, seriesEvalAllOne_sP, hc, Int.cast_zero,
        mul_zero, zero_add]
    · rw [assocToSeries_cons, assocToSeries_cons, map_add, map_add, map_mul, map_mul, ih]
      congr 1
      have hterm : sP [(0, [(Mono5.one, sumP px)])] =
          PowerSeries.C ((sumP px : ℤ) : CoeffPoly) := by
        change pKey 0 * (Mono5.one.toSeries * cS (sumP px) + 0) + 0 = _; simp [pKey, cS]
      rw [hterm, seriesEvalAllOne_sP, seriesEvalAllOne_C]; simp

/-- Certified equivalence: if `A.equiv B = true` (verifiable by `decide`), then
`A.toSeries = B.toSeries`. -/
theorem toSeries_eq_of_equiv {A B : SparsePoly7} (h : A.equiv B = true) :
    A.toSeries = B.toSeries := by
  have he : (A - B).normalize.buckets = [] := by
    cases hb : (A - B).normalize.buckets with | nil => rfl | cons _ _ => simp [equiv, hb] at h
  have hsub : A.toSeries - B.toSeries = 0 := by
    rw [← toSeries_sub, ← toSeries_normalize, toSeries_def, he]; rfl
  exact sub_eq_zero.mp hsub

/-- Certified univariate specialization: if `A.evalAllOne.equiv B = true` (verifiable by `decide`),
then `seriesEvalAllOne A.toSeries = seriesEvalAllOne B.toSeries`. -/
theorem seriesEvalAllOne_eq_of_evalAllOne_equiv {A B : SparsePoly7}
    (h : A.evalAllOne.equiv B = true) :
    seriesEvalAllOne A.toSeries = seriesEvalAllOne B.toSeries := by
  rw [← seriesEvalAllOne_toSeries_evalAllOne A, toSeries_eq_of_equiv h]

private lemma constantCoeff_buckets_eq_xZeroTerms (l : Assoc ℕ (Assoc ℕ (Assoc Mono5 ℤ))) :
    PowerSeries.constantCoeff (assocToSeries xKey sP l) =
      PowerSeries.constantCoeff (assocToSeries xKey sP (l.filter fun (x, _) ↦ x == 0)) := by
  induction l with
  | nil => simp [assocToSeries]
  | cons b xs ih =>
    rcases b with ⟨x, px⟩; simp only [List.filter_cons, assocToSeries_cons, map_add]
    by_cases hx : x = 0
    · subst hx; simp [assocToSeries_cons, ih]
    · have hxbool : (x == 0) = false := beq_false_of_ne hx
      rw [hxbool]; simp [ih, xKey, xInd_def, zero_pow hx]

/-- Constant coefficient of `A.toSeries` depends only on `A.xZeroTerms`. -/
theorem constantCoeff_toSeries_eq_xZeroTerms (A : SparsePoly7) :
    PowerSeries.constantCoeff A.toSeries = PowerSeries.constantCoeff A.xZeroTerms.toSeries := by
  rw [toSeries_def, toSeries_def]; exact constantCoeff_buckets_eq_xZeroTerms A.buckets

/-- Certified constant-term check `constantCoeff A.toSeries = -1` via `by decide`. -/
theorem constantCoeff_toSeries_eq_neg_one {A : SparsePoly7} (h : A.xZeroTerms.equiv (-1) = true) :
    PowerSeries.constantCoeff A.toSeries = -1 := by
  rw [constantCoeff_toSeries_eq_xZeroTerms, toSeries_eq_of_equiv h]; simp
/-- Certified constant-term check `constantCoeff A.toSeries = 1` via `by decide`. -/
theorem constantCoeff_toSeries_eq_one {A : SparsePoly7} (h : A.xZeroTerms.equiv 1 = true) :
    PowerSeries.constantCoeff A.toSeries = 1 := by
  rw [constantCoeff_toSeries_eq_xZeroTerms, toSeries_eq_of_equiv h]; simp
/-- Certified constant-term check `constantCoeff A.toSeries = 0` via `by decide`. -/
theorem constantCoeff_toSeries_eq_zero {A : SparsePoly7} (h : A.xZeroTerms.equiv 0 = true) :
    PowerSeries.constantCoeff A.toSeries = 0 := by
  rw [constantCoeff_toSeries_eq_xZeroTerms, toSeries_eq_of_equiv h]; simp

end SparsePoly7

end SparsePoly7Section

/-! ### 2. Verification benchmarks for `SparsePoly7` kernel normalization -/

section Benchmarks

private def benchPolyA : SparsePoly7 :=
  SparsePoly7.ofList (List.ofFn fun i : Fin 30 ↦
    SparsePoly7.term ((i.val : ℤ) - 10) (i.val % 5) (i.val % 3) (i.val % 4) 1 2 1 1)

private def benchPolyB : SparsePoly7 :=
  SparsePoly7.ofList (List.ofFn fun i : Fin 20 ↦
    SparsePoly7.term ((i.val : ℤ) + 1) (i.val % 4) 1 (i.val % 2) 2 1 (i.val % 3) 2)

private theorem sparsePoly7_bench_mul_comm :
    (benchPolyA * benchPolyB).equiv (benchPolyB * benchPolyA) = true := by decide

private theorem sparsePoly7_bench_distrib :
    (benchPolyA * (benchPolyB + SparsePoly7.varX) -
      (benchPolyA * benchPolyB + benchPolyA * SparsePoly7.varX)).equiv 0 = true := by decide

end Benchmarks

end Papers.arxiv_2603_03474
