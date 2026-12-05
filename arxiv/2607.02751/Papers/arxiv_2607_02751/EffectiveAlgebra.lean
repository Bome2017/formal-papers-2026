module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.SymbolicModel
public import Papers.arxiv_2607_02751.PrimeReduction
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Effective Commutative Polynomials, Field Extensions, and Matrix Determinants

This file extends `SymbolicModel` with computable univariate polynomial arithmetic (`polyAdd`,
`polyMul`, `polyDivMod`, `polyGcd`), effective presentations of algebraic extensions, number
fields, rational function fields, and central subfields (`effectiveAdjoinRoot`,
`effectiveNumberField`, `effectiveRatFunc`, `effectiveCentralBase`), and computable fixed-size
matrix determinants (`matDetFixed`).

## Main definitions

- `Papers.arxiv_2607_02751.polyVal`, `polyAdd`, `polyMul`, `polyDivMod`, `polyDvdBool`,
  `polyGcd`: computable polynomial operations over any `EffectiveField`.
- `Papers.arxiv_2607_02751.effectiveAdjoinRoot`, `effectiveNumberField`, `effectiveRatFunc`,
  `effectiveCentralBase`: effective field constructions.
- `Papers.arxiv_2607_02751.matDetFixed`: computable determinant of fixed-size `m × m` matrices.

## Main results

- `Papers.arxiv_2607_02751.polyDivMod_eq_div_mod`, `polyDvdBool_iff`, `polyGcd_spec`,
  `val_matDetFixed`, and their corresponding `Computable` theorems.
-/

public section

open scoped Polynomial NumberField
open TauCeti

namespace Papers.arxiv_2607_02751

section SymPolySection

/-! ### Computable Univariate Polynomials Over Any `EffectiveField` -/

variable {F : Type*} [Field F] (E : EffectiveField F)

/-- Decode a coefficient list `[c_0, c_1, …, c_d]` as `c_0 + c_1 X + … + c_d X^d ∈ F[X]`. -/
noncomputable def polyVal (cs : List E.Code) : F[X] :=
  cs.foldr (fun c acc => Polynomial.C (E.val c) + Polynomial.X * acc) 0

/-- Code for the zero polynomial `0 ∈ F[X]`. -/
def polyZero : List E.Code := []
/-- Code for the unit polynomial `1 ∈ F[X]`. -/
def polyOne : List E.Code := [E.one]
/-- Code for the constant polynomial `C c ∈ F[X]`. -/
def polyC (c : E.Code) : List E.Code := [c]
/-- Code for the indeterminate `X ∈ F[X]`. -/
def polyX : List E.Code := [E.zero, E.one]

/-- Coefficientwise polynomial addition on codes. -/
def polyAdd (p q : List E.Code) : List E.Code :=
  (List.range (max p.length q.length)).map fun i =>
    E.add (p.getD i E.zero) (q.getD i E.zero)

/-- Coefficientwise polynomial negation on codes. -/
def polyNeg (p : List E.Code) : List E.Code := p.map E.neg

/-- Coefficientwise polynomial subtraction on codes. -/
def polySub (p q : List E.Code) : List E.Code := polyAdd E p (polyNeg E q)

/-- Scalar multiplication of a polynomial code by a field code `c`. -/
def polyScale (c : E.Code) (p : List E.Code) : List E.Code := p.map (E.mul c)

/-- Polynomial multiplication on codes. -/
def polyMul (p q : List E.Code) : List E.Code :=
  p.foldr (fun a acc => polyAdd E (polyScale E a q) (E.zero :: acc)) []

/-- Natural-number power of a polynomial code. -/
def polyPow (p : List E.Code) : ℕ → List E.Code
  | 0 => polyOne E
  | n + 1 => polyMul E (polyPow p n) p

/-- Horner evaluation of a polynomial code at a field code `a`. -/
def polyEval (p : List E.Code) (a : E.Code) : E.Code :=
  p.foldr (fun c acc => E.add c (E.mul a acc)) E.zero

/-- Semantic equality decision procedure on polynomial codes. -/
def polyEqb (p q : List E.Code) : Bool :=
  (List.range (max p.length q.length)).all fun i =>
    E.eqb (p.getD i E.zero) (q.getD i E.zero)

/-- Semantic zero test on polynomial codes. -/
def polyIsZero (p : List E.Code) : Bool := p.all E.isZero

/-- Semantic degree (`natDegree`) of a polynomial code. -/
def polyDeg (p : List E.Code) : ℕ :=
  (List.range p.length).foldl
    (fun acc i => cond (E.isZero (p.getD i E.zero)) acc i) 0

/-- Leading coefficient code of a polynomial code. -/
def polyLeadCoeff (p : List E.Code) : E.Code := p.getD (polyDeg E p) E.zero

/-- Semantic monicity test on polynomial codes. -/
def polyIsMonic (p : List E.Code) : Bool :=
  !(polyIsZero E p) && E.eqb (polyLeadCoeff E p) E.one

/-- Monic associate of a polynomial code (sending `0 ↦ []`). -/
def polyMonicAssociate (p : List E.Code) : List E.Code :=
  cond (polyIsZero E p) [] (polyScale E (E.inv (polyLeadCoeff E p)) p)

/-- Product of a list of polynomial codes. -/
def polyProdList (l : List (List E.Code)) : List E.Code :=
  l.foldr (polyMul E) (polyOne E)

theorem polyVal_nil : polyVal E [] = 0 := by rw [polyVal]; rfl

theorem polyVal_cons (c : E.Code) (cs : List E.Code) :
    polyVal E (c :: cs) = Polynomial.C (E.val c) + Polynomial.X * polyVal E cs := by
  rw [polyVal]; rfl

theorem polyVal_coeff (p : List E.Code) (i : ℕ) :
    (polyVal E p).coeff i = E.val (p.getD i E.zero) := by
  induction p generalizing i with
  | nil => simp [polyVal_nil, E.val_zero]
  | cons c cs ih =>
    rw [polyVal_cons, Polynomial.coeff_add, Polynomial.coeff_C]
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_X_mul, ih i]

theorem polyVal_zero : polyVal E (polyZero E) = 0 := polyVal_nil E

theorem polyVal_one : polyVal E (polyOne E) = 1 := by
  rw [polyOne, polyVal_cons, polyVal_nil, mul_zero, add_zero, E.val_one, map_one]

theorem polyVal_C (c : E.Code) : polyVal E (polyC E c) = Polynomial.C (E.val c) := by
  rw [polyC, polyVal_cons, polyVal_nil, mul_zero, add_zero]

theorem polyVal_X : polyVal E (polyX E) = Polynomial.X := by
  rw [polyX, polyVal_cons, polyVal_cons, polyVal_nil, mul_zero, add_zero, E.val_zero, E.val_one,
    map_zero, map_one, zero_add, mul_one]

theorem polyVal_add (p q : List E.Code) :
    polyVal E (polyAdd E p q) = polyVal E p + polyVal E q := by
  ext i
  rw [Polynomial.coeff_add, polyVal_coeff, polyVal_coeff, polyVal_coeff, polyAdd]
  by_cases hi : i < max p.length q.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, E.val_add]
  · have hmax : max p.length q.length ≤ i := not_lt.mp hi
    have hp : p.length ≤ i := le_trans (le_max_left _ _) hmax
    have hq : q.length ≤ i := le_trans (le_max_right _ _) hmax
    have hlen : (List.map (fun i => E.add (p.getD i E.zero) (q.getD i E.zero))
        (List.range (max p.length q.length))).length ≤ i := by
      simp only [List.length_map, List.length_range]; exact hmax
    rw [list_getD_of_le _ _ hlen, list_getD_of_le _ _ hp,
      list_getD_of_le _ _ hq, E.val_zero, add_zero]

theorem polyVal_neg (p : List E.Code) : polyVal E (polyNeg E p) = -polyVal E p := by
  induction p with
  | nil => rw [polyNeg, List.map_nil, polyVal_nil, neg_zero]
  | cons c cs ih =>
    rw [polyNeg, List.map_cons, polyVal_cons, polyVal_cons, E.val_neg, map_neg, ← polyNeg, ih]
    ring

theorem polyVal_sub (p q : List E.Code) :
    polyVal E (polySub E p q) = polyVal E p - polyVal E q := by
  rw [polySub, polyVal_add, polyVal_neg, sub_eq_add_neg]

theorem polyVal_scale (c : E.Code) (p : List E.Code) :
    polyVal E (polyScale E c p) = Polynomial.C (E.val c) * polyVal E p := by
  induction p with
  | nil => rw [polyScale, List.map_nil, polyVal_nil, mul_zero]
  | cons a t ih =>
    rw [polyScale, List.map_cons, polyVal_cons, polyVal_cons, E.val_mul, map_mul, ← polyScale, ih]
    ring

theorem polyVal_mul (p q : List E.Code) :
    polyVal E (polyMul E p q) = polyVal E p * polyVal E q := by
  induction p with
  | nil => rw [polyMul, List.foldr_nil, polyVal_nil, zero_mul]
  | cons a t ih =>
    rw [polyMul, List.foldr_cons, polyVal_add, polyVal_scale, polyVal_cons, E.val_zero,
      map_zero, zero_add, ← polyMul, ih, polyVal_cons]
    ring

theorem polyVal_pow (p : List E.Code) (n : ℕ) :
    polyVal E (polyPow E p n) = polyVal E p ^ n := by
  induction n with
  | zero => exact polyVal_one E
  | succ n ih => rw [polyPow, polyVal_mul, ih, pow_succ]

theorem polyVal_eval (p : List E.Code) (a : E.Code) :
    E.val (polyEval E p a) = (polyVal E p).eval (E.val a) := by
  induction p with
  | nil => rw [polyEval, List.foldr_nil, E.val_zero, polyVal_nil, Polynomial.eval_zero]
  | cons c cs ih =>
    rw [polyEval, List.foldr_cons, E.val_add, E.val_mul, ← polyEval, ih, polyVal_cons,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

theorem polyVal_prodList (l : List (List E.Code)) :
    polyVal E (polyProdList E l) = (l.map (polyVal E)).prod := by
  induction l with
  | nil => exact polyVal_one E
  | cons p t ih =>
    rw [polyProdList, List.foldr_cons, polyVal_mul, ← polyProdList, ih, List.map_cons,
      List.prod_cons]

theorem polyEqb_iff (p q : List E.Code) :
    polyEqb E p q = true ↔ polyVal E p = polyVal E q := by
  simp only [polyEqb, List.all_eq_true, List.mem_range, E.eqb_iff, ← polyVal_coeff]
  constructor
  · intro h
    ext i
    by_cases hi : i < max p.length q.length
    · exact h i hi
    · have hmax : max p.length q.length ≤ i := not_lt.mp hi
      have hp : p.length ≤ i := le_trans (le_max_left _ _) hmax
      have hq : q.length ≤ i := le_trans (le_max_right _ _) hmax
      rw [polyVal_coeff, polyVal_coeff, list_getD_of_le _ _ hp, list_getD_of_le _ _ hq]
  · intro h i _
    rw [h]

theorem polyIsZero_iff (p : List E.Code) :
    polyIsZero E p = true ↔ polyVal E p = 0 := by
  simp only [polyIsZero, List.all_eq_true, E.isZero_iff]
  constructor
  · intro h
    ext i
    rw [polyVal_coeff, Polynomial.coeff_zero]
    by_cases hi : i < p.length
    · rw [list_getD_of_lt _ _ hi]
      exact h p[i] (List.getElem_mem hi)
    · rw [list_getD_of_le _ _ (not_lt.mp hi), E.val_zero]
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hcoeff := congrArg (fun f : F[X] => f.coeff i) h
    rw [polyVal_coeff, list_getD_of_lt _ _ hi, Polynomial.coeff_zero] at hcoeff
    exact hcoeff

theorem polyDeg_eq_natDegree (p : List E.Code) :
    polyDeg E p = (polyVal E p).natDegree := by
  classical
  have hfold : ∀ k ≤ p.length,
      (List.range k).foldl (fun acc i => cond (E.isZero (p.getD i E.zero)) acc i) 0 =
        if h : ∃ i < k, E.val (p.getD i E.zero) ≠ 0 then
          Finset.max' ((Finset.range k).filter fun i => E.val (p.getD i E.zero) ≠ 0) (by
            obtain ⟨i, hi, hne⟩ := h
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩)
        else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk)]
      by_cases hkz : E.val (p.getD k E.zero) = 0
      · have htrue : E.isZero (p.getD k E.zero) = true := (E.isZero_iff _).mpr hkz
        simp only [htrue, Bool.cond_true]
        have hfilt : ((Finset.range (k + 1)).filter fun i => E.val (p.getD i E.zero) ≠ 0) =
            ((Finset.range k).filter fun i => E.val (p.getD i E.zero) ≠ 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨hi | rfl, hne⟩
            · exact ⟨hi, hne⟩
            · exact absurd hkz hne
          · rintro ⟨hi, hne⟩
            exact ⟨Or.inl hi, hne⟩
        by_cases hex : ∃ i < k, E.val (p.getD i E.zero) ≠ 0
        · have hex' : ∃ i < k + 1, E.val (p.getD i E.zero) ≠ 0 := by
            obtain ⟨i, hi, hne⟩ := hex; exact ⟨i, Nat.lt_succ_of_lt hi, hne⟩
          simp only [hex, hex', ↓reduceDIte]
          congr 1
          exact hfilt.symm
        · have hex' : ¬ ∃ i < k + 1, E.val (p.getD i E.zero) ≠ 0 := by
            rintro ⟨i, hi, hne⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hex ⟨i, hlt, hne⟩
            · exact hne hkz
          simp only [hex, hex', ↓reduceDIte]
      · have hfalse : E.isZero (p.getD k E.zero) = false :=
          Bool.eq_false_iff.mpr fun h => hkz ((E.isZero_iff _).mp h)
        have hex' : ∃ i < k + 1, E.val (p.getD i E.zero) ≠ 0 := ⟨k, Nat.lt_succ_self k, hkz⟩
        simp only [hfalse, Bool.cond_false, hex', ↓reduceDIte]
        symm
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun i hi => ?_
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          omega
        · exact Finset.le_max' _ k
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hkz⟩)
  rw [polyDeg, hfold p.length (le_refl _)]
  by_cases hex : ∃ i < p.length, E.val (p.getD i E.zero) ≠ 0
  · simp only [hex, ↓reduceDIte]
    apply le_antisymm
    · have hmem := Finset.max'_mem
        ((Finset.range p.length).filter fun i => E.val (p.getD i E.zero) ≠ 0) (by
          obtain ⟨i, hi, hne⟩ := hex
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩)
      have hne := (Finset.mem_filter.mp hmem).2
      rw [← polyVal_coeff] at hne
      exact Polynomial.le_natDegree_of_ne_zero hne
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [polyVal_coeff]
      by_cases hnp : n < p.length
      · by_contra hne
        have hle := Finset.le_max'
          ((Finset.range p.length).filter fun i => E.val (p.getD i E.zero) ≠ 0) n
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnp, hne⟩)
        omega
      · rw [list_getD_of_le _ _ (not_lt.mp hnp), E.val_zero]
  · simp only [hex, ↓reduceDIte]
    have hp0 : polyVal E p = 0 := by
      ext i
      rw [polyVal_coeff, Polynomial.coeff_zero]
      by_cases hi : i < p.length
      · by_contra hne; exact hex ⟨i, hi, hne⟩
      · rw [list_getD_of_le _ _ (not_lt.mp hi), E.val_zero]
    simp [hp0]

theorem polyLeadCoeff_val (p : List E.Code) :
    E.val (polyLeadCoeff E p) = (polyVal E p).leadingCoeff := by
  rw [polyLeadCoeff, ← polyVal_coeff, polyDeg_eq_natDegree, Polynomial.coeff_natDegree]

theorem polyIsMonic_iff (p : List E.Code) :
    polyIsMonic E p = true ↔ (polyVal E p).Monic := by
  simp only [polyIsMonic, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, polyIsZero_iff, E.eqb_iff, polyLeadCoeff_val, E.val_one]
  constructor
  · exact fun ⟨_, hlc⟩ => hlc
  · intro hM
    exact ⟨hM.ne_zero, hM.leadingCoeff⟩

theorem polyVal_monicAssociate {p : List E.Code} (hp : polyVal E p ≠ 0) :
    polyVal E (polyMonicAssociate E p) =
      Polynomial.C (polyVal E p).leadingCoeff⁻¹ * polyVal E p ∧
    (polyVal E (polyMonicAssociate E p)).Monic := by
  have hz : polyIsZero E p = false := Bool.eq_false_iff.mpr fun h => hp ((polyIsZero_iff E p).mp h)
  have hval : polyVal E (polyMonicAssociate E p) =
      Polynomial.C (polyVal E p).leadingCoeff⁻¹ * polyVal E p := by
    simp [polyMonicAssociate, hz, polyVal_scale, E.val_inv, polyLeadCoeff_val]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlc : (polyVal E p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ hlc]

theorem polySurj (f : F[X]) : ∃ p : List E.Code, polyVal E p = f := by
  refine ⟨(List.range (f.natDegree + 1)).map fun i => E.rep (f.coeff i), ?_⟩
  ext i
  rw [polyVal_coeff]
  by_cases hi : i < f.natDegree + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, E.val_rep]
  · have hlen : ((List.range (f.natDegree + 1)).map fun i => E.rep (f.coeff i)).length ≤ i := by
      simp only [List.length_map, List.length_range]; omega
    rw [list_getD_of_le _ _ hlen, E.val_zero]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem comp_polyAdd : @Computable₂ (List E.Code) (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
    (polyAdd E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_map
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_max.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.fst)
        (Primrec.list_length.to_comp.comp Computable.snd)))
    (E.comp_add.comp
      ((Primrec.list_getD E.zero).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD E.zero).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)).to₂

theorem comp_polyNeg : @Computable (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (polyNeg E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_map Computable.id (E.comp_neg.comp Computable.snd).to₂

theorem comp_polySub : @Computable₂ (List E.Code) (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
    (polySub E) := by
  let _ : Primcodable E.Code := E.prim
  exact (comp_polyAdd E).comp Computable.fst ((comp_polyNeg E).comp Computable.snd)

theorem comp_polyScale : @Computable₂ E.Code (List E.Code) (List E.Code)
    E.prim (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (polyScale E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_map Computable.snd
    (E.comp_mul.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

private theorem comp_polyMul_aux {C : Type} [Primcodable C] (z : C)
    (addL : List C → List C → List C) (scaleL : C → List C → List C)
    (hadd : Computable₂ addL) (hscale : Computable₂ scaleL) :
    Computable₂ (fun (p q : List C) =>
      p.foldr (fun a acc => addL (scaleL a q) (z :: acc)) []) := by
  have hcons : Computable fun p : (List C × List C) × (C × List C) => z :: p.2.2 :=
    Computable₂.comp Primrec.list_cons.to_comp (Computable.const z)
      (Computable.snd.comp Computable.snd)
  have hsc : Computable fun p : (List C × List C) × (C × List C) => scaleL p.2.1 p.1.2 :=
    Computable₂.comp hscale (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.fst)
  have hstep : Computable₂ fun (pq : List C × List C) (s : C × List C) =>
      addL (scaleL s.1 pq.2) (z :: s.2) :=
    Computable₂.comp hadd hsc hcons
  exact computable_list_foldr Computable.fst (Computable.const ([] : List C)) hstep

theorem comp_polyMul : @Computable₂ (List E.Code) (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
    (polyMul E) :=
  @comp_polyMul_aux E.Code E.prim E.zero (polyAdd E) (polyScale E)
    (comp_polyAdd E) (comp_polyScale E)

theorem comp_polyEval : @Computable₂ (List E.Code) E.Code E.Code
    (@Primcodable.list _ E.prim) E.prim E.prim (polyEval E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldr Computable.fst (Computable.const E.zero)
    (E.comp_add.comp (Computable.fst.comp Computable.snd)
      (E.comp_mul.comp (Computable.snd.comp Computable.fst)
        (Computable.snd.comp Computable.snd))).to₂

theorem comp_polyEqb : @Computable₂ (List E.Code) (List E.Code) Bool
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) _ (polyEqb E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_all
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_max.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.fst)
        (Primrec.list_length.to_comp.comp Computable.snd)))
    (E.comp_eqb.comp
      ((Primrec.list_getD E.zero).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD E.zero).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)).to₂

theorem comp_polyIsZero : @Computable (List E.Code) Bool
    (@Primcodable.list _ E.prim) _ (polyIsZero E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_all Computable.id (E.comp_isZero.comp Computable.snd).to₂

theorem comp_polyDeg : @Computable (List E.Code) ℕ
    (@Primcodable.list _ E.prim) _ (polyDeg E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldl
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp))
    (Computable.const 0)
    (Computable.cond
      (E.comp_isZero.comp ((Primrec.list_getD E.zero).to_comp.comp Computable.fst
        (Computable.snd.comp Computable.snd)))
      (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

theorem comp_polyLeadCoeff : @Computable (List E.Code) E.Code
    (@Primcodable.list _ E.prim) E.prim (polyLeadCoeff E) := by
  let _ : Primcodable E.Code := E.prim
  exact (Primrec.list_getD E.zero).to_comp.comp Computable.id (comp_polyDeg E)

theorem comp_polyIsMonic : @Computable (List E.Code) Bool
    (@Primcodable.list _ E.prim) _ (polyIsMonic E) := by
  let _ : Primcodable E.Code := E.prim
  exact Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (comp_polyIsZero E))
    (E.comp_eqb.comp (comp_polyLeadCoeff E) (Computable.const E.one))

theorem comp_polyMonicAssociate : @Computable (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (polyMonicAssociate E) := by
  let _ : Primcodable E.Code := E.prim
  exact Computable.cond (comp_polyIsZero E) (Computable.const [])
    ((comp_polyScale E).comp (E.comp_inv.comp (comp_polyLeadCoeff E)) Computable.id)

theorem comp_polyProdList : @Computable (List (List E.Code)) (List E.Code)
    (@Primcodable.list _ (@Primcodable.list _ E.prim)) (@Primcodable.list _ E.prim)
    (polyProdList E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldr Computable.id (Computable.const (polyOne E))
    ((comp_polyMul E).comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

private def polyDivModCheck (ab qr : List E.Code × List E.Code) : Bool :=
  cond (polyIsZero E ab.2)
    (polyEqb E qr.1 [] && polyEqb E qr.2 ab.1)
    (polyEqb E ab.1 (polyAdd E (polyMul E qr.1 ab.2) qr.2) &&
      (polyIsZero E qr.2 || decide (polyDeg E qr.2 < polyDeg E ab.2)))

private theorem polyDivModCheck_dom (ab : List E.Code × List E.Code) :
    ∃ qr, polyDivModCheck E ab qr = true := by
  rcases ab with ⟨p, q⟩
  by_cases hq : polyIsZero E q = true
  · exact ⟨([], p), by simp [polyDivModCheck, hq, (polyEqb_iff E _ _).mpr rfl]⟩
  · have hq0 : polyVal E q ≠ 0 := fun hz => hq ((polyIsZero_iff E q).mpr hz)
    obtain ⟨qc, hqc⟩ := polySurj E (polyVal E p / polyVal E q)
    obtain ⟨rc, hrc⟩ := polySurj E (polyVal E p % polyVal E q)
    refine ⟨(qc, rc), ?_⟩
    have hqf : polyIsZero E q = false := Bool.eq_false_iff.mpr hq
    simp only [polyDivModCheck, hqf, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true,
      polyEqb_iff, polyVal_add, polyVal_mul, hqc, hrc, polyIsZero_iff, decide_eq_true_eq,
      polyDeg_eq_natDegree]
    refine ⟨?_, ?_⟩
    · rw [mul_comm, EuclideanDomain.div_add_mod]
    · by_cases hr0 : polyVal E p % polyVal E q = 0
      · exact Or.inl hr0
      · exact Or.inr (Polynomial.natDegree_mod_lt _ (by
          intro hdeg; exact hr0 (by
            have hunit : IsUnit (polyVal E q) :=
              Polynomial.isUnit_iff_degree_eq_zero.mpr (by
                rw [Polynomial.degree_eq_natDegree hq0, hdeg]; rfl)
            exact EuclideanDomain.mod_eq_zero.mpr hunit.dvd)))

/-- Computable Euclidean division with remainder `(q, r)` in `F[X]` via certified μ-search. -/
noncomputable def polyDivMod (a b : List E.Code) : List E.Code × List E.Code :=
  let _ : Primcodable E.Code := E.prim
  searchWitness (polyDivModCheck E) (polyDivModCheck_dom E) (a, b)

theorem polyDivMod_spec (a b : List E.Code) :
    polyVal E a = polyVal E (polyDivMod E a b).1 * polyVal E b + polyVal E (polyDivMod E a b).2 ∧
    (polyVal E b ≠ 0 →
      polyVal E (polyDivMod E a b).2 = 0 ∨
        (polyVal E (polyDivMod E a b).2).natDegree < (polyVal E b).natDegree) := by
  let _ : Primcodable E.Code := E.prim
  have hsp : polyDivModCheck E (a, b) (polyDivMod E a b) = true :=
    searchWitness_spec (polyDivModCheck E) (polyDivModCheck_dom E) (a, b)
  unfold polyDivModCheck at hsp
  cases hb : polyIsZero E b
  · rw [hb, Bool.cond_false] at hsp
    simp only [Bool.and_eq_true, Bool.or_eq_true, polyEqb_iff, polyVal_add, polyVal_mul,
      polyIsZero_iff, decide_eq_true_eq, polyDeg_eq_natDegree] at hsp
    exact ⟨hsp.1, fun _ => hsp.2⟩
  · rw [hb, Bool.cond_true] at hsp
    simp only [Bool.and_eq_true, polyEqb_iff, polyVal_nil] at hsp
    have hb0 : polyVal E b = 0 := (polyIsZero_iff E b).mp hb
    exact ⟨by rw [hb0, mul_zero, zero_add, hsp.2], fun hne => absurd hb0 hne⟩

theorem polyDivMod_fst_of_zero_right {a b : List E.Code} (hb : polyVal E b = 0) :
    polyVal E (polyDivMod E a b).1 = 0 := by
  let _ : Primcodable E.Code := E.prim
  have hsp : polyDivModCheck E (a, b) (polyDivMod E a b) = true :=
    searchWitness_spec (polyDivModCheck E) (polyDivModCheck_dom E) (a, b)
  unfold polyDivModCheck at hsp
  have hbt : polyIsZero E b = true := (polyIsZero_iff E b).mpr hb
  rw [hbt, Bool.cond_true, Bool.and_eq_true, polyEqb_iff, polyVal_nil] at hsp
  exact hsp.1

theorem polyDivMod_eq_div_mod {a b : List E.Code} (hb : polyVal E b ≠ 0) :
    polyVal E (polyDivMod E a b).1 = polyVal E a / polyVal E b ∧
    polyVal E (polyDivMod E a b).2 = polyVal E a % polyVal E b := by
  obtain ⟨heq, hrem⟩ := polyDivMod_spec E a b
  have hrlt := hrem hb
  have hmod : polyVal E a % polyVal E b = polyVal E (polyDivMod E a b).2 := by
    have h1 := EuclideanDomain.div_add_mod (polyVal E a) (polyVal E b)
    have hdiff : polyVal E b * (polyVal E (polyDivMod E a b).1 - polyVal E a / polyVal E b) =
        polyVal E a % polyVal E b - polyVal E (polyDivMod E a b).2 := by
      have h2 : polyVal E b * (polyVal E a / polyVal E b) + polyVal E a % polyVal E b =
          polyVal E b * polyVal E (polyDivMod E a b).1 + polyVal E (polyDivMod E a b).2 := by
        rw [h1, heq, mul_comm (polyVal E b)]
      linear_combination -h2
    by_contra hne
    have hsub0 : polyVal E a % polyVal E b - polyVal E (polyDivMod E a b).2 ≠ 0 :=
      sub_ne_zero.mpr hne
    have hq0 : polyVal E (polyDivMod E a b).1 - polyVal E a / polyVal E b ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hdiff; exact hsub0 hdiff.symm
    have hdeg_lhs : (polyVal E b).natDegree ≤
        (polyVal E b * (polyVal E (polyDivMod E a b).1 - polyVal E a / polyVal E b)).natDegree := by
      rw [Polynomial.natDegree_mul hb hq0]; omega
    rw [hdiff] at hdeg_lhs
    have hdeg_rhs : (polyVal E a % polyVal E b - polyVal E (polyDivMod E a b).2).natDegree <
        (polyVal E b).natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · by_cases h0 : polyVal E a % polyVal E b = 0
        · rw [h0, Polynomial.natDegree_zero]
          rcases hrlt with hr0 | hlt
          · exact absurd (by rw [h0, hr0]) hne
          · omega
        · exact Polynomial.natDegree_mod_lt _ (by
            intro hdeg
            exact h0 (EuclideanDomain.mod_eq_zero.mpr
              (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
                rw [Polynomial.degree_eq_natDegree hb, hdeg]; rfl)).dvd))
      · rcases hrlt with hr0 | hlt
        · rw [hr0, Polynomial.natDegree_zero]
          by_cases h0 : polyVal E a % polyVal E b = 0
          · exact absurd (by rw [h0, hr0]) hne
          · have := Polynomial.natDegree_mod_lt (polyVal E a) (by
              intro hdeg
              exact h0 (EuclideanDomain.mod_eq_zero.mpr
                (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
                  rw [Polynomial.degree_eq_natDegree hb, hdeg]; rfl)).dvd))
            omega
        · exact hlt
    omega
  refine ⟨?_, hmod.symm⟩
  have h1 := EuclideanDomain.div_add_mod (polyVal E a) (polyVal E b)
  rw [hmod] at h1
  have hmul : polyVal E (polyDivMod E a b).1 * polyVal E b =
      (polyVal E a / polyVal E b) * polyVal E b := by
    have h2 : polyVal E (polyDivMod E a b).1 * polyVal E b + polyVal E (polyDivMod E a b).2 =
        (polyVal E a / polyVal E b) * polyVal E b + polyVal E (polyDivMod E a b).2 := by
      rw [← heq, mul_comm (polyVal E a / polyVal E b), h1]
    exact add_right_cancel h2
  exact mul_right_cancel₀ hb hmul

theorem comp_polyDivMod : @Computable₂ (List E.Code) (List E.Code)
    (List E.Code × List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
    (@Primcodable.prod _ _ (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))
    (polyDivMod E) := by
  let _ : Primcodable E.Code := E.prim
  refine computable_searchWitness ?_
  exact Computable.cond ((comp_polyIsZero E).comp (Computable.snd.comp Computable.fst))
    (Primrec.and.to_comp.comp
      ((comp_polyEqb E).comp (Computable.fst.comp Computable.snd) (Computable.const []))
      ((comp_polyEqb E).comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)))
    (Primrec.and.to_comp.comp
      ((comp_polyEqb E).comp (Computable.fst.comp Computable.fst)
        ((comp_polyAdd E).comp
          ((comp_polyMul E).comp (Computable.fst.comp Computable.snd)
            (Computable.snd.comp Computable.fst))
          (Computable.snd.comp Computable.snd)))
      (Primrec.or.to_comp.comp
        ((comp_polyIsZero E).comp (Computable.snd.comp Computable.snd))
        (Primrec.nat_lt.decide.to_comp.comp
          ((comp_polyDeg E).comp (Computable.snd.comp Computable.snd))
          ((comp_polyDeg E).comp (Computable.snd.comp Computable.fst)))))

/-- Computable divisibility decision `a ∣ b` in `F[X]`. -/
noncomputable def polyDvdBool (a b : List E.Code) : Bool :=
  cond (polyIsZero E a) (polyIsZero E b) (polyIsZero E (polyDivMod E b a).2)

theorem polyDvdBool_iff (a b : List E.Code) :
    polyDvdBool E a b = true ↔ polyVal E a ∣ polyVal E b := by
  cases ha : polyIsZero E a
  · have ha0 : polyVal E a ≠ 0 := fun hz =>
      Bool.false_ne_true (ha ▸ (polyIsZero_iff E a).mpr hz)
    simp only [polyDvdBool, ha, Bool.cond_false, polyIsZero_iff]
    rw [(polyDivMod_eq_div_mod E ha0).2, EuclideanDomain.mod_eq_zero]
  · have ha0 : polyVal E a = 0 := (polyIsZero_iff E a).mp ha
    simp only [polyDvdBool, ha, Bool.cond_true, polyIsZero_iff, ha0, zero_dvd_iff]

theorem comp_polyDvdBool : @Computable₂ (List E.Code) (List E.Code) Bool
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) _ (polyDvdBool E) := by
  let _ : Primcodable E.Code := E.prim
  exact Computable.cond ((comp_polyIsZero E).comp Computable.fst)
    ((comp_polyIsZero E).comp Computable.snd)
    ((comp_polyIsZero E).comp (Computable.snd.comp ((comp_polyDivMod E).comp
      Computable.snd Computable.fst)))

private def polyGcdCheck (ab : List E.Code × List E.Code)
    (w : List E.Code × List E.Code × List E.Code × List E.Code × List E.Code) : Bool :=
  let g := w.1; let u := w.2.1; let v := w.2.2.1; let qa := w.2.2.2.1; let qb := w.2.2.2.2
  cond (polyIsZero E ab.1 && polyIsZero E ab.2)
    (polyIsZero E g)
    (polyIsMonic E g &&
      polyEqb E ab.1 (polyMul E qa g) &&
      polyEqb E ab.2 (polyMul E qb g) &&
      polyEqb E (polyAdd E (polyMul E u ab.1) (polyMul E v ab.2)) g)

private theorem polyGcdCheck_dom (ab : List E.Code × List E.Code) :
    ∃ w, polyGcdCheck E ab w = true := by
  classical
  rcases ab with ⟨p, q⟩
  by_cases hpq : polyIsZero E p = true ∧ polyIsZero E q = true
  · refine ⟨([], [], [], [], []), ?_⟩
    rw [polyGcdCheck, hpq.1, hpq.2]
    rfl
  · have hne : polyVal E p ≠ 0 ∨ polyVal E q ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq ⟨(polyIsZero_iff E p).mpr h.1, (polyIsZero_iff E q).mpr h.2⟩
    let g0 := EuclideanDomain.gcd (polyVal E p) (polyVal E q)
    have hg0_ne : g0 ≠ 0 := by
      intro hz
      rcases hne with hp0 | hq0
      · exact hp0 (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
      · exact hq0 (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right _ _))
    let c := g0.leadingCoeff⁻¹
    let g := Polynomial.C c * g0
    have hgM : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne)]
    obtain ⟨qa0, hqa0⟩ := EuclideanDomain.gcd_dvd_left (polyVal E p) (polyVal E q)
    obtain ⟨qb0, hqb0⟩ := EuclideanDomain.gcd_dvd_right (polyVal E p) (polyVal E q)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (polyVal E p) (polyVal E q)
    obtain ⟨gc, hgc⟩ := polySurj E g
    obtain ⟨uc, huc⟩ := polySurj E
      (Polynomial.C c * EuclideanDomain.gcdA (polyVal E p) (polyVal E q))
    obtain ⟨vc, hvc⟩ := polySurj E
      (Polynomial.C c * EuclideanDomain.gcdB (polyVal E p) (polyVal E q))
    obtain ⟨qac, hqac⟩ := polySurj E (Polynomial.C g0.leadingCoeff * qa0)
    obtain ⟨qbc, hqbc⟩ := polySurj E (Polynomial.C g0.leadingCoeff * qb0)
    refine ⟨(gc, uc, vc, qac, qbc), ?_⟩
    have hcond : (polyIsZero E p && polyIsZero E q) = false :=
      Bool.eq_false_iff.mpr fun h => hpq (Bool.and_eq_true_iff.mp h)
    simp only [polyGcdCheck, hcond, Bool.cond_false, Bool.and_eq_true, polyIsMonic_iff,
      polyEqb_iff, polyVal_mul, polyVal_add, hgc, huc, hvc, hqac, hqbc]
    have hcinv : Polynomial.C g0.leadingCoeff * Polynomial.C c = (1 : F[X]) := by
      rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one]
    refine ⟨⟨⟨hgM, ?_⟩, ?_⟩, ?_⟩
    · calc polyVal E p = g0 * qa0 := hqa0
        _ = (Polynomial.C g0.leadingCoeff * Polynomial.C c) * (g0 * qa0) := by rw [hcinv, one_mul]
        _ = Polynomial.C g0.leadingCoeff * qa0 * g := by simp only [g]; ring
    · calc polyVal E q = g0 * qb0 := hqb0
        _ = (Polynomial.C g0.leadingCoeff * Polynomial.C c) * (g0 * qb0) := by rw [hcinv, one_mul]
        _ = Polynomial.C g0.leadingCoeff * qb0 * g := by simp only [g]; ring
    · calc Polynomial.C c * EuclideanDomain.gcdA (polyVal E p) (polyVal E q) * polyVal E p +
            Polynomial.C c * EuclideanDomain.gcdB (polyVal E p) (polyVal E q) * polyVal E q
          = Polynomial.C c * (polyVal E p * EuclideanDomain.gcdA (polyVal E p) (polyVal E q) +
              polyVal E q * EuclideanDomain.gcdB (polyVal E p) (polyVal E q)) := by ring
        _ = Polynomial.C c * g0 := by rw [← hbez]

/-- Computable monic gcd in `F[X]` certified via a Bézout witness `(g, u, v, qa, qb)`. -/
noncomputable def polyGcd (a b : List E.Code) : List E.Code :=
  let _ : Primcodable E.Code := E.prim
  (searchWitness (polyGcdCheck E) (polyGcdCheck_dom E) (a, b)).1

theorem polyGcd_spec (a b : List E.Code) :
    polyVal E (polyGcd E a b) ∣ polyVal E a ∧
    polyVal E (polyGcd E a b) ∣ polyVal E b ∧
    (∀ d : F[X], d ∣ polyVal E a → d ∣ polyVal E b → d ∣ polyVal E (polyGcd E a b)) ∧
    ((polyVal E a ≠ 0 ∨ polyVal E b ≠ 0) → (polyVal E (polyGcd E a b)).Monic) := by
  let _ : Primcodable E.Code := E.prim
  set w := searchWitness (polyGcdCheck E) (polyGcdCheck_dom E) (a, b)
  have hsp : polyGcdCheck E (a, b) w = true :=
    searchWitness_spec (polyGcdCheck E) (polyGcdCheck_dom E) (a, b)
  unfold polyGcdCheck at hsp
  cases hab : (polyIsZero E a && polyIsZero E b)
  · rw [hab, Bool.cond_false] at hsp
    simp only [Bool.and_eq_true, polyIsMonic_iff, polyEqb_iff, polyVal_mul, polyVal_add] at hsp
    rcases hsp with ⟨⟨⟨hgM, hqa⟩, hqb⟩, hbez⟩
    change polyVal E w.1 ∣ polyVal E a ∧ polyVal E w.1 ∣ polyVal E b ∧
      (∀ d : F[X], d ∣ polyVal E a → d ∣ polyVal E b → d ∣ polyVal E w.1) ∧
      ((polyVal E a ≠ 0 ∨ polyVal E b ≠ 0) → (polyVal E w.1).Monic)
    refine ⟨⟨_, by rw [mul_comm]; exact hqa⟩, ⟨_, by rw [mul_comm]; exact hqb⟩, ?_, fun _ => hgM⟩
    intro d hda hdb
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hda _) (dvd_mul_of_dvd_right hdb _)
  · rw [hab, Bool.cond_true, polyIsZero_iff] at hsp
    have ⟨ha0, hb0⟩ := Bool.and_eq_true_iff.mp hab
    have hva : polyVal E a = 0 := (polyIsZero_iff E a).mp ha0
    have hvb : polyVal E b = 0 := (polyIsZero_iff E b).mp hb0
    change polyVal E w.1 ∣ polyVal E a ∧ polyVal E w.1 ∣ polyVal E b ∧
      (∀ d : F[X], d ∣ polyVal E a → d ∣ polyVal E b → d ∣ polyVal E w.1) ∧
      ((polyVal E a ≠ 0 ∨ polyVal E b ≠ 0) → (polyVal E w.1).Monic)
    simp [hsp, hva, hvb]

theorem comp_polyGcd : @Computable₂ (List E.Code) (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
    (polyGcd E) := by
  let _ : Primcodable E.Code := E.prim
  refine Computable.fst.comp (computable_searchWitness ?_)
  let p_a := Computable.fst.comp (Computable.fst (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code))
  let p_b := Computable.snd.comp (Computable.fst (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code))
  let p_g := Computable.fst.comp (Computable.snd (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code))
  let p_u := Computable.fst.comp (Computable.snd.comp (Computable.snd
    (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code)))
  let p_v := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd
    (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code))))
  let p_qa := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code)))))
  let p_qb := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd (α := (List E.Code × List E.Code))
    (β := List E.Code × List E.Code × List E.Code × List E.Code × List E.Code)))))
  exact Computable.cond
    (Primrec.and.to_comp.comp ((comp_polyIsZero E).comp p_a) ((comp_polyIsZero E).comp p_b))
    ((comp_polyIsZero E).comp p_g)
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          ((comp_polyIsMonic E).comp p_g)
          ((comp_polyEqb E).comp p_a ((comp_polyMul E).comp p_qa p_g)))
        ((comp_polyEqb E).comp p_b ((comp_polyMul E).comp p_qb p_g)))
      ((comp_polyEqb E).comp
        ((comp_polyAdd E).comp ((comp_polyMul E).comp p_u p_a) ((comp_polyMul E).comp p_v p_b))
        p_g))

end SymPolySection

section FieldConstructions

/-! ### Effective Simple Algebraic Extensions, Number Fields, and Rational Function Fields -/

/-- Effective presentation of a simple algebraic extension `AdjoinRoot P = F[X] / (P)`. -/
noncomputable def effectiveAdjoinRoot {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [hP : Fact (Irreducible P)] : EffectiveField (AdjoinRoot P) := by
  let _ : Primcodable E.Code := E.prim
  let pCode : List E.Code := (polySurj E P).choose
  have hpCode : polyVal E pCode = P := (polySurj E P).choose_spec
  refine EffectiveField.mkWithSearchInv (List E.Code) inferInstance
    (fun c => AdjoinRoot.mk P (polyVal E c))
    (polyZero E) (polyOne E) (polyAdd E) (polyNeg E) (polyMul E)
    (fun a b => polyDvdBool E pCode (polySub E a b))
    (by simp [polyVal_zero])
    (by simp [polyVal_one])
    (fun x y => by simp [polyVal_add])
    (fun x => by simp [polyVal_neg])
    (fun x y => by simp [polyVal_mul])
    (fun x y => by
      rw [polyDvdBool_iff, hpCode, polyVal_sub, ← sub_eq_zero, ← map_sub]
      exact (AdjoinRoot.mk_eq_zero (f := P) (g := polyVal E x - polyVal E y)).symm)
    (fun a => by
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
      obtain ⟨c, hc⟩ := polySurj E f
      exact ⟨c, by rw [hc]⟩)
    (comp_polyAdd E) (comp_polyNeg E) (comp_polyMul E)
    ((comp_polyDvdBool E).comp (Computable.const pCode) (comp_polySub E))

/-- Effective presentation of any algebraic number field `K / ℚ` via the Primitive Element
Theorem (`Field.exists_primitive_element ℚ K`). -/
noncomputable def effectiveNumberField (K : Type*) [Field K] [NumberField K] :
    EffectiveField K := by
  let α := (Field.exists_primitive_element ℚ K).choose
  have hα : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ :=
    (Field.exists_primitive_element ℚ K).choose_spec
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have : Fact (Irreducible (minpoly ℚ α)) := ⟨hirr⟩
  let e1 : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α} : Set K) :=
    IntermediateField.adjoinRootEquivAdjoin ℚ hint
  let e2 : IntermediateField.adjoin ℚ ({α} : Set K) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  exact EffectiveField.ofRingEquiv (effectiveAdjoinRoot effectiveRat (minpoly ℚ α))
    (e1.trans e2).toRingEquiv

/-- Effective presentation of the rational function field `RatFunc F = F(t)` over an effective
constant field `F`. Pairs `(p, q)` with `q = 0` denote `0`. -/
noncomputable def effectiveRatFunc {F : Type*} [Field F] (E : EffectiveField F) :
    EffectiveField (RatFunc F) := by
  let _ : Primcodable E.Code := E.prim
  let valFn : List E.Code × List E.Code → RatFunc F := fun pq =>
    algebraMap F[X] (RatFunc F) (polyVal E pq.1) / algebraMap F[X] (RatFunc F) (polyVal E pq.2)
  let addFn : (List E.Code × List E.Code) → (List E.Code × List E.Code) →
      (List E.Code × List E.Code) := fun a b =>
    cond (polyIsZero E a.2) b
      (cond (polyIsZero E b.2) a
        (polyAdd E (polyMul E a.1 b.2) (polyMul E b.1 a.2), polyMul E a.2 b.2))
  let negFn : (List E.Code × List E.Code) → (List E.Code × List E.Code) := fun a =>
    (polyNeg E a.1, a.2)
  let mulFn : (List E.Code × List E.Code) → (List E.Code × List E.Code) →
      (List E.Code × List E.Code) := fun a b =>
    (polyMul E a.1 b.1, polyMul E a.2 b.2)
  let invFn : (List E.Code × List E.Code) → (List E.Code × List E.Code) := fun a =>
    (a.2, a.1)
  let eqbFn : (List E.Code × List E.Code) → (List E.Code × List E.Code) → Bool := fun a b =>
    cond (polyIsZero E a.2)
      (polyIsZero E b.1 || polyIsZero E b.2)
      (cond (polyIsZero E b.2)
        (polyIsZero E a.1)
        (polyEqb E (polyMul E a.1 b.2) (polyMul E b.1 a.2)))
  refine
    { Code := List E.Code × List E.Code
      prim := inferInstance
      val := valFn
      zero := (polyZero E, polyOne E)
      one := (polyOne E, polyOne E)
      add := addFn
      neg := negFn
      mul := mulFn
      inv := invFn
      eqb := eqbFn
      val_zero := by simp [valFn, polyVal_zero, polyVal_one]
      val_one := by simp [valFn, polyVal_one]
      val_add := fun a b => by
        dsimp only [addFn]
        cases ha : polyIsZero E a.2
        · cases hb : polyIsZero E b.2
          · simp only [Bool.cond_false, valFn, polyVal_add, polyVal_mul, map_add, map_mul]
            have ha0 : algebraMap F[X] (RatFunc F) (polyVal E a.2) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun hz =>
                Bool.false_ne_true (ha ▸ (polyIsZero_iff E a.2).mpr hz)
            have hb0 : algebraMap F[X] (RatFunc F) (polyVal E b.2) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun hz =>
                Bool.false_ne_true (hb ▸ (polyIsZero_iff E b.2).mpr hz)
            rw [div_add_div _ _ ha0 hb0, mul_comm (algebraMap F[X] (RatFunc F) (polyVal E a.2))
              (algebraMap F[X] (RatFunc F) (polyVal E b.1))]
          · have hb0 : polyVal E b.2 = 0 := (polyIsZero_iff E b.2).mp hb
            simp [valFn, hb0]
        · have ha0 : polyVal E a.2 = 0 := (polyIsZero_iff E a.2).mp ha
          simp [valFn, ha0]
      val_neg := fun a => by simp [negFn, valFn, polyVal_neg, neg_div]
      val_mul := fun a b => by
        simp [mulFn, valFn, polyVal_mul, div_mul_div_comm]
      val_inv := fun a => by simp [invFn, valFn, inv_div]
      eqb_iff := fun a b => by
        dsimp only [eqbFn, valFn]
        cases ha : polyIsZero E a.2
        · have ha0 : algebraMap F[X] (RatFunc F) (polyVal E a.2) ≠ 0 :=
            RatFunc.algebraMap_ne_zero fun hz =>
              Bool.false_ne_true (ha ▸ (polyIsZero_iff E a.2).mpr hz)
          cases hb : polyIsZero E b.2
          · have hb0 : algebraMap F[X] (RatFunc F) (polyVal E b.2) ≠ 0 :=
              RatFunc.algebraMap_ne_zero fun hz =>
                Bool.false_ne_true (hb ▸ (polyIsZero_iff E b.2).mpr hz)
            simp only [Bool.cond_false, polyEqb_iff, polyVal_mul]
            rw [div_eq_div_iff ha0 hb0, ← map_mul, ← map_mul,
              (RatFunc.algebraMap_injective F).eq_iff]
          · have hb0 : polyVal E b.2 = 0 := (polyIsZero_iff E b.2).mp hb
            simp only [Bool.cond_false, Bool.cond_true, hb0, map_zero, div_zero, polyIsZero_iff,
              div_eq_zero_iff, ha0, or_false, map_eq_zero_iff _ (RatFunc.algebraMap_injective F)]
        · have ha0 : polyVal E a.2 = 0 := (polyIsZero_iff E a.2).mp ha
          simp only [Bool.cond_true, ha0, map_zero, div_zero, Bool.or_eq_true, polyIsZero_iff,
            eq_comm (a := (0 : RatFunc F)), div_eq_zero_iff,
            map_eq_zero_iff _ (RatFunc.algebraMap_injective F)]
      surj := fun r => by
        obtain ⟨pc, hpc⟩ := polySurj E r.num
        obtain ⟨qc, hqc⟩ := polySurj E r.denom
        exact ⟨(pc, qc), by simp [valFn, hpc, hqc, RatFunc.num_div_denom]⟩
      comp_add :=
        Computable.cond ((comp_polyIsZero E).comp (Computable.snd.comp Computable.fst))
          Computable.snd
          (Computable.cond ((comp_polyIsZero E).comp (Computable.snd.comp Computable.snd))
            Computable.fst
            (Computable.pair
              ((comp_polyAdd E).comp
                ((comp_polyMul E).comp (Computable.fst.comp Computable.fst)
                  (Computable.snd.comp Computable.snd))
                ((comp_polyMul E).comp (Computable.fst.comp Computable.snd)
                  (Computable.snd.comp Computable.fst)))
              ((comp_polyMul E).comp (Computable.snd.comp Computable.fst)
                (Computable.snd.comp Computable.snd))))
      comp_neg := Computable.pair ((comp_polyNeg E).comp Computable.fst) Computable.snd
      comp_mul := Computable.pair
        ((comp_polyMul E).comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        ((comp_polyMul E).comp (Computable.snd.comp Computable.fst)
          (Computable.snd.comp Computable.snd))
      comp_inv := Computable.pair Computable.snd Computable.fst
      comp_eqb :=
        Computable.cond ((comp_polyIsZero E).comp (Computable.snd.comp Computable.fst))
          (Primrec.or.to_comp.comp
            ((comp_polyIsZero E).comp (Computable.fst.comp Computable.snd))
            ((comp_polyIsZero E).comp (Computable.snd.comp Computable.snd)))
          (Computable.cond ((comp_polyIsZero E).comp (Computable.snd.comp Computable.snd))
            ((comp_polyIsZero E).comp (Computable.fst.comp Computable.fst))
            ((comp_polyEqb E).comp
              ((comp_polyMul E).comp (Computable.fst.comp Computable.fst)
                (Computable.snd.comp Computable.snd))
              ((comp_polyMul E).comp (Computable.fst.comp Computable.snd)
                (Computable.snd.comp Computable.fst)))) }

/-- Effective presentation of the central subfield `CentralBase K m = K(T) ⊂ K(t)`. -/
noncomputable def effectiveCentralBase {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) : EffectiveField (CentralBase K m) :=
  EffectiveField.ofRingEquiv (effectiveRatFunc E) (centralBaseEquivRatFunc K hm).toRingEquiv

/-- Action of `t ↦ ω t` on univariate polynomial codes: `c_i ↦ ω^i c_i`. -/
def dilatePolyCode {K : Type*} [Field K] (E : EffectiveField K) (ω_code : E.Code)
    (p : List E.Code) : List E.Code :=
  (List.range p.length).map fun i => E.mul (E.pow ω_code i) (p.getD i E.zero)

theorem polyVal_dilatePolyCode {K : Type*} [Field K] (E : EffectiveField K) {ω : K}
    {ω_code : E.Code} (hωc : E.val ω_code = ω) (p : List E.Code) :
    polyVal E (dilatePolyCode E ω_code p) =
      (polyVal E p).comp (Polynomial.C ω * Polynomial.X) := by
  ext i
  rw [polyVal_coeff, dilatePolyCode]
  have hcomp : ((polyVal E p).comp (Polynomial.C ω * Polynomial.X)).coeff i =
      ω ^ i * (polyVal E p).coeff i := by
    induction p generalizing i with
    | nil => simp [polyVal_nil]
    | cons c cs ih =>
      rw [polyVal_cons, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
        Polynomial.X_comp, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_add,
        Polynomial.coeff_C]
      cases i with
      | zero =>
        simp [mul_assoc]
      | succ i =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, ih i, pow_succ']
  rw [hcomp, polyVal_coeff]
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, E.val_mul, E.val_pow, hωc]
  · rw [list_getD_of_le _ _ (by simp only [List.length_map, List.length_range]; exact not_lt.mp hi),
      list_getD_of_le _ _ (not_lt.mp hi), E.val_zero, mul_zero]

theorem comp_dilatePolyCode {K : Type*} [Field K] (E : EffectiveField K) (ω_code : E.Code) :
    @Computable (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
      (dilatePolyCode E ω_code) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_map
    (Primrec.list_range.to_comp.comp Primrec.list_length.to_comp)
    (E.comp_mul.comp
      (E.comp_pow.comp (Computable.const ω_code) Computable.snd)
      ((Primrec.list_getD E.zero).to_comp.comp Computable.fst Computable.snd)).to₂

/-- Computable dilation action `t ↦ ω t` on `(effectiveRatFunc E).Code`. -/
noncomputable def effectiveRatFunc_dilate {K : Type*} [Field K] (E : EffectiveField K)
    (ω_code : E.Code) : (effectiveRatFunc E).Code → (effectiveRatFunc E).Code :=
  fun pq => (dilatePolyCode E ω_code pq.1, dilatePolyCode E ω_code pq.2)

theorem effectiveRatFunc_dilate_val {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {ω_code : E.Code} (hωc : E.val ω_code = ω) (c : (effectiveRatFunc E).Code) :
    (effectiveRatFunc E).val (effectiveRatFunc_dilate E ω_code c) =
      dilationAut hω hm ((effectiveRatFunc E).val c) := by
  have hmap : ∀ p : K[X],
      dilationAut hω hm (algebraMap K[X] (RatFunc K) p) =
        algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C ω * Polynomial.X)) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [Polynomial.add_comp, map_add, ihp, ihq]
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, dilationAut_X]
      have hC : dilationAut hω hm (RatFunc.C a) = RatFunc.C a := by
        rw [← RatFunc.algebraMap_eq_C]
        exact AlgEquiv.commutes (dilationAut hω hm) a
      rw [hC]
  change algebraMap K[X] (RatFunc K) (polyVal E (dilatePolyCode E ω_code c.1)) /
      algebraMap K[X] (RatFunc K) (polyVal E (dilatePolyCode E ω_code c.2)) =
    dilationAut hω hm (algebraMap K[X] (RatFunc K) (polyVal E c.1) /
      algebraMap K[X] (RatFunc K) (polyVal E c.2))
  rw [polyVal_dilatePolyCode E hωc, polyVal_dilatePolyCode E hωc, map_div₀, hmap, hmap]

theorem comp_effectiveRatFunc_dilate {K : Type*} [Field K] (E : EffectiveField K)
    (ω_code : E.Code) :
    @Computable (effectiveRatFunc E).Code (effectiveRatFunc E).Code
      (effectiveRatFunc E).prim (effectiveRatFunc E).prim
      (effectiveRatFunc_dilate E ω_code) := by
  let _ : Primcodable E.Code := E.prim
  change @Computable (List E.Code × List E.Code) (List E.Code × List E.Code) _ _
    (fun pq => (dilatePolyCode E ω_code pq.1, dilatePolyCode E ω_code pq.2))
  exact Computable.pair
    ((comp_dilatePolyCode E ω_code).comp Computable.fst)
    ((comp_dilatePolyCode E ω_code).comp Computable.snd)

/-- Semantic code bridge `List E.Code → (effectiveAdjoinRoot E P).Code`. -/
noncomputable def effectiveAdjoinRoot_mk {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] (p : List E.Code) :
    (effectiveAdjoinRoot E P).Code :=
  EffectiveField.mkWithSearchInv_toCode p

/-- Semantic code bridge `(effectiveAdjoinRoot E P).Code → List E.Code`. -/
noncomputable def effectiveAdjoinRoot_poly {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] (c : (effectiveAdjoinRoot E P).Code) :
    List E.Code :=
  EffectiveField.mkWithSearchInv_ofCode c

theorem effectiveAdjoinRoot_mk_val {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] (p : List E.Code) :
    (effectiveAdjoinRoot E P).val (effectiveAdjoinRoot_mk E P p) =
      AdjoinRoot.mk P (polyVal E p) :=
  EffectiveField.mkWithSearchInv_val_toCode p

theorem effectiveAdjoinRoot_poly_val {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] (c : (effectiveAdjoinRoot E P).Code) :
    AdjoinRoot.mk P (polyVal E (effectiveAdjoinRoot_poly E P c)) =
      (effectiveAdjoinRoot E P).val c :=
  EffectiveField.mkWithSearchInv_val_ofCode c

theorem comp_effectiveAdjoinRoot_mk {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] :
    @Computable (List E.Code) (effectiveAdjoinRoot E P).Code
      (@Primcodable.list _ E.prim) (effectiveAdjoinRoot E P).prim
      (effectiveAdjoinRoot_mk E P) :=
  EffectiveField.comp_mkWithSearchInv_toCode

theorem comp_effectiveAdjoinRoot_poly {F : Type*} [Field F] (E : EffectiveField F)
    (P : F[X]) [Fact (Irreducible P)] :
    @Computable (effectiveAdjoinRoot E P).Code (List E.Code)
      (effectiveAdjoinRoot E P).prim (@Primcodable.list _ E.prim)
      (effectiveAdjoinRoot_poly E P) :=
  EffectiveField.comp_mkWithSearchInv_ofCode

/-- Computable dilation action `θ_a ↦ ω θ_a` on
`(effectiveAdjoinRoot E (kummerPoly K m a)).Code`. -/
noncomputable def effectiveKummer_dilate {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))] (ω_code : E.Code)
    (c : (effectiveAdjoinRoot E (kummerPoly K m a)).Code) :
    (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
  effectiveAdjoinRoot_mk E (kummerPoly K m a)
    (dilatePolyCode E ω_code (effectiveAdjoinRoot_poly E (kummerPoly K m a) c))

theorem effectiveKummer_dilate_val {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (a : K) [hka : Fact (Irreducible (kummerPoly K m a))]
    {ω_code : E.Code} (hωc : E.val ω_code = ω)
    (c : (effectiveAdjoinRoot E (kummerPoly K m a)).Code) :
    (effectiveAdjoinRoot E (kummerPoly K m a)).val (effectiveKummer_dilate E m a ω_code c) =
      sigmaA hω hm a ((effectiveAdjoinRoot E (kummerPoly K m a)).val c) := by
  have hroot : AdjoinRoot.root (kummerPoly K m a) = theta K m a := by
    rw [← powerBasis_gen_eq_theta K m a hka.out.ne_zero, AdjoinRoot.powerBasis_gen]
  have hmap : ∀ p : K[X],
      sigmaA hω hm a (AdjoinRoot.mk (kummerPoly K m a) p) =
        AdjoinRoot.mk (kummerPoly K m a) (p.comp (Polynomial.C ω * Polynomial.X)) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [Polynomial.add_comp, map_add, ihp, ihq]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        hroot]
      have hof : ∀ x : K, AdjoinRoot.of (kummerPoly K m a) x =
          algebraMap K (KummerField K m a) x := fun _ => rfl
      rw [hof c, hof ω, AlgEquiv.commutes, sigmaA_theta]
  rw [effectiveKummer_dilate, effectiveAdjoinRoot_mk_val, polyVal_dilatePolyCode E hωc,
    ← hmap, effectiveAdjoinRoot_poly_val]

theorem comp_effectiveKummer_dilate {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))] (ω_code : E.Code) :
    @Computable (effectiveAdjoinRoot E (kummerPoly K m a)).Code
      (effectiveAdjoinRoot E (kummerPoly K m a)).Code
      (effectiveAdjoinRoot E (kummerPoly K m a)).prim
      (effectiveAdjoinRoot E (kummerPoly K m a)).prim
      (effectiveKummer_dilate E m a ω_code) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
    (effectiveAdjoinRoot E (kummerPoly K m a)).prim
  exact (comp_effectiveAdjoinRoot_mk E (kummerPoly K m a)).comp
    ((comp_dilatePolyCode E ω_code).comp (comp_effectiveAdjoinRoot_poly E (kummerPoly K m a)))

/-- Semantic code bridge `List E.Code × List E.Code → (effectiveRatFunc E).Code`. -/
noncomputable def effectiveRatFunc_mk {F : Type*} [Field F] (E : EffectiveField F)
    (pq : List E.Code × List E.Code) : (effectiveRatFunc E).Code := pq

/-- Semantic code bridge `(effectiveRatFunc E).Code → List E.Code × List E.Code`. -/
noncomputable def effectiveRatFunc_parts {F : Type*} [Field F] (E : EffectiveField F)
    (c : (effectiveRatFunc E).Code) : List E.Code × List E.Code := c

theorem effectiveRatFunc_mk_val {F : Type*} [Field F] (E : EffectiveField F)
    (pq : List E.Code × List E.Code) :
    (effectiveRatFunc E).val (effectiveRatFunc_mk E pq) =
      algebraMap F[X] (RatFunc F) (polyVal E pq.1) /
        algebraMap F[X] (RatFunc F) (polyVal E pq.2) := by
  rw [effectiveRatFunc_mk]; rfl

theorem effectiveRatFunc_parts_val {F : Type*} [Field F] (E : EffectiveField F)
    (c : (effectiveRatFunc E).Code) :
    algebraMap F[X] (RatFunc F) (polyVal E (effectiveRatFunc_parts E c).1) /
      algebraMap F[X] (RatFunc F) (polyVal E (effectiveRatFunc_parts E c).2) =
      (effectiveRatFunc E).val c := by
  rw [effectiveRatFunc_parts]; rfl

theorem comp_effectiveRatFunc_mk {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List E.Code × List E.Code) (effectiveRatFunc E).Code
      (@Primcodable.prod _ _ (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))
      (effectiveRatFunc E).prim (effectiveRatFunc_mk E) := by
  let _ : Primcodable E.Code := E.prim
  exact @Computable.id (List E.Code × List E.Code) _

theorem comp_effectiveRatFunc_parts {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (effectiveRatFunc E).Code (List E.Code × List E.Code)
      (effectiveRatFunc E).prim
      (@Primcodable.prod _ _ (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))
      (effectiveRatFunc_parts E) := by
  let _ : Primcodable E.Code := E.prim
  exact @Computable.id (List E.Code × List E.Code) _

/-- Semantic code bridge `(effectiveRatFunc E).Code → (effectiveCentralBase E hm).Code`. -/
noncomputable def ratFuncToCentralCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveRatFunc E).Code) :
    (effectiveCentralBase E hm).Code :=
  EffectiveField.ofRingEquiv_toCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv c

/-- Semantic code bridge `(effectiveCentralBase E hm).Code → (effectiveRatFunc E).Code`. -/
noncomputable def centralToRatFuncCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveCentralBase E hm).Code) :
    (effectiveRatFunc E).Code :=
  EffectiveField.ofRingEquiv_ofCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv c

theorem ratFuncToCentralCode_val {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveRatFunc E).Code) :
    (effectiveCentralBase E hm).val (ratFuncToCentralCode E hm c) =
      centralBaseEquivRatFunc K hm ((effectiveRatFunc E).val c) :=
  EffectiveField.ofRingEquiv_val_toCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv c

theorem centralToRatFuncCode_val {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveCentralBase E hm).Code) :
    (effectiveRatFunc E).val (centralToRatFuncCode E hm c) =
      (centralBaseEquivRatFunc K hm).symm ((effectiveCentralBase E hm).val c) :=
  EffectiveField.ofRingEquiv_val_ofCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv c

theorem comp_ratFuncToCentralCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) :
    @Computable (effectiveRatFunc E).Code (effectiveCentralBase E hm).Code
      (effectiveRatFunc E).prim (effectiveCentralBase E hm).prim
      (ratFuncToCentralCode E hm) :=
  EffectiveField.comp_ofRingEquiv_toCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv

theorem comp_centralToRatFuncCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) :
    @Computable (effectiveCentralBase E hm).Code (effectiveRatFunc E).Code
      (effectiveCentralBase E hm).prim (effectiveRatFunc E).prim
      (centralToRatFuncCode E hm) :=
  EffectiveField.comp_ofRingEquiv_ofCode (effectiveRatFunc E)
    (centralBaseEquivRatFunc K hm).toRingEquiv

end FieldConstructions

section MatrixDeterminant

/-! ### Computable Fixed-Size Matrix Determinants (`matDetFixed`) -/

/-- Delete row `0` and column `j` from a list-of-lists matrix. -/
def matMinorRowZero {α : Type*} (M : List (List α)) (j : ℕ) : List (List α) :=
  M.tail.map fun row => row.take j ++ row.drop (j + 1)

theorem comp_matMinorRowZero {α : Type*} [Primcodable α] :
    Computable₂ (@matMinorRowZero α) :=
  computable_list_map (Primrec.list_tail.to_comp.comp Computable.fst)
    (Primrec.list_append.to_comp.comp
      (computable_list_take.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (computable_list_drop.comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))
        Computable.snd)).to₂

/-- Computable determinant of a fixed-size `m × m` matrix over an `EffectiveField`, via Laplace
expansion along row `0`. -/
def matDetFixed {F : Type*} [Field F] (E : EffectiveField F) :
    ℕ → List (List E.Code) → E.Code
  | 0, _ => E.one
  | m + 1, M =>
    let row0 := M.getD 0 []
    E.sumList ((List.range (m + 1)).map fun j =>
      let term := E.mul (row0.getD j E.zero) (matDetFixed E m (matMinorRowZero M j))
      cond (Nat.bodd j) (E.neg term) term)

theorem comp_matDetFixed {F : Type*} [Field F] (E : EffectiveField F) (m : ℕ) :
    @Computable (List (List E.Code)) E.Code
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) E.prim (matDetFixed E m) := by
  let _ : Primcodable E.Code := E.prim
  induction m with
  | zero => exact Computable.const E.one
  | succ m ih =>
    refine E.comp_sumList.comp (computable_list_map (Computable.const (List.range (m + 1))) ?_)
    have hterm : Computable₂ fun (M : List (List E.Code)) (j : ℕ) =>
        E.mul ((M.getD 0 []).getD j E.zero) (matDetFixed E m (matMinorRowZero M j)) :=
      E.comp_mul.comp
        ((Primrec.list_getD E.zero).to_comp.comp
          ((Primrec.list_getD ([] : List E.Code)).to_comp.comp Computable.fst (Computable.const 0))
          Computable.snd)
        (ih.comp (comp_matMinorRowZero.comp Computable.fst Computable.snd))
    exact Computable.cond (Primrec.nat_bodd.to_comp.comp Computable.snd)
      (E.comp_neg.comp hterm) hterm

theorem val_matDetFixed {F : Type*} [Field F] (E : EffectiveField F) :
    ∀ (m : ℕ) (M : List (List E.Code)),
      E.val (matDetFixed E m M) =
        (Matrix.of fun (i j : Fin m) => E.val ((M.getD i.1 []).getD j.1 E.zero)).det
  | 0, _ => by simp [matDetFixed, E.val_one]
  | m + 1, M => by
    rw [matDetFixed, E.val_sumList, Matrix.det_succ_row_zero]
    have hsum_range : ∀ (n : ℕ) (f : ℕ → F),
        ((List.range n).map f).sum = ∑ j : Fin n, f j.1 := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Fin.sum_univ_castSucc]
        rfl
    rw [List.map_map, hsum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Matrix.of_apply, Fin.val_zero]
    have hminor :
        (Matrix.of fun (i k : Fin m) =>
          E.val (((matMinorRowZero M j.1).getD i.1 []).getD k.1 E.zero)) =
        (Matrix.of fun (i k : Fin (m + 1)) =>
          E.val ((M.getD i.1 []).getD k.1 E.zero)).submatrix Fin.succ j.succAbove := by
      ext i k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, matMinorRowZero]
      have hrow : (M.tail.map fun row => row.take j.1 ++ row.drop (j.1 + 1)).getD i.1 [] =
          (M.getD (i.1 + 1) []).take j.1 ++ (M.getD (i.1 + 1) []).drop (j.1 + 1) := by
        cases M with
        | nil => simp
        | cons r rs =>
          by_cases hi : i.1 < rs.length
          · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
          · have hle : rs.length ≤ i.1 := not_lt.mp hi
            rw [list_getD_of_le _ _ (by simp only [List.length_map, List.tail_cons]; exact hle)]
            rw [list_getD_of_le (r :: rs) _ (by simp only [List.length_cons]; omega)]
            simp
      rw [hrow]
      by_cases hkj : k.1 < j.1
      · have hsucc : (j.succAbove k).1 = k.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by exact hkj)]; rfl
        rw [hsucc]
        set row := M.getD (i.1 + 1) []
        by_cases hkrow : k.1 < row.length
        · have htk : k.1 < (row.take j.1).length := by simp; omega
          rw [list_getD_of_lt _ _ (Nat.lt_of_lt_of_le htk (by simp)),
            List.getElem_append_left htk, List.getElem_take, list_getD_of_lt _ _ hkrow]
        · have hle : row.length ≤ k.1 := not_lt.mp hkrow
          have hlen : (row.take j.1 ++ row.drop (j.1 + 1)).length ≤ k.1 := by
            simp; omega
          rw [list_getD_of_le _ _ hlen, list_getD_of_le _ _ hle]
      · have hge : j.1 ≤ k.1 := not_lt.mp hkj
        have hsucc : (j.succAbove k).1 = k.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by exact hge)]; rfl
        rw [hsucc]
        set row := M.getD (i.1 + 1) []
        by_cases hkrow : k.1 + 1 < row.length
        · have hltj : j.1 < row.length := by omega
          have htklen : (row.take j.1).length = j.1 := by simp [Nat.min_eq_left (le_of_lt hltj)]
          have hlen : k.1 < (row.take j.1 ++ row.drop (j.1 + 1)).length := by simp; omega
          rw [list_getD_of_lt _ _ hlen, List.getElem_append_right (by omega),
            list_getD_of_lt _ _ hkrow]
          simp only [List.getElem_drop, htklen, show j.1 + 1 + (k.1 - j.1) = k.1 + 1 by omega]
        · have hle : row.length ≤ k.1 + 1 := not_lt.mp hkrow
          have hlen : (row.take j.1 ++ row.drop (j.1 + 1)).length ≤ k.1 := by simp; omega
          rw [list_getD_of_le _ _ hlen, list_getD_of_le _ _ hle]
    rw [← hminor, ← val_matDetFixed E m (matMinorRowZero M j.1)]
    have hpow : (-1 : F) ^ (j : ℕ) = if Nat.bodd (j : ℕ) then -1 else 1 := by
      rcases Nat.even_or_odd (j : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hb : Nat.bodd (j : ℕ) = false := by
          rw [hr, ← two_mul, Nat.bodd_mul]; rfl
        rw [hb, hr, ← two_mul, pow_mul]; simp
      · have hb : Nat.bodd (j : ℕ) = true := by
          rw [hr, Nat.bodd_add, Nat.bodd_mul]; rfl
        rw [hb, hr, pow_succ, pow_mul]; simp
    rw [hpow]
    cases hb : Nat.bodd (j : ℕ)
    · simp [E.val_mul]
    · simp [E.val_neg, E.val_mul]

end MatrixDeterminant

end Papers.arxiv_2607_02751
