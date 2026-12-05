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

public import Papers.arxiv_2607_02751.EffectiveFactoring
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Commutative Polynomial Factorization over Algebraic Number Fields `K`

This file provides genuine Turing-computable (`Mathlib.Computability.Computable`) algorithms for:
1. Formal derivatives and characteristic-zero squarefree testing (`polyDeriv`, `isSquarefreePoly`);
2. `ℚ`-basis coordinate extraction and the Trager polynomial norm `N_{K[X]/ℚ[X]}(f)` via
   `matDetFixed` over `ℚ(X)`;
3. Trager irreducibility testing (`isIrredNumberFieldPoly`) and complete factorization into monic
   irreducibles (`factorNumberFieldPoly`) in `K[X]` for any algebraic number field `K`.

## Main definitions

- `Papers.arxiv_2607_02751.polyDeriv`, `isSquarefreePoly`: derivative and squarefree test.
- `Papers.arxiv_2607_02751.numberFieldCoords`, `polyNormRat`, `polyShift`: Trager norm and shift.
- `Papers.arxiv_2607_02751.isIrredNumberFieldPoly`, `factorNumberFieldPoly`: Trager factoring in
  `K[X]`.

## Main results

- `Papers.arxiv_2607_02751.isSquarefreePoly_iff`, `comp_isSquarefreePoly`.
- `Papers.arxiv_2607_02751.polyNormRat_map_eq_prod_embeddings`, `comp_polyNormRat`.
- `Papers.arxiv_2607_02751.isIrredNumberFieldPoly_iff`, `comp_isIrredNumberFieldPoly`.
- `Papers.arxiv_2607_02751.factorNumberFieldPoly_spec`, `comp_factorNumberFieldPoly`.
-/

public section

open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

section TragerNumberField

/-! ### Effective Derivative, Squarefree Test, and Trager Factorization in `K[X]` -/

/-- Formal derivative of a polynomial code `p ∈ F[X]`. -/
def polyDeriv {F : Type*} [Field F] (E : EffectiveField F) (p : List E.Code) : List E.Code :=
  (List.range (p.length - 1)).map fun i => E.mul (natCode E (i + 1)) (p.getD (i + 1) E.zero)

theorem polyVal_deriv {F : Type*} [Field F] (E : EffectiveField F) (p : List E.Code) :
    polyVal E (polyDeriv E p) = Polynomial.derivative (polyVal E p) := by
  ext i
  rw [polyVal_coeff, Polynomial.coeff_derivative, polyVal_coeff, polyDeriv]
  by_cases hi : i < p.length - 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, E.val_mul, val_natCode, mul_comm,
      Nat.cast_add, Nat.cast_one]
  · rw [list_getD_of_le _ _ (by simp only [List.length_map, List.length_range]; exact not_lt.mp hi),
      list_getD_of_le _ _ (by omega), E.val_zero, zero_mul]

theorem comp_polyDeriv {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (polyDeriv E) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_map
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_sub.to_comp.comp Primrec.list_length.to_comp (Computable.const 1)))
    (E.comp_mul.comp
      ((comp_natCode E).comp (Primrec.succ.to_comp.comp Computable.snd))
      ((Primrec.list_getD E.zero).to_comp.comp Computable.fst
        (Primrec.succ.to_comp.comp Computable.snd))).to₂

/-- Computable squarefree test in characteristic zero: `p ≠ 0` and `deg(gcd(p, p')) = 0`. -/
noncomputable def isSquarefreePoly {F : Type*} [Field F] (E : EffectiveField F)
    (p : List E.Code) : Bool :=
  !(polyIsZero E p) && (polyDeg E (polyGcd E p (polyDeriv E p)) == 0)

theorem isSquarefreePoly_iff {F : Type*} [Field F] [CharZero F] (E : EffectiveField F)
    (p : List E.Code) :
    isSquarefreePoly E p = true ↔ Squarefree (polyVal E p) := by
  classical
  rw [isSquarefreePoly, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    polyIsZero_iff, beq_iff_eq, polyDeg_eq_natDegree]
  have ⟨hd1, hd2, hgcd, hmon⟩ := polyGcd_spec E p (polyDeriv E p)
  rw [polyVal_deriv] at hd2 hgcd
  constructor
  · rintro ⟨hp0, hdeg0⟩
    have hM := hmon (Or.inl hp0)
    have hg1 : polyVal E (polyGcd E p (polyDeriv E p)) = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hM hdeg0
    have hsep : (polyVal E p).Separable := by
      rw [Polynomial.Separable]
      -- `IsCoprime p p'` follows because `gcd(p, p') = 1` in the PID `F[X]`
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (polyVal E p) (Polynomial.derivative (polyVal E p))
      have hdvd1 : EuclideanDomain.gcd (polyVal E p) (Polynomial.derivative (polyVal E p)) ∣ 1 := by
        rw [← hg1]
        exact hgcd _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      rcases hdvd1 with ⟨u, hu⟩
      refine ⟨u * EuclideanDomain.gcdA (polyVal E p) (Polynomial.derivative (polyVal E p)),
        u * EuclideanDomain.gcdB (polyVal E p) (Polynomial.derivative (polyVal E p)), ?_⟩
      calc u * EuclideanDomain.gcdA _ _ * polyVal E p +
            u * EuclideanDomain.gcdB _ _ * Polynomial.derivative (polyVal E p)
          = u * (polyVal E p * EuclideanDomain.gcdA _ _ +
              Polynomial.derivative (polyVal E p) * EuclideanDomain.gcdB _ _) := by ring
        _ = u * EuclideanDomain.gcd (polyVal E p) (Polynomial.derivative (polyVal E p)) := by
            rw [← hbez]
        _ = 1 := by rw [mul_comm, ← hu]
    exact hsep.squarefree
  · intro hsq
    have hp0 : polyVal E p ≠ 0 := hsq.ne_zero
    refine ⟨hp0, ?_⟩
    have hsep : (polyVal E p).Separable := PerfectField.separable_iff_squarefree.mpr hsq
    rcases hsep with ⟨u, v, huv⟩
    have hg_dvd1 : polyVal E (polyGcd E p (polyDeriv E p)) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v)
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hg_dvd1)

theorem comp_isSquarefreePoly {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List E.Code) Bool (@Primcodable.list _ E.prim) _ (isSquarefreePoly E) := by
  let _ : Primcodable E.Code := E.prim
  exact Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (comp_polyIsZero E))
    (Primrec.beq.to_comp.comp
      ((comp_polyDeg E).comp ((comp_polyGcd E).comp Computable.id (comp_polyDeriv E)))
      (Computable.const 0))

/-! ### Computable `ℚ`-Basis Coordinates and Trager Norm over a Number Field `K` -/

private noncomputable def basisCoordsCheck {K : Type*} [Field K]
    (E : EffectiveField K) (bCodes : List E.Code) (c : E.Code) (rs : List SymRat) : Bool :=
  (rs.length == bCodes.length) &&
    E.eqb c (E.sumList ((List.range bCodes.length).map fun i =>
      E.mul (ratToCode E (rs.getD i (false, 0, 0))) (bCodes.getD i E.zero)))

private theorem basisCoordsCheck_dom {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K)
    (bCodes : List E.Code) (hlen : bCodes.length = Module.finrank ℚ K)
    (hb : ∀ i : Fin (Module.finrank ℚ K), E.val (bCodes.getD i.1 E.zero) = b i) (c : E.Code) :
    ∃ rs : List SymRat, basisCoordsCheck E bCodes c rs = true := by
  let n := Module.finrank ℚ K
  let rs : List SymRat := (List.range n).map fun i =>
    if hi : i < n then codeToSymRat (effectiveRat.rep (b.repr (E.val c) ⟨i, hi⟩))
    else (false, 0, 0)
  refine ⟨rs, ?_⟩
  rw [basisCoordsCheck, Bool.and_eq_true, beq_iff_eq, E.eqb_iff, E.val_sumList]
  refine ⟨by simp [rs, hlen, n], ?_⟩
  have hsum : ∀ (m : ℕ) (g : ℕ → K), ((List.range m).map g).sum = ∑ j : Fin m, g j.1 := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
  rw [List.map_map, hlen, hsum]
  symm
  calc ∑ j : Fin n, E.val (E.mul (ratToCode E (rs.getD j.1 (false, 0, 0)))
        (bCodes.getD j.1 E.zero))
      = ∑ j : Fin n, (b.repr (E.val c) j) • b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [E.val_mul, val_ratToCode, hb j, Algebra.smul_def]
        congr 1
        have hjlt : j.1 < rs.length := by simp [rs]
        rw [list_getD_of_lt _ _ hjlt]
        simp only [rs, List.getElem_map, List.getElem_range, j.2, ↓reduceDIte,
          val_codeToSymRat, effectiveRat.val_rep]
        rfl
    _ = E.val c := b.sum_repr (E.val c)

/-- Computable `ℚ`-coordinate extraction in `Module.finBasis ℚ K` for any `EffectiveField K`. -/
noncomputable def numberFieldCoords {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) : E.Code → List SymRat :=
  let _ : Primcodable E.Code := E.prim
  let b := Module.finBasis ℚ K
  let n := Module.finrank ℚ K
  let bCodes : List E.Code := (List.range n).map fun i =>
    if hi : i < n then E.rep (b ⟨i, hi⟩) else E.zero
  have hlen : bCodes.length = n := by simp [bCodes]
  have hb : ∀ i : Fin n, E.val (bCodes.getD i.1 E.zero) = b i := fun i => by
    have hlt : i.1 < bCodes.length := by rw [hlen]; exact i.2
    rw [list_getD_of_lt _ _ hlt]
    simp [bCodes, i.2, E.val_rep]
  searchWitness (basisCoordsCheck E bCodes) (basisCoordsCheck_dom E b bCodes hlen hb)

theorem numberFieldCoords_spec {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (c : E.Code) (i : Fin (Module.finrank ℚ K)) :
    symRatVal ((numberFieldCoords E c).getD i.1 (false, 0, 0)) =
      (Module.finBasis ℚ K).repr (E.val c) i := by
  let _ : Primcodable E.Code := E.prim
  let b := Module.finBasis ℚ K
  let n := Module.finrank ℚ K
  let bCodes : List E.Code := (List.range n).map fun j =>
    if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero
  have hlen : bCodes.length = n := by simp [bCodes]
  have hb : ∀ j : Fin n, E.val (bCodes.getD j.1 E.zero) = b j := fun j => by
    have hlt : j.1 < bCodes.length := by rw [hlen]; exact j.2
    rw [list_getD_of_lt _ _ hlt]
    simp [bCodes, j.2, E.val_rep]
  have hsp : basisCoordsCheck E bCodes c (numberFieldCoords E c) = true :=
    searchWitness_spec (basisCoordsCheck E bCodes) (basisCoordsCheck_dom E b bCodes hlen hb) c
  rw [basisCoordsCheck, Bool.and_eq_true, beq_iff_eq, E.eqb_iff, E.val_sumList] at hsp
  have hsum : ∀ (m : ℕ) (g : ℕ → K), ((List.range m).map g).sum = ∑ j : Fin m, g j.1 := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
  have heq : E.val c = ∑ j : Fin n,
      symRatVal ((numberFieldCoords E c).getD j.1 (false, 0, 0)) • b j := by
    rw [hsp.2, List.map_map, hlen, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply, E.val_mul, val_ratToCode, hb j, Algebra.smul_def]
    rfl
  have hrepr := congrArg (fun x => b.repr x i) heq
  rw [map_sum] at hrepr
  have hfs : ∀ (t : Finset (Fin n)) (g : Fin n → Fin n →₀ ℚ) (a : Fin n),
      (∑ j ∈ t, g j) a = ∑ j ∈ t, g j a := by
    intro t g a; classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hfs, Finset.sum_eq_single i] at hrepr
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hrepr
    exact hrepr.symm
  · intro j _ hj
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem comp_numberFieldCoords {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable E.Code (List SymRat) E.prim _ (numberFieldCoords E) := by
  let _ : Primcodable E.Code := E.prim
  refine computable_searchWitness ?_
  set bCodes : List E.Code := (List.range (Module.finrank ℚ K)).map fun j =>
    if hj : j < Module.finrank ℚ K then E.rep (Module.finBasis ℚ K ⟨j, hj⟩) else E.zero
  have hterm : Computable₂ fun (crs : E.Code × List SymRat) (i : ℕ) =>
      E.mul (ratToCode E (crs.2.getD i (false, 0, 0))) (bCodes.getD i E.zero) :=
    E.comp_mul.comp
      ((comp_ratToCode E).comp
        ((Primrec.list_getD ((false, 0, 0) : SymRat)).to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd))
      ((Primrec.list_getD E.zero).to_comp.comp (Computable.const bCodes) Computable.snd)
  exact Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)
      (Computable.const bCodes.length))
    (E.comp_eqb.comp Computable.fst
      (E.comp_sumList.comp
        (computable_list_map (Computable.const (List.range bCodes.length)) hterm)))

/-- Multiplication matrix `M_f ∈ M_n(ℚ[X])` of `f ∈ K[X]` on `Module.finBasis ℚ K`, represented
as a matrix over `effectiveRatFunc effectiveRat` (each entry `(i, j)` is a polynomial `∈ ℚ[X]`
embedded with denominator `1`). -/
noncomputable def polyNormMatrixCode {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (f : List E.Code) :
    List (List (effectiveRatFunc effectiveRat).Code) :=
  let b := Module.finBasis ℚ K
  let n := Module.finrank ℚ K
  let bCodes : List E.Code := (List.range n).map fun j =>
    if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      let entryPoly : List effectiveRat.Code :=
        f.map fun c =>
          symRatToCode ((numberFieldCoords E (E.mul c (bCodes.getD j E.zero))).getD i (false, 0, 0))
      effectiveRatFunc_mk effectiveRat (entryPoly, polyOne effectiveRat)

/-- Computable Trager norm `N_{K[X]/ℚ[X]}(f) ∈ ℚ[X]` computed via `matDetFixed` over `ℚ(X)`. -/
noncomputable def polyNormRat {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (f : List E.Code) : List effectiveRat.Code :=
  let d_rf := matDetFixed (effectiveRatFunc effectiveRat) (Module.finrank ℚ K)
    (polyNormMatrixCode E f)
  let parts := effectiveRatFunc_parts effectiveRat d_rf
  (polyDivMod effectiveRat parts.1 parts.2).1

/-- Key polynomial-norm identity via embeddings into `ℚ̄`:
`(polyVal effectiveRat (polyNormRat E f)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
  ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (polyVal E f).map σ`. -/
theorem polyNormRat_map_eq_prod_embeddings {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (f : List E.Code) :
    (polyVal effectiveRat (polyNormRat E f)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (polyVal E f).map σ.toRingHom := by
  classical
  let b := Module.finBasis ℚ K
  let n := Module.finrank ℚ K
  let M : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
    ∑ k ∈ Finset.range f.length,
      Polynomial.monomial k (b.repr (E.val (f.getD k E.zero) * b j) i)
  have hM_entry : ∀ (i j : Fin n),
      (effectiveRatFunc effectiveRat).val
        (((polyNormMatrixCode E f).getD i.1 []).getD j.1 (effectiveRatFunc effectiveRat).zero) =
      algebraMap ℚ[X] (RatFunc ℚ) (M i j) := by
    intro i j
    have hi : i.1 < (polyNormMatrixCode E f).length := by simp [polyNormMatrixCode, n]
    rw [list_getD_of_lt _ _ hi]
    simp only [polyNormMatrixCode, List.getElem_map, List.getElem_range]
    have hj : j.1 < ((List.range n).map fun j => effectiveRatFunc_mk effectiveRat
        (f.map fun c => symRatToCode ((numberFieldCoords E (E.mul c
          (((List.range n).map fun j => if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero).getD j
            E.zero))).getD i.1 (false, 0, 0)), polyOne effectiveRat)).length := by
      simp [n]
    rw [list_getD_of_lt _ _ hj]
    simp only [List.getElem_map, List.getElem_range, effectiveRatFunc_mk_val, polyVal_one,
      map_one, div_one]
    congr 1
    ext k
    rw [polyVal_coeff]
    simp only [M, Matrix.of_apply]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hbj : E.val ((((List.range n).map fun j =>
        if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero)).getD j.1 E.zero) = b j := by
      have hlt : j.1 < ((List.range n).map fun j =>
          if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero).length := by simp
      rw [list_getD_of_lt _ _ hlt]
      simp [j.2, E.val_rep]
    by_cases hk : k < f.length
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial]
        rw [list_getD_of_lt _ _ (by simp [hk]), List.getElem_map, val_symRatToCode,
          numberFieldCoords_spec E _ i, E.val_mul, hbj, list_getD_of_lt _ _ hk]
        simp [b]
      · intro r _ hrk; simp [Polynomial.coeff_monomial, hrk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [list_getD_of_le _ _ (by simp only [List.length_map]; exact not_lt.mp hk),
        effectiveRat.val_zero]
      symm
      exact Finset.sum_eq_zero fun r hr => by
        have hlt := Finset.mem_range.mp hr
        have hne : r ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
  -- Thus `polyVal effectiveRat (polyNormRat E f) = M.det`
  have hdet_rf : (effectiveRatFunc effectiveRat).val
      (matDetFixed (effectiveRatFunc effectiveRat) n (polyNormMatrixCode E f)) =
      algebraMap ℚ[X] (RatFunc ℚ) M.det := by
    rw [val_matDetFixed]
    have hmat : (Matrix.of fun i j : Fin n =>
        (effectiveRatFunc effectiveRat).val
          (((polyNormMatrixCode E f).getD i.1 []).getD j.1 (effectiveRatFunc effectiveRat).zero)) =
        (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix M := by
      ext i j; exact hM_entry i j
    rw [hmat, ← RingHom.map_det]
  have hnorm_eq_det : polyVal effectiveRat (polyNormRat E f) = M.det := by
    set d_rf := matDetFixed (effectiveRatFunc effectiveRat) n (polyNormMatrixCode E f)
    set parts := effectiveRatFunc_parts effectiveRat d_rf
    have hval := effectiveRatFunc_parts_val effectiveRat d_rf
    rw [hdet_rf] at hval
    by_cases hden0 : polyVal effectiveRat parts.2 = 0
    · rw [hden0, map_zero, div_zero] at hval
      have hM0 : M.det = 0 := (RatFunc.algebraMap_injective ℚ) (by simpa using hval.symm)
      change polyVal effectiveRat (polyDivMod effectiveRat parts.1 parts.2).1 = M.det
      rw [polyDivMod_fst_of_zero_right effectiveRat hden0, hM0]
    · have halg_den : algebraMap ℚ[X] (RatFunc ℚ) (polyVal effectiveRat parts.2) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hden0
      have hmul : polyVal effectiveRat parts.1 = M.det * polyVal effectiveRat parts.2 := by
        have h1 := (div_eq_iff halg_den).mp hval
        rw [← map_mul] at h1
        exact RatFunc.algebraMap_injective ℚ h1
      have hdiv := (polyDivMod_eq_div_mod effectiveRat (a := parts.1) hden0).1
      change polyVal effectiveRat (polyDivMod effectiveRat parts.1 parts.2).1 = M.det
      rw [hdiv, hmul, mul_div_cancel_right₀ _ hden0]
  rw [hnorm_eq_det]
  -- Now compare `M.det.map (algebraMap ℚ ℚ̄)` and `∏ σ, (polyVal E f).map σ` at all `x ∈ ℚ`!
  have hev_rat : ∀ x : ℚ,
      (M.det.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval (algebraMap ℚ (AlgebraicClosure ℚ) x) =
      (∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (polyVal E f).map σ.toRingHom).eval
        (algebraMap ℚ (AlgebraicClosure ℚ) x) := by
    intro x
    have hLHS : (M.det.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval
        (algebraMap ℚ (AlgebraicClosure ℚ) x) =
        algebraMap ℚ (AlgebraicClosure ℚ) (M.det.eval x) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ M.det (RingHom.id ℚ) (algebraMap ℚ (AlgebraicClosure ℚ)) x).symm
    have hM_ev : M.det.eval x = Algebra.norm ℚ ((polyVal E f).eval (algebraMap ℚ K x)) := by
      rw [Algebra.norm_eq_matrix_det b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        Algebra.leftMulMatrix_eq_repr_mul]
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hf_ev : (polyVal E f).eval (algebraMap ℚ K x) =
          ∑ k ∈ Finset.range f.length, E.val (f.getD k E.zero) * (algebraMap ℚ K x) ^ k := by
        have hsum_f : polyVal E f = ∑ k ∈ Finset.range f.length,
            Polynomial.monomial k (E.val (f.getD k E.zero)) := by
          ext k
          rw [polyVal_coeff, ← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          by_cases hk : k < f.length
          · rw [Finset.sum_eq_single k]
            · simp [Polynomial.coeff_monomial]
            · intro r _ hrk; simp [Polynomial.coeff_monomial, hrk]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          · rw [list_getD_of_le _ _ (not_lt.mp hk), E.val_zero]
            symm
            exact Finset.sum_eq_zero fun r hr => by
              have hlt := Finset.mem_range.mp hr
              have hne : r ≠ k := by omega
              simp [Polynomial.coeff_monomial, hne]
        conv_lhs => rw [hsum_f]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom]
        refine Finset.sum_congr rfl fun k _ => Polynomial.eval_monomial
      rw [hf_ev, Finset.sum_mul, map_sum]
      have hfs : ∀ (t : Finset ℕ) (g : ℕ → Fin n →₀ ℚ) (a : Fin n),
          (∑ k ∈ t, g k) a = ∑ k ∈ t, g k a := by
        intro t g a
        induction t using Finset.induction_on with
        | empty => simp
        | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, Finsupp.add_apply, ih]
      rw [hfs]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial, mul_comm _ (x ^ k), ← smul_eq_mul]
      have hsm : E.val (f.getD k E.zero) * (algebraMap ℚ K x) ^ k * b j =
          (x ^ k) • (E.val (f.getD k E.zero) * b j) := by
        rw [Algebra.smul_def, map_pow]; ring
      rw [hsm, map_smul, Finsupp.smul_apply]
    rw [hLHS, hM_ev, Algebra.norm_eq_prod_embeddings, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Polynomial.eval_map, ← σ.commutes x]
    exact Polynomial.hom_eval₂ (polyVal E f) (RingHom.id K) σ.toRingHom (algebraMap ℚ K x)
  -- Two polynomials over `ℚ̄` agreeing on the infinite set `ℚ` are equal!
  by_contra hne
  let D : (AlgebraicClosure ℚ)[X] :=
    M.det.map (algebraMap ℚ (AlgebraicClosure ℚ)) -
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (polyVal E f).map σ.toRingHom
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset (AlgebraicClosure ℚ) :=
    (Finset.range (D.natDegree + 1)).image (Nat.cast : ℕ → AlgebraicClosure ℚ)
  have hScard : S.card = D.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSsub : S.val ≤ D.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    rcases ha with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hD0, Polynomial.IsRoot, Polynomial.eval_sub]
    have hk : (k : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) := by simp
    rw [hk, hev_rat (k : ℚ), sub_self]
  have hle1 : S.card ≤ D.roots.card := Multiset.card_le_card hSsub
  have hle2 : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
  omega

theorem comp_polyNormRat {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable (List E.Code) (List effectiveRat.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ effectiveRat.prim)
      (polyNormRat E) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  let _ : Primcodable (effectiveRatFunc effectiveRat).Code := (effectiveRatFunc effectiveRat).prim
  let b := Module.finBasis ℚ K
  let n := Module.finrank ℚ K
  let bCodes : List E.Code := (List.range n).map fun j =>
    if hj : j < n then E.rep (b ⟨j, hj⟩) else E.zero
  have hEntry : Computable₂ fun (f : List E.Code) (ij : ℕ × ℕ) =>
      effectiveRatFunc_mk effectiveRat
        (f.map fun c =>
          symRatToCode ((numberFieldCoords E (E.mul c (bCodes.getD ij.2 E.zero))).getD ij.1
            (false, 0, 0)), polyOne effectiveRat) := by
    have hpoly : Computable₂ fun (f : List E.Code) (ij : ℕ × ℕ) =>
        f.map fun c =>
          symRatToCode ((numberFieldCoords E (E.mul c (bCodes.getD ij.2 E.zero))).getD ij.1
            (false, 0, 0)) :=
      computable_list_map Computable.fst
        (comp_symRatToCode.comp
          ((Primrec.list_getD ((false, 0, 0) : SymRat)).to_comp.comp
            ((comp_numberFieldCoords E).comp
              (E.comp_mul.comp Computable.snd
                ((Primrec.list_getD E.zero).to_comp.comp (Computable.const bCodes)
                  (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))).to₂
    exact (comp_effectiveRatFunc_mk effectiveRat).comp
      (Computable.pair hpoly (Computable.const (polyOne effectiveRat)))
  have hRow : Computable₂ fun (f : List E.Code) (i : ℕ) =>
      (List.range n).map fun j =>
        effectiveRatFunc_mk effectiveRat
          (f.map fun c =>
            symRatToCode ((numberFieldCoords E (E.mul c (bCodes.getD j E.zero))).getD i
              (false, 0, 0)), polyOne effectiveRat) :=
    computable_list_map (Computable.const (List.range n))
      (hEntry.comp (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).to₂
  have hMat : Computable (polyNormMatrixCode E) :=
    (computable_list_map (Computable.const (List.range n)) hRow).of_eq fun _ => rfl
  have hDet : Computable fun f =>
      effectiveRatFunc_parts effectiveRat
        (matDetFixed (effectiveRatFunc effectiveRat) n (polyNormMatrixCode E f)) :=
    (comp_effectiveRatFunc_parts effectiveRat).comp
      ((comp_matDetFixed (effectiveRatFunc effectiveRat) n).comp hMat)
  exact Computable.fst.comp ((comp_polyDivMod effectiveRat).comp
    (Computable.fst.comp hDet) (Computable.snd.comp hDet))

/-- Substitute `X ↦ X - c` into a polynomial code `f ∈ K[X]`. -/
def polyShift {F : Type*} [Field F] (E : EffectiveField F) (f : List E.Code) (c : E.Code) :
    List E.Code :=
  let lin : List E.Code := [E.neg c, E.one]
  f.foldr (fun a acc => polyAdd E [a] (polyMul E lin acc)) []

theorem polyVal_polyShift {F : Type*} [Field F] (E : EffectiveField F) (f : List E.Code)
    (c : E.Code) :
    polyVal E (polyShift E f c) = (polyVal E f).comp (Polynomial.X - Polynomial.C (E.val c)) := by
  induction f with
  | nil => simp [polyShift, polyVal_nil]
  | cons a t ih =>
    rw [polyShift, List.foldr_cons, polyVal_add, polyVal_mul, ← polyShift, ih]
    conv_rhs => rw [polyVal_cons]
    rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
    congr 1
    · rw [polyVal_cons, polyVal_nil, mul_zero, add_zero]
    · congr 1
      rw [polyVal_cons, polyVal_cons, polyVal_nil, mul_zero, add_zero, E.val_neg, E.val_one,
        map_neg, map_one, mul_one, sub_eq_neg_add]

private theorem comp_polyShift_aux {C : Type} [Primcodable C]
    (one : C) (negC : C → C) (addL mulL : List C → List C → List C)
    (hneg : Computable negC) (hadd : Computable₂ addL) (hmul : Computable₂ mulL) :
    Computable₂ (fun (f : List C) (c : C) =>
      f.foldr (fun a acc => addL [a] (mulL [negC c, one] acc)) []) := by
  have hlin : Computable fun p : (List C × C) × (C × List C) => ([negC p.1.2, one] : List C) :=
    Computable₂.comp Primrec.list_cons.to_comp
      (hneg.comp (Computable.snd.comp Computable.fst))
      (Computable.const ([one] : List C))
  have ha : Computable fun p : (List C × C) × (C × List C) => ([p.2.1] : List C) :=
    Computable₂.comp Primrec.list_cons.to_comp
      (Computable.fst.comp Computable.snd) (Computable.const ([] : List C))
  have hstep : Computable₂ fun (fc : List C × C) (p : C × List C) =>
      addL [p.1] (mulL [negC fc.2, one] p.2) :=
    Computable₂.comp hadd ha (Computable₂.comp hmul hlin (Computable.snd.comp Computable.snd))
  exact computable_list_foldr Computable.fst (Computable.const ([] : List C)) hstep

theorem comp_polyShift {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable₂ (List E.Code) E.Code (List E.Code)
      (@Primcodable.list _ E.prim) E.prim (@Primcodable.list _ E.prim) (polyShift E) :=
  @comp_polyShift_aux E.Code E.prim E.one E.neg (polyAdd E) (polyMul E)
    E.comp_neg (comp_polyAdd E) (comp_polyMul E)

/-- Trager shift existence: for any squarefree `f ∈ K[X]` over a number field `K = ℚ(α)`, there
exists `s ∈ ℚ` such that `N_{K[X]/ℚ[X]}(f(X - s α)) ∈ ℚ[X]` is squarefree. -/
private theorem exists_trager_shift {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (α : K) (hα : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    (α_code : E.Code) (hαc : E.val α_code = α)
    {f : List E.Code} (hsq : Squarefree (polyVal E f)) :
    ∃ s : SymRat, Squarefree (polyVal effectiveRat (polyNormRat E
      (polyShift E f (E.mul (ratToCode E s) α_code)))) := by
  classical
  let Qbar := AlgebraicClosure ℚ
  -- Collect the finitely many bad rational shifts `s = (r₂ - r₁) / (σ₁ α - σ₂ α)`
  have hinj_α : ∀ σ₁ σ₂ : K →ₐ[ℚ] Qbar, σ₁ α = σ₂ α → σ₁ = σ₂ := by
    intro σ₁ σ₂ heq
    let Eeq : IntermediateField ℚ K :=
      { carrier := {x : K | σ₁ x = σ₂ x}
        mul_mem' := fun ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, map_mul, ha, hb]
        one_mem' := by simp
        add_mem' := fun ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, map_add, ha, hb]
        zero_mem' := by simp
        algebraMap_mem' := fun r => by simp
        inv_mem' := fun _ ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, map_inv₀, ha] }
    have hle : IntermediateField.adjoin ℚ ({α} : Set K) ≤ Eeq :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr heq)
    ext x
    exact hle (by rw [hα]; trivial)
  let rootsOf : (K →ₐ[ℚ] Qbar) → Finset Qbar := fun σ =>
    ((polyVal E f).map σ.toRingHom).roots.toFinset
  let badPairs : Finset ((K →ₐ[ℚ] Qbar) × (K →ₐ[ℚ] Qbar)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
  let badVals : Finset Qbar :=
    badPairs.biUnion fun p =>
      (rootsOf p.1 ×ˢ rootsOf p.2).image fun rr => (rr.2 - rr.1) / (p.1 α - p.2 α)
  -- Since `ℚ` is infinite and `badVals` is finite, pick `k : ℕ` avoiding `badVals`
  have hex_k : ∃ k : ℕ, (k : Qbar) ∉ badVals := by
    by_contra hall
    push Not at hall
    let img := (Finset.range (badVals.card + 1)).image (Nat.cast : ℕ → Qbar)
    have hsub : img ⊆ badVals := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩
      exact hall k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
    omega
  obtain ⟨k, hk_not⟩ := hex_k
  refine ⟨(false, k, 0), ?_⟩
  have hk_rat : symRatVal (false, k, 0) = (k : ℚ) := by simp [symRatVal_eq]
  let g := polyShift E f (E.mul (ratToCode E (false, k, 0)) α_code)
  have hg_val : polyVal E g = (polyVal E f).comp (Polynomial.X - Polynomial.C ((k : K) * α)) := by
    rw [polyVal_polyShift, E.val_mul, val_ratToCode, hk_rat, hαc]
    simp
  -- Show `(polyVal effectiveRat (polyNormRat E g)).map (algebraMap ℚ Qbar)` is Separable
  have hsep_map : ((polyVal effectiveRat (polyNormRat E g)).map (algebraMap ℚ Qbar)).Separable := by
    rw [polyNormRat_map_eq_prod_embeddings]
    have hsep_f : (polyVal E f).Separable := PerfectField.separable_iff_squarefree.mpr hsq
    -- Each factor `(polyVal E g).map σ` is separable
    have hfac_sep : ∀ σ : K →ₐ[ℚ] Qbar, ((polyVal E g).map σ.toRingHom).Separable := fun σ => by
      have h1 : (polyVal E g).map σ.toRingHom =
          ((polyVal E f).map σ.toRingHom).comp
            (Polynomial.X - Polynomial.C ((k : Qbar) * σ α)) := by
        rw [hg_val, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_mul, map_natCast]
        rfl
      rw [h1]
      have hsf : ((polyVal E f).map σ.toRingHom).Separable := hsep_f.map
      rcases hsf with ⟨u, v, huv⟩
      refine ⟨u.comp (Polynomial.X - Polynomial.C ((k : Qbar) * σ α)),
        v.comp (Polynomial.X - Polynomial.C ((k : Qbar) * σ α)), ?_⟩
      have hderiv : Polynomial.derivative
          (((polyVal E f).map σ.toRingHom).comp (Polynomial.X - Polynomial.C ((k : Qbar) * σ α))) =
          (Polynomial.derivative ((polyVal E f).map σ.toRingHom)).comp
            (Polynomial.X - Polynomial.C ((k : Qbar) * σ α)) := by
        rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul]
      rw [hderiv, ← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, huv,
        Polynomial.one_comp]
    -- Distinct embeddings yield coprime shifted factors (by choice of `k ∉ badVals`)
    have hpair_cop : ∀ σ₁ σ₂ : K →ₐ[ℚ] Qbar, σ₁ ≠ σ₂ →
        IsCoprime ((polyVal E g).map σ₁.toRingHom) ((polyVal E g).map σ₂.toRingHom) := by
      intro σ₁ σ₂ hne
      set p1 := (polyVal E g).map σ₁.toRingHom
      set p2 := (polyVal E g).map σ₂.toRingHom
      by_contra hncop
      have hdeg_gcd : (EuclideanDomain.gcd p1 p2).degree ≠ 0 := by
        intro hd0
        have hu : IsUnit (EuclideanDomain.gcd p1 p2) := Polynomial.isUnit_iff_degree_eq_zero.mpr hd0
        rcases hu.exists_right_inv with ⟨u, hu⟩
        apply hncop
        refine ⟨EuclideanDomain.gcdA p1 p2 * u, EuclideanDomain.gcdB p1 p2 * u, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab p1 p2
        calc EuclideanDomain.gcdA p1 p2 * u * p1 + EuclideanDomain.gcdB p1 p2 * u * p2
            = (p1 * EuclideanDomain.gcdA p1 p2 + p2 * EuclideanDomain.gcdB p1 p2) * u := by ring
          _ = EuclideanDomain.gcd p1 p2 * u := by rw [← hbez]
          _ = 1 := hu
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd p1 p2) hdeg_gcd
      have ha1 : p1.eval a = 0 := by
        rcases EuclideanDomain.gcd_dvd_left p1 p2 with ⟨q, hq⟩
        rw [hq, Polynomial.eval_mul, ha, zero_mul]
      have ha2 : p2.eval a = 0 := by
        rcases EuclideanDomain.gcd_dvd_right p1 p2 with ⟨q, hq⟩
        rw [hq, Polynomial.eval_mul, ha, zero_mul]
      have hev : ∀ σ : K →ₐ[ℚ] Qbar,
          ((polyVal E g).map σ.toRingHom).eval a =
            ((polyVal E f).map σ.toRingHom).eval (a - (k : Qbar) * σ α) := fun σ => by
        rw [hg_val, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_mul, map_natCast, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rfl
      have hr1 : a - (k : Qbar) * σ₁ α ∈ rootsOf σ₁ := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          rw [ne_eq, Polynomial.map_eq_zero_iff σ₁.injective]; exact hsq.ne_zero),
          Polynomial.IsRoot, ← hev σ₁]
        exact ha1
      have hr2 : a - (k : Qbar) * σ₂ α ∈ rootsOf σ₂ := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          rw [ne_eq, Polynomial.map_eq_zero_iff σ₂.injective]; exact hsq.ne_zero),
          Polynomial.IsRoot, ← hev σ₂]
        exact ha2
      have hα_ne : σ₁ α - σ₂ α ≠ 0 := sub_ne_zero.mpr fun heq => hne (hinj_α σ₁ σ₂ heq)
      have hk_eq : (k : Qbar) = ((a - (k : Qbar) * σ₂ α) - (a - (k : Qbar) * σ₁ α)) /
          (σ₁ α - σ₂ α) := by
        rw [eq_div_iff hα_ne]; ring
      apply hk_not
      rw [Finset.mem_biUnion]
      refine ⟨(σ₁, σ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, hne⟩, Finset.mem_image.mpr ⟨(a - (k : Qbar) * σ₁ α,
        a - (k : Qbar) * σ₂ α), Finset.mem_product.mpr ⟨hr1, hr2⟩, hk_eq.symm⟩⟩
    -- Induction over finite sets proves a pairwise-coprime product of separables is separable
    have hprod_sep : ∀ s : Finset (K →ₐ[ℚ] Qbar),
        (∏ σ ∈ s, (polyVal E g).map σ.toRingHom).Separable := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.separable_one]
      | insert σ t hσ ih =>
        rw [Finset.prod_insert hσ]
        refine (hfac_sep σ).mul ih ?_
        exact IsCoprime.prod_right fun τ hτ => hpair_cop σ τ fun heq => hσ (heq ▸ hτ)
    exact hprod_sep Finset.univ
  have hsep_rat : (polyVal effectiveRat (polyNormRat E g)).Separable := by
    rw [← Polynomial.separable_map (algebraMap ℚ Qbar)]
    exact hsep_map
  exact hsep_rat.squarefree

private noncomputable def tragerShiftCheck {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (α_code : E.Code) (f : List E.Code) (s : SymRat) : Bool :=
  cond (isSquarefreePoly E f)
    (isSquarefreePoly effectiveRat (polyNormRat E (polyShift E f (E.mul (ratToCode E s) α_code))))
    true

private theorem tragerShiftCheck_dom {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) :
    ∀ p : List E.Code,
      ∃ s : SymRat, tragerShiftCheck E (E.rep (Field.exists_primitive_element ℚ K).choose) p s =
        true := fun p => by
  let α := (Field.exists_primitive_element ℚ K).choose
  have hα : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ :=
    (Field.exists_primitive_element ℚ K).choose_spec
  by_cases hsq : isSquarefreePoly E p = true
  · obtain ⟨s, hs⟩ := exists_trager_shift E α hα (E.rep α) (E.val_rep α)
      ((isSquarefreePoly_iff E p).mp hsq)
    exact ⟨s, by
      rw [tragerShiftCheck, hsq, Bool.cond_true, isSquarefreePoly_iff]
      exact hs⟩
  · have hsqf : isSquarefreePoly E p = false := Bool.eq_false_iff.mpr hsq
    exact ⟨(false, 0, 0), by rw [tragerShiftCheck, hsqf, Bool.cond_false]⟩

/-- Computable Trager irreducibility test in `K[X]` for any algebraic number field `K` and
effective presentation `E : EffectiveField K`. -/
noncomputable def isIrredNumberFieldPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (f : List E.Code) : Bool :=
  let _ : Primcodable E.Code := E.prim
  let α_code := E.rep (Field.exists_primitive_element ℚ K).choose
  if polyDeg E f ≤ 0 then false
  else if !(isSquarefreePoly E f) then false
  else
    let s := searchWitness (tragerShiftCheck E α_code) (tragerShiftCheck_dom E) f
    isIrredRatPoly (polyNormRat E (polyShift E f (E.mul (ratToCode E s) α_code)))

/-- Trager's norm irreducibility criterion: if `g ∈ K[X]` has positive degree and
`N_{K[X]/ℚ[X]}(g) ∈ ℚ[X]` is squarefree, then `g` is irreducible in `K[X]` iff `N(g)` is
irreducible in `ℚ[X]`. -/
private theorem irreducible_iff_norm_irreducible_of_squarefree {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {g : List E.Code} (hdeg : 0 < (polyVal E g).natDegree)
    (hsqN : Squarefree (polyVal effectiveRat (polyNormRat E g))) :
    Irreducible (polyVal E g) ↔ Irreducible (polyVal effectiveRat (polyNormRat E g)) := by
  classical
  let Qbar := AlgebraicClosure ℚ
  set f := polyVal E g
  set N := polyVal effectiveRat (polyNormRat E g)
  have hN_map : N.map (algebraMap ℚ Qbar) = ∏ σ : K →ₐ[ℚ] Qbar, f.map σ.toRingHom :=
    polyNormRat_map_eq_prod_embeddings E g
  have hcard_pos : 0 < Fintype.card (K →ₐ[ℚ] Qbar) :=
    Fintype.card_pos_iff.mpr ⟨IsAlgClosed.lift⟩
  have hf0 : f ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hdeg; omega
  have hN0 : N ≠ 0 := hsqN.ne_zero
  -- Helper: `N` has degree `n * f.natDegree`
  have hdeg_map : ∀ p : K[X], ∀ σ : K →ₐ[ℚ] Qbar, (p.map σ.toRingHom).natDegree = p.natDegree :=
    fun p σ => Polynomial.natDegree_map_eq_of_injective σ.injective p
  have hN_deg : N.natDegree = Fintype.card (K →ₐ[ℚ] Qbar) * f.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective, hN_map,
      Polynomial.natDegree_prod _ _ (fun σ _ => by
        rw [ne_eq, Polynomial.map_eq_zero_iff σ.injective]; exact hf0)]
    simp
  constructor
  · -- `f` irreducible ⇒ `N` irreducible (since `N` is squarefree and Galois-symmetric!)
    intro hf_irr
    have hN_nu : ¬ IsUnit N := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hN_deg] at this
      have := Nat.mul_pos hcard_pos hdeg
      omega
    refine ⟨hN_nu, fun A B hAB => ?_⟩
    by_contra hboth
    push Not at hboth
    have hA0 : A ≠ 0 := fun hz => hN0 (by rw [hAB, hz, zero_mul])
    have hB0 : B ≠ 0 := fun hz => hN0 (by rw [hAB, hz, mul_zero])
    have hA_pos : 0 < A.natDegree := by
      by_contra h0
      have hA0d : A.natDegree = 0 := by omega
      exact hboth.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hA0, hA0d]; rfl))
    have hB_pos : 0 < B.natDegree := by
      by_contra h0
      have hB0d : B.natDegree = 0 := by omega
      exact hboth.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hB0, hB0d]; rfl))
    -- Embed `K` into `Qbar` via some `σ₀`
    have hne_hom : Nonempty (K →ₐ[ℚ] Qbar) := Fintype.card_pos_iff.mp hcard_pos
    obtain ⟨σ₀⟩ := hne_hom
    -- `f.map σ₀ ∣ N.map = A.map * B.map`, hence `f ∣ A.map * B.map` in `K[X]`
    have hf_dvd_AB : f ∣ A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K) := by
      have h1 : f.map σ₀.toRingHom ∣ (A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K)).map
          σ₀.toRingHom := by
        rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map,
          show σ₀.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ Qbar from σ₀.comp_algebraMap,
          ← Polynomial.map_mul, ← hAB, hN_map]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ₀)
      -- Pull back divisibility along the field embedding `σ₀ : K → Qbar` via `mod = 0`!
      rw [← EuclideanDomain.mod_eq_zero]
      have hmap_mod : ((A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K)) % f).map σ₀.toRingHom =
          0 := by
        have hdiv_eq := congrArg (Polynomial.map σ₀.toRingHom)
          (EuclideanDomain.div_add_mod (A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K)) f)
        rw [Polynomial.map_add, Polynomial.map_mul] at hdiv_eq
        rcases h1 with ⟨q, hq⟩
        have hdvd_rem : f.map σ₀.toRingHom ∣
            ((A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K)) % f).map σ₀.toRingHom := by
          refine ⟨q - ((A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K)) / f).map σ₀.toRingHom, ?_⟩
          linear_combination hdiv_eq + hq
        by_contra hrem0
        have hlt := Polynomial.natDegree_mod_lt (A.map (algebraMap ℚ K) * B.map (algebraMap ℚ K))
          (by omega : f.natDegree ≠ 0)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hrem0
        rw [hdeg_map, hdeg_map] at hle
        omega
      exact (Polynomial.map_eq_zero_iff σ₀.injective).mp hmap_mod
    -- Since `f` is irreducible (prime in `K[X]`), `f ∣ A.map _` or `f ∣ B.map _`!
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    rcases hprime.dvd_or_dvd hf_dvd_AB with hdivA | hdivB
    · -- Then EVERY conjugate `f.map σ` divides `A.map (algebraMap ℚ Qbar)`!
      have hallA : ∀ σ : K →ₐ[ℚ] Qbar, f.map σ.toRingHom ∣ A.map (algebraMap ℚ Qbar) := fun σ => by
        rcases hdivA with ⟨r, hr⟩
        have hm := congrArg (Polynomial.map σ.toRingHom) hr
        rw [Polynomial.map_map, Polynomial.map_mul,
          show σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ Qbar from σ.comp_algebraMap] at hm
        exact ⟨r.map σ.toRingHom, hm⟩
      -- Since `N.map = ∏ σ, f.map σ` is squarefree, conjugates are coprime, so `N.map ∣ A.map`
      have hsepN : (N.map (algebraMap ℚ Qbar)).Separable :=
        (PerfectField.separable_iff_squarefree.mpr hsqN).map
      have hcop : ∀ σ₁ σ₂ : K →ₐ[ℚ] Qbar, σ₁ ≠ σ₂ →
          IsCoprime (f.map σ₁.toRingHom) (f.map σ₂.toRingHom) := by
        intro σ₁ σ₂ hne
        have h2dvd : f.map σ₁.toRingHom * f.map σ₂.toRingHom ∣ N.map (algebraMap ℚ Qbar) := by
          rw [hN_map]
          have hmem : σ₂ ∈ Finset.univ.erase σ₁ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          have h1 := Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] Qbar => f.map σ.toRingHom)
            (Finset.mem_univ σ₁)
          have h2 := Finset.mul_prod_erase (Finset.univ.erase σ₁)
            (fun σ : K →ₐ[ℚ] Qbar => f.map σ.toRingHom) hmem
          rw [← h1, ← h2, ← mul_assoc]
          exact dvd_mul_right _ _
        exact (hsepN.of_dvd h2dvd).isCoprime
      have hN_dvd_A : N.map (algebraMap ℚ Qbar) ∣ A.map (algebraMap ℚ Qbar) := by
        rw [hN_map]
        exact Finset.prod_dvd_of_coprime (fun σ₁ _ σ₂ _ hne => hcop σ₁ σ₂ hne)
          (fun σ _ => hallA σ)
      have hle := Polynomial.natDegree_le_of_dvd hN_dvd_A
        (by rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ Qbar).injective]; exact hA0)
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        hAB, Polynomial.natDegree_mul hA0 hB0] at hle
      omega
    · have hallB : ∀ σ : K →ₐ[ℚ] Qbar, f.map σ.toRingHom ∣ B.map (algebraMap ℚ Qbar) := fun σ => by
        rcases hdivB with ⟨r, hr⟩
        have hm := congrArg (Polynomial.map σ.toRingHom) hr
        rw [Polynomial.map_map, Polynomial.map_mul,
          show σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ Qbar from σ.comp_algebraMap] at hm
        exact ⟨r.map σ.toRingHom, hm⟩
      have hsepN : (N.map (algebraMap ℚ Qbar)).Separable :=
        (PerfectField.separable_iff_squarefree.mpr hsqN).map
      have hcop : ∀ σ₁ σ₂ : K →ₐ[ℚ] Qbar, σ₁ ≠ σ₂ →
          IsCoprime (f.map σ₁.toRingHom) (f.map σ₂.toRingHom) := by
        intro σ₁ σ₂ hne
        have h2dvd : f.map σ₁.toRingHom * f.map σ₂.toRingHom ∣ N.map (algebraMap ℚ Qbar) := by
          rw [hN_map]
          have hmem : σ₂ ∈ Finset.univ.erase σ₁ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          have h1 := Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] Qbar => f.map σ.toRingHom)
            (Finset.mem_univ σ₁)
          have h2 := Finset.mul_prod_erase (Finset.univ.erase σ₁)
            (fun σ : K →ₐ[ℚ] Qbar => f.map σ.toRingHom) hmem
          rw [← h1, ← h2, ← mul_assoc]
          exact dvd_mul_right _ _
        exact (hsepN.of_dvd h2dvd).isCoprime
      have hN_dvd_B : N.map (algebraMap ℚ Qbar) ∣ B.map (algebraMap ℚ Qbar) := by
        rw [hN_map]
        exact Finset.prod_dvd_of_coprime (fun σ₁ _ σ₂ _ hne => hcop σ₁ σ₂ hne)
          (fun σ _ => hallB σ)
      have hle := Polynomial.natDegree_le_of_dvd hN_dvd_B
        (by rw [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ Qbar).injective]; exact hB0)
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        hAB, Polynomial.natDegree_mul hA0 hB0] at hle
      omega
  · -- `N` irreducible ⇒ `f` irreducible (proper `f = u * v` gives `N = N(u) * N(v)`)
    intro hN_irr
    have hf_nu : ¬ IsUnit f := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨hf_nu, fun u v huv => ?_⟩
    by_contra hboth
    push Not at hboth
    have hu0 : u ≠ 0 := fun hz => hf0 (by rw [huv, hz, zero_mul])
    have hv0 : v ≠ 0 := fun hz => hf0 (by rw [huv, hz, mul_zero])
    have hu_pos : 0 < u.natDegree := by
      by_contra h0
      have hu0d : u.natDegree = 0 := by omega
      exact hboth.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hu0, hu0d]; rfl))
    have hv_pos : 0 < v.natDegree := by
      by_contra h0
      have hv0d : v.natDegree = 0 := by omega
      exact hboth.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hv0, hv0d]; rfl))
    obtain ⟨uc, huc⟩ := polySurj E u
    obtain ⟨vc, hvc⟩ := polySurj E v
    set Nu := polyVal effectiveRat (polyNormRat E uc)
    set Nv := polyVal effectiveRat (polyNormRat E vc)
    have hN_eq : N = Nu * Nv := by
      apply Polynomial.map_injective (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective
      rw [Polynomial.map_mul, hN_map, polyNormRat_map_eq_prod_embeddings,
        polyNormRat_map_eq_prod_embeddings, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [huc, hvc, ← Polynomial.map_mul, huv]
    have hNu_deg : Nu.natDegree = Fintype.card (K →ₐ[ℚ] Qbar) * u.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        polyNormRat_map_eq_prod_embeddings,
        Polynomial.natDegree_prod _ _ (fun σ _ => by
          rw [huc, ne_eq, Polynomial.map_eq_zero_iff σ.injective]; exact hu0)]
      simp [huc]
    have hNv_deg : Nv.natDegree = Fintype.card (K →ₐ[ℚ] Qbar) * v.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        polyNormRat_map_eq_prod_embeddings,
        Polynomial.natDegree_prod _ _ (fun σ _ => by
          rw [hvc, ne_eq, Polynomial.map_eq_zero_iff σ.injective]; exact hv0)]
      simp [hvc]
    rcases hN_irr.isUnit_or_isUnit hN_eq with hNu_u | hNv_u
    · have := Polynomial.natDegree_eq_zero_of_isUnit hNu_u
      rw [hNu_deg] at this
      have := Nat.mul_pos hcard_pos hu_pos
      omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hNv_u
      rw [hNv_deg] at this
      have := Nat.mul_pos hcard_pos hv_pos
      omega

theorem isIrredNumberFieldPoly_iff {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (f : List E.Code) :
    isIrredNumberFieldPoly E f = true ↔ Irreducible (polyVal E f) := by
  let _ : Primcodable E.Code := E.prim
  unfold isIrredNumberFieldPoly
  rw [polyDeg_eq_natDegree]
  by_cases h0 : (polyVal E f).natDegree ≤ 0
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hirr; have := hirr.natDegree_pos; omega
  · simp only [h0, ↓reduceIte]
    by_cases hsq : isSquarefreePoly E f = true
    · simp only [hsq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set α_code := E.rep (Field.exists_primitive_element ℚ K).choose
      set s := searchWitness (tragerShiftCheck E α_code) (tragerShiftCheck_dom E) f
      have hsp : tragerShiftCheck E α_code f s = true :=
        searchWitness_spec (tragerShiftCheck E α_code) (tragerShiftCheck_dom E) f
      rw [tragerShiftCheck, hsq, Bool.cond_true, isSquarefreePoly_iff] at hsp
      rw [isIrredRatPoly_iff]
      set c := E.mul (ratToCode E s) α_code
      have hshift_deg : (polyVal E (polyShift E f c)).natDegree = (polyVal E f).natDegree := by
        rw [polyVal_polyShift, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
      have hiff_norm := irreducible_iff_norm_irreducible_of_squarefree E (g := polyShift E f c)
        (by omega) hsp
      rw [← hiff_norm, polyVal_polyShift]
      -- `f(X - c)` is irreducible iff `f(X)` is irreducible (automorphism `X ↦ X - c` of `K[X]`)
      have hcomp_add_sub : ∀ p : K[X],
          (p.comp (Polynomial.X - Polynomial.C (E.val c))).comp
            (Polynomial.X + Polynomial.C (E.val c)) = p := fun p => by
        rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          add_sub_cancel_right, Polynomial.comp_X]
      have hcomp_sub_add : ∀ p : K[X],
          (p.comp (Polynomial.X + Polynomial.C (E.val c))).comp
            (Polynomial.X - Polynomial.C (E.val c)) = p := fun p => by
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          sub_add_cancel, Polynomial.comp_X]
      have hunit_shift : ∀ (d : K) (p : K[X]), IsUnit (p.comp (Polynomial.X + Polynomial.C d)) ↔
          IsUnit p := fun d p => by
        constructor
        · rintro ⟨⟨u, v, huv, _⟩, hp⟩
          change u = p.comp (Polynomial.X + Polynomial.C d) at hp
          have h1 : p * (v.comp (Polynomial.X - Polynomial.C d)) = 1 := by
            have := congrArg (fun q : K[X] => q.comp (Polynomial.X - Polynomial.C d)) huv
            rw [Polynomial.mul_comp, Polynomial.one_comp, hp, Polynomial.comp_assoc,
              Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
              Polynomial.comp_X] at this
            exact this
          exact isUnit_iff_exists_inv.mpr ⟨v.comp (Polynomial.X - Polynomial.C d), h1⟩
        · rintro ⟨⟨u, v, huv, _⟩, hp⟩
          change u = p at hp
          have h1 : p.comp (Polynomial.X + Polynomial.C d) *
              v.comp (Polynomial.X + Polynomial.C d) = 1 := by
            rw [← Polynomial.mul_comp, ← hp, huv, Polynomial.one_comp]
          exact isUnit_iff_exists_inv.mpr ⟨v.comp (Polynomial.X + Polynomial.C d), h1⟩
      constructor
      · intro hshift
        refine ⟨fun hu => hshift.not_isUnit (by
            simpa [sub_eq_add_neg, map_neg] using (hunit_shift (-E.val c) (polyVal E f)).mpr hu),
          fun a b hab => ?_⟩
        have hcomp_eq : (polyVal E f).comp (Polynomial.X - Polynomial.C (E.val c)) =
            a.comp (Polynomial.X - Polynomial.C (E.val c)) *
              b.comp (Polynomial.X - Polynomial.C (E.val c)) := by
          rw [hab, Polynomial.mul_comp]
        rcases hshift.isUnit_or_isUnit hcomp_eq with ha | hb
        · left; exact (hunit_shift (-E.val c) a).mp (by simpa [sub_eq_add_neg, map_neg] using ha)
        · right; exact (hunit_shift (-E.val c) b).mp (by simpa [sub_eq_add_neg, map_neg] using hb)
      · intro hirr
        refine ⟨fun hu => hirr.not_isUnit
            ((hunit_shift (-E.val c) (polyVal E f)).mp
              (by simpa [sub_eq_add_neg, map_neg] using hu)),
          fun a b hab => ?_⟩
        have hcomp_eq : polyVal E f =
            a.comp (Polynomial.X + Polynomial.C (E.val c)) *
              b.comp (Polynomial.X + Polynomial.C (E.val c)) := by
          rw [← Polynomial.mul_comp, ← hab, hcomp_add_sub]
        rcases hirr.isUnit_or_isUnit hcomp_eq with ha | hb
        · left; exact (hunit_shift (E.val c) a).mp ha
        · right; exact (hunit_shift (E.val c) b).mp hb
    · have hsqf : isSquarefreePoly E f = false := Bool.eq_false_iff.mpr hsq
      simp only [hsqf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hirr
      exact hsq ((isSquarefreePoly_iff E f).mpr hirr.squarefree)

theorem comp_isIrredNumberFieldPoly {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable (List E.Code) Bool (@Primcodable.list _ E.prim) _ (isIrredNumberFieldPoly E) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  set α_code := E.rep (Field.exists_primitive_element ℚ K).choose
  have hshift_c : Computable₂ fun (f : List E.Code) (s : SymRat) =>
      polyShift E f (E.mul (ratToCode E s) α_code) :=
    (comp_polyShift E).comp Computable.fst
      (E.comp_mul.comp ((comp_ratToCode E).comp Computable.snd) (Computable.const α_code))
  have hcheck : Computable₂ (tragerShiftCheck E α_code) :=
    Computable.cond ((comp_isSquarefreePoly E).comp Computable.fst)
      ((comp_isSquarefreePoly effectiveRat).comp ((comp_polyNormRat E).comp hshift_c))
      (Computable.const true)
  have hs : Computable fun f =>
      searchWitness (tragerShiftCheck E α_code) (tragerShiftCheck_dom E) f :=
    computable_searchWitness hcheck
  have hres : Computable fun f : List E.Code =>
      cond (decide (polyDeg E f ≤ 0)) false
        (cond (!(isSquarefreePoly E f)) false
          (isIrredRatPoly (polyNormRat E (polyShift E f
            (E.mul (ratToCode E
              (searchWitness (tragerShiftCheck E α_code) (tragerShiftCheck_dom E) f))
              α_code))))) :=
    Computable.cond
      (Primrec.nat_le.decide.to_comp.comp (comp_polyDeg E) (Computable.const 0))
      (Computable.const false)
      (Computable.cond (Primrec.not.to_comp.comp (comp_isSquarefreePoly E))
        (Computable.const false)
        (comp_isIrredRatPoly.comp ((comp_polyNormRat E).comp
          (hshift_c.comp Computable.id hs))))
  exact hres.of_eq fun f => by simp [isIrredNumberFieldPoly, Bool.cond_eq_ite, α_code]

private noncomputable def factorNumberFieldPolyCheck {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List E.Code) (fs : List (List E.Code)) : Bool :=
  cond (polyIsZero E p) (fs.isEmpty)
    (fs.all (fun q => polyIsMonic E q && isIrredNumberFieldPoly E q) &&
      polyEqb E (polyMonicAssociate E p) (polyProdList E fs))

private theorem factorNumberFieldPolyCheck_dom {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List E.Code) :
    ∃ fs, factorNumberFieldPolyCheck E p fs = true := by
  by_cases hp0 : polyIsZero E p = true
  · exact ⟨[], by simp [factorNumberFieldPolyCheck, hp0]⟩
  · have hne : polyVal E p ≠ 0 := fun hz => hp0 ((polyIsZero_iff E p).mpr hz)
    obtain ⟨fs, hfs_all, hfs_prod⟩ := exists_monic_irred_factorization_comm hne
    let fsC : List (List E.Code) := fs.map fun q => (polySurj E q).choose
    have hmap : fsC.map (polyVal E) = fs := by
      simp only [fsC, List.map_map]
      have hcomp : polyVal E ∘ (fun q => (polySurj E q).choose) = id := by
        funext q; exact (polySurj E q).choose_spec
      rw [hcomp, List.map_id]
    refine ⟨fsC, ?_⟩
    have hpf : polyIsZero E p = false := Bool.eq_false_iff.mpr hp0
    simp only [factorNumberFieldPolyCheck, hpf, Bool.cond_false, Bool.and_eq_true, List.all_eq_true,
      polyIsMonic_iff, isIrredNumberFieldPoly_iff, polyEqb_iff, polyVal_prodList, hmap]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [List.mem_map] at hq
      rcases hq with ⟨q0, hq0, rfl⟩
      rw [(polySurj E q0).choose_spec]
      exact hfs_all q0 hq0
    · rw [(polyVal_monicAssociate E hne).1]
      have hlc_ne : (polyVal E p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      calc Polynomial.C (polyVal E p).leadingCoeff⁻¹ * polyVal E p
          = Polynomial.C (polyVal E p).leadingCoeff⁻¹ *
              (Polynomial.C (polyVal E p).leadingCoeff * fs.prod) := by
            conv_lhs => arg 2; rw [← hfs_prod]
        _ = Polynomial.C ((polyVal E p).leadingCoeff⁻¹ *
              (polyVal E p).leadingCoeff) * fs.prod := by rw [← mul_assoc, ← map_mul]
        _ = fs.prod := by rw [inv_mul_cancel₀ hlc_ne, map_one, one_mul]

/-- Computable complete factorization into monic irreducibles in `K[X]` for any number field `K`. -/
noncomputable def factorNumberFieldPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List E.Code) : List (List E.Code) :=
  let _ : Primcodable E.Code := E.prim
  searchWitness (factorNumberFieldPolyCheck E) (factorNumberFieldPolyCheck_dom E) p

theorem factorNumberFieldPoly_spec {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {p : List E.Code} (hp : polyVal E p ≠ 0) :
    (∀ q ∈ factorNumberFieldPoly E p, (polyVal E q).Monic ∧ Irreducible (polyVal E q)) ∧
    Polynomial.C (polyVal E p).leadingCoeff *
        ((factorNumberFieldPoly E p).map (polyVal E)).prod = polyVal E p := by
  let _ : Primcodable E.Code := E.prim
  have hsp : factorNumberFieldPolyCheck E p (factorNumberFieldPoly E p) = true :=
    searchWitness_spec (factorNumberFieldPolyCheck E) (factorNumberFieldPolyCheck_dom E) p
  have hpf : polyIsZero E p = false :=
    Bool.eq_false_iff.mpr fun hz => hp ((polyIsZero_iff E p).mp hz)
  rw [factorNumberFieldPolyCheck, hpf, Bool.cond_false] at hsp
  simp only [Bool.and_eq_true, List.all_eq_true, polyIsMonic_iff, isIrredNumberFieldPoly_iff,
    polyEqb_iff, polyVal_prodList] at hsp
  refine ⟨hsp.1, ?_⟩
  rw [← hsp.2, (polyVal_monicAssociate E hp).1, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), map_one, one_mul]

theorem comp_factorNumberFieldPoly {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable (List E.Code) (List (List E.Code))
      (@Primcodable.list _ E.prim)
      (@Primcodable.list _ (@Primcodable.list _ E.prim))
      (factorNumberFieldPoly E) := by
  let _ : Primcodable E.Code := E.prim
  refine computable_searchWitness ?_
  have hisEmpty : Computable (fun l : List (List E.Code) => l.isEmpty) :=
    (Primrec.eq.decide.to_comp.comp Primrec.list_length.to_comp (Computable.const 0)).of_eq
      fun l => by cases l <;> rfl
  exact Computable.cond ((comp_polyIsZero E).comp Computable.fst)
    (hisEmpty.comp Computable.snd)
    (Primrec.and.to_comp.comp
      (computable_list_all Computable.snd
        (Primrec.and.to_comp.comp
          ((comp_polyIsMonic E).comp Computable.snd)
          ((comp_isIrredNumberFieldPoly E).comp Computable.snd)).to₂)
      ((comp_polyEqb E).comp
        ((comp_polyMonicAssociate E).comp Computable.fst)
        ((comp_polyProdList E).comp Computable.snd)))

end TragerNumberField

end Papers.arxiv_2607_02751
