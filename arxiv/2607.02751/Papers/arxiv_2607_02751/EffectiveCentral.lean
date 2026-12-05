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

public import Papers.arxiv_2607_02751.EffectiveNumberFieldFactoring
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Bivariate Factorization in `K(T)[χ]` and `QuantumPlaneCenter K m`

This file builds genuine Turing-computable (`Mathlib.Computability.Computable`) algorithms for
bivariate Kronecker irreducibility testing and complete factorization over `K(T)[χ]` (and the
quantum-plane center `QuantumPlaneCenter K m = (CentralBase K m)[X]`) for any number field `K`,
via monic denominator-clearing, Gauss's Lemma on `K[T]`, `T`-degree bounding, and Lagrange
interpolation over subproducts of univariate factorizations at `T = 0, …, B`.

## Main definitions

- `Papers.arxiv_2607_02751.bivarPolyVal`, `ratFuncPolyToBivarMonic`, `bivarInterpCoeff`,
  `bivarNoFactorCheck`.
- `Papers.arxiv_2607_02751.isIrredRatFuncPoly`, `factorRatFuncPoly`,
  `isIrredCentralPoly`, `factorCentralPoly`.

## Main results

- `Papers.arxiv_2607_02751.monic_dvd_eq_sublist_prod`, `bivar_monic_irred_iff`,
  `bivarNoFactorCheck_iff`.
- `Papers.arxiv_2607_02751.isIrredCentralPoly_iff`, `comp_isIrredCentralPoly`,
  `factorCentralPoly_spec`, `comp_factorCentralPoly`.
-/

public section

open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

section BivariateKronecker

/-! ### Shared Bivariate Polynomial Representation and Kronecker Criterion -/

/-- Helper: a product of monic polynomials is monic. -/
theorem list_prod_monic {R : Type*} [CommSemiring R] {l : List R[X]}
    (h : ∀ p ∈ l, p.Monic) : l.prod.Monic := by
  induction l with
  | nil => exact Polynomial.monic_one
  | cons p t ih =>
    rw [List.prod_cons]
    exact (h p List.mem_cons_self).mul (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Helper: lift a sublist of `l.map f` back to a sublist of `l`. -/
theorem list_sublist_map_lift {α β : Type*} (f : α → β) {l : List α} {t : List β}
    (ht : t.Sublist (l.map f)) : ∃ lc : List α, lc.Sublist l ∧ lc.map f = t := by
  induction l generalizing t with
  | nil =>
    simp only [List.map_nil, List.sublist_nil] at ht
    subst ht
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at ht
    cases ht with
    | cons _ ht' =>
      obtain ⟨lc, h1, h2⟩ := ih ht'
      exact ⟨lc, List.Sublist.cons x h1, h2⟩
    | cons_cons _ ht' =>
      obtain ⟨lc, h1, h2⟩ := ih ht'
      exact ⟨x :: lc, List.Sublist.cons_cons x h1, by simp [h2]⟩

/-- Decode a list of `F[T]` polynomial codes as a bivariate polynomial `∈ F[T][χ]`. -/
noncomputable def bivarPolyVal {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) : F[X][X] :=
  ps.foldr (fun c acc => Polynomial.C (polyVal E c) + Polynomial.X * acc) 0

theorem bivarPolyVal_nil {F : Type*} [Field F] (E : EffectiveField F) :
    bivarPolyVal E [] = 0 := by rfl

theorem bivarPolyVal_cons {F : Type*} [Field F] (E : EffectiveField F)
    (c : List E.Code) (cs : List (List E.Code)) :
    bivarPolyVal E (c :: cs) = Polynomial.C (polyVal E c) + Polynomial.X * bivarPolyVal E cs := by
  rfl

theorem bivarPolyVal_coeff {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) (j : ℕ) :
    (bivarPolyVal E ps).coeff j = polyVal E (ps.getD j []) := by
  induction ps generalizing j with
  | nil => simp [bivarPolyVal_nil, polyVal_nil]
  | cons c cs ih =>
    rw [bivarPolyVal_cons]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

/-- Embed a bivariate polynomial code `∈ F[T][χ]` into `F(T)[χ]`. -/
noncomputable def embedBivarToRatFunc {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) : List (effectiveRatFunc E).Code :=
  ps.map fun c => effectiveRatFunc_mk E (c, polyOne E)

theorem polyVal_embedBivarToRatFunc {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) :
    polyVal (effectiveRatFunc E) (embedBivarToRatFunc E ps) =
      (bivarPolyVal E ps).map (algebraMap F[X] (RatFunc F)) := by
  induction ps with
  | nil => simp [embedBivarToRatFunc, bivarPolyVal_nil, polyVal_nil]
  | cons c cs ih =>
    rw [embedBivarToRatFunc, List.map_cons, polyVal_cons, bivarPolyVal_cons, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, effectiveRatFunc_mk_val, polyVal_one,
      map_one, div_one]
    exact congrArg (Polynomial.C (algebraMap F[X] (RatFunc F) (polyVal E c)) + Polynomial.X * ·) ih

theorem comp_embedBivarToRatFunc {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List (List E.Code)) (List (effectiveRatFunc E).Code)
      (@Primcodable.list _ (@Primcodable.list _ E.prim))
      (@Primcodable.list _ (effectiveRatFunc E).prim) (embedBivarToRatFunc E) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  exact computable_list_map Computable.id
    ((comp_effectiveRatFunc_mk E).comp
      (Computable.pair Computable.snd (Computable.const (polyOne E)))).to₂

/-- Evaluate `T ↦ k` (`k : ℕ`) on every `χ`-coefficient of a bivariate polynomial code `ps`. -/
def bivarEvalNat {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) (k : ℕ) : List E.Code :=
  ps.map fun c => polyEval E c (natCode E k)

theorem polyVal_bivarEvalNat {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) (k : ℕ) :
    polyVal E (bivarEvalNat E ps k) =
      (bivarPolyVal E ps).map (Polynomial.evalRingHom (k : F)) := by
  induction ps with
  | nil => simp [bivarEvalNat, bivarPolyVal_nil, polyVal_nil]
  | cons c cs ih =>
    rw [bivarEvalNat, List.map_cons, polyVal_cons, bivarPolyVal_cons, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, polyVal_eval, val_natCode]
    exact congrArg (Polynomial.C ((polyVal E c).eval (k : F)) + Polynomial.X * ·) ih

private theorem comp_bivarEvalNat_aux {C : Type} [Primcodable C]
    (natC : ℕ → C) (evalC : List C → C → C)
    (hnat : Computable natC) (heval : Computable₂ evalC) :
    Computable₂ (fun (ps : List (List C)) (k : ℕ) => ps.map fun c => evalC c (natC k)) :=
  computable_list_map Computable.fst
    (Computable₂.comp heval Computable.snd (hnat.comp (Computable.snd.comp Computable.fst))).to₂

theorem comp_bivarEvalNat {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable₂ (List (List E.Code)) ℕ (List E.Code)
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) _ (@Primcodable.list _ E.prim)
      (bivarEvalNat E) :=
  @comp_bivarEvalNat_aux E.Code E.prim (natCode E) (polyEval E) (comp_natCode E) (comp_polyEval E)

/-- Maximum `T`-degree over all `χ`-coefficients of `ps`. -/
def bivarMaxDegT {F : Type*} [Field F] (E : EffectiveField F) (ps : List (List E.Code)) : ℕ :=
  ps.foldr (fun c acc => max (polyDeg E c) acc) 0

theorem bivarMaxDegT_spec {F : Type*} [Field F] (E : EffectiveField F)
    (ps : List (List E.Code)) (j : ℕ) :
    ((bivarPolyVal E ps).coeff j).natDegree ≤ bivarMaxDegT E ps := by
  rw [bivarPolyVal_coeff]
  induction ps generalizing j with
  | nil => simp [bivarMaxDegT, polyVal_nil]
  | cons c cs ih =>
    rw [bivarMaxDegT, List.foldr_cons, ← bivarMaxDegT]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [← polyDeg_eq_natDegree E c]
      exact le_max_left _ _
    | succ j =>
      simp only [List.getD_cons_succ]
      exact le_trans (ih j) (le_max_right _ _)

private theorem comp_bivarMaxDegT_aux {C : Type} [Primcodable C]
    (degL : List C → ℕ) (hdeg : Computable degL) :
    Computable (fun ps : List (List C) => ps.foldr (fun c acc => max (degL c) acc) 0) :=
  computable_list_foldr Computable.id (Computable.const 0)
    (Primrec.nat_max.to_comp.comp
      (hdeg.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

theorem comp_bivarMaxDegT {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List (List E.Code)) ℕ
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) _ (bivarMaxDegT E) :=
  @comp_bivarMaxDegT_aux E.Code E.prim (polyDeg E) (comp_polyDeg E)

/-- Given specialized monic degree-`d` polynomials `qs = [q_0, …, q_B]` in `F[χ]`, reconstruct a
monic degree-`d` bivariate polynomial in `F[T][χ]` via coefficient-wise Lagrange interpolation. -/
def bivarInterpCoeff {F : Type*} [Field F] (E : EffectiveField F)
    (qs : List (List E.Code)) (d : ℕ) : List (List E.Code) :=
  ((List.range d).map fun j => lagrangeInterp E (qs.map fun q => q.getD j E.zero)) ++ [polyOne E]

theorem bivarInterpCoeff_monic {F : Type*} [Field F] (E : EffectiveField F)
    (qs : List (List E.Code)) (d : ℕ) :
    (bivarPolyVal E (bivarInterpCoeff E qs d)).Monic ∧
    (bivarPolyVal E (bivarInterpCoeff E qs d)).natDegree = d := by
  have hlen : (bivarInterpCoeff E qs d).length = d + 1 := by simp [bivarInterpCoeff]
  have hcoeff_d : (bivarPolyVal E (bivarInterpCoeff E qs d)).coeff d = 1 := by
    rw [bivarPolyVal_coeff]
    dsimp only [bivarInterpCoeff]
    rw [list_getD_of_lt _ _ (by simp), List.getElem_append_right (by simp)]
    simp [polyVal_one]
  have hcoeff_gt : ∀ k, d < k → (bivarPolyVal E (bivarInterpCoeff E qs d)).coeff k = 0 := by
    intro k hk
    rw [bivarPolyVal_coeff, list_getD_of_le _ _ (by omega), polyVal_nil]
  have hdeg : (bivarPolyVal E (bivarInterpCoeff E qs d)).natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]

private theorem comp_bivarInterpCoeff_aux {C : Type} [Primcodable C]
    (zero : C) (oneL : List C) (interpL : List C → List C) (hinterp : Computable interpL) :
    Computable₂ (fun (qs : List (List C)) (d : ℕ) =>
      ((List.range d).map fun j => interpL (qs.map fun q => q.getD j zero)) ++ [oneL]) := by
  have hvals : Computable₂ fun (qsd : List (List C) × ℕ) (j : ℕ) =>
      qsd.1.map fun q => q.getD j zero :=
    computable_list_map (Computable.fst.comp Computable.fst)
      ((Primrec.list_getD zero).to_comp.comp Computable.snd
        (Computable.snd.comp Computable.fst)).to₂
  have hbody : Computable₂ fun (qs : List (List C)) (d : ℕ) =>
      (List.range d).map fun j => interpL (qs.map fun q => q.getD j zero) :=
    computable_list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (hinterp.comp hvals).to₂
  exact Primrec.list_append.to_comp.comp hbody (Computable.const ([oneL] : List (List C)))

theorem comp_bivarInterpCoeff {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable₂ (List (List E.Code)) ℕ (List (List E.Code))
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) _
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) (bivarInterpCoeff E) :=
  @comp_bivarInterpCoeff_aux E.Code E.prim E.zero (polyOne E) (lagrangeInterp E)
    (comp_lagrangeInterp E)

/-- Every monic divisor of a product of monic irreducibles in `F[X]` equals the product of some
sublist. -/
theorem monic_dvd_eq_sublist_prod {F : Type*} [Field F] {L : List F[X]}
    (hL : ∀ p ∈ L, p.Monic ∧ Irreducible p) {q : F[X]} (hqM : q.Monic) (hdvd : q ∣ L.prod) :
    ∃ s : List F[X], s.Sublist L ∧ q = s.prod := by
  induction L generalizing q with
  | nil =>
    rw [List.prod_nil] at hdvd
    have hq1 : q = 1 := Polynomial.eq_of_monic_of_associated hqM Polynomial.monic_one
      (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hdvd))
    exact ⟨[], List.Sublist.slnil, hq1⟩
  | cons p t ih =>
    have hpM : p.Monic := (hL p List.mem_cons_self).1
    have hp_irr : Irreducible p := (hL p List.mem_cons_self).2
    have ht : ∀ r ∈ t, r.Monic ∧ Irreducible r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    rw [List.prod_cons] at hdvd
    rcases hdvd with ⟨r, hr⟩
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp_dvd_qr : p ∣ q * r := ⟨t.prod, hr.symm⟩
    rcases hp_prime.dvd_or_dvd hp_dvd_qr with ⟨q', hq'⟩ | ⟨r', hr'⟩
    · have hq'M : q'.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hq'
        rw [hqM.leadingCoeff, Polynomial.leadingCoeff_mul, hpM.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq'_dvd : q' ∣ t.prod := by
        refine ⟨r, ?_⟩
        apply mul_left_cancel₀ hpM.ne_zero
        calc p * t.prod = q * r := hr
          _ = (p * q') * r := by rw [hq']
          _ = p * (q' * r) := mul_assoc _ _ _
      obtain ⟨s, hs_sub, hq'_eq⟩ := ih ht hq'M hq'_dvd
      exact ⟨p :: s, List.Sublist.cons_cons p hs_sub, by rw [List.prod_cons, ← hq'_eq, hq']⟩
    · have hq_dvd : q ∣ t.prod := by
        refine ⟨r', ?_⟩
        apply mul_left_cancel₀ hpM.ne_zero
        calc p * t.prod = q * r := hr
          _ = q * (p * r') := by rw [hr']
          _ = p * (q * r') := by ring
      obtain ⟨s, hs_sub, hq_eq⟩ := ih ht hqM hq_dvd
      exact ⟨s, List.Sublist.cons p hs_sub, hq_eq⟩

/-- Variable-swap ring homomorphism `F[T][χ] →+* F[χ][T]` sending `T ↦ T` and `χ ↦ C χ`. -/
private noncomputable def swapPoly (F : Type*) [Field F] : F[X][X] →+* F[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

private theorem swapPoly_coeff_coeff {F : Type*} [Field F] (P : F[X][X]) (m j : ℕ) :
    ((swapPoly F P).coeff m).coeff j = (P.coeff j).coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    rw [swapPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coe_mapRingHom]
    have hpow : (Polynomial.C Polynomial.X : F[X][X]) ^ k = Polynomial.C (Polynomial.X ^ k) := by
      rw [← map_pow]
    rw [hpow, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Ne.symm hkj]

private theorem swapPoly_injective (F : Type*) [Field F] : Function.Injective (swapPoly F) := by
  intro P Q hPQ
  ext j m
  have := congrArg (fun R : F[X][X] => (R.coeff m).coeff j) hPQ
  rwa [swapPoly_coeff_coeff, swapPoly_coeff_coeff] at this

private theorem natDegree_swapPoly_le_iff {F : Type*} [Field F] (P : F[X][X]) (B : ℕ) :
    (swapPoly F P).natDegree ≤ B ↔ ∀ j, (P.coeff j).natDegree ≤ B := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [← swapPoly_coeff_coeff, h m hm, Polynomial.coeff_zero]
  · intro h m hm
    ext j
    rw [swapPoly_coeff_coeff, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hm)

/-- Shared bivariate Kronecker irreducibility criterion over any characteristic-zero field `F`:
a monic polynomial `ψ ∈ F[T][χ]` of `χ`-degree `n ≥ 2` and `T`-degree `≤ B` is irreducible in
`F(T)[χ]` iff no monic factor `A ∈ F[T][χ]` of `χ`-degree `1 ≤ d ≤ n / 2` and `T`-degree `≤ B`
whose specializations `A(k, χ)` (`k ≤ B`) are subproducts of the monic irreducible factorizations
`L_k` of `ψ(k, χ)` divides `ψ` in `F(T)[χ]`. -/
theorem bivar_monic_irred_iff {F : Type*} [Field F]
    {ψ : F[X][X]} {n B : ℕ} (hψM : ψ.Monic) (hψdeg : ψ.natDegree = n) (hn2 : 2 ≤ n)
    (hB : ∀ j, (ψ.coeff j).natDegree ≤ B)
    (L : ℕ → List F[X])
    (hL_irred : ∀ k ≤ B, ∀ p ∈ L k, p.Monic ∧ Irreducible p)
    (hL_prod : ∀ k ≤ B, (L k).prod = ψ.map (Polynomial.evalRingHom (k : F))) :
    Irreducible (ψ.map (algebraMap F[X] (RatFunc F))) ↔
      ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ n / 2 ∧
        ∃ A : F[X][X], A.Monic ∧ A.natDegree = d ∧ (∀ j, (A.coeff j).natDegree ≤ B) ∧
          (∀ k ≤ B, ∃ s : List F[X], s.Sublist (L k) ∧
            A.map (Polynomial.evalRingHom (k : F)) = s.prod) ∧
          A.map (algebraMap F[X] (RatFunc F)) ∣ ψ.map (algebraMap F[X] (RatFunc F)) := by
  have hψ_prim : ψ.IsPrimitive := hψM.isPrimitive
  have hgauss : Irreducible ψ ↔ Irreducible (ψ.map (algebraMap F[X] (RatFunc F))) :=
    Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F) hψ_prim
  constructor
  · intro hirr
    rintro ⟨d, hd1, hd_half, A, hAM, hAdeg, _, _, ⟨Q, hQ⟩⟩
    have hA_nu : ¬ IsUnit (A.map (algebraMap F[X] (RatFunc F))) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective F), hAdeg] at this
      omega
    have hQ_u : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hA_nu
    have hQ_deg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQ_u
    have hA_ne : A.map (algebraMap F[X] (RatFunc F)) ≠ 0 := by
      rw [ne_eq, Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective F)]
      exact hAM.ne_zero
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective F), hψdeg,
      Polynomial.natDegree_mul hA_ne hQ_u.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective F), hAdeg,
      hQ_deg, add_zero] at hdeg
    omega
  · intro hno
    rw [← hgauss]
    have hψ_nu : ¬ IsUnit ψ := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨hψ_nu, fun u v huv => ?_⟩
    by_contra hboth
    push Not at hboth
    have hu0 : u ≠ 0 := fun hz => hψM.ne_zero (by rw [huv, hz, zero_mul])
    have hv0 : v ≠ 0 := fun hz => hψM.ne_zero (by rw [huv, hz, mul_zero])
    -- Leading coefficients multiply to `1`, so both are units in `F[T]`
    have hlc_mul : u.leadingCoeff * v.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff huv
      rw [hψM.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hlu : IsUnit u.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc_mul⟩
    have hlv : IsUnit v.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨u.leadingCoeff, mul_comm v.leadingCoeff u.leadingCoeff ▸ hlc_mul⟩
    -- Normalize `u` and `v` to monic factors `um`, `vm` in `F[T][χ]`
    let um : F[X][X] := Polynomial.C v.leadingCoeff * u
    let vm : F[X][X] := Polynomial.C u.leadingCoeff * v
    have hum_M : um.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_comm, hlc_mul]
    have hvm_M : vm.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_mul]
    have huv_m : ψ = um * vm := by
      calc ψ = u * v := huv
        _ = Polynomial.C (u.leadingCoeff * v.leadingCoeff) * (u * v) := by
            rw [hlc_mul, map_one, one_mul]
        _ = um * vm := by dsimp [um, vm]; rw [map_mul]; ring
    have hum_pos : 0 < um.natDegree := by
      by_contra h0
      have hzd : um.natDegree = 0 := by omega
      have hum1 : um = 1 := Polynomial.eq_one_of_monic_natDegree_zero hum_M hzd
      have hu_eq : u = Polynomial.C u.leadingCoeff := by
        calc u = Polynomial.C (u.leadingCoeff * v.leadingCoeff) * u := by
              rw [hlc_mul, map_one, one_mul]
          _ = Polynomial.C u.leadingCoeff * um := by dsimp [um]; rw [map_mul, mul_assoc]
          _ = Polynomial.C u.leadingCoeff := by rw [hum1, mul_one]
      exact hboth.1 (hu_eq ▸ hlu.map Polynomial.C)
    have hvm_pos : 0 < vm.natDegree := by
      by_contra h0
      have hzd : vm.natDegree = 0 := by omega
      have hvm1 : vm = 1 := Polynomial.eq_one_of_monic_natDegree_zero hvm_M hzd
      have hv_eq : v = Polynomial.C v.leadingCoeff := by
        calc v = Polynomial.C (u.leadingCoeff * v.leadingCoeff) * v := by
              rw [hlc_mul, map_one, one_mul]
          _ = Polynomial.C v.leadingCoeff * vm := by dsimp [vm]; rw [map_mul]; ring
          _ = Polynomial.C v.leadingCoeff := by rw [hvm1, mul_one]
      exact hboth.2 (hv_eq ▸ hlv.map Polynomial.C)
    have hdeg_sum : um.natDegree + vm.natDegree = n := by
      rw [← hψdeg, huv_m, Polynomial.natDegree_mul hum_M.ne_zero hvm_M.ne_zero]
    -- Bound the `T`-degree of both `um` and `vm` via `swapPoly`
    have hsw_eq : swapPoly F ψ = swapPoly F um * swapPoly F vm := by
      rw [huv_m, map_mul]
    have hsw_u0 : swapPoly F um ≠ 0 := fun hz =>
      hum_M.ne_zero (swapPoly_injective F (by rw [hz, map_zero]))
    have hsw_v0 : swapPoly F vm ≠ 0 := fun hz =>
      hvm_M.ne_zero (swapPoly_injective F (by rw [hz, map_zero]))
    have hsw_deg : (swapPoly F um).natDegree + (swapPoly F vm).natDegree ≤ B := by
      rw [← Polynomial.natDegree_mul hsw_u0 hsw_v0, ← hsw_eq, natDegree_swapPoly_le_iff]
      exact hB
    -- Pick the factor `A ∈ {um, vm}` of smaller `χ`-degree `1 ≤ d ≤ n / 2`
    have hex_A : ∃ A : F[X][X], A.Monic ∧ 1 ≤ A.natDegree ∧ A.natDegree ≤ n / 2 ∧
        A ∣ ψ ∧ ∀ j, (A.coeff j).natDegree ≤ B := by
      by_cases hle : um.natDegree ≤ vm.natDegree
      · refine ⟨um, hum_M, by omega, by omega, ⟨vm, huv_m⟩, ?_⟩
        exact (natDegree_swapPoly_le_iff um B).mp (by omega)
      · refine ⟨vm, hvm_M, by omega, by omega, ⟨um, by rw [mul_comm, huv_m]⟩, ?_⟩
        exact (natDegree_swapPoly_le_iff vm B).mp (by omega)
    rcases hex_A with ⟨A, hAM, hA1, hAhalf, hAdvd, hAB⟩
    apply hno
    refine ⟨A.natDegree, hA1, hAhalf, A, hAM, rfl, hAB, ?_, ?_⟩
    · intro k hk
      have hAk_M : (A.map (Polynomial.evalRingHom (k : F))).Monic := hAM.map _
      have hAk_dvd : A.map (Polynomial.evalRingHom (k : F)) ∣ (L k).prod := by
        rw [hL_prod k hk]
        rcases hAdvd with ⟨R, hR⟩
        exact ⟨R.map (Polynomial.evalRingHom (k : F)), by rw [hR, Polynomial.map_mul]⟩
      exact monic_dvd_eq_sublist_prod (hL_irred k hk) hAk_M hAk_dvd
    · rcases hAdvd with ⟨R, hR⟩
      exact ⟨R.map (algebraMap F[X] (RatFunc F)), by rw [hR, Polynomial.map_mul]⟩

/-- Scaling substitution `X ↦ c * X` (`c ≠ 0`) preserves irreducibility over any field `K`. -/
theorem irreducible_comp_C_mul_X {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (p : K[X]) :
    Irreducible (p.comp (Polynomial.C c * Polynomial.X)) ↔ Irreducible p := by
  have hcomp_inv : ∀ (a : K) (ha : a ≠ 0) (q : K[X]),
      (q.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C a⁻¹ * Polynomial.X) = q := by
    intro a ha q
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, Polynomial.comp_X]
  have hunit : ∀ (a : K) (ha : a ≠ 0) (q : K[X]),
      IsUnit (q.comp (Polynomial.C a * Polynomial.X)) ↔ IsUnit q := by
    intro a ha q
    constructor
    · rintro ⟨⟨u, v, huv, _⟩, hq⟩
      change u = q.comp (Polynomial.C a * Polynomial.X) at hq
      have h1 : q * v.comp (Polynomial.C a⁻¹ * Polynomial.X) = 1 := by
        have := congrArg (fun r : K[X] => r.comp (Polynomial.C a⁻¹ * Polynomial.X)) huv
        rw [Polynomial.mul_comp, Polynomial.one_comp, hq, hcomp_inv a ha q] at this
        exact this
      exact isUnit_iff_exists_inv.mpr ⟨v.comp (Polynomial.C a⁻¹ * Polynomial.X), h1⟩
    · rintro ⟨⟨u, v, huv, _⟩, hq⟩
      change u = q at hq
      have h1 : q.comp (Polynomial.C a * Polynomial.X) *
          v.comp (Polynomial.C a * Polynomial.X) = 1 := by
        rw [← Polynomial.mul_comp, ← hq, huv, Polynomial.one_comp]
      exact isUnit_iff_exists_inv.mpr ⟨v.comp (Polynomial.C a * Polynomial.X), h1⟩
  constructor
  · intro hirr
    refine ⟨fun hu => hirr.not_isUnit ((hunit c hc p).mpr hu), fun a b hab => ?_⟩
    have hmul : p.comp (Polynomial.C c * Polynomial.X) =
        a.comp (Polynomial.C c * Polynomial.X) * b.comp (Polynomial.C c * Polynomial.X) := by
      rw [hab, Polynomial.mul_comp]
    rcases hirr.isUnit_or_isUnit hmul with ha | hb
    · left; exact (hunit c hc a).mp ha
    · right; exact (hunit c hc b).mp hb
  · intro hirr
    refine ⟨fun hu => hirr.not_isUnit ((hunit c hc p).mp hu), fun a b hab => ?_⟩
    have hmul : p = a.comp (Polynomial.C c⁻¹ * Polynomial.X) *
        b.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
      rw [← Polynomial.mul_comp, ← hab, hcomp_inv c hc p]
    rcases hirr.isUnit_or_isUnit hmul with ha | hb
    · left; exact (hunit c⁻¹ (inv_ne_zero hc) a).mp ha
    · right; exact (hunit c⁻¹ (inv_ne_zero hc) b).mp hb

/-- Local power helper on polynomial codes with transparent recursion for computability proofs. -/
private def bivarPolyPow {F : Type*} [Field F] (E : EffectiveField F) (p : List E.Code) :
    ℕ → List E.Code
  | 0 => polyOne E
  | k + 1 => polyMul E p (bivarPolyPow E p k)

private theorem polyVal_bivarPolyPow {F : Type*} [Field F] (E : EffectiveField F)
    (p : List E.Code) (k : ℕ) :
    polyVal E (bivarPolyPow E p k) = (polyVal E p) ^ k := by
  induction k with
  | zero => simp [bivarPolyPow, polyVal_one]
  | succ k ih => rw [bivarPolyPow, polyVal_mul, ih, pow_succ']

/-- Clear `T`-denominators and apply the monicizing scaling `χ ↦ χ / D_0(T)` to a polynomial code
`p ∈ F(T)[χ]`, producing a bivariate polynomial `ψ ∈ F[T][χ]` that is monic in `χ` of degree
`n = deg_χ(p)` with `ψ(T, D_0(T) χ) = D_0(T)^n * monicAssociate(p)(T, χ)`. -/
noncomputable def ratFuncPolyToBivarMonic {F : Type*} [Field F] (E : EffectiveField F)
    (p : List (effectiveRatFunc E).Code) : List (List E.Code) :=
  let p1 := polyMonicAssociate (effectiveRatFunc E) p
  let n := polyDeg (effectiveRatFunc E) p1
  let sanitized : List (List E.Code × List E.Code) :=
    (List.range n).map fun i =>
      let pq := effectiveRatFunc_parts E (p1.getD i (effectiveRatFunc E).zero)
      if polyIsZero E pq.2 then ([], polyOne E) else pq
  let dens : List (List E.Code) := sanitized.map Prod.snd
  let D0 : List E.Code := polyProdList E dens
  let lowCoeffs : List (List E.Code) :=
    (List.range n).map fun i =>
      let num_i := (sanitized.getD i ([], polyOne E)).1
      let otherDens := dens.take i ++ dens.drop (i + 1)
      let D0_pow := bivarPolyPow E D0 (n - 1 - i)
      polyMul E D0_pow (polyMul E num_i (polyProdList E otherDens))
  lowCoeffs ++ [polyOne E]

theorem ratFuncPolyToBivarMonic_spec {F : Type*} [Field F] (E : EffectiveField F)
    {p : List (effectiveRatFunc E).Code} (hp : polyVal (effectiveRatFunc E) p ≠ 0) :
    let ψ := bivarPolyVal E (ratFuncPolyToBivarMonic E p)
    ψ.Monic ∧
    ψ.natDegree = (polyVal (effectiveRatFunc E) p).natDegree ∧
    (Irreducible (ψ.map (algebraMap F[X] (RatFunc F))) ↔
      Irreducible (polyVal (effectiveRatFunc E) p)) := by
  set p1 := polyMonicAssociate (effectiveRatFunc E) p
  have hp1_spec := polyVal_monicAssociate (effectiveRatFunc E) hp
  set n := (polyVal (effectiveRatFunc E) p).natDegree
  have hp1_deg : (polyVal (effectiveRatFunc E) p1).natDegree = n := by
    rw [hp1_spec.1,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]
  have hn_eq : polyDeg (effectiveRatFunc E) p1 = n := by
    rw [polyDeg_eq_natDegree, hp1_deg]
  let sanitized : List (List E.Code × List E.Code) :=
    (List.range n).map fun i =>
      let pq := effectiveRatFunc_parts E (p1.getD i (effectiveRatFunc E).zero)
      if polyIsZero E pq.2 then ([], polyOne E) else pq
  let dens : List (List E.Code) := sanitized.map Prod.snd
  let D0 : List E.Code := polyProdList E dens
  have hsan_len : sanitized.length = n := by simp [sanitized]
  have hdens_len : dens.length = n := by simp [dens, hsan_len]
  have hsan_den_ne : ∀ i < n, polyVal E (dens.getD i (polyOne E)) ≠ 0 := by
    intro i hi
    rw [list_getD_of_lt _ _ (by omega)]
    simp only [dens, sanitized, List.getElem_map, List.getElem_range]
    split_ifs with hz
    · simp [polyVal_one]
    · exact fun h0 => hz ((polyIsZero_iff E _).mpr h0)
  have hsan_val : ∀ i < n,
      algebraMap F[X] (RatFunc F) (polyVal E (sanitized.getD i ([], polyOne E)).1) /
        algebraMap F[X] (RatFunc F) (polyVal E (dens.getD i (polyOne E))) =
      (polyVal (effectiveRatFunc E) p1).coeff i := by
    intro i hi
    rw [polyVal_coeff, list_getD_of_lt _ _ (by omega), list_getD_of_lt _ _ (by omega)]
    simp only [dens, sanitized, List.getElem_map, List.getElem_range]
    split_ifs with hz
    · have hd0 : polyVal E (effectiveRatFunc_parts E (p1.getD i (effectiveRatFunc E).zero)).2 =
          0 := (polyIsZero_iff E _).mp hz
      have hval := effectiveRatFunc_parts_val E (p1.getD i (effectiveRatFunc E).zero)
      rw [hd0, map_zero, div_zero] at hval
      simp only [polyVal_nil, polyVal_one, map_zero, map_one, zero_div]
      exact hval
    · exact effectiveRatFunc_parts_val E (p1.getD i (effectiveRatFunc E).zero)
  have hD0_ne : polyVal E D0 ≠ 0 := by
    rw [polyVal_prodList]
    have hall : ∀ q ∈ dens.map (polyVal E), q ≠ 0 := by
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨d_c, hd_c, rfl⟩
      rw [List.mem_iff_getElem] at hd_c
      rcases hd_c with ⟨i, hi, rfl⟩
      have hlt : i < n := by omega
      have := hsan_den_ne i hlt
      rwa [list_getD_of_lt _ _ hi] at this
    exact List.prod_ne_zero fun h0 => hall 0 h0 rfl
  have hD0_split : ∀ i < n,
      polyVal E D0 = polyVal E (dens.getD i (polyOne E)) *
        polyVal E (polyProdList E (dens.take i ++ dens.drop (i + 1))) := by
    intro i hi
    have hlt : i < dens.length := by omega
    have hdecomp : dens = dens.take i ++ dens[i] :: dens.drop (i + 1) :=
      calc dens = dens.take i ++ dens.drop i := (List.take_append_drop i dens).symm
        _ = dens.take i ++ dens[i] :: dens.drop (i + 1) := by rw [List.drop_eq_getElem_cons hlt]
    conv_lhs => rw [show D0 = polyProdList E dens from rfl, hdecomp]
    rw [polyVal_prodList, polyVal_prodList, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, List.map_append, List.prod_append, list_getD_of_lt _ _ hlt]
    ring
  set ψ := bivarPolyVal E (ratFuncPolyToBivarMonic E p)
  have hψ_list : ratFuncPolyToBivarMonic E p =
      ((List.range n).map fun i =>
        let num_i := (sanitized.getD i ([], polyOne E)).1
        let otherDens := dens.take i ++ dens.drop (i + 1)
        let D0_pow := bivarPolyPow E D0 (n - 1 - i)
        polyMul E D0_pow (polyMul E num_i (polyProdList E otherDens))) ++ [polyOne E] := by
    simp only [ratFuncPolyToBivarMonic, p1, hn_eq, sanitized, dens, D0]
  have hψ_coeff_n : ψ.coeff n = 1 := by
    rw [show ψ = bivarPolyVal E (ratFuncPolyToBivarMonic E p) from rfl, hψ_list,
      bivarPolyVal_coeff, list_getD_of_lt _ _ (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp [polyVal_one]
  have hψ_coeff_gt : ∀ k, n < k → ψ.coeff k = 0 := by
    intro k hk
    rw [show ψ = bivarPolyVal E (ratFuncPolyToBivarMonic E p) from rfl, hψ_list,
      bivarPolyVal_coeff, list_getD_of_le _ _ (by simp; omega), polyVal_nil]
  have hψ_deg : ψ.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hψ_coeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hψ_coeff_n]; exact one_ne_zero)
  have hψ_M : ψ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hψ_deg, hψ_coeff_n]
  refine ⟨hψ_M, hψ_deg, ?_⟩
  -- Prove `ψ.map(algebraMap).comp (C D0 * X) = C (D0 ^ n) * p1` in `(RatFunc F)[χ]`!
  set D0_rf : RatFunc F := algebraMap F[X] (RatFunc F) (polyVal E D0)
  have hD0_rf_ne : D0_rf ≠ 0 := RatFunc.algebraMap_ne_zero hD0_ne
  have hcomp_eq :
      (ψ.map (algebraMap F[X] (RatFunc F))).comp (Polynomial.C D0_rf * Polynomial.X) =
        Polynomial.C (D0_rf ^ n) * polyVal (effectiveRatFunc E) p1 := by
    ext k
    have hcoeff_comp : ∀ (Q : (RatFunc F)[X]) (c : RatFunc F) (k : ℕ),
        (Q.comp (Polynomial.C c * Polynomial.X)).coeff k = Q.coeff k * c ^ k := by
      intro Q c k
      induction Q using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.add_comp, ha, hb, add_mul]
      | monomial j a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
          ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        by_cases hjk : k = j
        · subst hjk; simp
        · simp [hjk]
    rw [hcoeff_comp, Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hkn : k < n
    · rw [show ψ = bivarPolyVal E (ratFuncPolyToBivarMonic E p) from rfl, hψ_list,
        bivarPolyVal_coeff, list_getD_of_lt _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, polyVal_mul, polyVal_bivarPolyPow,
        map_mul, map_pow]
      have hden_rf_ne : algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E))) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (hsan_den_ne k hkn)
      have hsplit_rf : D0_rf =
          algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E))) *
            algebraMap F[X] (RatFunc F)
              (polyVal E (polyProdList E (dens.take k ++ dens.drop (k + 1)))) := by
        dsimp [D0_rf]; rw [← map_mul]; exact congrArg _ (hD0_split k hkn)
      have hother : algebraMap F[X] (RatFunc F)
            (polyVal E (polyProdList E (dens.take k ++ dens.drop (k + 1)))) =
          D0_rf / algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E))) := by
        rw [eq_div_iff hden_rf_ne, mul_comm, ← hsplit_rf]
      rw [hother, ← hsan_val k hkn]
      have hexp : n - 1 - k + 1 + k = n := by omega
      calc D0_rf ^ (n - 1 - k) *
              (algebraMap F[X] (RatFunc F) (polyVal E (sanitized.getD k ([], polyOne E)).1) *
                (D0_rf / algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E))))) *
            D0_rf ^ k
          = (D0_rf ^ (n - 1 - k) * D0_rf * D0_rf ^ k) *
              (algebraMap F[X] (RatFunc F) (polyVal E (sanitized.getD k ([], polyOne E)).1) /
                algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E)))) := by ring
        _ = D0_rf ^ n *
              (algebraMap F[X] (RatFunc F) (polyVal E (sanitized.getD k ([], polyOne E)).1) /
                algebraMap F[X] (RatFunc F) (polyVal E (dens.getD k (polyOne E)))) := by
            rw [← pow_succ, ← pow_add, hexp]
    · by_cases hkeq : k = n
      · subst hkeq
        rw [hψ_coeff_n, map_one, one_mul, ← hp1_deg, ← Polynomial.leadingCoeff,
          hp1_spec.2.leadingCoeff, mul_one]
      · have hgt : n < k := by omega
        rw [hψ_coeff_gt k hgt, map_zero, zero_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hp1_deg.symm ▸ hgt), mul_zero]
  rw [← irreducible_comp_C_mul_X hD0_rf_ne, hcomp_eq]
  have huD : IsUnit (Polynomial.C (D0_rf ^ n)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero n hD0_rf_ne)).map Polynomial.C
  have hassoc1 : Associated (Polynomial.C (D0_rf ^ n) * polyVal (effectiveRatFunc E) p1)
      (polyVal (effectiveRatFunc E) p1) := by
    rw [mul_comm]; exact associated_mul_unit_left _ _ huD
  have hlc_ne : (polyVal (effectiveRatFunc E) p).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp
  have huL : IsUnit (Polynomial.C (polyVal (effectiveRatFunc E) p).leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne)).map Polynomial.C
  have hassoc2 : Associated (polyVal (effectiveRatFunc E) p1) (polyVal (effectiveRatFunc E) p) := by
    rw [hp1_spec.1, mul_comm]; exact associated_mul_unit_left _ _ huL
  exact (hassoc1.trans hassoc2).irreducible_iff

private theorem comp_ratFuncPolyToBivarMonic_aux {C R : Type} [Primcodable C] [Primcodable R]
    (zeroR : R) (oneL : List C)
    (monicR : List R → List R) (degR : List R → ℕ) (partsR : R → List C × List C)
    (isZeroL : List C → Bool) (prodL : List (List C) → List C)
    (powL : List C → ℕ → List C) (mulL : List C → List C → List C)
    (hmonicR : Computable monicR) (hdegR : Computable degR) (hpartsR : Computable partsR)
    (hisZeroL : Computable isZeroL) (hprodL : Computable prodL)
    (hpowL : Computable₂ powL) (hmulL : Computable₂ mulL) :
    Computable (fun p : List R =>
      let p1 := monicR p
      let n := degR p1
      let sanitized : List (List C × List C) :=
        (List.range n).map fun i =>
          let pq := partsR (p1.getD i zeroR)
          if isZeroL pq.2 then ([], oneL) else pq
      let dens : List (List C) := sanitized.map Prod.snd
      let D0 : List C := prodL dens
      let lowCoeffs : List (List C) :=
        (List.range n).map fun i =>
          let num_i := (sanitized.getD i ([], oneL)).1
          let otherDens := dens.take i ++ dens.drop (i + 1)
          let D0_pow := powL D0 (n - 1 - i)
          mulL D0_pow (mulL num_i (prodL otherDens))
      lowCoeffs ++ [oneL]) := by
  have hn : Computable fun p : List R => degR (monicR p) := hdegR.comp hmonicR
  have hpq : Computable₂ fun (p : List R) (i : ℕ) => partsR ((monicR p).getD i zeroR) :=
    hpartsR.comp ((Primrec.list_getD zeroR).to_comp.comp (hmonicR.comp Computable.fst)
      Computable.snd)
  have hsan_elem : Computable₂ fun (p : List R) (i : ℕ) =>
      cond (isZeroL (partsR ((monicR p).getD i zeroR)).2)
        (([], oneL) : List C × List C) (partsR ((monicR p).getD i zeroR)) :=
    Computable.cond (hisZeroL.comp (Computable.snd.comp hpq))
      (Computable.const (([], oneL) : List C × List C)) hpq
  have hsan : Computable fun p : List R =>
      (List.range (degR (monicR p))).map fun i =>
        let pq := partsR ((monicR p).getD i zeroR)
        if isZeroL pq.2 then ([], oneL) else pq :=
    (computable_list_map (Primrec.list_range.to_comp.comp hn) hsan_elem).of_eq fun p => by
      refine List.map_congr_left fun i _ => ?_
      simp [Bool.cond_eq_ite]
  have hdens : Computable fun p : List R =>
      ((List.range (degR (monicR p))).map fun i =>
        let pq := partsR ((monicR p).getD i zeroR)
        if isZeroL pq.2 then ([], oneL) else pq).map Prod.snd :=
    computable_list_map hsan (Computable.snd.comp Computable.snd).to₂
  have hD0 : Computable fun p : List R => prodL (((List.range (degR (monicR p))).map fun i =>
      let pq := partsR ((monicR p).getD i zeroR)
      if isZeroL pq.2 then ([], oneL) else pq).map Prod.snd) :=
    hprodL.comp hdens
  have hlow : Computable fun p : List R =>
      let sanitized := (List.range (degR (monicR p))).map fun i =>
        let pq := partsR ((monicR p).getD i zeroR)
        if isZeroL pq.2 then ([], oneL) else pq
      let dens := sanitized.map Prod.snd
      let D0 := prodL dens
      (List.range (degR (monicR p))).map fun i =>
        mulL (powL D0 (degR (monicR p) - 1 - i))
          (mulL (sanitized.getD i ([], oneL)).1 (prodL (dens.take i ++ dens.drop (i + 1)))) := by
    have hnum : Computable₂ fun (p : List R) (i : ℕ) =>
        (((List.range (degR (monicR p))).map fun j =>
          let pq := partsR ((monicR p).getD j zeroR)
          if isZeroL pq.2 then ([], oneL) else pq).getD i ([], oneL)).1 :=
      Computable.fst.comp ((Primrec.list_getD (([], oneL) : List C × List C)).to_comp.comp
        (hsan.comp Computable.fst) Computable.snd)
    have hother : Computable₂ fun (p : List R) (i : ℕ) =>
        let dens := ((List.range (degR (monicR p))).map fun j =>
          let pq := partsR ((monicR p).getD j zeroR)
          if isZeroL pq.2 then ([], oneL) else pq).map Prod.snd
        dens.take i ++ dens.drop (i + 1) :=
      Primrec.list_append.to_comp.comp
        (computable_list_take.comp Computable.snd (hdens.comp Computable.fst))
        (computable_list_drop.comp (Primrec.succ.to_comp.comp Computable.snd)
          (hdens.comp Computable.fst))
    have hpow : Computable₂ fun (p : List R) (i : ℕ) =>
        let D0 := prodL (((List.range (degR (monicR p))).map fun j =>
          let pq := partsR ((monicR p).getD j zeroR)
          if isZeroL pq.2 then ([], oneL) else pq).map Prod.snd)
        powL D0 (degR (monicR p) - 1 - i) :=
      Computable₂.comp hpowL (hD0.comp Computable.fst)
        (Primrec.nat_sub.to_comp.comp
          (Primrec.nat_sub.to_comp.comp (hn.comp Computable.fst) (Computable.const 1))
          Computable.snd)
    exact computable_list_map (Primrec.list_range.to_comp.comp hn)
      (Computable₂.comp hmulL hpow
        (Computable₂.comp hmulL hnum (hprodL.comp hother))).to₂
  exact Primrec.list_append.to_comp.comp hlow (Computable.const ([oneL] : List (List C)))

private theorem comp_polyPow_aux {C : Type} [Primcodable C]
    (oneL : List C) (mulL : List C → List C → List C) (hmul : Computable₂ mulL) :
    Computable₂ (fun (p : List C) (k : ℕ) =>
      Nat.rec (motive := fun _ => List C) oneL (fun _ ih => mulL p ih) k) :=
  Computable.nat_rec Computable.snd (Computable.const oneL)
    (Computable₂.comp hmul (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂

private theorem comp_bivarPolyPow {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable₂ (List E.Code) ℕ (List E.Code)
      (@Primcodable.list _ E.prim) _ (@Primcodable.list _ E.prim) (bivarPolyPow E) := by
  let _ : Primcodable E.Code := E.prim
  exact (@comp_polyPow_aux E.Code E.prim (polyOne E) (polyMul E) (comp_polyMul E)).of_eq
    fun pk => by
    induction pk.2 with
    | zero => rfl
    | succ k ih =>
      dsimp only at ih
      change polyMul E pk.1 (Nat.rec (motive := fun _ => List E.Code) (polyOne E)
        (fun _ ih => polyMul E pk.1 ih) k) = polyMul E pk.1 (bivarPolyPow E pk.1 k)
      rw [ih]

theorem comp_ratFuncPolyToBivarMonic {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (List (effectiveRatFunc E).Code) (List (List E.Code))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) (ratFuncPolyToBivarMonic E) :=
  @comp_ratFuncPolyToBivarMonic_aux E.Code (effectiveRatFunc E).Code E.prim
    (effectiveRatFunc E).prim (effectiveRatFunc E).zero (polyOne E)
    (polyMonicAssociate (effectiveRatFunc E)) (polyDeg (effectiveRatFunc E))
    (effectiveRatFunc_parts E) (polyIsZero E) (polyProdList E) (bivarPolyPow E) (polyMul E)
    (comp_polyMonicAssociate (effectiveRatFunc E)) (comp_polyDeg (effectiveRatFunc E))
    (comp_effectiveRatFunc_parts E) (comp_polyIsZero E) (comp_polyProdList E)
    (comp_bivarPolyPow E) (comp_polyMul E)

/-- Bivariate candidate-factor check over any effective field `E`: given monic bivariate `ψ` of
`χ`-degree `n ≥ 2` and `T`-degree `≤ B`, and monic irreducible factor lists `facLists[k]` of
`ψ(k, χ)` for `k = 0, …, B`, returns `true` iff NO candidate factor of degree `1 ≤ d ≤ n / 2`
formed by Lagrange interpolation over subproducts divides `ψ` in `F(T)[χ]`. -/
noncomputable def bivarNoFactorCheck {F : Type*} [Field F] (E : EffectiveField F)
    (ψ : List (List E.Code)) (n : ℕ) (facLists : List (List (List E.Code))) : Bool :=
  let ψ_rf := embedBivarToRatFunc E ψ
  !(((List.range (n / 2)).map (· + 1)).any fun d =>
    let degDLists := facLists.map fun fs =>
      ((listSublists fs).map (polyProdList E)).filter fun q => polyDeg E q == d
    (listCartesianProd degDLists).any fun qs =>
      polyDvdBool (effectiveRatFunc E) (embedBivarToRatFunc E (bivarInterpCoeff E qs d)) ψ_rf)

theorem bivarNoFactorCheck_iff {F : Type*} [Field F] [CharZero F] (E : EffectiveField F)
    {ψ : List (List E.Code)} {n B : ℕ}
    (hψM : (bivarPolyVal E ψ).Monic) (hψdeg : (bivarPolyVal E ψ).natDegree = n) (hn2 : 2 ≤ n)
    (hB : ∀ j, ((bivarPolyVal E ψ).coeff j).natDegree ≤ B)
    {facLists : List (List (List E.Code))} (hlen : facLists.length = B + 1)
    (hfac_irred : ∀ k ≤ B, ∀ q ∈ facLists.getD k [],
      (polyVal E q).Monic ∧ Irreducible (polyVal E q))
    (hfac_prod : ∀ k ≤ B, ((facLists.getD k []).map (polyVal E)).prod =
      (bivarPolyVal E ψ).map (Polynomial.evalRingHom (k : F))) :
    bivarNoFactorCheck E ψ n facLists = true ↔
      Irreducible ((bivarPolyVal E ψ).map (algebraMap F[X] (RatFunc F))) := by
  let L : ℕ → List F[X] := fun k => (facLists.getD k []).map (polyVal E)
  have hL_irred : ∀ k ≤ B, ∀ p ∈ L k, p.Monic ∧ Irreducible p := by
    intro k hk p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hfac_irred k hk q hq
  rw [bivar_monic_irred_iff hψM hψdeg hn2 hB L hL_irred hfac_prod]
  rw [bivarNoFactorCheck, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨d, hd_mem, hinner⟩
    rw [List.mem_map] at hd_mem
    rcases hd_mem with ⟨d0, hd0, rfl⟩
    have hd0_lt := List.mem_range.mp hd0
    rw [List.any_eq_true] at hinner
    rcases hinner with ⟨qs, hqs_mem, hdvd_b⟩
    rw [polyDvdBool_iff, polyVal_embedBivarToRatFunc, polyVal_embedBivarToRatFunc] at hdvd_b
    refine ⟨d0 + 1, by omega, by omega, bivarPolyVal E (bivarInterpCoeff E qs (d0 + 1)),
      (bivarInterpCoeff_monic E qs (d0 + 1)).1, (bivarInterpCoeff_monic E qs (d0 + 1)).2, ?_, ?_,
      hdvd_b⟩
    · intro j
      rw [bivarPolyVal_coeff]
      by_cases hj : j < d0 + 1
      · rw [bivarInterpCoeff, list_getD_of_lt _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hqs_len : qs.length = B + 1 := by
          obtain ⟨hl, _⟩ := mem_listCartesianProd.mp hqs_mem
          simpa [hlen] using hl
        have h1 := natDegree_lagrangeInterp_le E (qs.map fun q => q.getD j E.zero)
        simp only [List.length_map, hqs_len, Nat.add_sub_cancel] at h1
        exact h1
      · by_cases hjeq : j = d0 + 1
        · subst hjeq
          have h1 : (bivarPolyVal E (bivarInterpCoeff E qs (d0 + 1))).coeff (d0 + 1) = 1 := by
            have hm := (bivarInterpCoeff_monic E qs (d0 + 1)).1.leadingCoeff
            rw [Polynomial.leadingCoeff, (bivarInterpCoeff_monic E qs (d0 + 1)).2] at hm
            exact hm
          rw [← bivarPolyVal_coeff, h1, Polynomial.natDegree_one]
          exact Nat.zero_le B
        · rw [list_getD_of_le _ _ (by simp [bivarInterpCoeff]; omega), polyVal_nil,
            Polynomial.natDegree_zero]
          exact Nat.zero_le B
    · intro k hk
      obtain ⟨hqs_len, hqs_i⟩ := mem_listCartesianProd.mp hqs_mem
      have hkli : k < (facLists.map fun fs =>
          ((listSublists fs).map (polyProdList E)).filter fun q =>
            polyDeg E q == d0 + 1).length := by simp [hlen]; omega
      have hqk_mem := hqs_i k hkli
      simp only [List.getElem_map, List.mem_filter, List.mem_map, mem_listSublists] at hqk_mem
      rcases hqk_mem with ⟨⟨s, hs_sub, hs_eq⟩, hqk_deg⟩
      have hfk_eq : facLists[k]'(by omega) = facLists.getD k [] :=
        (list_getD_of_lt _ _ (by omega)).symm
      rw [hfk_eq] at hs_sub
      refine ⟨s.map (polyVal E), hs_sub.map (polyVal E), ?_⟩
      -- Show `(bivarPolyVal E (bivarInterpCoeff E qs (d0 + 1))).map (eval k) = polyVal E qs[k]`
      have hqs_len_eq : qs.length = B + 1 := by simpa [hlen] using hqs_len
      have hqk_eq : polyVal E (qs[k]'(hqs_len ▸ hkli)) = (s.map (polyVal E)).prod := by
        rw [← hs_eq, polyVal_prodList]
      rw [← hqk_eq]
      ext j
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, bivarPolyVal_coeff]
      by_cases hj : j < d0 + 1
      · rw [bivarInterpCoeff, list_getD_of_lt _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        rw [lagrangeInterp_eval E _ (by simp [hqs_len_eq]; omega),
          list_getD_of_lt _ _ (by simp [hqs_len_eq]; omega), List.getElem_map, polyVal_coeff]
      · by_cases hjeq : j = d0 + 1
        · subst hjeq
          have h1 : (bivarPolyVal E (bivarInterpCoeff E qs (d0 + 1))).coeff (d0 + 1) = 1 := by
            have hm := (bivarInterpCoeff_monic E qs (d0 + 1)).1.leadingCoeff
            rw [Polynomial.leadingCoeff, (bivarInterpCoeff_monic E qs (d0 + 1)).2] at hm
            exact hm
          rw [← bivarPolyVal_coeff, h1, Polynomial.eval_one]
          have hs_mon : (polyVal E (qs[k]'(hqs_len ▸ hkli))).Monic := by
            rw [hqk_eq]
            exact list_prod_monic fun r hr => by
              rw [List.mem_map] at hr
              rcases hr with ⟨q, hq, rfl⟩
              exact (hfac_irred k hk q (hs_sub.subset hq)).1
          have hs_deg : (polyVal E (qs[k]'(hqs_len ▸ hkli))).natDegree = d0 + 1 := by
            rw [← polyDeg_eq_natDegree]; exact beq_iff_eq.mp hqk_deg
          have hlc := hs_mon.leadingCoeff
          rw [Polynomial.leadingCoeff, hs_deg] at hlc
          exact hlc.symm
        · have hgt : d0 + 1 < j := by omega
          rw [list_getD_of_le _ _ (by simp [bivarInterpCoeff]; omega), polyVal_nil,
            Polynomial.eval_zero]
          have hs_deg : (polyVal E (qs[k]'(hqs_len ▸ hkli))).natDegree = d0 + 1 := by
            rw [← polyDeg_eq_natDegree]; exact beq_iff_eq.mp hqk_deg
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hs_deg.symm ▸ hgt)).symm
  · rintro ⟨d, hd1, hd_half, A, hAM, hAdeg, hAB, hAspec, hAdvd⟩
    have hd_mem : d ∈ (List.range (n / 2)).map (· + 1) := by
      rw [List.mem_map]; exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
    -- Lift each sublist `s_k` of `L k = (facLists.getD k []).map (polyVal E)` to code sublists
    have hsub_lift : ∀ (k : ℕ), k ≤ B →
        ∃ sc : List (List E.Code), sc.Sublist (facLists.getD k []) ∧
          A.map (Polynomial.evalRingHom (k : F)) = polyVal E (polyProdList E sc) := by
      intro k hk
      obtain ⟨s, hs_sub, hs_eq⟩ := hAspec k hk
      dsimp only [L] at hs_sub
      obtain ⟨sc, hsc_sub, hsc_map⟩ := list_sublist_map_lift (polyVal E) hs_sub
      exact ⟨sc, hsc_sub, by rw [polyVal_prodList, hsc_map, hs_eq]⟩
    let qs : List (List E.Code) := (List.range (B + 1)).map fun k =>
      if hk : k ≤ B then polyProdList E (hsub_lift k hk).choose else []
    have hqs_len : qs.length = B + 1 := by simp [qs]
    have hqs_mem : qs ∈ listCartesianProd (facLists.map fun fs =>
        ((listSublists fs).map (polyProdList E)).filter fun q => polyDeg E q == d) := by
      rw [mem_listCartesianProd]
      refine ⟨by simp [qs, hlen], fun k hk => ?_⟩
      simp only [List.length_map, hlen] at hk
      have hkB : k ≤ B := by omega
      simp only [qs, List.getElem_map, List.getElem_range, hkB, ↓reduceDIte, List.mem_filter,
        List.mem_map, mem_listSublists, beq_iff_eq, polyDeg_eq_natDegree]
      have hfk_eq : facLists[k]'(by omega) = facLists.getD k [] :=
        (list_getD_of_lt _ _ (by omega)).symm
      rw [hfk_eq]
      refine ⟨⟨(hsub_lift k hkB).choose, (hsub_lift k hkB).choose_spec.1, rfl⟩, ?_⟩
      rw [← (hsub_lift k hkB).choose_spec.2]
      have hmap_deg : (A.map (Polynomial.evalRingHom (k : F))).natDegree = A.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hAM.leadingCoeff, map_one]
        exact one_ne_zero
      rw [hmap_deg, hAdeg]
    have hinterp_eq : bivarPolyVal E (bivarInterpCoeff E qs d) = A := by
      ext1; ext1 j
      by_cases hj : j < d
      · rw [bivarPolyVal_coeff]
        dsimp only [bivarInterpCoeff]
        rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        refine lagrangeInterp_unique E (d := B) (vals := qs.map fun q => q.getD j E.zero)
          (by simp only [List.length_map, hqs_len]) (hAB j) ?_
        intro k hk
        have hqsk : qs[k]'(by simp [qs]; omega) = polyProdList E (hsub_lift k hk).choose := by
          simp only [qs, List.getElem_map, List.getElem_range, hk, ↓reduceDIte]
        rw [list_getD_of_lt _ _ (by simp [qs]; omega), List.getElem_map, hqsk]
        rw [← polyVal_coeff, ← (hsub_lift k hk).choose_spec.2, Polynomial.coeff_map,
          Polynomial.coe_evalRingHom]
      · by_cases hjeq : j = d
        · rw [hjeq]
          have h1 : (bivarPolyVal E (bivarInterpCoeff E qs d)).coeff d = 1 := by
            have hm := (bivarInterpCoeff_monic E qs d).1.leadingCoeff
            rw [Polynomial.leadingCoeff, (bivarInterpCoeff_monic E qs d).2] at hm
            exact hm
          have hA_d : A.coeff d = 1 := by
            have hm := hAM.leadingCoeff
            rw [Polynomial.leadingCoeff, hAdeg] at hm
            exact hm
          rw [h1, hA_d]
        · have hgt : A.natDegree < j := by omega
          rw [bivarPolyVal_coeff, list_getD_of_le _ _ (by simp [bivarInterpCoeff]; omega),
            polyVal_nil, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine ⟨d, hd_mem, List.any_eq_true.mpr ⟨qs, hqs_mem, ?_⟩⟩
    rw [polyDvdBool_iff, polyVal_embedBivarToRatFunc, polyVal_embedBivarToRatFunc, hinterp_eq]
    exact hAdvd

private theorem comp_bivarNoFactorCheck_aux {C R : Type} [Primcodable C] [Primcodable R]
    (embedL : List (List C) → List R) (prodL : List (List C) → List C) (degL : List C → ℕ)
    (interpL : List (List C) → ℕ → List (List C)) (dvdR : List R → List R → Bool)
    (hembed : Computable embedL) (hprod : Computable prodL) (hdeg : Computable degL)
    (hinterp : Computable₂ interpL) (hdvd : Computable₂ dvdR) :
    Computable (fun x : (List (List C) × ℕ) × List (List (List C)) =>
      !(((List.range (x.1.2 / 2)).map (· + 1)).any fun d =>
        let degDLists := x.2.map fun fs =>
          ((listSublists fs).map prodL).filter fun q => degL q == d
        (listCartesianProd degDLists).any fun qs =>
          dvdR (embedL (interpL qs d)) (embedL x.1.1))) := by
  have hds : Computable fun x : (List (List C) × ℕ) × List (List (List C)) =>
      (List.range (x.1.2 / 2)).map (· + 1) :=
    computable_list_map
      (Primrec.list_range.to_comp.comp
        (Primrec.nat_div.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 2)))
      (Primrec.succ.to_comp.comp Computable.snd).to₂
  have hdegD : Computable₂ fun (x : (List (List C) × ℕ) × List (List (List C))) (d : ℕ) =>
      x.2.map fun fs => ((listSublists fs).map prodL).filter fun q => degL q == d := by
    have hprods : Computable fun p : (((List (List C) × ℕ) × List (List (List C))) × ℕ) ×
        List (List C) => (listSublists p.2).map prodL :=
      computable_list_map (comp_listSublists.comp Computable.snd)
        (hprod.comp Computable.snd).to₂
    have hfilt : Computable₂ fun (xd : ((List (List C) × ℕ) × List (List (List C))) × ℕ)
        (fs : List (List C)) => ((listSublists fs).map prodL).filter fun q => degL q == xd.2 :=
      computable_list_filter hprods
        (Primrec.beq.to_comp.comp (hdeg.comp Computable.snd)
          (Computable.snd.comp (Computable.fst.comp Computable.fst))).to₂
    exact computable_list_map (Computable.snd.comp Computable.fst) hfilt
  have hinner : Computable₂ fun (x : (List (List C) × ℕ) × List (List (List C))) (d : ℕ) =>
      (listCartesianProd (x.2.map fun fs =>
        ((listSublists fs).map prodL).filter fun q => degL q == d)).any fun qs =>
          dvdR (embedL (interpL qs d)) (embedL x.1.1) :=
    computable_list_any (comp_listCartesianProd.comp hdegD)
      (Computable₂.comp hdvd
        (hembed.comp (Computable₂.comp hinterp Computable.snd
          (Computable.snd.comp Computable.fst)))
        (hembed.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))))).to₂
  exact Primrec.not.to_comp.comp (computable_list_any hds hinner)

theorem comp_bivarNoFactorCheck {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable ((List (List E.Code) × ℕ) × List (List (List E.Code))) Bool
      (@Primcodable.prod _ _
        (@Primcodable.prod _ _ (@Primcodable.list _ (@Primcodable.list _ E.prim)) _)
        (@Primcodable.list _ (@Primcodable.list _ (@Primcodable.list _ E.prim)))) _
      (fun x => bivarNoFactorCheck E x.1.1 x.1.2 x.2) :=
  @comp_bivarNoFactorCheck_aux E.Code (effectiveRatFunc E).Code E.prim (effectiveRatFunc E).prim
    (embedBivarToRatFunc E) (polyProdList E) (polyDeg E) (bivarInterpCoeff E)
    (polyDvdBool (effectiveRatFunc E))
    (comp_embedBivarToRatFunc E) (comp_polyProdList E) (comp_polyDeg E)
    (comp_bivarInterpCoeff E) (comp_polyDvdBool (effectiveRatFunc E))

end BivariateKronecker

section CentralFactoring

/-! ### Computable Factorization in `K(T)[χ]` and `QuantumPlaneCenter K m` -/

/-- Computable bivariate Kronecker irreducibility test in `K(T)[χ]` for any number field `K`. -/
noncomputable def isIrredRatFuncPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List (effectiveRatFunc E).Code) : Bool :=
  let n := polyDeg (effectiveRatFunc E) p
  if n ≤ 0 then false
  else if n == 1 then true
  else
    let ψ := ratFuncPolyToBivarMonic E p
    let B := bivarMaxDegT E ψ
    let facLists := (List.range (B + 1)).map fun k =>
      factorNumberFieldPoly E (bivarEvalNat E ψ k)
    bivarNoFactorCheck E ψ n facLists

theorem isIrredRatFuncPoly_iff {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List (effectiveRatFunc E).Code) :
    isIrredRatFuncPoly E p = true ↔ Irreducible (polyVal (effectiveRatFunc E) p) := by
  unfold isIrredRatFuncPoly
  rw [polyDeg_eq_natDegree]
  set f := polyVal (effectiveRatFunc E) p
  by_cases h0 : f.natDegree ≤ 0
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hirr; have := hirr.natDegree_pos; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : f.natDegree = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, true_iff]
      exact Polynomial.irreducible_of_degree_eq_one (by
        rw [Polynomial.degree_eq_natDegree (by intro hz; rw [hz] at h1; simp at h1), h1]; rfl)
    · have h1f : (f.natDegree == 1) = false := beq_false_of_ne h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ f.natDegree := by omega
      have hf0 : f ≠ 0 := by intro hz; rw [hz] at hn2; simp at hn2
      obtain ⟨hψM, hψdeg, hψiff⟩ := ratFuncPolyToBivarMonic_spec E hf0
      set ψ := ratFuncPolyToBivarMonic E p
      set B := bivarMaxDegT E ψ
      rw [← hψiff]
      refine bivarNoFactorCheck_iff E hψM hψdeg hn2 (bivarMaxDegT_spec E ψ) (by simp [B]) ?_ ?_
      · intro k hk q hq
        rw [list_getD_of_lt _ _ (by simp; omega)] at hq
        simp only [List.getElem_map, List.getElem_range] at hq
        have hev_mon : (polyVal E (bivarEvalNat E ψ k)).Monic := by
          rw [polyVal_bivarEvalNat]; exact hψM.map _
        exact (factorNumberFieldPoly_spec E hev_mon.ne_zero).1 q hq
      · intro k hk
        rw [list_getD_of_lt _ _ (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        have hev_mon : (polyVal E (bivarEvalNat E ψ k)).Monic := by
          rw [polyVal_bivarEvalNat]; exact hψM.map _
        have hspec := (factorNumberFieldPoly_spec E hev_mon.ne_zero).2
        rw [hev_mon.leadingCoeff, map_one, one_mul, polyVal_bivarEvalNat] at hspec
        exact hspec

theorem comp_isIrredRatFuncPoly {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable (List (effectiveRatFunc E).Code) Bool
      (@Primcodable.list _ (effectiveRatFunc E).prim) _ (isIrredRatFuncPoly E) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  have hn : Computable (polyDeg (effectiveRatFunc E)) := comp_polyDeg (effectiveRatFunc E)
  have hψ : Computable (ratFuncPolyToBivarMonic E) := comp_ratFuncPolyToBivarMonic E
  have hB : Computable fun p => bivarMaxDegT E (ratFuncPolyToBivarMonic E p) :=
    (comp_bivarMaxDegT E).comp hψ
  have hfacs : Computable fun p =>
      (List.range (bivarMaxDegT E (ratFuncPolyToBivarMonic E p) + 1)).map fun k =>
        factorNumberFieldPoly E (bivarEvalNat E (ratFuncPolyToBivarMonic E p) k) :=
    computable_list_map (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hB))
      ((comp_factorNumberFieldPoly E).comp
        ((comp_bivarEvalNat E).comp (hψ.comp Computable.fst) Computable.snd)).to₂
  have hcheck : Computable fun p =>
      bivarNoFactorCheck E (ratFuncPolyToBivarMonic E p) (polyDeg (effectiveRatFunc E) p)
        ((List.range (bivarMaxDegT E (ratFuncPolyToBivarMonic E p) + 1)).map fun k =>
          factorNumberFieldPoly E (bivarEvalNat E (ratFuncPolyToBivarMonic E p) k)) :=
    (comp_bivarNoFactorCheck E).comp (Computable.pair (Computable.pair hψ hn) hfacs)
  have hres : Computable fun p =>
      cond (decide (polyDeg (effectiveRatFunc E) p ≤ 0)) false
        (cond (polyDeg (effectiveRatFunc E) p == 1) true
          (bivarNoFactorCheck E (ratFuncPolyToBivarMonic E p) (polyDeg (effectiveRatFunc E) p)
            ((List.range (bivarMaxDegT E (ratFuncPolyToBivarMonic E p) + 1)).map fun k =>
              factorNumberFieldPoly E (bivarEvalNat E (ratFuncPolyToBivarMonic E p) k)))) :=
    Computable.cond (Primrec.nat_le.decide.to_comp.comp hn (Computable.const 0))
      (Computable.const false)
      (Computable.cond (Primrec.beq.to_comp.comp hn (Computable.const 1))
        (Computable.const true) hcheck)
  exact hres.of_eq fun p => by simp [isIrredRatFuncPoly, Bool.cond_eq_ite]

private noncomputable def factorRatFuncPolyCheck {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List (effectiveRatFunc E).Code)
    (fs : List (List (effectiveRatFunc E).Code)) : Bool :=
  cond (polyIsZero (effectiveRatFunc E) p) (fs.isEmpty)
    (fs.all (fun q => polyIsMonic (effectiveRatFunc E) q && isIrredRatFuncPoly E q) &&
      polyEqb (effectiveRatFunc E) (polyMonicAssociate (effectiveRatFunc E) p)
        (polyProdList (effectiveRatFunc E) fs))

private theorem factorRatFuncPolyCheck_dom {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List (effectiveRatFunc E).Code) :
    ∃ fs, factorRatFuncPolyCheck E p fs = true := by
  by_cases hp0 : polyIsZero (effectiveRatFunc E) p = true
  · exact ⟨[], by simp [factorRatFuncPolyCheck, hp0]⟩
  · have hne : polyVal (effectiveRatFunc E) p ≠ 0 := fun hz =>
      hp0 ((polyIsZero_iff (effectiveRatFunc E) p).mpr hz)
    obtain ⟨fs, hfs_all, hfs_prod⟩ := exists_monic_irred_factorization_comm hne
    let fsC : List (List (effectiveRatFunc E).Code) :=
      fs.map fun q => (polySurj (effectiveRatFunc E) q).choose
    have hmap : fsC.map (polyVal (effectiveRatFunc E)) = fs := by
      simp only [fsC, List.map_map]
      have hcomp : polyVal (effectiveRatFunc E) ∘
          (fun q => (polySurj (effectiveRatFunc E) q).choose) = id := by
        funext q; exact (polySurj (effectiveRatFunc E) q).choose_spec
      rw [hcomp, List.map_id]
    refine ⟨fsC, ?_⟩
    have hpf : polyIsZero (effectiveRatFunc E) p = false := Bool.eq_false_iff.mpr hp0
    simp only [factorRatFuncPolyCheck, hpf, Bool.cond_false, Bool.and_eq_true, List.all_eq_true,
      polyIsMonic_iff, isIrredRatFuncPoly_iff, polyEqb_iff, polyVal_prodList, hmap]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [List.mem_map] at hq
      rcases hq with ⟨q0, hq0, rfl⟩
      rw [(polySurj (effectiveRatFunc E) q0).choose_spec]
      exact hfs_all q0 hq0
    · rw [(polyVal_monicAssociate (effectiveRatFunc E) hne).1]
      have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr hne
      calc Polynomial.C (polyVal (effectiveRatFunc E) p).leadingCoeff⁻¹ *
              polyVal (effectiveRatFunc E) p
          = Polynomial.C (polyVal (effectiveRatFunc E) p).leadingCoeff⁻¹ *
              (Polynomial.C (polyVal (effectiveRatFunc E) p).leadingCoeff * fs.prod) := by
            conv_lhs => arg 2; rw [← hfs_prod]
        _ = Polynomial.C ((polyVal (effectiveRatFunc E) p).leadingCoeff⁻¹ *
              (polyVal (effectiveRatFunc E) p).leadingCoeff) * fs.prod := by
            rw [← mul_assoc, ← map_mul]
        _ = fs.prod := by rw [inv_mul_cancel₀ hlc_ne, map_one, one_mul]

/-- Computable complete factorization into monic irreducibles in `K(T)[χ]` for any number field `K`.
-/
noncomputable def factorRatFuncPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) (p : List (effectiveRatFunc E).Code) :
    List (List (effectiveRatFunc E).Code) :=
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  searchWitness (factorRatFuncPolyCheck E) (factorRatFuncPolyCheck_dom E) p

theorem factorRatFuncPoly_spec {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {p : List (effectiveRatFunc E).Code} (hp : polyVal (effectiveRatFunc E) p ≠ 0) :
    (∀ q ∈ factorRatFuncPoly E p,
      (polyVal (effectiveRatFunc E) q).Monic ∧ Irreducible (polyVal (effectiveRatFunc E) q)) ∧
    Polynomial.C (polyVal (effectiveRatFunc E) p).leadingCoeff *
        ((factorRatFuncPoly E p).map (polyVal (effectiveRatFunc E))).prod =
      polyVal (effectiveRatFunc E) p := by
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  have hsp : factorRatFuncPolyCheck E p (factorRatFuncPoly E p) = true :=
    searchWitness_spec (factorRatFuncPolyCheck E) (factorRatFuncPolyCheck_dom E) p
  have hpf : polyIsZero (effectiveRatFunc E) p = false :=
    Bool.eq_false_iff.mpr fun hz => hp ((polyIsZero_iff (effectiveRatFunc E) p).mp hz)
  rw [factorRatFuncPolyCheck, hpf, Bool.cond_false] at hsp
  simp only [Bool.and_eq_true, List.all_eq_true, polyIsMonic_iff, isIrredRatFuncPoly_iff,
    polyEqb_iff, polyVal_prodList] at hsp
  refine ⟨hsp.1, ?_⟩
  rw [← hsp.2, (polyVal_monicAssociate (effectiveRatFunc E) hp).1, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), map_one, one_mul]

theorem comp_factorRatFuncPoly {K : Type*} [Field K] [NumberField K] (E : EffectiveField K) :
    @Computable (List (effectiveRatFunc E).Code) (List (List (effectiveRatFunc E).Code))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (@Primcodable.list _ (effectiveRatFunc E).prim))
      (factorRatFuncPoly E) := by
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  refine computable_searchWitness ?_
  have hisEmpty : Computable (fun l : List (List (effectiveRatFunc E).Code) => l.isEmpty) :=
    (Primrec.eq.decide.to_comp.comp Primrec.list_length.to_comp (Computable.const 0)).of_eq
      fun l => by cases l <;> rfl
  exact Computable.cond ((comp_polyIsZero (effectiveRatFunc E)).comp Computable.fst)
    (hisEmpty.comp Computable.snd)
    (Primrec.and.to_comp.comp
      (computable_list_all Computable.snd
        (Primrec.and.to_comp.comp
          ((comp_polyIsMonic (effectiveRatFunc E)).comp Computable.snd)
          ((comp_isIrredRatFuncPoly E).comp Computable.snd)).to₂)
      ((comp_polyEqb (effectiveRatFunc E)).comp
        ((comp_polyMonicAssociate (effectiveRatFunc E)).comp Computable.fst)
        ((comp_polyProdList (effectiveRatFunc E)).comp Computable.snd)))

/-- Computable irreducibility test in `QuantumPlaneCenter K m = (CentralBase K m)[X]`. -/
noncomputable def isIrredCentralPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) (p : List (effectiveCentralBase E hm).Code) :
    Bool :=
  isIrredRatFuncPoly E (p.map (centralToRatFuncCode E hm))

private theorem polyVal_map_centralToRatFunc {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (p : List (effectiveCentralBase E hm).Code) :
    polyVal (effectiveRatFunc E) (p.map (centralToRatFuncCode E hm)) =
      (polyVal (effectiveCentralBase E hm) p).map
        (centralBaseEquivRatFunc K hm).symm.toRingHom := by
  induction p with
  | nil => simp [polyVal_nil]
  | cons c cs ih =>
    rw [List.map_cons, polyVal_cons, polyVal_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, centralToRatFuncCode_val, ih]
    rfl

private theorem polyVal_map_ratFuncToCentral {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (p : List (effectiveRatFunc E).Code) :
    polyVal (effectiveCentralBase E hm) (p.map (ratFuncToCentralCode E hm)) =
      (polyVal (effectiveRatFunc E) p).map (centralBaseEquivRatFunc K hm).toRingHom := by
  induction p with
  | nil => simp [polyVal_nil]
  | cons c cs ih =>
    rw [List.map_cons, polyVal_cons, polyVal_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, ratFuncToCentralCode_val, ih]
    rfl

private theorem irreducible_map_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) (p : R[X]) :
    Irreducible (p.map e.toRingHom) ↔ Irreducible p := by
  have hcomp_l : ∀ q : R[X], (q.map e.toRingHom).map e.symm.toRingHom = q := fun q => by
    rw [Polynomial.map_map]
    have h1 : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
      RingHom.ext fun x => e.symm_apply_apply x
    rw [h1, Polynomial.map_id]
  have hcomp_r : ∀ q : S[X], (q.map e.symm.toRingHom).map e.toRingHom = q := fun q => by
    rw [Polynomial.map_map]
    have h1 : e.toRingHom.comp e.symm.toRingHom = RingHom.id S :=
      RingHom.ext fun x => e.apply_symm_apply x
    rw [h1, Polynomial.map_id]
  have hu : ∀ q : R[X], IsUnit (q.map e.toRingHom) ↔ IsUnit q := fun q => by
    constructor
    · rintro ⟨⟨u, v, huv, _⟩, hq⟩
      change u = q.map e.toRingHom at hq
      have h1 := congrArg (Polynomial.map e.symm.toRingHom) huv
      rw [Polynomial.map_mul, Polynomial.map_one, hq, hcomp_l] at h1
      exact isUnit_iff_exists_inv.mpr ⟨v.map e.symm.toRingHom, h1⟩
    · rintro ⟨⟨u, v, huv, _⟩, hq⟩
      change u = q at hq
      have h1 := congrArg (Polynomial.map e.toRingHom) huv
      rw [Polynomial.map_mul, Polynomial.map_one, hq] at h1
      exact isUnit_iff_exists_inv.mpr ⟨v.map e.toRingHom, h1⟩
  constructor
  · intro hirr
    refine ⟨fun h => hirr.not_isUnit ((hu p).mpr h), fun a b hab => ?_⟩
    have hm : p.map e.toRingHom = a.map e.toRingHom * b.map e.toRingHom := by
      rw [hab, Polynomial.map_mul]
    rcases hirr.isUnit_or_isUnit hm with ha | hb
    · left; exact (hu a).mp ha
    · right; exact (hu b).mp hb
  · intro hirr
    refine ⟨fun h => hirr.not_isUnit ((hu p).mp h), fun a b hab => ?_⟩
    have hm : p = a.map e.symm.toRingHom * b.map e.symm.toRingHom := by
      have := congrArg (Polynomial.map e.symm.toRingHom) hab
      rwa [hcomp_l, Polynomial.map_mul] at this
    rcases hirr.isUnit_or_isUnit hm with ha | hb
    · left; rw [← hcomp_r a]; exact (hu _).mpr ha
    · right; rw [← hcomp_r b]; exact (hu _).mpr hb

theorem isIrredCentralPoly_iff {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) (p : List (effectiveCentralBase E hm).Code) :
    isIrredCentralPoly E hm p = true ↔ Irreducible (polyVal (effectiveCentralBase E hm) p) := by
  rw [isIrredCentralPoly, isIrredRatFuncPoly_iff, polyVal_map_centralToRatFunc]
  exact irreducible_map_ringEquiv (centralBaseEquivRatFunc K hm).symm.toRingEquiv _

theorem comp_isIrredCentralPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) :
    @Computable (List (effectiveCentralBase E hm).Code) Bool
      (@Primcodable.list _ (effectiveCentralBase E hm).prim) _ (isIrredCentralPoly E hm) := by
  let _ : Primcodable (effectiveCentralBase E hm).Code := (effectiveCentralBase E hm).prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  exact (comp_isIrredRatFuncPoly E).comp
    (computable_list_map Computable.id ((comp_centralToRatFuncCode E hm).comp Computable.snd).to₂)

/-- Computable complete factorization into monic irreducibles in `QuantumPlaneCenter K m`. -/
noncomputable def factorCentralPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) (p : List (effectiveCentralBase E hm).Code) :
    List (List (effectiveCentralBase E hm).Code) :=
  (factorRatFuncPoly E (p.map (centralToRatFuncCode E hm))).map fun q =>
    q.map (ratFuncToCentralCode E hm)

theorem factorCentralPoly_spec {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) {p : List (effectiveCentralBase E hm).Code}
    (hp : polyVal (effectiveCentralBase E hm) p ≠ 0) :
    (∀ q ∈ factorCentralPoly E hm p,
      (polyVal (effectiveCentralBase E hm) q).Monic ∧
        Irreducible (polyVal (effectiveCentralBase E hm) q)) ∧
    Polynomial.C (polyVal (effectiveCentralBase E hm) p).leadingCoeff *
        ((factorCentralPoly E hm p).map (polyVal (effectiveCentralBase E hm))).prod =
      polyVal (effectiveCentralBase E hm) p := by
  let e := centralBaseEquivRatFunc K hm
  have hne : polyVal (effectiveRatFunc E) (p.map (centralToRatFuncCode E hm)) ≠ 0 := by
    rw [polyVal_map_centralToRatFunc, ne_eq, Polynomial.map_eq_zero_iff e.symm.injective]
    exact hp
  obtain ⟨hfac, hprod⟩ := factorRatFuncPoly_spec E hne
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [factorCentralPoly, List.mem_map] at hq
    rcases hq with ⟨q0, hq0, rfl⟩
    rw [polyVal_map_ratFuncToCentral]
    obtain ⟨hM, hirr⟩ := hfac q0 hq0
    exact ⟨hM.map _, (irreducible_map_ringEquiv e.toRingEquiv _).mpr hirr⟩
  · have hmap := congrArg (Polynomial.map e.toRingHom) hprod
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map,
      polyVal_map_centralToRatFunc, Polynomial.map_map] at hmap
    have hcomp_id : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => e.apply_symm_apply x
    rw [hcomp_id, Polynomial.map_id] at hmap
    have hlc : e.toRingHom ((polyVal (effectiveCentralBase E hm) p).map
        e.symm.toRingHom).leadingCoeff = (polyVal (effectiveCentralBase E hm) p).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_injective e.symm.injective]
      exact e.apply_symm_apply _
    rw [hlc] at hmap
    have hlist_eq : (factorCentralPoly E hm p).map (polyVal (effectiveCentralBase E hm)) =
        (factorRatFuncPoly E (p.map (centralToRatFuncCode E hm))).map
          (Polynomial.map e.toRingHom ∘ polyVal (effectiveRatFunc E)) := by
      simp only [factorCentralPoly, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      exact polyVal_map_ratFuncToCentral E hm q
    rw [hlist_eq]
    exact hmap

theorem comp_factorCentralPoly {K : Type*} [Field K] [NumberField K]
    (E : EffectiveField K) {m : ℕ} (hm : 0 < m) :
    @Computable (List (effectiveCentralBase E hm).Code)
      (List (List (effectiveCentralBase E hm).Code))
      (@Primcodable.list _ (effectiveCentralBase E hm).prim)
      (@Primcodable.list _ (@Primcodable.list _ (effectiveCentralBase E hm).prim))
      (factorCentralPoly E hm) := by
  let _ : Primcodable (effectiveCentralBase E hm).Code := (effectiveCentralBase E hm).prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  have h1 := (comp_factorRatFuncPoly E).comp
    (computable_list_map Computable.id ((comp_centralToRatFuncCode E hm).comp Computable.snd).to₂)
  exact computable_list_map h1
    (computable_list_map Computable.snd
      ((comp_ratFuncToCentralCode E hm).comp Computable.snd).to₂)

end CentralFactoring


end Papers.arxiv_2607_02751
