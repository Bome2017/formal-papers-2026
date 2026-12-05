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

public import Papers.arxiv_2607_02751.EffectiveAlgebra

/-!
# Effective Skew Polynomial Rings `L[x; σ]`

This file builds computable arithmetic, right Euclidean division (`skewRdivRrem`), and greatest
common right divisors (`skewGcrd`) in skew polynomial rings `L[x; σ]` over any effective field `L`
equipped with a computable `F`-automorphism `σ : L ≃ₐ[F] L`, together with concrete instances for
the quantum-plane dilation automorphism `dilationAut`, the Kummer specialization automorphism
`sigmaA`, and every finite-field `F`-automorphism (covering `barSigmaA`).

## Main definitions

- `Papers.arxiv_2607_02751.EffectiveSkewAut`: computable presentation of `σ : L ≃ₐ[F] L`.
- `Papers.arxiv_2607_02751.skewVal`, `skewAdd`, `skewMul`, `skewRdivRrem`, `skewGcrd`.
- `Papers.arxiv_2607_02751.effectiveDilationAut`, `effectiveSigmaA`, `effectiveFiniteSkewAut`.

## Main results

- `Papers.arxiv_2607_02751.skewVal_mul`, `comp_skewMul`, `skewRdivRrem_eq`,
  `comp_skewRdivRrem`, `skewGcrd_eq`, `comp_skewGcrd`.
-/

public section

open scoped Polynomial NumberField
open TauCeti

namespace Papers.arxiv_2607_02751

section EffectiveSkewRingSection

/-! ### Effective Skew Polynomial Rings `L[x; σ]` -/

/-- A computable presentation of a field automorphism `σ : L ≃ₐ[F] L` over an `EffectiveField L`. -/
structure EffectiveSkewAut {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) (σ : L ≃ₐ[F] L) where
  /-- Computable action of `σ` on field codes. -/
  act : E.Code → E.Code
  val_act : ∀ c, E.val (act c) = σ (E.val c)
  comp_act : @Computable E.Code E.Code E.prim E.prim act

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {E : EffectiveField L} {σ : L ≃ₐ[F] L}

private theorem coeff_mul_X_skew (p : SkewRing σ) (i : ℕ) :
    (p * OreExtension.X).coeff i = match i with | 0 => 0 | k + 1 => p.coeff k := by
  have hp := (sum_range_monomial_eq p).symm
  conv_lhs => rw [hp, Finset.sum_mul, OreExtension.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) j (p.coeff j) *
        OreExtension.X).coeff i = if j + 1 = i then p.coeff j else 0 := fun j => by
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp only [hterm]
  cases i with
  | zero =>
    exact Finset.sum_eq_zero fun j _ => by simp
  | succ k =>
    by_cases hk : k < degX p + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero fun j hj => by
        have hlt := Finset.mem_range.mp hj
        have hjk : j ≠ k := by omega
        simp [hjk]]
      exact (coeff_eq_zero_of_degX_lt (by omega)).symm

private theorem coeff_C_mul_skew (a : L) (p : SkewRing σ) (i : ℕ) :
    (OreExtension.C a * p).coeff i = a * p.coeff i := by
  have hp := (sum_range_monomial_eq p).symm
  conv_lhs => rw [hp, Finset.mul_sum, OreExtension.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (OreExtension.C a * OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) j
        (p.coeff j)).coeff i = if j = i then a * p.coeff j else 0 := fun j => by
    rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, ← OreExtension.C_mul,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp only [hterm]
  by_cases hi : i < degX p + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero fun j hj => by
      have hlt := Finset.mem_range.mp hj
      have hne : j ≠ i := by omega
      simp [hne], coeff_eq_zero_of_degX_lt (by omega), mul_zero]

/-- Right-Horner decoding `[c_0, c_1, …, c_d] ↦ c_0 + c_1 x + … + c_d x^d ∈ L[x; σ]`. -/
noncomputable def skewVal (E : EffectiveField L) (σ : L ≃ₐ[F] L) (cs : List E.Code) : SkewRing σ :=
  cs.foldr (fun c acc => OreExtension.C (E.val c) + acc * OreExtension.X) 0

/-- Code for the zero skew polynomial `0 ∈ L[x; σ]`. -/
def skewZero (E : EffectiveField L) : List E.Code := []
/-- Code for the unit skew polynomial `1 ∈ L[x; σ]`. -/
def skewOne (E : EffectiveField L) : List E.Code := [E.one]
/-- Code for the constant skew polynomial `C c ∈ L[x; σ]`. -/
def skewC (c : E.Code) : List E.Code := [c]
/-- Code for the skew indeterminate `x ∈ L[x; σ]`. -/
def skewX (E : EffectiveField L) : List E.Code := [E.zero, E.one]

/-- Coefficientwise skew polynomial addition on codes. -/
def skewAdd (E : EffectiveField L) (p q : List E.Code) : List E.Code := polyAdd E p q
/-- Coefficientwise skew polynomial negation on codes. -/
def skewNeg (E : EffectiveField L) (p : List E.Code) : List E.Code := polyNeg E p
/-- Coefficientwise skew polynomial subtraction on codes. -/
def skewSub (E : EffectiveField L) (p q : List E.Code) : List E.Code := polySub E p q

/-- Left multiplication by `x`: `x * (∑ c_i x^i) = ∑ σ(c_i) x^{i+1}`. -/
def skewMulX (E : EffectiveField L) (A : EffectiveSkewAut E σ) (q : List E.Code) : List E.Code :=
  E.zero :: q.map A.act

/-- Skew multiplication `(c_0 + c_1 x + …) * q = ∑_i C c_i * (x^i * q)`. -/
def skewMul (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (p q : List E.Code) : List E.Code :=
  (p.foldl (fun (st : List E.Code × List E.Code) c =>
    (skewMulX E A st.1, skewAdd E st.2 (polyScale E c st.1))) (q, [])).2

/-- Semantic equality decision procedure on skew polynomial codes. -/
def skewEqb (E : EffectiveField L) (p q : List E.Code) : Bool := polyEqb E p q
/-- Semantic zero test on skew polynomial codes. -/
def skewIsZero (E : EffectiveField L) (p : List E.Code) : Bool := polyIsZero E p
/-- Semantic `x`-degree (`degX`) of a skew polynomial code. -/
def skewDeg (E : EffectiveField L) (p : List E.Code) : ℕ := polyDeg E p
/-- Leading coefficient code of a skew polynomial code. -/
def skewLeadCoeff (E : EffectiveField L) (p : List E.Code) : E.Code := polyLeadCoeff E p
/-- Semantic monicity test on skew polynomial codes. -/
def skewIsMonic (E : EffectiveField L) (p : List E.Code) : Bool := polyIsMonic E p
/-- Monic left associate of a skew polynomial code. -/
def skewMonicAssociate (E : EffectiveField L) (p : List E.Code) : List E.Code :=
  polyMonicAssociate E p
/-- Skew product of a list of skew polynomial codes. -/
def skewProdList (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (l : List (List E.Code)) : List E.Code :=
  l.foldr (skewMul E A) (skewOne E)

theorem skewVal_nil : skewVal E σ [] = 0 := by rw [skewVal]; rfl

theorem skewVal_cons (c : E.Code) (cs : List E.Code) :
    skewVal E σ (c :: cs) = OreExtension.C (E.val c) + skewVal E σ cs * OreExtension.X := by
  rw [skewVal]; rfl

theorem skewVal_coeff (p : List E.Code) (i : ℕ) :
    (skewVal E σ p).coeff i = E.val (p.getD i E.zero) := by
  induction p generalizing i with
  | nil => simp [skewVal_nil, E.val_zero]
  | cons c cs ih =>
    rw [skewVal_cons, OreExtension.coeff_add, OreExtension.coeff_C, coeff_mul_X_skew]
    cases i with
    | zero => simp
    | succ i => simp [ih i]

theorem skewVal_zero : skewVal E σ (skewZero E) = 0 := skewVal_nil

theorem skewVal_one : skewVal E σ (skewOne E) = 1 := by
  rw [skewOne, skewVal_cons, skewVal_nil, zero_mul, add_zero, E.val_one, OreExtension.C_one]

theorem skewVal_C (c : E.Code) : skewVal E σ (skewC c) = OreExtension.C (E.val c) := by
  rw [skewC, skewVal_cons, skewVal_nil, zero_mul, add_zero]

theorem skewVal_X : skewVal E σ (skewX E) = OreExtension.X := by
  rw [skewX, skewVal_cons, skewVal_cons, skewVal_nil, zero_mul, add_zero, E.val_zero, E.val_one,
    map_zero, OreExtension.C_one, zero_add, one_mul]

theorem skewVal_add (p q : List E.Code) :
    skewVal E σ (skewAdd E p q) = skewVal E σ p + skewVal E σ q := by
  ext i
  rw [OreExtension.coeff_add, skewVal_coeff, skewVal_coeff, skewVal_coeff, skewAdd]
  rw [← polyVal_coeff, polyVal_add, Polynomial.coeff_add, polyVal_coeff, polyVal_coeff]

theorem skewVal_neg (p : List E.Code) : skewVal E σ (skewNeg E p) = -skewVal E σ p := by
  ext i
  rw [OreExtension.coeff_neg, skewVal_coeff, skewVal_coeff, skewNeg, ← polyVal_coeff, polyVal_neg,
    Polynomial.coeff_neg, polyVal_coeff]

theorem skewVal_scaleLeft (c : E.Code) (q : List E.Code) :
    skewVal E σ (polyScale E c q) = OreExtension.C (E.val c) * skewVal E σ q := by
  ext i
  rw [skewVal_coeff, ← polyVal_coeff, polyVal_scale, Polynomial.coeff_C_mul, polyVal_coeff,
    ← skewVal_coeff (σ := σ), coeff_C_mul_skew]

theorem skewVal_mulX (A : EffectiveSkewAut E σ) (q : List E.Code) :
    skewVal E σ (skewMulX E A q) = OreExtension.X * skewVal E σ q := by
  induction q with
  | nil =>
    rw [skewMulX, List.map_nil, skewVal_cons, skewVal_nil, zero_mul, add_zero, E.val_zero,
      map_zero, mul_zero]
  | cons a t ih =>
    rw [skewMulX, List.map_cons, skewVal_cons, E.val_zero, map_zero, zero_add,
      skewVal_cons, skewVal_cons, mul_add, ← mul_assoc, X_mul_C_eq, ← A.val_act a, add_mul]
    congr 1
    rw [← ih, skewMulX, skewVal_cons, E.val_zero, map_zero, zero_add]

theorem skewVal_mul (A : EffectiveSkewAut E σ) (p q : List E.Code) :
    skewVal E σ (skewMul E A p q) = skewVal E σ p * skewVal E σ q := by
  suffices ∀ (p q acc : List E.Code),
      skewVal E σ (p.foldl (fun (st : List E.Code × List E.Code) c =>
        (skewMulX E A st.1, skewAdd E st.2 (polyScale E c st.1))) (q, acc)).2 =
      skewVal E σ acc + skewVal E σ p * skewVal E σ q by
    simpa [skewMul, skewVal_nil] using this p q []
  intro p
  induction p with
  | nil => intro q acc; simp [skewVal_nil]
  | cons c cs ih =>
    intro q acc
    simp only [List.foldl_cons]
    rw [ih, skewVal_add, skewVal_scaleLeft, skewVal_mulX, skewVal_cons, add_mul, mul_assoc,
      add_assoc]

theorem skewVal_prodList (A : EffectiveSkewAut E σ) (l : List (List E.Code)) :
    skewVal E σ (skewProdList E A l) = (l.map (skewVal E σ)).prod := by
  induction l with
  | nil => exact skewVal_one
  | cons p t ih =>
    rw [skewProdList, List.foldr_cons, skewVal_mul, ← skewProdList, ih, List.map_cons,
      List.prod_cons]

theorem skewEqb_iff (p q : List E.Code) :
    skewEqb E p q = true ↔ skewVal E σ p = skewVal E σ q := by
  rw [skewEqb, polyEqb_iff]
  constructor
  · intro h; ext i
    rw [skewVal_coeff, skewVal_coeff, ← polyVal_coeff, ← polyVal_coeff, h]
  · intro h; ext i
    rw [polyVal_coeff, polyVal_coeff, ← skewVal_coeff (σ := σ), ← skewVal_coeff (σ := σ), h]

theorem skewIsZero_iff (p : List E.Code) :
    skewIsZero E p = true ↔ skewVal E σ p = 0 := by
  rw [skewIsZero, polyIsZero_iff]
  constructor
  · intro h; ext i
    rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h, Polynomial.coeff_zero]
  · intro h; ext i
    rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h, OreExtension.coeff_zero]

theorem skewDeg_eq_degX (p : List E.Code) :
    skewDeg E p = degX (skewVal E σ p) := by
  rw [skewDeg, polyDeg_eq_natDegree]
  apply le_antisymm
  · by_cases h0 : polyVal E p = 0
    · simp [h0]
    · have hne : (polyVal E p).coeff (polyVal E p).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [polyVal_coeff, ← skewVal_coeff (σ := σ)] at hne
      exact le_degX_of_coeff_ne_zero hne
  · rw [degX_le_iff]
    intro n hn
    rw [skewVal_coeff, ← polyVal_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

theorem skewLeadCoeff_val (p : List E.Code) :
    E.val (skewLeadCoeff E p) = (skewVal E σ p).coeff (degX (skewVal E σ p)) := by
  rw [skewLeadCoeff, polyLeadCoeff_val, ← Polynomial.coeff_natDegree, polyVal_coeff,
    ← skewVal_coeff (σ := σ), ← polyDeg_eq_natDegree, ← skewDeg, skewDeg_eq_degX (σ := σ)]

theorem skewIsMonic_iff (p : List E.Code) :
    skewIsMonic E p = true ↔ IsMonic (skewVal E σ p) := by
  rw [skewIsMonic, polyIsMonic_iff]
  constructor
  · intro hM
    rw [isMonic_iff, ← coeff_degX, ← skewDeg_eq_degX (σ := σ), skewDeg, polyDeg_eq_natDegree,
      skewVal_coeff, ← polyVal_coeff, Polynomial.coeff_natDegree]
    exact hM.leadingCoeff
  · intro hM
    rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, polyVal_coeff, ← skewVal_coeff (σ := σ),
      ← polyDeg_eq_natDegree, ← skewDeg, skewDeg_eq_degX (σ := σ), coeff_degX]
    exact hM.lcX_eq_one

theorem skewVal_monicAssociate {p : List E.Code} (hp : skewVal E σ p ≠ 0) :
    skewVal E σ (skewMonicAssociate E p) =
      OreExtension.C ((skewVal E σ p).coeff (degX (skewVal E σ p)))⁻¹ * skewVal E σ p ∧
    IsMonic (skewVal E σ (skewMonicAssociate E p)) := by
  have hval : skewVal E σ (skewMonicAssociate E p) =
      OreExtension.C ((skewVal E σ p).coeff (degX (skewVal E σ p)))⁻¹ * skewVal E σ p := by
    ext i
    have hm := (polyVal_monicAssociate E (p := p) (fun h0 =>
      hp ((skewIsZero_iff (σ := σ) p).mp ((polyIsZero_iff E p).mpr h0)))).1
    rw [skewMonicAssociate, skewVal_coeff, ← polyVal_coeff, hm, Polynomial.coeff_C_mul,
      polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_C_mul_skew]
    congr 2
    rw [← Polynomial.coeff_natDegree, polyVal_coeff, ← skewVal_coeff (σ := σ),
      ← polyDeg_eq_natDegree, ← skewDeg, skewDeg_eq_degX (σ := σ)]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlc : (skewVal E σ p).coeff (degX (skewVal E σ p)) ≠ 0 := by
    rw [coeff_degX]; exact lcX_eq_zero.not.mpr hp
  have hinv_ne : ((skewVal E σ p).coeff (degX (skewVal E σ p)))⁻¹ ≠ 0 := inv_ne_zero hlc
  have hCne : (OreExtension.C ((skewVal E σ p).coeff (degX (skewVal E σ p)))⁻¹ :
      SkewRing σ) ≠ 0 := by
    intro hz
    have h0 := congrArg (fun x : SkewRing σ => x.coeff 0) hz
    simp only [OreExtension.coeff_C, OreExtension.coeff_zero, ↓reduceIte] at h0
    exact hinv_ne h0
  have hdeg : degX (OreExtension.C ((skewVal E σ p).coeff (degX (skewVal E σ p)))⁻¹ *
      skewVal E σ p) = degX (skewVal E σ p) := by
    rw [degX_mul hCne hp, degX_C, zero_add]
  rw [isMonic_iff, ← coeff_degX, hdeg, coeff_C_mul_skew, inv_mul_cancel₀ hlc]

theorem skewSurj (f : SkewRing σ) : ∃ p : List E.Code, skewVal E σ p = f := by
  refine ⟨(List.range (degX f + 1)).map fun i => E.rep (f.coeff i), ?_⟩
  ext i
  rw [skewVal_coeff]
  by_cases hi : i < degX f + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, E.val_rep]
  · have hlen : ((List.range (degX f + 1)).map fun i => E.rep (f.coeff i)).length ≤ i := by
      simp only [List.length_map, List.length_range]; omega
    rw [list_getD_of_le _ _ hlen, E.val_zero]
    symm
    exact coeff_eq_zero_of_degX_lt (by omega)

private theorem comp_skewMulX_aux {C : Type} [Primcodable C] (z : C) (act : C → C)
    (hact : Computable act) : Computable (fun q : List C => z :: q.map act) :=
  Computable₂.comp Primrec.list_cons.to_comp (Computable.const z)
    (computable_list_map Computable.id (hact.comp Computable.snd).to₂)

private theorem comp_skewMul_aux {C : Type} [Primcodable C]
    (mulX : List C → List C) (addL : List C → List C → List C) (scaleL : C → List C → List C)
    (hmulX : Computable mulX) (hadd : Computable₂ addL) (hscale : Computable₂ scaleL) :
    Computable₂ (fun (p q : List C) =>
      (p.foldl (fun (st : List C × List C) c =>
        (mulX st.1, addL st.2 (scaleL c st.1))) (q, [])).2) := by
  have hstep : Computable₂ fun (_ : List C × List C) (p : (List C × List C) × C) =>
      (mulX p.1.1, addL p.1.2 (scaleL p.2 p.1.1)) :=
    Computable.pair
      (hmulX.comp (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      (Computable₂.comp hadd
        (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable₂.comp hscale (Computable.snd.comp Computable.snd)
          (Computable.fst.comp (Computable.fst.comp Computable.snd))))
  exact Computable.snd.comp <|
    computable_list_foldl Computable.fst
      (Computable.pair Computable.snd (Computable.const ([] : List C))) hstep

theorem comp_skewMul (A : EffectiveSkewAut E σ) :
    @Computable₂ (List E.Code) (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
      (skewMul E A) := by
  have hmulX : @Computable (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (skewMulX E A) :=
    @comp_skewMulX_aux E.Code E.prim E.zero A.act A.comp_act
  exact @comp_skewMul_aux E.Code E.prim (skewMulX E A) (polyAdd E) (polyScale E)
    hmulX (comp_polyAdd E) (comp_polyScale E)

theorem comp_skewProdList (A : EffectiveSkewAut E σ) :
    @Computable (List (List E.Code)) (List E.Code)
      (@Primcodable.list _ (@Primcodable.list _ E.prim)) (@Primcodable.list _ E.prim)
      (skewProdList E A) := by
  let _ : Primcodable E.Code := E.prim
  exact computable_list_foldr Computable.id (Computable.const (skewOne E))
    ((comp_skewMul A).comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂

private def skewRdivRremCheck (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (ab qr : List E.Code × List E.Code) : Bool :=
  cond (skewIsZero E ab.2)
    (skewEqb E qr.1 [] && skewEqb E qr.2 ab.1)
    (skewEqb E ab.1 (skewAdd E (skewMul E A qr.1 ab.2) qr.2) &&
      (skewIsZero E qr.2 || decide (skewDeg E qr.2 < skewDeg E ab.2)))

private theorem skewRdivRremCheck_dom (A : EffectiveSkewAut E σ)
    (ab : List E.Code × List E.Code) :
    ∃ qr, skewRdivRremCheck E A ab qr = true := by
  rcases ab with ⟨p, q⟩
  by_cases hq : skewIsZero E q = true
  · exact ⟨([], p), by simp [skewRdivRremCheck, hq, (skewEqb_iff (σ := σ) _ _).mpr rfl]⟩
  · have hq0 : skewVal E σ q ≠ 0 := fun hz => hq ((skewIsZero_iff (σ := σ) q).mpr hz)
    obtain ⟨qc, hqc⟩ := skewSurj (E := E) (σ := σ) (rdiv (skewVal E σ p) (skewVal E σ q))
    obtain ⟨rc, hrc⟩ := skewSurj (E := E) (σ := σ) (rrem (skewVal E σ p) (skewVal E σ q))
    refine ⟨(qc, rc), ?_⟩
    have hqf : skewIsZero E q = false := Bool.eq_false_iff.mpr hq
    simp only [skewRdivRremCheck, hqf, Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true,
      skewEqb_iff (σ := σ), skewVal_add, skewVal_mul, hqc, hrc,
      skewIsZero_iff (σ := σ), decide_eq_true_eq, skewDeg_eq_degX (σ := σ)]
    exact ⟨rdiv_mul_add_rrem _ _, rrem_eq_zero_or_degX_lt _ hq0⟩

/-- Computable right Euclidean division `(rdiv a b, rrem a b)` in `L[x; σ]`. -/
noncomputable def skewRdivRrem (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (a b : List E.Code) : List E.Code × List E.Code :=
  let _ : Primcodable E.Code := E.prim
  searchWitness (skewRdivRremCheck E A) (skewRdivRremCheck_dom A) (a, b)

theorem skewRdivRrem_spec (A : EffectiveSkewAut E σ) (a b : List E.Code) :
    skewVal E σ a =
      skewVal E σ (skewRdivRrem E A a b).1 * skewVal E σ b +
        skewVal E σ (skewRdivRrem E A a b).2 ∧
    (skewVal E σ b ≠ 0 →
      skewVal E σ (skewRdivRrem E A a b).2 = 0 ∨
        degX (skewVal E σ (skewRdivRrem E A a b).2) < degX (skewVal E σ b)) := by
  let _ : Primcodable E.Code := E.prim
  have hsp : skewRdivRremCheck E A (a, b) (skewRdivRrem E A a b) = true :=
    searchWitness_spec (skewRdivRremCheck E A) (skewRdivRremCheck_dom A) (a, b)
  unfold skewRdivRremCheck at hsp
  cases hb : skewIsZero E b
  · rw [hb, Bool.cond_false] at hsp
    simp only [Bool.and_eq_true, Bool.or_eq_true, skewEqb_iff (σ := σ), skewVal_add, skewVal_mul,
      skewIsZero_iff (σ := σ), decide_eq_true_eq, skewDeg_eq_degX (σ := σ)] at hsp
    exact ⟨hsp.1, fun _ => hsp.2⟩
  · rw [hb, Bool.cond_true] at hsp
    simp only [Bool.and_eq_true, skewEqb_iff (σ := σ), skewVal_nil] at hsp
    have hb0 : skewVal E σ b = 0 := (skewIsZero_iff (σ := σ) b).mp hb
    exact ⟨by rw [hb0, mul_zero, zero_add, hsp.2], fun hne => absurd hb0 hne⟩

theorem skewRdivRrem_eq (A : EffectiveSkewAut E σ) {a b : List E.Code}
    (hb : skewVal E σ b ≠ 0) :
    skewVal E σ (skewRdivRrem E A a b).1 = rdiv (skewVal E σ a) (skewVal E σ b) ∧
    skewVal E σ (skewRdivRrem E A a b).2 = rrem (skewVal E σ a) (skewVal E σ b) := by
  obtain ⟨heq, hrem⟩ := skewRdivRrem_spec A a b
  exact rdiv_rrem_unique hb heq (rdiv_mul_add_rrem _ _) (hrem hb) (rrem_eq_zero_or_degX_lt _ hb)

theorem comp_skewRdivRrem (A : EffectiveSkewAut E σ) :
    @Computable₂ (List E.Code) (List E.Code) (List E.Code × List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
      (@Primcodable.prod _ _ (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))
      (skewRdivRrem E A) := by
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
          ((comp_skewMul A).comp (Computable.fst.comp Computable.snd)
            (Computable.snd.comp Computable.fst))
          (Computable.snd.comp Computable.snd)))
      (Primrec.or.to_comp.comp
        ((comp_polyIsZero E).comp (Computable.snd.comp Computable.snd))
        (Primrec.nat_lt.decide.to_comp.comp
          ((comp_polyDeg E).comp (Computable.snd.comp Computable.snd))
          ((comp_polyDeg E).comp (Computable.snd.comp Computable.fst)))))

private def skewGcrdCheck (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (ab : List E.Code × List E.Code)
    (w : List E.Code × List E.Code × List E.Code × List E.Code × List E.Code) : Bool :=
  let g := w.1; let u := w.2.1; let v := w.2.2.1; let qa := w.2.2.2.1; let qb := w.2.2.2.2
  cond (skewIsZero E ab.1 && skewIsZero E ab.2)
    (skewIsZero E g)
    (skewIsMonic E g &&
      skewEqb E ab.1 (skewMul E A qa g) &&
      skewEqb E ab.2 (skewMul E A qb g) &&
      skewEqb E (skewAdd E (skewMul E A u ab.1) (skewMul E A v ab.2)) g)

private theorem skewGcrdCheck_dom (A : EffectiveSkewAut E σ)
    (ab : List E.Code × List E.Code) :
    ∃ w, skewGcrdCheck E A ab w = true := by
  rcases ab with ⟨p, q⟩
  by_cases hpq : skewIsZero E p = true ∧ skewIsZero E q = true
  · refine ⟨([], [], [], [], []), ?_⟩
    rw [skewGcrdCheck, hpq.1, hpq.2, Bool.and_true, Bool.cond_true, skewIsZero_iff (σ := σ)]
    exact skewVal_nil
  · have hne : skewVal E σ p ≠ 0 ∨ skewVal E σ q ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq ⟨(skewIsZero_iff (σ := σ) p).mpr h.1, (skewIsZero_iff (σ := σ) q).mpr h.2⟩
    let g := gcrd (skewVal E σ p) (skewVal E σ q)
    have hgM : IsMonic g := gcrd_isMonic hne
    obtain ⟨qa, hqa⟩ := isRightDvd_iff.mp (gcrd_isRightDvd_left (skewVal E σ p) (skewVal E σ q))
    obtain ⟨qb, hqb⟩ := isRightDvd_iff.mp (gcrd_isRightDvd_right (skewVal E σ p) (skewVal E σ q))
    obtain ⟨u, v, huv⟩ := exists_leftBezout (skewVal E σ p) (skewVal E σ q)
    obtain ⟨gc, hgc⟩ := skewSurj (E := E) (σ := σ) g
    obtain ⟨uc, huc⟩ := skewSurj (E := E) (σ := σ) u
    obtain ⟨vc, hvc⟩ := skewSurj (E := E) (σ := σ) v
    obtain ⟨qac, hqac⟩ := skewSurj (E := E) (σ := σ) qa
    obtain ⟨qbc, hqbc⟩ := skewSurj (E := E) (σ := σ) qb
    refine ⟨(gc, uc, vc, qac, qbc), ?_⟩
    have hcond : (skewIsZero E p && skewIsZero E q) = false :=
      Bool.eq_false_iff.mpr fun h => hpq (Bool.and_eq_true_iff.mp h)
    simp only [skewGcrdCheck, hcond, Bool.cond_false, Bool.and_eq_true, skewIsMonic_iff (σ := σ),
      skewEqb_iff (σ := σ), skewVal_mul, skewVal_add, hgc, huc, hvc, hqac, hqbc]
    exact ⟨⟨⟨hgM, hqa⟩, hqb⟩, huv⟩

/-- Computable monic greatest common right divisor `gcrd(a, b)` in `L[x; σ]`, certified by a
left-Bézout identity `u * a + v * b = g` and exact right factorizations `a = q_a * g`,
`b = q_b * g`. -/
noncomputable def skewGcrd (E : EffectiveField L) (A : EffectiveSkewAut E σ)
    (a b : List E.Code) : List E.Code :=
  let _ : Primcodable E.Code := E.prim
  (searchWitness (skewGcrdCheck E A) (skewGcrdCheck_dom A) (a, b)).1

private theorem eq_of_isMonic_of_rightDvd_antisymm {a b : SkewRing σ}
    (ha : IsMonic a) (hb : IsMonic b) (h1 : IsRightDvd a b) (h2 : IsRightDvd b a) : a = b := by
  rcases isRightDvd_iff.mp h1 with ⟨q1, hq1⟩
  rcases isRightDvd_iff.mp h2 with ⟨q2, hq2⟩
  have hq1_ne : q1 ≠ 0 := by intro hz; rw [hz, zero_mul] at hq1; exact hb.ne_zero hq1
  have hq2_ne : q2 ≠ 0 := by intro hz; rw [hz, zero_mul] at hq2; exact ha.ne_zero hq2
  have hd1 : degX b = degX q1 + degX a := by rw [hq1, degX_mul hq1_ne ha.ne_zero]
  have hd2 : degX a = degX q2 + degX b := by rw [hq2, degX_mul hq2_ne hb.ne_zero]
  have hq1_deg : degX q1 = 0 := by omega
  have hq1_lc : lcX q1 = 1 := by
    have hlc := congrArg lcX hq1
    rw [hb.lcX_eq_one, lcX_mul, ha.lcX_eq_one, map_one, mul_one] at hlc
    exact hlc.symm
  have hq1_eq1 : q1 = 1 := by
    ext i
    cases i with
    | zero =>
      conv_lhs => rw [← hq1_deg]
      rw [coeff_degX, hq1_lc, ← OreExtension.C_one, OreExtension.coeff_C]
      simp
    | succ i =>
      rw [coeff_eq_zero_of_degX_lt (by omega), ← OreExtension.C_one, OreExtension.coeff_C]
      simp
  rw [hq1, hq1_eq1, one_mul]

theorem skewGcrd_eq (A : EffectiveSkewAut E σ) (a b : List E.Code) :
    skewVal E σ (skewGcrd E A a b) = gcrd (skewVal E σ a) (skewVal E σ b) := by
  let _ : Primcodable E.Code := E.prim
  set w := searchWitness (skewGcrdCheck E A) (skewGcrdCheck_dom A) (a, b)
  have hsp : skewGcrdCheck E A (a, b) w = true :=
    searchWitness_spec (skewGcrdCheck E A) (skewGcrdCheck_dom A) (a, b)
  unfold skewGcrdCheck at hsp
  cases hab : (skewIsZero E a && skewIsZero E b)
  · rw [hab, Bool.cond_false] at hsp
    simp only [Bool.and_eq_true, skewIsMonic_iff (σ := σ), skewEqb_iff (σ := σ), skewVal_mul,
      skewVal_add] at hsp
    rcases hsp with ⟨⟨⟨hgM, hqa⟩, hqb⟩, hbez⟩
    have hne : skewVal E σ a ≠ 0 ∨ skewVal E σ b ≠ 0 := by
      by_contra h
      push Not at h
      have htrue : (skewIsZero E a && skewIsZero E b) = true := by
        simp [(skewIsZero_iff (σ := σ) a).mpr h.1, (skewIsZero_iff (σ := σ) b).mpr h.2]
      exact Bool.false_ne_true (hab.symm.trans htrue)
    have hdvd1 : IsRightDvd (skewVal E σ w.1) (gcrd (skewVal E σ a) (skewVal E σ b)) :=
      isRightDvd_gcrd (isRightDvd_iff.mpr ⟨_, hqa⟩) (isRightDvd_iff.mpr ⟨_, hqb⟩)
    have hdvd2 : IsRightDvd (gcrd (skewVal E σ a) (skewVal E σ b)) (skewVal E σ w.1) := by
      set g0 := gcrd (skewVal E σ a) (skewVal E σ b)
      obtain ⟨r1, hr1⟩ := isRightDvd_iff.mp (gcrd_isRightDvd_left (skewVal E σ a) (skewVal E σ b))
      obtain ⟨r2, hr2⟩ := isRightDvd_iff.mp (gcrd_isRightDvd_right (skewVal E σ a) (skewVal E σ b))
      refine isRightDvd_iff.mpr ⟨skewVal E σ w.2.1 * r1 + skewVal E σ w.2.2.1 * r2, ?_⟩
      calc skewVal E σ w.1
          = skewVal E σ w.2.1 * skewVal E σ a + skewVal E σ w.2.2.1 * skewVal E σ b := hbez.symm
        _ = skewVal E σ w.2.1 * (r1 * g0) + skewVal E σ w.2.2.1 * (r2 * g0) := by
            congr 1
            · rw [hr1]
            · rw [hr2]
        _ = (skewVal E σ w.2.1 * r1 + skewVal E σ w.2.2.1 * r2) * g0 := by
            rw [add_mul, mul_assoc, mul_assoc]
    exact eq_of_isMonic_of_rightDvd_antisymm hgM (gcrd_isMonic hne) hdvd1 hdvd2
  · rw [hab, Bool.cond_true, skewIsZero_iff (σ := σ)] at hsp
    have ⟨ha0, hb0⟩ := Bool.and_eq_true_iff.mp hab
    have hva : skewVal E σ a = 0 := (skewIsZero_iff (σ := σ) a).mp ha0
    have hvb : skewVal E σ b = 0 := (skewIsZero_iff (σ := σ) b).mp hb0
    have hg00 : gcrd (0 : SkewRing σ) 0 = 0 := by
      obtain ⟨u, v, huv⟩ := exists_leftBezout (0 : SkewRing σ) 0
      simpa using huv.symm
    change skewVal E σ w.1 = gcrd (skewVal E σ a) (skewVal E σ b)
    rw [hsp, hva, hvb, hg00]

theorem comp_skewGcrd (A : EffectiveSkewAut E σ) :
    @Computable₂ (List E.Code) (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)
      (skewGcrd E A) := by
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
          ((comp_polyEqb E).comp p_a ((comp_skewMul A).comp p_qa p_g)))
        ((comp_polyEqb E).comp p_b ((comp_skewMul A).comp p_qb p_g)))
      ((comp_polyEqb E).comp
        ((comp_polyAdd E).comp ((comp_skewMul A).comp p_u p_a) ((comp_skewMul A).comp p_v p_b))
        p_g))

/-! ### Concrete Effective Skew Automorphisms -/

/-- Effective presentation of the quantum-plane dilation automorphism `σ(t) = ω t` on `K(t)`. -/
noncomputable def effectiveDilationAut {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    EffectiveSkewAut (effectiveRatFunc E) (dilationAut hω hm) where
  act := effectiveRatFunc_dilate E (E.rep ω)
  val_act := effectiveRatFunc_dilate_val E hω hm (E.val_rep ω)
  comp_act := comp_effectiveRatFunc_dilate E (E.rep ω)

/-- Effective presentation of the specialized cyclic automorphism `σ_a(θ_a) = ω θ_a` on
`L_a = K[y] / (y^m - a)`. -/
noncomputable def effectiveSigmaA {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (a : K) [Fact (Irreducible (kummerPoly K m a))] :
    EffectiveSkewAut (effectiveAdjoinRoot E (kummerPoly K m a)) (sigmaA hω hm a) where
  act := effectiveKummer_dilate E m a (E.rep ω)
  val_act := effectiveKummer_dilate_val E hω hm a (E.val_rep ω)
  comp_act := comp_effectiveKummer_dilate E m a (E.rep ω)

/-- Effective presentation of any `F'`-automorphism `σ : L' ≃ₐ[F'] L'` of a finite field `L'`
(covering `barSigmaA` on `𝓞 L_a ⧸ p`). -/
noncomputable def effectiveFiniteSkewAut {F' : Type*} (L' : Type*) [Field F'] [Field L']
    [Algebra F' L'] [Fintype L'] (σ : L' ≃ₐ[F'] L') :
    EffectiveSkewAut (effectiveFiniteField L') σ where
  act := effectiveFiniteField_map L' σ
  val_act := effectiveFiniteField_map_val L' σ
  comp_act := comp_effectiveFiniteField_map L' σ

end EffectiveSkewRingSection

end Papers.arxiv_2607_02751
