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

public import Papers.arxiv_2607_02751.EffectiveBound
public import Papers.arxiv_2607_02751.EffectiveCentral

/-!
# Effective Quantum-Plane Normalization, Monic Bound, Central Decomposition, and Prefilters

This module formalizes the computable algorithms for Parts (a) and (b) of Proposition 10.1
(`prop:algstatus`, `main.tex:1167–1176`) of Mark Giesbrecht's paper *"On Factoring Quantum-Plane
Skew Polynomials over $\mathbb{Q}(\omega)(t)$"*:

- `effectiveDilationAutOverBase`: effective presentation of `σ(t) = ω t` over `CentralBase K m`.
- `effNormalizeInput`: computable normalization of any nonzero `F_in ∈ K(t)[x; σ]` to a primitive
  integral representative `F_int ∈ K[t][x; σ]` and recorded monic associate `f_monic` with
  `F_in = C lam * f_monic`.
- `effQPReducedNorm` and `effQPMonicBound`: computable reduced norm and monic bound in
  `C = K(T)[χ]`.
- `effAlgCentral`: computable Algorithm 4.1 rough factorization into central-irreducible pieces
  via right gcd computations.
- `effMaxDegTest` and `effNormPrefilter`: computable Corollary 3.2 and Proposition 4.3
  irreducibility tests.
-/

open TauCeti
open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

public section

section EffectiveQuantumPlaneCore

/-! ### Effective Dilation Automorphism and Auxiliary Bridges -/

/-- Effective presentation of the quantum-plane dilation automorphism
`dilationAutOverBase hω hm : RatFunc K ≃ₐ[CentralBase K m] RatFunc K`. -/
noncomputable def effectiveDilationAutOverBase {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    EffectiveSkewAut (effectiveRatFunc E) (dilationAutOverBase hω hm) where
  act := effectiveRatFunc_dilate E (E.rep ω)
  val_act := fun c => by
    rw [dilationAutOverBase_apply]
    exact effectiveRatFunc_dilate_val E hω hm (E.val_rep ω) c
  comp_act := comp_effectiveRatFunc_dilate E (E.rep ω)

private theorem polyIsZero_iff_skewZero {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsZero E p = true ↔ skewVal E σ p = 0 := by
  rw [polyIsZero_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h]; simp
  · intro h; ext i; rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h]; simp

private theorem polyDeg_eq_skewDegX {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyDeg E p = degX (skewVal E σ p) := by
  rw [polyDeg_eq_natDegree]
  apply le_antisymm
  · by_cases h0 : polyVal E p = 0
    · simp [h0]
    · have hne : (polyVal E p).coeff (polyVal E p).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [polyVal_coeff, ← skewVal_coeff (σ := σ)] at hne
      exact le_degX_of_coeff_ne_zero hne
  · rw [degX_le_iff]; intro n hn; rw [skewVal_coeff, ← polyVal_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

private theorem polyIsMonic_iff_skewMonic {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsMonic E p = true ↔ IsMonic (skewVal E σ p) := by
  rw [polyIsMonic_iff]
  constructor
  · intro hM
    rw [isMonic_iff, ← coeff_degX, ← polyDeg_eq_skewDegX (σ := σ), polyDeg_eq_natDegree,
      skewVal_coeff, ← polyVal_coeff, Polynomial.coeff_natDegree, hM.leadingCoeff]
  · intro hM
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ← polyDeg_eq_natDegree,
      polyDeg_eq_skewDegX (σ := σ), polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_degX,
      hM.lcX_eq_one]

private theorem skewVal_polyMonicAssociate_qp {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} {p : List E.Code} (hp : skewVal E σ p ≠ 0) :
    skewVal E σ (polyMonicAssociate E p) = monicAssociate (skewVal E σ p) := by
  have hp_poly : polyVal E p ≠ 0 :=
    fun h => hp ((polyIsZero_iff_skewZero (σ := σ) p).mp ((polyIsZero_iff E p).mpr h))
  obtain ⟨hEq, _⟩ := polyVal_monicAssociate E hp_poly
  have hlc : (polyVal E p).leadingCoeff = lcX (skewVal E σ p) := by
    rw [Polynomial.leadingCoeff, ← polyDeg_eq_natDegree, polyDeg_eq_skewDegX (σ := σ),
      polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_degX]
  have hlc_ne : lcX (skewVal E σ p) ≠ 0 := lcX_eq_zero.not.mpr hp
  have hmul : OreExtension.C (lcX (skewVal E σ p)) * skewVal E σ (polyMonicAssociate E p) =
      OreExtension.C (lcX (skewVal E σ p)) * monicAssociate (skewVal E σ p) := by
    rw [monicAssociate_mul_lcX _ hp]
    ext i
    rw [OreExtension.coeff_C_mul, skewVal_coeff, ← polyVal_coeff, hEq, Polynomial.coeff_C_mul,
      polyVal_coeff, ← skewVal_coeff (σ := σ), hlc, mul_inv_cancel_left₀ hlc_ne]
  have hcancel := congrArg (OreExtension.C (lcX (skewVal E σ p))⁻¹ * ·) hmul
  simpa [← mul_assoc, ← OreExtension.C_mul, inv_mul_cancel₀ hlc_ne, OreExtension.C_one] using
    hcancel

private theorem polyDivMod_exact_of_dvd {F : Type*} [Field F] (E : EffectiveField F)
    {a b : List E.Code} (hb : polyVal E b ≠ 0) (hdvd : polyVal E b ∣ polyVal E a) :
    polyVal E (polyDivMod E a b).1 * polyVal E b = polyVal E a := by
  have hdm := polyDivMod_spec E a b
  rcases hdvd with ⟨r, hr⟩
  have hrem0 : polyVal E (polyDivMod E a b).2 = 0 := by
    have hdvd_rem : polyVal E b ∣ polyVal E (polyDivMod E a b).2 := by
      refine ⟨r - polyVal E (polyDivMod E a b).1, ?_⟩
      have := hdm.1
      rw [hr] at this
      linear_combination -this
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
    have hlt := (hdm.2 hb).resolve_left hne
    omega
  simpa [hrem0] using hdm.1.symm

/-! ### Part (a1): Primitive Integral Representative and Recorded Monic Associate -/

/-- A quantum-plane skew polynomial `F ∈ K(t)[x; σ]` is *primitive integral* if all its
coefficients lie in `K[t]` and their common divisors in `K[t]` are units. -/
def IsPrimitiveIntegral {K : Type*} [Field K] {ω : K} {m : ℕ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m} (F : QuantumPlaneRing K hω hm) : Prop :=
  ∃ ps : ℕ → K[X], (∀ i, F.coeff i = algebraMap K[X] (RatFunc K) (ps i)) ∧
    (∀ d : K[X], (∀ i, d ∣ ps i) → IsUnit d)

private theorem polyVal_foldr_polyGcd {F : Type*} [Field F] (E : EffectiveField F)
    (l : List (List E.Code)) :
    (∀ p ∈ l, polyVal E (l.foldr (polyGcd E) (polyZero E)) ∣ polyVal E p) ∧
    (∀ d : F[X], (∀ p ∈ l, d ∣ polyVal E p) → d ∣ polyVal E (l.foldr (polyGcd E) (polyZero E))) ∧
    ((∃ p ∈ l, polyVal E p ≠ 0) → (polyVal E (l.foldr (polyGcd E) (polyZero E))).Monic) := by
  induction l with
  | nil =>
    refine ⟨fun _ h => absurd h List.not_mem_nil, fun d _ => by simp [polyVal_zero], ?_⟩
    rintro ⟨_, h, _⟩; exact absurd h List.not_mem_nil
  | cons a t ih =>
    rcases ih with ⟨ht_dvd, ht_univ, ht_monic⟩
    obtain ⟨hg_a, hg_t, hg_univ, hg_monic⟩ := polyGcd_spec E a (t.foldr (polyGcd E) (polyZero E))
    refine ⟨fun p hp => ?_, fun d hd => ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hpt
      · exact hg_a
      · exact hg_t.trans (ht_dvd p hpt)
    · exact hg_univ d (hd a List.mem_cons_self)
        (ht_univ d fun p hp => hd p (List.mem_cons_of_mem a hp))
    · rintro ⟨p, hp, hp0⟩
      rcases List.mem_cons.mp hp with rfl | hpt
      · exact hg_monic (Or.inl hp0)
      · exact hg_monic (Or.inr (ht_monic ⟨p, hpt, hp0⟩).ne_zero)

private theorem monicAssociate_eq_of_C_mul {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} {f g : SkewRing σ} {c : L} (hf : f ≠ 0) (hg : IsMonic g)
    (heq : f = OreExtension.C c * g) : g = monicAssociate f := by
  have hlc : lcX f = c := by
    have h1 := congrArg lcX heq
    rw [lcX_mul, lcX_C, degX_C, pow_zero, AlgEquiv.one_apply, hg.lcX_eq_one, mul_one] at h1
    exact h1
  have h2 : OreExtension.C (lcX f) * g = OreExtension.C (lcX f) * monicAssociate f := by
    rw [hlc, ← heq, ← hlc, monicAssociate_mul_lcX f hf]
  have h3 := congrArg (OreExtension.C (lcX f)⁻¹ * ·) h2
  simpa [← mul_assoc, ← OreExtension.C_mul, inv_mul_cancel₀ (lcX_eq_zero.not.mpr hf),
    OreExtension.C_one] using h3

private noncomputable def effNormDenoms {K : Type*} [Field K] (E : EffectiveField K)
    (F_in : List (effectiveRatFunc E).Code) : List (List E.Code) :=
  (F_in.map fun c => (effectiveRatFunc_parts E c).2).filter fun q => !polyIsZero E q

private noncomputable def effNormDenom {K : Type*} [Field K] (E : EffectiveField K)
    (F_in : List (effectiveRatFunc E).Code) : List E.Code :=
  polyProdList E (effNormDenoms E F_in)

private noncomputable def effNormNums {K : Type*} [Field K] (E : EffectiveField K)
    (F_in : List (effectiveRatFunc E).Code) : List (List E.Code) :=
  let D := effNormDenom E F_in
  F_in.map fun c =>
    let pq := effectiveRatFunc_parts E c
    if polyIsZero E pq.2 then polyZero E else polyMul E pq.1 (polyDivMod E D pq.2).1

private noncomputable def effNormContent {K : Type*} [Field K] (E : EffectiveField K)
    (F_in : List (effectiveRatFunc E).Code) : List E.Code :=
  (effNormNums E F_in).foldr (polyGcd E) (polyZero E)

/-- Computable normalization of an input `F_in ∈ K(t)[x; σ]` to a triple `(F_int, f_monic, lam)`
consisting of a primitive integral representative `F_int ∈ K[t][x; σ]`, its monic associate
`f_monic = monicAssociate F_in`, and the recorded nonzero leading scalar `lam = lcX F_in`
(`main.tex:1167–1168`, Proposition 10.1(a)). -/
noncomputable def effNormalizeInput {K : Type*} [Field K] (E : EffectiveField K)
    (F_in : List (effectiveRatFunc E).Code) :
    List (effectiveRatFunc E).Code × List (effectiveRatFunc E).Code ×
      (effectiveRatFunc E).Code :=
  let ER := effectiveRatFunc E
  let D := effNormDenom E F_in
  let nums := effNormNums E F_in
  let g := effNormContent E F_in
  let primNums := if polyIsZero E g then nums else nums.map fun p => (polyDivMod E p g).1
  let F_int := primNums.map fun p => effectiveRatFunc_mk E (p, polyOne E)
  let f_monic := polyMonicAssociate ER F_int
  let γ := if polyIsZero E g then ER.one else effectiveRatFunc_mk E (D, g)
  let lam := if polyIsZero ER F_in then ER.zero
    else ER.mul (ER.inv γ) (F_int.getD (polyDeg ER F_int) ER.zero)
  (F_int, f_monic, lam)

theorem effNormalizeInput_spec {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {F_in : List (effectiveRatFunc E).Code}
    (hF : skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) F_in ≠ 0) :
    let ER := effectiveRatFunc E
    let res := effNormalizeInput E F_in
    let F_int := skewVal ER (dilationAutOverBase hω hm) res.1
    let f_monic := skewVal ER (dilationAutOverBase hω hm) res.2.1
    let lam := ER.val res.2.2
    IsPrimitiveIntegral F_int ∧
    (∃ γ : RatFunc K, γ ≠ 0 ∧ F_int = OreExtension.C γ *
        skewVal ER (dilationAutOverBase hω hm) F_in) ∧
    IsMonic f_monic ∧
    f_monic = monicAssociate (skewVal ER (dilationAutOverBase hω hm) F_in) ∧
    lam ≠ 0 ∧
    skewVal ER (dilationAutOverBase hω hm) F_in = OreExtension.C lam * f_monic := by
  let ER := effectiveRatFunc E
  let D := effNormDenom E F_in
  let nums := effNormNums E F_in
  let g := effNormContent E F_in
  have hD_ne0 : polyVal E D ≠ 0 := by
    change polyVal E (polyProdList E (effNormDenoms E F_in)) ≠ 0
    rw [polyVal_prodList]
    have hall : ∀ q ∈ effNormDenoms E F_in, polyVal E q ≠ 0 := by
      intro q hq
      rw [effNormDenoms, List.mem_filter] at hq
      intro hz
      have htrue := (polyIsZero_iff E q).mpr hz
      simp [htrue] at hq
    exact List.prod_ne_zero fun h0 => by
      rw [List.mem_map] at h0
      rcases h0 with ⟨q, hq, hq0⟩
      exact hall q hq hq0
  have hD_dvd : ∀ q ∈ effNormDenoms E F_in, polyVal E q ∣ polyVal E D := by
    intro q hq
    change polyVal E q ∣ polyVal E (polyProdList E (effNormDenoms E F_in))
    rw [polyVal_prodList]
    exact List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have hnum_eq : ∀ i : ℕ,
      algebraMap K[X] (RatFunc K) (polyVal E (nums.getD i (polyZero E))) =
        algebraMap K[X] (RatFunc K) (polyVal E D) *
          (skewVal ER (dilationAutOverBase hω hm) F_in).coeff i := by
    intro i
    rw [skewVal_coeff]
    by_cases hi : i < F_in.length
    · set c := F_in[i]
      have hgetF : F_in.getD i ER.zero = c := list_getD_of_lt _ _ hi
      have hgetN : nums.getD i (polyZero E) =
          let pq := effectiveRatFunc_parts E c
          if polyIsZero E pq.2 then polyZero E else polyMul E pq.1 (polyDivMod E D pq.2).1 := by
        rw [list_getD_of_lt _ _ (by simp [nums, effNormNums, hi])]
        simp [nums, effNormNums, D, c]
      rw [hgetF, hgetN]
      dsimp only
      set pq := effectiveRatFunc_parts E c
      have hc_val : ER.val c =
          algebraMap K[X] (RatFunc K) (polyVal E pq.1) /
            algebraMap K[X] (RatFunc K) (polyVal E pq.2) :=
        (effectiveRatFunc_parts_val E c).symm
      cases hq0 : polyIsZero E pq.2 with
      | true =>
        simp only [↓reduceIte, polyVal_zero, map_zero]
        have hq_eq0 : polyVal E pq.2 = 0 := (polyIsZero_iff E pq.2).mp hq0
        rw [hc_val, hq_eq0, map_zero, div_zero, mul_zero]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, polyVal_mul, map_mul]
        have hq_ne0 : polyVal E pq.2 ≠ 0 :=
          fun h => Bool.false_ne_true (hq0.symm.trans ((polyIsZero_iff E pq.2).mpr h))
        have hq_mem : pq.2 ∈ effNormDenoms E F_in := by
          rw [effNormDenoms, List.mem_filter, List.mem_map]
          exact ⟨⟨c, List.getElem_mem hi, rfl⟩, by simp [hq0]⟩
        have hdiv_eq : polyVal E (polyDivMod E D pq.2).1 * polyVal E pq.2 = polyVal E D :=
          polyDivMod_exact_of_dvd E hq_ne0 (hD_dvd pq.2 hq_mem)
        rw [hc_val, ← hdiv_eq, map_mul]
        have hq_alg : algebraMap K[X] (RatFunc K) (polyVal E pq.2) ≠ 0 :=
          RatFunc.algebraMap_ne_zero hq_ne0
        field_simp [hq_alg]
    · have hge : F_in.length ≤ i := not_lt.mp hi
      rw [list_getD_of_le _ _ (by simp [nums, effNormNums, hge]), list_getD_of_le _ _ hge,
        polyVal_zero, ER.val_zero, map_zero, mul_zero]
  have hnums_nz : ∃ p ∈ nums, polyVal E p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF
    ext i
    rw [OreExtension.coeff_zero]
    have hni0 : polyVal E (nums.getD i (polyZero E)) = 0 := by
      by_cases hi : i < nums.length
      · rw [list_getD_of_lt _ _ hi]; exact hall _ (List.getElem_mem hi)
      · rw [list_getD_of_le _ _ (not_lt.mp hi), polyVal_zero]
    have hmul0 := hnum_eq i
    rw [hni0, map_zero] at hmul0
    exact (mul_eq_zero.mp hmul0.symm).resolve_left (RatFunc.algebraMap_ne_zero hD_ne0)
  obtain ⟨hg_dvd, hg_univ, hg_monic⟩ := polyVal_foldr_polyGcd E nums
  have hg_ne0 : polyVal E g ≠ 0 := (hg_monic hnums_nz).ne_zero
  have hg_not_zero : polyIsZero E g = false :=
    Bool.eq_false_iff.mpr fun h => hg_ne0 ((polyIsZero_iff E g).mp h)
  have hF_not_zero : polyIsZero ER F_in = false :=
    Bool.eq_false_iff.mpr fun h => hF ((polyIsZero_iff_skewZero (σ := _) F_in).mp h)
  let primNums := nums.map fun p => (polyDivMod E p g).1
  let F_int_code := primNums.map fun p => effectiveRatFunc_mk E (p, polyOne E)
  let γ_code := effectiveRatFunc_mk E (D, g)
  have hnorm_eq : effNormalizeInput E F_in =
      (F_int_code, polyMonicAssociate ER F_int_code,
        ER.mul (ER.inv γ_code) (F_int_code.getD (polyDeg ER F_int_code) ER.zero)) := by
    unfold effNormalizeInput
    dsimp only
    rw [show polyIsZero E (effNormContent E F_in) = false from hg_not_zero,
      show polyIsZero (effectiveRatFunc E) F_in = false from hF_not_zero]
    rfl
  have hres1 : (effNormalizeInput E F_in).1 = F_int_code := by rw [hnorm_eq]
  have hres2 : (effNormalizeInput E F_in).2.1 = polyMonicAssociate ER F_int_code := by rw [hnorm_eq]
  have hres3 : (effNormalizeInput E F_in).2.2 =
      ER.mul (ER.inv γ_code) (F_int_code.getD (polyDeg ER F_int_code) ER.zero) := by rw [hnorm_eq]
  have hprim_mul : ∀ i : ℕ,
      polyVal E (primNums.getD i (polyZero E)) * polyVal E g =
        polyVal E (nums.getD i (polyZero E)) := by
    intro i
    by_cases hi : i < nums.length
    · rw [list_getD_of_lt _ _ (by simp [primNums, hi]), list_getD_of_lt _ _ hi]
      simp only [primNums, List.getElem_map]
      exact polyDivMod_exact_of_dvd E hg_ne0 (hg_dvd _ (List.getElem_mem hi))
    · have hge : nums.length ≤ i := not_lt.mp hi
      rw [list_getD_of_le _ _ (by simp [primNums, hge]), list_getD_of_le _ _ hge,
        polyVal_zero, zero_mul]
  have hF_int_coeff : ∀ i : ℕ,
      (skewVal ER (dilationAutOverBase hω hm) F_int_code).coeff i =
        algebraMap K[X] (RatFunc K) (polyVal E (primNums.getD i (polyZero E))) := by
    intro i
    rw [skewVal_coeff]
    by_cases hi : i < primNums.length
    · rw [list_getD_of_lt _ _ (by simp [F_int_code, hi]), list_getD_of_lt _ _ hi]
      simp only [F_int_code, List.getElem_map]
      rw [effectiveRatFunc_mk_val, polyVal_one, map_one, div_one]
    · have hge : primNums.length ≤ i := not_lt.mp hi
      rw [list_getD_of_le _ _ (by simp [F_int_code, hge]), list_getD_of_le _ _ hge,
        ER.val_zero, polyVal_zero, map_zero]
  have hprim_int : IsPrimitiveIntegral (skewVal ER (dilationAutOverBase hω hm) F_int_code) := by
    refine ⟨fun i => polyVal E (primNums.getD i (polyZero E)), hF_int_coeff, fun d hd => ?_⟩
    have hd_all : ∀ p ∈ nums, d * polyVal E g ∣ polyVal E p := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      rw [← list_getD_of_lt nums (polyZero E) hi, ← hprim_mul i]
      exact mul_dvd_mul_right (hd i) (polyVal E g)
    rcases hg_univ (d * polyVal E g) hd_all with ⟨t, ht⟩
    have ht' : polyVal E g = d * polyVal E g * t := ht
    have hdt : d * t = 1 := mul_right_cancel₀ hg_ne0 (by linear_combination -ht')
    exact isUnit_iff_exists_inv.mpr ⟨t, hdt⟩
  have hγ_ne0 : ER.val γ_code ≠ 0 := by
    rw [effectiveRatFunc_mk_val]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hD_ne0) (RatFunc.algebraMap_ne_zero hg_ne0)
  have hF_int_eq : skewVal ER (dilationAutOverBase hω hm) F_int_code =
      OreExtension.C (ER.val γ_code) * skewVal ER (dilationAutOverBase hω hm) F_in := by
    ext i
    rw [hF_int_coeff i, OreExtension.coeff_C_mul, effectiveRatFunc_mk_val]
    have h1 := hnum_eq i
    rw [← hprim_mul i, map_mul] at h1
    have hg_alg : algebraMap K[X] (RatFunc K) (polyVal E g) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hg_ne0
    rw [div_mul_eq_mul_div, eq_div_iff hg_alg]
    exact h1
  have hF_int_ne0 : skewVal ER (dilationAutOverBase hω hm) F_int_code ≠ 0 := by
    intro hz
    rw [hF_int_eq] at hz
    have hC0 : (OreExtension.C (ER.val γ_code) : QuantumPlaneRing K hω hm) ≠ 0 := fun h =>
      hγ_ne0 (by simpa using congrArg (fun p => OreExtension.coeff p 0) h)
    have := skewRing_isDomain (dilationAutOverBase hω hm)
    exact (mul_eq_zero.mp hz).elim hC0 hF
  have hfM_eq : skewVal ER (dilationAutOverBase hω hm) (polyMonicAssociate ER F_int_code) =
      monicAssociate (skewVal ER (dilationAutOverBase hω hm) F_int_code) :=
    skewVal_polyMonicAssociate_qp hF_int_ne0
  have hfM_monic : IsMonic (skewVal ER (dilationAutOverBase hω hm)
      (polyMonicAssociate ER F_int_code)) := by
    rw [hfM_eq]; exact isMonic_monicAssociate hF_int_ne0
  have hlc_int : ER.val (F_int_code.getD (polyDeg ER F_int_code) ER.zero) =
      lcX (skewVal ER (dilationAutOverBase hω hm) F_int_code) := by
    rw [← skewVal_coeff (σ := dilationAutOverBase hω hm),
      polyDeg_eq_skewDegX (σ := dilationAutOverBase hω hm), coeff_degX]
  have hlam_val : ER.val (effNormalizeInput E F_in).2.2 =
      (ER.val γ_code)⁻¹ * lcX (skewVal ER (dilationAutOverBase hω hm) F_int_code) := by
    rw [hres3, ER.val_mul, ER.val_inv, hlc_int]
  have hlam_ne0 : ER.val (effNormalizeInput E F_in).2.2 ≠ 0 := by
    rw [hlam_val]
    exact mul_ne_zero (inv_ne_zero hγ_ne0) (lcX_eq_zero.not.mpr hF_int_ne0)
  have hFin_factor : skewVal ER (dilationAutOverBase hω hm) F_in =
      OreExtension.C (ER.val (effNormalizeInput E F_in).2.2) *
        skewVal ER (dilationAutOverBase hω hm) (polyMonicAssociate ER F_int_code) := by
    rw [hlam_val, hfM_eq, OreExtension.C_mul, mul_assoc, monicAssociate_mul_lcX _ hF_int_ne0,
      hF_int_eq, ← mul_assoc, ← OreExtension.C_mul, inv_mul_cancel₀ hγ_ne0, OreExtension.C_one,
      one_mul]
  have hfM_eq_Fin : skewVal ER (dilationAutOverBase hω hm) (polyMonicAssociate ER F_int_code) =
      monicAssociate (skewVal ER (dilationAutOverBase hω hm) F_in) :=
    monicAssociate_eq_of_C_mul hF hfM_monic hFin_factor
  dsimp only
  rw [hres1, hres2]
  exact ⟨hprim_int, ⟨ER.val γ_code, hγ_ne0, hF_int_eq⟩, hfM_monic, hfM_eq_Fin, hlam_ne0,
    hFin_factor⟩

theorem comp_effNormalizeInput {K : Type*} [Field K] (E : EffectiveField K) :
    @Computable (List (effectiveRatFunc E).Code)
      (List (effectiveRatFunc E).Code × List (effectiveRatFunc E).Code × (effectiveRatFunc E).Code)
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.prod _ _ (@Primcodable.list _ (effectiveRatFunc E).prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ (effectiveRatFunc E).prim)
          (effectiveRatFunc E).prim))
      (effNormalizeInput E) := by
  let _ : Primcodable E.Code := E.prim
  let ER := effectiveRatFunc E
  let _ : Primcodable ER.Code := ER.prim
  have hdenoms : Computable (effNormDenoms E) :=
    computable_list_filter
      (computable_list_map Computable.id
        (Computable.snd.comp ((comp_effectiveRatFunc_parts E).comp Computable.snd)).to₂)
      (Primrec.not.to_comp.comp ((comp_polyIsZero E).comp Computable.snd)).to₂
  have hD : Computable (effNormDenom E) := (comp_polyProdList E).comp hdenoms
  have hnums : Computable (effNormNums E) := by
    have hstep : Computable₂ fun (F_in : List ER.Code) (c : ER.Code) =>
        let pq := effectiveRatFunc_parts E c
        cond (polyIsZero E pq.2) (polyZero E)
          (polyMul E pq.1 (polyDivMod E (effNormDenom E F_in) pq.2).1) :=
      Computable.cond
        ((comp_polyIsZero E).comp (Computable.snd.comp
          ((comp_effectiveRatFunc_parts E).comp Computable.snd)))
        (Computable.const (polyZero E))
        ((comp_polyMul E).comp
          (Computable.fst.comp ((comp_effectiveRatFunc_parts E).comp Computable.snd))
          (Computable.fst.comp ((comp_polyDivMod E).comp
            (hD.comp Computable.fst)
            (Computable.snd.comp ((comp_effectiveRatFunc_parts E).comp Computable.snd)))))
    exact (computable_list_map Computable.id hstep).of_eq fun F_in => by
      unfold effNormNums; congr 1; funext c; simp [Bool.cond_eq_ite]
  have hg : Computable (effNormContent E) :=
    computable_list_foldr hnums (Computable.const (polyZero E))
      ((comp_polyGcd E).comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)).to₂
  have hprimNums : Computable fun F_in : List ER.Code =>
      if polyIsZero E (effNormContent E F_in) then effNormNums E F_in
      else (effNormNums E F_in).map fun p => (polyDivMod E p (effNormContent E F_in)).1 :=
    (Computable.cond ((comp_polyIsZero E).comp hg) hnums
      (computable_list_map hnums
        (Computable.fst.comp ((comp_polyDivMod E).comp Computable.snd
          (hg.comp Computable.fst))).to₂)).of_eq fun F_in => by simp [Bool.cond_eq_ite]
  have hF_int : Computable fun F_in : List ER.Code => (effNormalizeInput E F_in).1 :=
    computable_list_map hprimNums
      ((comp_effectiveRatFunc_mk E).comp
        (Computable.pair Computable.snd (Computable.const (polyOne E)))).to₂
  have hf_monic : Computable fun F_in : List ER.Code => (effNormalizeInput E F_in).2.1 :=
    (comp_polyMonicAssociate ER).comp hF_int
  have hγ : Computable fun F_in : List ER.Code =>
      if polyIsZero E (effNormContent E F_in) then ER.one
      else effectiveRatFunc_mk E (effNormDenom E F_in, effNormContent E F_in) :=
    (Computable.cond ((comp_polyIsZero E).comp hg) (Computable.const ER.one)
      ((comp_effectiveRatFunc_mk E).comp (Computable.pair hD hg))).of_eq fun F_in => by
      simp [Bool.cond_eq_ite]
  have hlam : Computable fun F_in : List ER.Code => (effNormalizeInput E F_in).2.2 :=
    (Computable.cond (comp_polyIsZero ER) (Computable.const ER.zero)
      (ER.comp_mul.comp (ER.comp_inv.comp hγ)
        ((Primrec.list_getD ER.zero).to_comp.comp hF_int
          ((comp_polyDeg ER).comp hF_int)))).of_eq fun F_in => by
      simp [effNormalizeInput, ER, Bool.cond_eq_ite]
  exact Computable.pair hF_int (Computable.pair hf_monic hlam)

/-! ### Part (a2)–(a4): Monic Bound, Reduced Norm, and Algorithm 4.1 Central Decomposition -/

/-- Computable quantum-plane reduced norm `Norm(g) ∈ C = K(T)[χ]`. -/
noncomputable def effQPReducedNorm {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : List (effectiveRatFunc E).Code) : List (effectiveCentralBase E hm).Code :=
  effReducedNorm (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (isCyclicFixed_dilationAut hω hm) g

theorem effQPReducedNorm_eq {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : List (effectiveRatFunc E).Code) :
    polyVal (effectiveCentralBase E hm) (effQPReducedNorm E hω hm g) =
      qpReducedNorm hω hm (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) :=
  effReducedNorm_eq (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (isCyclicFixed_dilationAut hω hm) g

theorem comp_effQPReducedNorm {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    @Computable (List (effectiveRatFunc E).Code) (List (effectiveCentralBase E hm).Code)
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (effectiveCentralBase E hm).prim)
      (effQPReducedNorm E hω hm) :=
  comp_effReducedNorm (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (comp_centralBaseToRatFuncCode E hm) (isCyclicFixed_dilationAut hω hm)

/-- Computable quantum-plane monic bound `φ = monicBound g ∈ C = K(T)[χ]`. -/
noncomputable def effQPMonicBound {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : List (effectiveRatFunc E).Code) : List (effectiveCentralBase E hm).Code :=
  effMonicBound (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (isCyclicFixed_dilationAut hω hm) (factorCentralPoly E hm) g

theorem effQPMonicBound_eq {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : List (effectiveRatFunc E).Code}
    (hg : skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g ≠ 0) :
    polyVal (effectiveCentralBase E hm) (effQPMonicBound E hω hm g) =
      monicBound (isCyclicFixed_dilationAut hω hm)
        (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) :=
  effMonicBound_eq (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (isCyclicFixed_dilationAut hω hm) (factorCentralPoly E hm)
    (fun _ hp => factorCentralPoly_spec E hm hp) hg

theorem comp_effQPMonicBound {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    @Computable (List (effectiveRatFunc E).Code) (List (effectiveCentralBase E hm).Code)
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (effectiveCentralBase E hm).prim)
      (effQPMonicBound E hω hm) :=
  comp_effMonicBound (effectiveCentralBase E hm) (effectiveRatFunc E)
    (effectiveDilationAutOverBase E hω hm)
    (centralBaseToRatFuncCode E hm) (centralBaseToRatFuncCode_val E hm)
    (comp_centralBaseToRatFuncCode E hm) (isCyclicFixed_dilationAut hω hm)
    (factorCentralPoly E hm) (comp_factorCentralPoly E hm)

/-- Single right-gcd peel step of Algorithm 4.1 (`main.tex:392–425`). -/
noncomputable def effAlgCentralStep {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (st : List (effectiveRatFunc E).Code × List (List (effectiveRatFunc E).Code)) :
    List (effectiveRatFunc E).Code × List (List (effectiveRatFunc E).Code) :=
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let A := effectiveDilationAutOverBase E hω hm
  let cur := st.1
  let acc := st.2
  if polyDeg ER cur == 0 then (cur, acc)
  else
    let xCode : List ER.Code := [ER.zero, ER.one]
    let qrX := skewRdivRrem ER A cur xCode
    if polyIsZero ER qrX.2 then (qrX.1, xCode :: acc)
    else
      let φ := effQPMonicBound E hω hm cur
      let π := (factorCentralPoly E hm φ).headD (polyOne EC)
      let cEmbed := centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m π
      let g := skewGcrd ER A cur cEmbed
      let q := (skewRdivRrem ER A cur g).1
      (q, g :: acc)

/-- Computable **Algorithm 4.1** (`main.tex:392–425`, Proposition 10.1(a)): rough factorization of a
working monic quantum-plane polynomial `f ∈ K(t)[x; σ]` into central-irreducible pieces via right
gcd computations. -/
noncomputable def effAlgCentral {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (f : List (effectiveRatFunc E).Code) : List (List (effectiveRatFunc E).Code) :=
  let ER := effectiveRatFunc E
  ((List.range (polyDeg ER f)).foldl (fun st _ => effAlgCentralStep E hω hm st) (f, [])).2

private theorem centralStep_peel {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {cur : SkewRing σ} {π : F[X]} (hcurM : IsMonic cur) (hcur_pos : 0 < degX cur)
    (hπM : π.Monic) (hπ_irr : Irreducible π) (hπ_dvd : π ∣ monicBound h cur) :
    let g := gcrd cur (centralEmbed σ m π)
    let q := rdiv cur g
    IsMonic g ∧ IsMonic q ∧ cur = q * g ∧ 0 < degX g ∧ degX q < degX cur ∧
      monicBound h g = π := by
  intro g q
  have hcur0 : cur ≠ 0 := hcurM.ne_zero
  have hgM : IsMonic g := gcrd_isMonic (Or.inl hcur0)
  have hg0 : g ≠ 0 := hgM.ne_zero
  have hgdvd_cur : IsRightDvd g cur := gcrd_isRightDvd_left cur (centralEmbed σ m π)
  have hgdvd_π : IsRightDvd g (centralEmbed σ m π) := gcrd_isRightDvd_right cur (centralEmbed σ m π)
  have hrem0 : rrem cur g = 0 := (rrem_eq_zero_iff_isRightDvd cur hg0).mpr hgdvd_cur
  have hcur_eq : cur = q * g := by
    have := rdiv_mul_add_rrem cur g; rwa [hrem0, add_zero] at this
  have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hcur_eq; exact hcur0 hcur_eq
  have hqM : IsMonic q := by
    rw [isMonic_iff]
    have := congrArg lcX hcur_eq
    rw [hcurM.lcX_eq_one, lcX_mul, hgM.lcX_eq_one, map_one, mul_one] at this
    exact this.symm
  have hdeg_sum : degX cur = degX q + degX g := by rw [hcur_eq, degX_mul hq0 hg0]
  rcases hπ_dvd with ⟨ρ, hρ⟩
  have hφ0 : monicBound h cur ≠ 0 := monicBound_ne_zero h hcur0
  have hρ0 : ρ ≠ 0 := by intro hz; rw [hz, mul_zero] at hρ; exact hφ0 hρ
  have hg_pos : 0 < degX g := by
    by_cases hρu : IsUnit ρ
    · have hassoc : Associated π (monicBound h cur) := ⟨hρu.unit, hρ.symm⟩
      have hπ_eq := Polynomial.eq_of_monic_of_associated hπM (monicBound_monic h hcur0) hassoc
      have hcur_dvd : IsRightDvd cur (centralEmbed σ m π) := hπ_eq ▸ monicBound_isRightDvd h cur
      have hcur_dvd_g : IsRightDvd cur g := isRightDvd_gcrd (isRightDvd_refl cur) hcur_dvd
      rcases isRightDvd_iff.mp hcur_dvd_g with ⟨w, hw⟩
      have hw0 : w ≠ 0 := by intro hz; rw [hz, zero_mul] at hw; exact hg0 hw
      have hd := congrArg degX hw
      rw [degX_mul hw0 hcur0] at hd
      omega
    · have hρ_lt : ρ.natDegree < (monicBound h cur).natDegree := by
        have hπ_pos : 0 < π.natDegree := by
          by_contra h0
          exact hπ_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hπ_irr.ne_zero, show π.natDegree = 0 by omega]
                rfl))
        rw [hρ, Polynomial.natDegree_mul hπ_irr.ne_zero hρ0]; omega
      by_contra h0
      have hg1 : g = 1 := eq_one_of_isMonic_of_degX_eq_zero hgM (by omega)
      rcases exists_leftBezout cur (centralEmbed σ m π) with ⟨a, b, hab⟩
      change a * cur + b * centralEmbed σ m π = g at hab
      rw [hg1] at hab
      rcases isRightDvd_iff.mp (monicBound_isRightDvd h cur) with ⟨w, hw⟩
      have hcent_ρ := Subring.mem_center_iff.mp (centralEmbed_mem_center h ρ)
      have hρ_mul : IsRightDvd cur (centralEmbed σ m ρ) := by
        refine isRightDvd_iff.mpr ⟨centralEmbed σ m ρ * a + b * w, ?_⟩
        calc centralEmbed σ m ρ = centralEmbed σ m ρ * 1 := (mul_one _).symm
          _ = centralEmbed σ m ρ * (a * cur + b * centralEmbed σ m π) := by rw [← hab]
          _ = centralEmbed σ m ρ * a * cur +
                b * (centralEmbed σ m π * centralEmbed σ m ρ) := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, ← hcent_ρ b, mul_assoc b,
                ← map_mul, mul_comm ρ π, map_mul]
          _ = centralEmbed σ m ρ * a * cur + b * (w * cur) := by rw [← map_mul, ← hρ, hw]
          _ = (centralEmbed σ m ρ * a + b * w) * cur := by rw [add_mul, mul_assoc, mul_assoc]
      have hle := Polynomial.natDegree_le_of_dvd
        (monicBound_dvd_of_central_isRightDvd h hcur0 hρ_mul) hρ0
      omega
  have hg_bound : monicBound h g = π := by
    have hdvd : monicBound h g ∣ π := monicBound_dvd_of_central_isRightDvd h hg0 hgdvd_π
    have hnu : ¬ IsUnit (monicBound h g) := by
      intro hgu
      have h1 := Polynomial.eq_of_monic_of_associated (monicBound_monic h hg0) Polynomial.monic_one
        (associated_one_iff_isUnit.mpr hgu)
      have := (monicBound_eq_one_iff h hg0).mp h1
      omega
    rcases hdvd with ⟨r, hr⟩
    rcases hπ_irr.isUnit_or_isUnit hr with hgu | hru
    · exact absurd hgu hnu
    · exact Polynomial.eq_of_monic_of_associated (monicBound_monic h hg0) hπM
        ⟨hru.unit, by rw [hr]; rfl⟩
  exact ⟨hgM, hqM, hcur_eq, hg_pos, by omega, hg_bound⟩

private theorem skewVal_xCode {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) (σ : L ≃ₐ[F] L) :
    skewVal E σ [E.zero, E.one] = (OreExtension.X : SkewRing σ) := by
  rw [skewVal_cons, skewVal_cons, skewVal_nil, zero_mul, add_zero, E.val_zero, E.val_one,
    map_zero, OreExtension.C_one, zero_add, one_mul]

theorem effAlgCentral_spec {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {f : List (effectiveRatFunc E).Code}
    (hf : IsMonic (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) f)) :
    let ER := effectiveRatFunc E
    let σ := dilationAutOverBase hω hm
    let hs := effAlgCentral E hω hm f
    (hs.map (skewVal ER σ)).prod = skewVal ER σ f ∧
    ∀ g ∈ hs,
      skewVal ER σ g = (OreExtension.X : QuantumPlaneRing K hω hm) ∨
        (IsMonic (skewVal ER σ g) ∧
          Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g)) ∧
          monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g) ≠ Polynomial.X) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let σ := dilationAutOverBase hω hm
  let A := effectiveDilationAutOverBase E hω hm
  let hcyc := isCyclicFixed_dilationAut hω hm
  let Inv : List ER.Code × List (List ER.Code) → Prop := fun st =>
    IsMonic (skewVal ER σ st.1) ∧
    skewVal ER σ st.1 * (st.2.map (skewVal ER σ)).prod = skewVal ER σ f ∧
    ∀ g ∈ st.2,
      skewVal ER σ g = (OreExtension.X : QuantumPlaneRing K hω hm) ∨
        (IsMonic (skewVal ER σ g) ∧
          Irreducible (monicBound hcyc (skewVal ER σ g)) ∧
          monicBound hcyc (skewVal ER σ g) ≠ Polynomial.X)
  have hstep : ∀ st, Inv st → Inv (effAlgCentralStep E hω hm st) ∧
      degX (skewVal ER σ (effAlgCentralStep E hω hm st).1) ≤ degX (skewVal ER σ st.1) - 1 := by
    rintro ⟨cur, acc⟩ ⟨hcurM, hprod, hall⟩
    dsimp only [Inv] at hcurM hprod hall ⊢
    dsimp only [effAlgCentralStep]
    split_ifs with hd0 hXr
    · have hdeg0 : degX (skewVal ER σ cur) = 0 := by
        rw [← polyDeg_eq_skewDegX (σ := σ)]; exact beq_iff_eq.mp hd0
      refine ⟨⟨hcurM, hprod, hall⟩, ?_⟩
      change degX (skewVal ER σ cur) ≤ degX (skewVal ER σ cur) - 1
      omega
    · set xCode : List ER.Code := [ER.zero, ER.one]
      have hxVal : skewVal ER σ xCode = OreExtension.X := skewVal_xCode ER σ
      have hxNe0 : skewVal ER σ xCode ≠ 0 := hxVal ▸ isMonic_X.ne_zero
      have hrem0 : rrem (skewVal ER σ cur) OreExtension.X = 0 := by
        have := (polyIsZero_iff_skewZero (σ := σ) _).mp hXr
        rwa [(skewRdivRrem_eq A hxNe0).2, hxVal] at this
      have hq_val : skewVal ER σ (skewRdivRrem ER A cur xCode).1 =
          rdiv (skewVal ER σ cur) OreExtension.X := by
        rw [(skewRdivRrem_eq A hxNe0).1, hxVal]
      have hcur_eq : skewVal ER σ cur =
          rdiv (skewVal ER σ cur) OreExtension.X * OreExtension.X := by
        have := rdiv_mul_add_rrem (skewVal ER σ cur) OreExtension.X
        rwa [hrem0, add_zero] at this
      have hq0 : rdiv (skewVal ER σ cur) OreExtension.X ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hcur_eq; exact hcurM.ne_zero hcur_eq
      have hqM : IsMonic (rdiv (skewVal ER σ cur) OreExtension.X) := by
        rw [isMonic_iff]
        have := congrArg lcX hcur_eq
        rw [hcurM.lcX_eq_one, lcX_mul, isMonic_X.lcX_eq_one, map_one, mul_one] at this
        exact this.symm
      have hq_deg : degX (rdiv (skewVal ER σ cur) OreExtension.X) + 1 =
          degX (skewVal ER σ cur) := by
        have := congrArg degX hcur_eq
        rw [degX_mul hq0 isMonic_X.ne_zero, degX_X] at this
        exact this.symm
      refine ⟨⟨hq_val ▸ hqM, ?_, fun g hg => ?_⟩, by rw [hq_val]; omega⟩
      · rw [List.map_cons, List.prod_cons, ← mul_assoc, hq_val, hxVal, ← hcur_eq, hprod]
      · rcases List.mem_cons.mp hg with rfl | hgt
        · exact Or.inl hxVal
        · exact hall g hgt
    · have hdeg_pos : 0 < degX (skewVal ER σ cur) := by
        rw [← polyDeg_eq_skewDegX (σ := σ)]
        have : polyDeg ER cur ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
        omega
      set xCode : List ER.Code := [ER.zero, ER.one]
      have hxVal : skewVal ER σ xCode = OreExtension.X := skewVal_xCode ER σ
      have hxNe0 : skewVal ER σ xCode ≠ 0 := hxVal ▸ isMonic_X.ne_zero
      have hnotX : ¬ IsRightDvd (OreExtension.X : QuantumPlaneRing K hω hm) (skewVal ER σ cur) := by
        intro hdvd
        apply hXr
        rw [polyIsZero_iff_skewZero (σ := σ), (skewRdivRrem_eq A hxNe0).2, hxVal,
          rrem_eq_zero_iff_isRightDvd _ isMonic_X.ne_zero]
        exact hdvd
      set φ := effQPMonicBound E hω hm cur
      have hφ_val : polyVal EC φ = monicBound hcyc (skewVal ER σ cur) :=
        effQPMonicBound_eq E hω hm hcurM.ne_zero
      have hφ_ne0 : polyVal EC φ ≠ 0 := hφ_val ▸ monicBound_ne_zero hcyc hcurM.ne_zero
      obtain ⟨hfs_all, hfs_prod⟩ := factorCentralPoly_spec E hm hφ_ne0
      have hfs_ne : factorCentralPoly E hm φ ≠ [] := by
        intro hempty
        rw [hempty, List.map_nil, List.prod_nil, mul_one, hφ_val,
          (monicBound_monic hcyc hcurM.ne_zero).leadingCoeff, map_one] at hfs_prod
        have := (monicBound_eq_one_iff hcyc hcurM.ne_zero).mp hfs_prod.symm
        omega
      set π := (factorCentralPoly E hm φ).headD (polyOne EC)
      have hπ_mem : π ∈ factorCentralPoly E hm φ := by
        cases h : factorCentralPoly E hm φ with
        | nil => exact absurd h hfs_ne
        | cons a t => simp [π, h]
      obtain ⟨hπM, hπ_irr⟩ := hfs_all π hπ_mem
      have hπ_dvd : polyVal EC π ∣ monicBound hcyc (skewVal ER σ cur) := by
        rw [← hφ_val, ← hfs_prod]
        exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨π, hπ_mem, rfl⟩)) _
      have hπ_ne_X : polyVal EC π ≠ Polynomial.X := by
        have hndvdX : ¬ Polynomial.X ∣ monicBound hcyc (skewVal ER σ cur) :=
          not_X_dvd_monicBound_of_not_isRightDvd_X hcyc hcurM.ne_zero hnotX
        exact (not_X_dvd_iff_ne_X_of_monic_irreducible hπM hπ_irr).mp fun hX =>
          hndvdX (hX.trans hπ_dvd)
      set cEmbed := centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m π
      have hcEmbed_val : skewVal ER σ cEmbed = centralEmbed σ m (polyVal EC π) :=
        skewVal_centralEmbedCode hm EC ER (centralBaseToRatFuncCode E hm)
          (centralBaseToRatFuncCode_val E hm) π
      set g := skewGcrd ER A cur cEmbed
      have hg_val : skewVal ER σ g = gcrd (skewVal ER σ cur) (centralEmbed σ m (polyVal EC π)) := by
        rw [skewGcrd_eq A, hcEmbed_val]
      obtain ⟨hgM, hqM, hcur_eq, _, hq_lt, hg_bound⟩ :=
        centralStep_peel hcyc hcurM hdeg_pos hπM hπ_irr hπ_dvd
      have hq_val : skewVal ER σ (skewRdivRrem ER A cur g).1 =
          rdiv (skewVal ER σ cur) (skewVal ER σ g) :=
        (skewRdivRrem_eq A (hg_val ▸ hgM.ne_zero)).1
      have hbg : monicBound hcyc (skewVal ER σ g) = polyVal EC π := by
        rw [hg_val]; exact hg_bound
      have hq_lt' : degX (skewVal ER σ (skewRdivRrem ER A cur g).1) < degX (skewVal ER σ cur) := by
        rw [hq_val, hg_val]; exact hq_lt
      refine ⟨⟨by rw [hq_val, hg_val]; exact hqM, ?_, fun h_el hh_el => ?_⟩, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← mul_assoc, hq_val, hg_val, ← hcur_eq, hprod]
      · rcases List.mem_cons.mp hh_el with rfl | hgt
        · exact Or.inr ⟨hg_val ▸ hgM, hbg ▸ hπ_irr, hbg ▸ hπ_ne_X⟩
        · exact hall h_el hgt
      · change degX (skewVal ER σ (skewRdivRrem ER A cur g).1) ≤ degX (skewVal ER σ cur) - 1
        omega
  have hiter : ∀ (n : ℕ) (st : List ER.Code × List (List ER.Code)), Inv st →
      let st' := (List.range n).foldl (fun s _ => effAlgCentralStep E hω hm s) st
      Inv st' ∧ degX (skewVal ER σ st'.1) ≤ degX (skewVal ER σ st.1) - n := by
    intro n
    induction n with
    | zero => intro st hst; simpa using hst
    | succ n ih =>
      intro st hst
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hinv_n, hdeg_n⟩ := ih st hst
      obtain ⟨hinv_s, hdeg_s⟩ := hstep _ hinv_n
      exact ⟨hinv_s, by omega⟩
  have hinit : Inv (f, []) := ⟨hf, by simp, fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨⟨hcurM_end, hprod_end, hall_end⟩, hdeg_end⟩ := hiter (polyDeg ER f) (f, []) hinit
  have hdeg0 : degX (skewVal ER σ ((List.range (polyDeg ER f)).foldl
      (fun s _ => effAlgCentralStep E hω hm s) (f, [])).1) = 0 := by
    dsimp only at hdeg_end
    have hpf : polyDeg ER f = degX (skewVal ER σ f) := polyDeg_eq_skewDegX (σ := σ) f
    omega
  have hcur1 : skewVal ER σ ((List.range (polyDeg ER f)).foldl
      (fun s _ => effAlgCentralStep E hω hm s) (f, [])).1 = 1 :=
    eq_one_of_isMonic_of_degX_eq_zero hcurM_end hdeg0
  rw [hcur1, one_mul] at hprod_end
  exact ⟨hprod_end, hall_end⟩

theorem comp_effAlgCentral {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    @Computable (List (effectiveRatFunc E).Code) (List (List (effectiveRatFunc E).Code))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (@Primcodable.list _ (effectiveRatFunc E).prim))
      (effAlgCentral E hω hm) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let A := effectiveDilationAutOverBase E hω hm
  let _ : Primcodable ER.Code := ER.prim
  let _ : Primcodable EC.Code := EC.prim
  let St := List ER.Code × List (List ER.Code)
  have hheadD : Computable fun l : List (List EC.Code) => l.headD (polyOne EC) :=
    (Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const (polyOne EC))
      Computable.snd.to₂).of_eq fun l => by cases l <;> rfl
  have hstep : Computable (effAlgCentralStep E hω hm) := by
    let xCode : List ER.Code := [ER.zero, ER.one]
    have hcur : Computable fun st : St => st.1 := Computable.fst
    have hacc : Computable fun st : St => st.2 := Computable.snd
    have hqrX : Computable fun st : St => skewRdivRrem ER A st.1 xCode :=
      (comp_skewRdivRrem A).comp hcur (Computable.const xCode)
    have hπ : Computable fun st : St =>
        (factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC) :=
      hheadD.comp ((comp_factorCentralPoly E hm).comp ((comp_effQPMonicBound E hω hm).comp hcur))
    have hcEmbed : Computable fun st : St =>
        centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m
          ((factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC)) :=
      (comp_centralEmbedCode EC ER (centralBaseToRatFuncCode E hm)
        (comp_centralBaseToRatFuncCode E hm) m).comp hπ
    have hg : Computable fun st : St => skewGcrd ER A st.1
        (centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m
          ((factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC))) :=
      (comp_skewGcrd A).comp hcur hcEmbed
    have hq : Computable fun st : St =>
        (skewRdivRrem ER A st.1
          (skewGcrd ER A st.1
            (centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m
              ((factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC))))).1 :=
      Computable.fst.comp ((comp_skewRdivRrem A).comp hcur hg)
    have hbranch2 : Computable fun st : St =>
        cond (polyIsZero ER (skewRdivRrem ER A st.1 xCode).2)
          ((skewRdivRrem ER A st.1 xCode).1, xCode :: st.2)
          ((skewRdivRrem ER A st.1 (skewGcrd ER A st.1
              (centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m
                ((factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC))))).1,
            skewGcrd ER A st.1
              (centralEmbedCode EC ER (centralBaseToRatFuncCode E hm) m
                ((factorCentralPoly E hm (effQPMonicBound E hω hm st.1)).headD (polyOne EC))) ::
              st.2) :=
      Computable.cond ((comp_polyIsZero ER).comp (Computable.snd.comp hqrX))
        (Computable.pair (Computable.fst.comp hqrX)
          (Primrec.list_cons.to_comp.comp (Computable.const xCode) hacc))
        (Computable.pair hq (Primrec.list_cons.to_comp.comp hg hacc))
    exact (Computable.cond
      (Primrec.beq.to_comp.comp ((comp_polyDeg ER).comp hcur) (Computable.const 0))
      Computable.id hbranch2).of_eq fun st => by
      simp [effAlgCentralStep, ER, EC, A, xCode, Bool.cond_eq_ite]
  exact Computable.snd.comp (computable_list_foldl
    (Primrec.list_range.to_comp.comp (comp_polyDeg ER))
    (Computable.pair Computable.id (Computable.const ([] : List (List ER.Code))))
    (hstep.comp (Computable.fst.comp Computable.snd)).to₂)

/-! ### Part (b): Maximal-Bound-Degree Test and Reduced-Norm Prefilter -/

/-- Computable maximal-bound-degree irreducibility test (**Corollary 3.2**, Proposition 10.1(b)):
checks `g` is monic, its monic bound `φ` is irreducible with `φ ≠ χ`, and
`deg_x(φ) = m * deg_χ(φ) = m * deg_x(g)`. -/
noncomputable def effMaxDegTest {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : List (effectiveRatFunc E).Code) : Bool :=
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let φ := effQPMonicBound E hω hm g
  polyIsMonic ER g && isIrredCentralPoly E hm φ && !(polyEqb EC φ (polyX EC)) &&
    (m * polyDeg EC φ == m * polyDeg ER g)

theorem effMaxDegTest_sound {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : List (effectiveRatFunc E).Code} (h : effMaxDegTest E hω hm g = true) :
    Irreducible (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let σ := dilationAutOverBase hω hm
  unfold effMaxDegTest at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    polyIsMonic_iff_skewMonic (σ := σ), isIrredCentralPoly_iff] at h
  rcases h with ⟨⟨⟨hgM, hφ_irr⟩, hφ_neX_b⟩, hdeg⟩
  have hφ_eq : polyVal EC (effQPMonicBound E hω hm g) =
      monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g) :=
    effQPMonicBound_eq E hω hm hgM.ne_zero
  have hφ_ne_X : monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g) ≠ Polynomial.X := by
    intro heq
    have htrue : polyEqb EC (effQPMonicBound E hω hm g) (polyX EC) = true :=
      (polyEqb_iff EC _ _).mpr (by rw [hφ_eq, polyVal_X, heq])
    exact Bool.false_ne_true (hφ_neX_b.symm.trans htrue)
  rw [polyDeg_eq_natDegree, polyDeg_eq_skewDegX (σ := σ), hφ_eq] at hdeg
  have hdeg_embed : degX (qpCentralEmbed hω hm
      (monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g))) =
      m * degX (skewVal ER σ g) := by
    rw [degX_centralEmbed hm]
    exact hdeg
  exact cor_maxdeg hω hm hgM rfl (hφ_eq ▸ hφ_irr) hφ_ne_X hdeg_embed

theorem comp_effMaxDegTest {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    @Computable (List (effectiveRatFunc E).Code) Bool
      (@Primcodable.list _ (effectiveRatFunc E).prim) _ (effMaxDegTest E hω hm) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let _ : Primcodable ER.Code := ER.prim
  let _ : Primcodable EC.Code := EC.prim
  have hφ := comp_effQPMonicBound E hω hm
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (comp_polyIsMonic ER)
        ((comp_isIrredCentralPoly E hm).comp hφ))
      (Primrec.not.to_comp.comp
        ((comp_polyEqb EC).comp hφ (Computable.const (polyX EC)))))
    (Primrec.beq.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const m) ((comp_polyDeg EC).comp hφ))
      (Primrec.nat_mul.to_comp.comp (Computable.const m) (comp_polyDeg ER)))

/-- Computable norm-based irreducibility test (**Proposition 4.3**, Proposition 10.1(b)):
checks `g` is monic and the monic associate of `Norm(g)` is irreducible in `C = K(T)[χ]`. -/
noncomputable def effNormPrefilter {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : List (effectiveRatFunc E).Code) : Bool :=
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  polyIsMonic ER g && isIrredCentralPoly E hm (polyMonicAssociate EC (effQPReducedNorm E hω hm g))

theorem effNormPrefilter_sound {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : List (effectiveRatFunc E).Code} (h : effNormPrefilter E hω hm g = true) :
    Irreducible (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let σ := dilationAutOverBase hω hm
  unfold effNormPrefilter at h
  simp only [Bool.and_eq_true, polyIsMonic_iff_skewMonic (σ := σ), isIrredCentralPoly_iff] at h
  rcases h with ⟨hgM, hirr⟩
  have hN_eq : polyVal EC (effQPReducedNorm E hω hm g) = qpReducedNorm hω hm (skewVal ER σ g) :=
    effQPReducedNorm_eq E hω hm g
  have hN_ne0 : polyVal EC (effQPReducedNorm E hω hm g) ≠ 0 :=
    hN_eq ▸ reducedNorm_ne_zero (isCyclicFixed_dilationAut hω hm) hgM.ne_zero
  obtain ⟨hMA_eq, hMA_M⟩ := polyVal_monicAssociate EC hN_ne0
  have hassoc : Associated (polyVal EC (polyMonicAssociate EC (effQPReducedNorm E hω hm g)))
      (commMonicAssociate (qpReducedNorm hω hm (skewVal ER σ g))) := by
    have h1 : Associated (polyVal EC (polyMonicAssociate EC (effQPReducedNorm E hω hm g)))
        (polyVal EC (effQPReducedNorm E hω hm g)) := by
      refine ⟨(Units.mk0 (polyVal EC (effQPReducedNorm E hω hm g)).leadingCoeff
        (Polynomial.leadingCoeff_ne_zero.mpr hN_ne0)).map Polynomial.C.toMonoidHom, ?_⟩
      change polyVal EC (polyMonicAssociate EC (effQPReducedNorm E hω hm g)) *
        Polynomial.C (polyVal EC (effQPReducedNorm E hω hm g)).leadingCoeff = _
      rw [hMA_eq, mul_comm, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hN_ne0), map_one, one_mul]
    exact (hN_eq ▸ h1).trans (associated_commMonicAssociate (hN_eq ▸ hN_ne0))
  have hEqMA : polyVal EC (polyMonicAssociate EC (effQPReducedNorm E hω hm g)) =
      commMonicAssociate (qpReducedNorm hω hm (skewVal ER σ g)) :=
    Polynomial.eq_of_monic_of_associated hMA_M (commMonicAssociate_monic (hN_eq ▸ hN_ne0)) hassoc
  exact prop_normprefilter hω hm hgM (hEqMA ▸ hirr)

theorem comp_effNormPrefilter {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    @Computable (List (effectiveRatFunc E).Code) Bool
      (@Primcodable.list _ (effectiveRatFunc E).prim) _ (effNormPrefilter E hω hm) := by
  let ER := effectiveRatFunc E
  let EC := effectiveCentralBase E hm
  let _ : Primcodable ER.Code := ER.prim
  let _ : Primcodable EC.Code := EC.prim
  exact Primrec.and.to_comp.comp (comp_polyIsMonic ER)
    ((comp_isIrredCentralPoly E hm).comp
      ((comp_polyMonicAssociate EC).comp (comp_effQPReducedNorm E hω hm)))

end EffectiveQuantumPlaneCore

end

end Papers.arxiv_2607_02751
