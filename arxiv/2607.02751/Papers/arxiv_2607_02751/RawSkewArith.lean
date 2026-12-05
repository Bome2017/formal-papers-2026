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

public import Papers.arxiv_2607_02751.EffectiveQBarCert
public import Papers.arxiv_2607_02751.QuantumPlane

/-!
# Zero-Inversion Raw Rational-Function and Skew-Polynomial Arithmetic over `ℚ[Y]/(P)`

Concrete non-dependent fraction-pair representations for rational functions in `(ℚ[Y]/(P))(t)`,
central polynomials in `(ℚ[Y]/(P))(T)[χ]`, and skew polynomials in `(ℚ[Y]/(P))(t)[x; σ]`
parameterized uniformly by `P : RawAlgElem`. All operations (addition, multiplication, dilation,
central embedding, equality, monicity, and field-extension base change) use zero field inversions
in `ℚ[Y]/(P)`.

## Main definitions

- `RawAlgRatFunc`, `RawAlgSkew`, `RawAlgCentral`: non-dependent code types.
- `rawRfValid`, `rawRfAdd`, `rawRfMul`, `rawRfEqb`, `rawRfDilate`: rational-function operations.
- `rawSkewValid`, `rawSkewAdd`, `rawSkewScale`, `rawSkewMulXPow`, `rawSkewMul`, `rawSkewProd`,
  `rawSkewEqb`, `rawSkewIsMonicOfDeg`, `rawSkewIsX`, `rawExpandPoly`, `rawCentralEmbed`,
  `rawSkewMapElem`: skew-polynomial and central-embedding operations.

## Main results

- Semantic valuation lemmas (`rawRfVal_*`, `rawSkewVal_*`, `rawCentralVal_*`,
  `rawSkewVal_centralEmbed`, `rawSkewVal_mapElem`).
- Uniform Turing computability (`comp_rawRf*`, `comp_rawSkew*`, `comp_rawCentralEmbed`).
-/

namespace Papers.arxiv_2607_02751

public section

section RawSkewArithmetic

open Polynomial TauCeti

/-- Rational function `(num, den)` in `(ℚ[Y]/(P))(t)` or `(ℚ[Y]/(P))(T)`. -/
abbrev RawAlgRatFunc := RawAlgPoly × RawAlgPoly

/-- Skew polynomial in `(ℚ[Y]/(P))(t)[x; σ]` (right-Horner list of rational-function coeffs). -/
abbrev RawAlgSkew := List RawAlgRatFunc

/-- Central polynomial in `(ℚ[Y]/(P))(T)[χ]`. -/
abbrev RawAlgCentral := List RawAlgRatFunc

/-- Zero rational function `(0, 1)`. -/
noncomputable def rawRfZero : RawAlgRatFunc := ([], rawPolyOne)

/-- Unit rational function `(1, 1)`. -/
noncomputable def rawRfOne : RawAlgRatFunc := (rawPolyOne, rawPolyOne)

/-- Check that a rational-function code has nonzero denominator in `(ℚ[Y]/(P))[u]`. -/
noncomputable def rawRfValid (P : RawAlgElem) (r : RawAlgRatFunc) : Bool :=
  !(rawPolyIsZero P r.2)

/-- Addition of fraction pairs `(n₁, d₁) + (n₂, d₂) = (n₁ d₂ + n₂ d₁, d₁ d₂)`. -/
noncomputable def rawRfAdd (P : RawAlgElem) (r₁ r₂ : RawAlgRatFunc) : RawAlgRatFunc :=
  (rawPolyAdd P (rawPolyMul P r₁.1 r₂.2) (rawPolyMul P r₂.1 r₁.2), rawPolyMul P r₁.2 r₂.2)

/-- Multiplication of fraction pairs `(n₁, d₁) * (n₂, d₂) = (n₁ n₂, d₁ d₂)`. -/
noncomputable def rawRfMul (P : RawAlgElem) (r₁ r₂ : RawAlgRatFunc) : RawAlgRatFunc :=
  (rawPolyMul P r₁.1 r₂.1, rawPolyMul P r₁.2 r₂.2)

/-- Equality test of valid fraction pairs (checks nonzero denominators and cross-multiplication). -/
noncomputable def rawRfEqb (P : RawAlgElem) (r₁ r₂ : RawAlgRatFunc) : Bool :=
  rawRfValid P r₁ && rawRfValid P r₂ &&
    rawPolyEqb P (rawPolyMul P r₁.1 r₂.2) (rawPolyMul P r₂.1 r₁.2)

/-- Dilation `(n(ω t), d(ω t))` of a fraction pair. -/
noncomputable def rawRfDilate (P ω : RawAlgElem) (r : RawAlgRatFunc) : RawAlgRatFunc :=
  (rawPolyDilate P ω r.1, rawPolyDilate P ω r.2)

/-- Check that every coefficient of a raw skew/central polynomial has nonzero denominator. -/
noncomputable def rawSkewValid (P : RawAlgElem) (f : RawAlgSkew) : Bool :=
  f.all (rawRfValid P)

/-- Addition of raw skew polynomials. -/
noncomputable def rawSkewAdd (P : RawAlgElem) (f g : RawAlgSkew) : RawAlgSkew :=
  (List.range (max f.length g.length)).map fun i =>
    rawRfAdd P (f.getD i rawRfZero) (g.getD i rawRfZero)

/-- Left scalar multiplication `C c * f` in raw skew polynomials. -/
noncomputable def rawSkewScale (P : RawAlgElem) (c : RawAlgRatFunc) (f : RawAlgSkew) : RawAlgSkew :=
  f.map (rawRfMul P c)

/-- Left multiplication by `x^i`: `x^i * (∑ c_j x^j) = ∑ σ^i(c_j) x^{i+j}` using `ω^i`. -/
noncomputable def rawSkewMulXPow (P ω : RawAlgElem) (i : ℕ) (g : RawAlgSkew) : RawAlgSkew :=
  (List.range i).map (fun _ => rawRfZero) ++ g.map (rawRfDilate P (rawAlgPow P ω i))

/-- Raw skew multiplication `f * g = ∑_i C(f_i) * (x^i * g)`. -/
noncomputable def rawSkewMul (P ω : RawAlgElem) (f g : RawAlgSkew) : RawAlgSkew :=
  (List.range f.length).foldr
    (fun i acc =>
      rawSkewAdd P (rawSkewScale P (f.getD i rawRfZero) (rawSkewMulXPow P ω i g)) acc)
    []

/-- Product of a list of raw skew polynomials. -/
noncomputable def rawSkewProd (P ω : RawAlgElem) (hs : List RawAlgSkew) : RawAlgSkew :=
  hs.foldr (rawSkewMul P ω) [rawRfOne]

/-- Equality test of valid raw skew polynomials. -/
noncomputable def rawSkewEqb (P : RawAlgElem) (f g : RawAlgSkew) : Bool :=
  rawSkewValid P f && rawSkewValid P g &&
    (List.range (max f.length g.length)).all fun i =>
      rawRfEqb P (f.getD i rawRfZero) (g.getD i rawRfZero)

/-- Check that `f` is valid and monic of exact degree `d`. -/
noncomputable def rawSkewIsMonicOfDeg (P : RawAlgElem) (f : RawAlgSkew) (d : ℕ) : Bool :=
  rawSkewValid P f &&
    rawRfEqb P (f.getD d rawRfZero) rawRfOne &&
    (List.range f.length).all fun j =>
      if j ≤ d then true else rawPolyIsZero P (f.getD j rawRfZero).1

/-- Check that `f` is valid and equal to `x`. -/
noncomputable def rawSkewIsX (P : RawAlgElem) (f : RawAlgSkew) : Bool :=
  rawSkewValid P f &&
    rawPolyIsZero P (f.getD 0 rawRfZero).1 &&
    rawRfEqb P (f.getD 1 rawRfZero) rawRfOne &&
    (List.range f.length).all fun j =>
      if j ≤ 1 then true else rawPolyIsZero P (f.getD j rawRfZero).1

/-- Expand `p(T) ↦ p(t^m)` in `(ℚ[Y]/(P))[t]` by inserting `m - 1` zeros between coefficients. -/
def rawExpandPoly (m : ℕ) (p : RawAlgPoly) : RawAlgPoly :=
  p.flatMap fun c => c :: (List.range (m - 1)).map (fun _ => rawAlgZero)

/-- Embed `π ∈ (ℚ[Y]/(P))(T)[χ]` into `(ℚ[Y]/(P))(t)[x; σ]` via `T ↦ t^m`, `χ ↦ x^m`. -/
noncomputable def rawCentralEmbed (m : ℕ) (π : RawAlgCentral) : RawAlgSkew :=
  π.flatMap fun rf =>
    (rawExpandPoly m rf.1, rawExpandPoly m rf.2) :: (List.range (m - 1)).map (fun _ => rawRfZero)

/-- Map a raw polynomial from `ℚ[Y]/(P₀)` to `ℚ[Y]/(P)` via `root(P₀) ↦ emb_y`. -/
noncomputable def rawPolyMapElem (P emb_y : RawAlgElem) (p : RawAlgPoly) : RawAlgPoly :=
  p.map fun a => rawAlgEvalRatPoly P a emb_y

/-- Map a raw rational function from `ℚ[Y]/(P₀)` to `ℚ[Y]/(P)`. -/
noncomputable def rawRfMapElem (P emb_y : RawAlgElem) (r : RawAlgRatFunc) : RawAlgRatFunc :=
  (rawPolyMapElem P emb_y r.1, rawPolyMapElem P emb_y r.2)

/-- Map a raw skew polynomial from `ℚ[Y]/(P₀)` to `ℚ[Y]/(P)`. -/
noncomputable def rawSkewMapElem (P emb_y : RawAlgElem) (f : RawAlgSkew) : RawAlgSkew :=
  f.map (rawRfMapElem P emb_y)

/-! ### Semantic Evaluation and Correctness Lemmas -/

/-- Semantic evaluation of a raw fraction pair into `RatFunc k`. -/
noncomputable def rawRfVal {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (r : RawAlgRatFunc) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (rawPolyVal ι r.1) / algebraMap k[X] (RatFunc k) (rawPolyVal ι r.2)

theorem rawRfVal_eq {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (r : RawAlgRatFunc) :
    rawRfVal ι r =
      algebraMap k[X] (RatFunc k) (rawPolyVal ι r.1) /
        algebraMap k[X] (RatFunc k) (rawPolyVal ι r.2) := by
  rfl

theorem rawRfZero_eq : rawRfZero = ([], rawPolyOne) := by rfl

theorem rawSkewValid_iff (P : RawAlgElem) (f : RawAlgSkew) :
    rawSkewValid P f = true ↔ ∀ r ∈ f, rawRfValid P r = true := by
  rw [rawSkewValid, List.all_eq_true]

theorem rawPolyMapElem_eq (P emb_y : RawAlgElem) (p : RawAlgPoly) :
    rawPolyMapElem P emb_y p = p.map (fun a => rawAlgEvalRatPoly P a emb_y) := by rfl

theorem rawRfMapElem_eq (P emb_y : RawAlgElem) (r : RawAlgRatFunc) :
    rawRfMapElem P emb_y r = (rawPolyMapElem P emb_y r.1, rawPolyMapElem P emb_y r.2) := by rfl

theorem rawSkewMapElem_eq (P emb_y : RawAlgElem) (f : RawAlgSkew) :
    rawSkewMapElem P emb_y f = f.map (rawRfMapElem P emb_y) := by rfl

/-- Semantic evaluation of a raw skew polynomial into `QuantumPlaneRing k hω hm`. -/
noncomputable def rawSkewVal {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (f : RawAlgSkew) : QuantumPlaneRing k hω hm :=
  f.foldr (fun c acc => OreExtension.C (rawRfVal ι c) + acc * OreExtension.X) 0

/-- Semantic evaluation of a raw central polynomial into `QuantumPlaneCenter k m`. -/
noncomputable def rawCentralVal {k : Type*} [Field k] [Algebra ℚ k] {m : ℕ} (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (π : RawAlgCentral) : QuantumPlaneCenter k m :=
  π.foldr
    (fun c acc => Polynomial.C (centralBaseEquivRatFunc k hm (rawRfVal ι c)) + acc * Polynomial.X) 0

theorem rawRfValid_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (r : RawAlgRatFunc) :
    rawRfValid P r = true ↔ rawPolyVal ι r.2 ≠ 0 := by
  rw [rawRfValid, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rawPolyIsZero_iff hP ι]

theorem rawRfVal_zero {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawRfVal ι rawRfZero = 0 := by
  simp [rawRfVal, rawRfZero, rawPolyVal_nil, rawPolyVal_one]

theorem rawRfVal_one {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawRfVal ι rawRfOne = 1 := by
  simp [rawRfVal, rawRfOne, rawPolyVal_one]

theorem rawRfValid_zero {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawRfValid P rawRfZero = true := by
  rw [rawRfValid_iff hP ι, rawRfZero, rawPolyVal_one]
  exact one_ne_zero

theorem rawRfValid_one {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawRfValid P rawRfOne = true := by
  rw [rawRfValid_iff hP ι, rawRfOne, rawPolyVal_one]
  exact one_ne_zero

theorem rawRfVal_add {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {r₁ r₂ : RawAlgRatFunc}
    (h₁ : rawRfValid P r₁ = true) (h₂ : rawRfValid P r₂ = true) :
    rawRfValid P (rawRfAdd P r₁ r₂) = true ∧
      rawRfVal ι (rawRfAdd P r₁ r₂) = rawRfVal ι r₁ + rawRfVal ι r₂ := by
  have hd₁ : rawPolyVal ι r₁.2 ≠ 0 := (rawRfValid_iff hP ι r₁).mp h₁
  have hd₂ : rawPolyVal ι r₂.2 ≠ 0 := (rawRfValid_iff hP ι r₂).mp h₂
  have h1 : algebraMap k[X] (RatFunc k) (rawPolyVal ι r₁.2) ≠ 0 := RatFunc.algebraMap_ne_zero hd₁
  have h2 : algebraMap k[X] (RatFunc k) (rawPolyVal ι r₂.2) ≠ 0 := RatFunc.algebraMap_ne_zero hd₂
  refine ⟨?_, ?_⟩
  · rw [rawRfValid_iff hP ι, rawRfAdd, rawPolyVal_mul hP.ne_zero]
    exact mul_ne_zero hd₁ hd₂
  · simp only [rawRfVal, rawRfAdd, rawPolyVal_add hP.ne_zero, rawPolyVal_mul hP.ne_zero,
      map_add, map_mul]
    rw [div_add_div _ _ h1 h2]
    ring

theorem rawRfVal_mul {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {r₁ r₂ : RawAlgRatFunc}
    (h₁ : rawRfValid P r₁ = true) (h₂ : rawRfValid P r₂ = true) :
    rawRfValid P (rawRfMul P r₁ r₂) = true ∧
      rawRfVal ι (rawRfMul P r₁ r₂) = rawRfVal ι r₁ * rawRfVal ι r₂ := by
  have hd₁ : rawPolyVal ι r₁.2 ≠ 0 := (rawRfValid_iff hP ι r₁).mp h₁
  have hd₂ : rawPolyVal ι r₂.2 ≠ 0 := (rawRfValid_iff hP ι r₂).mp h₂
  refine ⟨?_, ?_⟩
  · rw [rawRfValid_iff hP ι, rawRfMul, rawPolyVal_mul hP.ne_zero]
    exact mul_ne_zero hd₁ hd₂
  · simp only [rawRfVal, rawRfMul, rawPolyVal_mul hP.ne_zero, map_mul, mul_div_mul_comm]

theorem rawRfEqb_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (r₁ r₂ : RawAlgRatFunc) :
    rawRfEqb P r₁ r₂ = true ↔
      rawRfValid P r₁ = true ∧ rawRfValid P r₂ = true ∧ rawRfVal ι r₁ = rawRfVal ι r₂ := by
  rw [rawRfEqb, Bool.and_eq_true, Bool.and_eq_true, rawPolyEqb_iff hP ι,
    rawPolyVal_mul hP.ne_zero, rawPolyVal_mul hP.ne_zero]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hmul⟩
    refine ⟨h₁, h₂, ?_⟩
    have hd₁ := RatFunc.algebraMap_ne_zero ((rawRfValid_iff hP ι r₁).mp h₁)
    have hd₂ := RatFunc.algebraMap_ne_zero ((rawRfValid_iff hP ι r₂).mp h₂)
    rw [rawRfVal, rawRfVal, div_eq_div_iff hd₁ hd₂, ← map_mul, ← map_mul, hmul]
  · rintro ⟨h₁, h₂, heq⟩
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    have hd₁ := RatFunc.algebraMap_ne_zero ((rawRfValid_iff hP ι r₁).mp h₁)
    have hd₂ := RatFunc.algebraMap_ne_zero ((rawRfValid_iff hP ι r₂).mp h₂)
    rw [rawRfVal, rawRfVal, div_eq_div_iff hd₁ hd₂, ← map_mul, ← map_mul] at heq
    exact RatFunc.algebraMap_injective k heq

private theorem dilationAut_pow_algebraMap {k : Type*} [Field k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (n : ℕ) (p : k[X]) :
    (dilationAut hω hm ^ n) (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) (p.comp (Polynomial.C (ω ^ n) * Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, Polynomial.add_comp, ha, hb]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_mul, map_pow, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow, dilationAut_pow_X]
    have hC : (dilationAut hω hm ^ n) (RatFunc.C a) = RatFunc.C a := by
      rw [← RatFunc.algebraMap_eq_C]
      exact (dilationAut hω hm ^ n).commutes a
    rw [hC, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp only [RatFunc.algebraMap_C]

theorem rawRfVal_dilate_pow {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_c : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (hω_val : rawAlgVal ι ω_c = ω)
    (n : ℕ) {r : RawAlgRatFunc} (hr : rawRfValid P r = true) :
    rawRfValid P (rawRfDilate P (rawAlgPow P ω_c n) r) = true ∧
      rawRfVal ι (rawRfDilate P (rawAlgPow P ω_c n) r) =
        (dilationAut hω hm ^ n) (rawRfVal ι r) := by
  have hd : rawPolyVal ι r.2 ≠ 0 := (rawRfValid_iff hP ι r).mp hr
  have hpow_val : rawAlgVal ι (rawAlgPow P ω_c n) = ω ^ n := by
    rw [rawAlgVal_pow hP.ne_zero, hω_val]
  have hd_comp : (rawPolyVal ι r.2).comp (Polynomial.C (ω ^ n) * Polynomial.X) ≠ 0 := by
    intro hz
    have h1 := dilationAut_pow_algebraMap hω hm n (rawPolyVal ι r.2)
    rw [hz, map_zero] at h1
    have h2 : algebraMap k[X] (RatFunc k) (rawPolyVal ι r.2) = 0 :=
      (dilationAut hω hm ^ n).injective (by simpa using h1)
    exact hd (RatFunc.algebraMap_injective k (by simpa using h2))
  refine ⟨?_, ?_⟩
  · rw [rawRfValid_iff hP ι, rawRfDilate, rawPolyVal_dilate hP.ne_zero, hpow_val]
    exact hd_comp
  · simp only [rawRfVal, rawRfDilate, rawPolyVal_dilate hP.ne_zero, hpow_val, map_div₀,
      dilationAut_pow_algebraMap hω hm n]

theorem rawSkewVal_nil {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawSkewVal hω hm ι [] = 0 := by rfl

theorem rawSkewVal_cons {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (c : RawAlgRatFunc) (t : RawAlgSkew) :
    rawSkewVal hω hm ι (c :: t) =
      OreExtension.C (rawRfVal ι c) + rawSkewVal hω hm ι t * OreExtension.X := by rfl

private theorem coeff_mul_X_qp {k : Type*} [Field k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (p : QuantumPlaneRing k hω hm) (i : ℕ) :
    (p * OreExtension.X).coeff i = match i with | 0 => 0 | n + 1 => p.coeff n := by
  have hp := (sum_range_monomial_eq p).symm
  conv_lhs => rw [hp, Finset.sum_mul, OreExtension.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (OreExtension.monomial (σ := (dilationAutOverBase hω hm : RatFunc k →ₐ[CentralBase k m] _))
        (δ := 0) j (p.coeff j) * OreExtension.X).coeff i =
        if j + 1 = i then p.coeff j else 0 := fun j => by
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp only [hterm]
  cases i with
  | zero => exact Finset.sum_eq_zero fun j _ => by simp
  | succ n =>
    by_cases hn : n < degX p + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        have hne : j + 1 ≠ n + 1 := by omega
        simp only [hne, ↓reduceIte]]
      exact (coeff_eq_zero_of_degX_lt (by omega)).symm

theorem rawSkewVal_coeff {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (f : RawAlgSkew) (i : ℕ) :
    (rawSkewVal hω hm ι f).coeff i = rawRfVal ι (f.getD i rawRfZero) := by
  induction f generalizing i with
  | nil => simp [rawSkewVal_nil, rawRfVal_zero]
  | cons c t ih =>
    cases i with
    | zero =>
      rw [rawSkewVal_cons, OreExtension.coeff_add, OreExtension.coeff_C, coeff_mul_X_qp]
      simp
    | succ i =>
      rw [rawSkewVal_cons, OreExtension.coeff_add, OreExtension.coeff_C, coeff_mul_X_qp]
      simp [ih]

theorem rawSkewValid_getD {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {f : RawAlgSkew}
    (hf : rawSkewValid P f = true) (i : ℕ) :
    rawRfValid P (f.getD i rawRfZero) = true := by
  by_cases hi : i < f.length
  · rw [list_getD_of_lt _ _ hi]
    exact List.all_eq_true.mp hf f[i] (List.getElem_mem hi)
  · rw [list_getD_of_le _ _ (not_lt.mp hi)]
    exact rawRfValid_zero hP ι

theorem rawSkewVal_add {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {f g : RawAlgSkew}
    (hf : rawSkewValid P f = true) (hg : rawSkewValid P g = true) :
    rawSkewValid P (rawSkewAdd P f g) = true ∧
      rawSkewVal hω hm ι (rawSkewAdd P f g) =
        rawSkewVal hω hm ι f + rawSkewVal hω hm ι g := by
  refine ⟨?_, ?_⟩
  · rw [rawSkewValid, rawSkewAdd, List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact (rawRfVal_add hP ι (rawSkewValid_getD hP ι hf i) (rawSkewValid_getD hP ι hg i)).1
  · ext i
    rw [rawSkewVal_coeff, OreExtension.coeff_add, rawSkewVal_coeff, rawSkewVal_coeff, rawSkewAdd]
    by_cases hi : i < max f.length g.length
    · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      exact (rawRfVal_add hP ι (rawSkewValid_getD hP ι hf i) (rawSkewValid_getD hP ι hg i)).2
    · rw [list_getD_of_le _ _ (by simp; omega), rawRfVal_zero,
        list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (by omega), rawRfVal_zero, add_zero]

theorem rawSkewVal_scale {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {c : RawAlgRatFunc} {f : RawAlgSkew}
    (hc : rawRfValid P c = true) (hf : rawSkewValid P f = true) :
    rawSkewValid P (rawSkewScale P c f) = true ∧
      rawSkewVal hω hm ι (rawSkewScale P c f) =
        OreExtension.C (rawRfVal ι c) * rawSkewVal hω hm ι f := by
  refine ⟨?_, ?_⟩
  · rw [rawSkewValid, rawSkewScale, List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩
    exact (rawRfVal_mul hP ι hc (List.all_eq_true.mp hf r hr)).1
  · induction f with
    | nil => simp [rawSkewScale, rawSkewVal_nil]
    | cons a t ih =>
      have ha : rawRfValid P a = true := List.all_eq_true.mp hf a List.mem_cons_self
      have ht : rawSkewValid P t = true :=
        List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hf r (List.mem_cons_of_mem _ hr)
      rw [rawSkewScale, List.map_cons, rawSkewVal_cons, rawSkewVal_cons, ← rawSkewScale,
        ih ht, (rawRfVal_mul hP ι hc ha).2, OreExtension.C_mul, mul_add, mul_assoc]

theorem rawSkewVal_mulXPow {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_c : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (hω_val : rawAlgVal ι ω_c = ω)
    (i : ℕ) {g : RawAlgSkew} (hg : rawSkewValid P g = true) :
    rawSkewValid P (rawSkewMulXPow P ω_c i g) = true ∧
      rawSkewVal hω hm ι (rawSkewMulXPow P ω_c i g) =
        (OreExtension.X : QuantumPlaneRing k hω hm) ^ i * rawSkewVal hω hm ι g := by
  have hmap_valid : rawSkewValid P (g.map (rawRfDilate P (rawAlgPow P ω_c i))) = true := by
    rw [rawSkewValid, List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩
    exact (rawRfVal_dilate_pow hω hm hP ι hω_val i (List.all_eq_true.mp hg r hr)).1
  have hzeros_valid : rawSkewValid P ((List.range i).map (fun _ => rawRfZero)) = true := by
    rw [rawSkewValid, List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩
    exact rawRfValid_zero hP ι
  refine ⟨?_, ?_⟩
  · rw [rawSkewValid, rawSkewMulXPow, List.all_append, Bool.and_eq_true]
    exact ⟨hzeros_valid, hmap_valid⟩
  · have hshift : ∀ (n : ℕ) (l : RawAlgSkew),
        rawSkewVal hω hm ι ((List.range n).map (fun _ => rawRfZero) ++ l) =
          rawSkewVal hω hm ι l * (OreExtension.X : QuantumPlaneRing k hω hm) ^ n := by
      intro n l
      induction n with
      | zero => simp
      | succ n ihn =>
        have hsucc : (List.range (n + 1)).map (fun _ => rawRfZero) =
            rawRfZero :: (List.range n).map (fun _ => rawRfZero) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        rw [hsucc, List.cons_append, rawSkewVal_cons, rawRfVal_zero, map_zero, zero_add,
          ihn, pow_succ, mul_assoc]
    have hcomm : ∀ (n : ℕ) (a : RatFunc k),
        (OreExtension.X : QuantumPlaneRing k hω hm) ^ n * OreExtension.C a =
          OreExtension.C ((dilationAut hω hm ^ n) a) * OreExtension.X ^ n := by
      intro n a
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_assoc, ihn, ← mul_assoc, X_mul_C_eq, mul_assoc, ← pow_succ',
          dilationAutOverBase_apply]
        congr 2
        rw [pow_succ', AlgEquiv.mul_apply]
    have hdil : ∀ (l : RawAlgSkew), rawSkewValid P l = true →
        rawSkewVal hω hm ι (l.map (rawRfDilate P (rawAlgPow P ω_c i))) *
          (OreExtension.X : QuantumPlaneRing k hω hm) ^ i =
        (OreExtension.X : QuantumPlaneRing k hω hm) ^ i * rawSkewVal hω hm ι l := by
      intro l hl
      induction l with
      | nil => simp [rawSkewVal_nil]
      | cons a t iht =>
        have ha : rawRfValid P a = true := List.all_eq_true.mp hl a List.mem_cons_self
        have ht : rawSkewValid P t = true :=
          List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hl r (List.mem_cons_of_mem _ hr)
        rw [List.map_cons, rawSkewVal_cons, rawSkewVal_cons, add_mul, mul_add,
          (rawRfVal_dilate_pow hω hm hP ι hω_val i ha).2, ← hcomm i (rawRfVal ι a)]
        congr 1
        calc rawSkewVal hω hm ι (t.map (rawRfDilate P (rawAlgPow P ω_c i))) *
                OreExtension.X * OreExtension.X ^ i
            = (rawSkewVal hω hm ι (t.map (rawRfDilate P (rawAlgPow P ω_c i))) *
                OreExtension.X ^ i) * OreExtension.X := by
                rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ]
          _ = (OreExtension.X ^ i * rawSkewVal hω hm ι t) * OreExtension.X := by rw [iht ht]
          _ = OreExtension.X ^ i * (rawSkewVal hω hm ι t * OreExtension.X) := by rw [mul_assoc]
    rw [rawSkewMulXPow, hshift, hdil g hg]

theorem rawSkewVal_mul {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_c : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (hω_val : rawAlgVal ι ω_c = ω)
    {f g : RawAlgSkew} (hf : rawSkewValid P f = true) (hg : rawSkewValid P g = true) :
    rawSkewValid P (rawSkewMul P ω_c f g) = true ∧
      rawSkewVal hω hm ι (rawSkewMul P ω_c f g) =
        rawSkewVal hω hm ι f * rawSkewVal hω hm ι g := by
  have hfold : ∀ (l : List ℕ),
      rawSkewValid P (l.foldr
        (fun i acc =>
          rawSkewAdd P (rawSkewScale P (f.getD i rawRfZero) (rawSkewMulXPow P ω_c i g)) acc)
        []) = true ∧
      rawSkewVal hω hm ι (l.foldr
        (fun i acc =>
          rawSkewAdd P (rawSkewScale P (f.getD i rawRfZero) (rawSkewMulXPow P ω_c i g)) acc)
        []) =
      (l.map fun i =>
        OreExtension.C (rawRfVal ι (f.getD i rawRfZero)) *
          ((OreExtension.X : QuantumPlaneRing k hω hm) ^ i * rawSkewVal hω hm ι g)).sum := by
    intro l
    induction l with
    | nil => simp [rawSkewValid, rawSkewVal_nil]
    | cons i t ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      have hterm := rawSkewVal_scale hω hm hP ι (rawSkewValid_getD hP ι hf i)
        (rawSkewVal_mulXPow hω hm hP ι hω_val i hg).1
      have hadd := rawSkewVal_add hω hm hP ι hterm.1 ih.1
      refine ⟨hadd.1, ?_⟩
      rw [hadd.2, hterm.2, (rawSkewVal_mulXPow hω hm hP ι hω_val i hg).2, ih.2]
  have hspec := hfold (List.range f.length)
  refine ⟨hspec.1, ?_⟩
  rw [rawSkewMul, hspec.2]
  -- Show `(∑_{i < f.length} C(f_i) * X^i) = rawSkewVal hω hm ι f`
  have hf_sum : rawSkewVal hω hm ι f =
      ((List.range f.length).map fun i =>
        OreExtension.C (rawRfVal ι (f.getD i rawRfZero)) *
          (OreExtension.X : QuantumPlaneRing k hω hm) ^ i).sum := by
    clear hfold hspec hf
    induction f with
    | nil => simp [rawSkewVal_nil]
    | cons c t iht =>
      rw [rawSkewVal_cons, iht, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.sum_cons, List.getD_cons_zero, pow_zero, mul_one]
      congr 1
      have hmul_sum : ∀ ls : List (QuantumPlaneRing k hω hm),
          ls.sum * OreExtension.X = (ls.map (· * OreExtension.X)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihx => simp [add_mul, ihx]
      rw [hmul_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, List.getD_cons_succ, mul_assoc, ← pow_succ]
  rw [hf_sum]
  have hsum_mul : ∀ ls : List (QuantumPlaneRing k hω hm),
      ls.sum * rawSkewVal hω hm ι g = (ls.map (· * rawSkewVal hω hm ι g)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ihx => simp [add_mul, ihx]
  rw [hsum_mul, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, mul_assoc]

theorem rawSkewVal_prod {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_c : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (hω_val : rawAlgVal ι ω_c = ω)
    {hs : List RawAlgSkew} (hhs : ∀ h ∈ hs, rawSkewValid P h = true) :
    rawSkewValid P (rawSkewProd P ω_c hs) = true ∧
      rawSkewVal hω hm ι (rawSkewProd P ω_c hs) = (hs.map (rawSkewVal hω hm ι)).prod := by
  induction hs with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [rawSkewProd, rawSkewValid, rawRfValid_one hP ι]
    · simp [rawSkewProd, rawSkewVal_cons, rawSkewVal_nil, rawRfVal_one]
  | cons h t ih =>
    have hh := hhs h List.mem_cons_self
    have ht := ih fun x hx => hhs x (List.mem_cons_of_mem _ hx)
    have hmul := rawSkewVal_mul hω hm hP ι hω_val hh ht.1
    rw [rawSkewProd, List.foldr_cons, ← rawSkewProd, List.map_cons, List.prod_cons]
    exact ⟨hmul.1, by rw [hmul.2, ht.2]⟩

theorem rawSkewEqb_iff {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (f g : RawAlgSkew) :
    rawSkewEqb P f g = true ↔
      rawSkewValid P f = true ∧ rawSkewValid P g = true ∧
        rawSkewVal hω hm ι f = rawSkewVal hω hm ι g := by
  rw [rawSkewEqb, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hf, hg⟩, hall⟩
    refine ⟨hf, hg, ?_⟩
    ext i
    rw [rawSkewVal_coeff, rawSkewVal_coeff]
    by_cases hi : i < max f.length g.length
    · exact ((rawRfEqb_iff hP ι _ _).mp (hall i (List.mem_range.mpr hi))).2.2
    · rw [list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (by omega)]
  · rintro ⟨hf, hg, heq⟩
    refine ⟨⟨hf, hg⟩, fun i _ => ?_⟩
    rw [rawRfEqb_iff hP ι]
    refine ⟨rawSkewValid_getD hP ι hf i, rawSkewValid_getD hP ι hg i, ?_⟩
    have hcoeff := congrArg (fun p : QuantumPlaneRing k hω hm => p.coeff i) heq
    rwa [rawSkewVal_coeff, rawSkewVal_coeff] at hcoeff

theorem rawSkewIsMonicOfDeg_iff {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (f : RawAlgSkew) (d : ℕ) :
    rawSkewIsMonicOfDeg P f d = true ↔
      rawSkewValid P f = true ∧ IsMonic (rawSkewVal hω hm ι f) ∧
        degX (rawSkewVal hω hm ι f) = d := by
  rw [rawSkewIsMonicOfDeg, Bool.and_eq_true, Bool.and_eq_true, rawRfEqb_iff hP ι,
    rawRfVal_one, List.all_eq_true]
  constructor
  · rintro ⟨⟨hf, ⟨_, _, hd1⟩⟩, hall⟩
    have hgt : ∀ j, d < j → (rawSkewVal hω hm ι f).coeff j = 0 := by
      intro j hj
      rw [rawSkewVal_coeff]
      by_cases hlt : j < f.length
      · have h1 := hall j (List.mem_range.mpr hlt)
        have hnl : ¬ j ≤ d := by omega
        simp only [hnl, ↓reduceIte] at h1
        have hnum0 := (rawPolyIsZero_iff hP ι _).mp h1
        rw [rawRfVal, hnum0, map_zero, zero_div]
      · rw [list_getD_of_le _ _ (not_lt.mp hlt), rawRfVal_zero]
    have hdeg : degX (rawSkewVal hω hm ι f) = d := by
      apply le_antisymm
      · rw [degX_le_iff]; exact hgt
      · exact le_degX_of_coeff_ne_zero (by rw [rawSkewVal_coeff, hd1]; exact one_ne_zero)
    refine ⟨hf, ?_, hdeg⟩
    rw [isMonic_iff, ← coeff_degX, hdeg, rawSkewVal_coeff, hd1]
  · rintro ⟨hf, hM, hdeg⟩
    refine ⟨⟨hf, rawSkewValid_getD hP ι hf d, rawRfValid_one hP ι, ?_⟩, fun j hj => ?_⟩
    · rw [← rawSkewVal_coeff hω hm, ← hdeg, coeff_degX, hM.lcX_eq_one]
    · by_cases hle : j ≤ d
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        rw [rawPolyIsZero_iff hP ι]
        have h0 : rawRfVal ι (f.getD j rawRfZero) = 0 := by
          rw [← rawSkewVal_coeff hω hm]
          exact coeff_eq_zero_of_degX_lt (by omega)
        have hd_ne := RatFunc.algebraMap_ne_zero
          ((rawRfValid_iff hP ι _).mp (rawSkewValid_getD hP ι hf j))
        rw [rawRfVal, div_eq_zero_iff] at h0
        have hnum_rf : algebraMap k[X] (RatFunc k) (rawPolyVal ι (f.getD j rawRfZero).1) = 0 :=
          h0.resolve_right hd_ne
        exact RatFunc.algebraMap_injective k (by simpa using hnum_rf)

theorem rawSkewIsX_iff {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (f : RawAlgSkew) :
    rawSkewIsX P f = true ↔
      rawSkewValid P f = true ∧
        rawSkewVal hω hm ι f = (OreExtension.X : QuantumPlaneRing k hω hm) := by
  rw [rawSkewIsX, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, rawRfEqb_iff hP ι,
    rawRfVal_one, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hf, h0⟩, ⟨_, _, h1⟩⟩, hall⟩
    refine ⟨hf, ?_⟩
    ext j
    rw [rawSkewVal_coeff]
    match j with
    | 0 =>
      rw [OreExtension.coeff_X]; simp only [Nat.zero_ne_one, ↓reduceIte]
      rw [rawRfVal, (rawPolyIsZero_iff hP ι _).mp h0, map_zero, zero_div]
    | 1 =>
      rw [OreExtension.coeff_X]; simp only [↓reduceIte]; exact h1
    | j + 2 =>
      rw [OreExtension.coeff_X]; simp only [show j + 2 ≠ 1 by omega, ↓reduceIte]
      by_cases hlt : j + 2 < f.length
      · have hj := hall (j + 2) (List.mem_range.mpr hlt)
        simp only [show ¬ j + 2 ≤ 1 by omega, ↓reduceIte] at hj
        rw [rawRfVal, (rawPolyIsZero_iff hP ι _).mp hj, map_zero, zero_div]
      · rw [list_getD_of_le _ _ (not_lt.mp hlt), rawRfVal_zero]
  · rintro ⟨hf, heq⟩
    have hcoeff : ∀ j, rawRfVal ι (f.getD j rawRfZero) = if j = 1 then 1 else 0 := fun j => by
      rw [← rawSkewVal_coeff hω hm, heq, OreExtension.coeff_X]
    have hnum0_of : ∀ j, j ≠ 1 → rawPolyIsZero P (f.getD j rawRfZero).1 = true := fun j hj => by
      rw [rawPolyIsZero_iff hP ι]
      have h0 := hcoeff j
      simp only [hj, ↓reduceIte, rawRfVal, div_eq_zero_iff] at h0
      have hd_ne := RatFunc.algebraMap_ne_zero
        ((rawRfValid_iff hP ι _).mp (rawSkewValid_getD hP ι hf j))
      exact RatFunc.algebraMap_injective k (by simpa using h0.resolve_right hd_ne)
    refine ⟨⟨⟨hf, hnum0_of 0 (by omega)⟩,
      rawSkewValid_getD hP ι hf 1, rawRfValid_one hP ι, by simpa using hcoeff 1⟩, fun j _ => ?_⟩
    by_cases hle : j ≤ 1
    · simp [hle]
    · simp only [hle, ↓reduceIte]; exact hnum0_of j (by omega)

theorem rawCentralVal_coeff {k : Type*} [Field k] [Algebra ℚ k] {m : ℕ} (hm : 0 < m)
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (π : RawAlgCentral) (i : ℕ) :
    (rawCentralVal hm ι π).coeff i =
      centralBaseEquivRatFunc k hm (rawRfVal ι (π.getD i rawRfZero)) := by
  induction π generalizing i with
  | nil => simp [rawCentralVal, rawRfVal_zero]
  | cons c t ih =>
    cases i with
    | zero => simp [rawCentralVal]
    | succ i =>
      rw [rawCentralVal, List.foldr_cons, ← rawCentralVal, Polynomial.coeff_add,
        Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_mul_X, ih, List.getD_cons_succ]

theorem rawCentralIsMonicOfDeg_iff {k : Type*} [Field k] [Algebra ℚ k] {m : ℕ} (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (π : RawAlgCentral) (d : ℕ) :
    rawSkewIsMonicOfDeg P π d = true ↔
      rawSkewValid P π = true ∧ (rawCentralVal hm ι π).Monic ∧
        (rawCentralVal hm ι π).natDegree = d := by
  rw [rawSkewIsMonicOfDeg, Bool.and_eq_true, Bool.and_eq_true, rawRfEqb_iff hP ι,
    rawRfVal_one, List.all_eq_true]
  constructor
  · rintro ⟨⟨hπ, ⟨_, _, hd1⟩⟩, hall⟩
    have hgt : ∀ j, d < j → (rawCentralVal hm ι π).coeff j = 0 := by
      intro j hj
      rw [rawCentralVal_coeff]
      by_cases hlt : j < π.length
      · have h1 := hall j (List.mem_range.mpr hlt)
        simp only [show ¬ j ≤ d by omega, ↓reduceIte] at h1
        rw [rawRfVal, (rawPolyIsZero_iff hP ι _).mp h1, map_zero, zero_div, map_zero]
      · rw [list_getD_of_le _ _ (not_lt.mp hlt), rawRfVal_zero, map_zero]
    have hdeg : (rawCentralVal hm ι π).natDegree = d := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
      · exact Polynomial.le_natDegree_of_ne_zero
          (by rw [rawCentralVal_coeff, hd1, map_one]; exact one_ne_zero)
    refine ⟨hπ, ?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, rawCentralVal_coeff, hd1, map_one]
  · rintro ⟨hπ, hM, hdeg⟩
    refine ⟨⟨hπ, rawSkewValid_getD hP ι hπ d, rawRfValid_one hP ι, ?_⟩, fun j hj => ?_⟩
    · have h1 : centralBaseEquivRatFunc k hm (rawRfVal ι (π.getD d rawRfZero)) =
          centralBaseEquivRatFunc k hm 1 := by
        rw [map_one, ← rawCentralVal_coeff hm, ← hdeg, ← Polynomial.leadingCoeff, hM.leadingCoeff]
      exact (centralBaseEquivRatFunc k hm).injective h1
    · by_cases hle : j ≤ d
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        rw [rawPolyIsZero_iff hP ι]
        have h0 : centralBaseEquivRatFunc k hm (rawRfVal ι (π.getD j rawRfZero)) =
            centralBaseEquivRatFunc k hm 0 := by
          rw [map_zero, ← rawCentralVal_coeff hm]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hrf0 : rawRfVal ι (π.getD j rawRfZero) = 0 :=
          (centralBaseEquivRatFunc k hm).injective h0
        have hd_ne := RatFunc.algebraMap_ne_zero
          ((rawRfValid_iff hP ι _).mp (rawSkewValid_getD hP ι hπ j))
        rw [rawRfVal, div_eq_zero_iff] at hrf0
        exact RatFunc.algebraMap_injective k (by simpa using hrf0.resolve_right hd_ne)

theorem rawPolyVal_expandPoly {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {m : ℕ} (hm : 0 < m) (p : RawAlgPoly) :
    rawPolyVal ι (rawExpandPoly m p) = (rawPolyVal ι p).comp (Polynomial.X ^ m) := by
  induction p with
  | nil => simp [rawExpandPoly, rawPolyVal_nil]
  | cons c cs ih =>
    rw [rawExpandPoly, List.flatMap_cons, List.cons_append, rawPolyVal_cons, rawPolyVal_cons,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
      ← rawExpandPoly, ← ih]
    congr 1
    have hrep : ∀ (n : ℕ) (t : RawAlgPoly),
        rawPolyVal ι ((List.range n).map (fun _ => rawAlgZero) ++ t) =
          rawPolyVal ι t * Polynomial.X ^ n := by
      intro n t
      induction n with
      | zero => simp
      | succ n ihn =>
        have hsucc : (List.range (n + 1)).map (fun _ => rawAlgZero) =
            rawAlgZero :: (List.range n).map (fun _ => rawAlgZero) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        rw [hsucc, List.cons_append, rawPolyVal_cons, rawAlgVal_zero, map_zero, zero_add,
          ihn, pow_succ, mul_assoc]
    rw [hrep (m - 1), mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega]

theorem rawSkewVal_centralEmbed {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) {π : RawAlgCentral}
    (hπ : rawSkewValid P π = true) :
    rawSkewValid P (rawCentralEmbed m π) = true ∧
      rawSkewVal hω hm ι (rawCentralEmbed m π) = qpCentralEmbed hω hm (rawCentralVal hm ι π) := by
  have hpoly_cb : ∀ p : k[X],
      ((centralBaseEquivRatFunc k hm (algebraMap k[X] (RatFunc k) p) : CentralBase k m) :
        RatFunc k) = algebraMap k[X] (RatFunc k) (p.comp (Polynomial.X ^ m)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, Polynomial.add_comp, ha, hb]
    | monomial j a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
        IntermediateField.coe_mul, IntermediateField.coe_pow, centralBaseEquivRatFunc_X]
      have hC : ((centralBaseEquivRatFunc k hm (RatFunc.C a) : CentralBase k m) : RatFunc k) =
          RatFunc.C a := by
        rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]; rfl
      rw [hC, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hcomp_ne : ∀ p : k[X], p ≠ 0 → p.comp (Polynomial.X ^ m) ≠ 0 := by
    intro p hp hz
    have h1 := hpoly_cb p
    rw [hz, map_zero] at h1
    have h2 : centralBaseEquivRatFunc k hm (algebraMap k[X] (RatFunc k) p) = 0 :=
      Subtype.ext h1
    have h3 : algebraMap k[X] (RatFunc k) p = 0 :=
      (centralBaseEquivRatFunc k hm).injective (by simpa using h2)
    exact hp (RatFunc.algebraMap_injective k (by simpa using h3))
  have hrf_cb : ∀ r : RawAlgRatFunc, rawRfValid P r = true →
      rawRfValid P (rawExpandPoly m r.1, rawExpandPoly m r.2) = true ∧
      rawRfVal ι (rawExpandPoly m r.1, rawExpandPoly m r.2) =
        ((centralBaseEquivRatFunc k hm (rawRfVal ι r) : CentralBase k m) : RatFunc k) := by
    intro r hr
    have hd := (rawRfValid_iff hP ι r).mp hr
    refine ⟨?_, ?_⟩
    · rw [rawRfValid_iff hP ι, rawPolyVal_expandPoly ι hm]
      exact hcomp_ne _ hd
    · rw [rawRfVal, rawRfVal, rawPolyVal_expandPoly ι hm, rawPolyVal_expandPoly ι hm,
        map_div₀, IntermediateField.coe_div, hpoly_cb, hpoly_cb]
  have hshift : ∀ (n : ℕ) (l : RawAlgSkew),
      rawSkewVal hω hm ι ((List.range n).map (fun _ => rawRfZero) ++ l) =
        rawSkewVal hω hm ι l * (OreExtension.X : QuantumPlaneRing k hω hm) ^ n := by
    intro n l
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsucc : (List.range (n + 1)).map (fun _ => rawRfZero) =
          rawRfZero :: (List.range n).map (fun _ => rawRfZero) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [hsucc, List.cons_append, rawSkewVal_cons, rawRfVal_zero, map_zero, zero_add,
        ihn, pow_succ, mul_assoc]
  induction π with
  | nil => simp [rawCentralEmbed, rawSkewValid, rawSkewVal_nil, rawCentralVal]
  | cons r t ih =>
    have hr := List.all_eq_true.mp hπ r List.mem_cons_self
    have ht := ih (List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp hπ x (List.mem_cons_of_mem _ hx))
    have hrcb := hrf_cb r hr
    rw [rawCentralEmbed, List.flatMap_cons, List.cons_append, ← rawCentralEmbed]
    refine ⟨?_, ?_⟩
    · rw [rawSkewValid, List.all_cons, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨hrcb.1, ?_, ht.1⟩
      rw [List.all_eq_true]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩
      exact rawRfValid_zero hP ι
    · rw [rawSkewVal_cons, hshift (m - 1), ht.2, hrcb.2, mul_assoc, ← pow_succ,
        show m - 1 + 1 = m by omega]
      conv_rhs => rw [rawCentralVal, List.foldr_cons]; rw [← rawCentralVal]
      rw [map_add, map_mul, qpCentralEmbed_C, qpCentralEmbed_X]

theorem rawSkewVal_mapElem {k : Type*} [Field k] [Algebra ℚ k] {ω : k} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P₀ P emb_y : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι₀ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] k)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (hemb : rawAlgVal ι emb_y = ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀)))
    (f : RawAlgSkew) :
    rawSkewVal hω hm ι (rawSkewMapElem P emb_y f) = rawSkewVal hω hm ι₀ f := by
  have halg : ∀ a : RawAlgElem, rawAlgVal ι (rawAlgEvalRatPoly P a emb_y) = rawAlgVal ι₀ a := by
    intro a
    rw [rawAlgVal_evalRatPoly hP, hemb, rawAlgVal_eq, ← AdjoinRoot.aeval_eq]
    rw [Polynomial.aeval_algHom_apply]
  have hpoly : ∀ p : RawAlgPoly, rawPolyVal ι (rawPolyMapElem P emb_y p) = rawPolyVal ι₀ p := by
    intro p
    induction p with
    | nil => simp [rawPolyMapElem, rawPolyVal_nil]
    | cons c t ih =>
      rw [rawPolyMapElem, List.map_cons, rawPolyVal_cons, rawPolyVal_cons, ← rawPolyMapElem,
        ih, halg]
  have hrf : ∀ r : RawAlgRatFunc, rawRfVal ι (rawRfMapElem P emb_y r) = rawRfVal ι₀ r := by
    intro r
    simp only [rawRfVal, rawRfMapElem, hpoly]
  induction f with
  | nil => rfl
  | cons c t ih =>
    rw [rawSkewMapElem, List.map_cons, rawSkewVal_cons, rawSkewVal_cons, ← rawSkewMapElem, ih, hrf]

/-! ### Uniform Turing Computability -/

private theorem comp_rawRfValid_aux {E : Type} [Primcodable E]
    (pIsZ : E → List E → Bool) (hpIsZ : Computable₂ pIsZ) :
    Computable₂ fun (P : E) (r : List E × List E) => !(pIsZ P r.2) :=
  Primrec.not.to_comp.comp (hpIsZ.comp Computable.fst (Computable.snd.comp Computable.snd))

theorem comp_rawRfValid :
    @Computable₂ RawAlgElem RawAlgRatFunc Bool
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.prod _ _
        (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
        (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))) _
      rawRfValid := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawRfValid_aux RawAlgElem _ rawPolyIsZero comp_rawPolyIsZero

private theorem comp_rawRfAdd_aux {E : Type} [Primcodable E]
    (pAdd pMul : E → List E → List E → List E)
    (hpAdd : Computable fun t : E × List E × List E => pAdd t.1 t.2.1 t.2.2)
    (hpMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2) :
    Computable fun t : E × (List E × List E) × (List E × List E) =>
      (pAdd t.1 (pMul t.1 t.2.1.1 t.2.2.2) (pMul t.1 t.2.2.1 t.2.1.2),
        pMul t.1 t.2.1.2 t.2.2.2) := by
  have hP : Computable fun t : E × (List E × List E) × (List E × List E) => t.1 := Computable.fst
  have hn1 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hd1 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hn2 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd2 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact Computable.pair
    (hpAdd.comp (Computable.pair hP
      (Computable.pair
        (hpMul.comp (Computable.pair hP (Computable.pair hn1 hd2)))
        (hpMul.comp (Computable.pair hP (Computable.pair hn2 hd1))))))
    (hpMul.comp (Computable.pair hP (Computable.pair hd1 hd2)))

private theorem comp_rawRfMul_aux {E : Type} [Primcodable E]
    (pMul : E → List E → List E → List E)
    (hpMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2) :
    Computable fun t : E × (List E × List E) × (List E × List E) =>
      (pMul t.1 t.2.1.1 t.2.2.1, pMul t.1 t.2.1.2 t.2.2.2) :=
  Computable.pair
    (hpMul.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.snd))
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
    (hpMul.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))))

private theorem comp_rawRfEqb_aux {E : Type} [Primcodable E]
    (rfVal : E → (List E × List E) → Bool) (hrfVal : Computable₂ rfVal)
    (pEqb : E → List E → List E → Bool)
    (hpEqb : Computable fun t : E × List E × List E => pEqb t.1 t.2.1 t.2.2)
    (pMul : E → List E → List E → List E)
    (hpMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2) :
    Computable fun t : E × (List E × List E) × (List E × List E) =>
      rfVal t.1 t.2.1 && rfVal t.1 t.2.2 &&
        pEqb t.1 (pMul t.1 t.2.1.1 t.2.2.2) (pMul t.1 t.2.2.1 t.2.1.2) := by
  have hP : Computable fun t : E × (List E × List E) × (List E × List E) => t.1 := Computable.fst
  have hr1 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.1 :=
    Computable.fst.comp Computable.snd
  have hr2 : Computable fun t : E × (List E × List E) × (List E × List E) => t.2.2 :=
    Computable.snd.comp Computable.snd
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (hrfVal.comp hP hr1) (hrfVal.comp hP hr2))
    (hpEqb.comp (Computable.pair hP
      (Computable.pair
        (hpMul.comp (Computable.pair hP
          (Computable.pair (Computable.fst.comp hr1) (Computable.snd.comp hr2))))
        (hpMul.comp (Computable.pair hP
          (Computable.pair (Computable.fst.comp hr2) (Computable.snd.comp hr1)))))))

private theorem comp_rawRfDilate_aux {E : Type} [Primcodable E]
    (pDil : E → E → List E → List E)
    (hpDil : Computable fun t : E × E × List E => pDil t.1 t.2.1 t.2.2) :
    Computable fun t : E × E × (List E × List E) =>
      (pDil t.1 t.2.1 t.2.2.1, pDil t.1 t.2.1 t.2.2.2) :=
  Computable.pair
    (hpDil.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
    (hpDil.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))))

theorem comp_rawRfEqb :
    @Computable (RawAlgElem × RawAlgRatFunc × RawAlgRatFunc) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _
          (@Primcodable.prod _ _
            (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
            (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))
          (@Primcodable.prod _ _
            (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
            (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))) _
      (fun t => rawRfEqb t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawRfEqb_aux RawAlgElem _ rawRfValid comp_rawRfValid
    rawPolyEqb comp_rawPolyEqb rawPolyMul comp_rawPolyMul

private theorem comp_rawSkewValid_aux {E R : Type} [Primcodable E] [Primcodable R]
    (rfVal : E → R → Bool) (hrfVal : Computable₂ rfVal) :
    Computable₂ fun (P : E) (f : List R) => f.all (rfVal P) :=
  computable_list_all Computable.snd
    (hrfVal.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

theorem comp_rawSkewValid :
    @Computable₂ RawAlgElem RawAlgSkew Bool
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))) _
      rawSkewValid := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawSkewValid_aux RawAlgElem RawAlgRatFunc _ _ rawRfValid comp_rawRfValid

private theorem comp_rawSkewAdd_aux {E R : Type} [Primcodable E] [Primcodable R]
    (zR : R) (rAdd : E → R → R → R)
    (hrAdd : Computable fun t : E × R × R => rAdd t.1 t.2.1 t.2.2) :
    Computable fun t : E × List R × List R =>
      (List.range (max t.2.1.length t.2.2.length)).map fun i =>
        rAdd t.1 (t.2.1.getD i zR) (t.2.2.getD i zR) :=
  computable_list_map
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_max.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))))
    (hrAdd.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        ((Primrec.list_getD zR).to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        ((Primrec.list_getD zR).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))).to₂

private theorem comp_rawSkewScale_aux {E R : Type} [Primcodable E] [Primcodable R]
    (rMul : E → R → R → R)
    (hrMul : Computable fun t : E × R × R => rMul t.1 t.2.1 t.2.2) :
    Computable fun t : E × R × List R => t.2.2.map (rMul t.1 t.2.1) :=
  computable_list_map (Computable.snd.comp Computable.snd)
    (hrMul.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd))).to₂

private theorem comp_rawSkewMulXPow_gen {α E R : Type}
    [Primcodable α] [Primcodable E] [Primcodable R]
    (zR : R) (fP fω : α → E) (fi : α → ℕ) (fg : α → List R)
    (hfP : Computable fP) (hfω : Computable fω) (hfi : Computable fi) (hfg : Computable fg)
    (powE : E → E → ℕ → E) (hpow : Computable fun t : (E × E) × ℕ => powE t.1.1 t.1.2 t.2)
    (rDil : E → E → R → R) (hrDil : Computable fun t : E × E × R => rDil t.1 t.2.1 t.2.2) :
    Computable fun a : α =>
      (List.range (fi a)).map (fun _ => zR) ++
        (fg a).map (rDil (fP a) (powE (fP a) (fω a) (fi a))) := by
  have hzeros := computable_list_map (Primrec.list_range.to_comp.comp hfi) (Computable.const zR).to₂
  have hωi := hpow.comp (Computable.pair (Computable.pair hfP hfω) hfi)
  have hmap := computable_list_map hfg
    (hrDil.comp (Computable.pair (hfP.comp Computable.fst)
      (Computable.pair (hωi.comp Computable.fst) Computable.snd))).to₂
  exact Primrec.list_append.to_comp.comp hzeros hmap

private theorem comp_rawSkewMul_gen {α E R : Type}
    [Primcodable α] [Primcodable E] [Primcodable R]
    (zR : R) (fP fω : α → E) (ff fg : α → List R)
    (hfP : Computable fP) (hfω : Computable fω) (hff : Computable ff) (hfg : Computable fg)
    (sAdd : E → List R → List R → List R)
    (hsAdd : Computable fun t : E × List R × List R => sAdd t.1 t.2.1 t.2.2)
    (sScale : E → R → List R → List R)
    (hsScale : Computable fun t : E × R × List R => sScale t.1 t.2.1 t.2.2)
    (sMulX : E → E → ℕ → List R → List R)
    (hsMulX : Computable fun t : E × E × ℕ × List R => sMulX t.1 t.2.1 t.2.2.1 t.2.2.2) :
    Computable fun a : α =>
      (List.range (ff a).length).foldr
        (fun i acc =>
          sAdd (fP a) (sScale (fP a) ((ff a).getD i zR) (sMulX (fP a) (fω a) i (fg a))) acc)
        [] := by
  have haP := hfP.comp (Computable.fst (α := α) (β := ℕ × List R))
  have haω := hfω.comp (Computable.fst (α := α) (β := ℕ × List R))
  have haf := hff.comp (Computable.fst (α := α) (β := ℕ × List R))
  have hag := hfg.comp (Computable.fst (α := α) (β := ℕ × List R))
  have hi := Computable.fst.comp (Computable.snd (α := α) (β := ℕ × List R))
  have hacc := Computable.snd.comp (Computable.snd (α := α) (β := ℕ × List R))
  have hterm := hsScale.comp (Computable.pair haP
    (Computable.pair ((Primrec.list_getD zR).to_comp.comp haf hi)
      (hsMulX.comp (Computable.pair haP (Computable.pair haω (Computable.pair hi hag))))))
  have hstep := hsAdd.comp (Computable.pair haP (Computable.pair hterm hacc))
  exact computable_list_foldr
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hff))
    (Computable.const ([] : List R)) hstep.to₂

theorem comp_rawSkewMul :
    @Computable (RawAlgElem × RawAlgElem × RawAlgSkew × RawAlgSkew) RawAlgSkew
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.prod _ _
            (@Primcodable.list _
              (@Primcodable.prod _ _
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
            (@Primcodable.list _
              (@Primcodable.prod _ _
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))))))
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (fun t => rawSkewMul t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hrAdd : Computable fun t : RawAlgElem × RawAlgRatFunc × RawAlgRatFunc =>
      rawRfAdd t.1 t.2.1 t.2.2 :=
    @comp_rawRfAdd_aux RawAlgElem _ rawPolyAdd rawPolyMul comp_rawPolyAdd comp_rawPolyMul
  have hrMul : Computable fun t : RawAlgElem × RawAlgRatFunc × RawAlgRatFunc =>
      rawRfMul t.1 t.2.1 t.2.2 :=
    @comp_rawRfMul_aux RawAlgElem _ rawPolyMul comp_rawPolyMul
  have hrDil : Computable fun t : RawAlgElem × RawAlgElem × RawAlgRatFunc =>
      rawRfDilate t.1 t.2.1 t.2.2 :=
    @comp_rawRfDilate_aux RawAlgElem _ rawPolyDilate comp_rawPolyDilate
  have hsAdd : Computable fun t : RawAlgElem × RawAlgSkew × RawAlgSkew =>
      rawSkewAdd t.1 t.2.1 t.2.2 :=
    @comp_rawSkewAdd_aux RawAlgElem RawAlgRatFunc _ _ rawRfZero rawRfAdd hrAdd
  have hsScale : Computable fun t : RawAlgElem × RawAlgRatFunc × RawAlgSkew =>
      rawSkewScale t.1 t.2.1 t.2.2 :=
    @comp_rawSkewScale_aux RawAlgElem RawAlgRatFunc _ _ rawRfMul hrMul
  have hsMulX : Computable fun t : RawAlgElem × RawAlgElem × ℕ × RawAlgSkew =>
      rawSkewMulXPow t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    @comp_rawSkewMulXPow_gen (RawAlgElem × RawAlgElem × ℕ × RawAlgSkew) RawAlgElem RawAlgRatFunc
      _ _ _ rawRfZero
      (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
      Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
      rawAlgPow comp_rawAlgPow rawRfDilate hrDil
  exact @comp_rawSkewMul_gen (RawAlgElem × RawAlgElem × RawAlgSkew × RawAlgSkew)
    RawAlgElem RawAlgRatFunc _ _ _ rawRfZero
    (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
    Computable.fst (Computable.fst.comp Computable.snd)
    (Computable.fst.comp (Computable.snd.comp Computable.snd))
    (Computable.snd.comp (Computable.snd.comp Computable.snd))
    rawSkewAdd hsAdd rawSkewScale hsScale rawSkewMulXPow hsMulX

private theorem comp_rawSkewProd_aux {E S : Type} [Primcodable E] [Primcodable S]
    (oneS : S) (sMul : E → E → S → S → S)
    (hsMul : Computable fun t : E × E × S × S => sMul t.1 t.2.1 t.2.2.1 t.2.2.2) :
    Computable fun t : E × E × List S => t.2.2.foldr (sMul t.1 t.2.1) oneS :=
  computable_list_foldr (Computable.snd.comp Computable.snd) (Computable.const oneS)
    (hsMul.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd))).to₂

theorem comp_rawSkewProd :
    @Computable (RawAlgElem × RawAlgElem × List RawAlgSkew) RawAlgSkew
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _
            (@Primcodable.list _
              (@Primcodable.prod _ _
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
                (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))))))
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (fun t => rawSkewProd t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawSkewProd_aux RawAlgElem RawAlgSkew _ _ [rawRfOne] rawSkewMul comp_rawSkewMul

private theorem comp_rawSkewEqb_aux {E R : Type} [Primcodable E] [Primcodable R]
    (zR : R) (sVal : E → List R → Bool) (hsVal : Computable₂ sVal)
    (rEqb : E → R → R → Bool) (hrEqb : Computable fun t : E × R × R => rEqb t.1 t.2.1 t.2.2) :
    Computable fun t : E × List R × List R =>
      sVal t.1 t.2.1 && sVal t.1 t.2.2 &&
        (List.range (max t.2.1.length t.2.2.length)).all fun i =>
          rEqb t.1 (t.2.1.getD i zR) (t.2.2.getD i zR) :=
  Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (hsVal.comp Computable.fst (Computable.fst.comp Computable.snd))
      (hsVal.comp Computable.fst (Computable.snd.comp Computable.snd)))
    (computable_list_all
      (Primrec.list_range.to_comp.comp
        (Primrec.nat_max.to_comp.comp
          (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
          (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))))
      (hrEqb.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair
          ((Primrec.list_getD zR).to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
          ((Primrec.list_getD zR).to_comp.comp
            (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))).to₂)

theorem comp_rawSkewEqb :
    @Computable (RawAlgElem × RawAlgSkew × RawAlgSkew) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _
          (@Primcodable.list _
            (@Primcodable.prod _ _
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
          (@Primcodable.list _
            (@Primcodable.prod _ _
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))))) _
      (fun t => rawSkewEqb t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawSkewEqb_aux RawAlgElem RawAlgRatFunc _ _ rawRfZero
    rawSkewValid comp_rawSkewValid rawRfEqb comp_rawRfEqb

private theorem comp_rawSkewIsMonicOfDeg_aux {E P : Type} [Primcodable E] [Primcodable P]
    (zR oneR : P × P)
    (sVal : E → List (P × P) → Bool) (hsVal : Computable₂ sVal)
    (rEqb : E → (P × P) → (P × P) → Bool)
    (hrEqb : Computable fun t : E × (P × P) × (P × P) => rEqb t.1 t.2.1 t.2.2)
    (pIsZ : E → P → Bool) (hpIsZ : Computable₂ pIsZ) :
    Computable fun t : E × List (P × P) × ℕ =>
      sVal t.1 t.2.1 &&
        rEqb t.1 (t.2.1.getD t.2.2 zR) oneR &&
        (List.range t.2.1.length).all fun j =>
          if j ≤ t.2.2 then true else pIsZ t.1 (t.2.1.getD j zR).1 := by
  have h1 : Computable fun t : E × List (P × P) × ℕ => sVal t.1 t.2.1 :=
    hsVal.comp Computable.fst (Computable.fst.comp Computable.snd)
  have h2 : Computable fun t : E × List (P × P) × ℕ => rEqb t.1 (t.2.1.getD t.2.2 zR) oneR :=
    hrEqb.comp (Computable.pair Computable.fst
      (Computable.pair
        ((Primrec.list_getD zR).to_comp.comp
          (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (Computable.const oneR)))
  have hpred : Computable₂ fun (t : E × List (P × P) × ℕ) (j : ℕ) =>
      cond (decide (j ≤ t.2.2)) true (pIsZ t.1 (t.2.1.getD j zR).1) :=
    Computable.cond
      (Primrec.nat_le.decide.to_comp.comp
        (Computable.snd (α := E × List (P × P) × ℕ) (β := ℕ))
        (Computable.snd.comp (Computable.snd.comp
          (Computable.fst (α := E × List (P × P) × ℕ) (β := ℕ)))))
      (Computable.const true)
      (hpIsZ.comp (Computable.fst.comp (Computable.fst (α := E × List (P × P) × ℕ) (β := ℕ)))
        (Computable.fst.comp ((Primrec.list_getD zR).to_comp.comp
          (Computable.fst.comp (Computable.snd.comp
            (Computable.fst (α := E × List (P × P) × ℕ) (β := ℕ))))
          (Computable.snd (α := E × List (P × P) × ℕ) (β := ℕ)))))
  have h3 : Computable fun t : E × List (P × P) × ℕ =>
      (List.range t.2.1.length).all fun j =>
        if j ≤ t.2.2 then true else pIsZ t.1 (t.2.1.getD j zR).1 :=
    (computable_list_all
      (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))) hpred).of_eq
      fun t => by congr 1; funext j; simp [Bool.cond_eq_ite]
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3

theorem comp_rawSkewIsMonicOfDeg :
    @Computable (RawAlgElem × RawAlgSkew × ℕ) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _
          (@Primcodable.list _
            (@Primcodable.prod _ _
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))) _)) _
      (fun t => rawSkewIsMonicOfDeg t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawSkewIsMonicOfDeg_aux RawAlgElem RawAlgPoly _ _ rawRfZero rawRfOne
    rawSkewValid comp_rawSkewValid rawRfEqb comp_rawRfEqb rawPolyIsZero comp_rawPolyIsZero

theorem comp_rawSkewIsX :
    @Computable₂ RawAlgElem RawAlgSkew Bool
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))) _
      rawSkewIsX := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hmonic1 : Computable fun t : RawAlgElem × RawAlgSkew =>
      rawSkewIsMonicOfDeg t.1 t.2 1 :=
    comp_rawSkewIsMonicOfDeg.comp
      (Computable.pair Computable.fst (Computable.pair Computable.snd (Computable.const 1)))
  have h0 : Computable fun t : RawAlgElem × RawAlgSkew =>
      rawPolyIsZero t.1 (t.2.getD 0 rawRfZero).1 :=
    comp_rawPolyIsZero.comp Computable.fst
      (Computable.fst.comp ((Primrec.list_getD rawRfZero).to_comp.comp
        Computable.snd (Computable.const 0)))
  exact (Primrec.and.to_comp.comp hmonic1 h0).of_eq fun t => by
    simp only [rawSkewIsX, rawSkewIsMonicOfDeg]
    cases rawSkewValid t.1 t.2 <;>
      cases rawPolyIsZero t.1 (t.2.getD 0 rawRfZero).1 <;>
      cases rawRfEqb t.1 (t.2.getD 1 rawRfZero) rawRfOne <;>
      cases ((List.range t.2.length).all fun j =>
        if j ≤ 1 then true else rawPolyIsZero t.1 (t.2.getD j rawRfZero).1) <;> rfl

private theorem comp_rawCentralEmbed_aux {E : Type} [Primcodable E]
    (zE : E) (zR : List E × List E) (m : ℕ) :
    Computable fun π : List (List E × List E) =>
      π.flatMap fun rf =>
        (rf.1.flatMap fun c => c :: (List.range (m - 1)).map (fun _ => zE),
         rf.2.flatMap fun c => c :: (List.range (m - 1)).map (fun _ => zE)) ::
          (List.range (m - 1)).map (fun _ => zR) := by
  have hexp : Computable fun p : List E =>
      p.flatMap fun c => c :: (List.range (m - 1)).map (fun _ => zE) :=
    computable_list_flatMap Computable.id
      (Primrec.list_cons.to_comp.comp Computable.snd
        (Computable.const ((List.range (m - 1)).map (fun _ => zE)))).to₂
  exact computable_list_flatMap Computable.id
    (Primrec.list_cons.to_comp.comp
      (Computable.pair (hexp.comp (Computable.fst.comp Computable.snd))
        (hexp.comp (Computable.snd.comp Computable.snd)))
      (Computable.const ((List.range (m - 1)).map (fun _ => zR)))).to₂

theorem comp_rawCentralEmbed (m : ℕ) :
    @Computable RawAlgCentral RawAlgSkew
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (rawCentralEmbed m) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawCentralEmbed_aux RawAlgElem _ rawAlgZero rawRfZero m

private theorem comp_rawSkewMapElem_aux {E : Type} [Primcodable E]
    (evalE : E → E → E → E)
    (heval : Computable fun t : E × E × E => evalE t.1 t.2.1 t.2.2) :
    Computable fun t : E × E × List (List E × List E) =>
      t.2.2.map fun r =>
        (r.1.map fun a => evalE t.1 a t.2.1, r.2.map fun a => evalE t.1 a t.2.1) := by
  have hpoly : Computable fun s : (E × E) × List E =>
      s.2.map fun a => evalE s.1.1 a s.1.2 :=
    computable_list_map Computable.snd
      (heval.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂
  exact computable_list_map (Computable.snd.comp Computable.snd)
    (Computable.pair
      (hpoly.comp (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.fst.comp Computable.snd)))
      (hpoly.comp (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (Computable.snd.comp Computable.snd)))).to₂

theorem comp_rawSkewMapElem :
    @Computable (RawAlgElem × RawAlgElem × RawAlgSkew) RawAlgSkew
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
          (@Primcodable.list _
            (@Primcodable.prod _ _
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
              (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))))
      (@Primcodable.list _
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
          (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))
      (fun t => rawSkewMapElem t.1 t.2.1 t.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  exact @comp_rawSkewMapElem_aux RawAlgElem _ rawAlgEvalRatPoly comp_rawAlgEvalRatPoly

end RawSkewArithmetic

end

end Papers.arxiv_2607_02751
