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

public import Papers.arxiv_2607_02751.EffectiveCentralDecomp
public import Papers.arxiv_2607_02751.EffectiveModular

/-!
# Computability Status and Conditional Decidability over `K(t)` (Section 11)

This module formalizes Section 11 of Mark Giesbrecht's paper *"On Factoring Quantum-Plane Skew
Polynomials over $\mathbb{Q}(\omega)(t)$"*:

- **Proposition 5** (`prop_algstatus`, `main.tex:1163–1190`): computability of parts (a)–(d)
  (input normalization, monic bound, central factorization, Algorithm 4.1 right-gcd rough
  factorization, Corollary 1 and Proposition 2 irreducibility tests, specialization, inert
  prime reduction, finite-field skew factoring and modular recombination, Dedekind CRT, rational
  reconstruction in `L_a`, rational interpolation, and exact right-division certification).
- **Proposition 6** (`prop_conditionaldec`, `main.tex:1226–1240`): conditional decidability of
  full factorization in `K(t)[x; σ]` given a computable eigenring division/idempotent oracle
  (`EigenringOracle`) on irreducible-bound monic inputs (`algFactorCond`).
-/

open TauCeti
open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

public section

section Proposition10_1

/-! ### Proposition 5 (`prop:algstatus`, `main.tex:1163–1190`) -/

/-- **Proposition 5** (`prop:algstatus`, `main.tex:1163–1190`): the four algorithmic stages over
`K(t)` are computable:
- (a) normalization to a primitive integral representative and recorded monic associate,
  computation of the monic bound `φ`, commutative factorization of `φ` in `C = K(T)[χ]`, and
  Algorithm 4.1 rough factorization into central-irreducible pieces via right gcds;
- (b) the maximal-bound-degree test of Corollary 1 and the norm-based irreducibility test of
  Proposition 2;
- (c) for each chosen good specialization `T ↦ a` and finite set of chosen good inert primes
  `q₁, …, qᵣ` with unique primes `pᵢ ⊂ 𝓞 L_a` above `qᵢ`, construction of the specialized skew
  ring and its finite-field images, finite-field skew factorization, modular recombination,
  Dedekind Chinese remaindering over the `pᵢ`, rational reconstruction in `L_a`, and certification
  of any reconstructed factor by right division in `L_a[x; σ_a]`;
- (d) rational interpolation of candidate coefficients from finitely many characteristic-zero
  specializations, candidate reconstruction, and verification by right division in `K(t)[x; σ]`. -/
theorem prop_algstatus {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    let ER := effectiveRatFunc E
    let EC := effectiveCentralBase E hm
    let σ := dilationAutOverBase hω hm
    let A := effectiveDilationAutOverBase E hω hm
    -- (a) Normalization, monic bound, central factorization, and Algorithm 4.1
    (@Computable (List ER.Code) (List ER.Code × List ER.Code × ER.Code)
        (@Primcodable.list _ ER.prim)
        (@Primcodable.prod _ _ (@Primcodable.list _ ER.prim)
          (@Primcodable.prod _ _ (@Primcodable.list _ ER.prim) ER.prim))
        (effNormalizeInput E) ∧
      (∀ F_in, skewVal ER σ F_in ≠ 0 →
        IsPrimitiveIntegral (skewVal ER σ (effNormalizeInput E F_in).1) ∧
        IsMonic (skewVal ER σ (effNormalizeInput E F_in).2.1) ∧
        skewVal ER σ (effNormalizeInput E F_in).2.1 = monicAssociate (skewVal ER σ F_in) ∧
        ER.val (effNormalizeInput E F_in).2.2 ≠ 0 ∧
        skewVal ER σ F_in = OreExtension.C (ER.val (effNormalizeInput E F_in).2.2) *
          skewVal ER σ (effNormalizeInput E F_in).2.1) ∧
      @Computable (List ER.Code) (List EC.Code)
        (@Primcodable.list _ ER.prim) (@Primcodable.list _ EC.prim)
        (effQPMonicBound E hω hm) ∧
      (∀ g, skewVal ER σ g ≠ 0 →
        polyVal EC (effQPMonicBound E hω hm g) =
          monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g)) ∧
      @Computable (List EC.Code) (List (List EC.Code))
        (@Primcodable.list _ EC.prim) (@Primcodable.list _ (@Primcodable.list _ EC.prim))
        (factorCentralPoly E hm) ∧
      (∀ φ, polyVal EC φ ≠ 0 →
        (∀ q ∈ factorCentralPoly E hm φ, (polyVal EC q).Monic ∧ Irreducible (polyVal EC q)) ∧
        Polynomial.C (polyVal EC φ).leadingCoeff *
          ((factorCentralPoly E hm φ).map (polyVal EC)).prod = polyVal EC φ) ∧
      @Computable (List ER.Code) (List (List ER.Code))
        (@Primcodable.list _ ER.prim) (@Primcodable.list _ (@Primcodable.list _ ER.prim))
        (effAlgCentral E hω hm) ∧
      (∀ f, IsMonic (skewVal ER σ f) →
        ((effAlgCentral E hω hm f).map (skewVal ER σ)).prod = skewVal ER σ f ∧
        ∀ g ∈ effAlgCentral E hω hm f,
          skewVal ER σ g = (OreExtension.X : QuantumPlaneRing K hω hm) ∨
            (IsMonic (skewVal ER σ g) ∧
              Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g)) ∧
              monicBound (isCyclicFixed_dilationAut hω hm) (skewVal ER σ g) ≠ Polynomial.X))) ∧
    -- (b) Maximal-bound-degree test and norm-based prefilter
    (@Computable (List ER.Code) Bool (@Primcodable.list _ ER.prim) _ (effMaxDegTest E hω hm) ∧
      (∀ g, effMaxDegTest E hω hm g = true → Irreducible (skewVal ER σ g)) ∧
      @Computable (List ER.Code) Bool (@Primcodable.list _ ER.prim) _ (effNormPrefilter E hω hm) ∧
      (∀ g, effNormPrefilter E hω hm g = true → Irreducible (skewVal ER σ g))) ∧
    -- (c) Specialized ring, finite-field images/factoring/recombination, CRT, rat recon, cert
    (∀ (a : 𝓞 K) [Fact (Irreducible (kummerPoly K m (a : K)))]
      [NumberField (KummerField K m (a : K))]
      (r : ℕ) (qs : Fin r → Ideal (𝓞 K)) (ps : Fin r → Ideal (𝓞 (KummerField K m (a : K))))
      (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
      (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
      (hinj : Function.Injective qs)
      (hcard : ∀ i, ((qs i).primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
      (hpMax : ∀ i, (ps i).IsMaximal)
      (hpFin : ∀ i, Fintype (𝓞 (KummerField K m (a : K)) ⧸ ps i)),
      let ELa := effectiveAdjoinRoot E (kummerPoly K m (a : K))
      let ASa := effectiveSigmaA E hω hm (a : K)
      @Computable (List ER.Code) (List ELa.Code)
        (@Primcodable.list _ ER.prim) (@Primcodable.list _ ELa.prim)
        (effSpecSkewPoly E m (a : K)) ∧
      (∀ (Δ : K[X]), Δ.eval (a : K) ≠ 0 → ∀ g, HasCoeffsIn Δ (skewVal ER σ g) →
        skewVal ELa (sigmaA hω hm (a : K)) (effSpecSkewPoly E m (a : K) g) =
          specSkewPoly hω hm (a := (a : K)) (skewVal ER σ g)) ∧
      (∀ i : Fin r,
        let _ : (qs i).IsPrime := (hqp i).1
        let _ : (qs i).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (hqp i).2
        let _ : (ps i).IsPrime := (hpp i).1
        let _ : (ps i).LiesOver (qs i) := (hpp i).2
        let _ : (ps i).IsMaximal := hpMax i
        let _ : Fintype (𝓞 (KummerField K m (a : K)) ⧸ ps i) := hpFin i
        let _ : Field (𝓞 K ⧸ qs i) := Ideal.Quotient.field (qs i)
        let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ ps i) := Ideal.Quotient.field (ps i)
        let hp0 : ps i ≠ ⊥ := liesOver_ne_bot (hqp i).2
        let EFi := effectiveFiniteField (𝓞 (KummerField K m (a : K)) ⧸ ps i)
        let barσ := barSigmaA hω hm (qs i) (ps i) (hcard i)
        @Computable (List ELa.Code) (List EFi.Code)
          (@Primcodable.list _ ELa.prim) (@Primcodable.list _ EFi.prim)
          (effRedSkewPoly ELa (ps i) hp0) ∧
        (∀ f, (∀ k, (skewVal ELa (sigmaA hω hm (a : K)) f).coeff k ∈ IntegralAtPrime (ps i)) →
          skewVal EFi barσ (effRedSkewPoly ELa (ps i) hp0 f) =
            redSkewPoly hω hm (qs i) (ps i) (hcard i) (skewVal ELa (sigmaA hω hm (a : K)) f)) ∧
        @Computable (List EFi.Code) (List (List EFi.Code))
          (@Primcodable.list _ EFi.prim) (@Primcodable.list _ (@Primcodable.list _ EFi.prim))
          (effFiniteSkewFactor (𝓞 (KummerField K m (a : K)) ⧸ ps i) barσ) ∧
        @Computable (List EFi.Code × ℕ × List (List EFi.Code)) (List (List EFi.Code))
          (@Primcodable.prod _ _ (@Primcodable.list _ EFi.prim)
            (@Primcodable.prod _ _ _ (@Primcodable.list _ (@Primcodable.list _ EFi.prim))))
          (@Primcodable.list _ (@Primcodable.list _ EFi.prim))
          (fun t =>
            effModularRecombine (𝓞 (KummerField K m (a : K)) ⧸ ps i) barσ t.1 t.2.1 t.2.2)) ∧
      Computable (effDedekindCRT qs ps hqp hpp hinj hpMax hpFin) ∧
      @Computable ((ℕ × ℕ) × List (Bool × ℕ)) (Option ELa.Code) _
        (@Primcodable.option _ ELa.prim) (effRatReconLa ELa ps hpMax hpFin) ∧
      @Computable (ℕ × List ELa.Code × List ELa.Code) Bool
        (@Primcodable.prod _ _ _ (@Primcodable.prod _ _
          (@Primcodable.list _ ELa.prim) (@Primcodable.list _ ELa.prim))) _
        (fun t => effCertifySkewFactor ELa ASa t.1 t.2.1 t.2.2)) ∧
    -- (d) Rational interpolation, candidate reconstruction, and exact right-division verification
    (@Computable (ℕ × List E.Code × List E.Code) (Option (List E.Code × List E.Code))
        (@Primcodable.prod _ _ _ (@Primcodable.prod _ _
          (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)))
        (@Primcodable.option _ (@Primcodable.prod _ _
          (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)))
        (fun t => effRatInterp E t.1 t.2.1 t.2.2) ∧
      @Computable₂ ℕ (List (List (List E.Code × List E.Code))) (List ER.Code)
        _ (@Primcodable.list _ (@Primcodable.list _ (@Primcodable.prod _ _
          (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))))
        (@Primcodable.list _ ER.prim)
        (effReconstructCandidate E hm) ∧
      @Computable (ℕ × List ER.Code × List ER.Code) Bool
        (@Primcodable.prod _ _ _ (@Primcodable.prod _ _
          (@Primcodable.list _ ER.prim) (@Primcodable.list _ ER.prim))) _
        (fun t => effCertifySkewFactor ER A t.1 t.2.1 t.2.2) ∧
      (∀ e f h, effCertifySkewFactor ER A e f h = true ↔
        IsMonic (skewVal ER σ h) ∧ degX (skewVal ER σ h) = e ∧
          IsRightDvd (skewVal ER σ h) (skewVal ER σ f))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨comp_effNormalizeInput E, fun F_in hF => ?_, comp_effQPMonicBound E hω hm,
      fun g hg => effQPMonicBound_eq E hω hm hg, comp_factorCentralPoly E hm,
      fun φ hφ => factorCentralPoly_spec E hm hφ, comp_effAlgCentral E hω hm,
      fun f hf => effAlgCentral_spec E hω hm hf⟩
    obtain ⟨hprim, _, hM, hMA, hlam0, hEq⟩ := effNormalizeInput_spec E hω hm hF
    exact ⟨hprim, hM, hMA, hlam0, hEq⟩
  · exact ⟨comp_effMaxDegTest E hω hm, fun _ h => effMaxDegTest_sound E hω hm h,
      comp_effNormPrefilter E hω hm, fun _ h => effNormPrefilter_sound E hω hm h⟩
  · intro a _ _ r qs ps hqp hpp hinj hcard hpMax hpFin
    refine ⟨comp_effSpecSkewPoly E m (a : K), fun Δ hΔ g hg => effSpecSkewPoly_val E hω hm hΔ hg,
      fun i => ?_, comp_effDedekindCRT qs ps hqp hpp hinj hpMax hpFin,
      comp_effRatReconLa (effectiveAdjoinRoot E (kummerPoly K m (a : K))) ps hpMax hpFin,
      comp_effCertifySkewFactor (effectiveAdjoinRoot E (kummerPoly K m (a : K)))
        (effectiveSigmaA E hω hm (a : K))⟩
    let _ : (qs i).IsPrime := (hqp i).1
    let _ : (qs i).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (hqp i).2
    let _ : (ps i).IsPrime := (hpp i).1
    let _ : (ps i).LiesOver (qs i) := (hpp i).2
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 (KummerField K m (a : K)) ⧸ ps i) := hpFin i
    let _ : Field (𝓞 K ⧸ qs i) := Ideal.Quotient.field (qs i)
    let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ ps i) := Ideal.Quotient.field (ps i)
    exact ⟨comp_effRedSkewPoly _ (ps i) (liesOver_ne_bot (hqp i).2),
      fun f hf => effRedSkewPoly_val E hω hm (qs i) (ps i) (liesOver_ne_bot (hqp i).2) (hcard i) hf,
      comp_effFiniteSkewFactor _ (barSigmaA hω hm (qs i) (ps i) (hcard i)),
      comp_effModularRecombine _ (barSigmaA hω hm (qs i) (ps i) (hcard i))⟩
  · exact ⟨comp_effRatInterp E, comp_effReconstructCandidate E hm,
      comp_effCertifySkewFactor (effectiveRatFunc E) (effectiveDilationAutOverBase E hω hm),
      fun e f h => effCertifySkewFactor_iff (effectiveRatFunc E)
        (effectiveDilationAutOverBase E hω hm) e f h⟩

end Proposition10_1

section ConditionalDecidability

/-! ### Proposition 6 (`prop:conditionaldec`, `main.tex:1226–1240`) -/

private theorem polyIsZero_iff_skewZero' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsZero E p = true ↔ skewVal E σ p = 0 := by
  rw [polyIsZero_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h]; simp
  · intro h; ext i; rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h]; simp

private theorem polyDeg_eq_skewDegX' {F L : Type*} [Field F] [Field L] [Algebra F L]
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

private theorem polyEqb_iff_skewEq' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (a b : List E.Code) :
    polyEqb E a b = true ↔ skewVal E σ a = skewVal E σ b := by
  rw [polyEqb_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, skewVal_coeff, ← polyVal_coeff, ← polyVal_coeff, h]
  · intro h; ext i; rw [polyVal_coeff, polyVal_coeff, ← skewVal_coeff (σ := σ),
      ← skewVal_coeff (σ := σ), h]

private theorem skewVal_xCode' {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) (σ : L ≃ₐ[F] L) :
    skewVal E σ [E.zero, E.one] = (OreExtension.X : SkewRing σ) := by
  rw [skewVal_cons, skewVal_cons, skewVal_nil, zero_mul, add_zero, E.val_zero, E.val_one,
    map_zero, OreExtension.C_one, zero_add, one_mul]

/-- Hypothesis of **Proposition 6** (`prop:conditionaldec`, `main.tex:1226–1240`): a computable
algorithm which, on every monic irreducible-bound input `g ∈ K(t)[x; σ]` with monic bound
`π ∈ K(T)[χ]`, `π ≠ χ`, either certifies that `E_g = End_{A_π}(M_g)` is a division algebra
(returning `none`) or returns a code `b` representing a nontrivial idempotent `φ ∈ E_g` via
`φ(1̄) = b̄` (returning `some b`). -/
structure EigenringOracle {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) where
  /-- Computable decision/idempotent routine on skew polynomial codes. -/
  decide : List (effectiveRatFunc E).Code → Option (List (effectiveRatFunc E).Code)
  /-- Computability of `decide`. -/
  comp_decide :
    @Computable (List (effectiveRatFunc E).Code) (Option (List (effectiveRatFunc E).Code))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.option _ (@Primcodable.list _ (effectiveRatFunc E).prim))
      decide
  /-- Soundness when `decide g = none`: `E_g = End_{A_π}(M_g)` is a division algebra. -/
  spec_none :
    ∀ {g : List (effectiveRatFunc E).Code} {π : QuantumPlaneCenter K m},
      let h := isCyclicFixed_dilationAut hω hm
      let gv := skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g
      IsMonic gv → (hπ : monicBound h gv = π) → Irreducible π → π ≠ Polynomial.X →
      decide g = none →
      ∀ φ : CyclicEigenring h π gv (hπ ▸ monicBound_isRightDvd h gv), φ ≠ 0 → IsUnit φ
  /-- Soundness when `decide g = some b`: `b` represents a nontrivial idempotent in `E_g`. -/
  spec_some :
    ∀ {g b : List (effectiveRatFunc E).Code} {π : QuantumPlaneCenter K m},
      let h := isCyclicFixed_dilationAut hω hm
      let gv := skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g
      IsMonic gv → (hπ : monicBound h gv = π) → Irreducible π → π ≠ Polynomial.X →
      decide g = some b →
      ∃ φ : CyclicEigenring h π gv (hπ ▸ monicBound_isRightDvd h gv),
        φ * φ = φ ∧ φ ≠ 0 ∧ φ ≠ 1 ∧
        φ (CyclicMod.of 1) =
          CyclicMod.of (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) b)

/-- Single splitting pass over a list of irreducible-bound pieces using `EigenringOracle`: any
piece with `O.decide g = some b` is split into `(rdiv g h, h)` where `h = gcrd b g`. -/
noncomputable def eigenringSplitPass {K : Type*} [Field K] [NumberField K] {E : EffectiveField K}
    {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) (pieces : List (List (effectiveRatFunc E).Code)) :
    List (List (effectiveRatFunc E).Code) :=
  let ER := effectiveRatFunc E
  let A := effectiveDilationAutOverBase E hω hm
  pieces.flatMap fun g =>
    match O.decide g with
    | none => [g]
    | some b =>
      let h := skewGcrd ER A b g
      [(skewRdivRrem ER A g h).1, h]

/-- Full conditional factorization of an irreducible-bound piece `g` by iterating
`eigenringSplitPass O` at most `degX g` times. -/
noncomputable def splitPieceWithOracle {K : Type*} [Field K] [NumberField K] {E : EffectiveField K}
    {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) (g : List (effectiveRatFunc E).Code) :
    List (List (effectiveRatFunc E).Code) :=
  (List.range (polyDeg (effectiveRatFunc E) g)).foldl
    (fun ps _ => eigenringSplitPass O ps) [g]

/-- Conditional complete factorization algorithm in `K(t)[x; σ]` (**Proposition 6**,
`main.tex:1226–1240`): normalizes `F_in`, runs Algorithm 4.1 (`effAlgCentral`), and recursively
splits every non-`x` irreducible-bound piece via `EigenringOracle`. -/
noncomputable def algFactorCond {K : Type*} [Field K] [NumberField K] {E : EffectiveField K}
    {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) (F_in : List (effectiveRatFunc E).Code) :
    (effectiveRatFunc E).Code × List (List (effectiveRatFunc E).Code) :=
  let ER := effectiveRatFunc E
  if polyIsZero ER F_in then (ER.zero, [])
  else
    let norm := effNormalizeInput E F_in
    let f_monic := norm.2.1
    let lam := norm.2.2
    let pieces := effAlgCentral E hω hm f_monic
    let xCode : List ER.Code := [ER.zero, ER.one]
    let factors := pieces.flatMap fun g =>
      if polyEqb ER g xCode then [xCode] else splitPieceWithOracle O g
    (lam, factors)

private theorem eigenringSplitPass_eq_self_of_none {K : Type*} [Field K] [NumberField K]
    {E : EffectiveField K} {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) (l : List (List (effectiveRatFunc E).Code))
    (hall : ∀ p ∈ l, O.decide p = none) : eigenringSplitPass O l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold eigenringSplitPass
    rw [List.flatMap_cons, hall a List.mem_cons_self]
    simpa [eigenringSplitPass] using ih fun x hx => hall x (List.mem_cons_of_mem a hx)

private theorem splitPieceWithOracle_spec {K : Type*} [Field K] [NumberField K]
    {E : EffectiveField K} {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) {g : List (effectiveRatFunc E).Code}
    {π : QuantumPlaneCenter K m}
    (hgM : IsMonic (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g))
    (hπ_eq : monicBound (isCyclicFixed_dilationAut hω hm)
      (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) = π)
    (hπ_irr : Irreducible π) (hπ_ne_X : π ≠ Polynomial.X) :
    let ER := effectiveRatFunc E
    let σ := dilationAutOverBase hω hm
    ((splitPieceWithOracle O g).map (skewVal ER σ)).prod = skewVal ER σ g ∧
    ∀ p ∈ splitPieceWithOracle O g, IsMonic (skewVal ER σ p) ∧ Irreducible (skewVal ER σ p) := by
  let ER := effectiveRatFunc E
  let σ := dilationAutOverBase hω hm
  let A := effectiveDilationAutOverBase E hω hm
  let hcyc := isCyclicFixed_dilationAut hω hm
  let Valid : List ER.Code → Prop := fun p =>
    IsMonic (skewVal ER σ p) ∧ monicBound hcyc (skewVal ER σ p) = π
  have hpass : ∀ ps : List (List ER.Code), (∀ p ∈ ps, Valid p) →
      let ps' := eigenringSplitPass O ps
      (∀ p ∈ ps', Valid p) ∧
      (ps'.map (skewVal ER σ)).prod = (ps.map (skewVal ER σ)).prod ∧
      (∀ p ∈ ps', 0 < degX (skewVal ER σ p)) ∧
      ((∀ p ∈ ps, O.decide p = none) ∨ ps.length < ps'.length) := by
    intro ps
    induction ps with
    | nil =>
      intro _
      refine ⟨fun _ h => absurd h List.not_mem_nil, rfl, fun _ h => absurd h List.not_mem_nil,
        Or.inl fun _ h => absurd h List.not_mem_nil⟩
    | cons p t ih =>
      intro hpt
      have hpV : Valid p := hpt p List.mem_cons_self
      obtain ⟨htV', htProd, htPos, htGrow⟩ := ih fun q hq => hpt q (List.mem_cons_of_mem p hq)
      have hp_pos : 0 < degX (skewVal ER σ p) :=
        degX_pos_of_irreducible_monicBound hcyc hpV.1.ne_zero hpV.2 hπ_irr
      have hcons_pass : eigenringSplitPass O (p :: t) =
          (match O.decide p with
            | none => [p]
            | some b =>
              let h := skewGcrd ER A b p
              [(skewRdivRrem ER A p h).1, h]) ++ eigenringSplitPass O t := by
        unfold eigenringSplitPass
        rw [List.flatMap_cons]
      rw [hcons_pass]
      cases hdec : O.decide p with
      | none =>
        simp only [List.singleton_append, List.map_cons, List.prod_cons, List.length_cons]
        refine ⟨fun q hq => ?_, by rw [htProd], fun q hq => ?_, ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hqt
          · exact hpV
          · exact htV' q hqt
        · rcases List.mem_cons.mp hq with rfl | hqt
          · exact hp_pos
          · exact htPos q hqt
        · rcases htGrow with hall | hlt
          · exact Or.inl fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hdec) (hall q)
          · exact Or.inr (Nat.succ_lt_succ hlt)
      | some b =>
        simp only [List.cons_append, List.nil_append, List.map_cons, List.prod_cons,
          List.length_cons]
        obtain ⟨φ, hidem, hφ0, hφ1, hφ_of⟩ := O.spec_some hpV.1 hpV.2 hπ_irr hπ_ne_X hdec
        set hCode := skewGcrd ER A b p
        set qCode := (skewRdivRrem ER A p hCode).1
        have hh_val : skewVal ER σ hCode = gcrd (skewVal ER σ b) (skewVal ER σ p) :=
          skewGcrd_eq A b p
        obtain ⟨hhM, hhdvd, hh_pos, hh_lt⟩ :=
          proper_rightDvd_of_nontrivial_idempotent hcyc hpV.1.ne_zero φ hidem hφ0 hφ1 hφ_of
        have hhM' : IsMonic (skewVal ER σ hCode) := by rw [hh_val]; exact hhM
        have hh_pos' : 0 < degX (skewVal ER σ hCode) := by rw [hh_val]; exact hh_pos
        have hh_lt' : degX (skewVal ER σ hCode) < degX (skewVal ER σ p) := by
          rw [hh_val]; exact hh_lt
        have hrem0 : rrem (skewVal ER σ p) (skewVal ER σ hCode) = 0 := by
          rw [hh_val, rrem_eq_zero_iff_isRightDvd _ hhM.ne_zero]; exact hhdvd
        have hq_val : skewVal ER σ qCode = rdiv (skewVal ER σ p) (skewVal ER σ hCode) :=
          (skewRdivRrem_eq A hhM'.ne_zero).1
        have hp_eq : skewVal ER σ p = skewVal ER σ qCode * skewVal ER σ hCode := by
          rw [hq_val]
          have := rdiv_mul_add_rrem (skewVal ER σ p) (skewVal ER σ hCode)
          rwa [hrem0, add_zero] at this
        have hq0 : skewVal ER σ qCode ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hp_eq; exact hpV.1.ne_zero hp_eq
        have hqM : IsMonic (skewVal ER σ qCode) := by
          rw [isMonic_iff]
          have := congrArg lcX hp_eq
          rw [hpV.1.lcX_eq_one, lcX_mul, hhM'.lcX_eq_one, map_one, mul_one] at this
          exact this.symm
        have hq_pos : 0 < degX (skewVal ER σ qCode) := by
          have := congrArg degX hp_eq
          rw [degX_mul hq0 hhM'.ne_zero] at this
          omega
        have hh_bound : monicBound hcyc (skewVal ER σ hCode) = π :=
          monicBound_eq_of_factor_of_irreducible_bound hcyc hpV.1.ne_zero hpV.2 hπ_irr
            (by rw [hp_eq, mul_one]) hh_pos'
        have hq_bound : monicBound hcyc (skewVal ER σ qCode) = π :=
          monicBound_eq_of_factor_of_irreducible_bound hcyc hpV.1.ne_zero hpV.2 hπ_irr
            (by rw [one_mul, hp_eq]) hq_pos
        have hlen_t : t.length ≤ (eigenringSplitPass O t).length := by
          rcases htGrow with hall | hlt
          · rw [eigenringSplitPass_eq_self_of_none O t hall]
          · exact le_of_lt hlt
        refine ⟨fun q hq => ?_, by rw [← mul_assoc, ← hp_eq, htProd], fun q hq => ?_,
          Or.inr (by omega)⟩
        · rcases List.mem_cons.mp hq with rfl | hq2
          · exact ⟨hqM, hq_bound⟩
          · rcases List.mem_cons.mp hq2 with rfl | hqt
            · exact ⟨hhM', hh_bound⟩
            · exact htV' q hqt
        · rcases List.mem_cons.mp hq with rfl | hq2
          · exact hq_pos
          · rcases List.mem_cons.mp hq2 with rfl | hqt
            · exact hh_pos'
            · exact htPos q hqt
  have hlen_le_deg : ∀ ps : List (List ER.Code), (∀ p ∈ ps, Valid p) →
      (ps.map (skewVal ER σ)).prod = skewVal ER σ g → ps.length ≤ degX (skewVal ER σ g) := by
    have hdeg_prod : ∀ ps : List (List ER.Code), (∀ p ∈ ps, Valid p) →
        ps.length ≤ degX (ps.map (skewVal ER σ)).prod := by
      intro ps
      induction ps with
      | nil => intro _; simp
      | cons p t ih =>
        intro hpt
        have hpV := hpt p List.mem_cons_self
        have htV : ∀ q ∈ t, Valid q := fun q hq => hpt q (List.mem_cons_of_mem p hq)
        have hprod_ne0 : (t.map (skewVal ER σ)).prod ≠ 0 :=
          (isMonic_list_prod fun q hq => by
            rw [List.mem_map] at hq; rcases hq with ⟨r, hr, rfl⟩; exact (htV r hr).1).ne_zero
        have hp_pos : 0 < degX (skewVal ER σ p) :=
          degX_pos_of_irreducible_monicBound hcyc hpV.1.ne_zero hpV.2 hπ_irr
        rw [List.length_cons, List.map_cons, List.prod_cons, degX_mul hpV.1.ne_zero hprod_ne0]
        have := ih htV
        omega
    intro ps hps hprod
    rw [← hprod]
    exact hdeg_prod ps hps
  have hiter : ∀ n : ℕ,
      let ps := (List.range n).foldl (fun s _ => eigenringSplitPass O s) [g]
      (∀ p ∈ ps, Valid p) ∧
      (ps.map (skewVal ER σ)).prod = skewVal ER σ g ∧
      ((∀ p ∈ ps, O.decide p = none) ∨ n + 1 ≤ ps.length) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p hp => ?_, by simp, Or.inr (by simp)⟩
      rw [List.mem_singleton.mp hp]; exact ⟨hgM, hπ_eq⟩
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hV, hProd, hDoneOrLen⟩ := ih
      obtain ⟨hV', hProd', _, hGrow⟩ := hpass _ hV
      refine ⟨hV', hProd'.trans hProd, ?_⟩
      rcases hGrow with hall | hlt
      · rw [eigenringSplitPass_eq_self_of_none O _ hall]
        exact Or.inl hall
      · rcases hDoneOrLen with hall_prev | hlen_prev
        · exfalso
          rw [eigenringSplitPass_eq_self_of_none O _ hall_prev] at hlt
          exact Nat.lt_irrefl _ hlt
        · exact Or.inr (by omega)
  obtain ⟨hV_end, hProd_end, hDoneOrLen⟩ := hiter (polyDeg ER g)
  have hall_none : ∀ p ∈ splitPieceWithOracle O g, O.decide p = none := by
    rcases hDoneOrLen with hall | hlen
    · exact hall
    · exfalso
      have hle := hlen_le_deg _ hV_end hProd_end
      have hpg : polyDeg ER g = degX (skewVal ER σ g) := polyDeg_eq_skewDegX' (σ := σ) g
      omega
  refine ⟨hProd_end, fun p hp => ?_⟩
  have hpV := hV_end p hp
  have hdiv := O.spec_none hpV.1 hpV.2 hπ_irr hπ_ne_X (hall_none p hp)
  have hfact := fact_degrees hω hm hpV.1.ne_zero hpV.2 hπ_irr hπ_ne_X
  exact ⟨hpV.1, hfact.2.2.2.2.2.2.2.2.mpr hdiv⟩

theorem comp_algFactorCond {K : Type*} [Field K] [NumberField K] {E : EffectiveField K}
    {ω : K} {m : ℕ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    (O : EigenringOracle E hω hm) :
    @Computable (List (effectiveRatFunc E).Code)
      ((effectiveRatFunc E).Code × List (List (effectiveRatFunc E).Code))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.prod _ _ (effectiveRatFunc E).prim
        (@Primcodable.list _ (@Primcodable.list _ (effectiveRatFunc E).prim)))
      (algFactorCond O) := by
  let ER := effectiveRatFunc E
  let A := effectiveDilationAutOverBase E hω hm
  let _ : Primcodable ER.Code := ER.prim
  have hpass : Computable (eigenringSplitPass O) := by
    have hone : Computable fun g : List ER.Code =>
        match O.decide g with
        | none => [g]
        | some b =>
          let h := skewGcrd ER A b g
          [(skewRdivRrem ER A g h).1, h] := by
      have hg : Computable₂ fun (g b : List ER.Code) => skewGcrd ER A b g :=
        (comp_skewGcrd A).comp Computable.snd Computable.fst
      have hbody : Computable₂ fun (g b : List ER.Code) =>
          [(skewRdivRrem ER A g (skewGcrd ER A b g)).1, skewGcrd ER A b g] :=
        Primrec.list_cons.to_comp.comp
          (Computable.fst.comp ((comp_skewRdivRrem A).comp Computable.fst hg))
          (Primrec.list_cons.to_comp.comp hg (Computable.const ([] : List (List ER.Code))))
      exact (Computable.option_casesOn O.comp_decide
        (Primrec.list_cons.to_comp.comp Computable.id
          (Computable.const ([] : List (List ER.Code))))
        hbody).of_eq fun g => by cases O.decide g <;> rfl
    exact computable_list_flatMap Computable.id (hone.comp Computable.snd).to₂
  have hsplit : Computable (splitPieceWithOracle O) :=
    computable_list_foldl
      (Primrec.list_range.to_comp.comp (comp_polyDeg ER))
      (Primrec.list_cons.to_comp.comp Computable.id (Computable.const ([] : List (List ER.Code))))
      (hpass.comp (Computable.fst.comp Computable.snd)).to₂
  let xCode : List ER.Code := [ER.zero, ER.one]
  have hnorm := comp_effNormalizeInput E
  have hpieces := (comp_effAlgCentral E hω hm).comp
    (Computable.fst.comp (Computable.snd.comp hnorm))
  have hlam := Computable.snd.comp (Computable.snd.comp hnorm)
  have hpieceStep : Computable fun g : List ER.Code =>
      if polyEqb ER g xCode then [xCode] else splitPieceWithOracle O g :=
    (Computable.cond ((comp_polyEqb ER).comp Computable.id (Computable.const xCode))
      (Computable.const [xCode]) hsplit).of_eq fun g => by simp [Bool.cond_eq_ite]
  have hfactors := computable_list_flatMap hpieces (hpieceStep.comp Computable.snd).to₂
  exact (Computable.cond (comp_polyIsZero ER)
    (Computable.const (ER.zero, ([] : List (List ER.Code))))
    (Computable.pair hlam hfactors)).of_eq fun F_in => by
    simp [algFactorCond, ER, xCode, Bool.cond_eq_ite]

/-- **Proposition 6** (`prop:conditionaldec`, `main.tex:1226–1240`): assuming an effective
algorithm (`EigenringOracle`) which on every monic irreducible-bound input `g ∈ K(t)[x; σ]` with
monic bound `π ≠ χ` either certifies that `E_g = End_{A_π}(M_g)` is a division algebra or returns
a nontrivial idempotent of `E_g`, full factorization in `K(t)[x; σ]` is decidable via the total
computable algorithm `algFactorCond O`. -/
theorem prop_conditionaldec {K : Type*} [Field K] [NumberField K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (O : EigenringOracle E hω hm) :
    let ER := effectiveRatFunc E
    let σ := dilationAutOverBase hω hm
    @Computable (List ER.Code) (ER.Code × List (List ER.Code))
      (@Primcodable.list _ ER.prim)
      (@Primcodable.prod _ _ ER.prim (@Primcodable.list _ (@Primcodable.list _ ER.prim)))
      (algFactorCond O) ∧
    ∀ (F_in : List ER.Code), skewVal ER σ F_in ≠ 0 →
      let out := algFactorCond O F_in
      ER.val out.1 ≠ 0 ∧
      (∀ h ∈ out.2, IsMonic (skewVal ER σ h) ∧ Irreducible (skewVal ER σ h)) ∧
      skewVal ER σ F_in = OreExtension.C (ER.val out.1) * (out.2.map (skewVal ER σ)).prod := by
  let ER := effectiveRatFunc E
  let σ := dilationAutOverBase hω hm
  refine ⟨comp_algFactorCond O, fun F_in hF => ?_⟩
  have hF_not0 : polyIsZero ER F_in = false :=
    Bool.eq_false_iff.mpr fun h => hF ((polyIsZero_iff_skewZero' (σ := σ) F_in).mp h)
  obtain ⟨_, _, hfM, _, hlam0, hFin_eq⟩ := effNormalizeInput_spec E hω hm hF
  obtain ⟨hcent_prod, hcent_pieces⟩ := effAlgCentral_spec E hω hm hfM
  let xCode : List ER.Code := [ER.zero, ER.one]
  have hxVal : skewVal ER σ xCode = OreExtension.X := skewVal_xCode' ER σ
  set pieces := effAlgCentral E hω hm (effNormalizeInput E F_in).2.1
  let mapPiece : List ER.Code → List (List ER.Code) := fun g =>
    if polyEqb ER g xCode then [xCode] else splitPieceWithOracle O g
  have hmap_spec : ∀ g ∈ pieces,
      ((mapPiece g).map (skewVal ER σ)).prod = skewVal ER σ g ∧
      ∀ h ∈ mapPiece g, IsMonic (skewVal ER σ h) ∧ Irreducible (skewVal ER σ h) := by
    intro g hg
    by_cases heq : polyEqb ER g xCode = true
    · have hgX : skewVal ER σ g = OreExtension.X := by
        rw [(polyEqb_iff_skewEq' (σ := σ) g xCode).mp heq, hxVal]
      simp only [mapPiece, heq, ↓reduceIte, List.map_singleton, List.prod_singleton,
        List.mem_singleton]
      exact ⟨hxVal.trans hgX.symm, fun h hh => hh ▸ ⟨hxVal ▸ isMonic_X, hxVal ▸ irreducible_X⟩⟩
    · simp only [mapPiece, heq]
      rcases hcent_pieces g hg with hX | ⟨hgM, hπ_irr, hπ_ne_X⟩
      · exfalso
        exact heq ((polyEqb_iff_skewEq' (σ := σ) g xCode).mpr (hX.trans hxVal.symm))
      · exact splitPieceWithOracle_spec O hgM rfl hπ_irr hπ_ne_X
  have hflat_prod : ∀ l : List (List ER.Code),
      (∀ g ∈ l, ((mapPiece g).map (skewVal ER σ)).prod = skewVal ER σ g) →
      ((l.flatMap mapPiece).map (skewVal ER σ)).prod = (l.map (skewVal ER σ)).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        hl a List.mem_cons_self, ih fun g hg => hl g (List.mem_cons_of_mem a hg)]
  have hout : algFactorCond O F_in = ((effNormalizeInput E F_in).2.2, pieces.flatMap mapPiece) := by
    simp [algFactorCond, ER, hF_not0, pieces, mapPiece, xCode]
  rw [hout]
  refine ⟨hlam0, fun h hh => ?_, ?_⟩
  · rw [List.mem_flatMap] at hh
    rcases hh with ⟨g, hg, hhg⟩
    exact (hmap_spec g hg).2 h hhg
  · rw [hflat_prod pieces fun g hg => (hmap_spec g hg).1, hcent_prod]
    exact hFin_eq

end ConditionalDecidability

end

end Papers.arxiv_2607_02751
