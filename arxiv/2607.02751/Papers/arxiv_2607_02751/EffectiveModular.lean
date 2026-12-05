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

public import Papers.arxiv_2607_02751.PrimeReduction
public import Papers.arxiv_2607_02751.EffectiveFiniteSkew
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Effective Specialization, Prime Reduction, Dedekind CRT, and Rational Reconstruction

This module formalizes the effective constructions required for Proposition 10.1(c)
(`prop:algstatus`, `main.tex:1177–1211`) of Mark Giesbrecht's paper *"On Factoring Quantum-Plane
Skew Polynomials over $\mathbb{Q}(\omega)(t)$"*:

- `effSpecCoeff` / `effSpecSkewPoly`: computable specialization of coefficients and skew
  polynomials from `K(t)[x; σ]` to `L_a[x; σ_a]` at a good specialization `T ↦ a`.
- `fixedIntBasis` / `intBasisVal` / `intBasisToField` / `intBasisToResidue`: effective encoding of
  algebraic integers `𝓞 L_a` via a fixed `ℤ`-basis and their images in `L_a` and `𝓞 L_a ⧸ p`.
- `effRedAtPrime` / `effRedSkewPoly`: total computable reduction of `L_a`-elements and skew
  polynomials in `L_a[x; σ_a]` modulo a nonzero prime ideal `p ⊂ 𝓞 L_a`, using the Dedekind
  valuation dichotomy `HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq`.
- `effDedekindCRT`: computable Dedekind Chinese Remainder Theorem reconstructing integral
  coordinate data in `𝓞 L_a` from finite-field residues modulo pairwise distinct inert primes
  `p_i ⊂ 𝓞 L_a` above distinct nonzero primes `q_i ⊂ 𝓞 K`.
- `effRatReconLa`: computable bounded rational reconstruction in `L_a` from CRT integral
  representatives, proposing candidate coefficients in `L_a` matching all modular images.
-/

open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

public section

section EffectiveSpecialization

/-! ### Computable Specialization `K(t)[x; σ] → L_a[x; σ_a]` -/

/-- Computable specialization of a rational function code `c ∈ K(t)` to `L_a = K[y] / (y^m - a)`,
after cancelling `gcd(num, denom)` in `K[t]`. -/
noncomputable def effSpecCoeff {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))]
    (c : (effectiveRatFunc E).Code) :
    (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
  let pq := effectiveRatFunc_parts E c
  let ELa := effectiveAdjoinRoot E (kummerPoly K m a)
  if polyIsZero E pq.2 then ELa.zero
  else
    let d := polyGcd E pq.1 pq.2
    let p' := (polyDivMod E pq.1 d).1
    let q' := (polyDivMod E pq.2 d).1
    ELa.div (effectiveAdjoinRoot_mk E (kummerPoly K m a) p')
      (effectiveAdjoinRoot_mk E (kummerPoly K m a) q')

/-- Computable coefficientwise specialization `K(t)[x; σ] → L_a[x; σ_a]`. -/
noncomputable def effSpecSkewPoly {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))]
    (g : List (effectiveRatFunc E).Code) :
    List (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
  g.map (effSpecCoeff E m a)

theorem comp_effSpecCoeff {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))] :
    @Computable (effectiveRatFunc E).Code
      (effectiveAdjoinRoot E (kummerPoly K m a)).Code
      (effectiveRatFunc E).prim (effectiveAdjoinRoot E (kummerPoly K m a)).prim
      (effSpecCoeff E m a) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  let _ : Primcodable (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
    (effectiveAdjoinRoot E (kummerPoly K m a)).prim
  let ELa := effectiveAdjoinRoot E (kummerPoly K m a)
  have hp : Computable fun c : (effectiveRatFunc E).Code => (effectiveRatFunc_parts E c).1 :=
    Computable.fst.comp (comp_effectiveRatFunc_parts E)
  have hq : Computable fun c : (effectiveRatFunc E).Code => (effectiveRatFunc_parts E c).2 :=
    Computable.snd.comp (comp_effectiveRatFunc_parts E)
  have hd : Computable fun c : (effectiveRatFunc E).Code =>
      polyGcd E (effectiveRatFunc_parts E c).1 (effectiveRatFunc_parts E c).2 :=
    (comp_polyGcd E).comp hp hq
  have hp' : Computable fun c : (effectiveRatFunc E).Code =>
      (polyDivMod E (effectiveRatFunc_parts E c).1
        (polyGcd E (effectiveRatFunc_parts E c).1 (effectiveRatFunc_parts E c).2)).1 :=
    Computable.fst.comp ((comp_polyDivMod E).comp hp hd)
  have hq' : Computable fun c : (effectiveRatFunc E).Code =>
      (polyDivMod E (effectiveRatFunc_parts E c).2
        (polyGcd E (effectiveRatFunc_parts E c).1 (effectiveRatFunc_parts E c).2)).1 :=
    Computable.fst.comp ((comp_polyDivMod E).comp hq hd)
  have hdiv : Computable fun c : (effectiveRatFunc E).Code =>
      ELa.div (effectiveAdjoinRoot_mk E (kummerPoly K m a)
          (polyDivMod E (effectiveRatFunc_parts E c).1
            (polyGcd E (effectiveRatFunc_parts E c).1 (effectiveRatFunc_parts E c).2)).1)
        (effectiveAdjoinRoot_mk E (kummerPoly K m a)
          (polyDivMod E (effectiveRatFunc_parts E c).2
            (polyGcd E (effectiveRatFunc_parts E c).1 (effectiveRatFunc_parts E c).2)).1) :=
    ELa.comp_div.comp ((comp_effectiveAdjoinRoot_mk E (kummerPoly K m a)).comp hp')
      ((comp_effectiveAdjoinRoot_mk E (kummerPoly K m a)).comp hq')
  exact (Computable.cond ((comp_polyIsZero E).comp hq) (Computable.const ELa.zero) hdiv).of_eq
    fun c => by simp [effSpecCoeff, ELa, Bool.cond_eq_ite]

theorem comp_effSpecSkewPoly {K : Type*} [Field K] (E : EffectiveField K)
    (m : ℕ) (a : K) [Fact (Irreducible (kummerPoly K m a))] :
    @Computable (List (effectiveRatFunc E).Code)
      (List (effectiveAdjoinRoot E (kummerPoly K m a)).Code)
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (@Primcodable.list _ (effectiveAdjoinRoot E (kummerPoly K m a)).prim)
      (effSpecSkewPoly E m a) := by
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  let _ : Primcodable (effectiveAdjoinRoot E (kummerPoly K m a)).Code :=
    (effectiveAdjoinRoot E (kummerPoly K m a)).prim
  exact computable_list_map Computable.id
    ((comp_effSpecCoeff E m a).comp Computable.snd).to₂

private theorem evalRatFuncAt_zero {K : Type*} [Field K] (a : K) :
    evalRatFuncAt K a 0 = 0 := by
  rw [evalRatFuncAt_eq_div, RatFunc.num_zero, Polynomial.eval_zero, zero_div]

private theorem evalRatFuncAt_one {K : Type*} [Field K] (a : K) :
    evalRatFuncAt K a 1 = 1 := by
  rw [evalRatFuncAt_eq_div, RatFunc.num_one, RatFunc.denom_one, Polynomial.eval_one, div_one]

private theorem evalRatFuncAt_C {K : Type*} [Field K] (a c : K) :
    evalRatFuncAt K a (RatFunc.C c) = c := by
  rw [evalRatFuncAt_eq_div, RatFunc.num_C, RatFunc.denom_C, Polynomial.eval_C,
    Polynomial.eval_one, div_one]

private theorem evalRatFuncAt_X {K : Type*} [Field K] (a : K) :
    evalRatFuncAt K a RatFunc.X = a := by
  rw [evalRatFuncAt_eq_div, RatFunc.num_X, RatFunc.denom_X, Polynomial.eval_X,
    Polynomial.eval_one, div_one]

private theorem centralBaseEquivRatFunc_algebraMap {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (f : K[X]) :
    ((centralBaseEquivRatFunc K hm (algebraMap K[X] (RatFunc K) f) : CentralBase K m) :
        RatFunc K) =
      algebraMap K[X] (RatFunc K) (f.comp (Polynomial.X ^ m)) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, AddMemClass.coe_add, Polynomial.add_comp, ihp, ihq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hC : ((centralBaseEquivRatFunc K hm (RatFunc.C c) : CentralBase K m) : RatFunc K) =
        RatFunc.C c := by
      rw [← RatFunc.algebraMap_eq_C]
      exact congrArg Subtype.val (AlgEquiv.commutes (centralBaseEquivRatFunc K hm) c)
    rw [hC, centralBaseEquivRatFunc_X K hm]

private theorem adjoinRoot_root_eq_theta {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) (a : K) :
    AdjoinRoot.root (kummerPoly K m a) = theta K m a := by
  have hne : kummerPoly K m a ≠ 0 := (kummerPoly_monic K hm a).ne_zero
  exact (AdjoinRoot.powerBasis_gen hne).symm.trans (powerBasis_gen_eq_theta K m a hne)

private theorem adjoinRoot_mk_comp_X_pow {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (a : K) (f : K[X]) :
    AdjoinRoot.mk (kummerPoly K m a) (f.comp (Polynomial.X ^ m)) =
      algebraMap K (KummerField K m a) (f.eval a) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, map_add, Polynomial.eval_add, ihp, ihq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hof : AdjoinRoot.of (kummerPoly K m a) c = algebraMap K (KummerField K m a) c := rfl
    rw [adjoinRoot_root_eq_theta hm a, hof, theta_pow]

private theorem ratFunc_C_mem_localizedBase {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (Δ : K[X]) (c : K) : RatFunc.C c ∈ LocalizedBase K hm Δ := by
  have hbc : ∀ j : Fin m, basisCoord K hm (RatFunc.C c) j =
      if (j : ℕ) = 0 then RatFunc.C c else 0 := by
    intro j
    refine basisCoord_unique K hm (r := fun k => if (k : ℕ) = 0 then RatFunc.C c else 0) ?_ j
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · have hC : ((centralBaseEquivRatFunc K hm (RatFunc.C c) : CentralBase K m) : RatFunc K) =
          RatFunc.C c := by
        rw [← RatFunc.algebraMap_eq_C]
        exact congrArg Subtype.val (AlgEquiv.commutes (centralBaseEquivRatFunc K hm) c)
      simp [hC]
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [mem_localizedBase_iff]
  intro j
  rw [hbc j, hasRegularDenom_iff]
  split_ifs
  · exact ⟨0, by simp [RatFunc.denom_C]⟩
  · exact ⟨0, by simp [RatFunc.denom_zero]⟩

private theorem ratFunc_X_mem_localizedBase {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (Δ : K[X]) : RatFunc.X ∈ LocalizedBase K hm Δ := by
  rw [mem_localizedBase_iff]
  by_cases hm1 : m = 1
  · subst hm1
    have hbc : ∀ j : Fin 1, basisCoord K hm RatFunc.X j = RatFunc.X := by
      intro j
      refine basisCoord_unique K hm (r := fun _ => RatFunc.X) ?_ j
      simp [centralBaseEquivRatFunc_X K hm]
    intro j
    rw [hbc j, hasRegularDenom_iff]
    exact ⟨0, by simp [RatFunc.denom_X]⟩
  · have h1m : 1 < m := by omega
    have hbc : ∀ j : Fin m, basisCoord K hm RatFunc.X j = if (j : ℕ) = 1 then 1 else 0 := by
      intro j
      refine basisCoord_unique K hm (r := fun k => if (k : ℕ) = 1 then 1 else 0) ?_ j
      rw [Finset.sum_eq_single (⟨1, h1m⟩ : Fin m)]
      · simp
      · intro k _ hk
        have hk1 : (k : ℕ) ≠ 1 := fun h1 => hk (Fin.ext h1)
        simp [hk1]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro j
    rw [hbc j, hasRegularDenom_iff]
    split_ifs
    · exact ⟨0, by simp [RatFunc.denom_one]⟩
    · exact ⟨0, by simp [RatFunc.denom_zero]⟩

private theorem algebraMap_mem_localizedBase {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (Δ : K[X]) (f : K[X]) : algebraMap K[X] (RatFunc K) f ∈ LocalizedBase K hm Δ := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact Subring.add_mem _ ihp ihq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
    exact Subring.mul_mem _ (ratFunc_C_mem_localizedBase hm Δ c)
      (Subring.pow_mem _ (ratFunc_X_mem_localizedBase hm Δ) n)

private theorem spACoeff_algebraMap {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    {Δ : K[X]} {a : K} (hΔ : Δ.eval a ≠ 0) (f : K[X]) :
    spACoeff hm hΔ ⟨algebraMap K[X] (RatFunc K) f, algebraMap_mem_localizedBase hm Δ f⟩ =
      AdjoinRoot.mk (kummerPoly K m a) f := by
  have hC : ∀ c : K, spACoeff hm hΔ ⟨RatFunc.C c, ratFunc_C_mem_localizedBase hm Δ c⟩ =
      algebraMap K (KummerField K m a) c := by
    intro c
    have hbc : ∀ j : Fin m, basisCoord K hm (RatFunc.C c) j =
        if (j : ℕ) = 0 then RatFunc.C c else 0 := by
      intro j
      refine basisCoord_unique K hm (r := fun k => if (k : ℕ) = 0 then RatFunc.C c else 0) ?_ j
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · have hC0 : ((centralBaseEquivRatFunc K hm (RatFunc.C c) : CentralBase K m) : RatFunc K) =
            RatFunc.C c := by
          rw [← RatFunc.algebraMap_eq_C]
          exact congrArg Subtype.val (AlgEquiv.commutes (centralBaseEquivRatFunc K hm) c)
        simp [hC0]
      · intro k _ hk
        have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
        simp [hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [spACoeff_apply]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp [hbc, evalRatFuncAt_C]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hbc, hj0, evalRatFuncAt_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX : spACoeff hm hΔ ⟨RatFunc.X, ratFunc_X_mem_localizedBase hm Δ⟩ = theta K m a := by
    rw [spACoeff_apply]
    by_cases hm1 : m = 1
    · subst hm1
      have hbc : basisCoord K hm RatFunc.X ⟨0, hm⟩ = RatFunc.X := by
        refine basisCoord_unique K hm (r := fun _ => RatFunc.X) ?_ ⟨0, hm⟩
        simp [centralBaseEquivRatFunc_X K hm]
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
      have hbc0 : basisCoord K hm RatFunc.X 0 = RatFunc.X := hbc
      rw [hbc0, evalRatFuncAt_X]
      simpa [pow_one] using (theta_pow K 1 a).symm
    · have h1m : 1 < m := by omega
      have hbc : ∀ j : Fin m, basisCoord K hm RatFunc.X j = if (j : ℕ) = 1 then 1 else 0 := by
        intro j
        refine basisCoord_unique K hm (r := fun k => if (k : ℕ) = 1 then 1 else 0) ?_ j
        rw [Finset.sum_eq_single (⟨1, h1m⟩ : Fin m)]
        · simp
        · intro k _ hk
          have hk1 : (k : ℕ) ≠ 1 := fun h1 => hk (Fin.ext h1)
          simp [hk1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single (⟨1, h1m⟩ : Fin m)]
      · simp [hbc, evalRatFuncAt_one]
      · intro j _ hj
        have hj1 : (j : ℕ) ≠ 1 := fun h1 => hj (Fin.ext h1)
        simp [hbc, hj1, evalRatFuncAt_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hsub : (⟨algebraMap K[X] (RatFunc K) (p + q),
        algebraMap_mem_localizedBase hm Δ (p + q)⟩ : LocalizedBase K hm Δ) =
        ⟨algebraMap K[X] (RatFunc K) p, algebraMap_mem_localizedBase hm Δ p⟩ +
        ⟨algebraMap K[X] (RatFunc K) q, algebraMap_mem_localizedBase hm Δ q⟩ :=
      Subtype.ext (map_add _ p q)
    rw [hsub, map_add, map_add, ihp, ihq]
  | monomial n c =>
    have hsub : (⟨algebraMap K[X] (RatFunc K) (Polynomial.monomial n c),
        algebraMap_mem_localizedBase hm Δ (Polynomial.monomial n c)⟩ : LocalizedBase K hm Δ) =
        ⟨RatFunc.C c, ratFunc_C_mem_localizedBase hm Δ c⟩ *
        ⟨RatFunc.X, ratFunc_X_mem_localizedBase hm Δ⟩ ^ n := by
      apply Subtype.ext
      change algebraMap K[X] (RatFunc K) (Polynomial.monomial n c) = RatFunc.C c * RatFunc.X ^ n
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
    rw [hsub, map_mul, map_pow, hC c, hX, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, adjoinRoot_root_eq_theta hm a]
    rfl

private theorem exists_pow_comp_mul_mem_poly {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    {Δ : K[X]} {z : RatFunc K} (hz : z ∈ LocalizedBase K hm Δ) :
    ∃ (N : ℕ) (P : K[X]),
      algebraMap K[X] (RatFunc K) (Δ.comp (Polynomial.X ^ m) ^ N) * z =
        algebraMap K[X] (RatFunc K) P := by
  have hz' : ∀ j : Fin m, ∃ k : ℕ, (basisCoord K hm z j).denom ∣ Δ ^ k :=
    fun j => (hasRegularDenom_iff K Δ _).mp ((mem_localizedBase_iff K hm Δ z).mp hz j)
  choose ks hks using hz'
  let N : ℕ := Finset.univ.sum ks
  have hterm : ∀ j : Fin m, ∃ Pj : K[X],
      algebraMap K[X] (RatFunc K) (Δ.comp (Polynomial.X ^ m) ^ N) *
        (((centralBaseEquivRatFunc K hm (basisCoord K hm z j) : CentralBase K m) : RatFunc K) *
          RatFunc.X ^ (j : ℕ)) = algebraMap K[X] (RatFunc K) Pj := by
    intro j
    rcases hks j with ⟨qj, hqj⟩
    have hle : ks j ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    let rj : K[X] := qj * Δ ^ (N - ks j)
    have hmul_T : algebraMap K[X] (RatFunc K) (Δ ^ N) * basisCoord K hm z j =
        algebraMap K[X] (RatFunc K) (rj * (basisCoord K hm z j).num) := by
      have hden_ne : algebraMap K[X] (RatFunc K) (basisCoord K hm z j).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      have hΔN : Δ ^ N = rj * (basisCoord K hm z j).denom := by
        dsimp only [rj]
        calc Δ ^ N = Δ ^ ks j * Δ ^ (N - ks j) := by rw [← pow_add, Nat.add_sub_of_le hle]
          _ = ((basisCoord K hm z j).denom * qj) * Δ ^ (N - ks j) := by rw [hqj]
          _ = qj * Δ ^ (N - ks j) * (basisCoord K hm z j).denom := by ring
      calc algebraMap K[X] (RatFunc K) (Δ ^ N) * basisCoord K hm z j
          = algebraMap K[X] (RatFunc K) rj *
              (algebraMap K[X] (RatFunc K) (basisCoord K hm z j).denom *
                (algebraMap K[X] (RatFunc K) (basisCoord K hm z j).num /
                  algebraMap K[X] (RatFunc K) (basisCoord K hm z j).denom)) := by
            rw [hΔN, map_mul, mul_assoc, RatFunc.num_div_denom]
        _ = algebraMap K[X] (RatFunc K) (rj * (basisCoord K hm z j).num) := by
            rw [mul_div_cancel₀ _ hden_ne, ← map_mul]
    have hmap := congrArg
      (fun x => ((centralBaseEquivRatFunc K hm x : CentralBase K m) : RatFunc K)) hmul_T
    simp only [map_mul, MulMemClass.coe_mul, centralBaseEquivRatFunc_algebraMap hm,
      Polynomial.pow_comp] at hmap
    refine ⟨(rj * (basisCoord K hm z j).num).comp (Polynomial.X ^ m) * Polynomial.X ^ (j : ℕ), ?_⟩
    rw [← mul_assoc, hmap, ← map_mul, ← Polynomial.mul_comp, map_mul, map_pow,
      RatFunc.algebraMap_X]
  choose Ps hPs using hterm
  refine ⟨N, ∑ j : Fin m, Ps j, ?_⟩
  conv_lhs => rw [eq_sum_basisCoord K hm z]
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => hPs j

theorem effSpecCoeff_val {K : Type*} [Field K] (E : EffectiveField K) {m : ℕ} (hm : 0 < m)
    {Δ : K[X]} {a : K} (hΔ : Δ.eval a ≠ 0) [Fact (Irreducible (kummerPoly K m a))]
    {c : (effectiveRatFunc E).Code}
    (hc : (effectiveRatFunc E).val c ∈ LocalizedBase K hm Δ) :
    (effectiveAdjoinRoot E (kummerPoly K m a)).val (effSpecCoeff E m a c) =
      spACoeff hm hΔ ⟨(effectiveRatFunc E).val c, hc⟩ := by
  classical
  let ELa := effectiveAdjoinRoot E (kummerPoly K m a)
  unfold effSpecCoeff
  set pq := effectiveRatFunc_parts E c
  have hval_c : (effectiveRatFunc E).val c =
      algebraMap K[X] (RatFunc K) (polyVal E pq.1) /
        algebraMap K[X] (RatFunc K) (polyVal E pq.2) :=
    (effectiveRatFunc_parts_val E c).symm
  by_cases hq0 : polyIsZero E pq.2 = true
  · simp only [hq0, ↓reduceIte]
    have hq_eq0 : polyVal E pq.2 = 0 := (polyIsZero_iff E pq.2).mp hq0
    have hc0 : (effectiveRatFunc E).val c = 0 := by rw [hval_c, hq_eq0, map_zero, div_zero]
    have hsub0 : (⟨(effectiveRatFunc E).val c, hc⟩ : LocalizedBase K hm Δ) = 0 := Subtype.ext hc0
    rw [hsub0, map_zero]
    exact ELa.val_zero
  · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    have hq_ne0 : polyVal E pq.2 ≠ 0 := fun h => hq0 ((polyIsZero_iff E pq.2).mpr h)
    set d := polyGcd E pq.1 pq.2
    obtain ⟨hd_p, hd_q, hd_univ, hd_monic⟩ := polyGcd_spec E pq.1 pq.2
    have hd_ne0 : polyVal E d ≠ 0 := (hd_monic (Or.inr hq_ne0)).ne_zero
    set p' := (polyDivMod E pq.1 d).1
    set q' := (polyDivMod E pq.2 d).1
    have hp_eq : polyVal E pq.1 = polyVal E p' * polyVal E d := by
      have hdm := polyDivMod_spec E pq.1 d
      rcases hd_p with ⟨r, hr⟩
      have hrem0 : polyVal E (polyDivMod E pq.1 d).2 = 0 := by
        have hdvd_rem : polyVal E d ∣ polyVal E (polyDivMod E pq.1 d).2 := by
          have : polyVal E (polyDivMod E pq.1 d).2 = polyVal E d * (r - polyVal E p') := by
            have := hdm.1
            rw [hr] at this
            linear_combination -this
          exact ⟨r - polyVal E p', this⟩
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
        have hlt := (hdm.2 hd_ne0).resolve_left hne
        omega
      simpa [p', hrem0] using hdm.1
    have hq_eq : polyVal E pq.2 = polyVal E q' * polyVal E d := by
      have hdm := polyDivMod_spec E pq.2 d
      rcases hd_q with ⟨r, hr⟩
      have hrem0 : polyVal E (polyDivMod E pq.2 d).2 = 0 := by
        have hdvd_rem : polyVal E d ∣ polyVal E (polyDivMod E pq.2 d).2 := by
          have : polyVal E (polyDivMod E pq.2 d).2 = polyVal E d * (r - polyVal E q') := by
            have := hdm.1
            rw [hr] at this
            linear_combination -this
          exact ⟨r - polyVal E q', this⟩
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
        have hlt := (hdm.2 hd_ne0).resolve_left hne
        omega
      simpa [q', hrem0] using hdm.1
    have hq'_ne0 : polyVal E q' ≠ 0 := fun h => hq_ne0 (by rw [hq_eq, h, zero_mul])
    have hcop : IsCoprime (polyVal E p') (polyVal E q') := by
      refine EuclideanDomain.gcd_isUnit_iff.mp ?_
      set g0 := EuclideanDomain.gcd (polyVal E p') (polyVal E q')
      have hg_dvd_d : g0 * polyVal E d ∣ polyVal E d :=
        hd_univ (g0 * polyVal E d)
          (by rw [hp_eq]; exact mul_dvd_mul_right (EuclideanDomain.gcd_dvd_left _ _) _)
          (by rw [hq_eq]; exact mul_dvd_mul_right (EuclideanDomain.gcd_dvd_right _ _) _)
      rcases hg_dvd_d with ⟨t, ht⟩
      have hgt : g0 * t = 1 := mul_right_cancel₀ hd_ne0 (by linear_combination -ht)
      exact isUnit_iff_exists_inv.mpr ⟨t, hgt⟩
    have hz_eq : algebraMap K[X] (RatFunc K) (polyVal E q') * (effectiveRatFunc E).val c =
        algebraMap K[X] (RatFunc K) (polyVal E p') := by
      rw [hval_c, hp_eq, hq_eq, map_mul, map_mul,
        mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hd_ne0),
        mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hq'_ne0)]
    obtain ⟨N, P, hNP⟩ := exists_pow_comp_mul_mem_poly hm hc
    have hmul_poly : polyVal E p' * Δ.comp (Polynomial.X ^ m) ^ N = polyVal E q' * P := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, map_mul, ← hz_eq, ← hNP]
      ring
    have hq'_dvd : polyVal E q' ∣ Δ.comp (Polynomial.X ^ m) ^ N :=
      hcop.symm.dvd_of_dvd_mul_left ⟨P, hmul_poly⟩
    have hmk_q'_ne0 : AdjoinRoot.mk (kummerPoly K m a) (polyVal E q') ≠ 0 := by
      intro hz0
      rcases hq'_dvd with ⟨t, ht⟩
      have h0 : AdjoinRoot.mk (kummerPoly K m a) (Δ.comp (Polynomial.X ^ m) ^ N) = 0 := by
        rw [ht, map_mul, hz0, zero_mul]
      rw [map_pow, adjoinRoot_mk_comp_X_pow hm a Δ, ← map_pow] at h0
      have hpow0 : Δ.eval a ^ N = 0 :=
        (map_eq_zero_iff (algebraMap K (KummerField K m a)) (RingHom.injective _)).mp h0
      exact pow_ne_zero N hΔ hpow0
    have hsp_eq : AdjoinRoot.mk (kummerPoly K m a) (polyVal E q') *
        spACoeff hm hΔ ⟨(effectiveRatFunc E).val c, hc⟩ =
        AdjoinRoot.mk (kummerPoly K m a) (polyVal E p') := by
      rw [← spACoeff_algebraMap hm hΔ (polyVal E q'), ← spACoeff_algebraMap hm hΔ (polyVal E p'),
        ← map_mul]
      congr 1
      exact Subtype.ext hz_eq
    rw [ELa.val_div, effectiveAdjoinRoot_mk_val, effectiveAdjoinRoot_mk_val]
    exact ((eq_div_iff hmk_q'_ne0).mpr (by rw [mul_comm]; exact hsp_eq)).symm

theorem effSpecSkewPoly_val {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {Δ : K[X]} {a : K} (hΔ : Δ.eval a ≠ 0) [Fact (Irreducible (kummerPoly K m a))]
    {g : List (effectiveRatFunc E).Code}
    (hg : HasCoeffsIn Δ (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g)) :
    skewVal (effectiveAdjoinRoot E (kummerPoly K m a)) (sigmaA hω hm a) (effSpecSkewPoly E m a g) =
      specSkewPoly hω hm (a := a)
        (skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm) g) := by
  let ER := effectiveRatFunc E
  let ELa := effectiveAdjoinRoot E (kummerPoly K m a)
  have hg' := (hasCoeffsIn_iff Δ _).mp hg
  ext i
  rw [skewVal_coeff, coeff_specSkewPoly]
  rw [← spACoeff_apply hm hΔ ⟨(skewVal ER (dilationAutOverBase hω hm) g).coeff i, hg' i⟩]
  by_cases hi : i < g.length
  · have hget : (effSpecSkewPoly E m a g).getD i ELa.zero =
        effSpecCoeff E m a (g.getD i ER.zero) := by
      rw [effSpecSkewPoly, list_getD_of_lt _ _ (by simp [hi]), List.getElem_map,
        list_getD_of_lt _ _ hi]
    have hcoeff_i : ER.val (g.getD i ER.zero) =
        (skewVal ER (dilationAutOverBase hω hm) g).coeff i :=
      (skewVal_coeff (σ := dilationAutOverBase hω hm) g i).symm
    rw [hget, effSpecCoeff_val E hm hΔ (hcoeff_i.symm ▸ hg' i)]
    congr 1; exact Subtype.ext hcoeff_i
  · have hge : g.length ≤ i := not_lt.mp hi
    rw [effSpecSkewPoly, list_getD_of_le _ _ (by simp [hge]), ELa.val_zero]
    have hc0 : (skewVal ER (dilationAutOverBase hω hm) g).coeff i = 0 := by
      rw [skewVal_coeff, list_getD_of_le _ _ hge, ER.val_zero]
    have hsub0 : (⟨(skewVal ER (dilationAutOverBase hω hm) g).coeff i, hg' i⟩ :
        LocalizedBase K hm Δ) = 0 := Subtype.ext hc0
    rw [hsub0, map_zero]

end EffectiveSpecialization

section FixedIntegralBasis

/-! ### Fixed Integral Basis Encoding of `𝓞 L` -/

/-- Signed integer decoded from a `(sign, natAbs)` pair `(Bool × ℕ)`. -/
def pairToInt (s : Bool × ℕ) : ℤ :=
  if s.1 then -(s.2 : ℤ) else (s.2 : ℤ)

/-- Canonical `(sign, natAbs)` pair representing an integer `z : ℤ`. -/
def intToPair (z : ℤ) : Bool × ℕ :=
  if z < 0 then (true, z.natAbs) else (false, z.natAbs)

theorem pairToInt_intToPair (z : ℤ) : pairToInt (intToPair z) = z := by
  by_cases h : z < 0
  · simp [pairToInt, intToPair, h, Int.ofNat_natAbs_of_nonpos (le_of_lt h)]
  · simp [pairToInt, intToPair, h, Int.natAbs_of_nonneg (not_lt.mp h)]

/-- Rank of `𝓞 L` over `ℤ`. -/
noncomputable abbrev intBasisRank (L : Type*) [Field L] [NumberField L] : ℕ :=
  Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L))

/-- Fixed `ℤ`-basis of the ring of integers `𝓞 L` of a number field `L`, indexed by `Fin N`. -/
noncomputable def fixedIntBasis (L : Type*) [Field L] [NumberField L] :
    Module.Basis (Fin (intBasisRank L)) ℤ (𝓞 L) :=
  (NumberField.RingOfIntegers.basis L).reindex (Fintype.equivFin _)

/-- Element of `𝓞 L` represented by a list of signed integer coordinates in `fixedIntBasis L`. -/
noncomputable def intBasisVal (L : Type*) [Field L] [NumberField L]
    (cs : List (Bool × ℕ)) : 𝓞 L :=
  ∑ k : Fin (intBasisRank L),
    pairToInt (cs.getD k.1 (false, 0)) • fixedIntBasis L k

theorem intBasisVal_surj (L : Type*) [Field L] [NumberField L] (x : 𝓞 L) :
    ∃ cs : List (Bool × ℕ), intBasisVal L cs = x := by
  let cs : List (Bool × ℕ) := (List.range (intBasisRank L)).map fun k =>
    if hk : k < intBasisRank L then intToPair ((fixedIntBasis L).repr x ⟨k, hk⟩) else (false, 0)
  refine ⟨cs, ?_⟩
  rw [intBasisVal]
  have hsum : ∑ k : Fin (intBasisRank L), pairToInt (cs.getD k.1 (false, 0)) • fixedIntBasis L k =
      ∑ k : Fin (intBasisRank L), (fixedIntBasis L).repr x k • fixedIntBasis L k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hget : cs.getD k.1 (false, 0) = intToPair ((fixedIntBasis L).repr x k) := by
      rw [list_getD_of_lt _ _ (by simp [cs, k.isLt])]
      simp [cs, k.isLt]
    rw [hget, pairToInt_intToPair]
  rw [hsum, (fixedIntBasis L).sum_repr x]

/-- Computable encoding of a signed integer `(b, n)` into an effective field `E`. -/
def signedIntToField {F : Type*} [Field F] (E : EffectiveField F) (s : Bool × ℕ) : E.Code :=
  cond s.1 (E.neg (natCode E s.2)) (natCode E s.2)

theorem val_signedIntToField {F : Type*} [Field F] (E : EffectiveField F) (s : Bool × ℕ) :
    E.val (signedIntToField E s) = (pairToInt s : F) := by
  rcases s with ⟨b, n⟩
  cases b <;> simp [signedIntToField, pairToInt, E.val_neg, val_natCode]

theorem comp_signedIntToField {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (Bool × ℕ) E.Code _ E.prim (signedIntToField E) := by
  let _ : Primcodable E.Code := E.prim
  exact Computable.cond Computable.fst
    (E.comp_neg.comp ((comp_natCode E).comp Computable.snd))
    ((comp_natCode E).comp Computable.snd)

/-- Precomputed list of `EL.Code` representatives for the elements of `fixedIntBasis L` in `L`. -/
noncomputable def intBasisFieldCodes {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) : List EL.Code :=
  (List.range (intBasisRank L)).map fun k =>
    if hk : k < intBasisRank L then EL.rep ((fixedIntBasis L ⟨k, hk⟩ : 𝓞 L) : L) else EL.zero

/-- Computable map sending signed `ℤ`-basis coordinates to the code of the algebraic integer
inside `L`. -/
noncomputable def intBasisToField {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (cs : List (Bool × ℕ)) : EL.Code :=
  EL.sumList ((List.range (intBasisRank L)).map fun k =>
    EL.mul (signedIntToField EL (cs.getD k (false, 0)))
      ((intBasisFieldCodes EL).getD k EL.zero))

private theorem list_sum_map_range_eq_finset' {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

theorem val_intBasisToField {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (cs : List (Bool × ℕ)) :
    EL.val (intBasisToField EL cs) = ((intBasisVal L cs : 𝓞 L) : L) := by
  rw [intBasisToField, EL.val_sumList, List.map_map, list_sum_map_range_eq_finset', intBasisVal]
  change _ = algebraMap (𝓞 L) L (∑ k : Fin (intBasisRank L),
    pairToInt (cs.getD k.1 (false, 0)) • fixedIntBasis L k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, EL.val_mul, val_signedIntToField]
  have hcode : (intBasisFieldCodes EL).getD k.1 EL.zero =
      EL.rep ((fixedIntBasis L k : 𝓞 L) : L) := by
    rw [list_getD_of_lt _ _ (by simp [intBasisFieldCodes, k.isLt])]
    simp [intBasisFieldCodes, k.isLt]
  rw [hcode, EL.val_rep, map_zsmul, zsmul_eq_mul]

theorem comp_intBasisToField {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) :
    @Computable (List (Bool × ℕ)) EL.Code _ EL.prim (intBasisToField EL) := by
  let _ : Primcodable EL.Code := EL.prim
  exact EL.comp_sumList.comp (computable_list_map
    (Computable.const (List.range (intBasisRank L)))
    (EL.comp_mul.comp
      ((comp_signedIntToField EL).comp
        ((Primrec.list_getD (false, 0)).to_comp.comp Computable.fst Computable.snd))
      ((Primrec.list_getD EL.zero).to_comp.comp
        (Computable.const (intBasisFieldCodes EL)) Computable.snd)).to₂)

/-- Precomputed list of residue-field codes for `fixedIntBasis L` modulo a maximal ideal `p`. -/
noncomputable def intBasisResidueCodes {L : Type*} [Field L] [NumberField L]
    (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)] :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    List (effectiveFiniteField (𝓞 L ⧸ p)).Code :=
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  (List.range (intBasisRank L)).map fun k =>
    if hk : k < intBasisRank L then EF.rep (Ideal.Quotient.mk p (fixedIntBasis L ⟨k, hk⟩))
    else EF.zero

/-- Computable map sending signed `ℤ`-basis coordinates to the residue code modulo `p`. -/
noncomputable def intBasisToResidue {L : Type*} [Field L] [NumberField L]
    (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)] (cs : List (Bool × ℕ)) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    (effectiveFiniteField (𝓞 L ⧸ p)).Code :=
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  EF.sumList ((List.range (intBasisRank L)).map fun k =>
    EF.mul (signedIntToField EF (cs.getD k (false, 0)))
      ((intBasisResidueCodes p).getD k EF.zero))

theorem val_intBasisToResidue {L : Type*} [Field L] [NumberField L]
    (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)] (cs : List (Bool × ℕ)) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    (effectiveFiniteField (𝓞 L ⧸ p)).val (intBasisToResidue p cs) =
      Ideal.Quotient.mk p (intBasisVal L cs) := by
  intro _
  rw [intBasisToResidue, (effectiveFiniteField (𝓞 L ⧸ p)).val_sumList, List.map_map,
    list_sum_map_range_eq_finset', intBasisVal, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, (effectiveFiniteField (𝓞 L ⧸ p)).val_mul, val_signedIntToField]
  have hcode : (intBasisResidueCodes p).getD k.1 (effectiveFiniteField (𝓞 L ⧸ p)).zero =
      (effectiveFiniteField (𝓞 L ⧸ p)).rep (Ideal.Quotient.mk p (fixedIntBasis L k)) := by
    rw [list_getD_of_lt _ _ (by simp [intBasisResidueCodes, k.isLt])]
    simp [intBasisResidueCodes, k.isLt]
  rw [hcode, (effectiveFiniteField (𝓞 L ⧸ p)).val_rep, map_zsmul, zsmul_eq_mul]

theorem comp_intBasisToResidue {L : Type*} [Field L] [NumberField L]
    (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)] :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    @Computable (List (Bool × ℕ)) (effectiveFiniteField (𝓞 L ⧸ p)).Code _
      (effectiveFiniteField (𝓞 L ⧸ p)).prim (intBasisToResidue p) := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let _ : Primcodable EF.Code := EF.prim
  exact EF.comp_sumList.comp (computable_list_map
    (Computable.const (List.range (intBasisRank L)))
    (EF.comp_mul.comp
      ((comp_signedIntToField EF).comp
        ((Primrec.list_getD (false, 0)).to_comp.comp Computable.fst Computable.snd))
      ((Primrec.list_getD EF.zero).to_comp.comp
        (Computable.const (intBasisResidueCodes p)) Computable.snd)).to₂)

end FixedIntegralBasis

section EffectivePrimeReduction

/-! ### Total Computable Reduction Modulo a Nonzero Prime Ideal `p ⊂ 𝓞 L` -/

private noncomputable def effRedAtPrimeCheck {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (c : EL.Code) (uv : List (Bool × ℕ) × List (Bool × ℕ)) : Bool :=
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  EL.eqb (EL.mul (intBasisToField EL uv.2) c) (intBasisToField EL uv.1) &&
    (!(EF.isZero (intBasisToResidue p uv.2)) || !(EF.isZero (intBasisToResidue p uv.1)))

private theorem effRedAtPrimeCheck_dom {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) (c : EL.Code) :
    ∃ uv : List (Bool × ℕ) × List (Bool × ℕ), effRedAtPrimeCheck EL p c uv = true := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨p, inferInstance, hp0⟩
  obtain ⟨n, d, hcase⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (EL.val c)
  have hd_not_mem : (d : 𝓞 L) ∉ p := d.2
  have hd_ne0 : Ideal.Quotient.mk p (d : 𝓞 L) ≠ 0 :=
    fun h => hd_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rcases hcase with h1 | h2
  · obtain ⟨uc, huc⟩ := intBasisVal_surj L n
    obtain ⟨vc, hvc⟩ := intBasisVal_surj L d.1
    refine ⟨(uc, vc), ?_⟩
    simp only [effRedAtPrimeCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      EL.eqb_iff, EL.val_mul, val_intBasisToField, huc, hvc]
    refine ⟨by rw [mul_comm]; exact h1, Or.inl ?_⟩
    cases hval : EF.isZero (intBasisToResidue p vc) with
    | false => rfl
    | true =>
      have h0 := (EF.isZero_iff _).mp hval
      rw [val_intBasisToResidue, hvc] at h0
      exact absurd h0 hd_ne0
  · obtain ⟨uc, huc⟩ := intBasisVal_surj L d.1
    obtain ⟨vc, hvc⟩ := intBasisVal_surj L n
    refine ⟨(uc, vc), ?_⟩
    simp only [effRedAtPrimeCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      EL.eqb_iff, EL.val_mul, val_intBasisToField, huc, hvc]
    refine ⟨by rw [mul_comm]; exact h2, Or.inr ?_⟩
    cases hval : EF.isZero (intBasisToResidue p uc) with
    | false => rfl
    | true =>
      have h0 := (EF.isZero_iff _).mp hval
      rw [val_intBasisToResidue, huc] at h0
      exact absurd h0 hd_ne0

/-- Total computable reduction of `L`-elements modulo a nonzero prime ideal `p ⊂ 𝓞 L`: returns
`some r` representing `redAtPrime p ⟨x, _⟩` when `x ∈ IntegralAtPrime p`, and `none` otherwise. -/
noncomputable def effRedAtPrime {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) (c : EL.Code) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    Option (effectiveFiniteField (𝓞 L ⧸ p)).Code :=
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let _ : Primcodable EL.Code := EL.prim
  let uv := searchWitness (effRedAtPrimeCheck EL p) (effRedAtPrimeCheck_dom EL p hp0) c
  if !(EF.isZero (intBasisToResidue p uv.2)) then
    some (EF.div (intBasisToResidue p uv.1) (intBasisToResidue p uv.2))
  else none

theorem effRedAtPrime_spec {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) (c : EL.Code) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    (∀ r, effRedAtPrime EL p hp0 c = some r →
      ∃ hc : EL.val c ∈ IntegralAtPrime p,
        (effectiveFiniteField (𝓞 L ⧸ p)).val r = redAtPrime p ⟨EL.val c, hc⟩) ∧
    (effRedAtPrime EL p hp0 c = none → EL.val c ∉ IntegralAtPrime p) := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let _ : Primcodable EL.Code := EL.prim
  set uv := searchWitness (effRedAtPrimeCheck EL p) (effRedAtPrimeCheck_dom EL p hp0) c
  have hsp : effRedAtPrimeCheck EL p c uv = true :=
    searchWitness_spec (effRedAtPrimeCheck EL p) (effRedAtPrimeCheck_dom EL p hp0) c
  simp only [effRedAtPrimeCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    EL.eqb_iff, EL.val_mul, val_intBasisToField] at hsp
  rcases hsp with ⟨heq, hor⟩
  constructor
  · intro r hr
    unfold effRedAtPrime at hr
    dsimp only at hr
    cases hv : EF.isZero (intBasisToResidue p uv.2) with
    | false =>
      change (if (!EF.isZero (intBasisToResidue p uv.2)) = true then
        some (EF.div (intBasisToResidue p uv.1) (intBasisToResidue p uv.2)) else none) = some r
        at hr
      simp only [hv, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
      have hv_ne0 : Ideal.Quotient.mk p (intBasisVal L uv.2) ≠ 0 := by
        intro hz
        have htrue := (EF.isZero_iff _).mpr (by rw [val_intBasisToResidue]; exact hz)
        exact Bool.false_ne_true (hv.symm.trans htrue)
      have hv_not_mem : intBasisVal L uv.2 ∉ p :=
        fun hmem => hv_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
      have hc_mem : EL.val c ∈ IntegralAtPrime p :=
        (mem_integralAtPrime_iff p _).mpr ⟨intBasisVal L uv.1, intBasisVal L uv.2, hv_not_mem, heq⟩
      refine ⟨hc_mem, ?_⟩
      rw [← hr, EF.val_div, val_intBasisToResidue, val_intBasisToResidue,
        redAtPrime_eq p ⟨EL.val c, hc_mem⟩ hv_not_mem heq, div_eq_mul_inv]
    | true =>
      change (if (!EF.isZero (intBasisToResidue p uv.2)) = true then
        some (EF.div (intBasisToResidue p uv.1) (intBasisToResidue p uv.2)) else none) = some r
        at hr
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hr
  · intro hnone
    unfold effRedAtPrime at hnone
    dsimp only at hnone
    have hv_true : (effectiveFiniteField (𝓞 L ⧸ p)).isZero (intBasisToResidue p uv.2) = true := by
      cases h : (effectiveFiniteField (𝓞 L ⧸ p)).isZero (intBasisToResidue p uv.2) with
      | false =>
        change (if (!(effectiveFiniteField (𝓞 L ⧸ p)).isZero (intBasisToResidue p uv.2)) = true
          then some ((effectiveFiniteField (𝓞 L ⧸ p)).div (intBasisToResidue p uv.1)
            (intBasisToResidue p uv.2))
          else none) = none at hnone
        simp [h] at hnone
      | true => rfl
    have hu_false : EF.isZero (intBasisToResidue p uv.1) = false :=
      hor.resolve_left (by simp [hv_true])
    have hv_mem : intBasisVal L uv.2 ∈ p := by
      have hz := (EF.isZero_iff _).mp hv_true
      rw [val_intBasisToResidue] at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hu_not_mem : intBasisVal L uv.1 ∉ p := by
      intro hmem
      have hz : EF.val (intBasisToResidue p uv.1) = 0 := by
        rw [val_intBasisToResidue]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      exact Bool.false_ne_true (hu_false.symm.trans ((EF.isZero_iff _).mpr hz))
    intro hmem_int
    rcases (mem_integralAtPrime_iff p _).mp hmem_int with ⟨n, d, hd_not_mem, hdx⟩
    have hmul_L : ((d * intBasisVal L uv.1 : 𝓞 L) : L) =
        ((intBasisVal L uv.2 * n : 𝓞 L) : L) := by
      push_cast
      calc (d : L) * (intBasisVal L uv.1 : L)
          = (d : L) * ((intBasisVal L uv.2 : L) * EL.val c) := by rw [heq]
        _ = (intBasisVal L uv.2 : L) * ((d : L) * EL.val c) := by ring
        _ = (intBasisVal L uv.2 : L) * (n : L) := by rw [hdx]
    have hmul_O : d * intBasisVal L uv.1 = intBasisVal L uv.2 * n := Subtype.ext hmul_L
    have hmem_prod : d * intBasisVal L uv.1 ∈ p := by
      rw [hmul_O]; exact Ideal.mul_mem_right n p hv_mem
    rcases (inferInstance : p.IsPrime).mem_or_mem hmem_prod with hd_m | hu_m
    · exact hd_not_mem hd_m
    · exact hu_not_mem hu_m

theorem effRedAtPrime_of_mem {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) {c : EL.Code} (hc : EL.val c ∈ IntegralAtPrime p) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    ∃ r, effRedAtPrime EL p hp0 c = some r ∧
      (effectiveFiniteField (𝓞 L ⧸ p)).val r = redAtPrime p ⟨EL.val c, hc⟩ := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  obtain ⟨hsome, hnone⟩ := effRedAtPrime_spec EL p hp0 c
  cases h : effRedAtPrime EL p hp0 c with
  | none => exact absurd hc (hnone h)
  | some r =>
    obtain ⟨_, hr⟩ := hsome r h
    exact ⟨r, rfl, hr⟩

theorem comp_effRedAtPrime {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    @Computable EL.Code (Option (effectiveFiniteField (𝓞 L ⧸ p)).Code)
      EL.prim (@Primcodable.option _ (effectiveFiniteField (𝓞 L ⧸ p)).prim)
      (effRedAtPrime EL p hp0) := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let _ : Primcodable EL.Code := EL.prim
  let _ : Primcodable EF.Code := EF.prim
  have hcheck : Computable₂ (effRedAtPrimeCheck EL p) := by
    have hu : Computable fun x : EL.Code × (List (Bool × ℕ) × List (Bool × ℕ)) => x.2.1 :=
      Computable.fst.comp Computable.snd
    have hv : Computable fun x : EL.Code × (List (Bool × ℕ) × List (Bool × ℕ)) => x.2.2 :=
      Computable.snd.comp Computable.snd
    have heq := EL.comp_eqb.comp
      (EL.comp_mul.comp ((comp_intBasisToField EL).comp hv) Computable.fst)
      ((comp_intBasisToField EL).comp hu)
    have hnz_v := Primrec.not.to_comp.comp
      (EF.comp_isZero.comp ((comp_intBasisToResidue p).comp hv))
    have hnz_u := Primrec.not.to_comp.comp
      (EF.comp_isZero.comp ((comp_intBasisToResidue p).comp hu))
    exact Primrec.and.to_comp.comp heq (Primrec.or.to_comp.comp hnz_v hnz_u)
  have hsw := computable_searchWitness hcheck (hdom := effRedAtPrimeCheck_dom EL p hp0)
  have hcond := Computable.cond
    (Primrec.not.to_comp.comp
      (EF.comp_isZero.comp ((comp_intBasisToResidue p).comp (Computable.snd.comp hsw))))
    (Primrec.option_some.to_comp.comp
      (EF.comp_div.comp
        ((comp_intBasisToResidue p).comp (Computable.fst.comp hsw))
        ((comp_intBasisToResidue p).comp (Computable.snd.comp hsw))))
    (Computable.const (none : Option EF.Code))
  exact hcond.of_eq fun c => by simp [effRedAtPrime, EF, Bool.cond_eq_ite]

/-- Total computable coefficientwise reduction of a skew polynomial code in `L[x; σ]` modulo `p`.
Non-integral coefficients default to `0` (matching `redSkewPoly`), and on `p`-integral polynomials
the result matches `redSkewPoly` identically. -/
noncomputable def effRedSkewPoly {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) (f : List EL.Code) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    List (effectiveFiniteField (𝓞 L ⧸ p)).Code :=
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  f.map fun c => (effRedAtPrime EL p hp0 c).getD (effectiveFiniteField (𝓞 L ⧸ p)).zero

theorem comp_effRedSkewPoly {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) (p : Ideal (𝓞 L)) [p.IsMaximal] [Fintype (𝓞 L ⧸ p)]
    (hp0 : p ≠ ⊥) :
    let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
    @Computable (List EL.Code) (List (effectiveFiniteField (𝓞 L ⧸ p)).Code)
      (@Primcodable.list _ EL.prim) (@Primcodable.list _ (effectiveFiniteField (𝓞 L ⧸ p)).prim)
      (effRedSkewPoly EL p hp0) := by
  let _ : Field (𝓞 L ⧸ p) := Ideal.Quotient.field p
  let EF := effectiveFiniteField (𝓞 L ⧸ p)
  let _ : Primcodable EL.Code := EL.prim
  let _ : Primcodable EF.Code := EF.prim
  have hgetD : Computable fun o : Option EF.Code => o.getD EF.zero :=
    (Computable.option_casesOn Computable.id (Computable.const EF.zero)
      Computable.snd.to₂).of_eq fun o => by cases o <;> rfl
  exact computable_list_map Computable.id
    (hgetD.comp ((comp_effRedAtPrime EL p hp0).comp Computable.snd)).to₂

theorem effRedSkewPoly_val {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : 𝓞 K}
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    [NumberField (KummerField K m (a : K))]
    (q : Ideal (𝓞 K)) [q.IsMaximal]
    (p : Ideal (𝓞 (KummerField K m (a : K)))) [p.IsMaximal] [p.LiesOver q]
    [Fintype (𝓞 (KummerField K m (a : K)) ⧸ p)]
    (hp0 : p ≠ ⊥)
    (hcard : (q.primesOver (𝓞 (KummerField K m (a : K)))).ncard = 1)
    {f : List (effectiveAdjoinRoot E (kummerPoly K m (a : K))).Code}
    (hf : ∀ i, (skewVal (effectiveAdjoinRoot E (kummerPoly K m (a : K)))
        (sigmaA hω hm (a : K)) f).coeff i ∈ IntegralAtPrime p) :
    let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
    let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
    skewVal (effectiveFiniteField (𝓞 (KummerField K m (a : K)) ⧸ p))
        (barSigmaA hω hm q p hcard)
        (effRedSkewPoly (effectiveAdjoinRoot E (kummerPoly K m (a : K))) p hp0 f) =
      redSkewPoly hω hm q p hcard
        (skewVal (effectiveAdjoinRoot E (kummerPoly K m (a : K))) (sigmaA hω hm (a : K)) f) := by
  let _ : Field (𝓞 K ⧸ q) := Ideal.Quotient.field q
  let _ : Field (𝓞 (KummerField K m (a : K)) ⧸ p) := Ideal.Quotient.field p
  let ELa := effectiveAdjoinRoot E (kummerPoly K m (a : K))
  let EF := effectiveFiniteField (𝓞 (KummerField K m (a : K)) ⧸ p)
  ext i
  rw [skewVal_coeff, coeff_redSkewPoly hω hm q p hcard _ i (hf i)]
  by_cases hi : i < f.length
  · have hget : (effRedSkewPoly ELa p hp0 f).getD i EF.zero =
        (effRedAtPrime ELa p hp0 (f.getD i ELa.zero)).getD EF.zero := by
      rw [effRedSkewPoly, list_getD_of_lt _ _ (by simp [hi]), List.getElem_map,
        list_getD_of_lt _ _ hi]
    have hci : ELa.val (f.getD i ELa.zero) =
        (skewVal ELa (sigmaA hω hm (a : K)) f).coeff i :=
      (skewVal_coeff (σ := sigmaA hω hm (a : K)) f i).symm
    obtain ⟨r, hr_eq, hr_val⟩ := effRedAtPrime_of_mem ELa p hp0 (hci.symm ▸ hf i)
    rw [hget, hr_eq, Option.getD_some, hr_val]
    congr 1; exact Subtype.ext hci
  · have hge : f.length ≤ i := not_lt.mp hi
    rw [effRedSkewPoly, list_getD_of_le _ _ (by simp [hge]), EF.val_zero]
    have hc0 : (skewVal ELa (sigmaA hω hm (a : K)) f).coeff i = 0 := by
      rw [skewVal_coeff, list_getD_of_le _ _ hge, ELa.val_zero]
    have hsub0 : (⟨(skewVal ELa (sigmaA hω hm (a : K)) f).coeff i, hf i⟩ :
        IntegralAtPrime p) = 0 := Subtype.ext hc0
    rw [hsub0, map_zero]

end EffectivePrimeReduction

section EffectiveDedekindCRTAndRatRecon

/-! ### Computable Dedekind CRT and Rational Reconstruction in `L_a` -/

/-- Canonical map from `ℕ` to finite-field codes of `F`, surjective onto all elements of `F`. -/
noncomputable def residueCodeOfNat (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (effectiveFiniteField F).Code :=
  (effectiveFiniteField_allCodes F).getD n (effectiveFiniteField F).zero

theorem comp_residueCodeOfNat (F : Type*) [Field F] [Fintype F] :
    @Computable ℕ (effectiveFiniteField F).Code _ (effectiveFiniteField F).prim
      (residueCodeOfNat F) := by
  let _ : Primcodable (effectiveFiniteField F).Code := (effectiveFiniteField F).prim
  exact (Primrec.list_getD (effectiveFiniteField F).zero).to_comp.comp
    (Computable.const (effectiveFiniteField_allCodes F)) Computable.id

theorem residueCodeOfNat_surj (F : Type*) [Field F] [Fintype F] (y : F) :
    ∃ n : ℕ, (effectiveFiniteField F).val (residueCodeOfNat F n) = y := by
  obtain ⟨c, hc_mem, hc_val⟩ := effectiveFiniteField_allCodes_surj F y
  obtain ⟨n, hn_lt, hn_eq⟩ := List.getElem_of_mem hc_mem
  refine ⟨n, ?_⟩
  rw [residueCodeOfNat, list_getD_of_lt _ _ hn_lt, hn_eq, hc_val]

private noncomputable def crtCheckPrefix {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ k, k ≤ r → List ℕ → List (Bool × ℕ) → Bool
  | 0, _, _, _ => true
  | k + 1, hk, ys, cs =>
    let i : Fin r := ⟨k, hk⟩
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    (effectiveFiniteField (𝓞 L ⧸ ps i)).eqb (intBasisToResidue (ps i) cs)
        (residueCodeOfNat (𝓞 L ⧸ ps i) (ys.getD k 0)) &&
      crtCheckPrefix ps hpMax hpFin k (Nat.le_of_succ_le hk) ys cs

private theorem crtCheckPrefix_iff {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ (k : ℕ) (hk : k ≤ r) (ys : List ℕ) (cs : List (Bool × ℕ)),
      crtCheckPrefix ps hpMax hpFin k hk ys cs = true ↔
        ∀ (i : Fin r), i.1 < k →
          let _ : (ps i).IsMaximal := hpMax i
          let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
          let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
          Ideal.Quotient.mk (ps i) (intBasisVal L cs) =
            (effectiveFiniteField (𝓞 L ⧸ ps i)).val
              (residueCodeOfNat (𝓞 L ⧸ ps i) (ys.getD i.1 0))
  | 0, _, _, _ => by simp [crtCheckPrefix]
  | k + 1, hk, ys, cs => by
    rw [crtCheckPrefix, Bool.and_eq_true,
      crtCheckPrefix_iff ps hpMax hpFin k (Nat.le_of_succ_le hk)]
    let ik : Fin r := ⟨k, hk⟩
    let _ : (ps ik).IsMaximal := hpMax ik
    let _ : Fintype (𝓞 L ⧸ ps ik) := hpFin ik
    let _ : Field (𝓞 L ⧸ ps ik) := Ideal.Quotient.field (ps ik)
    rw [(effectiveFiniteField (𝓞 L ⧸ ps ik)).eqb_iff, val_intBasisToResidue]
    constructor
    · rintro ⟨hk_eq, hprev⟩ i hi
      by_cases heq : i.1 = k
      · have hik : i = ik := Fin.ext heq
        subst hik; exact hk_eq
      · exact hprev i (by omega)
    · intro hall
      exact ⟨hall ik (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private theorem comp_crtCheckPrefix {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ (k : ℕ) (hk : k ≤ r), Computable₂ (crtCheckPrefix ps hpMax hpFin k hk)
  | 0, _ => Computable.const true
  | k + 1, hk => by
    let i : Fin r := ⟨k, hk⟩
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    let EFi := effectiveFiniteField (𝓞 L ⧸ ps i)
    let _ : Primcodable EFi.Code := EFi.prim
    have hcur : Computable₂ fun (ys : List ℕ) (cs : List (Bool × ℕ)) =>
        EFi.eqb (intBasisToResidue (ps i) cs)
          (residueCodeOfNat (𝓞 L ⧸ ps i) (ys.getD k 0)) :=
      EFi.comp_eqb.comp
        ((comp_intBasisToResidue (ps i)).comp Computable.snd)
        ((comp_residueCodeOfNat (𝓞 L ⧸ ps i)).comp
          ((Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const k)))
    exact Primrec.and.to_comp.comp hcur
      (comp_crtCheckPrefix ps hpMax hpFin k (Nat.le_of_succ_le hk))

private theorem effDedekindCRT_dom {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] {r : ℕ}
    (qs : Fin r → Ideal (𝓞 K)) (ps : Fin r → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs)
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    (ys : List ℕ) :
    ∃ cs : List (Bool × ℕ), crtCheckPrefix ps hpMax hpFin r le_rfl ys cs = true := by
  let target : ∀ i : Fin r, 𝓞 L ⧸ ps i := fun i =>
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    (effectiveFiniteField (𝓞 L ⧸ ps i)).val (residueCodeOfNat (𝓞 L ⧸ ps i) (ys.getD i.1 0))
  let eCRT := dedekindCRT qs ps hqp hpp hinj
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eCRT.symm target)
  obtain ⟨cs, hcs⟩ := intBasisVal_surj L x
  refine ⟨cs, (crtCheckPrefix_iff ps hpMax hpFin r le_rfl ys cs).mpr fun i _ => ?_⟩
  rw [hcs]
  have hev := congrFun (eCRT.apply_symm_apply target) i
  rw [← hx] at hev
  rw [dedekindCRT_mk] at hev
  exact hev

/-- Computable Dedekind Chinese Remainder Theorem in `𝓞 L`: given residue indices `ys : List ℕ`
for pairwise distinct nonzero primes `q_i ⊂ 𝓞 K` and primes `p_i ⊂ 𝓞 L` above `q_i`, returns
`ℤ`-basis coordinates of an algebraic integer `x ∈ 𝓞 L` satisfying `x ≡ y_i (mod p_i)` for all
`i : Fin r`. -/
noncomputable def effDedekindCRT {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] {r : ℕ}
    (qs : Fin r → Ideal (𝓞 K)) (ps : Fin r → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs)
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    (ys : List ℕ) : List (Bool × ℕ) :=
  searchWitness (crtCheckPrefix ps hpMax hpFin r le_rfl)
    (effDedekindCRT_dom qs ps hqp hpp hinj hpMax hpFin) ys

theorem effDedekindCRT_spec {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] {r : ℕ}
    (qs : Fin r → Ideal (𝓞 K)) (ps : Fin r → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs)
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    (ys : List ℕ) (i : Fin r) :
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    Ideal.Quotient.mk (ps i) (intBasisVal L
        (effDedekindCRT qs ps hqp hpp hinj hpMax hpFin ys)) =
      (effectiveFiniteField (𝓞 L ⧸ ps i)).val
        (residueCodeOfNat (𝓞 L ⧸ ps i) (ys.getD i.1 0)) :=
  (crtCheckPrefix_iff ps hpMax hpFin r le_rfl ys _).mp
    (searchWitness_spec (crtCheckPrefix ps hpMax hpFin r le_rfl)
      (effDedekindCRT_dom qs ps hqp hpp hinj hpMax hpFin) ys) i i.isLt

theorem comp_effDedekindCRT {K L : Type*} [Field K]
    [Field L] [NumberField L] [Algebra K L] {r : ℕ}
    (qs : Fin r → Ideal (𝓞 K)) (ps : Fin r → Ideal (𝓞 L))
    (hqp : ∀ i, (qs i).IsPrime ∧ qs i ≠ ⊥)
    (hpp : ∀ i, (ps i).IsPrime ∧ (ps i).LiesOver (qs i))
    (hinj : Function.Injective qs)
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    Computable (effDedekindCRT qs ps hqp hpp hinj hpMax hpFin) :=
  computable_searchWitness (comp_crtCheckPrefix ps hpMax hpFin r le_rfl)

/-- Finite list of all signed integer codes `(b, n)` with `|pairToInt (b, n)| ≤ B`. -/
def allBoundedSignedInts (B : ℕ) : List (Bool × ℕ) :=
  (List.range (B + 1)).flatMap fun n => [(false, n), (true, n)]

theorem mem_allBoundedSignedInts_of_abs_le {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) :
    ∃ s ∈ allBoundedSignedInts B, pairToInt s = z := by
  refine ⟨intToPair z, ?_, pairToInt_intToPair z⟩
  rw [allBoundedSignedInts, List.mem_flatMap]
  refine ⟨z.natAbs, List.mem_range.mpr (Nat.lt_succ_of_le hz), ?_⟩
  unfold intToPair
  split_ifs <;> simp

theorem comp_allBoundedSignedInts : Computable allBoundedSignedInts :=
  computable_list_flatMap
    (Primrec.list_range.to_comp.comp Primrec.succ.to_comp)
    (Primrec.list_cons.to_comp.comp
      (Computable.pair (Computable.const false) Computable.snd)
      (Primrec.list_cons.to_comp.comp
        (Computable.pair (Computable.const true) Computable.snd)
        (Computable.const ([] : List (Bool × ℕ))))).to₂

/-- Finite list of all coordinate tuples of length `N` with each entry in `[-B, B]`. -/
def allBoundedIntCoords : ℕ → ℕ → List (List (Bool × ℕ))
  | 0, _ => [[]]
  | N + 1, B =>
    (allBoundedIntCoords N B).flatMap fun tail =>
      (allBoundedSignedInts B).map fun s => s :: tail

theorem mem_allBoundedIntCoords_of_bound (N B : ℕ) (f : Fin N → ℤ)
    (hf : ∀ k : Fin N, (f k).natAbs ≤ B) :
    ∃ cs ∈ allBoundedIntCoords N B,
      cs.length = N ∧ ∀ k : Fin N, pairToInt (cs.getD k.1 (false, 0)) = f k := by
  induction N with
  | zero => exact ⟨[], List.mem_singleton_self _, rfl, fun k => Fin.elim0 k⟩
  | succ N ih =>
    obtain ⟨tail, htail_mem, htail_len, htail_eq⟩ :=
      ih (fun k => f k.succ) (fun k => hf k.succ)
    obtain ⟨s, hs_mem, hs_val⟩ := mem_allBoundedSignedInts_of_abs_le (hf 0)
    refine ⟨s :: tail, List.mem_flatMap.mpr ⟨tail, htail_mem,
      List.mem_map.mpr ⟨s, hs_mem, rfl⟩⟩, by simp [htail_len], fun k => ?_⟩
    cases k using Fin.cases with
    | zero => simpa [List.getD_cons_zero] using hs_val
    | succ k => simpa [List.getD_cons_succ] using htail_eq k

theorem comp_allBoundedIntCoords (N : ℕ) : Computable (allBoundedIntCoords N) := by
  induction N with
  | zero => exact Computable.const [[]]
  | succ N ih =>
    exact computable_list_flatMap ih
      (computable_list_map (comp_allBoundedSignedInts.comp Computable.fst)
        (Primrec.list_cons.to_comp.comp Computable.snd
          (Computable.snd.comp Computable.fst)).to₂).to₂

private noncomputable def ratReconCheckPrefix {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ k, k ≤ r → List (Bool × ℕ) → ℕ × List (Bool × ℕ) → Bool
  | 0, _, _, _ => true
  | k + 1, hk, z_cs, du =>
    let i : Fin r := ⟨k, hk⟩
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    let EFi := effectiveFiniteField (𝓞 L ⧸ ps i)
    !(EFi.isZero (natCode EFi du.1)) &&
      EFi.eqb (intBasisToResidue (ps i) du.2)
        (EFi.mul (natCode EFi du.1) (intBasisToResidue (ps i) z_cs)) &&
      ratReconCheckPrefix ps hpMax hpFin k (Nat.le_of_succ_le hk) z_cs du

private theorem ratReconCheckPrefix_iff {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ (k : ℕ) (hk : k ≤ r) (z_cs : List (Bool × ℕ)) (du : ℕ × List (Bool × ℕ)),
      ratReconCheckPrefix ps hpMax hpFin k hk z_cs du = true ↔
        ∀ (i : Fin r), i.1 < k →
          let _ : (ps i).IsMaximal := hpMax i
          ((du.1 : 𝓞 L) ∉ ps i) ∧
            Ideal.Quotient.mk (ps i) (intBasisVal L du.2) =
              Ideal.Quotient.mk (ps i) (du.1 : 𝓞 L) *
                Ideal.Quotient.mk (ps i) (intBasisVal L z_cs)
  | 0, _, _, _ => by simp [ratReconCheckPrefix]
  | k + 1, hk, z_cs, du => by
    rw [ratReconCheckPrefix, Bool.and_eq_true, Bool.and_eq_true,
      ratReconCheckPrefix_iff ps hpMax hpFin k (Nat.le_of_succ_le hk)]
    let ik : Fin r := ⟨k, hk⟩
    let _ : (ps ik).IsMaximal := hpMax ik
    let _ : Fintype (𝓞 L ⧸ ps ik) := hpFin ik
    let _ : Field (𝓞 L ⧸ ps ik) := Ideal.Quotient.field (ps ik)
    let EFk := effectiveFiniteField (𝓞 L ⧸ ps ik)
    have hnotz :
        (!(EFk.isZero (natCode EFk du.1))) = true ↔ (du.1 : 𝓞 L) ∉ ps ik := by
      rw [Bool.not_eq_true']
      constructor
      · intro hf hmem
        have htrue : EFk.isZero (natCode EFk du.1) = true := by
          rw [EFk.isZero_iff, val_natCode]
          simpa [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        exact Bool.false_ne_true (hf.symm.trans htrue)
      · intro hnotm
        cases h : EFk.isZero (natCode EFk du.1) with
        | false => rfl
        | true =>
          have h0 := (EFk.isZero_iff _).mp h
          rw [val_natCode] at h0
          have hmk : Ideal.Quotient.mk (ps ik) (du.1 : 𝓞 L) = 0 := by simpa [map_natCast] using h0
          exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp hmk) hnotm
    have heq_k : EFk.eqb (intBasisToResidue (ps ik) du.2)
        (EFk.mul (natCode EFk du.1) (intBasisToResidue (ps ik) z_cs)) = true ↔
        Ideal.Quotient.mk (ps ik) (intBasisVal L du.2) =
          Ideal.Quotient.mk (ps ik) (du.1 : 𝓞 L) *
            Ideal.Quotient.mk (ps ik) (intBasisVal L z_cs) := by
      rw [EFk.eqb_iff, EFk.val_mul, val_natCode,
        val_intBasisToResidue, val_intBasisToResidue, map_natCast]
    rw [hnotz, heq_k]
    constructor
    · rintro ⟨hk_ok, hprev⟩ i hi
      by_cases heq : i.1 = k
      · have hik : i = ik := Fin.ext heq
        subst hik; exact hk_ok
      · exact hprev i (by omega)
    · intro hall
      exact ⟨hall ik (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private theorem comp_ratReconCheckPrefix {L : Type*} [Field L] [NumberField L] {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    ∀ (k : ℕ) (hk : k ≤ r), Computable₂ (ratReconCheckPrefix ps hpMax hpFin k hk)
  | 0, _ => Computable.const true
  | k + 1, hk => by
    let i : Fin r := ⟨k, hk⟩
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    let EFi := effectiveFiniteField (𝓞 L ⧸ ps i)
    let _ : Primcodable EFi.Code := EFi.prim
    have hd : Computable fun p : List (Bool × ℕ) × (ℕ × List (Bool × ℕ)) => p.2.1 :=
      Computable.fst.comp Computable.snd
    have hu : Computable fun p : List (Bool × ℕ) × (ℕ × List (Bool × ℕ)) => p.2.2 :=
      Computable.snd.comp Computable.snd
    have hcur1 : Computable fun p : List (Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
        !(EFi.isZero (natCode EFi p.2.1)) :=
      Primrec.not.to_comp.comp (EFi.comp_isZero.comp ((comp_natCode EFi).comp hd))
    have hcur2 : Computable fun p : List (Bool × ℕ) × (ℕ × List (Bool × ℕ)) =>
        EFi.eqb (intBasisToResidue (ps i) p.2.2)
          (EFi.mul (natCode EFi p.2.1) (intBasisToResidue (ps i) p.1)) :=
      EFi.comp_eqb.comp
        ((comp_intBasisToResidue (ps i)).comp hu)
        (EFi.comp_mul.comp ((comp_natCode EFi).comp hd)
          ((comp_intBasisToResidue (ps i)).comp Computable.fst))
    exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hcur1 hcur2)
      (comp_ratReconCheckPrefix ps hpMax hpFin k (Nat.le_of_succ_le hk))

/-- Computable bounded rational reconstruction in `L`: given denominator bound `D`, integral
coordinate bound `B`, and CRT integral coordinates `z_cs`, searches for `1 ≤ d ≤ D` and
`u ∈ 𝓞 L` with `ℤ`-basis coordinates in `[-B, B]` such that `d ∉ p_i` and `u ≡ d * z (mod p_i)`
for all `i : Fin r`, returning `some (u / d)` when found and `none` otherwise. -/
noncomputable def effRatReconLa {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    (args : (ℕ × ℕ) × List (Bool × ℕ)) : Option EL.Code :=
  let D := args.1.1
  let B := args.1.2
  let z_cs := args.2
  let cands : List (ℕ × List (Bool × ℕ)) :=
    (List.range D).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) B).map fun u_cs => (d0 + 1, u_cs)
  ((cands.filter (ratReconCheckPrefix ps hpMax hpFin r le_rfl z_cs)).head?).map fun du =>
    EL.div (intBasisToField EL du.2) (natCode EL du.1)

theorem effRatReconLa_sound {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    {D B : ℕ} {z_cs : List (Bool × ℕ)} {c : EL.Code}
    (hres : effRatReconLa EL ps hpMax hpFin ((D, B), z_cs) = some c) (i : Fin r) :
    let _ : (ps i).IsMaximal := hpMax i
    let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
    ∃ hc : EL.val c ∈ IntegralAtPrime (ps i),
      redAtPrime (ps i) ⟨EL.val c, hc⟩ = Ideal.Quotient.mk (ps i) (intBasisVal L z_cs) := by
  let _ : (ps i).IsMaximal := hpMax i
  let _ : Fintype (𝓞 L ⧸ ps i) := hpFin i
  let _ : Field (𝓞 L ⧸ ps i) := Ideal.Quotient.field (ps i)
  unfold effRatReconLa at hres
  rw [Option.map_eq_some_iff] at hres
  rcases hres with ⟨⟨d, u_cs⟩, hhead, rfl⟩
  have hmem_filt : (d, u_cs) ∈ ((List.range D).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) B).map fun u_cs => (d0 + 1, u_cs)).filter
        (ratReconCheckPrefix ps hpMax hpFin r le_rfl z_cs) :=
    List.mem_of_head? hhead
  rw [List.mem_filter] at hmem_filt
  rcases hmem_filt with ⟨hmem, hok⟩
  obtain ⟨hd_not_mem, hcong⟩ :=
    (ratReconCheckPrefix_iff ps hpMax hpFin r le_rfl z_cs (d, u_cs)).mp hok i i.isLt
  have hd_pos : 0 < d := by
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨d0, _, hu⟩
    rw [List.mem_map] at hu
    rcases hu with ⟨_, _, heq⟩
    have : d0 + 1 = d := congrArg Prod.fst heq
    omega
  have hmul_eq : ((d : 𝓞 L) : L) * EL.val (EL.div (intBasisToField EL u_cs) (natCode EL d)) =
      ((intBasisVal L u_cs : 𝓞 L) : L) := by
    rw [EL.val_div, val_intBasisToField, val_natCode]
    have hcast : ((d : 𝓞 L) : L) = (d : L) := map_natCast (algebraMap (𝓞 L) L) d
    rw [hcast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos))]
  have hc_mem : EL.val (EL.div (intBasisToField EL u_cs) (natCode EL d)) ∈
      IntegralAtPrime (ps i) :=
    (mem_integralAtPrime_iff (ps i) _).mpr ⟨intBasisVal L u_cs, (d : 𝓞 L), hd_not_mem, hmul_eq⟩
  refine ⟨hc_mem, ?_⟩
  rw [redAtPrime_eq (ps i) ⟨_, hc_mem⟩ hd_not_mem hmul_eq, hcong]
  have hd_mk_ne0 : Ideal.Quotient.mk (ps i) (d : 𝓞 L) ≠ 0 :=
    fun h => hd_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [mul_comm (Ideal.Quotient.mk (ps i) (d : 𝓞 L)), mul_assoc,
    mul_inv_cancel₀ hd_mk_ne0, mul_one]

theorem effRatReconLa_complete {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i))
    {D B : ℕ} {z_cs : List (Bool × ℕ)}
    {u : 𝓞 L} {d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (huB : ∀ k : Fin (intBasisRank L), ((fixedIntBasis L).repr u k).natAbs ≤ B)
    (hcong : ∀ i : Fin r,
      let _ : (ps i).IsMaximal := hpMax i
      ((d : 𝓞 L) ∉ ps i) ∧
        Ideal.Quotient.mk (ps i) u =
          Ideal.Quotient.mk (ps i) (d : 𝓞 L) * Ideal.Quotient.mk (ps i) (intBasisVal L z_cs)) :
    (effRatReconLa EL ps hpMax hpFin ((D, B), z_cs)).isSome = true := by
  obtain ⟨u_cs, hu_mem, _, hu_coords⟩ :=
    mem_allBoundedIntCoords_of_bound (intBasisRank L) B (fun k => (fixedIntBasis L).repr u k) huB
  have hu_val : intBasisVal L u_cs = u := by
    rw [intBasisVal]
    calc ∑ k : Fin (intBasisRank L), pairToInt (u_cs.getD k.1 (false, 0)) • fixedIntBasis L k
        = ∑ k : Fin (intBasisRank L), (fixedIntBasis L).repr u k • fixedIntBasis L k :=
          Finset.sum_congr rfl fun k _ => by rw [hu_coords k]
      _ = u := (fixedIntBasis L).sum_repr u
  have hdu_mem : (d, u_cs) ∈ (List.range D).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) B).map fun u_cs => (d0 + 1, u_cs) := by
    rw [List.mem_flatMap]
    refine ⟨d - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨u_cs, hu_mem, ?_⟩⟩
    ext <;> simp [Nat.sub_add_cancel hd1]
  have hdu_ok : ratReconCheckPrefix ps hpMax hpFin r le_rfl z_cs (d, u_cs) = true :=
    (ratReconCheckPrefix_iff ps hpMax hpFin r le_rfl z_cs (d, u_cs)).mpr fun i _ => by
      simpa [hu_val] using hcong i
  have hfilt_mem : (d, u_cs) ∈ ((List.range D).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) B).map fun u_cs => (d0 + 1, u_cs)).filter
        (ratReconCheckPrefix ps hpMax hpFin r le_rfl z_cs) :=
    List.mem_filter.mpr ⟨hdu_mem, hdu_ok⟩
  unfold effRatReconLa
  rw [Option.isSome_map]
  cases h : (((List.range D).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) B).map fun u_cs => (d0 + 1, u_cs)).filter
        (ratReconCheckPrefix ps hpMax hpFin r le_rfl z_cs)) with
  | nil => rw [h] at hfilt_mem; exact absurd hfilt_mem List.not_mem_nil
  | cons _ _ => rfl

theorem comp_effRatReconLa {L : Type*} [Field L] [NumberField L]
    (EL : EffectiveField L) {r : ℕ}
    (ps : Fin r → Ideal (𝓞 L))
    (hpMax : ∀ i, (ps i).IsMaximal)
    (hpFin : ∀ i, Fintype (𝓞 L ⧸ ps i)) :
    @Computable ((ℕ × ℕ) × List (Bool × ℕ)) (Option EL.Code) _
      (@Primcodable.option _ EL.prim)
      (effRatReconLa EL ps hpMax hpFin) := by
  let _ : Primcodable EL.Code := EL.prim
  have hcands : Computable fun args : (ℕ × ℕ) × List (Bool × ℕ) =>
      (List.range args.1.1).flatMap fun d0 =>
        (allBoundedIntCoords (intBasisRank L) args.1.2).map fun u_cs => (d0 + 1, u_cs) :=
    computable_list_flatMap
      (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst))
      (computable_list_map
        ((comp_allBoundedIntCoords (intBasisRank L)).comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.pair (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))
          Computable.snd).to₂).to₂
  have hfilt := computable_list_filter hcands
    ((comp_ratReconCheckPrefix ps hpMax hpFin r le_rfl).comp
      (Computable.snd.comp Computable.fst) Computable.snd).to₂
  have hhead : Computable fun args : (ℕ × ℕ) × List (Bool × ℕ) =>
      (((List.range args.1.1).flatMap fun d0 =>
          (allBoundedIntCoords (intBasisRank L) args.1.2).map fun u_cs => (d0 + 1, u_cs)).filter
        (ratReconCheckPrefix ps hpMax hpFin r le_rfl args.2)).head? :=
    Primrec.list_head?.to_comp.comp hfilt
  have hres := Computable.option_casesOn hhead (Computable.const (none : Option EL.Code))
    (Primrec.option_some.to_comp.comp
      (EL.comp_div.comp
        ((comp_intBasisToField EL).comp (Computable.snd.comp Computable.snd))
        ((comp_natCode EL).comp (Computable.fst.comp Computable.snd)))).to₂
  exact hres.of_eq fun args => by
    unfold effRatReconLa
    dsimp only
    cases (((List.range args.1.1).flatMap fun d0 =>
      (allBoundedIntCoords (intBasisRank L) args.1.2).map fun u_cs => (d0 + 1, u_cs)).filter
        (ratReconCheckPrefix ps hpMax hpFin r le_rfl args.2)).head? <;> rfl

end EffectiveDedekindCRTAndRatRecon

end

end Papers.arxiv_2607_02751
