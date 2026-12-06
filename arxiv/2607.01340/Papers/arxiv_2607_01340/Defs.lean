module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PLWE Root-Based Attacks and Ring Isomorphisms

Core algebraic, probabilistic, and symmetric-polynomial definitions from
Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings*
(`arXiv:2607.01340`).

## Main definitions

* `Papers.arxiv_2607_01340.IntPolyQuot` and `Papers.arxiv_2607_01340.IntPolyQuotMod`:
  the rings $\mathcal{O}_f = \mathbb{Z}[x]/(f(x))$ and $\mathcal{O}_f / q \mathcal{O}_f$
  together with the canonical isomorphism `intPolyQuotModEquiv` to $\mathbb{F}_q[x]/(f(x) \bmod q)$.
* `Papers.arxiv_2607_01340.plweDistribution`: the PLWE distribution $\mathcal{B}_{s, \chi}$
  (Section 2, `main.tex:233-244`).
* `Papers.arxiv_2607_01340.IsIdealFactor`: $n$-ideal factor $x^n - a$ of $f(x) \bmod q$
  (Definition `d.3`, `main.tex:247-253`).
* `Papers.arxiv_2607_01340.evalQuotAlgHom`, `Papers.arxiv_2607_01340.evalQuotHom`,
  `Papers.arxiv_2607_01340.evalBaseSubring`, and `Papers.arxiv_2607_01340.traceEvalMap`:
  the evaluation homomorphism $\mathrm{ev}_\alpha$, subring $R_{q,0}$, and linear map
  $\Phi_\alpha = \frac{1}{n}\mathrm{Tr} \circ \mathrm{ev}_\alpha$ (Section 2, `main.tex:258-309`).
* `Papers.arxiv_2607_01340.SameFactorizationStructure`: equality of irreducible factor degree
  multisets for separable polynomials over $\mathbb{F}_q$ (Definition `d.1`, `main.tex:715-725`).
* `Papers.arxiv_2607_01340.elemSymm`, `Papers.arxiv_2607_01340.elemSymmErase`,
  `Papers.arxiv_2607_01340.deletedProd`, and `Papers.arxiv_2607_01340.vandermondeDenom`:
  elementary symmetric polynomials $E_j$, deleted elementary symmetric polynomials $E_{j,k}$,
  deleted products $G_k$, and Vandermonde denominators $Q_j$
  (Definition `d.2`, `main.tex:1024-1107`).
-/

open scoped Polynomial

public section

namespace Papers.arxiv_2607_01340

/-! ### Section 2: Quotient Rings and the PLWE Distribution -/

/-- The quotient ring $\mathcal{O}_f := \mathbb{Z}[x] / (f(x))$ associated with an integer
polynomial `f`. -/
@[nolint defsWithUnderscore]
public abbrev IntPolyQuot (f : ℤ[X]) : Type :=
  ℤ[X] ⧸ Ideal.span ({f} : Set ℤ[X])

/-- The modular quotient ring $\mathcal{O}_f / q\mathcal{O}_f$. -/
@[nolint defsWithUnderscore]
public abbrev IntPolyQuotMod (f : ℤ[X]) (q : ℕ) : Type :=
  IntPolyQuot f ⧸ Ideal.span ({(q : IntPolyQuot f)} : Set (IntPolyQuot f))

private noncomputable def zmodRingHomOfNatCastZero {R : Type*} [Ring R] (q : ℕ)
    (hq : (q : R) = 0) : ZMod q →+* R :=
  let hq' : (Int.castRingHom R).toAddMonoidHom q = 0 := by
    change ((q : ℤ) : R) = 0
    simpa using hq
  let f : ZMod q →+ R := ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩
  { toFun := f
    map_one' := by
      have h1 : (1 : ZMod q) = ((1 : ℤ) : ZMod q) := by simp
      rw [h1]
      change ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩ ((1 : ℤ) : ZMod q) = 1
      rw [ZMod.lift_coe]
      simp
    map_mul' := fun x y ↦ by
      rcases ZMod.intCast_surjective x with ⟨a, rfl⟩
      rcases ZMod.intCast_surjective y with ⟨b, rfl⟩
      have hmul : ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℤ) : ZMod q)) := by push_cast; rfl
      rw [hmul]
      change ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩ ((a * b : ℤ) : ZMod q) =
        ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩ (a : ZMod q) *
          ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩ (b : ZMod q)
      rw [ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
      change ((a * b : ℤ) : R) = ((a : ℤ) : R) * ((b : ℤ) : R)
      push_cast
      rfl
    map_zero' := f.map_zero
    map_add' := f.map_add }

private theorem zmodRingHomOfNatCastZero_intCast {R : Type*} [Ring R] (q : ℕ)
    (hq : (q : R) = 0) (a : ℤ) :
    zmodRingHomOfNatCastZero q hq (a : ZMod q) = (a : R) := by
  have hq' : (Int.castRingHom R).toAddMonoidHom q = 0 := by
    change ((q : ℤ) : R) = 0
    simpa using hq
  change (ZMod.lift q ⟨(Int.castRingHom R).toAddMonoidHom, hq'⟩) (a : ZMod q) = (a : R)
  rw [ZMod.lift_coe]
  rfl

/-- Canonical ring isomorphism $\mathcal{O}_f / q\mathcal{O}_f \simeq \mathbb{F}_q[x]/(f \bmod q)$
for any modulus `q` and integer polynomial `f`. -/
@[nolint defsWithUnderscore]
public noncomputable def intPolyQuotModEquiv (f : ℤ[X]) (q : ℕ) :
    IntPolyQuotMod f q ≃+* ((ZMod q)[X] ⧸ Ideal.span ({f.map (Int.castRingHom (ZMod q))} :
      Set (ZMod q)[X])) := by
  let fq : (ZMod q)[X] := f.map (Int.castRingHom (ZMod q))
  let toQuot : ℤ[X] →+* ((ZMod q)[X] ⧸ Ideal.span ({fq} : Set (ZMod q)[X])) :=
    (Ideal.Quotient.mk (Ideal.span ({fq} : Set (ZMod q)[X]))).comp
      (Polynomial.mapRingHom (Int.castRingHom (ZMod q)))
  let lift1 : IntPolyQuot f →+* ((ZMod q)[X] ⧸ Ideal.span ({fq} : Set (ZMod q)[X])) :=
    Ideal.Quotient.lift (Ideal.span ({f} : Set ℤ[X])) toQuot fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      rw [map_mul, show toQuot f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton fq)), zero_mul]
  let fwd : IntPolyQuotMod f q →+* ((ZMod q)[X] ⧸ Ideal.span ({fq} : Set (ZMod q)[X])) :=
    Ideal.Quotient.lift (Ideal.span ({(q : IntPolyQuot f)} : Set (IntPolyQuot f))) lift1
      fun x hx ↦ by
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨r, rfl⟩
        have hq0 : lift1 (q : IntPolyQuot f) = 0 := by
          rw [map_natCast]
          have hqpoly : (q : (ZMod q)[X]) = 0 := by
            rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
          rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({fq} : Set (ZMod q)[X]))), hqpoly,
            map_zero]
        rw [map_mul, hq0, zero_mul]
  let mkMod : ℤ[X] →+* IntPolyQuotMod f q :=
    (Ideal.Quotient.mk (Ideal.span ({(q : IntPolyQuot f)} : Set (IntPolyQuot f)))).comp
      (Ideal.Quotient.mk (Ideal.span ({f} : Set ℤ[X])))
  have hqMod : (q : IntPolyQuotMod f q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk
      (Ideal.span ({(q : IntPolyQuot f)} : Set (IntPolyQuot f))))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let baseToMod : ZMod q →+* IntPolyQuotMod f q :=
    zmodRingHomOfNatCastZero q hqMod
  let polyToMod : (ZMod q)[X] →+* IntPolyQuotMod f q :=
    Polynomial.eval₂RingHom baseToMod (mkMod Polynomial.X)
  have hpoly_map : ∀ p : ℤ[X], polyToMod (p.map (Int.castRingHom (ZMod q))) = mkMod p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [Polynomial.map_add, map_add, h₁, h₂]
    | monomial n a =>
      rw [Polynomial.map_monomial]
      change Polynomial.eval₂ baseToMod (mkMod Polynomial.X)
        (Polynomial.monomial n (Int.castRingHom (ZMod q) a)) = mkMod (Polynomial.monomial n a)
      rw [Polynomial.eval₂_monomial]
      have hbase : baseToMod (Int.castRingHom (ZMod q) a) = mkMod (Polynomial.C a) := by
        simp only [baseToMod, Int.coe_castRingHom, zmodRingHomOfNatCastZero_intCast]
        change (a : IntPolyQuotMod f q) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (Polynomial.C a))
        rw [← map_intCast (Ideal.Quotient.mk (Ideal.span ({(q : IntPolyQuot f)} :
            Set (IntPolyQuot f)))),
          ← map_intCast (Ideal.Quotient.mk (Ideal.span ({f} : Set ℤ[X]))),
          ← Polynomial.C_eq_intCast, Int.cast_id]
      rw [hbase, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  let bwd : ((ZMod q)[X] ⧸ Ideal.span ({fq} : Set (ZMod q)[X])) →+* IntPolyQuotMod f q :=
    Ideal.Quotient.lift (Ideal.span ({fq} : Set (ZMod q)[X])) polyToMod fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      rw [map_mul, hpoly_map]
      have hmk : mkMod f = 0 := by
        simp only [mkMod, RingHom.coe_comp, Function.comp_apply]
        have hf0 : Ideal.Quotient.mk (Ideal.span ({f} : Set ℤ[X])) f = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
        rw [hf0, map_zero]
      rw [hmk, zero_mul]
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · ext x
      rcases ZMod.intCast_surjective x with ⟨a, rfl⟩
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd]
      change fwd (Polynomial.eval₂ baseToMod (mkMod Polynomial.X) (Polynomial.C (a : ZMod q))) = _
      rw [Polynomial.eval₂_C]
      rw [show baseToMod (a : ZMod q) = (a : IntPolyQuotMod f q) from
        zmodRingHomOfNatCastZero_intCast q hqMod a]
      rw [map_intCast, ← map_intCast (Ideal.Quotient.mk (Ideal.span ({fq} : Set (ZMod q)[X]))),
        ← Polynomial.C_eq_intCast]
    · simp only [RingHom.comp_apply, RingHom.id_apply, bwd]
      change fwd (Polynomial.eval₂ baseToMod (mkMod Polynomial.X) Polynomial.X) = _
      rw [Polynomial.eval₂_X]
      simp [fwd, lift1, toQuot, mkMod, fq]
  · apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    ext1
    · ext a
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, lift1, toQuot,
        Ideal.Quotient.lift_mk, Polynomial.coe_mapRingHom]
      exact hpoly_map (Polynomial.C a)
    · simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, lift1, toQuot,
        Ideal.Quotient.lift_mk, Polynomial.coe_mapRingHom]
      exact hpoly_map Polynomial.X

/-- Evaluation of `intPolyQuotModEquiv` on the class of an integer polynomial `p`. -/
@[simp]
public theorem intPolyQuotModEquiv_mk (f : ℤ[X]) (q : ℕ) (p : ℤ[X]) :
    intPolyQuotModEquiv f q
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span ({f} : Set ℤ[X])) p)) =
      Ideal.Quotient.mk _ (p.map (Int.castRingHom (ZMod q))) := by
  simp [intPolyQuotModEquiv]

/-- The PLWE distribution $\mathcal{B}_{s, \chi}$ over a finite commutative ring `R`
(Section 2, `main.tex:233-244`): sample `a` uniformly at random from `R`, sample `e` from `χ`,
and output `(a, a * s + e)`. -/
@[nolint defsWithUnderscore]
public noncomputable def plweDistribution {R : Type*} [CommRing R] [Fintype R] [Nonempty R]
    (s : R) (χ : PMF R) : PMF (R × R) :=
  (Cslib.Probability.PMF.uniformOfFintype R).bind fun a ↦ χ.map fun e ↦ (a, a * s + e)

/-- Exact probability mass function of `plweDistribution s χ` at a pair `(a, b)`. -/
public theorem plweDistribution_apply {R : Type*} [CommRing R] [Fintype R] [Nonempty R]
    (s : R) (χ : PMF R) (p : R × R) :
    plweDistribution s χ p = (Fintype.card R : ENNReal)⁻¹ * χ (p.2 - p.1 * s) := by
  classical
  rcases p with ⟨a, b⟩
  simp only [plweDistribution, PMF.bind_apply, PMF.map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [tsum_eq_single a]
  · congr 1
    rw [tsum_eq_single (b - a * s)]
    · simp
    · intro e he
      split_ifs with h
      · exfalso
        apply he
        have h2 : b = a * s + e := congrArg Prod.snd h
        rw [h2]
        ring
      · rfl
  · intro a' ha'
    rw [mul_eq_zero]
    right
    rw [tsum_fintype]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h
    · exact (ha' (congrArg Prod.fst h).symm).elim
    · rfl

/-! ### Section 2: `n`-Ideal Factors and Trace-Evaluation Maps -/

/-- Definition `d.3` (`main.tex:247-253`): $x^n - a \in \mathbb{F}_q[x]$ is an $n$-ideal factor
of $f(x) \bmod q$ when $1 \le n < \deg f$, $x^n - a$ is irreducible over $\mathbb{F}_q$, and
$(x^n - a) \mid (f \bmod q)$. -/
@[nolint defsWithUnderscore]
public def IsIdealFactor {q : ℕ} [Fact (Nat.Prime q)]
    (f : ℤ[X]) (n : ℕ) (a : ZMod q) : Prop :=
  1 ≤ n ∧ n < f.natDegree ∧
    Irreducible (Polynomial.X ^ n - Polynomial.C a : (ZMod q)[X]) ∧
    (Polynomial.X ^ n - Polynomial.C a) ∣ f.map (Int.castRingHom (ZMod q))

/-- Characterization of `IsIdealFactor`. -/
public theorem isIdealFactor_iff {q : ℕ} [Fact (Nat.Prime q)]
    (f : ℤ[X]) (n : ℕ) (a : ZMod q) :
    IsIdealFactor f n a ↔
      1 ≤ n ∧ n < f.natDegree ∧
        Irreducible (Polynomial.X ^ n - Polynomial.C a : (ZMod q)[X]) ∧
        (Polynomial.X ^ n - Polynomial.C a) ∣ f.map (Int.castRingHom (ZMod q)) := by
  rfl

/-- Over $\mathbb{F}_q$ with $q$ prime, if $x^n - a$ is irreducible with $n \ge 1$, then
$q \nmid n$, so `(n : ZMod q) ≠ 0` and $\frac{1}{n} \in \mathbb{F}_q$ is well-defined. -/
public theorem natCast_ne_zero_of_irreducible_X_pow_sub_C {q : ℕ} [Fact (Nat.Prime q)]
    {n : ℕ} {a : ZMod q} (hn : 1 ≤ n)
    (hirr : Irreducible (Polynomial.X ^ n - Polynomial.C a : (ZMod q)[X])) :
    (n : ZMod q) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  rcases h0 with ⟨k, rfl⟩
  have hq : Nat.Prime q := Fact.out
  have hk : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hpow : (Polynomial.X ^ k - Polynomial.C a : (ZMod q)[X]) ^ q =
      Polynomial.X ^ (q * k) - Polynomial.C a := by
    rw [sub_pow_char (Polynomial.X ^ k : (ZMod q)[X]) (Polynomial.C a), ← pow_mul, mul_comm k q,
      ← Polynomial.C_pow, ZMod.pow_card]
  have hnotunit : ¬ IsUnit (Polynomial.X ^ k - Polynomial.C a : (ZMod q)[X]) := by
    intro hu
    have hdeg0 : (Polynomial.X ^ k - Polynomial.C a : (ZMod q)[X]).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdegk : (Polynomial.X ^ k - Polynomial.C a : (ZMod q)[X]).natDegree = k := by
      rw [Polynomial.natDegree_X_pow_sub_C]
    omega
  rw [← hpow] at hirr
  have hq2 : 2 ≤ q := hq.two_le
  have hsplit : (Polynomial.X ^ k - Polynomial.C a : (ZMod q)[X]) ^ q =
      (Polynomial.X ^ k - Polynomial.C a) *
        (Polynomial.X ^ k - Polynomial.C a) ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hsplit] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact hnotunit hu
  · exact hnotunit ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hq.one_lt)).mp hu)

/-- The evaluation $\mathbb{F}_q$-algebra homomorphism
$\mathrm{ev}_\alpha \colon \mathbb{F}_q[x]/(f(x)) \to E$ induced by a root $\alpha \in E$
of `f`. -/
@[nolint defsWithUnderscore]
public noncomputable def evalQuotAlgHom {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) :
    ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →ₐ[ZMod q] E :=
  Ideal.Quotient.liftₐ (Ideal.span ({f} : Set (ZMod q)[X])) (Polynomial.aeval α) fun p hp ↦ by
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨r, rfl⟩
    rw [map_mul, hα, zero_mul]

/-- Action of `evalQuotAlgHom` on a polynomial coset. -/
@[simp]
public theorem evalQuotAlgHom_mk {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (p : (ZMod q)[X]) :
    evalQuotAlgHom f α hα (Ideal.Quotient.mk _ p) = Polynomial.aeval α p := by
  rfl

/-- The evaluation ring homomorphism $\mathrm{ev}_\alpha \colon \mathbb{F}_q[x]/(f(x)) \to E$
induced by a root $\alpha \in E$ of `f`. -/
@[nolint defsWithUnderscore]
public noncomputable def evalQuotHom {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) :
    ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →+* E :=
  (evalQuotAlgHom f α hα).toRingHom

/-- Action of `evalQuotHom` on a polynomial coset. -/
@[simp]
public theorem evalQuotHom_mk {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (p : (ZMod q)[X]) :
    evalQuotHom f α hα (Ideal.Quotient.mk _ p) = Polynomial.aeval α p := by
  rfl

/-- Action of `evalQuotHom` on the generator $\bar{x}$. -/
public theorem evalQuotHom_mk_X {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) :
    evalQuotHom f α hα (Ideal.Quotient.mk _ Polynomial.X) = α := by
  simp [evalQuotHom_mk]

/-- The subring $R_{q,0} := \{p(x) \in R_q : p(\alpha) \in \mathbb{F}_q\}$
(Section 2, `main.tex:262-265`). -/
@[nolint defsWithUnderscore]
public noncomputable def evalBaseSubring {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) :
    Subring ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :=
  (algebraMap (ZMod q) E).range.comap (evalQuotHom f α hα)

/-- Membership criterion for `evalBaseSubring`. -/
public theorem mem_evalBaseSubring_iff {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0)
    (x : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :
    x ∈ evalBaseSubring f α hα ↔ ∃ c : ZMod q, evalQuotHom f α hα x = algebraMap (ZMod q) E c := by
  simp [evalBaseSubring, Subring.mem_comap, RingHom.mem_range, eq_comm]

/-- The normalized trace-evaluation linear map
$\Phi_\alpha := \frac{1}{n}\mathrm{Tr}_{E/\mathbb{F}_q} \circ \mathrm{ev}_\alpha \colon
R_q \to \mathbb{F}_q$ (Section 2, `main.tex:305`). -/
@[nolint defsWithUnderscore]
public noncomputable def traceEvalMap {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ) :
    ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →ₗ[ZMod q] ZMod q :=
  (n : ZMod q)⁻¹ • ((Algebra.trace (ZMod q) E).comp (evalQuotAlgHom f α hα).toLinearMap)

/-- Formula for `traceEvalMap` applied to an element of $R_q$. -/
public theorem traceEvalMap_apply {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (x : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :
    traceEvalMap f α hα n x =
      (n : ZMod q)⁻¹ * Algebra.trace (ZMod q) E (evalQuotHom f α hα x) := by
  rfl

/-- Linearity of $\Phi_\alpha$ on a PLWE sample $b = a \cdot s + e$ (Section 2, `main.tex:288`):
$\Phi_\alpha(e) = \Phi_\alpha(b) - \Phi_\alpha(a \cdot s)$. -/
public theorem traceEvalMap_sub_mul {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (a b s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :
    traceEvalMap f α hα n (b - a * s) =
      traceEvalMap f α hα n b - traceEvalMap f α hα n (a * s) :=
  map_sub (traceEvalMap f α hα n) b (a * s)

/-- Key algebraic identity for elements $a \in R_{q,0}$ with $a(\alpha) = c \in \mathbb{F}_q$
(Section 2, Algorithms 1–5):
$\Phi_\alpha(b - a \cdot s) = \frac{1}{n}(\mathrm{Tr}(b(\alpha)) - c \cdot \mathrm{Tr}(s(\alpha)))$
in $\mathbb{F}_q$. -/
public theorem traceEvalMap_sub_mul_of_eval_eq {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    {a b s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])} {c : ZMod q}
    (ha : evalQuotHom f α hα a = algebraMap (ZMod q) E c) :
    traceEvalMap f α hα n (b - a * s) =
      (n : ZMod q)⁻¹ *
        (Algebra.trace (ZMod q) E (evalQuotHom f α hα b) -
          c * Algebra.trace (ZMod q) E (evalQuotHom f α hα s)) := by
  simp only [traceEvalMap_apply, map_sub, map_mul, ha, ← Algebra.smul_def, map_smul,
    smul_eq_mul]
  ring

/-! ### Section 4: Factorization Structure -/

/-- Definition `d.1` (`main.tex:715-725`): two separable polynomials `f, g` in $\mathbb{F}_q[x]$
have the same *factorization structure* if there is a degree-preserving one-to-one correspondence
between their irreducible factors, equivalently their multisets of irreducible-factor degrees
coincide. -/
@[nolint defsWithUnderscore]
public def SameFactorizationStructure {q : ℕ} [Fact (Nat.Prime q)]
    (f g : (ZMod q)[X]) : Prop :=
  f.Separable ∧ g.Separable ∧
    (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree =
      (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree

/-- Characterization of `SameFactorizationStructure`. -/
public theorem sameFactorizationStructure_iff {q : ℕ} [Fact (Nat.Prime q)]
    (f g : (ZMod q)[X]) :
    SameFactorizationStructure f g ↔
      f.Separable ∧ g.Separable ∧
        (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree =
          (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree := by
  rfl

/-- Reflexivity of `SameFactorizationStructure` for separable polynomials. -/
public theorem SameFactorizationStructure.refl {q : ℕ} [Fact (Nat.Prime q)]
    {f : (ZMod q)[X]} (hf : f.Separable) : SameFactorizationStructure f f :=
  ⟨hf, hf, rfl⟩

/-- Left separability from `SameFactorizationStructure`. -/
public theorem SameFactorizationStructure.separable_left {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) : f.Separable :=
  h.1

/-- Right separability from `SameFactorizationStructure`. -/
public theorem SameFactorizationStructure.separable_right {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) : g.Separable :=
  h.2.1

/-- Equality of normalized-factor degree multisets from `SameFactorizationStructure`. -/
public theorem SameFactorizationStructure.map_natDegree_eq {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) :
    (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree =
      (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree :=
  h.2.2

/-- Symmetry of `SameFactorizationStructure`. -/
public theorem SameFactorizationStructure.symm {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) : SameFactorizationStructure g f :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Transitivity of `SameFactorizationStructure`. -/
public theorem SameFactorizationStructure.trans {q : ℕ} [Fact (Nat.Prime q)]
    {f g h : (ZMod q)[X]} (h₁ : SameFactorizationStructure f g)
    (h₂ : SameFactorizationStructure g h) : SameFactorizationStructure f h :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Polynomials with the same factorization structure have the same number of irreducible
factors. -/
public theorem SameFactorizationStructure.card_normalizedFactors_eq {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) :
    (UniqueFactorizationMonoid.normalizedFactors f).card =
      (UniqueFactorizationMonoid.normalizedFactors g).card := by
  have hc := congrArg Multiset.card h.2.2
  simpa only [Multiset.card_map] using hc

/-- Polynomials with the same factorization structure have the same degree. -/
public theorem SameFactorizationStructure.natDegree_eq {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) :
    f.natDegree = g.natDegree := by
  have hdeg : ∀ p : (ZMod q)[X], p ≠ 0 →
      p.natDegree =
        ((UniqueFactorizationMonoid.normalizedFactors p).map Polynomial.natDegree).sum := by
    intro p hp
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hp
    rcases hassoc with ⟨u, hu⟩
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc0, hcu⟩
    rw [← Polynomial.natDegree_multiset_prod _
      (UniqueFactorizationMonoid.zero_notMem_normalizedFactors p)]
    conv_lhs => rw [← hu, ← hcu]
    exact Polynomial.natDegree_mul_C hc0.ne_zero
  rw [hdeg f h.1.ne_zero, hdeg g h.2.1.ne_zero, h.2.2]

/-! ### Appendix A: Elementary Symmetric Polynomials and Vandermonde Denominators -/

/-- Definition `d.2` (`main.tex:1024-1031`): the $j$-th elementary symmetric polynomial
$E_j(x_1, \dotsc, x_n)$ evaluated at `x : Fin n → R`. -/
@[nolint defsWithUnderscore]
public def elemSymm {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) (j : ℕ) : R :=
  (Finset.univ.val.map x).esymm j

/-- Base case $E_0(x_1, \dotsc, x_n) = 1$. -/
@[simp]
public theorem elemSymm_zero {R : Type*} [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    elemSymm x 0 = 1 := by
  exact Multiset.esymm_zero _

/-- Multiset characterization of `elemSymm`. -/
public theorem elemSymm_eq_esymm {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) :
    elemSymm x j = (Finset.univ.val.map x).esymm j := by
  rfl

/-- Explicit powerset-card sum representation of `elemSymm` matching Definition `d.2`. -/
public theorem elemSymm_eq_sum_powersetCard {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) :
    elemSymm x j = ∑ t ∈ Finset.univ.powersetCard j, ∏ a ∈ t, x a := by
  exact Finset.esymm_map_val x Finset.univ j

/-- Compatibility between `elemSymm` and `MvPolynomial.esymm`. -/
public theorem elemSymm_eq_eval_mvPolynomial {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) :
    elemSymm x j = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) := by
  have h := MvPolynomial.aeval_esymm_eq_multiset_esymm (R := R) (S := R) (σ := Fin n) j x
  simpa [elemSymm] using h.symm

/-- The $j$-th elementary symmetric polynomial $E_{j, k}(x_1, \dotsc, x_n)$ over the variables
with index `k` omitted (`main.tex:1050-1055`). -/
@[nolint defsWithUnderscore]
public def elemSymmErase {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) (k : Fin n) : R :=
  ((Finset.univ.erase k).val.map x).esymm j

/-- Base case $E_{0, k}(x_1, \dotsc, x_n) = 1$. -/
@[simp]
public theorem elemSymmErase_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (k : Fin n) :
    elemSymmErase x 0 k = 1 := by
  exact Multiset.esymm_zero _

/-- Multiset characterization of `elemSymmErase`. -/
public theorem elemSymmErase_eq_esymm {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) (k : Fin n) :
    elemSymmErase x j k = ((Finset.univ.erase k).val.map x).esymm j := by
  rfl

/-- Explicit powerset-card sum representation of `elemSymmErase`. -/
public theorem elemSymmErase_eq_sum_powersetCard {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (j : ℕ) (k : Fin n) :
    elemSymmErase x j k = ∑ t ∈ (Finset.univ.erase k).powersetCard j, ∏ a ∈ t, x a := by
  exact Finset.esymm_map_val x (Finset.univ.erase k) j

/-- The deleted product polynomial
$G_k(\lambda; x_1, \dotsc, x_n) := \prod_{i \neq k} (\lambda - x_i)$ (`main.tex:1057-1058`). -/
@[nolint defsWithUnderscore]
public def deletedProd {R : Type*} [CommRing R] {n : ℕ}
    (lam : R) (x : Fin n → R) (k : Fin n) : R :=
  ∏ i ∈ Finset.univ.erase k, (lam - x i)

/-- Product formula for `deletedProd`. -/
public theorem deletedProd_eq_prod {R : Type*} [CommRing R] {n : ℕ}
    (lam : R) (x : Fin n → R) (k : Fin n) :
    deletedProd lam x k = ∏ i ∈ Finset.univ.erase k, (lam - x i) := by
  rfl

/-- The Vandermonde inverse denominator
$Q_j(x_1, \dotsc, x_n) := \prod_{l < j} (x_j - x_l) \cdot \prod_{l > j} (x_l - x_j)$
(Equation `eq.1`, `main.tex:1102-1107`). -/
@[nolint defsWithUnderscore]
public def vandermondeDenom {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : R :=
  (∏ l ∈ Finset.univ.filter (· < j), (x j - x l)) *
    (∏ l ∈ Finset.univ.filter (j < ·), (x l - x j))

/-- Product formula for `vandermondeDenom`. -/
public theorem vandermondeDenom_eq_prod_mul_prod {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) :
    vandermondeDenom x j =
      (∏ l ∈ Finset.univ.filter (· < j), (x j - x l)) *
        (∏ l ∈ Finset.univ.filter (j < ·), (x l - x j)) := by
  rfl

end Papers.arxiv_2607_01340
