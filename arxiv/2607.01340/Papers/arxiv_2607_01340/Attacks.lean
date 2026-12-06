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
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2607_01340.Binomial
public import Papers.arxiv_2607_01340.Defs

import CslibFrontier.Probability.Uniform
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Root-Based Distinguishability Attacks and Success Probabilities (Section 2)

Formalization of the root-based distinguishability attacks (Algorithms 1–5) and the cited
success-probability propositions (`Extended_SSA_Success`, `Extended_SVA_Success`, `USVA_Success`,
citing `[BDM:2025:GARB]`) from Section 2 (`main.tex:255-587`) of Blanco-Chacón,
Martín Sánchez-Ledesma, and Durán Díaz, *Extensions of root-based attacks against PLWE via
isomorphisms of rings* (`arXiv:2607.01340`). Concrete counterexamples to the unguarded literal
claims in Section 2 are proved in `Papers.arxiv_2607_01340.AttackCounterexamples`.

## Main definitions

* `Papers.arxiv_2607_01340.binomPmf`, `Papers.arxiv_2607_01340.binomCdf`, and
  `Papers.arxiv_2607_01340.bernoulliPMF`: exact binomial PMF $B(n, p)$, cumulative binomial
  function $F(k, n, p)$ (with integer threshold $k \in \mathbb{Z}$), and Bernoulli PMF on `Bool`.
* `Papers.arxiv_2607_01340.restrictedPlweDistribution`: the PLWE sample distribution on
  $R_{q,0} \times R_q$ consumed by Algorithms 1–5.
* `Papers.arxiv_2607_01340.smallSetAttack`, `Papers.arxiv_2607_01340.extendedSmallSetAttack`,
  `Papers.arxiv_2607_01340.smallValuesInterval`, `Papers.arxiv_2607_01340.smallValuesAttack`,
  `Papers.arxiv_2607_01340.extendedSmallValuesAttack`, and
  `Papers.arxiv_2607_01340.unboundedSmallValuesAttack`: Algorithms 1–5 (`main.tex:327-563`).

## Main results

* `Papers.arxiv_2607_01340.traceEvalMap_surjective_of_isIdealFactor`: automatic surjectivity of
  $\Phi_\alpha$ on $E = \mathbb{F}_q[x]/(x^n - a)$ for any $n$-ideal factor $x^n - a$.
* `Papers.arxiv_2607_01340.card_smallValuesInterval_odd_prime`: `[BDM:2025:GARB, Lemma 1]`
  giving $|S_q| / q = \frac{1}{2} \pm \frac{1}{2q}$ for odd primes $q$.
* `Papers.arxiv_2607_01340.extendedSmallSetAttack_plwe_success`: proof of
  Proposition `Extended_SSA_Success` Part 1 (`main.tex:412-415`) given the table tail bound.
* `Papers.arxiv_2607_01340.extendedSmallSetAttack_uniform_success_union_bound` and
  `Papers.arxiv_2607_01340.extendedSmallSetAttack_uniform_success_of_small_table`: sharp
  unconditional union bound and repaired literal bound for Proposition `Extended_SSA_Success`
  Part 2 (`main.tex:416-420`).
* `Papers.arxiv_2607_01340.extendedSmallValuesAttack_plwe_success`,
  `Papers.arxiv_2607_01340.extendedSmallValuesAttack_uniform_success_union_bound`, and
  `Papers.arxiv_2607_01340.extendedSmallValuesAttack_uniform_success_of_large_block`:
  unconditional Part 1, sharp union bound, and repaired literal bound for Proposition
  `Extended_SVA_Success` (`main.tex:504-522`).
* `Papers.arxiv_2607_01340.usvaCount_sample_of_evalBaseVal_ne_zero`,
  `Papers.arxiv_2607_01340.usva_plwe_independent_model`, and
  `Papers.arxiv_2607_01340.usva_uniform_independent_model`: deterministic per-sample inner-sum
  identity and exact closed-form formulas of Proposition `USVA_Success` (`main.tex:565-586`) under
  the independent-indicator model.
-/

open scoped Polynomial BigOperators

public section

namespace Papers.arxiv_2607_01340

/-! ### Section 2 Sample Space, Trace-Evaluation Surjectivity, and Algorithms 1–5 -/

/-- Finiteness of the polynomial quotient ring $\mathbb{F}_q[x]/(f)$ for any nonzero polynomial
$f \in \mathbb{F}_q[x]$. -/
public theorem finite_polyQuot_of_ne_zero {q : ℕ} [Fact (Nat.Prime q)]
    {f : (ZMod q)[X]} (hf : f ≠ 0) :
    Finite ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) := by
  let pb := AdjoinRoot.powerBasis hf
  have _ : FiniteDimensional (ZMod q) (AdjoinRoot f) := pb.finite
  exact Module.finite_of_finite (R := ZMod q) (M := AdjoinRoot f)

/-- The restricted PLWE sample distribution on $R_{q,0} \times R_q$ consumed by Algorithms 1–5
(`main.tex:331, 373, 432, 471, 530`): draw $a$ uniformly from $R_{q,0}$, draw $e \sim \chi$
from $R_q$, and return $(a, a \cdot s + e)$. -/
@[nolint defsWithUnderscore]
public noncomputable def restrictedPlweDistribution
    {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0)
    [Fintype (evalBaseSubring f α hα)]
    (s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))
    (χ : PMF ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    PMF (evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :=
  (Cslib.Probability.PMF.uniformOfFintype (evalBaseSubring f α hα)).bind fun a ↦
    χ.map fun e ↦ (a, a.1 * s + e)

/-- Explicit formula for `restrictedPlweDistribution`. -/
public theorem restrictedPlweDistribution_eq
    {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0)
    [Fintype (evalBaseSubring f α hα)]
    (s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))
    (χ : PMF ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    restrictedPlweDistribution f α hα s χ =
      (Cslib.Probability.PMF.uniformOfFintype (evalBaseSubring f α hα)).bind fun a ↦
        χ.map fun e ↦ (a, a.1 * s + e) := by
  rfl

/-- The unique scalar $c \in \mathbb{F}_q$ such that $a(\alpha) = \iota(c)$ for $a \in R_{q,0}$. -/
@[nolint defsWithUnderscore]
public noncomputable def evalBaseVal {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0)
    (a : evalBaseSubring f α hα) : ZMod q :=
  Classical.choose ((mem_evalBaseSubring_iff f α hα a.1).mp a.2)

/-- Defining property of `evalBaseVal`: $a(\alpha) = \iota(\mathrm{evalBaseVal}(a))$. -/
public theorem evalBaseVal_spec {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0)
    (a : evalBaseSubring f α hα) :
    evalQuotHom f α hα a.1 = algebraMap (ZMod q) E (evalBaseVal f α hα a) :=
  Classical.choose_spec ((mem_evalBaseSubring_iff f α hα a.1).mp a.2)

/-- Candidate evaluated error $\frac{1}{n}(\mathrm{Tr}(b(\alpha)) - a(\alpha) \cdot g)$
computed by Algorithms 1–5 for a sample $(a, b) \in R_{q,0} \times R_q$ and guess
$g \in \mathbb{F}_q$ (`main.tex:350, 448, 549`). -/
@[nolint defsWithUnderscore]
public noncomputable def candidateEvalError {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (sample : evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (g : ZMod q) : ZMod q :=
  (n : ZMod q)⁻¹ * (Algebra.trace (ZMod q) E (evalQuotHom f α hα sample.2) -
    evalBaseVal f α hα sample.1 * g)

/-- Explicit formula for `candidateEvalError`. -/
public theorem candidateEvalError_apply {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (sample : evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (g : ZMod q) :
    candidateEvalError f α hα n sample g =
      (n : ZMod q)⁻¹ * (Algebra.trace (ZMod q) E (evalQuotHom f α hα sample.2) -
        evalBaseVal f α hα sample.1 * g) := by
  rfl

/-- On a genuine PLWE sample $(a, a \cdot s + e)$ and the true guess $g^* = \mathrm{Tr}(s(\alpha))$,
`candidateEvalError` recovers the exact evaluated error $\Phi_\alpha(e)$. -/
public theorem candidateEvalError_plwe_true_guess {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (a : evalBaseSubring f α hα)
    (s e : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :
    candidateEvalError f α hα n (a, a.1 * s + e)
        (Algebra.trace (ZMod q) E (evalQuotHom f α hα s)) =
      traceEvalMap f α hα n e := by
  have h := traceEvalMap_sub_mul_of_eval_eq f α hα n (b := a.1 * s + e) (s := s)
    (evalBaseVal_spec f α hα a)
  rw [add_sub_cancel_left] at h
  exact h.symm

/-- Surjectivity of $\Phi_\alpha = \frac{1}{n}\mathrm{Tr}_{E/\mathbb{F}_q} \circ \mathrm{ev}_\alpha$
whenever $E / \mathbb{F}_q$ is a finite field extension, $\mathrm{ev}_\alpha \colon R_q \to E$ is
surjective, and $(n : \mathbb{F}_q) \ne 0$. -/
public theorem traceEvalMap_surjective {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (hn : (n : ZMod q) ≠ 0) (hsurj : Function.Surjective (evalQuotHom f α hα)) :
    Function.Surjective (traceEvalMap f α hα n) := by
  have htr_ne : Algebra.trace (ZMod q) E ≠ 0 := by
    have hsep : Algebra.IsSeparable (ZMod q) E := inferInstance
    exact ((traceForm_nondegenerate_tfae (K := ZMod q) (L := E)).out 1 2).mp hsep
  have htr_ex : ∃ x : E, Algebra.trace (ZMod q) E x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htr_ne
    ext x
    exact hall x
  rcases htr_ex with ⟨x₀, hx₀⟩
  intro y
  have hscale : Algebra.trace (ZMod q) E (((n : ZMod q) * y * (Algebra.trace (ZMod q) E x₀)⁻¹) • x₀)
      = (n : ZMod q) * y := by
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
  rcases hsurj (((n : ZMod q) * y * (Algebra.trace (ZMod q) E x₀)⁻¹) • x₀) with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [traceEvalMap_apply, hr, hscale, inv_mul_cancel_left₀ hn]

/-- For any $n$-ideal factor $x^n - a$ of $f(x) \bmod q$ (`IsIdealFactor`), the evaluation
map into $E = \mathbb{F}_q[x]/(x^n - a)$ at $\alpha = \bar{x}$ and the normalized trace
$\Phi_\alpha = \frac{1}{n} \mathrm{Tr} \circ \mathrm{ev}_\alpha$ are automatically surjective. -/
public theorem traceEvalMap_surjective_of_isIdealFactor {q : ℕ} [Fact (Nat.Prime q)]
    {f : ℤ[X]} {n : ℕ} {a : ZMod q} (hid : IsIdealFactor f n a) :
    let g : (ZMod q)[X] := Polynomial.X ^ n - Polynomial.C a
    have _ : Fact (Irreducible g) := ⟨((isIdealFactor_iff f n a).mp hid).2.2.1⟩
    ∃ hα : Polynomial.aeval (AdjoinRoot.root g) (f.map (Int.castRingHom (ZMod q))) = 0,
      Function.Surjective
        (traceEvalMap (f.map (Int.castRingHom (ZMod q))) (AdjoinRoot.root g) hα n) := by
  intro g _
  rcases (isIdealFactor_iff f n a).mp hid with ⟨hn1, _, hirr, hdvd⟩
  have hne : g ≠ 0 := hirr.ne_zero
  have _ : FiniteDimensional (ZMod q) (AdjoinRoot g) := (AdjoinRoot.powerBasis hne).finite
  have hαg : Polynomial.aeval (AdjoinRoot.root g) g = 0 := by
    rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  rcases hdvd with ⟨r, hr⟩
  have hα : Polynomial.aeval (AdjoinRoot.root g) (f.map (Int.castRingHom (ZMod q))) = 0 := by
    rw [hr, map_mul, hαg, zero_mul]
  refine ⟨hα, traceEvalMap_surjective _ _ hα n
    (natCast_ne_zero_of_irreducible_X_pow_sub_C hn1 hirr) fun y ↦ ?_⟩
  rcases AdjoinRoot.mk_surjective y with ⟨p, rfl⟩
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  rw [evalQuotHom_mk, AdjoinRoot.aeval_eq]

/-- Under a uniform sample $(a, b) \sim \mathrm{Uniform}(R_{q,0} \times R_q)$, for any fixed guess
$g \in \mathbb{F}_q$, the candidate evaluated error `candidateEvalError f α hα n (a, b) g` is
uniformly distributed on $\mathbb{F}_q$ whenever $\Phi_\alpha$ is surjective. -/
public theorem candidateEvalError_uniform_pushforward {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (hΦ : Function.Surjective (traceEvalMap f α hα n)) (g : ZMod q) :
    (Cslib.Probability.PMF.uniformOfFintype
      (evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))).map
        (fun sample ↦ candidateEvalError f α hα n sample g) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  have hinner : ∀ a : evalBaseSubring f α hα,
      ((Cslib.Probability.PMF.uniformOfFintype
        ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))).map (a, ·)).map
          (fun sample ↦ candidateEvalError f α hα n sample g) =
        Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
    intro a
    rw [PMF.map_comp]
    have hfun : (fun sample ↦ candidateEvalError f α hα n sample g) ∘ (fun b ↦ (a, b)) =
        (fun x ↦ x + (-(n : ZMod q)⁻¹ * (evalBaseVal f α hα a * g))) ∘
          (traceEvalMap f α hα n).toAddMonoidHom := by
      ext b
      simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, candidateEvalError,
        traceEvalMap_apply]
      ring
    rw [hfun, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_map_addHom
        (traceEvalMap f α hα n).toAddMonoidHom hΦ,
      Cslib.Probability.PMF.uniformOfFintype_map_add_right]
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- Output type of Algorithm 1 (Small Set Attack sub-process, `main.tex:336-338`). -/
public inductive SubAttackOutput : Type where
  | plwe
  | notPlwe
  | notEnoughSamples

@[nolint defsWithUnderscore]
public instance instDecidableEqSubAttackOutput : DecidableEq SubAttackOutput := fun a b ↦ by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h ↦ by cases h)

/-- Output type of Algorithm 3 (Bounded Small Values Attack sub-process, `main.tex:434-436`). -/
public inductive SvaSubAttackOutput (q : ℕ) : Type where
  | guess (g : ZMod q)
  | notPlwe
  | notEnoughSamples

@[nolint defsWithUnderscore]
public instance instDecidableEqSvaSubAttackOutput {q : ℕ} :
    DecidableEq (SvaSubAttackOutput q) := fun a b ↦ by
  cases a with
  | guess g₁ =>
    cases b with
    | guess g₂ =>
      exact if h : g₁ = g₂ then isTrue (congrArg SvaSubAttackOutput.guess h)
        else isFalse (fun heq ↦ by cases heq; exact h rfl)
    | notPlwe => exact isFalse (fun h ↦ by cases h)
    | notEnoughSamples => exact isFalse (fun h ↦ by cases h)
  | notPlwe =>
    cases b <;> first | exact isTrue rfl | exact isFalse (fun h ↦ by cases h)
  | notEnoughSamples =>
    cases b <;> first | exact isTrue rfl | exact isFalse (fun h ↦ by cases h)

/-- Output type of the distinguishability attacks (Algorithms 2, 4, and 5,
`main.tex:377, 475, 535`). -/
public inductive DistinguisherOutput : Type where
  | plwe
  | uniform

@[nolint defsWithUnderscore]
public instance instDecidableEqDistinguisherOutput : DecidableEq DistinguisherOutput :=
  fun a b ↦ by
    cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h ↦ by cases h)

/-- Candidate set $G(S) = \{g \in \mathbb{F}_q \mid \forall i,\,
\frac{1}{n}(\mathrm{Tr}(b_i(\alpha)) - a_i(\alpha) g) \in \mathrm{table}\}$ constructed by
Algorithm 1 (`main.tex:345-355`). -/
@[nolint defsWithUnderscore]
public noncomputable def smallSetCandidates {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    Finset (ZMod q) :=
  Finset.univ.filter fun g ↦ ∀ i : Fin m, candidateEvalError f α hα n (S i) g ∈ table

/-- Membership criterion for `smallSetCandidates`. -/
public theorem mem_smallSetCandidates_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (g : ZMod q) :
    g ∈ smallSetCandidates f α hα n table S ↔
      ∀ i : Fin m, candidateEvalError f α hα n (S i) g ∈ table := by
  simp [smallSetCandidates]

/-- Algorithm 1 (`SSAAlg`, `main.tex:327-365`): Small Set Attack sub-process. -/
@[nolint defsWithUnderscore]
public noncomputable def smallSetAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    SubAttackOutput :=
  let G := smallSetCandidates f α hα n table S
  if G = ∅ then .notPlwe
  else if G.card = 1 then .plwe
  else .notEnoughSamples

/-- Algorithm 1 returns a non-`NOT PLWE` verdict iff the candidate set `G` is nonempty. -/
public theorem smallSetAttack_ne_notPlwe_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    smallSetAttack f α hα n table S ≠ .notPlwe ↔
      (smallSetCandidates f α hα n table S).Nonempty := by
  unfold smallSetAttack
  dsimp only
  split_ifs with h1 h2
  · simp [h1]
  · simp [Finset.nonempty_iff_ne_empty, h1]
  · simp [Finset.nonempty_iff_ne_empty, h1]

/-- Algorithm 2 (`Extended_SSAAlg`, `main.tex:369-404`): Extended Small Set Attack. -/
@[nolint defsWithUnderscore]
public noncomputable def extendedSmallSetAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) (M M₀ T : ℕ)
    (S : Fin M → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    DistinguisherOutput :=
  let blocks := extractBlocks M M₀ S
  let C := (Finset.univ.filter fun j : Fin (M / M₀) ↦
    smallSetAttack f α hα n table (blocks j) ≠ .notPlwe).card
  if C < T then .uniform else .plwe

/-- Algorithm 2 outputs `UNIFORM` iff fewer than `T` blocks return a non-`NOT PLWE` verdict. -/
public theorem extendedSmallSetAttack_eq_uniform_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (table : Finset (ZMod q)) (M M₀ T : ℕ)
    (S : Fin M → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    extendedSmallSetAttack f α hα n table M M₀ T S = .uniform ↔
      (Finset.univ.filter fun j : Fin (M / M₀) ↦
        smallSetAttack f α hα n table (extractBlocks M M₀ S j) ≠ .notPlwe).card < T := by
  unfold extendedSmallSetAttack
  dsimp only
  split_ifs with h <;> simp [h]

/-! ### Proposition `Extended_SSA_Success` (`main.tex:406-423`) -/

/-- Proposition `Extended_SSA_Success` Part 1 (`main.tex:412-415`, unconditional):
if $\mathrm{P}(\Phi_\alpha(e) \in \mathrm{table}) \ge p_0^r$ (with $0 \le p_0$), then
Algorithm 2 outputs `PLWE` on $M$ i.i.d. PLWE samples with probability at least
$1 - F(T - 1, \lfloor M / M_0 \rfloor, p_0^{M_0 r})$. -/
public theorem extendedSmallSetAttack_plwe_success {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Finite ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))
    (χ : PMF ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (table : Finset (ZMod q)) (M M₀ T r : ℕ) {p₀ : ℝ} (hp0 : 0 ≤ p₀)
    (hTable : p₀ ^ r ≤ (χ.toOuterMeasure {e | traceEvalMap f α hα n e ∈ table}).toReal) :
    1 - binomCdf ((T : ℤ) - 1) (M / M₀) (p₀ ^ (M₀ * r)) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          restrictedPlweDistribution f α hα s χ)).toOuterMeasure
        {S | extendedSmallSetAttack f α hα n table M M₀ T S = .plwe}).toReal := by
  classical
  let μ := restrictedPlweDistribution f α hα s χ
  let μB := Cslib.Probability.PMF.pi (fun _ : Fin M₀ ↦ μ)
  let gStar : ZMod q := Algebra.trace (ZMod q) E (evalQuotHom f α hα s)
  have hsingle : (μ.toOuterMeasure
      {sample | candidateEvalError f α hα n sample gStar ∈ table}).toReal =
      (χ.toOuterMeasure {e | traceEvalMap f α hα n e ∈ table}).toReal := by
    dsimp only [μ, restrictedPlweDistribution]
    rw [toOuterMeasure_bind_toReal]
    have hfor : ∀ a : evalBaseSubring f α hα,
        ((χ.map fun e ↦ (a, a.1 * s + e)).toOuterMeasure
            {sample | candidateEvalError f α hα n sample gStar ∈ table}).toReal =
          (χ.toOuterMeasure {e | traceEvalMap f α hα n e ∈ table}).toReal := by
      intro a
      rw [toOuterMeasure_map_toReal]
      congr 2
      ext e
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, gStar,
        candidateEvalError_plwe_true_guess]
    simp_rw [hfor]
    rw [← Finset.sum_mul]
    have htot : ∑ a : evalBaseSubring f α hα,
        (Cslib.Probability.PMF.uniformOfFintype (evalBaseSubring f α hα) a).toReal = 1 := by
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [htot, one_mul]
  have hblock_ge : p₀ ^ (M₀ * r) ≤
      (μB.toOuterMeasure {B | smallSetAttack f α hα n table B ≠ .notPlwe}).toReal := by
    have hsub : {B : Fin M₀ → _ | ∀ i : Fin M₀, candidateEvalError f α hα n (B i) gStar ∈ table} ⊆
        {B | smallSetAttack f α hα n table B ≠ .notPlwe} := by
      intro B hB
      rw [Set.mem_ofPred_eq, smallSetAttack_ne_notPlwe_iff]
      exact ⟨gStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩
    calc
      p₀ ^ (M₀ * r) = (p₀ ^ r) ^ M₀ := by rw [← pow_mul, mul_comm]
      _ ≤ ((χ.toOuterMeasure {e | traceEvalMap f α hα n e ∈ table}).toReal) ^ M₀ :=
        pow_le_pow_left₀ (pow_nonneg hp0 r) hTable M₀
      _ = ((μ.toOuterMeasure {sample | candidateEvalError f α hα n sample gStar ∈ table}).toReal) ^
            M₀ := by rw [hsingle]
      _ = (μB.toOuterMeasure
            {B | ∀ i : Fin M₀, candidateEvalError f α hα n (B i) gStar ∈ table}).toReal :=
        (toOuterMeasure_pi_forall_toReal μ M₀ _).symm
      _ ≤ (μB.toOuterMeasure {B | smallSetAttack f α hα n table B ≠ .notPlwe}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μB _)
          (μB.toOuterMeasure.mono hsub)
  have hevent : {S : Fin M → _ | extendedSmallSetAttack f α hα n table M M₀ T S = .plwe} =
      extractBlocks M M₀ ⁻¹'
        {Bs : Fin (M / M₀) → _ |
          T ≤ (Finset.univ.filter fun j : Fin (M / M₀) ↦
            smallSetAttack f α hα n table (Bs j) ≠ .notPlwe).card} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, extendedSmallSetAttack]
    split_ifs with hlt
    · simp [not_le.mpr hlt]
    · simp [not_lt.mp hlt]
  rw [hevent, ← toOuterMeasure_map_toReal, pi_map_extractBlocks]
  have hcount := toOuterMeasure_pi_count_ge_toReal μB (M / M₀) T
    (fun B ↦ smallSetAttack f α hα n table B ≠ .notPlwe)
  dsimp only [μB, μ] at hcount
  rw [show ((Cslib.Probability.PMF.pi (fun _ : Fin (M / M₀) ↦
      Cslib.Probability.PMF.pi (fun _ : Fin M₀ ↦
        restrictedPlweDistribution f α hα s χ))).toOuterMeasure
      {Bs | T ≤ (Finset.univ.filter fun j : Fin (M / M₀) ↦
        smallSetAttack f α hα n table (Bs j) ≠ .notPlwe).card}).toReal =
      1 - binomCdf ((T : ℤ) - 1) (M / M₀)
        (μB.toOuterMeasure {B | smallSetAttack f α hα n table B ≠ .notPlwe}).toReal by
    convert hcount using 2]
  have hcdf := binomCdf_antitone_prob ((T : ℤ) - 1) (M / M₀)
    (pow_nonneg hp0 (M₀ * r)) hblock_ge (toOuterMeasure_toReal_le_one μB _)
  linarith

/-- Sharp unconditional lower bound for Proposition `Extended_SSA_Success` Part 2
(`main.tex:416-420`): on $M$ i.i.d. uniform samples in $R_{q,0} \times R_q$ (with $\Phi_\alpha$
surjective), Algorithm 2 returns `UNIFORM` with probability at least
$F(T - 1, \lfloor M / M_0 \rfloor, \min(1, q (|\mathrm{table}|/q)^{M_0}))$. -/
public theorem extendedSmallSetAttack_uniform_success_union_bound {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (hΦ : Function.Surjective (traceEvalMap f α hα n))
    (table : Finset (ZMod q)) (M M₀ T : ℕ) :
    binomCdf ((T : ℤ) - 1) (M / M₀) (min 1 ((q : ℝ) * ((table.card : ℝ) / q) ^ M₀)) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring f α hα ×
              ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))))).toOuterMeasure
        {S | extendedSmallSetAttack f α hα n table M M₀ T S = .uniform}).toReal := by
  classical
  let μ := Cslib.Probability.PMF.uniformOfFintype
    (evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
  let μB := Cslib.Probability.PMF.pi (fun _ : Fin M₀ ↦ μ)
  have hsingle : ∀ g : ZMod q,
      (μ.toOuterMeasure {sample | candidateEvalError f α hα n sample g ∈ table}).toReal =
        (table.card : ℝ) / q := by
    intro g
    have hset : {sample | candidateEvalError f α hα n sample g ∈ table} =
        (fun sample ↦ candidateEvalError f α hα n sample g) ⁻¹' (table : Set (ZMod q)) := rfl
    rw [hset, ← toOuterMeasure_map_toReal,
      candidateEvalError_uniform_pushforward f α hα n hΦ g,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [SetLike.mem_coe, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hblock_le : (μB.toOuterMeasure {B | smallSetAttack f α hα n table B ≠ .notPlwe}).toReal ≤
      min 1 ((q : ℝ) * ((table.card : ℝ) / q) ^ M₀) := by
    refine le_min (toOuterMeasure_toReal_le_one μB _) ?_
    have hunion : {B : Fin M₀ → _ | smallSetAttack f α hα n table B ≠ .notPlwe} =
        ⋃ g : ZMod q, {B | ∀ i : Fin M₀, candidateEvalError f α hα n (B i) g ∈ table} := by
      ext B
      simp only [Set.mem_ofPred_eq, smallSetAttack_ne_notPlwe_iff, Set.mem_iUnion, Finset.Nonempty,
        smallSetCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hunion]
    calc
      (μB.toOuterMeasure
          (⋃ g : ZMod q, {B | ∀ i : Fin M₀, candidateEvalError f α hα n (B i) g ∈ table})).toReal
        ≤ ∑ g : ZMod q,
            (μB.toOuterMeasure
              {B | ∀ i : Fin M₀, candidateEvalError f α hα n (B i) g ∈ table}).toReal :=
        toOuterMeasure_iUnion_toReal_le_sum μB _
      _ = ∑ g : ZMod q, ((table.card : ℝ) / q) ^ M₀ := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        dsimp only [μB]
        rw [toOuterMeasure_pi_forall_toReal μ M₀
          (fun sample ↦ candidateEvalError f α hα n sample g ∈ table), hsingle g]
      _ = (q : ℝ) * ((table.card : ℝ) / q) ^ M₀ := by
        simp [ZMod.card]
  have hevent : {S : Fin M → _ | extendedSmallSetAttack f α hα n table M M₀ T S = .uniform} =
      extractBlocks M M₀ ⁻¹'
        {Bs : Fin (M / M₀) → _ |
          (Finset.univ.filter fun j : Fin (M / M₀) ↦
            smallSetAttack f α hα n table (Bs j) ≠ .notPlwe).card < T} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, extendedSmallSetAttack]
    split_ifs with hlt <;> simp [hlt]
  rw [hevent, ← toOuterMeasure_map_toReal, pi_map_extractBlocks]
  have hcount := toOuterMeasure_pi_count_lt_toReal μB (M / M₀) T
    (fun B ↦ smallSetAttack f α hα n table B ≠ .notPlwe)
  dsimp only [μB, μ] at hcount
  rw [show ((Cslib.Probability.PMF.pi (fun _ : Fin (M / M₀) ↦
      Cslib.Probability.PMF.pi (fun _ : Fin M₀ ↦
        Cslib.Probability.PMF.uniformOfFintype
          (evalBaseSubring f α hα ×
            ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))))).toOuterMeasure
      {Bs | (Finset.univ.filter fun j : Fin (M / M₀) ↦
        smallSetAttack f α hα n table (Bs j) ≠ .notPlwe).card < T}).toReal =
      binomCdf ((T : ℤ) - 1) (M / M₀)
        (μB.toOuterMeasure {B | smallSetAttack f α hα n table B ≠ .notPlwe}).toReal by
    convert hcount using 2]
  exact binomCdf_antitone_prob ((T : ℤ) - 1) (M / M₀)
    ENNReal.toReal_nonneg hblock_le (min_le_left _ _)

/-- Repaired literal bound of Proposition `Extended_SSA_Success` Part 2 (`main.tex:416-420`):
under $(q + 1)(|\mathrm{table}|/q)^{M_0} \le 1$, the paper's literal lower bound
$F(T - 1, \lfloor M / M_0 \rfloor, 1 - (|\mathrm{table}|/q)^{M_0})$ holds. -/
public theorem extendedSmallSetAttack_uniform_success_of_small_table {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (hΦ : Function.Surjective (traceEvalMap f α hα n))
    (table : Finset (ZMod q)) (M M₀ T : ℕ)
    (hsmall : ((q : ℝ) + 1) * ((table.card : ℝ) / q) ^ M₀ ≤ 1) :
    binomCdf ((T : ℤ) - 1) (M / M₀) (1 - ((table.card : ℝ) / q) ^ M₀) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring f α hα ×
              ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))))).toOuterMeasure
        {S | extendedSmallSetAttack f α hα n table M M₀ T S = .uniform}).toReal := by
  have h1 := extendedSmallSetAttack_uniform_success_union_bound f α hα n hΦ table M M₀ T
  have hnn : 0 ≤ ((table.card : ℝ) / q) ^ M₀ := by positivity
  have hle : min 1 ((q : ℝ) * ((table.card : ℝ) / q) ^ M₀) ≤ 1 - ((table.card : ℝ) / q) ^ M₀ := by
    calc
      min 1 ((q : ℝ) * ((table.card : ℝ) / q) ^ M₀) ≤ (q : ℝ) * ((table.card : ℝ) / q) ^ M₀ :=
        min_le_right _ _
      _ ≤ 1 - ((table.card : ℝ) / q) ^ M₀ := by linarith
  have hmin0 : 0 ≤ min 1 ((q : ℝ) * ((table.card : ℝ) / q) ^ M₀) :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg q) hnn)
  have hle1 : 1 - ((table.card : ℝ) / q) ^ M₀ ≤ 1 := by linarith
  exact (binomCdf_antitone_prob ((T : ℤ) - 1) (M / M₀) hmin0 hle hle1).trans h1

/-! ### Small Values Interval `[BDM:2025:GARB, Lemma 1]` and Algorithms 3–4 -/

/-- Centered small-values set
$S_q = \{x \in \mathbb{F}_q \mid -q/4 \le \mathrm{valMinAbs}(x) < q/4\}$
used in Algorithms 3, 4, and 5 (`main.tex:449, 550`). -/
@[nolint defsWithUnderscore]
public def smallValuesInterval (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter fun x : ZMod q ↦ -(q : ℤ) ≤ 4 * x.valMinAbs ∧ 4 * x.valMinAbs < (q : ℤ)

/-- Integer-inequality membership criterion for `smallValuesInterval`. -/
public theorem mem_smallValuesInterval_int_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    x ∈ smallValuesInterval q ↔ -(q : ℤ) ≤ 4 * x.valMinAbs ∧ 4 * x.valMinAbs < (q : ℤ) := by
  simp [smallValuesInterval]

/-- Real-interval characterization of `smallValuesInterval`:
$x \in S_q \iff -\frac{q}{4} \le \mathrm{valMinAbs}(x) < \frac{q}{4}$. -/
public theorem mem_smallValuesInterval_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    x ∈ smallValuesInterval q ↔
      -(q : ℝ) / 4 ≤ (x.valMinAbs : ℝ) ∧ (x.valMinAbs : ℝ) < (q : ℝ) / 4 := by
  simp only [smallValuesInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (-(q : ℤ) : ℝ) ≤ (4 * x.valMinAbs : ℤ) := by exact_mod_cast h1
    have h2' : ((4 * x.valMinAbs : ℤ) : ℝ) < (q : ℤ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' : (-(q : ℤ) : ℝ) ≤ (4 * x.valMinAbs : ℤ) := by push_cast; linarith
    have h2' : ((4 * x.valMinAbs : ℤ) : ℝ) < (q : ℤ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

/-- `[BDM:2025:GARB, Lemma 1]` (`main.tex:520-521, 584-585`): for any odd prime $q$,
$|S_q| / q = \frac{1}{2} + \frac{1}{2q}$ if $q \equiv 1 \pmod 4$, and
$|S_q| / q = \frac{1}{2} - \frac{1}{2q}$ if $q \equiv 3 \pmod 4$. -/
public theorem card_smallValuesInterval_odd_prime {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    ((smallValuesInterval q).card : ℝ) / q =
      if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q) := by
  have hprime : Nat.Prime q := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | h
    · exact (hq rfl).elim
    · exact h
  have hq3 : 3 ≤ q := by
    have h2 := hprime.two_le
    omega
  set k : ℕ := q / 4
  have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hval_cast : ∀ t : ℤ, -(k : ℤ) ≤ t → t ≤ (k : ℤ) → (t : ZMod q).valMinAbs = t := by
    intro t ht1 ht2
    have hmem := ZMod.valMinAbs_mem_Ioc (t : ZMod q)
    have hdiff_zero : (((t : ZMod q).valMinAbs - t : ℤ) : ZMod q) = 0 := by
      push_cast
      exact sub_self _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff_zero
    rcases hdiff_zero with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hlo : -(q : ℤ) < (t : ZMod q).valMinAbs * 2 := hmem.1
      have hhi : (t : ZMod q).valMinAbs * 2 ≤ (q : ℤ) := hmem.2
      have hlt : |((t : ZMod q).valMinAbs - t)| < (q : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      rw [hc, abs_mul, abs_of_pos (by omega : (0 : ℤ) < q)] at hlt
      have habs : |c| < 1 := by nlinarith
      rw [abs_lt] at habs
      omega
    rw [hc0, mul_zero] at hc
    omega
  have hcard : (smallValuesInterval q).card = 2 * k + 1 := by
    have himg : smallValuesInterval q =
        (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun t : ℤ ↦ (t : ZMod q)) := by
      ext x
      simp only [smallValuesInterval, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨x.valMinAbs, ⟨?_, ?_⟩, ZMod.coe_valMinAbs x⟩
        · omega
        · omega
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        rw [hval_cast t ht1 ht2]
        constructor <;> omega
    rw [himg, Finset.card_image_of_injOn]
    · rw [Int.card_Icc]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      have h := congrArg ZMod.valMinAbs heq
      rw [hval_cast t₁ ht₁.1 ht₁.2, hval_cast t₂ ht₂.1 ht₂.2] at h
      exact h
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  rw [hcard]
  rcases hqmod with h1 | h3
  · simp only [h1, ↓reduceIte]
    have hqeq : (q : ℝ) = 4 * (k : ℝ) + 1 := by
      have : q = 4 * k + 1 := by omega
      exact_mod_cast this
    field_simp [hqne]
    push_cast
    linarith
  · have hne1 : q % 4 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hqeq : (q : ℝ) = 4 * (k : ℝ) + 3 := by
      have : q = 4 * k + 3 := by omega
      exact_mod_cast this
    field_simp [hqne]
    push_cast
    linarith

/-- Algorithm 3 (`SVAAlg`, `main.tex:428-463`): Bounded Small Values Attack sub-process. -/
@[nolint defsWithUnderscore]
public noncomputable def smallValuesAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    SvaSubAttackOutput q :=
  let G := smallSetCandidates f α hα n (smallValuesInterval q) S
  if G = ∅ then .notPlwe
  else if h1 : G.card = 1 then
    .guess (Classical.choose (Finset.card_eq_one.mp h1))
  else .notEnoughSamples

/-- Algorithm 3 returns a non-`NOT PLWE` verdict iff `smallSetCandidates` on `smallValuesInterval q`
is nonempty. -/
public theorem smallValuesAttack_ne_notPlwe_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ) {m : ℕ}
    (S : Fin m → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    smallValuesAttack f α hα n S ≠ .notPlwe ↔
      (smallSetCandidates f α hα n (smallValuesInterval q) S).Nonempty := by
  unfold smallValuesAttack
  dsimp only
  split_ifs with h1 h2
  · simp [h1]
  · simp [Finset.nonempty_iff_ne_empty, h1]
  · simp [Finset.nonempty_iff_ne_empty, h1]

/-- Algorithm 4 (`Extended_SVAAlg`, `main.tex:467-502`): Extended Small Values Attack. -/
@[nolint defsWithUnderscore]
public noncomputable def extendedSmallValuesAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ) (M M₀ T : ℕ)
    (S : Fin M → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    DistinguisherOutput :=
  let blocks := extractBlocks M M₀ S
  let C := (Finset.univ.filter fun j : Fin (M / M₀) ↦
    smallValuesAttack f α hα n (blocks j) ≠ .notPlwe).card
  if C < T then .uniform else .plwe

/-- Algorithm 4 equals Algorithm 2 instantiated with `smallValuesInterval q`. -/
public theorem extendedSmallValuesAttack_eq_extendedSmallSetAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ) (M M₀ T : ℕ)
    (S : Fin M → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    extendedSmallValuesAttack f α hα n M M₀ T S =
      extendedSmallSetAttack f α hα n (smallValuesInterval q) M M₀ T S := by
  classical
  unfold extendedSmallValuesAttack extendedSmallSetAttack
  dsimp only
  have hfilt : (Finset.univ.filter fun j : Fin (M / M₀) ↦
        smallValuesAttack f α hα n (extractBlocks M M₀ S j) ≠ .notPlwe) =
      (Finset.univ.filter fun j : Fin (M / M₀) ↦
        smallSetAttack f α hα n (smallValuesInterval q) (extractBlocks M M₀ S j) ≠ .notPlwe) := by
    ext j
    simp [smallValuesAttack_ne_notPlwe_iff, smallSetAttack_ne_notPlwe_iff]
  rw [hfilt]

/-! ### Proposition `Extended_SVA_Success` (`main.tex:504-522`) -/

/-- Proposition `Extended_SVA_Success` Part 1 (`main.tex:509-512`, unconditional):
if $\mathrm{P}(\Phi_\alpha(e) \in [-q/4, q/4)) \ge p_0$ (with $0 \le p_0$), then Algorithm 4
returns `PLWE` on $M$ i.i.d. PLWE samples with probability at least
$1 - F(T - 1, \lfloor M / M_0 \rfloor, p_0^{M_0})$. -/
public theorem extendedSmallValuesAttack_plwe_success {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Finite ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (s : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))
    (χ : PMF ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (M M₀ T : ℕ) {p₀ : ℝ} (hp0 : 0 ≤ p₀)
    (hS : p₀ ≤ (χ.toOuterMeasure {e | traceEvalMap f α hα n e ∈ smallValuesInterval q}).toReal) :
    1 - binomCdf ((T : ℤ) - 1) (M / M₀) (p₀ ^ M₀) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          restrictedPlweDistribution f α hα s χ)).toOuterMeasure
        {S | extendedSmallValuesAttack f α hα n M M₀ T S = .plwe}).toReal := by
  have h := extendedSmallSetAttack_plwe_success f α hα n s χ (smallValuesInterval q) M M₀ T 1
    hp0 (by simpa using hS)
  simp only [mul_one] at h
  simpa [extendedSmallValuesAttack_eq_extendedSmallSetAttack] using h

/-- Sharp unconditional lower bound for Proposition `Extended_SVA_Success` Part 2
(`main.tex:513-517`): for odd prime $q$ and surjective $\Phi_\alpha$, Algorithm 4 returns
`UNIFORM` on $M$ i.i.d. uniform samples with probability at least
$F(T - 1, \lfloor M / M_0 \rfloor, \min(1, q (\frac{1}{2} \pm \frac{1}{2q})^{M_0}))$. -/
public theorem extendedSmallValuesAttack_uniform_success_union_bound {q : ℕ} [Fact (Nat.Prime q)]
    (hq : q ≠ 2) {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (hΦ : Function.Surjective (traceEvalMap f α hα n)) (M M₀ T : ℕ) :
    let p_q : ℝ := if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q)
    binomCdf ((T : ℤ) - 1) (M / M₀) (min 1 ((q : ℝ) * p_q ^ M₀)) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring f α hα ×
              ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))))).toOuterMeasure
        {S | extendedSmallValuesAttack f α hα n M M₀ T S = .uniform}).toReal := by
  intro p_q
  have h := extendedSmallSetAttack_uniform_success_union_bound f α hα n hΦ
    (smallValuesInterval q) M M₀ T
  rw [card_smallValuesInterval_odd_prime hq] at h
  simpa [extendedSmallValuesAttack_eq_extendedSmallSetAttack, p_q] using h

/-- Repaired literal bound of Proposition `Extended_SVA_Success` Part 2 (`main.tex:513-517`):
under $(q + 1)(\frac{1}{2} \pm \frac{1}{2q})^{M_0} \le 1$, Algorithm 4 returns `UNIFORM` with
probability at least $F(T - 1, \lfloor M / M_0 \rfloor, 1 - (\frac{1}{2} \pm \frac{1}{2q})^{M_0})$.
-/
public theorem extendedSmallValuesAttack_uniform_success_of_large_block {q : ℕ} [Fact (Nat.Prime q)]
    (hq : q ≠ 2) {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)]
    (hΦ : Function.Surjective (traceEvalMap f α hα n)) (M M₀ T : ℕ)
    (hsmall : ((q : ℝ) + 1) *
      (if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q)) ^ M₀ ≤ 1) :
    let p_q : ℝ := if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q)
    binomCdf ((T : ℤ) - 1) (M / M₀) (1 - p_q ^ M₀) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin M ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring f α hα ×
              ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))))).toOuterMeasure
        {S | extendedSmallValuesAttack f α hα n M M₀ T S = .uniform}).toReal := by
  intro p_q
  have h := extendedSmallSetAttack_uniform_success_of_small_table f α hα n hΦ
    (smallValuesInterval q) M M₀ T
    (by rw [card_smallValuesInterval_odd_prime hq]; exact hsmall)
  rw [card_smallValuesInterval_odd_prime hq] at h
  simpa [extendedSmallValuesAttack_eq_extendedSmallSetAttack, p_q] using h

/-! ### Algorithm 5 (USVA) and Proposition `USVA_Success` (`main.tex:524-586`) -/

/-- Counter $C$ computed by Algorithm 5 (`USVAAlg`, `main.tex:544-556`): total number of pairs
$(g, i) \in \mathbb{F}_q \times \{1, \dots, \ell\}$ such that
$\frac{1}{n}(\mathrm{Tr}(b_i(\alpha)) - a_i(\alpha) g) \in [-q/4, q/4)$. -/
@[nolint defsWithUnderscore]
public noncomputable def usvaCount {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n ℓ : ℕ)
    (S : Fin ℓ → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    ℕ :=
  (Finset.univ.filter fun p : ZMod q × Fin ℓ ↦
    candidateEvalError f α hα n (S p.2) p.1 ∈ smallValuesInterval q).card

/-- Explicit cardinality formula for `usvaCount`. -/
public theorem usvaCount_eq_card {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n ℓ : ℕ)
    (S : Fin ℓ → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    usvaCount f α hα n ℓ S =
      (Finset.univ.filter fun p : ZMod q × Fin ℓ ↦
        candidateEvalError f α hα n (S p.2) p.1 ∈ smallValuesInterval q).card := by
  rfl

/-- Algorithm 5 (`USVAAlg`, `main.tex:525-563`): Unbounded Small Values Attack. -/
@[nolint defsWithUnderscore]
public noncomputable def unboundedSmallValuesAttack {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n ℓ T : ℕ)
    (S : Fin ℓ → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    DistinguisherOutput :=
  if usvaCount f α hα n ℓ S < T then .uniform else .plwe

/-- Algorithm 5 outputs `UNIFORM` iff `usvaCount < T`. -/
public theorem unboundedSmallValuesAttack_eq_uniform_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n ℓ T : ℕ)
    (S : Fin ℓ → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    unboundedSmallValuesAttack f α hα n ℓ T S = .uniform ↔ usvaCount f α hα n ℓ S < T := by
  unfold unboundedSmallValuesAttack
  split_ifs with h <;> simp [h]

/-- Algorithm 5 outputs `PLWE` iff `T ≤ usvaCount`. -/
public theorem unboundedSmallValuesAttack_eq_plwe_iff {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n ℓ T : ℕ)
    (S : Fin ℓ → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    unboundedSmallValuesAttack f α hα n ℓ T S = .plwe ↔ T ≤ usvaCount f α hα n ℓ S := by
  unfold unboundedSmallValuesAttack
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Deterministic per-sample inner-sum identity for Algorithm 5: whenever $a(\alpha) \ne 0$ and
$(n : \mathbb{F}_q) \ne 0$, the map $g \mapsto \frac{1}{n}(\mathrm{Tr}(b(\alpha)) - a(\alpha) g)$
is a bijection on $\mathbb{F}_q$, so the number of guesses $g \in \mathbb{F}_q$ landing in
$S_q$ for sample $(a, b)$ is deterministically equal to $|S_q|$. -/
public theorem usvaCount_sample_of_evalBaseVal_ne_zero {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (α : E) (hα : Polynomial.aeval α f = 0) (n : ℕ)
    (hn : (n : ZMod q) ≠ 0)
    (sample : evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (ha : evalBaseVal f α hα sample.1 ≠ 0) :
    (Finset.univ.filter fun g : ZMod q ↦
      candidateEvalError f α hα n sample g ∈ smallValuesInterval q).card =
      (smallValuesInterval q).card := by
  let c : ZMod q := evalBaseVal f α hα sample.1
  let t : ZMod q := Algebra.trace (ZMod q) E (evalQuotHom f α hα sample.2)
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun g ↦ (n : ZMod q)⁻¹ * (t - c * g)
      invFun := fun y ↦ c⁻¹ * (t - (n : ZMod q) * y)
      left_inv := fun g ↦ by
        dsimp only
        rw [mul_inv_cancel_left₀ hn, sub_sub_cancel, inv_mul_cancel_left₀ ha]
      right_inv := fun y ↦ by
        dsimp only
        rw [mul_inv_cancel_left₀ ha, sub_sub_cancel, inv_mul_cancel_left₀ hn] }
  have heq : (Finset.univ.filter fun g : ZMod q ↦
        candidateEvalError f α hα n sample g ∈ smallValuesInterval q) =
      (smallValuesInterval q).map e.symm.toEmbedding := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rfl
  rw [heq, Finset.card_map]

/-- Proposition `USVA_Success` Part 2 under the independent-indicator model (`main.tex:578-581`):
if the $\ell \cdot q$ indicators across $(g, i) \in \mathbb{F}_q \times \{1, \dots, \ell\}$ are
modeled as independent $\mathrm{Bernoulli}(p_q)$ random variables with
$p_q = \frac{1}{2} \pm \frac{1}{2q}$ (for odd prime $q$), then the probability that the counter
$C < T$ is identically $F(T - 1, \ell \cdot q, \frac{1}{2} \pm \frac{1}{2q})$. -/
public theorem usva_uniform_independent_model {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (ℓ T : ℕ) :
    let p_q : ℝ := ((smallValuesInterval q).card : ℝ) / q
    have hp0 : 0 ≤ p_q := by positivity
    have hp1 : p_q ≤ 1 := by
      have hcard : (smallValuesInterval q).card ≤ q := by
        simpa [ZMod.card] using Finset.card_le_univ (smallValuesInterval q)
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
      exact (div_le_one hqpos).mpr (by exact_mod_cast hcard)
    ((Cslib.Probability.PMF.pi (fun _ : Fin (ℓ * q) ↦ bernoulliPMF p_q hp0 hp1)).toOuterMeasure
        {v : Fin (ℓ * q) → Bool | (Finset.univ.filter fun i ↦ v i = true).card < T}).toReal =
      binomCdf ((T : ℤ) - 1) (ℓ * q)
        (if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q)) := by
  intro p_q hp0 hp1
  rw [toOuterMeasure_pi_count_lt_toReal (P := fun b : Bool ↦ b = true),
    bernoulliPMF_prob_true hp0 hp1]
  exact congrArg (binomCdf ((T : ℤ) - 1) (ℓ * q)) (card_smallValuesInterval_odd_prime hq)

/-- Proposition `USVA_Success` Part 1 under the independent-indicator model (`main.tex:570-576`):
if the $\ell$ indicators for the true guess $g^*$ are i.i.d.
$\mathrm{Bernoulli}(\frac{1}{2} + \delta)$
and the $\ell(q - 1)$ indicators for the other $q - 1$ guesses are independently i.i.d.
$\mathrm{Bernoulli}(\frac{1}{2} \pm \frac{1}{2q})$, then $\mathrm{P}(C \ge T)$ equals
$\sum_{i=0}^\ell (1 - F(T - i - 1, \ell(q - 1), \frac{1}{2} \pm \frac{1}{2q}))
\mathrm{P}(B(\ell, \frac{1}{2} + \delta) = i)$. -/
public theorem usva_plwe_independent_model {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (ℓ T : ℕ) {δ : ℝ} (hδ0 : 0 ≤ (1 : ℝ) / 2 + δ) (hδ1 : (1 : ℝ) / 2 + δ ≤ 1) :
    let p_q : ℝ := ((smallValuesInterval q).card : ℝ) / q
    have hp0 : 0 ≤ p_q := by positivity
    have hp1 : p_q ≤ 1 := by
      have hcard : (smallValuesInterval q).card ≤ q := by
        simpa [ZMod.card] using Finset.card_le_univ (smallValuesInterval q)
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
      exact (div_le_one hqpos).mpr (by exact_mod_cast hcard)
    let μTrue :=
      Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦ bernoulliPMF ((1 : ℝ) / 2 + δ) hδ0 hδ1)
    let μOther := Cslib.Probability.PMF.pi (fun _ : Fin (ℓ * (q - 1)) ↦ bernoulliPMF p_q hp0 hp1)
    let μJoint := μTrue.bind fun v₁ ↦ μOther.map fun v₂ ↦ (v₁, v₂)
    (μJoint.toOuterMeasure
        {v | T ≤ (Finset.univ.filter fun i ↦ v.1 i = true).card +
          (Finset.univ.filter fun j ↦ v.2 j = true).card}).toReal =
      ∑ i ∈ Finset.range (ℓ + 1),
        (1 - binomCdf ((T : ℤ) - (i : ℤ) - 1) (ℓ * (q - 1))
          (if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q))) *
          binomPmf ℓ ((1 : ℝ) / 2 + δ) i := by
  intro p_q hp0 hp1 μTrue μOther μJoint
  have hbern_q : ((bernoulliPMF p_q hp0 hp1).toOuterMeasure {b : Bool | b = true}).toReal =
      if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q) := by
    rw [bernoulliPMF_prob_true hp0 hp1]
    exact card_smallValuesInterval_odd_prime hq
  have hbern_t : ((bernoulliPMF ((1 : ℝ) / 2 + δ) hδ0 hδ1).toOuterMeasure
      {b : Bool | b = true}).toReal = (1 : ℝ) / 2 + δ :=
    bernoulliPMF_prob_true hδ0 hδ1
  rw [toOuterMeasure_bind_toReal]
  have hinner : ∀ v₁ : Fin ℓ → Bool,
      ((μOther.map fun v₂ ↦ (v₁, v₂)).toOuterMeasure
          {v : (Fin ℓ → Bool) × (Fin (ℓ * (q - 1)) → Bool) |
            T ≤ (Finset.univ.filter fun i ↦ v.1 i = true).card +
              (Finset.univ.filter fun j ↦ v.2 j = true).card}).toReal =
        1 - binomCdf ((T : ℤ) - ((Finset.univ.filter fun i ↦ v₁ i = true).card : ℤ) - 1)
          (ℓ * (q - 1))
          (if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q)) := by
    intro v₁
    rw [toOuterMeasure_map_toReal]
    set c := (Finset.univ.filter fun i ↦ v₁ i = true).card
    have hset : ((fun v₂ : Fin (ℓ * (q - 1)) → Bool ↦ (v₁, v₂)) ⁻¹'
        {v | T ≤ (Finset.univ.filter fun i ↦ v.1 i = true).card +
          (Finset.univ.filter fun j ↦ v.2 j = true).card}) =
        {v₂ : Fin (ℓ * (q - 1)) → Bool |
          T - c ≤ (Finset.univ.filter fun j ↦ v₂ j = true).card} := by
      ext v₂
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, c]
      omega
    rw [hset]
    dsimp only [μOther]
    rw [toOuterMeasure_pi_count_ge_toReal (P := fun b : Bool ↦ b = true), hbern_q]
    by_cases hle : c ≤ T
    · have hcast : ((T - c : ℕ) : ℤ) - 1 = (T : ℤ) - (c : ℤ) - 1 := by omega
      rw [hcast]
    · have hsub0 : T - c = 0 := by omega
      have hneg1 : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      have hneg2 : (T : ℤ) - (c : ℤ) - 1 < 0 := by omega
      rw [hsub0, binomCdf_of_neg hneg1, binomCdf_of_neg hneg2]
  simp_rw [hinner]
  let score : ℕ → ℝ := fun i ↦
    1 - binomCdf ((T : ℤ) - (i : ℤ) - 1) (ℓ * (q - 1))
      (if q % 4 = 1 then (1 : ℝ) / 2 + 1 / (2 * q) else (1 : ℝ) / 2 - 1 / (2 * q))
  have hgroup : ∑ v₁ : Fin ℓ → Bool,
      (μTrue v₁).toReal * score (Finset.univ.filter fun i ↦ v₁ i = true).card =
      ∑ i ∈ Finset.range (ℓ + 1), score i *
        (μTrue.toOuterMeasure {v₁ | (Finset.univ.filter fun j ↦ v₁ j = true).card = i}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    set c := (Finset.univ.filter fun i ↦ v₁ i = true).card
    have hc : c < ℓ + 1 := Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun i : Fin ℓ ↦ v₁ i = true))
    rw [Finset.sum_eq_single c]
    · simp [c, mul_comm]
    · intro i _ hne
      simp [c, Ne.symm hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hc)).elim
  rw [hgroup]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μTrue, score]
  rw [toOuterMeasure_pi_count_eq_toReal (P := fun b : Bool ↦ b = true), hbern_t]

end Papers.arxiv_2607_01340
