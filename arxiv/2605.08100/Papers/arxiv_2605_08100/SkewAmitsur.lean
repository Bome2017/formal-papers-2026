module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristide F. J. -C. Launois, "On a $q$-Skew
   Amitsur's Theorem", arXiv:2605.08100 (v1), https://arxiv.org/abs/2605.08100. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SkewJacobson
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2605_08100.GoodearlNildeg
public import Papers.arxiv_2605_08100.SupportingLemmas

import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Tactic.NoncommRing

/-!
# A `$q$`-Skew Amitsur's Theorem over Uncountable Fields

This module completes the formalization of Section 3 ("A `$q$`-Skew Amitsur's Theorem") of
Aristide F. J.-C. Launois, *On a $q$-Skew Amitsur's Theorem* (`arXiv:2605.08100v1`), under
standard Lean axioms:

1. **Classical Amitsur's property benchmark and $(\sigma, \delta)$-stability
   (`ClassicalAmitsurProperty`, `classicalAmitsurProperty_of_commRing`,
   `constantJacobsonIdeal_stable`)**:
   the motivating classical polynomial radical property $J(R[x]) = (J(R[x]) \cap R)[x]$ with
   $J(R[x]) \cap R$ nil (stated for general rings `[Ring R]` with the commutative-ring benchmark
   case proved), and $(\sigma, \delta)$-stability of $J(R[x; \sigma, \delta]) \cap R$ for $q$-skew
   automorphisms (Shin's Lemmas 1 & 2).
2. **Uncountable Vandermonde vanishing lemma (`monomialJacobsonLeftIdeal`,
   `exists_prod_iterate_sigma_eq_zero`, `exists_not_uniform_prod_iterate_sigma_eq_zero`)**:
   over an uncountable field $k$, if $a x^t \in J(R[x; \sigma, \delta])$ where $\delta$ is locally
   nilpotent and $q$-skew, then for every $n \ge t$ with $n > \mathrm{nildeg}(a)$ there exists
   $d \in \mathbb{N}$ such that $a \sigma^n(a) \sigma^{2n}(a) \cdots \sigma^{(d-1)n}(a) = 0$.
   A concrete counterexample over $\mathbb{C}^{\mathbb{Z}}$
   (`exists_not_uniform_prod_iterate_sigma_eq_zero`) shows that no uniform $d$ independent of $n$
   exists without local torsion on $\sigma$.
3. **Main Theorem 1 (`isNilpotent_of_mem_monomialJacobsonLeftIdeal`,
   `isNilpotent_of_C_mul_X_pow_mem_jacobson`, `monomialJacobsonLeftIdeal_eq_constantJacobsonIdeal`,
   `monomialJacobsonLeftIdeal_mul_mem_right`, `monomialJacobsonIdeal_isTwoSided_and_nil`,
   `isNil_constantJacobsonIdeal`)**:
   when additionally $\sigma$ is locally torsion, every element of
   $I_t = \{a \in R : a x^t \in J(R[x; \sigma, \delta])\}$ is nilpotent; moreover,
   $I_t = J(R[x; \sigma, \delta]) \cap R$ for every $t \in \mathbb{N}$, so $I_t$ is genuinely a
   nil two-sided ideal of $R$ for every $t \in \mathbb{N}$.
4. **Corollary 10: `$q$`-Skew Amitsur's Theorem in characteristic zero
   (`holdsSkewAmitsur_of_charZero`, `holdsSkewAmitsur_of_charZero_of_isQSkew`,
   `jacobson_eq_coeffConstantJacobsonIdeal_of_charZero`,
   `isNil_constantJacobsonIdeal_of_charZero`)**:
   combining Theorem 1 at $t = 1$ with Shin's characteristic-zero Ore Jacobson radical
   decomposition on the locally torsion / locally nilpotent domain
   (`OreExtension.ShinCharZeroOreJacobsonHypothesis`, `arXiv:2405.16342`, Theorem 1) establishes
   $J(R[x; \sigma, \delta]) = (J(R[x; \sigma, \delta]) \cap R)[x; \sigma, \delta]$ with
   $J(R[x; \sigma, \delta]) \cap R$ nil.
5. **Non-degenerate intended-domain witness (`exists_complex_noncomm_qSkew_amitsur_witness`)**:
   a noncommutative $\mathbb{C}$-algebra $R$ with a nontrivial order-$2$ locally torsion
   $\mathbb{C}$-algebra automorphism $\sigma$, a nonzero locally nilpotent $(-1)$-skew
   $\sigma$-derivation $\delta$, and nontrivial constant Jacobson ideal
   $J(R[x; \sigma, \delta]) \cap R \neq 0$.

## Main declarations

- `Papers.arxiv_2605_08100.ClassicalAmitsurProperty`,
  `Papers.arxiv_2605_08100.classicalAmitsurProperty_of_commRing`.
- `Papers.arxiv_2605_08100.constantJacobsonIdeal_stable`.
- `Papers.arxiv_2605_08100.monomialJacobsonLeftIdeal`,
  `Papers.arxiv_2605_08100.monomialJacobsonLeftIdeal_zero_eq_constantJacobsonIdeal`,
  `Papers.arxiv_2605_08100.exists_prod_iterate_sigma_eq_zero`,
  `Papers.arxiv_2605_08100.exists_not_uniform_prod_iterate_sigma_eq_zero`.
- `Papers.arxiv_2605_08100.isNilpotent_of_mem_monomialJacobsonLeftIdeal`,
  `Papers.arxiv_2605_08100.isNilpotent_of_C_mul_X_pow_mem_jacobson`,
  `Papers.arxiv_2605_08100.monomialJacobsonLeftIdeal_eq_constantJacobsonIdeal`,
  `Papers.arxiv_2605_08100.monomialJacobsonLeftIdeal_mul_mem_right`,
  `Papers.arxiv_2605_08100.monomialJacobsonIdeal_isTwoSided_and_nil`,
  `Papers.arxiv_2605_08100.isNil_constantJacobsonIdeal`.
- `Papers.arxiv_2605_08100.holdsSkewAmitsur_of_charZero`,
  `Papers.arxiv_2605_08100.holdsSkewAmitsur_of_charZero_of_isQSkew`,
  `Papers.arxiv_2605_08100.jacobson_eq_coeffConstantJacobsonIdeal_of_charZero`,
  `Papers.arxiv_2605_08100.isNil_constantJacobsonIdeal_of_charZero`.
- `Papers.arxiv_2605_08100.exists_complex_noncomm_qSkew_amitsur_witness`.

## Source correspondence

- Background Theorem (`\label{amitsurs}`, `arXiv:2605.08100v1`, p. 3, ll. 124–127, motivating
  historical context from Amitsur 1956, not invoked in any proof):
  `ClassicalAmitsurProperty` (general `[Ring R]` statement) and commutative benchmark
  `classicalAmitsurProperty_of_commRing`.
- Definitions of Amitsur's property and skew Amitsur's theorem
  (`arXiv:2605.08100v1`, p. 3, ll. 131–135):
  `TauCeti.OreExtension.HasAmitsurProperty`, `TauCeti.OreExtension.HoldsSkewAmitsur`.
- Lemma (`\cite[Lemma 1 \& 2]{shin2024jacobsonradicalsoreextensions}`,
  `arXiv:2605.08100v1`, p. 3, ll. 139–141):
  `constantJacobsonIdeal_stable` (via `TauCeti.OreExtension.sigma_mem_constantJacobsonIdeal` and
  `TauCeti.OreExtension.delta_mem_constantJacobsonIdeal`).
- Lemma 8 (`\label{lemma}`, `arXiv:2605.08100v1`, p. 5, ll. 243–265):
  `monomialJacobsonLeftIdeal`, `exists_prod_iterate_sigma_eq_zero`, and uniform-`d` counterexample
  `exists_not_uniform_prod_iterate_sigma_eq_zero` (see `README.md#formalization-notes`).
- Theorem 1 (`\label{theorem}`, `arXiv:2605.08100v1`, p. 2, ll. 78–81 & p. 5, ll. 267–278):
  `isNilpotent_of_mem_monomialJacobsonLeftIdeal`, `isNilpotent_of_C_mul_X_pow_mem_jacobson`,
  `monomialJacobsonLeftIdeal_eq_constantJacobsonIdeal`,
  `monomialJacobsonLeftIdeal_mul_mem_right`, `monomialJacobsonIdeal_isTwoSided_and_nil`,
  `isNil_constantJacobsonIdeal`.
- Corollary 10 (`\label{qskewamitsur}`, `arXiv:2605.08100v1`, p. 5, ll. 288–302):
  `holdsSkewAmitsur_of_charZero`, `holdsSkewAmitsur_of_charZero_of_isQSkew`,
  `jacobson_eq_coeffConstantJacobsonIdeal_of_charZero`,
  `isNil_constantJacobsonIdeal_of_charZero` (using
  `OreExtension.ShinCharZeroOreJacobsonHypothesis` for `arXiv:2405.16342`, Theorem 1).

## Formalization Notes

- Lemma 8 (`\label{lemma}`, `arXiv:2605.08100v1`, p. 5, l. 246): the prose statement places
  "there exists some $d \in \mathbb{N}$" before "for any $n \ge t$ such that
  $n > \mathrm{nildeg}(a)$", whereas the proof (l. 250) and Theorem 1 (l. 274) fix $n$ first and
  obtain $d$ depending on $n$. The uniform `∃ d, ∀ n` reading fails without local torsion on
  $\sigma$ (`exists_not_uniform_prod_iterate_sigma_eq_zero`); see
  `README.md#formalization-notes`.
- Citation of Shin Theorem 1 (`arXiv:2605.08100v1`, p. 2, l. 74 & p. 5, l. 297): the decomposition
  $J(R[x;\sigma,\delta]) = I \cap J(R) + I_0$ fails if local torsion on $\sigma$ is omitted
  (`OreExtension.not_shinCharZeroOreJacobson_without_locallyTorsion`); Corollary 10 invokes it
  inside the locally torsion and locally nilpotent domain
  (`OreExtension.ShinCharZeroOreJacobsonHypothesis`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08100

open TauCeti (SigmaDerivation OreExtension)
open TauCeti.OreExtension (C X coeff)
open PaperLib.OreExtension (constantJacobsonIdeal coeffConstantJacobsonIdeal
  HasAmitsurProperty HoldsSkewAmitsur)

/-! ### 1. Classical Amitsur's property benchmark and `(σ, δ)`-stability -/

section ClassicalAmitsurAndStability

open Polynomial in
/-- Classical Amitsur's polynomial radical property for a ring `R`: `J(R[X]) = (J(R[X]) ∩ R)[X]`
and `J(R[X]) ∩ R` is a nil ideal of `R`. -/
def ClassicalAmitsurProperty (R : Type*) [Ring R] : Prop :=
  Ring.jacobson R[X] =
      Ideal.span ((Polynomial.C : R →+* R[X]) ''
        (Ideal.comap (Polynomial.C : R →+* R[X]) (Ring.jacobson R[X]) : Set R)) ∧
    ∀ a ∈ Ideal.comap (Polynomial.C : R →+* R[X]) (Ring.jacobson R[X]), IsNilpotent a

open Polynomial in
/-- Commutative-ring benchmark for the motivating historical property `ClassicalAmitsurProperty`
(note: the general noncommutative Amitsur theorem `\label{amitsurs}` is background context not
invoked in any proof of `arXiv:2605.08100v1`). -/
theorem classicalAmitsurProperty_of_commRing (R : Type*) [CommRing R] :
    ClassicalAmitsurProperty R := by
  have hjac : Ring.jacobson R[X] = nilradical R[X] := Ring.jacobson_polynomial_eq_nilradical R
  have hcomap_nil : ∀ a : R,
      a ∈ Ideal.comap (Polynomial.C : R →+* R[X]) (Ring.jacobson R[X]) ↔ IsNilpotent a := by
    intro a
    rw [Ideal.mem_comap, hjac, mem_nilradical]
    exact ⟨fun hc ↦ by simpa using Polynomial.isNilpotent_iff.mp hc 0,
      fun ha ↦ ha.map Polynomial.C⟩
  refine ⟨?_, fun a ha ↦ (hcomap_nil a).mp ha⟩
  apply le_antisymm
  · intro p hp
    rw [hjac, mem_nilradical] at hp
    rw [p.as_sum_range_C_mul_X_pow]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hcoeff_nil : IsNilpotent (p.coeff n) :=
      Polynomial.isNilpotent_iff.mp hp n
    refine Ideal.mul_mem_right (Polynomial.X ^ n) _ (Ideal.subset_span ?_)
    exact ⟨p.coeff n, (hcomap_nil (p.coeff n)).mpr hcoeff_nil, rfl⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha

/-- **Shin's Lemmas 1 & 2**: for a `k`-algebra automorphism `σ` over a field `k` and a `q`-skew
`σ`-derivation `δ`, `constantJacobsonIdeal σ.toAlgHom δ = J(R[X; σ, δ]) ∩ R` is closed under
both `σ` and `δ`. -/
theorem constantJacobsonIdeal_stable {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom} (hskew : IsQSkew δ)
    {a : R} (ha : a ∈ constantJacobsonIdeal σ.toAlgHom δ) :
    σ a ∈ constantJacobsonIdeal σ.toAlgHom δ ∧ δ a ∈ constantJacobsonIdeal σ.toAlgHom δ := by
  rcases isQSkew_iff.mp hskew with ⟨_, hq⟩
  rcases isQSkewWith_iff.mp hq with ⟨hq0, hq_skew⟩
  exact ⟨PaperLib.OreExtension.sigma_mem_constantJacobsonIdeal hq0 hq_skew ha,
    PaperLib.OreExtension.delta_mem_constantJacobsonIdeal hq0 hq_skew ha⟩

end ClassicalAmitsurAndStability

/-! ### 2. Uncountable Vandermonde vanishing lemma -/

section VandermondeVanishing

/-- The left ideal `I_t = {a ∈ R | C a * X ^ t ∈ J(R[X; σ, δ])}` of elements whose degree-`t`
left monomials lie in the Jacobson radical of `OreExtension σ δ`. -/
def monomialJacobsonLeftIdeal {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (t : ℕ) : Ideal R where
  carrier := {a : R | C (σ := σ) (δ := δ) a * X ^ t ∈ Ring.jacobson (OreExtension σ δ)}
  zero_mem' := by simp
  add_mem' ha hb := by
    change C (σ := σ) (δ := δ) (_ + _) * X ^ t ∈ Ring.jacobson (OreExtension σ δ)
    rw [map_add, add_mul]
    exact Ideal.add_mem _ ha hb
  smul_mem' r a ha := by
    change C (σ := σ) (δ := δ) (r • a) * X ^ t ∈ Ring.jacobson (OreExtension σ δ)
    change C (σ := σ) (δ := δ) a * X ^ t ∈ Ring.jacobson (OreExtension σ δ) at ha
    rw [← OreExtension.CRingHom_eq_C] at ha
    rw [smul_eq_mul, ← OreExtension.CRingHom_eq_C, map_mul, mul_assoc]
    exact Ideal.mul_mem_left (Ring.jacobson (OreExtension σ δ)) (OreExtension.CRingHom r) ha

/-- Membership in `monomialJacobsonLeftIdeal σ δ t` holds if and only if
`C a * X ^ t ∈ Ring.jacobson (OreExtension σ δ)`. -/
@[simp, grind =]
theorem mem_monomialJacobsonLeftIdeal_iff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {t : ℕ} {a : R} :
    a ∈ monomialJacobsonLeftIdeal σ δ t ↔
      C (σ := σ) (δ := δ) a * X ^ t ∈ Ring.jacobson (OreExtension σ δ) :=
  Iff.rfl

/-- At `t = 0`, `monomialJacobsonLeftIdeal σ δ 0` coincides with `constantJacobsonIdeal σ δ`. -/
@[simp]
theorem monomialJacobsonLeftIdeal_zero_eq_constantJacobsonIdeal
    {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) :
    monomialJacobsonLeftIdeal σ δ 0 = constantJacobsonIdeal σ δ := by
  ext a
  simp

private theorem vandermonde_module_vanish {k R : Type*} [Field k] [AddCommGroup R] [Module k R]
    {L : ℕ} (v : Fin L → k) (hv : Function.Injective v) (w : Fin L → R)
    (hsys : ∀ r : Fin L, ∑ j : Fin L, v r ^ (j : ℕ) • w j = 0) :
    ∀ j₀ : Fin L, w j₀ = 0 := by
  classical
  let V : Matrix (Fin L) (Fin L) k := Matrix.vandermonde v
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h ↦ hij (hv h).symm)
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet.isUnit
  intro j₀
  calc
    w j₀ = ∑ j : Fin L, (1 : Matrix (Fin L) (Fin L) k) j₀ j • w j := by
          simp [Matrix.one_apply]
    _ = ∑ j : Fin L, (∑ r : Fin L, V⁻¹ j₀ r * V r j) • w j := by
          simp [← hVinv, Matrix.mul_apply]
    _ = ∑ r : Fin L, V⁻¹ j₀ r • ∑ j : Fin L, V r j • w j := by
          simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
    _ = 0 := by
          have hrow : ∀ r : Fin L, ∑ j : Fin L, V r j • w j = 0 := fun r ↦ by
            simpa only [V, Matrix.vandermonde_apply] using hsys r
          simp [hrow]

/-- **Key Uncountable Vandermonde Lemma**: let `R` be an algebra over an
uncountable field `k`, `σ` a `k`-algebra automorphism, and `δ` a locally nilpotent `q`-skew
`σ`-derivation. If `a * x^t ∈ J(R[x; σ, δ])`, then for every `n ≥ t` with `n > nildeg(a)` there
exists `d ∈ ℕ` such that `a * σ^n(a) * σ^(2n)(a) * ⋯ * σ^((d - 1)n)(a) = 0`. -/
theorem exists_prod_iterate_sigma_eq_zero {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom}
    (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {t : ℕ} {a : R} (ha : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t)
    {n : ℕ} (htn : t ≤ n) (hn : nildeg δ hδ a < n) :
    ∃ d : ℕ, (List.ofFn fun j : Fin d ↦ (σ : R → R)^[j.val * n] a).prod = 0 := by
  classical
  let σ₀ : R →ₐ[k] R := σ.toAlgHom
  have hax_mem : C (σ := σ₀) (δ := δ) a * X ^ n ∈ Ring.jacobson (OreExtension σ₀ δ) := by
    have hmon := monomial_mem_jacobson_of_le (σ := σ₀) (δ := δ) htn
      (by rwa [← OreExtension.C_mul_X_pow_eq_monomial])
    rwa [← OreExtension.C_mul_X_pow_eq_monomial] at hmon
  have hscal_mem : ∀ c : k,
      C (σ := σ₀) (δ := δ) (c • a) * X ^ n ∈ Ring.jacobson (OreExtension σ₀ δ) := by
    intro c
    rw [map_smul, smul_mul_assoc, Algebra.smul_def, OreExtension.algebraMap_apply]
    exact Ideal.mul_mem_left (Ring.jacobson (OreExtension σ₀ δ)) (C (algebraMap k R c)) hax_mem
  have hdeg_ex : ∀ c : k, ∃ D : ℕ, ∀ r : ℕ, D < r → ∀ M : ℕ,
      (∀ i : ℕ, M < i →
        coeff ((- (C (σ := σ₀) (δ := δ) (c • a) * X ^ n)) ^ i) r = 0) →
      ∑ i ∈ Finset.Icc 1 M,
        coeff ((- (C (σ := σ₀) (δ := δ) (c • a) * X ^ n)) ^ i) r = 0 := by
    intro c
    obtain ⟨q₀, _, hq₀⟩ :=
      OrePowerSeries.exists_degree_bound_of_mem_jacobson
        (isLocallyNilpotent_iff.mp hδ) (hscal_mem c)
        (fun d ↦ by
          obtain ⟨M, hM⟩ := exists_coeff_neg_C_smul_mul_X_pow_pow_succ_eq_zero hδ hskew hn d
          exact ⟨M, fun m hm ↦ hM c m hm⟩)
    exact ⟨q₀.natDegree, hq₀⟩
  choose degBound hdegBound using hdeg_ex
  have huniv : (Set.univ : Set k) = ⋃ m : ℕ, {c : k | degBound c ≤ m} := by
    ext c
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨degBound c, le_rfl⟩
  have hnot_all_cnt : ¬ ∀ m : ℕ, ({c : k | degBound c ≤ m}).Countable := fun hcnt ↦
    not_countable (α := k) (Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion hcnt))
  push Not at hnot_all_cnt
  obtain ⟨d₀, hd₀_uncnt⟩ := hnot_all_cnt
  have hS₀_inf : ({c : k | degBound c ≤ d₀}).Infinite := fun hfin ↦
    hd₀_uncnt hfin.countable
  let S : Set k := {c : k | degBound c ≤ d₀} \ {0}
  have hS_inf : S.Infinite := hS₀_inf.sdiff (Set.finite_singleton 0)
  let d : ℕ := d₀ + 1
  have hn_pos : 1 ≤ n := by omega
  have hd₀_lt : d₀ < d * n :=
    calc
      d₀ < d := Nat.lt_succ_self d₀
      _ = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * n := Nat.mul_le_mul_left d hn_pos
  obtain ⟨M₀, hM₀⟩ := exists_bound_coeff_C_mul_X_pow_pow_mul_eq_zero (σ := σ₀) hδ hskew hn d
  let M : ℕ := max M₀ d
  let L : ℕ := M - d + 1
  have hpoly_zero : ∀ c ∈ S,
      ∑ j ∈ Finset.range L,
        (-c) ^ j • coeff ((C (σ := σ₀) (δ := δ) a * X ^ n) ^ (d + j)) (d * n) = 0 := by
    intro c hcS
    have hc_deg : degBound c ≤ d₀ := hcS.1
    have hc_ne : c ≠ 0 := by simpa using hcS.2
    have hvanish_above : ∀ i : ℕ, M < i →
        coeff ((- (C (σ := σ₀) (δ := δ) (c • a) * X ^ n)) ^ i) (d * n) = 0 := by
      intro i hi
      rw [coeff_neg_C_smul_mul_X_pow_pow, hM₀ i (by omega), smul_zero]
    have hsum_Icc :
        ∑ i ∈ Finset.Icc 1 M,
          coeff ((- (C (σ := σ₀) (δ := δ) (c • a) * X ^ n)) ^ i) (d * n) = 0 :=
      hdegBound c (d * n) (lt_of_le_of_lt hc_deg hd₀_lt) M hvanish_above
    have hsplit : Finset.Icc 1 M = Finset.Ico 1 d ∪ Finset.Icc d M := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 d) (Finset.Icc d M) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
      omega
    have hlow_zero :
        ∑ i ∈ Finset.Ico 1 d,
          coeff ((- (C (σ := σ₀) (δ := δ) (c • a) * X ^ n)) ^ i) (d * n) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hid : i < d := (Finset.mem_Ico.mp hi).2
      rw [coeff_neg_C_smul_mul_X_pow_pow,
        coeff_C_mul_X_pow_pow_eq_zero_of_lt a (Nat.mul_lt_mul_of_pos_right hid (by omega)),
        smul_zero]
    rw [hsplit, Finset.sum_union hdisj, hlow_zero, zero_add] at hsum_Icc
    have hreindex :
        ∑ j ∈ Finset.range L,
          (-c) ^ (d + j) • coeff ((C (σ := σ₀) (δ := δ) a * X ^ n) ^ (d + j)) (d * n) = 0 := by
      rw [← hsum_Icc]
      refine Finset.sum_bij (fun j _ ↦ d + j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjL : j < L := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        omega
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hdi, hiM⟩
        exact ⟨i - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [coeff_neg_C_smul_mul_X_pow_pow]
    have hfactor :
        (-c) ^ d • ∑ j ∈ Finset.range L,
          (-c) ^ j • coeff ((C (σ := σ₀) (δ := δ) a * X ^ n) ^ (d + j)) (d * n) = 0 := by
      rw [Finset.smul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hreindex
      rw [← mul_smul, ← pow_add]
    have hcd_ne : (-c) ^ d ≠ 0 := pow_ne_zero d (neg_ne_zero.mpr hc_ne)
    simpa [smul_smul, inv_mul_cancel₀ hcd_ne] using congrArg (((-c) ^ d)⁻¹ • ·) hfactor
  let emb : ℕ ↪ S := hS_inf.natEmbedding
  let v : Fin L → k := fun r ↦ -((emb r.val : S) : k)
  have hv_inj : Function.Injective v := by
    intro r₁ r₂ h
    have hsub : (emb r₁.val : S) = emb r₂.val := Subtype.ext (neg_injective h)
    exact Fin.ext (emb.injective hsub)
  let w : Fin L → R :=
    fun j ↦ coeff ((C (σ := σ₀) (δ := δ) a * X ^ n) ^ (d + j.val)) (d * n)
  have hw0 : w ⟨0, by omega⟩ = 0 :=
    vandermonde_module_vanish v hv_inj w
      (fun r ↦ by
        simpa only [v, w, ← Fin.sum_univ_eq_sum_range] using
          hpoly_zero (emb r.val) (emb r.val).property)
      ⟨0, by omega⟩
  have htop : coeff ((C (σ := σ₀) (δ := δ) a * X ^ n) ^ d) (d * n) = 0 := by
    simpa [w] using hw0
  refine ⟨d, ?_⟩
  exact (coeff_C_mul_X_pow_pow_mul (σ := σ₀) (δ := δ) a n d).symm.trans htop

/-- **Counterexample to the literal uniform-`d` reading of Lemma 8**: without
local torsion on `σ`, there is no uniform `d : ℕ` independent of `n`. Over `k = ℂ` and
`R = ℤ → ℂ` with the bilateral shift `σ(f)(z) = f(z - 1)` and `δ = 0`, the indicator `a` of
`⋃_{m ≥ 2} {m^3 + k * m | 0 ≤ k ≤ m}` satisfies `a * x ∈ J(R[x; σ, 0])`, yet for every `d : ℕ`
there exists `n ≥ 1` with `n > nildeg(a)` such that `∏_{j < d} σ^[j * n](a) ≠ 0`. -/
theorem exists_not_uniform_prod_iterate_sigma_eq_zero :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℂ R)
      (σ : R ≃ₐ[ℂ] R) (δ : SigmaDerivation σ.toAlgHom)
      (hδ : IsLocallyNilpotent δ),
      IsQSkew δ ∧
      ∃ (t : ℕ) (a : R),
        a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t ∧
        ¬ ∃ d : ℕ, ∀ n : ℕ, t ≤ n → nildeg δ hδ a < n →
          (List.ofFn fun j : Fin d ↦ (σ : R → R)^[j.val * n] a).prod = 0 := by
  classical
  let σ : (ℤ → ℂ) ≃ₐ[ℂ] (ℤ → ℂ) :=
    { toFun := fun f z ↦ f (z - 1)
      invFun := fun f z ↦ f (z + 1)
      left_inv := fun f ↦ funext fun z ↦ by simp
      right_inv := fun f ↦ funext fun z ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let δ : SigmaDerivation σ.toAlgHom := 0
  have hδ : IsLocallyNilpotent δ := isLocallyNilpotent_zero
  have hskew : IsQSkew δ := isQSkew_zero
  have hσ_iter : ∀ (m : ℕ) (f : ℤ → ℂ) (z : ℤ),
      ((σ.toAlgHom : (ℤ → ℂ) → (ℤ → ℂ))^[m] f) z = f (z - (m : ℤ)) := by
    intro m
    induction m with
    | zero => intro f z; simp
    | succ m ih =>
      intro f z
      rw [Function.iterate_succ_apply', show ((σ.toAlgHom : (ℤ → ℂ) → (ℤ → ℂ)) _) z =
        ((σ.toAlgHom : (ℤ → ℂ) → (ℤ → ℂ))^[m] f) (z - 1) from rfl, ih]
      congr 1; push_cast; ring
  let inBlock (z : ℤ) : Prop :=
    ∃ m : ℕ, 2 ≤ m ∧ ∃ k : ℕ, k ≤ m ∧ z = (m : ℤ) ^ 3 + (k : ℤ) * (m : ℤ)
  let a : ℤ → ℂ := fun z ↦ if inBlock z then 1 else 0
  have hinBlock_nonneg : ∀ z : ℤ, inBlock z → 0 ≤ z := by
    rintro z ⟨m, hm, k, _, rfl⟩; positivity
  have hgap : ∀ (D : ℕ) (z : ℤ) (s : ℕ),
      inBlock z → inBlock (z - (s : ℤ)) → 1 ≤ s → s ≤ D + 1 →
      z ≤ ((D + 1 : ℕ) : ℤ) ^ 3 + ((D + 1 : ℕ) : ℤ) ^ 2 := by
    intro D z s ⟨m, hm, k, hkm, hz⟩ ⟨m', hm', k', hk'm', hz'⟩ hs1 hsD
    have hm_le : m ≤ D + 1 := by
      by_contra hgt
      push Not at hgt
      rcases lt_trichotomy m' m with hlt | heq | hgt'
      · have h1 : (m' : ℤ) ≤ (m : ℤ) - 1 := by omega
        have hm'0 : (0 : ℤ) ≤ (m' : ℤ) := by omega
        have hcube : (m' : ℤ) ^ 3 ≤ ((m : ℤ) - 1) ^ 3 := pow_le_pow_left₀ hm'0 h1 3
        have hk'm'_le : (k' : ℤ) * (m' : ℤ) ≤ ((m : ℤ) - 1) ^ 2 := by
          have hk' : (k' : ℤ) ≤ (m' : ℤ) := by omega
          have hk'0 : (0 : ℤ) ≤ (k' : ℤ) := by omega
          have hsq : (m' : ℤ) ^ 2 ≤ ((m : ℤ) - 1) ^ 2 := pow_le_pow_left₀ hm'0 h1 2
          nlinarith
        have h2 : (m' : ℤ) ^ 3 + (k' : ℤ) * (m' : ℤ) ≤
            ((m : ℤ) - 1) ^ 3 + ((m : ℤ) - 1) ^ 2 := by linarith
        have h3 : (m : ℤ) ≤ (m : ℤ) ^ 3 - (((m : ℤ) - 1) ^ 3 + ((m : ℤ) - 1) ^ 2) := by
          have hm2 : (2 : ℤ) ≤ (m : ℤ) := by omega
          nlinarith
        have hkm0 : (0 : ℤ) ≤ (k : ℤ) * (m : ℤ) := by positivity
        omega
      · subst heq
        have hdiff : ((k : ℤ) - (k' : ℤ)) * (m' : ℤ) = (s : ℤ) := by linarith
        have hklt : (k' : ℤ) < (k : ℤ) := by nlinarith
        have hkge : (1 : ℤ) ≤ (k : ℤ) - (k' : ℤ) := by omega
        have : (m' : ℤ) ≤ (s : ℤ) := by nlinarith
        omega
      · have h1 : (m : ℤ) + 1 ≤ (m' : ℤ) := by omega
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
        have hm10 : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
        have hcube : ((m : ℤ) + 1) ^ 3 ≤ (m' : ℤ) ^ 3 := pow_le_pow_left₀ hm10 h1 3
        have hk : (k : ℤ) ≤ (m : ℤ) := by omega
        have hk'0 : (0 : ℤ) ≤ (k' : ℤ) * (m' : ℤ) := by positivity
        have hlt_cube : (m : ℤ) ^ 3 + (m : ℤ) ^ 2 < ((m : ℤ) + 1) ^ 3 := by nlinarith
        nlinarith
    have hm_leZ : (m : ℤ) ≤ ((D + 1 : ℕ) : ℤ) := by exact_mod_cast hm_le
    have hk_leZ : (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast hkm
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
    have hcube : (m : ℤ) ^ 3 ≤ ((D + 1 : ℕ) : ℤ) ^ 3 := pow_le_pow_left₀ hm0 hm_leZ 3
    have hsq : (m : ℤ) ^ 2 ≤ ((D + 1 : ℕ) : ℤ) ^ 2 := pow_le_pow_left₀ hm0 hm_leZ 2
    nlinarith
  have hcoeff_X_pow_mul : ∀ (i : ℕ) (h : OreExtension σ.toAlgHom δ) (r : ℕ) (z : ℤ),
      coeff (X (σ := σ.toAlgHom) (δ := δ) ^ i * h) r z =
        if i ≤ r then coeff h (r - i) (z - (i : ℤ)) else 0 := by
    intro i
    induction i with
    | zero => intro h r z; simp
    | succ i ih =>
      intro h r z
      rw [pow_succ', mul_assoc]
      cases r with
      | zero =>
        rw [OreExtension.coeff_X_mul_zero]
        simp [δ]
      | succ r =>
        rw [OreExtension.coeff_X_mul_succ, Pi.add_apply]
        have hδ0 : δ (coeff (X (σ := σ.toAlgHom) (δ := δ) ^ i * h) (r + 1)) z = 0 := rfl
        rw [hδ0, add_zero]
        change coeff (X (σ := σ.toAlgHom) (δ := δ) ^ i * h) r (z - 1) = _
        rw [ih h r (z - 1)]
        have hiff : i ≤ r ↔ i + 1 ≤ r + 1 := by omega
        by_cases hir : i ≤ r
        · have hir' : i + 1 ≤ r + 1 := hiff.mp hir
          have hz : z - 1 - (i : ℤ) = z - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
          simp only [hir, hir', ↓reduceIte, Nat.succ_sub_succ_eq_sub, hz]
        · have hir' : ¬ (i + 1 ≤ r + 1) := mt hiff.mpr hir
          simp only [hir, hir', ↓reduceIte]
  have hcoeff_mul : ∀ (g h : OreExtension σ.toAlgHom δ) (r : ℕ) (z : ℤ),
      coeff (g * h) r z =
        ∑ i ∈ g.toFinsupp.support,
          if i ≤ r then coeff g i z * coeff h (r - i) (z - (i : ℤ)) else 0 := by
    intro g h r z
    conv_lhs => rw [← OreExtension.sum_monomial_eq g]
    rw [Finset.sum_mul, OreExtension.finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul, Pi.mul_apply,
      hcoeff_X_pow_mul]
    split_ifs <;> simp
  have hax_mem : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ 1 := by
    rw [mem_monomialJacobsonLeftIdeal_iff, pow_one]
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun f ↦ ?_
    let g : OreExtension σ.toAlgHom δ := (C (σ := σ.toAlgHom) (δ := δ) a * X) * f
    let D : ℕ := f.natDegree
    have hg0 : coeff g 0 = 0 := by
      ext z
      rw [show g = C (σ := σ.toAlgHom) (δ := δ) a * (X * f) by simp [g, mul_assoc],
        OreExtension.coeff_C_mul, OreExtension.coeff_X_mul_zero]
      simp [δ]
    have hg_deg : g.natDegree ≤ D + 1 := by
      have h1 : (C (σ := σ.toAlgHom) (δ := δ) a * X).natDegree ≤ 1 := by
        rw [← pow_one (X (σ := σ.toAlgHom) (δ := δ)), OreExtension.C_mul_X_pow_eq_monomial]
        exact OreExtension.natDegree_monomial_le (σ := σ.toAlgHom) (δ := δ) 1 a
      exact (OreExtension.natDegree_mul_le _ _).trans (by omega)
    have hg_blk : ∀ (i : ℕ) (z : ℤ), coeff g i z ≠ 0 →
        1 ≤ i ∧ i ≤ D + 1 ∧ inBlock z := by
      intro i z hne
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        exact hne (by simp [hg0])
      have hiD : i ≤ D + 1 := by
        by_contra hgt
        exact hne (by rw [OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl)
      have hblk : inBlock z := by
        by_contra hnb
        apply hne
        rw [show g = C (σ := σ.toAlgHom) (δ := δ) a * (X * f) by simp [g, mul_assoc],
          OreExtension.coeff_C_mul, Pi.mul_apply]
        simp [a, hnb]
      exact ⟨hi1, hiD, hblk⟩
    have hpow_inv : ∀ (t : ℕ), 1 ≤ t → ∀ (r : ℕ) (z : ℤ), coeff (g ^ t) r z ≠ 0 →
        inBlock z ∧ ((t - 1 : ℕ) : ℤ) ≤ z ∧
          (2 ≤ t → z ≤ ((D + 1 : ℕ) : ℤ) ^ 3 + ((D + 1 : ℕ) : ℤ) ^ 2) := by
      intro t
      induction t with
      | zero => intro h0; omega
      | succ t ih =>
        intro _ r z hne
        cases t with
        | zero =>
          rw [pow_one] at hne
          have hblk := (hg_blk r z hne).2.2
          exact ⟨hblk, by simpa using hinBlock_nonneg z hblk, fun h ↦ by omega⟩
        | succ t =>
          rw [pow_succ', hcoeff_mul] at hne
          obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          split_ifs at hi_ne with hir
          · have hgi_ne : coeff g i z ≠ 0 := left_ne_zero_of_mul hi_ne
            have hgt_ne : coeff (g ^ (t + 1)) (r - i) (z - (i : ℤ)) ≠ 0 :=
              right_ne_zero_of_mul hi_ne
            obtain ⟨hi1, hiD, hblk_z⟩ := hg_blk i z hgi_ne
            obtain ⟨hblk_prev, hlow_prev, _⟩ := ih (Nat.succ_pos t) (r - i) (z - (i : ℤ)) hgt_ne
            refine ⟨hblk_z, ?_, fun _ ↦ hgap D z i hblk_z hblk_prev hi1 hiD⟩
            have : (t : ℤ) ≤ z - (i : ℤ) := by simpa using hlow_prev
            push_cast; omega
          · exact absurd rfl hi_ne
    let N : ℕ := (D + 1) ^ 3 + (D + 1) ^ 2 + 2
    have hgN : g ^ N = 0 := by
      ext r z
      rw [OreExtension.coeff_zero, Pi.zero_apply]
      by_contra hne
      obtain ⟨_, hlow, hup⟩ := hpow_inv N (by omega) r z hne
      have hup' := hup (by omega)
      have hN1 : ((N - 1 : ℕ) : ℤ) = ((D + 1 : ℕ) : ℤ) ^ 3 + ((D + 1 : ℕ) : ℤ) ^ 2 + 1 := by
        dsimp only [N]; push_cast; ring
      omega
    refine ⟨N + 1, ?_⟩
    have hshift : ∀ (m : ℕ) (u v : OreExtension σ.toAlgHom δ),
        (u * v) ^ (m + 1) = u * (v * u) ^ m * v := by
      intro m u v
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        noncomm_ring
    rw [hshift N f (C (σ := σ.toAlgHom) (δ := δ) a * X)]
    change f * g ^ N * (C (σ := σ.toAlgHom) (δ := δ) a * X) = 0
    rw [hgN, mul_zero, zero_mul]
  refine ⟨ℤ → ℂ, inferInstance, inferInstance, σ, δ, hδ, hskew, 1, a, hax_mem, ?_⟩
  rintro ⟨d, hd⟩
  let n : ℕ := max d 2
  have hn1 : 1 ≤ n := by omega
  have hnil : nildeg δ hδ a ≤ 1 := nildeg_le_iff.mpr rfl
  have hprod0 := hd n hn1 (by omega)
  let z₀ : ℤ := (n : ℤ) ^ 3 + (n : ℤ) ^ 2
  have heval : ∀ l : List (ℤ → ℂ), (∀ f ∈ l, f z₀ = 1) → l.prod z₀ = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      rw [List.prod_cons, Pi.mul_apply, hx x (by simp), one_mul]
      exact ih fun y hy ↦ hx y (by simp [hy])
  have hone : (List.ofFn fun j : Fin d ↦ (σ : (ℤ → ℂ) → (ℤ → ℂ))^[j.val * n] a).prod z₀ = 1 := by
    refine heval _ fun f hf ↦ ?_
    rw [List.mem_ofFn] at hf
    obtain ⟨j, rfl⟩ := hf
    change ((σ.toAlgHom : (ℤ → ℂ) → (ℤ → ℂ))^[j.val * n] a) z₀ = 1
    rw [hσ_iter]
    have hmem : inBlock (z₀ - ((j.val * n : ℕ) : ℤ)) := by
      refine ⟨n, by omega, n - j.val, by omega, ?_⟩
      have hjn : j.val ≤ n := by omega
      dsimp only [z₀]
      rw [Nat.cast_sub hjn, Nat.cast_mul]
      ring
    simp only [a, hmem, ↓reduceIte]
  have hzero : (List.ofFn fun j : Fin d ↦ (σ : (ℤ → ℂ) → (ℤ → ℂ))^[j.val * n] a).prod z₀ = 0 :=
    congrArg (fun f : ℤ → ℂ ↦ f z₀) hprod0
  exact one_ne_zero (hone.symm.trans hzero)

end VandermondeVanishing

/-! ### 3. Main Theorem 1 and Corollary 10 -/

section MainTheorems

universe u v

/-- Shin's characteristic-zero Ore Jacobson radical decomposition hypothesis (`arXiv:2405.16342`,
Theorem 1) on the locally torsion and locally nilpotent domain. -/
def ShinCharZeroOreJacobsonHypothesis : Prop :=
  ∀ {k : Type u} {R : Type v} [Field k] [CharZero k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) (δ : SigmaDerivation σ.toAlgHom),
    (∀ a : R, ∃ n > 0, (σ : R → R)^[n] a = a) →
    (∀ a : R, ∃ n : ℕ, (δ : R → R)^[n] a = 0) →
    ∀ (q : k), q ≠ 0 → (∀ a : R, δ (σ a) = q • σ (δ a)) →
      ∀ p : OreExtension σ.toAlgHom δ,
        p ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) ↔
          (C (σ := σ.toAlgHom) (δ := δ) (coeff p 0) * X ∈
              Ring.jacobson (OreExtension σ.toAlgHom δ) ∧
            coeff p 0 ∈ Ring.jacobson R) ∧
          ∀ n : ℕ, 0 < n →
            C (σ := σ.toAlgHom) (δ := δ) (coeff p n) * X ∈
              Ring.jacobson (OreExtension σ.toAlgHom δ)

/-- **Main Theorem 1**: let `R` be an algebra over an uncountable field `k`,
===
`σ` a locally torsion `k`-algebra automorphism, and `δ` a locally nilpotent `q`-skew
`σ`-derivation. For every `t ∈ ℕ`, every element of
`I_t = {a ∈ R | a * x^t ∈ J(R[x; σ, δ])}` is nilpotent. -/
theorem isNilpotent_of_mem_monomialJacobsonLeftIdeal {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {t : ℕ} {a : R} (ha : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t) :
    IsNilpotent a := by
  obtain ⟨n, htn, hn, hfix⟩ := exists_ge_and_gt_and_iterate_eq hσ a t (nildeg δ hδ a)
  obtain ⟨d, hd⟩ := exists_prod_iterate_sigma_eq_zero hδ hskew ha htn hn
  refine ⟨d, ?_⟩
  rw [← prod_ofFn_iterate_mul_eq_pow hfix d]
  exact hd

/-- Elementwise form of **Main Theorem 1**: if
`C a * X ^ t ∈ Ring.jacobson (OreExtension σ.toAlgHom δ)` over an uncountable field `k` with
locally torsion `σ` and locally nilpotent `q`-skew `δ`, then `a` is nilpotent. -/
theorem isNilpotent_of_C_mul_X_pow_mem_jacobson {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {t : ℕ} {a : R}
    (ha : C (σ := σ.toAlgHom) (δ := δ) a * X ^ t ∈ Ring.jacobson (OreExtension σ.toAlgHom δ)) :
    IsNilpotent a :=
  isNilpotent_of_mem_monomialJacobsonLeftIdeal hσ hδ hskew ha

/-- Specialization of **Main Theorem 1** at `t = 0`: the constant-part
ideal `constantJacobsonIdeal σ.toAlgHom δ = J(R[x; σ, δ]) ∩ R` is a nil two-sided ideal of `R`. -/
theorem isNil_constantJacobsonIdeal {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ) :
    ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a := by
  intro a ha
  rw [← monomialJacobsonLeftIdeal_zero_eq_constantJacobsonIdeal] at ha
  exact isNilpotent_of_mem_monomialJacobsonLeftIdeal hσ hδ hskew ha

private theorem sigma_mem_monomialJacobsonLeftIdeal {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom} {q : k} (hq : q ≠ 0)
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) {t : ℕ} {a : R}
    (ha : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t) :
    σ a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t := by
  let φ : OreExtension σ.toAlgHom δ →ₐ[k] OreExtension σ.toAlgHom δ :=
    OreExtension.liftAlgHom (OreExtension.CAlgHom.comp σ.toAlgHom) (q⁻¹ • X) fun r ↦ by
      simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C]
      rw [smul_mul_assoc, OreExtension.X_mul_C, smul_add, mul_smul_comm]
      have h1 : (σ.toAlgHom : R → R) ((σ.toAlgHom : R → R) r) = σ (σ r) := rfl
      have h2 : δ ((σ.toAlgHom : R → R) r) = δ (σ r) := rfl
      rw [h1, h2, hskew r, map_smul, smul_smul, inv_mul_cancel₀ hq, one_smul]
      rfl
  let ψ : OreExtension σ.toAlgHom δ →ₐ[k] OreExtension σ.toAlgHom δ :=
    OreExtension.liftAlgHom (OreExtension.CAlgHom.comp σ.symm.toAlgHom) (q • X) fun r ↦ by
      simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C]
      have hcomm : q • δ (σ.symm r) = σ.symm (δ r) := by
        apply σ.injective
        rw [map_smul, ← hskew (σ.symm r), AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      have h1 : (σ.toAlgHom : R → R) ((σ.symm.toAlgHom : R → R) r) = r := σ.apply_symm_apply r
      have h2 : δ ((σ.symm.toAlgHom : R → R) r) = δ (σ.symm r) := rfl
      have h3 : (σ.symm.toAlgHom : R → R) ((σ.toAlgHom : R → R) r) = r := σ.symm_apply_apply r
      have h4 : (σ.symm.toAlgHom : R → R) (δ r) = σ.symm (δ r) := rfl
      rw [smul_mul_assoc, OreExtension.X_mul_C, h1, h2, smul_add, mul_smul_comm, ← map_smul,
        hcomm, h3, h4]
  have hsec : ∀ y : OreExtension σ.toAlgHom δ, φ (ψ y) = y := by
    have hcomp : φ.comp ψ = AlgHom.id k (OreExtension σ.toAlgHom δ) := by
      refine OreExtension.algHom_ext (fun r ↦ ?_) ?_
      · simp [φ, ψ]
      · simp [φ, ψ, smul_smul, mul_inv_cancel₀ hq]
    exact AlgHom.congr_fun hcomp
  have hφ_mem : φ (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t) ∈
      Ring.jacobson (OreExtension σ.toAlgHom δ) := by
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
    have hy : IsUnit (1 + ψ y * (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha (ψ y)
    have hmap := hy.map φ.toRingHom
    have heq : φ.toRingHom (1 + ψ y * (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t)) =
        1 + y * φ (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t) := by
      rw [map_add, map_one, map_mul]
      exact congrArg (fun z ↦ 1 + z * φ (C a * X ^ t)) (hsec y)
    rwa [heq] at hmap
  have hφ_eval : φ (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t) =
      (q⁻¹) ^ t • (C (σ := σ.toAlgHom) (δ := δ) (σ a) * X ^ t) := by
    rw [map_mul, map_pow]
    have hC : φ (C (σ := σ.toAlgHom) (δ := δ) a) = C (σ a) := by simp [φ]
    have hX : φ (X (σ := σ.toAlgHom) (δ := δ)) = q⁻¹ • X := by simp [φ]
    rw [hC, hX, smul_pow, mul_smul_comm]
  rw [hφ_eval] at hφ_mem
  have hmul := (Ring.jacobson (OreExtension σ.toAlgHom δ)).smul_mem
    (algebraMap k (OreExtension σ.toAlgHom δ) (q ^ t)) hφ_mem
  have hcancel : algebraMap k (OreExtension σ.toAlgHom δ) (q ^ t) •
      ((q⁻¹) ^ t • (C (σ := σ.toAlgHom) (δ := δ) (σ a) * X ^ t)) =
      C (σ := σ.toAlgHom) (δ := δ) (σ a) * X ^ t := by
    rw [smul_eq_mul, ← Algebra.smul_def, smul_smul, ← mul_pow, mul_inv_cancel₀ hq, one_pow,
      one_smul]
  rw [mem_monomialJacobsonLeftIdeal_iff]
  rwa [hcancel] at hmul

private theorem delta_mem_monomialJacobsonLeftIdeal {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {σ : R ≃ₐ[k] R} {δ : SigmaDerivation σ.toAlgHom} {q : k} (hq : q ≠ 0)
    (hskew : ∀ a : R, δ (σ a) = q • σ (δ a)) {t : ℕ} {a : R}
    (ha : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t) :
    δ a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t := by
  have hσa : C (σ := σ.toAlgHom) (δ := δ) (σ a) * X ^ t ∈
      Ring.jacobson (OreExtension σ.toAlgHom δ) :=
    sigma_mem_monomialJacobsonLeftIdeal hq hskew ha
  rw [mem_monomialJacobsonLeftIdeal_iff] at ha ⊢
  have hrel : C (σ := σ.toAlgHom) (δ := δ) (δ a) * X ^ t =
      X * (C a * X ^ t) - (C (σ a) * X ^ t) * X := by
    have hX : C (σ := σ.toAlgHom) (δ := δ) (δ a) = X * C a - C (σ a) * X := by
      rw [OreExtension.X_mul_C]
      exact (add_sub_cancel_left (C (σ a) * X) (C (δ a))).symm
    rw [hX, sub_mul, mul_assoc, mul_assoc, ← pow_succ', pow_succ, mul_assoc]
  rw [hrel]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_left _ X ha)
    (Ideal.mul_mem_right X _ hσa)

private theorem isUnit_one_add_of_pow_mem_jacobson {S : Type*} [Ring S] {z j : S} {m : ℕ}
    (hz : z ^ (m + 1) ∈ Ring.jacobson S) (hj : j ∈ Ring.jacobson S) :
    IsUnit (1 + (z + j)) := by
  let w : S := ∑ r ∈ Finset.range (m + 1), (-z) ^ r
  have hwL : w * (1 + z) = 1 - (-z) ^ (m + 1) := by
    have hrec : ∀ n : ℕ, (∑ r ∈ Finset.range n, (-z) ^ r) * (1 + z) = 1 - (-z) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ]
        noncomm_ring
    exact hrec (m + 1)
  have hwR : (1 + z) * w = 1 - (-z) ^ (m + 1) := by
    have hrec : ∀ n : ℕ, (1 + z) * (∑ r ∈ Finset.range n, (-z) ^ r) = 1 - (-z) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ']
        noncomm_ring
    exact hrec (m + 1)
  have hneg_mem : (-z) ^ (m + 1) ∈ Ring.jacobson S := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left z).mul_pow]
    exact Ideal.mul_mem_left _ ((-1 : S) ^ (m + 1)) hz
  have huL : IsUnit (w * (1 + (z + j))) := by
    have heq : w * (1 + (z + j)) = 1 + (w * j - (-z) ^ (m + 1)) := by
      calc
        w * (1 + (z + j)) = w * (1 + z) + w * j := by noncomm_ring
        _ = (1 - (-z) ^ (m + 1)) + w * j := by rw [hwL]
        _ = 1 + (w * j - (-z) ^ (m + 1)) := by abel
    rw [heq]
    have hmem : w * j - (-z) ^ (m + 1) ∈ Ring.jacobson S :=
      Ideal.sub_mem _ (Ideal.mul_mem_left _ w hj) hneg_mem
    simpa [one_mul] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
  have huR : IsUnit ((1 + (z + j)) * w) := by
    have heq : (1 + (z + j)) * w = 1 + (j * w - (-z) ^ (m + 1)) := by
      calc
        (1 + (z + j)) * w = (1 + z) * w + j * w := by noncomm_ring
        _ = (1 - (-z) ^ (m + 1)) + j * w := by rw [hwR]
        _ = 1 + (j * w - (-z) ^ (m + 1)) := by abel
    rw [heq]
    have hmem : j * w - (-z) ^ (m + 1) ∈ Ring.jacobson S :=
      Ideal.sub_mem _ (Ideal.mul_mem_right w _ hj) hneg_mem
    simpa [one_mul] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
  obtain ⟨u₁, hu₁⟩ := huL
  obtain ⟨u₂, hu₂⟩ := huR
  have hleft_inv : ((↑(u₁⁻¹) : S) * w) * (1 + (z + j)) = 1 := by
    rw [mul_assoc, ← hu₁, Units.inv_mul]
  have hright_inv : (1 + (z + j)) * (w * (↑(u₂⁻¹) : S)) = 1 := by
    rw [← mul_assoc, ← hu₂, Units.mul_inv]
  have hinv_eq : (↑(u₁⁻¹) : S) * w = w * (↑(u₂⁻¹) : S) := by
    calc
      (↑(u₁⁻¹) : S) * w = ((↑(u₁⁻¹) : S) * w) * 1 := (mul_one _).symm
      _ = ((↑(u₁⁻¹) : S) * w) * ((1 + (z + j)) * (w * (↑(u₂⁻¹) : S))) := by rw [hright_inv]
      _ = (((↑(u₁⁻¹) : S) * w) * (1 + (z + j))) * (w * (↑(u₂⁻¹) : S)) := (mul_assoc _ _ _).symm
      _ = w * (↑(u₂⁻¹) : S) := by rw [hleft_inv, one_mul]
  exact ⟨⟨1 + (z + j), (↑(u₁⁻¹) : S) * w, hinv_eq ▸ hright_inv, hleft_inv⟩, rfl⟩

private theorem monomialJacobsonLeftIdeal_succ_le {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ) (t : ℕ) :
    monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) ≤
      monomialJacobsonLeftIdeal σ.toAlgHom δ t := by
  rcases isQSkew_iff.mp hskew with ⟨q, hq_with⟩
  rcases isQSkewWith_iff.mp hq_with with ⟨hq, hq_skew⟩
  have hqskew : IsQSkew δ := isQSkew_iff.mpr ⟨q, hq_with⟩
  have hiter_mem : ∀ {x : R}, x ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) →
      ∀ i j : ℕ, (σ : R → R)^[i] ((δ : R → R)^[j] x) ∈
        monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) := by
    intro x hx i j
    have hδj : (δ : R → R)^[j] x ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) := by
      induction j with
      | zero => exact hx
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact delta_mem_monomialJacobsonLeftIdeal hq hq_skew ih
    induction i with
    | zero => exact hδj
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact sigma_mem_monomialJacobsonLeftIdeal hq hq_skew ih
  have hmon_expand : ∀ (b : R) (n : ℕ) {x : R},
      x ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) →
      ∃ j ∈ Ring.jacobson (OreExtension σ.toAlgHom δ),
        (C (σ := σ.toAlgHom) (δ := δ) b * X ^ n) * (C x * X ^ t) =
          C (b * (δ : R → R)^[n] x) * X ^ t + j := by
    intro b n x hx
    have hmul : (C (σ := σ.toAlgHom) (δ := δ) b * X ^ n) * (C x * X ^ t) =
        ∑ i ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n i •
            (C (b * (σ : R → R)^[i] ((δ : R → R)^[n - i] x)) * X ^ (i + t)) := by
      rw [mul_assoc (C b), ← mul_assoc (X ^ n), X_pow_mul_C_eq_sum_qBinom hq_skew,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, mul_assoc (C _), ← pow_add, ← mul_assoc (C b),
        ← OreExtension.C_mul]
      rfl
    rw [hmul, Finset.sum_range_succ', QAnalogue.qBinom_zero_right, one_smul, Nat.sub_zero,
      Function.iterate_zero_apply, zero_add, add_comm]
    refine ⟨_, Submodule.sum_mem _ fun i _ ↦ ?_, rfl⟩
    have hcoef_mem : b * (σ : R → R)^[i + 1] ((δ : R → R)^[n - (i + 1)] x) ∈
        monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) :=
      (monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1)).smul_mem b (hiter_mem hx (i + 1) _)
    rw [mem_monomialJacobsonLeftIdeal_iff] at hcoef_mem
    have hexp : X (σ := σ.toAlgHom) (δ := δ) ^ (i + 1 + t) = X ^ (t + 1) * X ^ i := by
      rw [← pow_add, show t + 1 + i = i + 1 + t by omega]
    rw [hexp, ← mul_assoc, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right (X ^ i) _ hcoef_mem)
  intro a ha
  rw [mem_monomialJacobsonLeftIdeal_iff]
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun f ↦ ?_
  have hf_expand : ∃ (c : R) (_ : c ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1))
      (j : OreExtension σ.toAlgHom δ), j ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) ∧
      f * (C (σ := σ.toAlgHom) (δ := δ) a * X ^ t) = C c * X ^ t + j := by
    have hchoose : ∀ n ∈ f.toFinsupp.support,
        ∃ j ∈ Ring.jacobson (OreExtension σ.toAlgHom δ),
          (C (σ := σ.toAlgHom) (δ := δ) (coeff f n) * X ^ n) * (C a * X ^ t) =
            C (coeff f n * (δ : R → R)^[n] a) * X ^ t + j :=
      fun n _ ↦ hmon_expand (coeff f n) n ha
    choose jF hjF_mem hjF_eq using hchoose
    refine ⟨∑ n ∈ f.toFinsupp.support, coeff f n * (δ : R → R)^[n] a,
      Submodule.sum_mem _ fun n _ ↦ (monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1)).smul_mem _
        (by simpa using hiter_mem ha 0 n),
      ∑ n ∈ f.toFinsupp.support.attach, jF n.1 n.2,
      Submodule.sum_mem _ fun n _ ↦ hjF_mem n.1 n.2, ?_⟩
    conv_lhs => rw [← OreExtension.sum_monomial_eq f]
    rw [Finset.sum_mul, ← Finset.sum_attach f.toFinsupp.support]
    have hsum_eq :
        ∑ x ∈ f.toFinsupp.support.attach,
            OreExtension.monomial (σ := σ.toAlgHom) (δ := δ) x.1 (coeff f x.1) *
              (C a * X ^ t) =
        ∑ x ∈ f.toFinsupp.support.attach,
            (C (coeff f x.1 * (δ : R → R)^[x.1] a) * X ^ t + jF x.1 x.2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← OreExtension.C_mul_X_pow_eq_monomial]
      exact hjF_eq x.1 x.2
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
    congr 2
    exact congrArg C (Finset.sum_attach f.toFinsupp.support fun n ↦ coeff f n * (δ : R → R)^[n] a)
  obtain ⟨c, hc, j, hj, hfeq⟩ := hf_expand
  have hpow_cong : ∀ m : ℕ, ∃ jm ∈ Ring.jacobson (OreExtension σ.toAlgHom δ),
      (C (σ := σ.toAlgHom) (δ := δ) c * X ^ t) ^ (m + 1) =
        C (c * ((δ : R → R)^[t] c) ^ m) * X ^ t + jm := by
    intro m
    induction m with
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨jm, hjm_mem, hjm_eq⟩ := ih
      obtain ⟨jstep, hjstep_mem, hjstep_eq⟩ :=
        hmon_expand (c * ((δ : R → R)^[t] c) ^ m) t hc
      refine ⟨jstep + jm * (C c * X ^ t),
        Ideal.add_mem _ hjstep_mem (Ideal.mul_mem_right _ _ hjm_mem), ?_⟩
      rw [pow_succ, hjm_eq, add_mul, hjstep_eq, mul_assoc, ← pow_succ, add_assoc]
  have hδc_mem : (δ : R → R)^[t] c ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ (t + 1) := by
    simpa using hiter_mem hc 0 t
  obtain ⟨m, hm⟩ := isNilpotent_of_mem_monomialJacobsonLeftIdeal hσ hδ hqskew hδc_mem
  obtain ⟨jm, hjm_mem, hjm_eq⟩ := hpow_cong m
  have hzpow : (C (σ := σ.toAlgHom) (δ := δ) c * X ^ t) ^ (m + 1) ∈
      Ring.jacobson (OreExtension σ.toAlgHom δ) := by
    rw [hjm_eq, hm, mul_zero, map_zero, zero_mul, zero_add]
    exact hjm_mem
  rw [hfeq]
  exact isUnit_one_add_of_pow_mem_jacobson hzpow hj

/-- Under the hypotheses of **Main Theorem 1**, the monomial Jacobson left ideal
`I_t = {a ∈ R | a * x^t ∈ J(R[x; σ, δ])}` coincides with the constant-part two-sided ideal
`J(R[x; σ, δ]) ∩ R` for every `t ∈ ℕ`. -/
theorem monomialJacobsonLeftIdeal_eq_constantJacobsonIdeal {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ) (t : ℕ) :
    monomialJacobsonLeftIdeal σ.toAlgHom δ t = constantJacobsonIdeal σ.toAlgHom δ := by
  induction t with
  | zero => exact monomialJacobsonLeftIdeal_zero_eq_constantJacobsonIdeal σ.toAlgHom δ
  | succ t ih =>
    apply le_antisymm
    · exact (monomialJacobsonLeftIdeal_succ_le hσ hδ hskew t).trans ih.le
    · intro a ha
      rw [mem_monomialJacobsonLeftIdeal_iff]
      rw [PaperLib.OreExtension.mem_constantJacobsonIdeal_iff] at ha
      exact Ideal.mul_mem_right (X ^ (t + 1)) _ ha

/-- Right-multiplication closure for **Main Theorem 1**: for every `t ∈ ℕ`,
`I_t = {a ∈ R | a * x^t ∈ J(R[x; σ, δ])}` is closed under right multiplication by elements of `R`,
hence is a **two-sided** ideal of `R`. -/
theorem monomialJacobsonLeftIdeal_mul_mem_right {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    {t : ℕ} {a : R} (ha : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t) (r : R) :
    a * r ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t := by
  rw [monomialJacobsonLeftIdeal_eq_constantJacobsonIdeal hσ hδ hskew t] at ha ⊢
  exact PaperLib.OreExtension.constantJacobsonIdeal_mul_mem_right ha r

/-- Complete two-sided nil ideal formulation of **Main Theorem 1**: over an
uncountable field `k`, for any locally torsion `k`-algebra automorphism `σ`, locally nilpotent
`q`-skew `σ`-derivation `δ`, and `t ∈ ℕ`, `I_t = {a ∈ R | a * x^t ∈ J(R[x; σ, δ])}` is a nil
two-sided ideal of `R`. -/
theorem monomialJacobsonIdeal_isTwoSided_and_nil {k R : Type*} [Field k] [Uncountable k]
    [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ) (t : ℕ) :
    (∀ a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t,
      ∀ r : R, a * r ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t) ∧
    (∀ a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ t, IsNilpotent a) :=
  ⟨fun _ ha r ↦ monomialJacobsonLeftIdeal_mul_mem_right hσ hδ hskew ha r,
   fun _ ha ↦ isNilpotent_of_mem_monomialJacobsonLeftIdeal hσ hδ hskew ha⟩

/-- **Corollary 10: `$q$`-Skew Amitsur's Theorem**: over an uncountable
field `k` of characteristic zero, if `σ` is a locally torsion `k`-algebra automorphism and `δ` is a
locally nilpotent `q`-skew `σ`-derivation (`q ≠ 0`), then assuming Shin's characteristic-zero Ore
Jacobson decomposition (`OreExtension.ShinCharZeroOreJacobsonHypothesis`), `HoldsSkewAmitsur`
holds: `J(R[x; σ, δ]) = (J(R[x; σ, δ]) ∩ R)[x; σ, δ]` and `J(R[x; σ, δ]) ∩ R` is a nil two-sided
ideal of `R`. -/
theorem holdsSkewAmitsur_of_charZero {k : Type u} {R : Type v} [Field k] [CharZero k]
    [Uncountable k] [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (hShin : ShinCharZeroOreJacobsonHypothesis.{u, v}) :
    HoldsSkewAmitsur σ δ q hq hskew := by
  have hqskew : IsQSkew δ := isQSkew_iff.mpr ⟨q, isQSkewWith_iff.mpr ⟨hq, hskew⟩⟩
  have hdecomp :=
    hShin σ δ (isLocallyTorsion_iff.mp hσ) (isLocallyNilpotent_iff.mp hδ) q hq hskew
  have hI_nil : ∀ a : R,
      C (σ := σ.toAlgHom) (δ := δ) a * X ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) →
        IsNilpotent a := by
    intro a ha
    have ha1 : C (σ := σ.toAlgHom) (δ := δ) a * X ^ 1 ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) :=
      by simpa only [pow_one] using ha
    exact isNilpotent_of_C_mul_X_pow_mem_jacobson hσ hδ hqskew ha1
  have hI_le_jac : ∀ a : R,
      C (σ := σ.toAlgHom) (δ := δ) a * X ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) →
        a ∈ Ring.jacobson R := by
    intro a ha
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
    have hya :
        C (σ := σ.toAlgHom) (δ := δ) (y * a) * X ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) := by
      have ha1 : a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ 1 := by
        simpa only [mem_monomialJacobsonLeftIdeal_iff, pow_one] using ha
      have hya1 : y * a ∈ monomialJacobsonLeftIdeal σ.toAlgHom δ 1 :=
        (monomialJacobsonLeftIdeal σ.toAlgHom δ 1).smul_mem y ha1
      simpa only [mem_monomialJacobsonLeftIdeal_iff, pow_one] using hya1
    exact hI_nil (y * a) hya
  have hjac_iff_I : ∀ p : OreExtension σ.toAlgHom δ,
      p ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) ↔
        ∀ n : ℕ,
          C (σ := σ.toAlgHom) (δ := δ) (coeff p n) * X ∈
            Ring.jacobson (OreExtension σ.toAlgHom δ) := by
    intro p
    rw [hdecomp p]
    refine ⟨fun ⟨⟨h0, _⟩, hpos⟩ n ↦ ?_, fun hall ↦ ?_⟩
    · cases n with
      | zero => exact h0
      | succ m => exact hpos (m + 1) (Nat.succ_pos m)
    · exact ⟨⟨hall 0, hI_le_jac (coeff p 0) (hall 0)⟩, fun n _ ↦ hall n⟩
  have hconst_eq_I : ∀ a : R,
      a ∈ constantJacobsonIdeal σ.toAlgHom δ ↔
        C (σ := σ.toAlgHom) (δ := δ) a * X ∈ Ring.jacobson (OreExtension σ.toAlgHom δ) := by
    intro a
    rw [PaperLib.OreExtension.mem_constantJacobsonIdeal_iff, hjac_iff_I]
    refine ⟨fun h ↦ by simpa using h 0, fun ha n ↦ ?_⟩
    rw [OreExtension.coeff_C]
    split_ifs
    · exact ha
    · simp
  rw [PaperLib.OreExtension.holdsSkewAmitsur_iff]
  refine ⟨?_, isNil_constantJacobsonIdeal hσ hδ hqskew⟩
  rw [PaperLib.OreExtension.hasAmitsurProperty_iff]
  ext p
  rw [hjac_iff_I, PaperLib.OreExtension.mem_coeffConstantJacobsonIdeal_iff]
  exact forall_congr' fun n ↦ (hconst_eq_I (coeff p n)).symm

/-- Existential `IsQSkew δ` version of **Corollary 10**. -/
theorem holdsSkewAmitsur_of_charZero_of_isQSkew {k : Type u} {R : Type v} [Field k] [CharZero k]
    [Uncountable k] [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ) (hskew : IsQSkew δ)
    (hShin : ShinCharZeroOreJacobsonHypothesis.{u, v}) :
    ∃ (q : k) (hq : q ≠ 0) (hskew' : ∀ a : R, δ (σ a) = q • σ (δ a)),
      HoldsSkewAmitsur σ δ q hq hskew' := by
  rcases isQSkew_iff.mp hskew with ⟨q, hq_with⟩
  rcases isQSkewWith_iff.mp hq_with with ⟨hq, hskew'⟩
  exact ⟨q, hq, hskew', holdsSkewAmitsur_of_charZero hσ hδ q hq hskew' hShin⟩

/-- First conclusion of **Corollary 10**:
`J(R[x; σ, δ]) = (J(R[x; σ, δ]) ∩ R)[x; σ, δ]`. -/
theorem jacobson_eq_coeffConstantJacobsonIdeal_of_charZero {k : Type u} {R : Type v} [Field k]
    [CharZero k] [Uncountable k] [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (hShin : ShinCharZeroOreJacobsonHypothesis.{u, v}) :
    Ring.jacobson (OreExtension σ.toAlgHom δ) = coeffConstantJacobsonIdeal σ δ q hq hskew :=
  PaperLib.OreExtension.hasAmitsurProperty_iff.mp
    (PaperLib.OreExtension.holdsSkewAmitsur_iff.mp
      (holdsSkewAmitsur_of_charZero hσ hδ q hq hskew hShin)).1

/-- Second conclusion of **Corollary 10**:
`J(R[x; σ, δ]) ∩ R` is a nil two-sided ideal of `R`. -/
theorem isNil_constantJacobsonIdeal_of_charZero {k : Type u} {R : Type v} [Field k] [CharZero k]
    [Uncountable k] [Ring R] [Algebra k R] {σ : R ≃ₐ[k] R} (hσ : IsLocallyTorsion σ)
    {δ : SigmaDerivation σ.toAlgHom} (hδ : IsLocallyNilpotent δ)
    (q : k) (hq : q ≠ 0) (hskew : ∀ a : R, δ (σ a) = q • σ (δ a))
    (hShin : ShinCharZeroOreJacobsonHypothesis.{u, v}) :
    ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a :=
  (PaperLib.OreExtension.holdsSkewAmitsur_iff.mp
    (holdsSkewAmitsur_of_charZero hσ hδ q hq hskew hShin)).2

end MainTheorems

/-! ### 4. Non-degenerate intended-domain witness over `ℂ` -/

section NonVacuityWitness

/-- Concrete non-degenerate intended-domain benchmark over the uncountable characteristic-zero
field `ℂ`: on the noncommutative `ℂ`-algebra `R = Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ`,
conjugation by `diag(1, -1)` on the matrix factor and the inner `σ`-derivation generated by
`(E₀₁, 0)` satisfy `IsLocallyTorsion`, `IsLocallyNilpotent`, `IsQSkewWith (-1)`, `σ ≠ refl`,
`δ ≠ 0`, and `constantJacobsonIdeal σ.toAlgHom δ ≠ ⊥` with nonzero nilpotent elements. -/
theorem exists_complex_noncomm_qSkew_amitsur_witness :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℂ R)
      (σ : R ≃ₐ[ℂ] R) (δ : SigmaDerivation σ.toAlgHom)
      (_ : IsLocallyTorsion σ) (_ : IsLocallyNilpotent δ),
      (∃ x y : R, x * y ≠ y * x) ∧
      σ ≠ AlgEquiv.refl ∧
      δ ≠ 0 ∧
      IsQSkewWith (-1 : ℂ) δ ∧
      constantJacobsonIdeal σ.toAlgHom δ ≠ ⊥ ∧
      ∀ a ∈ constantJacobsonIdeal σ.toAlgHom δ, IsNilpotent a := by
  let sMat : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun A ↦ Matrix.of fun i j ↦ if i = j then A i j else -A i j
  have hsMat_inv : ∀ A, sMat (sMat A) = A := fun A ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sMat]
  let σ : (Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ) ≃ₐ[ℂ]
      (Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ) :=
    { toFun := fun p ↦ (sMat p.1, p.2)
      invFun := fun p ↦ (sMat p.1, p.2)
      left_inv := fun ⟨A, z⟩ ↦ Prod.ext (hsMat_inv A) rfl
      right_inv := fun ⟨A, z⟩ ↦ Prod.ext (hsMat_inv A) rfl
      map_mul' := fun ⟨A₁, z₁⟩ ⟨A₂, z₂⟩ ↦ Prod.ext (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring) rfl
      map_add' := fun ⟨A₁, z₁⟩ ⟨A₂, z₂⟩ ↦ Prod.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sMat] <;> ring) rfl
      commutes' := fun c ↦ Prod.ext (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sMat, Algebra.algebraMap_eq_smul_one]) rfl }
  let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let gen : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ := (e01, 0)
  let δ : SigmaDerivation σ.toAlgHom := SigmaDerivation.inner σ.toAlgHom gen
  have hσ : IsLocallyTorsion σ :=
    isLocallyTorsion_iff.mpr fun ⟨A, z⟩ ↦ ⟨2, by omega, Prod.ext (hsMat_inv A) rfl⟩
  have hδ_sq : ∀ p : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ, δ (δ p) = 0 := fun ⟨A, z⟩ ↦
    Prod.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [δ, σ, gen, sMat, e01, Matrix.mul_apply]) (by simp [δ, σ, gen])
  have hδ : IsLocallyNilpotent δ := isLocallyNilpotent_iff.mpr fun p ↦ ⟨2, hδ_sq p⟩
  have hskew : IsQSkewWith (-1 : ℂ) δ :=
    isQSkewWith_iff.mpr ⟨by norm_num, fun ⟨A, z⟩ ↦ Prod.ext (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [δ, σ, gen, sMat, e01, Matrix.mul_apply]) (by simp [δ, σ, gen])⟩
  have hnoncomm :
      ∃ x y : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ, x * y ≠ y * x := by
    refine ⟨(e01, 0), (e10, 0), fun h ↦ ?_⟩
    have h00 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ ↦ p.1 0 0) h
    simp [e01, e10, Matrix.mul_apply] at h00
  have hσ_ne : σ ≠ AlgEquiv.refl := by
    intro h
    have h01 := congrArg
      (fun e : (Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ) ≃ₐ[ℂ]
          (Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ) ↦ (e (e01, 0)).1 0 1) h
    simp [σ, sMat, e01] at h01
    norm_num at h01
  have hδ_ne : δ ≠ 0 := by
    intro h
    have h01 := congrArg
      (fun d : SigmaDerivation σ.toAlgHom ↦ (d (e11, 0)).1 0 1) h
    simp [δ, σ, gen, sMat, e01, e11, Matrix.mul_apply] at h01
  let x₀ : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ := (0, DualNumber.eps)
  have hx₀_sq : x₀ * x₀ = 0 := Prod.ext (by simp [x₀]) DualNumber.eps_mul_eps
  have hx₀_mem : x₀ ∈ constantJacobsonIdeal σ.toAlgHom δ := by
    rw [PaperLib.OreExtension.mem_constantJacobsonIdeal_iff]
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun f ↦ ?_
    have hσx : (σ.toAlgHom : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ → _) x₀ = x₀ :=
      Prod.ext (by ext i j; simp [σ, sMat, x₀]) rfl
    have hδx : δ x₀ = 0 :=
      Prod.ext (by ext i j; simp [δ, σ, gen, sMat, x₀, Matrix.mul_apply])
        (by simp [δ, σ, gen, x₀])
    have hcomm_X : X (σ := σ.toAlgHom) (δ := δ) * C x₀ = C x₀ * X := by
      rw [OreExtension.X_mul_C, hσx, hδx, map_zero, add_zero]
    have hcomm_all : Commute f (C (σ := σ.toAlgHom) (δ := δ) x₀) := by
      induction f using OreExtension.induction_on_mul with
      | C r =>
        rw [Commute, SemiconjBy, ← OreExtension.C_mul, ← OreExtension.C_mul]
        congr 1
        exact Prod.ext (by simp [x₀]) (DualNumber.commute_eps_right r.2).eq
      | X => exact hcomm_X
      | add p q ihp ihq => exact ihp.add_left ihq
      | mul p q ihp ihq => exact ihp.mul_left ihq
    refine ⟨2, ?_⟩
    calc
      (f * C (σ := σ.toAlgHom) (δ := δ) x₀) ^ 2
        = f * (C x₀ * f) * C x₀ := by rw [pow_two]; noncomm_ring
      _ = f * (f * C x₀) * C x₀ := by rw [hcomm_all.eq]
      _ = (f * f) * (C x₀ * C x₀) := by noncomm_ring
      _ = 0 := by rw [← OreExtension.C_mul, hx₀_sq, map_zero, mul_zero]
  have hconst_ne : constantJacobsonIdeal σ.toAlgHom δ ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hx₀_mem
    have heps := congrArg
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ ↦ p.2.snd) hx₀_mem
    simp [x₀, DualNumber.snd_eps] at heps
  have : Uncountable ℂ := ⟨fun h ↦ not_countable_complex (Set.countable_univ_iff.mpr h)⟩
  exact ⟨Matrix (Fin 2) (Fin 2) ℂ × DualNumber ℂ, inferInstance, inferInstance, σ, δ, hσ, hδ,
    hnoncomm, hσ_ne, hδ_ne, hskew, hconst_ne, isNil_constantJacobsonIdeal hσ hδ hskew.isQSkew⟩

end NonVacuityWitness

end Papers.arxiv_2605_08100
