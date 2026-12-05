module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ambar Dubey, Tushar Singh, Shiv Datt Kumar,
"On Z-Noetherian Rings", arXiv:2610.16178v1, https://arxiv.org/abs/2610.16178. Original paper
copyright (c) 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.16178/README.md. -/

public import Mathlib.RingTheory.Ideal.Height
public import Papers.arxiv_2610_16178.SeparatingExamples

import PaperLib.RingTheory.Polynomial.McCoy
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Papers.arxiv_2610_16178.PrimaryDecomposition

/-!
# Krull Intersection, Hilbert Basis, and Krull's Principal Ideal Theorem for $Z$-Noetherian Rings

This module formalizes the $Z$-Noetherian analogues of Krull's Intersection Theorem, McCoy's
zero-divisor lemma for polynomial rings, Hilbert's Basis Theorem, and Krull's Principal Ideal
Theorem from Section 2 of Ambar Dubey, Tushar Singh, and Shiv Datt Kumar, *On $Z$-Noetherian Rings*
(`arXiv:2610.16178v1`), together with non-degenerate witnesses on $\mathbb{Q}[x, y] / (x^2, x y)$
(`Ring.DualXYQuot ℚ`) and $(k[x_0, x_1, \dots])[X]$ (`(MvPolynomial ℕ k)[X]`):

1. **Krull intersection type theorem**: over a $Z$-Noetherian commutative ring $R$ whose zero
   divisors $Z(R)$ form an ideal, for every ideal $I$ with $\sqrt{I} \subseteq Z(R)$, the
   intersection $J = \bigcap_{n \ge 1} I^n$ satisfies $J = I J$, and hence there exists $r \in R$
   with $r \equiv 1 \pmod{I}$ such that $r J = 0$.
2. **McCoy's theorem on zero divisors in $R[X]$**: if $f \in R[X]$ belongs to $Z(R[X])$ over a
   commutative ring $R$, there exists $c \in R \setminus \{0\}$ such that $C(c) f = 0$; consequently
   the leading-coefficient ideals $L_n(J)$ and $L(J)$ of any ideal $J \subseteq Z(R[X])$ are
   contained in $Z(R)$.
3. **Hilbert Basis Theorem for $Z$-Noetherian rings**: if $R$ is $Z$-Noetherian, then $R[X]$ is
   $Z$-Noetherian, proved directly from McCoy's theorem and stabilization of the ascending chain of
   leading-coefficient ideals $L_0(J) \subseteq L_1(J) \subseteq \cdots \subseteq Z(R)$, together
   with the non-Noetherian witness `(MvPolynomial ℕ k)[X]` over any field $k$.
4. **Krull's Principal Ideal Theorem for $Z$-Noetherian rings**: if $R$ is $Z$-Noetherian and $P$
   is a minimal prime ideal over $(x)$ with $P \subseteq Z(R)$, then the localization $R_P$ is
   Noetherian and $\mathrm{ht}(P) \le 1$ (noting that $\neg \mathrm{IsUnit}(x)$ follows
   automatically from $P \in \mathrm{Min}((x))$, and the proof holds without needing $x \neq 0$).
5. **Intended-domain sharpness witnesses on $\mathbb{Q}[x, y] / (x^2, x y)$**: on
   `Ring.DualXYQuot ℚ`, the principal ideal $I = (\bar{y})$ is non-nilpotent yet satisfies
   $\sqrt{I} \subseteq Z(R)$, instantiating the Krull intersection theorem outside nilpotent ideals,
   while $P = (\bar{x}, \bar{y})$ is minimal over $(\bar{y})$, lies in $Z(R)$, has Noetherian
   localization $R_P$, and attains the sharp height bound $\mathrm{ht}(P) = 1$ via the strict prime
   chain $(\bar{x}) \subsetneq (\bar{x}, \bar{y})$.

## Main declarations

* `Ideal.iInf_pow_eq_mul_iInf_pow_of_radical_subset_zeroDivisors`,
  `Ideal.exists_sub_one_mem_and_mul_iInf_pow_eq_zero`,
  `Ideal.exists_mk_eq_one_and_smul_iInf_pow_eq_bot`: idempotence $J = I J$ and annihilator
  congruence $r \equiv 1 \pmod{I}$, $r J = 0$ for $J = \bigcap_{n \ge 1} I^n$ when $Z(R)$ is an
  ideal and $\sqrt{I} \subseteq Z(R)$.
* `Polynomial.exists_ne_zero_C_mul_eq_zero_of_mem_zeroDivisors`,
  `Ideal.coe_leadingCoeff_subset_zeroDivisors_of_subset_zeroDivisors`,
  `Ideal.coe_leadingCoeffNth_subset_zeroDivisors_of_subset_zeroDivisors`: McCoy's constant
  annihilator theorem for $f \in Z(R[X])$ and inclusion of leading-coefficient ideals in $Z(R)$.
* `Polynomial.isZNoetherian`, `Polynomial.instIsZNoetherian`,
  `Polynomial.isZNoetherian_and_not_isNoetherianRing_mvPolynomial_nat`: Hilbert Basis Theorem for
  $Z$-Noetherian commutative rings and non-Noetherian polynomial ring witness.
* `Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors`,
  `Ideal.not_isUnit_of_mem_minimalPrimes_span_singleton`,
  `Ideal.height_le_one_of_mem_minimalPrimes_span_singleton_of_subset_zeroDivisors`,
  `Ideal.isNoetherianRing_atPrime_and_height_le_one_of_mem_minimalPrimes`: Krull's Principal Ideal
  Theorem for $Z$-Noetherian commutative rings.
* `Ring.instIsPrimeSpanDualXYXDualXYY`, `Ring.krull_intersection_dualXYQuot_witness`,
  `Ring.principal_ideal_theorem_dualXYQuot_height_eq_one`: non-degenerate and sharp height-one
  witnesses on `Ring.DualXYQuot ℚ`.

## Source correspondence

* `\label{z5}` (`Z-Noetherian_Ring.tex`, lines 208–223):
  `Ideal.iInf_pow_eq_mul_iInf_pow_of_radical_subset_zeroDivisors`,
  `Ideal.exists_sub_one_mem_and_mul_iInf_pow_eq_zero`,
  `Ideal.exists_mk_eq_one_and_smul_iInf_pow_eq_bot`,
  `Ring.krull_intersection_dualXYQuot_witness`.
* `\label{am1}` (`Z-Noetherian_Ring.tex`, lines 225–227):
  `Polynomial.exists_ne_zero_C_mul_eq_zero_of_mem_zeroDivisors`.
* `\label{z4}` (`Z-Noetherian_Ring.tex`, lines 229–262):
  `Ideal.coe_leadingCoeff_subset_zeroDivisors_of_subset_zeroDivisors`,
  `Ideal.coe_leadingCoeffNth_subset_zeroDivisors_of_subset_zeroDivisors`,
  `Polynomial.isZNoetherian`, `Polynomial.instIsZNoetherian`,
  `Polynomial.isZNoetherian_and_not_isNoetherianRing_mvPolynomial_nat`.
* `\label{z6}` / `\label{thm:PIT-Znoetherian}` and `\label{hagnu}` (`Z-Noetherian_Ring.tex`,
  lines 267–289): `Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors`,
  `Ideal.not_isUnit_of_mem_minimalPrimes_span_singleton`,
  `Ideal.height_le_one_of_mem_minimalPrimes_span_singleton_of_subset_zeroDivisors`,
  `Ideal.isNoetherianRing_atPrime_and_height_le_one_of_mem_minimalPrimes`,
  `Ring.instIsPrimeSpanDualXYXDualXYY`,
  `Ring.principal_ideal_theorem_dualXYQuot_height_eq_one`.

## Formalization notes

None.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace Papers.«arxiv_2610_16178»

/-! ### 1. Krull Intersection Type Theorem -/

section KrullIntersection

namespace Ideal

variable {R : Type*} [CommRing R] [Ring.IsZNoetherian R]

/-- In a $Z$-Noetherian commutative ring $R$ whose zero divisors `Ring.zeroDivisors R` form an
ideal, for every ideal $I$ with $\sqrt{I} \subseteq Z(R)$, the intersection
$J = \bigcap_{n \ge 1} I^n$ satisfies $J = I J$. -/
theorem iInf_pow_eq_mul_iInf_pow_of_radical_subset_zeroDivisors
    (hZ : ∃ Z : Ideal R, (Z : Set R) = Ring.zeroDivisors R) {I : Ideal R}
    (hI : (I.radical : Set R) ⊆ Ring.zeroDivisors R) :
    (⨅ n : ℕ, I ^ (n + 1)) = I * (⨅ n : ℕ, I ^ (n + 1)) := by
  let J : Ideal R := ⨅ n : ℕ, I ^ (n + 1)
  refine le_antisymm ?_ Ideal.mul_le_right
  have hIZ : (I : Set R) ⊆ Ring.zeroDivisors R := Set.Subset.trans Ideal.le_radical hI
  have hJI : J ≤ I := (iInf_le (fun n : ℕ ↦ I ^ (n + 1)) 0).trans_eq (pow_one I)
  have hBZ : ((I * J : Ideal R) : Set R) ⊆ Ring.zeroDivisors R :=
    Set.Subset.trans (Ideal.mul_le_right.trans hJI) hIZ
  obtain ⟨s, hs_inf, hs_prim⟩ := Ideal.exists_primary_decomposition_of_subset_zeroDivisors hZ hBZ
  change J ≤ I * J
  rw [← hs_inf, Finset.le_inf_iff]
  intro Q hQs
  dsimp only [id]
  have hQprim : Q.IsPrimary := hs_prim hQs
  have hIJ_le_Q : I * J ≤ Q := hs_inf ▸ Finset.inf_le hQs
  by_cases hIQ : I ≤ Q.radical
  · have hIfg : I.FG := Ring.IsZNoetherian.fg_of_subset_zeroDivisors hIZ
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIQ hIfg
    exact (iInf_le (fun n : ℕ ↦ I ^ (n + 1)) m).trans
      ((Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm)
  · obtain ⟨a, haI, haQrad⟩ := IsConcreteLE.not_le_iff_exists.mp hIQ
    intro x hxJ
    have hxaQ : x * a ∈ Q := mul_comm a x ▸ hIJ_le_Q (Ideal.mul_mem_mul haI hxJ)
    exact ((Ideal.isPrimary_iff.mp hQprim).2 hxaQ).resolve_right haQrad

/-- Krull intersection type theorem for $Z$-Noetherian commutative rings: if `Ring.zeroDivisors R`
forms an ideal of $R$ and $I$ is an ideal of $R$ with $\sqrt{I} \subseteq Z(R)$, then there exists
$r \in R$ with $r - 1 \in I$ annihilating every element of $\bigcap_{n \ge 1} I^n$. -/
theorem exists_sub_one_mem_and_mul_iInf_pow_eq_zero
    (hZ : ∃ Z : Ideal R, (Z : Set R) = Ring.zeroDivisors R) {I : Ideal R}
    (hI : (I.radical : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ r : R, r - 1 ∈ I ∧ ∀ x ∈ (⨅ n : ℕ, I ^ (n + 1)), r * x = 0 := by
  let J : Ideal R := ⨅ n : ℕ, I ^ (n + 1)
  have hIZ : (I : Set R) ⊆ Ring.zeroDivisors R := Set.Subset.trans Ideal.le_radical hI
  have hJZ : (J : Set R) ⊆ Ring.zeroDivisors R :=
    Set.Subset.trans ((iInf_le (fun n : ℕ ↦ I ^ (n + 1)) 0).trans_eq (pow_one I)) hIZ
  have hJfg : J.FG := Ring.IsZNoetherian.fg_of_subset_zeroDivisors hJZ
  have hJle : J ≤ I • J := by
    rw [smul_eq_mul]
    exact (iInf_pow_eq_mul_iInf_pow_of_radical_subset_zeroDivisors hZ hI).le
  obtain ⟨r, hr1, hrz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I J hJfg
    hJle
  exact ⟨r, hr1, fun x hx ↦ by simpa only [smul_eq_mul] using hrz x hx⟩

/-- Quotient-residue and submodule-annihilation form of the Krull intersection type theorem for
$Z$-Noetherian commutative rings: if `Ring.zeroDivisors R` forms an ideal of $R$ and
$\sqrt{I} \subseteq Z(R)$, then there exists $r \in R$ satisfying $r \equiv 1 \pmod{I}$ and
$r \cdot \bigcap_{n \ge 1} I^n = 0$. -/
theorem exists_mk_eq_one_and_smul_iInf_pow_eq_bot
    (hZ : ∃ Z : Ideal R, (Z : Set R) = Ring.zeroDivisors R) {I : Ideal R}
    (hI : (I.radical : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ r : R, Ideal.Quotient.mk I r = 1 ∧ r • (⨅ n : ℕ, I ^ (n + 1)) = ⊥ := by
  obtain ⟨r, hr1, hrz⟩ := exists_sub_one_mem_and_mul_iInf_pow_eq_zero hZ hI
  refine ⟨r, ?_, ?_⟩
  · rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    exact hr1
  · rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, ← le_bot_iff, Ideal.mul_le]
    intro a ha x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Ideal.mem_bot, mul_right_comm, hrz x hx, zero_mul]

end Ideal

end KrullIntersection

/-! ### 2. McCoy's Theorem on Zero Divisors in Polynomial Rings -/

section McCoy

/-- **McCoy's Theorem** for commutative rings: if a polynomial $f \in R[X]$ belongs to
`Ring.zeroDivisors R[X]`, then there exists a nonzero scalar $c \in R \setminus \{0\}$ such that
$C(c) f = 0$. -/
theorem Polynomial.exists_ne_zero_C_mul_eq_zero_of_mem_zeroDivisors {R : Type*} [CommRing R]
    {f : R[X]} (hf : f ∈ Ring.zeroDivisors R[X]) :
    ∃ c : R, c ≠ 0 ∧ Polynomial.C c * f = 0 := by
  obtain ⟨g, hg0, hfg⟩ := Ring.mem_zeroDivisors_iff.mp hf
  by_cases hf0 : f = 0
  · have : Nontrivial R[X] := ⟨⟨g, 0, hg0⟩⟩
    have : Nontrivial R := (Polynomial.C : R →+* R[X]).domain_nontrivial
    exact ⟨1, one_ne_zero, by simp [hf0]⟩
  · exact Ring.isLeftMcCoy_iff_polynomial_C_mul.mp (Ring.IsMcCoy.of_commRing (R := R)).1 g f
      hg0 hf0 (mul_comm f g ▸ hfg)

namespace Ideal

/-- Over a commutative ring $R$, if an ideal $J$ of $R[X]$ is contained in `Ring.zeroDivisors R[X]`,
then its leading-coefficient ideal `J.leadingCoeff` is contained in `Ring.zeroDivisors R`. -/
theorem coe_leadingCoeff_subset_zeroDivisors_of_subset_zeroDivisors {R : Type*} [CommRing R]
    {J : Ideal R[X]} (hJ : (J : Set R[X]) ⊆ Ring.zeroDivisors R[X]) :
    (J.leadingCoeff : Set R) ⊆ Ring.zeroDivisors R := by
  intro a ha
  obtain ⟨f, hfJ, rfl⟩ := (J.mem_leadingCoeff a).mp ha
  obtain ⟨c, hc0, hcf⟩ := Polynomial.exists_ne_zero_C_mul_eq_zero_of_mem_zeroDivisors (hJ hfJ)
  refine Ring.mem_zeroDivisors_iff.mpr ⟨c, hc0, ?_⟩
  rw [mul_comm, Polynomial.leadingCoeff, ← Polynomial.coeff_C_mul, hcf, Polynomial.coeff_zero]

/-- Over a commutative ring $R$, if an ideal $J$ of $R[X]$ is contained in `Ring.zeroDivisors R[X]`,
then for every $n \in \mathbb{N}$ its degree-$n$ leading-coefficient ideal `J.leadingCoeffNth n` is
contained in `Ring.zeroDivisors R`. -/
theorem coe_leadingCoeffNth_subset_zeroDivisors_of_subset_zeroDivisors {R : Type*} [CommRing R]
    {J : Ideal R[X]} (hJ : (J : Set R[X]) ⊆ Ring.zeroDivisors R[X]) (n : ℕ) :
    (J.leadingCoeffNth n : Set R) ⊆ Ring.zeroDivisors R := by
  refine Set.Subset.trans ?_ (coe_leadingCoeff_subset_zeroDivisors_of_subset_zeroDivisors hJ)
  intro a ha
  obtain ⟨p, hpJ, -, rfl⟩ := (J.mem_leadingCoeffNth n a).mp ha
  exact (J.mem_leadingCoeff p.leadingCoeff).mpr ⟨p, hpJ, rfl⟩

end Ideal

end McCoy

/-! ### 3. Hilbert Basis Theorem for $Z$-Noetherian Rings -/

section HilbertBasis

namespace Polynomial

private lemma degree_le_of_degree_le_succ_of_coeff_eq_zero {R : Type*} [Semiring R] {h : R[X]}
    {d : ℕ} (hdeg : h.degree ≤ (d + 1 : ℕ)) (hcoeff : h.coeff (d + 1) = 0) :
    h.degree ≤ (d : ℕ) := by
  by_cases hh0 : h = 0
  · simp [hh0]
  · rw [Polynomial.degree_eq_natDegree hh0] at hdeg ⊢
    norm_cast at hdeg ⊢
    refine Nat.le_of_lt_succ (lt_of_le_of_ne hdeg fun heq ↦ ?_)
    exact Polynomial.leadingCoeff_ne_zero.mpr hh0 (by rwa [Polynomial.leadingCoeff, heq])

/-- **Hilbert Basis Theorem for $Z$-Noetherian Rings**: if $R$ is a $Z$-Noetherian commutative ring,
then the polynomial ring $R[X]$ is $Z$-Noetherian. -/
theorem isZNoetherian {R : Type*} [CommRing R] [Ring.IsZNoetherian R] :
    Ring.IsZNoetherian R[X] where
  fg_of_subset_zeroDivisors {J} hJ := by
    classical
    let L : ℕ →o Ideal R :=
      { toFun := J.leadingCoeffNth
        monotone' := fun _ _ h ↦ J.leadingCoeffNth_mono h }
    have hLZ : ∀ n, (L n : Set R) ⊆ Ring.zeroDivisors R :=
      Ideal.coe_leadingCoeffNth_subset_zeroDivisors_of_subset_zeroDivisors hJ
    obtain ⟨m, hm⟩ := (Ring.isZNoetherian_iff_monotone_stabilizes.mp ‹_›) L hLZ
    have hfg : ∀ i : ℕ, ∃ s : Finset R, Ideal.span (s : Set R) = J.leadingCoeffNth i := fun i ↦
      Ring.IsZNoetherian.fg_of_subset_zeroDivisors (hLZ i)
    choose s hs using hfg
    have hlift : ∀ (i : ℕ) (a : R), a ∈ s i →
        ∃ p : R[X], p.degree ≤ (i : ℕ) ∧ p ∈ J ∧ p.coeff i = a := fun i a ha ↦ by
      have haL : a ∈ J.leadingCoeffNth i := hs i ▸ Ideal.subset_span ha
      obtain ⟨p, ⟨hpdeg, hpJ⟩, hpcoeff⟩ := Submodule.mem_map.mp haL
      exact ⟨p, Polynomial.mem_degreeLE.mp hpdeg, hpJ, hpcoeff⟩
    choose P hPdeg hPJ hPcoeff using hlift
    let S : Finset R[X] :=
      (Finset.range (m + 1)).biUnion fun i ↦ (s i).attach.image fun a ↦ P i a.1 a.2
    have hSJ : Ideal.span (S : Set R[X]) ≤ J := by
      rw [Ideal.span_le]
      intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists] at hp
      obtain ⟨i, -, a, ha, rfl⟩ := hp
      exact hPJ i a ha
    have hP_mem_span : ∀ {i : ℕ} (hi : i ≤ m) (x : {a // a ∈ s i}),
        P i x.1 x.2 ∈ Ideal.span (S : Set R[X]) := fun {i} hi x ↦
      Ideal.subset_span (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
          Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩⟩)
    have hind : ∀ (d : ℕ) (f : R[X]), f ∈ J → f.degree ≤ (d : ℕ) →
        f ∈ Ideal.span (S : Set R[X]) := by
      intro d
      induction d with
      | zero =>
        intro f hfJ hfdeg
        have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_degree_le_zero hfdeg
        have haL : f.coeff 0 ∈ Ideal.span (s 0 : Set R) := by
          rw [hs 0, J.mem_leadingCoeffNth_zero]
          exact hfC ▸ hfJ
        obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.mp haL
        let g : R[X] := ∑ x ∈ (s 0).attach, C (r x.1) * P 0 x.1 x.2
        have hg_mem : g ∈ Ideal.span (S : Set R[X]) :=
          Submodule.sum_mem _ fun x _ ↦ Ideal.mul_mem_left _ _ (hP_mem_span (Nat.zero_le m) x)
        have hfg_eq : g = f := by
          calc g
              = ∑ x ∈ (s 0).attach, C (r x.1) * C x.1 :=
                  Finset.sum_congr rfl fun x _ ↦ by
                    rw [Polynomial.eq_C_of_degree_le_zero (hPdeg 0 x.1 x.2), hPcoeff 0 x.1 x.2]
            _ = C (∑ x ∈ (s 0).attach, r x.1 * x.1) := by simp [← map_mul, map_sum]
            _ = C (∑ a ∈ s 0, r a * a) := by rw [Finset.sum_attach (s 0) (fun a ↦ r a * a)]
            _ = f := by
                simpa only [smul_eq_mul] using congrArg C hr |>.trans hfC.symm
        exact hfg_eq ▸ hg_mem
      | succ d ih =>
        intro f hfJ hfdeg
        let k : ℕ := min (d + 1) m
        have hkm : k ≤ m := Nat.min_le_right (d + 1) m
        have hkd : k ≤ d + 1 := Nat.min_le_left (d + 1) m
        have hLk : J.leadingCoeffNth (d + 1) = J.leadingCoeffNth k := by
          rcases le_total (d + 1) m with hle | hge
          · simp [k, Nat.min_eq_left hle]
          · dsimp only [k]
            rw [Nat.min_eq_right hge]
            exact hm (d + 1) hge
        have haL : f.coeff (d + 1) ∈ Ideal.span (s k : Set R) := by
          rw [hs k, ← hLk]
          exact Submodule.mem_map.mpr ⟨f, ⟨Polynomial.mem_degreeLE.mpr hfdeg, hfJ⟩, rfl⟩
        obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.mp haL
        let g : R[X] := ∑ x ∈ (s k).attach, C (r x.1) * X ^ (d + 1 - k) * P k x.1 x.2
        have hg_span : g ∈ Ideal.span (S : Set R[X]) :=
          Submodule.sum_mem _ fun x _ ↦
            Ideal.mul_mem_left _ (C (r x.1) * X ^ (d + 1 - k)) (hP_mem_span hkm x)
        have hg_deg : g.degree ≤ (d + 1 : ℕ) := by
          refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun x _ ↦ ?_)
          refine (Polynomial.degree_mul_le _ _).trans ?_
          refine (add_le_add (Polynomial.degree_C_mul_X_pow_le (d + 1 - k) (r x.1))
            (hPdeg k x.1 x.2)).trans ?_
          norm_cast
          omega
        have hg_coeff : g.coeff (d + 1) = f.coeff (d + 1) := by
          rw [Polynomial.finsetSum_coeff]
          have hsum :
              (∑ x ∈ (s k).attach, (C (r x.1) * X ^ (d + 1 - k) * P k x.1 x.2).coeff (d + 1)) =
                ∑ x ∈ (s k).attach, r x.1 * x.1 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (X ^ (d + 1 - k)),
              Polynomial.coeff_mul_X_pow', ite_eq_left (Nat.sub_le (d + 1) k),
              Nat.sub_sub_self hkd, hPcoeff k x.1 x.2]
          rw [hsum, Finset.sum_attach (s k) (fun a ↦ r a * a)]
          simpa only [smul_eq_mul] using hr
        have hsub_deg : (f - g).degree ≤ (d : ℕ) :=
          degree_le_of_degree_le_succ_of_coeff_eq_zero (Polynomial.degree_sub_le f g |>.trans
            (max_le hfdeg hg_deg)) (by rw [Polynomial.coeff_sub, hg_coeff, sub_self])
        have hsub_span : f - g ∈ Ideal.span (S : Set R[X]) :=
          ih (f - g) (J.sub_mem hfJ (hSJ hg_span)) hsub_deg
        simpa only [sub_add_cancel] using Ideal.add_mem _ hsub_span hg_span
    refine ⟨S, le_antisymm hSJ fun f hfJ ↦ ?_⟩
    exact hind f.natDegree f hfJ Polynomial.degree_le_natDegree

/-- Instance witnessing that the univariate polynomial ring $R[X]$ over any $Z$-Noetherian
commutative ring $R$ is $Z$-Noetherian. -/
instance instIsZNoetherian {R : Type*} [CommRing R] [Ring.IsZNoetherian R] :
    Ring.IsZNoetherian R[X] :=
  Polynomial.isZNoetherian

/-- Non-Noetherian specialization of the $Z$-Noetherian Hilbert Basis Theorem: over any field $k$,
`(MvPolynomial ℕ k)[X]` is $Z$-Noetherian yet not Noetherian. -/
theorem isZNoetherian_and_not_isNoetherianRing_mvPolynomial_nat (k : Type*) [Field k] :
    Ring.IsZNoetherian (MvPolynomial ℕ k)[X] ∧ ¬ IsNoetherianRing (MvPolynomial ℕ k)[X] := by
  refine ⟨inferInstance, fun hnoeth ↦ Ring.not_isNoetherianRing_mvPolynomial_nat k ?_⟩
  exact isNoetherianRing_of_surjective (MvPolynomial ℕ k)[X] (MvPolynomial ℕ k)
    (Polynomial.evalRingHom 0) fun p ↦ ⟨Polynomial.C p, Polynomial.eval_C⟩

end Polynomial

end HilbertBasis

/-! ### 4. Krull's Principal Ideal Theorem for $Z$-Noetherian Rings -/

section PrincipalIdealTheorem

/-- If $R$ is a $Z$-Noetherian commutative ring and $P$ is a prime ideal of $R$ whose carrier is
contained in `Ring.zeroDivisors R`, then the localization $R_P$ (`Localization.AtPrime P`) is a
Noetherian ring. -/
theorem Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [Ring.IsZNoetherian R] (P : Ideal R) [P.IsPrime]
    (hPZ : (P : Set R) ⊆ Ring.zeroDivisors R) :
    IsNoetherianRing (Localization.AtPrime P) := by
  refine (isNoetherianRing_iff_ideal_fg (Localization.AtPrime P)).mpr fun J ↦ ?_
  by_cases hJ : J = ⊤
  · exact hJ ▸ Ideal.fg_top (Localization.AtPrime P)
  · let I : Ideal R := J.under R
    have hIP : I ≤ P := fun x hxI ↦ by_contra fun hxP ↦
      hJ (J.eq_top_of_isUnit_mem hxI
        (IsLocalization.map_units (Localization.AtPrime P) (⟨x, hxP⟩ : P.primeCompl)))
    have hIfg : I.FG :=
      Ring.IsZNoetherian.fg_of_subset_zeroDivisors (Set.Subset.trans hIP hPZ)
    exact IsLocalization.map_under P.primeCompl (Localization.AtPrime P) J ▸
      hIfg.map (algebraMap R (Localization.AtPrime P))

namespace Ideal

/-- If $P$ is a minimal prime ideal over the principal ideal $(x)$ in a commutative semiring $R$,
then $x$ is not a unit of $R$. -/
theorem not_isUnit_of_mem_minimalPrimes_span_singleton {R : Type*} [CommSemiring R] {x : R}
    {P : Ideal R} (hPmin : P ∈ (Ideal.span {x}).minimalPrimes) : ¬ IsUnit x := fun hx ↦
  hPmin.isPrime.ne_top (P.eq_top_of_isUnit_mem (hPmin.le (Ideal.mem_span_singleton_self x)) hx)

/-- **Krull's Principal Ideal Theorem for $Z$-Noetherian Rings** (height bound): in a
$Z$-Noetherian commutative ring $R$, every minimal prime ideal $P$ over a principal ideal $(x)$
satisfying $P \subseteq Z(R)$ has height at most $1$. -/
theorem height_le_one_of_mem_minimalPrimes_span_singleton_of_subset_zeroDivisors {R : Type*}
    [CommRing R] [Ring.IsZNoetherian R] {x : R} {P : Ideal R}
    (hPmin : P ∈ (Ideal.span {x}).minimalPrimes)
    (hPZ : (P : Set R) ⊆ Ring.zeroDivisors R) : P.height ≤ 1 := by
  have : P.IsPrime := hPmin.isPrime
  have : IsNoetherianRing (Localization.AtPrime P) :=
    Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors P hPZ
  let f := algebraMap R (Localization.AtPrime P)
  have : ((Ideal.span {x}).map f).IsPrincipal :=
    ⟨⟨f x, by rw [Ideal.map_span, Set.image_singleton]⟩⟩
  have hloc : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing
      ((Ideal.span {x}).map f) (by
        rwa [IsLocalization.minimalPrimes_map P.primeCompl (Localization.AtPrime P)
          (Ideal.span {x}), Set.mem_preimage, Localization.AtPrime.under_maximalIdeal])
  rwa [← IsLocalization.height_under P.primeCompl,
    Localization.AtPrime.under_maximalIdeal] at hloc

/-- **Krull's Principal Ideal Theorem for $Z$-Noetherian Rings**: in a $Z$-Noetherian commutative
ring $R$, if $P$ is a minimal prime ideal over $(x)$ with $P \subseteq Z(R)$, then $R_P$ is
Noetherian and $\mathrm{ht}(P) \le 1$. -/
theorem isNoetherianRing_atPrime_and_height_le_one_of_mem_minimalPrimes {R : Type*} [CommRing R]
    [Ring.IsZNoetherian R] {x : R} {P : Ideal R}
    (hPmin : P ∈ (Ideal.span {x}).minimalPrimes)
    (hPZ : (P : Set R) ⊆ Ring.zeroDivisors R) :
    IsNoetherianRing (Localization.AtPrime P (hp := hPmin.isPrime)) ∧ P.height ≤ 1 := by
  let _ : P.IsPrime := hPmin.isPrime
  exact ⟨Localization.AtPrime.isNoetherianRing_of_subset_zeroDivisors P hPZ,
    height_le_one_of_mem_minimalPrimes_span_singleton_of_subset_zeroDivisors hPmin hPZ⟩

end Ideal

end PrincipalIdealTheorem

/-! ### 5. Intended-Domain and Sharpness Witnesses on $\mathbb{Q}[x, y] / (x^2, x y)$ -/

section DualXYQuotWitnesses

namespace Ring

/-- Over any field $k$, the ideal $(\bar{x}, \bar{y})$ of `Ring.DualXYQuot k` is prime. -/
instance instIsPrimeSpanDualXYXDualXYY (k : Type*) [Field k] :
    (Ideal.span {Ring.dualXYX k, Ring.dualXYY k}).IsPrime :=
  Ideal.isPrime_of_coe_eq_zeroDivisors (Ring.zeroDivisors_dualXYQuot k).symm

private noncomputable def dualXYQuotEvalPoly (k : Type*) [Field k] :
    Ring.DualXYQuot k →+* k[X] :=
  Ideal.Quotient.lift (Ring.dualXYIdeal k)
    (MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then (0 : k[X]) else Polynomial.X)).toRingHom
    (by
      intro p hp
      rw [Ring.dualXYIdeal_def] at hp
      refine Submodule.span_induction (fun _ hf ↦ ?_) (map_zero _)
        (fun _ _ _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
        (fun c _ _ hf ↦ by rw [smul_eq_mul, map_mul, hf, mul_zero]) hp
      rcases hf with rfl | rfl <;> simp)

private lemma sub_aeval_dualXYQuotEvalPoly_mem_span_dualXYX (k : Type*) [Field k]
    (z : Ring.DualXYQuot k) :
    z - Polynomial.aeval (Ring.dualXYY k) (dualXYQuotEvalPoly k z) ∈
      Ideal.span {Ring.dualXYX k} := by
  refine Quotient.inductionOn' z fun p ↦ ?_
  change Ideal.Quotient.mk (Ring.dualXYIdeal k) p -
    Polynomial.aeval (Ring.dualXYY k)
      (dualXYQuotEvalPoly k (Ideal.Quotient.mk (Ring.dualXYIdeal k) p)) ∈
    Ideal.span {Ring.dualXYX k}
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.C a) =
        algebraMap k (Ring.DualXYQuot k) a := rfl
    have hev : dualXYQuotEvalPoly k (Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.C a)) =
        Polynomial.C a := by
      simp [dualXYQuotEvalPoly]
    rw [hev, Polynomial.aeval_C, hC, sub_self]
    exact Submodule.zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    fin_cases i
    · dsimp only
      rw [Fin.zero_eta]
      have h0 : dualXYQuotEvalPoly k
          (Ideal.Quotient.mk (Ring.dualXYIdeal k) (p * MvPolynomial.X 0)) = 0 := by
        simp [dualXYQuotEvalPoly]
      rw [h0, map_zero, sub_zero, map_mul, ← Ring.dualXYX_def]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · dsimp only
      rw [Fin.mk_one]
      have h1 : dualXYQuotEvalPoly k
          (Ideal.Quotient.mk (Ring.dualXYIdeal k) (p * MvPolynomial.X 1)) =
          dualXYQuotEvalPoly k (Ideal.Quotient.mk (Ring.dualXYIdeal k) p) * Polynomial.X := by
        simp [dualXYQuotEvalPoly]
      rw [h1, map_mul, map_mul, Polynomial.aeval_X, ← Ring.dualXYY_def, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

private lemma ker_dualXYQuotEvalPoly (k : Type*) [Field k] :
    RingHom.ker (dualXYQuotEvalPoly k) = Ideal.span {Ring.dualXYX k} := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hz
    have h := sub_aeval_dualXYQuotEvalPoly_mem_span_dualXYX k z
    rwa [hz, map_zero, sub_zero] at h
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, Ring.dualXYX_def]
    simp [dualXYQuotEvalPoly]

private lemma isPrime_span_dualXYX (k : Type*) [Field k] :
    (Ideal.span {Ring.dualXYX k}).IsPrime := by
  rw [← ker_dualXYQuotEvalPoly]
  exact RingHom.ker_isPrime (dualXYQuotEvalPoly k)

private lemma dualXYY_notMem_span_dualXYX (k : Type*) [Field k] :
    Ring.dualXYY k ∉ Ideal.span {Ring.dualXYX k} := by
  rw [← ker_dualXYQuotEvalPoly, RingHom.mem_ker, Ring.dualXYY_def]
  have hX : dualXYQuotEvalPoly k (Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.X 1)) =
      Polynomial.X := by
    simp [dualXYQuotEvalPoly]
  rw [hX]
  exact Polynomial.X_ne_zero

private lemma span_dualXYX_dualXYY_mem_minimalPrimes_span_dualXYY (k : Type*) [Field k] :
    Ideal.span {Ring.dualXYX k, Ring.dualXYY k} ∈
      (Ideal.span {Ring.dualXYY k}).minimalPrimes := by
  refine ⟨⟨inferInstance,
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))⟩,
    fun q ⟨hq_prime, hYq⟩ _ ↦ ?_⟩
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  · exact hq_prime.mem_of_pow_mem 2 (by simp)
  · exact hYq (Ideal.mem_span_singleton_self _)

/-- Intended-domain witness for the $Z$-Noetherian Krull intersection theorem on
$\mathbb{Q}[x, y] / (x^2, x y)$ (`Ring.DualXYQuot ℚ`): for $I = (\bar{y})$, the generator $\bar{y}$
is not nilpotent, $\sqrt{I} \subseteq Z(R)$ holds, and there exists $r \in R$ with $r - 1 \in I$
annihilating $\bigcap_{n \ge 1} I^n$. -/
theorem krull_intersection_dualXYQuot_witness :
    Ring.dualXYY ℚ ∉ nilradical (Ring.DualXYQuot ℚ) ∧
      ((Ideal.span {Ring.dualXYY ℚ}).radical : Set (Ring.DualXYQuot ℚ)) ⊆
        Ring.zeroDivisors (Ring.DualXYQuot ℚ) ∧
      ∃ r : Ring.DualXYQuot ℚ, r - 1 ∈ Ideal.span {Ring.dualXYY ℚ} ∧
        ∀ z ∈ (⨅ n : ℕ, Ideal.span {Ring.dualXYY ℚ} ^ (n + 1)), r * z = 0 := by
  have hnot_nil : Ring.dualXYY ℚ ∉ nilradical (Ring.DualXYQuot ℚ) := by
    rw [Ring.nilradical_dualXYQuot]
    exact dualXYY_notMem_span_dualXYX ℚ
  have hrad_le : (Ideal.span {Ring.dualXYY ℚ}).radical ≤
      Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ} :=
    (inferInstance : (Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ}).IsPrime).radical_le_iff.mpr
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp))))
  have hradZ : ((Ideal.span {Ring.dualXYY ℚ}).radical : Set (Ring.DualXYQuot ℚ)) ⊆
      Ring.zeroDivisors (Ring.DualXYQuot ℚ) := by
    rw [Ring.zeroDivisors_dualXYQuot]
    exact hrad_le
  exact ⟨hnot_nil, hradZ, Ideal.exists_sub_one_mem_and_mul_iInf_pow_eq_zero
    (Ring.exists_ideal_coe_eq_zeroDivisors_dualXYQuot ℚ) hradZ⟩

/-- Sharpness witness for Krull's Principal Ideal Theorem on $\mathbb{Q}[x, y] / (x^2, x y)$
(`Ring.DualXYQuot ℚ`): for $x = \bar{y}$ and $P = (\bar{x}, \bar{y})$, $x$ is a nonzero nonunit,
$P$ is a minimal prime over $(x)$ with $P \subseteq Z(R)$, the localization $R_P$ is Noetherian,
and $\mathrm{ht}(P) = 1$. -/
theorem principal_ideal_theorem_dualXYQuot_height_eq_one :
    Ring.dualXYY ℚ ≠ 0 ∧
      ¬ IsUnit (Ring.dualXYY ℚ) ∧
      Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ} ∈
        (Ideal.span {Ring.dualXYY ℚ}).minimalPrimes ∧
      (Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ} : Set (Ring.DualXYQuot ℚ)) ⊆
        Ring.zeroDivisors (Ring.DualXYQuot ℚ) ∧
      IsNoetherianRing
        (Localization.AtPrime (Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ})) ∧
      (Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ}).height = 1 := by
  let P : Ideal (Ring.DualXYQuot ℚ) := Ideal.span {Ring.dualXYX ℚ, Ring.dualXYY ℚ}
  let Q : Ideal (Ring.DualXYQuot ℚ) := Ideal.span {Ring.dualXYX ℚ}
  have hy0 : Ring.dualXYY ℚ ≠ 0 := fun h0 ↦
    dualXYY_notMem_span_dualXYX ℚ (h0 ▸ Q.zero_mem)
  have hPmin : P ∈ (Ideal.span {Ring.dualXYY ℚ}).minimalPrimes :=
    span_dualXYX_dualXYY_mem_minimalPrimes_span_dualXYY ℚ
  have hy_nunit : ¬ IsUnit (Ring.dualXYY ℚ) :=
    Ideal.not_isUnit_of_mem_minimalPrimes_span_singleton hPmin
  have hPZ : (P : Set (Ring.DualXYQuot ℚ)) ⊆ Ring.zeroDivisors (Ring.DualXYQuot ℚ) :=
    (Ring.zeroDivisors_dualXYQuot ℚ).symm.subset
  obtain ⟨hnoeth, hle1⟩ :=
    Ideal.isNoetherianRing_atPrime_and_height_le_one_of_mem_minimalPrimes hPmin hPZ
  have : Q.IsPrime := isPrime_span_dualXYX ℚ
  have hQP : Q < P := lt_of_le_not_ge (Ideal.span_mono (by simp)) fun hPQ ↦
    dualXYY_notMem_span_dualXYX ℚ (hPQ (Ideal.subset_span (by simp)))
  have h1le : (1 : ℕ∞) ≤ P.height :=
    (le_add_left le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hQP)
  exact ⟨hy0, hy_nunit, hPmin, hPZ, hnoeth, le_antisymm hle1 h1le⟩

end Ring

end DualXYQuotWitnesses

end Papers.«arxiv_2610_16178»
