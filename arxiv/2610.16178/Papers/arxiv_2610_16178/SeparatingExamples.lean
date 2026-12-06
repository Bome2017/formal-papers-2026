module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ambar Dubey, Tushar Singh, Shiv Datt Kumar,
"On Z-Noetherian Rings", arXiv:2610.16178v1, https://arxiv.org/abs/2610.16178. Original paper
copyright (c) 2026 Ambar Dubey, Tushar Singh, Shiv Datt Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Papers.arxiv_2610_16178.Defs

import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Separating Examples and Counterexamples for $Z$-Noetherian Rings

This module formalizes the separating examples and sharpness counterexamples from Sections 1 and 2
of Ambar Dubey, Tushar Singh, and Shiv Datt Kumar, *On $Z$-Noetherian Rings* (`arXiv:2610.16178v1`),
together with concrete witnesses for two intermediate proof steps:

1. **Strictness of $\text{Noetherian} \implies \text{$Z$-Noetherian}$**: over any field $k$, the
   countably infinite polynomial ring $k[X_0, X_1, \dots]$ (`MvPolynomial ℕ k`) is an integral
   domain and hence $Z$-Noetherian, yet is not Noetherian, yielding a concrete $\mathbb{Q}$-algebra
   witness separating `Ring.IsZNoetherian` from `IsNoetherianRing`.
2. **Strictness of $\text{$Z$-Noetherian} \implies \text{$\mathrm{Nil}_*$-Noetherian}$**: for the
   countable Boolean product ring $R = \prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
   (`ℕ → ZMod 2`), we compute $Z(R) = \{a \mid \exists i,\; a_i = 0\}$ and $\mathrm{Nil}(R) = 0$,
   deduce `Ring.IsNilStarNoetherian (ℕ → ZMod 2)`, construct the ideal
   `Ring.finSupportIdealPiNatZModTwo` of finitely supported sequences inside $Z(R)$, prove it is
   not finitely generated, and conclude `¬ Ring.IsZNoetherian (ℕ → ZMod 2)`.
3. **Vanishing annihilator of an ideal in $Z(R)$ in the non-Noetherian setting**: over any field
   $k$, in $R = k[x_0, x_1, \dots] / (x_0^2, x_1^2, \dots)$ (`Ring.SquareZeroVarQuot k`), the ideal
   $I = (\bar{x}_0, \bar{x}_1, \dots)$ (`Ring.squareZeroVarMaxIdeal k`) is not finitely generated,
   satisfies $I \subseteq Z(R)$, and yet has $\mathrm{Ann}_R(I) = 0$, demonstrating that the
   Noetherian hypothesis cannot be omitted from the non-vanishing annihilator property of ideals in
   $Z(R)$.
4. **A $Z$-Noetherian ring where $Z(R)$ is an ideal strictly larger than $\mathrm{Nil}(R)$**: over
   any field $k$, the quotient $R = k[x, y] / (x^2, x y)$ (`Ring.DualXYQuot k`) is Noetherian and
   $Z$-Noetherian, satisfies $\mathrm{Nil}(R) = (\bar{x})$ while
   $Z(R) = (\bar{x}, \bar{y}) = \{f(\bar{y}) + a \bar{x} \mid f(0) = 0\}$, and hence witnesses that
   $Z(R)$ can form an ideal with $Z(R) \neq \mathrm{Nil}(R)$.
5. **Intermediate proof-step counterexamples on $(\mathbb{Z}/4\mathbb{Z})[X]$ and
   $\mathbb{Q}[x, y] / (x^2, x y)$**: while both the nil-quotient stability proposition and the
   primary decomposition theorem hold as stated, concrete witnesses on `Polynomial (ZMod 4)` and
   `Ring.DualXYQuot ℚ` show that two intermediate inclusions claimed in their source proofs need not
   hold verbatim.

## Main declarations

* `Ring.isZNoetherian_mvPolynomial_nat`, `Ring.not_isNoetherianRing_mvPolynomial_nat`,
  `Ring.exists_isZNoetherian_and_not_isNoetherianRing`: strict separation between Noetherian rings
  and $Z$-Noetherian rings via `MvPolynomial ℕ k` and `MvPolynomial ℕ ℚ`.
* `Ring.zeroDivisors_pi_nat_zmod_two`, `Ring.nilradical_pi_nat_zmod_two`,
  `Ring.isNilStarNoetherian_pi_nat_zmod_two`, `Ring.finSupportIdealPiNatZModTwo`,
  `Ring.finSupportIdealPiNatZModTwo_def`, `Ring.mem_finSupportIdealPiNatZModTwo_iff`,
  `Ring.coe_finSupportIdealPiNatZModTwo_subset_zeroDivisors`,
  `Ring.not_fg_finSupportIdealPiNatZModTwo`, `Ring.not_isZNoetherian_pi_nat_zmod_two`,
  `Ring.exists_isNilStarNoetherian_and_not_isZNoetherian`: strict separation between $Z$-Noetherian
  rings and $\mathrm{Nil}_*$-Noetherian rings on `ℕ → ZMod 2`.
* `Ring.squareZeroVarIdeal`, `Ring.squareZeroVarIdeal_def`, `Ring.mem_squareZeroVarIdeal_iff`,
  `Ring.SquareZeroVarQuot`, `Ring.instNontrivialSquareZeroVarQuot`, `Ring.squareZeroVarMaxIdeal`,
  `Ring.squareZeroVarMaxIdeal_def`, `Ring.not_fg_squareZeroVarMaxIdeal`,
  `Ring.not_isNoetherianRing_squareZeroVarQuot`,
  `Ring.coe_squareZeroVarMaxIdeal_subset_zeroDivisors`,
  `Ring.annihilator_squareZeroVarMaxIdeal_eq_bot`, `Ring.bot_colon_squareZeroVarMaxIdeal_eq_bot`:
  infinite square-zero variable quotient counterexample with $I \subseteq Z(R)$ and
  $\mathrm{Ann}_R(I) = 0$.
* `Ring.dualXYIdeal`, `Ring.dualXYIdeal_def`, `Ring.DualXYQuot`, `Ring.dualXYX`,
  `Ring.dualXYX_def`, `Ring.dualXYY`, `Ring.dualXYY_def`, `Ring.isNoetherianRing_dualXYQuot`,
  `Ring.instIsNoetherianRingDualXYQuot`, `Ring.isZNoetherian_dualXYQuot`, `Ring.dualXYX_sq`,
  `Ring.dualXYX_mul_dualXYY`, `Ring.dualXYX_ne_zero`, `Ring.instNontrivialDualXYQuot`,
  `Ring.isNilpotent_dualXYX`, `Ring.nilradical_dualXYQuot`, `Ring.zeroDivisors_dualXYQuot`,
  `Ring.zeroDivisors_dualXYQuot_eq_poly`, `Ring.exists_ideal_coe_eq_zeroDivisors_dualXYQuot`,
  `Ring.zeroDivisors_dualXYQuot_ne_nilradical`: zero-divisor and nilradical structure of
  $k[x, y] / (x^2, x y)$.
* `Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness`,
  `Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness`: concrete witnesses on
  `Polynomial (ZMod 4)` and `Ring.DualXYQuot ℚ` for intermediate proof steps in the nil-quotient
  proposition and primary decomposition theorem.

## Source correspondence

* Section 1 (`Z-Noetherian_Ring.tex`, lines 61–64): `Ring.isZNoetherian_mvPolynomial_nat`,
  `Ring.not_isNoetherianRing_mvPolynomial_nat`,
  `Ring.exists_isZNoetherian_and_not_isNoetherianRing`,
  `Ring.exists_isNilStarNoetherian_and_not_isZNoetherian`.
* Example 2.3 (`Z-Noetherian_Ring.tex`, lines 81–83): `Ring.zeroDivisors_pi_nat_zmod_two`,
  `Ring.nilradical_pi_nat_zmod_two`, `Ring.isNilStarNoetherian_pi_nat_zmod_two`,
  `Ring.finSupportIdealPiNatZModTwo`, `Ring.finSupportIdealPiNatZModTwo_def`,
  `Ring.mem_finSupportIdealPiNatZModTwo_iff`,
  `Ring.coe_finSupportIdealPiNatZModTwo_subset_zeroDivisors`,
  `Ring.not_fg_finSupportIdealPiNatZModTwo`, `Ring.not_isZNoetherian_pi_nat_zmod_two`.
* Proposition 2.4 proof (`Z-Noetherian_Ring.tex`, lines 90–93):
  `Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness`.
* Counterexample to Proposition 2.5 (`Z-Noetherian_Ring.tex`, lines 110–113):
  `Ring.squareZeroVarIdeal`, `Ring.squareZeroVarIdeal_def`, `Ring.mem_squareZeroVarIdeal_iff`,
  `Ring.SquareZeroVarQuot`, `Ring.instNontrivialSquareZeroVarQuot`, `Ring.squareZeroVarMaxIdeal`,
  `Ring.squareZeroVarMaxIdeal_def`, `Ring.not_fg_squareZeroVarMaxIdeal`,
  `Ring.not_isNoetherianRing_squareZeroVarQuot`,
  `Ring.coe_squareZeroVarMaxIdeal_subset_zeroDivisors`,
  `Ring.annihilator_squareZeroVarMaxIdeal_eq_bot`, `Ring.bot_colon_squareZeroVarMaxIdeal_eq_bot`.
* Theorem 2.8 proof (`Z-Noetherian_Ring.tex`, line 171):
  `Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness`.
* Example 2.9 (`Z-Noetherian_Ring.tex`, lines 174–176): `Ring.dualXYIdeal`,
  `Ring.dualXYIdeal_def`, `Ring.DualXYQuot`, `Ring.dualXYX`, `Ring.dualXYX_def`, `Ring.dualXYY`,
  `Ring.dualXYY_def`, `Ring.isNoetherianRing_dualXYQuot`, `Ring.instIsNoetherianRingDualXYQuot`,
  `Ring.isZNoetherian_dualXYQuot`, `Ring.dualXYX_sq`, `Ring.dualXYX_mul_dualXYY`,
  `Ring.dualXYX_ne_zero`, `Ring.instNontrivialDualXYQuot`, `Ring.isNilpotent_dualXYX`,
  `Ring.nilradical_dualXYQuot`, `Ring.zeroDivisors_dualXYQuot`,
  `Ring.zeroDivisors_dualXYQuot_eq_poly`, `Ring.exists_ideal_coe_eq_zeroDivisors_dualXYQuot`,
  `Ring.zeroDivisors_dualXYQuot_ne_nilradical`.

## Formalization notes

Two intermediate proof-step notes in `arXiv:2610.16178v1` (`Z-Noetherian_Ring.tex`), for results
whose statements remain valid (`Ring.IsZNoetherian.quotient_of_isNil` in
`Papers/arxiv_2610_16178/Defs.lean` and `Ideal.exists_primary_decomposition_of_subset_zeroDivisors`
in `Papers/arxiv_2610_16178/PrimaryDecomposition.lean`):

* **Proposition 2.4 (nil-quotient proposition, `Z-Noetherian_Ring.tex`, lines 90–93)**: for a
  $Z$-Noetherian ring $R$, a nil ideal $I$, and an ideal $J \subseteq Z(R/I)$, the source argument
  infers from $b \notin I$ that $b^n \neq 0$ for all $n \in \mathbb{N}$ and concludes that
  $J' = \varphi^{-1}(J) \subseteq Z(R)$. In $R = (\mathbb{Z}/4\mathbb{Z})[X]$ with nil ideal
  $I = (2 X)$, the constant $b = 2 \notin I$ satisfies $b^2 = 0$, and
  $J = (\bar{X}) \subseteq Z(R/I)$ has preimage $\varphi^{-1}(J) = (X) \nsubseteq Z(R)$
  (`Ring.quotient_nil_preimage_not_subset_zeroDivisors_witness`). Note that the proposition
  statement itself remains valid because any nonzero nil ideal forces $R$ (and hence $R/I$) to be
  Noetherian.
* **Theorem 2.8 (primary decomposition, `Z-Noetherian_Ring.tex`, line 171)**: for a $Z$-Noetherian
  ring $R$ in which $Z(R)$ is an ideal $Z$, given a non-primary ideal $I \subseteq Z(R)$ written as
  $I = K \cap L$ with proper ideals $I \subsetneq K$ and $I \subsetneq L$, the source argument sets
  $K_1 = K \cap Z(R)$ and writes $I \subsetneq K_1$. In $R = \mathbb{Q}[x, y] / (x^2, x y)$ with
  $Z = (\bar{x}, \bar{y}) = Z(R)$, taking $K = (\bar{x}, \bar{y} - 1)$, $L = Z$, and $I = K \cap Z$
  yields a non-primary ideal $I \subseteq Z(R)$ with proper factors $I \subsetneq K$ and
  $I \subsetneq L$, while $K_1 = K \cap Z = I$
  (`Ring.primary_decomposition_inter_zeroDivisors_eq_self_witness`). Note that the theorem
  statement itself remains valid via the $Z$-Noetherian dichotomy and Lasker–Noether decomposition
  when $Z \neq 0$ (and primality of $Z = 0$ otherwise).
-/

public section

namespace Papers.«arxiv_2610_16178»

namespace Ring

/-! ### 1. Strictness of $\text{Noetherian} \implies \text{$Z$-Noetherian}$ -/

section MvPolynomialNat

/-- Over any field $k$, the polynomial ring `MvPolynomial ℕ k` in countably infinitely many
indeterminates is $Z$-Noetherian because it is an integral domain. -/
theorem isZNoetherian_mvPolynomial_nat (k : Type*) [Field k] :
    Ring.IsZNoetherian (MvPolynomial ℕ k) :=
  Ring.IsZNoetherian.of_isDomain

/-- Over any field $k$, the polynomial ring `MvPolynomial ℕ k` in countably infinitely many
indeterminates is not a Noetherian ring. -/
theorem not_isNoetherianRing_mvPolynomial_nat (k : Type*) [Field k] :
    ¬ IsNoetherianRing (MvPolynomial ℕ k) :=
  MvPolynomial.not_isNoetherianRing ℕ k

/-- Existence of a commutative ring (`MvPolynomial ℕ ℚ`) that is $Z$-Noetherian yet not
Noetherian. -/
theorem exists_isZNoetherian_and_not_isNoetherianRing :
    ∃ (R : Type) (_ : CommRing R), Ring.IsZNoetherian R ∧ ¬ IsNoetherianRing R :=
  ⟨MvPolynomial ℕ ℚ, inferInstance, isZNoetherian_mvPolynomial_nat ℚ,
    not_isNoetherianRing_mvPolynomial_nat ℚ⟩

end MvPolynomialNat

/-! ### 2. Strictness of $\text{$Z$-Noetherian} \implies \text{$\mathrm{Nil}_*$-Noetherian}$ -/

section PiNatZModTwo

/-- In the countable product ring $R = \prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, an element
$a$ is a zero divisor if and only if $a_i = 0$ for at least one index $i \in \mathbb{N}$. -/
theorem zeroDivisors_pi_nat_zmod_two :
    Ring.zeroDivisors (ℕ → ZMod 2) = {a | ∃ i : ℕ, a i = 0} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext a
  simp only [Ring.mem_zeroDivisors_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨b, hb0, hab⟩ ↦ ?_, fun ⟨i, hai⟩ ↦ ?_⟩
  · obtain ⟨i, hbi⟩ := Function.ne_iff.mp hb0
    have habi : a i * b i = 0 := congrFun hab i
    exact ⟨i, (mul_eq_zero.mp habi).resolve_right hbi⟩
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro h0
      have h1 : (1 : ZMod 2) = 0 := by simpa using congrFun h0 i
      exact one_ne_zero h1
    · ext j
      by_cases hji : j = i
      · subst hji
        simp [hai]
      · simp [Pi.single_eq_of_ne hji]

/-- The nilradical of $\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is the zero ideal. -/
theorem nilradical_pi_nat_zmod_two : nilradical (ℕ → ZMod 2) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := mem_nilradical.mp ha
  ext i
  exact IsNilpotent.eq_zero ⟨n, by simpa using congrFun hn i⟩

/-- The product ring $\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is
$\mathrm{Nil}_*$-Noetherian since its nilradical is trivial. -/
theorem isNilStarNoetherian_pi_nat_zmod_two : Ring.IsNilStarNoetherian (ℕ → ZMod 2) := by
  refine Ring.isNilStarNoetherian_iff_le_nilradical.mpr fun I hI ↦ ?_
  rw [nilradical_pi_nat_zmod_two, le_bot_iff] at hI
  exact hI ▸ Submodule.fg_bot

/-- The ideal of sequences in $\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ having only
finitely many nonzero coordinates. -/
@[expose] def finSupportIdealPiNatZModTwo : Ideal (ℕ → ZMod 2) where
  carrier := {a : ℕ → ZMod 2 | {i : ℕ | a i ≠ 0}.Finite}
  add_mem' {a b} ha hb :=
    (ha.union hb).subset fun i hi ↦ by
      rw [Set.mem_ofPred_eq, Pi.add_apply] at hi
      by_contra h
      rw [Set.mem_union, not_or] at h
      simp only [Set.mem_ofPred_eq, not_not] at h
      exact hi (by simp [h.1, h.2])
  zero_mem' := by simp
  smul_mem' c {a} ha :=
    ha.subset fun i hi hai ↦ by
      rw [Set.mem_ofPred_eq, smul_eq_mul, Pi.mul_apply] at hi
      exact hi (by simp [hai])

/-- Definitional carrier characterization of `Ring.finSupportIdealPiNatZModTwo`. -/
theorem finSupportIdealPiNatZModTwo_def :
    (Ring.finSupportIdealPiNatZModTwo : Set (ℕ → ZMod 2)) =
      {a : ℕ → ZMod 2 | {i : ℕ | a i ≠ 0}.Finite} :=
  rfl

/-- Membership characterization for `Ring.finSupportIdealPiNatZModTwo`. -/
@[simp, grind =]
theorem mem_finSupportIdealPiNatZModTwo_iff {a : ℕ → ZMod 2} :
    a ∈ Ring.finSupportIdealPiNatZModTwo ↔ {i : ℕ | a i ≠ 0}.Finite :=
  Iff.rfl

/-- Every finitely supported sequence in $\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ vanishes
outside its finite support and is therefore a zero divisor. -/
theorem coe_finSupportIdealPiNatZModTwo_subset_zeroDivisors :
    (Ring.finSupportIdealPiNatZModTwo : Set (ℕ → ZMod 2)) ⊆ Ring.zeroDivisors (ℕ → ZMod 2) := by
  intro a ha
  rw [SetLike.mem_coe, mem_finSupportIdealPiNatZModTwo_iff] at ha
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset ha.toFinset
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi
  rw [zeroDivisors_pi_nat_zmod_two]
  exact ⟨i, hi⟩

/-- The ideal `Ring.finSupportIdealPiNatZModTwo` of finitely supported sequences in
$\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is not finitely generated. -/
theorem not_fg_finSupportIdealPiNatZModTwo : ¬ Ring.finSupportIdealPiNatZModTwo.FG := by
  rintro ⟨s, hs⟩
  classical
  let F : Finset ℕ :=
    s.attach.biUnion fun g ↦
      (mem_finSupportIdealPiNatZModTwo_iff.mp (hs ▸ Ideal.subset_span g.2)).toFinset
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset F
  have hle : Ring.finSupportIdealPiNatZModTwo ≤
      RingHom.ker (Pi.evalRingHom (fun _ ↦ ZMod 2) N) := by
    rw [← hs, Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, RingHom.mem_ker, Pi.evalRingHom_apply]
    by_contra hgN
    refine hN (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, ?_⟩)
    rwa [Set.Finite.mem_toFinset]
  let e : ℕ → ZMod 2 := Pi.single N 1
  have he : e ∈ Ring.finSupportIdealPiNatZModTwo := by
    rw [mem_finSupportIdealPiNatZModTwo_iff]
    refine (Set.finite_singleton N).subset fun i hi ↦ ?_
    by_contra hiN
    exact hi (Pi.single_eq_of_ne hiN 1)
  have h0 : e N = 0 := RingHom.mem_ker.mp (hle he)
  simp [e] at h0

/-- The product ring $\prod_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is not $Z$-Noetherian. -/
theorem not_isZNoetherian_pi_nat_zmod_two : ¬ Ring.IsZNoetherian (ℕ → ZMod 2) := fun hZ ↦
  not_fg_finSupportIdealPiNatZModTwo
    (hZ.fg_of_subset_zeroDivisors coe_finSupportIdealPiNatZModTwo_subset_zeroDivisors)

/-- Existence of a commutative ring (`ℕ → ZMod 2`) that is $\mathrm{Nil}_*$-Noetherian yet not
$Z$-Noetherian. -/
theorem exists_isNilStarNoetherian_and_not_isZNoetherian :
    ∃ (R : Type) (_ : CommRing R), Ring.IsNilStarNoetherian R ∧ ¬ Ring.IsZNoetherian R :=
  ⟨ℕ → ZMod 2, inferInstance, isNilStarNoetherian_pi_nat_zmod_two,
    not_isZNoetherian_pi_nat_zmod_two⟩

end PiNatZModTwo

/-! ### 3. Infinite Square-Zero Variable Quotient with Vanishing Annihilator -/

section SquareZeroVarQuot

/-- Over a field $k$, the monomial ideal $(X_0^2, X_1^2, \dots)$ in `MvPolynomial ℕ k` generated by
the squares of all variables. -/
@[expose] noncomputable def squareZeroVarIdeal (k : Type*) [Field k] :
    Ideal (MvPolynomial ℕ k) :=
  Ideal.span (Set.range fun i : ℕ ↦ (MvPolynomial.X i) ^ 2)

/-- Definitional unfolding of `Ring.squareZeroVarIdeal`. -/
theorem squareZeroVarIdeal_def (k : Type*) [Field k] :
    Ring.squareZeroVarIdeal k =
      Ideal.span (Set.range fun i : ℕ ↦ (MvPolynomial.X i : MvPolynomial ℕ k) ^ 2) :=
  rfl

/-- A multivariate polynomial $p \in k[X_0, X_1, \dots]$ belongs to `Ring.squareZeroVarIdeal k` if
and only if every exponent in its support has degree at least $2$ in some variable. -/
@[simp, grind =]
theorem mem_squareZeroVarIdeal_iff {k : Type*} [Field k] {p : MvPolynomial ℕ k} :
    p ∈ Ring.squareZeroVarIdeal k ↔ ∀ m ∈ p.support, ∃ i : ℕ, 2 ≤ m i := by
  have hset : Set.range (fun i : ℕ ↦ (MvPolynomial.X i : MvPolynomial ℕ k) ^ 2) =
      (fun s : ℕ →₀ ℕ ↦ MvPolynomial.monomial s (1 : k)) ''
        Set.range (fun i : ℕ ↦ Finsupp.single i 2) := by
    ext f
    simp [MvPolynomial.X_pow_eq_monomial]
  rw [squareZeroVarIdeal_def, hset, MvPolynomial.mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

/-- The quotient ring $k[X_0, X_1, \dots] / (X_0^2, X_1^2, \dots)$ over a field $k$. -/
abbrev SquareZeroVarQuot (k : Type*) [Field k] :=
  MvPolynomial ℕ k ⧸ Ring.squareZeroVarIdeal k

/-- Over any field $k$, the quotient ring `Ring.SquareZeroVarQuot k` is nontrivial. -/
instance instNontrivialSquareZeroVarQuot (k : Type*) [Field k] :
    Nontrivial (Ring.SquareZeroVarQuot k) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : MvPolynomial ℕ k) ∈ Ring.squareZeroVarIdeal k := htop ▸ Submodule.mem_top
  rw [mem_squareZeroVarIdeal_iff] at h1
  have h0 : (0 : ℕ →₀ ℕ) ∈ (1 : MvPolynomial ℕ k).support := by simp
  obtain ⟨i, hi⟩ := h1 0 h0
  simp at hi

/-- The ideal $(\bar{X}_0, \bar{X}_1, \dots)$ generated by the residue classes of all variables in
`Ring.SquareZeroVarQuot k`. -/
@[expose] noncomputable def squareZeroVarMaxIdeal (k : Type*) [Field k] :
    Ideal (Ring.SquareZeroVarQuot k) :=
  Ideal.span (Set.range fun i : ℕ ↦
    Ideal.Quotient.mk (Ring.squareZeroVarIdeal k) (MvPolynomial.X i))

/-- Definitional unfolding of `Ring.squareZeroVarMaxIdeal`. -/
theorem squareZeroVarMaxIdeal_def (k : Type*) [Field k] :
    Ring.squareZeroVarMaxIdeal k =
      Ideal.span (Set.range fun i : ℕ ↦
        Ideal.Quotient.mk (Ring.squareZeroVarIdeal k) (MvPolynomial.X i)) :=
  rfl

private lemma squareZeroVarIdeal_le_idealOfVars (k : Type*) [Field k] :
    Ring.squareZeroVarIdeal k ≤ MvPolynomial.idealOfVars ℕ k := by
  rw [squareZeroVarIdeal_def, Ideal.span_le, Set.range_subset_iff]
  intro i
  rw [sq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma map_mk_idealOfVars_eq_squareZeroVarMaxIdeal (k : Type*) [Field k] :
    (MvPolynomial.idealOfVars ℕ k).map (Ideal.Quotient.mk (Ring.squareZeroVarIdeal k)) =
      Ring.squareZeroVarMaxIdeal k := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, squareZeroVarMaxIdeal_def, ← Set.range_comp]
  rfl

/-- Over any field $k$, the ideal `Ring.squareZeroVarMaxIdeal k` of `Ring.SquareZeroVarQuot k` is
not finitely generated. -/
theorem not_fg_squareZeroVarMaxIdeal (k : Type*) [Field k] :
    ¬ (Ring.squareZeroVarMaxIdeal k).FG := by
  rintro ⟨s, hs⟩
  classical
  let π := Ideal.Quotient.mk (Ring.squareZeroVarIdeal k)
  have hmem : ∀ x ∈ s, ∃ g : MvPolynomial ℕ k, g ∈ MvPolynomial.idealOfVars ℕ k ∧ π g = x := by
    intro x hx
    have hx' : x ∈ (MvPolynomial.idealOfVars ℕ k).map π := by
      rw [map_mk_idealOfVars_eq_squareZeroVarMaxIdeal, ← hs]
      exact Ideal.subset_span hx
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨g, ?_, hg⟩
    have hcomap : g ∈ ((MvPolynomial.idealOfVars ℕ k).map π).comap π := by
      rw [Ideal.mem_comap, hg]
      exact hx'
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr (squareZeroVarIdeal_le_idealOfVars k)] at hcomap
    exact hcomap
  choose lift hlift_mem hlift_eq using hmem
  let V : Finset ℕ := s.attach.biUnion fun x ↦ (lift x.1 x.2).vars
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset V
  let ψ : MvPolynomial ℕ k →+* Ring.SquareZeroVarQuot k :=
    MvPolynomial.eval₂Hom (algebraMap k (Ring.SquareZeroVarQuot k))
      (Pi.single N (π (MvPolynomial.X N)))
  have hker : ∀ p ∈ Ring.squareZeroVarIdeal k, ψ p = 0 := by
    intro p hp
    rw [squareZeroVarIdeal_def] at hp
    refine Submodule.span_induction (fun _ hf ↦ ?_) (map_zero ψ)
      (fun _ _ _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
      (fun c _ _ hf ↦ by rw [smul_eq_mul, map_mul, hf, mul_zero]) hp
    obtain ⟨i, rfl⟩ := hf
    rw [map_pow, MvPolynomial.eval₂Hom_X']
    by_cases hiN : i = N
    · subst hiN
      rw [Pi.single_eq_same, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    · simp [Pi.single_eq_of_ne hiN]
  let ρ : Ring.SquareZeroVarQuot k →+* Ring.SquareZeroVarQuot k :=
    Ideal.Quotient.lift (Ring.squareZeroVarIdeal k) ψ hker
  have hle : Ring.squareZeroVarMaxIdeal k ≤ RingHom.ker ρ := by
    rw [← hs, Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hlift_eq x hx]
    change ψ (lift x hx) = 0
    have hg0 : MvPolynomial.constantCoeff (lift x hx) = 0 := by
      rw [← RingHom.mem_ker, MvPolynomial.ker_constantCoeff]
      exact hlift_mem x hx
    have hgN : N ∉ (lift x hx).vars := fun hmemN ↦
      hN (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hmemN⟩)
    rw [MvPolynomial.as_sum (lift x hx), map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.mp hm (by simpa [MvPolynomial.constantCoeff_eq] using hg0)
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hjN : j ≠ N := fun hjeq ↦
      hgN (hjeq ▸ (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    rw [Finset.prod_eq_zero hj]
    · simp
    · rw [Pi.single_eq_of_ne hjN, zero_pow (Finsupp.mem_support_iff.mp hj)]
  have hXN_mem : π (MvPolynomial.X N) ∈ Ring.squareZeroVarMaxIdeal k :=
    Ideal.subset_span ⟨N, rfl⟩
  have hXN_zero : π (MvPolynomial.X N) = 0 := by
    have h : ρ (π (MvPolynomial.X N)) = 0 := RingHom.mem_ker.mp (hle hXN_mem)
    rwa [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X', Pi.single_eq_same] at h
  have hXN_ideal : (MvPolynomial.X N : MvPolynomial ℕ k) ∈ Ring.squareZeroVarIdeal k :=
    Ideal.Quotient.eq_zero_iff_mem.mp hXN_zero
  rw [mem_squareZeroVarIdeal_iff] at hXN_ideal
  have hsupp : Finsupp.single N 1 ∈ (MvPolynomial.X N : MvPolynomial ℕ k).support := by
    rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
      ite_eq_left rfl]
    exact one_ne_zero
  obtain ⟨i, hi⟩ := hXN_ideal (Finsupp.single N 1) hsupp
  rw [Finsupp.single_apply] at hi
  split_ifs at hi <;> omega

/-- Over any field $k$, the quotient ring `Ring.SquareZeroVarQuot k` is not Noetherian. -/
theorem not_isNoetherianRing_squareZeroVarQuot (k : Type*) [Field k] :
    ¬ IsNoetherianRing (Ring.SquareZeroVarQuot k) := fun h ↦
  not_fg_squareZeroVarMaxIdeal k
    ((isNoetherianRing_iff_ideal_fg _).mp h (Ring.squareZeroVarMaxIdeal k))

/-- Over any field $k$, every element of `Ring.squareZeroVarMaxIdeal k` belongs to
`Ring.zeroDivisors (Ring.SquareZeroVarQuot k)`. -/
theorem coe_squareZeroVarMaxIdeal_subset_zeroDivisors (k : Type*) [Field k] :
    (Ring.squareZeroVarMaxIdeal k : Set (Ring.SquareZeroVarQuot k)) ⊆
      Ring.zeroDivisors (Ring.SquareZeroVarQuot k) := by
  have hnil : Ring.squareZeroVarMaxIdeal k ≤ nilradical (Ring.SquareZeroVarQuot k) := by
    rw [squareZeroVarMaxIdeal_def, Ideal.span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, mem_nilradical]
    refine ⟨2, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  exact Set.Subset.trans hnil (Ring.nilradical_subset_zeroDivisors (Ring.SquareZeroVarQuot k))

/-- Over any field $k$, the annihilator of `Ring.squareZeroVarMaxIdeal k` in
`Ring.SquareZeroVarQuot k` is the zero ideal, even though `Ring.squareZeroVarMaxIdeal k` is
contained in `Ring.zeroDivisors (Ring.SquareZeroVarQuot k)`. -/
theorem annihilator_squareZeroVarMaxIdeal_eq_bot (k : Type*) [Field k] :
    Module.annihilator (Ring.SquareZeroVarQuot k) (Ring.squareZeroVarMaxIdeal k) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun r hr ↦ ?_
  by_contra hr0
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hp : p ∉ Ring.squareZeroVarIdeal k := fun hmem ↦
    hr0 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  rw [mem_squareZeroVarIdeal_iff] at hp
  push Not at hp
  obtain ⟨m, hm, hlt⟩ := hp
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset m.support
  have hmN : m N = 0 := Finsupp.notMem_support_iff.mp hN
  have hmul0 : Ideal.Quotient.mk (Ring.squareZeroVarIdeal k) (p * MvPolynomial.X N) = 0 := by
    rw [map_mul, ← smul_eq_mul]
    exact congrArg Subtype.val (Module.mem_annihilator.mp hr
      ⟨Ideal.Quotient.mk (Ring.squareZeroVarIdeal k) (MvPolynomial.X N),
        Ideal.subset_span ⟨N, rfl⟩⟩)
  have hpX : p * MvPolynomial.X N ∈ Ring.squareZeroVarIdeal k :=
    Ideal.Quotient.eq_zero_iff_mem.mp hmul0
  rw [mem_squareZeroVarIdeal_iff] at hpX
  have hsupp : m + Finsupp.single N 1 ∈ (p * MvPolynomial.X N).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
    exact MvPolynomial.mem_support_iff.mp hm
  obtain ⟨i, hi⟩ := hpX (m + Finsupp.single N 1) hsupp
  rw [Finsupp.add_apply, Finsupp.single_apply] at hi
  by_cases hiN : N = i
  · subst hiN
    rw [hmN, ite_eq_left rfl] at hi
    omega
  · rw [ite_eq_right hiN, add_zero] at hi
    exact absurd hi (not_le_of_gt (hlt i))

/-- Over any field $k$, the colon ideal $(0 :_R I)$ of `Ring.squareZeroVarMaxIdeal k` in
`Ring.SquareZeroVarQuot k` is $\bot$. -/
theorem bot_colon_squareZeroVarMaxIdeal_eq_bot (k : Type*) [Field k] :
    (⊥ : Ideal (Ring.SquareZeroVarQuot k)).colon
      (Ring.squareZeroVarMaxIdeal k : Set (Ring.SquareZeroVarQuot k)) = ⊥ := by
  rw [Submodule.bot_colon]
  exact annihilator_squareZeroVarMaxIdeal_eq_bot k

end SquareZeroVarQuot

/-! ### 4. Zero Divisors and Nilradical of $k[x, y] / (x^2, x y)$ -/

section DualXYQuot

/-- Over a field $k$, the ideal $(X_0^2, X_0 X_1)$ in `MvPolynomial (Fin 2) k`. -/
@[expose] noncomputable def dualXYIdeal (k : Type*) [Field k] :
    Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Definitional unfolding of `Ring.dualXYIdeal`. -/
theorem dualXYIdeal_def (k : Type*) [Field k] :
    Ring.dualXYIdeal k =
      Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} :=
  rfl

/-- The quotient ring $R = k[x, y] / (x^2, x y)$ over a field $k$. -/
abbrev DualXYQuot (k : Type*) [Field k] :=
  MvPolynomial (Fin 2) k ⧸ Ring.dualXYIdeal k

/-- The residue class $\bar{x}$ of $X_0$ in `Ring.DualXYQuot k`. -/
@[expose] noncomputable def dualXYX (k : Type*) [Field k] : Ring.DualXYQuot k :=
  Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.X 0)

/-- Definitional unfolding of `Ring.dualXYX`. -/
theorem dualXYX_def (k : Type*) [Field k] :
    Ring.dualXYX k = Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.X 0) :=
  rfl

/-- The residue class $\bar{y}$ of $X_1$ in `Ring.DualXYQuot k`. -/
@[expose] noncomputable def dualXYY (k : Type*) [Field k] : Ring.DualXYQuot k :=
  Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.X 1)

/-- Definitional unfolding of `Ring.dualXYY`. -/
theorem dualXYY_def (k : Type*) [Field k] :
    Ring.dualXYY k = Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.X 1) :=
  rfl

/-- Over any field $k$, `Ring.DualXYQuot k` is a Noetherian ring. -/
theorem isNoetherianRing_dualXYQuot (k : Type*) [Field k] :
    IsNoetherianRing (Ring.DualXYQuot k) := by
  have : IsNoetherianRing k :=
    (isNoetherianRing_iff_ideal_fg k).mpr fun I ↦
      I.eq_bot_or_top.elim (fun h ↦ h ▸ Submodule.fg_bot) (fun h ↦ h ▸ Ideal.fg_top k)
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin 2) k) (Ring.DualXYQuot k)
    (Ideal.Quotient.mk (Ring.dualXYIdeal k)) Ideal.Quotient.mk_surjective

/-- Instance witnessing that `Ring.DualXYQuot k` is Noetherian over any field $k$. -/
instance instIsNoetherianRingDualXYQuot (k : Type*) [Field k] :
    IsNoetherianRing (Ring.DualXYQuot k) :=
  isNoetherianRing_dualXYQuot k

/-- Over any field $k$, `Ring.DualXYQuot k` is a $Z$-Noetherian ring. -/
theorem isZNoetherian_dualXYQuot (k : Type*) [Field k] :
    Ring.IsZNoetherian (Ring.DualXYQuot k) :=
  Ring.IsZNoetherian.of_isNoetherianRing

/-- In `Ring.DualXYQuot k`, the generator $\bar{x}$ satisfies $\bar{x}^2 = 0$. -/
@[simp, grind =]
theorem dualXYX_sq (k : Type*) [Field k] : (Ring.dualXYX k) ^ 2 = 0 := by
  rw [dualXYX_def, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- In `Ring.DualXYQuot k`, the generators $\bar{x}$ and $\bar{y}$ satisfy $\bar{x} \bar{y} = 0$. -/
@[simp, grind =]
theorem dualXYX_mul_dualXYY (k : Type*) [Field k] :
    Ring.dualXYX k * Ring.dualXYY k = 0 := by
  rw [dualXYX_def, dualXYY_def, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- Over any field $k$, the residue class $\bar{x}$ in `Ring.DualXYQuot k` is nonzero. -/
theorem dualXYX_ne_zero (k : Type*) [Field k] : Ring.dualXYX k ≠ 0 := by
  rw [dualXYX_def, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro hmem
  have hset : ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) k)) =
      (fun s : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial s (1 : k)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1} := by
    ext f
    rw [MvPolynomial.X_pow_eq_monomial]
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [dualXYIdeal_def, hset, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  have hsupp : Finsupp.single (0 : Fin 2) 1 ∈
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k).support := by
    rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
      ite_eq_left rfl]
    exact one_ne_zero
  obtain ⟨s, hs, hle⟩ := hmem (Finsupp.single 0 1) hsupp
  rcases hs with rfl | rfl
  · have h0 := hle 0
    simp at h0
  · have h1 := hle 1
    simp at h1

/-- Over any field $k$, `Ring.DualXYQuot k` is nontrivial. -/
instance instNontrivialDualXYQuot (k : Type*) [Field k] : Nontrivial (Ring.DualXYQuot k) :=
  ⟨⟨Ring.dualXYX k, 0, dualXYX_ne_zero k⟩⟩

/-- In `Ring.DualXYQuot k`, the generator $\bar{x}$ is nilpotent. -/
theorem isNilpotent_dualXYX (k : Type*) [Field k] : IsNilpotent (Ring.dualXYX k) :=
  ⟨2, dualXYX_sq k⟩

private noncomputable def dualXYEvalYHom (k : Type*) [Field k] :
    Ring.DualXYQuot k →+* Polynomial k :=
  Ideal.Quotient.lift (Ring.dualXYIdeal k)
    (MvPolynomial.aeval
      (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X)).toRingHom
    (by
      intro p hp
      rw [dualXYIdeal_def] at hp
      refine Submodule.span_induction (fun _ hf ↦ ?_) (map_zero _)
        (fun _ _ _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
        (fun c _ _ hf ↦ by rw [smul_eq_mul, map_mul, hf, mul_zero]) hp
      rcases hf with rfl | rfl <;> simp)

private lemma dualXYEvalYHom_mk (k : Type*) [Field k] (p : MvPolynomial (Fin 2) k) :
    dualXYEvalYHom k (Ideal.Quotient.mk (Ring.dualXYIdeal k) p) =
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X) p :=
  rfl

private lemma dualXYEvalYHom_dualXYX (k : Type*) [Field k] :
    dualXYEvalYHom k (Ring.dualXYX k) = 0 := by
  simp [dualXYX_def, dualXYEvalYHom_mk]

private lemma dualXYEvalYHom_dualXYY (k : Type*) [Field k] :
    dualXYEvalYHom k (Ring.dualXYY k) = Polynomial.X := by
  simp [dualXYY_def, dualXYEvalYHom_mk]

private lemma dualXYEvalYHom_algebraMap (k : Type*) [Field k] (c : k) :
    dualXYEvalYHom k (algebraMap k (Ring.DualXYQuot k) c) = Polynomial.C c := by
  change dualXYEvalYHom k (Ideal.Quotient.mk (Ring.dualXYIdeal k) (MvPolynomial.C c)) =
    Polynomial.C c
  rw [dualXYEvalYHom_mk, MvPolynomial.aeval_C]
  rfl

private lemma dualXYEvalYHom_aeval_dualXYY (k : Type*) [Field k] (f : Polynomial k) :
    dualXYEvalYHom k (Polynomial.aeval (Ring.dualXYY k) f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, dualXYEvalYHom_algebraMap,
      dualXYEvalYHom_dualXYY, Polynomial.C_mul_X_pow_eq_monomial]

private lemma ker_dualXYEvalYHom (k : Type*) [Field k] :
    RingHom.ker (dualXYEvalYHom k) = Ideal.span {Ring.dualXYX k} := by
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, dualXYEvalYHom_mk] at hz
    let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial k) else Polynomial.X)
    have hφp : φ p = 0 := hz
    let α : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i ∈ ({0} : Set (Fin 2))ᶜ then MvPolynomial.X i else 0)
    have hα_eq : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k)).comp φ =
        α := by
      ext i
      fin_cases i <;> simp [φ, α]
    have hαp : α p = 0 := by
      rw [← hα_eq, AlgHom.comp_apply, hφp, map_zero]
    have hp_mem : p ∈ Ideal.span (MvPolynomial.X '' ({0} : Set (Fin 2))) := by
      rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
      exact hαp
    rw [Set.image_singleton] at hp_mem
    rw [Ideal.mem_span_singleton] at hp_mem ⊢
    obtain ⟨q, rfl⟩ := hp_mem
    exact ⟨Ideal.Quotient.mk (Ring.dualXYIdeal k) q, by rw [map_mul, ← dualXYX_def]⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact dualXYEvalYHom_dualXYX k

private lemma sub_aeval_dualXYEvalYHom_mem_span_dualXYX (k : Type*) [Field k]
    (z : Ring.DualXYQuot k) :
    z - Polynomial.aeval (Ring.dualXYY k) (dualXYEvalYHom k z) ∈
      Ideal.span {Ring.dualXYX k} := by
  rw [← ker_dualXYEvalYHom, RingHom.mem_ker, map_sub, dualXYEvalYHom_aeval_dualXYY, sub_self]

/-- In $R = k[x, y] / (x^2, x y)$ over a field $k$, the nilradical equals $(\bar{x})$. -/
theorem nilradical_dualXYQuot (k : Type*) [Field k] :
    nilradical (Ring.DualXYQuot k) = Ideal.span {Ring.dualXYX k} := by
  refine le_antisymm ?_ ?_
  · intro z hz
    have hnil : IsNilpotent (dualXYEvalYHom k z) := (mem_nilradical.mp hz).map (dualXYEvalYHom k)
    rw [← ker_dualXYEvalYHom, RingHom.mem_ker]
    exact hnil.eq_zero
  · rw [Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact isNilpotent_dualXYX k

private noncomputable def dualXYEvalZeroHom (k : Type*) [Field k] : Ring.DualXYQuot k →+* k :=
  Polynomial.constantCoeff.comp (dualXYEvalYHom k)

private lemma dualXYEvalZeroHom_algebraMap (k : Type*) [Field k] (c : k) :
    dualXYEvalZeroHom k (algebraMap k (Ring.DualXYQuot k) c) = c := by
  simp [dualXYEvalZeroHom, dualXYEvalYHom_algebraMap]

private lemma ker_dualXYEvalZeroHom (k : Type*) [Field k] :
    RingHom.ker (dualXYEvalZeroHom k) = Ideal.span {Ring.dualXYX k, Ring.dualXYY k} := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [RingHom.mem_ker, dualXYEvalZeroHom, RingHom.comp_apply,
      Polynomial.constantCoeff_apply] at hz
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hz
    have hsub := sub_aeval_dualXYEvalYHom_mem_span_dualXYX k z
    have haeval : Polynomial.aeval (Ring.dualXYY k) (dualXYEvalYHom k z) ∈
        Ideal.span {Ring.dualXYX k, Ring.dualXYY k} := by
      rw [hg, map_mul, Polynomial.aeval_X]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hspan_le : Ideal.span {Ring.dualXYX k} ≤ Ideal.span {Ring.dualXYX k, Ring.dualXYY k} :=
      Ideal.span_mono (by simp)
    simpa using add_mem (hspan_le hsub) haeval
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · simp [RingHom.mem_ker, dualXYEvalZeroHom, dualXYEvalYHom_dualXYX]
    · simp [RingHom.mem_ker, dualXYEvalZeroHom, dualXYEvalYHom_dualXYY]

private lemma mul_dualXYX_eq_zero_of_mem_span {k : Type*} [Field k] {m : Ring.DualXYQuot k}
    (hm : m ∈ Ideal.span {Ring.dualXYX k, Ring.dualXYY k}) : m * Ring.dualXYX k = 0 := by
  have hle : Ideal.span {Ring.dualXYX k, Ring.dualXYY k} ≤
      (⊥ : Ideal (Ring.DualXYQuot k)).colon {Ring.dualXYX k} := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, ← sq]
      exact dualXYX_sq k
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_comm]
      exact dualXYX_mul_dualXYY k
  have h := hle hm
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at h
  exact h

/-- In $R = k[x, y] / (x^2, x y)$ over a field $k$, the set of zero divisors $Z(R)$ equals the
maximal ideal $(\bar{x}, \bar{y})$. -/
theorem zeroDivisors_dualXYQuot (k : Type*) [Field k] :
    Ring.zeroDivisors (Ring.DualXYQuot k) =
      (Ideal.span {Ring.dualXYX k, Ring.dualXYY k} : Set (Ring.DualXYQuot k)) := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · by_contra hz_not
    have hc0 : dualXYEvalZeroHom k z ≠ 0 := by
      intro h0
      exact hz_not (SetLike.mem_coe.mpr (by rwa [← ker_dualXYEvalZeroHom, RingHom.mem_ker]))
    have hfz0 : dualXYEvalYHom k z ≠ 0 := fun h0 ↦
      hc0 (by simp [dualXYEvalZeroHom, h0])
    obtain ⟨w, hw0, hzw⟩ := Ring.mem_zeroDivisors_iff.mp hz
    have hfw0 : dualXYEvalYHom k w = 0 := by
      have hprod : dualXYEvalYHom k z * dualXYEvalYHom k w = 0 := by
        rw [← map_mul, hzw, map_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hfz0
    have hw_span : w ∈ Ideal.span {Ring.dualXYX k} := by
      rwa [← ker_dualXYEvalYHom, RingHom.mem_ker]
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hw_span
    let c : k := dualXYEvalZeroHom k z
    have hsub_mem : z - algebraMap k (Ring.DualXYQuot k) c ∈
        Ideal.span {Ring.dualXYX k, Ring.dualXYY k} := by
      rw [← ker_dualXYEvalZeroHom, RingHom.mem_ker, map_sub, dualXYEvalZeroHom_algebraMap, sub_self]
    have hsub_mul : (z - algebraMap k (Ring.DualXYQuot k) c) * (Ring.dualXYX k * r) = 0 := by
      rw [← mul_assoc, mul_dualXYX_eq_zero_of_mem_span hsub_mem, zero_mul]
    have hcw : algebraMap k (Ring.DualXYQuot k) c * (Ring.dualXYX k * r) = 0 := by
      rw [sub_mul, sub_eq_zero, hzw] at hsub_mul
      exact hsub_mul.symm
    have hw_eq : Ring.dualXYX k * r = 0 := by
      calc Ring.dualXYX k * r
          = algebraMap k (Ring.DualXYQuot k) (c⁻¹ * c) * (Ring.dualXYX k * r) := by
              rw [inv_mul_cancel₀ hc0, map_one, one_mul]
        _ = algebraMap k (Ring.DualXYQuot k) c⁻¹ *
              (algebraMap k (Ring.DualXYQuot k) c * (Ring.dualXYX k * r)) := by
              rw [map_mul, mul_assoc]
        _ = 0 := by rw [hcw, mul_zero]
    exact hw0 hw_eq
  · exact Ring.mem_zeroDivisors_iff.mpr
      ⟨Ring.dualXYX k, dualXYX_ne_zero k, mul_dualXYX_eq_zero_of_mem_span hz⟩

/-- Explicit polynomial parametrization of the zero divisors of $R = k[x, y] / (x^2, x y)$:
$Z(R) = \{f(\bar{y}) + a \bar{x} \mid f \in k[Y],\; f(0) = 0,\; a \in k\}$. -/
theorem zeroDivisors_dualXYQuot_eq_poly (k : Type*) [Field k] :
    Ring.zeroDivisors (Ring.DualXYQuot k) =
      {z | ∃ (f : Polynomial k) (a : k),
        f.coeff 0 = 0 ∧
          Polynomial.aeval (Ring.dualXYY k) f +
            algebraMap k (Ring.DualXYQuot k) a * Ring.dualXYX k = z} := by
  rw [zeroDivisors_dualXYQuot]
  ext z
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, fun ⟨f, a, hf0, heq⟩ ↦ ?_⟩
  · let f : Polynomial k := dualXYEvalYHom k z
    have hf0 : f.coeff 0 = 0 := by
      rw [← ker_dualXYEvalZeroHom, RingHom.mem_ker] at hz
      exact hz
    have hsub := sub_aeval_dualXYEvalYHom_mem_span_dualXYX k z
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub
    let a : k := dualXYEvalZeroHom k r
    have hr_sub : r - algebraMap k (Ring.DualXYQuot k) a ∈
        Ideal.span {Ring.dualXYX k, Ring.dualXYY k} := by
      rw [← ker_dualXYEvalZeroHom, RingHom.mem_ker, map_sub, dualXYEvalZeroHom_algebraMap, sub_self]
    have hrx : Ring.dualXYX k * r = algebraMap k (Ring.DualXYQuot k) a * Ring.dualXYX k := by
      have h0 := mul_dualXYX_eq_zero_of_mem_span hr_sub
      rw [sub_mul, sub_eq_zero] at h0
      rw [mul_comm, h0]
    refine ⟨f, a, hf0, ?_⟩
    rw [← hrx, ← hr, add_sub_cancel]
  · rw [← heq, ← ker_dualXYEvalZeroHom, RingHom.mem_ker]
    simp [dualXYEvalZeroHom, dualXYEvalYHom_aeval_dualXYY, dualXYEvalYHom_dualXYX, hf0]

/-- Over any field $k$, the set of zero divisors of `Ring.DualXYQuot k` is the underlying carrier of
an ideal of `Ring.DualXYQuot k`. -/
theorem exists_ideal_coe_eq_zeroDivisors_dualXYQuot (k : Type*) [Field k] :
    ∃ Z : Ideal (Ring.DualXYQuot k),
      (Z : Set (Ring.DualXYQuot k)) = Ring.zeroDivisors (Ring.DualXYQuot k) :=
  ⟨Ideal.span {Ring.dualXYX k, Ring.dualXYY k}, (zeroDivisors_dualXYQuot k).symm⟩

/-- Over any field $k$, the set of zero divisors of `Ring.DualXYQuot k` is strictly larger than its
nilradical: $Z(R) \neq \mathrm{Nil}(R)$. -/
theorem zeroDivisors_dualXYQuot_ne_nilradical (k : Type*) [Field k] :
    Ring.zeroDivisors (Ring.DualXYQuot k) ≠
      (nilradical (Ring.DualXYQuot k) : Set (Ring.DualXYQuot k)) := by
  intro hEq
  have hy_mem : Ring.dualXYY k ∈ Ring.zeroDivisors (Ring.DualXYQuot k) := by
    rw [zeroDivisors_dualXYQuot]
    exact Ideal.subset_span (by simp)
  rw [hEq, nilradical_dualXYQuot, SetLike.mem_coe, ← ker_dualXYEvalYHom, RingHom.mem_ker,
    dualXYEvalYHom_dualXYY] at hy_mem
  exact Polynomial.X_ne_zero hy_mem

end DualXYQuot

/-! ### 5. Proof-Step Counterexample Witnesses -/

section ProofStepCounterexamples

/-- In the $Z$-Noetherian polynomial ring $R = (\mathbb{Z}/4\mathbb{Z})[X]$, the principal ideal
$I = (2 X)$ is a nil ideal, the element $b = 2$ satisfies $b \notin I$ and $b^2 = 0$, and the
quotient ideal $J = (\bar{X}) \subseteq R / I$ satisfies $J \subseteq Z(R / I)$ even though its
preimage $\varphi^{-1}(J) = (X)$ is not contained in $Z(R)$. -/
theorem quotient_nil_preimage_not_subset_zeroDivisors_witness :
    Ring.IsZNoetherian (Polynomial (ZMod 4)) ∧
      ∃ (I : Ideal (Polynomial (ZMod 4))) (J : Ideal (Polynomial (ZMod 4) ⧸ I)),
        (∀ p ∈ I, IsNilpotent p) ∧
          (∃ b : Polynomial (ZMod 4), b ∉ I ∧ b ^ 2 = 0) ∧
          (J : Set (Polynomial (ZMod 4) ⧸ I)) ⊆
            Ring.zeroDivisors (Polynomial (ZMod 4) ⧸ I) ∧
          ¬ (((J.comap (Ideal.Quotient.mk I)) : Set (Polynomial (ZMod 4))) ⊆
              Ring.zeroDivisors (Polynomial (ZMod 4))) := by
  have : IsNoetherianRing (ZMod 4) := isNoetherian_of_finite (ZMod 4) (ZMod 4)
  refine ⟨Ring.IsZNoetherian.of_isNoetherianRing, ?_⟩
  let g : Polynomial (ZMod 4) := Polynomial.C (2 : ZMod 4) * Polynomial.X
  let I : Ideal (Polynomial (ZMod 4)) := Ideal.span {g}
  let π := Ideal.Quotient.mk I
  let J : Ideal (Polynomial (ZMod 4) ⧸ I) := Ideal.span {π Polynomial.X}
  have h2_sq : (2 : ZMod 4) ^ 2 = 0 := by decide
  have h2_ne : (2 : ZMod 4) ≠ 0 := by decide
  have hb_sq : (Polynomial.C (2 : ZMod 4)) ^ 2 = 0 := by
    rw [← map_pow, h2_sq, map_zero]
  have hg_nil : IsNilpotent g := ⟨2, by rw [mul_pow, hb_sq, zero_mul]⟩
  have hI_coeff : ∀ p ∈ I, p.coeff 0 = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [g, mul_assoc]
  have hb_not_I : Polynomial.C (2 : ZMod 4) ∉ I := fun hmem ↦
    h2_ne (by simpa using hI_coeff _ hmem)
  refine ⟨I, J, ?_, ⟨Polynomial.C (2 : ZMod 4), hb_not_I, hb_sq⟩, ?_, ?_⟩
  · have hle : I ≤ nilradical (Polynomial (ZMod 4)) := by
      rwa [Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact fun p hp ↦ mem_nilradical.mp (hle hp)
  · intro z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hc_ne : π (Polynomial.C (2 : ZMod 4)) ≠ 0 := fun h0 ↦
      hb_not_I (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine Ring.mem_zeroDivisors_iff.mpr ⟨π (Polynomial.C (2 : ZMod 4)), hc_ne, ?_⟩
    have hXc : π Polynomial.X * π (Polynomial.C (2 : ZMod 4)) = 0 := by
      rw [← map_mul, mul_comm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g)
    rw [mul_right_comm, hXc, zero_mul]
  · intro hsub
    have hX_mem : (Polynomial.X : Polynomial (ZMod 4)) ∈ J.comap π :=
      Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self (π Polynomial.X))
    obtain ⟨q, hq0, hXq⟩ := Ring.mem_zeroDivisors_iff.mp (hsub hX_mem)
    exact hq0 ((Polynomial.monic_X (R := ZMod 4)).mul_right_eq_zero_iff.mp hXq)

private noncomputable def dualXYEvalPointHom (k : Type*) [Field k] (c : k) :
    Ring.DualXYQuot k →+* k :=
  Ideal.Quotient.lift (Ring.dualXYIdeal k) (MvPolynomial.eval ![0, c])
    (by
      intro p hp
      rw [dualXYIdeal_def] at hp
      refine Submodule.span_induction (fun _ hf ↦ ?_) (map_zero _)
        (fun _ _ _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
        (fun r _ _ hf ↦ by rw [smul_eq_mul, map_mul, hf, mul_zero]) hp
      rcases hf with rfl | rfl <;> simp)

/-- In the $Z$-Noetherian ring $R = \mathbb{Q}[x, y] / (x^2, x y)$, where $Z(R)$ equals the
ideal $Z = (\bar{x}, \bar{y})$, the ideals $K = (\bar{x}, \bar{y} - 1)$, $L = Z$, and
$I = K \sqcap Z$ satisfy $I \subseteq Z(R)$, $\neg I.\mathrm{IsPrimary}$, $K \neq \top$,
$L \neq \top$, $I = K \sqcap L$, $I < K$, and $I < L$, yet $K \sqcap Z = I$. -/
theorem primary_decomposition_inter_zeroDivisors_eq_self_witness :
    ∃ (I K L Z : Ideal (Ring.DualXYQuot ℚ)),
      (Z : Set (Ring.DualXYQuot ℚ)) = Ring.zeroDivisors (Ring.DualXYQuot ℚ) ∧
      (I : Set (Ring.DualXYQuot ℚ)) ⊆ Ring.zeroDivisors (Ring.DualXYQuot ℚ) ∧
      ¬ I.IsPrimary ∧ K ≠ ⊤ ∧ L ≠ ⊤ ∧ I = K ⊓ L ∧ I < K ∧ I < L ∧ K ⊓ Z = I := by
  let x := Ring.dualXYX ℚ
  let y := Ring.dualXYY ℚ
  let Z : Ideal (Ring.DualXYQuot ℚ) := Ideal.span {x, y}
  let K : Ideal (Ring.DualXYQuot ℚ) := Ideal.span {x, y - 1}
  let ev00 : Ring.DualXYQuot ℚ →+* ℚ := dualXYEvalPointHom ℚ 0
  let ev01 : Ring.DualXYQuot ℚ →+* ℚ := dualXYEvalPointHom ℚ 1
  have hZ_eq : (Z : Set (Ring.DualXYQuot ℚ)) = Ring.zeroDivisors (Ring.DualXYQuot ℚ) :=
    (Ring.zeroDivisors_dualXYQuot ℚ).symm
  have hZ_ker : Z ≤ RingHom.ker ev00 := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;>
      simp [RingHom.mem_ker, ev00, dualXYEvalPointHom, x, y, dualXYX_def, dualXYY_def]
  have hK_ker : K ≤ RingHom.ker ev01 := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;>
      simp [RingHom.mem_ker, ev01, dualXYEvalPointHom, x, y, dualXYX_def, dualXYY_def]
  have hyZ : y ∈ Z := Ideal.subset_span (by simp)
  have hy1K : y - 1 ∈ K := Ideal.subset_span (by simp)
  have hy_not_K : y ∉ K := fun hyK ↦ by
    have h0 : ev01 y = 0 := RingHom.mem_ker.mp (hK_ker hyK)
    simp [ev01, dualXYEvalPointHom, y, dualXYY_def] at h0
  have hy1_not_Z : y - 1 ∉ Z := fun hy1Z ↦ by
    have h0 : ev00 (y - 1) = 0 := RingHom.mem_ker.mp (hZ_ker hy1Z)
    simp [ev00, dualXYEvalPointHom, y, dualXYY_def] at h0
  refine ⟨K ⊓ Z, K, Z, Z, hZ_eq, hZ_eq ▸ SetLike.coe_mono inf_le_right, ?_,
    fun h ↦ hy_not_K (h ▸ Submodule.mem_top), fun h ↦ hy1_not_Z (h ▸ Submodule.mem_top),
    rfl, lt_of_le_not_ge inf_le_left fun hle ↦ hy1_not_Z (hle hy1K).2,
    lt_of_le_not_ge inf_le_right fun hle ↦ hy_not_K (hle hyZ).1, rfl⟩
  intro hprim
  have hmul : y * (y - 1) ∈ K ⊓ Z := ⟨K.mul_mem_left y hy1K, Z.mul_mem_right (y - 1) hyZ⟩
  rcases (Ideal.isPrimary_iff.mp hprim).2 hmul with hyI | hy1_rad
  · exact hy_not_K hyI.1
  · obtain ⟨n, hnI⟩ := Ideal.mem_radical_iff.mp hy1_rad
    have h0 : ev00 ((y - 1) ^ n) = 0 := RingHom.mem_ker.mp (hZ_ker hnI.2)
    simp [ev00, dualXYEvalPointHom, y, dualXYY_def] at h0

end ProofStepCounterexamples

end Ring

end Papers.«arxiv_2610_16178»
