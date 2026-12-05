module

/- Source paper attribution (adapted work):
   Adapted from: René Peschmann, "Exponent-one blockers and a Mordell-Weil construction of Euler
   bricks", arXiv:2605.00573 (v1), https://arxiv.org/abs/2605.00573.
   Copyright (c) 2026 René Peschmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.NumberTheory.EulerBrick.Basic
public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Setup, Master-Hits, Gaussian Blockers, and Canonical Expressions

Formalization of Section 2 of René Peschmann, *Exponent-one blockers and a
Mordell-Weil construction of Euler bricks* (`arXiv:2605.00573v1`,
`paper2.tex`, lines 257–415):

1. **Euclid pairs and Pythagorean parameters**: `EulerBrick.IsEuclidPair` for coprime pairs
   $(m, n)$ with $0 < n < m$ and $m - n$ odd, together with $U = m^2 - n^2$, $V = 2 m n$,
   $W = m^2 + n^2$, positivity, parity, lower bound $3 \le U$, and the connection to
   `PythagoreanTriple.IsPosPrimitive`.
2. **Master-Hits and cuboid edges**: `EulerBrick.masterEdgeX`, `EulerBrick.masterEdgeY`,
   `EulerBrick.masterEdgeZ`, the third-face-diagonal form `EulerBrick.masterCondM`, the
   space-diagonal norm `EulerBrick.spaceDiagNormF1`, and the Master-Hit predicate
   `EulerBrick.IsMasterHit`, together with bridges to `EulerBrick.IsEulerBrick`,
   `EulerBrick.IsPerfectCuboid`, and `EulerBrick.IsBodyCuboid`, the slot-swap involution $\sigma$,
   and the scope theorem `EulerBrick.not_exists_masterHit_halcke` showing Halcke's brick
   $\{44, 117, 240\}$ does not arise from any pair of Euclid parameters.
3. **Gaussian factorization and blockers**: `EulerBrick.masterZeta` in $\mathbb{Z}[i]$ with norm
   $f_1$, general split-prime factorization lemmas
   `GaussianInt.exists_split_prime_of_mod_four_eq_one` and
   `GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity`, inert-prime evenness
   `EulerBrick.even_padicValNat_spaceDiagNormF1_of_mod_four_eq_three`, and the blocker predicate
   and finset `EulerBrick.IsBlocker` and `EulerBrick.blockerSet`.
4. **Canonical expressions**: the 29-element ordered list `EulerBrick.canonicalList` and its
   deduplicated finset `EulerBrick.canonicalSet`, with positivity, cardinality bound $\le 23$, and
   explicit Master-Hit witnesses.

## Main declarations

- `EulerBrick.IsEuclidPair`, `EulerBrick.euclidU`, `EulerBrick.euclidV`, `EulerBrick.euclidW`,
  `EulerBrick.IsEuclidPair.isPosPrimitive`.
- `EulerBrick.masterEdgeX`, `EulerBrick.masterEdgeY`, `EulerBrick.masterEdgeZ`,
  `EulerBrick.masterCondM`, `EulerBrick.spaceDiagNormF1`, `EulerBrick.IsMasterHit`,
  `EulerBrick.IsMasterHit.isEulerBrick`, `EulerBrick.IsMasterHit.isPerfectCuboid_iff`,
  `EulerBrick.IsMasterHit.isBodyCuboid_iff`, `EulerBrick.IsMasterHit.swap`,
  `EulerBrick.not_exists_masterHit_halcke`.
- `GaussianInt.exists_split_prime_of_mod_four_eq_one`,
  `GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity`, `EulerBrick.masterZeta`,
  `EulerBrick.IsBlocker`, `EulerBrick.blockerSet`, `EulerBrick.IsBlocker.mod_four_eq_one`,
  `EulerBrick.isBlocker_iff_gaussian_asymmetric`,
  `EulerBrick.isSquare_spaceDiagNormF1_iff_blockerSet_empty`,
  `EulerBrick.isSquare_spaceDiagNormF1_iff_forall_not_isBlocker`, `EulerBrick.blockerSet_swap`.
- `EulerBrick.canonicalList`, `EulerBrick.canonicalSet`, `EulerBrick.canonicalList_length`,
  `EulerBrick.canonicalSet_pos`, `EulerBrick.canonicalSet_card_le`,
  `EulerBrick.exists_isMasterHit_canonicalSet_swap_ne`, `EulerBrick.canonicalSet_swap_subset`.

## Source correspondence

- `paper2.tex`:
  - Euclid pairs & parameters (lines 273–289): `EulerBrick.IsEuclidPair`, `EulerBrick.euclidU`,
    `EulerBrick.euclidV`, `EulerBrick.euclidW`, `EulerBrick.IsEuclidPair.isPosPrimitive`.
  - Edges `\eqref{eq:edges}`, Master condition `\eqref{eq:master}`,
    and `\eqref{eq:f1}` (lines 290–311): `EulerBrick.masterEdgeX`, `EulerBrick.masterEdgeY`,
    `EulerBrick.masterEdgeZ`, `EulerBrick.masterCondM`, `EulerBrick.spaceDiagNormF1`,
    `EulerBrick.IsMasterHit`, `EulerBrick.IsMasterHit.isEulerBrick`,
    `EulerBrick.IsMasterHit.isPerfectCuboid_iff`, `EulerBrick.IsMasterHit.isBodyCuboid_iff`.
  - Gaussian norm & split/inert primes (`\label{rem:gauss}`, lines 313–328):
    `EulerBrick.masterZeta`, `EulerBrick.masterZeta_norm`,
    `GaussianInt.exists_split_prime_of_mod_four_eq_one`,
    `GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity`,
    `EulerBrick.even_padicValNat_spaceDiagNormF1_of_mod_four_eq_three`.
  - Scope remark (`\label{rem:scope}`, lines 330–337): `EulerBrick.not_exists_masterHit_halcke`.
  - Blockers (`\label{def:blocker}`, lines 339–353): `EulerBrick.IsBlocker`,
    `EulerBrick.blockerSet`, `EulerBrick.IsBlocker.mod_four_eq_one`,
    `EulerBrick.isBlocker_iff_gaussian_asymmetric`,
    `EulerBrick.isSquare_spaceDiagNormF1_iff_blockerSet_empty`,
    `EulerBrick.isSquare_spaceDiagNormF1_iff_forall_not_isBlocker`.
  - Slot-swap involution $\sigma$ (Section 5.1, line 1189): `EulerBrick.IsMasterHit.swap`,
    `EulerBrick.masterCondM_swap`, `EulerBrick.spaceDiagNormF1_swap`,
    `EulerBrick.masterEdgeX_swap`, `EulerBrick.masterEdgeY_swap_eq_Z`,
    `EulerBrick.masterEdgeZ_swap_eq_Y`, `EulerBrick.blockerSet_swap`.
  - Canonical expressions `\eqref{eq:canonical-list}` (lines 378–415):
    `EulerBrick.canonicalList`, `EulerBrick.canonicalSet`, `EulerBrick.canonicalList_length`,
    `EulerBrick.canonicalSet_pos`, `EulerBrick.canonicalSet_card_le`.

## Formalization Notes

- Statement note (`paper2.tex`, `arXiv:2605.00573v1`, Section 2,
  line 408): the preprint writes $|\mathcal{P}(a,b,m,n)| = 23$ after removing the six
  $U_i, V_i, W_i$ duplicates, whereas the remaining $23$ algebraic expressions can still collide
  as integers (e.g., on the Master-Hit $(8, 3, 5, 2)$ one has $b = m - n = 3$ and
  $m = a - b = 5$, giving $|\mathcal{P}(8, 3, 5, 2)| = 21 < 23$). The sharp general statement is
  `EulerBrick.canonicalSet_card_le` ($|\mathcal{P}(a, b, m, n)| \le 23$), paired with the
  counterexample `EulerBrick.not_forall_canonicalSet_card_eq_23`.
-/

@[expose] public section

/-! ### General Gaussian Integer Split-Prime Lemmas -/

namespace GaussianInt

private lemma prime_star_of_prime {π : GaussianInt} (hπ : Prime π) : Prime (star π) := by
  refine ⟨fun h0 ↦ hπ.ne_zero ?_, fun hu ↦ hπ.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa using congrArg star h0
  · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr
      ⟨star w, by simpa [← star_mul] using congrArg star hw⟩
  · have hstar : π ∣ star a * star b := by
      rcases hab with ⟨c, hc⟩
      refine ⟨star c, ?_⟩
      simpa [star_mul, mul_comm] using congrArg star hc
    rcases hπ.dvd_or_dvd hstar with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩
    · exact Or.inr ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩

private lemma multiplicity_star_right (π z : GaussianInt) :
    multiplicity π (star z) = multiplicity (star π) z := by
  apply multiplicity_eq_of_emultiplicity_eq
  rw [emultiplicity_eq_emultiplicity_iff]
  intro n
  constructor <;> rintro ⟨c, hc⟩
  · refine ⟨star c, ?_⟩
    simpa [star_mul, star_pow, mul_comm] using congrArg star hc
  · refine ⟨star c, ?_⟩
    simpa [star_mul, star_pow, mul_comm] using congrArg star hc

private lemma not_prime_isSquare_nat {p a : ℕ} (hp : p.Prime) (h : a ^ 2 = p) : False := by
  have ha : a ∣ p := ⟨a, by linear_combination h.symm⟩
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
  · simp at h; exact hp.ne_one h.symm
  · nlinarith [hp.one_lt]

/-- Every rational prime $p \equiv 1 \pmod 4$ splits in $\mathbb{Z}[i]$ as $p = \pi \bar\pi$
with $\pi$ prime in $\mathbb{Z}[i]$ and $\pi$ not associated to its conjugate $\bar\pi$. -/
theorem exists_split_prime_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt,
      Prime π ∧ π * star π = (p : GaussianInt) ∧ ¬ Associated π (star π) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hnorm : π.norm = (p : ℤ) := by
    rw [Zsqrtd.norm_def]
    have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    linear_combination habZ
  have hmul : π * star π = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    norm_cast
  have hπ_irr : Irreducible π := by
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rw [← Zsqrtd.norm_eq_one_iff, hnorm, Int.natAbs_natCast]
      exact hp.ne_one
    · have hn := congrArg Zsqrtd.norm huv
      rw [hnorm, Zsqrtd.norm_mul] at hn
      have hnat : p = u.norm.natAbs * v.norm.natAbs := by
        have h1 : (p : ℤ) = ((u.norm.natAbs * v.norm.natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_mul, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm]
          exact hn
        exact Int.ofNat.inj h1
      rcases (Nat.dvd_prime hp).mp ⟨v.norm.natAbs, hnat⟩ with hu1 | hup
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hu1)
      · refine Or.inr (Zsqrtd.norm_eq_one_iff.mp ?_)
        rw [hup] at hnat
        exact mul_left_cancel₀ hp.ne_zero (by simpa using hnat.symm)
  have hπ_prime : Prime π := _root_.irreducible_iff_prime.mp hπ_irr
  refine ⟨π, hπ_prime, hmul, ?_⟩
  rintro ⟨u, hu⟩
  have hu_norm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr u.isUnit
  have hu_sq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    rw [Zsqrtd.norm_def] at hu_norm
    linear_combination hu_norm
  have hre : (a : ℤ) * (u : GaussianInt).re - (b : ℤ) * (u : GaussianInt).im = (a : ℤ) := by
    have := congrArg Zsqrtd.re hu
    simpa [π, Zsqrtd.re_mul, sub_eq_add_neg] using this
  have him : (a : ℤ) * (u : GaussianInt).im + (b : ℤ) * (u : GaussianInt).re = -(b : ℤ) := by
    have := congrArg Zsqrtd.im hu
    simpa [π, Zsqrtd.im_mul] using this
  have hcases :
      ((u : GaussianInt).re = 1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = -1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = 1) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = -1) := by
    have h1 : (u : GaussianInt).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : GaussianInt).im]
    have h2 : (u : GaussianInt).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : GaussianInt).re]
    have h3 : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
      constructor <;> nlinarith
    have h4 : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
      constructor <;> nlinarith
    have hre_c : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
        (u : GaussianInt).re = 1 := by omega
    have him_c : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
        (u : GaussianInt).im = 1 := by omega
    rcases hre_c with hr | hr | hr <;> rcases him_c with hi | hi | hi <;> simp_all
  rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
  · rw [hr, hi] at him
    have hb0 : b = 0 := by omega
    rw [hb0, zero_pow two_ne_zero, add_zero] at hab
    exact not_prime_isSquare_nat hp hab
  · rw [hr, hi] at hre
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow two_ne_zero, zero_add] at hab
    exact not_prime_isSquare_nat hp hab
  · rw [hr, hi] at hre
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    rw [ha0, hb0] at hab
    simp at hab
    exact hp.ne_zero hab.symm
  · rw [hr, hi] at hre
    have hab_eq : a = b := by omega
    rw [hab_eq] at hab
    have : p = 2 * b ^ 2 := by linarith
    omega

/-- For any natural number $p$ splitting as $p = \pi \bar\pi$ into non-associated Gaussian primes
$\pi, \bar\pi \in \mathbb{Z}[i]$ and any nonzero $z \in \mathbb{Z}[i]$, the $p$-adic valuation
of $|N(z)|$ equals $v_\pi(z) + v_{\bar\pi}(z)$. -/
theorem padicValNat_norm_natAbs_eq_add_multiplicity {p : ℕ} {π : GaussianInt}
    (hπ : Prime π) (hmul : π * star π = (p : GaussianInt)) (hassoc : ¬ Associated π (star π))
    {z : GaussianInt} (hz : z ≠ 0) :
    padicValNat p z.norm.natAbs = multiplicity π z + multiplicity (star π) z := by
  have hstar_prime : Prime (star π) := prime_star_of_prime hπ
  let w : GaussianInt := (z.norm : GaussianInt)
  have hw_eq : w = z * star z := Zsqrtd.norm_eq_mul_conj z
  have hzn_ne : z.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp hz
  have hw_ne : w ≠ 0 := Int.cast_ne_zero.mpr hzn_ne
  have hfin_w : FiniteMultiplicity π w := FiniteMultiplicity.of_prime_left hπ hw_ne
  have hfin_sw : FiniteMultiplicity (star π) w := FiniteMultiplicity.of_prime_left hstar_prime hw_ne
  set k : ℕ := multiplicity π z + multiplicity (star π) z
  have hmult_w : multiplicity π w = k := by
    rw [hw_eq, multiplicity_mul hπ (hw_eq ▸ hfin_w), multiplicity_star_right]
  have hmult_sw : multiplicity (star π) w = k := by
    rw [hw_eq, multiplicity_mul hstar_prime (hw_eq ▸ hfin_sw), multiplicity_star_right,
      star_star, add_comm]
  have hdiv1 : π ^ k ∣ w := hmult_w ▸ pow_multiplicity_dvd π w
  have hdiv2 : (star π) ^ k ∣ w := hmult_sw ▸ pow_multiplicity_dvd (star π) w
  have hnot1 : ¬ π ^ (k + 1) ∣ w := by
    rw [← hmult_w]
    exact hfin_w.not_pow_dvd_of_multiplicity_lt (lt_add_one _)
  have hrel : IsRelPrime π (star π) := by
    intro d hd1 hd2
    rcases hd1 with ⟨c, hc⟩
    rcases hπ.irreducible.isUnit_or_isUnit hc with hu | hc_unit
    · exact hu
    · have hπd : π ∣ d := ⟨(hc_unit.unit⁻¹ : GaussianIntˣ), by
        rw [hc, mul_assoc, hc_unit.mul_val_inv, mul_one]⟩
      have hπs : π ∣ star π := hπd.trans hd2
      rcases hπs with ⟨e, he⟩
      rcases hstar_prime.irreducible.isUnit_or_isUnit he with hπu | he_unit
      · exact False.elim (hπ.not_isUnit hπu)
      · exact False.elim (hassoc ⟨he_unit.unit, he.symm⟩)
  have hpow_dvd : (π * star π) ^ k ∣ w := by
    rw [mul_pow]
    exact (IsRelPrime.pow (m := k) (n := k) hrel).mul_dvd hdiv1 hdiv2
  have hpow_not_dvd : ¬ (π * star π) ^ (k + 1) ∣ w := by
    intro h
    apply hnot1
    exact (pow_dvd_pow_of_dvd (dvd_mul_right π (star π)) (k + 1)).trans h
  have hmult_prod : multiplicity (π * star π) w = k :=
    multiplicity_eq_of_dvd_of_not_dvd hpow_dvd hpow_not_dvd
  have hpadic_eq : padicValNat p z.norm.natAbs = multiplicity (p : GaussianInt) w := by
    rw [Nat.padicValNat_def, Int.multiplicity_natAbs]
    apply multiplicity_eq_of_emultiplicity_eq
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    have hcast : ((p : GaussianInt) ^ n : GaussianInt) = (((p : ℤ) ^ n : ℤ) : GaussianInt) := by
      push_cast; rfl
    rw [hcast]
    exact (Zsqrtd.intCast_dvd_intCast ((p : ℤ) ^ n) z.norm).symm
  rw [hpadic_eq, ← hmul, hmult_prod]

end GaussianInt

namespace EulerBrick

/-! ### 1. Euclid Pairs and Pythagorean Parameters -/

/-- A pair $(m, n) \in \mathbb{N}^2$ is a **Euclid pair** if $0 < n < m$, $\gcd(m, n) = 1$,
and $m - n$ is odd. -/
def IsEuclidPair (m n : ℕ) : Prop :=
  0 < n ∧ n < m ∧ m.Coprime n ∧ (m - n) % 2 = 1

theorem isEuclidPair_def (m n : ℕ) :
    IsEuclidPair m n = (0 < n ∧ n < m ∧ m.Coprime n ∧ (m - n) % 2 = 1) :=
  rfl

@[simp, grind =]
theorem isEuclidPair_iff {m n : ℕ} :
    IsEuclidPair m n ↔ 0 < n ∧ n < m ∧ m.Coprime n ∧ (m - n) % 2 = 1 :=
  Iff.rfl

section EuclidPairs

variable {m n a b : ℕ}

theorem IsEuclidPair.pos_right (h : IsEuclidPair m n) : 0 < n := h.1
theorem IsEuclidPair.lt (h : IsEuclidPair m n) : n < m := h.2.1
theorem IsEuclidPair.pos_left (h : IsEuclidPair m n) : 0 < m := h.1.trans h.2.1
theorem IsEuclidPair.coprime (h : IsEuclidPair m n) : m.Coprime n := h.2.2.1
theorem IsEuclidPair.sub_mod_two (h : IsEuclidPair m n) : (m - n) % 2 = 1 := h.2.2.2

/-- In any Euclid pair $(m, n)$, the sum $m + n$ is odd. -/
theorem IsEuclidPair.odd_add (h : IsEuclidPair m n) : Odd (m + n) := by
  have hle : n ≤ m := h.lt.le
  have hsub := h.sub_mod_two
  rw [Nat.odd_iff]
  omega

/-- In any Euclid pair $(m, n)$, $m$ and $n$ have opposite parities. -/
theorem IsEuclidPair.parity_ne (h : IsEuclidPair m n) : m % 2 ≠ n % 2 := by
  have hle : n ≤ m := h.lt.le
  have hsub := h.sub_mod_two
  omega

end EuclidPairs

/-- Positive witness for `EulerBrick.IsEuclidPair`: $(2, 1)$. -/
theorem isEuclidPair_two_one : IsEuclidPair 2 1 := by
  simp [isEuclidPair_iff]

/-- Negative witness for `EulerBrick.IsEuclidPair`: $(3, 1)$ fails the opposite-parity condition. -/
theorem not_isEuclidPair_three_one : ¬ IsEuclidPair 3 1 := by
  simp [isEuclidPair_iff]

/-- First Euclid leg parameter $U(a, b) = a^2 - b^2$ on $\mathbb{N}$. -/
def euclidU (a b : ℕ) : ℕ := a ^ 2 - b ^ 2

/-- Second Euclid leg parameter $V(a, b) = 2 a b$ on $\mathbb{N}$. -/
def euclidV (a b : ℕ) : ℕ := 2 * a * b

/-- Euclid hypotenuse parameter $W(a, b) = a^2 + b^2$ on $\mathbb{N}$. -/
def euclidW (a b : ℕ) : ℕ := a ^ 2 + b ^ 2

theorem euclidU_def (a b : ℕ) : euclidU a b = a ^ 2 - b ^ 2 := rfl
theorem euclidV_def (a b : ℕ) : euclidV a b = 2 * a * b := rfl
theorem euclidW_def (a b : ℕ) : euclidW a b = a ^ 2 + b ^ 2 := rfl

/-- Integer coercion of `euclidU a b` when $b < a$. -/
theorem euclidU_coe {a b : ℕ} (h : b < a) : (euclidU a b : ℤ) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
  rw [euclidU_def, Int.ofNat_sub (Nat.pow_le_pow_left h.le 2)]
  push_cast
  rfl

/-- Integer coercion of `euclidU a b` when $b \le a$. -/
theorem euclidU_coe_of_le {a b : ℕ} (h : b ≤ a) :
    (euclidU a b : ℤ) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
  rw [euclidU_def, Int.ofNat_sub (Nat.pow_le_pow_left h 2)]
  push_cast
  rfl

/-- Integer coercion of `euclidV a b`. -/
theorem euclidV_coe (a b : ℕ) : (euclidV a b : ℤ) = 2 * (a : ℤ) * (b : ℤ) := by
  rw [euclidV_def]
  push_cast
  rfl

/-- Integer coercion of `euclidW a b`. -/
theorem euclidW_coe (a b : ℕ) : (euclidW a b : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
  rw [euclidW_def]
  push_cast
  rfl

/-- Pythagorean identity $U(a, b)^2 + V(a, b)^2 = W(a, b)^2$ on $\mathbb{N}$ when $b \le a$. -/
theorem euclidU_sq_add_euclidV_sq {a b : ℕ} (h : b ≤ a) :
    euclidU a b ^ 2 + euclidV a b ^ 2 = euclidW a b ^ 2 := by
  zify
  rw [euclidU_coe_of_le h, euclidV_coe, euclidW_coe]
  ring

/-- Positivity of `euclidU a b` when $b < a$. -/
theorem euclidU_pos {a b : ℕ} (h : b < a) : 0 < euclidU a b := by
  rw [euclidU_def]
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h two_ne_zero)

/-- Positivity of `euclidV a b` when $0 < a$ and $0 < b$. -/
theorem euclidV_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < euclidV a b := by
  rw [euclidV_def]
  positivity

/-- Positivity of `euclidW a b` when $0 < a$ or $0 < b$. -/
theorem euclidW_pos {a b : ℕ} (h : 0 < a ∨ 0 < b) : 0 < euclidW a b := by
  rw [euclidW_def]
  rcases h with ha | hb <;> positivity

private lemma nat_sq_mod_two (a : ℕ) : a ^ 2 % 2 = a % 2 := by
  rw [sq, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;> simp [h0]

/-- For any Euclid pair $(a, b)$, $U(a, b) = a^2 - b^2$ is odd. -/
theorem odd_euclidU {a b : ℕ} (h : IsEuclidPair a b) : Odd (euclidU a b) := by
  rw [euclidU_def, Nat.odd_iff]
  have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h.lt.le 2
  have hp := h.parity_ne
  have ha2 := nat_sq_mod_two a
  have hb2 := nat_sq_mod_two b
  omega

/-- For any $a, b \in \mathbb{N}$, $V(a, b) = 2 a b$ is even. -/
theorem even_euclidV (a b : ℕ) : Even (euclidV a b) :=
  ⟨a * b, by rw [euclidV_def]; ring⟩

/-- For any Euclid pair $(a, b)$, $W(a, b) = a^2 + b^2$ is odd. -/
theorem odd_euclidW {a b : ℕ} (h : IsEuclidPair a b) : Odd (euclidW a b) := by
  rw [euclidW_def, Nat.odd_iff]
  have hp := h.parity_ne
  have ha2 := nat_sq_mod_two a
  have hb2 := nat_sq_mod_two b
  omega

/-- For any Euclid pair $(a, b)$, $U(a, b) = a^2 - b^2 \ge 3$ (with equality at $(2, 1)$). -/
theorem euclid_three_le_U {a b : ℕ} (h : IsEuclidPair a b) : 3 ≤ euclidU a b := by
  have hb1 : 1 ≤ b := h.pos_right
  have hab : b + 1 ≤ a := h.lt
  zify
  rw [euclidU_coe h.lt]
  have : ((a : ℤ) - b) * ((a : ℤ) + b) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by ring
  nlinarith

/-- Every Euclid pair $(m, n)$ generates a positive primitive Pythagorean triple
$(U(m, n), V(m, n), W(m, n))$. -/
theorem IsEuclidPair.isPosPrimitive {m n : ℕ} (h : IsEuclidPair m n) :
    PythagoreanTriple.IsPosPrimitive (euclidU m n : ℤ) (euclidV m n) (euclidW m n) := by
  rw [euclidU_coe h.lt, euclidV_coe, euclidW_coe]
  refine PythagoreanTriple.isPosPrimitive_euclid_odd_left (by exact_mod_cast h.pos_right)
    (by exact_mod_cast h.lt) ?_ ?_
  · simpa [Int.gcd_eq_natAbs] using h.coprime.gcd_eq_one
  · have hodd : (m + n) % 2 = 1 := Nat.odd_iff.mp h.odd_add
    exact_mod_cast hodd

/-! ### 2. Master-Hits and Cuboid Edges -/

/-- First Master-Hit cuboid edge $x = U(a, b) U(m, n)$. -/
def masterEdgeX (a b m n : ℕ) : ℕ := euclidU a b * euclidU m n

/-- Second Master-Hit cuboid edge $y = V(a, b) U(m, n)$. -/
def masterEdgeY (a b m n : ℕ) : ℕ := euclidV a b * euclidU m n

/-- Third Master-Hit cuboid edge $z = U(a, b) V(m, n)$. -/
def masterEdgeZ (a b m n : ℕ) : ℕ := euclidU a b * euclidV m n

/-- Master-Hit third-face-diagonal norm $M(a, b, m, n) = (V_1 U_2)^2 + (U_1 V_2)^2$. -/
def masterCondM (a b m n : ℕ) : ℕ :=
  (euclidV a b * euclidU m n) ^ 2 + (euclidU a b * euclidV m n) ^ 2

/-- Space-diagonal norm $f_1(a, b, m, n) = (W_1 U_2)^2 + (U_1 V_2)^2$. -/
def spaceDiagNormF1 (a b m n : ℕ) : ℕ :=
  (euclidW a b * euclidU m n) ^ 2 + (euclidU a b * euclidV m n) ^ 2

theorem masterEdgeX_def (a b m n : ℕ) : masterEdgeX a b m n = euclidU a b * euclidU m n := rfl
theorem masterEdgeY_def (a b m n : ℕ) : masterEdgeY a b m n = euclidV a b * euclidU m n := rfl
theorem masterEdgeZ_def (a b m n : ℕ) : masterEdgeZ a b m n = euclidU a b * euclidV m n := rfl

theorem masterCondM_def (a b m n : ℕ) :
    masterCondM a b m n = (euclidV a b * euclidU m n) ^ 2 + (euclidU a b * euclidV m n) ^ 2 := rfl

theorem spaceDiagNormF1_def (a b m n : ℕ) :
    spaceDiagNormF1 a b m n =
      (euclidW a b * euclidU m n) ^ 2 + (euclidU a b * euclidV m n) ^ 2 := rfl

/-- A quadruple $(a, b, m, n) \in \mathbb{N}^4$ is a **Master-Hit** if $(a, b)$ and $(m, n)$ are
Euclid pairs and $M(a, b, m, n) = (V_1 U_2)^2 + (U_1 V_2)^2$ is a square. -/
def IsMasterHit (a b m n : ℕ) : Prop :=
  IsEuclidPair a b ∧ IsEuclidPair m n ∧ IsSquare (masterCondM a b m n)

theorem isMasterHit_def (a b m n : ℕ) :
    IsMasterHit a b m n = (IsEuclidPair a b ∧ IsEuclidPair m n ∧ IsSquare (masterCondM a b m n)) :=
  rfl

@[simp, grind =]
theorem isMasterHit_iff {a b m n : ℕ} :
    IsMasterHit a b m n ↔
      IsEuclidPair a b ∧ IsEuclidPair m n ∧ IsSquare (masterCondM a b m n) :=
  Iff.rfl

theorem IsMasterHit.euclid_left {a b m n : ℕ} (h : IsMasterHit a b m n) : IsEuclidPair a b := h.1
theorem IsMasterHit.euclid_right {a b m n : ℕ} (h : IsMasterHit a b m n) : IsEuclidPair m n := h.2.1

theorem IsMasterHit.isSquare_masterCondM {a b m n : ℕ} (h : IsMasterHit a b m n) :
    IsSquare (masterCondM a b m n) := h.2.2

/-- Sum of squares of the three Master-Hit edges equals `spaceDiagNormF1 a b m n` when $b \le a$. -/
theorem masterEdge_sq_add_sq_eq_f1 {a b m n : ℕ} (hab : b ≤ a) :
    masterEdgeX a b m n ^ 2 + masterEdgeY a b m n ^ 2 + masterEdgeZ a b m n ^ 2 =
      spaceDiagNormF1 a b m n := by
  rw [masterEdgeX_def, masterEdgeY_def, masterEdgeZ_def, spaceDiagNormF1_def]
  have h1 : (euclidU a b * euclidU m n) ^ 2 + (euclidV a b * euclidU m n) ^ 2 =
      (euclidU a b ^ 2 + euclidV a b ^ 2) * euclidU m n ^ 2 := by ring
  rw [h1, euclidU_sq_add_euclidV_sq hab]
  ring

/-- Positivity of `spaceDiagNormF1` for any pair of Euclid pairs. -/
theorem IsEuclidPair.spaceDiagNormF1_pos {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : 0 < spaceDiagNormF1 a b m n := by
  rw [spaceDiagNormF1_def]
  have hw : 0 < euclidW a b := euclidW_pos (Or.inl ha.pos_left)
  have hu : 0 < euclidU m n := euclidU_pos hm.lt
  positivity

/-- For any two Euclid pairs $(a, b)$ and $(m, n)$, $f_1(a, b, m, n)$ is odd. -/
theorem odd_spaceDiagNormF1 {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Odd (spaceDiagNormF1 a b m n) := by
  rw [spaceDiagNormF1_def]
  have h1 : Odd ((euclidW a b * euclidU m n) ^ 2) :=
    ((odd_euclidW ha).mul (odd_euclidU hm)).pow
  have h2 : Even ((euclidU a b * euclidV m n) ^ 2) :=
    ⟨2 * (euclidU a b * m * n) ^ 2, by rw [euclidV_def]; ring⟩
  exact h1.add_even h2

/-- For any two Euclid pairs $(a, b)$ and $(m, n)$, $2 \nmid f_1(a, b, m, n)$. -/
theorem not_two_dvd_spaceDiagNormF1 {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : ¬ 2 ∣ spaceDiagNormF1 a b m n := by
  have hodd := Nat.odd_iff.mp (odd_spaceDiagNormF1 ha hm)
  omega

private lemma isSquare_natCast_iff {N : ℕ} : IsSquare (N : ℤ) ↔ IsSquare N := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.natAbs, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨(k : ℤ), by exact_mod_cast hk⟩⟩
  have hz : (N : ℤ) = (r.natAbs : ℤ) * (r.natAbs : ℤ) := by
    rw [hr, ← sq, ← Int.natAbs_sq, sq]
  exact Int.ofNat.inj hz

/-- Every Master-Hit $(a, b, m, n)$ yields an integer Euler brick $(x, y, z)$. -/
theorem IsMasterHit.isEulerBrick {a b m n : ℕ} (h : IsMasterHit a b m n) :
    IsEulerBrick (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n) (masterEdgeZ a b m n) := by
  rw [isEulerBrick_iff]
  have ha := h.euclid_left
  have hm := h.euclid_right
  have hx : 0 < masterEdgeX a b m n :=
    mul_pos (euclidU_pos ha.lt) (euclidU_pos hm.lt)
  have hy : 0 < masterEdgeY a b m n :=
    mul_pos (euclidV_pos ha.pos_left ha.pos_right) (euclidU_pos hm.lt)
  have hz : 0 < masterEdgeZ a b m n :=
    mul_pos (euclidU_pos ha.lt) (euclidV_pos hm.pos_left hm.pos_right)
  refine ⟨Int.natCast_pos.mpr hx, Int.natCast_pos.mpr hy, Int.natCast_pos.mpr hz, ?_, ?_, ?_⟩
  · refine ⟨(euclidW a b * euclidU m n : ℤ), ?_⟩
    rw [masterEdgeX_def, masterEdgeY_def]
    push_cast
    rw [euclidU_coe ha.lt, euclidV_coe, euclidW_coe]
    ring
  · refine ⟨(euclidU a b * euclidW m n : ℤ), ?_⟩
    rw [masterEdgeX_def, masterEdgeZ_def]
    push_cast
    rw [euclidU_coe hm.lt, euclidV_coe, euclidW_coe]
    ring
  · rw [masterEdgeY_def, masterEdgeZ_def]
    have hM : ((masterEdgeY a b m n : ℕ) : ℤ) ^ 2 + ((masterEdgeZ a b m n : ℕ) : ℤ) ^ 2 =
        (masterCondM a b m n : ℤ) := by
      rw [masterEdgeY_def, masterEdgeZ_def, masterCondM_def]
      push_cast
      rfl
    rw [← masterEdgeY_def, ← masterEdgeZ_def, hM]
    exact isSquare_natCast_iff.mpr h.isSquare_masterCondM

/-- A Master-Hit produces a perfect cuboid if and only if $f_1(a, b, m, n)$ is a square. -/
theorem IsMasterHit.isPerfectCuboid_iff {a b m n : ℕ} (h : IsMasterHit a b m n) :
    IsPerfectCuboid (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n) (masterEdgeZ a b m n) ↔
      IsSquare (spaceDiagNormF1 a b m n) := by
  rw [EulerBrick.isPerfectCuboid_iff, and_iff_right h.isEulerBrick]
  have hf1 : (masterEdgeX a b m n : ℤ) ^ 2 + (masterEdgeY a b m n : ℤ) ^ 2 +
      (masterEdgeZ a b m n : ℤ) ^ 2 = (spaceDiagNormF1 a b m n : ℤ) := by
    exact_mod_cast masterEdge_sq_add_sq_eq_f1 h.euclid_left.lt.le (m := m) (n := n)
  rw [hf1, isSquare_natCast_iff]

/-- A Master-Hit produces a body cuboid (over $\mathbb{R}$) if and only if $f_1(a, b, m, n)$ is not
a square. -/
theorem IsMasterHit.isBodyCuboid_iff {a b m n : ℕ} (h : IsMasterHit a b m n) :
    IsBodyCuboid (masterEdgeX a b m n : ℝ) (masterEdgeY a b m n) (masterEdgeZ a b m n) ↔
      ¬ IsSquare (spaceDiagNormF1 a b m n) := by
  have hcastX : (masterEdgeX a b m n : ℝ) = ((masterEdgeX a b m n : ℤ) : ℝ) := by norm_cast
  have hcastY : (masterEdgeY a b m n : ℝ) = ((masterEdgeY a b m n : ℤ) : ℝ) := by norm_cast
  have hcastZ : (masterEdgeZ a b m n : ℝ) = ((masterEdgeZ a b m n : ℤ) : ℝ) := by norm_cast
  rw [hcastX, hcastY, hcastZ, EulerBrick.isBodyCuboid_iff, isRealEulerBrick_intCast_iff,
    and_iff_right h.isEulerBrick, isIntReal_spaceDiag_intCast_iff]
  have hf1 : (masterEdgeX a b m n : ℤ) ^ 2 + (masterEdgeY a b m n : ℤ) ^ 2 +
      (masterEdgeZ a b m n : ℤ) ^ 2 = (spaceDiagNormF1 a b m n : ℤ) := by
    exact_mod_cast masterEdge_sq_add_sq_eq_f1 h.euclid_left.lt.le (m := m) (n := n)
  rw [hf1, isSquare_natCast_iff]

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ on `masterCondM`. -/
theorem masterCondM_swap (a b m n : ℕ) : masterCondM m n a b = masterCondM a b m n := by
  rw [masterCondM_def, masterCondM_def]
  ring

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ on `spaceDiagNormF1` under
$b \le a$ and $n \le m$. -/
theorem spaceDiagNormF1_swap {a b m n : ℕ} (hab : b ≤ a) (hmn : n ≤ m) :
    spaceDiagNormF1 m n a b = spaceDiagNormF1 a b m n := by
  zify
  rw [spaceDiagNormF1_def, spaceDiagNormF1_def]
  push_cast
  rw [euclidU_coe_of_le hab, euclidU_coe_of_le hmn, euclidV_coe, euclidV_coe,
    euclidW_coe, euclidW_coe]
  ring

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `IsMasterHit`. -/
theorem IsMasterHit.swap {a b m n : ℕ} (h : IsMasterHit a b m n) : IsMasterHit m n a b :=
  ⟨h.euclid_right, h.euclid_left, by rw [masterCondM_swap]; exact h.isSquare_masterCondM⟩

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ fixes `masterEdgeX`. -/
theorem masterEdgeX_swap (a b m n : ℕ) : masterEdgeX m n a b = masterEdgeX a b m n := by
  rw [masterEdgeX_def, masterEdgeX_def, mul_comm]

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ maps `masterEdgeY` to `masterEdgeZ`. -/
theorem masterEdgeY_swap_eq_Z (a b m n : ℕ) : masterEdgeY m n a b = masterEdgeZ a b m n := by
  rw [masterEdgeY_def, masterEdgeZ_def, mul_comm]

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ maps `masterEdgeZ` to `masterEdgeY`. -/
theorem masterEdgeZ_swap_eq_Y (a b m n : ℕ) : masterEdgeZ m n a b = masterEdgeY a b m n := by
  rw [masterEdgeZ_def, masterEdgeY_def, mul_comm]

/-- Scope witness: Halcke's primitive Euler brick $\{44, 117, 240\}$ (in any edge ordering) cannot
arise from any two Euclid pairs $(a, b)$ and $(m, n)$. -/
theorem not_exists_masterHit_halcke :
    ¬ ∃ a b m n : ℕ, IsEuclidPair a b ∧ IsEuclidPair m n ∧
      ({masterEdgeX a b m n, masterEdgeY a b m n, masterEdgeZ a b m n} : Multiset ℕ) =
        {44, 117, 240} := by
  rintro ⟨a, b, m, n, ha, hm, hset⟩
  have hx_odd : Odd (masterEdgeX a b m n) := (odd_euclidU ha).mul (odd_euclidU hm)
  have hx_mem : masterEdgeX a b m n ∈ ({44, 117, 240} : Multiset ℕ) := by
    rw [← hset]
    simp
  have hx_eq : masterEdgeX a b m n = 117 := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
    have hx_mod := Nat.odd_iff.mp hx_odd
    rcases hx_mem with h | h | h <;> omega
  have h44_mem : 44 ∈ ({masterEdgeX a b m n, masterEdgeY a b m n, masterEdgeZ a b m n} :
      Multiset ℕ) := by
    rw [hset]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h44_mem
  rcases h44_mem with h44 | h44 | h44
  · rw [hx_eq] at h44; omega
  · have hdvd1 : euclidU m n ∣ 117 := hx_eq ▸ Dvd.intro_left (euclidU a b) rfl
    have hdvd2 : euclidU m n ∣ 44 := h44 ▸ Dvd.intro_left (euclidV a b) rfl
    have hgcd : euclidU m n ∣ Nat.gcd 117 44 := Nat.dvd_gcd hdvd1 hdvd2
    have hle : euclidU m n ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one (by simpa using hgcd)
    have h3 := euclid_three_le_U hm
    omega
  · have hdvd1 : euclidU a b ∣ 117 := hx_eq ▸ Dvd.intro (euclidU m n) rfl
    have hdvd2 : euclidU a b ∣ 44 := h44 ▸ Dvd.intro (euclidV m n) rfl
    have hgcd : euclidU a b ∣ Nat.gcd 117 44 := Nat.dvd_gcd hdvd1 hdvd2
    have hle : euclidU a b ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one (by simpa using hgcd)
    have h3 := euclid_three_le_U ha
    omega

/-- Non-degenerate Master-Hit witness: $(8, 3, 5, 2)$ satisfies $M(8, 3, 5, 2) = 1492^2$. -/
theorem isMasterHit_8_3_5_2 : IsMasterHit 8 3 5 2 := by
  refine ⟨by rw [isEuclidPair_iff]; decide, by rw [isEuclidPair_iff]; decide,
    ⟨1492, by norm_num [masterCondM, euclidU, euclidV]⟩⟩

/-! ### 3. Gaussian Factorization and Blockers -/

/-- The Gaussian integer $\zeta(a, b, m, n) = W_1 U_2 + i \, U_1 V_2 \in \mathbb{Z}[i]$ whose
norm equals $f_1(a, b, m, n)$. -/
def masterZeta (a b m n : ℕ) : GaussianInt :=
  ⟨(euclidW a b * euclidU m n : ℤ), (euclidU a b * euclidV m n : ℤ)⟩

theorem masterZeta_def (a b m n : ℕ) :
    masterZeta a b m n = ⟨(euclidW a b * euclidU m n : ℤ), (euclidU a b * euclidV m n : ℤ)⟩ :=
  rfl

/-- The Gaussian norm of `masterZeta a b m n` equals `spaceDiagNormF1 a b m n`. -/
theorem masterZeta_norm (a b m n : ℕ) :
    (masterZeta a b m n).norm = (spaceDiagNormF1 a b m n : ℤ) := by
  rw [masterZeta_def, Zsqrtd.norm_def, spaceDiagNormF1_def]
  push_cast
  ring

/-- Nonvanishing of `masterZeta a b m n` for any pair of Euclid pairs. -/
theorem IsEuclidPair.masterZeta_ne_zero {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : masterZeta a b m n ≠ 0 := by
  rw [ne_eq, ← GaussianInt.norm_eq_zero, masterZeta_norm]
  exact_mod_cast (ha.spaceDiagNormF1_pos hm).ne'

/-- Every rational prime $\ell \equiv 3 \pmod 4$ divides $f_1(a, b, m, n)$ to an even power. -/
theorem even_padicValNat_spaceDiagNormF1_of_mod_four_eq_three {a b m n ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ4 : ℓ % 4 = 3) : Even (padicValNat ℓ (spaceDiagNormF1 a b m n)) := by
  rw [Nat.padicValNat_def]
  by_cases hf0 : spaceDiagNormF1 a b m n = 0
  · simp [hf0]
  by_cases hdvd : ℓ ∣ spaceDiagNormF1 a b m n
  · have hmem : ℓ ∈ (spaceDiagNormF1 a b m n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hf0⟩
    have hsq : ∃ x y : ℕ, spaceDiagNormF1 a b m n = x ^ 2 + y ^ 2 :=
      ⟨euclidW a b * euclidU m n, euclidU a b * euclidV m n, rfl⟩
    simpa [Nat.padicValNat_def] using Nat.eq_sq_add_sq_iff.mp hsq ℓ hmem hℓ4
  · rw [multiplicity_eq_zero_of_not_dvd hdvd]
    exact Even.zero

/-- A rational prime $\ell$ is a **blocker** of $(a, b, m, n)$ if $\ell \mid f_1(a, b, m, n)$
and $v_\ell(f_1(a, b, m, n))$ is odd. -/
def IsBlocker (a b m n ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ∣ spaceDiagNormF1 a b m n ∧ Odd (padicValNat ℓ (spaceDiagNormF1 a b m n))

theorem isBlocker_def (a b m n ℓ : ℕ) :
    IsBlocker a b m n ℓ =
      (ℓ.Prime ∧ ℓ ∣ spaceDiagNormF1 a b m n ∧ Odd (padicValNat ℓ (spaceDiagNormF1 a b m n))) :=
  rfl

@[simp, grind =]
theorem isBlocker_iff {a b m n ℓ : ℕ} :
    IsBlocker a b m n ℓ ↔
      ℓ.Prime ∧ ℓ ∣ spaceDiagNormF1 a b m n ∧ Odd (padicValNat ℓ (spaceDiagNormF1 a b m n)) :=
  Iff.rfl

/-- The finite set $\mathrm{Blk}(a, b, m, n)$ of all blocker primes of $(a, b, m, n)$. -/
def blockerSet (a b m n : ℕ) : Finset ℕ :=
  (spaceDiagNormF1 a b m n).primeFactors.filter
    (fun ℓ ↦ Odd (padicValNat ℓ (spaceDiagNormF1 a b m n)))

theorem blockerSet_def (a b m n : ℕ) :
    blockerSet a b m n =
      (spaceDiagNormF1 a b m n).primeFactors.filter
        (fun ℓ ↦ Odd (padicValNat ℓ (spaceDiagNormF1 a b m n))) :=
  rfl

@[simp, grind =]
theorem mem_blockerSet_iff {a b m n ℓ : ℕ} : ℓ ∈ blockerSet a b m n ↔ IsBlocker a b m n ℓ := by
  rw [blockerSet_def, Finset.mem_filter, isBlocker_iff]
  by_cases hf0 : spaceDiagNormF1 a b m n = 0
  · simp [hf0, Nat.padicValNat_def]
  · simp [Nat.mem_primeFactors, hf0, and_assoc]

/-- Every blocker prime $\ell$ of a pair of Euclid pairs satisfies $\ell \equiv 1 \pmod 4$. -/
theorem IsBlocker.mod_four_eq_one {a b m n ℓ : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) (hℓ : IsBlocker a b m n ℓ) : ℓ % 4 = 1 := by
  rcases hℓ with ⟨hp, hdvd, hodd⟩
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · exact False.elim (not_two_dvd_spaceDiagNormF1 ha hm hdvd)
  · have hmod : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exact h1
    · have heven := even_padicValNat_spaceDiagNormF1_of_mod_four_eq_three
        (a := a) (b := b) (m := m) (n := n) hp h3
      exact False.elim ((Nat.not_even_iff_odd.mpr hodd) heven)

private lemma dvd_of_odd_padicValNat {ℓ n : ℕ} (hℓ : ℓ.Prime)
    (hodd : Odd (padicValNat ℓ n)) : ℓ ∣ n := by
  have hne0 : padicValNat ℓ n ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Nat.padicValNat_def] at hne0
  exact Nat.multiplicity_dvd_of_ne_zero hne0

/-- Blocker equivalence with Gaussian asymmetry: for Euclid pairs $(a, b)$ and $(m, n)$, $\ell$ is
a blocker if and only if $\ell$ is a prime $\equiv 1 \pmod 4$ splitting as $\ell = \pi \bar\pi$
with $v_\pi(\zeta) \not\equiv v_{\bar\pi}(\zeta) \pmod 2$. -/
theorem isBlocker_iff_gaussian_asymmetric {a b m n ℓ : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    IsBlocker a b m n ℓ ↔
      ℓ.Prime ∧ ℓ % 4 = 1 ∧
        ∃ π : GaussianInt,
          Prime π ∧ π * star π = (ℓ : GaussianInt) ∧ ¬ Associated π (star π) ∧
            multiplicity π (masterZeta a b m n) % 2 ≠
              multiplicity (star π) (masterZeta a b m n) % 2 := by
  have hz_ne : masterZeta a b m n ≠ 0 := ha.masterZeta_ne_zero hm
  have hnorm_nat : (masterZeta a b m n).norm.natAbs = spaceDiagNormF1 a b m n := by
    rw [masterZeta_norm, Int.natAbs_natCast]
  constructor
  · intro hblk
    have h4 : ℓ % 4 = 1 := hblk.mod_four_eq_one ha hm
    obtain ⟨π, hπ, hmul, hassoc⟩ := GaussianInt.exists_split_prime_of_mod_four_eq_one hblk.1 h4
    have hval := GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity hπ hmul hassoc hz_ne
    rw [hnorm_nat] at hval
    have hodd : Odd (multiplicity π (masterZeta a b m n) +
        multiplicity (star π) (masterZeta a b m n)) := hval ▸ hblk.2.2
    refine ⟨hblk.1, h4, π, hπ, hmul, hassoc, ?_⟩
    have hmod := Nat.odd_iff.mp hodd
    omega
  · rintro ⟨hp, _, π, hπ, hmul, hassoc, hpar⟩
    have hval := GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity hπ hmul hassoc hz_ne
    rw [hnorm_nat] at hval
    have hodd : Odd (padicValNat ℓ (spaceDiagNormF1 a b m n)) := by
      rw [hval, Nat.odd_iff]
      omega
    exact ⟨hp, dvd_of_odd_padicValNat hp hodd, hodd⟩

/-- For any fixed split prime factor $\pi$ above a rational prime $\ell = \pi \bar\pi$, $\ell$ is
a blocker if and only if $v_\pi(\zeta) \not\equiv v_{\bar\pi}(\zeta) \pmod 2$. -/
theorem isBlocker_iff_multiplicity_mod_two_ne {a b m n ℓ : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) (hℓ : ℓ.Prime) {π : GaussianInt} (hπ : Prime π)
    (hmul : π * star π = (ℓ : GaussianInt)) (hassoc : ¬ Associated π (star π)) :
    IsBlocker a b m n ℓ ↔
      multiplicity π (masterZeta a b m n) % 2 ≠
        multiplicity (star π) (masterZeta a b m n) % 2 := by
  have hz_ne : masterZeta a b m n ≠ 0 := ha.masterZeta_ne_zero hm
  have hval := GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity hπ hmul hassoc hz_ne
  rw [masterZeta_norm, Int.natAbs_natCast] at hval
  constructor
  · intro hblk
    have hodd := Nat.odd_iff.mp (hval ▸ hblk.2.2)
    omega
  · intro hpar
    have hodd : Odd (padicValNat ℓ (spaceDiagNormF1 a b m n)) := by
      rw [hval, Nat.odd_iff]
      omega
    exact ⟨hℓ, dvd_of_odd_padicValNat hℓ hodd, hodd⟩

/-- $f_1(a, b, m, n)$ is a square if and only if no prime is a blocker of $(a, b, m, n)$. -/
theorem isSquare_spaceDiagNormF1_iff_forall_not_isBlocker (a b m n : ℕ) :
    IsSquare (spaceDiagNormF1 a b m n) ↔ ∀ ℓ : ℕ, ¬ IsBlocker a b m n ℓ := by
  by_cases hf0 : spaceDiagNormF1 a b m n = 0
  · simp [hf0, isBlocker_iff, Nat.padicValNat_def]
  rw [Nat.isSquare_iff_even_factorization]
  constructor
  · intro heven ℓ hblk
    rcases hblk with ⟨hℓ, _, hodd⟩
    have h1 := heven ℓ hℓ
    rw [Nat.factorization_def _ hℓ, ← Nat.padicValNat_def] at h1
    exact (Nat.not_even_iff_odd.mpr hodd) h1
  · intro hnot ℓ hℓ
    rw [Nat.factorization_def _ hℓ, ← Nat.padicValNat_def]
    by_contra hnot_even
    have hodd : Odd (padicValNat ℓ (spaceDiagNormF1 a b m n)) :=
      Nat.not_even_iff_odd.mp hnot_even
    exact hnot ℓ ⟨hℓ, dvd_of_odd_padicValNat hℓ hodd, hodd⟩

/-- $f_1(a, b, m, n)$ is a square if and only if `blockerSet a b m n` is empty. -/
theorem isSquare_spaceDiagNormF1_iff_blockerSet_empty (a b m n : ℕ) :
    IsSquare (spaceDiagNormF1 a b m n) ↔ blockerSet a b m n = ∅ := by
  rw [isSquare_spaceDiagNormF1_iff_forall_not_isBlocker, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_blockerSet_iff]

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `blockerSet`. -/
theorem blockerSet_swap (a b m n : ℕ) : blockerSet m n a b = blockerSet a b m n := by
  by_cases hle : b ≤ a ∧ n ≤ m
  · rw [blockerSet_def, blockerSet_def, spaceDiagNormF1_swap hle.1 hle.2]
  · have hsq1 : IsSquare (spaceDiagNormF1 a b m n) := by
      rcases not_and_or.mp hle with hlt | hlt
      · have hu : euclidU a b = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) 2)
        rw [spaceDiagNormF1_def, hu, zero_mul, zero_pow two_ne_zero, add_zero]
        exact ⟨euclidW a b * euclidU m n, sq _⟩
      · have hu : euclidU m n = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) 2)
        rw [spaceDiagNormF1_def, hu, mul_zero, zero_pow two_ne_zero, zero_add]
        exact ⟨euclidU a b * euclidV m n, sq _⟩
    have hsq2 : IsSquare (spaceDiagNormF1 m n a b) := by
      rcases not_and_or.mp hle with hlt | hlt
      · have hu : euclidU a b = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) 2)
        rw [spaceDiagNormF1_def, hu, mul_zero, zero_pow two_ne_zero, zero_add]
        exact ⟨euclidU m n * euclidV a b, sq _⟩
      · have hu : euclidU m n = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega) 2)
        rw [spaceDiagNormF1_def, hu, zero_mul, zero_pow two_ne_zero, add_zero]
        exact ⟨euclidW m n * euclidU a b, sq _⟩
    rw [(isSquare_spaceDiagNormF1_iff_blockerSet_empty m n a b).mp hsq2,
      (isSquare_spaceDiagNormF1_iff_blockerSet_empty a b m n).mp hsq1]

/-! ### 4. Canonical Expressions $\mathcal{L}$ and $\mathcal{P}$ -/

/-- The 29-element ordered list $\mathcal{L}(a, b, m, n)$ of canonical expressions in
$(a, b, m, n)$. -/
def canonicalList (a b m n : ℕ) : List ℕ :=
  [ a, b, m, n, a + b, a - b, m + n, m - n,
    a ^ 2 + b ^ 2, a ^ 2 - b ^ 2, m ^ 2 + n ^ 2, m ^ 2 - n ^ 2,
    a * b, m * n, 2 * a * b, 2 * m * n,
    euclidW a b * euclidU m n, euclidU a b * euclidV m n, euclidW a b * euclidV m n,
    euclidV a b * euclidU m n, euclidU a b * euclidU m n, euclidV a b * euclidV m n,
    euclidW a b * euclidW m n,
    euclidU a b, euclidV a b, euclidW a b, euclidU m n, euclidV m n, euclidW m n ]

theorem canonicalList_def (a b m n : ℕ) :
    canonicalList a b m n =
      [ a, b, m, n, a + b, a - b, m + n, m - n,
        a ^ 2 + b ^ 2, a ^ 2 - b ^ 2, m ^ 2 + n ^ 2, m ^ 2 - n ^ 2,
        a * b, m * n, 2 * a * b, 2 * m * n,
        euclidW a b * euclidU m n, euclidU a b * euclidV m n, euclidW a b * euclidV m n,
        euclidV a b * euclidU m n, euclidU a b * euclidU m n, euclidV a b * euclidV m n,
        euclidW a b * euclidW m n,
        euclidU a b, euclidV a b, euclidW a b, euclidU m n, euclidV m n, euclidW m n ] :=
  rfl

/-- The finite set $\mathcal{P}(a, b, m, n)$ of distinct values occurring in
`canonicalList a b m n`. -/
def canonicalSet (a b m n : ℕ) : Finset ℕ :=
  (canonicalList a b m n).toFinset

theorem canonicalSet_def (a b m n : ℕ) :
    canonicalSet a b m n = (canonicalList a b m n).toFinset :=
  rfl

@[simp, grind =]
theorem mem_canonicalSet_iff {a b m n N : ℕ} :
    N ∈ canonicalSet a b m n ↔ N ∈ canonicalList a b m n := by
  rw [canonicalSet_def, List.mem_toFinset]

/-- The canonical expression list $\mathcal{L}(a, b, m, n)$ has exact length $29$. -/
theorem canonicalList_length (a b m n : ℕ) : (canonicalList a b m n).length = 29 := rfl

/-- Every element of `canonicalSet a b m n` is strictly positive when $(a, b)$ and $(m, n)$ are
Euclid pairs. -/
theorem canonicalSet_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    ∀ N ∈ canonicalSet a b m n, 0 < N := by
  intro N hN
  rw [mem_canonicalSet_iff, canonicalList_def] at hN
  have ha0 : 0 < a := ha.pos_left
  have hb0 : 0 < b := ha.pos_right
  have hm0 : 0 < m := hm.pos_left
  have hn0 : 0 < n := hm.pos_right
  have hsub1 : 0 < a - b := Nat.sub_pos_of_lt ha.lt
  have hsub2 : 0 < m - n := Nat.sub_pos_of_lt hm.lt
  have hu1 : 0 < euclidU a b := euclidU_pos ha.lt
  have hv1 : 0 < euclidV a b := euclidV_pos ha0 hb0
  have hw1 : 0 < euclidW a b := euclidW_pos (Or.inl ha0)
  have hu2 : 0 < euclidU m n := euclidU_pos hm.lt
  have hv2 : 0 < euclidV m n := euclidV_pos hm0 hn0
  have hw2 : 0 < euclidW m n := euclidW_pos (Or.inl hm0)
  have hsq1 : 0 < a ^ 2 - b ^ 2 := euclidU_pos ha.lt
  have hsq2 : 0 < m ^ 2 - n ^ 2 := euclidU_pos hm.lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> positivity

private def canonicalDedupList (a b m n : ℕ) : List ℕ :=
  [ a, b, m, n, a + b, a - b, m + n, m - n,
    a * b, m * n,
    euclidW a b * euclidU m n, euclidU a b * euclidV m n, euclidW a b * euclidV m n,
    euclidV a b * euclidU m n, euclidU a b * euclidU m n, euclidV a b * euclidV m n,
    euclidW a b * euclidW m n,
    euclidU a b, euclidV a b, euclidW a b, euclidU m n, euclidV m n, euclidW m n ]

/-- The deduplicated canonical set $\mathcal{P}(a, b, m, n)$ has cardinality at most $23$. -/
theorem canonicalSet_card_le (a b m n : ℕ) : (canonicalSet a b m n).card ≤ 23 := by
  have hsub : canonicalSet a b m n = (canonicalDedupList a b m n).toFinset := by
    ext x
    simp only [mem_canonicalSet_iff, canonicalList_def, List.mem_toFinset, canonicalDedupList,
      List.mem_cons, List.not_mem_nil, or_false]
    simp only [← euclidU_def, ← euclidV_def, ← euclidW_def]
    tauto
  rw [hsub]
  exact (List.toFinset_card_le (canonicalDedupList a b m n)).trans (by rfl)

/-- Concrete Master-Hit witness refuting exact equality $|\mathcal{P}(a, b, m, n)| = 23$:
on $(8, 3, 5, 2)$, one has $b = m - n = 3$ and $m = a - b = 5$, so $|\mathcal{P}| < 23$. -/
theorem not_forall_canonicalSet_card_eq_23 :
    ¬ ∀ a b m n : ℕ, IsMasterHit a b m n → (canonicalSet a b m n).card = 23 := by
  intro h
  have h23 := h 8 3 5 2 isMasterHit_8_3_5_2
  have h21 : (canonicalSet 8 3 5 2).card = 21 := by decide
  omega

/-- Because $\mathcal{L}(a, b, m, n)$ includes $W_1 U_2$ and $W_1 V_2$ without $W_2 U_1$ and
$W_2 V_1$, `canonicalSet` is not invariant under the slot-swap involution $\sigma$, even on
Master-Hits. -/
theorem exists_isMasterHit_canonicalSet_swap_ne :
    ∃ a b m n : ℕ, IsMasterHit a b m n ∧ canonicalSet m n a b ≠ canonicalSet a b m n := by
  refine ⟨8, 3, 5, 2, isMasterHit_8_3_5_2, ?_⟩
  decide

/-- Under the slot-swap involution $\sigma$, `canonicalSet m n a b` is contained in
`canonicalSet a b m n` adjoined with the two asymmetric products $W_2 U_1$ and $W_2 V_1$. -/
theorem canonicalSet_swap_subset (a b m n : ℕ) :
    canonicalSet m n a b ⊆
      insert (euclidW m n * euclidU a b)
        (insert (euclidW m n * euclidV a b) (canonicalSet a b m n)) := by
  intro x hx
  rw [mem_canonicalSet_iff, canonicalList_def] at hx
  simp only [Finset.mem_insert, mem_canonicalSet_iff, canonicalList_def, List.mem_cons,
    List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    simp [mul_comm]

end EulerBrick

end
