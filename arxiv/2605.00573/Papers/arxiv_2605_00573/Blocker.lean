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

public import Papers.arxiv_2605_00573.Setup

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Exponent-One Blockers, Canonical Decomposition, and Exceptional Tuples

Formalization of Section 4 and Appendices A–B of René Peschmann,
*Exponent-one blockers and a Mordell-Weil construction of Euler bricks* (`arXiv:2605.00573v1`,
`paper2.tex`, lines 597–1125 and 1665–1714):

1. **Conjectures & conditional non-existence**: `EulerBrick.IsGenericExpOneBlocker` (with Gaussian
   prime characterization), `EulerBrick.ExponentOneBlockerConjecture`,
   `EulerBrick.BasisBlockerConjecture`, and conditional perfect-cuboid non-existence.
2. **Gaussian anatomy**: `EulerBrick.valAlpha`, `EulerBrick.valBeta`, and the $p$-adic valuation
   dichotomy.
3. **Canonical decomposition & blocker exposure**: `EulerBrick.canonicalG0`,
   `EulerBrick.canonicalXi`, `EulerBrick.canonicalEta`,
   `EulerBrick.CanonicalDecompositionConjecture`, equivalence with
   `EulerBrick.BasisBlockerConjecture`, and `EulerBrick.blockerProdRf`.
4. **Gaussian GCD formulas & disjointness**: `EulerBrick.gaussianGcdPlus`,
   `EulerBrick.gaussianGcdMinus`, universal square divisibility of $f_1$, and coprimality.
5. **Counterexamples & exceptional tuples**: `(55, 48, 44, 9)`, the three Appendix B
   counterexamples, and the four Appendix A exceptional single-blocker tuples ($k \in \{29, 89\}$).

## Main declarations

- `EulerBrick.IsGenericExpOneBlocker`, `EulerBrick.isGenericExpOneBlocker_iff_gaussian`,
  `EulerBrick.ExponentOneBlockerConjecture`, `EulerBrick.BasisBlockerConjecture`,
  `EulerBrick.basisBlockerConjecture_of_exponentOneBlockerConjecture`,
  `EulerBrick.not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture`,
  `EulerBrick.not_isPerfectCuboid_of_basisBlockerConjecture`.
- `EulerBrick.valAlpha`, `EulerBrick.valBeta`,
  `EulerBrick.padicValNat_spaceDiagNormF1_eq_two_mul_min`,
  `EulerBrick.two_mul_le_padicValNat_spaceDiagNormF1`.
- `EulerBrick.canonicalG0`, `EulerBrick.canonicalXi`, `EulerBrick.canonicalEta`,
  `EulerBrick.coprime_canonicalXi_canonicalEta`, `EulerBrick.spaceDiagNormF1_eq_canonical`,
  `EulerBrick.CanonicalDecompositionConjecture`,
  `EulerBrick.padicValNat_spaceDiagNormF1_eq_two_mul_add`,
  `EulerBrick.basisBlockerConjecture_iff_canonicalDecompositionConjecture`,
  `EulerBrick.blockerProdRf`, `EulerBrick.exists_spaceDiagNormF1_eq_blockerProdRf_mul_sq`,
  `EulerBrick.exists_mul_canonicalG0_of_eq_blockerProdRf_mul_sq`.
- `EulerBrick.gaussianGcdPlus`, `EulerBrick.gaussianGcdMinus`,
  `EulerBrick.gaussianGcdPlus_sq_dvd_spaceDiagNormF1`,
  `EulerBrick.gaussianGcdMinus_sq_dvd_spaceDiagNormF1`,
  `EulerBrick.coprime_gaussianGcdPlus_gaussianGcdMinus`.
- `EulerBrick.not_forall_smallest_outside_blocker_exp_one`,
  `EulerBrick.not_forall_largest_outside_prime_isBlocker`,
  `EulerBrick.exceptional_835_88_160_89`, `EulerBrick.exceptional_180133_174512_3977_3904`,
  `EulerBrick.exceptional_731423_108452_14896_8177`,
  `EulerBrick.exceptional_1162341_60812_18768_11065`.

## Source correspondence

- `paper2.tex` (`\label{sec:blocker}`, Appendices A–B):
  - `\label{conj:blocker}`, `\label{cor:noperfect}`
    (lines 606–722): `EulerBrick.IsGenericExpOneBlocker`,
    `EulerBrick.isGenericExpOneBlocker_iff_gaussian`, `EulerBrick.ExponentOneBlockerConjecture`,
    `EulerBrick.BasisBlockerConjecture`,
    `EulerBrick.basisBlockerConjecture_of_exponentOneBlockerConjecture`,
    `EulerBrick.not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture`,
    `EulerBrick.not_isPerfectCuboid_of_basisBlockerConjecture`.
  - `\label{prop:p-adic}` (lines 739–779): `EulerBrick.valAlpha`, `EulerBrick.valBeta`,
    `EulerBrick.padicValNat_spaceDiagNormF1_eq_two_mul_min`,
    `EulerBrick.not_isBlocker_of_valAlpha_ne_valBeta`,
    `EulerBrick.two_mul_le_padicValNat_spaceDiagNormF1` (generalized to all primes $p$).
  - `\label{lem:canonical}`,
    `\label{prop:g0-blockers}` (lines 801–926, 1026–1035): `EulerBrick.canonicalG0`,
    `EulerBrick.canonicalXi`, `EulerBrick.canonicalEta`,
    `EulerBrick.coprime_canonicalXi_canonicalEta`, `EulerBrick.spaceDiagNormF1_eq_canonical`,
    `EulerBrick.CanonicalDecompositionConjecture`,
    `EulerBrick.padicValNat_spaceDiagNormF1_eq_two_mul_add`,
    `EulerBrick.basisBlockerConjecture_of_canonicalDecompositionConjecture`,
    `EulerBrick.basisBlockerConjecture_iff_canonicalDecompositionConjecture`,
    `EulerBrick.blockerProdRf`, `EulerBrick.squarefree_blockerProdRf`,
    `EulerBrick.exists_spaceDiagNormF1_eq_blockerProdRf_mul_sq`,
    `EulerBrick.exists_mul_canonicalG0_of_eq_blockerProdRf_mul_sq`.
  - `\label{rem:twelve}`, `\label{prop:gcd-disjoint}` (lines 863–883, 962–1003):
    `EulerBrick.gaussianGcdPlus`, `EulerBrick.gaussianGcdMinus`,
    `EulerBrick.gaussianGcdPlus_sq_dvd_spaceDiagNormF1`,
    `EulerBrick.gaussianGcdMinus_sq_dvd_spaceDiagNormF1`,
    `EulerBrick.coprime_gaussianGcdPlus_gaussianGcdMinus`.
  - `\label{rem:smallest-fails}` (lines 683–696): `EulerBrick.isMasterHit_55_48_44_9`,
    `EulerBrick.smallest_outside_blocker_55_48_44_9`,
    `EulerBrick.not_forall_smallest_outside_blocker_exp_one`.
  - `\label{rem:largest-fails}`, `\label{app:largest-fails-counterexamples}` (lines 673–681,
    1691–1714): `EulerBrick.counterexample_1770_1219_1408_477`,
    `EulerBrick.counterexample_39732_16895_6400_3069`,
    `EulerBrick.counterexample_50626_33631_6461_3736`,
    `EulerBrick.not_forall_largest_outside_prime_isBlocker`.
  - `\label{app:exceptional-bricks}` (lines 1667–1689):
    `EulerBrick.exceptional_835_88_160_89`, `EulerBrick.exceptional_180133_174512_3977_3904`,
    `EulerBrick.exceptional_731423_108452_14896_8177`,
    `EulerBrick.exceptional_1162341_60812_18768_11065`.

## Formalization Notes

None.
-/

@[expose] public section

namespace EulerBrick

/-! ### 1. Generic Exponent-One Blockers, Conjectures, and Conditional Non-Existence -/

/-- A rational prime $\ell$ is a **generic exponent-one blocker** of $(a, b, m, n)$ if
$v_\ell(f_1(a, b, m, n)) = 1$ and $\ell$ is coprime to every element of the canonical parameter set
`canonicalSet a b m n`. -/
def IsGenericExpOneBlocker (a b m n ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 ∧
    ∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N

theorem isGenericExpOneBlocker_def (a b m n ℓ : ℕ) :
    IsGenericExpOneBlocker a b m n ℓ =
      (ℓ.Prime ∧ padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 ∧
        ∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N) :=
  rfl

@[simp, grind =]
theorem isGenericExpOneBlocker_iff {a b m n ℓ : ℕ} :
    IsGenericExpOneBlocker a b m n ℓ ↔
      ℓ.Prime ∧ padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 ∧
        ∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N :=
  Iff.rfl

section GenericExpOne

variable {a b m n ℓ : ℕ}

theorem IsGenericExpOneBlocker.prime (h : IsGenericExpOneBlocker a b m n ℓ) : ℓ.Prime := h.1

theorem IsGenericExpOneBlocker.padicValNat_eq_one (h : IsGenericExpOneBlocker a b m n ℓ) :
    padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 := h.2.1

theorem IsGenericExpOneBlocker.coprime_canonical (h : IsGenericExpOneBlocker a b m n ℓ) :
    ∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N := h.2.2

/-- A generic exponent-one blocker divides $f_1(a, b, m, n)$. -/
theorem IsGenericExpOneBlocker.dvd (h : IsGenericExpOneBlocker a b m n ℓ) :
    ℓ ∣ spaceDiagNormF1 a b m n := by
  have hne : padicValNat ℓ (spaceDiagNormF1 a b m n) ≠ 0 := by
    rw [h.padicValNat_eq_one]; exact one_ne_zero
  rw [Nat.padicValNat_def] at hne
  exact Nat.multiplicity_dvd_of_ne_zero hne

/-- Every generic exponent-one blocker is a blocker in the sense of `EulerBrick.IsBlocker`. -/
theorem IsGenericExpOneBlocker.isBlocker (h : IsGenericExpOneBlocker a b m n ℓ) :
    IsBlocker a b m n ℓ := by
  rw [isBlocker_iff]
  exact ⟨h.prime, h.dvd, by rw [h.padicValNat_eq_one]; exact odd_one⟩

/-- Every generic exponent-one blocker belongs to `blockerSet a b m n`. -/
theorem IsGenericExpOneBlocker.mem_blockerSet (h : IsGenericExpOneBlocker a b m n ℓ) :
    ℓ ∈ blockerSet a b m n :=
  mem_blockerSet_iff.mpr h.isBlocker

end GenericExpOne

private lemma prime_star_gaussian {π : GaussianInt} (hπ : Prime π) : Prime (star π) := by
  refine ⟨fun h0 ↦ hπ.ne_zero ?_, fun hu ↦ hπ.not_isUnit ?_, fun x y hxy ↦ ?_⟩
  · simpa using congrArg star h0
  · obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr ⟨star u, by simpa [← star_mul] using congrArg star hu'⟩
  · have hstar : π ∣ star x * star y := by
      rcases hxy with ⟨c, hc⟩
      exact ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩
    rcases hπ.dvd_or_dvd hstar with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩
    · exact Or.inr ⟨star c, by simpa [star_mul, mul_comm] using congrArg star hc⟩

/-- Gaussian-prime characterization of generic exponent-one blockers: for Euclid pairs $(a, b)$ and
$(m, n)$, $\ell$ is a generic exponent-one blocker if and only if $\ell \equiv 1 \pmod 4$ splits
as $\ell = \pi \bar\pi$ in $\mathbb{Z}[i]$ with $v_\pi(\zeta) = 1$, $v_{\bar\pi}(\zeta) = 0$,
and $\ell$ coprime to every element of `canonicalSet a b m n`. -/
theorem isGenericExpOneBlocker_iff_gaussian {a b m n ℓ : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    IsGenericExpOneBlocker a b m n ℓ ↔
      ℓ.Prime ∧ ℓ % 4 = 1 ∧
        (∃ π : GaussianInt,
          Prime π ∧ π * star π = (ℓ : GaussianInt) ∧ ¬ Associated π (star π) ∧
            multiplicity π (masterZeta a b m n) = 1 ∧
            multiplicity (star π) (masterZeta a b m n) = 0) ∧
        ∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N := by
  have hz_ne : masterZeta a b m n ≠ 0 := ha.masterZeta_ne_zero hm
  have hnorm : (masterZeta a b m n).norm.natAbs = spaceDiagNormF1 a b m n := by
    rw [masterZeta_norm, Int.natAbs_natCast]
  constructor
  · intro hgen
    have h4 : ℓ % 4 = 1 := hgen.isBlocker.mod_four_eq_one ha hm
    obtain ⟨π, hπ, hmul, hassoc⟩ :=
      GaussianInt.exists_split_prime_of_mod_four_eq_one hgen.prime h4
    have hval := GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity hπ hmul hassoc hz_ne
    rw [hnorm, hgen.padicValNat_eq_one] at hval
    refine ⟨hgen.prime, h4, ?_, hgen.coprime_canonical⟩
    have hcases :
        (multiplicity π (masterZeta a b m n) = 1 ∧
          multiplicity (star π) (masterZeta a b m n) = 0) ∨
        (multiplicity π (masterZeta a b m n) = 0 ∧
          multiplicity (star π) (masterZeta a b m n) = 1) := by omega
    rcases hcases with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · exact ⟨π, hπ, hmul, hassoc, h1, h0⟩
    · refine ⟨star π, prime_star_gaussian hπ, ?_, ?_, h1, ?_⟩
      · simpa [star_star, mul_comm] using hmul
      · exact fun ha_eq ↦ hassoc (by simpa [star_star] using ha_eq.symm)
      · simpa [star_star] using h0
  · rintro ⟨hp, _, ⟨π, hπ, hmul, hassoc, h1, h0⟩, hcop⟩
    have hval := GaussianInt.padicValNat_norm_natAbs_eq_add_multiplicity hπ hmul hassoc hz_ne
    rw [hnorm, h1, h0] at hval
    exact ⟨hp, hval, hcop⟩

/-- **Universal exponent-one blocker conjecture**: every Master-Hit admits a generic exponent-one
blocker $\ell$. -/
def ExponentOneBlockerConjecture : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → ∃ ℓ : ℕ, IsGenericExpOneBlocker a b m n ℓ

theorem exponentOneBlockerConjecture_def :
    ExponentOneBlockerConjecture =
      (∀ a b m n : ℕ, IsMasterHit a b m n → ∃ ℓ : ℕ, IsGenericExpOneBlocker a b m n ℓ) := rfl

theorem exponentOneBlockerConjecture_iff :
    ExponentOneBlockerConjecture ↔
      ∀ a b m n : ℕ, IsMasterHit a b m n → ∃ ℓ : ℕ, IsGenericExpOneBlocker a b m n ℓ := Iff.rfl

/-- **Basis blocker conjecture**: every Master-Hit has at least one blocker prime. -/
def BasisBlockerConjecture : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → (blockerSet a b m n).Nonempty

theorem basisBlockerConjecture_def :
    BasisBlockerConjecture =
      (∀ a b m n : ℕ, IsMasterHit a b m n → (blockerSet a b m n).Nonempty) := rfl

theorem basisBlockerConjecture_iff :
    BasisBlockerConjecture ↔
      ∀ a b m n : ℕ, IsMasterHit a b m n → (blockerSet a b m n).Nonempty := Iff.rfl

/-- The universal exponent-one blocker conjecture implies the basis blocker conjecture. -/
theorem basisBlockerConjecture_of_exponentOneBlockerConjecture
    (h : ExponentOneBlockerConjecture) : BasisBlockerConjecture := fun a b m n hmh ↦
  let ⟨ℓ, hℓ⟩ := h a b m n hmh
  ⟨ℓ, hℓ.mem_blockerSet⟩

/-- Under `BasisBlockerConjecture`, the space-diagonal norm $f_1(a, b, m, n)$ of any Master-Hit is
never a square. -/
theorem not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture
    (h : BasisBlockerConjecture) {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    ¬ IsSquare (spaceDiagNormF1 a b m n) := by
  rw [isSquare_spaceDiagNormF1_iff_blockerSet_empty]
  exact (h a b m n hmh).ne_empty

/-- Under `BasisBlockerConjecture`, no Master-Hit produces an integer perfect cuboid. -/
theorem not_isPerfectCuboid_of_basisBlockerConjecture
    (h : BasisBlockerConjecture) {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    ¬ IsPerfectCuboid (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
      (masterEdgeZ a b m n : ℤ) :=
  hmh.isPerfectCuboid_iff.not.mpr (not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture h hmh)

/-- Under `ExponentOneBlockerConjecture`, the space-diagonal norm $f_1(a, b, m, n)$ of any
Master-Hit is never a square. -/
theorem not_isSquare_spaceDiagNormF1_of_exponentOneBlockerConjecture
    (h : ExponentOneBlockerConjecture) {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    ¬ IsSquare (spaceDiagNormF1 a b m n) :=
  not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture
    (basisBlockerConjecture_of_exponentOneBlockerConjecture h) hmh

/-- Under `ExponentOneBlockerConjecture`, no Master-Hit produces an integer perfect cuboid. -/
theorem not_isPerfectCuboid_of_exponentOneBlockerConjecture
    (h : ExponentOneBlockerConjecture) {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    ¬ IsPerfectCuboid (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
      (masterEdgeZ a b m n : ℤ) :=
  not_isPerfectCuboid_of_basisBlockerConjecture
    (basisBlockerConjecture_of_exponentOneBlockerConjecture h) hmh

/-! ### 2. Gaussian Anatomy and $p$-Adic Valuation Dichotomy -/

/-- The $p$-adic valuation $\alpha_p = v_p(W_1 U_2)$ of the real part of $\zeta(a, b, m, n)$. -/
def valAlpha (p a b m n : ℕ) : ℕ :=
  padicValNat p (euclidW a b * euclidU m n)

/-- The $p$-adic valuation $\beta_p = v_p(U_1 V_2)$ of the imaginary part of $\zeta(a, b, m, n)$. -/
def valBeta (p a b m n : ℕ) : ℕ :=
  padicValNat p (euclidU a b * euclidV m n)

theorem valAlpha_def (p a b m n : ℕ) :
    valAlpha p a b m n = padicValNat p (euclidW a b * euclidU m n) := rfl

theorem valBeta_def (p a b m n : ℕ) :
    valBeta p a b m n = padicValNat p (euclidU a b * euclidV m n) := rfl

private lemma euclidW_mul_euclidU_pos {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : 0 < euclidW a b * euclidU m n :=
  mul_pos (euclidW_pos (Or.inl ha.pos_left)) (euclidU_pos hm.lt)

private lemma euclidU_mul_euclidV_pos {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : 0 < euclidU a b * euclidV m n :=
  mul_pos (euclidU_pos ha.lt) (euclidV_pos hm.pos_left hm.pos_right)

private lemma padicValNat_sq_add_sq_of_lt {p X Y : ℕ} (hp : p.Prime) (hX : X ≠ 0)
    (hlt : padicValNat p X < padicValNat p Y) :
    padicValNat p (X ^ 2 + Y ^ 2) = 2 * padicValNat p X := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def] at hlt ⊢
  have hle : multiplicity p X + 1 ≤ multiplicity p Y := hlt
  obtain ⟨x', hx'⟩ := pow_multiplicity_dvd p X
  obtain ⟨y', hy'⟩ := (pow_dvd_pow p hle).trans (pow_multiplicity_dvd p Y)
  have hpx' : ¬ p ∣ x' := by
    rintro ⟨k, hk⟩
    have hnot : ¬ p ^ (multiplicity p X + 1) ∣ X := pow_succ_multiplicity_not_dvd hX
    exact hnot ⟨k, by rw [pow_succ, mul_assoc]; conv_lhs => rw [hx', hk]⟩
  have hrem_ne : x' ^ 2 + p ^ 2 * y' ^ 2 ≠ 0 := fun h0 ↦
    hpx' ⟨0, by simp [show x' = 0 by nlinarith]⟩
  have hnot_dvd : ¬ p ∣ x' ^ 2 + p ^ 2 * y' ^ 2 := fun hdvd ↦
    hpx' (hp.dvd_of_dvd_pow ((Nat.dvd_add_left ⟨p * y' ^ 2, by ring⟩).mp hdvd))
  have hfact : X ^ 2 + Y ^ 2 = p ^ (2 * multiplicity p X) * (x' ^ 2 + p ^ 2 * y' ^ 2) := by
    conv_lhs => rw [hx', hy']
    simp only [pow_add, pow_one, mul_pow, ← pow_mul]; ring
  rw [hfact, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hrem_ne,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hnot_dvd, add_zero]

/-- If $\alpha_p \ne \beta_p$ for a prime $p$ and a Master-Hit $(a, b, m, n)$, then
$v_p(f_1(a, b, m, n)) = 2 \min(\alpha_p, \beta_p)$ (generalizing the odd-prime case). -/
theorem padicValNat_spaceDiagNormF1_eq_two_mul_min {p a b m n : ℕ} (hp : p.Prime)
    (hmh : IsMasterHit a b m n) (hne : valAlpha p a b m n ≠ valBeta p a b m n) :
    padicValNat p (spaceDiagNormF1 a b m n) =
      2 * min (valAlpha p a b m n) (valBeta p a b m n) := by
  have ha := hmh.euclid_left
  have hm := hmh.euclid_right
  have hX : euclidW a b * euclidU m n ≠ 0 := (euclidW_mul_euclidU_pos ha hm).ne'
  have hY : euclidU a b * euclidV m n ≠ 0 := (euclidU_mul_euclidV_pos ha hm).ne'
  rw [valAlpha_def, valBeta_def] at hne ⊢
  rw [spaceDiagNormF1_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]
    exact padicValNat_sq_add_sq_of_lt hp hX hlt
  · rw [min_eq_right hgt.le, add_comm]
    exact padicValNat_sq_add_sq_of_lt hp hY hgt

/-- Whenever $\alpha_p \ne \beta_p$ for a prime $p$ and a Master-Hit $(a, b, m, n)$, $p$ cannot be
a blocker. -/
theorem not_isBlocker_of_valAlpha_ne_valBeta {p a b m n : ℕ} (hp : p.Prime)
    (hmh : IsMasterHit a b m n) (hne : valAlpha p a b m n ≠ valBeta p a b m n) :
    ¬ IsBlocker a b m n p := by
  intro hblk
  have hval := padicValNat_spaceDiagNormF1_eq_two_mul_min hp hmh hne
  rw [isBlocker_iff, hval] at hblk
  exact (Nat.not_even_iff_odd.mpr hblk.2.2) (even_two_mul _)

/-- If $\alpha_p = \beta_p$ for a prime $p$ and a Master-Hit $(a, b, m, n)$, then
$2 \alpha_p \le v_p(f_1(a, b, m, n))$ (generalizing the odd-prime case). -/
theorem two_mul_le_padicValNat_spaceDiagNormF1 {p a b m n : ℕ} (hp : p.Prime)
    (hmh : IsMasterHit a b m n) (heq : valAlpha p a b m n = valBeta p a b m n) :
    2 * valAlpha p a b m n ≤ padicValNat p (spaceDiagNormF1 a b m n) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha := hmh.euclid_left
  have hm := hmh.euclid_right
  have hf_ne : spaceDiagNormF1 a b m n ≠ 0 := (ha.spaceDiagNormF1_pos hm).ne'
  rw [valAlpha_def, valBeta_def, Nat.padicValNat_def, Nat.padicValNat_def] at heq
  rw [valAlpha_def, Nat.padicValNat_def, Nat.padicValNat_def, ← multiplicity_dvd_iff_le hf_ne,
    spaceDiagNormF1_def]
  set α := multiplicity p (euclidW a b * euclidU m n)
  have hX : p ^ α ∣ euclidW a b * euclidU m n := pow_multiplicity_dvd p _
  have hY : p ^ α ∣ euclidU a b * euclidV m n := by rw [heq]; exact pow_multiplicity_dvd p _
  have hX2 : p ^ (2 * α) ∣ (euclidW a b * euclidU m n) ^ 2 := by
    rw [mul_comm 2 α, pow_mul]; exact pow_dvd_pow_of_dvd hX 2
  have hY2 : p ^ (2 * α) ∣ (euclidU a b * euclidV m n) ^ 2 := by
    rw [mul_comm 2 α, pow_mul]; exact pow_dvd_pow_of_dvd hY 2
  exact dvd_add hX2 hY2

/-- At the prime $2$, $\alpha_2 = 0$ for any two Euclid pairs. -/
theorem valAlpha_two_eq_zero {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    valAlpha 2 a b m n = 0 := by
  rw [valAlpha_def, Nat.padicValNat_def]
  apply multiplicity_eq_zero_of_not_dvd
  have hodd : Odd (euclidW a b * euclidU m n) := (odd_euclidW ha).mul (odd_euclidU hm)
  have hmod := Nat.odd_iff.mp hodd
  omega

/-- At the prime $2$, $1 \le \beta_2$ for any two Euclid pairs, so $\alpha_2 \ne \beta_2$. -/
theorem one_le_valBeta_two {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    1 ≤ valBeta 2 a b m n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [valBeta_def, Nat.padicValNat_def]
  refine one_le_multiplicity_of_dvd (euclidU_mul_euclidV_pos ha hm).ne' ?_
  rcases even_euclidV m n with ⟨k, hk⟩
  exact ⟨euclidU a b * k, by rw [hk]; ring⟩

/-! ### 3. Canonical Decomposition, Conjecture E1, and Blocker Exposure -/

/-- Canonical common factor $g_0(a, b, m, n) = \gcd(W_1 U_2, U_1 V_2)$. -/
def canonicalG0 (a b m n : ℕ) : ℕ :=
  Nat.gcd (euclidW a b * euclidU m n) (euclidU a b * euclidV m n)

/-- First canonical reduced parameter $\xi(a, b, m, n) = (W_1 U_2) / g_0$. -/
def canonicalXi (a b m n : ℕ) : ℕ :=
  (euclidW a b * euclidU m n) / canonicalG0 a b m n

/-- Second canonical reduced parameter $\eta(a, b, m, n) = (U_1 V_2) / g_0$. -/
def canonicalEta (a b m n : ℕ) : ℕ :=
  (euclidU a b * euclidV m n) / canonicalG0 a b m n

theorem canonicalG0_def (a b m n : ℕ) :
    canonicalG0 a b m n = Nat.gcd (euclidW a b * euclidU m n) (euclidU a b * euclidV m n) := rfl

theorem canonicalXi_def (a b m n : ℕ) :
    canonicalXi a b m n = (euclidW a b * euclidU m n) / canonicalG0 a b m n := rfl

theorem canonicalEta_def (a b m n : ℕ) :
    canonicalEta a b m n = (euclidU a b * euclidV m n) / canonicalG0 a b m n := rfl

/-- Product identity $g_0 \xi = W_1 U_2$. -/
theorem canonicalG0_mul_canonicalXi (a b m n : ℕ) :
    canonicalG0 a b m n * canonicalXi a b m n = euclidW a b * euclidU m n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

/-- Product identity $g_0 \eta = U_1 V_2$. -/
theorem canonicalG0_mul_canonicalEta (a b m n : ℕ) :
    canonicalG0 a b m n * canonicalEta a b m n = euclidU a b * euclidV m n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- Positivity of $g_0(a, b, m, n)$ for Euclid pairs $(a, b)$ and $(m, n)$. -/
theorem canonicalG0_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < canonicalG0 a b m n :=
  Nat.gcd_pos_of_pos_left _ (euclidW_mul_euclidU_pos ha hm)

/-- Positivity of $\xi(a, b, m, n)$ for Euclid pairs $(a, b)$ and $(m, n)$. -/
theorem canonicalXi_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < canonicalXi a b m n :=
  Nat.div_pos (Nat.gcd_le_left _ (euclidW_mul_euclidU_pos ha hm)) (canonicalG0_pos ha hm)

/-- Positivity of $\eta(a, b, m, n)$ for Euclid pairs $(a, b)$ and $(m, n)$. -/
theorem canonicalEta_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < canonicalEta a b m n :=
  Nat.div_pos (Nat.gcd_le_right _ (euclidU_mul_euclidV_pos ha hm)) (canonicalG0_pos ha hm)

/-- Canonical reduced parameters $\xi$ and $\eta$ are coprime for any two Euclid pairs. -/
theorem coprime_canonicalXi_canonicalEta {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Nat.Coprime (canonicalXi a b m n) (canonicalEta a b m n) :=
  Nat.coprime_div_gcd_div_gcd (canonicalG0_pos ha hm)

/-- Canonical squareful/squarefree decomposition $f_1(a, b, m, n) = g_0^2 (\xi^2 + \eta^2)$. -/
theorem spaceDiagNormF1_eq_canonical (a b m n : ℕ) :
    spaceDiagNormF1 a b m n =
      canonicalG0 a b m n ^ 2 * (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) := by
  rw [spaceDiagNormF1_def, ← canonicalG0_mul_canonicalXi a b m n,
    ← canonicalG0_mul_canonicalEta a b m n]
  ring

/-- For Euclid pairs $(a, b)$ and $(m, n)$, $g_0(a, b, m, n)$ is odd. -/
theorem odd_canonicalG0 {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Odd (canonicalG0 a b m n) :=
  ((odd_euclidW ha).mul (odd_euclidU hm)).of_dvd_nat (Nat.gcd_dvd_left _ _)

/-- For Euclid pairs $(a, b)$ and $(m, n)$, $\xi^2 + \eta^2$ is odd. -/
theorem odd_canonicalXi_sq_add_canonicalEta_sq {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Odd (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) := by
  have hodd := odd_spaceDiagNormF1 ha hm
  rw [spaceDiagNormF1_eq_canonical] at hodd
  exact hodd.of_dvd_nat (dvd_mul_left _ _)

/-- **Conjecture E1**: for every Master-Hit $(a, b, m, n)$, the coprime sum of squares
$\xi^2 + \eta^2$ is not a perfect square. -/
def CanonicalDecompositionConjecture : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n →
    ¬ IsSquare (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2)

theorem canonicalDecompositionConjecture_def :
    CanonicalDecompositionConjecture =
      (∀ a b m n : ℕ, IsMasterHit a b m n →
        ¬ IsSquare (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2)) :=
  rfl

theorem canonicalDecompositionConjecture_iff :
    CanonicalDecompositionConjecture ↔
      ∀ a b m n : ℕ, IsMasterHit a b m n →
        ¬ IsSquare (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) :=
  Iff.rfl

/-- Non-squareness of $\xi^2 + \eta^2$ is equivalent to $(\xi, \eta)$ never forming the legs of a
natural Pythagorean triple. -/
theorem not_isSquare_canonical_iff_not_pythagorean (a b m n : ℕ) :
    ¬ IsSquare (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) ↔
      ∀ w : ℕ, canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 ≠ w ^ 2 := by
  refine ⟨fun h w hw ↦ h ⟨w, by simpa [sq] using hw⟩, ?_⟩
  rintro h ⟨w, hw⟩
  exact h w (by simpa [sq] using hw)

/-- Equivalence of `CanonicalDecompositionConjecture` with the non-Pythagorean formulation. -/
theorem canonicalDecompositionConjecture_iff_not_pythagorean :
    CanonicalDecompositionConjecture ↔
      ∀ a b m n : ℕ, IsMasterHit a b m n →
        ∀ w : ℕ, canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 ≠ w ^ 2 := by
  simp only [canonicalDecompositionConjecture_iff, not_isSquare_canonical_iff_not_pythagorean]

/-- Additive valuation identity $v_p(f_1) = 2 v_p(g_0) + v_p(\xi^2 + \eta^2)$ for every prime
$p$ and Euclid pairs $(a, b)$ and $(m, n)$. -/
theorem padicValNat_spaceDiagNormF1_eq_two_mul_add {a b m n p : ℕ} (hp : p.Prime)
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    padicValNat p (spaceDiagNormF1 a b m n) =
      2 * padicValNat p (canonicalG0 a b m n) +
        padicValNat p (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hg_ne : canonicalG0 a b m n ^ 2 ≠ 0 := pow_ne_zero 2 (canonicalG0_pos ha hm).ne'
  have hs_ne : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 ≠ 0 := by
    have hxi := canonicalXi_pos ha hm
    positivity
  rw [spaceDiagNormF1_eq_canonical, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul hg_ne hs_ne, Nat.multiplicity_pow]

/-- A rational prime $p$ is a blocker of $(a, b, m, n)$ if and only if $p$ divides
$\xi^2 + \eta^2$ to an odd power. -/
theorem isBlocker_iff_odd_padicValNat_canonical {a b m n p : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    IsBlocker a b m n p ↔
      p.Prime ∧ Odd (padicValNat p (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2)) := by
  rw [isBlocker_iff]
  constructor
  · rintro ⟨hp, _, hodd⟩
    rw [padicValNat_spaceDiagNormF1_eq_two_mul_add hp ha hm, Nat.odd_iff] at hodd
    exact ⟨hp, Nat.odd_iff.mpr (by omega)⟩
  · rintro ⟨hp, hodd⟩
    have hodd_f1 : Odd (padicValNat p (spaceDiagNormF1 a b m n)) := by
      rw [padicValNat_spaceDiagNormF1_eq_two_mul_add hp ha hm, Nat.odd_iff]
      have h1 := Nat.odd_iff.mp hodd
      omega
    have hne0 : padicValNat p (spaceDiagNormF1 a b m n) ≠ 0 := by
      intro h0; rw [h0] at hodd_f1; exact Nat.not_odd_zero hodd_f1
    rw [Nat.padicValNat_def] at hne0
    exact ⟨hp, Nat.multiplicity_dvd_of_ne_zero hne0, hodd_f1⟩

/-- For Euclid pairs $(a, b)$ and $(m, n)$, $f_1(a, b, m, n)$ is a square if and only if
$\xi^2 + \eta^2$ is a square. -/
theorem isSquare_spaceDiagNormF1_iff_isSquare_canonical {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    IsSquare (spaceDiagNormF1 a b m n) ↔
      IsSquare (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) := by
  constructor
  · rintro ⟨r, hr⟩
    rw [spaceDiagNormF1_eq_canonical, ← sq] at hr
    have hdvd : canonicalG0 a b m n ^ 2 ∣ r ^ 2 := ⟨_, hr.symm⟩
    obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd
    refine ⟨w, ?_⟩
    rw [hw] at hr
    have hg0 : canonicalG0 a b m n ^ 2 ≠ 0 := pow_ne_zero 2 (canonicalG0_pos ha hm).ne'
    exact mul_left_cancel₀ hg0 (by rw [hr]; ring)
  · rintro ⟨w, hw⟩
    refine ⟨canonicalG0 a b m n * w, ?_⟩
    rw [spaceDiagNormF1_eq_canonical, hw]
    ring

/-- Conjecture E1 implies the basis blocker conjecture. -/
theorem basisBlockerConjecture_of_canonicalDecompositionConjecture
    (h : CanonicalDecompositionConjecture) : BasisBlockerConjecture := by
  intro a b m n hmh
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty, ← isSquare_spaceDiagNormF1_iff_blockerSet_empty,
    isSquare_spaceDiagNormF1_iff_isSquare_canonical hmh.euclid_left hmh.euclid_right] at hnot
  exact h a b m n hmh hnot

/-- Equivalence of `BasisBlockerConjecture` and `CanonicalDecompositionConjecture`. -/
theorem basisBlockerConjecture_iff_canonicalDecompositionConjecture :
    BasisBlockerConjecture ↔ CanonicalDecompositionConjecture := by
  refine ⟨fun h a b m n hmh hsq ↦ ?_, basisBlockerConjecture_of_canonicalDecompositionConjecture⟩
  exact not_isSquare_spaceDiagNormF1_of_basisBlockerConjecture h hmh
    ((isSquare_spaceDiagNormF1_iff_isSquare_canonical hmh.euclid_left hmh.euclid_right).mpr hsq)

/-- Conditional non-existence of perfect cuboids among Master-Hits under Conjecture E1. -/
theorem not_isPerfectCuboid_of_canonicalDecompositionConjecture
    (h : CanonicalDecompositionConjecture) {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    ¬ IsPerfectCuboid (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
      (masterEdgeZ a b m n : ℤ) :=
  not_isPerfectCuboid_of_basisBlockerConjecture
    (basisBlockerConjecture_of_canonicalDecompositionConjecture h) hmh

/-- The product $\mathrm{rf}(a, b, m, n) = \prod_{\ell \in \mathrm{Blk}(a, b, m, n)} \ell$ of
all blocker primes of $(a, b, m, n)$. -/
def blockerProdRf (a b m n : ℕ) : ℕ :=
  ∏ ℓ ∈ blockerSet a b m n, ℓ

theorem blockerProdRf_def (a b m n : ℕ) :
    blockerProdRf a b m n = ∏ ℓ ∈ blockerSet a b m n, ℓ := rfl

/-- Positivity of `blockerProdRf a b m n`. -/
theorem blockerProdRf_pos (a b m n : ℕ) : 0 < blockerProdRf a b m n := by
  rw [blockerProdRf_def]
  exact Finset.prod_pos fun ℓ hℓ ↦ (mem_blockerSet_iff.mp hℓ).1.pos

private lemma squarefree_finset_prod_primes :
    ∀ s : Finset ℕ, (∀ ℓ ∈ s, ℓ.Prime) → Squarefree (∏ ℓ ∈ s, ℓ) := by
  intro s
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p t hp ih =>
    intro hprimes
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprimes p (Finset.mem_insert_self p t)
    have ht_primes : ∀ q ∈ t, q.Prime := fun q hq ↦ hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun heq ↦ hp (heq ▸ hq)
      exact (Nat.coprime_primes hp_prime (ht_primes q hq)).mpr hne
    exact Nat.squarefree_mul hcop |>.mpr ⟨hp_prime.squarefree, ih ht_primes⟩

/-- The blocker product `blockerProdRf a b m n` is squarefree. -/
theorem squarefree_blockerProdRf (a b m n : ℕ) : Squarefree (blockerProdRf a b m n) := by
  rw [blockerProdRf_def]
  exact squarefree_finset_prod_primes (blockerSet a b m n) fun ℓ hℓ ↦
    (mem_blockerSet_iff.mp hℓ).1

private lemma padicValNat_finset_prod_primes {p : ℕ} (hp : p.Prime) :
    ∀ s : Finset ℕ, (∀ ℓ ∈ s, ℓ.Prime) →
      padicValNat p (∏ ℓ ∈ s, ℓ) = if p ∈ s then 1 else 0 := by
  intro s
  classical
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert q t hq ih =>
    intro hprimes
    have hq_prime := hprimes q (Finset.mem_insert_self q t)
    have ht_primes : ∀ r ∈ t, r.Prime := fun r hr ↦ hprimes r (Finset.mem_insert_of_mem hr)
    have ht_ne : (∏ r ∈ t, r) ≠ 0 := (Finset.prod_pos fun r hr ↦ (ht_primes r hr).pos).ne'
    rw [Finset.prod_insert hq, Nat.multiplicity_mul hq_prime.ne_zero ht_ne, ih ht_primes]
    by_cases hpq : p = q
    · subst hpq; simp [hq, Nat.Prime.multiplicity_self]
    · have : Fact q.Prime := ⟨hq_prime⟩
      simp [Finset.mem_insert, hpq, multiplicity_primes hpq]

/-- For a prime $p \in \mathrm{Blk}(a, b, m, n)$, $v_p(\mathrm{rf}) = 1$. -/
theorem padicValNat_blockerProdRf_of_mem {a b m n p : ℕ} (hmem : p ∈ blockerSet a b m n) :
    padicValNat p (blockerProdRf a b m n) = 1 := by
  have hp := (mem_blockerSet_iff.mp hmem).1
  rw [blockerProdRf_def, padicValNat_finset_prod_primes hp _ fun _ hℓ ↦
    (mem_blockerSet_iff.mp hℓ).1]
  simp [hmem]

/-- For a prime $p \notin \mathrm{Blk}(a, b, m, n)$, $v_p(\mathrm{rf}) = 0$. -/
theorem padicValNat_blockerProdRf_of_notMem {a b m n p : ℕ} (hp : p.Prime)
    (hnmem : p ∉ blockerSet a b m n) :
    padicValNat p (blockerProdRf a b m n) = 0 := by
  rw [blockerProdRf_def, padicValNat_finset_prod_primes hp _ fun _ hℓ ↦
    (mem_blockerSet_iff.mp hℓ).1]
  simp [hnmem]

private lemma finset_prod_primes_dvd_of_forall_dvd {n : ℕ} :
    ∀ s : Finset ℕ, (∀ ℓ ∈ s, ℓ.Prime ∧ ℓ ∣ n) → (∏ ℓ ∈ s, ℓ) ∣ n := by
  intro s; classical
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert p t hp ih =>
    intro h
    have hp1 := h p (Finset.mem_insert_self p t)
    have ht1 : ∀ q ∈ t, q.Prime ∧ q ∣ n := fun q hq ↦ h q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp1.1 (ht1 q hq).1).mpr fun heq ↦ hp (heq ▸ hq)
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hp1.2 (ih ht1)

/-- If every blocker of a Master-Hit $(a, b, m, n)$ has $f_1$-valuation equal to $1$, then
$f_1(a, b, m, n) = \mathrm{rf} \cdot h^2$ for some $h \in \mathbb{N}$. -/
theorem exists_spaceDiagNormF1_eq_blockerProdRf_mul_sq {a b m n : ℕ} (hmh : IsMasterHit a b m n)
    (hval : ∀ ℓ ∈ blockerSet a b m n, padicValNat ℓ (spaceDiagNormF1 a b m n) = 1) :
    ∃ h : ℕ, spaceDiagNormF1 a b m n = blockerProdRf a b m n * h ^ 2 := by
  have hf_pos := hmh.euclid_left.spaceDiagNormF1_pos hmh.euclid_right
  have hdvd : blockerProdRf a b m n ∣ spaceDiagNormF1 a b m n := by
    rw [blockerProdRf_def]
    exact finset_prod_primes_dvd_of_forall_dvd _ fun ℓ hℓ ↦
      ⟨(mem_blockerSet_iff.mp hℓ).1, (mem_blockerSet_iff.mp hℓ).2.1⟩
  set q := spaceDiagNormF1 a b m n / blockerProdRf a b m n
  have hmul_q : blockerProdRf a b m n * q = spaceDiagNormF1 a b m n := Nat.mul_div_cancel' hdvd
  have hq_ne : q ≠ 0 := fun h0 ↦ hf_pos.ne' (by simpa [h0] using hmul_q.symm)
  have hsq : IsSquare q := by
    rw [Nat.isSquare_iff_even_factorization]
    intro p hp; have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def q hp, ← Nat.padicValNat_def]
    have hq_val : padicValNat p q =
        padicValNat p (spaceDiagNormF1 a b m n) - padicValNat p (blockerProdRf a b m n) := by
      simp only [Nat.padicValNat_def]; exact Nat.multiplicity_div_of_dvd hdvd
    rw [hq_val]
    by_cases hmem : p ∈ blockerSet a b m n
    · rw [hval p hmem, padicValNat_blockerProdRf_of_mem hmem, Nat.sub_self]; exact Even.zero
    · rw [padicValNat_blockerProdRf_of_notMem hp hmem, Nat.sub_zero]
      rw [mem_blockerSet_iff, isBlocker_iff] at hmem
      by_cases hpdvd : p ∣ spaceDiagNormF1 a b m n
      · exact Nat.not_odd_iff_even.mp fun hodd ↦ hmem ⟨hp, hpdvd, hodd⟩
      · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hpdvd]; exact Even.zero
  obtain ⟨h, hh⟩ := hsq
  exact ⟨h, by rw [← hmul_q, hh, sq]⟩

/-- Whenever $f_1(a, b, m, n) = \mathrm{rf} \cdot h^2$ for a Master-Hit $(a, b, m, n)$, there exists
$k \ge 1$ such that $h = k \cdot g_0$ and $\xi^2 + \eta^2 = k^2 \cdot \mathrm{rf}$. -/
theorem exists_mul_canonicalG0_of_eq_blockerProdRf_mul_sq {a b m n h : ℕ}
    (hmh : IsMasterHit a b m n)
    (hh : spaceDiagNormF1 a b m n = blockerProdRf a b m n * h ^ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ h = k * canonicalG0 a b m n ∧
      canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 = k ^ 2 * blockerProdRf a b m n := by
  have ha := hmh.euclid_left
  have hm := hmh.euclid_right
  have hf_pos := ha.spaceDiagNormF1_pos hm
  have hg_pos := canonicalG0_pos ha hm
  have hs_pos : 0 < canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 := by
    have hxi := canonicalXi_pos ha hm; positivity
  have hrf_pos := blockerProdRf_pos a b m n
  have hh_pos : 0 < h := by
    by_contra h0
    have h0' : h = 0 := by omega
    rw [h0', zero_pow two_ne_zero, mul_zero] at hh
    exact hf_pos.ne' hh
  have heq : canonicalG0 a b m n ^ 2 * (canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2) =
      blockerProdRf a b m n * h ^ 2 := by rw [← spaceDiagNormF1_eq_canonical, hh]
  have hdvd : canonicalG0 a b m n ∣ h := by
    rw [← Nat.factorization_le_iff_dvd hg_pos.ne' hh_pos.ne']
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      have hrf_le : padicValNat p (blockerProdRf a b m n) ≤ 1 := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
        exact (Nat.squarefree_iff_factorization_le_one hrf_pos.ne').mp
          (squarefree_blockerProdRf a b m n) p
      have hval_eq := congrArg (padicValNat p) heq
      simp only [Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero 2 hg_pos.ne') hs_pos.ne',
        Nat.multiplicity_mul hrf_pos.ne' (pow_ne_zero 2 hh_pos.ne'), Nat.multiplicity_pow]
        at hval_eq
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      rw [Nat.padicValNat_def] at hrf_le
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hdvd with ⟨k, rfl⟩
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hh_pos
  exact ⟨k, hk_pos, mul_comm _ _, mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne') (by
    linear_combination heq)⟩

/-! ### 4. Gaussian GCD Formulas and Disjointness -/

/-- Plus-sign Gaussian GCD expression $\gcd(am + bn, an + bm)$. -/
def gaussianGcdPlus (a b m n : ℕ) : ℕ :=
  Nat.gcd (a * m + b * n) (a * n + b * m)

/-- Minus-sign Gaussian GCD expression $\gcd(|am - bn|, |an - bm|)$. -/
def gaussianGcdMinus (a b m n : ℕ) : ℕ :=
  Nat.gcd (Int.natAbs ((a : ℤ) * m - (b : ℤ) * n)) (Int.natAbs ((a : ℤ) * n - (b : ℤ) * m))

theorem gaussianGcdPlus_def (a b m n : ℕ) :
    gaussianGcdPlus a b m n = Nat.gcd (a * m + b * n) (a * n + b * m) := rfl

theorem gaussianGcdMinus_def (a b m n : ℕ) :
    gaussianGcdMinus a b m n =
      Nat.gcd (Int.natAbs ((a : ℤ) * m - (b : ℤ) * n))
        (Int.natAbs ((a : ℤ) * n - (b : ℤ) * m)) := rfl

/-- Exact product factorization of $f_1(a, b, m, n)$ in $\mathbb{Z}$ exposing both Gaussian
norms $(am + bn)^2 + (an + bm)^2$ and $(am - bn)^2 + (an - bm)^2$. -/
theorem spaceDiagNormF1_coe_eq_gaussian_mul {a b m n : ℕ} (hab : b ≤ a) (hmn : n ≤ m) :
    (spaceDiagNormF1 a b m n : ℤ) =
      (((a : ℤ) * m + b * n) ^ 2 + ((a : ℤ) * n + b * m) ^ 2) *
        (((a : ℤ) * m - b * n) ^ 2 + ((a : ℤ) * n - b * m) ^ 2) := by
  rw [spaceDiagNormF1_def]
  push_cast
  rw [euclidU_coe_of_le hab, euclidU_coe_of_le hmn, euclidV_coe, euclidW_coe]
  ring

/-- Universal divisibility $\gcd(am + bn, an + bm)^2 \mid f_1(a, b, m, n)$ for Euclid pairs. -/
theorem gaussianGcdPlus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    gaussianGcdPlus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_pow,
    spaceDiagNormF1_coe_eq_gaussian_mul ha.lt.le hm.lt.le]
  have hd1 : (gaussianGcdPlus a b m n : ℤ) ∣ (a : ℤ) * m + b * n := by
    exact_mod_cast Nat.gcd_dvd_left (a * m + b * n) (a * n + b * m)
  have hd2 : (gaussianGcdPlus a b m n : ℤ) ∣ (a : ℤ) * n + b * m := by
    exact_mod_cast Nat.gcd_dvd_right (a * m + b * n) (a * n + b * m)
  exact dvd_mul_of_dvd_left (dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd hd2 2)) _

/-- Universal divisibility $\gcd(|am - bn|, |an - bm|)^2 \mid f_1(a, b, m, n)$ for Euclid pairs. -/
theorem gaussianGcdMinus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    gaussianGcdMinus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_pow,
    spaceDiagNormF1_coe_eq_gaussian_mul ha.lt.le hm.lt.le]
  have hd1 : (gaussianGcdMinus a b m n : ℤ) ∣ (a : ℤ) * m - b * n :=
    Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hd2 : (gaussianGcdMinus a b m n : ℤ) ∣ (a : ℤ) * n - b * m :=
    Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  exact dvd_mul_of_dvd_right (dvd_add (pow_dvd_pow_of_dvd hd1 2) (pow_dvd_pow_of_dvd hd2 2)) _

private lemma odd_of_euclid_parity_diff {a b m n : ℕ}
    (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    ((a * m + b * n) + (a * n + b * m)) % 2 = 1 ∧
      (((a : ℤ) * m - b * n) - ((a : ℤ) * n - b * m)) % 2 = 1 := by
  have h1 := Nat.odd_iff.mp ha.odd_add
  have h2 := Nat.odd_iff.mp hm.odd_add
  constructor
  · rw [show (a * m + b * n) + (a * n + b * m) = (a + b) * (m + n) by ring, Nat.mul_mod, h1, h2]
  · have hsubZ : ((m : ℤ) - n) % 2 = 1 := by
      rw [← Int.ofNat_sub hm.lt.le]; exact_mod_cast hm.sub_mod_two
    have haddZ : ((a : ℤ) + b) % 2 = 1 := by exact_mod_cast h1
    rw [show ((a : ℤ) * m - b * n) - ((a : ℤ) * n - b * m) = ((a : ℤ) + b) * ((m : ℤ) - n)
      by ring, Int.mul_emod, haddZ, hsubZ]
    norm_num

/-- For Euclid pairs $(a, b)$ and $(m, n)$, `gaussianGcdPlus a b m n` is odd. -/
theorem odd_gaussianGcdPlus {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Odd (gaussianGcdPlus a b m n) := by
  rw [Nat.odd_iff]
  have hsum := (odd_of_euclid_parity_diff ha hm).1
  by_contra hne
  have heven : 2 ∣ gaussianGcdPlus a b m n := by omega
  have h12 := dvd_add (heven.trans (Nat.gcd_dvd_left _ _)) (heven.trans (Nat.gcd_dvd_right _ _))
  omega

/-- For Euclid pairs $(a, b)$ and $(m, n)$, `gaussianGcdMinus a b m n` is odd. -/
theorem odd_gaussianGcdMinus {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    Odd (gaussianGcdMinus a b m n) := by
  rw [Nat.odd_iff]
  have hdiff := (odd_of_euclid_parity_diff ha hm).2
  by_contra hne
  have heven : (2 : ℤ) ∣ (gaussianGcdMinus a b m n : ℤ) := by
    exact_mod_cast (by omega : 2 ∣ gaussianGcdMinus a b m n)
  have h12 := dvd_sub
    (heven.trans (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))))
    (heven.trans (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))))
  omega

/-- **Disjointness of the Gaussian GCDs**: for any Master-Hit $(a, b, m, n)$, the two Gaussian GCD
factors `gaussianGcdPlus a b m n` and `gaussianGcdMinus a b m n` are coprime. -/
theorem coprime_gaussianGcdPlus_gaussianGcdMinus {a b m n : ℕ} (hmh : IsMasterHit a b m n) :
    Nat.Coprime (gaussianGcdPlus a b m n) (gaussianGcdMinus a b m n) := by
  have ha := hmh.euclid_left
  have hm := hmh.euclid_right
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
  have hgp : p ∣ gaussianGcdPlus a b m n := hpg.trans (Nat.gcd_dvd_left _ _)
  have hgm : p ∣ gaussianGcdMinus a b m n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hodd := Nat.odd_iff.mp (odd_gaussianGcdPlus ha hm)
    omega
  have hp_oddZ : IsCoprime (p : ℤ) 2 := by
    exact_mod_cast (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hA : (p : ℤ) ∣ (a : ℤ) * m + b * n := by
    exact_mod_cast hgp.trans (Nat.gcd_dvd_left _ _)
  have hB : (p : ℤ) ∣ (a : ℤ) * n + b * m := by
    exact_mod_cast hgp.trans (Nat.gcd_dvd_right _ _)
  have hC : (p : ℤ) ∣ (a : ℤ) * m - b * n :=
    Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (hgm.trans (Nat.gcd_dvd_left _ _)))
  have hD : (p : ℤ) ∣ (a : ℤ) * n - b * m :=
    Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (hgm.trans (Nat.gcd_dvd_right _ _)))
  have mul2 : ∀ x y u : ℤ, (p : ℤ) ∣ x → (p : ℤ) ∣ y → x + y = 2 * u → p ∣ u.natAbs :=
    fun _ _ u hx hy heq ↦ Int.natCast_dvd.mp (hp_oddZ.dvd_of_dvd_mul_left
      (by simpa [heq] using dvd_add hx hy))
  have sub2 : ∀ x y u : ℤ, (p : ℤ) ∣ x → (p : ℤ) ∣ y → x - y = 2 * u → p ∣ u.natAbs :=
    fun _ _ u hx hy heq ↦ Int.natCast_dvd.mp (hp_oddZ.dvd_of_dvd_mul_left
      (by simpa [heq] using dvd_sub hx hy))
  have ham : p ∣ a * m := by
    simpa [Int.natAbs_mul] using mul2 _ _ ((a : ℤ) * m) hA hC (by ring)
  have hbn : p ∣ b * n := by
    simpa [Int.natAbs_mul] using sub2 _ _ ((b : ℤ) * n) hA hC (by ring)
  have han : p ∣ a * n := by
    simpa [Int.natAbs_mul] using mul2 _ _ ((a : ℤ) * n) hB hD (by ring)
  have hbm : p ∣ b * m := by
    simpa [Int.natAbs_mul] using sub2 _ _ ((b : ℤ) * m) hB hD (by ring)
  have hpa : p ∣ a := by
    have hd := Nat.dvd_gcd ham han
    rwa [Nat.gcd_mul_left, hm.coprime.gcd_eq_one, mul_one] at hd
  have hpb : p ∣ b := by
    have hd := Nat.dvd_gcd hbm hbn
    rwa [Nat.gcd_mul_left, hm.coprime.gcd_eq_one, mul_one] at hd
  have hp1 : p ∣ 1 := by
    have hd := Nat.dvd_gcd hpa hpb
    rwa [ha.coprime.gcd_eq_one] at hd
  exact hp.not_dvd_one hp1

/-- No prime $\ell$ can divide both `gaussianGcdPlus a b m n` and `gaussianGcdMinus a b m n` for a
Master-Hit $(a, b, m, n)$. -/
theorem not_dvd_both_gaussianGcd {a b m n ℓ : ℕ} (hmh : IsMasterHit a b m n) (hℓ : ℓ.Prime) :
    ¬ (ℓ ∣ gaussianGcdPlus a b m n ∧ ℓ ∣ gaussianGcdMinus a b m n) := by
  rintro ⟨h1, h2⟩
  exact hℓ.not_dvd_one ((coprime_gaussianGcdPlus_gaussianGcdMinus hmh).gcd_eq_one ▸
    Nat.dvd_gcd h1 h2)

/-! ### 5. Explicit Counterexamples and Exceptional Single-Blocker Tuples -/

private def powMod4 (fuel a e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % m
  | fuel + 1 =>
    if e = 0 then acc % m
    else
      let acc1 := if e % 2 = 0 then acc else (acc * a) % m
      let a2 := (a * a) % m
      let acc2 := if (e / 2) % 2 = 0 then acc1 else (acc1 * a2) % m
      powMod4 fuel ((a2 * a2) % m) (e / 4) m acc2

private lemma powMod4_step_modEq (a e m acc : ℕ) :
    (if (e / 2) % 2 = 0 then (if e % 2 = 0 then acc else (acc * a) % m)
      else ((if e % 2 = 0 then acc else (acc * a) % m) * ((a * a) % m)) % m) *
      (((a * a) % m * ((a * a) % m)) % m) ^ (e / 4) ≡ acc * a ^ e [MOD m] := by
  have he : e = e % 2 + 2 * ((e / 2) % 2) + 4 * (e / 4) := by omega
  have h1 : (if e % 2 = 0 then acc else (acc * a) % m) ≡ acc * a ^ (e % 2) [MOD m] := by
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h, Nat.ModEq]
  have h2 : (if (e / 2) % 2 = 0 then (if e % 2 = 0 then acc else (acc * a) % m)
      else ((if e % 2 = 0 then acc else (acc * a) % m) * ((a * a) % m)) % m) ≡
      acc * a ^ (e % 2) * a ^ (2 * ((e / 2) % 2)) [MOD m] := by
    rcases Nat.mod_two_eq_zero_or_one (e / 2) with h | h
    · simpa [h] using h1
    · simp only [h, one_ne_zero, ↓reduceIte, mul_one, pow_two]
      exact (Nat.mod_modEq _ m).trans (h1.mul (Nat.mod_modEq (a * a) m))
  have h4 : (((a * a) % m * ((a * a) % m)) % m) ^ (e / 4) ≡ a ^ (4 * (e / 4)) [MOD m] := by
    have hsq := (Nat.mod_modEq (a * a) m).mul (Nat.mod_modEq (a * a) m)
    have h4' : ((a * a) % m * ((a * a) % m)) % m ≡ a ^ 4 [MOD m] :=
      (Nat.mod_modEq _ m).trans (by simpa [show a * a * (a * a) = a ^ 4 by ring] using hsq)
    simpa [pow_mul] using h4'.pow (e / 4)
  simpa [← pow_add, ← he, mul_assoc] using h2.mul h4

private lemma powMod4_eq :
    ∀ fuel a e m acc : ℕ, e < 4 ^ fuel → powMod4 fuel a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powMod4]
  | fuel + 1, a, e, m, acc, he => by
    by_cases he0 : e = 0
    · subst he0; simp [powMod4]
    · simp only [powMod4, he0, ↓reduceIte]
      have hlt : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      rw [powMod4_eq fuel _ (e / 4) m _ hlt]
      exact powMod4_step_modEq a e m acc

private lemma zmod_pow_eq_one_of_powMod4 {p a e : ℕ} (hp : 1 < p) (he : e < 4 ^ 25)
    (hcert : powMod4 25 a e p 1 = 1) : (a : ZMod p) ^ e = 1 := by
  have : NeZero p := ⟨by omega⟩
  apply ZMod.val_injective
  have h1 : (1 : ZMod p).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  rw [← Nat.cast_pow, ZMod.val_natCast, h1, ← one_mul (a ^ e), ← powMod4_eq 25 a e p 1 he, hcert]

private lemma zmod_pow_ne_one_of_powMod4 {p a e : ℕ} (hp : 1 < p) (he : e < 4 ^ 25)
    (hcert : powMod4 25 a e p 1 ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro h; apply hcert
  have hv := congrArg ZMod.val h
  have h1 : (1 : ZMod p).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  rw [← Nat.cast_pow, ZMod.val_natCast, h1] at hv
  rw [powMod4_eq 25 a e p 1 he, one_mul]
  exact hv

private def prodPowList (fac : List (ℕ × ℕ)) : ℕ :=
  (fac.map fun x ↦ x.1 ^ x.2).prod

private lemma dvd_prodPowList_mem {q : ℕ} (hq : q.Prime) :
    ∀ {fac : List (ℕ × ℕ)}, (∀ x ∈ fac, x.1.Prime) → q ∣ prodPowList fac → q ∈ fac.map Prod.fst
  | [], _, hdvd => by
    simp only [prodPowList, List.map_nil, List.prod_nil] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)
  | x :: xs, hprimes, hdvd => by
    simp only [prodPowList, List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hx | hxs
    · have hxq : q = x.1 :=
        (Nat.prime_dvd_prime_iff_eq hq (hprimes x (by simp))).mp (hq.dvd_of_dvd_pow hx)
      simp [hxq]
    · have ih := dvd_prodPowList_mem hq (fun y hy ↦ hprimes y (by simp [hy])) hxs
      simp [ih]

private lemma prime_of_lucas_cert {p a : ℕ} {fac : List (ℕ × ℕ)} (hp1 : 1 < p)
    (hlt : p - 1 < 4 ^ 25) (hprod : prodPowList fac = p - 1) (hprimes : ∀ x ∈ fac, x.1.Prime)
    (hfull : powMod4 25 a (p - 1) p 1 = 1)
    (hsub : fac.all (fun x ↦ powMod4 25 a ((p - 1) / x.1) p 1 != 1) = true) : p.Prime := by
  refine lucas_primality p (a : ZMod p) (zmod_pow_eq_one_of_powMod4 hp1 hlt hfull) ?_
  intro q hq hqd
  rw [← hprod] at hqd
  have hq_mem := dvd_prodPowList_mem hq hprimes hqd
  rw [List.mem_map] at hq_mem
  obtain ⟨x, hx_mem, rfl⟩ := hq_mem
  have hdiv_lt : (p - 1) / x.1 < 4 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  rw [List.all_eq_true] at hsub
  exact zmod_pow_ne_one_of_powMod4 hp1 hdiv_lt (bne_iff_ne.mp (hsub x hx_mem))

private lemma prime_of_lucas_chain {p a big : ℕ} {small : List (ℕ × ℕ)} (hp1 : 1 < p)
    (hlt : p - 1 < 4 ^ 25) (hprod : prodPowList (small ++ [(big, 1)]) = p - 1)
    (hsmall : ∀ x ∈ small, x.1.Prime) (hbig : big.Prime)
    (hfull : powMod4 25 a (p - 1) p 1 = 1)
    (hsub : (small ++ [(big, 1)]).all
      (fun x ↦ powMod4 25 a ((p - 1) / x.1) p 1 != 1) = true) :
    p.Prime := by
  refine prime_of_lucas_cert hp1 hlt hprod ?_ hfull hsub
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hs | rfl
  · exact hsmall x hs
  · exact hbig

private lemma prime_259801 : Nat.Prime 259801 :=
  prime_of_lucas_chain (a := 7) (small := [(2, 3), (3, 1), (5, 2)]) (big := 433)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl) <;> norm_num)
    (by norm_num) rfl (by decide)

private lemma prime_46341301 : Nat.Prime 46341301 :=
  prime_of_lucas_chain (a := 2) (small := [(2, 2), (3, 1), (5, 2), (113, 1)]) (big := 1367)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)
    (by norm_num) rfl (by decide)

private lemma prime_278047807 : Nat.Prime 278047807 :=
  prime_of_lucas_chain (a := 6) (small := [(2, 1), (3, 1)]) (big := 46341301)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> norm_num)
    prime_46341301 rfl (by decide)

private lemma prime_1167800789401 : Nat.Prime 1167800789401 :=
  prime_of_lucas_chain (a := 17) (small := [(2, 3), (3, 1), (5, 2), (7, 1)]) (big := 278047807)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)
    prime_278047807 rfl (by decide)

private lemma prime_255709 : Nat.Prime 255709 :=
  prime_of_lucas_chain (a := 6) (small := [(2, 2), (3, 2)]) (big := 7103)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> norm_num)
    (by norm_num) rfl (by decide)

private lemma prime_17337223625401 : Nat.Prime 17337223625401 :=
  prime_of_lucas_chain (a := 29) (small := [(2, 3), (3, 2), (5, 2), (7, 1), (5381, 1)])
    (big := 255709) (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    prime_255709 rfl (by decide)

private lemma prime_476513 : Nat.Prime 476513 :=
  prime_of_lucas_chain (a := 3) (small := [(2, 5)]) (big := 14891)
    (by decide) (by decide) rfl
    (by simp only [List.mem_singleton]; rintro _ rfl; norm_num)
    (by norm_num) rfl (by decide)

private lemma prime_148672057 : Nat.Prime 148672057 :=
  prime_of_lucas_chain (a := 11) (small := [(2, 3), (3, 1), (13, 1)]) (big := 476513)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl) <;> norm_num)
    prime_476513 rfl (by decide)

private lemma prime_892032343 : Nat.Prime 892032343 :=
  prime_of_lucas_chain (a := 3) (small := [(2, 1), (3, 1)]) (big := 148672057)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> norm_num)
    prime_148672057 rfl (by decide)

private lemma prime_8006882310769 : Nat.Prime 8006882310769 :=
  prime_of_lucas_chain (a := 7) (small := [(2, 4), (3, 1), (11, 1), (17, 1)]) (big := 892032343)
    (by decide) (by decide) rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)
    prime_892032343 rfl (by decide)

private lemma prodPowList_ne_zero :
    ∀ {fac : List (ℕ × ℕ)}, (∀ x ∈ fac, x.1.Prime ∧ 0 < x.2) → prodPowList fac ≠ 0
  | [], _ => by simp [prodPowList]
  | x :: xs, h => by
    simp only [prodPowList, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    exact mul_ne_zero (pow_ne_zero x.2 hx.1.ne_zero)
      (prodPowList_ne_zero fun y hy ↦ h y (by simp [hy]))

private lemma dvd_prodPowList_iff {p : ℕ} (hp : p.Prime) :
    ∀ {fac : List (ℕ × ℕ)}, (∀ x ∈ fac, x.1.Prime ∧ 0 < x.2) →
      (p ∣ prodPowList fac ↔ p ∈ fac.map Prod.fst)
  | [], _ => by simp [prodPowList, hp.not_dvd_one]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, y.1.Prime ∧ 0 < y.2 := fun y hy ↦ h y (by simp [hy])
    have ih := dvd_prodPowList_iff hp hxs
    rw [prodPowList, List.map_cons, List.prod_cons]
    change p ∣ x.1 ^ x.2 * prodPowList xs ↔ p ∈ x.1 :: xs.map Prod.fst
    rw [hp.dvd_mul, ih, List.mem_cons]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hx.1).mp (hp.dvd_of_dvd_pow h1))
      · exact Or.inr h2
    · rintro (hp_eq | h2)
      · exact Or.inl (hp_eq ▸ dvd_pow_self x.1 hx.2.ne')
      · exact Or.inr h2

private lemma padicValNat_prodPowList_mem :
    ∀ {fac : List (ℕ × ℕ)}, (∀ x ∈ fac, x.1.Prime ∧ 0 < x.2) → (fac.map Prod.fst).Nodup →
      ∀ x ∈ fac, padicValNat x.1 (prodPowList fac) = x.2
  | [], _, _, _, hx => by simp at hx
  | y :: ys, h, hnodup, x, hx => by
    have hy := h y (by simp)
    have hys : ∀ z ∈ ys, z.1.Prime ∧ 0 < z.2 := fun z hz ↦ h z (by simp [hz])
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hys_ne : prodPowList ys ≠ 0 := prodPowList_ne_zero hys
    have hy_ne : y.1 ^ y.2 ≠ 0 := pow_ne_zero y.2 hy.1.ne_zero
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · have : Fact x.1.Prime := ⟨hy.1⟩
      have hnot_dvd : ¬ x.1 ∣ prodPowList ys :=
        (dvd_prodPowList_iff hy.1 hys).not.mpr hnodup.1
      rw [prodPowList, List.map_cons, List.prod_cons, Nat.padicValNat_def]
      change multiplicity x.1 (x.1 ^ x.2 * prodPowList ys) = x.2
      rw [Nat.multiplicity_mul hy_ne hys_ne, Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd hnot_dvd, add_zero]
    · have hx' := h x (by simp [hmem])
      have : Fact x.1.Prime := ⟨hx'.1⟩
      have hne : x.1 ≠ y.1 := fun heq ↦
        hnodup.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
      have hnot_dvd : ¬ x.1 ∣ y.1 ^ y.2 := fun hdvd ↦
        hne ((Nat.prime_dvd_prime_iff_eq hx'.1 hy.1).mp (hx'.1.dvd_of_dvd_pow hdvd))
      rw [prodPowList, List.map_cons, List.prod_cons, Nat.padicValNat_def]
      change multiplicity x.1 (y.1 ^ y.2 * prodPowList ys) = x.2
      rw [Nat.multiplicity_mul hy_ne hys_ne, multiplicity_eq_zero_of_not_dvd hnot_dvd, zero_add,
        ← Nat.padicValNat_def]
      exact padicValNat_prodPowList_mem hys hnodup.2 x hmem

private lemma padicValNat_prodPowList_not_mem {fac : List (ℕ × ℕ)}
    (h : ∀ x ∈ fac, x.1.Prime ∧ 0 < x.2) {p : ℕ} (hp : p.Prime)
    (hnmem : p ∉ fac.map Prod.fst) : padicValNat p (prodPowList fac) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd ((dvd_prodPowList_iff hp h).not.mpr hnmem)

private lemma isMasterHit_of_cert {a b m n r : ℕ}
    (ha : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ (a - b) % 2 = 1)
    (hm : 0 < n ∧ n < m ∧ Nat.gcd m n = 1 ∧ (m - n) % 2 = 1)
    (hM : (2 * a * b * (m ^ 2 - n ^ 2)) ^ 2 + ((a ^ 2 - b ^ 2) * (2 * m * n)) ^ 2 = r ^ 2) :
    IsMasterHit a b m n :=
  ⟨isEuclidPair_iff.mpr ⟨ha.1, ha.2.1, Nat.coprime_iff_gcd_eq_one.mpr ha.2.2.1, ha.2.2.2⟩,
    isEuclidPair_iff.mpr ⟨hm.1, hm.2.1, Nat.coprime_iff_gcd_eq_one.mpr hm.2.2.1, hm.2.2.2⟩,
    ⟨r, by rw [masterCondM_def, euclidU_def, euclidV_def, ← sq]; exact hM⟩⟩

private lemma coprime_canonicalSet_of_all {a b m n p : ℕ}
    (hall : (canonicalList a b m n).all (fun N ↦ Nat.gcd p N == 1) = true) :
    ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N := fun N hN ↦
  Nat.coprime_iff_gcd_eq_one.mpr (beq_iff_eq.mp
    (List.all_eq_true.mp hall N (mem_canonicalSet_iff.mp hN)))

private lemma padicValNat_canonicalG0_eq_zero_of_coprime {a b m n p : ℕ} (hp : p.Prime)
    (hcop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N) :
    padicValNat p (canonicalG0 a b m n) = 0 := by
  have hmem : euclidW a b * euclidU m n ∈ canonicalSet a b m n := by
    rw [mem_canonicalSet_iff, canonicalList_def]; simp
  have hnot_dvd : ¬ p ∣ canonicalG0 a b m n := fun hdvd ↦ hp.not_dvd_one
    ((hcop _ hmem).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (hdvd.trans (Nat.gcd_dvd_left _ _)))
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnot_dvd

private lemma padicValNat_spaceDiagNormF1_eq_of_fac {a b m n p e : ℕ} (hmh : IsMasterHit a b m n)
    (hp : p.Prime) (hcop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N)
    {facS : List (ℕ × ℕ)} (hS : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 =
      prodPowList facS)
    (hprimes : ∀ x ∈ facS, x.1.Prime ∧ 0 < x.2) (hnodup : (facS.map Prod.fst).Nodup)
    (hmem : (p, e) ∈ facS) : padicValNat p (spaceDiagNormF1 a b m n) = e := by
  rw [padicValNat_spaceDiagNormF1_eq_two_mul_add hp hmh.euclid_left hmh.euclid_right,
    padicValNat_canonicalG0_eq_zero_of_coprime hp hcop, mul_zero, zero_add, hS]
  exact padicValNat_prodPowList_mem hprimes hnodup (p, e) hmem

private lemma isGenericExpOneBlocker_of_canonical_fac {a b m n p : ℕ} (hmh : IsMasterHit a b m n)
    (hp : p.Prime) (hcop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N)
    {facS : List (ℕ × ℕ)} (hS : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 =
      prodPowList facS)
    (hprimes : ∀ x ∈ facS, x.1.Prime ∧ 0 < x.2) (hnodup : (facS.map Prod.fst).Nodup)
    (hmem : (p, 1) ∈ facS) : IsGenericExpOneBlocker a b m n p :=
  ⟨hp, padicValNat_spaceDiagNormF1_eq_of_fac hmh hp hcop hS hprimes hnodup hmem, hcop⟩

private lemma largest_outside_counterexample_of_cert {a b m n p q : ℕ} (hmh : IsMasterHit a b m n)
    {facG facS : List (ℕ × ℕ)}
    (hG : canonicalG0 a b m n = prodPowList facG)
    (hG_primes : ∀ x ∈ facG, x.1.Prime ∧ 0 < x.2)
    (hS : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 = prodPowList facS)
    (hS_primes : ∀ x ∈ facS, x.1.Prime ∧ 0 < x.2)
    (hS_nodup : (facS.map Prod.fst).Nodup)
    (hp : p.Prime) (hp_mem : (p, 1) ∈ facS)
    (hp_cop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N)
    (hq : q.Prime) (hq_mem : (q, 2) ∈ facS)
    (hq_cop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime q N)
    (hmaxG : facG.all (fun x ↦ decide (x.1 ≤ q) ||
      !(canonicalList a b m n).all (fun N ↦ Nat.gcd x.1 N == 1)) = true)
    (hmaxS : facS.all (fun x ↦ decide (x.1 ≤ q)) = true) :
    IsMasterHit a b m n ∧
      IsGenericExpOneBlocker a b m n p ∧
      q.Prime ∧ q ∣ spaceDiagNormF1 a b m n ∧
      (∀ N ∈ canonicalSet a b m n, Nat.Coprime q N) ∧
      padicValNat q (spaceDiagNormF1 a b m n) = 2 ∧
      ¬ IsBlocker a b m n q ∧
      (∀ r : ℕ, r.Prime → r ∣ spaceDiagNormF1 a b m n →
        (∀ N ∈ canonicalSet a b m n, Nat.Coprime r N) → r ≤ q) := by
  have hgen := isGenericExpOneBlocker_of_canonical_fac hmh hp hp_cop hS hS_primes hS_nodup hp_mem
  have hval_q := padicValNat_spaceDiagNormF1_eq_of_fac hmh hq hq_cop hS hS_primes hS_nodup hq_mem
  have hq_dvd : q ∣ spaceDiagNormF1 a b m n := by
    have hne : padicValNat q (spaceDiagNormF1 a b m n) ≠ 0 := by rw [hval_q]; omega
    rw [Nat.padicValNat_def] at hne; exact Nat.multiplicity_dvd_of_ne_zero hne
  have hq_not_blk : ¬ IsBlocker a b m n q := fun hblk ↦
    (Nat.not_even_iff_odd.mpr (by rw [isBlocker_iff, hval_q] at hblk; exact hblk.2.2)) (by decide)
  refine ⟨hmh, hgen, hq, hq_dvd, hq_cop, hval_q, hq_not_blk, fun r hr hrdvd hrcop ↦ ?_⟩
  rw [spaceDiagNormF1_eq_canonical] at hrdvd
  rcases hr.dvd_mul.mp hrdvd with hrG | hrS
  · have hrmem := (dvd_prodPowList_iff hr hG_primes).mp (hG ▸ hr.dvd_of_dvd_pow hrG)
    obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hrmem
    rw [List.all_eq_true] at hmaxG
    have hcond := hmaxG x hx_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    rcases hcond with hle | hnot_all
    · exact hle
    · exfalso
      have hall : (canonicalList a b m n).all (fun N ↦ Nat.gcd x.1 N == 1) = true :=
        List.all_eq_true.mpr fun N hN ↦ beq_iff_eq.mpr
          (Nat.coprime_iff_gcd_eq_one.mp (hrcop N (mem_canonicalSet_iff.mpr hN)))
      rw [hall] at hnot_all; cases hnot_all
  · obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp ((dvd_prodPowList_iff hr hS_primes).mp (hS ▸ hrS))
    exact of_decide_eq_true (List.all_eq_true.mp hmaxS x hx_mem)

private lemma exceptional_single_blocker_cert {a b m n k p : ℕ} (hmh : IsMasterHit a b m n)
    (hk : k.Prime) (hp : p.Prime) (hpne : p ≠ k)
    (hS : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 = k ^ 2 * p)
    (hcop : ∀ N ∈ canonicalSet a b m n, Nat.Coprime p N) :
    IsMasterHit a b m n ∧
      (blockerSet a b m n).card = 1 ∧
      IsGenericExpOneBlocker a b m n p ∧
      canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 = k ^ 2 * blockerProdRf a b m n := by
  let facS : List (ℕ × ℕ) := [(k, 2), (p, 1)]
  have hS_prod : canonicalXi a b m n ^ 2 + canonicalEta a b m n ^ 2 = prodPowList facS := by
    simp [facS, prodPowList, hS]
  have hprimes : ∀ x ∈ facS, x.1.Prime ∧ 0 < x.2 := by
    intro x hx; simp only [facS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hk, Nat.zero_lt_two⟩
    · exact ⟨hp, Nat.zero_lt_one⟩
  have hnodup : (facS.map Prod.fst).Nodup := by simp [facS, hpne.symm]
  have hgen := isGenericExpOneBlocker_of_canonical_fac hmh hp hcop hS_prod hprimes hnodup
    (by simp [facS])
  have hset : blockerSet a b m n = {p} := by
    ext ℓ
    rw [Finset.mem_singleton, mem_blockerSet_iff,
      isBlocker_iff_odd_padicValNat_canonical hmh.euclid_left hmh.euclid_right, hS_prod]
    constructor
    · rintro ⟨hℓ, hodd⟩
      by_cases hmem : ℓ ∈ facS.map Prod.fst
      · simp only [facS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl
        · have h2 := padicValNat_prodPowList_mem hprimes hnodup (ℓ, 2) (by simp [facS])
          rw [h2] at hodd; exact False.elim ((Nat.not_even_iff_odd.mpr hodd) even_two)
        · rfl
      · rw [padicValNat_prodPowList_not_mem hprimes hℓ hmem] at hodd
        exact False.elim (Nat.not_odd_zero hodd)
    · intro hlp; rw [hlp]
      refine ⟨hp, ?_⟩
      rw [padicValNat_prodPowList_mem hprimes hnodup (p, 1) (by simp [facS])]
      exact odd_one
  have hrf : blockerProdRf a b m n = p := by rw [blockerProdRf_def, hset, Finset.prod_singleton]
  exact ⟨hmh, by rw [hset, Finset.card_singleton], hgen, by rw [hrf, hS]⟩

/-- Master-Hit certification for $(55, 48, 44, 9)$. -/
theorem isMasterHit_55_48_44_9 : IsMasterHit 55 48 44 9 :=
  isMasterHit_of_cert (by decide) (by decide) (r := 9811032) (by norm_num)

private lemma primes_facS_55_48_44_9 :
    ∀ x ∈ ([(13, 3), (61, 1), (1597, 1), (9349, 1)] : List (ℕ × ℕ)), x.1.Prime ∧ 0 < x.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩

/-- Generic exponent-one blocker certification $61$ for $(55, 48, 44, 9)$. -/
theorem isGenericExpOneBlocker_55_48_44_9_61 : IsGenericExpOneBlocker 55 48 44 9 61 :=
  isGenericExpOneBlocker_of_canonical_fac isMasterHit_55_48_44_9 (by norm_num)
    (coprime_canonicalSet_of_all (by decide))
    (facS := [(13, 3), (61, 1), (1597, 1), (9349, 1)])
    (by decide) primes_facS_55_48_44_9 (by decide) (by simp)

/-- On $(55, 48, 44, 9)$, $13$ is the smallest outside-$\mathcal{P}$ blocker, has
$f_1$-valuation $3 \ne 1$, and coexists with the generic exponent-one blocker $61$. -/
theorem smallest_outside_blocker_55_48_44_9 :
    IsBlocker 55 48 44 9 13 ∧
      (∀ N ∈ canonicalSet 55 48 44 9, Nat.Coprime 13 N) ∧
      padicValNat 13 (spaceDiagNormF1 55 48 44 9) = 3 ∧
      (∀ ℓ : ℕ, IsBlocker 55 48 44 9 ℓ →
        (∀ N ∈ canonicalSet 55 48 44 9, Nat.Coprime ℓ N) → 13 ≤ ℓ) ∧
      IsGenericExpOneBlocker 55 48 44 9 61 := by
  let facS : List (ℕ × ℕ) := [(13, 3), (61, 1), (1597, 1), (9349, 1)]
  have hS : canonicalXi 55 48 44 9 ^ 2 + canonicalEta 55 48 44 9 ^ 2 = prodPowList facS := by
    decide
  have hnodup : (facS.map Prod.fst).Nodup := by decide
  have hcop13 : ∀ N ∈ canonicalSet 55 48 44 9, Nat.Coprime 13 N :=
    coprime_canonicalSet_of_all (by decide)
  have hval13 : padicValNat 13 (spaceDiagNormF1 55 48 44 9) = 3 :=
    padicValNat_spaceDiagNormF1_eq_of_fac isMasterHit_55_48_44_9 (by norm_num) hcop13 hS
      primes_facS_55_48_44_9 hnodup (by simp [facS])
  have h13_dvd : 13 ∣ spaceDiagNormF1 55 48 44 9 := by
    have hne : padicValNat 13 (spaceDiagNormF1 55 48 44 9) ≠ 0 := by rw [hval13]; omega
    rw [Nat.padicValNat_def] at hne
    exact Nat.multiplicity_dvd_of_ne_zero hne
  have hblk13 : IsBlocker 55 48 44 9 13 := ⟨by norm_num, h13_dvd, by rw [hval13]; decide⟩
  refine ⟨hblk13, hcop13, hval13, fun ℓ hblk _ ↦ ?_, isGenericExpOneBlocker_55_48_44_9_61⟩
  rw [isBlocker_iff_odd_padicValNat_canonical isMasterHit_55_48_44_9.euclid_left
    isMasterHit_55_48_44_9.euclid_right, hS] at hblk
  by_cases hmem : ℓ ∈ facS.map Prod.fst
  · simp only [facS, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> omega
  · rw [padicValNat_prodPowList_not_mem primes_facS_55_48_44_9 hblk.1 hmem] at hblk
    exact False.elim (Nat.not_odd_zero hblk.2)

/-- Refutation of the strengthening asserting that the smallest outside-$\mathcal{P}$ blocker of
every Master-Hit has $f_1$-valuation $1$. -/
theorem not_forall_smallest_outside_blocker_exp_one :
    ¬ ∀ a b m n ℓ : ℕ, IsMasterHit a b m n →
      IsBlocker a b m n ℓ →
      (∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ N) →
      (∀ ℓ' : ℕ, IsBlocker a b m n ℓ' →
        (∀ N ∈ canonicalSet a b m n, Nat.Coprime ℓ' N) → ℓ ≤ ℓ') →
      padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 := by
  intro h
  obtain ⟨hblk, hcop, hval, hmin, _⟩ := smallest_outside_blocker_55_48_44_9
  have h1 := h 55 48 44 9 13 isMasterHit_55_48_44_9 hblk hcop hmin
  omega

/-- Certification of the counterexample $(1770, 1219, 1408, 477)$: generic exponent-one blocker
$37$ and largest outside-$\mathcal{P}$ prime divisor $1069$ with valuation $2$. -/
theorem counterexample_1770_1219_1408_477 :
    IsMasterHit 1770 1219 1408 477 ∧
      IsGenericExpOneBlocker 1770 1219 1408 477 37 ∧
      Nat.Prime 1069 ∧ 1069 ∣ spaceDiagNormF1 1770 1219 1408 477 ∧
      (∀ N ∈ canonicalSet 1770 1219 1408 477, Nat.Coprime 1069 N) ∧
      padicValNat 1069 (spaceDiagNormF1 1770 1219 1408 477) = 2 ∧
      ¬ IsBlocker 1770 1219 1408 477 1069 ∧
      (∀ r : ℕ, r.Prime → r ∣ spaceDiagNormF1 1770 1219 1408 477 →
        (∀ N ∈ canonicalSet 1770 1219 1408 477, Nat.Coprime r N) → r ≤ 1069) := by
  refine largest_outside_counterexample_of_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 7889503389348) (by norm_num))
    (facG := [(7, 2), (19, 1), (29, 1)])
    (facS := [(17, 2), (37, 1), (97, 1), (101, 1), (809, 1), (1069, 2)])
    (by decide) ?_ (by decide) ?_ (by decide)
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide))
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide)) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩

/-- Certification of the counterexample $(39732, 16895, 6400, 3069)$: generic exponent-one
blocker $13$ and largest outside-$\mathcal{P}$ prime divisor $1613$ with valuation $2$. -/
theorem counterexample_39732_16895_6400_3069 :
    IsMasterHit 39732 16895 6400 3069 ∧
      IsGenericExpOneBlocker 39732 16895 6400 3069 13 ∧
      Nat.Prime 1613 ∧ 1613 ∣ spaceDiagNormF1 39732 16895 6400 3069 ∧
      (∀ N ∈ canonicalSet 39732 16895 6400 3069, Nat.Coprime 1613 N) ∧
      padicValNat 1613 (spaceDiagNormF1 39732 16895 6400 3069) = 2 ∧
      ¬ IsBlocker 39732 16895 6400 3069 1613 ∧
      (∀ r : ℕ, r.Prime → r ∣ spaceDiagNormF1 39732 16895 6400 3069 →
        (∀ N ∈ canonicalSet 39732 16895 6400 3069, Nat.Coprime r N) → r ≤ 1613) := by
  refine largest_outside_counterexample_of_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 66135093361351080) (by norm_num))
    (facG := [(17, 1), (557, 1), (3331, 1)])
    (facS := [(13, 1), (29, 1), (113, 1), (181, 1), (229, 1), (1321, 1), (1613, 2)])
    (by decide) ?_ (by decide) ?_ (by decide)
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide))
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide)) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩

/-- Certification of the counterexample $(50626, 33631, 6461, 3736)$: generic exponent-one
blocker $37$ and largest outside-$\mathcal{P}$ prime divisor $257$ with valuation $2$. -/
theorem counterexample_50626_33631_6461_3736 :
    IsMasterHit 50626 33631 6461 3736 ∧
      IsGenericExpOneBlocker 50626 33631 6461 3736 37 ∧
      Nat.Prime 257 ∧ 257 ∣ spaceDiagNormF1 50626 33631 6461 3736 ∧
      (∀ N ∈ canonicalSet 50626 33631 6461 3736, Nat.Coprime 257 N) ∧
      padicValNat 257 (spaceDiagNormF1 50626 33631 6461 3736) = 2 ∧
      ¬ IsBlocker 50626 33631 6461 3736 257 ∧
      (∀ r : ℕ, r.Prime → r ∣ spaceDiagNormF1 50626 33631 6461 3736 →
        (∀ N ∈ canonicalSet 50626 33631 6461 3736, Nat.Coprime r N) → r ≤ 257) := by
  refine largest_outside_counterexample_of_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 117182823122430780) (by norm_num))
    (facG := [(3, 1), (5, 1), (11, 1), (103, 1), (109, 1)])
    (facS := [(17, 3), (37, 1), (41, 1), (53, 1), (73, 1), (89, 1), (113, 1), (233, 1), (257, 2)])
    (by decide) ?_ (by decide) ?_ (by decide)
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide))
    (by norm_num) (by simp) (coprime_canonicalSet_of_all (by decide)) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨by norm_num, by decide⟩

/-- Refutation of the strengthening asserting that the largest outside-$\mathcal{P}$ prime divisor
of $f_1$ is always a blocker. -/
theorem not_forall_largest_outside_prime_isBlocker :
    ¬ ∀ a b m n p : ℕ, IsMasterHit a b m n →
      p.Prime → p ∣ spaceDiagNormF1 a b m n →
      (∀ N ∈ canonicalSet a b m n, Nat.Coprime p N) →
      (∀ q : ℕ, q.Prime → q ∣ spaceDiagNormF1 a b m n →
        (∀ N ∈ canonicalSet a b m n, Nat.Coprime q N) → q ≤ p) →
      IsBlocker a b m n p := by
  intro h
  obtain ⟨hmh, _, hp, hdvd, hcop, _, hnot_blk, hmax⟩ := counterexample_1770_1219_1408_477
  exact hnot_blk (h 1770 1219 1408 477 1069 hmh hp hdvd hcop hmax)

/-- Certification of the exceptional single-blocker Master-Hit $(835, 88, 160, 89)$ with $k = 29$
and unique blocker $259801$. -/
theorem exceptional_835_88_160_89 :
    IsMasterHit 835 88 160 89 ∧
      (blockerSet 835 88 160 89).card = 1 ∧
      IsGenericExpOneBlocker 835 88 160 89 259801 ∧
      canonicalXi 835 88 160 89 ^ 2 + canonicalEta 835 88 160 89 ^ 2 =
        29 ^ 2 * blockerProdRf 835 88 160 89 :=
  exceptional_single_blocker_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 19807551600) (by norm_num))
    (by norm_num) prime_259801 (by decide) (by decide)
    (coprime_canonicalSet_of_all (by decide))

/-- Certification of the exceptional single-blocker Master-Hit $(180133, 174512, 3977, 3904)$
with $k = 29$ and unique blocker $1167800789401$. -/
theorem exceptional_180133_174512_3977_3904 :
    IsMasterHit 180133 174512 3977 3904 ∧
      (blockerSet 180133 174512 3977 3904).card = 1 ∧
      IsGenericExpOneBlocker 180133 174512 3977 3904 1167800789401 ∧
      canonicalXi 180133 174512 3977 3904 ^ 2 + canonicalEta 180133 174512 3977 3904 ^ 2 =
        29 ^ 2 * blockerProdRf 180133 174512 3977 3904 :=
  exceptional_single_blocker_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 71694625490524704) (by norm_num))
    (by norm_num) prime_1167800789401 (by decide) (by decide)
    (coprime_canonicalSet_of_all (by decide))

/-- Certification of the exceptional single-blocker Master-Hit $(731423, 108452, 14896, 8177)$
with $k = 29$ and unique blocker $17337223625401$. -/
theorem exceptional_731423_108452_14896_8177 :
    IsMasterHit 731423 108452 14896 8177 ∧
      (blockerSet 731423 108452 14896 8177).card = 1 ∧
      IsGenericExpOneBlocker 731423 108452 14896 8177 17337223625401 ∧
      canonicalXi 731423 108452 14896 8177 ^ 2 + canonicalEta 731423 108452 14896 8177 ^ 2 =
        29 ^ 2 * blockerProdRf 731423 108452 14896 8177 :=
  exceptional_single_blocker_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 129811890203537312904) (by norm_num))
    (by norm_num) prime_17337223625401 (by decide) (by decide)
    (coprime_canonicalSet_of_all (by decide))

/-- Certification of the exceptional single-blocker Master-Hit $(1162341, 60812, 18768, 11065)$
with $k = 89$ and unique blocker $8006882310769$. -/
theorem exceptional_1162341_60812_18768_11065 :
    IsMasterHit 1162341 60812 18768 11065 ∧
      (blockerSet 1162341 60812 18768 11065).card = 1 ∧
      IsGenericExpOneBlocker 1162341 60812 18768 11065 8006882310769 ∧
      canonicalXi 1162341 60812 18768 11065 ^ 2 + canonicalEta 1162341 60812 18768 11065 ^ 2 =
        89 ^ 2 * blockerProdRf 1162341 60812 18768 11065 :=
  exceptional_single_blocker_cert
    (isMasterHit_of_cert (by decide) (by decide) (r := 560540178126536805816) (by norm_num))
    (by norm_num) prime_8006882310769 (by decide) (by decide)
    (coprime_canonicalSet_of_all (by decide))

end EulerBrick

end
