module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25807.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Root-of-Unity Properties and the Nonzero-Signature Fourier Identity

Formalization of the root-of-unity properties of $\omega$ and $q = \omega^2$, the reflection
involution on increasing tuples, and the nonzero-signature Fourier identity from
`arXiv:2604.25807v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live strictly inside `namespace Papers.arxiv_2604_25807`.

## Main declarations

* `omega_ne_zero`, `omega_pow_n_eq_one`, `qRoot_pow_half_n_eq_one`, `isPrimitiveRoot_qRoot`,
  `omega_zpow_even_ne_one`: order and primitivity properties of $\omega = e^{i\Phi/2}$ and
  $q = \omega^2 = e^{i\Phi}$, showing $\omega^s \ne 1$ for even $0 < |s| < n$.
* `reflectSeq`, `signature_reflectSeq`, `weightedSignature_reflectSeq`, `fourierSum_reflection`,
  `fourierSum_zero_real`: the reflection involution $\tau(r)_j = n + 1 - r_{2k+1-j}$ and the
  symmetry $A_s^{(k)} = \omega^s (A_s^{(k)})^*$.
* `internalSeqs`, `boundarySeqs`, `fourierSumInternal`, `fourierSumBoundary`, `tauI`, `tauB`,
  `nonzero_signature_identity`: decomposition of $\mathcal{D}$ into internal ($r_{2k} < n$) and
  boundary ($r_{2k} = n$) sequences, the involutions $\tau_I$ and $\tau_B$, and the identity
  $A_s^{(k)} = -(A_{-s}^{(k)})^*$ for nonzero even $|s| < n$.

## Source correspondence

* Section IV (`subsec:main-th`): `omega_pow_n_eq_one`, `qRoot_pow_half_n_eq_one`,
  `isPrimitiveRoot_qRoot`.
* Section V.A (`sec:proof`, `lem:odd_reflection`, `eq1`): `reflectSeq`, `signature_reflectSeq`,
  `weightedSignature_reflectSeq`, `fourierSum_reflection`, `fourierSum_zero_real`.
* Section IV & Section V.A (`th:eq_40`, `Dset`, `AsIAsB`, `Adeco`, `tauI`, `tauB`, `SWI`, `SWB`,
  `ASIprop`, `ASBprop`, `finalfor`): `omega_zpow_even_ne_one`, `internalSeqs`, `boundarySeqs`,
  `fourierSumInternal`, `fourierSumBoundary`, `tauI`, `tauB`, `nonzero_signature_identity`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex

/-! ### Root-of-unity properties of $\omega$ and $q = \omega^2$ -/

/-- Every UR root parameter $\omega$ is nonzero. -/
lemma omega_ne_zero (n : ℕ) (plus : Bool) : omega n plus ≠ 0 := by
  rw [omega_def]
  exact Complex.exp_ne_zero _

/-- For even $n \ge 4$ and either UR sign choice, $\omega^n = 1$. -/
lemma omega_pow_n_eq_one {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool) :
    (omega n plus) ^ n = 1 := by
  suffices htrue : (omega n true) ^ n = 1 by
    cases plus
    · rw [omega_false_eq_star, ← star_pow, htrue, star_one]
    · exact htrue
  by_cases h4 : 4 ∣ n
  · rcases h4 with ⟨m, rfl⟩
    have hm0 : (m : ℂ) ≠ 0 := by
      norm_cast
      omega
    rw [omega_def, urPhi_four_mul]
    simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ← Complex.exp_nat_mul]
    have harg : ((4 * m : ℕ) : ℂ) * (Complex.I * (Real.pi / (m : ℂ) / 2)) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hm0]
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I 1
  · have hmod : n = 4 * (n / 4) + 2 := by
      rcases hn_even with ⟨t, rfl⟩
      omega
    set m : ℕ := n / 4
    have hm1 : 1 ≤ m := by omega
    have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by norm_cast
    rw [hmod, omega_def, urPhi_four_mul_add_two]
    simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat,
      ← Complex.exp_nat_mul]
    have harg : ((4 * m + 2 : ℕ) : ℂ) *
        (Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1) / 2)) =
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((4 * m + 2 : ℕ) : ℂ) *
            (Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1) / 2))
          = Complex.I * (2 * (m : ℂ) * Real.pi) *
              ((2 * (m : ℂ) + 1) / (2 * (m : ℂ) + 1)) := by
            push_cast
            ring
        _ = Complex.I * (2 * (m : ℂ) * Real.pi) * 1 := by rw [div_self h2m1]
        _ = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m

/-- Integer-exponent version of $\omega^n = 1$. -/
lemma omega_zpow_n_eq_one {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool) :
    (omega n plus) ^ (n : ℤ) = 1 := by
  rw [zpow_natCast]
  exact omega_pow_n_eq_one hn_even hn plus

private lemma omega_zpow_add_mul_n {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool)
    (a c : ℤ) : (omega n plus) ^ (a + (n : ℤ) * c) = (omega n plus) ^ a := by
  rw [zpow_add₀ (omega_ne_zero n plus), zpow_mul, omega_zpow_n_eq_one hn_even hn plus,
    one_zpow, mul_one]

/-- For even $n \ge 4$ and either UR sign choice, $q = \omega^2$ is a primitive $(n/2)$-th root
of unity. -/
theorem isPrimitiveRoot_qRoot {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool) :
    IsPrimitiveRoot (qRoot n plus) (n / 2) := by
  suffices htrue : IsPrimitiveRoot (qRoot n true) (n / 2) by
    cases plus
    · have hqinv : qRoot n false = (qRoot n true)⁻¹ := by
        rw [qRoot_def, qRoot_def, omega_false_eq_star, star_omega, inv_pow]
      rw [hqinv]
      exact htrue.inv
    · exact htrue
  by_cases h4 : 4 ∣ n
  · rcases h4 with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have h2m_ne : 2 * m ≠ 0 := by omega
    have hm_ne : (m : ℂ) ≠ 0 := by
      norm_cast
      omega
    have hhalf : 4 * m / 2 = 2 * m := by omega
    rw [hhalf, qRoot_eq_exp, urPhi_four_mul]
    simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    have harg : Complex.I * (Real.pi / (m : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I / ((2 * m : ℕ) : ℂ) := by
      push_cast
      field_simp [hm_ne]
    rw [harg]
    exact Complex.isPrimitiveRoot_exp (2 * m) h2m_ne
  · have hmod : n = 4 * (n / 4) + 2 := by
      rcases hn_even with ⟨t, rfl⟩
      omega
    set m : ℕ := n / 4
    have hhalf : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    have h2m1_ne : 2 * m + 1 ≠ 0 := by omega
    have hcop : Nat.Coprime m (2 * m + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd m (2 * m + 1) ∣ m := Nat.gcd_dvd_left m (2 * m + 1)
      have hd2 : Nat.gcd m (2 * m + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_right m (2 * m + 1)
      have hsub := Nat.dvd_sub hd2 (dvd_mul_of_dvd_right hd1 2)
      have h1 : 2 * m + 1 - 2 * m = 1 := by omega
      rwa [h1] at hsub
    rw [hmod, hhalf, qRoot_eq_exp, urPhi_four_mul_add_two]
    simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    have harg : Complex.I * (2 * (m : ℂ) * Real.pi / (2 * (m : ℂ) + 1)) =
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / ((2 * m + 1 : ℕ) : ℂ)) := by
      push_cast
      ring
    rw [harg]
    exact Complex.isPrimitiveRoot_exp_of_coprime m (2 * m + 1) h2m1_ne hcop

/-- For even $n \ge 4$, $q^{n/2} = 1$. -/
lemma qRoot_pow_half_n_eq_one {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool) :
    (qRoot n plus) ^ (n / 2) = 1 :=
  (isPrimitiveRoot_qRoot hn_even hn plus).pow_eq_one

/-- For even $n \ge 4$, no nonzero even integer $s$ with $|s| < n$ satisfies $\omega^s = 1$. -/
lemma omega_zpow_even_ne_one {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool)
    {s : ℤ} (hs_even : Even s) (hs_pos : 0 < |s|) (hs_lt : |s| < (n : ℤ)) :
    (omega n plus) ^ s ≠ 1 := by
  intro h1
  rcases hs_even with ⟨a, ha⟩
  have hsa : s = 2 * a := by omega
  have hqa : (qRoot n plus) ^ a = 1 := by
    rw [qRoot_def, ← zpow_natCast (omega n plus) 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * a = s by rw [Nat.cast_ofNat]; omega]
    exact h1
  have hdvd : ((n / 2 : ℕ) : ℤ) ∣ a :=
    ((isPrimitiveRoot_qRoot hn_even hn plus).zpow_eq_one_iff_dvd a).mp hqa
  rcases hn_even with ⟨t, rfl⟩
  have hdiv : (t + t) / 2 = t := by omega
  rw [hdiv] at hdvd
  by_cases ha0 : 0 ≤ a
  · have hs_abs : |s| = 2 * a := by rw [hsa]; exact abs_of_nonneg (by omega)
    have hle : (t : ℤ) ≤ a := Int.le_of_dvd (by omega) hdvd
    omega
  · have hs_abs : |s| = -(2 * a) := by rw [hsa]; exact abs_of_neg (by omega)
    have hle : (t : ℤ) ≤ -a := Int.le_of_dvd (by omega) hdvd.neg_right
    omega

/-! ### Reflection involution $\tau$ and odd-reflection symmetry -/

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  have hb : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul b).neg_one_pow
  calc (-1 : ℤ) ^ a
      = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [hb, mul_one]
    _ = ((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by ring
    _ = (-1 : ℤ) ^ b := by rw [h1, one_mul]

private lemma neg_one_pow_eq_neg_of_odd_add {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
  have h1 : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = -1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  have hb : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul b).neg_one_pow
  calc (-1 : ℤ) ^ a
      = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [hb, mul_one]
    _ = ((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by ring
    _ = -((-1 : ℤ) ^ b) := by rw [h1, neg_one_mul]

/-- The reflection involution on strictly increasing $(2k)$-tuples in `Fin n`, sending
$j \mapsto (r\, j.\mathrm{rev}).\mathrm{rev}$ (in $1$-based coordinates,
$\tau(r)_j = n + 1 - r_{2k + 1 - j}$). -/
def reflectSeq {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) : Fin (2 * k) ↪o Fin n :=
  let f : Fin (2 * k) → Fin n := fun j ↦ (r j.rev).rev
  have hle : ∀ j₁ j₂ : Fin (2 * k), f j₁ ≤ f j₂ ↔ j₁ ≤ j₂ := by
    intro j₁ j₂
    dsimp [f]
    rw [Fin.rev_le_rev, r.le_iff_le, Fin.rev_le_rev]
  { toFun := f
    inj' := fun {j₁ j₂} h ↦
      le_antisymm ((hle j₁ j₂).mp (le_of_eq h)) ((hle j₂ j₁).mp (le_of_eq h.symm))
    map_rel_iff' := @hle }

/-- Application lemma for `reflectSeq`. -/
@[simp]
lemma reflectSeq_apply {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (j : Fin (2 * k)) :
    reflectSeq r j = (r j.rev).rev := by
  rw [reflectSeq]
  rfl

/-- `reflectSeq` is an involution on strictly increasing sequences. -/
lemma reflectSeq_involutive {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) :
    reflectSeq (reflectSeq r) = r := by
  ext j
  simp

private lemma reflectSeq_sign_eq {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (j : Fin (2 * k)) :
    (-1 : ℤ) ^ ((j : ℕ) + (reflectSeq r j : ℕ)) =
      (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) := by
  apply neg_one_pow_eq_of_even_add
  rcases hn_even with ⟨t, rfl⟩
  have h1 : 1 ≤ t := by
    have hr := (r j.rev).isLt
    omega
  refine ⟨t + k - 1, ?_⟩
  simp only [reflectSeq_apply, Fin.val_rev]
  have hj := j.isLt
  have hr := (r ⟨2 * k - 1 - (j : ℕ), by omega⟩).isLt
  omega

/-- For even $n$, the reflection involution preserves the signature: $S(\tau(r)) = S(r)$. -/
lemma signature_reflectSeq {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n) :
    signature (reflectSeq r) = signature r := by
  rw [signature_eq, signature_eq]
  calc ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (reflectSeq r j : ℕ))
      = ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ reflectSeq_sign_eq hn_even r j
    _ = ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) :=
        Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)))

/-- For even $n$, $W(\tau(r)) = (n + 1) S(r) - W(r)$. -/
lemma weightedSignature_reflectSeq {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n) :
    weightedSignature (reflectSeq r) = ((n : ℤ) + 1) * signature r - weightedSignature r := by
  rw [weightedSignature_eq, signature_eq, weightedSignature_eq]
  have hterm : ∀ j : Fin (2 * k),
      (-1 : ℤ) ^ ((j : ℕ) + (reflectSeq r j : ℕ)) *
          (((reflectSeq r j : ℕ) + 1 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) -
          (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ) := by
    intro j
    rw [reflectSeq_sign_eq hn_even r j]
    have hr := (r j.rev).isLt
    have hval : (((reflectSeq r j : ℕ) + 1 : ℕ) : ℤ) =
        (n : ℤ) + 1 - (((r j.rev : ℕ) + 1 : ℕ) : ℤ) := by
      simp only [reflectSeq_apply, Fin.val_rev]
      omega
    rw [hval]
    ring
  calc ∑ j : Fin (2 * k),
          (-1 : ℤ) ^ ((j : ℕ) + (reflectSeq r j : ℕ)) *
            (((reflectSeq r j : ℕ) + 1 : ℕ) : ℤ)
      = ∑ j : Fin (2 * k),
          (((n : ℤ) + 1) * (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) -
            (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ((n : ℤ) + 1) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) -
          ∑ j : Fin (2 * k),
            (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ((n : ℤ) + 1) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) -
          ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ) := by
        simp_rw [← Fin.revPerm_apply]
        rw [Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))),
          Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦
            (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ))]

/-- Odd-reflection symmetry: $A_s^{(k)} = \omega^s (A_s^{(k)})^*$. -/
theorem fourierSum_reflection {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (k : ℕ) (plus : Bool) (s : ℤ) :
    fourierSum n k plus s = (omega n plus) ^ s * star (fourierSum n k plus s) := by
  rw [star_fourierSum, fourierSum_def, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ reflectSeq r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨mem_incSeqs _, (signature_reflectSeq hn_even r).trans hr.2⟩
  · intro r₁ _ r₂ _ h
    calc r₁ = reflectSeq (reflectSeq r₁) := (reflectSeq_involutive r₁).symm
      _ = reflectSeq (reflectSeq r₂) := by rw [h]
      _ = r₂ := reflectSeq_involutive r₂
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨reflectSeq r, ?_, reflectSeq_involutive r⟩
    rw [Finset.mem_filter]
    exact ⟨mem_incSeqs _, (signature_reflectSeq hn_even r).trans hr.2⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [weightedSignature_reflectSeq hn_even r, hr.2]
    have hexp : -(((n : ℤ) + 1) * s - weightedSignature r) =
        (-s + weightedSignature r) + (n : ℤ) * (-s) := by ring
    rw [hexp, omega_zpow_add_mul_n hn_even hn plus, zpow_add₀ (omega_ne_zero n plus),
      ← mul_assoc, ← zpow_add₀ (omega_ne_zero n plus), add_neg_cancel, zpow_zero, one_mul]

/-- In particular, $A_0^{(k)}$ is self-conjugate: $(A_0^{(k)})^* = A_0^{(k)}$. -/
lemma fourierSum_zero_real {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (k : ℕ) (plus : Bool) :
    star (fourierSum n k plus 0) = fourierSum n k plus 0 := by
  have h := fourierSum_reflection hn_even hn k plus 0
  rw [zpow_zero, one_mul] at h
  exact h.symm

/-- The imaginary part of $A_0^{(k)}$ vanishes. -/
lemma fourierSum_zero_im {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (k : ℕ) (plus : Bool) :
    (fourierSum n k plus 0).im = 0 := by
  have h := congrArg Complex.im (fourierSum_zero_real hn_even hn k plus)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-! ### Internal/boundary partition and the nonzero-signature identity -/

/-- Internal strictly increasing tuples $\mathcal{D}_I$: sequences with $r_{2k} < n$
(in $0$-based indexing, `(r ⟨2 * k - 1, _⟩ : ℕ) + 1 < n`). -/
def internalSeqs (n k : ℕ) : Finset (Fin (2 * k) ↪o Fin n) :=
  if hk : 0 < 2 * k then
    (incSeqs n (2 * k)).filter fun r ↦ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 < n
  else
    ∅

/-- Unfolding lemma for `internalSeqs`. -/
lemma internalSeqs_def (n k : ℕ) :
    internalSeqs n k =
      if hk : 0 < 2 * k then
        (incSeqs n (2 * k)).filter fun r ↦ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 < n
      else
        ∅ := by
  rw [internalSeqs]

/-- Membership characterization for `internalSeqs` when `1 ≤ k`. -/
lemma mem_internalSeqs {n k : ℕ} (hk : 1 ≤ k) (r : Fin (2 * k) ↪o Fin n) :
    r ∈ internalSeqs n k ↔ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 < n := by
  have hk0 : 0 < 2 * k := by omega
  rw [internalSeqs_def, dite_eq_left hk0, Finset.mem_filter]
  simp only [mem_incSeqs, true_and]

/-- Boundary strictly increasing tuples $\mathcal{D}_B$: sequences with $r_{2k} = n$
(in $0$-based indexing, `(r ⟨2 * k - 1, _⟩ : ℕ) + 1 = n`). -/
def boundarySeqs (n k : ℕ) : Finset (Fin (2 * k) ↪o Fin n) :=
  if hk : 0 < 2 * k then
    (incSeqs n (2 * k)).filter fun r ↦ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 = n
  else
    ∅

/-- Unfolding lemma for `boundarySeqs`. -/
lemma boundarySeqs_def (n k : ℕ) :
    boundarySeqs n k =
      if hk : 0 < 2 * k then
        (incSeqs n (2 * k)).filter fun r ↦ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 = n
      else
        ∅ := by
  rw [boundarySeqs]

/-- Membership characterization for `boundarySeqs` when `1 ≤ k`. -/
lemma mem_boundarySeqs {n k : ℕ} (hk : 1 ≤ k) (r : Fin (2 * k) ↪o Fin n) :
    r ∈ boundarySeqs n k ↔ (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 = n := by
  have hk0 : 0 < 2 * k := by omega
  rw [boundarySeqs_def, dite_eq_left hk0, Finset.mem_filter]
  simp only [mem_incSeqs, true_and]

/-- Internal Fourier sum $A_{s,I}^{(k)} = \sum_{r \in \mathcal{D}_I,\, S(r) = s} \omega^{W(r)}$. -/
def fourierSumInternal (n k : ℕ) (plus : Bool) (s : ℤ) : ℂ :=
  ∑ r ∈ (internalSeqs n k).filter (fun r ↦ signature r = s),
    (omega n plus) ^ (weightedSignature r)

/-- Unfolding lemma for `fourierSumInternal`. -/
lemma fourierSumInternal_def (n k : ℕ) (plus : Bool) (s : ℤ) :
    fourierSumInternal n k plus s =
      ∑ r ∈ (internalSeqs n k).filter (fun r ↦ signature r = s),
        (omega n plus) ^ (weightedSignature r) := by
  rw [fourierSumInternal]

/-- Boundary Fourier sum $A_{s,B}^{(k)} = \sum_{r \in \mathcal{D}_B,\, S(r) = s} \omega^{W(r)}$. -/
def fourierSumBoundary (n k : ℕ) (plus : Bool) (s : ℤ) : ℂ :=
  ∑ r ∈ (boundarySeqs n k).filter (fun r ↦ signature r = s),
    (omega n plus) ^ (weightedSignature r)

/-- Unfolding lemma for `fourierSumBoundary`. -/
lemma fourierSumBoundary_def (n k : ℕ) (plus : Bool) (s : ℤ) :
    fourierSumBoundary n k plus s =
      ∑ r ∈ (boundarySeqs n k).filter (fun r ↦ signature r = s),
        (omega n plus) ^ (weightedSignature r) := by
  rw [fourierSumBoundary]

/-- Decomposition $A_s^{(k)} = A_{s,I}^{(k)} + A_{s,B}^{(k)}$ for $k \ge 1$. -/
lemma fourierSum_eq_internal_add_boundary {n k : ℕ} (hk1 : 1 ≤ k) (plus : Bool) (s : ℤ) :
    fourierSum n k plus s =
      fourierSumInternal n k plus s + fourierSumBoundary n k plus s := by
  classical
  rw [fourierSum_def, fourierSumInternal_def, fourierSumBoundary_def]
  have hdisj : Disjoint
      ((internalSeqs n k).filter (fun r ↦ signature r = s))
      ((boundarySeqs n k).filter (fun r ↦ signature r = s)) := by
    rw [Finset.disjoint_left]
    intro r hrI hrB
    rw [Finset.mem_filter, mem_internalSeqs hk1] at hrI
    rw [Finset.mem_filter, mem_boundarySeqs hk1] at hrB
    omega
  have hunion :
      (internalSeqs n k).filter (fun r ↦ signature r = s) ∪
        (boundarySeqs n k).filter (fun r ↦ signature r = s) =
      (incSeqs n (2 * k)).filter (fun r ↦ signature r = s) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, mem_incSeqs, true_and,
      mem_internalSeqs hk1, mem_boundarySeqs hk1]
    have hlt : (r ⟨2 * k - 1, by omega⟩ : ℕ) < n := (r ⟨2 * k - 1, by omega⟩).isLt
    constructor
    · rintro (⟨_, hsig⟩ | ⟨_, hsig⟩) <;> exact hsig
    · intro hsig
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq'
      · exact Or.inl ⟨hlt', hsig⟩
      · exact Or.inr ⟨heq', hsig⟩
  rw [← Finset.sum_union hdisj, hunion]

private lemma mem_internalSeqs_props {n k : ℕ} {r : Fin (2 * k) ↪o Fin n}
    (hr : r ∈ internalSeqs n k) :
    0 < 2 * k ∧ 2 ≤ n ∧ ∀ j : Fin (2 * k), (r j : ℕ) + 1 < n := by
  rw [internalSeqs_def] at hr
  split_ifs at hr with hk0
  · rw [Finset.mem_filter] at hr
    have hlast : (r ⟨2 * k - 1, by omega⟩ : ℕ) + 1 < n := hr.2
    have h2n : 2 ≤ n := by omega
    refine ⟨hk0, h2n, fun j ↦ ?_⟩
    have hle : j ≤ ⟨2 * k - 1, by omega⟩ := by
      change (j : ℕ) ≤ 2 * k - 1
      omega
    have hrle : (r j : ℕ) ≤ (r ⟨2 * k - 1, by omega⟩ : ℕ) := r.monotone hle
    omega
  · simp at hr

/-- Internal involution $\tau_I : \mathcal{D}_I \to \mathcal{D}_I$, sending
$r_j \mapsto n - r_{2k+1-j}$ in $1$-based coordinates (i.e. $n - 2 - r.\mathrm{rev}(j)$ in
$0$-based coordinates). -/
def tauI {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ internalSeqs n k) :
    Fin (2 * k) ↪o Fin n :=
  have hprops := mem_internalSeqs_props hr
  let f : Fin (2 * k) → Fin n := fun j ↦
    ⟨n - 2 - (r j.rev : ℕ), by
      have h1 := hprops.2.1
      omega⟩
  have hle : ∀ j₁ j₂ : Fin (2 * k), f j₁ ≤ f j₂ ↔ j₁ ≤ j₂ := by
    intro j₁ j₂
    have hj1 := hprops.2.2 j₁.rev
    have hj2 := hprops.2.2 j₂.rev
    change n - 2 - (r j₁.rev : ℕ) ≤ n - 2 - (r j₂.rev : ℕ) ↔ j₁ ≤ j₂
    have hr_le : (r j₂.rev : ℕ) ≤ (r j₁.rev : ℕ) ↔ j₁ ≤ j₂ := by
      calc (r j₂.rev : ℕ) ≤ (r j₁.rev : ℕ) ↔ r j₂.rev ≤ r j₁.rev := Iff.rfl
        _ ↔ j₂.rev ≤ j₁.rev := r.le_iff_le
        _ ↔ j₁ ≤ j₂ := Fin.rev_le_rev
    rw [← hr_le]
    omega
  { toFun := f
    inj' := fun {j₁ j₂} h ↦
      le_antisymm ((hle j₁ j₂).mp (le_of_eq h)) ((hle j₂ j₁).mp (le_of_eq h.symm))
    map_rel_iff' := @hle }

/-- Value formula for `tauI`. -/
@[simp]
lemma tauI_val {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ internalSeqs n k)
    (j : Fin (2 * k)) :
    (tauI r hr j : ℕ) = n - 2 - (r j.rev : ℕ) := by
  rw [tauI]
  rfl

/-- `tauI` preserves membership in `internalSeqs`. -/
lemma tauI_mem_internalSeqs {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ internalSeqs n k) :
    tauI r hr ∈ internalSeqs n k := by
  rcases mem_internalSeqs_props hr with ⟨hk0, h2n, _⟩
  have hk1 : 1 ≤ k := by omega
  rw [mem_internalSeqs hk1, tauI_val]
  omega

/-- `tauI` is an involution on `internalSeqs`. -/
lemma tauI_involutive {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ internalSeqs n k) :
    tauI (tauI r hr) (tauI_mem_internalSeqs r hr) = r := by
  have hprops := mem_internalSeqs_props hr
  ext j
  simp only [tauI_val, Fin.rev_rev]
  have hj := hprops.2.2 j
  omega

private lemma tauI_sign_eq {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ internalSeqs n k) (j : Fin (2 * k)) :
    (-1 : ℤ) ^ ((j : ℕ) + (tauI r hr j : ℕ)) =
      -((-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ))) := by
  rcases mem_internalSeqs_props hr with ⟨hk0, h2n, hlt⟩
  apply neg_one_pow_eq_neg_of_odd_add
  rcases hn_even with ⟨t, rfl⟩
  have h1 : 1 ≤ t := by omega
  have hk1 : 1 ≤ k := by omega
  refine ⟨t + k - 2, ?_⟩
  rw [tauI_val, Fin.val_rev]
  have hj := j.isLt
  have hrj := hlt j.rev
  omega

/-- For even $n$, $\tau_I$ negates the signature: $S(\tau_I(r)) = -S(r)$. -/
lemma signature_tauI {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ internalSeqs n k) :
    signature (tauI r hr) = -signature r := by
  rw [signature_eq, signature_eq]
  calc ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (tauI r hr j : ℕ))
      = ∑ j : Fin (2 * k), -((-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ))) :=
        Finset.sum_congr rfl fun j _ ↦ tauI_sign_eq hn_even r hr j
    _ = -∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) := by
        rw [Finset.sum_neg_distrib]
    _ = -∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) := by
        simp_rw [← Fin.revPerm_apply]
        rw [Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)))]

/-- For even $n$, $W(\tau_I(r)) = W(r) - n S(r)$. -/
lemma weightedSignature_tauI {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ internalSeqs n k) :
    weightedSignature (tauI r hr) = weightedSignature r - (n : ℤ) * signature r := by
  have hprops := mem_internalSeqs_props hr
  rw [weightedSignature_eq, weightedSignature_eq, signature_eq]
  have hterm : ∀ j : Fin (2 * k),
      (-1 : ℤ) ^ ((j : ℕ) + (tauI r hr j : ℕ)) * (((tauI r hr j : ℕ) + 1 : ℕ) : ℤ) =
        (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ) -
          (n : ℤ) * (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) := by
    intro j
    rw [tauI_sign_eq hn_even r hr j]
    have hrj := hprops.2.2 j.rev
    have hval : (((tauI r hr j : ℕ) + 1 : ℕ) : ℤ) =
        (n : ℤ) - (((r j.rev : ℕ) + 1 : ℕ) : ℤ) := by
      rw [tauI_val]
      omega
    rw [hval]
    ring
  calc ∑ j : Fin (2 * k),
          (-1 : ℤ) ^ ((j : ℕ) + (tauI r hr j : ℕ)) * (((tauI r hr j : ℕ) + 1 : ℕ) : ℤ)
      = ∑ j : Fin (2 * k),
          ((-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ) -
            (n : ℤ) * (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ))) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∑ j : Fin (2 * k),
          (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) * (((r j.rev : ℕ) + 1 : ℕ) : ℤ) -
          (n : ℤ) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j.rev : ℕ) + (r j.rev : ℕ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ) -
          (n : ℤ) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) := by
        simp_rw [← Fin.revPerm_apply]
        rw [Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))),
          Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k) ↦
            (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ))]

/-- Symmetry of the internal sum: $A_{s,I}^{(k)} = A_{-s,I}^{(k)}$. -/
lemma fourierSumInternal_neg {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (plus : Bool) (s : ℤ) :
    fourierSumInternal n k plus s = fourierSumInternal n k plus (-s) := by
  rw [fourierSumInternal_def, fourierSumInternal_def]
  refine Finset.sum_bij (fun r hr ↦ tauI r (Finset.mem_filter.mp hr).1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨tauI_mem_internalSeqs r hr.1,
      (signature_tauI hn_even r hr.1).trans (by rw [hr.2])⟩
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁' := (Finset.mem_filter.mp hr₁).1
    have hr₂' := (Finset.mem_filter.mp hr₂).1
    calc r₁ = tauI (tauI r₁ hr₁') (tauI_mem_internalSeqs r₁ hr₁') :=
          (tauI_involutive r₁ hr₁').symm
      _ = tauI (tauI r₂ hr₂') (tauI_mem_internalSeqs r₂ hr₂') := by
          congr 1
      _ = r₂ := tauI_involutive r₂ hr₂'
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    have hsig := (Finset.mem_filter.mp hr).2
    refine ⟨tauI r hr', ?_, tauI_involutive r hr'⟩
    rw [Finset.mem_filter]
    refine ⟨tauI_mem_internalSeqs r hr', ?_⟩
    rw [signature_tauI hn_even r hr', hsig, neg_neg]
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    rw [weightedSignature_tauI hn_even r hr', sub_eq_add_neg, ← mul_neg,
      omega_zpow_add_mul_n hn_even hn plus]

private lemma mem_boundarySeqs_props {n k : ℕ} {r : Fin (2 * k) ↪o Fin n}
    (hr : r ∈ boundarySeqs n k) :
    ∃ hk0 : 0 < 2 * k, 2 ≤ 2 * k ∧ 2 ≤ n ∧
      (r ⟨2 * k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ : ℕ) + 1 = n ∧
      ∀ j : Fin (2 * k), (j : ℕ) < 2 * k - 1 → (r j : ℕ) + 1 < n := by
  rw [boundarySeqs_def] at hr
  split_ifs at hr with hk0
  · rw [Finset.mem_filter] at hr
    have hlast : (r ⟨2 * k - 1, Nat.sub_lt hk0 Nat.zero_lt_one⟩ : ℕ) + 1 = n := hr.2
    have h2k : 2 ≤ 2 * k := by omega
    have h0lt : (⟨0, hk0⟩ : Fin (2 * k)) < ⟨2 * k - 1, by omega⟩ := by
      change 0 < 2 * k - 1
      omega
    have hr0 : (r ⟨0, hk0⟩ : ℕ) < (r ⟨2 * k - 1, by omega⟩ : ℕ) := r.strictMono h0lt
    have h2n : 2 ≤ n := by omega
    refine ⟨hk0, h2k, h2n, hlast, fun j hj ↦ ?_⟩
    have hjlt : j < ⟨2 * k - 1, by omega⟩ := hj
    have hrj : (r j : ℕ) < (r ⟨2 * k - 1, by omega⟩ : ℕ) := r.strictMono hjlt
    omega
  · simp at hr

/-- Boundary involution $\tau_B : \mathcal{D}_B \to \mathcal{D}_B$, fixing the last coordinate at
$n$ and mapping $r_j \mapsto n - r_{2k - j}$ for $1 \le j \le 2k - 1$ (in $1$-based coordinates). -/
def tauB {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k) :
    Fin (2 * k) ↪o Fin n :=
  have hprops := mem_boundarySeqs_props hr
  let f : Fin (2 * k) → Fin n := fun j ↦
    if hj : (j : ℕ) < 2 * k - 1 then
      ⟨n - 2 - (r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ), by
        have h2n := hprops.2.2.1
        omega⟩
    else
      ⟨n - 1, by
        have h2n := hprops.2.2.1
        omega⟩
  have hf_lt : ∀ j : Fin (2 * k), (hj : (j : ℕ) < 2 * k - 1) →
      (f j : ℕ) = n - 2 - (r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ) := by
    intro j hj
    dsimp [f]
    split_ifs
    rfl
  have hf_last : ∀ j : Fin (2 * k), ¬ (j : ℕ) < 2 * k - 1 → (f j : ℕ) = n - 1 := by
    intro j hj
    dsimp [f]
    split_ifs
    rfl
  have hle : ∀ j₁ j₂ : Fin (2 * k), f j₁ ≤ f j₂ ↔ j₁ ≤ j₂ := by
    intro j₁ j₂
    have h2k := hprops.2.1
    have h2n := hprops.2.2.1
    by_cases h1 : (j₁ : ℕ) < 2 * k - 1 <;> by_cases h2 : (j₂ : ℕ) < 2 * k - 1
    · have ha1 : (r ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ : ℕ) + 1 < n :=
        hprops.2.2.2.2 ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ (by dsimp; omega)
      have ha2 : (r ⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ : ℕ) + 1 < n :=
        hprops.2.2.2.2 ⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ (by dsimp; omega)
      rw [Fin.le_def, hf_lt j₁ h1, hf_lt j₂ h2]
      have hrle : (r ⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ : ℕ) ≤
          (r ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ : ℕ) ↔ j₁ ≤ j₂ := by
        calc (r ⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ : ℕ) ≤
              (r ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ : ℕ)
            ↔ r ⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ ≤ r ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ := Iff.rfl
          _ ↔ (⟨2 * k - 2 - (j₂ : ℕ), by omega⟩ : Fin (2 * k)) ≤
                ⟨2 * k - 2 - (j₁ : ℕ), by omega⟩ := r.le_iff_le
          _ ↔ 2 * k - 2 - (j₂ : ℕ) ≤ 2 * k - 2 - (j₁ : ℕ) := Iff.rfl
          _ ↔ (j₁ : ℕ) ≤ (j₂ : ℕ) := by omega
          _ ↔ j₁ ≤ j₂ := Iff.rfl
      rw [← hrle]
      omega
    · have hfj : f j₁ ≤ f j₂ := by
        rw [Fin.le_def, hf_lt j₁ h1, hf_last j₂ h2]
        omega
      have hj : j₁ ≤ j₂ := by
        change (j₁ : ℕ) ≤ (j₂ : ℕ)
        omega
      exact iff_of_true hfj hj
    · have hfj : ¬ f j₁ ≤ f j₂ := by
        rw [Fin.le_def, hf_last j₁ h1, hf_lt j₂ h2]
        omega
      have hj : ¬ j₁ ≤ j₂ := by
        change ¬ (j₁ : ℕ) ≤ (j₂ : ℕ)
        omega
      exact iff_of_false hfj hj
    · have hfj : f j₁ ≤ f j₂ := by
        rw [Fin.le_def, hf_last j₁ h1, hf_last j₂ h2]
      have hj : j₁ ≤ j₂ := by
        change (j₁ : ℕ) ≤ (j₂ : ℕ)
        omega
      exact iff_of_true hfj hj
  have hinj : Function.Injective f := fun j₁ j₂ h ↦
    le_antisymm ((hle j₁ j₂).mp (le_of_eq h)) ((hle j₂ j₁).mp (le_of_eq h.symm))
  { toFun := f
    inj' := hinj
    map_rel_iff' := @hle }

private lemma tauB_apply {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k)
    (j : Fin (2 * k)) :
    tauB r hr j =
      if _hj : (j : ℕ) < 2 * k - 1 then
        ⟨n - 2 - (r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ), by
          have h2n := (mem_boundarySeqs_props hr).2.2.1
          omega⟩
      else
        ⟨n - 1, by
          have h2n := (mem_boundarySeqs_props hr).2.2.1
          omega⟩ := by
  rw [tauB]
  rfl

/-- Value formula for `tauB` on coordinates `j < 2 * k - 1`. -/
lemma tauB_val_lt {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k)
    (j : Fin (2 * k)) (hj : (j : ℕ) < 2 * k - 1) :
    (tauB r hr j : ℕ) = n - 2 - (r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ) := by
  rw [tauB_apply, dite_eq_left hj]

/-- Value formula for `tauB` on the last coordinate `j = 2 * k - 1`. -/
lemma tauB_val_last {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k)
    (j : Fin (2 * k)) (hj : ¬ (j : ℕ) < 2 * k - 1) :
    (tauB r hr j : ℕ) = n - 1 := by
  rw [tauB_apply, dite_eq_right hj]

/-- `tauB` preserves membership in `boundarySeqs`. -/
lemma tauB_mem_boundarySeqs {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k) :
    tauB r hr ∈ boundarySeqs n k := by
  rcases mem_boundarySeqs_props hr with ⟨hk0, _, h2n, _, _⟩
  have hk1 : 1 ≤ k := by omega
  rw [mem_boundarySeqs hk1]
  have hnot : ¬ ((⟨2 * k - 1, by omega⟩ : Fin (2 * k)) : ℕ) < 2 * k - 1 := by
    dsimp
    omega
  rw [tauB_val_last r hr _ hnot]
  omega

/-- `tauB` is an involution on `boundarySeqs`. -/
lemma tauB_involutive {n k : ℕ} (r : Fin (2 * k) ↪o Fin n) (hr : r ∈ boundarySeqs n k) :
    tauB (tauB r hr) (tauB_mem_boundarySeqs r hr) = r := by
  rcases mem_boundarySeqs_props hr with ⟨hk0, h2k, h2n, hlast_prop, hlt⟩
  ext j
  by_cases hj : (j : ℕ) < 2 * k - 1
  · have hj' : (⟨2 * k - 2 - (j : ℕ), by omega⟩ : Fin (2 * k)).val < 2 * k - 1 := by
      dsimp
      omega
    rw [tauB_val_lt _ _ j hj, tauB_val_lt _ _ ⟨2 * k - 2 - (j : ℕ), by omega⟩ hj']
    dsimp
    have hidx : (⟨2 * k - 2 - (2 * k - 2 - (j : ℕ)), by omega⟩ : Fin (2 * k)) = j := by
      ext
      dsimp
      omega
    rw [hidx]
    have hrj := hlt j hj
    omega
  · rw [tauB_val_last _ _ j hj]
    have hlast_idx : j = ⟨2 * k - 1, by omega⟩ := by
      ext
      dsimp
      omega
    rw [hlast_idx]
    omega

private def sigmaB (k : ℕ) (j : Fin (2 * k)) : Fin (2 * k) :=
  if hj : (j : ℕ) < 2 * k - 1 then ⟨2 * k - 2 - (j : ℕ), by omega⟩ else j

private lemma sigmaB_involutive (k : ℕ) : Function.Involutive (sigmaB k) := by
  intro j
  by_cases hj : (j : ℕ) < 2 * k - 1
  · have hj' : 2 * k - 2 - (j : ℕ) < 2 * k - 1 := by omega
    simp only [sigmaB, dite_eq_left hj, dite_eq_left hj']
    ext
    dsimp
    omega
  · simp [sigmaB, hj]

private def sigmaBPerm (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  (sigmaB_involutive k).toPerm (sigmaB k)

private lemma sigmaBPerm_apply (k : ℕ) (j : Fin (2 * k)) : sigmaBPerm k j = sigmaB k j :=
  rfl

private lemma tauB_sign_eq {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ boundarySeqs n k) (j : Fin (2 * k)) :
    (-1 : ℤ) ^ ((j : ℕ) + (tauB r hr j : ℕ)) =
      (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) := by
  rcases mem_boundarySeqs_props hr with ⟨hk0, h2k, h2n, hlast_prop, hlt⟩
  by_cases hj : (j : ℕ) < 2 * k - 1
  · apply neg_one_pow_eq_of_even_add
    rcases hn_even with ⟨t, rfl⟩
    have h1t : 1 ≤ t := by omega
    have hk1 : 1 ≤ k := by omega
    refine ⟨t + k - 2, ?_⟩
    rw [tauB_val_lt r hr j hj, sigmaBPerm_apply, sigmaB, dite_eq_left hj]
    dsimp
    have hrj := hlt ⟨2 * k - 2 - (j : ℕ), by omega⟩ (by dsimp; omega)
    omega
  · have hlast : j = ⟨2 * k - 1, by omega⟩ := by
      ext
      dsimp
      omega
    rw [tauB_val_last r hr j hj, sigmaBPerm_apply, sigmaB, dite_eq_right hj, hlast]
    congr 2
    omega

/-- For even $n$, $\tau_B$ preserves the signature: $S(\tau_B(r)) = S(r)$. -/
lemma signature_tauB {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ boundarySeqs n k) :
    signature (tauB r hr) = signature r := by
  rw [signature_eq, signature_eq]
  calc ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (tauB r hr j : ℕ))
      = ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) :=
        Finset.sum_congr rfl fun j _ ↦ tauB_sign_eq hn_even r hr j
    _ = ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) :=
        Equiv.sum_comp (sigmaBPerm k) (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)))

/-- For even $n$, $W(\tau_B(r)) = n(S(r) + 1) - W(r)$. -/
lemma weightedSignature_tauB {n k : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n)
    (hr : r ∈ boundarySeqs n k) :
    weightedSignature (tauB r hr) = (n : ℤ) * (signature r + 1) - weightedSignature r := by
  rcases mem_boundarySeqs_props hr with ⟨hk0, h2k, h2n, hlast_prop, hlt⟩
  rw [weightedSignature_eq, signature_eq, weightedSignature_eq]
  have hterm : ∀ j : Fin (2 * k),
      (-1 : ℤ) ^ ((j : ℕ) + (tauB r hr j : ℕ)) * (((tauB r hr j : ℕ) + 1 : ℕ) : ℤ) =
        ((n : ℤ) * (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) -
          (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) *
            (((r (sigmaBPerm k j) : ℕ) + 1 : ℕ) : ℤ)) +
          (if (j : ℕ) < 2 * k - 1 then (0 : ℤ) else (n : ℤ)) := by
    intro j
    rw [tauB_sign_eq hn_even r hr j]
    by_cases hj : (j : ℕ) < 2 * k - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)), add_zero, tauB_val_lt r hr j hj,
        sigmaBPerm_apply, sigmaB, dite_eq_left hj]
      have hrj := hlt ⟨2 * k - 2 - (j : ℕ), by omega⟩ (by dsimp; omega)
      have hval : (((n - 2 - (r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ) + 1 : ℕ) : ℤ)) =
          (n : ℤ) - (((r ⟨2 * k - 2 - (j : ℕ), by omega⟩ : ℕ) + 1 : ℕ) : ℤ) := by
        omega
      rw [hval]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), tauB_val_last r hr j hj,
        sigmaBPerm_apply, sigmaB, dite_eq_right hj]
      have hlast : j = ⟨2 * k - 1, by omega⟩ := by
        ext
        dsimp
        omega
      have hrj : (r j : ℕ) = n - 1 := by
        rw [hlast]
        omega
      have heven : Even ((j : ℕ) + (r j : ℕ)) := by
        rcases hn_even with ⟨t, rfl⟩
        refine ⟨k + t - 1, ?_⟩
        omega
      have hsign : (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) = 1 := heven.neg_one_pow
      have hval1 : (((n - 1 + 1 : ℕ) : ℤ)) = (n : ℤ) := by omega
      have hval2 : (((r j : ℕ) + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
      rw [hsign, hval1, hval2]
      ring
  have hlast_sum :
      (∑ j : Fin (2 * k), if (j : ℕ) < 2 * k - 1 then (0 : ℤ) else (n : ℤ)) = (n : ℤ) := by
    have heq : ∀ j : Fin (2 * k),
        (if (j : ℕ) < 2 * k - 1 then (0 : ℤ) else (n : ℤ)) =
          if j = ⟨2 * k - 1, by omega⟩ then (n : ℤ) else 0 := by
      intro j
      by_cases hj : (j : ℕ) < 2 * k - 1
      · have hne : j ≠ ⟨2 * k - 1, by omega⟩ := by
          intro h
          have : (j : ℕ) = 2 * k - 1 := congrArg Fin.val h
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      · have heqj : j = ⟨2 * k - 1, by omega⟩ := by
          ext
          dsimp
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h heqj))]
    simp_rw [heq]
    simp
  calc ∑ j : Fin (2 * k),
          (-1 : ℤ) ^ ((j : ℕ) + (tauB r hr j : ℕ)) * (((tauB r hr j : ℕ) + 1 : ℕ) : ℤ)
      = ∑ j : Fin (2 * k),
          (((n : ℤ) * (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) -
            (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) *
              (((r (sigmaBPerm k j) : ℕ) + 1 : ℕ) : ℤ)) +
            (if (j : ℕ) < 2 * k - 1 then (0 : ℤ) else (n : ℤ))) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ((n : ℤ) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) -
          ∑ j : Fin (2 * k),
            (-1 : ℤ) ^ ((sigmaBPerm k j : ℕ) + (r (sigmaBPerm k j) : ℕ)) *
              (((r (sigmaBPerm k j) : ℕ) + 1 : ℕ) : ℤ)) +
          ∑ j : Fin (2 * k), if (j : ℕ) < 2 * k - 1 then (0 : ℤ) else (n : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ((n : ℤ) * ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) -
          ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ)) +
          (n : ℤ) := by
        rw [hlast_sum,
          Equiv.sum_comp (sigmaBPerm k)
            (fun j : Fin (2 * k) ↦ (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ))),
          Equiv.sum_comp (sigmaBPerm k) (fun j : Fin (2 * k) ↦
            (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ))]
    _ = (n : ℤ) * (∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) + 1) -
          ∑ j : Fin (2 * k), (-1 : ℤ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) + 1 : ℕ) : ℤ) := by
        ring

/-- Reality of the boundary sum: $(A_{s,B}^{(k)})^* = A_{s,B}^{(k)}$. -/
lemma fourierSumBoundary_real {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (plus : Bool) (s : ℤ) :
    star (fourierSumBoundary n k plus s) = fourierSumBoundary n k plus s := by
  rw [fourierSumBoundary_def, star_sum]
  symm
  refine Finset.sum_bij (fun r hr ↦ tauB r (Finset.mem_filter.mp hr).1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨tauB_mem_boundarySeqs r hr.1,
      (signature_tauB hn_even r hr.1).trans hr.2⟩
  · intro r₁ hr₁ r₂ hr₂ h
    have hr₁' := (Finset.mem_filter.mp hr₁).1
    have hr₂' := (Finset.mem_filter.mp hr₂).1
    calc r₁ = tauB (tauB r₁ hr₁') (tauB_mem_boundarySeqs r₁ hr₁') :=
          (tauB_involutive r₁ hr₁').symm
      _ = tauB (tauB r₂ hr₂') (tauB_mem_boundarySeqs r₂ hr₂') := by
          congr 1
      _ = r₂ := tauB_involutive r₂ hr₂'
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    have hsig := (Finset.mem_filter.mp hr).2
    refine ⟨tauB r hr', ?_, tauB_involutive r hr'⟩
    rw [Finset.mem_filter]
    exact ⟨tauB_mem_boundarySeqs r hr', (signature_tauB hn_even r hr').trans hsig⟩
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    rw [star_zpow₀, star_omega, _root_.inv_zpow, ← _root_.zpow_neg,
      weightedSignature_tauB hn_even r hr']
    have hexp : -((n : ℤ) * (signature r + 1) - weightedSignature r) =
        weightedSignature r + (n : ℤ) * (-(signature r + 1)) := by ring
    rw [hexp, omega_zpow_add_mul_n hn_even hn plus]

/-- Nonzero-signature Fourier identity: for even $n \ge 4$, any $k$, and every nonzero even
integer $s$ with $|s| < n$, $A_s^{(k)} = -(A_{-s}^{(k)})^*$. -/
theorem nonzero_signature_identity {n k : ℕ} (hn_even : Even n) (hn : 4 ≤ n)
    (plus : Bool) {s : ℤ}
    (hs_even : Even s) (hs_pos : 0 < |s|) (hs_lt : |s| < (n : ℤ)) :
    fourierSum n k plus s = -star (fourierSum n k plus (-s)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h1 : fourierSum n 0 plus s = 0 :=
      fourierSum_eq_zero_of_abs_gt n 0 plus (by rw [mul_zero, Nat.cast_zero]; exact hs_pos)
    have h2 : fourierSum n 0 plus (-s) = 0 :=
      fourierSum_eq_zero_of_abs_gt n 0 plus
        (by rw [mul_zero, Nat.cast_zero, abs_neg]; exact hs_pos)
    rw [h1, h2, star_zero, neg_zero]
  · have hk1 : 1 ≤ k := hk0
    let B : ℂ := fourierSum n k plus s + star (fourierSum n k plus (-s))
    have hB_real : star B = B := by
      have hI := fourierSumInternal_neg (k := k) hn_even hn plus s
      have hB1 : starRingEnd ℂ (fourierSumBoundary n k plus s) =
          fourierSumBoundary n k plus s :=
        fourierSumBoundary_real (k := k) hn_even hn plus s
      have hB2 : starRingEnd ℂ (fourierSumBoundary n k plus (-s)) =
          fourierSumBoundary n k plus (-s) :=
        fourierSumBoundary_real (k := k) hn_even hn plus (-s)
      dsimp [B]
      rw [fourierSum_eq_internal_add_boundary hk1 plus s,
        fourierSum_eq_internal_add_boundary hk1 plus (-s), ← hI]
      simp only [map_add, hB1, hB2, Complex.conj_conj]
      ring
    have hB_rot : B = (omega n plus) ^ s * star B := by
      have hs1 := fourierSum_reflection hn_even hn k plus s
      have hs2 := fourierSum_reflection hn_even hn k plus (-s)
      have hstar2 : star (fourierSum n k plus (-s)) =
          (omega n plus) ^ s * fourierSum n k plus (-s) := by
        have hconj := congrArg star hs2
        rw [star_mul, star_star, star_zpow₀, star_omega, _root_.inv_zpow, ← _root_.zpow_neg,
          neg_neg] at hconj
        exact hconj.trans (mul_comm _ _)
      dsimp [B]
      calc fourierSum n k plus s + star (fourierSum n k plus (-s))
          = (omega n plus) ^ s * star (fourierSum n k plus s) +
              (omega n plus) ^ s * fourierSum n k plus (-s) := by
            rw [← hs1, ← hstar2]
        _ = (omega n plus) ^ s *
              star (fourierSum n k plus s + star (fourierSum n k plus (-s))) := by
            rw [star_add, star_star, mul_add]
    have hB_mul : ((omega n plus) ^ s - 1) * B = 0 := by
      have hBeq : B = (omega n plus) ^ s * B := by
        calc B = (omega n plus) ^ s * star B := hB_rot
          _ = (omega n plus) ^ s * B := by rw [hB_real]
      calc ((omega n plus) ^ s - 1) * B = (omega n plus) ^ s * B - B := by ring
        _ = B - B := by rw [← hBeq]
        _ = 0 := sub_self B
    have hne : (omega n plus) ^ s - 1 ≠ 0 :=
      sub_ne_zero.mpr (omega_zpow_even_ne_one hn_even hn plus hs_even hs_pos hs_lt)
    have hB0 : B = 0 := (mul_eq_zero.mp hB_mul).resolve_left hne
    exact eq_neg_of_add_eq_zero_left hB0

end

end

end Papers.arxiv_2604_25807
