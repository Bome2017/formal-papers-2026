module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Papers.arxiv_2601_17105.PseudoDiffOp

/-!
# Coefficientwise Derivations and Formal Adjoint on `PseudoDiffOp`

This module extends `PseudoDiffOp` with:
1. Coefficientwise lifting `liftDeriv` of derivations commuting with $D$ (Section 3.2), preserving
   projections $(\cdot)_+$, $(\cdot)_-$, $(\cdot)_{\ge 1}$, and $(\cdot)_0$, and preserving
   commutators.
2. The formal adjoint anti-involution $P \mapsto P^\dagger$ on $\Psi(A, D)$ defined by
   $(\sum_k a_k D^k)^\dagger = \sum_k (-D)^k a_k^\dagger$ (`\eqref{eq:adjoint-def}`, Section 6.1),
   yielding a `StarRing (PseudoDiffOp D)` instance when $D$ commutes with the coefficient
   involution.

## Main declarations

- `PseudoDiffOp.liftDeriv`: coefficientwise lifting of a derivation $\partial$ commuting with $D$
  to a `RingDerivation (PseudoDiffOp D)`.
- `PseudoDiffOp.starOp`, `PseudoDiffOp.starOp_dPow`, `PseudoDiffOp.starOp_posPart`,
  `PseudoDiffOp.starOp_involutive`, `PseudoDiffOp.starOp_mul`, `PseudoDiffOp.starRingOfCommute`.

## Source correspondence

- Jean-Pierre Magnot, *"A Lorentzian $SU(3)$-covariant noncommutative KP hierarchy and
  hypercomplex gauge fields"*, `arXiv:2601.17105v1`, Section 3.2 (coefficientwise time derivations
  $\partial_{t_n}$) and Section 6.1 (`\eqref{eq:adjoint-def}`, formal adjoint on $\Psi(\A, D)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17105

open Finset

namespace PseudoDiffOp

/-! ### 1. Coefficientwise Lifting of Commuting Derivations -/

section LiftDeriv

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- Lift a derivation `d : RingDerivation A` commuting with `D` (`∀ a, d (D a) = D (d a)`)
coefficientwise to a `RingDerivation (PseudoDiffOp D)`. -/
def liftDeriv (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a)) :
    RingDerivation (PseudoDiffOp D) where
  toFun P :=
    { coeff := fun k ↦ d (P.coeff k)
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by rw [hN k hk, map_zero]⟩ }
  map_zero' := by ext k; simp
  map_add' P Q := by ext k; simp
  leibniz' P Q := by
    have hcomm_iter : ∀ (j : ℕ) (a : A), d ((D^[j]) a) = (D^[j]) (d a) := fun j a ↦
      Function.Commute.iterate_right hcomm j a
    rcases P.bddAbove with ⟨N, hN⟩; rcases Q.bddAbove with ⟨M, hM⟩
    have hdP : ∀ r : ℤ, N < r → d (P.coeff r) = 0 := fun r hr ↦ by rw [hN r hr, map_zero]
    have hdQ : ∀ s : ℤ, M < s → d (Q.coeff s) = 0 := fun s hs ↦ by rw [hM s hs, map_zero]
    ext k; simp only [coeff_add]
    rw [coeff_mul_eq P Q hN hM k, coeff_mul_eq _ Q hdP hM k, coeff_mul_eq P _ hN hdQ k,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hks : k ≤ r + s
    · simp only [hks, ↓reduceIte, map_zsmul, d.leibniz, hcomm_iter, smul_add]
    · simp [hks]

@[simp] theorem coeff_liftDeriv (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (P : PseudoDiffOp D) (k : ℤ) : (liftDeriv d hcomm P).coeff k = d (P.coeff k) := rfl

@[simp] theorem liftDeriv_posPart (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (P : PseudoDiffOp D) :
    liftDeriv d hcomm (posPart P) = posPart (liftDeriv d hcomm P) := by ext k; simp [apply_ite d]

@[simp] theorem liftDeriv_negPart (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (P : PseudoDiffOp D) :
    liftDeriv d hcomm (negPart P) = negPart (liftDeriv d hcomm P) := by ext k; simp [apply_ite d]

@[simp] theorem liftDeriv_strictPosPart (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (P : PseudoDiffOp D) :
    liftDeriv d hcomm (strictPosPart P) = strictPosPart (liftDeriv d hcomm P) := by
  ext k; simp [apply_ite d]

@[simp] theorem liftDeriv_constTerm (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (P : PseudoDiffOp D) : constTerm (liftDeriv d hcomm P) = d (constTerm P) := rfl

@[simp] theorem liftDeriv_dPow (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (m : ℤ) : liftDeriv d hcomm (dPow (D := D) m) = 0 := by ext k; simp [apply_ite d]

@[simp] theorem liftDeriv_ofCoeff (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (a : A) : liftDeriv d hcomm (ofCoeff (D := D) a) = ofCoeff (d a) := by
  ext k; simp [apply_ite d]

theorem liftDeriv_comm {d₁ d₂ : RingDerivation A}
    (h₁ : ∀ a : A, d₁ (D a) = D (d₁ a)) (h₂ : ∀ a : A, d₂ (D a) = D (d₂ a))
    (h₁₂ : ∀ a : A, d₁ (d₂ a) = d₂ (d₁ a)) (P : PseudoDiffOp D) :
    liftDeriv d₁ h₁ (liftDeriv d₂ h₂ P) = liftDeriv d₂ h₂ (liftDeriv d₁ h₁ P) := by
  ext k; exact h₁₂ (P.coeff k)

end LiftDeriv

/-! ### 2. Formal Adjoint Anti-Involution (`StarRing`) -/

section FormalAdjoint

variable {A : Type*} [Ring A] [StarRing A] {D : RingDerivation A}

private theorem negOneZPow_add (m n : ℤ) :
    ((-1 : ℤˣ) ^ (m + n)).val = ((-1 : ℤˣ) ^ m).val * ((-1 : ℤˣ) ^ n).val := by simp [zpow_add]

private theorem negOneZPow_natCast (n : ℕ) :
    ((-1 : ℤˣ) ^ (n : ℤ)).val = (-1 : ℤ) ^ n := by simp

private theorem negOneZPow_add_natCast (m : ℤ) (n : ℕ) :
    ((-1 : ℤˣ) ^ (m + (n : ℤ))).val = ((-1 : ℤˣ) ^ m).val * (-1 : ℤ) ^ n := by
  rw [negOneZPow_add, negOneZPow_natCast]

private theorem negOneZPow_mul_self (m : ℤ) :
    ((-1 : ℤˣ) ^ m).val * ((-1 : ℤˣ) ^ m).val = 1 := by
  rw [← negOneZPow_add, show m + m = (2 : ℤ) * m by ring, zpow_mul]; norm_num

private theorem negOneZPow_sub_natCast (m : ℤ) (n : ℕ) :
    ((-1 : ℤˣ) ^ (m - (n : ℤ))).val = ((-1 : ℤˣ) ^ m).val * (-1 : ℤ) ^ n := by
  have h : ((-1 : ℤˣ) ^ (m - (n : ℤ))).val * ((-1 : ℤˣ) ^ (n : ℤ)).val =
      ((-1 : ℤˣ) ^ m).val := by
    rw [← negOneZPow_add, sub_add_cancel]
  calc
    ((-1 : ℤˣ) ^ (m - (n : ℤ))).val
        = ((-1 : ℤˣ) ^ (m - (n : ℤ))).val * 1 := by ring
    _ = ((-1 : ℤˣ) ^ (m - (n : ℤ))).val *
          (((-1 : ℤˣ) ^ (n : ℤ)).val * ((-1 : ℤˣ) ^ (n : ℤ)).val) := by
        rw [negOneZPow_mul_self]
    _ = (((-1 : ℤˣ) ^ (m - (n : ℤ))).val * ((-1 : ℤˣ) ^ (n : ℤ)).val) *
          ((-1 : ℤˣ) ^ (n : ℤ)).val := by ring
    _ = ((-1 : ℤˣ) ^ m).val * (-1 : ℤ) ^ n := by rw [h, negOneZPow_natCast]

private theorem starSum_eq_of_le (P : PseudoDiffOp D) {N N' : ℤ}
    (hN : ∀ m : ℤ, N < m → P.coeff m = 0) (hNN' : N ≤ N') (k : ℤ) :
    (∑ j ∈ Finset.range (N - k + 1).toNat,
      ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j • (D^[j]) (star (P.coeff (k + j)))) =
    ∑ j ∈ Finset.range (N' - k + 1).toNat,
      ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j • (D^[j]) (star (P.coeff (k + j))) := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
  rw [Finset.mem_range] at hj hnot; simp [hN (k + j) (by omega)]

/-- Formal adjoint `P⋆` of `P = ∑_k a_k D^k`, defined by `(∑_k a_k D^k)⋆ = ∑_k (-D)^k a_k⋆`. -/
noncomputable def starOp (P : PseudoDiffOp D) : PseudoDiffOp D where
  coeff k :=
    ∑ j ∈ Finset.range (P.bddAbove.choose - k + 1).toNat,
      ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j • (D^[j]) (star (P.coeff (k + j)))
  bddAbove := by
    refine ⟨P.bddAbove.choose, fun k hk ↦ ?_⟩
    simp [show (P.bddAbove.choose - k + 1).toNat = 0 by omega]

theorem coeff_starOp_eq (P : PseudoDiffOp D) {N : ℤ}
    (hN : ∀ m : ℤ, N < m → P.coeff m = 0) (k : ℤ) :
    (starOp P).coeff k =
      ∑ j ∈ Finset.range (N - k + 1).toNat,
        ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j • (D^[j]) (star (P.coeff (k + j))) :=
  (starSum_eq_of_le P P.bddAbove.choose_spec (le_max_left _ N) k).trans
    (starSum_eq_of_le P hN (le_max_right _ N) k).symm

theorem coeff_starOp_bddAbove (P : PseudoDiffOp D) {N : ℤ}
    (hN : ∀ m : ℤ, N < m → P.coeff m = 0) {k : ℤ} (hk : N < k) :
    (starOp P).coeff k = 0 := by
  rw [coeff_starOp_eq P (N := N) hN k]; simp [show (N - k + 1).toNat = 0 by omega]

theorem starOp_zero : starOp (0 : PseudoDiffOp D) = 0 := by
  ext k; rw [coeff_starOp_eq 0 (N := 0) (fun _ _ ↦ rfl) k]; simp

theorem starOp_add (P Q : PseudoDiffOp D) : starOp (P + Q) = starOp P + starOp Q := by
  rcases (P + Q).bddAbove with ⟨N₁, hN₁⟩
  rcases P.bddAbove with ⟨N₂, hN₂⟩; rcases Q.bddAbove with ⟨N₃, hN₃⟩
  let N := max N₁ (max N₂ N₃)
  ext k
  rw [coeff_add,
    coeff_starOp_eq (P + Q) (N := N) (fun m hm ↦ hN₁ m (lt_of_le_of_lt (le_max_left _ _) hm)) k,
    coeff_starOp_eq P (N := N)
      (fun m hm ↦ hN₂ m (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm)) k,
    coeff_starOp_eq Q (N := N)
      (fun m hm ↦ hN₃ m (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm)) k]
  simp only [coeff_add, star_add, D.iterate_map_add, smul_add, Finset.sum_add_distrib]

theorem starOp_dPow (m : ℤ) :
    starOp (dPow (D := D) m) = ((-1 : ℤˣ) ^ m).val • dPow m := by
  have hm : ∀ r : ℤ, m < r → (dPow (D := D) m).coeff r = 0 := fun _ hr ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hr))
  ext k; rw [coeff_starOp_eq (dPow m) (N := m) hm k, coeff_zsmul, coeff_dPow]
  by_cases hkm : k = m
  · subst hkm; rw [show (k - k + 1).toNat = 1 by omega]; simp
  · by_cases hlt : m < k
    · rw [show (m - k + 1).toNat = 0 by omega]; simp [hkm]
    · have hmem : (m - k).toNat ∈ Finset.range (m - k + 1).toNat :=
        Finset.mem_range.mpr (by omega)
      rw [ite_eq_right (fun h ↦ absurd h hkm), zsmul_zero, Finset.sum_eq_single (m - k).toNat]
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (m - k).toNat = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [show k + ((m - k).toNat : ℤ) = m by omega, hj]; simp
      · intro j _ hj; simp [show k + (j : ℤ) ≠ m by omega]
      · intro hnot; exact absurd hmem hnot

theorem starOp_ofCoeff (a : A) :
    starOp (ofCoeff (D := D) a) = ofCoeff (star a) := by
  have h0 : ∀ r : ℤ, (0 : ℤ) < r → (ofCoeff (D := D) a).coeff r = 0 := fun _ hr ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hr))
  ext k; rw [coeff_starOp_eq (ofCoeff a) (N := 0) h0 k, coeff_ofCoeff]
  by_cases hk0 : k = 0
  · subst hk0; rw [show (0 - 0 + 1 : ℤ).toNat = 1 by omega]; simp
  · by_cases hpos : 0 < k
    · rw [show (0 - k + 1 : ℤ).toNat = 0 by omega]; simp [hk0]
    · have hmem : (-k).toNat ∈ Finset.range ((0 : ℤ) - k + 1).toNat :=
        Finset.mem_range.mpr (by omega)
      rw [ite_eq_right (fun h ↦ absurd h hk0), Finset.sum_eq_single (-k).toNat]
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (-k).toNat = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        have hg : gbinom (0 : ℤ) (-k).toNat = 0 := by rw [hj]; exact gbinom_zero_succ j
        simp only [show k + ((-k).toNat : ℤ) = 0 by omega, hg, zero_smul, smul_zero]
      · intro j _ hj; simp [show k + (j : ℤ) ≠ 0 by omega]
      · intro hnot; exact absurd hmem hnot

theorem starOp_posPart (P : PseudoDiffOp D) :
    starOp (posPart P) = posPart (starOp P) := by
  rcases (posPart P).bddAbove with ⟨N₁, hN₁⟩; rcases P.bddAbove with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  ext k
  rw [coeff_starOp_eq (posPart P) (N := N)
      (fun m hm ↦ hN₁ m (lt_of_le_of_lt (le_max_left _ _) hm)) k,
    coeff_posPart,
    coeff_starOp_eq P (N := N) (fun m hm ↦ hN₂ m (lt_of_le_of_lt (le_max_right _ _) hm)) k]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [show 0 ≤ k + (j : ℤ) by omega]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hkj : 0 ≤ k + (j : ℤ)
    · have hg : gbinom (k + (j : ℤ)) j = 0 := by
        rw [show k + (j : ℤ) = ((k + (j : ℤ)).toNat : ℤ) from (Int.toNat_of_nonneg hkj).symm]
        exact gbinom_ofNat_eq_zero (by omega)
      simp [hg]
    · simp [hkj]

/-- Involution property `starOp (starOp P) = P` when `D` commutes with `star`. -/
theorem starOp_involutive (hstar : ∀ a : A, D (star a) = star (D a))
    (P : PseudoDiffOp D) : starOp (starOp P) = P := by
  have hstar_iter : ∀ (j : ℕ) (a : A), (D^[j]) (star a) = star ((D^[j]) a) := fun j a ↦
    Function.Commute.iterate_left hstar j a
  rcases P.bddAbove with ⟨N, hN⟩
  ext k
  rw [coeff_starOp_eq (starOp P) (N := N) (fun _ hm ↦ coeff_starOp_bddAbove P hN hm) k]
  simp_rw [coeff_starOp_eq P (N := N) hN]
  simp only [star_sum, D.iterate_map_sum, D.iterate_map_zsmul, star_zsmul, ← hstar_iter, star_star,
    ← Function.iterate_add_apply, Finset.smul_sum, smul_smul]
  by_cases hNk : N < k
  · simp [show (N - k + 1).toNat = 0 by omega, hN k hNk]
  · let M := (N - k + 1).toNat
    trans (∑ n ∈ Finset.range M,
      (∑ i ∈ Finset.range (n + 1),
        ((-1 : ℤˣ) ^ (k + (i : ℤ))).val * gbinom (k + (i : ℤ)) i *
          ((-1 : ℤˣ) ^ (k + (n : ℤ))).val * gbinom (k + (n : ℤ)) (n - i)) •
        (D^[n]) (P.coeff (k + (n : ℤ))))
    · simp_rw [Finset.sum_smul, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        injection heq with heq1 hi; subst hi; dsimp only at heq1
        have hj : j₁ = j₂ := by omega
        subst hj; rfl
      · intro ⟨n, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨i, n - i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
      · intro ⟨i, j⟩ _
        simp only [Nat.add_sub_cancel_left,
          show k + (i : ℤ) + (j : ℤ) = k + ((i + j : ℕ) : ℤ) by push_cast; ring]
        congr 1; ring
    rw [show M = (N - k).toNat + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.zero_add, Nat.sub_self, gbinom_zero,
      Finset.sum_range_one, Function.iterate_zero, id_eq]
    rw [show ((-1 : ℤˣ) ^ k).val * 1 * ((-1 : ℤˣ) ^ k).val * 1 =
      ((-1 : ℤˣ) ^ k).val * ((-1 : ℤˣ) ^ k).val by ring, negOneZPow_mul_self, one_smul]
    apply add_eq_right.mpr; refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hvanish :
        (∑ i ∈ Finset.range (n + 1 + 1),
          ((-1 : ℤˣ) ^ (k + (i : ℤ))).val * gbinom (k + (i : ℤ)) i *
            ((-1 : ℤˣ) ^ (k + ((n + 1 : ℕ) : ℤ))).val *
            gbinom (k + ((n + 1 : ℕ) : ℤ)) (n + 1 - i)) = 0 := by
      have hterm : ∀ i : ℕ,
          ((-1 : ℤˣ) ^ (k + (i : ℤ))).val * gbinom (k + (i : ℤ)) i *
            ((-1 : ℤˣ) ^ (k + ((n + 1 : ℕ) : ℤ))).val *
            gbinom (k + ((n + 1 : ℕ) : ℤ)) (n + 1 - i) =
          ((-1 : ℤˣ) ^ (k + ((n + 1 : ℕ) : ℤ))).val * ((-1 : ℤˣ) ^ k).val *
            (gbinom (-k - 1) i * gbinom (k + ((n + 1 : ℕ) : ℤ)) (n + 1 - i)) := by
        intro i
        have hneg := gbinom_neg (k + 1) i
        rw [show -(k + 1) = -k - 1 by ring, show k + 1 + (i : ℤ) - 1 = k + (i : ℤ) by ring] at hneg
        rw [negOneZPow_add_natCast, hneg]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_range_gbinom_add (-k - 1) (k + ((n + 1 : ℕ) : ℤ)) (n + 1),
        show (-k - 1) + (k + ((n + 1 : ℕ) : ℤ)) = (n : ℤ) by push_cast; ring,
        gbinom_ofNat_eq_zero (Nat.lt_succ_self n)]; ring
    rw [hvanish, zero_smul]

/-- Key binomial identity for the anti-multiplicativity of the formal adjoint. -/
private theorem adjoint_mul_binom_identity {r s k : ℤ} {p q : ℕ}
    (hk : r + s - (p : ℤ) - (q : ℤ) = k) :
    (∑ a ∈ Finset.range (p + 1),
      ((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val *
        gbinom (k + (a : ℤ) + (q : ℤ)) (a + q) * gbinom r (p - a) *
        (Nat.choose (a + q) a : ℤ)) =
      ((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val *
        gbinom s p * gbinom (r + s - (p : ℤ)) q := by
  have hk' : k + (q : ℤ) = r + s - (p : ℤ) := by omega
  have hterm : ∀ a : ℕ,
      ((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val *
        gbinom (k + (a : ℤ) + (q : ℤ)) (a + q) * gbinom r (p - a) *
        (Nat.choose (a + q) a : ℤ) =
      ((-1 : ℤˣ) ^ (k + (q : ℤ))).val * gbinom (k + (q : ℤ)) q *
        (gbinom (-(k + (q : ℤ) + 1)) a * gbinom r (p - a)) := by
    intro a
    have hsplit := gbinom_mul_choose (k + (a : ℤ) + (q : ℤ)) a q
    rw [show k + (a : ℤ) + (q : ℤ) - (a : ℕ) = k + (q : ℤ) by ring] at hsplit
    have hneg := gbinom_neg (k + (q : ℤ) + 1) a
    rw [show k + (q : ℤ) + 1 + (a : ℤ) - 1 = k + (a : ℤ) + (q : ℤ) by ring] at hneg
    have hpow :
        ((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val =
          ((-1 : ℤˣ) ^ (k + (q : ℤ))).val * (-1 : ℤ) ^ a := by
      rw [show k + (a : ℤ) + (q : ℤ) = (k + (q : ℤ)) + (a : ℤ) by ring, negOneZPow_add_natCast]
    calc ((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val *
          gbinom (k + (a : ℤ) + (q : ℤ)) (a + q) * gbinom r (p - a) *
          (Nat.choose (a + q) a : ℤ)
        = ((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val *
            (gbinom (k + (a : ℤ) + (q : ℤ)) (a + q) * (Nat.choose (a + q) a : ℤ)) *
            gbinom r (p - a) := by ac_rfl
      _ = ((-1 : ℤˣ) ^ (k + (q : ℤ))).val * gbinom (k + (q : ℤ)) q *
            ((-1 : ℤ) ^ a * gbinom (k + (a : ℤ) + (q : ℤ)) a) * gbinom r (p - a) := by
          rw [hsplit, hpow]; ac_rfl
      _ = (((-1 : ℤˣ) ^ (k + (q : ℤ))).val * gbinom (k + (q : ℤ)) q) *
            (gbinom (-(k + (q : ℤ) + 1)) a * gbinom r (p - a)) := by
          rw [← hneg]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_range_gbinom_add (-(k + (q : ℤ) + 1)) r p,
    show -(k + (q : ℤ) + 1) + r = -(s - (p : ℤ) + 1) by omega,
    gbinom_neg (s - (p : ℤ) + 1) p, show s - (p : ℤ) + 1 + (p : ℤ) - 1 = s by ring, hk',
    negOneZPow_sub_natCast, negOneZPow_add]
  have hsq : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by rw [← mul_pow]; norm_num
  calc ((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val * (-1 : ℤ) ^ p *
        gbinom (r + s - (p : ℤ)) q * ((-1 : ℤ) ^ p * gbinom s p)
      = ((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val * ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) *
          gbinom s p * gbinom (r + s - (p : ℤ)) q := by ac_rfl
    _ = _ := by simp [hsq]

private def starMulSum (P Q : PseudoDiffOp D) (N M k : ℤ) : A :=
  let J := (N + M - k + 1).toNat
  ∑ r ∈ Finset.Icc (k - M) N, ∑ s ∈ Finset.Icc (k - N) M,
    ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range J,
      if r + s - (p : ℤ) - (q : ℤ) = k then
        (((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val * gbinom s p * gbinom (r + s - p) q) •
          ((D^[p]) (star (Q.coeff s)) * (D^[q]) (star (P.coeff r)))
      else 0

private def starMulRhsTerm (P Q : PseudoDiffOp D) (u v k : ℤ) (p' q' : ℕ) : A :=
  if k ≤ u + v then
    (((-1 : ℤˣ) ^ (v + (q' : ℤ))).val * ((-1 : ℤˣ) ^ (u + (p' : ℤ))).val *
      gbinom (u + (p' : ℤ)) p' *
      (gbinom u (u + v - k).toNat * gbinom (v + (q' : ℤ)) q')) •
      ((D^[p']) (star (Q.coeff (u + (p' : ℤ)))) *
        (D^[(u + v - k).toNat + q']) (star (P.coeff (v + (q' : ℤ)))))
  else 0

/-- Anti-multiplicativity `starOp (P * Q) = starOp Q * starOp P` when `D` commutes with `star`. -/
theorem starOp_mul (hstar : ∀ a : A, D (star a) = star (D a))
    (P Q : PseudoDiffOp D) : starOp (P * Q) = starOp Q * starOp P := by
  have hstar_iter : ∀ (j : ℕ) (a : A), (D^[j]) (star a) = star ((D^[j]) a) := fun j a ↦
    Function.Commute.iterate_left hstar j a
  rcases P.bddAbove with ⟨N, hN⟩; rcases Q.bddAbove with ⟨M, hM⟩
  have hPQ : ∀ u : ℤ, N + M < u → (P * Q).coeff u = 0 :=
    fun _ hu ↦ coeff_mul_bddAbove P Q hN hM hu
  ext k
  let J := (N + M - k + 1).toNat
  have hcommon : (starOp (P * Q)).coeff k = starMulSum P Q N M k := by
    rw [coeff_starOp_eq (P * Q) (N := N + M) hPQ k]
    simp_rw [coeff_mul_eq P Q hN hM]
    have hwid :
        (∑ j ∈ Finset.range J,
          ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j •
            (D^[j]) (star (∑ r ∈ Finset.Icc (k + (j : ℤ) - M) N,
              ∑ s ∈ Finset.Icc (k + (j : ℤ) - N) M,
                if k + (j : ℤ) ≤ r + s then
                  gbinom r (r + s - (k + (j : ℤ))).toNat •
                    (P.coeff r * (D^[(r + s - (k + (j : ℤ))).toNat]) (Q.coeff s))
                else 0))) =
        ∑ j ∈ Finset.range J,
          ((-1 : ℤˣ) ^ (k + j)).val • gbinom (k + j) j •
            (D^[j]) (star (∑ r ∈ Finset.Icc (k - M) N,
              ∑ s ∈ Finset.Icc (k - N) M,
                if k + (j : ℤ) ≤ r + s then
                  gbinom r (r + s - (k + (j : ℤ))).toNat •
                    (P.coeff r * (D^[(r + s - (k + (j : ℤ))).toNat]) (Q.coeff s))
                else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 4
      apply Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left (by omega))
      · intro r hr
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hr
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        simp [show ¬(k + (j : ℤ) ≤ r + s) by omega]
      · intro r hr
        refine Finset.sum_subset
            (Finset.Icc_subset_Icc_left (a₁ := k - N) (a₂ := k + (j : ℤ) - N) (b := M) (by omega))
            fun s hs hnot ↦ ?_
        rw [Finset.mem_Icc] at hr hs hnot
        simp [show ¬(k + (j : ℤ) ≤ r + s) by omega]
    rw [hwid]
    simp only [star_sum, D.iterate_map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    unfold starMulSum; dsimp only
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hr hs
    trans (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range J, ∑ a ∈ Finset.range (p + 1),
      if r + s - (p : ℤ) - (q : ℤ) = k then
        (((-1 : ℤˣ) ^ (k + (a : ℤ) + (q : ℤ))).val *
          gbinom (k + (a : ℤ) + (q : ℤ)) (a + q) * gbinom r (p - a) *
          (Nat.choose (a + q) a : ℤ)) •
          ((D^[p]) (star (Q.coeff s)) * (D^[q]) (star (P.coeff r)))
      else 0)
    · trans (∑ i ∈ Finset.range J, ∑ a ∈ Finset.range (i + 1),
        if k + (i : ℤ) ≤ r + s then
          (((-1 : ℤˣ) ^ (k + (i : ℤ))).val * gbinom (k + (i : ℤ)) i *
            gbinom r (r + s - (k + (i : ℤ))).toNat * (Nat.choose i a : ℤ)) •
            ((D^[(r + s - (k + (i : ℤ))).toNat + a]) (star (Q.coeff s)) *
              (D^[i - a]) (star (P.coeff r)))
        else 0)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hki : k + (i : ℤ) ≤ r + s
        · simp only [hki, ↓reduceIte, star_zsmul, star_mul,
            hstar_iter, D.iterate_map_zsmul, D.iterate_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Function.iterate_add_apply, Nat.add_comm (r + s - (k + (i : ℤ))).toNat a,
            smul_smul, smul_smul, ← natCast_zsmul]; ring_nf; rw [smul_smul]
        · simp [hki]
      · simp_rw [Finset.sum_sigma']
        refine sum_ite_bij _ _ _ _ _ _
          (fun x ↦ ⟨(r + s - (k + (x.1 : ℤ))).toNat + x.2, ⟨x.1 - x.2, x.2⟩⟩)
          (fun y ↦ ⟨y.2.2 + y.2.1, y.2.2⟩)
          (by
            rintro ⟨i, a⟩ hx hki
            simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
            dsimp only at hx hki ⊢
            have ha_le : a ≤ i := Nat.lt_succ_iff.mp hx.2
            have hadd : a + (i - a) = i := Nat.add_sub_of_le ha_le
            have hki' : k + (i : ℤ) = k + (a : ℤ) + ((i - a : ℕ) : ℤ) := by omega
            refine ⟨⟨by omega, by omega, by omega⟩, by omega, ?_, ?_⟩
            · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
            · simp [hadd, hki'])
          (by
            rintro ⟨p, q, a⟩ hy heq
            simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
            dsimp only at hy heq ⊢
            have ha_le : a ≤ p := Nat.lt_succ_iff.mp hy.2.2
            refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
            simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega)
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases heq : r + s - (p : ℤ) - (q : ℤ) = k
    · simp only [heq, ↓reduceIte]; rw [← Finset.sum_smul]; congr 1
      exact adjoint_mul_binom_identity heq
    · simp [heq]
  rw [hcommon, coeff_mul_eq (starOp Q) (starOp P)
    (fun _ hu ↦ coeff_starOp_bddAbove Q hM hu) (fun _ hv ↦ coeff_starOp_bddAbove P hN hv) k]
  simp_rw [coeff_starOp_eq Q (N := M) hM, coeff_starOp_eq P (N := N) hN, D.iterate_map_sum]
  unfold starMulSum; dsimp only
  have hrhs1 :
      (∑ u ∈ Finset.Icc (k - N) M, ∑ v ∈ Finset.Icc (k - M) N,
        if k ≤ u + v then
          gbinom u (u + v - k).toNat •
            ((∑ p' ∈ Finset.range (M - u + 1).toNat,
              ((-1 : ℤˣ) ^ (u + (p' : ℤ))).val • gbinom (u + (p' : ℤ)) p' •
                (D^[p']) (star (Q.coeff (u + (p' : ℤ))))) *
              ∑ q' ∈ Finset.range (N - v + 1).toNat,
                (D^[(u + v - k).toNat]) (((-1 : ℤˣ) ^ (v + (q' : ℤ))).val •
                  gbinom (v + (q' : ℤ)) q' • (D^[q']) (star (P.coeff (v + (q' : ℤ))))))
        else 0) =
      ∑ r ∈ Finset.Icc (k - M) N, ∑ s ∈ Finset.Icc (k - N) M,
        ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range J, ∑ q' ∈ Finset.range (q + 1),
          if r + s - (p : ℤ) - (q : ℤ) = k then
            (((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val *
              gbinom s p * (gbinom (s - (p : ℤ)) (q - q') * gbinom r q')) •
              ((D^[p]) (star (Q.coeff s)) * (D^[q]) (star (P.coeff r)))
          else 0 := by
    trans (∑ u ∈ Finset.Icc (k - N) M, ∑ v ∈ Finset.Icc (k - M) N,
      ∑ p' ∈ Finset.range (M - u + 1).toNat, ∑ q' ∈ Finset.range (N - v + 1).toNat,
        starMulRhsTerm P Q u v k p' q')
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hkuv : k ≤ u + v
      · simp only [hkuv, ↓reduceIte, Finset.sum_mul, starMulRhsTerm]
        simp only [Finset.mul_sum, Finset.smul_sum, D.iterate_map_zsmul,
          ← Function.iterate_add_apply, mul_smul_comm, smul_mul_assoc, smul_smul]
        refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
        congr 1; ring
      · simp [hkuv, starMulRhsTerm]
    · unfold starMulRhsTerm; simp_rw [Finset.sum_sigma']
      refine sum_ite_bij _ _ _ _ _ _
        (fun x ↦ ⟨x.2.1 + (x.2.2.2 : ℤ), ⟨x.1 + (x.2.2.1 : ℤ),
          ⟨x.2.2.1, ⟨(x.1 + x.2.1 - k).toNat + x.2.2.2, x.2.2.2⟩⟩⟩⟩)
        (fun y ↦ ⟨y.2.1 - (y.2.2.1 : ℤ), ⟨y.1 - (y.2.2.2.2 : ℤ),
          ⟨y.2.2.1, y.2.2.2.2⟩⟩⟩)
        (by
          rintro ⟨u, v, p', q'⟩ hx hkuv
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
          dsimp only at hx hkuv ⊢
          have hsub : (u + v - k).toNat + q' - q' = (u + v - k).toNat :=
            Nat.add_sub_cancel_right _ _
          have hu' : u + (p' : ℤ) - (p' : ℤ) = u := add_sub_cancel_right u p'
          refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, ?_, ?_⟩
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
            exact ⟨by omega, by omega⟩
          · simp [hsub, hu'])
        (by
          rintro ⟨r, s, p, q, q'⟩ hy heq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy ⊢
          dsimp only at hy heq ⊢
          have hq'_le : q' ≤ q := Nat.lt_succ_iff.mp hy.2.2.2.2
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, ?_⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          refine ⟨by omega, by omega, trivial, ?_⟩
          have hdiff : s - (p : ℤ) + (r - (q' : ℤ)) - k = ((q - q' : ℕ) : ℤ) := by omega
          rw [hdiff, Int.toNat_natCast, Nat.sub_add_cancel hq'_le])
  rw [hrhs1]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases heq : r + s - (p : ℤ) - (q : ℤ) = k
  · simp only [heq, ↓reduceIte]; rw [← Finset.sum_smul]; congr 1
    have hassoc :
        (∑ q' ∈ Finset.range (q + 1),
          ((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val * gbinom s p *
            (gbinom (s - (p : ℤ)) (q - q') * gbinom r q')) =
        ∑ q' ∈ Finset.range (q + 1),
          (((-1 : ℤˣ) ^ r).val * ((-1 : ℤˣ) ^ s).val * gbinom s p) *
            (gbinom (s - (p : ℤ)) (q - q') * gbinom r q') :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hassoc, ← Finset.mul_sum]
    have hcv :
        (∑ q' ∈ Finset.range (q + 1), gbinom (s - (p : ℤ)) (q - q') * gbinom r q') =
          gbinom (r + s - (p : ℤ)) q := by
      have hrefl :=
        Finset.sum_range_reflect (fun x ↦ gbinom (s - (p : ℤ)) (q - x) * gbinom r x) (q + 1)
      have hswap := sum_range_gbinom_add (s - (p : ℤ)) r q
      rw [show s - (p : ℤ) + r = r + s - (p : ℤ) by ring] at hswap
      rw [← hrefl, ← hswap]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hx_le]
    rw [hcv]
  · simp [heq]

/-- Construct a `StarRing (PseudoDiffOp D)` instance from a `StarRing A` structure commuting with
`D` (`∀ a, D (star a) = star (D a)`). -/
@[instance_reducible]
noncomputable def starRingOfCommute (hstar : ∀ a : A, D (star a) = star (D a)) :
    StarRing (PseudoDiffOp D) where
  star := starOp; star_involutive := starOp_involutive hstar
  star_mul := starOp_mul hstar; star_add := starOp_add

noncomputable instance [Fact (∀ a : A, D (star a) = star (D a))] : StarRing (PseudoDiffOp D) :=
  starRingOfCommute Fact.out

@[simp] theorem star_dPow [Fact (∀ a : A, D (star a) = star (D a))] (k : ℤ) :
    star (dPow (D := D) k) = ((-1 : ℤˣ) ^ k).val • dPow k := starOp_dPow k

@[simp] theorem star_ofCoeff [Fact (∀ a : A, D (star a) = star (D a))] (a : A) :
    star (ofCoeff (D := D) a) = ofCoeff (star a) := starOp_ofCoeff a

@[simp] theorem star_posPart [Fact (∀ a : A, D (star a) = star (D a))] (P : PseudoDiffOp D) :
    star (posPart P) = posPart (star P) := starOp_posPart P

@[simp] theorem star_negPart [Fact (∀ a : A, D (star a) = star (D a))] (P : PseudoDiffOp D) :
    star (negPart P) = negPart (star P) := by
  have h1 : star P = star (posPart P) + star (negPart P) := by
    conv_lhs => rw [eq_posPart_add_negPart P, star_add]
  have h2 : star P = star (posPart P) + negPart (star P) := by
    rw [star_posPart]; exact eq_posPart_add_negPart (star P)
  exact add_left_cancel (h1.symm.trans h2)

theorem constTerm_star_ofCoeff [Fact (∀ a : A, D (star a) = star (D a))] (a : A) :
    constTerm (star (ofCoeff (D := D) a)) = star a := by simp

theorem constTerm_star_negPart [Fact (∀ a : A, D (star a) = star (D a))]
    (P : PseudoDiffOp D) : constTerm (star (negPart P)) = 0 := by simp

end FormalAdjoint

end PseudoDiffOp

end Papers.arxiv_2601_17105
