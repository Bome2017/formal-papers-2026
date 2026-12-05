module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Quang Ham, Dung The Tran,
   "Erdős--Falconer distance conjecture from an analytic perspective", arXiv:2607.05926,
   https://arxiv.org/abs/2607.05926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05926.Defs
public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Analytic Preliminaries and Frequency-Shell Gram Matrices

Section 2 of `arXiv:2607.05926` (Le Quang Ham and Dung The Tran,
*Erdős--Falconer distance conjecture from an analytic perspective*):

- `zero_incidence_bound`: zero-distance incidence bound for
  `distCount 0 A B` in `Fin (2 * m) → K` (with explicit constant `C_m = 1`).
- `sum_freqSphere_addChar`: shell eigenvalue evaluation
  `∑ ξ ∈ freqSphere m s, e (-(z ⬝ᵥ ξ)) = q^(2m-1) 1_{z=0} + ε_m q^(m-1) K(s Q(z))`.
- `freqGramMatrix_posSemidef`: positive semidefiniteness of the
  `2 × 2` frequency-shell Gram matrix `freqGramMatrix m e E F s`, with entry nonnegativity and
  Cauchy--Schwarz bound `‖A_s^{E,F}‖^2 ≤ Re(A_s^E) * Re(A_s^F)`.
- `gramSelfEntry_eq`, `gramCrossEntry_eq`, `gram_kloosterman_expansion`: Kloosterman expansions
  for `A_s^E`, `A_s^F`, and
  `A_s^{E,F}`, together with reality of `A_s^{E,F}`.

## Main declarations

- `Papers.arxiv_2607_05926.zero_incidence_bound`
- `Papers.arxiv_2607_05926.sum_freqSphere_addChar`
- `Papers.arxiv_2607_05926.freqGramMatrix_posSemidef`
- `Papers.arxiv_2607_05926.gramSelfEntry_eq`
- `Papers.arxiv_2607_05926.gramCrossEntry_eq`
- `Papers.arxiv_2607_05926.gram_kloosterman_expansion`

## Source correspondence

- `Erdos--Falconer_distance_conjecture_from_an_analytic_perspective.tex` (`arXiv:2607.05926`),
  Section 2:
  - `\label{lem:zero-incidence}`: `zero_incidence_bound`.
  - `\label{lem:shell-eigenvalue}`: `sum_freqSphere_addChar`.
  - `\label{lem:frequency-gram-psd}`: `freqGramMatrix_posSemidef`,
    `gramSelfEntry_re_nonneg`, `norm_gramCrossEntry_sq_le`.
  - `\label{lem:gram-kloosterman-expansion}`: `gramSelfEntry_eq`, `gramCrossEntry_eq`,
    `gram_kloosterman_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05926

open PaperLib.FiniteFieldDistance

/-! ### Zero-distance incidence bound -/

section ZeroIncidence

/-- Bridge between the pair-filter count `{(a, b) ∈ A × B : Q(a - b) = 0}` and `distCount 0 A B`. -/
theorem card_zeroDistPairs_eq_distCount {K : Type*} [CommRing K] [DecidableEq K]
    (d : ℕ) (A B : Finset (Fin d → K)) :
    ((A ×ˢ B).filter (fun p ↦ quadNormSq (p.1 - p.2) = 0)).card = distCount (0 : K) A B := rfl

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Explicit zero-distance incidence bound with constant `1`: for any finite field `K` of odd
characteristic, `m : ℕ`, and `A, B ⊂ K^{2m}`,
`distCount 0 A B ≤ |A| |B| / q + q^m (|A| |B|)^{1/2}`. -/
theorem zero_incidence_bound_one (hK : ringChar K ≠ 2) (m : ℕ)
    (A B : Finset (Fin (2 * m) → K)) :
    (distCount (0 : K) A B : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card K : ℝ) ^ m * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  let q : ℝ := (Fintype.card K : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := sum_distCount_sub_sq_le hK (2 * m) A B
  have h0 : ((distCount (0 : K) A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) / q) ^ 2 ≤
      ∑ t : K, ((distCount t A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) / q) ^ 2 :=
    Finset.single_le_sum
      (f := fun t : K ↦ ((distCount t A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) / q) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : K))
  have hfac : (q - 1) / q * q ^ (2 * m) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      (q ^ m * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
    have hq1 : (q - 1) / q ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    have hnn : 0 ≤ q ^ (2 * m) * ((A.card : ℝ) * (B.card : ℝ)) := by positivity
    calc (q - 1) / q * q ^ (2 * m) * ((A.card : ℝ) * (B.card : ℝ))
        = ((q - 1) / q) * (q ^ (2 * m) * ((A.card : ℝ) * (B.card : ℝ))) := by ring
      _ ≤ 1 * (q ^ (2 * m) * ((A.card : ℝ) * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hq1 hnn
      _ = (q ^ m * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
          rw [one_mul, mul_pow, ← pow_mul, mul_comm m 2,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hsq : ((distCount (0 : K) A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) / q) ^ 2 ≤
      (q ^ m * Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) ^ 2 :=
    h0.trans (hsum.trans hfac)
  linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]

/-- Existential zero-distance incidence bound: for every `m : ℕ`, there exists `C_m > 0`
depending only on `m` satisfying the zero-distance incidence bound across all odd-characteristic
finite fields. -/
theorem zero_incidence_bound (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (A B : Finset (Fin (2 * m) → K)),
        (((A ×ˢ B).filter (fun p ↦ quadNormSq (p.1 - p.2) = 0)).card : ℝ) ≤
          (A.card : ℝ) * (B.card : ℝ) / (Fintype.card K : ℝ) +
            C_m * (Fintype.card K : ℝ) ^ m * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  refine ⟨1, one_pos, fun K _ _ _ hK A B ↦ ?_⟩
  rw [one_mul, card_zeroDistPairs_eq_distCount]
  exact zero_incidence_bound_one hK m A B

end ZeroIncidence

/-! ### Quadratic shell eigenvalue evaluation -/

section ShellEigenvalue

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Quadratic frequency-shell eigenvalue evaluation: for `m ≥ 1`, `s ∈ K^×`, and `z ∈ K^{2m}`,
`∑ ξ ∈ Σ_s, χ(-z · ξ) = q^{2m-1} 1_{z=0} + ε_m q^{m-1} K(s Q(z))`. -/
theorem sum_freqSphere_addChar (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ≠ 0) (z : Fin (2 * m) → K) :
    ∑ xi ∈ freqSphere m s, e (-(z ⬝ᵥ xi)) =
      (if z = 0 then (Fintype.card K : ℂ) ^ (2 * m - 1) else 0) +
        (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) *
          AddChar.kloostermanSum e 1 (s * quadNormSq z) := by
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have h4 : (4 : K) ≠ 0 := by
    simpa [show (4 : K) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hsum_vec :
      ∑ xi ∈ freqSphere m s, e (-(z ⬝ᵥ xi)) =
        (Fintype.card K : ℂ) ^ (2 * m) * vecFourier e (sphereIndicator (2 * m) (4 * s)) z := by
    rw [vecFourier_def]
    have hpow : (Fintype.card K : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq
    rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul, freqSphere_def]
    rw [← Finset.sum_subset (Finset.subset_univ (sphere (2 * m) (4 * s)))]
    · refine Finset.sum_congr rfl fun xi hxi ↦ ?_
      simp [sphereIndicator_eq_ite, mem_sphere_iff.mp hxi, dotProduct_comm]
    · intro xi _ hxi
      have hne : quadNormSq xi ≠ 4 * s := mt mem_sphere_iff.mpr hxi
      simp [sphereIndicator_eq_ite, hne]
  rw [hsum_vec, vecFourier_sphereIndicator_eq_add_sphereFourierDeviation hK hprim (2 * m) (4 * s) z,
    mul_add]
  congr 1
  · split_ifs with hz
    · conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hq, mul_one]
    · rw [mul_zero]
  · rw [sphereFourierDeviation_def]
    have hχ₁ : (quadraticChar K).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hK)
    have hχ₂ : ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
      (quadraticChar_isQuadratic K).comp (Int.castRingHom ℂ)
    have hG2 : gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)) e ^ 2 =
        ((quadraticChar K (-1) : ℤ) : ℂ) * (Fintype.card K : ℂ) := by
      simpa [MulChar.ringHomComp_apply] using gaussSum_sq hχ₁ hχ₂ hprim
    have hG2m : gaussSum ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)) e ^ (2 * m) =
        (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ m := by
      rw [pow_mul, hG2, mul_pow, epsSign_def]
      push_cast
      rfl
    have hχ_even (u : K) (hu : u ≠ 0) :
        ((quadraticChar K (-u) : ℤ) : ℂ) ^ (2 * m) = 1 := by
      have hsq : ((quadraticChar K (-u) : ℤ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr hu)
      rw [pow_mul, hsq, one_pow]
    have hsum_K :
        ∑ u ∈ Finset.univ.erase (0 : K),
            ((quadraticChar K (-u) : ℤ) : ℂ) ^ (2 * m) * e (4 * s * u + quadNormSq z / (4 * u)) =
          AddChar.kloostermanSum e 1 (s * quadNormSq z) := by
      have hdrop :
          ∑ u ∈ Finset.univ.erase (0 : K),
              ((quadraticChar K (-u) : ℤ) : ℂ) ^ (2 * m) *
                e (4 * s * u + quadNormSq z / (4 * u)) =
            ∑ u ∈ Finset.univ.erase (0 : K), e (4 * s * u + quadNormSq z / (4 * u)) :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [hχ_even u (Finset.mem_erase.mp hu).1, one_mul]
      rw [hdrop, AddChar.kloostermanSum_def]
      let c : Kˣ := Units.mk0 (4 * s) (mul_ne_zero h4 hs)
      refine Finset.sum_bij (fun u hu ↦ c * Units.mk0 u (Finset.mem_erase.mp hu).1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          have h1 := Units.ext_iff.mp (mul_left_cancel h)
          simpa using h1)
        (fun r _ ↦ ⟨((c⁻¹ * r : Kˣ) : K), Finset.mem_erase.mpr
          ⟨Units.ne_zero _, Finset.mem_univ _⟩, by
          simp only [Units.mk0_val]
          ext; simp⟩)
        (fun u hu ↦ ?_)
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      have hcu : ((c * Units.mk0 u hu0 : Kˣ) : K) = 4 * s * u := rfl
      have hcu_inv : ((↑(c * Units.mk0 u hu0)⁻¹ : Kˣ) : K) = (4 * s * u)⁻¹ := by
        simp [Units.val_inv_eq_inv_val, c]
      rw [hcu, hcu_inv, one_mul]
      congr 1
      field_simp [hs, h4, hu0]
    rw [hsum_K, hG2m]
    have hpow_pref :
        (Fintype.card K : ℂ) ^ (2 * m) *
            (((Fintype.card K : ℂ) ^ (2 * m + 1))⁻¹ *
              ((epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ m)) =
          (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [pow_succ (Fintype.card K : ℂ) (2 * m), mul_inv]
      conv_lhs =>
        arg 2; arg 2; arg 2
        rw [hm_eq, pow_succ]
      have hpow2m : (Fintype.card K : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq
      field_simp [hq, hpow2m]
    calc (Fintype.card K : ℂ) ^ (2 * m) *
          (((Fintype.card K : ℂ) ^ (2 * m + 1))⁻¹ *
            ((epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ m) *
            AddChar.kloostermanSum e 1 (s * quadNormSq z))
        = ((Fintype.card K : ℂ) ^ (2 * m) *
            (((Fintype.card K : ℂ) ^ (2 * m + 1))⁻¹ *
              ((epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ m))) *
            AddChar.kloostermanSum e 1 (s * quadNormSq z) := by ring
      _ = (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) *
            AddChar.kloostermanSum e 1 (s * quadNormSq z) := by rw [hpow_pref]

end ShellEigenvalue

/-! ### Positive semidefiniteness of frequency-shell Gram matrices -/

section GramPosSemidef

open scoped ComplexOrder

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Every diagonal Gram entry `A_s^E` is real (`im = 0`). -/
theorem gramSelfEntry_im_eq_zero (m : ℕ) (e : AddChar K ℂ)
    (E : Finset (Fin (2 * m) → K)) (s : K) :
    (gramSelfEntry m e E s).im = 0 := by
  rw [gramSelfEntry_def, gramCrossEntry_def]
  have hsum_eq :
      ∑ xi ∈ freqSphere m s,
        unnormalizedFourier (2 * m) e (finsetIndicator E) xi *
          star (unnormalizedFourier (2 * m) e (finsetIndicator E) xi) =
        ((∑ xi ∈ freqSphere m s,
          ‖unnormalizedFourier (2 * m) e (finsetIndicator E) xi‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun xi _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  have hcoeff :
      (((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹).im = 0 := by
    have heq : ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ =
        ((((E.card : ℝ) * (Fintype.card K : ℝ) ^ (m - 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_im]
  rw [hsum_eq, Complex.mul_im, hcoeff, Complex.ofReal_im]
  ring

/-- Every diagonal Gram entry `A_s^E` has nonnegative real part. -/
theorem gramSelfEntry_re_nonneg (m : ℕ) (e : AddChar K ℂ)
    (E : Finset (Fin (2 * m) → K)) (s : K) :
    0 ≤ (gramSelfEntry m e E s).re := by
  rw [gramSelfEntry_def, gramCrossEntry_def]
  have hsum_eq :
      ∑ xi ∈ freqSphere m s,
        unnormalizedFourier (2 * m) e (finsetIndicator E) xi *
          star (unnormalizedFourier (2 * m) e (finsetIndicator E) xi) =
        ((∑ xi ∈ freqSphere m s,
          ‖unnormalizedFourier (2 * m) e (finsetIndicator E) xi‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun xi _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  have heq : ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ =
      ((((E.card : ℝ) * (Fintype.card K : ℝ) ^ (m - 1))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum_eq, heq, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- The `2 × 2` frequency-shell Gram matrix `freqGramMatrix m e E F s` is Hermitian for any
`E, F ⊂ K^{2m}`. -/
theorem freqGramMatrix_isHermitian (m : ℕ) (e : AddChar K ℂ)
    (E F : Finset (Fin (2 * m) → K)) (s : K) :
    (freqGramMatrix m e E F s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.conjTranspose_apply, freqGramMatrix_apply]
  · exact Complex.conj_eq_iff_im.mpr (gramSelfEntry_im_eq_zero m e E s)
  · simp
  · exact Complex.conj_eq_iff_im.mpr (gramSelfEntry_im_eq_zero m e F s)

/-- Positive semidefiniteness of the frequency-shell Gram matrix: for `E, F ⊂ K^{2m}` with
`|E| = |F|` and `s ∈ K`, `freqGramMatrix m e E F s` is positive semidefinite. -/
theorem freqGramMatrix_posSemidef (m : ℕ) (e : AddChar K ℂ)
    {E F : Finset (Fin (2 * m) → K)} (hcard : E.card = F.card) (s : K) :
    (freqGramMatrix m e E F s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (freqGramMatrix_isHermitian m e E F s) fun x ↦ ?_
  let c : ℝ := ((E.card : ℝ) * (Fintype.card K : ℝ) ^ (m - 1))⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_coe : ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ = (c : ℂ) := by
    simp only [c]; push_cast; rfl
  have hcF_coe : ((F.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ = (c : ℂ) := by
    rw [← hcard, hc_coe]
  let fE : (Fin (2 * m) → K) → ℂ := unnormalizedFourier (2 * m) e (finsetIndicator E)
  let fF : (Fin (2 * m) → K) → ℂ := unnormalizedFourier (2 * m) e (finsetIndicator F)
  have hquad :
      star x ⬝ᵥ (freqGramMatrix m e E F s).mulVec x =
        ((c * ∑ xi ∈ freqSphere m s, ‖star (x 0) * fE xi + star (x 1) * fF xi‖ ^ 2 : ℝ) : ℂ) := by
    have hexpand :
        star x ⬝ᵥ (freqGramMatrix m e E F s).mulVec x =
          star (x 0) * gramSelfEntry m e E s * x 0 +
            star (x 0) * gramCrossEntry m e E F s * x 1 +
            star (x 1) * star (gramCrossEntry m e E F s) * x 0 +
            star (x 1) * gramSelfEntry m e F s * x 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, freqGramMatrix_apply]
      ring
    have hE : gramSelfEntry m e E s = (c : ℂ) * ∑ xi ∈ freqSphere m s, fE xi * star (fE xi) := by
      rw [gramSelfEntry_def, gramCrossEntry_def, hc_coe]
    have hF : gramSelfEntry m e F s = (c : ℂ) * ∑ xi ∈ freqSphere m s, fF xi * star (fF xi) := by
      rw [gramSelfEntry_def, gramCrossEntry_def, hcF_coe]
    have hEF : gramCrossEntry m e E F s =
        (c : ℂ) * ∑ xi ∈ freqSphere m s, fE xi * star (fF xi) := by
      rw [gramCrossEntry_def, hc_coe]
    have hEF_star : star (gramCrossEntry m e E F s) =
        (c : ℂ) * ∑ xi ∈ freqSphere m s, fF xi * star (fE xi) := by
      rw [hEF, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm _ (c : ℂ)]
      simp [mul_comm]
    rw [hexpand, hE, hF, hEF_star, hEF]
    push_cast
    have hsum_terms :
        ∑ xi ∈ freqSphere m s,
          (‖star (x 0) * fE xi + star (x 1) * fF xi‖ : ℂ) ^ 2 =
          ∑ xi ∈ freqSphere m s,
            (star (x 0) * (fE xi * star (fE xi)) * x 0 +
              star (x 0) * (fE xi * star (fF xi)) * x 1 +
              star (x 1) * (fF xi * star (fE xi)) * x 0 +
              star (x 1) * (fF xi * star (fF xi)) * x 1) := by
      refine Finset.sum_congr rfl fun xi _ ↦ ?_
      have hnorm : ((‖star (x 0) * fE xi + star (x 1) * fF xi‖ : ℂ) ^ 2) =
          (star (x 0) * fE xi + star (x 1) * fF xi) *
            star (star (x 0) * fE xi + star (x 1) * fF xi) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp
      rw [hnorm, star_add, star_mul, star_mul, star_star, star_star]
      ring
    rw [hsum_terms]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hquad]
  exact Complex.zero_le_real.mpr
    (mul_nonneg hc_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Cauchy--Schwarz bound on frequency-shell Gram entries for balanced sets `E, F ⊂ K^{2m}`:
`‖A_s^{E,F}‖^2 ≤ Re(A_s^E) * Re(A_s^F)`. -/
theorem norm_gramCrossEntry_sq_le (m : ℕ) (e : AddChar K ℂ)
    {E F : Finset (Fin (2 * m) → K)} (hcard : E.card = F.card) (s : K) :
    ‖gramCrossEntry m e E F s‖ ^ 2 ≤
      (gramSelfEntry m e E s).re * (gramSelfEntry m e F s).re := by
  let c : ℝ := ((E.card : ℝ) * (Fintype.card K : ℝ) ^ (m - 1))⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_coe : ((E.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ = (c : ℂ) := by
    simp only [c]; push_cast; rfl
  have hcF_coe : ((F.card : ℂ) * (Fintype.card K : ℂ) ^ (m - 1))⁻¹ = (c : ℂ) := by
    rw [← hcard, hc_coe]
  let fE : (Fin (2 * m) → K) → ℂ := unnormalizedFourier (2 * m) e (finsetIndicator E)
  let fF : (Fin (2 * m) → K) → ℂ := unnormalizedFourier (2 * m) e (finsetIndicator F)
  have hE : (gramSelfEntry m e E s).re = c * ∑ xi ∈ freqSphere m s, ‖fE xi‖ ^ 2 := by
    rw [gramSelfEntry_def, gramCrossEntry_def, hc_coe]
    have hsum : ∑ xi ∈ freqSphere m s, fE xi * star (fE xi) =
        ((∑ xi ∈ freqSphere m s, ‖fE xi‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun xi _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hF : (gramSelfEntry m e F s).re = c * ∑ xi ∈ freqSphere m s, ‖fF xi‖ ^ 2 := by
    rw [gramSelfEntry_def, gramCrossEntry_def, hcF_coe]
    have hsum : ∑ xi ∈ freqSphere m s, fF xi * star (fF xi) =
        ((∑ xi ∈ freqSphere m s, ‖fF xi‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun xi _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hEF : ‖gramCrossEntry m e E F s‖ ≤ c * ∑ xi ∈ freqSphere m s, ‖fE xi‖ * ‖fF xi‖ := by
    rw [gramCrossEntry_def, hc_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun xi _ ↦ ?_))
      hc_nonneg
    rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (freqSphere m s) (fun xi ↦ ‖fE xi‖) (fun xi ↦ ‖fF xi‖)
  rw [hE, hF]
  calc ‖gramCrossEntry m e E F s‖ ^ 2
      ≤ (c * ∑ xi ∈ freqSphere m s, ‖fE xi‖ * ‖fF xi‖) ^ 2 := by gcongr
    _ = c ^ 2 * (∑ xi ∈ freqSphere m s, ‖fE xi‖ * ‖fF xi‖) ^ 2 := by ring
    _ ≤ c ^ 2 * ((∑ xi ∈ freqSphere m s, ‖fE xi‖ ^ 2) *
          (∑ xi ∈ freqSphere m s, ‖fF xi‖ ^ 2)) := by gcongr
    _ = (c * ∑ xi ∈ freqSphere m s, ‖fE xi‖ ^ 2) *
          (c * ∑ xi ∈ freqSphere m s, ‖fF xi‖ ^ 2) := by ring

end GramPosSemidef

/-! ### Kloosterman expansion of Gram entries -/

section GramExpansion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma sum_freqSphere_unnormalizedFourier_mul_star (hK : ringChar K ≠ 2)
    {e : AddChar K ℂ} (he : e ≠ 1) {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ≠ 0)
    (E F : Finset (Fin (2 * m) → K)) :
    ∑ xi ∈ freqSphere m s,
        unnormalizedFourier (2 * m) e (finsetIndicator E) xi *
          star (unnormalizedFourier (2 * m) e (finsetIndicator F) xi) =
      ((E ∩ F).card : ℂ) * ((Fintype.card K : ℂ) ^ (2 * m - 1) -
          (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1)) +
        (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) *
          ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
            AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) := by
  simp_rw [unnormalizedFourier_finsetIndicator]
  have hstar (xi : Fin (2 * m) → K) :
      star (∑ y ∈ F, e (-(y ⬝ᵥ xi))) = ∑ y ∈ F, e (y ⬝ᵥ xi) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RCLike.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
  simp_rw [hstar]
  have hprod :
      ∑ xi ∈ freqSphere m s, (∑ x ∈ E, e (-(x ⬝ᵥ xi))) * (∑ y ∈ F, e (y ⬝ᵥ xi)) =
        ∑ p ∈ E ×ˢ F, ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi)) := by
    have hterm (xi : Fin (2 * m) → K) :
        (∑ x ∈ E, e (-(x ⬝ᵥ xi))) * (∑ y ∈ F, e (y ⬝ᵥ xi)) =
          ∑ p ∈ E ×ˢ F, e (-((p.1 - p.2) ⬝ᵥ xi)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← e.map_add_eq_mul, sub_dotProduct, neg_sub, sub_eq_neg_add]
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hprod]
  have hsplit :
      ∑ p ∈ E ×ˢ F, ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi)) =
        (∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 = p.2),
            ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi))) +
          (∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
            ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (E ×ˢ F) (fun p ↦ p.1 = p.2)]
  rw [hsplit]
  have hdiag_card : ((E ×ˢ F).filter (fun p ↦ p.1 = p.2)).card = (E ∩ F).card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        have hp' := Finset.mem_filter.mp hp
        have hmem := Finset.mem_product.mp hp'.1
        exact Finset.mem_inter.mpr ⟨hmem.1, hp'.2 ▸ hmem.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
          (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun x hx ↦ by
        have hx' := Finset.mem_inter.mp hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hx'.2⟩, rfl⟩, rfl⟩)
  have hdiag :
      ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 = p.2),
          ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi)) =
        ((E ∩ F).card : ℂ) * ((Fintype.card K : ℂ) ^ (2 * m - 1) -
          (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1)) := by
    have hconst : ∀ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 = p.2),
        ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi)) =
          (Fintype.card K : ℂ) ^ (2 * m - 1) -
            (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) := by
      intro p hp
      have heq : p.1 - p.2 = 0 := sub_eq_zero.mpr (Finset.mem_filter.mp hp).2
      rw [heq, sum_freqSphere_addChar hK he hm hs 0]
      simp only [↓reduceIte, quadNormSq_zero, mul_zero,
        AddChar.kloostermanSum_zero_right he one_ne_zero, mul_neg, mul_one, sub_eq_add_neg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hdiag_card, nsmul_eq_mul]
  have hoff :
      ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
          ∑ xi ∈ freqSphere m s, e (-((p.1 - p.2) ⬝ᵥ xi)) =
        (epsSign K m : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) *
          ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
            AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    rw [sum_freqSphere_addChar hK he hm hs (p.1 - p.2)]
    simp [hne]
  rw [hdiag, hoff]

/-- Self-distance Kloosterman expansion for the diagonal frequency-shell Gram entry `A_s^E`,
valid unconditionally for any nonempty `E ⊂ K^{2m}` (`m ≥ 1`, `s ∈ K^×`). -/
theorem gramSelfEntry_eq (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ≠ 0)
    {E : Finset (Fin (2 * m) → K)} (hpos : 0 < E.card) :
    gramSelfEntry m e E s =
      (Fintype.card K : ℂ) ^ m + (epsSign K m : ℂ) *
        (-1 - (selfDistVar (2 * m) E 0 : ℂ) +
          ∑ u ∈ Finset.univ.erase (0 : K),
            AddChar.kloostermanSum e 1 (s * u) * (selfDistVar (2 * m) E u : ℂ)) := by
  have hL : (E.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqm1 : (Fintype.card K : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq
  have hpart :
      ∑ p ∈ (E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2),
          AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) =
        -(((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card : ℂ) +
          ∑ u ∈ Finset.univ.erase (0 : K),
            AddChar.kloostermanSum e 1 (s * u) *
              (((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = u)).card : ℂ) := by
    have hfib :
        ∑ p ∈ (E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2),
            AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) =
          ∑ u : K, ∑ p ∈ ((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2)).filter
              (fun p ↦ quadNormSq (p.1 - p.2) = u),
            AddChar.kloostermanSum e 1 (s * u) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ quadNormSq (p.1 - p.2))
        (t := (Finset.univ : Finset K)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    congr 1
    · have hf0 : ((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2)).filter
          (fun p ↦ quadNormSq (p.1 - p.2) = 0) =
          (E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hf0, Finset.sum_const, nsmul_eq_mul, mul_zero,
        AddChar.kloostermanSum_zero_right he one_ne_zero]
      ring
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hfu : ((E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2)).filter
          (fun p ↦ quadNormSq (p.1 - p.2) = u) =
          (E ×ˢ E).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = u) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hfu, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [gramSelfEntry_def, gramCrossEntry_def,
    sum_freqSphere_unnormalizedFourier_mul_star hK he hm hs E E, Finset.inter_self, hpart]
  have hpow2m : (Fintype.card K : ℂ) ^ (2 * m - 1) =
      (Fintype.card K : ℂ) ^ m * (Fintype.card K : ℂ) ^ (m - 1) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [selfDistVar_def]
  push_cast
  simp_rw [mul_left_comm _ (E.card : ℂ)⁻¹, ← Finset.mul_sum]
  rw [hpow2m]
  field_simp [hL, hqm1]
  ring

/-- Cross-distance Kloosterman expansion for the off-diagonal frequency-shell Gram entry
`A_s^{E,F}` (`m ≥ 1`, `s ∈ K^×`, `0 < |E|`, and `Δ_Q^×(E, F) ⊆ T ⊆ K^×`). -/
theorem gramCrossEntry_eq (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ≠ 0)
    {E F : Finset (Fin (2 * m) → K)} (hpos : 0 < E.card)
    {T : Finset K} (hsub : nonzeroDistanceSet (2 * m) E F ⊆ T) (h0 : (0 : K) ∉ T) :
    gramCrossEntry m e E F s =
      (overlapRatio E F : ℂ) * (Fintype.card K : ℂ) ^ m + (epsSign K m : ℂ) *
        (-(overlapRatio E F : ℂ) - (zeroCrossDistVar E F : ℂ) +
          ∑ t ∈ T, AddChar.kloostermanSum e 1 (s * t) * (crossDistVar E F t : ℂ)) := by
  have hL : (E.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqm1 : (Fintype.card K : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq
  have hpart :
      ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
          AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) =
        -(((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0)).card : ℂ) +
          ∑ t ∈ T, AddChar.kloostermanSum e 1 (s * t) * (distCount t E F : ℂ) := by
    have hfib :
        ∑ p ∈ (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2),
            AddChar.kloostermanSum e 1 (s * quadNormSq (p.1 - p.2)) =
          ∑ t : K, ∑ p ∈ ((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).filter
              (fun p ↦ quadNormSq (p.1 - p.2) = t),
            AddChar.kloostermanSum e 1 (s * t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ quadNormSq (p.1 - p.2))
        (t := (Finset.univ : Finset K)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    congr 1
    · have hf0 : ((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).filter
          (fun p ↦ quadNormSq (p.1 - p.2) = 0) =
          (E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2 ∧ quadNormSq (p.1 - p.2) = 0) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hf0, Finset.sum_const, nsmul_eq_mul, mul_zero,
        AddChar.kloostermanSum_zero_right he one_ne_zero]
      ring
    · have hsub_erase : T ⊆ Finset.univ.erase (0 : K) :=
        fun t ht ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ ht), Finset.mem_univ t⟩
      rw [← Finset.sum_subset hsub_erase]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
        have hft : ((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).filter
            (fun p ↦ quadNormSq (p.1 - p.2) = t) =
            (E ×ˢ F).filter (fun p ↦ quadNormSq (p.1 - p.2) = t) := by
          ext p
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨⟨hp, _⟩, hq⟩ ↦ ⟨hp, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨⟨hp, fun heq ↦ ?_⟩, hq⟩⟩
          rw [heq, sub_self, quadNormSq_zero] at hq
          exact ht0 hq.symm
        rw [hft, Finset.sum_const, nsmul_eq_mul, mul_comm, distCount_def, distPairs_def]
      · intro t ht htT
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have hempty : ((E ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).filter
            (fun p ↦ quadNormSq (p.1 - p.2) = t) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1
          exact htT (hsub (mem_nonzeroDistanceSet_iff.mpr
            ⟨ht0, mem_distanceSet_iff.mpr ⟨p.1, hmem.1, p.2, hmem.2, hp'.2⟩⟩))
        rw [hempty, Finset.sum_empty]
  rw [gramCrossEntry_def, sum_freqSphere_unnormalizedFourier_mul_star hK he hm hs E F, hpart]
  have hpow2m : (Fintype.card K : ℂ) ^ (2 * m - 1) =
      (Fintype.card K : ℂ) ^ m * (Fintype.card K : ℂ) ^ (m - 1) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [overlapRatio_def, zeroCrossDistVar_def, crossDistVar_def]
  push_cast
  simp_rw [mul_left_comm _ (E.card : ℂ)⁻¹, ← Finset.mul_sum]
  rw [hpow2m]
  field_simp [hL, hqm1]
  ring

/-- Full Kloosterman expansion for the frequency-shell Gram entries `A_s^E`, `A_s^F`, and
`A_s^{E,F}` of balanced nonempty sets `E, F ⊂ K^{2m}` (`Δ_Q^×(E, F) ⊆ T ⊆ K^×`), together with
reality of `A_s^{E,F}`. -/
theorem gram_kloosterman_expansion (hK : ringChar K ≠ 2) {e : AddChar K ℂ} (he : e ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : K} (hs : s ≠ 0)
    {E F : Finset (Fin (2 * m) → K)} (hcard : E.card = F.card) (hpos : 0 < E.card)
    {T : Finset K} (hsub : nonzeroDistanceSet (2 * m) E F ⊆ T) (h0 : (0 : K) ∉ T) :
    (gramSelfEntry m e E s =
      (Fintype.card K : ℂ) ^ m + (epsSign K m : ℂ) *
        (-1 - (selfDistVar (2 * m) E 0 : ℂ) +
          ∑ u ∈ Finset.univ.erase (0 : K),
            AddChar.kloostermanSum e 1 (s * u) * (selfDistVar (2 * m) E u : ℂ))) ∧
    (gramSelfEntry m e F s =
      (Fintype.card K : ℂ) ^ m + (epsSign K m : ℂ) *
        (-1 - (selfDistVar (2 * m) F 0 : ℂ) +
          ∑ u ∈ Finset.univ.erase (0 : K),
            AddChar.kloostermanSum e 1 (s * u) * (selfDistVar (2 * m) F u : ℂ))) ∧
    (gramCrossEntry m e E F s =
      (overlapRatio E F : ℂ) * (Fintype.card K : ℂ) ^ m + (epsSign K m : ℂ) *
        (-(overlapRatio E F : ℂ) - (zeroCrossDistVar E F : ℂ) +
          ∑ t ∈ T, AddChar.kloostermanSum e 1 (s * t) * (crossDistVar E F t : ℂ))) ∧
    (gramCrossEntry m e E F s).im = 0 := by
  have hFpos : 0 < F.card := hcard ▸ hpos
  have h1 := gramSelfEntry_eq hK he hm hs hpos
  have h2 := gramSelfEntry_eq hK he hm hs hFpos
  have h3 := gramCrossEntry_eq hK he hm hs hpos hsub h0
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3]
  have him_sum :
      (∑ t ∈ T, AddChar.kloostermanSum e 1 (s * t) * (crossDistVar E F t : ℂ)).im = 0 := by
    simp [Complex.mul_im, AddChar.im_kloostermanSum_eq_zero]
  have hq_im : ((Fintype.card K : ℂ) ^ m).im = 0 := by norm_cast
  simp [Complex.mul_im, him_sum, hq_im]

end GramExpansion

end Papers.arxiv_2607_05926
