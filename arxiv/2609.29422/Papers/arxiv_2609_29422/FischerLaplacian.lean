module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.Defs
import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Fischer Inner Product and Laplacian Identities

This module formalizes the polynomial Fischer inner product and Laplacian identities from
Section 2 of Deregowska and Lewandowska's paper *From Sidelnikov-Welch bounds to projection
constants* (`arXiv:2609.29422`), covering Euler's identity for homogeneous polynomials,
Lemma 2.1, the reproducing identities for powers of linear forms, and Lemma 2.2 for the
even-power sum polynomials `P_t`.

## Main results

- `Papers.arxiv_2609_29422.sum_X_mul_pderiv_eq_smul`: Euler's identity
  `∑ i, X i * ∂_i g = n • g` for homogeneous polynomials `g` of degree `n`.
- `Papers.arxiv_2609_29422.laplacian_realNormSqPoly_mul`,
  `Papers.arxiv_2609_29422.fischerNorm_sq_realNormSqPoly_mul`: Lemma 2.1, relating
  `Δ(‖x‖^2 g)` and `‖‖x‖^2 g‖_F^2` to `Δ g` and `g`.
- `Papers.arxiv_2609_29422.fischerInner_dotLinearForm_pow`,
  `Papers.arxiv_2609_29422.fischerInner_dotLinearForm_pow_pair`: the reproducing identity
  `⟨f, ⟪u, x⟫^n⟩_F = n! f(u)` and `⟨⟪u, x⟫^n, ⟪v, x⟫^n⟩_F = n! ⟪u, v⟫^n`.
- `Papers.arxiv_2609_29422.fischerNorm_sq_powerSumPoly`,
  `Papers.arxiv_2609_29422.laplacian_powerSumPoly`,
  `Papers.arxiv_2609_29422.fischerInner_powerSumPoly_succ_mul`,
  `Papers.arxiv_2609_29422.fischerNorm_sq_realNormSqPoly_mul_powerSumPoly`: Lemma 2.2 for
  the polynomials `P_t(x) = ∑ w_i ⟪u_i, x⟫^{2t}`.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace

section EulerAndLaplacian

private theorem realNormSqPoly_eq_normSq (m : ℕ) :
    realNormSqPoly m = MvPolynomial.normSq (Fin m) ℝ := by
  rw [realNormSqPoly_def, MvPolynomial.normSq_def]

private theorem laplacianOp_eq_laplacian (m : ℕ) (f : MvPolynomial (Fin m) ℝ) :
    laplacianOp m f = MvPolynomial.laplacian f := by
  rw [laplacianOp_apply, MvPolynomial.laplacian_apply]

private theorem fischerNorm_sq_eq_fischerInner_real {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.fischerNorm p ^ 2 = MvPolynomial.fischerInner p p := by
  simpa using (MvPolynomial.fischerInner_self_eq_fischerNorm_sq p).symm

/-- Euler's homogeneous function identity: for a homogeneous polynomial `g` of degree `n` in
`m` real variables, `∑ i, X_i * ∂_i g = n • g`. -/
theorem sum_X_mul_pderiv_eq_smul {m n : ℕ} {g : MvPolynomial (Fin m) ℝ}
    (hg : g.IsHomogeneous n) :
    ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.pderiv i g = (n : ℝ) • g := by
  rw [Nat.cast_smul_eq_nsmul]
  exact MvPolynomial.IsHomogeneous.sum_X_mul_pderiv hg

/-- Adjointness of multiplication by `‖x‖^2` and the Laplacian under the real Fischer inner
product: `⟨f, ‖x‖^2 g⟩_F = ⟨Δ f, g⟩_F`. -/
theorem fischerInner_realNormSqPoly_mul_right {m : ℕ}
    (f g : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.fischerInner f (realNormSqPoly m * g) =
      MvPolynomial.fischerInner (laplacianOp m f) g := by
  rw [laplacianOp_def, MvPolynomial.fischerInner_diffOp_left_real]

/-- Commutator identity for the Laplacian and multiplication by `‖x‖^2` on homogeneous
polynomials: `Δ(‖x‖^2 g) = ‖x‖^2 Δ g + (4n + 2m) • g`. -/
theorem laplacian_realNormSqPoly_mul {m n : ℕ} {g : MvPolynomial (Fin m) ℝ}
    (hg : g.IsHomogeneous n) :
    laplacianOp m (realNormSqPoly m * g) =
      realNormSqPoly m * laplacianOp m g + (4 * (n : ℝ) + 2 * (m : ℝ)) • g := by
  rw [laplacianOp_eq_laplacian, laplacianOp_eq_laplacian, realNormSqPoly_eq_normSq,
    MvPolynomial.laplacian_normSq_mul hg, Fintype.card_fin]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  push_cast
  ring

/-- Fischer norm identity for multiplication by `‖x‖^2` on homogeneous polynomials:
`‖‖x‖^2 g‖_F^2 = ‖Δ g‖_F^2 + (4n + 2m) ‖g‖_F^2`. -/
theorem fischerNorm_sq_realNormSqPoly_mul {m n : ℕ} {g : MvPolynomial (Fin m) ℝ}
    (hg : g.IsHomogeneous n) :
    MvPolynomial.fischerNorm (realNormSqPoly m * g) ^ 2 =
      MvPolynomial.fischerNorm (laplacianOp m g) ^ 2 +
        (4 * (n : ℝ) + 2 * (m : ℝ)) * MvPolynomial.fischerNorm g ^ 2 := by
  rw [fischerNorm_sq_eq_fischerInner_real, fischerNorm_sq_eq_fischerInner_real,
    fischerNorm_sq_eq_fischerInner_real, fischerInner_realNormSqPoly_mul_right,
    laplacian_realNormSqPoly_mul hg, MvPolynomial.fischerInner_add_left,
    MvPolynomial.fischerInner_smul_left, star_trivial,
    MvPolynomial.fischerInner_comm_real (realNormSqPoly m * laplacianOp m g) g,
    fischerInner_realNormSqPoly_mul_right, MvPolynomial.fischerInner_comm_real]

/-- The polynomial `realNormSqPoly m` is homogeneous of degree `2`. -/
theorem isHomogeneous_realNormSqPoly (m : ℕ) :
    (realNormSqPoly m).IsHomogeneous 2 := by
  rw [realNormSqPoly_eq_normSq]
  exact MvPolynomial.isHomogeneous_normSq (Fin m) ℝ

/-- Action of the Laplacian on positive powers of `‖x‖^2`:
`Δ(‖x‖^{2s}) = 2s(m + 2s - 2) • ‖x‖^{2(s-1)}` for `s ≥ 1`. -/
theorem laplacian_realNormSqPoly_pow {m s : ℕ} (hs : 1 ≤ s) :
    laplacianOp m ((realNormSqPoly m) ^ s) =
      (2 * (s : ℝ) * ((m : ℝ) + 2 * (s : ℝ) - 2)) • (realNormSqPoly m) ^ (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel, laplacianOp_eq_laplacian, realNormSqPoly_eq_normSq]
  have h := MvPolynomial.laplacian_normSq_pow_mul (σ := Fin m) (R := ℝ)
    (h := (1 : MvPolynomial (Fin m) ℝ)) (MvPolynomial.isHomogeneous_one (Fin m) ℝ)
    (by simpa [map_one] using MvPolynomial.laplacian_C (σ := Fin m) (1 : ℝ)) k
  simp only [mul_one, Fintype.card_fin, mul_zero, zero_add] at h
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  push_cast
  ring

end EulerAndLaplacian

section ReproducingIdentities

/-- Reproducing identity for the real Fischer inner product on homogeneous polynomials:
`⟨f, ⟪u, x⟫^n⟩_F = n! f(u)` for `f ∈ H_n`. -/
theorem fischerInner_dotLinearForm_pow {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    {f : MvPolynomial (Fin m) ℝ} (hf : f.IsHomogeneous n) :
    MvPolynomial.fischerInner f ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n) =
      (n.factorial : ℝ) * MvPolynomial.eval (fun j ↦ u j) f := by
  have hker : MvPolynomial.fischerKernel (fun j ↦ u j) n =
      ((n.factorial : ℝ)⁻¹) • (MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n := by
    rw [MvPolynomial.fischerKernel_def, MvPolynomial.dotLinearForm_def]
    simp only [star_trivial]
  have hrep := MvPolynomial.fischerInner_fischerKernel_left (fun j ↦ u j) hf
  rw [hker, MvPolynomial.fischerInner_smul_left, star_trivial,
    MvPolynomial.fischerInner_comm_real] at hrep
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    MvPolynomial.fischerInner f ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n)
        = (n.factorial : ℝ) *
            ((n.factorial : ℝ)⁻¹ *
              MvPolynomial.fischerInner f ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n)) := by
          field_simp [hfac]
    _ = (n.factorial : ℝ) * MvPolynomial.eval (fun j ↦ u j) f := by
          rw [hrep]

/-- Fischer inner product of `n`-th powers of two linear forms:
`⟨⟪u, x⟫^n, ⟪v, x⟫^n⟩_F = n! ⟪u, v⟫^n`. -/
theorem fischerInner_dotLinearForm_pow_pair {m n : ℕ}
    (u v : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.fischerInner
        ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n)
        ((MvPolynomial.dotLinearForm (fun j ↦ v j)) ^ n) =
      (n.factorial : ℝ) * (⟪u, v⟫_ℝ) ^ n := by
  have hhom : ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ n).IsHomogeneous n := by
    simpa using (MvPolynomial.isHomogeneous_dotLinearForm (fun j ↦ u j)).pow n
  rw [fischerInner_dotLinearForm_pow v hhom, map_pow, MvPolynomial.eval_dotLinearForm,
    PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

end ReproducingIdentities

section PowerSumPolyIdentities

private theorem fischerInner_sum_left {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℝ) (g : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.fischerInner (∑ i ∈ s, f i) g = ∑ i ∈ s, MvPolynomial.fischerInner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.fischerInner_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.fischerInner_add_left, ih]

private theorem fischerInner_sum_right {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : MvPolynomial (Fin m) ℝ) (g : ι → MvPolynomial (Fin m) ℝ) :
    MvPolynomial.fischerInner f (∑ i ∈ s, g i) = ∑ i ∈ s, MvPolynomial.fischerInner f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.fischerInner_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.fischerInner_add_right, ih]

/-- The even-power sum polynomial `P_t` is homogeneous of degree `2t`. -/
theorem isHomogeneous_powerSumPoly {m N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N → ℝ) (t : ℕ) :
    (powerSumPoly u w t).IsHomogeneous (2 * t) := by
  rw [powerSumPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have h1 : ((MvPolynomial.dotLinearForm (fun j ↦ u i j)) ^ (2 * t)).IsHomogeneous (2 * t) := by
    simpa using (MvPolynomial.isHomogeneous_dotLinearForm (fun j ↦ u i j)).pow (2 * t)
  simpa [MvPolynomial.smul_eq_C_mul] using (MvPolynomial.isHomogeneous_C (Fin m) (w i)).mul h1

/-- Action of the Laplacian on a power of a linear form:
`Δ(⟪u, x⟫^{k+2}) = (k + 2)(k + 1) ‖u‖^2 ⟪u, x⟫^k`. -/
theorem laplacian_dotLinearForm_pow {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    laplacianOp m ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ (k + 2)) =
      (((k + 2 : ℝ) * (k + 1 : ℝ)) * ‖u‖ ^ 2) •
        (MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ k := by
  rw [laplacianOp_apply]
  have hp1 : ∀ i : Fin m,
      MvPolynomial.pderiv i (MvPolynomial.dotLinearForm (fun j ↦ u j)) =
        MvPolynomial.C (u i) := by
    intro i
    rw [MvPolynomial.dotLinearForm_def, map_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [MvPolynomial.pderiv_X_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hstep : ∀ i : Fin m,
      MvPolynomial.pderiv i
          (MvPolynomial.pderiv i ((MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ (k + 2))) =
        (((k + 2 : ℝ) * (k + 1 : ℝ)) * (u i) ^ 2) •
          (MvPolynomial.dotLinearForm (fun j ↦ u j)) ^ k := by
    intro i
    set L := MvPolynomial.dotLinearForm (fun j ↦ u j)
    have hd1 : MvPolynomial.pderiv i (L ^ (k + 2)) =
        MvPolynomial.C (((k : ℝ) + 2) * u i) * L ^ (k + 1) := by
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [Derivation.leibniz_pow, hp1 i, hsub, smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
        MvPolynomial.smul_eq_C_mul]
      simp only [Nat.cast_add, Nat.cast_ofNat, map_mul]
      ring
    have hd2 : MvPolynomial.pderiv i (L ^ (k + 1)) =
        MvPolynomial.C (((k : ℝ) + 1) * u i) * L ^ k := by
      rw [Derivation.leibniz_pow, hp1 i, Nat.add_sub_cancel, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℝ, MvPolynomial.smul_eq_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_mul]
      ring
    rw [hd1, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, hd2,
      MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, map_pow]
    ring
  simp_rw [hstep, ← Finset.sum_smul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Fischer norm of `P_t`:
`‖P_t‖_F^2 = (2t)! ∑_{i, j} w_i w_j |⟪u_i, u_j⟫|^{2t}`. -/
theorem fischerNorm_sq_powerSumPoly {m N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N → ℝ) (t : ℕ) :
    MvPolynomial.fischerNorm (powerSumPoly u w t) ^ 2 =
      ((2 * t).factorial : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t) := by
  rw [fischerNorm_sq_eq_fischerInner_real, powerSumPoly_def, fischerInner_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fischerInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.fischerInner_smul_left, star_trivial, MvPolynomial.fischerInner_smul_right,
    fischerInner_dotLinearForm_pow_pair]
  have habs : |⟪u i, u j⟫_ℝ| ^ (2 * t) = (⟪u i, u j⟫_ℝ) ^ (2 * t) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [habs]
  ring

/-- Action of the Laplacian on `P_t` for unit vectors `u_i` and `t ≥ 1`:
`Δ P_t = 2t(2t - 1) • P_{t - 1}`. -/
theorem laplacian_powerSumPoly {m N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    laplacianOp m (powerSumPoly u w t) =
      ((2 * t * (2 * t - 1) : ℕ) : ℝ) • powerSumPoly u w (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, powerSumPoly_def, powerSumPoly_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [map_smul, hexp, laplacian_dotLinearForm_pow (u i) (2 * k), hu i, smul_smul, smul_smul]
  congr 1
  have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Fischer inner product of `P_{t+1}` and `‖x‖^2 P_t`:
`⟨P_{t+1}, ‖x‖^2 P_t⟩_F = (2t + 2)(2t + 1) ‖P_t‖_F^2`. -/
theorem fischerInner_powerSumPoly_succ_mul {m N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) (t : ℕ) :
    MvPolynomial.fischerInner (powerSumPoly u w (t + 1))
        (realNormSqPoly m * powerSumPoly u w t) =
      ((2 * (t : ℝ) + 2) * (2 * (t : ℝ) + 1)) *
        MvPolynomial.fischerNorm (powerSumPoly u w t) ^ 2 := by
  rw [fischerInner_realNormSqPoly_mul_right,
    laplacian_powerSumPoly hu w (by omega : 1 ≤ t + 1),
    Nat.add_sub_cancel, MvPolynomial.fischerInner_smul_left, star_trivial,
    ← fischerNorm_sq_eq_fischerInner_real]
  congr 1
  have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Expanded form of `⟨P_{t+1}, ‖x‖^2 P_t⟩_F`:
`⟨P_{t+1}, ‖x‖^2 P_t⟩_F = (2t + 2)! ∑_{i, j} w_i w_j |⟪u_i, u_j⟫|^{2t}`. -/
theorem fischerInner_powerSumPoly_succ_mul_eq_sum {m N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) (t : ℕ) :
    MvPolynomial.fischerInner (powerSumPoly u w (t + 1))
        (realNormSqPoly m * powerSumPoly u w t) =
      ((2 * t + 2).factorial : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t) := by
  rw [fischerInner_powerSumPoly_succ_mul hu w t, fischerNorm_sq_powerSumPoly, ← mul_assoc]
  congr 1
  have hfac : (2 * t + 2).factorial = (2 * t + 2) * (2 * t + 1) * (2 * t).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac]
  push_cast
  ring

/-- Squared Fischer norm of `‖x‖^2 P_t` for unit vectors `u_i` and `t ≥ 1`:
`‖‖x‖^2 P_t‖_F^2 = (2t(2t - 1))^2 ‖P_{t-1}‖_F^2 + 2(4t + m) ‖P_t‖_F^2`. -/
theorem fischerNorm_sq_realNormSqPoly_mul_powerSumPoly {m N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w t) ^ 2 =
      (2 * (t : ℝ) * (2 * (t : ℝ) - 1)) ^ 2 *
        MvPolynomial.fischerNorm (powerSumPoly u w (t - 1)) ^ 2 +
      2 * (4 * (t : ℝ) + (m : ℝ)) * MvPolynomial.fischerNorm (powerSumPoly u w t) ^ 2 := by
  rw [fischerNorm_sq_realNormSqPoly_mul (isHomogeneous_powerSumPoly u w t),
    laplacian_powerSumPoly hu w ht, MvPolynomial.fischerNorm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have hsub : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  congr 1
  · congr 1
    push_cast [hsub]
    ring
  · congr 1
    push_cast
    ring

end PowerSumPolyIdentities

end Papers.arxiv_2609_29422
