module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import PaperLib.Analysis.Fredholm.ToeplitzIndex
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# One-Shifted Involutions, Finite-Section Truncations, and Tridiagonal Cosine Toeplitz Operators

On `ℓ²(ℕ, ℂ)`, pairs of self-adjoint involutions in one-shifted form are built from planar
reflections $r(\eta) = \begin{pmatrix} \cos\eta & \sin\eta \\ \sin\eta & -\cos\eta \end{pmatrix}$
by placing $r(\omega_k)$ on coordinates $\{2k, 2k+1\}$ for $A$ and fixing coordinate $0$ while
placing $r(\theta_k)$ on $\{2k+1, 2k+2\}$ for $B$. We construct the finite-section coordinate
inclusions, cutoffs, orthogonal projections $P_n$, and compressions $P_n T P_n$ on `ℓ²(ℕ, ℂ)`,
together with the symmetric tridiagonal cosine Toeplitz operator `tridiagCosToeplitz s` transported
from `TauCeti.continuousToeplitz` on `TauCeti.HardySpace` and its exact essential and full spectra
$[-2|s|, 2|s|]$.

## Main declarations

* `Papers.arxiv_2601_09392.angleReflection`, `Papers.arxiv_2601_09392.oneShiftedA`,
  `Papers.arxiv_2601_09392.oneShiftedB`, `Papers.arxiv_2601_09392.constOneShiftedA`,
  `Papers.arxiv_2601_09392.constOneShiftedB`,
  `Papers.arxiv_2601_09392.firstPerturbedOneShiftedA`: planar reflections and one-shifted
  self-adjoint involutions on `ℓ²(ℕ, ℂ)`.
* `Papers.arxiv_2601_09392.truncInclusion`, `Papers.arxiv_2601_09392.truncCutoff`,
  `Papers.arxiv_2601_09392.truncProjection`, `Papers.arxiv_2601_09392.truncSection`,
  `Papers.arxiv_2601_09392.tendsto_truncProjection`,
  `Papers.arxiv_2601_09392.isCompactOperator_truncProjection`,
  `Papers.arxiv_2601_09392.norm_truncSection_le`: finite-section compressions on `ℓ²(ℕ, ℂ)`.
* `Papers.arxiv_2601_09392.tridiagCosToeplitz`,
  `Papers.arxiv_2601_09392.essentialSpectrum_tridiagCosToeplitz`,
  `Papers.arxiv_2601_09392.spectrum_tridiagCosToeplitz`,
  `Papers.arxiv_2601_09392.spectrum_real_tridiagCosToeplitz`: symmetric tridiagonal cosine
  Toeplitz operator and its exact essential and full spectra.

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 340--535):
  - Lines 345--352, 497--508, 527--530: `angleReflection`, `oneShiftedA`, `oneShiftedB`,
    `constOneShiftedA`, `constOneShiftedB`, `firstPerturbedOneShiftedA`, `truncInclusion`,
    `truncCutoff`, `truncProjection`, `truncSection`, `tendsto_truncProjection`.
  - Lines 362--365, 424: `tridiagCosToeplitz`, `essentialSpectrum_tridiagCosToeplitz`,
    `spectrum_tridiagCosToeplitz`, `spectrum_real_tridiagCosToeplitz`.

## Formalization Notes

None in the constructions formalized in this file.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp ComplexConjugate

namespace Papers.arxiv_2601_09392

/-! ### Scalar $2 \times 2$ reflection helpers and `ℓ²(ℕ, ℂ)` series tools -/

section Helpers

private lemma norm_sq_complex_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma norm_sq_angle_pair (η : ℝ) (z₀ z₁ : ℂ) :
    ‖(Real.cos η : ℂ) * z₀ + (Real.sin η : ℂ) * z₁‖ ^ 2 +
        ‖(Real.sin η : ℂ) * z₀ - (Real.cos η : ℂ) * z₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  simp only [norm_sq_complex_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination (z₀.re ^ 2 + z₀.im ^ 2 + z₁.re ^ 2 + z₁.im ^ 2) * Real.cos_sq_add_sin_sq η

private lemma inner_angle_pair (η : ℝ) (u₀ u₁ v₀ v₁ : ℂ) :
    ⟪(Real.cos η : ℂ) * u₀ + (Real.sin η : ℂ) * u₁, v₀⟫_ℂ +
        ⟪(Real.sin η : ℂ) * u₀ - (Real.cos η : ℂ) * u₁, v₁⟫_ℂ =
      ⟪u₀, (Real.cos η : ℂ) * v₀ + (Real.sin η : ℂ) * v₁⟫_ℂ +
        ⟪u₁, (Real.sin η : ℂ) * v₀ - (Real.cos η : ℂ) * v₁⟫_ℂ := by
  simp only [RCLike.inner_apply, map_add, map_sub, map_mul, Complex.conj_ofReal]; ring

private lemma angle_pair_involutive_fst (η : ℝ) (z₀ z₁ : ℂ) :
    (Real.cos η : ℂ) * ((Real.cos η : ℂ) * z₀ + (Real.sin η : ℂ) * z₁) +
        (Real.sin η : ℂ) * ((Real.sin η : ℂ) * z₀ - (Real.cos η : ℂ) * z₁) = z₀ := by
  have hcs : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq η
  linear_combination z₀ * hcs

private lemma angle_pair_involutive_snd (η : ℝ) (z₀ z₁ : ℂ) :
    (Real.sin η : ℂ) * ((Real.cos η : ℂ) * z₀ + (Real.sin η : ℂ) * z₁) -
        (Real.cos η : ℂ) * ((Real.sin η : ℂ) * z₀ - (Real.cos η : ℂ) * z₁) = z₁ := by
  have hcs : (Real.cos η : ℂ) ^ 2 + (Real.sin η : ℂ) ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq η
  linear_combination z₁ * hcs

private lemma memℓp_two_iff_summable_norm_sq {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma lp_norm_sq_eq_tsum (x : ℓ²(ℕ, ℂ)) : ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  exact_mod_cast lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma summable_pair_iff {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] {f : ℕ → G} :
    Summable f ↔ Summable (fun k ↦ f (2 * k)) ∧ Summable (fun k ↦ f (2 * k + 1)) :=
  ⟨fun hf ↦ ⟨hf.comp_injective (mul_right_injective₀ (by norm_num)),
      hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num)))⟩,
    fun ⟨he, ho⟩ ↦ he.even_add_odd ho⟩

private lemma tsum_eq_tsum_pair {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] {f : ℕ → G}
    (hf : Summable f) : ∑' n : ℕ, f n = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  obtain ⟨he, ho⟩ := summable_pair_iff.mp hf
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]

private lemma isSelfAdjoint_add_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S T : E →L[ℂ] E} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (S + T) := by rw [isSelfAdjoint_iff, star_add, hS.star_eq, hT.star_eq]

private lemma isStarProjection_half_add_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hsa : IsSelfAdjoint T) (hinv : T * T = 1) : IsStarProjection ((2 : ℂ)⁻¹ • (T + 1)) := by
  refine ⟨?_, ?_⟩
  · change ((2 : ℂ)⁻¹ • (T + 1)) * ((2 : ℂ)⁻¹ • (T + 1)) = (2 : ℂ)⁻¹ • (T + 1)
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_one, one_mul, hinv]
    have h2 : (1 : E →L[ℂ] E) + T + (T + 1) = (2 : ℂ) • (T + 1) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  · rw [isSelfAdjoint_iff, star_smul, star_add, hsa.star_eq, star_one, star_inv₀]; norm_num

private lemma opNorm_eq_one_of_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hiso : ∀ x : E, ‖T x‖ = ‖x‖) (v : E) (hv : ‖v‖ = 1) : ‖T‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by rw [hiso x, one_mul]) ?_
  have hle := T.le_opNorm v; rwa [hiso v, hv, mul_one] at hle

/-- Real-to-complex spectrum equivalence for bounded linear operators on `ℓ²(ℕ, ℂ)`. -/
theorem mem_spectrum_real_iff_complex {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)} {μ : ℝ} :
    μ ∈ spectrum ℝ T ↔ (μ : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have hsmul : (μ : ℝ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = (μ : ℂ) • 1 := by
    ext x i
    rw [smul_apply, smul_apply, one_apply_eq_self, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hsmul]

/-- The complex spectrum of a self-adjoint operator on `ℓ²(ℕ, ℂ)` is the image of its real
spectrum. -/
theorem spectrum_complex_eq_image_real {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) : spectrum ℂ T = Complex.ofReal '' spectrum ℝ T := by
  ext z
  refine ⟨fun hz ↦ ⟨z.re, ?_, (hT.mem_spectrum_eq_re hz).symm⟩,
    by rintro ⟨μ, hμ, rfl⟩; exact mem_spectrum_real_iff_complex.mp hμ⟩
  rwa [mem_spectrum_real_iff_complex, ← hT.mem_spectrum_eq_re hz]

end Helpers

/-! ### Planar $2 \times 2$ angle reflection $r(\eta)$ -/

section AngleReflection

private noncomputable def angleReflectionLinear (η : ℝ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (Real.cos η : ℂ) * v 0 + (Real.sin η : ℂ) * v 1
    else (Real.sin η : ℂ) * v 0 - (Real.cos η : ℂ) * v 1
  map_add' u v := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma norm_angleReflectionLinear (η : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖angleReflectionLinear η v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simpa [angleReflectionLinear] using norm_sq_angle_pair η (v 0) (v 1)

/-- Planar reflection $r(\eta) = \begin{pmatrix} \cos\eta & \sin\eta \\ \sin\eta & -\cos\eta
\end{pmatrix}$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def angleReflection (η : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (angleReflectionLinear η).mkContinuous 1 fun v ↦ by rw [norm_angleReflectionLinear, one_mul]
/-- Definitional unfolding of `angleReflection`. -/
theorem angleReflection_def (η : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    angleReflection η v i =
      if i = 0 then (Real.cos η : ℂ) * v 0 + (Real.sin η : ℂ) * v 1
      else (Real.sin η : ℂ) * v 0 - (Real.cos η : ℂ) * v 1 := (rfl)
@[simp, grind =] theorem angleReflection_apply_zero (η : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    angleReflection η v 0 = (Real.cos η : ℂ) * v 0 + (Real.sin η : ℂ) * v 1 := (rfl)
@[simp, grind =] theorem angleReflection_apply_one (η : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    angleReflection η v 1 = (Real.sin η : ℂ) * v 0 - (Real.cos η : ℂ) * v 1 := (rfl)
/-- `angleReflection η` preserves the Euclidean norm on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp] theorem norm_angleReflection_apply (η : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖angleReflection η v‖ = ‖v‖ := norm_angleReflectionLinear η v
/-- `angleReflection η` is self-adjoint on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isSelfAdjoint_angleReflection (η : ℝ) : IsSelfAdjoint (angleReflection η) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simpa using inner_angle_pair η (u 0) (u 1) (v 0) (v 1)
@[simp] theorem adjoint_angleReflection (η : ℝ) : adjoint (angleReflection η) = angleReflection η :=
  (isSelfAdjoint_angleReflection η).adjoint_eq
@[simp] theorem star_angleReflection (η : ℝ) : star (angleReflection η) = angleReflection η :=
  (isSelfAdjoint_angleReflection η).star_eq
/-- `angleReflection η` is an involution: $r(\eta)^2 = I$. -/
@[simp] theorem angleReflection_mul_self (η : ℝ) : angleReflection η * angleReflection η = 1 := by
  ext v i; fin_cases i
  · simpa using angle_pair_involutive_fst η (v 0) (v 1)
  · simpa using angle_pair_involutive_snd η (v 0) (v 1)
/-- The operator norm of `angleReflection η` is `1`. -/
@[simp] theorem norm_angleReflection (η : ℝ) : ‖angleReflection η‖ = 1 :=
  opNorm_eq_one_of_norm_eq (norm_angleReflection_apply η)
    (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) (by simp)
/-- Half of `angleReflection η + 1` is an orthogonal projection on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isStarProjection_half_angleReflection_add_one (η : ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (angleReflection η + 1)) :=
  isStarProjection_half_add_one (isSelfAdjoint_angleReflection η) (angleReflection_mul_self η)

end AngleReflection

/-! ### One-shifted block involutions `oneShiftedA` and `oneShiftedB` on `ℓ²(ℕ, ℂ)` -/

section OneShifted

private noncomputable def oneShiftedASeq (ω : ℕ → ℝ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i % 2 = 0 then
    (Real.cos (ω (i / 2)) : ℂ) * x (2 * (i / 2)) + (Real.sin (ω (i / 2)) : ℂ) * x (2 * (i / 2) + 1)
  else
    (Real.sin (ω (i / 2)) : ℂ) * x (2 * (i / 2)) - (Real.cos (ω (i / 2)) : ℂ) * x (2 * (i / 2) + 1)

private lemma oneShiftedASeq_even (ω : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    oneShiftedASeq ω x (2 * k) =
      (Real.cos (ω k) : ℂ) * x (2 * k) + (Real.sin (ω k) : ℂ) * x (2 * k + 1) := by
  simp [oneShiftedASeq, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]

private lemma oneShiftedASeq_odd (ω : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) :
    oneShiftedASeq ω x (2 * k + 1) =
      (Real.sin (ω k) : ℂ) * x (2 * k) - (Real.cos (ω k) : ℂ) * x (2 * k + 1) := by
  simp [oneShiftedASeq, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

private lemma summable_norm_sq_oneShiftedASeq (ω : ℕ → ℝ) {x : ℕ → ℂ}
    (hx : Summable fun i : ℕ ↦ ‖x i‖ ^ 2) : Summable fun i : ℕ ↦ ‖oneShiftedASeq ω x i‖ ^ 2 := by
  obtain ⟨hxe, hxo⟩ := summable_pair_iff.mp hx
  refine summable_pair_iff.mpr ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hxe.add hxo)
    rw [oneShiftedASeq_even, ← norm_sq_angle_pair (ω k) (x (2 * k)) (x (2 * k + 1))]
    linarith [sq_nonneg ‖(Real.sin (ω k) : ℂ) * x (2 * k) - (Real.cos (ω k) : ℂ) * x (2 * k + 1)‖]
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hxe.add hxo)
    rw [oneShiftedASeq_odd, ← norm_sq_angle_pair (ω k) (x (2 * k)) (x (2 * k + 1))]
    linarith [sq_nonneg ‖(Real.cos (ω k) : ℂ) * x (2 * k) + (Real.sin (ω k) : ℂ) * x (2 * k + 1)‖]

private lemma tsum_norm_sq_oneShiftedASeq (ω : ℕ → ℝ) {x : ℕ → ℂ}
    (hx : Summable fun i : ℕ ↦ ‖x i‖ ^ 2) :
    (∑' i : ℕ, ‖oneShiftedASeq ω x i‖ ^ 2) = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  rw [tsum_eq_tsum_pair (summable_norm_sq_oneShiftedASeq ω hx), tsum_eq_tsum_pair hx]
  congr 1; ext k; rw [oneShiftedASeq_even, oneShiftedASeq_odd, norm_sq_angle_pair]

private noncomputable def oneShiftedALinear (ω : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun x := ⟨oneShiftedASeq ω x, memℓp_two_iff_summable_norm_sq.mpr
    (summable_norm_sq_oneShiftedASeq ω (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)))⟩
  map_add' x y := by
    apply lp.ext; ext i; simp only [lp.coeFn_add, Pi.add_apply, oneShiftedASeq]; split_ifs <;> ring
  map_smul' c x := by
    apply lp.ext; ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, oneShiftedASeq]
    split_ifs <;> ring

private lemma norm_oneShiftedALinear (ω : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) :
    ‖oneShiftedALinear ω x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  exact tsum_norm_sq_oneShiftedASeq ω (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x))

/-- Unshifted block-diagonal reflection $A = \mathrm{diag}(r(\omega_0), r(\omega_1), \dots)$ on
`ℓ²(ℕ, ℂ)`. -/
noncomputable def oneShiftedA (ω : ℕ → ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (oneShiftedALinear ω).mkContinuous 1 fun x ↦ by rw [norm_oneShiftedALinear, one_mul]
/-- Definitional unfolding of `oneShiftedA` at coordinate `i : ℕ`. -/
theorem oneShiftedA_def (ω : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (i : ℕ) :
    (oneShiftedA ω x) i =
      if i % 2 = 0 then
        (Real.cos (ω (i / 2)) : ℂ) * x (2 * (i / 2)) +
          (Real.sin (ω (i / 2)) : ℂ) * x (2 * (i / 2) + 1)
      else
        (Real.sin (ω (i / 2)) : ℂ) * x (2 * (i / 2)) -
          (Real.cos (ω (i / 2)) : ℂ) * x (2 * (i / 2) + 1) := (rfl)
@[simp, grind =] theorem oneShiftedA_apply_even (ω : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (oneShiftedA ω x) (2 * k) =
      (Real.cos (ω k) : ℂ) * x (2 * k) + (Real.sin (ω k) : ℂ) * x (2 * k + 1) :=
  oneShiftedASeq_even ω x k
@[simp, grind =] theorem oneShiftedA_apply_odd (ω : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (oneShiftedA ω x) (2 * k + 1) =
      (Real.sin (ω k) : ℂ) * x (2 * k) - (Real.cos (ω k) : ℂ) * x (2 * k + 1) :=
  oneShiftedASeq_odd ω x k
/-- `oneShiftedA ω` is norm-preserving on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem norm_oneShiftedA_apply (ω : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) : ‖oneShiftedA ω x‖ = ‖x‖ :=
  norm_oneShiftedALinear ω x
/-- `oneShiftedA ω` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_oneShiftedA (ω : ℕ → ℝ) : IsSelfAdjoint (oneShiftedA ω) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪oneShiftedA ω x, y⟫_ℂ = ⟪x, oneShiftedA ω y⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_eq_tsum_pair (lp.summable_inner (𝕜 := ℂ) (oneShiftedA ω x) y),
    tsum_eq_tsum_pair (lp.summable_inner (𝕜 := ℂ) x (oneShiftedA ω y))]
  congr 1; ext k; simp only [oneShiftedA_apply_even, oneShiftedA_apply_odd]
  exact inner_angle_pair (ω k) (x (2 * k)) (x (2 * k + 1)) (y (2 * k)) (y (2 * k + 1))
@[simp] theorem adjoint_oneShiftedA (ω : ℕ → ℝ) : adjoint (oneShiftedA ω) = oneShiftedA ω :=
  (isSelfAdjoint_oneShiftedA ω).adjoint_eq
@[simp] theorem star_oneShiftedA (ω : ℕ → ℝ) : star (oneShiftedA ω) = oneShiftedA ω :=
  (isSelfAdjoint_oneShiftedA ω).star_eq
/-- `oneShiftedA ω` is an involution on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem oneShiftedA_mul_self (ω : ℕ → ℝ) : oneShiftedA ω * oneShiftedA ω = 1 := by
  ext x n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa using angle_pair_involutive_fst (ω k) (x (2 * k)) (x (2 * k + 1))
  · simpa using angle_pair_involutive_snd (ω k) (x (2 * k)) (x (2 * k + 1))
/-- The operator norm of `oneShiftedA ω` is `1`. -/
@[simp] theorem norm_oneShiftedA (ω : ℕ → ℝ) : ‖oneShiftedA ω‖ = 1 :=
  opNorm_eq_one_of_norm_eq (norm_oneShiftedA_apply ω) (lp.single 2 0 (1 : ℂ)) (by simp)
/-- Half of `oneShiftedA ω + 1` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_half_oneShiftedA_add_one (ω : ℕ → ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (oneShiftedA ω + 1)) :=
  isStarProjection_half_add_one (isSelfAdjoint_oneShiftedA ω) (oneShiftedA_mul_self ω)

private noncomputable def oneShiftedBSeq (θ : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => x 0
  | m + 1 => oneShiftedASeq θ (fun j ↦ x (j + 1)) m

private lemma summable_norm_sq_oneShiftedBSeq (θ : ℕ → ℝ) {x : ℕ → ℂ}
    (hx : Summable fun i : ℕ ↦ ‖x i‖ ^ 2) : Summable fun i : ℕ ↦ ‖oneShiftedBSeq θ x i‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  change Summable fun i : ℕ ↦ ‖oneShiftedASeq θ (fun j ↦ x (j + 1)) i‖ ^ 2
  exact summable_norm_sq_oneShiftedASeq θ ((summable_nat_add_iff 1).mpr hx)

private lemma tsum_norm_sq_oneShiftedBSeq (θ : ℕ → ℝ) {x : ℕ → ℂ}
    (hx : Summable fun i : ℕ ↦ ‖x i‖ ^ 2) :
    (∑' i : ℕ, ‖oneShiftedBSeq θ x i‖ ^ 2) = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  rw [(summable_norm_sq_oneShiftedBSeq θ hx).tsum_eq_zero_add, hx.tsum_eq_zero_add]
  change ‖x 0‖ ^ 2 + ∑' i : ℕ, ‖oneShiftedASeq θ (fun j ↦ x (j + 1)) i‖ ^ 2 =
    ‖x 0‖ ^ 2 + ∑' i : ℕ, ‖x (i + 1)‖ ^ 2
  rw [tsum_norm_sq_oneShiftedASeq θ ((summable_nat_add_iff 1).mpr hx)]

private noncomputable def oneShiftedBLinear (θ : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun x := ⟨oneShiftedBSeq θ x, memℓp_two_iff_summable_norm_sq.mpr
    (summable_norm_sq_oneShiftedBSeq θ (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)))⟩
  map_add' x y := by
    apply lp.ext; ext i; cases i with
    | zero => rfl
    | succ m =>
      simp only [lp.coeFn_add, Pi.add_apply, oneShiftedBSeq, oneShiftedASeq]; split_ifs <;> ring
  map_smul' c x := by
    apply lp.ext; ext i; cases i with
    | zero => rfl
    | succ m =>
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, oneShiftedBSeq,
        oneShiftedASeq]
      split_ifs <;> ring

private lemma norm_oneShiftedBLinear (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) :
    ‖oneShiftedBLinear θ x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  exact tsum_norm_sq_oneShiftedBSeq θ (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x))

/-- One-shifted block-diagonal reflection $B = \mathrm{diag}(1, r(\theta_0), r(\theta_1), \dots)$
on `ℓ²(ℕ, ℂ)`. -/
noncomputable def oneShiftedB (θ : ℕ → ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (oneShiftedBLinear θ).mkContinuous 1 fun x ↦ by rw [norm_oneShiftedBLinear, one_mul]
/-- Definitional unfolding of `oneShiftedB` at coordinate `i : ℕ`. -/
theorem oneShiftedB_def (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (i : ℕ) :
    (oneShiftedB θ x) i =
      match i with
      | 0 => x 0
      | m + 1 =>
        if m % 2 = 0 then
          (Real.cos (θ (m / 2)) : ℂ) * x (2 * (m / 2) + 1) +
            (Real.sin (θ (m / 2)) : ℂ) * x (2 * (m / 2) + 2)
        else
          (Real.sin (θ (m / 2)) : ℂ) * x (2 * (m / 2) + 1) -
            (Real.cos (θ (m / 2)) : ℂ) * x (2 * (m / 2) + 2) := by cases i <;> rfl
@[simp, grind =] theorem oneShiftedB_apply_zero (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) :
    (oneShiftedB θ x) 0 = x 0 := (rfl)
@[simp, grind =] theorem oneShiftedB_apply_odd (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (oneShiftedB θ x) (2 * k + 1) =
      (Real.cos (θ k) : ℂ) * x (2 * k + 1) + (Real.sin (θ k) : ℂ) * x (2 * k + 2) :=
  oneShiftedASeq_even θ (fun j ↦ x (j + 1)) k
@[simp, grind =] theorem oneShiftedB_apply_even_succ (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (oneShiftedB θ x) (2 * k + 2) =
      (Real.sin (θ k) : ℂ) * x (2 * k + 1) - (Real.cos (θ k) : ℂ) * x (2 * k + 2) :=
  oneShiftedASeq_odd θ (fun j ↦ x (j + 1)) k
/-- `oneShiftedB θ` is norm-preserving on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem norm_oneShiftedB_apply (θ : ℕ → ℝ) (x : ℓ²(ℕ, ℂ)) : ‖oneShiftedB θ x‖ = ‖x‖ :=
  norm_oneShiftedBLinear θ x

/-- `oneShiftedB θ` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_oneShiftedB (θ : ℕ → ℝ) : IsSelfAdjoint (oneShiftedB θ) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪oneShiftedB θ x, y⟫_ℂ = ⟪x, oneShiftedB θ y⟫_ℂ
  have h1 := lp.summable_inner (𝕜 := ℂ) (oneShiftedB θ x) y
  have h2 := lp.summable_inner (𝕜 := ℂ) x (oneShiftedB θ y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, h1.tsum_eq_zero_add, h2.tsum_eq_zero_add,
    oneShiftedB_apply_zero, oneShiftedB_apply_zero,
    tsum_eq_tsum_pair ((summable_nat_add_iff 1).mpr h1),
    tsum_eq_tsum_pair ((summable_nat_add_iff 1).mpr h2)]
  congr 2; ext k
  simp only [show 2 * k + 1 + 1 = 2 * k + 2 by omega, oneShiftedB_apply_odd,
    oneShiftedB_apply_even_succ]
  exact inner_angle_pair (θ k) (x (2 * k + 1)) (x (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 2))

@[simp] theorem adjoint_oneShiftedB (θ : ℕ → ℝ) : adjoint (oneShiftedB θ) = oneShiftedB θ :=
  (isSelfAdjoint_oneShiftedB θ).adjoint_eq
@[simp] theorem star_oneShiftedB (θ : ℕ → ℝ) : star (oneShiftedB θ) = oneShiftedB θ :=
  (isSelfAdjoint_oneShiftedB θ).star_eq

/-- `oneShiftedB θ` is an involution on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem oneShiftedB_mul_self (θ : ℕ → ℝ) : oneShiftedB θ * oneShiftedB θ = 1 := by
  ext x n; cases n with
  | zero => simp
  | succ m =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · simpa using angle_pair_involutive_fst (θ k) (x (2 * k + 1)) (x (2 * k + 2))
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      simpa using angle_pair_involutive_snd (θ k) (x (2 * k + 1)) (x (2 * k + 2))

/-- The operator norm of `oneShiftedB θ` is `1`. -/
@[simp] theorem norm_oneShiftedB (θ : ℕ → ℝ) : ‖oneShiftedB θ‖ = 1 :=
  opNorm_eq_one_of_norm_eq (norm_oneShiftedB_apply θ) (lp.single 2 0 (1 : ℂ)) (by simp)

/-- Half of `oneShiftedB θ + 1` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_half_oneShiftedB_add_one (θ : ℕ → ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (oneShiftedB θ + 1)) :=
  isStarProjection_half_add_one (isSelfAdjoint_oneShiftedB θ) (oneShiftedB_mul_self θ)

/-- Constant-angle unshifted block involution $A(\omega) = \mathrm{diag}(r(\omega), r(\omega),
\dots)$ on `ℓ²(ℕ, ℂ)`. -/
noncomputable def constOneShiftedA (ω : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedA (fun _ ↦ ω)
/-- Definitional unfolding of `constOneShiftedA`. -/
theorem constOneShiftedA_def (ω : ℝ) : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := (rfl)
@[simp, grind =] theorem constOneShiftedA_apply_even (ω : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (constOneShiftedA ω x) (2 * k) =
      (Real.cos ω : ℂ) * x (2 * k) + (Real.sin ω : ℂ) * x (2 * k + 1) :=
  oneShiftedA_apply_even (fun _ ↦ ω) x k
@[simp, grind =] theorem constOneShiftedA_apply_odd (ω : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (constOneShiftedA ω x) (2 * k + 1) =
      (Real.sin ω : ℂ) * x (2 * k) - (Real.cos ω : ℂ) * x (2 * k + 1) :=
  oneShiftedA_apply_odd (fun _ ↦ ω) x k
/-- `constOneShiftedA ω` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_constOneShiftedA (ω : ℝ) : IsSelfAdjoint (constOneShiftedA ω) :=
  isSelfAdjoint_oneShiftedA (fun _ ↦ ω)
@[simp] theorem constOneShiftedA_mul_self (ω : ℝ) : constOneShiftedA ω * constOneShiftedA ω = 1 :=
  oneShiftedA_mul_self (fun _ ↦ ω)
@[simp] theorem norm_constOneShiftedA (ω : ℝ) : ‖constOneShiftedA ω‖ = 1 :=
  norm_oneShiftedA (fun _ ↦ ω)
/-- Half of `constOneShiftedA ω + 1` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_half_constOneShiftedA_add_one (ω : ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (constOneShiftedA ω + 1)) :=
  isStarProjection_half_oneShiftedA_add_one (fun _ ↦ ω)

/-- Constant-angle one-shifted block involution $B(\theta) = \mathrm{diag}(1, r(\theta), r(\theta),
\dots)$ on `ℓ²(ℕ, ℂ)`. -/
noncomputable def constOneShiftedB (θ : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedB (fun _ ↦ θ)
/-- Definitional unfolding of `constOneShiftedB`. -/
theorem constOneShiftedB_def (θ : ℝ) : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := (rfl)
@[simp, grind =] theorem constOneShiftedB_apply_zero (θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    (constOneShiftedB θ x) 0 = x 0 := (rfl)
@[simp, grind =] theorem constOneShiftedB_apply_odd (θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (constOneShiftedB θ x) (2 * k + 1) =
      (Real.cos θ : ℂ) * x (2 * k + 1) + (Real.sin θ : ℂ) * x (2 * k + 2) :=
  oneShiftedB_apply_odd (fun _ ↦ θ) x k
@[simp, grind =] theorem constOneShiftedB_apply_even_succ (θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    (constOneShiftedB θ x) (2 * k + 2) =
      (Real.sin θ : ℂ) * x (2 * k + 1) - (Real.cos θ : ℂ) * x (2 * k + 2) :=
  oneShiftedB_apply_even_succ (fun _ ↦ θ) x k
/-- `constOneShiftedB θ` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_constOneShiftedB (θ : ℝ) : IsSelfAdjoint (constOneShiftedB θ) :=
  isSelfAdjoint_oneShiftedB (fun _ ↦ θ)
@[simp] theorem constOneShiftedB_mul_self (θ : ℝ) : constOneShiftedB θ * constOneShiftedB θ = 1 :=
  oneShiftedB_mul_self (fun _ ↦ θ)
@[simp] theorem norm_constOneShiftedB (θ : ℝ) : ‖constOneShiftedB θ‖ = 1 :=
  norm_oneShiftedB (fun _ ↦ θ)
/-- Half of `constOneShiftedB θ + 1` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_half_constOneShiftedB_add_one (θ : ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (constOneShiftedB θ + 1)) :=
  isStarProjection_half_oneShiftedB_add_one (fun _ ↦ θ)

/-- First-block perturbed involution $A = \mathrm{diag}(r(\omega), r(\theta), r(\theta), \dots)$
on `ℓ²(ℕ, ℂ)`. -/
noncomputable def firstPerturbedOneShiftedA (ω θ : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  oneShiftedA (fun k ↦ if k = 0 then ω else θ)
/-- Definitional unfolding of `firstPerturbedOneShiftedA`. -/
theorem firstPerturbedOneShiftedA_def (ω θ : ℝ) :
    firstPerturbedOneShiftedA ω θ = oneShiftedA (fun k ↦ if k = 0 then ω else θ) := (rfl)
@[simp] theorem firstPerturbedOneShiftedA_self (θ : ℝ) :
    firstPerturbedOneShiftedA θ θ = constOneShiftedA θ := by
  simp [firstPerturbedOneShiftedA_def, constOneShiftedA_def]
@[simp, grind =] theorem firstPerturbedOneShiftedA_apply_zero (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    (firstPerturbedOneShiftedA ω θ x) 0 = (Real.cos ω : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
  simpa [firstPerturbedOneShiftedA_def] using
    oneShiftedA_apply_even (fun k ↦ if k = 0 then ω else θ) x 0
@[simp, grind =] theorem firstPerturbedOneShiftedA_apply_one (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    (firstPerturbedOneShiftedA ω θ x) 1 = (Real.sin ω : ℂ) * x 0 - (Real.cos ω : ℂ) * x 1 := by
  simpa [firstPerturbedOneShiftedA_def] using
    oneShiftedA_apply_odd (fun k ↦ if k = 0 then ω else θ) x 0
@[simp, grind =] theorem firstPerturbedOneShiftedA_apply_even_succ (ω θ : ℝ) (x : ℓ²(ℕ, ℂ))
    (k : ℕ) : (firstPerturbedOneShiftedA ω θ x) (2 * (k + 1)) =
      (Real.cos θ : ℂ) * x (2 * (k + 1)) + (Real.sin θ : ℂ) * x (2 * (k + 1) + 1) := by
  simp [firstPerturbedOneShiftedA_def]
@[simp, grind =] theorem firstPerturbedOneShiftedA_apply_odd_succ (ω θ : ℝ) (x : ℓ²(ℕ, ℂ))
    (k : ℕ) : (firstPerturbedOneShiftedA ω θ x) (2 * (k + 1) + 1) =
      (Real.sin θ : ℂ) * x (2 * (k + 1)) - (Real.cos θ : ℂ) * x (2 * (k + 1) + 1) := by
  simp [firstPerturbedOneShiftedA_def]
/-- `firstPerturbedOneShiftedA ω θ` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_firstPerturbedOneShiftedA (ω θ : ℝ) :
    IsSelfAdjoint (firstPerturbedOneShiftedA ω θ) := isSelfAdjoint_oneShiftedA _
@[simp] theorem firstPerturbedOneShiftedA_mul_self (ω θ : ℝ) :
    firstPerturbedOneShiftedA ω θ * firstPerturbedOneShiftedA ω θ = 1 := oneShiftedA_mul_self _
@[simp] theorem norm_firstPerturbedOneShiftedA (ω θ : ℝ) : ‖firstPerturbedOneShiftedA ω θ‖ = 1 :=
  norm_oneShiftedA _
/-- Half of `firstPerturbedOneShiftedA ω θ + 1` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_half_firstPerturbedOneShiftedA_add_one (ω θ : ℝ) :
    IsStarProjection ((2 : ℂ)⁻¹ • (firstPerturbedOneShiftedA ω θ + 1)) :=
  isStarProjection_half_oneShiftedA_add_one _

end OneShifted

/-! ### Finite-section inclusions, projections, and compressions on `ℓ²(ℕ, ℂ)` -/

section Truncation

private lemma hasSum_truncInclusion_norm_sq (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun i : ℕ ↦ ‖(if h : i < n then v ⟨i, h⟩ else 0 : ℂ)‖ ^ 2) (‖v‖ ^ 2) := by
  have hsum : (∑ i ∈ Finset.range n, ‖(if h : i < n then v ⟨i, h⟩ else 0 : ℂ)‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ‖(if h : i < n then v ⟨i, h⟩ else 0 : ℂ)‖ ^ 2) n]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by rw [Finset.mem_range] at hi; simp [hi]

/-- Isometric coordinate inclusion of `EuclideanSpace ℂ (Fin n)` into the initial `n` coordinates
of `ℓ²(ℕ, ℂ)`, extending by zero for `i ≥ n`. -/
noncomputable def truncInclusion (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] ℓ²(ℕ, ℂ) where
  toFun v := ⟨fun i ↦ if h : i < n then v ⟨i, h⟩ else 0,
    memℓp_two_iff_summable_norm_sq.mpr (hasSum_truncInclusion_norm_sq n v).summable⟩
  map_add' u v := by apply lp.ext; ext i; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    apply lp.ext; ext i
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((lp_norm_sq_eq_tsum _).trans (hasSum_truncInclusion_norm_sq n v).tsum_eq)

@[simp, grind =] theorem truncInclusion_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) (i : ℕ) :
    truncInclusion n v i = if h : i < n then v ⟨i, h⟩ else 0 := (rfl)
@[simp] theorem truncInclusion_single (n : ℕ) (j : Fin n) :
    truncInclusion n (PiLp.single 2 j (1 : ℂ)) = lp.single 2 (j : ℕ) (1 : ℂ) := by
  apply lp.ext; ext i; rw [truncInclusion_apply, lp.single_apply]
  split_ifs with hi
  · rw [PiLp.single_apply, Pi.single_apply]; simp [Fin.ext_iff, eq_comm]
  · simp [show (j : ℕ) ≠ i from fun h ↦ hi (h ▸ j.isLt)]

/-- Coordinate cutoff map `ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n)` defined as the Hilbert adjoint
of `truncInclusion n`. -/
noncomputable def truncCutoff (n : ℕ) : ℓ²(ℕ, ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (truncInclusion n).toContinuousLinearMap.adjoint
/-- Definitional unfolding of `truncCutoff`. -/
theorem truncCutoff_def (n : ℕ) :
    truncCutoff n = (truncInclusion n).toContinuousLinearMap.adjoint := (rfl)
@[simp, grind =] theorem truncCutoff_apply (n : ℕ) (x : ℓ²(ℕ, ℂ)) (j : Fin n) :
    truncCutoff n x j = x j := by
  have hinner : ⟪PiLp.single 2 j (1 : ℂ), truncCutoff n x⟫_ℂ = truncCutoff n x j := by
    rw [PiLp.inner_apply]; simp [PiLp.single_apply]
  rw [← hinner, truncCutoff_def, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    truncInclusion_single, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
@[simp] theorem adjoint_truncCutoff (n : ℕ) :
    adjoint (truncCutoff n) = (truncInclusion n).toContinuousLinearMap := by
  rw [truncCutoff_def, adjoint_adjoint]
@[simp] theorem truncCutoff_truncInclusion (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    truncCutoff n (truncInclusion n v) = v := by ext j; simp [j.isLt]
/-- `truncCutoff n` is norm-contractive. -/
theorem norm_truncCutoff_le (n : ℕ) : ‖truncCutoff n‖ ≤ 1 := by
  rw [truncCutoff_def, LinearIsometryEquiv.norm_map]
  exact (truncInclusion n).norm_toContinuousLinearMap_le

/-- Orthogonal coordinate truncation projection $P_n$ on `ℓ²(ℕ, ℂ)` retaining the first `n`
coordinates. -/
noncomputable def truncProjection (n : ℕ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (truncInclusion n).toContinuousLinearMap ∘L truncCutoff n
/-- Definitional unfolding of `truncProjection`. -/
theorem truncProjection_def (n : ℕ) :
    truncProjection n = (truncInclusion n).toContinuousLinearMap ∘L truncCutoff n := (rfl)
@[simp, grind =] theorem truncProjection_apply (n : ℕ) (x : ℓ²(ℕ, ℂ)) (i : ℕ) :
    truncProjection n x i = if i < n then x i else 0 := by
  rw [truncProjection_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    truncInclusion_apply]
  split_ifs with h
  · exact truncCutoff_apply n x ⟨i, h⟩
  · rfl
/-- `truncProjection n` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_truncProjection (n : ℕ) : IsSelfAdjoint (truncProjection n) := by
  rw [isSelfAdjoint_iff, star_eq_adjoint, truncProjection_def, adjoint_comp, adjoint_truncCutoff,
    ← truncCutoff_def]
@[simp] theorem truncProjection_mul_self (n : ℕ) :
    truncProjection n * truncProjection n = truncProjection n := by
  ext x i; rw [mul_def, comp_apply, truncProjection_apply, truncProjection_apply]
  split_ifs <;> rfl
/-- `truncProjection n` is an orthogonal projection on `ℓ²(ℕ, ℂ)`. -/
theorem isStarProjection_truncProjection (n : ℕ) : IsStarProjection (truncProjection n) :=
  ⟨truncProjection_mul_self n, (isSelfAdjoint_truncProjection n).star_eq⟩
/-- `truncProjection n` is norm-contractive. -/
theorem norm_truncProjection_le (n : ℕ) : ‖truncProjection n‖ ≤ 1 := by
  rw [truncProjection_def]
  exact (opNorm_comp_le _ _).trans
    ((mul_le_mul (truncInclusion n).norm_toContinuousLinearMap_le (norm_truncCutoff_le n)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
/-- Every finite coordinate projection `truncProjection n` is a compact operator on `ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_truncProjection (n : ℕ) : IsCompactOperator (truncProjection n) := by
  have : LocallyCompactSpace (EuclideanSpace ℂ (Fin n)) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ _
  rw [truncProjection_def]
  exact (isCompactOperator_of_locallyCompactSpace_dom (truncCutoff n)).clm_comp
    (truncInclusion n).toContinuousLinearMap

/-- Strong convergence $P_n x \to x$ of the coordinate truncation projections on `ℓ²(ℕ, ℂ)`. -/
theorem tendsto_truncProjection (x : ℓ²(ℕ, ℂ)) :
    Tendsto (fun n : ℕ ↦ truncProjection n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx : Summable fun i : ℕ ↦ ‖x i‖ ^ 2 := memℓp_two_iff_summable_norm_sq.mp (lp.memℓp x)
  have hnorm (n : ℕ) : ‖truncProjection n x - x‖ = Real.sqrt (∑' k : ℕ, ‖x (k + n)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), lp_norm_sq_eq_tsum]; congr 1
    let g : ℕ → ℝ := fun i ↦ ‖(truncProjection n x - x) i‖ ^ 2
    have hg : Summable g := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
      simp only [g, lp.coeFn_sub, Pi.sub_apply, truncProjection_apply]; split_ifs <;> simp) hx
    rw [← hg.sum_add_tsum_nat_add n, Finset.sum_eq_zero (fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [g, hi]), zero_add]
    exact tsum_congr fun k ↦ by simp [g, show ¬ (k + n < n) by omega]
  simp_rw [hnorm]
  have hlim := (Real.continuous_sqrt.tendsto 0).comp (tendsto_sum_nat_add fun i : ℕ ↦ ‖x i‖ ^ 2)
  rwa [Real.sqrt_zero] at hlim

/-- Finite $n \times n$ section compression $P_n T P_n$ of `T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def truncSection (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  truncCutoff n ∘L T ∘L (truncInclusion n).toContinuousLinearMap
/-- Definitional unfolding of `truncSection`. -/
theorem truncSection_def (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    truncSection T n = truncCutoff n ∘L T ∘L (truncInclusion n).toContinuousLinearMap := (rfl)
@[simp, grind =] theorem truncSection_apply (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    truncSection T n v j = T (truncInclusion n v) j := truncCutoff_apply n _ j
@[simp] theorem truncSection_zero (n : ℕ) :
    truncSection (0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) n = 0 := by ext v j; simp
@[simp] theorem truncSection_add (S T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    truncSection (S + T) n = truncSection S n + truncSection T n := by ext v j; simp
@[simp] theorem truncSection_sub (S T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    truncSection (S - T) n = truncSection S n - truncSection T n := by ext v j; simp
@[simp] theorem truncSection_smul (c : ℂ) (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    truncSection (c • T) n = c • truncSection T n := by ext v j; simp
@[simp] theorem truncSection_one (n : ℕ) : truncSection (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) n = 1 := by
  ext v j; simp [j.isLt]
@[simp] theorem adjoint_truncSection (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    adjoint (truncSection T n) = truncSection (adjoint T) n := by
  rw [truncSection_def, truncSection_def, adjoint_comp, adjoint_comp, adjoint_truncCutoff,
    ← truncCutoff_def, comp_assoc]
@[simp] theorem star_truncSection (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    star (truncSection T n) = truncSection (star T) n := adjoint_truncSection T n
/-- Self-adjointness of `T` passes to every finite section `truncSection T n`. -/
theorem isSelfAdjoint_truncSection {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)} (hT : IsSelfAdjoint T) (n : ℕ) :
    IsSelfAdjoint (truncSection T n) := by rw [isSelfAdjoint_iff, star_truncSection, hT.star_eq]

/-- Finite-section compression is norm-contractive: `‖truncSection T n‖ ≤ ‖T‖`. -/
theorem norm_truncSection_le (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (n : ℕ) :
    ‖truncSection T n‖ ≤ ‖T‖ := by
  rw [truncSection_def]
  calc
    ‖truncCutoff n ∘L T ∘L (truncInclusion n).toContinuousLinearMap‖ ≤
        ‖truncCutoff n‖ * (‖T‖ * ‖(truncInclusion n).toContinuousLinearMap‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by
      gcongr
      · exact norm_truncCutoff_le n
      · exact (truncInclusion n).norm_toContinuousLinearMap_le
    _ = ‖T‖ := by ring

end Truncation

/-! ### Symmetric tridiagonal cosine Toeplitz operator on `ℓ²(ℕ, ℂ)` -/

section TridiagCosToeplitz

private noncomputable def tridiagCosSymbol (s : ℝ) : C(UnitAddCircle, ℂ) :=
  (s : ℂ) • (fourier (T := 1) (-1) + fourier (T := 1) 1)

private lemma star_tridiagCosSymbol (s : ℝ) :
    star (tridiagCosSymbol s) = tridiagCosSymbol s := by
  ext t
  simp only [tridiagCosSymbol, ContinuousMap.star_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, star_mul', star_add, RCLike.star_def,
    Complex.conj_ofReal, ← fourier_neg, neg_neg, add_comm]

private lemma tridiagCosSymbol_coe_apply (s x : ℝ) :
    tridiagCosSymbol s (x : UnitAddCircle) = ((2 * s * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [tridiagCosSymbol, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    show (-1 : ℤ) = -(1 : ℤ) from rfl, fourier_neg, fourier_coe_apply]
  have hexp : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑x / (1 : ℝ) : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma range_tridiagCosSymbol (s : ℝ) :
    Set.range (tridiagCosSymbol s) = Complex.ofReal '' Set.Icc (-2 * |s|) (2 * |s|) := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [tridiagCosSymbol_coe_apply]
    refine ⟨2 * s * Real.cos (2 * Real.pi * x), ?_, rfl⟩
    have habs : |2 * s * Real.cos (2 * Real.pi * x)| ≤ 2 * |s| := by
      calc
        |2 * s * Real.cos (2 * Real.pi * x)| = 2 * |s| * |Real.cos (2 * Real.pi * x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * |s| := mul_one _
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_Icc] at hy
    rcases eq_or_ne s 0 with rfl | hs
    · have hy0 : y = 0 := by simp only [abs_zero, mul_zero] at hy; linarith
      subst hy0; refine ⟨((0 : ℝ) : UnitAddCircle), ?_⟩
      rw [tridiagCosSymbol_coe_apply]; simp
    · have hu : y / (2 * s) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          div_le_one (by positivity : 0 < 2 * |s|), abs_le]
        exact ⟨by linarith, hy.2⟩
      refine ⟨((Real.arccos (y / (2 * s)) / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
      rw [tridiagCosSymbol_coe_apply, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        Real.cos_arccos hu.1 hu.2]
      congr 1; field_simp [hs]

/-- Symmetric tridiagonal cosine Toeplitz operator on `ℓ²(ℕ, ℂ)` obtained by transporting
`TauCeti.continuousToeplitz` of symbol $a(t) = s(e_{-1}(t) + e_1(t)) = 2s\cos(2\pi t)$ along
`TauCeti.hardyBasis.repr : TauCeti.HardySpace ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`. -/
noncomputable def tridiagCosToeplitz (s : ℝ) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  TauCeti.hardyBasis.repr.conjStarAlgEquiv
    (TauCeti.continuousToeplitz ((s : ℂ) • (fourier (T := 1) (-1) + fourier (T := 1) 1)))
/-- Definitional identification of `tridiagCosToeplitz s` with `TauCeti.continuousToeplitz` under
`TauCeti.hardyBasis.repr`. -/
theorem tridiagCosToeplitz_def (s : ℝ) :
    tridiagCosToeplitz s =
      TauCeti.hardyBasis.repr.conjStarAlgEquiv
        (TauCeti.continuousToeplitz
          ((s : ℂ) • (fourier (T := 1) (-1) + fourier (T := 1) 1))) := (rfl)

private lemma hardy_shift_repr_zero (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) 0 = 0 := by
  rw [TauCeti.hardyBasis.repr_apply_apply, ← adjoint_inner_left]
  have hadj0 : adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) (TauCeti.hardyBasis 0) = 0 := by
    apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
    rw [map_zero TauCeti.hardyBasis.repr, lp.coeFn_zero, Pi.zero_apply,
      TauCeti.hardyBasis.repr_apply_apply, adjoint_inner_right,
      TauCeti.toeplitz_fourierLp_one_hardyBasis,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (k + 1) 0]; simp
  rw [hadj0, inner_zero_left]

private lemma hardy_shift_repr_succ (f : TauCeti.HardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) (m + 1) =
      TauCeti.hardyBasis.repr f m := by
  rw [TauCeti.hardyBasis.repr_apply_apply, ← adjoint_inner_left]
  have hadjm : adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) (TauCeti.hardyBasis (m + 1)) =
      TauCeti.hardyBasis m := by
    apply TauCeti.hardyBasis.repr.injective; apply lp.ext; ext k
    rw [TauCeti.hardyBasis.repr_apply_apply, TauCeti.hardyBasis.repr_apply_apply,
      adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (k + 1) (m + 1),
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal k m]; simp
  rw [hadjm, ← TauCeti.hardyBasis.repr_apply_apply]

@[simp, grind =] theorem tridiagCosToeplitz_apply_zero (s : ℝ) (x : ℓ²(ℕ, ℂ)) :
    tridiagCosToeplitz s x 0 = (s : ℂ) * x 1 := by
  rw [tridiagCosToeplitz_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    map_smul, map_add, smul_apply, add_apply, map_smul, map_add, lp.coeFn_smul, lp.coeFn_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, TauCeti.continuousToeplitz_fourier,
    TauCeti.continuousToeplitz_fourier, hardy_shift_repr_zero, add_zero,
    show (-1 : ℤ) = -(1 : ℤ) from rfl, TauCeti.toeplitz_fourierLp_neg 1,
    TauCeti.hardyBasis.repr_apply_apply, adjoint_inner_right,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, ← TauCeti.hardyBasis.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
@[simp, grind =] theorem tridiagCosToeplitz_apply_succ (s : ℝ) (x : ℓ²(ℕ, ℂ)) (m : ℕ) :
    tridiagCosToeplitz s x (m + 1) = (s : ℂ) * x m + (s : ℂ) * x (m + 2) := by
  rw [tridiagCosToeplitz_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    map_smul, map_add, smul_apply, add_apply, map_smul, map_add, lp.coeFn_smul, lp.coeFn_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, TauCeti.continuousToeplitz_fourier,
    TauCeti.continuousToeplitz_fourier, hardy_shift_repr_succ,
    show (-1 : ℤ) = -(1 : ℤ) from rfl, TauCeti.toeplitz_fourierLp_neg 1,
    TauCeti.hardyBasis.repr_apply_apply, adjoint_inner_right,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, ← TauCeti.hardyBasis.repr_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]; ring
/-- `tridiagCosToeplitz s` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_tridiagCosToeplitz (s : ℝ) : IsSelfAdjoint (tridiagCosToeplitz s) := by
  change IsSelfAdjoint
    (TauCeti.hardyBasis.repr.conjStarAlgEquiv (TauCeti.continuousToeplitz (tridiagCosSymbol s)))
  rw [isSelfAdjoint_iff, ← map_star, TauCeti.star_continuousToeplitz, star_tridiagCosSymbol]

private lemma essentialSpectrum_conjStarAlgEquiv {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    essentialSpectrum ℂ (e.conjStarAlgEquiv T) = essentialSpectrum ℂ T := by
  ext μ; rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not]
  have hconj : e.conjStarAlgEquiv T - μ • 1 =
      (e.toContinuousLinearEquiv : H →L[ℂ] K).comp
        ((T - μ • 1).comp (e.symm.toContinuousLinearEquiv : K →L[ℂ] H)) := by
    rw [show e.conjStarAlgEquiv T - μ • 1 = e.conjStarAlgEquiv (T - μ • 1) by
      rw [map_sub, map_smul, map_one], LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [hconj]
  refine ⟨fun hF ↦ ?_, fun hF ↦ (hF.comp_equiv e.symm.toContinuousLinearEquiv).equiv_comp
    e.toContinuousLinearEquiv⟩
  have h1 := (hF.equiv_comp e.symm.toContinuousLinearEquiv).comp_equiv e.toContinuousLinearEquiv
  have heq : ((e.symm.toContinuousLinearEquiv : K →L[ℂ] H).comp
      ((e.toContinuousLinearEquiv : H →L[ℂ] K).comp
        ((T - μ • 1).comp (e.symm.toContinuousLinearEquiv : K →L[ℂ] H)))).comp
          (e.toContinuousLinearEquiv : H →L[ℂ] K) = T - μ • 1 := by ext x; simp
  rwa [heq] at h1

/-- The Fredholm essential spectrum of `tridiagCosToeplitz s` over `ℂ` is $[-2|s|, 2|s|]$. -/
theorem essentialSpectrum_tridiagCosToeplitz (s : ℝ) :
    essentialSpectrum ℂ (tridiagCosToeplitz s) =
      Complex.ofReal '' Set.Icc (-2 * |s|) (2 * |s|) := by
  rw [tridiagCosToeplitz_def, essentialSpectrum_conjStarAlgEquiv]
  change essentialSpectrum ℂ (TauCeti.continuousToeplitz (tridiagCosSymbol s)) = _
  rw [TauCeti.essentialSpectrum_continuousToeplitz, range_tridiagCosSymbol]

/-- The complex spectrum of `tridiagCosToeplitz s` equals $[-2|s|, 2|s|]$. -/
theorem spectrum_tridiagCosToeplitz (s : ℝ) :
    spectrum ℂ (tridiagCosToeplitz s) = Complex.ofReal '' Set.Icc (-2 * |s|) (2 * |s|) := by
  have hsaT : IsSelfAdjoint (TauCeti.continuousToeplitz (tridiagCosSymbol s)) := by
    rw [isSelfAdjoint_iff, TauCeti.star_continuousToeplitz, star_tridiagCosSymbol]
  rw [tridiagCosToeplitz_def, AlgEquiv.spectrum_eq TauCeti.hardyBasis.repr.conjStarAlgEquiv]
  change spectrum ℂ (TauCeti.continuousToeplitz (tridiagCosSymbol s)) = _
  rw [TauCeti.spectrum_continuousToeplitz, ← range_tridiagCosSymbol]
  refine Set.union_eq_left.mpr fun μ ⟨hne, hwind⟩ ↦ ?_
  have hμ_spec : μ ∈ spectrum ℂ (TauCeti.continuousToeplitz (tridiagCosSymbol s)) := by
    rw [TauCeti.spectrum_continuousToeplitz]; exact Or.inr ⟨hne, hwind⟩
  have hμ_real : star μ = μ := by
    rw [hsaT.mem_spectrum_eq_re hμ_spec, RCLike.star_def, Complex.conj_ofReal]
  let b : C(UnitAddCircle, ℂ) := tridiagCosSymbol s - ContinuousMap.const UnitAddCircle μ
  have hb_star : star b = b := by
    dsimp [b]
    rw [star_sub, star_tridiagCosSymbol]
    ext t; simp [hμ_real]
  have hw := TauCeti.circleWindingNumber_star (a := b) fun t ↦ sub_ne_zero.mpr (hne t)
  rw [hb_star] at hw
  have hw0 : ∀ k : ℤ, k = -k → k = 0 := by omega
  exact False.elim (hwind (hw0 _ hw))

/-- The real spectrum of `tridiagCosToeplitz s` equals `Set.Icc (-2 * |s|) (2 * |s|)`. -/
theorem spectrum_real_tridiagCosToeplitz (s : ℝ) :
    spectrum ℝ (tridiagCosToeplitz s) = Set.Icc (-2 * |s|) (2 * |s|) := by
  ext μ
  rw [mem_spectrum_real_iff_complex, spectrum_tridiagCosToeplitz s,
    Complex.ofReal_injective.mem_set_image]

end TridiagCosToeplitz

end Papers.arxiv_2601_09392

end
