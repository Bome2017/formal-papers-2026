module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Magnetocrystalline Anisotropy Potentials and Cubic Energy Bounds

Crystallographic anisotropy axes, directional invariants, and isotropic, transversely isotropic,
and cubic magnetocrystalline anisotropy energy densities from Section 4 of `arXiv:2601.16122v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `anisoAxis_zero_eq_vec3`, `anisoAxis_one_eq_vec3`, `anisoAxis_two_eq_vec3`, `norm_anisoAxis`,
  `inner_anisoAxis`, `anisoProj_apply`: Cartesian representation, unit norm, orthonormality, and
  coordinate extraction for the crystallographic axes $\bm{a}_i$ and invariants $J_i(\bm{m})$.
* `isotropicAnisotropy`, `gradient_isotropicAnisotropy`, `crossVec_gradient_isotropicAnisotropy`:
  isotropic anisotropy potential $\frac{K_1}{2}\bm{m}\cdot\bm{m}$, its Euclidean gradient
  $K_1\bm{m}$, and vanishing precessional torque.
* `transverseIsoAnisotropy`, `gradient_transverseIsoAnisotropy`,
  `crossVec_gradient_transverseIsoAnisotropy`: transversely isotropic potential
  $\frac{K_1}{2}(1 - J_1^2)$, its Euclidean gradient $-K_1 m_1 \bm{a}_1$, and precessional
  torque identity.
* `cubicAnisotropy`, `cubicAnisotropyGradVec`, `gradient_cubicAnisotropy`,
  `crossVec_gradient_cubicAnisotropy_anisoAxis`: cubic anisotropy potential
  $K_1(J_1^2 J_2^2 + J_2^2 J_3^2 + J_3^2 J_1^2) + K_2 J_1^2 J_2^2 J_3^2$, its exact Euclidean
  gradient, and vanishing precessional torque along $\langle 100 \rangle$.
* `cubicAnisotropy_neg`, `cubicAnisotropy_neg_coord`, `cubicAnisotropy_perm`: full octahedral
  $O_h = S_3 \ltimes (\mathbb{Z}/2\mathbb{Z})^3$ invariance of `cubicAnisotropy`.
* `cubicAnisotropy_galfenol_nonneg_of_norm_eq_one`, `cubicAnisotropy_galfenol_le_of_norm_eq_one`,
  `cubicAnisotropy_galfenol_eq_zero_iff_of_norm_eq_one`,
  `cubicAnisotropy_galfenolParams_nonneg_of_norm_eq_one`,
  `cubicAnisotropy_galfenolParams_le_of_norm_eq_one`,
  `cubicAnisotropy_galfenolParams_eq_zero_iff_of_norm_eq_one`,
  `cubicAnisotropy_galfenolParams_range_attainment`: global $S^2$ range $[0, 5000]$, sharp range
  attainment at $\langle 100 \rangle$ and $\langle 110 \rangle$, and characterization of the six
  $\langle 100 \rangle$ easy axes for Fe$_{81.3}$Ga$_{18.7}$ (`galfenolParams`,
  $K_1 = 2 \times 10^4\,\mathrm{J/m^3}$, $K_2 = -4.5 \times 10^4\,\mathrm{J/m^3}$).

## Source correspondence

* `sec_examples.tex`, lines 44–70: definitions and gradients of
  $\mathcal{H}^{\mathrm{iso}}$, $\mathcal{H}^{\mathrm{ti}}$, $\mathcal{H}^{\mathrm{cub}}$,
  directional invariants $J_i = \bm{m}\cdot\bm{a}_i$, and axes $\bm{a}_1, \bm{a}_2, \bm{a}_3$.
* `sec_examples.tex`, lines 71–84: cubic anisotropy energy surface for
  Fe$_{81.3}$Ga$_{18.7}$ ($K_1^{\mathrm{cub}} = 2 \times 10^4\,\mathrm{J/m^3}$,
  $K_2^{\mathrm{cub}} = -4.5 \times 10^4\,\mathrm{J/m^3}$), evaluations along $\langle 100 \rangle$,
  $\langle 110 \rangle$, and $\langle 111 \rangle$, sharp global bounds
  $0 \le \mathcal{H}^{\mathrm{cub}} \le 5000$ on $S^2$, and the exact zero-locus characterization at
  $\pm\bm{a}_i$.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

private lemma hasGradientAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {g x : E}
    (hf : HasFDerivAt f L x) (hL : ∀ v : E, L v = ⟪g, v⟫_ℝ) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hEq : L = InnerProductSpace.toDual ℝ E g := by
    ext v; rw [hL v, InnerProductSpace.toDual_apply_apply]
  rwa [← hEq]

/-! ### Anisotropy Axes and Directional Projections -/

/-- First crystallographic axis $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem anisoAxis_zero_eq_vec3 : anisoAxis 0 = vec3 1 0 0 :=
  ext_fin_three (by simp) (by simp) (by simp)

/-- Second crystallographic axis $\bm{a}_2 = [0, 1, 0]^T$. -/
theorem anisoAxis_one_eq_vec3 : anisoAxis 1 = vec3 0 1 0 :=
  ext_fin_three (by simp) (by simp) (by simp)

/-- Third crystallographic axis $\bm{a}_3 = [0, 0, 1]^T$. -/
theorem anisoAxis_two_eq_vec3 : anisoAxis 2 = vec3 0 0 1 :=
  ext_fin_three (by simp) (by simp) (by simp)

/-- `anisoAxis i` agrees with `EuclideanSpace.basisFun (Fin 3) ℝ i`. -/
theorem basisFun_eq_anisoAxis (i : Fin 3) : EuclideanSpace.basisFun (Fin 3) ℝ i = anisoAxis i := by
  rw [EuclideanSpace.basisFun_apply, anisoAxis_def]

/-- Every crystallographic axis has unit Euclidean norm. -/
@[simp, grind =] theorem norm_anisoAxis (i : Fin 3) : ‖anisoAxis i‖ = 1 := by
  rw [← basisFun_eq_anisoAxis]; exact OrthonormalBasis.norm_eq_one _ i

/-- Orthonormality of crystallographic axes: $\langle \bm{a}_i, \bm{a}_j \rangle = \delta_{ij}$. -/
theorem inner_anisoAxis (i j : Fin 3) :
    ⟪anisoAxis i, anisoAxis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [← basisFun_eq_anisoAxis, ← basisFun_eq_anisoAxis, OrthonormalBasis.inner_eq_ite]

/-- Evaluating $J_i(\bm{m}) = \bm{m} \cdot \bm{a}_i$ extracts the $i$-th Cartesian component. -/
@[simp, grind =] theorem anisoProj_apply (i : Fin 3) (m : EuclideanSpace ℝ (Fin 3)) :
    anisoProj i m = m i := by
  rw [anisoProj_def, ← basisFun_eq_anisoAxis, EuclideanSpace.inner_basisFun_real]

/-! ### Isotropic and Transversely Isotropic Anisotropy Potentials -/

section IsoAniso
variable (K₁ : ℝ) (m : EuclideanSpace ℝ (Fin 3))

/-- Isotropic anisotropy potential $\mathcal{H}^{\mathrm{iso}}(\bm{m}) = \frac{K_1}{2}\bm{m}^2$. -/
def isotropicAnisotropy : ℝ := (K₁ / 2) * ⟪m, m⟫_ℝ

/-- Definitional unfolding of `isotropicAnisotropy`. -/
theorem isotropicAnisotropy_def : isotropicAnisotropy K₁ m = (K₁ / 2) * ⟪m, m⟫_ℝ := by rfl

/-- Evaluation of `isotropicAnisotropy` in terms of $\|\bm{m}\|^2$. -/
@[simp, grind =] theorem isotropicAnisotropy_apply :
    isotropicAnisotropy K₁ m = (K₁ / 2) * ‖m‖ ^ 2 := by
  rw [isotropicAnisotropy_def, real_inner_self_eq_norm_sq]

/-- On the unit sphere $\|\bm{m}\| = 1$, `isotropicAnisotropy K₁ m = K₁ / 2`. -/
theorem isotropicAnisotropy_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1)
    (K₁ : ℝ) : isotropicAnisotropy K₁ m = K₁ / 2 := by
  rw [isotropicAnisotropy_apply, hm, one_pow, mul_one]

/-- Exact gradient of `isotropicAnisotropy`: $\nabla\mathcal{H}^{\mathrm{iso}} = K_1\bm{m}$. -/
theorem hasGradientAt_isotropicAnisotropy : HasGradientAt (isotropicAnisotropy K₁) (K₁ • m) m := by
  rw [show isotropicAnisotropy K₁ = fun u : EuclideanSpace ℝ (Fin 3) ↦ (K₁ / 2) * ‖u‖ ^ 2 from
    funext (isotropicAnisotropy_apply K₁)]
  refine hasGradientAt_of_hasFDerivAt
    ((hasStrictFDerivAt_norm_sq m).hasFDerivAt.const_mul (K₁ / 2)) fun v ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]; ring

/-- Euclidean gradient of `isotropicAnisotropy K₁` at `m`. -/
@[simp, grind =] theorem gradient_isotropicAnisotropy :
    gradient (isotropicAnisotropy K₁) m = K₁ • m :=
  (hasGradientAt_isotropicAnisotropy K₁ m).gradient

/-- `isotropicAnisotropy K₁` is Fréchet differentiable everywhere. -/
theorem differentiableAt_isotropicAnisotropy : DifferentiableAt ℝ (isotropicAnisotropy K₁) m :=
  (hasGradientAt_isotropicAnisotropy K₁ m).differentiableAt

/-- The isotropic anisotropy gradient exerts zero precessional torque on $\bm{m}$. -/
theorem crossVec_gradient_isotropicAnisotropy :
    crossVec m (gradient (isotropicAnisotropy K₁) m) = 0 := by
  have hself : crossVec m m = 0 :=
    ext_fin_three (by simp; ring) (by simp; ring) (by simp; ring)
  rw [gradient_isotropicAnisotropy, map_smul, hself, smul_zero]

/-- Transversely isotropic anisotropy potential $\frac{K_1}{2}(1 - J_1^2)$. -/
def transverseIsoAnisotropy : ℝ := (K₁ / 2) * (1 - anisoProj 0 m ^ 2)

/-- Definitional unfolding of `transverseIsoAnisotropy`. -/
theorem transverseIsoAnisotropy_def :
    transverseIsoAnisotropy K₁ m = (K₁ / 2) * (1 - anisoProj 0 m ^ 2) := by rfl

/-- Coordinate evaluation of `transverseIsoAnisotropy K₁ m`. -/
@[simp, grind =] theorem transverseIsoAnisotropy_apply :
    transverseIsoAnisotropy K₁ m = (K₁ / 2) * (1 - m 0 ^ 2) := by
  rw [transverseIsoAnisotropy_def, anisoProj_apply]

/-- Along $\bm{a}_1$, the transversely isotropic anisotropy energy vanishes. -/
theorem transverseIsoAnisotropy_anisoAxis_zero :
    transverseIsoAnisotropy K₁ (anisoAxis 0) = 0 := by simp

/-- Exact gradient of `transverseIsoAnisotropy`:
$\nabla\mathcal{H}^{\mathrm{ti}} = -K_1 m_1\bm{a}_1$. -/
theorem hasGradientAt_transverseIsoAnisotropy :
    HasGradientAt (transverseIsoAnisotropy K₁) ((-K₁ * m 0) • anisoAxis 0) m := by
  rw [show transverseIsoAnisotropy K₁ = fun u : EuclideanSpace ℝ (Fin 3) ↦
    (K₁ / 2) * (1 - u 0 ^ 2) from funext (transverseIsoAnisotropy_apply K₁)]
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 m (0 : Fin 3)
  refine hasGradientAt_of_hasFDerivAt
    (((hasFDerivAt_const (1 : ℝ) m).sub (hp0.pow 2)).const_mul (K₁ / 2)) fun v ↦ ?_
  simp only [smul_apply, sub_apply, zero_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    inner_smul_left, conj_trivial, anisoAxis_def, EuclideanSpace.inner_single_left]; ring

/-- Euclidean gradient of `transverseIsoAnisotropy K₁` at `m`. -/
@[simp, grind =] theorem gradient_transverseIsoAnisotropy :
    gradient (transverseIsoAnisotropy K₁) m = (-K₁ * m 0) • anisoAxis 0 :=
  (hasGradientAt_transverseIsoAnisotropy K₁ m).gradient

/-- `transverseIsoAnisotropy K₁` is Fréchet differentiable everywhere. -/
theorem differentiableAt_transverseIsoAnisotropy :
    DifferentiableAt ℝ (transverseIsoAnisotropy K₁) m :=
  (hasGradientAt_transverseIsoAnisotropy K₁ m).differentiableAt

end IsoAniso

/-- Precessional torque identity for transverse isotropic anisotropy:
$\bm{m} \times \nabla\mathcal{H}^{\mathrm{ti}}(\bm{m}) = -K_1 m_1 (\bm{m} \times \bm{a}_1)$. -/
theorem crossVec_gradient_transverseIsoAnisotropy (K₁ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    crossVec m (gradient (transverseIsoAnisotropy K₁) m) =
      (-K₁ * m 0) • crossVec m (anisoAxis 0) := by
  rw [gradient_transverseIsoAnisotropy, map_smul]

/-! ### Cubic Magnetocrystalline Anisotropy Potential and Gradient -/

section CubicAniso
variable (K₁ K₂ : ℝ) (m : EuclideanSpace ℝ (Fin 3))

/-- Cubic magnetocrystalline anisotropy potential
$K_1(J_1^2 J_2^2 + J_2^2 J_3^2 + J_3^2 J_1^2) + K_2 J_1^2 J_2^2 J_3^2$. -/
def cubicAnisotropy : ℝ :=
  K₁ * (anisoProj 0 m ^ 2 * anisoProj 1 m ^ 2 + anisoProj 1 m ^ 2 * anisoProj 2 m ^ 2 +
      anisoProj 2 m ^ 2 * anisoProj 0 m ^ 2) +
    K₂ * (anisoProj 0 m ^ 2 * anisoProj 1 m ^ 2 * anisoProj 2 m ^ 2)

/-- Definitional unfolding of `cubicAnisotropy`. -/
theorem cubicAnisotropy_def : cubicAnisotropy K₁ K₂ m =
    K₁ * (anisoProj 0 m ^ 2 * anisoProj 1 m ^ 2 + anisoProj 1 m ^ 2 * anisoProj 2 m ^ 2 +
        anisoProj 2 m ^ 2 * anisoProj 0 m ^ 2) +
      K₂ * (anisoProj 0 m ^ 2 * anisoProj 1 m ^ 2 * anisoProj 2 m ^ 2) := by rfl

/-- Cartesian coordinate formula for `cubicAnisotropy K₁ K₂ m`. -/
@[simp, grind =] theorem cubicAnisotropy_apply : cubicAnisotropy K₁ K₂ m =
    K₁ * (m 0 ^ 2 * m 1 ^ 2 + m 1 ^ 2 * m 2 ^ 2 + m 2 ^ 2 * m 0 ^ 2) +
      K₂ * (m 0 ^ 2 * m 1 ^ 2 * m 2 ^ 2) := by simp only [cubicAnisotropy_def, anisoProj_apply]

/-- Explicit Cartesian vector formula for $\nabla \mathcal{H}^{\mathrm{cub}}(\bm{m})$. -/
def cubicAnisotropyGradVec : EuclideanSpace ℝ (Fin 3) :=
  vec3 (2 * m 0 * (K₁ * (m 1 ^ 2 + m 2 ^ 2) + K₂ * m 1 ^ 2 * m 2 ^ 2))
    (2 * m 1 * (K₁ * (m 2 ^ 2 + m 0 ^ 2) + K₂ * m 2 ^ 2 * m 0 ^ 2))
    (2 * m 2 * (K₁ * (m 0 ^ 2 + m 1 ^ 2) + K₂ * m 0 ^ 2 * m 1 ^ 2))

/-- Definitional unfolding of `cubicAnisotropyGradVec`. -/
theorem cubicAnisotropyGradVec_def : cubicAnisotropyGradVec K₁ K₂ m =
    vec3 (2 * m 0 * (K₁ * (m 1 ^ 2 + m 2 ^ 2) + K₂ * m 1 ^ 2 * m 2 ^ 2))
      (2 * m 1 * (K₁ * (m 2 ^ 2 + m 0 ^ 2) + K₂ * m 2 ^ 2 * m 0 ^ 2))
      (2 * m 2 * (K₁ * (m 0 ^ 2 + m 1 ^ 2) + K₂ * m 0 ^ 2 * m 1 ^ 2)) := by rfl

/-- Zeroth coordinate of `cubicAnisotropyGradVec K₁ K₂ m`. -/
@[simp, grind =] theorem cubicAnisotropyGradVec_zero_apply : cubicAnisotropyGradVec K₁ K₂ m 0 =
    2 * m 0 * (K₁ * (m 1 ^ 2 + m 2 ^ 2) + K₂ * m 1 ^ 2 * m 2 ^ 2) := by
  rw [cubicAnisotropyGradVec_def, vec3_zero_apply]

/-- First coordinate of `cubicAnisotropyGradVec K₁ K₂ m`. -/
@[simp, grind =] theorem cubicAnisotropyGradVec_one_apply : cubicAnisotropyGradVec K₁ K₂ m 1 =
    2 * m 1 * (K₁ * (m 2 ^ 2 + m 0 ^ 2) + K₂ * m 2 ^ 2 * m 0 ^ 2) := by
  rw [cubicAnisotropyGradVec_def, vec3_one_apply]

/-- Second coordinate of `cubicAnisotropyGradVec K₁ K₂ m`. -/
@[simp, grind =] theorem cubicAnisotropyGradVec_two_apply : cubicAnisotropyGradVec K₁ K₂ m 2 =
    2 * m 2 * (K₁ * (m 0 ^ 2 + m 1 ^ 2) + K₂ * m 0 ^ 2 * m 1 ^ 2) := by
  rw [cubicAnisotropyGradVec_def, vec3_two_apply]

/-- Exact gradient of the cubic magnetocrystalline anisotropy potential. -/
theorem hasGradientAt_cubicAnisotropy :
    HasGradientAt (cubicAnisotropy K₁ K₂) (cubicAnisotropyGradVec K₁ K₂ m) m := by
  rw [show cubicAnisotropy K₁ K₂ = fun u : EuclideanSpace ℝ (Fin 3) ↦
    K₁ * (u 0 ^ 2 * u 1 ^ 2 + u 1 ^ 2 * u 2 ^ 2 + u 2 ^ 2 * u 0 ^ 2) +
      K₂ * (u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2) from funext (cubicAnisotropy_apply K₁ K₂)]
  have hp0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 m (0 : Fin 3)).pow 2
  have hp1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 m (1 : Fin 3)).pow 2
  have hp2 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 m (2 : Fin 3)).pow 2
  have hf := (((hp0.mul hp1).add (hp1.mul hp2)).add (hp2.mul hp0)).const_mul K₁ |>.add
    (((hp0.mul hp1).mul hp2).const_mul K₂)
  refine hasGradientAt_of_hasFDerivAt hf fun v ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three, cubicAnisotropyGradVec_zero_apply,
    cubicAnisotropyGradVec_one_apply, cubicAnisotropyGradVec_two_apply]
  simp only [RCLike.inner_apply, conj_trivial, add_apply, smul_apply, Pi.mul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring

/-- Euclidean gradient of `cubicAnisotropy K₁ K₂` at `m`. -/
@[simp, grind =] theorem gradient_cubicAnisotropy :
    gradient (cubicAnisotropy K₁ K₂) m = cubicAnisotropyGradVec K₁ K₂ m :=
  (hasGradientAt_cubicAnisotropy K₁ K₂ m).gradient

/-- `cubicAnisotropy K₁ K₂` is Fréchet differentiable everywhere. -/
theorem differentiableAt_cubicAnisotropy : DifferentiableAt ℝ (cubicAnisotropy K₁ K₂) m :=
  (hasGradientAt_cubicAnisotropy K₁ K₂ m).differentiableAt

end CubicAniso

/-! ### Cubic Crystallographic Symmetries and Energy Surface Bounds -/

/-- Inversion symmetry: $\mathcal{H}^{\mathrm{cub}}(-\bm{m}) = \mathcal{H}^{\mathrm{cub}}(\bm{m})$.
-/
theorem cubicAnisotropy_neg (K₁ K₂ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    cubicAnisotropy K₁ K₂ (-m) = cubicAnisotropy K₁ K₂ m := by
  simp only [cubicAnisotropy_apply, PiLp.neg_apply, neg_sq]

/-- Sign-flip symmetry under negating any subset of Cartesian coordinates. -/
theorem cubicAnisotropy_neg_coord (K₁ K₂ : ℝ) (s : Fin 3 → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (m : EuclideanSpace ℝ (Fin 3)) :
    cubicAnisotropy K₁ K₂ (WithLp.toLp 2 fun i ↦ s i * m i) = cubicAnisotropy K₁ K₂ m := by
  have hsq : ∀ i : Fin 3, (s i * m i) ^ 2 = m i ^ 2 := fun i ↦ by rw [mul_pow, hs i, one_mul]
  simp only [cubicAnisotropy_apply, hsq]

/-- Axis-permutation symmetry of cubic anisotropy under $S_3$. -/
theorem cubicAnisotropy_perm (K₁ K₂ : ℝ) (σ : Equiv.Perm (Fin 3))
    (m : EuclideanSpace ℝ (Fin 3)) :
    cubicAnisotropy K₁ K₂ (WithLp.toLp 2 fun i ↦ m (σ i)) = cubicAnisotropy K₁ K₂ m := by
  have hp : m (σ 0) ^ 2 * m (σ 1) ^ 2 * m (σ 2) ^ 2 = m 0 ^ 2 * m 1 ^ 2 * m 2 ^ 2 := by
    simpa only [Fin.prod_univ_three, mul_assoc] using Equiv.prod_comp σ (fun i : Fin 3 ↦ m i ^ 2)
  have hs1 : m (σ 0) ^ 2 + m (σ 1) ^ 2 + m (σ 2) ^ 2 = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 := by
    simpa only [Fin.sum_univ_three] using Equiv.sum_comp σ (fun i : Fin 3 ↦ m i ^ 2)
  have hs2 : m (σ 0) ^ 4 + m (σ 1) ^ 4 + m (σ 2) ^ 4 = m 0 ^ 4 + m 1 ^ 4 + m 2 ^ 4 := by
    simpa only [Fin.sum_univ_three] using Equiv.sum_comp σ (fun i : Fin 3 ↦ m i ^ 4)
  have he : m (σ 0) ^ 2 * m (σ 1) ^ 2 + m (σ 1) ^ 2 * m (σ 2) ^ 2 + m (σ 2) ^ 2 * m (σ 0) ^ 2 =
      m 0 ^ 2 * m 1 ^ 2 + m 1 ^ 2 * m 2 ^ 2 + m 2 ^ 2 * m 0 ^ 2 := by
    linear_combination ((m (σ 0) ^ 2 + m (σ 1) ^ 2 + m (σ 2) ^ 2 + m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) *
      hs1 - hs2) / 2
  simp only [cubicAnisotropy_apply, he, hp]

/-- Along every $\langle 100 \rangle$ axis $\bm{a}_i$, cubic anisotropy vanishes. -/
theorem cubicAnisotropy_anisoAxis (K₁ K₂ : ℝ) (i : Fin 3) :
    cubicAnisotropy K₁ K₂ (anisoAxis i) = 0 := by fin_cases i <;> simp

/-- Every $\langle 100 \rangle$ axis $\bm{a}_i$ is a critical point of `cubicAnisotropy`. -/
theorem gradient_cubicAnisotropy_anisoAxis (K₁ K₂ : ℝ) (i : Fin 3) :
    gradient (cubicAnisotropy K₁ K₂) (anisoAxis i) = 0 := by
  rw [gradient_cubicAnisotropy]
  fin_cases i <;> exact ext_fin_three (by simp) (by simp) (by simp)

/-- Every $\langle 100 \rangle$ axis $\bm{a}_i$ experiences zero cubic anisotropy torque. -/
theorem crossVec_gradient_cubicAnisotropy_anisoAxis (K₁ K₂ : ℝ) (i : Fin 3) :
    crossVec (anisoAxis i) (gradient (cubicAnisotropy K₁ K₂) (anisoAxis i)) = 0 := by
  rw [gradient_cubicAnisotropy_anisoAxis, map_zero]

/-- Unit $\langle 110 \rangle$ face-diagonal director $\frac{1}{\sqrt{2}}[1, 1, 0]^T$. -/
def cubicFaceDiag : EuclideanSpace ℝ (Fin 3) := vec3 (1 / √2) (1 / √2) 0

/-- Definitional unfolding of `cubicFaceDiag`. -/
theorem cubicFaceDiag_def : cubicFaceDiag = vec3 (1 / √2) (1 / √2) 0 := by rfl

/-- `cubicFaceDiag` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_cubicFaceDiag : ‖cubicFaceDiag‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, cubicFaceDiag_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    vec3_zero_apply, vec3_one_apply, vec3_two_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Unit $\langle 111 \rangle$ body-diagonal director $\frac{1}{\sqrt{3}}[1, 1, 1]^T$. -/
def cubicBodyDiag : EuclideanSpace ℝ (Fin 3) := vec3 (1 / √3) (1 / √3) (1 / √3)

/-- Definitional unfolding of `cubicBodyDiag`. -/
theorem cubicBodyDiag_def : cubicBodyDiag = vec3 (1 / √3) (1 / √3) (1 / √3) := by rfl

/-- `cubicBodyDiag` has unit Euclidean norm. -/
@[simp, grind =] theorem norm_cubicBodyDiag : ‖cubicBodyDiag‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, cubicBodyDiag_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    vec3_zero_apply, vec3_one_apply, vec3_two_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Along `cubicFaceDiag`, cubic anisotropy evaluates to $K_1 / 4$. -/
theorem cubicAnisotropy_cubicFaceDiag (K₁ K₂ : ℝ) :
    cubicAnisotropy K₁ K₂ cubicFaceDiag = K₁ / 4 := by
  rw [cubicFaceDiag_def, cubicAnisotropy_apply, vec3_zero_apply, vec3_one_apply, vec3_two_apply,
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Along `cubicBodyDiag`, cubic anisotropy evaluates to $K_1 / 3 + K_2 / 27$. -/
theorem cubicAnisotropy_cubicBodyDiag (K₁ K₂ : ℝ) :
    cubicAnisotropy K₁ K₂ cubicBodyDiag = K₁ / 3 + K₂ / 27 := by
  rw [cubicBodyDiag_def, cubicAnisotropy_apply, vec3_zero_apply, vec3_one_apply, vec3_two_apply,
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring

/-- For Galfenol ($K_1 = 2 \times 10^4$, $K_2 = -4.5 \times 10^4$), $\langle 100 \rangle$ has
energy $0$. -/
theorem cubicAnisotropy_galfenol_easy_axis (i : Fin 3) :
    cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) (anisoAxis i) = 0 := cubicAnisotropy_anisoAxis _ _ i

/-- For Galfenol ($K_1 = 2 \times 10^4$, $K_2 = -4.5 \times 10^4$), $\langle 110 \rangle$ has
energy $5000\,\mathrm{J/m^3}$. -/
theorem cubicAnisotropy_galfenol_face_diag :
    cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) cubicFaceDiag = 5000 := by
  rw [cubicAnisotropy_cubicFaceDiag]; norm_num

/-- For Galfenol ($K_1 = 2 \times 10^4$, $K_2 = -4.5 \times 10^4$), $\langle 111 \rangle$ has
energy $5000\,\mathrm{J/m^3}$. -/
theorem cubicAnisotropy_galfenol_body_diag :
    cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) cubicBodyDiag = 5000 := by
  rw [cubicAnisotropy_cubicBodyDiag]; norm_num

/-- For Galfenol, $\langle 100 \rangle$ is a strict minimum relative to $\langle 110 \rangle$
and $\langle 111 \rangle$. -/
theorem cubicAnisotropy_galfenol_easy_lt_diagonals (i : Fin 3) :
    cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) (anisoAxis i) <
        cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) cubicFaceDiag ∧
      cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) (anisoAxis i) <
        cubicAnisotropy (2e4 : ℝ) (-4.5e4 : ℝ) cubicBodyDiag := by
  rw [cubicAnisotropy_galfenol_easy_axis, cubicAnisotropy_galfenol_face_diag,
    cubicAnisotropy_galfenol_body_diag]; norm_num

private lemma schur3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
  have hord : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := fun x y z hz hzy
      hyx ↦ by
    have h1 : 0 ≤ x + y - z := by linarith
    have h2 : 0 ≤ x - z := by linarith
    have h3 : 0 ≤ y - z := by linarith
    linarith [mul_nonneg (sq_nonneg (x - y)) h1, mul_nonneg (mul_nonneg hz h2) h3]
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · linarith [hord c b a ha hab hbc]
  · linarith [hord c b a ha hab hbc]
  · linarith [hord b c a ha hac hcb]
  · linarith [hord b a c hc hca hab]
  · linarith [hord c a b hb hba hac]
  · linarith [hord a c b hb hbc hca]
  · linarith [hord a b c hc hcb hba]
  · linarith [hord a b c hc hcb hba]

private lemma norm_sq_sum_three {m : EuclideanSpace ℝ (Fin 3)} (hm : ‖m‖ = 1) :
    m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq m
  rw [hm, one_pow, Fin.sum_univ_three] at hnorm
  exact hnorm.symm

/-- Global nonnegativity on $S^2$ for Galfenol cubic anisotropy. -/
theorem cubicAnisotropy_galfenol_nonneg_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) : 0 ≤ cubicAnisotropy 2e4 (-4.5e4) m := by
  set a := m 0 ^ 2; set b := m 1 ^ 2; set c := m 2 ^ 2
  have hsum : a + b + c = 1 := norm_sq_sum_three hm
  have hid : 2e4 * (a * b + b * c + c * a) * (a + b + c) + (-4.5e4) * (a * b * c) =
      1.5e4 * (a * b + b * c + c * a) * (a + b + c) +
        5e3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  rw [hsum, mul_one] at hid
  rw [cubicAnisotropy_apply]; change 0 ≤ 2e4 * (a * b + b * c + c * a) + (-4.5e4) * (a * b * c)
  rw [hid]; have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _; positivity

/-- Global upper bound $\mathcal{H}^{\mathrm{cub}}(\bm{m}) \le 5000$ on $S^2$ for Galfenol. -/
theorem cubicAnisotropy_galfenol_le_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) : cubicAnisotropy 2e4 (-4.5e4) m ≤ 5000 := by
  set a := m 0 ^ 2; set b := m 1 ^ 2; set c := m 2 ^ 2
  have hsum : a + b + c = 1 := norm_sq_sum_three hm
  have hschur := schur3_nonneg (sq_nonneg (m 0)) (sq_nonneg (m 1)) (sq_nonneg (m 2))
  have h1 : 5000 * (a + b + c) ^ 3 -
        (2e4 * (a + b + c) * (a * b + b * c + c * a) + (-4.5e4) * (a * b * c)) =
      5000 * (a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b)) := by ring
  rw [hsum, one_pow, mul_one, mul_one] at h1
  rw [cubicAnisotropy_apply]; change 2e4 * (a * b + b * c + c * a) + (-4.5e4) * (a * b * c) ≤ 5000
  linarith

/-- Characterization of the six $\langle 100 \rangle$ easy axes on $S^2$ as the exact zero locus of
Galfenol cubic anisotropy. -/
theorem cubicAnisotropy_galfenol_eq_zero_iff_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) :
    cubicAnisotropy 2e4 (-4.5e4) m = 0 ↔ ∃ i : Fin 3, m = anisoAxis i ∨ m = -anisoAxis i := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · set a := m 0 ^ 2; set b := m 1 ^ 2; set c := m 2 ^ 2
    have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _; have hc : 0 ≤ c := sq_nonneg _
    have hsum : a + b + c = 1 := norm_sq_sum_three hm
    have hid : 2e4 * (a * b + b * c + c * a) * (a + b + c) + (-4.5e4) * (a * b * c) =
        1.5e4 * (a * b + b * c + c * a) * (a + b + c) +
          5e3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
    rw [hsum, mul_one] at hid
    rw [cubicAnisotropy_apply] at h0
    change 2e4 * (a * b + b * c + c * a) + (-4.5e4) * (a * b * c) = 0 at h0
    rw [hid] at h0
    have hsqterm : 0 ≤ 5e3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
    have hab : a * b = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
    have hbc : b * c = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
    have hca : c * a = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
    rcases mul_eq_zero.mp hab with ha0 | hb0
    · have hm0 : m 0 = 0 := sq_eq_zero_iff.mp ha0
      rcases mul_eq_zero.mp hbc with hb0 | hc0
      · have hm1 : m 1 = 0 := sq_eq_zero_iff.mp hb0
        have hc1 : m 2 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hc1 with hm2 | hm2
        · exact ⟨2, Or.inl (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
        · exact ⟨2, Or.inr (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
      · have hm2 : m 2 = 0 := sq_eq_zero_iff.mp hc0
        have hb1 : m 1 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hb1 with hm1 | hm1
        · exact ⟨1, Or.inl (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
        · exact ⟨1, Or.inr (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
    · have hm1 : m 1 = 0 := sq_eq_zero_iff.mp hb0
      rcases mul_eq_zero.mp hca with hc0 | ha0
      · have hm2 : m 2 = 0 := sq_eq_zero_iff.mp hc0
        have ha1 : m 0 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp ha1 with hm0 | hm0
        · exact ⟨0, Or.inl (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
        · exact ⟨0, Or.inr (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
      · have hm0 : m 0 = 0 := sq_eq_zero_iff.mp ha0
        have hc1 : m 2 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hc1 with hm2 | hm2
        · exact ⟨2, Or.inl (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
        · exact ⟨2, Or.inr (ext_fin_three (by simp [hm0]) (by simp [hm1]) (by simp [hm2]))⟩
  · rcases hi with rfl | rfl
    · exact cubicAnisotropy_anisoAxis _ _ i
    · rw [cubicAnisotropy_neg, cubicAnisotropy_anisoAxis]

/-- Global nonnegativity on $S^2$ for Galfenol (`galfenolParams`) cubic anisotropy. -/
theorem cubicAnisotropy_galfenolParams_nonneg_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) : 0 ≤ cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂ m := by
  rw [galfenolParams_K₁, galfenolParams_K₂]
  exact cubicAnisotropy_galfenol_nonneg_of_norm_eq_one hm

/-- Global upper bound $\mathcal{H}^{\mathrm{cub}}(\bm{m}) \le 5000$ on $S^2$ for Galfenol
(`galfenolParams`, ). -/
theorem cubicAnisotropy_galfenolParams_le_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) : cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂ m ≤ 5000 := by
  rw [galfenolParams_K₁, galfenolParams_K₂]
  exact cubicAnisotropy_galfenol_le_of_norm_eq_one hm

/-- Characterization of the six $\langle 100 \rangle$ easy axes on $S^2$ as the exact zero locus of
Galfenol (`galfenolParams`) cubic anisotropy. -/
theorem cubicAnisotropy_galfenolParams_eq_zero_iff_of_norm_eq_one {m : EuclideanSpace ℝ (Fin 3)}
    (hm : ‖m‖ = 1) :
    cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂ m = 0 ↔
      ∃ i : Fin 3, m = anisoAxis i ∨ m = -anisoAxis i := by
  rw [galfenolParams_K₁, galfenolParams_K₂]
  exact cubicAnisotropy_galfenol_eq_zero_iff_of_norm_eq_one hm

/-- Sharp $[0, 5000]\,\mathrm{J/m^3}$ energy-surface range attainment on $S^2$ for Galfenol
(`galfenolParams`, ), attained at $\bm{a}_1$ and
$\frac{1}{\sqrt{2}}[1, 1, 0]^T$. -/
theorem cubicAnisotropy_galfenolParams_range_attainment :
    (∃ m : EuclideanSpace ℝ (Fin 3),
        ‖m‖ = 1 ∧ cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂ m = 0) ∧
      (∃ m : EuclideanSpace ℝ (Fin 3),
        ‖m‖ = 1 ∧ cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂ m = 5000) := by
  refine ⟨⟨anisoAxis 0, norm_anisoAxis 0, ?_⟩, ⟨cubicFaceDiag, norm_cubicFaceDiag, ?_⟩⟩
  · exact cubicAnisotropy_anisoAxis galfenolParams.K₁ galfenolParams.K₂ 0
  · rw [galfenolParams_K₁, galfenolParams_K₂]
    exact cubicAnisotropy_galfenol_face_diag

end Papers.arxiv_2601_16122
