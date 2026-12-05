module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.RidgeDuality

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Outer Compatibility, Danskin Gradients, and Martingale Reconstruction

This module formalizes Section 10 (`\label{sec:reconstruction}`, `\label{prop:reconstruction}`)
and the optimal-map sensitivity estimates for Subsection 11.2 (`\label{thm:convergence}`) of
`arXiv:2608.25145` (*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».norm_ridgeOptMap_sub_le`,
  `Papers.«arxiv-2608.25145».norm_ridgeOptMap_sub_le_of_eq_snd`: Lipschitz sensitivity bounds for
  the unique ridge weak OT map $m_{A, B}$ with respect to $(A, B)$ and the spectral modulus
  $\lambda_{\min}(C_{B, \varepsilon})$.
- `Papers.«arxiv-2608.25145».hasGradientAt_ridgeWOT_fst`,
  `Papers.«arxiv-2608.25145».hasGradientAt_ridgeWOT_snd`,
  `Papers.«arxiv-2608.25145».hasGradientAt_ridgeEnvelope_fst`,
  `Papers.«arxiv-2608.25145».hasGradientAt_ridgeEnvelope_snd`,
  `Papers.«arxiv-2608.25145».hasGradientAt_ridgeOuterMax`: Danskin envelope gradients
  $\nabla_A F_\varepsilon = 4(A - M_{m_{A, B}})$, $\nabla_B F_\varepsilon = 2(S_{m_{A, B}} - B)$,
  and $\nabla g_\varepsilon(A) = 4(A - M_{m_{A, B^\star(A)}})$.
- `Papers.«arxiv-2608.25145».prop_reconstruction`: compatibility ($A^\star = M_{m^\star}$,
  $B^\star = S_{m^\star}$), ridge map primal optimality, martingale disintegration kernel
  $\kappa^\star(dy \mid z) = \mathcal{L}_{\pi^\star}(Y \in dy \mid m^\star(X) = z)$, and
  martingale-glued coupling primal optimality (`\label{prop:reconstruction}`).

## Source correspondence

- `main.tex`: Section 10 (`\label{prop:reconstruction}`,
  lines 2398–2490).
- `proofs_appendix_v_4.tex`: Appendix D.1 (`\label{proof:10.1}`,
  lines 1046–1123; sensitivity bounds lines 1277–1302).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private coercivity, variational inequality, and stability helpers for `ridgeCost` -/

private lemma lp_norm_sq_eq_integral_rec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

private lemma integral_norm_mul_norm_le_rec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (u v : Lp (Eucl dy) 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ ∧ (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (fun x ↦ ‖u x‖) 2 μ := (Lp.memLp u).norm
  have hv : MemLp (fun x ↦ ‖v x‖) 2 μ := (Lp.memLp v).norm
  refine ⟨hu.integrable_mul hv, ?_⟩
  let fu : Lp ℝ 2 μ := hu.toLp (fun x ↦ ‖u x‖)
  let fv : Lp ℝ 2 μ := hv.toLp (fun x ↦ ‖v x‖)
  have hfu_sq : ‖fu‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fu, L2.inner_def,
      lp_norm_sq_eq_integral_rec u]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp [sq])
  have hfv_sq : ‖fv‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fv, L2.inner_def,
      lp_norm_sq_eq_integral_rec v]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp [sq])
  have hfu : ‖fu‖ = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg fu), ← Real.sqrt_sq (norm_nonneg u), hfu_sq]
  have hfv : ‖fv‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg fv), ← Real.sqrt_sq (norm_nonneg v), hfv_sq]
  have hinner : ⟪fu, fv⟫ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hu.coeFn_toLp.mp (hv.coeFn_toLp.mono fun x hvx hux ↦ ?_))
    dsimp only; rw [hux, hvx]; simp [mul_comm]
  exact hinner ▸ (real_inner_le_norm fu fv).trans_eq (by rw [hfu, hfv])

private def IsRidgeCoercive {dy : ℕ} (B : Matrix (Fin dy) (Fin dy) ℝ) (ε c₀ : ℝ) : Prop :=
  ∀ z : Eucl dy, c₀ * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫

private lemma isRidgeCoercive_of_posSemidef {dy : ℕ} {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : B.PosSemidef) (ε : ℝ) : IsRidgeCoercive B ε ε := fun z ↦ by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB z]

private lemma isRidgeCoercive_of_minEigenvalue {dy : ℕ} [NeZero dy]
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.IsHermitian) (ε : ℝ) :
    IsRidgeCoercive B ε (minEigenvalue (ridgeMatrix B ε)) := fun z ↦ by
  have hC : (ridgeMatrix B ε).IsHermitian := by
    ext i j
    have hBij : B j i = B i j := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hB
    simp [ridgeMatrix_def, Matrix.conjTranspose_apply, Matrix.one_apply, hBij, eq_comm]
  exact minEigenvalue_mul_norm_sq_le_inner hC z

private lemma isRidgeCoercive_ball {dy : ℕ} {B₀ B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB₀ : B₀.PosSemidef) {ε : ℝ} (hball : ‖B - B₀‖ ≤ ε / 4) :
    IsRidgeCoercive B ε (ε / 2) := fun z ↦ by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  have hB_exp : ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ =
      2 * ⟪z, B₀.toEuclideanLin z⟫ + 2 * ⟪z, (B - B₀).toEuclideanLin z⟫ + ε * ‖z‖ ^ 2 := by
    have hsplit : B = B₀ + (B - B₀) := by abel
    rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    conv_lhs => rw [hsplit, map_add, LinearMap.add_apply, inner_add_right]
    ring
  have h0 : 0 ≤ ⟪z, B₀.toEuclideanLin z⟫ := inner_toEuclideanLin_nonneg_of_posSemidef hB₀ z
  have hbd : |⟪z, (B - B₀).toEuclideanLin z⟫| ≤ (ε / 4) * ‖z‖ ^ 2 := by
    have h1 := abs_inner_toEuclideanLin_le_frob (B - B₀) z z
    have h2 : ‖B - B₀‖ * ‖z‖ * ‖z‖ ≤ (ε / 4) * ‖z‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hball (norm_nonneg z)) (norm_nonneg z)
    linarith [show (ε / 4) * ‖z‖ * ‖z‖ = (ε / 4) * ‖z‖ ^ 2 by ring]
  have hneg : -(ε / 4) * ‖z‖ ^ 2 ≤ ⟪z, (B - B₀).toEuclideanLin z⟫ := by
    linarith [(abs_le.mp hbd).1]
  rw [hB_exp]; linarith

private lemma ridgeCost_props_of_coercive {dx dy : ℕ} {ε c₀ : ℝ} (hc₀ : 0 < c₀)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : IsRidgeCoercive B ε c₀) :
    (∀ x z, (c₀ / 2) * ‖z‖ ^ 2 - (8 * ‖A‖ ^ 2 / c₀) * ‖x‖ ^ 2 ≤ ridgeCost ε A B x z) ∧
    (∃ C₀ ≥ 0, ∀ x z, |ridgeCost ε A B x z| ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2)) ∧
    (∀ x, StrongConvexOn Set.univ (2 * c₀) (ridgeCost ε A B x)) := by
  refine ⟨fun x z ↦ ?_, ⟨2 * ‖B‖ + |ε| + 2 * ‖A‖, by positivity, fun x z ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [ridgeCost_def]
    have hq : c₀ * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ := hB z
    have hA : ⟪z, Aᵀ.toEuclideanLin x⟫ ≤ ‖z‖ * (‖A‖ * ‖x‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_frob A x) (norm_nonneg _))
    have hy : 0 ≤ (c₀ * ‖z‖ - 4 * ‖A‖ * ‖x‖) ^ 2 / (2 * c₀) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hex : (c₀ * ‖z‖ - 4 * ‖A‖ * ‖x‖) ^ 2 / (2 * c₀) =
        (c₀ / 2) * ‖z‖ ^ 2 - 4 * ‖A‖ * ‖x‖ * ‖z‖ + (8 * ‖A‖ ^ 2 / c₀) * ‖x‖ ^ 2 := by
      field_simp [hc₀.ne']; ring
    linarith
  · rw [ridgeCost_eq_unregCost_add, unregCost_def]
    have hB_bd : |2 * ⟪z, B.toEuclideanLin z⟫| ≤ 2 * ‖B‖ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_inner_toEuclideanLin_le_frob B z z]
    have hA_bd : |4 * ⟪z, Aᵀ.toEuclideanLin x⟫| ≤ 2 * ‖A‖ * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h1 : |⟪z, Aᵀ.toEuclideanLin x⟫| ≤ ‖z‖ * (‖A‖ * ‖x‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_frob A x) (norm_nonneg _))
      nlinarith [sq_nonneg (‖x‖ - ‖z‖), norm_nonneg A]
    have hε_bd : |ε * ‖z‖ ^ 2| = |ε| * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
    have htri : |2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫ + ε * ‖z‖ ^ 2| ≤
        |2 * ⟪z, B.toEuclideanLin z⟫| + |4 * ⟪z, Aᵀ.toEuclideanLin x⟫| + |ε * ‖z‖ ^ 2| := by
      linarith [abs_add_le (2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫)
        (ε * ‖z‖ ^ 2), abs_sub (2 * ⟪z, B.toEuclideanLin z⟫) (4 * ⟪z, Aᵀ.toEuclideanLin x⟫)]
    nlinarith [norm_nonneg B, norm_nonneg A, abs_nonneg ε, sq_nonneg ‖x‖, sq_nonneg ‖z‖]
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hex := quad_bilinear_excess (ridgeMatrix B ε) z₁ z₂ hab
    have hdiff_nn : 0 ≤ a * b * (⟪z₁ - z₂, (ridgeMatrix B ε).toEuclideanLin (z₁ - z₂)⟫ -
        c₀ * ‖z₁ - z₂‖ ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (hB (z₁ - z₂)))
    have hpar := norm_sq_combo_excess z₁ z₂ hab
    have hlin : ⟪a • z₁ + b • z₂, Aᵀ.toEuclideanLin x⟫ =
        a * ⟪z₁, Aᵀ.toEuclideanLin x⟫ + b * ⟪z₂, Aᵀ.toEuclideanLin x⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [ridgeCost_def, smul_eq_mul]
    have hc2 : (2 * c₀) / 2 = c₀ := by ring
    rw [hc2]
    nlinarith

private lemma ridgeWOT_attained_of_coercive {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε c₀ : ℝ} (hc₀ : 0 < c₀) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : IsRidgeCoercive B ε c₀) :
    ∃! mStar : Lp (Eucl dy) 2 μ,
      mStar ∈ admissibleMapSet μ ν ∧
      IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m x) ∂μ)
        (admissibleMapSet μ ν) mStar ∧
      (∫ x, ridgeCost ε A B x (mStar x) ∂μ) = ridgeWOT ε A B μ ν := by
  obtain ⟨hlb_raw, ⟨C₀, hC₀_nn, hub_raw⟩, hsc⟩ := ridgeCost_props_of_coercive hc₀ A hB
  let C_tot : ℝ := max (8 * ‖A‖ ^ 2 / c₀) C₀
  have hC_lb : ∀ x z, (c₀ / 2) * ‖z‖ ^ 2 - C_tot * (1 + ‖x‖ ^ 2) ≤ ridgeCost ε A B x z :=
    fun x z ↦ by
      have hle : 8 * ‖A‖ ^ 2 / c₀ ≤ C_tot := le_max_left _ _
      have hC_nn : 0 ≤ C_tot := hC₀_nn.trans (le_max_right _ _)
      nlinarith [hlb_raw x z, sq_nonneg ‖x‖]
  have hC_ub : ∀ x z, ridgeCost ε A B x z ≤ C_tot * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) := fun x z ↦
    (le_abs_self _).trans ((hub_raw x z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hcont := continuous_uncurry_ridgeCost ε A B
  have hconv : ∀ x, ConvexOn ℝ Set.univ (ridgeCost ε A B x) := fun x ↦
    (hsc x).convexOn fun _ ↦ by dsimp only; positivity
  obtain ⟨_, _, ⟨_, mStar, hmStar_mem, hmStar_min, hmStar_val⟩, _⟩ :=
    barycentric_wot_blueprint hμ hν hcont hconv (by positivity : 0 < c₀ / 2) hC_lb hC_ub
  rw [← ridgeWOT_def] at hmStar_val
  refine ⟨mStar, ⟨hmStar_mem, hmStar_min, hmStar_val⟩, ?_⟩
  rintro m ⟨hm_mem, hm_min, _⟩
  exact barycentric_wot_unique_map hμ hcont (by positivity : 0 < 2 * c₀) hsc
    (fun x z ↦ by nlinarith [hC_lb x z, sq_nonneg ‖z‖])
    hC_ub hm_mem hmStar_mem hm_min hmStar_min

private def symPart {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ)

private lemma isHermitian_symPart {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (symPart B).IsHermitian := by
  ext i j
  simp only [symPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, star_trivial, smul_eq_mul]
  ring

private lemma symPart_eq_self_of_isHermitian {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) : symPart B = B := by
  ext i j
  have hBij : B j i = B i j := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hB
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    hBij]
  ring

private lemma inner_symPart_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (z : Eucl d) :
    ⟪z, (symPart B).toEuclideanLin z⟫ = ⟪z, B.toEuclideanLin z⟫ := by
  have htr : ⟪z, Bᵀ.toEuclideanLin z⟫ = ⟪z, B.toEuclideanLin z⟫ := by
    simp only [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [symPart, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_right, inner_add_right, htr]
  ring

private lemma ridgeCost_symPart {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Eucl dx) (z : Eucl dy) :
    ridgeCost ε A (symPart B) x z = ridgeCost ε A B x z := by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  simp only [ridgeCost_def, ridgeMatrix_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right,
    inner_symPart_eq]

private lemma isRidgeCoercive_symPart_iff {dy : ℕ} (B : Matrix (Fin dy) (Fin dy) ℝ) (ε c₀ : ℝ) :
    IsRidgeCoercive (symPart B) ε c₀ ↔ IsRidgeCoercive B ε c₀ := by
  refine forall_congr' fun z ↦ ?_
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  simp only [ridgeMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone,
    inner_add_right, real_inner_smul_right, inner_symPart_eq]

private lemma norm_symPart_sub_le {d : ℕ} (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖symPart B₁ - symPart B₂‖ ≤ ‖B₁ - B₂‖ := by
  have hrew : symPart B₁ - symPart B₂ = (1 / 2 : ℝ) • ((B₁ - B₂) + (B₁ - B₂)ᵀ) := by
    ext i j; simp [symPart]; ring
  have htr : ‖(B₁ - B₂)ᵀ‖ = ‖B₁ - B₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (B₁ - B₂))]
    congr 1; rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; rfl
  calc ‖symPart B₁ - symPart B₂‖
      = ‖(1 / 2 : ℝ) • ((B₁ - B₂) + (B₁ - B₂)ᵀ)‖ := by rw [hrew]
    _ ≤ (1 / 2 : ℝ) * (‖B₁ - B₂‖ + ‖(B₁ - B₂)ᵀ‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖B₁ - B₂‖ := by rw [htr]; ring

private lemma isHermitian_ridgeMatrix_rec {dy : ℕ} {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : B.IsHermitian) (ε : ℝ) : (ridgeMatrix B ε).IsHermitian := by
  ext i j
  have hBij : B j i = B i j := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hB
  simp [ridgeMatrix_def, Matrix.conjTranspose_apply, Matrix.one_apply, hBij, eq_comm]

private lemma inner_toEuclideanLin_symm_rec {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHermitian) (u v : Eucl d) :
    ⟪u, C.toEuclideanLin v⟫ = ⟪C.toEuclideanLin u, v⟫ := by
  simp only [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hCji : C j i = C i j := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hC
  rw [hCji]; ring

private lemma vi_ineq_of_isMinOn_ridge {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    {m m' : Lp (Eucl dy) 2 μ} (hm : m ∈ admissibleMapSet μ ν)
    (hm' : m' ∈ admissibleMapSet μ ν)
    (hmin : IsMinOn (fun u : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (u x) ∂μ)
      (admissibleMapSet μ ν) m) :
    0 ≤ 2 * (∫ x, ⟪m' x - m x, (ridgeMatrix (symPart B) ε).toEuclideanLin (m x)⟫ ∂μ) -
      4 * ⟪A, lpCrossMoment (m' - m)⟫ := by
  let Bs := symPart B
  let C := ridgeMatrix Bs ε
  have hC : C.IsHermitian := isHermitian_ridgeMatrix_rec (isHermitian_symPart B) ε
  let d : Lp (Eucl dy) 2 μ := m' - m
  have hd_ae : (d : Eucl dx → Eucl dy) =ᵐ[μ] fun x ↦ m' x - m x := Lp.coeFn_sub m' m
  have hI_d2 : Integrable (fun x ↦ ⟪d x, C.toEuclideanLin (d x)⟫) μ := by
    have h1 := integrable_ridgeCost_lp hμ ε 0 Bs d
    have heq : (fun x ↦ ⟪d x, C.toEuclideanLin (d x)⟫) =
        fun x ↦ ridgeCost ε 0 Bs x (d x) := by
      ext x; simp [C, ridgeCost_def]
    exact heq ▸ h1
  have hI_A : Integrable (fun x ↦ ⟪d x, Aᵀ.toEuclideanLin x⟫) μ := by
    have h1 := integrable_ridgeCost_lp hμ 0 A 0 d
    have heq : (fun x ↦ ⟪d x, Aᵀ.toEuclideanLin x⟫) =
        fun x ↦ (-1 / 4 : ℝ) * ridgeCost 0 A 0 x (d x) := by
      ext x; simp [ridgeCost_def, ridgeMatrix_def]; ring
    exact heq ▸ h1.const_mul (-1 / 4)
  have hI_dm : Integrable (fun x ↦ ⟪d x, C.toEuclideanLin (m x)⟫) μ := by
    let Cmat : ℝ := ‖C‖
    obtain ⟨hint_nm, _⟩ := integral_norm_mul_norm_le_rec d m
    have haesm : AEStronglyMeasurable (fun x ↦ ⟪d x, C.toEuclideanLin (m x)⟫) μ :=
      (Lp.aestronglyMeasurable d).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable m))
    exact (hint_nm.const_mul Cmat).mono' haesm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_inner_toEuclideanLin_le_frob C (d x) (m x)).trans_eq (by ring))
  have hM_d : (∫ x, ⟪d x, Aᵀ.toEuclideanLin x⟫ ∂μ) = ⟪A, lpCrossMoment d⟫ := by
    have h1 := integral_ridgeCost_eq_inner_moments hμ 0 d A 0
    have hpt : (fun x ↦ ridgeCost 0 A 0 x (d x)) = fun x ↦ -4 * ⟪d x, Aᵀ.toEuclideanLin x⟫ := by
      ext x; simp [ridgeCost_def, ridgeMatrix_def]
    rw [hpt, integral_const_mul, inner_zero_left, mul_zero, add_zero, zero_mul, add_zero] at h1
    linarith
  have hI_dm_eq : (∫ x, ⟪d x, C.toEuclideanLin (m x)⟫ ∂μ) =
      ∫ x, ⟪m' x - m x, C.toEuclideanLin (m x)⟫ ∂μ :=
    integral_congr_ae (hd_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  let aVal : ℝ := 2 * (∫ x, ⟪d x, C.toEuclideanLin (m x)⟫ ∂μ) - 4 * ⟪A, lpCrossMoment d⟫
  let bVal : ℝ := ∫ x, ⟪d x, C.toEuclideanLin (d x)⟫ ∂μ
  have hquad_pos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * aVal + t ^ 2 * bVal := fun t ht0 ht1 ↦ by
    let mt : Lp (Eucl dy) 2 μ := (1 - t) • m + t • m'
    have hmt_mem : mt ∈ admissibleMapSet μ ν :=
      convex_admissibleMapSet hm hm' (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hle := isMinOn_iff.mp hmin mt hmt_mem
    have hmt_ae : (mt : Eucl dx → Eucl dy) =ᵐ[μ] fun x ↦ m x + t • d x := by
      filter_upwards [Lp.coeFn_add ((1 - t) • m) (t • m'), Lp.coeFn_smul (1 - t) m,
        Lp.coeFn_smul t m', hd_ae] with x hadd h1 h2 hd
      simp only [Pi.add_apply, Pi.smul_apply] at hadd h1 h2
      rw [hadd, h1, h2, hd, sub_smul, one_smul, smul_sub]; abel
    have hint_diff : (∫ x, ridgeCost ε A B x (mt x) ∂μ) - ∫ x, ridgeCost ε A B x (m x) ∂μ =
        t * aVal + t ^ 2 * bVal := by
      rw [← integral_sub (integrable_ridgeCost_lp hμ ε A B mt)
        (integrable_ridgeCost_lp hμ ε A B m)]
      have hae_sub : (fun x ↦ ridgeCost ε A B x (mt x) - ridgeCost ε A B x (m x)) =ᵐ[μ]
          fun x ↦ t * (2 * ⟪d x, C.toEuclideanLin (m x)⟫ - 4 * ⟪d x, Aᵀ.toEuclideanLin x⟫) +
            t ^ 2 * ⟪d x, C.toEuclideanLin (d x)⟫ := by
        filter_upwards [hmt_ae] with x hx
        rw [← ridgeCost_symPart ε A B x (mt x), ← ridgeCost_symPart ε A B x (m x), hx]
        simp only [ridgeCost_def, C, Bs]
        have hsym : ⟪m x, C.toEuclideanLin (d x)⟫ = ⟪d x, C.toEuclideanLin (m x)⟫ := by
          rw [inner_toEuclideanLin_symm_rec hC, real_inner_comm]
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, inner_add_left, real_inner_smul_left, hsym]
        ring
      have hI1 : Integrable (fun x ↦ 2 * ⟪d x, C.toEuclideanLin (m x)⟫) μ := hI_dm.const_mul 2
      have hI2 : Integrable (fun x ↦ 4 * ⟪d x, Aᵀ.toEuclideanLin x⟫) μ := hI_A.const_mul 4
      have hI12 : Integrable
          (fun x ↦ 2 * ⟪d x, C.toEuclideanLin (m x)⟫ - 4 * ⟪d x, Aᵀ.toEuclideanLin x⟫) μ :=
        hI1.sub hI2
      rw [integral_congr_ae hae_sub,
        integral_add (hI12.const_mul t) (hI_d2.const_mul (t ^ 2)),
        integral_const_mul, integral_sub hI1 hI2,
        integral_const_mul, integral_const_mul, hM_d, integral_const_mul]
    linarith
  have ha_nonneg : 0 ≤ aVal := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := min 1 ((-aVal) / (2 * (|bVal| + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htb : t * bVal ≤ (-aVal) / 2 := by
      have ht_le : t ≤ (-aVal) / (2 * (|bVal| + 1)) := min_le_right _ _
      have hb1 : bVal ≤ |bVal| + 1 := by linarith [le_abs_self bVal]
      have hmul : t * bVal ≤ ((-aVal) / (2 * (|bVal| + 1))) * (|bVal| + 1) :=
        (mul_le_mul_of_nonneg_left hb1 ht0.le).trans
          (mul_le_mul_of_nonneg_right ht_le (by positivity))
      have hne : |bVal| + 1 ≠ 0 := by positivity
      calc t * bVal
          ≤ ((-aVal) / (2 * (|bVal| + 1))) * (|bVal| + 1) := hmul
        _ = (-aVal) / 2 := by field_simp [hne]
    have hneg : t * aVal + t ^ 2 * bVal < 0 := by
      have h1 : t * (aVal + t * bVal) = t * aVal + t ^ 2 * bVal := by ring
      rw [← h1]
      exact mul_neg_of_pos_of_neg ht0 (by linarith)
    linarith [hquad_pos t ht0 ht1]
  simpa only [aVal, hI_dm_eq] using ha_nonneg

private lemma norm_lpCrossMoment_le_sqrt_maxEig {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (d : Lp (Eucl dy) 2 μ) :
    ‖lpCrossMoment d‖ ≤ Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖d‖ := by
  have h1 := Real.sqrt_le_sqrt (norm_lpCrossMoment_sq_le_maxEigenvalue hμ d)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (maxEigenvalue_nonneg _),
    Real.sqrt_sq (norm_nonneg d)] at h1
  exact h1

private lemma norm_minimizer_sub_le_of_coercive {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε c₀ : ℝ} (hc₀ : 0 < c₀)
    {A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ} {B₁ B₂ : Matrix (Fin dy) (Fin dy) ℝ}
    (hB₁ : IsRidgeCoercive B₁ ε c₀) {m₁ m₂ : Lp (Eucl dy) 2 μ}
    (hm₁_mem : m₁ ∈ admissibleMapSet μ ν) (hm₂_mem : m₂ ∈ admissibleMapSet μ ν)
    (hm₁_min : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A₁ B₁ x (m x) ∂μ)
      (admissibleMapSet μ ν) m₁)
    (hm₂_min : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A₂ B₂ x (m x) ∂μ)
      (admissibleMapSet μ ν) m₂) :
    ‖m₁ - m₂‖ ≤ (2 / c₀) *
      (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
        Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖) := by
  let Bs₁ := symPart B₁
  let Bs₂ := symPart B₂
  let C₁ := ridgeMatrix Bs₁ ε
  let C₂ := ridgeMatrix Bs₂ ε
  let d : Lp (Eucl dy) 2 μ := m₁ - m₂
  have hvi₁ := vi_ineq_of_isMinOn_ridge hμ ε A₁ B₁ hm₁_mem hm₂_mem hm₁_min
  have hvi₂ := vi_ineq_of_isMinOn_ridge hμ ε A₂ B₂ hm₂_mem hm₁_mem hm₂_min
  have hd_ae : (d : Eucl dx → Eucl dy) =ᵐ[μ] fun x ↦ m₁ x - m₂ x := Lp.coeFn_sub m₁ m₂
  have hm₁m₂_lp : m₂ - m₁ = -d := by simp [d]
  have hm₂m₁_lp : lpCrossMoment (m₂ - m₁) = -lpCrossMoment d := by
    rw [hm₁m₂_lp, show -d = (-1 : ℝ) • d by simp]
    ext i j
    simp only [lpCrossMoment_def, mapCrossMoment_apply, Matrix.neg_apply]
    have h1 : Integrable (fun x : Eucl dx ↦ x i * d x j) μ :=
      integrable_coord_mul_of_memLp_two hμ (Lp.memLp d) i j
    have hae : (fun x ↦ x i * ((-1 : ℝ) • d : Lp (Eucl dy) 2 μ) x j) =ᵐ[μ]
        fun x ↦ -(x i * d x j) :=
      (Lp.coeFn_smul (-1 : ℝ) d).mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx]
        simp [Pi.smul_apply]
    rw [integral_congr_ae hae, integral_neg]
  have hint_prod : ∀ (C : Matrix (Fin dy) (Fin dy) ℝ) (u v : Lp (Eucl dy) 2 μ),
      Integrable (fun x ↦ ⟪u x, C.toEuclideanLin (v x)⟫) μ := fun C u v ↦ by
    obtain ⟨hint_nm, _⟩ := integral_norm_mul_norm_le_rec u v
    have haesm : AEStronglyMeasurable (fun x ↦ ⟪u x, C.toEuclideanLin (v x)⟫) μ :=
      (Lp.aestronglyMeasurable u).inner
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v))
    exact (hint_nm.const_mul ‖C‖).mono' haesm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_inner_toEuclideanLin_le_frob C (u x) (v x)).trans_eq (by ring))
  have hI₁ : (∫ x, ⟪m₂ x - m₁ x, C₁.toEuclideanLin (m₁ x)⟫ ∂μ) =
      -∫ x, ⟪d x, C₁.toEuclideanLin (m₁ x)⟫ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (hd_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, ← inner_neg_left, neg_sub]
  have hI₂ : (∫ x, ⟪m₁ x - m₂ x, C₂.toEuclideanLin (m₂ x)⟫ ∂μ) =
      ∫ x, ⟪d x, C₂.toEuclideanLin (m₂ x)⟫ ∂μ :=
    integral_congr_ae (hd_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hI₁, hm₂m₁_lp, inner_neg_right] at hvi₁
  rw [hI₂] at hvi₂
  have hsum : 0 ≤ 2 * (∫ x, ⟪d x, C₂.toEuclideanLin (m₂ x)⟫ ∂μ -
      ∫ x, ⟪d x, C₁.toEuclideanLin (m₁ x)⟫ ∂μ) + 4 * ⟪A₁ - A₂, lpCrossMoment d⟫ := by
    rw [inner_sub_left]; linarith
  have hdiff_int : (∫ x, ⟪d x, C₂.toEuclideanLin (m₂ x)⟫ ∂μ -
      ∫ x, ⟪d x, C₁.toEuclideanLin (m₁ x)⟫ ∂μ) =
      -(∫ x, ⟪d x, C₁.toEuclideanLin (d x)⟫ ∂μ) +
        2 * ∫ x, ⟪d x, (Bs₂ - Bs₁).toEuclideanLin (m₂ x)⟫ ∂μ := by
    rw [← integral_sub (hint_prod C₂ d m₂) (hint_prod C₁ d m₁)]
    have hae : (fun x ↦ ⟪d x, C₂.toEuclideanLin (m₂ x)⟫ - ⟪d x, C₁.toEuclideanLin (m₁ x)⟫) =ᵐ[μ]
        fun x ↦ -⟪d x, C₁.toEuclideanLin (d x)⟫ +
          2 * ⟪d x, (Bs₂ - Bs₁).toEuclideanLin (m₂ x)⟫ := by
      filter_upwards [hd_ae] with x hx
      have hC_diff : C₂.toEuclideanLin (m₂ x) - C₁.toEuclideanLin (m₁ x) =
          -(C₁.toEuclideanLin (d x)) + (2 : ℝ) • (Bs₂ - Bs₁).toEuclideanLin (m₂ x) := by
        have hdm : d x = m₁ x - m₂ x := hx
        have hBs : C₂ - C₁ = (2 : ℝ) • (Bs₂ - Bs₁) := by
          ext i j; simp [C₁, C₂, ridgeMatrix_def]; ring
        have h1 : C₂.toEuclideanLin (m₂ x) - C₁.toEuclideanLin (m₂ x) =
            (C₂ - C₁).toEuclideanLin (m₂ x) := by
          rw [map_sub, LinearMap.sub_apply]
        have h2 : C₁.toEuclideanLin (m₁ x) - C₁.toEuclideanLin (m₂ x) =
            C₁.toEuclideanLin (d x) := by
          rw [hdm, map_sub]
        calc C₂.toEuclideanLin (m₂ x) - C₁.toEuclideanLin (m₁ x)
            = -(C₁.toEuclideanLin (m₁ x) - C₁.toEuclideanLin (m₂ x)) +
                (C₂.toEuclideanLin (m₂ x) - C₁.toEuclideanLin (m₂ x)) := by abel
          _ = -(C₁.toEuclideanLin (d x)) + (C₂ - C₁).toEuclideanLin (m₂ x) := by rw [h1, h2]
          _ = -(C₁.toEuclideanLin (d x)) + (2 : ℝ) • (Bs₂ - Bs₁).toEuclideanLin (m₂ x) := by
              rw [hBs, map_smul, LinearMap.smul_apply]
      rw [← inner_sub_right, hC_diff, inner_add_right, inner_neg_right, real_inner_smul_right]
    rw [integral_congr_ae hae, integral_add (hint_prod C₁ d d).fun_neg
      ((hint_prod (Bs₂ - Bs₁) d m₂).const_mul 2), integral_neg, integral_const_mul]
  have hcurv : c₀ * ‖d‖ ^ 2 ≤ ∫ x, ⟪d x, C₁.toEuclideanLin (d x)⟫ ∂μ := by
    rw [lp_norm_sq_eq_integral_rec d, ← integral_const_mul]
    have hC₁ : IsRidgeCoercive Bs₁ ε c₀ := (isRidgeCoercive_symPart_iff B₁ ε c₀).mpr hB₁
    exact integral_mono (((Lp.memLp d).integrable_norm_pow two_ne_zero).const_mul c₀)
      (hint_prod C₁ d d) (fun x ↦ hC₁ (d x))
  have hA_bd : ⟪A₁ - A₂, lpCrossMoment d⟫ ≤
      Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ * ‖d‖ := by
    have h1 := real_inner_le_norm (A₁ - A₂) (lpCrossMoment d)
    have h2 := mul_le_mul_of_nonneg_left (norm_lpCrossMoment_le_sqrt_maxEig hμ d)
      (norm_nonneg (A₁ - A₂))
    linarith
  have hB_bd : ∫ x, ⟪d x, (Bs₂ - Bs₁).toEuclideanLin (m₂ x)⟫ ∂μ ≤
      Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖ * ‖d‖ := by
    obtain ⟨hint_dm, hdm_le⟩ := integral_norm_mul_norm_le_rec d m₂
    have hm₂_le : ‖m₂‖ ≤ Real.sqrt (secondMoment ν) := by
      have h1 := Real.sqrt_le_sqrt (norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm₂_mem).2
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    have hBs_le : ‖Bs₂ - Bs₁‖ ≤ ‖B₁ - B₂‖ := by
      rw [norm_sub_rev B₁ B₂]; exact norm_symPart_sub_le B₂ B₁
    have hint_le : ∫ x, ⟪d x, (Bs₂ - Bs₁).toEuclideanLin (m₂ x)⟫ ∂μ ≤
        ‖Bs₂ - Bs₁‖ * (‖d‖ * ‖m₂‖) :=
      calc ∫ x, ⟪d x, (Bs₂ - Bs₁).toEuclideanLin (m₂ x)⟫ ∂μ
          ≤ ∫ x, ‖Bs₂ - Bs₁‖ * (‖d x‖ * ‖m₂ x‖) ∂μ :=
            integral_mono (hint_prod (Bs₂ - Bs₁) d m₂) (hint_dm.const_mul ‖Bs₂ - Bs₁‖)
              fun x ↦ (le_abs_self _).trans ((abs_inner_toEuclideanLin_le_frob _ _ _).trans_eq
                (by ring))
        _ = ‖Bs₂ - Bs₁‖ * ∫ x, ‖d x‖ * ‖m₂ x‖ ∂μ := integral_const_mul _ _
        _ ≤ ‖Bs₂ - Bs₁‖ * (‖d‖ * ‖m₂‖) := mul_le_mul_of_nonneg_left hdm_le (norm_nonneg _)
    have hprod_le : ‖Bs₂ - Bs₁‖ * (‖d‖ * ‖m₂‖) ≤
        ‖B₁ - B₂‖ * (‖d‖ * Real.sqrt (secondMoment ν)) :=
      mul_le_mul hBs_le (mul_le_mul_of_nonneg_left hm₂_le (norm_nonneg _))
        (by positivity) (norm_nonneg _)
    linarith
  have hmain : 2 * c₀ * ‖d‖ ^ 2 ≤
      4 * (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
        Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖) * ‖d‖ := by
    rw [hdiff_int] at hsum; linarith
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · change ‖d‖ ≤ _; rw [← hd0]; positivity
  · have hmul_le : (2 * c₀ * ‖d‖) * ‖d‖ ≤
        (2 * c₀ * ‖d‖) * ((2 / c₀) *
          (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
            Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖)) := by
      have hc0_ne : c₀ ≠ 0 := hc₀.ne'
      calc (2 * c₀ * ‖d‖) * ‖d‖ = 2 * c₀ * ‖d‖ ^ 2 := by ring
        _ ≤ 4 * (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
              Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖) * ‖d‖ := hmain
        _ = (2 * c₀ * ‖d‖) * ((2 / c₀) *
              (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
                Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖)) := by field_simp [hc0_ne]; ring
    exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- Lipschitz sensitivity of the unique fixed-matrix ridge weak OT map $m_{A, B}$ with respect to
$(A, B) \in \mathbb{R}^{d_x \times d_y} \times \mathbb{S}_+^{d_y}$:
$\lVert m_{A_1, B_1} - m_{A_2, B_2} \rVert_{L^2(\mu)} \le \frac{2}{\varepsilon} \left(
\sqrt{\lambda_{\max}(S_\mu)} \lVert A_1 - A_2 \rVert_F +
\sqrt{M_2(\nu)} \lVert B_1 - B_2 \rVert_F \right)$. -/
theorem norm_ridgeOptMap_sub_le {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ)
    {B₁ B₂ : Matrix (Fin dy) (Fin dy) ℝ} (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    ‖ridgeOptMap hμ hν hε A₁ hB₁ - ridgeOptMap hμ hν hε A₂ hB₂‖ ≤
      (2 / ε) * (Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) * ‖A₁ - A₂‖ +
        Real.sqrt (secondMoment ν) * ‖B₁ - B₂‖) :=
  norm_minimizer_sub_le_of_coercive hμ hν hε (isRidgeCoercive_of_posSemidef hB₁ ε)
    (ridgeOptMap_spec hμ hν hε A₁ hB₁).1 (ridgeOptMap_spec hμ hν hε A₂ hB₂).1
    (ridgeOptMap_spec hμ hν hε A₁ hB₁).2.1 (ridgeOptMap_spec hμ hν hε A₂ hB₂).2.1

private lemma le_minEigenvalue_ridgeMatrix_rec {dy : ℕ} [NeZero dy]
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) (ε : ℝ) :
    ε ≤ minEigenvalue (ridgeMatrix B ε) := by
  let _ : Nonempty (Fin dy) := Fin.pos_iff_nonempty.mp (NeZero.pos dy)
  have hC : (ridgeMatrix B ε).IsHermitian := isHermitian_ridgeMatrix_rec hB.isHermitian ε
  rw [minEigenvalue_def, hC.spectrum_real_eq_range_eigenvalues]
  refine le_csInf (Set.range_nonempty hC.eigenvalues) ?_
  rintro _ ⟨k, rfl⟩; let q := hC.eigenvectorBasis k
  have hCq : (ridgeMatrix B ε).toEuclideanLin q = hC.eigenvalues k • q := by
    simp [q, Matrix.toLpLin_apply, hC.mulVec_eigenvectorBasis, WithLp.toLp_smul]
  have hnorm : ‖q‖ ^ 2 = 1 := by simp [q]
  have h1 : ⟪q, (ridgeMatrix B ε).toEuclideanLin q⟫ = hC.eigenvalues k := by
    rw [hCq, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one]
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin q = q := by simp
  have h2 : ⟪q, (ridgeMatrix B ε).toEuclideanLin q⟫ =
      2 * ⟪q, B.toEuclideanLin q⟫ + ε * ‖q‖ ^ 2 := by
    rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [h1, hnorm, mul_one] at h2
  linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB q]

/-- Fixed-$B$ spectral sensitivity of `ridgeOptMap` in positive dimension $d_y \ge 1$:
$\lVert m_{A_1, B} - m_{A_2, B} \rVert_{L^2(\mu)} \le
\frac{2 \sqrt{\lambda_{\max}(S_\mu)}}{\alpha_B} \lVert A_1 - A_2 \rVert_F$ where
$\alpha_B = \lambda_{\min}(2B + \varepsilon I_{d_y}) \ge \varepsilon$. -/
theorem norm_ridgeOptMap_sub_le_of_eq_snd {dx dy : ℕ} [NeZero dy] {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    ‖ridgeOptMap hμ hν hε A₁ hB - ridgeOptMap hμ hν hε A₂ hB‖ ≤
      (2 * Real.sqrt (maxEigenvalue (secondMomentMatrix μ)) /
        minEigenvalue (ridgeMatrix B ε)) * ‖A₁ - A₂‖ := by
  have hα : 0 < minEigenvalue (ridgeMatrix B ε) :=
    hε.trans_le (le_minEigenvalue_ridgeMatrix_rec hB ε)
  have h := norm_minimizer_sub_le_of_coercive hμ hν hα
    (isRidgeCoercive_of_minEigenvalue hB.isHermitian ε)
    (ridgeOptMap_spec hμ hν hε A₁ hB).1 (ridgeOptMap_spec hμ hν hε A₂ hB).1
    (ridgeOptMap_spec hμ hν hε A₁ hB).2.1 (ridgeOptMap_spec hμ hν hε A₂ hB).2.1
  simp only [sub_self, norm_zero, mul_zero, add_zero] at h
  exact h.trans_eq (by ring)

/-! ### Danskin envelope gradients for `ridgeWOT`, `ridgeEnvelope`, and `ridgeOuterMax` -/

section GenericGrad

private lemma hasGradientAt_neg_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g g' x : E}
    (h : HasGradientAt f g x) (hg : ∀ v, ⟪g', v⟫ = -⟪g, v⟫) :
    HasGradientAt (fun y ↦ -f y) g' x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL] at h ⊢
  have hlin : innerSL ℝ g' = -(innerSL ℝ g) := by ext v; simp [hg v]
  rw [hlin]; exact h.neg

private lemma hasGradientAt_add_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ g' x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x)
    (hg : ∀ v, ⟪g', v⟫ = ⟪g₁, v⟫ + ⟪g₂, v⟫) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) g' x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL] at h₁ h₂ ⊢
  have hlin : innerSL ℝ g' = innerSL ℝ g₁ + innerSL ℝ g₂ := by ext v; simp [hg v]
  rw [hlin]; exact h₁.add h₂

private lemma hasGradientAt_mul_norm_sq_add_const_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a c : ℝ) (x g' : E)
    (hg : ∀ v, ⟪g', v⟫ = (2 * a) * ⟪x, v⟫) :
    HasGradientAt (fun y ↦ a * ‖y‖ ^ 2 + c) g' x := by
  rw [hasGradientAt_iff_tendsto]
  have hid : ∀ y : E, (a * ‖y‖ ^ 2 + c) - (a * ‖x‖ ^ 2 + c) - ⟪g', y - x⟫ =
      a * ‖y - x‖ ^ 2 := fun y ↦ by
    rw [hg (y - x), inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm y x]; ring
  simp_rw [hid]
  have hle : ∀ y : E, ‖y - x‖⁻¹ * ‖a * ‖y - x‖ ^ 2‖ = |a| * ‖y - x‖ := fun y ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne (y - x) 0 with h0 | hne
    · simp [h0]
    · have hp : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr hne; field_simp [hp]
  simp_rw [hle]
  have h0 : Tendsto (fun y : E ↦ ‖y - x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  simpa only [mul_zero] using h0.const_mul |a|

private lemma hasGradientAt_two_mul_norm_sq_sub_const_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x g' : E)
    (hg : ∀ v, ⟪g', v⟫ = 4 * ⟪x, v⟫) :
    HasGradientAt (fun y ↦ 2 * ‖y‖ ^ 2 - c) g' x := by
  simpa only [sub_eq_add_neg] using
    hasGradientAt_mul_norm_sq_add_const_of_inner 2 (-c) x g' fun v ↦ (hg v).trans (by ring)

private lemma hasGradientAt_const_sub_norm_sq_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x g' : E)
    (hg : ∀ v, ⟪g', v⟫ = -2 * ⟪x, v⟫) :
    HasGradientAt (fun y ↦ c - ‖y‖ ^ 2) g' x := by
  simpa only [neg_one_mul, add_comm, sub_eq_add_neg] using
    hasGradientAt_mul_norm_sq_add_const_of_inner (-1) c x g' fun v ↦ (hg v).trans (by ring)

end GenericGrad

private noncomputable def ridgeOptMapRaw {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Lp (Eucl dy) 2 μ := by
  classical
  exact if h : ∃ c₀ > 0, IsRidgeCoercive B ε c₀ then
    Classical.choose (ridgeWOT_attained_of_coercive hμ hν h.choose_spec.1 A h.choose_spec.2)
  else 0

private lemma ridgeOptMapRaw_spec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε c₀ : ℝ} (hc₀ : 0 < c₀) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : IsRidgeCoercive B ε c₀) :
    let m := ridgeOptMapRaw hμ hν ε A B
    m ∈ admissibleMapSet μ ν ∧
    IsMinOn (fun u : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (u x) ∂μ)
      (admissibleMapSet μ ν) m ∧
    (∫ x, ridgeCost ε A B x (m x) ∂μ) = ridgeWOT ε A B μ ν := by
  classical
  have hex : ∃ c₀ > 0, IsRidgeCoercive B ε c₀ := ⟨c₀, hc₀, hB⟩
  have hdef : ridgeOptMapRaw hμ hν ε A B =
      Classical.choose (ridgeWOT_attained_of_coercive hμ hν hex.choose_spec.1 A
        hex.choose_spec.2) := by
    simp only [ridgeOptMapRaw, hex, ↓reduceDIte]
  rw [hdef]
  exact (Classical.choose_spec
    (ridgeWOT_attained_of_coercive hμ hν hex.choose_spec.1 A hex.choose_spec.2)).1

private lemma ridgeOptMapRaw_eq_ridgeOptMap {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    ridgeOptMapRaw hμ hν ε A B = ridgeOptMap hμ hν hε A hB := by
  obtain ⟨hm_mem, hm_min, _⟩ := ridgeOptMapRaw_spec hμ hν hε A (isRidgeCoercive_of_posSemidef hB ε)
  exact ((ridgeOptMap_spec hμ hν hε A hB).2.2.2 _ hm_mem).1.mp hm_min

private lemma continuous_lpCrossMoment_rec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) :
    Continuous (lpCrossMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dx) (Fin dy) ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt (secondMoment μ)))
    fun m₁ m₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hsub : lpCrossMoment (m₁ - m₂) = lpCrossMoment m₁ - lpCrossMoment m₂ := by
    ext i j
    simp only [lpCrossMoment_def, mapCrossMoment_apply, Matrix.sub_apply]
    have h1 : Integrable (fun x : Eucl dx ↦ x i * m₁ x j) μ :=
      integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₁) i j
    have h2 : Integrable (fun x : Eucl dx ↦ x i * m₂ x j) μ :=
      integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₂) i j
    have hae : (fun x ↦ x i * (m₁ - m₂ : Lp (Eucl dy) 2 μ) x j) =ᵐ[μ]
        fun x ↦ x i * m₁ x j - x i * m₂ x j :=
      (Lp.coeFn_sub m₁ m₂).mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx]
        simp [Pi.sub_apply]
        ring
    rw [integral_congr_ae hae, integral_sub h1 h2]
  rw [← hsub, lpCrossMoment_def]
  calc ‖mapCrossMoment μ (m₁ - m₂)‖
      ≤ Real.sqrt (secondMoment μ * ∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ^ 2 ∂μ) :=
        frobNorm_mapCrossMoment_le hμ (Lp.memLp _)
    _ = Real.sqrt (secondMoment μ) * ‖m₁ - m₂‖ := by
        rw [← lp_norm_sq_eq_integral_rec, Real.sqrt_mul (secondMoment_nonneg μ),
          Real.sqrt_sq (norm_nonneg _)]

private lemma continuous_lpSecondMoment_rec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) :
    Continuous (lpSecondMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dy) (Fin dy) ℝ) := by
  have hlip_fn : ∀ m₁ m₂ : Lp (Eucl dy) 2 μ,
      ‖lpSecondMoment m₁ - lpSecondMoment m₂‖ ≤ (‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖ := by
    intro m₁ m₂
    let H : Matrix (Fin dy) (Fin dy) ℝ := lpSecondMoment m₁ - lpSecondMoment m₂
    have h_id : ∀ m : Lp (Eucl dy) 2 μ,
        Integrable (fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫) μ ∧
          (∫ x, 2 * ⟪m x, H.toEuclideanLin (m x)⟫ ∂μ) = 2 * ⟪H, lpSecondMoment m⟫ := fun m ↦ by
      have h1 := integral_ridgeCost_eq_inner_moments hμ 0 m 0 H
      have hpt : (fun x ↦ ridgeCost 0 0 H x (m x)) =
          fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫ := by
        ext x
        simp [ridgeCost_def, ridgeMatrix_def, real_inner_smul_right]
      rw [hpt, inner_zero_left, mul_zero, zero_add, zero_mul, add_zero] at h1
      have hpt2 : (fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫) = fun x ↦
          2 * ∑ j : Fin dy, ∑ k : Fin dy, H j k * (m x j * m x k) := by
        ext x; rw [eucl_inner_eq_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      refine ⟨?_, h1⟩
      rw [hpt2]
      exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (integrable_coord_mul_of_memLp_two (Lp.memLp m) (Lp.memLp m) j k).const_mul
          (H j k)).const_mul 2
    obtain ⟨hi1, he1⟩ := h_id m₁
    obtain ⟨hi2, he2⟩ := h_id m₂
    have h2norm : 2 * ‖H‖ ^ 2 = ∫ x, (2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
        2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫) ∂μ := by
      rw [integral_sub hi1 hi2, he1, he2, ← mul_sub, ← inner_sub_right]
      change 2 * ‖H‖ ^ 2 = 2 * ⟪H, H⟫
      rw [real_inner_self_eq_norm_sq]
    obtain ⟨hprod1_int, hprod1_le⟩ := integral_norm_mul_norm_le_rec (m₁ - m₂) m₁
    obtain ⟨hprod2_int, hprod2_le⟩ := integral_norm_mul_norm_le_rec m₂ (m₁ - m₂)
    have hae_bd : ∀ᵐ x ∂μ, |2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
        2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫| ≤
        2 * ‖H‖ * (‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ * ‖m₁ x‖ +
          ‖m₂ x‖ * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖) := by
      filter_upwards [Lp.coeFn_sub m₁ m₂] with x hx
      simp only [Pi.sub_apply] at hx
      have hsplit : 2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ - 2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫ =
          2 * (⟪m₁ x - m₂ x, H.toEuclideanLin (m₁ x)⟫ +
            ⟪m₂ x, H.toEuclideanLin (m₁ x - m₂ x)⟫) := by
        simp only [map_sub, inner_sub_left, inner_sub_right]; ring
      rw [hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx]
      have hb1 := abs_inner_toEuclideanLin_le_frob H (m₁ x - m₂ x) (m₁ x)
      have hb2 := abs_inner_toEuclideanLin_le_frob H (m₂ x) (m₁ x - m₂ x)
      linarith [abs_add_le ⟪m₁ x - m₂ x, H.toEuclideanLin (m₁ x)⟫
        ⟪m₂ x, H.toEuclideanLin (m₁ x - m₂ x)⟫]
    have hle_int : 2 * ‖H‖ ^ 2 ≤ 2 * ‖H‖ * ((‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖) := by
      have habs : 2 * ‖H‖ ^ 2 ≤ ∫ x, |2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
          2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫| ∂μ := by
        have h := abs_integral_le_integral_abs (f := fun x ↦
          2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ - 2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫) (μ := μ)
        rw [← h2norm, abs_of_nonneg (by positivity)] at h
        exact h
      have hmono := integral_mono_ae (hi1.sub hi2).abs
        ((hprod1_int.fun_add hprod2_int).const_mul (2 * ‖H‖)) hae_bd
      rw [integral_const_mul, integral_add hprod1_int hprod2_int] at hmono
      have hsum : (∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ * ‖m₁ x‖ ∂μ) +
          (∫ x, ‖m₂ x‖ * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ∂μ) ≤
          (‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖ := by linarith [hprod1_le, hprod2_le]
      exact habs.trans (hmono.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
    rcases eq_or_lt_of_le (norm_nonneg H) with hH0 | hH_pos
    · change ‖H‖ ≤ _; rw [← hH0]; positivity
    · exact le_of_mul_le_mul_left
        (by simpa only [sq, mul_assoc] using hle_int : 2 * ‖H‖ * ‖H‖ ≤ 2 * ‖H‖ * _)
        (by positivity : 0 < 2 * ‖H‖)
  rw [continuous_iff_continuousAt]; intro m₀
  have hlip : LipschitzOnWith (Real.toNNReal (2 * ‖m₀‖ + 2))
      (lpSecondMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dy) (Fin dy) ℝ) (Metric.ball m₀ 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun m₁ hm₁ m₂ hm₂ ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hm₁ hm₂
    have hn₁ : ‖m₁‖ ≤ ‖m₀‖ + 1 := by linarith [norm_sub_norm_le m₁ m₀]
    have hn₂ : ‖m₂‖ ≤ ‖m₀‖ + 1 := by linarith [norm_sub_norm_le m₂ m₀]
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (hlip_fn m₁ m₂).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds m₀ one_pos)

private lemma hasGradientAt_ridgeWOT_fst_coercive {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε c₀ : ℝ} (hc₀ : 0 < c₀) (A₀ : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : IsRidgeCoercive B ε c₀) :
    HasGradientAt (fun A ↦ ridgeWOT ε A B μ ν)
      ((-4 : ℝ) • lpCrossMoment (ridgeOptMapRaw hμ hν ε A₀ B)) A₀ := by
  let C := admissibleMapSet μ ν
  let φ : Matrix (Fin dx) (Fin dy) ℝ → Lp (Eucl dy) 2 μ → ℝ :=
    fun A m ↦ -∫ x, ridgeCost ε A B x (m x) ∂μ
  let gx : Matrix (Fin dx) (Fin dy) ℝ → Lp (Eucl dy) 2 μ → Matrix (Fin dx) (Fin dy) ℝ :=
    fun _ m ↦ (4 : ℝ) • lpCrossMoment m
  let u : Matrix (Fin dx) (Fin dy) ℝ → Lp (Eucl dy) 2 μ :=
    fun A ↦ ridgeOptMapRaw hμ hν ε A B
  have hu_max : ∀ A, u A ∈ C ∧ IsMaxOn (φ A) C (u A) := fun A ↦ by
    obtain ⟨hm_mem, hm_min, _⟩ := ridgeOptMapRaw_spec hμ hν hc₀ A hB
    refine ⟨hm_mem, isMaxOn_iff.mpr fun m hm ↦ ?_⟩
    exact neg_le_neg (isMinOn_iff.mp hm_min m hm)
  have hu_cont : ContinuousAt u A₀ := by
    let L : ℝ := (2 / c₀) * Real.sqrt (maxEigenvalue (secondMomentMatrix μ))
    have hL_nn : 0 ≤ L := by positivity
    have hlip : LipschitzWith (Real.toNNReal L) u := by
      refine LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_nn]
      have h := norm_minimizer_sub_le_of_coercive hμ hν hc₀ hB
        (hu_max A₁).1 (hu_max A₂).1
        (ridgeOptMapRaw_spec hμ hν hc₀ A₁ hB).2.1
        (ridgeOptMapRaw_spec hμ hν hc₀ A₂ hB).2.1
      simp only [sub_self, norm_zero, mul_zero, add_zero] at h
      exact h.trans_eq (by dsimp only [L]; ring)
    exact hlip.continuous.continuousAt
  have hφ : ∀ (p : Matrix (Fin dx) (Fin dy) ℝ × Lp (Eucl dy) 2 μ),
      HasGradientAt (fun A ↦ φ A p.2) (gx p.1 p.2) p.1 := fun ⟨A, m⟩ ↦ by
    rw [hasGradientAt_iff_tendsto]
    have hdiff : ∀ A', φ A' m - φ A m - ⟪gx A m, A' - A⟫ = 0 := fun A' ↦ by
      dsimp only [φ, gx]
      rw [integral_ridgeCost_eq_inner_moments hμ ε m A' B,
        integral_ridgeCost_eq_inner_moments hμ ε m A B,
        Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_right,
        real_inner_comm A' (lpCrossMoment m), real_inner_comm A (lpCrossMoment m)]
      ring
    simp_rw [hdiff]; simp
  have hgx_cont : ContinuousAt (fun p : Matrix (Fin dx) (Fin dy) ℝ × Lp (Eucl dy) 2 μ ↦
      gx p.1 p.2) (A₀, u A₀) :=
    ((continuous_lpCrossMoment_rec (dy := dy) hμ).comp continuous_snd).const_smul (4 : ℝ)
      |>.continuousAt
  have hd := Optimization.hasGradientAt_sSup_of_isMaxOn
    (Eventually.of_forall hu_max) hu_cont (Eventually.of_forall hφ) hgx_cont
  have heq_neg : (fun A ↦ -ridgeWOT ε A B μ ν) = fun A ↦ sSup ((φ A) '' C) := by
    ext A
    have hval := (ridgeOptMapRaw_spec hμ hν hc₀ A hB).2.2
    rw [Optimization.sSup_image_eq_of_isMaxOn (hu_max A).1 (hu_max A).2]
    dsimp only [φ, u]; linarith
  rw [← heq_neg] at hd
  have hneg := hasGradientAt_neg_of_inner hd (g' := (-4 : ℝ) • lpCrossMoment (u A₀))
    fun v ↦ by
      dsimp only [gx]
      simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
      ring
  simpa only [neg_neg, u] using hneg

/-- Danskin gradient of $A \mapsto \mathsf{W}_{A, B}^\varepsilon(\mu, \nu)$:
$\nabla_A \mathsf{W}_{A, B}^\varepsilon(\mu, \nu) = -4 M_{m_{A, B}}$. -/
theorem hasGradientAt_ridgeWOT_fst {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A₀ : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    HasGradientAt (fun A ↦ ridgeWOT ε A B μ ν)
      ((-4 : ℝ) • lpCrossMoment (ridgeOptMap hμ hν hε A₀ hB)) A₀ := by
  rw [← ridgeOptMapRaw_eq_ridgeOptMap hμ hν hε A₀ hB]
  exact hasGradientAt_ridgeWOT_fst_coercive hμ hν hε A₀ (isRidgeCoercive_of_posSemidef hB ε)

private lemma hasGradientAt_ridgeEnvelope_fst_coercive {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε c₀ : ℝ} (hc₀ : 0 < c₀) (A₀ : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : IsRidgeCoercive B ε c₀) :
    HasGradientAt (fun A ↦ ridgeEnvelope ε μ ν A B)
      ((4 : ℝ) • (A₀ - lpCrossMoment (ridgeOptMapRaw hμ hν ε A₀ B))) A₀ := by
  have hq : HasGradientAt (fun A ↦ (2 : ℝ) * ‖A‖ ^ 2 - ‖B‖ ^ 2) ((4 : ℝ) • A₀) A₀ :=
    hasGradientAt_two_mul_norm_sq_sub_const_of_inner (‖B‖ ^ 2) A₀ ((4 : ℝ) • A₀) fun v ↦ by
      rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
  have hw := hasGradientAt_ridgeWOT_fst_coercive hμ hν hc₀ A₀ hB
  have hsum := hasGradientAt_add_of_inner hq hw
      (g' := (4 : ℝ) • (A₀ - lpCrossMoment (ridgeOptMapRaw hμ hν ε A₀ B))) fun v ↦ by
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, inner_sub_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hrew : (fun A ↦ ridgeEnvelope ε μ ν A B) =
      fun A ↦ ((2 : ℝ) * ‖A‖ ^ 2 - ‖B‖ ^ 2) + ridgeWOT ε A B μ ν :=
    funext fun A ↦ ridgeEnvelope_def ε μ ν A B
  rwa [hrew]

/-- Danskin gradient of $A \mapsto F_\varepsilon(A, B)$:
$\nabla_A F_\varepsilon(A, B) = 4(A - M_{m_{A, B}})$. -/
theorem hasGradientAt_ridgeEnvelope_fst {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A₀ : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    HasGradientAt (fun A ↦ ridgeEnvelope ε μ ν A B)
      ((4 : ℝ) • (A₀ - lpCrossMoment (ridgeOptMap hμ hν hε A₀ hB))) A₀ := by
  rw [← ridgeOptMapRaw_eq_ridgeOptMap hμ hν hε A₀ hB]
  exact hasGradientAt_ridgeEnvelope_fst_coercive hμ hν hε A₀ (isRidgeCoercive_of_posSemidef hB ε)

/-- Danskin gradient of $B \mapsto \mathsf{W}_{A, B}^\varepsilon(\mu, \nu)$:
$\nabla_B \mathsf{W}_{A, B}^\varepsilon(\mu, \nu) = 2 S_{m_{A, B}}$. -/
theorem hasGradientAt_ridgeWOT_snd {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B₀ : Matrix (Fin dy) (Fin dy) ℝ} (hB₀ : B₀.PosSemidef) :
    HasGradientAt (fun B ↦ ridgeWOT ε A B μ ν)
      ((2 : ℝ) • lpSecondMoment (ridgeOptMap hμ hν hε A hB₀)) B₀ := by
  let C := admissibleMapSet μ ν
  let φ : Matrix (Fin dy) (Fin dy) ℝ → Lp (Eucl dy) 2 μ → ℝ :=
    fun B m ↦ -∫ x, ridgeCost ε A B x (m x) ∂μ
  let gx : Matrix (Fin dy) (Fin dy) ℝ → Lp (Eucl dy) 2 μ → Matrix (Fin dy) (Fin dy) ℝ :=
    fun _ m ↦ (-2 : ℝ) • lpSecondMoment m
  let u : Matrix (Fin dy) (Fin dy) ℝ → Lp (Eucl dy) 2 μ :=
    fun B ↦ ridgeOptMapRaw hμ hν ε A B
  have hball_mem : Metric.ball B₀ (ε / 4) ∈ 𝓝 B₀ :=
    Metric.ball_mem_nhds B₀ (by positivity)
  have hcoerc_ball : ∀ B ∈ Metric.ball B₀ (ε / 4), IsRidgeCoercive B ε (ε / 2) := fun B hB ↦
    isRidgeCoercive_ball hB₀ (dist_eq_norm B B₀ ▸ (Metric.mem_ball.mp hB).le)
  have hu_max : ∀ᶠ B in 𝓝 B₀, u B ∈ C ∧ IsMaxOn (φ B) C (u B) := by
    filter_upwards [hball_mem] with B hB
    obtain ⟨hm_mem, hm_min, _⟩ := ridgeOptMapRaw_spec hμ hν (by positivity : 0 < ε / 2) A
      (hcoerc_ball B hB)
    exact ⟨hm_mem, isMaxOn_iff.mpr fun m hm ↦ neg_le_neg (isMinOn_iff.mp hm_min m hm)⟩
  have hu_cont : ContinuousAt u B₀ := by
    have hbound : ∀ᶠ B in 𝓝 B₀, ‖u B - u B₀‖ ≤
        (2 / ε) * Real.sqrt (secondMoment ν) * ‖B - B₀‖ := by
      filter_upwards [hball_mem] with B hB
      have hB_spec := ridgeOptMapRaw_spec hμ hν (by positivity : 0 < ε / 2) A (hcoerc_ball B hB)
      have hB₀_spec := ridgeOptMapRaw_spec hμ hν hε A (isRidgeCoercive_of_posSemidef hB₀ ε)
      have h := norm_minimizer_sub_le_of_coercive hμ hν hε (isRidgeCoercive_of_posSemidef hB₀ ε)
        hB₀_spec.1 hB_spec.1 hB₀_spec.2.1 hB_spec.2.1
      simp only [sub_self, norm_zero, mul_zero, zero_add] at h
      rw [norm_sub_rev B₀ B] at h
      rw [norm_sub_rev]
      exact h.trans_eq (by ring)
    have hrhs : Tendsto (fun B ↦ (2 / ε) * Real.sqrt (secondMoment ν) * ‖B - B₀‖)
        (𝓝 B₀) (𝓝 0) := by
      have h0 : Tendsto (fun B : Matrix (Fin dy) (Fin dy) ℝ ↦ ‖B - B₀‖) (𝓝 B₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      simpa only [mul_zero] using h0.const_mul ((2 / ε) * Real.sqrt (secondMoment ν))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs)
  have hφ : ∀ p : Matrix (Fin dy) (Fin dy) ℝ × Lp (Eucl dy) 2 μ,
      HasGradientAt (fun B ↦ φ B p.2) (gx p.1 p.2) p.1 := fun ⟨B, m⟩ ↦ by
    rw [hasGradientAt_iff_tendsto]
    have hdiff : ∀ B', φ B' m - φ B m - ⟪gx B m, B' - B⟫ = 0 := fun B' ↦ by
      dsimp only [φ, gx]
      rw [integral_ridgeCost_eq_inner_moments hμ ε m A B',
        integral_ridgeCost_eq_inner_moments hμ ε m A B,
        Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_right,
        real_inner_comm B' (lpSecondMoment m), real_inner_comm B (lpSecondMoment m)]
      ring
    simp_rw [hdiff]; simp
  have hgx_cont : ContinuousAt (fun p : Matrix (Fin dy) (Fin dy) ℝ × Lp (Eucl dy) 2 μ ↦
      gx p.1 p.2) (B₀, u B₀) :=
    ((continuous_lpSecondMoment_rec (dy := dy) hμ).comp continuous_snd).const_smul (-2 : ℝ)
      |>.continuousAt
  have hd := Optimization.hasGradientAt_sSup_of_isMaxOn
    hu_max hu_cont (Eventually.of_forall hφ) hgx_cont
  have heq_neg : (fun B ↦ sSup ((φ B) '' C)) =ᶠ[𝓝 B₀] fun B ↦ -ridgeWOT ε A B μ ν := by
    filter_upwards [hball_mem] with B hB
    obtain ⟨hm_mem, hm_min, hm_val⟩ := ridgeOptMapRaw_spec hμ hν (by positivity : 0 < ε / 2) A
      (hcoerc_ball B hB)
    have hmax : IsMaxOn (φ B) C (u B) := isMaxOn_iff.mpr fun m hm ↦
      neg_le_neg (isMinOn_iff.mp hm_min m hm)
    rw [Optimization.sSup_image_eq_of_isMaxOn hm_mem hmax]
    dsimp only [φ, u]; linarith
  have hneg := hasGradientAt_neg_of_inner (hd.congr_of_eventuallyEq heq_neg.symm)
    (g' := (2 : ℝ) • lpSecondMoment (u B₀)) fun v ↦ by
      dsimp only [gx]
      simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
      ring
  rw [← ridgeOptMapRaw_eq_ridgeOptMap hμ hν hε A hB₀]
  simpa only [neg_neg, u] using hneg

/-- Danskin gradient of $B \mapsto F_\varepsilon(A, B)$:
$\nabla_B F_\varepsilon(A, B) = 2(S_{m_{A, B}} - B)$. -/
theorem hasGradientAt_ridgeEnvelope_snd {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B₀ : Matrix (Fin dy) (Fin dy) ℝ} (hB₀ : B₀.PosSemidef) :
    HasGradientAt (fun B ↦ ridgeEnvelope ε μ ν A B)
      ((2 : ℝ) • (lpSecondMoment (ridgeOptMap hμ hν hε A hB₀) - B₀)) B₀ := by
  have hq : HasGradientAt (fun B : Matrix (Fin dy) (Fin dy) ℝ ↦ 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2)
      ((-2 : ℝ) • B₀) B₀ :=
    hasGradientAt_const_sub_norm_sq_of_inner (2 * ‖A‖ ^ 2) B₀ ((-2 : ℝ) • B₀) fun v ↦ by
      rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]
  have hw := hasGradientAt_ridgeWOT_snd hμ hν hε A hB₀
  have hsum := hasGradientAt_add_of_inner hq hw
      (g' := (2 : ℝ) • (lpSecondMoment (ridgeOptMap hμ hν hε A hB₀) - B₀)) fun v ↦ by
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, inner_sub_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hrew : (fun B ↦ ridgeEnvelope ε μ ν A B) =
      fun B ↦ (2 * ‖A‖ ^ 2 - ‖B‖ ^ 2) + ridgeWOT ε A B μ ν :=
    funext fun B ↦ ridgeEnvelope_def ε μ ν A B
  rwa [hrew]

/-- Danskin gradient of the outer envelope $g_\varepsilon(A) = \max_{B \in \mathcal{B}_2(\nu)}
F_\varepsilon(A, B)$: $\nabla g_\varepsilon(A) = 4(A - M_{m_{A, B^\star(A)}})$. -/
theorem hasGradientAt_ridgeOuterMax {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A₀ : Matrix (Fin dx) (Fin dy) ℝ) :
    let BStar := ridgeOuterOptB hμ hν hε A₀
    ∀ hBStar : BStar.PosSemidef,
      HasGradientAt (ridgeOuterMax ε μ ν)
        ((4 : ℝ) • (A₀ - lpCrossMoment (ridgeOptMap hμ hν hε A₀ hBStar))) A₀ := by
  intro BStar hBStar
  let u : Matrix (Fin dx) (Fin dy) ℝ → Matrix (Fin dy) (Fin dy) ℝ :=
    ridgeOuterOptB hμ hν hε
  let φ : Matrix (Fin dx) (Fin dy) ℝ → Matrix (Fin dy) (Fin dy) ℝ → ℝ :=
    fun A B ↦ ridgeEnvelope ε μ ν A B
  have hu_max : ∀ A, u A ∈ outerBallB ν ∧ IsMaxOn (φ A) (outerBallB ν) (u A) := fun A ↦
    ⟨(ridgeOuterOptB_spec hμ hν hε A).1, (ridgeOuterOptB_spec hμ hν hε A).2.1⟩
  have hconc : ∀ A, StrongConcaveOn (outerBallB ν) 2 (φ A) := fun A ↦
    (strongConcaveOn_ridgeEnvelope_snd hμ hν hε A).1
  have hu_cont : ContinuousAt u A₀ := by
    let B₀ := u A₀
    let R : ℝ := 4 * Real.sqrt (secondMoment μ * secondMoment ν)
    have hR_nn : 0 ≤ R := by positivity
    have hbound : ∀ A : Matrix (Fin dx) (Fin dy) ℝ, ‖u A - u A₀‖ ≤ Real.sqrt (R * ‖A - A₀‖) := by
      intro A
      let B := u A
      have hB_mem : B ∈ outerBallB ν := (hu_max A).1
      have hB₀_mem : B₀ ∈ outerBallB ν := (hu_max A₀).1
      have h1 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
        (hconc A₀) (hu_max A₀).2 hB₀_mem hB_mem
      have h2 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
        (hconc A) (hu_max A).2 hB_mem hB₀_mem
      rw [norm_sub_rev B₀ B] at h2
      have hB_psd : B.PosSemidef := (mem_outerBallB_iff.mp hB_mem).1
      have hlip_B := abs_le.mp (ridgeWOT_lipschitz hμ hν hε A A₀ hB_psd hB_psd)
      have hlip_B₀ := abs_le.mp (ridgeWOT_lipschitz hμ hν hε A A₀ hBStar hBStar)
      simp only [sub_self, norm_zero, mul_zero, add_zero] at hlip_B hlip_B₀
      have hdiff_env : (φ A B - φ A₀ B) - (φ A B₀ - φ A₀ B₀) ≤ 2 * R * ‖A - A₀‖ := by
        have hrew : (φ A B - φ A₀ B) - (φ A B₀ - φ A₀ B₀) =
            (ridgeWOT ε A B μ ν - ridgeWOT ε A₀ B μ ν) -
              (ridgeWOT ε A B₀ μ ν - ridgeWOT ε A₀ B₀ μ ν) := by
          simp only [φ, ridgeEnvelope_def]; ring
        rw [hrew]
        dsimp only [R]
        linarith [hlip_B.2, hlip_B₀.1]
      have hsq_le : ‖u A - u A₀‖ ^ 2 ≤ R * ‖A - A₀‖ := by
        change ‖B - B₀‖ ^ 2 ≤ R * ‖A - A₀‖
        linarith
      exact (Real.sqrt_sq (norm_nonneg (u A - u A₀))).symm ▸ Real.sqrt_le_sqrt hsq_le
    have hrhs : Tendsto (fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ Real.sqrt (R * ‖A - A₀‖))
        (𝓝 A₀) (𝓝 0) := by
      have h0 : Tendsto (fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ ‖A - A₀‖) (𝓝 A₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      simpa only [mul_zero, Real.sqrt_zero] using (h0.const_mul R).sqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)
        hrhs)
  let gx : Matrix (Fin dx) (Fin dy) ℝ → Matrix (Fin dy) (Fin dy) ℝ →
      Matrix (Fin dx) (Fin dy) ℝ :=
    fun A B ↦ (4 : ℝ) • (A - lpCrossMoment (ridgeOptMapRaw hμ hν ε A B))
  have hnhds : (Set.univ : Set (Matrix (Fin dx) (Fin dy) ℝ)) ×ˢ Metric.ball BStar (ε / 4) ∈
      𝓝 (A₀, u A₀) :=
    IsOpen.mem_nhds (isOpen_univ.prod Metric.isOpen_ball)
      ⟨trivial, Metric.mem_ball_self (by positivity)⟩
  have hφ_ev : ∀ᶠ p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ in 𝓝 (A₀, u A₀),
      HasGradientAt (fun A ↦ φ A p.2) (gx p.1 p.2) p.1 := by
    filter_upwards [hnhds] with p hp
    have hBp : IsRidgeCoercive p.2 ε (ε / 2) :=
      isRidgeCoercive_ball hBStar (dist_eq_norm p.2 BStar ▸ (Metric.mem_ball.mp hp.2).le)
    exact hasGradientAt_ridgeEnvelope_fst_coercive hμ hν (by positivity : 0 < ε / 2) p.1 hBp
  have hm_cont_prod : ContinuousAt
      (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
        ridgeOptMapRaw hμ hν ε p.1 p.2) (A₀, u A₀) := by
    let C₀ : ℝ := (2 / ε) * Real.sqrt (maxEigenvalue (secondMomentMatrix μ))
    let C₁ : ℝ := (2 / ε) * Real.sqrt (secondMoment ν)
    have hbound : ∀ᶠ p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ in 𝓝 (A₀, u A₀),
        ‖ridgeOptMapRaw hμ hν ε p.1 p.2 - ridgeOptMapRaw hμ hν ε A₀ BStar‖ ≤
          C₀ * ‖p.1 - A₀‖ + C₁ * ‖p.2 - BStar‖ := by
      filter_upwards [hnhds] with p hp
      have hBp : IsRidgeCoercive p.2 ε (ε / 2) :=
        isRidgeCoercive_ball hBStar (dist_eq_norm p.2 BStar ▸ (Metric.mem_ball.mp hp.2).le)
      have hp_spec := ridgeOptMapRaw_spec hμ hν (by positivity : 0 < ε / 2) p.1 hBp
      have h₀_spec := ridgeOptMapRaw_spec hμ hν hε A₀ (isRidgeCoercive_of_posSemidef hBStar ε)
      have h := norm_minimizer_sub_le_of_coercive hμ hν hε
        (isRidgeCoercive_of_posSemidef hBStar ε) h₀_spec.1 hp_spec.1 h₀_spec.2.1 hp_spec.2.1
      rw [norm_sub_rev, norm_sub_rev A₀ p.1, norm_sub_rev BStar p.2] at h
      exact h.trans_eq (by dsimp only [C₀, C₁]; ring)
    have hrhs : Tendsto (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
        C₀ * ‖p.1 - A₀‖ + C₁ * ‖p.2 - BStar‖) (𝓝 (A₀, u A₀)) (𝓝 0) := by
      have ht1 : Tendsto (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
          ‖p.1 - A₀‖) (𝓝 (A₀, u A₀)) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id).comp continuous_fst.continuousAt
      have ht2 : Tendsto (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
          ‖p.2 - BStar‖) (𝓝 (A₀, u A₀)) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id).comp continuous_snd.continuousAt
      simpa only [mul_zero, add_zero] using (ht1.const_mul C₀).add (ht2.const_mul C₁)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs)
  have hgx_cont : ContinuousAt
      (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦ gx p.1 p.2)
      (A₀, u A₀) :=
    ((continuous_fst.continuousAt.sub
      ((continuous_lpCrossMoment_rec (dy := dy) hμ).continuousAt.comp hm_cont_prod)).const_smul
      (4 : ℝ))
  have hd := Optimization.hasGradientAt_sSup_of_isMaxOn
    (Eventually.of_forall hu_max) hu_cont hφ_ev hgx_cont
  have heq : ridgeOuterMax ε μ ν = fun A ↦ sSup ((φ A) '' outerBallB ν) :=
    funext fun A ↦ ridgeOuterMax_def ε μ ν A
  rw [heq]
  dsimp only [gx, u] at hd
  rwa [ridgeOptMapRaw_eq_ridgeOptMap hμ hν hε A₀ hBStar] at hd

/-! ### Section 10: Compatibility, martingale kernel reconstruction, and gluing -/

private lemma ridgeOuterMax_eq_wigwRidgeSq_sub_of_isMinOn {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) {AStar : Matrix (Fin dx) (Fin dy) ℝ} (hA : AStar ∈ outerBallA μ ν)
    (hmin : IsMinOn (ridgeOuterMax ε μ ν) (outerBallA μ ν) AStar) :
    ridgeOuterMax ε μ ν AStar = wigwRidgeSq ε μ ν - ‖secondMomentMatrix μ‖ ^ 2 := by
  have henv := (ridge_wigw_envelope hμ hν hε).2.2.1
  have himg : (fun A ↦ ridgeOuterMax ε μ ν A) '' outerBallA μ ν =
      (fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) '' outerBallA μ ν := by
    simp_rw [ridgeOuterMax_def]
  have hsInf : sInf ((ridgeOuterMax ε μ ν) '' outerBallA μ ν) = ridgeOuterMax ε μ ν AStar := by
    refine le_antisymm (csInf_le ⟨ridgeOuterMax ε μ ν AStar, ?_⟩ ⟨AStar, hA, rfl⟩)
      (le_csInf ⟨_, AStar, hA, rfl⟩ ?_)
    · rintro _ ⟨A, hA', rfl⟩; exact isMinOn_iff.mp hmin A hA'
    · rintro _ ⟨A, hA', rfl⟩; exact isMinOn_iff.mp hmin A hA'
  rw [henv, ← himg, hsInf]

private lemma inner_sub_nonpos_of_isMaxOn_frob {m n : ℕ} {C : Set (Matrix (Fin m) (Fin n) ℝ)}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hC : Convex ℝ C) {u : Matrix (Fin m) (Fin n) ℝ}
    (hmax : IsMaxOn f C u) (hu : u ∈ C) {v : Matrix (Fin m) (Fin n) ℝ} (hv : v ∈ C)
    {g : Matrix (Fin m) (Fin n) ℝ} (hg : HasGradientAt f g u) :
    ⟪g, v - u⟫ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hne : v - u ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hne
  let w : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (1 - t) • u + t • v
  have hw_sub : ∀ t : ℝ, w t - u = t • (v - u) := fun t ↦ by
    ext i j
    simp only [w, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hw_tend : Tendsto w (𝓝[>] (0 : ℝ))
      (@nhds _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace u) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlim0 : Tendsto (fun t : ℝ ↦ |t| * ‖v - u‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| * ‖v - u‖) (𝓝 (0 : ℝ)) (𝓝 (|0| * ‖v - u‖)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa only [abs_zero, zero_mul] using h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim0 (Metric.ball_mem_nhds 0 hδ)] with t ht
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg (v - u)))] at ht
    simpa only [dist_eq_norm, hw_sub t, norm_smul, Real.norm_eq_abs] using ht
  have hlim : Tendsto (fun t : ℝ ↦ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hasGradientAt_iff_tendsto.mp hg).comp hw_tend
  let c : ℝ := ⟪g, v - u⟫ / ‖v - u‖
  have hc_pos : 0 < c := div_pos hpos hnorm_pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c ≤ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hw_mem : w t ∈ C := hC hu hv (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hf_le : f (w t) ≤ f u := isMaxOn_iff.mp hmax (w t) hw_mem
    have hinner : ⟪g, w t - u⟫ = t * ⟪g, v - u⟫ := by
      simp only [hw_sub t, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff_neg : f (w t) - f u - ⟪g, w t - u⟫ ≤ -(t * ⟪g, v - u⟫) := by linarith
    have habs_ge : t * ⟪g, v - u⟫ ≤ ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
      rw [Real.norm_eq_abs]
      exact le_trans (by linarith) (neg_le_abs _)
    have hnorm_t : ‖w t - u‖ = t * ‖v - u‖ := by
      rw [hw_sub t, norm_smul, Real.norm_of_nonneg ht.1.le]
    have ht_pos : 0 < t := ht.1
    calc c = (t * ‖v - u‖)⁻¹ * (t * ⟪g, v - u⟫) := by
          dsimp only [c]; field_simp [ht_pos.ne', hnorm_pos.ne']
      _ ≤ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
          rw [hnorm_t]
          exact mul_le_mul_of_nonneg_left habs_ge (inv_nonneg.mpr (by positivity))
  have hc_le_zero : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  linarith

private lemma setIntegral_condMeanMap_eq_coupling_rec {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) {s : Set (Eucl dx)} (hs : MeasurableSet s) :
    Integrable (fun q : Eucl dx × Eucl dy ↦ s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2) π ∧
      (∫ x in s, condMeanMap π x ∂μ) =
        ∫ q, s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2 ∂π := by
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let φ : Eucl dx × Eucl dy → Eucl dy := fun q ↦ s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2
  have hφ_meas : Measurable φ :=
    (((measurable_const (a := (1 : ℝ))).indicator hs).comp measurable_fst).smul measurable_snd
  have hsnd_int : Integrable (Prod.snd : Eucl dx × Eucl dy → Eucl dy) π :=
    hπ.integrable_comp_snd (hasFiniteFirstMoment_of_memLp_two hν).integrable_id
  have hφ_int : Integrable φ π :=
    hsnd_int.norm.mono' hφ_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      dsimp only [φ, Function.comp_apply]; by_cases hq : q.1 ∈ s <;> simp [hq])
  refine ⟨hφ_int, ?_⟩
  have hφ_cp : Integrable φ (μ ⊗ₘ π.condKernel) := by rwa [hπ.compProd_condKernel]
  have hcomp := Measure.integral_compProd hφ_cp
  rw [hπ.compProd_condKernel] at hcomp
  rw [hcomp, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [φ]; by_cases hx : x ∈ s <;> simp [hx, condMeanMap_apply]

/-- Compatibility, martingale reconstruction, and gluing:
for $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$, $\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$, and
$\varepsilon > 0$:
(i) the nested outer problem has an optimizer $A^\star \in \mathcal{A}_2(\mu, \nu)$ and unique
inner maximizer $B^\star = B^\star(A^\star) \in \mathcal{B}_2(\nu)$, and the fixed-matrix block
$\mathsf{W}_{A^\star, B^\star}^\varepsilon(\mu, \nu)$ admits an optimal coupling
$\pi^\star \in \Pi(\mu, \nu)$;
(ii) for every such optimal coupling $\pi^\star$ with conditional mean
$m^\star = m_{\pi^\star}$, compatibility holds ($A^\star = M_{m^\star}$ and
$B^\star = S_{m^\star}$);
(iii) $m^\star$ is admissible and solves the ridge map primal;
(iv) $\kappa^\star(dy \mid z) = \mathcal{L}_{\pi^\star}(Y \in dy \mid m^\star(X) = z)$ is a
martingale Markov kernel from $(m^\star)_\# \mu$ to $\nu$; and
(v) the glued coupling $\widehat{\pi}^\star(dx, dy) = \mu(dx) \kappa^\star(dy \mid m^\star(x))$
belongs to $\Pi(\mu, \nu)$, preserves $m^\star$ a.e., and solves the ridge coupling primal
alongside $\pi^\star$. -/
theorem prop_reconstruction {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ AStar ∈ outerBallA μ ν,
      IsMinOn (ridgeOuterMax ε μ ν) (outerBallA μ ν) AStar ∧
      let BStar := ridgeOuterOptB hμ hν hε AStar
      BStar ∈ outerBallB ν ∧
      IsMaxOn (fun B ↦ ridgeEnvelope ε μ ν AStar B) (outerBallB ν) BStar ∧
      ridgeOuterMax ε μ ν AStar = ridgeEnvelope ε μ ν AStar BStar ∧
      (∀ B ∈ outerBallB ν,
        IsMaxOn (fun B' ↦ ridgeEnvelope ε μ ν AStar B') (outerBallB ν) B → B = BStar) ∧
      (∃ πStar : Measure (Eucl dx × Eucl dy),
        TauCeti.IsCoupling πStar μ ν ∧
        (∫ x, ridgeCost ε AStar BStar x (condMeanMap πStar x) ∂μ) =
          ridgeWOT ε AStar BStar μ ν) ∧
      ∀ (πStar : Measure (Eucl dx × Eucl dy)) (hπStar : TauCeti.IsCoupling πStar μ ν),
        (∫ x, ridgeCost ε AStar BStar x (condMeanMap πStar x) ∂μ) =
          ridgeWOT ε AStar BStar μ ν →
        let mStar : Eucl dx → Eucl dy := condMeanMap πStar
        let hmStar_meas : Measurable mStar :=
          (isAdmissibleMeanMap_iff.mp (condMeanMap_memLp_and_convexOrder hν hπStar).1).1
        let ρStar : Measure (Eucl dy × Eucl dy) := πStar.map fun q ↦ (mStar q.1, q.2)
        let κStar : Kernel (Eucl dy) (Eucl dy) :=
          have : IsFiniteMeasure πStar := hπStar.isFiniteMeasure
          ρStar.condKernel
        let πHatStar : Measure (Eucl dx × Eucl dy) := μ ⊗ₘ κStar.comap mStar hmStar_meas
        AStar = mapCrossMoment μ mStar ∧
        BStar = mapSecondMoment μ mStar ∧
        IsAdmissibleMeanMap μ ν mStar ∧
        wigwMapObj μ mStar + ε * ∫ x, ‖mStar x‖ ^ 2 ∂μ = wigwRidgeSq ε μ ν ∧
        IsMinOn (fun m : Eucl dx → Eucl dy ↦ wigwMapObj μ m + ε * ∫ x, ‖m x‖ ^ 2 ∂μ)
          { m | IsAdmissibleMeanMap μ ν m } mStar ∧
        IsMarkovKernel κStar ∧
        TauCeti.IsCoupling ρStar (μ.map mStar) ν ∧
        κStar ∘ₘ (μ.map mStar) = ν ∧
        (∀ᵐ z ∂(μ.map mStar), ∫ y, y ∂(κStar z) = z) ∧
        TauCeti.IsCoupling πHatStar μ ν ∧
        condMeanMap πHatStar =ᵐ[μ] mStar ∧
        (wigwMapObj μ (condMeanMap πHatStar) +
          ε * ∫ x, ‖condMeanMap πHatStar x‖ ^ 2 ∂μ = wigwRidgeSq ε μ ν) ∧
        IsMinOn (fun π : Measure (Eucl dx × Eucl dy) ↦
            wigwMapObj μ (condMeanMap π) + ε * ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ)
          { π | TauCeti.IsCoupling π μ ν } πHatStar ∧
        IsMinOn (fun π : Measure (Eucl dx × Eucl dy) ↦
            wigwMapObj μ (condMeanMap π) + ε * ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ)
          { π | TauCeti.IsCoupling π μ ν } πStar := by
  obtain ⟨AStar, hAStar_mem, hAStar_min⟩ := exists_ridgeOuterMax_minimizer hμ hν hε
  let BStar := ridgeOuterOptB hμ hν hε AStar
  obtain ⟨hBStar_mem, hBStar_max, hBStar_val, hBStar_uniq⟩ := ridgeOuterOptB_spec hμ hν hε AStar
  have hBStar_psd : BStar.PosSemidef := (mem_outerBallB_iff.mp hBStar_mem).1
  obtain ⟨πStar₀, hπStar₀, hπStar₀_val⟩ := (ridge_wot_duality hμ hν hε AStar hBStar_psd).1
  refine ⟨AStar, hAStar_mem, hAStar_min, hBStar_mem, hBStar_max, hBStar_val, hBStar_uniq,
    ⟨πStar₀, hπStar₀, hπStar₀_val⟩, ?_⟩
  intro πStar hπStar hπStar_val mStar hmStar_meas ρStar κStar πHatStar
  let mOpt := ridgeOptMap hμ hν hε AStar hBStar_psd
  obtain ⟨hmOpt_mem, _, hmOpt_val, _⟩ := ridgeOptMap_spec hμ hν hε AStar hBStar_psd
  have hm_ae_opt : mStar =ᵐ[μ] (mOpt : Eucl dx → Eucl dy) :=
    (ridge_wot_duality hμ hν hε AStar hBStar_psd).2.2.1 mOpt hmOpt_mem hmOpt_val πStar hπStar
      hπStar_val
  have hM_eq : mapCrossMoment μ mStar = lpCrossMoment mOpt := by
    rw [lpCrossMoment_def]; exact mapCrossMoment_congr_ae hm_ae_opt
  have hS_eq : mapSecondMoment μ mStar = lpSecondMoment mOpt := by
    rw [lpSecondMoment_def]; exact mapSecondMoment_congr_ae hm_ae_opt
  have hgradB := hasGradientAt_ridgeEnvelope_snd hμ hν hε AStar hBStar_psd
  have hviB := inner_sub_nonpos_of_isMaxOn_frob (convex_outerBallB ν)
    hBStar_max hBStar_mem (lpSecondMoment_mem_outerBallB hν hmOpt_mem) hgradB
  have hBStar_opt : BStar = lpSecondMoment mOpt := by
    have hnorm_le : 2 * ‖lpSecondMoment mOpt - BStar‖ ^ 2 ≤ 0 := by
      have h1 : ⟪(2 : ℝ) • (lpSecondMoment mOpt - BStar), lpSecondMoment mOpt - BStar⟫ =
          2 * ‖lpSecondMoment mOpt - BStar‖ ^ 2 := by
        rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq]
      linarith
    have hzero : ‖lpSecondMoment mOpt - BStar‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  have hgradA : HasGradientAt (fun A ↦ -ridgeOuterMax ε μ ν A)
      ((-4 : ℝ) • (AStar - lpCrossMoment mOpt)) AStar :=
    hasGradientAt_neg_of_inner (hasGradientAt_ridgeOuterMax hμ hν hε AStar hBStar_psd) fun v ↦ by
      simp only [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]; ring
  have hAStar_max : IsMaxOn (fun A ↦ -ridgeOuterMax ε μ ν A) (outerBallA μ ν) AStar :=
    isMaxOn_iff.mpr fun A hA ↦ neg_le_neg (isMinOn_iff.mp hAStar_min A hA)
  have hviA := inner_sub_nonpos_of_isMaxOn_frob (convex_outerBallA μ ν)
    hAStar_max hAStar_mem (lpCrossMoment_mem_outerBallA hμ hν hmOpt_mem) hgradA
  have hAStar_opt : AStar = lpCrossMoment mOpt := by
    have hnorm_le : 4 * ‖AStar - lpCrossMoment mOpt‖ ^ 2 ≤ 0 := by
      have hrew : ⟪(-4 : ℝ) • (AStar - lpCrossMoment mOpt), lpCrossMoment mOpt - AStar⟫ =
          4 * ‖AStar - lpCrossMoment mOpt‖ ^ 2 := by
        rw [show lpCrossMoment mOpt - AStar = -(AStar - lpCrossMoment mOpt) by abel,
          inner_neg_right, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_self_eq_norm_sq]; ring
      linarith
    have hzero : ‖AStar - lpCrossMoment mOpt‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hcompatA : AStar = mapCrossMoment μ mStar := hAStar_opt.trans hM_eq.symm
  have hcompatB : BStar = mapSecondMoment μ mStar := hBStar_opt.trans hS_eq.symm
  have hmStar_adm : IsAdmissibleMeanMap μ ν mStar :=
    (condMeanMap_memLp_and_convexOrder hν hπStar).1
  have hval_env : ridgeEnvelope ε μ ν AStar BStar =
      ‖lpSecondMoment mOpt‖ ^ 2 - 2 * ‖lpCrossMoment mOpt‖ ^ 2 + ε * ‖mOpt‖ ^ 2 := by
    rw [ridgeEnvelope_def, ← hmOpt_val, ← ridgeMapMatrixFunc_def,
      ridgeMapMatrixFunc_eq_moment_inner hμ ε mOpt AStar BStar, hAStar_opt, hBStar_opt,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have houter_val := ridgeOuterMax_eq_wigwRidgeSq_sub_of_isMinOn hμ hν hε hAStar_mem hAStar_min
  have hmOpt_val_primal : wigwLpObj mOpt + ε * ‖mOpt‖ ^ 2 = wigwRidgeSq ε μ ν := by
    rw [wigwLpObj_eq_moment_norms hμ mOpt]; linarith
  have hmStar_val_primal : wigwMapObj μ mStar + ε * ∫ x, ‖mStar x‖ ^ 2 ∂μ = wigwRidgeSq ε μ ν := by
    have hnorm_m : ‖mOpt‖ ^ 2 = ∫ x, ‖mStar x‖ ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral_rec mOpt]
      exact integral_congr_ae (hm_ae_opt.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have hw_m : wigwLpObj mOpt = wigwMapObj μ mStar := by
      rw [wigwLpObj_def, wigwMapObj_def, wigwMapObj_def]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm_ae_opt,
        Measure.quasiMeasurePreserving_snd.ae hm_ae_opt] with p hp1 hp2
      rw [hp1, hp2]
    rw [← hw_m, ← hnorm_m, hmOpt_val_primal]
  have hmStar_min_adm :
      IsMinOn (fun m : Eucl dx → Eucl dy ↦ wigwMapObj μ m + ε * ∫ x, ‖m x‖ ^ 2 ∂μ)
        { m | IsAdmissibleMeanMap μ ν m } mStar := by
    refine isMinOn_iff.mpr fun m hm ↦ ?_
    rw [hmStar_val_primal, wigwRidgeSq_eq_sInf_isAdmissibleMeanMap hν ε]
    refine csInf_le ⟨0, ?_⟩ ⟨m, hm, rfl⟩
    rintro _ ⟨m', _, rfl⟩; dsimp only; rw [wigwMapObj_def]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hε.le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hρStar : TauCeti.IsCoupling ρStar (μ.map mStar) ν := by
    have h := hπStar.map hmStar_meas measurable_id
    rw [Measure.map_id] at h
    exact h
  let _ : IsProbabilityMeasure πStar := hπStar.isProbabilityMeasure
  let _ : IsProbabilityMeasure (μ.map mStar) :=
    (Measure.isProbabilityMeasure_map_iff hmStar_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ρStar := hρStar.isProbabilityMeasure
  have hκStar_mk : IsMarkovKernel κStar := inferInstance
  have hκStar_comp : κStar ∘ₘ (μ.map mStar) = ν := by
    ext s hs
    have h1 := hρStar.compProd_condKernel
    have h2 : (κStar ∘ₘ (μ.map mStar)) s = ((μ.map mStar) ⊗ₘ κStar) (Set.univ ×ˢ s) := by
      rw [Measure.bind_apply hs κStar.aemeasurable,
        Measure.compProd_apply (MeasurableSet.univ.prod hs)]
      refine lintegral_congr fun z ↦ ?_; congr 1; ext y; simp
    rw [h2, h1]; exact hρStar.measure_univ_prod hs
  have hκStar_bary : ∀ᵐ z ∂(μ.map mStar), ∫ y, y ∂(κStar z) = z := by
    have hm_lp_star : MemLp mStar 2 μ :=
      (isAdmissibleMeanMap_iff.mp (condMeanMap_memLp_and_convexOrder hν hπStar).1).2.1
    have hid_lp : MemLp (id : Eucl dy → Eucl dy) 2 (μ.map mStar) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hmStar_meas.aemeasurable).mpr hm_lp_star
    have hid_int : Integrable (id : Eucl dy → Eucl dy) (μ.map mStar) :=
      hid_lp.integrable one_le_two
    have hcond_lp :=
      (isAdmissibleMeanMap_iff.mp (condMeanMap_memLp_and_convexOrder hν hρStar).1).2.1
    have hcond_int : Integrable (condMeanMap ρStar) (μ.map mStar) :=
      hcond_lp.integrable one_le_two
    have hae_cond : condMeanMap ρStar =ᵐ[μ.map mStar] id := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ ↦ hcond_int.integrableOn) (fun s _ _ ↦ hid_int.integrableOn)
        fun B hB _ ↦ ?_
      have hset_ρ := (setIntegral_condMeanMap_eq_coupling_rec hν hρStar hB).2
      have hset_π := (setIntegral_condMeanMap_eq_coupling_rec hν hπStar
        (hmStar_meas hB)).2
      have hmap_ind : (∫ q, B.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2 ∂ρStar) =
          ∫ q, B.indicator (fun _ ↦ (1 : ℝ)) (mStar q.1) • q.2 ∂πStar := by
        have hmeas_ind : AEStronglyMeasurable
            (fun q : Eucl dy × Eucl dy ↦ B.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2) ρStar :=
          ((((measurable_const (a := (1 : ℝ))).indicator hB).comp
            measurable_fst).smul measurable_snd).aestronglyMeasurable
        exact integral_map (hmStar_meas.comp measurable_fst |>.prodMk measurable_snd).aemeasurable
          hmeas_ind
      have hind_pre : (fun q : Eucl dx × Eucl dy ↦
            B.indicator (fun _ ↦ (1 : ℝ)) (mStar q.1) • q.2) =
          fun q ↦ (mStar ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2 := by
        ext q; by_cases hq : mStar q.1 ∈ B <;> simp [hq]
      have hid_map : (∫ x in mStar ⁻¹' B, mStar x ∂μ) = ∫ z in B, id z ∂(μ.map mStar) := by
        rw [← integral_indicator (hmStar_meas hB), ← integral_indicator hB]
        have hmeas_b : AEStronglyMeasurable (B.indicator (id : Eucl dy → Eucl dy)) (μ.map mStar) :=
          (measurable_id.indicator hB).aestronglyMeasurable
        rw [integral_map hmStar_meas.aemeasurable hmeas_b]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : mStar x ∈ B <;> simp [hx]
      rw [hset_ρ, hmap_ind, hind_pre, ← hset_π]; exact hid_map
    exact hae_cond.mono fun z hz ↦ (condMeanMap_apply ρStar z).symm.trans hz
  have hπHatStar : TauCeti.IsCoupling πHatStar μ ν := by
    refine (TauCeti.isCoupling_compProd_iff μ (κStar.comap mStar hmStar_meas)).2 ?_
    rw [← hκStar_comp]; ext s hs
    rw [Measure.bind_apply hs (κStar.comap mStar hmStar_meas).aemeasurable,
      Measure.bind_apply hs κStar.aemeasurable,
      lintegral_map (Kernel.measurable_coe κStar hs) hmStar_meas]; rfl
  let _ : IsFiniteMeasure πHatStar := hπHatStar.isFiniteMeasure
  have hbary_μ : ∀ᵐ x ∂μ, ∫ y, y ∂(κStar (mStar x)) = mStar x :=
    ae_of_ae_map hmStar_meas.aemeasurable hκStar_bary
  have hcond_πHat : condMeanMap πHatStar =ᵐ[μ] mStar := by
    filter_upwards [(hπHatStar.ae_eq_condKernel_iff_compProd_eq
        (κStar.comap mStar hmStar_meas)).2 rfl, hbary_μ] with x hx_cond hx_bary
    rw [condMeanMap_apply, ← hx_cond, Kernel.comap_apply, hx_bary]
  have hπHat_val : wigwMapObj μ (condMeanMap πHatStar) +
      ε * ∫ x, ‖condMeanMap πHatStar x‖ ^ 2 ∂μ = wigwRidgeSq ε μ ν := by
    have hw : wigwMapObj μ (condMeanMap πHatStar) = wigwMapObj μ mStar := by
      rw [wigwMapObj_def, wigwMapObj_def]; refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcond_πHat,
        Measure.quasiMeasurePreserving_snd.ae hcond_πHat] with p hp1 hp2; rw [hp1, hp2]
    have hnorm : ∫ x, ‖condMeanMap πHatStar x‖ ^ 2 ∂μ = ∫ x, ‖mStar x‖ ^ 2 ∂μ :=
      integral_congr_ae (hcond_πHat.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hw, hnorm, hmStar_val_primal]
  have hmin_cpl : ∀ {π₀ : Measure (Eucl dx × Eucl dy)},
      (wigwMapObj μ (condMeanMap π₀) + ε * ∫ x, ‖condMeanMap π₀ x‖ ^ 2 ∂μ =
        wigwRidgeSq ε μ ν) →
      IsMinOn (fun π : Measure (Eucl dx × Eucl dy) ↦
          wigwMapObj μ (condMeanMap π) + ε * ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ)
        { π | TauCeti.IsCoupling π μ ν } π₀ := fun hval ↦ by
    refine isMinOn_iff.mpr fun π hπ ↦ ?_
    rw [hval, wigwRidgeSq_def]; refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
    rintro _ ⟨π', _, rfl⟩; dsimp only; rw [wigwMapObj_def]
    exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg hε.le (integral_nonneg fun _ ↦ sq_nonneg _))
  exact ⟨hcompatA, hcompatB, hmStar_adm, hmStar_val_primal, hmStar_min_adm,
    hκStar_mk, hρStar, hκStar_comp, hκStar_bary, hπHatStar, hcond_πHat, hπHat_val,
    hmin_cpl hπHat_val, hmin_cpl hmStar_val_primal⟩

end Papers.arxiv_2608_25145

end

