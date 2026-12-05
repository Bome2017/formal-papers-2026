module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.DeBruijn
public import Papers.arxiv_2601_12944.MeasureHeatFlow

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Sharp Heat-Flow Hessian Identities and Functional Inequalities

Dimension-free sharp functional inequalities and Bochner-type Hessian identities along the
transformed heat flow $u_t = \phi_t^{1/(1+\delta)}$ from Section 4 of Lukang Sun,
*Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat Flow* (`arXiv:2601.12944v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), both for
$-1 < \delta \le 1$ and for arbitrary $\delta > -1$ under $u_{2t}^2 \in L^1(E)$:
- Generalized $L^2$ Sobolev and Bochner-term integrability;
- Proposition 2: $\int \|\nabla^2 u\|^2 = \int (\Delta u)^2$
  (`\eqref{eq:hessian-laplace}`), $A = B - 2T$ (`\eqref{eq:A-B-T}`),
  $D + A = \int \|\nabla^2 u - \frac{\nabla u \otimes \nabla u}{u}\|^2 =
  \int u^2 \|\nabla^2 \log u\|^2 \ge 0$ (`\eqref{eq:lower-square-identity}`), and $A \ge -D$
  (`\eqref{eq:lower-Cl-one}`);
- Proposition 3: exact sum-of-squares identity for $3D - A$
  (`\eqref{eq:Cu3-exact-SOS}`), sharp bound $A \le 3D$ (`\eqref{eq:A-upper-three-D}`), and 1D
  identity $3A = B$ (`\eqref{eq:one-dimensional-3A-B}`);
- Lemma 5 (`\eqref{eq:grad-four-upper-nine-D}`):
  $\int \|\nabla u\|^4 / u^2 \le 9 \int (\Delta u)^2$.

## Main declarations

- `integrable_norm_iteratedFDeriv_transformedDensity_sq`,
  `integrable_transformedDensity_bochner_terms_of_integrable`,
  `integrable_hessianFrobNormSq_transformedDensity_of_integrable`,
  `integrable_hessian_grad_grad_div_transformedDensity_of_integrable`.
- `integral_hessianFrobNormSq_transformedDensity_eq_of_integrable`,
  `integral_hessianFrobNormSq_transformedDensity_eq` (`\eqref{eq:hessian-laplace}`).
- `integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable`,
  `integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul` (`\eqref{eq:A-B-T}`).
- `integral_hessian_sub_gradOuter_eq_of_integrable`, `integral_hessian_sub_gradOuter_eq`
  (`\eqref{eq:lower-square-identity}`).
- `neg_integral_laplacian_sq_le_integral_laplacian_mul_norm_grad_sq_div_of_integrable`,
  `neg_integral_laplacian_sq_le_integral_laplacian_mul_norm_grad_sq_div`
  (`\eqref{eq:lower-Cl-one}`).
- `three_mul_integral_laplacian_sq_sub_eq_sos_of_integrable`,
  `three_mul_integral_laplacian_sq_sub_eq_sos` (`\eqref{eq:Cu3-exact-SOS}`).
- `integral_laplacian_mul_norm_grad_sq_div_le_of_integrable`,
  `integral_laplacian_mul_norm_grad_sq_div_le` (`\eqref{eq:A-upper-three-D}`).
- `three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one_of_integrable`
  (`\eqref{eq:one-dimensional-3A-B}`).
- `integral_norm_grad_pow_four_div_sq_le_heatFlow_of_integrable`,
  `integral_norm_grad_pow_four_div_sq_le_heatFlow` (`\eqref{eq:grad-four-upper-nine-D}`).

## Source correspondence

- `mm.tex`, Section 4:
  - Proposition 2 (`\label{lem:hessian-identities}`, lines 831–850);
  - Proposition 3 (`\label{lem:sharp-upper-bound}`, lines 895–914, 979–983);
  - Lemma 5 (`\eqref{eq:grad-four-upper-nine-D}`, lines 1292–1300).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section SharpBoundHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma continuous_sum_finset_hsb {ι F : Type*} [TopologicalSpace F]
    (s : Finset ι) {f : ι → F → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : F ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x : F ↦ ∑ i ∈ insert a s, f i x) = fun x : F ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hessianMatrix_apply_hsb (f : E → ℝ) (x : E) (i j : Fin (finrank ℝ E)) :
    hessianMatrix f x i j =
      iteratedFDeriv ℝ 2 f x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j] := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradOuterMatrix_apply_hsb (f : E → ℝ) (x : E) (i j : Fin (finrank ℝ E)) :
    gradOuterMatrix f x i j =
      fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ f x (stdOrthonormalBasis ℝ E j) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hessianFrobNormSq_le_sq_norm_iteratedFDeriv_hsb (w : E → ℝ) (x : E) :
    hessianFrobNormSq w x ≤ (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 := by
  rw [hessianFrobNormSq_def]
  set b := stdOrthonormalBasis ℝ E
  calc ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        (iteratedFDeriv ℝ 2 w x ![b i, b j]) ^ 2
      ≤ ∑ _i : Fin (finrank ℝ E), ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hle : |iteratedFDeriv ℝ 2 w x ![b i, b j]| ≤ ‖iteratedFDeriv ℝ 2 w x‖ := by
          simpa [Fin.prod_univ_two, b.norm_eq_one i, b.norm_eq_one j] using
            (iteratedFDeriv ℝ 2 w x).le_opNorm ![b i, b j]
        rw [← sq_abs]
        gcongr
    _ = (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 := by
        simp [sq]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_hessianFrobNormSq_hsb {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (hessianFrobNormSq w) := by
  have heq : hessianFrobNormSq w = fun x : E ↦
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        (iteratedFDeriv ℝ 2 w x
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) ^ 2 :=
    funext fun x ↦ hessianFrobNormSq_def w x
  rw [heq]
  exact continuous_sum_finset_hsb Finset.univ fun i _ ↦
    continuous_sum_finset_hsb Finset.univ fun j _ ↦
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]).continuous.comp
        (hw.continuous_iteratedFDeriv (m := 2) le_rfl)).pow 2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma fderiv_apply_eq_iteratedFDeriv_two_hsb {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (x v₁ v₂ : E) :
    fderiv ℝ (fun z : E ↦ fderiv ℝ w z v₂) x v₁ = iteratedFDeriv ℝ 2 w x ![v₁, v₂] := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd2 (differentiableAt_const v₂), iteratedFDeriv_two_apply]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma iteratedFDeriv_two_grad_grad_eq_sum_hsb (w : E → ℝ) (x : E) :
    iteratedFDeriv ℝ 2 w x ![∇ w x, ∇ w x] =
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        fderiv ℝ w x (stdOrthonormalBasis ℝ E i) *
          fderiv ℝ w x (stdOrthonormalBasis ℝ E j) *
          iteratedFDeriv ℝ 2 w x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j] := by
  set b := stdOrthonormalBasis ℝ E
  have hrep : ∇ w x = ∑ i : Fin (finrank ℝ E), fderiv ℝ w x (b i) • b i := by
    refine (b.sum_repr' (∇ w x)).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h0 : iteratedFDeriv ℝ 2 w x ![∇ w x, ∇ w x] =
      fderiv ℝ (fderiv ℝ w) x (∇ w x) (∇ w x) := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [h0]
  conv_lhs => rw [hrep]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hij : ∀ i j : Fin (finrank ℝ E),
      fderiv ℝ (fderiv ℝ w) x (b i) (b j) = iteratedFDeriv ℝ 2 w x ![b i, b j] := fun i j ↦ by
    rw [iteratedFDeriv_two_apply]; rfl
  simp_rw [hij]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_grad_laplacian_le_hsb {w : E → ℝ} (hw : ContDiff ℝ 3 w) (x : E) :
    ‖∇ (Δ w) x‖ ≤ (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 3 w x‖ := by
  set b := stdOrthonormalBasis ℝ E
  have heq_f : ‖∇ (Δ w) x‖ = ‖fderiv ℝ (Δ w) x‖ := by
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Δ w) x)‖ = _
    rw [LinearIsometryEquiv.norm_map]
  rw [heq_f, ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro v
  have hlap_fn : Δ w = fun z : E ↦ ∑ j : Fin (finrank ℝ E),
      iteratedFDeriv ℝ 2 w z ![b j, b j] := by
    ext z; rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
  have hd3 : Differentiable ℝ (iteratedFDeriv ℝ 2 w) :=
    (hw.iteratedFDeriv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have hsum_fd : HasFDerivAt
      (fun z : E ↦ ∑ j : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 w z ![b j, b j])
      (∑ j : Fin (finrank ℝ E),
        fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b j, b j]) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![b j, b j]).differentiableAt.comp x (hd3 x)).hasFDerivAt
  rw [hlap_fn, hsum_fd.fderiv, sum_apply]
  calc ‖∑ j : Fin (finrank ℝ E),
        fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b j, b j]) x v‖
      ≤ ∑ j : Fin (finrank ℝ E),
          ‖fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b j, b j]) x v‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 3 w x‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have happ : (fun z : E ↦ iteratedFDeriv ℝ 2 w z ![b j, b j]) =
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b j, b j]) ∘
              iteratedFDeriv ℝ 2 w := rfl
        rw [happ, ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
          ![b j, b j]).hasFDerivAt.comp x (hd3 x).hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
        have heq3 : (fderiv ℝ (iteratedFDeriv ℝ 2 w) x v) ![b j, b j] =
            iteratedFDeriv ℝ 3 w x ![v, b j, b j] := by
          rw [iteratedFDeriv_succ_apply_left]
          have htail : Fin.tail (![v, b j, b j] : Fin 3 → E) = ![b j, b j] := by
            ext k; fin_cases k <;> rfl
          have hhead : (![v, b j, b j] : Fin 3 → E) 0 = v := rfl
          rw [htail, hhead]
        rw [heq3]
        refine ((iteratedFDeriv ℝ 3 w x).le_opNorm ![v, b j, b j]).trans_eq ?_
        simp [Fin.prod_univ_three, b.norm_eq_one j]
    _ = (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 3 w x‖ * ‖v‖ := by simp; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma iteratedFDeriv_two_log_apply {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {x : E} (hx : 0 < w x) (v₁ v₂ : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ Real.log (w y)) x ![v₁, v₂] =
      (w x)⁻¹ * iteratedFDeriv ℝ 2 w x ![v₁, v₂] -
        ((w x) ^ 2)⁻¹ * (fderiv ℝ w x v₁ * fderiv ℝ w x v₂) := by
  have hpos_nhds : ∀ᶠ y in 𝓝 x, 0 < w y := hw.continuous.continuousAt.eventually (lt_mem_nhds hx)
  have hd1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd : fderiv ℝ (fun y : E ↦ Real.log (w y)) =ᶠ[𝓝 x]
      fun y : E ↦ (w y)⁻¹ • fderiv ℝ w y := by
    filter_upwards [hpos_nhds] with y hy
    exact ((Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y (hd1 y).hasFDerivAt).fderiv
  have hcoef : HasFDerivAt (fun y : E ↦ (w y)⁻¹) ((-(w x ^ 2)⁻¹) • fderiv ℝ w x) x :=
    (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hd1 x).hasFDerivAt
  rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, fderiv_fun_smul hcoef.differentiableAt (hd2 x),
    hcoef.fderiv, iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private lemma sq_integral_mul_le_integral_sq_mul {f g : E → ℝ}
    (hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume)
    (hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume)
    (hfg : Integrable (fun x : E ↦ f x * g x) volume) :
    (∫ x : E, f x * g x) ^ 2 ≤ (∫ x : E, (f x) ^ 2) * ∫ x : E, (g x) ^ 2 := by
  set α : ℝ := ∫ x : E, (f x) ^ 2
  set β : ℝ := ∫ x : E, f x * g x
  set γ : ℝ := ∫ x : E, (g x) ^ 2
  have hα : 0 ≤ α := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * α - 2 * s * β + γ := fun s ↦ by
    have hnn : 0 ≤ ∫ x : E, s ^ 2 * (f x) ^ 2 - 2 * s * (f x * g x) + (g x) ^ 2 :=
      integral_nonneg fun x ↦ show (0 : ℝ) ≤ _ by nlinarith [sq_nonneg (s * f x - g x)]
    have hadd := integral_add ((hf2.const_mul (s ^ 2)).sub (hfg.const_mul (2 * s))) hg2
    have hsub := integral_sub (hf2.const_mul (s ^ 2)) (hfg.const_mul (2 * s))
    simp only [Pi.sub_apply, integral_const_mul] at hadd hsub
    linarith
  rcases eq_or_lt_of_le hα with hα0 | hα_pos
  · have hlin : ∀ s : ℝ, 0 ≤ -2 * s * β + γ := fun s ↦ by
      have h := hquad s; rw [← hα0, mul_zero, zero_sub] at h; linarith
    by_cases hβ0 : β = 0
    · rw [hβ0, ← hα0]; norm_num
    · have hbad := hlin ((γ + 1) / (2 * β))
      have hid : -2 * ((γ + 1) / (2 * β)) * β + γ = -1 := by field_simp [hβ0]; ring
      linarith
  · have hmul := mul_le_mul_of_nonneg_left (hquad (β / α)) hα_pos.le
    have hid : α * ((β / α) ^ 2 * α - 2 * (β / α) * β + γ) = α * γ - β ^ 2 := by
      field_simp [hα_pos.ne']; ring
    linarith

private lemma integrable_mul_of_sq_hsb {f g : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume)
    (hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume) :
    Integrable (fun x : E ↦ f x * g x) volume := by
  refine (hf2.add hg2).mono' (hf_meas.mul hg_meas) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

end SharpBoundHelpers

section GeneralizedIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Generalized $L^2$ Sobolev integrability for derivatives of $u_t = \phi_t^{1/(1+\delta)}$:
for $\delta > -1$, $t > 0$, and $m \in \{1, 2, 3\}$, assuming $\delta \le 1$ or
$u_{2t}^2 \in L^1(E)$, $\|\mathrm{D}^m u_t\|^2 \in L^1(E)$. -/
theorem integrable_norm_iteratedFDeriv_transformedDensity_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦ ‖iteratedFDeriv ℝ m (transformedDensity δ φ₀ t) x‖ ^ 2) volume := by
  rcases le_or_gt δ 1 with hδ1 | hδ_gt
  · refine (integrable_norm_iteratedFDeriv_transformedDensity_rpow hφ hδ0 ht
      (p := 2) (by linarith) (m := m) hm1 hm3).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Real.rpow_natCast]; norm_num
  · have hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      h2t.resolve_left (not_le_of_gt hδ_gt)
    refine (integrable_norm_iteratedFDeriv_transformedDensity_rpow_of_integrable hφ
      (by linarith : 0 < δ) ht (p := 2) (by norm_num) (m := m) hm1 hm3
      (hint.congr (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]))).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Real.rpow_natCast]; norm_num

private lemma integrable_bochner_terms_of_dom {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) (δ : ℝ) {t : ℝ} (ht : 0 < t)
    {H₂ Hq : E → ℝ} (hH₂_int : Integrable H₂ volume) (hHq_int : Integrable Hq volume)
    (hbd : ∀ x : E,
      (Δ (transformedDensity δ φ₀ t) x) ^ 2 ≤ H₂ x ∧
      (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) ^ 2 ≤ Hq x) :
    let u := transformedDensity δ φ₀ t
    Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
    Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
    Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume := by
  intro u
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
  have hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume :=
    hH₂_int.mono' (hu2.continuous_laplacian.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hbd x).1)
  have hint2 : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume := by
    refine (hH₂_int.add hHq_int).mono'
      ((hu2.continuous_laplacian.mul
        ((hgrad_cont.norm.pow 2).div hu_cd.continuous fun x ↦
          (hu_pos x).ne')).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    obtain ⟨hb2, hbq⟩ := hbd x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Δ u x| - |‖∇ u x‖ ^ 2 / u x|),
      sq_abs (Δ u x), sq_abs (‖∇ u x‖ ^ 2 / u x)]
  have hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume := by
    refine hHq_int.mono'
      (((hgrad_cont.norm.pow 4).div (hu_cd.continuous.pow 2)
        fun x ↦ pow_ne_zero 2 (hu_pos x).ne').aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)),
      show ‖∇ u x‖ ^ 4 / (u x) ^ 2 = (‖∇ u x‖ ^ 2 / u x) ^ 2 by rw [div_pow, ← pow_mul]]
    exact (hbd x).2
  exact ⟨hint1, hint2, hint3⟩

/-- Generalized integrability of the three core Bochner densities $(\Delta u_t)^2$,
$\Delta u_t \|\nabla u_t\|^2 / u_t$, and $\|\nabla u_t\|^4 / u_t^2$ for all $\delta > -1$ and
$t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$. -/
theorem integrable_transformedDensity_bochner_terms_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    let u := transformedDensity δ φ₀ t
    Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
    Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
    Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume := by
  have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
  rcases le_or_gt δ 1 with hδ1 | hδ_gt
  · obtain ⟨_, _, H₂, Hq, _, _, hH₂_int, hHq_int, hbd_t⟩ :=
      exists_s_uniform_transformedDensity_sq_bounds hφ hδ0 hδ1 ht
    exact integrable_bochner_terms_of_dom hφ δ ht hH₂_int hHq_int fun x ↦
      ⟨(hbd_t t ht_ball x).2.2.1, (hbd_t t ht_ball x).2.2.2⟩
  · have hint : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume :=
      h2t.resolve_left (not_le_of_gt hδ_gt)
    obtain ⟨C, _, hbd_t⟩ :=
      exists_s_uniform_transformedDensity_sq_bounds_of_integrable hφ (by linarith : 0 < δ) ht
    exact integrable_bochner_terms_of_dom hφ δ ht (hint.const_mul C) (hint.const_mul C) fun x ↦
      ⟨(hbd_t t ht_ball x).2.2.1, (hbd_t t ht_ball x).2.2.2⟩

/-- Generalized integrability of `hessianFrobNormSq (transformedDensity δ φ₀ t)` for all
$\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$. -/
theorem integrable_hessianFrobNormSq_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    Integrable (hessianFrobNormSq (transformedDensity δ φ₀ t)) volume := by
  set u := transformedDensity δ φ₀ t
  have hu2 : ContDiff ℝ 2 u := (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hd2_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 2) (by norm_num) (by norm_num)
  refine (hd2_int.const_mul ((finrank ℝ E : ℝ) ^ 2)).mono'
    (continuous_hessianFrobNormSq_hsb hu2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hessianFrobNormSq_nonneg u x)]
  exact hessianFrobNormSq_le_sq_norm_iteratedFDeriv_hsb u x

/-- Generalized integrability of $\nabla^2 u_t(\nabla u_t, \nabla u_t) / u_t$ for all $\delta > -1$
and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$. -/
theorem integrable_hessian_grad_grad_div_transformedDensity_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    let u := transformedDensity δ φ₀ t
    Integrable (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) volume := by
  intro u
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  have hd2_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, hint3⟩ := integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 h2t ht
  have hcont : Continuous (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) := by
    have heq : (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) =
        fun x : E ↦ (∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          fderiv ℝ u x (b i) * fderiv ℝ u x (b j) *
            iteratedFDeriv ℝ 2 u x ![b i, b j]) / u x := by
      ext x; rw [iteratedFDeriv_two_grad_grad_eq_sum_hsb]
    rw [heq]
    refine (continuous_sum_finset_hsb Finset.univ fun i _ ↦
      continuous_sum_finset_hsb Finset.univ fun j _ ↦ ?_).div hu_cd.continuous
        fun x ↦ (hu_pos x).ne'
    exact (((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((hu_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
        (hu2.continuous_iteratedFDeriv (m := 2) le_rfl))
  refine (hd2_int.add hint3).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hu_pos x)]
  have hle : |iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x]| ≤
      ‖iteratedFDeriv ℝ 2 u x‖ * ‖∇ u x‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    simpa [Fin.prod_univ_two, sq] using (iteratedFDeriv ℝ 2 u x).le_opNorm ![∇ u x, ∇ u x]
  have hdiv : |iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x]| / u x ≤
      ‖iteratedFDeriv ℝ 2 u x‖ * (‖∇ u x‖ ^ 2 / u x) :=
    (div_le_div_of_nonneg_right hle (hu_pos x).le).trans_eq (by ring)
  have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by rw [div_pow, ← pow_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖iteratedFDeriv ℝ 2 u x‖ - ‖∇ u x‖ ^ 2 / u x), hpow4]

end GeneralizedIntegrability

section PropositionTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:hessian-laplace}`, $L^2$
transfer version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or
$u_{2t}^2 \in L^1(E)$,
$$\int_E \|\nabla^2 u_t(x)\|^2\,dx = \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_hessianFrobNormSq_transformedDensity_eq_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, hessianFrobNormSq (transformedDensity δ φ₀ t) x =
      ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 := by
  set u := transformedDensity δ φ₀ t
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu3 : ContDiff ℝ 3 u := hu_cd.of_le (by norm_num)
  have hd1_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 1) le_rfl (by norm_num)
  have hd3_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 3) (by norm_num) le_rfl
  have hhess_int := integrable_hessianFrobNormSq_transformedDensity_of_integrable hφ hδ0 h2t ht
  have hinner_int : Integrable (fun x : E ↦ ⟪∇ (Δ u) x, ∇ u x⟫_ℝ) volume := by
    have hgrad_lap_cont : Continuous (∇ (Δ u)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hu3.laplacian (by norm_num)).continuous_fderiv one_ne_zero)
    have hgrad_cont : Continuous (∇ u) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    refine ((hd3_int.add hd1_int).const_mul (finrank ℝ E : ℝ)).mono'
      (hgrad_lap_cont.inner hgrad_cont).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1_norm : ‖∇ u x‖ = ‖iteratedFDeriv ℝ 1 u x‖ := by
      rw [norm_iteratedFDeriv_one]
      change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)‖ = _
      rw [LinearIsometryEquiv.norm_map]
    have h3_norm := norm_grad_laplacian_le_hsb hu3 x
    have hmul_le : ‖∇ (Δ u) x‖ * ‖∇ u x‖ ≤
        (finrank ℝ E : ℝ) * (‖iteratedFDeriv ℝ 3 u x‖ * ‖iteratedFDeriv ℝ 1 u x‖) := by
      calc ‖∇ (Δ u) x‖ * ‖∇ u x‖
          ≤ ((finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 3 u x‖) * ‖iteratedFDeriv ℝ 1 u x‖ :=
            mul_le_mul h3_norm h1_norm.le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [Pi.add_apply]
    nlinarith [abs_real_inner_le_norm (∇ (Δ u) x) (∇ u x),
      sq_nonneg (‖iteratedFDeriv ℝ 3 u x‖ - ‖iteratedFDeriv ℝ 1 u x‖),
      Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  have hboch : (fun x : E ↦ (1 / 2 : ℝ) * Δ (fun z : E ↦ ‖∇ u z‖ ^ 2) x) =
      fun x : E ↦ hessianFrobNormSq u x + ⟪∇ (Δ u) x, ∇ u x⟫_ℝ :=
    funext fun x ↦ half_laplacian_norm_gradient_sq_eq hu3 x
  have hsum := congr_arg (fun f : E → ℝ ↦ ∫ x : E, f x) hboch
  rw [integral_const_mul,
    integral_laplacian_norm_grad_sq_transformedDensity_of_integrable hφ hδ0 h2t ht,
    mul_zero, integral_add hhess_int hinner_int,
    integral_inner_grad_laplacian_grad_transformedDensity_of_integrable hφ hδ0 h2t ht] at hsum
  change ∫ x : E, hessianFrobNormSq u x = ∫ x : E, (Δ u x) ^ 2
  linarith

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:hessian-laplace}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$\int_E \|\nabla^2 u_t(x)\|^2\,dx = \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_hessianFrobNormSq_transformedDensity_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, hessianFrobNormSq (transformedDensity δ φ₀ t) x =
      ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
  integral_hessianFrobNormSq_transformedDensity_eq_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:A-B-T}`, $L^2$ transfer
version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx =
  \int_E \frac{\|\nabla u_t\|^4}{u_t^2}\,dx -
  2 \int_E \frac{\nabla^2 u_t(\nabla u_t, \nabla u_t)}{u_t}\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) =
      (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2) -
        2 * ∫ x : E, iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x
          ![∇ (transformedDensity δ φ₀ t) x, ∇ (transformedDensity δ φ₀ t) x] /
          transformedDensity δ φ₀ t x := by
  set u := transformedDensity δ φ₀ t
  set b := stdOrthonormalBasis ℝ E
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu1 : ContDiff ℝ 1 u := hu_cd.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  obtain ⟨_, _, hint3⟩ := integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 h2t ht
  have ht_int := integrable_hessian_grad_grad_div_transformedDensity_of_integrable hφ hδ0 h2t ht
  have hd1_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 1) le_rfl (by norm_num)
  have hd2_int := integrable_norm_iteratedFDeriv_transformedDensity_sq
    hφ hδ0 h2t ht (m := 2) (by norm_num) (by norm_num)
  set f : E → ℝ := fun x ↦ ‖∇ u x‖ ^ 2 / u x
  set g : Fin (finrank ℝ E) → E → ℝ := fun i x ↦ fderiv ℝ u x (b i)
  have hnorm_sq_cd : ContDiff ℝ 2 (fun z : E ↦ ‖∇ u z‖ ^ 2) := by
    have heq : (fun z : E ↦ ‖∇ u z‖ ^ 2) = fun z : E ↦ ∑ j : Fin (finrank ℝ E), (g j z) ^ 2 :=
      funext fun z ↦ norm_gradient_sq_eq_sum_fderiv_sq u z
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
        (hu_cd.fderiv_right (by simp) : ContDiff ℝ 2 _)).pow 2
  have hf_cd : ContDiff ℝ 1 f := (hnorm_sq_cd.of_le one_le_two).div hu1 fun x ↦ (hu_pos x).ne'
  have hg_cd : ∀ i : Fin (finrank ℝ E), ContDiff ℝ 1 (g i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
      (hu_cd.fderiv_right (by simp) : ContDiff ℝ 1 _)
  have hg_sq_le : ∀ i x, (g i x) ^ 2 ≤ ‖∇ u x‖ ^ 2 := fun i x ↦ by
    rw [norm_gradient_sq_eq_sum_fderiv_sq u x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (fderiv ℝ u x (b j))) (Finset.mem_univ i)
  have hd2_ij_meas : ∀ i j, AEStronglyMeasurable
      (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![b i, b j]) volume := fun i j ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
      (hu2.continuous_iteratedFDeriv (m := 2) le_rfl)).aestronglyMeasurable
  have hd2_ij_int : ∀ i j,
      Integrable (fun x : E ↦ (iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2) volume := fun i j ↦ by
    refine hd2_int.mono' ((hd2_ij_meas i j).pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : |iteratedFDeriv ℝ 2 u x ![b i, b j]| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
      simpa [Fin.prod_univ_two, b.norm_eq_one i, b.norm_eq_one j] using
        (iteratedFDeriv ℝ 2 u x).le_opNorm ![b i, b j]
    rw [← sq_abs]; gcongr
  have hf2_int : Integrable (fun x : E ↦ (f x) ^ 2) volume :=
    hint3.congr (Eventually.of_forall fun x ↦ by dsimp only [f]; rw [div_pow, ← pow_mul])
  have hg_i_int : ∀ i, Integrable (fun x : E ↦ (g i x) ^ 2) volume := fun i ↦ by
    refine hd1_int.mono' ((hg_cd i).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_iteratedFDeriv_one]
    have hle : |fderiv ℝ u x (b i)| ≤ ‖fderiv ℝ u x‖ := by
      simpa [b.norm_eq_one i] using (fderiv ℝ u x).le_opNorm (b i)
    dsimp only [g]; rw [← sq_abs]; gcongr
  have hf_deriv_mul : ∀ i x, fderiv ℝ f x (b i) * g i x =
      (∑ j : Fin (finrank ℝ E),
        2 * (g i x * g j x / u x) * iteratedFDeriv ℝ 2 u x ![b i, b j]) -
        ‖∇ u x‖ ^ 2 * (g i x) ^ 2 / (u x) ^ 2 := by
    intro i x
    have hd_num := (hnorm_sq_cd.differentiable (by norm_num) x).hasFDerivAt
    have hd_inv : HasFDerivAt (fun z : E ↦ (u z)⁻¹) ((-(u x ^ 2)⁻¹) • fderiv ℝ u x) x :=
      (hasDerivAt_inv (hu_pos x).ne').comp_hasFDerivAt x
        (hu1.differentiable one_ne_zero x).hasFDerivAt
    have hfun_div : f = fun z : E ↦ ‖∇ u z‖ ^ 2 * (u z)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
    have hd_f : fderiv ℝ f x (b i) =
        (∑ j : Fin (finrank ℝ E), 2 * g j x * iteratedFDeriv ℝ 2 u x ![b i, b j]) / u x -
          (‖∇ u x‖ ^ 2 / (u x) ^ 2) * g i x := by
      rw [hfun_div, (hd_num.fun_mul hd_inv).fderiv, add_apply, smul_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, fderiv_norm_gradient_sq_apply hu2 x (b i)]
      dsimp only [g]
      have hu_ne : u x ≠ 0 := (hu_pos x).ne'
      field_simp; ring
    rw [hd_f, sub_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦
      show 2 * g j x * iteratedFDeriv ℝ 2 u x ![b i, b j] / u x * g i x =
        2 * (g i x * g j x / u x) * iteratedFDeriv ℝ 2 u x ![b i, b j] by ring]
    congr 1; ring
  have hneg_term_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ ‖∇ u x‖ ^ 2 * (g i x) ^ 2 / (u x) ^ 2) volume := fun i ↦ by
    have hcont : Continuous (fun x : E ↦ ‖∇ u x‖ ^ 2 * (g i x) ^ 2 / (u x) ^ 2) :=
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hu_cd.continuous_fderiv (by simp))).norm.pow 2 |>.mul ((hg_cd i).continuous.pow 2)).div
        (hu_cd.continuous.pow 2) fun x ↦ pow_ne_zero 2 (hu_pos x).ne'
    refine hint3.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hg_sq_le i x) (sq_nonneg _)).trans_eq (by ring)) (sq_nonneg _)
  have hcross_term_int : ∀ i j : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ 2 * (g i x * g j x / u x) *
        iteratedFDeriv ℝ 2 u x ![b i, b j]) volume := fun i j ↦ by
    have ha_cont : Continuous (fun x : E ↦ g i x * g j x / u x) :=
      ((hg_cd i).continuous.mul (hg_cd j).continuous).div hu_cd.continuous
        fun x ↦ (hu_pos x).ne'
    have ha_int : Integrable (fun x : E ↦ (g i x * g j x / u x) ^ 2) volume := by
      refine hint3.mono' (ha_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, mul_pow]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (hg_sq_le i x) (hg_sq_le j x) (sq_nonneg _) (sq_nonneg _)).trans_eq
          (by ring)) (sq_nonneg _)
    simpa only [mul_assoc] using (integrable_mul_of_sq_hsb
      ha_cont.aestronglyMeasurable (hd2_ij_meas i j) ha_int (hd2_ij_int i j)).const_mul 2
  have hlap_f_eq : (fun x : E ↦ Δ u x * f x) =
      fun x : E ↦ ∑ i : Fin (finrank ℝ E), f x * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    ext x; rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b, mul_comm, Finset.mul_sum]
  have hfi_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ f x * iteratedFDeriv ℝ 2 u x ![b i, b i]) volume := fun i ↦
    integrable_mul_of_sq_hsb hf_cd.continuous.aestronglyMeasurable
      (hd2_ij_meas i i) hf2_int (hd2_ij_int i i)
  have hfg0_int : ∀ i : Fin (finrank ℝ E), Integrable (fun x : E ↦ f x * g i x) volume := fun i ↦
    integrable_mul_of_sq_hsb hf_cd.continuous.aestronglyMeasurable
      (hg_cd i).continuous.aestronglyMeasurable hf2_int (hg_i_int i)
  have hfg'_int : ∀ i : Fin (finrank ℝ E),
      Integrable (fun x : E ↦ fderiv ℝ f x (b i) * g i x) volume := fun i ↦ by
    rw [show (fun x : E ↦ fderiv ℝ f x (b i) * g i x) = fun x : E ↦ (∑ j : Fin (finrank ℝ E),
        2 * (g i x * g j x / u x) * iteratedFDeriv ℝ 2 u x ![b i, b j]) -
        ‖∇ u x‖ ^ 2 * (g i x) ^ 2 / (u x) ^ 2 from funext fun x ↦ hf_deriv_mul i x]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hcross_term_int i j).sub (hneg_term_int i)
  have hibp_i : ∀ i : Fin (finrank ℝ E),
      -(∫ x : E, f x * iteratedFDeriv ℝ 2 u x ![b i, b i]) =
        ∫ x : E, fderiv ℝ f x (b i) * g i x := fun i ↦ by
    have hrew : (fun x : E ↦ f x * fderiv ℝ (g i) x (b i)) =
        fun x : E ↦ f x * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
      ext x; dsimp only [g]; rw [fderiv_apply_eq_iteratedFDeriv_two_hsb hu2 x (b i) (b i)]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b i)
      (hfg'_int i) (hrew ▸ hfi_int i) (hfg0_int i)
      (fun x _ ↦ (hf_cd.differentiable one_ne_zero) x)
      (fun x _ ↦ ((hg_cd i).differentiable one_ne_zero) x)
    rw [hrew] at hibp; linarith
  have hnegA : -(∫ x : E, Δ u x * f x) =
      ∫ x : E, (-(‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x)) := by
    rw [hlap_f_eq, integral_finsetSum Finset.univ fun i _ ↦ hfi_int i, ← Finset.sum_neg_distrib]
    simp_rw [hibp_i]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hfg'_int i]
    congr 1; ext x
    have hsum_neg : ∑ i : Fin (finrank ℝ E), ‖∇ u x‖ ^ 2 * (g i x) ^ 2 / (u x) ^ 2 =
        ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, ← norm_gradient_sq_eq_sum_fderiv_sq u x]; ring
    have hsum_cross : ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          2 * (g i x * g j x / u x) * iteratedFDeriv ℝ 2 u x ![b i, b j] =
        2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) := by
      rw [iteratedFDeriv_two_grad_grad_eq_sum_hsb u x, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g, b]; ring
    simp_rw [hf_deriv_mul, Finset.sum_sub_distrib, hsum_neg, hsum_cross]; ring
  have haddA := integral_add (f := fun x : E ↦ -(‖∇ u x‖ ^ 4 / (u x) ^ 2))
    (g := fun x : E ↦ 2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x))
    hint3.neg (ht_int.const_mul 2)
  simp only [integral_neg, integral_const_mul] at haddA
  change (∫ x : E, Δ u x * f x) =
    (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) -
      2 * ∫ x : E, iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x
  linarith

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:A-B-T}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$\int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx =
  \int_E \frac{\|\nabla u_t\|^4}{u_t^2}\,dx -
  2 \int_E \frac{\nabla^2 u_t(\nabla u_t, \nabla u_t)}{u_t}\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) =
      (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2) -
        2 * ∫ x : E, iteratedFDeriv ℝ 2 (transformedDensity δ φ₀ t) x
          ![∇ (transformedDensity δ φ₀ t) x, ∇ (transformedDensity δ φ₀ t) x] /
          transformedDensity δ φ₀ t x :=
  integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable hφ hδ0 (Or.inl hδ1) ht

omit [MeasurableSpace E] [BorelSpace E] in
private lemma matrixFrobNormSq_hessian_sub_smul_gradOuter (w : E → ℝ) (x : E) (c : ℝ) :
    matrixFrobNormSq (hessianMatrix w x - c • gradOuterMatrix w x) =
      hessianFrobNormSq w x - 2 * c * iteratedFDeriv ℝ 2 w x ![∇ w x, ∇ w x] +
        c ^ 2 * ‖∇ w x‖ ^ 4 := by
  rw [matrixFrobNormSq_sub_smul, matrixFrobNormSq_hessianMatrix, matrixFrobNormSq_gradOuterMatrix]
  have hcross : (∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
      hessianMatrix w x i j * gradOuterMatrix w x i j) =
      iteratedFDeriv ℝ 2 w x ![∇ w x, ∇ w x] := by
    rw [iteratedFDeriv_two_grad_grad_eq_sum_hsb]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessianMatrix_apply_hsb, gradOuterMatrix_apply_hsb]; ring
  rw [hcross]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma matrixFrobNormSq_hessian_sub_inv_gradOuter_eq_sq_mul_log {w : E → ℝ}
    (hw : ContDiff ℝ 2 w) (hw_pos : ∀ y : E, 0 < w y) (x : E) :
    matrixFrobNormSq (hessianMatrix w x - (w x)⁻¹ • gradOuterMatrix w x) =
      (w x) ^ 2 * hessianFrobNormSq (fun y : E ↦ Real.log (w y)) x := by
  rw [matrixFrobNormSq_def, hessianFrobNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hessianMatrix_apply_hsb, gradOuterMatrix_apply_hsb]
  rw [iteratedFDeriv_two_log_apply hw (hw_pos x)]
  have hw_ne : w x ≠ 0 := (hw_pos x).ne'
  field_simp

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:lower-square-identity}`, $L^2$
transfer version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or
$u_{2t}^2 \in L^1(E)$,
$$D + A = \int_E \left\|\nabla^2 u_t - \frac{\nabla u_t \otimes \nabla u_t}{u_t}\right\|^2\,dx =
  \int_E u_t^2 \|\nabla^2 \log u_t\|^2\,dx \ge 0.$$ -/
theorem integral_hessian_sub_gradOuter_eq_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    ((∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
        ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) =
      ∫ x : E, matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
        (transformedDensity δ φ₀ t x)⁻¹ •
          gradOuterMatrix (transformedDensity δ φ₀ t) x)) ∧
    ((∫ x : E, matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
        (transformedDensity δ φ₀ t x)⁻¹ •
          gradOuterMatrix (transformedDensity δ φ₀ t) x)) =
      ∫ x : E, (transformedDensity δ φ₀ t x) ^ 2 *
        hessianFrobNormSq (fun y : E ↦ Real.log (transformedDensity δ φ₀ t y)) x) ∧
    (0 ≤ (∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
      ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) := by
  set u := transformedDensity δ φ₀ t
  have hu2 : ContDiff ℝ 2 u := (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  have hD := integral_hessianFrobNormSq_transformedDensity_eq_of_integrable hφ hδ0 h2t ht
  have hA := integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable hφ hδ0 h2t ht
  change ∫ x : E, hessianFrobNormSq u x = ∫ x : E, (Δ u x) ^ 2 at hD
  change (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) = (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) -
    2 * ∫ x : E, iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x at hA
  have hhess_int := integrable_hessianFrobNormSq_transformedDensity_of_integrable hφ hδ0 h2t ht
  have ht_int := integrable_hessian_grad_grad_div_transformedDensity_of_integrable hφ hδ0 h2t ht
  obtain ⟨_, _, hint3⟩ := integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 h2t ht
  have hpt1 : (fun x : E ↦ matrixFrobNormSq (hessianMatrix u x - (u x)⁻¹ • gradOuterMatrix u x)) =
      fun x : E ↦ (hessianFrobNormSq u x -
        2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x)) + ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
    ext x; rw [matrixFrobNormSq_hessian_sub_smul_gradOuter]; ring
  have h1 : (∫ x : E, (Δ u x) ^ 2) + ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) =
      ∫ x : E, matrixFrobNormSq (hessianMatrix u x - (u x)⁻¹ • gradOuterMatrix u x) := by
    have hadd := integral_add (f := fun x : E ↦ hessianFrobNormSq u x -
      2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x))
      (g := fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2)
      (hhess_int.sub (ht_int.const_mul 2)) hint3
    have hsub := integral_sub (f := hessianFrobNormSq u)
      (g := fun x : E ↦ 2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x))
      hhess_int (ht_int.const_mul 2)
    simp only [integral_const_mul] at hadd hsub
    rw [hpt1]
    linarith
  have hpt2 : (fun x : E ↦ matrixFrobNormSq (hessianMatrix u x - (u x)⁻¹ • gradOuterMatrix u x)) =
      fun x : E ↦ (u x) ^ 2 * hessianFrobNormSq (fun y : E ↦ Real.log (u y)) x :=
    funext fun x ↦ matrixFrobNormSq_hessian_sub_inv_gradOuter_eq_sq_mul_log hu2 hu_pos x
  have h2 : (∫ x : E, matrixFrobNormSq (hessianMatrix u x - (u x)⁻¹ • gradOuterMatrix u x)) =
      ∫ x : E, (u x) ^ 2 * hessianFrobNormSq (fun y : E ↦ Real.log (u y)) x := by rw [hpt2]
  have h3 : 0 ≤ (∫ x : E, (Δ u x) ^ 2) + ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) := by
    rw [h1]; exact integral_nonneg fun x ↦ matrixFrobNormSq_nonneg _
  exact ⟨h1, h2, h3⟩

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:lower-square-identity}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$D + A = \int_E \left\|\nabla^2 u_t - \frac{\nabla u_t \otimes \nabla u_t}{u_t}\right\|^2\,dx =
  \int_E u_t^2 \|\nabla^2 \log u_t\|^2\,dx \ge 0.$$ -/
theorem integral_hessian_sub_gradOuter_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ((∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
        ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) =
      ∫ x : E, matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
        (transformedDensity δ φ₀ t x)⁻¹ •
          gradOuterMatrix (transformedDensity δ φ₀ t) x)) ∧
    ((∫ x : E, matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
        (transformedDensity δ φ₀ t x)⁻¹ •
          gradOuterMatrix (transformedDensity δ φ₀ t) x)) =
      ∫ x : E, (transformedDensity δ φ₀ t x) ^ 2 *
        hessianFrobNormSq (fun y : E ↦ Real.log (transformedDensity δ φ₀ t y)) x) ∧
    (0 ≤ (∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) +
      ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) :=
  integral_hessian_sub_gradOuter_eq_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:lower-Cl-one}`, $L^2$ transfer
version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$-\int_E (\Delta u_t(x))^2\,dx \le
  \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx.$$ -/
theorem neg_integral_laplacian_sq_le_integral_laplacian_mul_norm_grad_sq_div_of_integrable
    {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ)
    {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    -(∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) ≤
      ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) := by
  have h := (integral_hessian_sub_gradOuter_eq_of_integrable hφ hδ0 h2t ht).2.2
  linarith

/-- **Proposition 2 (`\label{lem:hessian-identities}`, `\eqref{eq:lower-Cl-one}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$-\int_E (\Delta u_t(x))^2\,dx \le
  \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx.$$ -/
theorem neg_integral_laplacian_sq_le_integral_laplacian_mul_norm_grad_sq_div {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    -(∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) ≤
      ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) :=
  neg_integral_laplacian_sq_le_integral_laplacian_mul_norm_grad_sq_div_of_integrable
    hφ hδ0 (Or.inl hδ1) ht

end PropositionTwo

section PropositionThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pointwise_sos_cu3_eq {w : E → ℝ} {x : E} (hw_pos : 0 < w x) :
    2 * (Δ w x - ‖∇ w x‖ ^ 2 / (3 * w x)) ^ 2 +
        matrixFrobNormSq (hessianMatrix w x - (3 * w x)⁻¹ • gradOuterMatrix w x) =
      (3 * (Δ w x) ^ 2 - Δ w x * (‖∇ w x‖ ^ 2 / w x)) +
        (hessianFrobNormSq w x - (Δ w x) ^ 2) +
        (1 / 3 : ℝ) * (‖∇ w x‖ ^ 4 / (w x) ^ 2 - Δ w x * (‖∇ w x‖ ^ 2 / w x) -
          2 * (iteratedFDeriv ℝ 2 w x ![∇ w x, ∇ w x] / w x)) := by
  rw [matrixFrobNormSq_hessian_sub_smul_gradOuter]
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  field_simp; ring

/-- **Proposition 3 (`\label{lem:sharp-upper-bound}`, `\eqref{eq:Cu3-exact-SOS}`, $L^2$ transfer
version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$3 \int_E (\Delta u_t)^2\,dx - \int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx =
  \int_E \left[2\left(\Delta u_t - \frac{\|\nabla u_t\|^2}{3 u_t}\right)^2 +
    \left\|\nabla^2 u_t - \frac{\nabla u_t \otimes \nabla u_t}{3 u_t}\right\|^2\right]dx.$$ -/
theorem three_mul_integral_laplacian_sq_sub_eq_sos_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    3 * (∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
        (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      ∫ x : E, (2 * (Δ (transformedDensity δ φ₀ t) x -
          ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / (3 * transformedDensity δ φ₀ t x)) ^ 2 +
        matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
          (3 * transformedDensity δ φ₀ t x)⁻¹ •
            gradOuterMatrix (transformedDensity δ φ₀ t) x)) := by
  set u := transformedDensity δ φ₀ t
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  obtain ⟨hint1, hint2, hint3⟩ :=
    integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 h2t ht
  have hhess_int := integrable_hessianFrobNormSq_transformedDensity_of_integrable hφ hδ0 h2t ht
  have ht_int := integrable_hessian_grad_grad_div_transformedDensity_of_integrable hφ hδ0 h2t ht
  have hD := integral_hessianFrobNormSq_transformedDensity_eq_of_integrable hφ hδ0 h2t ht
  have hA := integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable hφ hδ0 h2t ht
  change ∫ x : E, hessianFrobNormSq u x = ∫ x : E, (Δ u x) ^ 2 at hD
  change (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) = (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) -
    2 * ∫ x : E, iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x at hA
  have hpt : (fun x : E ↦ 2 * (Δ u x - ‖∇ u x‖ ^ 2 / (3 * u x)) ^ 2 +
        matrixFrobNormSq (hessianMatrix u x - (3 * u x)⁻¹ • gradOuterMatrix u x)) =
      fun x : E ↦ (3 * (Δ u x) ^ 2 - Δ u x * (‖∇ u x‖ ^ 2 / u x)) +
        (hessianFrobNormSq u x - (Δ u x) ^ 2) +
        (1 / 3 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2 - Δ u x * (‖∇ u x‖ ^ 2 / u x) -
          2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x)) :=
    funext fun x ↦ pointwise_sos_cu3_eq (hu_pos x)
  have hI1 : Integrable (fun x : E ↦ 3 * (Δ u x) ^ 2 - Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume :=
    (hint1.const_mul 3).sub hint2
  have hI2 : Integrable (fun x : E ↦ hessianFrobNormSq u x - (Δ u x) ^ 2) volume :=
    hhess_int.sub hint1
  have hI3 : Integrable (fun x : E ↦ (1 / 3 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2 -
      Δ u x * (‖∇ u x‖ ^ 2 / u x) -
      2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x))) volume :=
    ((hint3.sub hint2).sub (ht_int.const_mul 2)).const_mul (1 / 3 : ℝ)
  have h12 := integral_add (hI1.add hI2) hI3
  have h1 := integral_add hI1 hI2
  have h1_sub := integral_sub (hint1.const_mul 3) hint2
  have h2_sub := integral_sub hhess_int hint1
  have h3_mul := integral_const_mul (μ := volume) (1 / 3 : ℝ)
    (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2 - Δ u x * (‖∇ u x‖ ^ 2 / u x) -
      2 * (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x))
  have h3_sub1 := integral_sub (hint3.sub hint2) (ht_int.const_mul 2)
  have h3_sub2 := integral_sub hint3 hint2
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at h12 h1 h1_sub h2_sub h3_sub1 h3_sub2
  dsimp only [u] at hD hA h12 h1 h3_mul
  rw [hpt]
  change (3 * ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
    ∫ x : E, Δ (transformedDensity δ φ₀ t) x *
      (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x) = _
  linarith

/-- **Proposition 3 (`\label{lem:sharp-upper-bound}`, `\eqref{eq:Cu3-exact-SOS}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$3 \int_E (\Delta u_t)^2\,dx - \int_E \Delta u_t \frac{\|\nabla u_t\|^2}{u_t}\,dx =
  \int_E \left[2\left(\Delta u_t - \frac{\|\nabla u_t\|^2}{3 u_t}\right)^2 +
    \left\|\nabla^2 u_t - \frac{\nabla u_t \otimes \nabla u_t}{3 u_t}\right\|^2\right]dx.$$ -/
theorem three_mul_integral_laplacian_sq_sub_eq_sos {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    3 * (∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) -
        (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
          (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      ∫ x : E, (2 * (Δ (transformedDensity δ φ₀ t) x -
          ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / (3 * transformedDensity δ φ₀ t x)) ^ 2 +
        matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
          (3 * transformedDensity δ φ₀ t x)⁻¹ •
            gradOuterMatrix (transformedDensity δ φ₀ t) x)) :=
  three_mul_integral_laplacian_sq_sub_eq_sos_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Proposition 3 (`\label{lem:sharp-upper-bound}`, `\eqref{eq:A-upper-three-D}`, $L^2$ transfer
version)**: for $\delta > -1$ and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx \le
  3 \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_div_le_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) ≤
      3 * ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 := by
  have hsos := three_mul_integral_laplacian_sq_sub_eq_sos_of_integrable hφ hδ0 h2t ht
  have hnn : 0 ≤ ∫ x : E, (2 * (Δ (transformedDensity δ φ₀ t) x -
      ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / (3 * transformedDensity δ φ₀ t x)) ^ 2 +
    matrixFrobNormSq (hessianMatrix (transformedDensity δ φ₀ t) x -
      (3 * transformedDensity δ φ₀ t x)⁻¹ •
        gradOuterMatrix (transformedDensity δ φ₀ t) x)) :=
    integral_nonneg fun x ↦
      add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (matrixFrobNormSq_nonneg _)
  linarith

/-- **Proposition 3 (`\label{lem:sharp-upper-bound}`, `\eqref{eq:A-upper-three-D}`)**: for
$-1 < \delta \le 1$ and $t > 0$,
$$\int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx \le
  3 \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_div_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) ≤
      3 * ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
  integral_laplacian_mul_norm_grad_sq_div_le_of_integrable hφ hδ0 (Or.inl hδ1) ht

/-- **Equation `\eqref{eq:one-dimensional-3A-B}` ($L^2$ transfer version)**: in dimension
`finrank ℝ E = 1`, for $\delta > -1$ and $t > 0$ assuming $\delta \le 1$ or
$u_{2t}^2 \in L^1(E)$,
$$3 \int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx =
  \int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx.$$ -/
theorem three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one_of_integrable
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    3 * (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2 := by
  set u := transformedDensity δ φ₀ t
  have hABT := integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable hφ hδ0 h2t ht
  have hcard : Fintype.card (Fin (finrank ℝ E)) = 1 := by simp [hd]
  have hsub : Subsingleton (Fin (finrank ℝ E)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨i₀⟩ : Nonempty (Fin (finrank ℝ E)) := Fintype.card_pos_iff.mp (by omega)
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E))) = {i₀} := by
    ext i; simp [Subsingleton.elim i i₀]
  have hT_eq_A : (fun x : E ↦ iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) =
      fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x) := by
    ext x
    have hlap : Δ u x = iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ E i₀,
        stdOrthonormalBasis ℝ E i₀] := by
      rw [laplacian_eq_traceL_iteratedFDeriv]; simp [huniv]
    have hgrad : ‖∇ u x‖ ^ 2 = (fderiv ℝ u x (stdOrthonormalBasis ℝ E i₀)) ^ 2 := by
      rw [norm_gradient_sq_eq_sum_fderiv_sq]; simp [huniv]
    have hhes : iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] =
        (fderiv ℝ u x (stdOrthonormalBasis ℝ E i₀)) ^ 2 *
          iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ E i₀, stdOrthonormalBasis ℝ E i₀] := by
      rw [iteratedFDeriv_two_grad_grad_eq_sum_hsb]; simp [huniv, sq]
    rw [hhes, ← hlap, ← hgrad]; ring
  change (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
    (∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2) -
      2 * ∫ x : E, iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x at hABT
  rw [hT_eq_A] at hABT
  change 3 * (∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)) = ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2
  linarith

end PropositionThree

section LemmaFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma abs_hessian_grad_grad_div_le_hsb {u : E → ℝ} {x : E} (hu_pos : 0 < u x) :
    |iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x| ≤
      √(hessianFrobNormSq u x) * (‖∇ u x‖ ^ 2 / u x) := by
  have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (finrank ℝ E) × Fin (finrank ℝ E)))
    (fun p ↦ hessianMatrix u x p.1 p.2) (fun p ↦ gradOuterMatrix u x p.1 p.2)
  have hsum_cross : (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
      hessianMatrix u x p.1 p.2 * gradOuterMatrix u x p.1 p.2) =
      iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] := by
    rw [Fintype.sum_prod_type, iteratedFDeriv_two_grad_grad_eq_sum_hsb]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessianMatrix_apply_hsb, gradOuterMatrix_apply_hsb]; ring
  have hsum_A : (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
      (hessianMatrix u x p.1 p.2) ^ 2) = hessianFrobNormSq u x := by
    rw [Fintype.sum_prod_type, ← matrixFrobNormSq_hessianMatrix u x, matrixFrobNormSq_def]
  have hsum_B : (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
      (gradOuterMatrix u x p.1 p.2) ^ 2) = ‖∇ u x‖ ^ 4 := by
    rw [Fintype.sum_prod_type, ← matrixFrobNormSq_gradOuterMatrix u x, matrixFrobNormSq_def]
  rw [hsum_cross, hsum_A, hsum_B] at hcs_fin
  have hsq_div : (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) ^ 2 ≤
      (√(hessianFrobNormSq u x) * (‖∇ u x‖ ^ 2 / u x)) ^ 2 := by
    have h1 : (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x) ^ 2 =
        (iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x]) ^ 2 / (u x) ^ 2 := by ring
    have h2 : (√(hessianFrobNormSq u x) * (‖∇ u x‖ ^ 2 / u x)) ^ 2 =
        hessianFrobNormSq u x * ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hessianFrobNormSq_nonneg u x), div_pow, ← pow_mul]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hcs_fin (sq_nonneg _)
  exact abs_le_of_sq_le_sq hsq_div
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (sq_nonneg _) hu_pos.le))

/-- **Lemma 5 (`\eqref{eq:grad-four-upper-nine-D}`, $L^2$ transfer version)**: for $\delta > -1$
and $t > 0$, assuming $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx \le 9 \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_norm_grad_pow_four_div_sq_le_heatFlow_of_integrable {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) {t : ℝ}
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume)
    (ht : 0 < t) :
    (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2) ≤
      9 * ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 := by
  set u := transformedDensity δ φ₀ t
  have hu2 : ContDiff ℝ 2 u := (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  obtain ⟨hint1, hint2, hint3⟩ :=
    integrable_transformedDensity_bochner_terms_of_integrable hφ hδ0 h2t ht
  have hhess_int := integrable_hessianFrobNormSq_transformedDensity_of_integrable hφ hδ0 h2t ht
  have hABT := integral_laplacian_mul_norm_grad_sq_div_eq_sub_two_mul_of_integrable hφ hδ0 h2t ht
  have hHD := integral_hessianFrobNormSq_transformedDensity_eq_of_integrable hφ hδ0 h2t ht
  set D : ℝ := ∫ x : E, (Δ u x) ^ 2
  set A : ℝ := ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x)
  set B : ℝ := ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2
  set T : ℝ := ∫ x : E, iteratedFDeriv ℝ 2 u x ![∇ u x, ∇ u x] / u x
  have hD_nn : 0 ≤ D := integral_nonneg fun x ↦ sq_nonneg _
  have hB_nn : 0 ≤ B :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)
  have hpow4_rew : ∀ x : E, (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := fun x ↦ by
    rw [div_pow, ← pow_mul]
  have hA2 : A ^ 2 ≤ D * B := by
    have hcs := sq_integral_mul_le_integral_sq_mul hint1
      (hint3.congr (Eventually.of_forall fun x ↦ (hpow4_rew x).symm)) hint2
    simpa only [D, A, B, hpow4_rew] using hcs
  have hT2 : T ^ 2 ≤ D * B := by
    set f : E → ℝ := fun x ↦ √(hessianFrobNormSq u x)
    set g : E → ℝ := fun x ↦ ‖∇ u x‖ ^ 2 / u x
    have hf2_eq : (fun x : E ↦ (f x) ^ 2) = hessianFrobNormSq u :=
      funext fun x ↦ Real.sq_sqrt (hessianFrobNormSq_nonneg u x)
    have hf2 : Integrable (fun x : E ↦ (f x) ^ 2) volume := hf2_eq ▸ hhess_int
    have hg2 : Integrable (fun x : E ↦ (g x) ^ 2) volume :=
      hint3.congr (Eventually.of_forall fun x ↦ (hpow4_rew x).symm)
    have hfg : Integrable (fun x : E ↦ f x * g x) volume := by
      have hgrad_cont : Continuous (∇ u) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((contDiff_transformedDensity hφ δ ht).continuous_fderiv (by simp))
      exact integrable_mul_of_sq_hsb
        (Real.continuous_sqrt.comp (continuous_hessianFrobNormSq_hsb hu2)).aestronglyMeasurable
        ((hgrad_cont.norm.pow 2).div hu2.continuous
          fun x ↦ (hu_pos x).ne').aestronglyMeasurable hf2 hg2
    have hT_abs : |T| ≤ ∫ x : E, f x * g x :=
      abs_integral_le_integral_abs.trans (integral_mono
        (integrable_hessian_grad_grad_div_transformedDensity_of_integrable hφ hδ0 h2t ht).abs
        hfg fun x ↦ abs_hessian_grad_grad_div_le_hsb (hu_pos x))
    have hcs_fg := sq_integral_mul_le_integral_sq_mul hf2 hg2 hfg
    have hD_eq : ∫ x : E, (f x) ^ 2 = D := by rw [hf2_eq]; exact hHD
    have hB_eq : ∫ x : E, (g x) ^ 2 = B :=
      integral_congr_ae (Eventually.of_forall fun x ↦ hpow4_rew x)
    rw [hD_eq, hB_eq] at hcs_fg
    calc T ^ 2 = |T| ^ 2 := (sq_abs T).symm
      _ ≤ (∫ x : E, f x * g x) ^ 2 := by gcongr
      _ ≤ D * B := hcs_fg
  change A = B - 2 * T at hABT
  have hB_eq : B = A + 2 * T := by linarith
  have hB2_le : B ^ 2 ≤ 9 * D * B := by
    have h1 : B ^ 2 + 2 * (A - T) ^ 2 = 3 * A ^ 2 + 6 * T ^ 2 := by rw [hB_eq]; ring
    nlinarith [sq_nonneg (A - T)]
  change B ≤ 9 * D
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0]; linarith
  · exact le_of_mul_le_mul_right (by linarith [show B * B = B ^ 2 by ring]) hB_pos

/-- **Lemma 5 (`\eqref{eq:grad-four-upper-nine-D}`)**: for $-1 < \delta \le 1$ and $t > 0$,
$$\int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx \le 9 \int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_norm_grad_pow_four_div_sq_le_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2) ≤
      9 * ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
  integral_norm_grad_pow_four_div_sq_le_heatFlow_of_integrable hφ hδ0 (Or.inl hδ1) ht

end LemmaFive

end Papers.arxiv_2601_12944
