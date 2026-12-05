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

public import Papers.arxiv_2601_12944.IntegrationByParts

/-!
# Pointwise Square-Root Calculus and Hessian Frobenius Bounds

Pointwise differential calculus for $v = \sqrt{u}$, the $L^2$-Cauchy–Schwarz product inequality
(`integrable_mul_of_sq_integrable`), and $L^2$ control of $\nabla^2 u$ and $D(\nabla u)$ by
`u * hessianFrobNormSq (√u)` and `‖∇ u‖^4 / u^2`.

## Main declarations

- `grad_sqrt_eq`, `norm_grad_sqrt_sq_eq`, `inner_grad_sqrt_grad_eq`, `laplacian_sqrt_eq`,
  `eight_mul_u_mul_laplacian_sqrt_sq_eq`, `eight_mul_laplacian_sqrt_mul_inner_eq`.
- `integrable_mul_of_sq_integrable`, `laplacian_sq_le_finrank_mul_hessianFrobNormSq`,
  `norm_fderiv_grad_sq_le_hessianFrobNormSq`,
  `integrable_hessianFrobNormSq_u_and_norm_fderiv_grad`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary pointwise calculus for $v = \sqrt{u}$ supporting the Bochner identities and
    cutoff estimates in `GeneralBochner` and `HeatFlowBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section PointwiseSqrtCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise gradient of $v = \sqrt{u}$ for a $C^1$ positive function $u$:
$\nabla \sqrt{u}(x) = \frac{1}{2} u(x)^{-1/2} \nabla u(x)$. -/
theorem grad_sqrt_eq {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x : E, 0 < u x) (x : E) :
    ∇ (fun y : E ↦ √(u y)) x = ((1 / 2 : ℝ) * (u x) ^ (-(1 : ℝ) / 2)) • ∇ u x := by
  have hsqrt_eq : (fun y : E ↦ √(u y)) = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) :=
    funext fun y ↦ Real.sqrt_eq_rpow (u y)
  have hfd := fderiv_rpow_apply hu (hu_pos x) ((1 : ℝ) / 2)
  have hfd' : fderiv ℝ (fun y : E ↦ (u y) ^ ((1 : ℝ) / 2)) x =
      ((1 / 2 : ℝ) * (u x) ^ (-(1 : ℝ) / 2)) • fderiv ℝ u x := by
    ext v
    rw [hfd v]
    simp only [smul_apply, smul_eq_mul]
    norm_num
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y : E ↦ √(u y)) x) = _
  rw [hsqrt_eq, hfd', map_smul]
  rfl

/-- Pointwise squared norm of $\nabla \sqrt{u}$:
$\|\nabla \sqrt{u}(x)\|^2 = \frac{1}{4} \frac{\|\nabla u(x)\|^2}{u(x)}$. -/
theorem norm_grad_sqrt_sq_eq {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x : E, 0 < u x)
    (x : E) :
    ‖∇ (fun y : E ↦ √(u y)) x‖ ^ 2 = (1 / 4 : ℝ) * (‖∇ u x‖ ^ 2 / u x) := by
  have hpos_c : 0 < (1 / 2 : ℝ) * (u x) ^ (-(1 : ℝ) / 2) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (hu_pos x) _)
  rw [grad_sqrt_eq hu hu_pos x, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_c, mul_pow,
    mul_pow]
  have hsq : ((u x) ^ (-(1 : ℝ) / 2)) ^ 2 = (u x)⁻¹ := by
    rw [← Real.rpow_natCast ((u x) ^ (-(1 : ℝ) / 2)), ← Real.rpow_mul (hu_pos x).le,
      Nat.cast_ofNat, show (-(1 : ℝ) / 2) * 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [hsq, div_eq_mul_inv]
  ring

/-- Pointwise inner product $\langle \nabla \sqrt{u}(x), \nabla u(x) \rangle$:
$\langle \nabla \sqrt{u}(x), \nabla u(x) \rangle =
  \frac{1}{2} \frac{\|\nabla u(x)\|^2}{\sqrt{u(x)}}$. -/
theorem inner_grad_sqrt_grad_eq {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_pos : ∀ x : E, 0 < u x) (x : E) :
    ⟪∇ (fun y : E ↦ √(u y)) x, ∇ u x⟫_ℝ = (1 / 2 : ℝ) * (‖∇ u x‖ ^ 2 / √(u x)) := by
  have h1 : (u x) ^ (-(1 : ℝ) / 2) = (√(u x))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hu_pos x).le]
    congr 1
    norm_num
  rw [grad_sqrt_eq hu hu_pos x, real_inner_smul_left, real_inner_self_eq_norm_sq, h1,
    div_eq_mul_inv]
  ring

/-- Pointwise Laplacian of $v = \sqrt{u}$ for a $C^2$ positive function $u$:
$\Delta \sqrt{u}(x) = \frac{1}{2}\left(\frac{\Delta u(x)}{\sqrt{u(x)}} -
\frac{1}{2}\frac{\|\nabla u(x)\|^2}{u(x)^{3/2}}\right)$. -/
theorem laplacian_sqrt_eq {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x : E, 0 < u x)
    (x : E) :
    Δ (fun y : E ↦ √(u y)) x =
      (1 / 2 : ℝ) * (Δ u x / √(u x) - (1 / 2 : ℝ) * (‖∇ u x‖ ^ 2 / (u x * √(u x)))) := by
  set b := stdOrthonormalBasis ℝ E
  have hsqrt_eq : (fun y : E ↦ √(u y)) = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) :=
    funext fun y ↦ Real.sqrt_eq_rpow (u y)
  have hlap_u : Δ u x = ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    rw [laplacian_eq_traceL_iteratedFDeriv]
    simp [b]
  have hgrad_u : ‖∇ u x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), (fderiv ℝ u x (b i)) ^ 2 :=
    norm_gradient_sq_eq_sum_fderiv_sq u x
  rw [hsqrt_eq, laplacian_eq_traceL_iteratedFDeriv, hlap_u, hgrad_u]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply, b]
  have hterm : ∀ i : Fin (finrank ℝ E),
      iteratedFDeriv ℝ 2 (fun y : E ↦ (u y) ^ ((1 : ℝ) / 2)) x
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] =
      (1 / 2 : ℝ) *
        (iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] /
          √(u x) - (1 / 2 : ℝ) * ((fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) ^ 2 /
            (u x * √(u x)))) := by
    intro i
    rw [iteratedFDeriv_two_rpow_apply hu (hu_pos x) ((1 : ℝ) / 2)]
    have h1 : (u x) ^ ((1 : ℝ) / 2 - 1) = (√(u x))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hu_pos x).le]
      congr 1
      norm_num
    have h2 : (u x) ^ ((1 : ℝ) / 2 - 2) = (u x * √(u x))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (hu_pos x).le (by norm_num),
        ← Real.rpow_neg (hu_pos x).le]
      congr 1
      norm_num
    rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_div]

/-- Pointwise identity for $8 u(x) (\Delta \sqrt{u}(x))^2$:
$8 u (\Delta \sqrt{u})^2 = 2 (\Delta u)^2 - 2 \Delta u \frac{\|\nabla u\|^2}{u} +
\frac{1}{2} \frac{\|\nabla u\|^4}{u^2}$. -/
theorem eight_mul_u_mul_laplacian_sqrt_sq_eq {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x) (x : E) :
    8 * u x * (Δ (fun y : E ↦ √(u y)) x) ^ 2 =
      2 * (Δ u x) ^ 2 - 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) +
        (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
  rw [laplacian_sqrt_eq hu hu_pos x]
  have hpos := hu_pos x
  have hsq : √(u x) ^ 2 = u x := Real.sq_sqrt hpos.le
  have hne : u x ≠ 0 := hpos.ne'
  have hsne : √(u x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [hsq]
  ring

/-- Pointwise cross identity:
$8 \Delta \sqrt{u}(x) \langle \nabla \sqrt{u}(x), \nabla u(x) \rangle =
2 \Delta u(x) \frac{\|\nabla u(x)\|^2}{u(x)} - \frac{\|\nabla u(x)\|^4}{u(x)^2}$. -/
theorem eight_mul_laplacian_sqrt_mul_inner_eq {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x) (x : E) :
    8 * Δ (fun y : E ↦ √(u y)) x * ⟪∇ (fun y : E ↦ √(u y)) x, ∇ u x⟫_ℝ =
      2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
  rw [laplacian_sqrt_eq hu hu_pos x, inner_grad_sqrt_grad_eq (hu.of_le (by norm_num)) hu_pos x]
  have hpos := hu_pos x
  have hsq : √(u x) ^ 2 = u x := Real.sq_sqrt hpos.le
  have hne : u x ≠ 0 := hpos.ne'
  have hsne : √(u x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [hsq]
  ring

/-- Pointwise bound on $(\Delta f(x))^2$ by `finrank ℝ E * hessianFrobNormSq f x`. -/
theorem laplacian_sq_le_finrank_mul_hessianFrobNormSq (f : E → ℝ) (x : E) :
    (Δ f x) ^ 2 ≤ (finrank ℝ E : ℝ) * hessianFrobNormSq f x := by
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_traceL_iteratedFDeriv, hessianFrobNormSq_def]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (finrank ℝ E)))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ iteratedFDeriv ℝ 2 f x ![b i, b i])
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum
    (f := fun j ↦ (iteratedFDeriv ℝ 2 f x ![b i, b j]) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end PointwiseSqrtCalculus

section L2HessianBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- $L^2$-Cauchy–Schwarz inequality for nonnegative $L^2$ functions on an arbitrary measure
space: $f g \in L^1(\mu)$ and $\int f g\,d\mu \le \sqrt{\int f^2\,d\mu}\sqrt{\int g^2\,d\mu}$. -/
theorem integrable_mul_of_sq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤ √(∫ x, (f x) ^ 2 ∂μ) * √(∫ x, (g x) ^ 2 ∂μ) := by
  have hint : Integrable (fun x ↦ f x * g x) μ := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hfm.mul hgm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg _
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x, f x * g x ∂μ ≤ √(A + ε) * √(B + ε) := by
    intro ε hε
    set a := √(A + ε)
    set b := √(B + ε)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = A + ε := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = B + ε := Real.sq_sqrt (by linarith)
    have hpt : ∀ x, f x * g x ≤ (b / (2 * a)) * (f x) ^ 2 + (a / (2 * b)) * (g x) ^ 2 := by
      intro x
      have hsq : 0 ≤ (√(b / a) * f x - √(a / b) * g x) ^ 2 := sq_nonneg _
      have h1 : √(b / a) ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
      have h2 : √(a / b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
      have h3 : √(b / a) * √(a / b) = 1 := by
        rw [← Real.sqrt_mul (div_pos hb ha).le, div_mul_div_cancel₀ ha.ne',
          div_self hb.ne', Real.sqrt_one]
      have hmid : √(b / a) * f x * (√(a / b) * g x) = f x * g x := by
        calc √(b / a) * f x * (√(a / b) * g x)
            = (√(b / a) * √(a / b)) * (f x * g x) := by ring
          _ = f x * g x := by rw [h3, one_mul]
      rw [sub_sq, mul_pow, mul_pow, h1, h2, mul_assoc 2, hmid] at hsq
      have h1' : b / a * f x ^ 2 = 2 * (b / (2 * a) * f x ^ 2) := by ring
      have h2' : a / b * g x ^ 2 = 2 * (a / (2 * b) * g x ^ 2) := by ring
      rw [h1', h2'] at hsq
      linarith
    have hmono : ∫ x, f x * g x ∂μ ≤
        ∫ x, ((b / (2 * a)) * (f x) ^ 2 + (a / (2 * b)) * (g x) ^ 2) ∂μ :=
      integral_mono hint ((hf2.const_mul _).add (hg2.const_mul _)) hpt
    rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    calc ∫ x, f x * g x ∂μ
        ≤ (b / (2 * a)) * A + (a / (2 * b)) * B := hmono
      _ ≤ (b / (2 * a)) * (A + ε) + (a / (2 * b)) * (B + ε) := by
          gcongr <;> linarith
      _ = (b / (2 * a)) * a ^ 2 + (a / (2 * b)) * b ^ 2 := by rw [ha2, hb2]
      _ = a * b := by field_simp [ha.ne', hb.ne']; ring
  have htend : Tendsto (fun ε : ℝ ↦ √(A + ε) * √(B + ε)) (𝓝[>] 0) (𝓝 (√A * √B)) := by
    have hca : Continuous (fun ε : ℝ ↦ √(A + ε)) :=
      Real.continuous_sqrt.comp (continuous_const.add continuous_id)
    have hcb : Continuous (fun ε : ℝ ↦ √(B + ε)) :=
      Real.continuous_sqrt.comp (continuous_const.add continuous_id)
    have ha : Tendsto (fun ε : ℝ ↦ √(A + ε)) (𝓝[>] 0) (𝓝 (√A)) := by
      simpa only [add_zero] using (hca.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hb : Tendsto (fun ε : ℝ ↦ √(B + ε)) (𝓝[>] 0) (𝓝 (√B)) := by
      simpa only [add_zero] using (hcb.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact ha.mul hb
  exact ge_of_tendsto htend (Filter.Eventually.mono
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0) fun ε hε ↦ h_eps ε hε)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Operator norm squared of `fderiv ℝ (∇ u) x` is bounded by `hessianFrobNormSq u x`. -/
theorem norm_fderiv_grad_sq_le_hessianFrobNormSq {u : E → ℝ} (hu2 : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 ≤ hessianFrobNormSq u x := by
  set b := stdOrthonormalBasis ℝ E
  set L : E →L[ℝ] E := fderiv ℝ (fun z : E ↦ ∇ u z) x
  have hL_v : ∀ w : E, ‖L w‖ ^ 2 ≤ hessianFrobNormSq u x * ‖w‖ ^ 2 := by
    intro w
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
    have hcomp : L = ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ u) x) :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
        hdu.hasFDerivAt).fderiv
    have hLw_sq : ‖L w‖ ^ 2 = ∑ j : Fin (finrank ℝ E), ⟪b j, L w⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (L w)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hinner : ∀ j : Fin (finrank ℝ E), ⟪b j, L w⟫_ℝ =
        ∑ i : Fin (finrank ℝ E), ⟪b i, w⟫_ℝ * iteratedFDeriv ℝ 2 u x ![b i, b j] := by
      intro j
      have h1 : ⟪b j, L w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x w (b j) := by
        rw [real_inner_comm, hcomp]
        exact InnerProductSpace.toDual_symm_apply
      have hw_repr : w = ∑ i : Fin (finrank ℝ E), ⟪b i, w⟫_ℝ • b i := (b.sum_repr' w).symm
      rw [h1]
      conv_lhs => rw [hw_repr]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDeriv_two_apply]
      rfl
    have hw_sq : ∑ i : Fin (finrank ℝ E), ⟪b i, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hLw_sq]
    calc ∑ j : Fin (finrank ℝ E), ⟪b j, L w⟫_ℝ ^ 2
        = ∑ j : Fin (finrank ℝ E),
            (∑ i : Fin (finrank ℝ E), ⟪b i, w⟫_ℝ * iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hinner j]
      _ ≤ ∑ j : Fin (finrank ℝ E),
            (∑ i : Fin (finrank ℝ E), ⟪b i, w⟫_ℝ ^ 2) *
              (∑ i : Fin (finrank ℝ E), (iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ‖w‖ ^ 2 * ∑ j : Fin (finrank ℝ E),
            ∑ i : Fin (finrank ℝ E), (iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2 := by
          rw [hw_sq, ← Finset.mul_sum]
      _ = hessianFrobNormSq u x * ‖w‖ ^ 2 := by
          rw [hessianFrobNormSq_def, Finset.sum_comm, mul_comm]
  have hL_op : ‖L‖ ≤ √(hessianFrobNormSq u x) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun w ↦ ?_
    have hsq : ‖L w‖ ^ 2 ≤ (√(hessianFrobNormSq u x) * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hessianFrobNormSq_nonneg u x)]
      exact hL_v w
    by_contra! hlt
    have hlt_sq := mul_self_lt_mul_self (by positivity) hlt
    rw [← sq, ← sq] at hlt_sq
    linarith
  calc ‖L‖ ^ 2 ≤ √(hessianFrobNormSq u x) ^ 2 := by gcongr
    _ = hessianFrobNormSq u x := Real.sq_sqrt (hessianFrobNormSq_nonneg u x)

private lemma continuous_sum_finset_sc {ι F : Type*} [TopologicalSpace F]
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

/-- For $u \in C^2(E)$ positive with $\|\nabla u\|^4/u^2 \in L^1$ and
$u \|\nabla^2 \sqrt{u}\|^2 \in L^1$, both $\|\nabla^2 u\|^2$ and $\|D(\nabla u)\|^2$ are
integrable over $(E, \mathrm{volume})$. -/
theorem integrable_hessianFrobNormSq_u_and_norm_fderiv_grad {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x : E, 0 < u x)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    Integrable (hessianFrobNormSq u) volume ∧
      Integrable (fun x : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) volume := by
  set v : E → ℝ := fun y ↦ √(u y)
  set b := stdOrthonormalBasis ℝ E
  have hu2 : ContDiff ℝ 2 u := hu
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 2 v := by
    have hv_eq : v = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu.rpow_const_of_ne fun x ↦ (hu_pos x).ne'
  have hv2 : ContDiff ℝ 2 v := hv_cd
  have hv1 : ContDiff ℝ 1 v := hv_cd.of_le (by norm_num)
  have hhess_cont : Continuous (hessianFrobNormSq u) := by
    have heq : hessianFrobNormSq u = fun x : E ↦
        ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          (iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2 :=
      funext fun x ↦ hessianFrobNormSq_def u x
    rw [heq]
    exact continuous_sum_finset_sc Finset.univ fun i _ ↦
      continuous_sum_finset_sc Finset.univ fun j _ ↦
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
          (hu2.continuous_iteratedFDeriv (m := 2) le_rfl)).pow 2)
  have hpt : ∀ x : E, hessianFrobNormSq u x ≤
      8 * (u x * hessianFrobNormSq v x) + (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
    intro x
    have huv : ∀ y : E, u y = (v y) ^ 2 := fun y ↦ (Real.sq_sqrt (hu_pos y).le).symm
    have hfd_u : ∀ (z : E) (j : Fin (finrank ℝ E)),
        fderiv ℝ u z (b j) = 2 * v z * fderiv ℝ v z (b j) := by
      intro z j
      have hd1 := ((hv1.differentiable one_ne_zero z).hasFDerivAt.pow 2).fderiv
      have heq := congrArg (fun g : E → ℝ ↦ fderiv ℝ g z (b j)) (funext huv)
      rw [heq, hd1]
      simp [smul_eq_mul]
    have hd2_u : ∀ (i j : Fin (finrank ℝ E)),
        iteratedFDeriv ℝ 2 u x ![b i, b j] =
          2 * fderiv ℝ v x (b i) * fderiv ℝ v x (b j) +
            2 * v x * iteratedFDeriv ℝ 2 v x ![b i, b j] := by
      intro i j
      have hd_uv : (fun z : E ↦ fderiv ℝ u z (b j)) =
          fun z : E ↦ 2 * v z * fderiv ℝ v z (b j) := funext fun z ↦ hfd_u z j
      have hd_v : DifferentiableAt ℝ v x := hv1.differentiable one_ne_zero x
      have hd_dv : DifferentiableAt ℝ (fun z : E ↦ fderiv ℝ v z (b j)) x :=
        ((hv2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
          contDiff_const).differentiable one_ne_zero x
      have hd2_eq : iteratedFDeriv ℝ 2 u x ![b i, b j] =
          fderiv ℝ (fun z : E ↦ fderiv ℝ u z (b j)) x (b i) := by
        have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
          (hu2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
        rw [fderiv_clm_apply hdu (differentiableAt_const (b j)), iteratedFDeriv_two_apply]
        simp
      have hd2_veq : iteratedFDeriv ℝ 2 v x ![b i, b j] =
          fderiv ℝ (fun z : E ↦ fderiv ℝ v z (b j)) x (b i) := by
        have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
          (hv2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
        rw [fderiv_clm_apply hdv (differentiableAt_const (b j)), iteratedFDeriv_two_apply]
        simp
      rw [hd2_eq, hd_uv,
        ((hd_v.hasFDerivAt.const_mul 2).fun_mul hd_dv.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hd2_veq]
      ring
    have hsum_ij : hessianFrobNormSq u x ≤
        8 * (∑ i : Fin (finrank ℝ E), (fderiv ℝ v x (b i)) ^ 2) *
          (∑ j : Fin (finrank ℝ E), (fderiv ℝ v x (b j)) ^ 2) +
          8 * (v x) ^ 2 * hessianFrobNormSq v x := by
      rw [hessianFrobNormSq_def, hessianFrobNormSq_def]
      calc ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            (iteratedFDeriv ℝ 2 u x ![b i, b j]) ^ 2
          ≤ ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
              (8 * ((fderiv ℝ v x (b i)) ^ 2 * (fderiv ℝ v x (b j)) ^ 2) +
                8 * ((v x) ^ 2 * (iteratedFDeriv ℝ 2 v x ![b i, b j]) ^ 2)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [hd2_u i j]
            nlinarith [sq_nonneg (2 * fderiv ℝ v x (b i) * fderiv ℝ v x (b j) -
              2 * v x * iteratedFDeriv ℝ 2 v x ![b i, b j])]
        _ = 8 * (∑ i : Fin (finrank ℝ E), (fderiv ℝ v x (b i)) ^ 2) *
              (∑ j : Fin (finrank ℝ E), (fderiv ℝ v x (b j)) ^ 2) +
              8 * (v x) ^ 2 * ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
                (iteratedFDeriv ℝ 2 v x ![b i, b j]) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have hgrad_sq : ∑ i : Fin (finrank ℝ E), (fderiv ℝ v x (b i)) ^ 2 =
        (1 / 4 : ℝ) * (‖∇ u x‖ ^ 2 / u x) := by
      rw [← norm_gradient_sq_eq_sum_fderiv_sq v x, norm_grad_sqrt_sq_eq hu1 hu_pos x]
    have hv_sq : (v x) ^ 2 = u x := Real.sq_sqrt (hu_pos x).le
    rw [hgrad_sq, hv_sq] at hsum_ij
    have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      rw [div_pow, ← pow_mul]
    linarith [hpow4]
  have hhess_int : Integrable (hessianFrobNormSq u) volume := by
    refine ((hint4.const_mul 8).add (hint3.const_mul (1 / 2 : ℝ))).mono'
      hhess_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hessianFrobNormSq_nonneg u x)]
    exact hpt x
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  refine ⟨hhess_int, hhess_int.mono'
    (((hgrad_cd.continuous_fderiv one_ne_zero).norm).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_fderiv_grad_sq_le_hessianFrobNormSq hu2 x

end L2HessianBounds

end Papers.arxiv_2601_12944
