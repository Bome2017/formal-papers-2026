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

public import Papers.arxiv_2601_12944.FunctionalInequalities
public import Papers.arxiv_2601_12944.TimeDerivatives

/-!
# Heat-Flow Weighted Bochner Identities and Integrability

Integrated $\sqrt{u_t}$-Bochner identities along the heat flow $u_t = \phi_t^{1/(1+\delta)}$ and
$v_t = \sqrt{u_t}$ together with their one-dimensional specialization and weighted Sobolev
integrability estimates:
- `integrable_transformedDensity_bochner_terms`: $L^2(\Delta u_t)$, cross term
  $\Delta u_t \|\nabla u_t\|^2 / u_t \in L^1$, and $\|\nabla u_t\|^4 / u_t^2 \in L^1$;
- `three_mul_integral_laplacian_mul_norm_grad_sq_div`;
- `integral_laplacian_mul_norm_grad_sq_div_eq`;
- `three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one`.

## Main declarations

- `hessianFrobNormSq_le_sq_norm_iteratedFDeriv`, `continuous_hessianFrobNormSq`.
- `integrable_transformedDensity_bochner_terms`.
- `three_mul_integral_laplacian_mul_norm_grad_sq_div`.
- `integral_laplacian_mul_norm_grad_sq_div_eq`.
- `three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary $\sqrt{u_t}$ Bochner identities and integrability estimates supporting
    `HeatFlowSharpBounds` (and `\eqref{eq:one-dimensional-3A-B}`).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section IntegrabilityHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma continuous_sum_finset_hb {ι F : Type*} [TopologicalSpace F]
    (s : Finset ι) {f : ι → F → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : F ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x : F ↦ ∑ i ∈ insert a s, f i x) =
        fun x : F ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise Frobenius-norm-squared bound for `hessianFrobNormSq w x` in terms of
`‖iteratedFDeriv ℝ 2 w x‖ ^ 2`. -/
theorem hessianFrobNormSq_le_sq_norm_iteratedFDeriv (w : E → ℝ) (x : E) :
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
        calc (iteratedFDeriv ℝ 2 w x ![b i, b j]) ^ 2
            = |iteratedFDeriv ℝ 2 w x ![b i, b j]| ^ 2 := (sq_abs _).symm
          _ ≤ ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 := by gcongr
    _ = (finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 2 w x‖ ^ 2 := by
        simp [sq]
        ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `hessianFrobNormSq w` for any $C^2$ function $w : E \to \mathbb{R}$. -/
theorem continuous_hessianFrobNormSq {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (hessianFrobNormSq w) := by
  have heq : hessianFrobNormSq w = fun x : E ↦
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        (iteratedFDeriv ℝ 2 w x
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) ^ 2 :=
    funext fun x ↦ hessianFrobNormSq_def w x
  rw [heq]
  exact continuous_sum_finset_hb Finset.univ fun i _ ↦
    continuous_sum_finset_hb Finset.univ fun j _ ↦
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]).continuous.comp
        (hw.continuous_iteratedFDeriv (m := 2) le_rfl)).pow 2)

/-- Integrability of the three core Bochner densities $(\Delta u_t)^2$,
$\Delta u_t \|\nabla u_t\|^2 / u_t$, and $\|\nabla u_t\|^4 / u_t^2$ for $-1 < \delta \le 1$ and
$t > 0$. -/
theorem integrable_transformedDensity_bochner_terms {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let u := transformedDensity δ φ₀ t
    Integrable (fun x : E ↦ (Δ u x) ^ 2) volume ∧
    Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume ∧
    Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume := by
  intro u
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < u x := transformedDensity_pos hφ δ ht
  obtain ⟨_, _, H₂, Hq, _, _, hH₂_int, hHq_int, hbd_t⟩ :=
    exists_s_uniform_transformedDensity_sq_bounds hφ hδ0 hδ1 ht
  have ht_ball : t ∈ ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
  have hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume :=
    hH₂_int.mono' (hu2.continuous_laplacian.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hbd_t t ht_ball x).2.2.1)
  have hint2 : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) volume := by
    have hgrad_cont : Continuous (∇ u) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    refine (hH₂_int.add hHq_int).mono'
      ((hu2.continuous_laplacian.mul
        ((hgrad_cont.norm.pow 2).div hu_cd.continuous fun x ↦
          (hu_pos x).ne')).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    obtain ⟨_, _, hb2, hbq⟩ := hbd_t t ht_ball x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Δ u x| - |‖∇ u x‖ ^ 2 / u x|),
      sq_abs (Δ u x), sq_abs (‖∇ u x‖ ^ 2 / u x)]
  have hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume := by
    have hgrad_cont : Continuous (∇ u) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    refine hHq_int.mono'
      (((hgrad_cont.norm.pow 4).div (hu_cd.continuous.pow 2)
        fun x ↦ pow_ne_zero 2 (hu_pos x).ne').aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)),
      show ‖∇ u x‖ ^ 4 / (u x) ^ 2 = (‖∇ u x‖ ^ 2 / u x) ^ 2 by rw [div_pow, ← pow_mul]]
    exact (hbd_t t ht_ball x).2.2.2
  exact ⟨hint1, hint2, hint3⟩

private lemma integrable_transformedDensity_mul_norm_iteratedFDeriv_sqrt_sq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    Integrable (fun x : E ↦ transformedDensity δ φ₀ t x *
      ‖iteratedFDeriv ℝ m (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x‖ ^ 2) volume := by
  set u := transformedDensity δ φ₀ t
  set v : E → ℝ := fun y ↦ √(u y)
  have h1d_pos : 0 < 1 + δ := by linarith
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu3 : ContDiff ℝ 3 u := hu_cd.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 3 v := by
    have hv_eq : v = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu3.rpow_const_of_ne fun x ↦ (transformedDensity_pos hφ δ ht x).ne'
  have hcont : Continuous (fun x : E ↦ u x * ‖iteratedFDeriv ℝ m v x‖ ^ 2) :=
    hu_cd.continuous.mul
      (((hv_cd.continuous_iteratedFDeriv (m := m) (by norm_cast)).norm).pow 2)
  rcases le_or_gt δ 0 with hδ_le | hδ_gt
  · set M_u := ((4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)) ^ ((1 : ℝ) / (1 + δ))
    have hu_le : ∀ x : E, u x ≤ M_u := fun x ↦ by
      dsimp only [u]
      rw [transformedDensity_apply]
      exact rpow_le_rpow (heatFlow_nonneg hφ ht x) (heatFlow_le hφ ht x) (by positivity)
    have hd_int : Integrable (fun x : E ↦ ‖iteratedFDeriv ℝ m v x‖ ^ 2) volume := by
      refine (integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow hφ hδ0 ht
        (p := 2) (by linarith) (m := m) hm1 hm3).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [v, u]
      rw [← Real.rpow_natCast]
      norm_num
    refine (hd_int.const_mul M_u).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (transformedDensity_nonneg hφ δ ht x)
      (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hu_le x) (sq_nonneg _)
  · set p' := (1 + δ) / δ
    set q' := 1 + δ
    have hpq : Real.HolderConjugate p' q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp only [p']; rw [one_lt_div hδ_gt]; linarith, ?_⟩
      dsimp only [p', q']
      field_simp [hδ_gt.ne', h1d_pos.ne']
      ring
    have hu_p'_int : Integrable (fun x : E ↦ (u x) ^ p') volume := by
      refine (integrable_heatFlow_rpow hφ ht (r := 1 / δ)
        ((one_le_div hδ_gt).mpr hδ1)).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u, p']
      rw [transformedDensity_apply, ← Real.rpow_mul (heatFlow_nonneg hφ ht x)]
      congr 1
      field_simp [hδ_gt.ne', h1d_pos.ne']
    have hd_q'_int : Integrable (fun x : E ↦ (‖iteratedFDeriv ℝ m v x‖ ^ 2) ^ q') volume := by
      refine (integrable_norm_iteratedFDeriv_sqrt_transformedDensity_rpow hφ hδ0 ht
        (p := 2 * q') le_rfl (m := m) hm1 hm3).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [v, u]
      rw [← Real.rpow_natCast
          (‖iteratedFDeriv ℝ m (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x‖),
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    refine ((hu_p'_int.div_const p').add (hd_q'_int.div_const q')).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (transformedDensity_nonneg hφ δ ht x)
      (sq_nonneg _))]
    exact Real.young_inequality_of_nonneg (transformedDensity_nonneg hφ δ ht x) (sq_nonneg _) hpq

private lemma integrable_transformedDensity_mul_hessianFrobNormSq_sqrt {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ transformedDensity δ φ₀ t x *
      hessianFrobNormSq (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x) volume := by
  set u := transformedDensity δ φ₀ t
  set v : E → ℝ := fun y ↦ √(u y)
  have hu_cd := contDiff_transformedDensity hφ δ ht
  have hu2 : ContDiff ℝ 2 u := hu_cd.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 2 v := by
    have hv_eq : v = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu2.rpow_const_of_ne fun x ↦ (transformedDensity_pos hφ δ ht x).ne'
  have hd2_int := integrable_transformedDensity_mul_norm_iteratedFDeriv_sqrt_sq
    hφ hδ0 hδ1 ht (m := 2) (by norm_num) (by norm_num)
  refine (hd2_int.const_mul ((finrank ℝ E : ℝ) ^ 2)).mono'
    (hu_cd.continuous.mul (continuous_hessianFrobNormSq hv_cd)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (transformedDensity_nonneg hφ δ ht x)
    (hessianFrobNormSq_nonneg v x))]
  calc u x * hessianFrobNormSq v x
      ≤ u x * ((finrank ℝ E : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 2 v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hessianFrobNormSq_le_sq_norm_iteratedFDeriv v x)
          (transformedDensity_nonneg hφ δ ht x)
    _ = (finrank ℝ E : ℝ) ^ 2 * (u x * ‖iteratedFDeriv ℝ 2 v x‖ ^ 2) := by ring

end IntegrabilityHelpers

section HeatFlowBochnerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Auxiliary heat-flow $\sqrt{u}$-Bochner identity I**: for $-1 < \delta \le 1$, $t > 0$,
and any probability density $\phi_0$,
$$3\int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx =
  \int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx +
  8\int_E u_t(x) \|\nabla^2 v_t(x)\|^2\,dx -
  8\int_E u_t(x) (\Delta v_t(x))^2\,dx,$$
where $v_t = \sqrt{u_t}$. -/
theorem three_mul_integral_laplacian_mul_norm_grad_sq_div {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    3 * (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2) +
        8 * (∫ x : E, transformedDensity δ φ₀ t x *
          hessianFrobNormSq (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x) -
        8 * (∫ x : E, transformedDensity δ φ₀ t x *
          (Δ (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x) ^ 2) := by
  have hu2 : ContDiff ℝ 2 (transformedDensity δ φ₀ t) :=
    (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < transformedDensity δ φ₀ t x := transformedDensity_pos hφ δ ht
  obtain ⟨hint1, _, hint3⟩ := integrable_transformedDensity_bochner_terms hφ hδ0 hδ1 ht
  have hint4 := integrable_transformedDensity_mul_hessianFrobNormSq_sqrt hφ hδ0 hδ1 ht
  exact (general_integral_laplacian_mul_norm_grad_sq_div hu2 hu_pos hint1 hint3 hint4).1

/-- **Auxiliary heat-flow $\sqrt{u}$-Bochner identity II**: for $-1 < \delta \le 1$, $t > 0$,
and any probability density $\phi_0$,
$$\int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx =
  \frac{1}{2}\int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx +
  8\int_E u_t(x) \|\nabla^2 v_t(x)\|^2\,dx -
  2\int_E (\Delta u_t(x))^2\,dx.$$ -/
theorem integral_laplacian_mul_norm_grad_sq_div_eq {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      (1 / 2 : ℝ) * (∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 /
          (transformedDensity δ φ₀ t x) ^ 2) +
        8 * (∫ x : E, transformedDensity δ φ₀ t x *
          hessianFrobNormSq (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x) -
        2 * (∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2) := by
  have hu2 : ContDiff ℝ 2 (transformedDensity δ φ₀ t) :=
    (contDiff_transformedDensity hφ δ ht).of_le (by norm_num)
  have hu_pos : ∀ x : E, 0 < transformedDensity δ φ₀ t x := transformedDensity_pos hφ δ ht
  obtain ⟨hint1, _, hint3⟩ := integrable_transformedDensity_bochner_terms hφ hδ0 hδ1 ht
  have hint4 := integrable_transformedDensity_mul_hessianFrobNormSq_sqrt hφ hδ0 hδ1 ht
  exact (general_integral_laplacian_mul_norm_grad_sq_div hu2 hu_pos hint1 hint3 hint4).2

/-- **One-dimensional identity `\eqref{eq:one-dimensional-3A-B}`**: in dimension $d = 1$
(`finrank ℝ E = 1`), $\|\nabla^2 v_t\|^2 = (\Delta v_t)^2$, so
$$3\int_E \Delta u_t(x) \frac{\|\nabla u_t(x)\|^2}{u_t(x)}\,dx =
  \int_E \frac{\|\nabla u_t(x)\|^4}{u_t(x)^2}\,dx.$$ -/
theorem three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ0 : -1 < δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    3 * (∫ x : E, Δ (transformedDensity δ φ₀ t) x *
        (‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2 / transformedDensity δ φ₀ t x)) =
      ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 / (transformedDensity δ φ₀ t x) ^ 2 := by
  have heq36 := three_mul_integral_laplacian_mul_norm_grad_sq_div hφ hδ0 hδ1 ht
  have h1d : ∀ x : E,
      hessianFrobNormSq (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x =
        (Δ (fun y : E ↦ √(transformedDensity δ φ₀ t y)) x) ^ 2 :=
    fun x ↦ hessianFrobNormSq_finrank_one hd _ x
  simp_rw [h1d] at heq36
  linarith

end HeatFlowBochnerIdentities

end Papers.arxiv_2601_12944
