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

public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Papers.arxiv_2601_12944.GeneralBochner

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Flat-Torus Bochner Identities and Functional Inequality

Establishes auxiliary weighted Bochner identities and a fourth-order gradient-to-Laplacian
functional inequality on the flat $d$-torus $\mathbb{T}^d$ (modeled by
`MeasureTheory.IsZPeriodic` on `MeasureTheory.unitCube d`) for every positive $C^2$ periodic
function `u : EuclideanSpace ℝ (Fin d) → ℝ`:
- First proved for $C^3$ periodic functions via `MeasureTheory.integral_unitCube_fderiv_mul_eq_neg`
  and the general integration-by-parts Bochner formula (`bochner_of_ibp`);
- Extended unconditionally to $C^2$ positive periodic functions by $C^2$-uniform shrinking
  mollification (`tendstoUniformlyOn_shrinking_mollify_closedBall`) preserving $\mathbb{Z}^d$
  periodicity (`IsZPeriodic.convolution_right`) and dominated convergence on
  `MeasureTheory.unitCube d`.

## Main declarations

- `torus_integral_laplacian_mul_norm_grad_sq_div`.
- `torus_integral_norm_grad_pow_four_div_sq_le`.
- `general_integral_laplacian_mul_norm_grad_sq_div`,
  `general_integral_norm_grad_pow_four_div_sq_le` (re-exported from `GeneralBochner`).

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary flat-torus $C^2(\mathbb{T}^d)$ Bochner identities and functional inequality
    complementing `HeatFlowSharpBounds`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section FlatTorusInequality

private lemma continuous_sum_finset_fi {ι F : Type*} [TopologicalSpace F]
    (s : Finset ι) {f : ι → F → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : F ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x : F ↦ ∑ i ∈ insert a s, f i x) = fun x : F ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_fi {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) = fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_gradient_eq_sum_basisFun {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ f x, ∇ g x⟫_ℝ = ∑ i : Fin d,
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← b.sum_inner_mul_inner (∇ f x) (∇ g x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gradient]
  rw [real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]

private lemma norm_gradient_sq_eq_sum_basisFun {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ f x‖ ^ 2 = ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum_basisFun]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuous_integrableOn_unitCube {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f (MeasureTheory.unitCube d) volume :=
  hf.continuousOn.integrableOn_compact (MeasureTheory.isCompact_unitCube d)

private lemma integrable_and_integral_finset_sum_fi {ι F : Type*}
    [MeasurableSpace F] {μ : Measure F} (s : Finset ι) {f : ι → F → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : F ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x : F, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x : F, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfun : (fun x : F ↦ ∑ i ∈ insert a s, f i x) =
        f a + fun x : F ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact ha_int.add hint_s
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s, heq_s]

private lemma continuous_hessianFrobNormSq_fi {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 w) :
    Continuous (hessianFrobNormSq w) := by
  have heq : hessianFrobNormSq w = fun x ↦
      ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
          (iteratedFDeriv ℝ 2 w x
            ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
              stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) j]) ^ 2 :=
    funext fun x ↦ hessianFrobNormSq_def w x
  rw [heq]
  exact continuous_sum_finset_fi Finset.univ fun i _ ↦
    continuous_sum_finset_fi Finset.univ fun j _ ↦
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ _) ℝ
        ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) i,
          stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)) j]).continuous.comp
        (hw.continuous_iteratedFDeriv (m := 2) le_rfl)).pow 2)

private lemma bochner_of_ibp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {u : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) μ)
    (hint2 : Integrable (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) μ)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) μ)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) μ)
    (hint5 : Integrable (fun x : E ↦ u x * Δ (fun y : E ↦ ‖∇ (fun z : E ↦ √(u z)) y‖ ^ 2) x) μ)
    (hibp1 : ∫ x : E, Δ u x * ‖∇ (fun y : E ↦ √(u y)) x‖ ^ 2 ∂μ =
      ∫ x : E, u x * Δ (fun y : E ↦ ‖∇ (fun z : E ↦ √(u z)) y‖ ^ 2) x ∂μ)
    (hibp2 : ∫ x : E, u x * ⟪∇ (Δ (fun y : E ↦ √(u y))) x, ∇ (fun y : E ↦ √(u y)) x⟫_ℝ ∂μ =
      -∫ x : E, u x * (Δ (fun y : E ↦ √(u y)) x) ^ 2 ∂μ -
        ∫ x : E, Δ (fun y : E ↦ √(u y)) x * ⟪∇ (fun y : E ↦ √(u y)) x, ∇ u x⟫_ℝ ∂μ) :
    3 * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ =
      ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ +
        8 * ∫ x : E, u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x ∂μ -
        8 * ∫ x : E, u x * (Δ (fun y : E ↦ √(u y)) x) ^ 2 ∂μ ∧
    ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ =
      (1 / 2 : ℝ) * ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ +
        8 * ∫ x : E, u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x ∂μ -
        2 * ∫ x : E, (Δ u x) ^ 2 ∂μ := by
  set v : E → ℝ := fun y ↦ √(u y)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 3 v := by
    have hv_eq : v = fun y : E ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu.rpow_const_of_ne fun x ↦ (hu_pos x).ne'
  have h8lap_sq : 8 * ∫ x : E, u x * (Δ v x) ^ 2 ∂μ =
      2 * ∫ x : E, (Δ u x) ^ 2 ∂μ - 2 * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ +
        (1 / 2 : ℝ) * ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    have hpt : (fun x : E ↦ 8 * (u x * (Δ v x) ^ 2)) =
        fun x : E ↦ (2 * (Δ u x) ^ 2 - 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x))) +
          (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) := by
      ext x
      have h := eight_mul_u_mul_laplacian_sqrt_sq_eq hu2 hu_pos x
      dsimp only [v]
      linarith
    have hadd := integral_add ((hint1.const_mul 2).sub (hint2.const_mul 2))
      (hint3.const_mul (1 / 2 : ℝ))
    have hsub := integral_sub (hint1.const_mul 2) (hint2.const_mul 2)
    have hc1 : ∫ x : E, (2 : ℝ) * (Δ u x) ^ 2 ∂μ = 2 * ∫ x : E, (Δ u x) ^ 2 ∂μ :=
      integral_const_mul _ _
    have hc2 : ∫ x : E, (2 : ℝ) * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) ∂μ =
        2 * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ :=
      integral_const_mul _ _
    have hc3 : ∫ x : E, (1 / 2 : ℝ) * (‖∇ u x‖ ^ 4 / (u x) ^ 2) ∂μ =
        (1 / 2 : ℝ) * ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ :=
      integral_const_mul _ _
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [hpt, hadd, hsub, hc1, hc2, hc3]
  have h8cross : 8 * ∫ x : E, Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ ∂μ =
      2 * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ -
        ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    have hpt : (fun x : E ↦ 8 * (Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ)) =
        fun x : E ↦ 2 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      ext x
      have h := eight_mul_laplacian_sqrt_mul_inner_eq hu2 hu_pos x
      dsimp only [v]
      linarith
    rw [hpt, integral_sub (hint2.const_mul 2) hint3, integral_const_mul]
  have hinner_v_int : Integrable (fun x : E ↦ u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) μ := by
    have hpt : (fun x : E ↦ u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) =
        fun x : E ↦ (1 / 2 : ℝ) * (u x * Δ (fun y : E ↦ ‖∇ v y‖ ^ 2) x) -
          u x * hessianFrobNormSq v x := by
      ext x
      have hb := half_laplacian_norm_gradient_sq_eq hv_cd x
      have h2 : ⟪∇ (Δ v) x, ∇ v x⟫_ℝ =
          (1 / 2 : ℝ) * Δ (fun y : E ↦ ‖∇ v y‖ ^ 2) x - hessianFrobNormSq v x := by
        linarith
      rw [h2]
      ring
    rw [hpt]
    exact (hint5.const_mul _).sub hint4
  have hstep1 : ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ =
      4 * ∫ x : E, u x * Δ (fun y : E ↦ ‖∇ v y‖ ^ 2) x ∂μ := by
    have hpt : (fun x : E ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
        fun x : E ↦ 4 * (Δ u x * ‖∇ v x‖ ^ 2) := by
      ext x
      have h := norm_grad_sqrt_sq_eq hu1 hu_pos x
      dsimp only [v]
      rw [h]
      ring
    rw [hpt, integral_const_mul, hibp1]
  have hstep2 : 4 * ∫ x : E, u x * Δ (fun y : E ↦ ‖∇ v y‖ ^ 2) x ∂μ =
      8 * ∫ x : E, u x * hessianFrobNormSq v x ∂μ +
        8 * ∫ x : E, u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ ∂μ := by
    have hpt : (fun x : E ↦ 4 * (u x * Δ (fun y : E ↦ ‖∇ v y‖ ^ 2) x)) =
        fun x : E ↦ 8 * (u x * hessianFrobNormSq v x) +
          8 * (u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) := by
      ext x
      have hb := half_laplacian_norm_gradient_sq_eq hv_cd x
      have h2 : Δ (fun z : E ↦ ‖∇ v z‖ ^ 2) x =
          2 * (hessianFrobNormSq v x + ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) := by linarith
      rw [h2]
      ring
    rw [← integral_const_mul, hpt, integral_add (hint4.const_mul 8) (hinner_v_int.const_mul 8),
      integral_const_mul, integral_const_mul]
  have heq36 : 3 * ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ =
      ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ +
        8 * ∫ x : E, u x * hessianFrobNormSq v x ∂μ -
        8 * ∫ x : E, u x * (Δ v x) ^ 2 ∂μ := by
    linarith
  have heq37 : ∫ x : E, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ =
      (1 / 2 : ℝ) * ∫ x : E, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ +
        8 * ∫ x : E, u x * hessianFrobNormSq v x ∂μ -
        2 * ∫ x : E, (Δ u x) ^ 2 ∂μ := by
    linarith
  exact ⟨heq36, heq37⟩

private lemma torus_ibp_identities {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 3 u) (hu_pos : ∀ x, 0 < u x)
    (hu_per : MeasureTheory.IsZPeriodic u) :
    let μ_T : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (MeasureTheory.unitCube d)
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ √(u y)
    Integrable (fun x ↦ (Δ u x) ^ 2) μ_T ∧
    Integrable (fun x ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) μ_T ∧
    Integrable (fun x ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) μ_T ∧
    Integrable (fun x ↦ u x * hessianFrobNormSq v x) μ_T ∧
    Integrable (fun x ↦ u x * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) μ_T ∧
    (∫ x, Δ u x * ‖∇ v x‖ ^ 2 ∂μ_T = ∫ x, u x * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x ∂μ_T) ∧
    (∫ x, u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ ∂μ_T =
      -∫ x, u x * (Δ v x) ^ 2 ∂μ_T - ∫ x, Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ ∂μ_T) := by
  intro μ_T v
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i : Fin d, b i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply (Fin d) ℝ
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv_cd : ContDiff ℝ 3 v := by
    have hv_eq : v = fun y ↦ (u y) ^ ((1 : ℝ) / 2) := funext fun y ↦ Real.sqrt_eq_rpow (u y)
    rw [hv_eq]
    exact hu.rpow_const_of_ne fun x ↦ (hu_pos x).ne'
  have hv_per : MeasureTheory.IsZPeriodic v := hu_per.comp Real.sqrt
  have hibp_coord : ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      MeasureTheory.IsZPeriodic f → MeasureTheory.IsZPeriodic g →
      ∀ i : Fin d,
        ∫ x, f x * fderiv ℝ g x (b i) ∂μ_T = -∫ x, fderiv ℝ f x (b i) * g x ∂μ_T := by
    intro f g hf hg hfp hgp i
    rw [hb i]
    linarith [MeasureTheory.integral_unitCube_fderiv_mul_eq_neg hf hg hfp hgp i]
  have hw_cd : ContDiff ℝ 2 (fun y ↦ ‖∇ v y‖ ^ 2) := by
    have heq : (fun y ↦ ‖∇ v y‖ ^ 2) = fun y ↦ ∑ i : Fin d, (fderiv ℝ v y (b i)) ^ 2 :=
      funext fun y ↦ norm_gradient_sq_eq_sum_basisFun v y
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      ((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 2 _).clm_apply contDiff_const).pow 2
  have hibp1 : ∫ x, Δ u x * ‖∇ v x‖ ^ 2 ∂μ_T =
      ∫ x, u x * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x ∂μ_T := by
    set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2
    have hw_per : MeasureTheory.IsZPeriodic w := by
      intro x k
      have heq : w = fun y ↦ ∑ j : Fin d, (fderiv ℝ v y (b j)) ^ 2 :=
        funext fun y ↦ norm_gradient_sq_eq_sum_basisFun v y
      rw [heq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp := hv_per.fderiv_apply (b j) x k
      dsimp only at hp
      rw [hp]
    have h1 : (fun x ↦ Δ u x * w x) = fun x ↦ ∑ i : Fin d,
        fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x (b i) * w x := by
      ext x
      have hd2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((hu2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd2, Finset.sum_mul]
    have h2 : (fun x ↦ u x * Δ w x) = fun x ↦ ∑ i : Fin d,
        u x * fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) x (b i) := by
      ext x
      have hd2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
        ((hw_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd2, Finset.mul_sum]
    have hint_a : ∀ i : Fin d,
        Integrable (fun x ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) x (b i) * w x) μ_T :=
      fun i ↦ continuous_integrableOn_unitCube
        ((((hu2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
          contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
          hw_cd.continuous)
    have hint_b : ∀ i : Fin d,
        Integrable (fun x ↦ u x * fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) x (b i)) μ_T :=
      fun i ↦ continuous_integrableOn_unitCube
        (hu.continuous.mul
          ((((hw_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
            contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const))
    rw [h1, h2, (integrable_and_integral_finset_sum_fi Finset.univ fun i _ ↦ hint_a i).2,
      (integrable_and_integral_finset_sum_fi Finset.univ fun i _ ↦ hint_b i).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_cd : ContDiff ℝ 1 (fun z ↦ fderiv ℝ u z (b i)) :=
      (hu2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply contDiff_const
    have hwi_cd : ContDiff ℝ 1 (fun z ↦ fderiv ℝ w z (b i)) :=
      (hw_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply contDiff_const
    have hui_per : MeasureTheory.IsZPeriodic (fun z ↦ fderiv ℝ u z (b i)) :=
      hu_per.fderiv_apply (b i)
    have hwi_per : MeasureTheory.IsZPeriodic (fun z ↦ fderiv ℝ w z (b i)) :=
      hw_per.fderiv_apply (b i)
    have s1 := hibp_coord hui_cd (hw_cd.of_le (by norm_num)) hui_per hw_per i
    have s2 := hibp_coord hu1 hwi_cd hu_per hwi_per i
    linarith
  have hibp2 : ∫ x, u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ ∂μ_T =
      -∫ x, u x * (Δ v x) ^ 2 ∂μ_T - ∫ x, Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ ∂μ_T := by
    have hlapv_cd : ContDiff ℝ 1 (Δ v) := hv_cd.laplacian (by norm_num)
    have hlapv_per : MeasureTheory.IsZPeriodic (Δ v) := by
      intro x k
      have hshift : (fun y : EuclideanSpace ℝ (Fin d) ↦
          v (y + WithLp.toLp 2 (fun i ↦ (k i : ℝ)))) = v :=
        funext fun y ↦ hv_per y k
      have hlap_shift := congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦ Δ g x) hshift
      simpa [TauCeti.laplacian_comp_add_right] using hlap_shift
    have hlhs : (fun x ↦ u x * ⟪∇ (Δ v) x, ∇ v x⟫_ℝ) = fun x ↦ ∑ i : Fin d,
        (u x * fderiv ℝ v x (b i)) * fderiv ℝ (Δ v) x (b i) := by
      ext x
      rw [inner_gradient_eq_sum_basisFun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrhs1 : (fun x ↦ u x * (Δ v x) ^ 2) = fun x ↦ ∑ i : Fin d,
        (u x * fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i)) * Δ v x := by
      ext x
      have hd2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
        ((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x
      have heq : Δ v x = ∑ i : Fin d, fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i) :=
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd2
      calc u x * (Δ v x) ^ 2 = (u x * Δ v x) * Δ v x := by ring
        _ = (u x * ∑ i : Fin d, fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i)) * Δ v x := by
            congr 2
        _ = ∑ i : Fin d, (u x * fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i)) * Δ v x := by
            rw [Finset.mul_sum, Finset.sum_mul]
    have hrhs2 : (fun x ↦ Δ v x * ⟪∇ v x, ∇ u x⟫_ℝ) = fun x ↦ ∑ i : Fin d,
        (fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) * Δ v x := by
      ext x
      rw [inner_gradient_eq_sum_basisFun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hint_l : ∀ i : Fin d,
        Integrable (fun x ↦ (u x * fderiv ℝ v x (b i)) * fderiv ℝ (Δ v) x (b i)) μ_T := fun i ↦
      continuous_integrableOn_unitCube
        ((hu.continuous.mul ((hv_cd.continuous_fderiv (by norm_num)).clm_apply
          continuous_const)).mul
          ((hlapv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    have hint_r1 : ∀ i : Fin d,
        Integrable (fun x ↦ (u x * fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i)) * Δ v x) μ_T :=
      fun i ↦ continuous_integrableOn_unitCube
        ((hu.continuous.mul
          ((((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
            contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
          hlapv_cd.continuous)
    have hint_r2 : ∀ i : Fin d,
        Integrable (fun x ↦ (fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) * Δ v x) μ_T := fun i ↦
      continuous_integrableOn_unitCube
        ((((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          ((hv_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const)).mul
          hlapv_cd.continuous)
    rw [hlhs, hrhs1, hrhs2,
      (integrable_and_integral_finset_sum_fi Finset.univ fun i _ ↦ hint_l i).2,
      (integrable_and_integral_finset_sum_fi Finset.univ fun i _ ↦ hint_r1 i).2,
      (integrable_and_integral_finset_sum_fi Finset.univ fun i _ ↦ hint_r2 i).2,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set f_i : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u z * fderiv ℝ v z (b i)
    have hfi_cd : ContDiff ℝ 1 f_i :=
      hu1.mul ((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply contDiff_const)
    have hfi_per : MeasureTheory.IsZPeriodic f_i := hu_per.mul (hv_per.fderiv_apply (b i))
    have hfi_deriv : ∀ x, fderiv ℝ f_i x (b i) =
        fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
          u x * fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i) := by
      intro x
      have hf1 := (hu1.differentiable one_ne_zero x).hasFDerivAt
      have hf2 := (((hv_cd.fderiv_right (by norm_num) : ContDiff ℝ 1 _).clm_apply
        (contDiff_const (c := b i))).differentiable one_ne_zero x).hasFDerivAt
      rw [(hf1.fun_mul hf2).fderiv]
      simp [add_comm, mul_comm]
    have hibp_i := hibp_coord hfi_cd hlapv_cd hfi_per hlapv_per i
    have hrew : (fun x ↦ fderiv ℝ f_i x (b i) * Δ v x) =
        fun x ↦ (u x * fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) x (b i)) * Δ v x +
          (fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) * Δ v x := by
      ext x
      rw [hfi_deriv x]
      ring
    rw [hrew, integral_add (hint_r1 i) (hint_r2 i)] at hibp_i
    linarith
  have hint1 : Integrable (fun x ↦ (Δ u x) ^ 2) μ_T :=
    continuous_integrableOn_unitCube (hu2.continuous_laplacian.pow 2)
  have hint2 : Integrable (fun x ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) μ_T := by
    have hgrad_cont : Continuous (∇ u) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hu.continuous_fderiv (by norm_num))
    exact continuous_integrableOn_unitCube
      (hu2.continuous_laplacian.mul
        ((hgrad_cont.norm.pow 2).div hu.continuous fun x ↦ (hu_pos x).ne'))
  have hint3 : Integrable (fun x ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) μ_T := by
    have hgrad_cont : Continuous (∇ u) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hu.continuous_fderiv (by norm_num))
    exact continuous_integrableOn_unitCube
      ((hgrad_cont.norm.pow 4).div (hu.continuous.pow 2) fun x ↦ pow_ne_zero 2 (hu_pos x).ne')
  have hint4 : Integrable (fun x ↦ u x * hessianFrobNormSq v x) μ_T :=
    continuous_integrableOn_unitCube
      (hu.continuous.mul (continuous_hessianFrobNormSq_fi (hv_cd.of_le (by norm_num))))
  have hint5 : Integrable (fun x ↦ u x * Δ (fun y ↦ ‖∇ v y‖ ^ 2) x) μ_T :=
    continuous_integrableOn_unitCube (hu.continuous.mul hw_cd.continuous_laplacian)
  exact ⟨hint1, hint2, hint3, hint4, hint5, hibp1, hibp2⟩

private theorem torus_integral_laplacian_mul_norm_grad_sq_div_three {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 3 u) (hu_pos : ∀ x, 0 < u x)
    (hu_per : MeasureTheory.IsZPeriodic u) :
    3 * (∫ x in MeasureTheory.unitCube d, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (∫ x in MeasureTheory.unitCube d, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x in MeasureTheory.unitCube d, u x * hessianFrobNormSq (fun y ↦ √(u y)) x) -
        8 * (∫ x in MeasureTheory.unitCube d, u x * (Δ (fun y ↦ √(u y)) x) ^ 2) ∧
    (∫ x in MeasureTheory.unitCube d, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (1 / 2 : ℝ) * (∫ x in MeasureTheory.unitCube d, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x in MeasureTheory.unitCube d, u x * hessianFrobNormSq (fun y ↦ √(u y)) x) -
        2 * (∫ x in MeasureTheory.unitCube d, (Δ u x) ^ 2) := by
  obtain ⟨hint1, hint2, hint3, hint4, hint5, hibp1, hibp2⟩ := torus_ibp_identities hu hu_pos hu_per
  exact bochner_of_ibp hu hu_pos hint1 hint2 hint3 hint4 hint5 hibp1 hibp2

private lemma unitCube_subset_closedBall_sqrt (d : ℕ) :
    MeasureTheory.unitCube d ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ) + 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle_sqrt : ‖x‖ ≤ √(d : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      nlinarith [hi.1, hi.2]
    simpa using hsum
  linarith

private lemma abs_sub_le_norm_iteratedFDeriv_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : E → ℝ) (x : E) :
    |f x - g x| ≤ ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ := by
  have h0 : |f x - g x| =
      ‖(iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x) Fin.elim0‖ := by
    rw [Real.norm_eq_abs]
    simp [iteratedFDeriv_zero_apply]
  rw [h0]
  simpa using (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x).le_opNorm Fin.elim0

private lemma norm_fderiv_sub_le_iteratedFDeriv_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : E → ℝ) (x : E) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have heq : (fderiv ℝ f x - fderiv ℝ g x) v =
      (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x) ![v] := by
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  simpa [Fin.prod_univ_one] using
    (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x).le_opNorm ![v]

private lemma abs_laplacian_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f g : E → ℝ) (x : E) :
    |Δ f x - Δ g x| ≤ (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_traceL_iteratedFDeriv, laplacian_eq_traceL_iteratedFDeriv]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply, ← Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin (finrank ℝ E),
        (iteratedFDeriv ℝ 2 f x ![b i, b i] - iteratedFDeriv ℝ 2 g x ![b i, b i])‖
      ≤ ∑ i : Fin (finrank ℝ E),
          ‖(iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x) ![b i, b i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Fin.prod_univ_two, b.norm_eq_one i] using
          (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x).le_opNorm ![b i, b i]
    _ = (finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by simp

/-- **Flat torus $\sqrt{u}$-Bochner identities**: the two auxiliary $\sqrt{u}$-Bochner identities
hold for every $C^2$ positive $\mathbb{Z}^d$-periodic function $u$ on $\mathbb{T}^d$. -/
theorem torus_integral_laplacian_mul_norm_grad_sq_div {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hu_per : MeasureTheory.IsZPeriodic u) :
    3 * (∫ x in MeasureTheory.unitCube d, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (∫ x in MeasureTheory.unitCube d, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x in MeasureTheory.unitCube d, u x * hessianFrobNormSq (fun y ↦ √(u y)) x) -
        8 * (∫ x in MeasureTheory.unitCube d, u x * (Δ (fun y ↦ √(u y)) x) ^ 2) ∧
    (∫ x in MeasureTheory.unitCube d, Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
      (1 / 2 : ℝ) * (∫ x in MeasureTheory.unitCube d, ‖∇ u x‖ ^ 4 / (u x) ^ 2) +
        8 * (∫ x in MeasureTheory.unitCube d, u x * hessianFrobNormSq (fun y ↦ √(u y)) x) -
        2 * (∫ x in MeasureTheory.unitCube d, (Δ u x) ^ 2) := by
  set Q := MeasureTheory.unitCube d
  set μ_T : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Q
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  set R : ℝ := √(d : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hQ_sub : Q ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    unitCube_subset_closedBall_sqrt d
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) zero_lt_one n
  let u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  obtain ⟨hun_infty, hun_pos_fn, htk⟩ := tendstoUniformlyOn_shrinking_mollify_closedBall hu hR_pos
  have hun_pos : ∀ n x, 0 < u_n n x := hun_pos_fn hu_pos
  have hun_cd3 : ∀ n, ContDiff ℝ 3 (u_n n) := fun n ↦
    (hun_infty n).of_le (WithTop.coe_le_coe.mpr le_top)
  have hun_cd2 : ∀ n, ContDiff ℝ 2 (u_n n) := fun n ↦
    (hun_infty n).of_le (WithTop.coe_le_coe.mpr le_top)
  have hun_per : ∀ n, MeasureTheory.IsZPeriodic (u_n n) := fun n ↦
    hu_per.convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) volume ((ρ n).normed volume)
  have h36_n : ∀ n, 3 * (∫ x in Q, Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) =
      (∫ x in Q, ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2) +
        8 * (∫ x in Q, u_n n x * hessianFrobNormSq (fun y ↦ √(u_n n y)) x) -
        8 * (∫ x in Q, u_n n x * (Δ (fun y ↦ √(u_n n y)) x) ^ 2) := fun n ↦
    (torus_integral_laplacian_mul_norm_grad_sq_div_three
      (hun_cd3 n) (hun_pos n) (hun_per n)).1
  have h37_n : ∀ n, (∫ x in Q, Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) =
      (1 / 2 : ℝ) * (∫ x in Q, ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2) +
        8 * (∫ x in Q, u_n n x * hessianFrobNormSq (fun y ↦ √(u_n n y)) x) -
        2 * (∫ x in Q, (Δ (u_n n) x) ^ 2) := fun n ↦
    (torus_integral_laplacian_mul_norm_grad_sq_div_three
      (hun_cd3 n) (hun_pos n) (hun_per n)).2
  have hQ_comp : IsCompact Q := MeasureTheory.isCompact_unitCube d
  have hQ_ne : Q.Nonempty := MeasureTheory.nonempty_unitCube d
  have hQ_meas : MeasurableSet Q := MeasureTheory.measurableSet_unitCube d
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hQ_comp.exists_isMinOn hQ_ne hu.continuous.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := hQ_comp.exists_isMaxOn hQ_ne hu.continuous.continuousOn
  obtain ⟨y_1, _, hy_1⟩ := hQ_comp.exists_isMaxOn hQ_ne
    (hu.continuous_fderiv (by norm_num)).norm.continuousOn
  obtain ⟨y_2, _, hy_2⟩ := hQ_comp.exists_isMaxOn hQ_ne
    (hu.continuous_iteratedFDeriv (m := 2) le_rfl).norm.continuousOn
  set c₀ := u x_min
  have hc₀_pos : 0 < c₀ := hu_pos x_min
  set M₀ := u x_max
  set M₁ := ‖fderiv ℝ u y_1‖
  set M₂ := ‖iteratedFDeriv ℝ 2 u y_2‖
  set c_lo := c₀ / 2
  have hc_lo_pos : 0 < c_lo := half_pos hc₀_pos
  set B₀ := M₀ + 1
  set B₁ := M₁ + 1
  set B₂ := M₂ + 1
  set B_lap := (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * B₂
  have hc_le_M₀ : c₀ ≤ M₀ := hx_max hx_min_mem
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; linarith
  have ht0 := Metric.tendstoUniformlyOn_iff.mp (htk 0 (by norm_num))
  have ht1 := Metric.tendstoUniformlyOn_iff.mp (htk 1 (by norm_num))
  have ht2 := Metric.tendstoUniformlyOn_iff.mp (htk 2 (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht0 (min (c₀ / 2) 1) (lt_min hc_lo_pos zero_lt_one))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht1 1 zero_lt_one)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht2 1 zero_lt_one)
  set N := max N₀ (max N₁ N₂)
  have hunif_bd : ∀ n ≥ N, ∀ x ∈ Q,
      c_lo ≤ u_n n x ∧ u_n n x ≤ B₀ ∧ ‖∇ (u_n n) x‖ ≤ B₁ ∧ ‖fderiv ℝ (u_n n) x‖ ≤ B₁ ∧
        ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤ B₂ ∧ |Δ (u_n n) x| ≤ B_lap := by
    intro n hn x hx
    have h0 := hN₀ n ((le_max_left N₀ _).trans hn) x (hQ_sub hx)
    have h1 := hN₁ n ((le_trans (le_max_left N₁ N₂) (le_max_right N₀ _)).trans hn) x (hQ_sub hx)
    have h2 := hN₂ n ((le_trans (le_max_right N₁ N₂) (le_max_right N₀ _)).trans hn) x (hQ_sub hx)
    rw [dist_comm, dist_eq_norm] at h0 h1 h2
    have hd0 : |u_n n x - u x| < min (c₀ / 2) 1 :=
      (abs_sub_le_norm_iteratedFDeriv_zero (u_n n) u x).trans_lt h0
    have hd1 : ‖fderiv ℝ (u_n n) x - fderiv ℝ u x‖ < 1 :=
      (norm_fderiv_sub_le_iteratedFDeriv_one (u_n n) u x).trans_lt h1
    have hfd_bd : ‖fderiv ℝ (u_n n) x‖ ≤ B₁ := by
      calc ‖fderiv ℝ (u_n n) x‖ ≤ ‖fderiv ℝ (u_n n) x - fderiv ℝ u x‖ + ‖fderiv ℝ u x‖ := by
            simpa [sub_add_cancel] using norm_add_le (fderiv ℝ (u_n n) x - fderiv ℝ u x)
              (fderiv ℝ u x)
        _ ≤ 1 + M₁ := add_le_add hd1.le (hy_1 hx)
        _ = B₁ := by ring
    have hgrad_bd : ‖∇ (u_n n) x‖ ≤ B₁ := by
      simpa [gradient] using hfd_bd
    have hit2_bd : ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤ B₂ := by
      calc ‖iteratedFDeriv ℝ 2 (u_n n) x‖
          ≤ ‖iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x‖ +
              ‖iteratedFDeriv ℝ 2 u x‖ := by
            simpa [sub_add_cancel] using norm_add_le
              (iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u x)
        _ ≤ 1 + M₂ := add_le_add h2.le (hy_2 hx)
        _ = B₂ := by ring
    have hlap_bd : |Δ (u_n n) x| ≤ B_lap := by
      have hle := abs_laplacian_sub_le (u_n n) u x
      have hy2_le : ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ := Set.mem_ofPred_eq.mp (hy_2 hx)
      have hu_lap : |Δ u x| ≤ (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * M₂ := by
        have hlap0 : Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
          simp [laplacian_eq_traceL_iteratedFDeriv]
        have hit0 : iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by simp
        have hle0 := abs_laplacian_sub_le u 0 x
        rw [hlap0, hit0, sub_zero, sub_zero] at hle0
        exact hle0.trans (mul_le_mul_of_nonneg_left hy2_le (Nat.cast_nonneg _))
      have h1' : |Δ (u_n n) x| ≤ |Δ (u_n n) x - Δ u x| + |Δ u x| := by
        simpa [sub_add_cancel] using abs_add_le (Δ (u_n n) x - Δ u x) (Δ u x)
      calc |Δ (u_n n) x| ≤ |Δ (u_n n) x - Δ u x| + |Δ u x| := h1'
        _ ≤ (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) *
              ‖iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x‖ +
              (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * M₂ := add_le_add hle hu_lap
        _ ≤ (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * 1 +
              (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * M₂ := by gcongr
        _ = B_lap := by dsimp only [B_lap, B₂]; ring
    refine ⟨?_, ?_, hgrad_bd, hfd_bd, hit2_bd, hlap_bd⟩
    · have hlo' : u x_min ≤ u x := Set.mem_ofPred_eq.mp (hx_min hx)
      have hd' := (abs_lt.mp hd0).1
      have hm' := min_le_left (c₀ / 2) 1
      dsimp only [c_lo, c₀] at hlo' hd' hm' ⊢
      linarith
    · have hhi' : u x ≤ u x_max := Set.mem_ofPred_eq.mp (hx_max hx)
      have hd' := (abs_lt.mp hd0).2
      have hm' := min_le_right (c₀ / 2) 1
      dsimp only [B₀, M₀, c₀] at hhi' hd' hm' ⊢
      linarith
  have hpt0 : ∀ x ∈ Q, Tendsto (fun n ↦ u_n n x) atTop (𝓝 (u x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht0 ε hε)
    refine eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    have h0 := hK n hn x (hQ_sub hx)
    rw [dist_comm, dist_eq_norm] at h0
    rw [Real.dist_eq]
    exact (abs_sub_le_norm_iteratedFDeriv_zero (u_n n) u x).trans_lt h0
  have hpt_fd : ∀ x ∈ Q, Tendsto (fun n ↦ fderiv ℝ (u_n n) x) atTop (𝓝 (fderiv ℝ u x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht1 ε hε)
    refine eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    have h1 := hK n hn x (hQ_sub hx)
    rw [dist_comm, dist_eq_norm] at h1
    rw [dist_eq_norm]
    exact (norm_fderiv_sub_le_iteratedFDeriv_one (u_n n) u x).trans_lt h1
  have hpt_grad : ∀ x ∈ Q, Tendsto (fun n ↦ ∇ (u_n n) x) atTop (𝓝 (∇ u x)) := by
    intro x hx
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.tendsto _).comp
      (hpt_fd x hx)
  have hpt_it2 : ∀ x ∈ Q,
      Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (u_n n) x) atTop (𝓝 (iteratedFDeriv ℝ 2 u x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht2 ε hε)
    refine eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    have h2 := hK n hn x (hQ_sub hx)
    rwa [dist_comm] at h2
  have hpt_lap : ∀ x ∈ Q, Tendsto (fun n ↦ Δ (u_n n) x) atTop (𝓝 (Δ u x)) := by
    intro x hx
    have heq : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Δ f x = ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
          iteratedFDeriv ℝ 2 f x ![b i, b i] := fun f ↦ by
      rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
    simp_rw [heq]
    refine tendsto_finset_sum_fi Finset.univ fun i _ ↦ ?_
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ _) ℝ ![b i, b i]).continuous.tendsto
      _).comp (hpt_it2 x hx)
  have hpt_lapv : ∀ x ∈ Q,
      Tendsto (fun n ↦ Δ (fun y ↦ √(u_n n y)) x) atTop (𝓝 (Δ (fun y ↦ √(u y)) x)) := by
    intro x hx
    have hsqrt_t : Tendsto (fun n ↦ √(u_n n x)) atTop (𝓝 (√(u x))) :=
      (Real.continuous_sqrt.tendsto _).comp (hpt0 x hx)
    have hfn : ∀ n, Δ (fun y ↦ √(u_n n y)) x =
        (1 / 2 : ℝ) * (Δ (u_n n) x / √(u_n n x) -
          (1 / 2 : ℝ) * (‖∇ (u_n n) x‖ ^ 2 / (u_n n x * √(u_n n x)))) := fun n ↦
      laplacian_sqrt_eq (hun_cd2 n) (hun_pos n) x
    simp_rw [hfn]
    rw [laplacian_sqrt_eq hu hu_pos x]
    have hsq_pos : 0 < √(u x) := Real.sqrt_pos.mpr (hu_pos x)
    have hden_pos : 0 < u x * √(u x) := mul_pos (hu_pos x) hsq_pos
    exact tendsto_const_nhds.mul (((hpt_lap x hx).div hsqrt_t hsq_pos.ne').sub
      (tendsto_const_nhds.mul (((hpt_grad x hx).norm.pow 2).div
        ((hpt0 x hx).mul hsqrt_t) hden_pos.ne')))
  have hpt_hessv : ∀ x ∈ Q,
      Tendsto (fun n ↦ hessianFrobNormSq (fun y ↦ √(u_n n y)) x) atTop
        (𝓝 (hessianFrobNormSq (fun y ↦ √(u y)) x)) := by
    intro x hx
    have hsqrt_eq : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (fun y ↦ √(f y)) = fun y ↦ (f y) ^ ((1 : ℝ) / 2) :=
      fun f ↦ funext fun y ↦ Real.sqrt_eq_rpow (f y)
    have heq_f : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 f → (∀ y, 0 < f y) →
        hessianFrobNormSq (fun y ↦ √(f y)) x =
          ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
            ∑ j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
              ((1 / 2 : ℝ) * (f x) ^ ((1 / 2 : ℝ) - 1) * iteratedFDeriv ℝ 2 f x ![b i, b j] +
                (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * (f x) ^ ((1 / 2 : ℝ) - 2) *
                  fderiv ℝ f x (b i) * fderiv ℝ f x (b j)) ^ 2 := by
      intro f hf hf_pos
      rw [hessianFrobNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsqrt_eq f, iteratedFDeriv_two_rpow_apply hf (hf_pos x) ((1 : ℝ) / 2) (b i) (b j)]
    simp_rw [fun n ↦ heq_f (u_n n) (hun_cd2 n) (hun_pos n)]
    rw [heq_f u hu hu_pos]
    refine tendsto_finset_sum_fi Finset.univ fun i _ ↦
      tendsto_finset_sum_fi Finset.univ fun j _ ↦ ?_
    have hr1 : Tendsto (fun n ↦ (u_n n x) ^ ((1 / 2 : ℝ) - 1)) atTop
        (𝓝 ((u x) ^ ((1 / 2 : ℝ) - 1))) :=
      ((Real.continuousAt_rpow_const (u x) _ (Or.inl (hu_pos x).ne')).tendsto).comp (hpt0 x hx)
    have hr2 : Tendsto (fun n ↦ (u_n n x) ^ ((1 / 2 : ℝ) - 2)) atTop
        (𝓝 ((u x) ^ ((1 / 2 : ℝ) - 2))) :=
      ((Real.continuousAt_rpow_const (u x) _ (Or.inl (hu_pos x).ne')).tendsto).comp (hpt0 x hx)
    have hit_ij : Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]) atTop
        (𝓝 (iteratedFDeriv ℝ 2 u x ![b i, b j])) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ _) ℝ ![b i, b j]).continuous.tendsto
        _).comp (hpt_it2 x hx)
    have hfd_i : Tendsto (fun n ↦ fderiv ℝ (u_n n) x (b i)) atTop (𝓝 (fderiv ℝ u x (b i))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.tendsto _).comp (hpt_fd x hx)
    have hfd_j : Tendsto (fun n ↦ fderiv ℝ (u_n n) x (b j)) atTop (𝓝 (fderiv ℝ u x (b j))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.tendsto _).comp (hpt_fd x hx)
    exact (((tendsto_const_nhds.mul hr1).mul hit_ij).add
      ((((tendsto_const_nhds.mul hr2).mul hfd_i).mul hfd_j))).pow 2
  have hQ_ne_top : volume Q ≠ ⊤ := MeasureTheory.volume_unitCube d ▸ ENNReal.one_ne_top
  have hdom_cross : Tendsto (fun n ↦ ∫ x in Q, Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x))
      atTop (𝓝 (∫ x in Q, Δ u x * (‖∇ u x‖ ^ 2 / u x))) := by
    set K := B_lap * (B₁ ^ 2 / c_lo)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ ?_) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (integrableOn_const hQ_ne_top) ?_
    · have hgrad_cont : Continuous (∇ (u_n n)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hun_cd2 n).continuous_fderiv (by norm_num))
      exact ((hun_cd2 n).continuous_laplacian.mul ((hgrad_cont.norm.pow 2).div
        (hun_cd2 n).continuous fun x ↦ (hun_pos n x).ne')).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      obtain ⟨hlo, _, hgr, _, _, hlap⟩ := hunif_bd n hn x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (hun_pos n x).le)]
      exact mul_le_mul hlap (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hgr 2)
        hc_lo_pos hlo) (div_nonneg (sq_nonneg _) (hun_pos n x).le)
        (by dsimp only [B_lap, B₂]; positivity)
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact (hpt_lap x hx).mul (((hpt_grad x hx).norm.pow 2).div (hpt0 x hx) (hu_pos x).ne')
  have hdom_pow4 : Tendsto (fun n ↦ ∫ x in Q, ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2)
      atTop (𝓝 (∫ x in Q, ‖∇ u x‖ ^ 4 / (u x) ^ 2)) := by
    set K := B₁ ^ 4 / c_lo ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ ?_) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (integrableOn_const hQ_ne_top) ?_
    · have hgrad_cont : Continuous (∇ (u_n n)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hun_cd2 n).continuous_fderiv (by norm_num))
      exact ((hgrad_cont.norm.pow 4).div ((hun_cd2 n).continuous.pow 2)
        fun x ↦ pow_ne_zero 2 (hun_pos n x).ne').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      obtain ⟨hlo, _, hgr, _, _, _⟩ := hunif_bd n hn x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _))]
      exact div_le_div₀ (by dsimp only [B₁]; positivity) (pow_le_pow_left₀ (norm_nonneg _) hgr 4)
        (sq_pos_of_pos hc_lo_pos) (pow_le_pow_left₀ hc_lo_pos.le hlo 2)
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact ((hpt_grad x hx).norm.pow 4).div ((hpt0 x hx).pow 2) (pow_ne_zero 2 (hu_pos x).ne')
  have hdom_lap2 : Tendsto (fun n ↦ ∫ x in Q, (Δ (u_n n) x) ^ 2)
      atTop (𝓝 (∫ x in Q, (Δ u x) ^ 2)) := by
    set K := B_lap ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ ?_) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (integrableOn_const hQ_ne_top) ?_
    · exact ((hun_cd2 n).continuous_laplacian.pow 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      obtain ⟨_, _, _, _, _, hlap⟩ := hunif_bd n hn x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (Δ (u_n n) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlap 2
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact (hpt_lap x hx).pow 2
  have hdom_lapv : Tendsto (fun n ↦ ∫ x in Q, u_n n x * (Δ (fun y ↦ √(u_n n y)) x) ^ 2)
      atTop (𝓝 (∫ x in Q, u x * (Δ (fun y ↦ √(u y)) x) ^ 2)) := by
    set K_lv := (1 / 2 : ℝ) * (B_lap / √c_lo + (1 / 2 : ℝ) * (B₁ ^ 2 / (c_lo * √c_lo)))
    set K := B₀ * K_lv ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ ?_) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (integrableOn_const hQ_ne_top) ?_
    · have hv_cd : ContDiff ℝ 2 (fun y ↦ √(u_n n y)) := by
        have hv_eq : (fun y ↦ √(u_n n y)) = fun y ↦ (u_n n y) ^ ((1 : ℝ) / 2) :=
          funext fun y ↦ Real.sqrt_eq_rpow _
        rw [hv_eq]
        exact (hun_cd2 n).rpow_const_of_ne fun x ↦ (hun_pos n x).ne'
      exact ((hun_cd2 n).continuous.mul (hv_cd.continuous_laplacian.pow 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      obtain ⟨hlo, hhi, hgr, _, _, hlap⟩ := hunif_bd n hn x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hun_pos n x).le (sq_nonneg _))]
      have hsq_lo : √c_lo ≤ √(u_n n x) := Real.sqrt_le_sqrt hlo
      have hlv_bd : |Δ (fun y ↦ √(u_n n y)) x| ≤ K_lv := by
        rw [laplacian_sqrt_eq (hun_cd2 n) (hun_pos n) x, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by norm_num)
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hun_pos n x))]
          exact div_le_div₀ (by dsimp only [B_lap]; positivity) hlap
            (Real.sqrt_pos.mpr hc_lo_pos) hsq_lo
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (hun_pos n x).le
              (Real.sqrt_nonneg _)))]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hgr 2)
              (mul_pos hc_lo_pos (Real.sqrt_pos.mpr hc_lo_pos))
              (mul_le_mul hlo hsq_lo (Real.sqrt_nonneg _) (hun_pos n x).le)) (by norm_num)
      have hsq_bd : (Δ (fun y ↦ √(u_n n y)) x) ^ 2 ≤ K_lv ^ 2 := by
        rw [← sq_abs (Δ (fun y ↦ √(u_n n y)) x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlv_bd 2
      exact mul_le_mul hhi hsq_bd (sq_nonneg _) hB₀_pos.le
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact (hpt0 x hx).mul ((hpt_lapv x hx).pow 2)
  have hdom_hessv : Tendsto (fun n ↦ ∫ x in Q, u_n n x * hessianFrobNormSq (fun y ↦ √(u_n n y)) x)
      atTop (𝓝 (∫ x in Q, u x * hessianFrobNormSq (fun y ↦ √(u y)) x)) := by
    set K_ij : ℝ := (1 / 2 : ℝ) * c_lo ^ ((1 / 2 : ℝ) - 1) * B₂ +
      (1 / 4 : ℝ) * c_lo ^ ((1 / 2 : ℝ) - 2) * B₁ ^ 2
    set K := B₀ * ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ^ 2 * K_ij ^ 2)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Eventually.of_forall fun n ↦ ?_) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      (integrableOn_const hQ_ne_top) ?_
    · have hv_cd : ContDiff ℝ 2 (fun y ↦ √(u_n n y)) := by
        have hv_eq : (fun y ↦ √(u_n n y)) = fun y ↦ (u_n n y) ^ ((1 : ℝ) / 2) :=
          funext fun y ↦ Real.sqrt_eq_rpow _
        rw [hv_eq]
        exact (hun_cd2 n).rpow_const_of_ne fun x ↦ (hun_pos n x).ne'
      exact ((hun_cd2 n).continuous.mul
        (continuous_hessianFrobNormSq_fi hv_cd)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      obtain ⟨hlo, hhi, _, hfd, hit2, _⟩ := hunif_bd n hn x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hun_pos n x).le
        (hessianFrobNormSq_nonneg _ x))]
      have hhess_bd : hessianFrobNormSq (fun y ↦ √(u_n n y)) x ≤
          (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ^ 2 * K_ij ^ 2 := by
        rw [hessianFrobNormSq_def]
        calc ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
              ∑ j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
                (iteratedFDeriv ℝ 2 (fun y ↦ √(u_n n y)) x ![b i, b j]) ^ 2
            ≤ ∑ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))),
                ∑ _j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))), K_ij ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hsqrt_eq : (fun y ↦ √(u_n n y)) = fun y ↦ (u_n n y) ^ ((1 : ℝ) / 2) :=
                funext fun y ↦ Real.sqrt_eq_rpow _
              have hij_abs : |iteratedFDeriv ℝ 2 (fun y ↦ √(u_n n y)) x ![b i, b j]| ≤ K_ij := by
                rw [hsqrt_eq, iteratedFDeriv_two_rpow_apply (hun_cd2 n) (hun_pos n x)
                  ((1 : ℝ) / 2) (b i) (b j)]
                have hit_ij : |iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]| ≤ B₂ := by
                  rw [← Real.norm_eq_abs]
                  calc ‖iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]‖
                      ≤ ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by
                        simpa [Fin.prod_univ_two, b.norm_eq_one i, b.norm_eq_one j] using
                          (iteratedFDeriv ℝ 2 (u_n n) x).le_opNorm ![b i, b j]
                    _ ≤ B₂ := hit2
                have hfdi : |fderiv ℝ (u_n n) x (b i)| ≤ B₁ := by
                  rw [← Real.norm_eq_abs]
                  calc ‖fderiv ℝ (u_n n) x (b i)‖
                      ≤ ‖fderiv ℝ (u_n n) x‖ * ‖b i‖ := (fderiv ℝ (u_n n) x).le_opNorm (b i)
                    _ ≤ B₁ := by simpa [b.norm_eq_one i] using hfd
                have hfdj : |fderiv ℝ (u_n n) x (b j)| ≤ B₁ := by
                  rw [← Real.norm_eq_abs]
                  calc ‖fderiv ℝ (u_n n) x (b j)‖
                      ≤ ‖fderiv ℝ (u_n n) x‖ * ‖b j‖ := (fderiv ℝ (u_n n) x).le_opNorm (b j)
                    _ ≤ B₁ := by simpa [b.norm_eq_one j] using hfd
                have hr1 : (u_n n x) ^ ((1 / 2 : ℝ) - 1) ≤ c_lo ^ ((1 / 2 : ℝ) - 1) :=
                  Real.rpow_le_rpow_of_nonpos hc_lo_pos hlo (by norm_num)
                have hr2 : (u_n n x) ^ ((1 / 2 : ℝ) - 2) ≤ c_lo ^ ((1 / 2 : ℝ) - 2) :=
                  Real.rpow_le_rpow_of_nonpos hc_lo_pos hlo (by norm_num)
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                    abs_of_pos (Real.rpow_pos_of_pos (hun_pos n x) _)]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by norm_num)) hit_ij
                    (abs_nonneg _) (by positivity)
                · rw [abs_mul, abs_mul, abs_mul, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                    show |(1 / 2 : ℝ) - 1| = 1 / 4 * 2 by norm_num,
                    abs_of_pos (Real.rpow_pos_of_pos (hun_pos n x) _)]
                  have h14 : (1 / 2 : ℝ) * (1 / 4 * 2) = 1 / 4 := by norm_num
                  calc (1 / 2 : ℝ) * (1 / 4 * 2) * (u_n n x) ^ ((1 / 2 : ℝ) - 2) *
                        |fderiv ℝ (u_n n) x (b i)| * |fderiv ℝ (u_n n) x (b j)|
                      = (1 / 4 : ℝ) * (u_n n x) ^ ((1 / 2 : ℝ) - 2) *
                          (|fderiv ℝ (u_n n) x (b i)| * |fderiv ℝ (u_n n) x (b j)|) := by
                        rw [h14]; ring
                    _ ≤ (1 / 4 : ℝ) * c_lo ^ ((1 / 2 : ℝ) - 2) * (B₁ * B₁) := by gcongr
                    _ = (1 / 4 : ℝ) * c_lo ^ ((1 / 2 : ℝ) - 2) * B₁ ^ 2 := by ring
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hij_abs 2
          _ = (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ^ 2 * K_ij ^ 2 := by simp [sq]; ring
      exact mul_le_mul hhi hhess_bd (hessianFrobNormSq_nonneg _ x) hB₀_pos.le
    · filter_upwards [ae_restrict_mem hQ_meas] with x hx
      exact (hpt0 x hx).mul (hpt_hessv x hx)
  refine ⟨?_, ?_⟩
  · have hL := hdom_cross.const_mul 3
    have hR := ((hdom_pow4.add (hdom_hessv.const_mul 8)).sub (hdom_lapv.const_mul 8))
    have hL' : Tendsto (fun n ↦
        (∫ x in Q, ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2) +
          8 * (∫ x in Q, u_n n x * hessianFrobNormSq (fun y ↦ √(u_n n y)) x) -
          8 * (∫ x in Q, u_n n x * (Δ (fun y ↦ √(u_n n y)) x) ^ 2))
        atTop (𝓝 (3 * ∫ x in Q, Δ u x * (‖∇ u x‖ ^ 2 / u x))) :=
      hL.congr fun n ↦ h36_n n
    dsimp only [μ_T, Q]
    exact tendsto_nhds_unique hL' hR
  · have hR := (((hdom_pow4.const_mul (1 / 2 : ℝ)).add (hdom_hessv.const_mul 8)).sub
      (hdom_lap2.const_mul 2))
    have hL' : Tendsto (fun n ↦
        (1 / 2 : ℝ) * (∫ x in Q, ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2) +
          8 * (∫ x in Q, u_n n x * hessianFrobNormSq (fun y ↦ √(u_n n y)) x) -
          2 * (∫ x in Q, (Δ (u_n n) x) ^ 2))
        atTop (𝓝 (∫ x in Q, Δ u x * (‖∇ u x‖ ^ 2 / u x))) :=
      hdom_cross.congr fun n ↦ h37_n n
    dsimp only [μ_T, Q]
    exact tendsto_nhds_unique hL' hR

/-- **Auxiliary flat-torus fourth-order functional inequality**:
for every $C^2$ positive $\mathbb{Z}^d$-periodic function $u$ on $\mathbb{T}^d$,
$$\int_{\mathbb{T}^d} \frac{\|\nabla u(x)\|^4}{u(x)^2}\,dx \le
  (2\sqrt{5} + 6) \int_{\mathbb{T}^d} (\Delta u(x))^2\,dx.$$ -/
theorem torus_integral_norm_grad_pow_four_div_sq_le {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hu_per : MeasureTheory.IsZPeriodic u) :
    (∫ x in MeasureTheory.unitCube d, ‖∇ u x‖ ^ 4 / (u x) ^ 2) ≤
      (2 * √5 + 6) * (∫ x in MeasureTheory.unitCube d, (Δ u x) ^ 2) := by
  have heq37 := (torus_integral_laplacian_mul_norm_grad_sq_div hu hu_pos hu_per).2
  set μ_T : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (MeasureTheory.unitCube d)
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu.continuous_fderiv (by norm_num))
  have hint1 : Integrable (fun x ↦ (Δ u x) ^ 2) μ_T :=
    continuous_integrableOn_unitCube (hu.continuous_laplacian.pow 2)
  have hint2 : Integrable (fun x ↦ Δ u x * (‖∇ u x‖ ^ 2 / u x)) μ_T :=
    continuous_integrableOn_unitCube
      (hu.continuous_laplacian.mul
        ((hgrad_cont.norm.pow 2).div hu.continuous fun x ↦ (hu_pos x).ne'))
  have hint3 : Integrable (fun x ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) μ_T :=
    continuous_integrableOn_unitCube
      ((hgrad_cont.norm.pow 4).div (hu.continuous.pow 2) fun x ↦ pow_ne_zero 2 (hu_pos x).ne')
  set ε := (1 + √5) / 2
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hcs : ∫ x, Δ u x * (‖∇ u x‖ ^ 2 / u x) ∂μ_T ≤
      ε * ∫ x, (Δ u x) ^ 2 ∂μ_T + (1 / (4 * ε)) * ∫ x, ‖∇ u x‖ ^ 4 / (u x) ^ 2 ∂μ_T := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul ε) (hint3.const_mul _)]
    refine integral_mono hint2 ((hint1.const_mul ε).add (hint3.const_mul _)) fun x ↦ ?_
    have hsq : 0 ≤ (2 * ε * Δ u x - ‖∇ u x‖ ^ 2 / u x) ^ 2 := sq_nonneg _
    have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
      rw [div_pow, ← pow_mul]
    rw [← hpow4]
    have hid : 4 * ε * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) ≤
        4 * ε * (ε * (Δ u x) ^ 2 + (1 / (4 * ε)) * (‖∇ u x‖ ^ 2 / u x) ^ 2) := by
      have hexp : 4 * ε * (ε * (Δ u x) ^ 2 + (1 / (4 * ε)) * (‖∇ u x‖ ^ 2 / u x) ^ 2) -
          4 * ε * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) =
          (2 * ε * Δ u x - ‖∇ u x‖ ^ 2 / u x) ^ 2 := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_left hid (by positivity)
  have hhess_nn : 0 ≤ ∫ x, u x * hessianFrobNormSq (fun y ↦ √(u y)) x ∂μ_T :=
    integral_nonneg fun x ↦ mul_nonneg (hu_pos x).le (hessianFrobNormSq_nonneg _ x)
  have h5_sq : √5 ^ 2 = 5 := Real.sq_sqrt h5_pos.le
  have hcoeff_pos : 0 < 1 / 2 - 1 / (4 * ε) := by
    dsimp only [ε]
    have h2 : 1 < √5 := by nlinarith [Real.sqrt_pos.mpr h5_pos]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hratio : (2 + ε) / (1 / 2 - 1 / (4 * ε)) = 2 * √5 + 6 := by
    dsimp only [ε]
    have h5_gt : 1 < √5 := by nlinarith [Real.sqrt_pos.mpr h5_pos]
    have hd3 : (1 + √5) * 4 - 2 ^ 2 ≠ 0 := by linarith
    field_simp
    nlinarith [h5_sq]
  rw [← hratio, div_mul_eq_mul_div, le_div_iff₀ hcoeff_pos]
  linarith

end FlatTorusInequality

end Papers.arxiv_2601_12944
