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

public import Papers.arxiv_2601_12944.Mollification

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $C^2$ Radial-Cutoff Bochner Error Bound

Passes `smooth_cutoff_bochner_error_eq` from smooth shrinking-bump mollifications $u_n = \rho_n * u$
to any positive function $u \in C^2(E)$ via dominated convergence on $\overline{B(0, 2R)}$.

## Main declarations

- `cutoff_bochner_error_bound_contDiff_two`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary $C^2$ approximation supporting `GeneralBochner` and `FunctionalInequalities`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section C2CutoffBochnerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma continuous_sum_finset_c2 {ι F : Type*} [TopologicalSpace F]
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

private lemma tendsto_sum_finset_c2 {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a : α ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) = fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Unified $C^2$ radial-cutoff Bochner error bound**: for any $u \in C^2(E)$ with $u > 0$ and
any radius $R > 0$,
$$\left|\int_E \chi_R \left(3 \Delta u \frac{\|\nabla u\|^2}{u} - \frac{\|\nabla u\|^4}{u^2} -
  8 u \|\nabla^2 \sqrt{u}\|^2 + 8 u (\Delta \sqrt{u})^2\right)\right| \le
  \frac{C_\chi}{R}\int_{R \le \|x\| \le 2R}
    \left(2\|D(\nabla u)\| + 2|\Delta u| + \frac{\|\nabla u\|^2}{u}\right)\|\nabla u\|\,dx.$$ -/
theorem cutoff_bochner_error_bound_contDiff_two :
    ∃ C_χ > 0, ∀ {u : E → ℝ}, ContDiff ℝ 2 u → (∀ x : E, 0 < u x) →
      ∀ {R : ℝ}, 0 < R →
        let v : E → ℝ := fun y ↦ √(u y)
        let χ : E → ℝ := radialCutoff R
        |(∫ x : E, χ x * (3 * (Δ u x * (‖∇ u x‖ ^ 2 / u x)) - ‖∇ u x‖ ^ 4 / (u x) ^ 2 -
            8 * (u x * hessianFrobNormSq v x) + 8 * (u x * (Δ v x) ^ 2)))| ≤
          (C_χ / R) * ∫ x in closedBall (0 : E) (2 * R) \ ball (0 : E) R,
            (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| + ‖∇ u x‖ ^ 2 / u x) *
              ‖∇ u x‖ := by
  obtain ⟨C_χ, hCχ, hgrad_chi⟩ := exists_const_norm_grad_radialCutoff_le (E := E)
  refine ⟨C_χ, hCχ, fun {u} hu hu_pos {R} hR ↦ ?_⟩
  intro v χ
  set ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ ContDiffBump.shrinking (c := (0 : E)) zero_lt_one n
  set u_n : ℕ → E → ℝ := fun n ↦
    ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  set v_n : ℕ → E → ℝ := fun n y ↦ √(u_n n y)
  have hu_mol := tendstoUniformlyOn_shrinking_mollify_closedBall hu (by positivity : 0 < 2 * R)
  have hun_cd : ∀ n, ContDiff ℝ ∞ (u_n n) := hu_mol.1
  have hun_pos : ∀ n x, 0 < u_n n x := hu_mol.2.1 hu_pos
  have ht0 := hu_mol.2.2 0 (by norm_num)
  have ht1 := hu_mol.2.2 1 (by norm_num)
  have ht2 := hu_mol.2.2 2 (by norm_num)
  set K : Set E := closedBall (0 : E) (2 * R)
  set A : Set E := closedBall (0 : E) (2 * R) \ ball (0 : E) R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x_min, _, hx_min⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_isMinOn hK_ne
    hu.continuous.continuousOn
  set m : ℝ := u x_min
  have hm_pos : 0 < m := hu_pos x_min
  have hm_le : ∀ x ∈ K, m ≤ u x := fun x hx ↦ hx_min hx
  have ht0_pt : TendstoUniformlyOn (fun n ↦ u_n n) u atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at ht0 ⊢
    intro ε hε
    filter_upwards [ht0 ε hε] with n hn x hx
    have hn' := hn x hx
    rw [dist_eq_norm] at hn'
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hev : u x - u_n n x = (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_n n) x) 0 := by
      simp [iteratedFDeriv_zero_apply]
    rw [hev]
    refine lt_of_le_of_lt ?_ hn'
    simpa using (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_n n) x).le_opNorm 0
  have hlow_ev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, m / 2 ≤ u_n n x := by
    rw [Metric.tendstoUniformlyOn_iff] at ht0_pt
    filter_upwards [ht0_pt (m / 2) (half_pos hm_pos)] with n hn x hx
    have hd := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hn x hx)
    linarith [hm_le x hx]
  have hbd_norm0 : ∃ M₀ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, |u_n n x| ≤ M₀ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    refine ⟨max M 0 + 1, by positivity, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at ht0_pt
    filter_upwards [ht0_pt 1 zero_lt_one] with n hn x hx
    have hd := abs_lt.mp (by simpa [Real.dist_eq, abs_sub_comm] using hn x hx)
    rw [abs_of_pos (hun_pos n x)]
    have hx_le := le_trans (le_abs_self (u x)) (by simpa [Real.norm_eq_abs] using hM x hx)
    linarith [le_max_left M 0]
  have hbd_norm1 : ∃ M₁ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ K,
      ‖fderiv ℝ (u_n n) x‖ ≤ M₁ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
      (hu.continuous_fderiv (by norm_num)).continuousOn
    refine ⟨max M 0 + 1, by positivity, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at ht1
    filter_upwards [ht1 1 zero_lt_one] with n hn x hx
    have hdiff : ‖fderiv ℝ u x - fderiv ℝ (u_n n) x‖ < 1 := by
      have hn' := hn x hx
      rw [dist_eq_norm] at hn'
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) hn'
      have hev : (fderiv ℝ u x - fderiv ℝ (u_n n) x) v =
          (iteratedFDeriv ℝ 1 u x - iteratedFDeriv ℝ 1 (u_n n) x) ![v] := by
        simp [iteratedFDeriv_one_apply]
      rw [hev]
      simpa [Fin.prod_univ_one] using
        (iteratedFDeriv ℝ 1 u x - iteratedFDeriv ℝ 1 (u_n n) x).le_opNorm ![v]
    have hle1 : ‖fderiv ℝ (u_n n) x‖ ≤ ‖fderiv ℝ u x‖ + ‖fderiv ℝ u x - fderiv ℝ (u_n n) x‖ := by
      calc ‖fderiv ℝ (u_n n) x‖ = ‖fderiv ℝ u x - (fderiv ℝ u x - fderiv ℝ (u_n n) x)‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have hxM : ‖fderiv ℝ u x‖ ≤ max M 0 := le_trans (hM x hx) (le_max_left M 0)
    linarith
  have hbd_norm2 : ∃ M₂ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤ M₂ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
      (hu.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
    refine ⟨max M 0 + 1, by positivity, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at ht2
    filter_upwards [ht2 1 zero_lt_one] with n hn x hx
    have hn' : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_n n) x‖ < 1 := by
      simpa [dist_eq_norm] using hn x hx
    have hle2 : ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤
        ‖iteratedFDeriv ℝ 2 u x‖ + ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_n n) x‖ := by
      calc ‖iteratedFDeriv ℝ 2 (u_n n) x‖
          = ‖iteratedFDeriv ℝ 2 u x - (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 (u_n n) x)‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have hxM : ‖iteratedFDeriv ℝ 2 u x‖ ≤ max M 0 := le_trans (hM x hx) (le_max_left M 0)
    linarith
  obtain ⟨M₀, hM₀, hbd0⟩ := hbd_norm0
  obtain ⟨M₁, hM₁, hbd1⟩ := hbd_norm1
  obtain ⟨M₂, hM₂, hbd2⟩ := hbd_norm2
  have hpt0 : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ u_n n x) atTop (𝓝 (u x)) :=
    fun x hx ↦ ht0_pt.tendsto_at hx
  have hpt1 : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ fderiv ℝ (u_n n) x) atTop (𝓝 (fderiv ℝ u x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (ht1.tendsto_at hx) ε hε
    refine h1.mono fun n hn ↦ ?_
    rw [dist_eq_norm] at hn ⊢
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) hn
    have hev : (fderiv ℝ (u_n n) x - fderiv ℝ u x) v =
        (iteratedFDeriv ℝ 1 (u_n n) x - iteratedFDeriv ℝ 1 u x) ![v] := by
      simp [iteratedFDeriv_one_apply]
    rw [hev]
    simpa [Fin.prod_univ_one] using
      (iteratedFDeriv ℝ 1 (u_n n) x - iteratedFDeriv ℝ 1 u x).le_opNorm ![v]
  have hpt2 : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ iteratedFDeriv ℝ 2 (u_n n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 u x)) := fun x hx ↦ ht2.tendsto_at hx
  have hpt_grad : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ ∇ (u_n n) x) atTop (𝓝 (∇ u x)) := fun x hx ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.tendsto).comp (hpt1 x hx)
  have hpt_lap : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ Δ (u_n n) x) atTop (𝓝 (Δ u x)) := by
    intro x hx
    set b := stdOrthonormalBasis ℝ E
    have h_eq : ∀ f : E → ℝ, Δ f x = ∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 f x ![b i, b i] :=
      fun f ↦ by rw [laplacian_eq_traceL_iteratedFDeriv]; simp [b]
    simp_rw [h_eq]
    refine tendsto_sum_finset_c2 Finset.univ fun i _ ↦ ?_
    exact ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]).continuous.continuousAt.tendsto).comp (hpt2 x hx)
  have hpt_fderiv_grad : ∀ x ∈ K,
      Tendsto (fun n : ℕ ↦ fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x) atTop
        (𝓝 (fderiv ℝ (fun z : E ↦ ∇ u z) x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2 := Metric.tendsto_nhds.mp (hpt2 x hx) ε hε
    refine h2.mono fun n hn ↦ ?_
    rw [dist_eq_norm] at hn ⊢
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) hn
    set L₁ := fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x
    set L₂ := fderiv ℝ (fun z : E ↦ ∇ u z) x
    have hun2 : ContDiff ℝ 2 (u_n n) := (hun_cd n).of_le (by simp)
    have hdu_n : DifferentiableAt ℝ (fderiv ℝ (u_n n)) x :=
      (hun2.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
    have hcomp_n : L₁ = ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ (u_n n)) x) :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
        hdu_n.hasFDerivAt).fderiv
    have hcomp_u : L₂ = ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ u) x) :=
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
        hdu.hasFDerivAt).fderiv
    have hnorm_eq : ‖(L₁ - L₂) v‖ =
        ‖fderiv ℝ (fderiv ℝ (u_n n)) x v - fderiv ℝ (fderiv ℝ u) x v‖ := by
      have hd_sub : (L₁ - L₂) v = (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fderiv ℝ (u_n n)) x v - fderiv ℝ (fderiv ℝ u) x v) := by
        simp [L₁, L₂, hcomp_n, hcomp_u, map_sub]
      rw [hd_sub]
      exact ((InnerProductSpace.toDual ℝ E).symm).norm_map _
    rw [hnorm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hev : (fderiv ℝ (fderiv ℝ (u_n n)) x v - fderiv ℝ (fderiv ℝ u) x v) w =
        (iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x) ![v, w] := by
      simp [iteratedFDeriv_two_apply]
    rw [hev]
    calc ‖(iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x) ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (u_n n) x - iteratedFDeriv ℝ 2 u x‖ * ‖v‖ * ‖w‖ := by
          simp [Fin.prod_univ_two, mul_assoc]
  have hpt_hess_v : ∀ x ∈ K,
      Tendsto (fun n : ℕ ↦ hessianFrobNormSq (v_n n) x) atTop (𝓝 (hessianFrobNormSq v x)) := by
    intro x hx
    set b := stdOrthonormalBasis ℝ E
    have hhess_fn : ∀ (f : E → ℝ) (hf2 : ContDiff ℝ 2 f) (hf_pos : ∀ y, 0 < f y),
        hessianFrobNormSq (fun y ↦ √(f y)) x =
          ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
            ((1 / 2 : ℝ) * (f x) ^ (-(1 : ℝ) / 2) * iteratedFDeriv ℝ 2 f x ![b i, b j] -
              (1 / 4 : ℝ) * (f x) ^ (-(3 : ℝ) / 2) *
                fderiv ℝ f x (b i) * fderiv ℝ f x (b j)) ^ 2 := by
      intro f hf2 hf_pos
      rw [hessianFrobNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_eq : (fun y : E ↦ √(f y)) = fun y : E ↦ (f y) ^ ((1 : ℝ) / 2) :=
        funext fun y ↦ Real.sqrt_eq_rpow (f y)
      rw [hv_eq, iteratedFDeriv_two_rpow_apply hf2 (hf_pos x) ((1 : ℝ) / 2)]
      congr 1
      norm_num
      ring
    rw [hhess_fn u hu hu_pos]
    have hrew_n : ∀ n : ℕ, hessianFrobNormSq (v_n n) x =
        ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          ((1 / 2 : ℝ) * (u_n n x) ^ (-(1 : ℝ) / 2) *
              iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j] -
            (1 / 4 : ℝ) * (u_n n x) ^ (-(3 : ℝ) / 2) *
              fderiv ℝ (u_n n) x (b i) * fderiv ℝ (u_n n) x (b j)) ^ 2 := fun n ↦
      hhess_fn (u_n n) ((hun_cd n).of_le (by simp)) (hun_pos n)
    simp_rw [hrew_n]
    refine tendsto_sum_finset_c2 Finset.univ fun i _ ↦
      tendsto_sum_finset_c2 Finset.univ fun j _ ↦ ?_
    have hr1 : Tendsto (fun n ↦ (u_n n x) ^ (-(1 : ℝ) / 2)) atTop (𝓝 ((u x) ^ (-(1 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (hu_pos x).ne')).tendsto.comp (hpt0 x hx)
    have hr3 : Tendsto (fun n ↦ (u_n n x) ^ (-(3 : ℝ) / 2)) atTop (𝓝 ((u x) ^ (-(3 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (hu_pos x).ne')).tendsto.comp (hpt0 x hx)
    have hfd_i : Tendsto (fun n ↦ fderiv ℝ (u_n n) x (b i)) atTop (𝓝 (fderiv ℝ u x (b i))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.continuousAt.tendsto).comp (hpt1 x hx)
    have hfd_j : Tendsto (fun n ↦ fderiv ℝ (u_n n) x (b j)) atTop (𝓝 (fderiv ℝ u x (b j))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.continuousAt.tendsto).comp (hpt1 x hx)
    have hd2_ij : Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]) atTop
        (𝓝 (iteratedFDeriv ℝ 2 u x ![b i, b j])) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![b i, b j]).continuous.continuousAt.tendsto).comp (hpt2 x hx)
    exact (((((tendsto_const_nhds.mul hr1).mul hd2_ij).sub
      (((tendsto_const_nhds.mul hr3).mul hfd_i).mul hfd_j))).pow 2)
  have hpt_lap_v : ∀ x ∈ K, Tendsto (fun n : ℕ ↦ Δ (v_n n) x) atTop (𝓝 (Δ v x)) := by
    intro x hx
    have hrew_n : ∀ n : ℕ, Δ (v_n n) x = (1 / 2 : ℝ) *
        (Δ (u_n n) x / √(u_n n x) - (1 / 2 : ℝ) * (‖∇ (u_n n) x‖ ^ 2 / (u_n n x * √(u_n n x)))) :=
      fun n ↦ laplacian_sqrt_eq ((hun_cd n).of_le (by norm_num)) (hun_pos n) x
    have hrew_u : Δ v x = (1 / 2 : ℝ) *
        (Δ u x / √(u x) - (1 / 2 : ℝ) * (‖∇ u x‖ ^ 2 / (u x * √(u x)))) :=
      laplacian_sqrt_eq hu hu_pos x
    simp_rw [hrew_n]
    rw [hrew_u]
    have hsq : Tendsto (fun n ↦ √(u_n n x)) atTop (𝓝 (√(u x))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hpt0 x hx)
    have hsq_ne : √(u x) ≠ 0 := (Real.sqrt_pos.mpr (hu_pos x)).ne'
    have husq_ne : u x * √(u x) ≠ 0 := mul_ne_zero (hu_pos x).ne' hsq_ne
    exact tendsto_const_nhds.mul (((hpt_lap x hx).div hsq hsq_ne).sub
      (tendsto_const_nhds.mul ((((hpt_grad x hx).norm).pow 2).div
        ((hpt0 x hx).mul hsq) husq_ne)))
  let LHS : (E → ℝ) → E → ℝ := fun w x ↦
    χ x * (3 * (Δ w x * (‖∇ w x‖ ^ 2 / w x)) - ‖∇ w x‖ ^ 4 / (w x) ^ 2 -
      8 * (w x * hessianFrobNormSq (fun y ↦ √(w y)) x) +
      8 * (w x * (Δ (fun y ↦ √(w y)) x) ^ 2))
  have hLHS_n : Tendsto (fun n : ℕ ↦ ∫ x : E, LHS (u_n n) x) atTop (𝓝 (∫ x : E, LHS u x)) := by
    have hrew : ∀ w : E → ℝ, ∫ x : E, LHS w x = ∫ x in K, LHS w x := fun w ↦ by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hx_gt : 2 * R < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      simp [LHS, χ, radialCutoff_eq_zero_of_two_mul_le_norm hR hx_gt.le]
    simp_rw [hrew]
    set d : ℝ := (finrank ℝ E : ℝ)
    set M_lap : ℝ := d * M₂
    set M_hv : ℝ := d ^ 2 * ((1 / 2 : ℝ) * (m / 2) ^ (-(1 : ℝ) / 2) * M₂ +
      (1 / 4 : ℝ) * (m / 2) ^ (-(3 : ℝ) / 2) * M₁ ^ 2) ^ 2
    set M_lv : ℝ := (1 / 2 : ℝ) * (M_lap / √(m / 2) + (1 / 2 : ℝ) * (M₁ ^ 2 / ((m / 2) * √(m / 2))))
    set B_L : ℝ := 3 * (M_lap * (M₁ ^ 2 / (m / 2))) + M₁ ^ 4 / (m / 2) ^ 2 +
      8 * (M₀ * M_hv) + 8 * (M₀ * M_lv ^ 2)
    have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
    have hbound_int : Integrable (fun _ : E ↦ B_L) (volume.restrict K) :=
      integrableOn_const hK_fin.ne
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : E ↦ B_L) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hun2 : ContDiff ℝ 2 (u_n n) := (hun_cd n).of_le (by simp)
      have hvn2 : ContDiff ℝ 2 (v_n n) := by
        have heq : v_n n = fun y ↦ (u_n n y) ^ ((1 : ℝ) / 2) :=
          funext fun y ↦ Real.sqrt_eq_rpow _
        rw [heq]
        exact hun2.rpow_const_of_ne fun x ↦ (hun_pos n x).ne'
      have hgrad_c : Continuous (∇ (u_n n)) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hun2.continuous_fderiv (by norm_num))
      have hhess_c : Continuous (hessianFrobNormSq (v_n n)) := by
        set b := stdOrthonormalBasis ℝ E
        have heq : hessianFrobNormSq (v_n n) = fun x ↦
            ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
              (iteratedFDeriv ℝ 2 (v_n n) x ![b i, b j]) ^ 2 :=
          funext fun x ↦ hessianFrobNormSq_def _ x
        rw [heq]
        exact continuous_sum_finset_c2 Finset.univ fun i _ ↦
          continuous_sum_finset_c2 Finset.univ fun j _ ↦
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b j]).continuous.comp
            (hvn2.continuous_iteratedFDeriv (m := 2) le_rfl)).pow 2)
      have hcont_L : Continuous (LHS (u_n n)) := by
        have hχc : Continuous χ := (contDiff_radialCutoff (E := E) R (n := 1)).continuous
        have huc : Continuous (u_n n) := (hun_cd n).continuous
        have hlapc : Continuous (Δ (u_n n)) := hun2.continuous_laplacian
        exact hχc.mul (((((hlapc.mul ((hgrad_c.norm.pow 2).div huc
          fun x ↦ (hun_pos n x).ne')).const_mul 3).sub ((hgrad_c.norm.pow 4).div (huc.pow 2)
            fun x ↦ pow_ne_zero 2 (hun_pos n x).ne')).sub ((huc.mul hhess_c).const_mul 8)).add
          ((huc.mul (hvn2.continuous_laplacian.pow 2)).const_mul 8))
      exact hcont_L.aestronglyMeasurable
    · filter_upwards [hlow_ev, hbd0, hbd1, hbd2] with n hlow hb0 hb1 hb2
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      have hx_lo : m / 2 ≤ u_n n x := hlow x hx
      have hx_hi : u_n n x ≤ M₀ := by
        simpa [abs_of_pos (hun_pos n x)] using hb0 x hx
      have hx_g : ‖∇ (u_n n) x‖ ≤ M₁ := by
        change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u_n n) x)‖ ≤ M₁
        rw [((InnerProductSpace.toDual ℝ E).symm).norm_map]
        exact hb1 x hx
      have hx_d2 : ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤ M₂ := hb2 x hx
      have hx_lap : |Δ (u_n n) x| ≤ M_lap := by
        set b := stdOrthonormalBasis ℝ E
        rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
        simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
        calc ‖∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (u_n n) x ![b i, b i]‖
            ≤ ∑ i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (u_n n) x ![b i, b i]‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [Fin.prod_univ_two, b.norm_eq_one i] using
                (iteratedFDeriv ℝ 2 (u_n n) x).le_opNorm ![b i, b i]
          _ = d * ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by simp [d]
          _ ≤ d * M₂ := mul_le_mul_of_nonneg_left hx_d2 (Nat.cast_nonneg _)
      have hx_r1 : (u_n n x) ^ (-(1 : ℝ) / 2) ≤ (m / 2) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx_lo (by norm_num)
      have hx_r3 : (u_n n x) ^ (-(3 : ℝ) / 2) ≤ (m / 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx_lo (by norm_num)
      have hx_hv : hessianFrobNormSq (v_n n) x ≤ M_hv := by
        set b := stdOrthonormalBasis ℝ E
        have hvn_sq : (fun y ↦ √(u_n n y)) = fun y ↦ (u_n n y) ^ ((1 : ℝ) / 2) :=
          funext fun y ↦ Real.sqrt_eq_rpow _
        rw [hessianFrobNormSq_def]
        have hterm : ∀ i j : Fin (finrank ℝ E),
            (iteratedFDeriv ℝ 2 (v_n n) x ![b i, b j]) ^ 2 ≤
              ((1 / 2 : ℝ) * (m / 2) ^ (-(1 : ℝ) / 2) * M₂ +
                (1 / 4 : ℝ) * (m / 2) ^ (-(3 : ℝ) / 2) * M₁ ^ 2) ^ 2 := by
          intro i j
          have hid : iteratedFDeriv ℝ 2 (v_n n) x ![b i, b j] =
              (1 / 2 : ℝ) * (u_n n x) ^ (-(1 : ℝ) / 2) *
                  iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j] -
                (1 / 4 : ℝ) * (u_n n x) ^ (-(3 : ℝ) / 2) *
                  fderiv ℝ (u_n n) x (b i) * fderiv ℝ (u_n n) x (b j) := by
            have h := congrArg (fun g : E → ℝ ↦ iteratedFDeriv ℝ 2 g x ![b i, b j]) hvn_sq
            rw [h, iteratedFDeriv_two_rpow_apply ((hun_cd n).of_le (by simp)) (hun_pos n x)
              ((1 : ℝ) / 2)]
            norm_num
            ring
          rw [← sq_abs, hid]
          have h1 : |iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]| ≤ M₂ := by
            have hle : |iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j]| ≤
                ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by
              simpa [Fin.prod_univ_two, b.norm_eq_one i, b.norm_eq_one j, Real.norm_eq_abs] using
                (iteratedFDeriv ℝ 2 (u_n n) x).le_opNorm ![b i, b j]
            exact hle.trans hx_d2
          have hfi : |fderiv ℝ (u_n n) x (b i)| ≤ M₁ := by
            have hle : |fderiv ℝ (u_n n) x (b i)| ≤ ‖fderiv ℝ (u_n n) x‖ := by
              simpa [b.norm_eq_one i, Real.norm_eq_abs] using (fderiv ℝ (u_n n) x).le_opNorm (b i)
            exact hle.trans (hb1 x hx)
          have hfj : |fderiv ℝ (u_n n) x (b j)| ≤ M₁ := by
            have hle : |fderiv ℝ (u_n n) x (b j)| ≤ ‖fderiv ℝ (u_n n) x‖ := by
              simpa [b.norm_eq_one j, Real.norm_eq_abs] using (fderiv ℝ (u_n n) x).le_opNorm (b j)
            exact hle.trans (hb1 x hx)
          have habs : |(1 / 2 : ℝ) * (u_n n x) ^ (-(1 : ℝ) / 2) *
                iteratedFDeriv ℝ 2 (u_n n) x ![b i, b j] -
              (1 / 4 : ℝ) * (u_n n x) ^ (-(3 : ℝ) / 2) *
                fderiv ℝ (u_n n) x (b i) * fderiv ℝ (u_n n) x (b j)| ≤
              (1 / 2 : ℝ) * (m / 2) ^ (-(1 : ℝ) / 2) * M₂ +
                (1 / 4 : ℝ) * (m / 2) ^ (-(3 : ℝ) / 2) * M₁ ^ 2 := by
            have h1_2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
            have h1_4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
            have hrp1 : 0 ≤ (u_n n x) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (hun_pos n x).le _
            have hrp3 : 0 ≤ (u_n n x) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (hun_pos n x).le _
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg h1_2, abs_of_nonneg hrp1,
              abs_mul, abs_mul, abs_mul, abs_of_nonneg h1_4, abs_of_nonneg hrp3]
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left hx_r1 h1_2) h1
              (abs_nonneg _) (by positivity)
            have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx_r3 h1_4) hfi
              (abs_nonneg _) (by positivity)) hfj (abs_nonneg _) (by positivity)
            linarith [show M₁ * M₁ = M₁ ^ 2 by ring]
          gcongr
        calc ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
              (iteratedFDeriv ℝ 2 (v_n n) x ![b i, b j]) ^ 2
            ≤ ∑ _i : Fin (finrank ℝ E), ∑ _j : Fin (finrank ℝ E),
                ((1 / 2 : ℝ) * (m / 2) ^ (-(1 : ℝ) / 2) * M₂ +
                  (1 / 4 : ℝ) * (m / 2) ^ (-(3 : ℝ) / 2) * M₁ ^ 2) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = M_hv := by simp [M_hv, d, sq]; ring
      have hx_lv : |Δ (v_n n) x| ≤ M_lv := by
        rw [laplacian_sqrt_eq ((hun_cd n).of_le (by simp)) (hun_pos n) x, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hsq_lo : √(m / 2) ≤ √(u_n n x) := Real.sqrt_le_sqrt hx_lo
        have h1 : |Δ (u_n n) x / √(u_n n x)| ≤ M_lap / √(m / 2) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hun_pos n x))]
          exact div_le_div₀ (by positivity) hx_lap (Real.sqrt_pos.mpr (half_pos hm_pos)) hsq_lo
        have h2 : |(1 / 2 : ℝ) * (‖∇ (u_n n) x‖ ^ 2 / (u_n n x * √(u_n n x)))| ≤
            (1 / 2 : ℝ) * (M₁ ^ 2 / ((m / 2) * √(m / 2))) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (div_nonneg (sq_nonneg _)
              (mul_nonneg (hun_pos n x).le (Real.sqrt_nonneg _)))]
          refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (by gcongr)
            (mul_pos (half_pos hm_pos) (Real.sqrt_pos.mpr (half_pos hm_pos)))
            (mul_le_mul hx_lo hsq_lo (Real.sqrt_nonneg _) (hun_pos n x).le)) (by positivity)
        have htri := (abs_sub _ _).trans (add_le_add h1 h2)
        exact mul_le_mul_of_nonneg_left htri (by positivity)
      have hx_chi : |χ x| ≤ 1 := by
        rw [abs_of_nonneg (radialCutoff_nonneg R x)]
        exact radialCutoff_le_one R x
      rw [Real.norm_eq_abs]
      dsimp only [LHS]
      rw [abs_mul]
      have hterm_b : |3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) -
            ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2 -
            8 * (u_n n x * hessianFrobNormSq (v_n n) x) +
            8 * (u_n n x * (Δ (v_n n) x) ^ 2)| ≤ B_L := by
        have h1 : |3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x))| ≤
            3 * (M_lap * (M₁ ^ 2 / (m / 2))) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul,
            abs_of_nonneg (div_nonneg (sq_nonneg _) (hun_pos n x).le)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul hx_lap
            (div_le_div₀ (sq_nonneg M₁) (by gcongr) (half_pos hm_pos) hx_lo)
            (div_nonneg (sq_nonneg _) (hun_pos n x).le) (by positivity)) (by norm_num)
        have h2 : |‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2| ≤ M₁ ^ 4 / (m / 2) ^ 2 := by
          rw [abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _))]
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
        have h3 : |8 * (u_n n x * hessianFrobNormSq (v_n n) x)| ≤ 8 * (M₀ * M_hv) := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg (hun_pos n x).le (hessianFrobNormSq_nonneg _ x)))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hx_hi hx_hv (hessianFrobNormSq_nonneg _ x) (by positivity)) (by norm_num)
        have h4 : |8 * (u_n n x * (Δ (v_n n) x) ^ 2)| ≤ 8 * (M₀ * M_lv ^ 2) := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hun_pos n x).le (sq_nonneg _)))]
          have hl2 : (Δ (v_n n) x) ^ 2 ≤ M_lv ^ 2 := by
            rw [← sq_abs]
            gcongr
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hx_hi hl2 (sq_nonneg _) (by positivity)) (by norm_num)
        have htri1 := abs_add_le
          (3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) -
            ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2 -
            8 * (u_n n x * hessianFrobNormSq (v_n n) x))
          (8 * (u_n n x * (Δ (v_n n) x) ^ 2))
        have htri2 := abs_sub
          (3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) -
            ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2)
          (8 * (u_n n x * hessianFrobNormSq (v_n n) x))
        have htri3 := abs_sub
          (3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)))
          (‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2)
        dsimp only [v_n, B_L] at h3 h4 htri1 htri2 ⊢
        linarith
      calc |χ x| * |3 * (Δ (u_n n) x * (‖∇ (u_n n) x‖ ^ 2 / u_n n x)) -
              ‖∇ (u_n n) x‖ ^ 4 / (u_n n x) ^ 2 -
              8 * (u_n n x * hessianFrobNormSq (v_n n) x) +
              8 * (u_n n x * (Δ (v_n n) x) ^ 2)|
          ≤ 1 * B_L := mul_le_mul hx_chi hterm_b (abs_nonneg _) zero_le_one
        _ = B_L := one_mul _
    · refine ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ ?_
      dsimp only [LHS]
      refine tendsto_const_nhds.mul ?_
      have hdiv1 := ((hpt_grad x hx).norm.pow 2).div (hpt0 x hx) (hu_pos x).ne'
      have hdiv2 := ((hpt_grad x hx).norm.pow 4).div ((hpt0 x hx).pow 2)
        (pow_ne_zero 2 (hu_pos x).ne')
      exact ((((tendsto_const_nhds.mul ((hpt_lap x hx).mul hdiv1)).sub hdiv2).sub
        (tendsto_const_nhds.mul ((hpt0 x hx).mul (hpt_hess_v x hx)))).add
        (tendsto_const_nhds.mul ((hpt0 x hx).mul ((hpt_lap_v x hx).pow 2))))
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      ∫ x in A, (2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ + 2 * |Δ (u_n n) x| +
        ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖) atTop
      (𝓝 (∫ x in A, (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
        ‖∇ u x‖ ^ 2 / u x) * ‖∇ u x‖)) := by
    set d : ℝ := (finrank ℝ E : ℝ)
    set M_lap : ℝ := d * M₂
    set B_R : ℝ := (2 * M₂ + 2 * M_lap + M₁ ^ 2 / (m / 2)) * M₁
    have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
    have hA_fin : volume A < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top
    have hbound_int : Integrable (fun _ : E ↦ B_R) (volume.restrict A) :=
      integrableOn_const hA_fin.ne
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : E ↦ B_R) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have hun3 : ContDiff ℝ 3 (u_n n) := (hun_cd n).of_le (by simp)
      have hgrad_cd : ContDiff ℝ 2 (fun z : E ↦ ∇ (u_n n) z) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hun3.fderiv_right (by norm_num))
      have hcont_R : Continuous (fun x : E ↦
          (2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ + 2 * |Δ (u_n n) x| +
            ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖) :=
        ((((hgrad_cd.continuous_fderiv (by norm_num)).norm.const_mul 2).add
          (((hun_cd n).of_le (by simp)).continuous_laplacian.abs.const_mul 2)).add
          ((hgrad_cd.continuous.norm.pow 2).div (hun_cd n).continuous
            fun x ↦ (hun_pos n x).ne')).mul hgrad_cd.continuous.norm
      exact hcont_R.aestronglyMeasurable
    · filter_upwards [hlow_ev, hbd1, hbd2] with n hlow hb1 hb2
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      have hxK : x ∈ K := hx.1
      have hx_lo : m / 2 ≤ u_n n x := hlow x hxK
      have hx_g : ‖∇ (u_n n) x‖ ≤ M₁ := by
        change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u_n n) x)‖ ≤ M₁
        rw [((InnerProductSpace.toDual ℝ E).symm).norm_map]
        exact hb1 x hxK
      have hx_d2 : ‖iteratedFDeriv ℝ 2 (u_n n) x‖ ≤ M₂ := hb2 x hxK
      have hx_fg : ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ ≤ M₂ :=
        (norm_iteratedFDeriv_two_le_fderiv_grad ((hun_cd n).of_le (by simp)) x).trans hx_d2
      have hx_lap : |Δ (u_n n) x| ≤ M_lap := by
        set b := stdOrthonormalBasis ℝ E
        rw [← Real.norm_eq_abs, laplacian_eq_traceL_iteratedFDeriv]
        simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
        calc ‖∑ i : Fin (finrank ℝ E), iteratedFDeriv ℝ 2 (u_n n) x ![b i, b i]‖
            ≤ ∑ i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (u_n n) x ![b i, b i]‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : Fin (finrank ℝ E), ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [Fin.prod_univ_two, b.norm_eq_one i] using
                (iteratedFDeriv ℝ 2 (u_n n) x).le_opNorm ![b i, b i]
          _ = d * ‖iteratedFDeriv ℝ 2 (u_n n) x‖ := by simp [d]
          _ ≤ d * M₂ := mul_le_mul_of_nonneg_left hx_d2 (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (add_nonneg (add_nonneg (by positivity) (by positivity))
          (div_nonneg (sq_nonneg _) (hun_pos n x).le)) (norm_nonneg _))]
      have hdiv_le : ‖∇ (u_n n) x‖ ^ 2 / u_n n x ≤ M₁ ^ 2 / (m / 2) :=
        div_le_div₀ (sq_nonneg M₁) (by gcongr) (half_pos hm_pos) hx_lo
      exact mul_le_mul (by linarith) hx_g (norm_nonneg _) (by positivity)
    · refine ae_restrict_of_forall_mem hA_meas fun x hx ↦ ?_
      have hxK : x ∈ K := hx.1
      have hdiv := ((hpt_grad x hxK).norm.pow 2).div (hpt0 x hxK) (hu_pos x).ne'
      exact (((((hpt_fderiv_grad x hxK).norm.const_mul 2).add
        ((hpt_lap x hxK).abs.const_mul 2)).add hdiv).mul (hpt_grad x hxK).norm)
  have hstep_n : ∀ n : ℕ, |∫ x : E, LHS (u_n n) x| ≤
      (C_χ / R) * ∫ x in A, (2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ +
        2 * |Δ (u_n n) x| + ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖ := by
    intro n
    rw [show ∫ x : E, LHS (u_n n) x = ∫ x in A,
        (2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ -
          2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ -
          (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ) from
      smooth_cutoff_bochner_error_eq ((hun_cd n).of_le (by simp)) (hun_pos n) hR]
    have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
    have hun3 : ContDiff ℝ 3 (u_n n) := (hun_cd n).of_le (by simp)
    have hgrad_cd : ContDiff ℝ 2 (fun z : E ↦ ∇ (u_n n) z) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hun3.fderiv_right (by norm_num))
    have hχ_cd : ContDiff ℝ 1 χ := contDiff_radialCutoff (E := E) R (n := 1)
    have hgrad_χ_c : Continuous (∇ χ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv one_ne_zero)
    have hbd_int : Integrable (fun x : E ↦
        (C_χ / R) * ((2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ + 2 * |Δ (u_n n) x| +
          ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖)) (volume.restrict A) :=
      (((((hgrad_cd.continuous_fderiv (by norm_num)).norm.const_mul 2).add
        (((hun_cd n).of_le (by simp)).continuous_laplacian.abs.const_mul 2)).add
        ((hgrad_cd.continuous.norm.pow 2).div (hun_cd n).continuous
          fun x ↦ (hun_pos n x).ne')).mul hgrad_cd.continuous.norm |>.const_mul (C_χ / R)
        |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (2 * R))).mono_set
        Set.sdiff_subset
    have hE_int : Integrable (fun x : E ↦
        2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ -
          2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ -
          (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ) (volume.restrict A) :=
      ((((((hgrad_cd.continuous_fderiv (by norm_num)).clm_apply hgrad_χ_c).inner
        hgrad_cd.continuous).const_mul 2).sub
        ((((hun_cd n).of_le (by simp)).continuous_laplacian.const_mul 2).mul
          (hgrad_cd.continuous.inner hgrad_χ_c))).sub
        (((hgrad_cd.continuous.norm.pow 2).div (hun_cd n).continuous
          fun x ↦ (hun_pos n x).ne').mul (hgrad_cd.continuous.inner hgrad_χ_c))
        |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (2 * R))).mono_set
        Set.sdiff_subset
    calc |∫ x in A, 2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ -
          2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ -
          (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ|
        ≤ ∫ x in A, |2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ -
          2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ -
          (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in A, (C_χ / R) *
            ((2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ + 2 * |Δ (u_n n) x| +
              ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖) := by
          refine setIntegral_mono_on hE_int.abs hbd_int hA_meas fun x _ ↦ ?_
          have hchi_le : ‖∇ χ x‖ ≤ C_χ / R := (hgrad_chi hR).2 x
          have h1 : |2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ| ≤
              2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ * (C_χ / R) * ‖∇ (u_n n) x‖ := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ|
                ≤ 2 * (‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x)‖ * ‖∇ (u_n n) x‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
              _ ≤ 2 * ((‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ * ‖∇ χ x‖) * ‖∇ (u_n n) x‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (by norm_num)
              _ ≤ 2 * ((‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ * (C_χ / R)) * ‖∇ (u_n n) x‖) := by
                  gcongr
              _ = _ := by ring
          have h2 : |2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ| ≤
              2 * |Δ (u_n n) x| * (C_χ / R) * ‖∇ (u_n n) x‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |Δ (u_n n) x| * |⟪∇ (u_n n) x, ∇ χ x⟫_ℝ|
                ≤ 2 * |Δ (u_n n) x| * (‖∇ (u_n n) x‖ * ‖∇ χ x‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
              _ ≤ 2 * |Δ (u_n n) x| * (‖∇ (u_n n) x‖ * (C_χ / R)) := by gcongr
              _ = _ := by ring
          have h3 : |(‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ| ≤
              (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * (C_χ / R) * ‖∇ (u_n n) x‖ := by
            have hq_nn : 0 ≤ ‖∇ (u_n n) x‖ ^ 2 / u_n n x :=
              div_nonneg (sq_nonneg _) (hun_pos n x).le
            rw [abs_mul, abs_of_nonneg hq_nn]
            calc (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * |⟪∇ (u_n n) x, ∇ χ x⟫_ℝ|
                ≤ (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * (‖∇ (u_n n) x‖ * ‖∇ χ x‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq_nn
              _ ≤ (‖∇ (u_n n) x‖ ^ 2 / u_n n x) * (‖∇ (u_n n) x‖ * (C_χ / R)) := by gcongr
              _ = _ := by ring
          have htri1 := abs_sub
            (2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ -
              2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ)
            ((‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ)
          have htri2 := abs_sub
            (2 * ⟪fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x (∇ χ x), ∇ (u_n n) x⟫_ℝ)
            (2 * Δ (u_n n) x * ⟪∇ (u_n n) x, ∇ χ x⟫_ℝ)
          linarith
      _ = (C_χ / R) * ∫ x in A, (2 * ‖fderiv ℝ (fun z : E ↦ ∇ (u_n n) z) x‖ +
            2 * |Δ (u_n n) x| + ‖∇ (u_n n) x‖ ^ 2 / u_n n x) * ‖∇ (u_n n) x‖ :=
          integral_const_mul _ _
  exact le_of_tendsto_of_tendsto hLHS_n.abs (hRHS_lim.const_mul (C_χ / R))
    (Eventually.of_forall hstep_n)

end C2CutoffBochnerBound

end Papers.arxiv_2601_12944
