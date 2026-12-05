module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00552.FrequencyBridge

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resolvent Bounds, Causal State Regularity, State Transfer Identity, and LTI Gain

This module establishes the linear state-space and frequency-domain estimates used across
Sections 2–6 of Birgit Hillebrecht, *"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic
output systems"* (`arXiv:2607.00552v2`):

* Continuity and uniform Frobenius bounds on $i\mathbb{R}$ for $(i\omega I - A)^{-1}$ and
  $(i\omega I - A)^{-1} B$ when $A$ is Hurwitz-stable.
* Vector-space closure (`MemTimeL2.add`, `MemTimeL2.sub`, `MemTimeL2.smul`) and triangle
  inequality (`timeL2Norm_add_le`) for causal $L_2([0, \infty))$ signals.
* $L_\infty$ and $L_2$ regularity of the causal state trajectory
  $x(t) = \int_0^t \mathrm{e}^{\tau A} B u(t - \tau)\,\mathrm{d}\tau$ for
  $u \in L_2([0, \infty), \mathbb{R}^m)$, including `vecNorm_causalState_le` and a quantitative
  $L_2$ Young convolution bound.
* Frequency-domain state identity $X(i\omega) = (i\omega I - A)^{-1} B U(i\omega)$ a.e. on
  $\mathbb{R}$ (`causalL2Fourier_causalState_ae`).
* LTI transfer matrix, $\mathcal{H}_\infty$ norm, and the $L_2$-$L_2$ gain bound `\eqref{eq:CD}`
  (`Hil26.tex:415, 429, 448-450`).
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped Matrix

namespace Papers.arxiv_2607_00552

/-! ### Private Analytical Helpers -/

private lemma pred_sum_finset {α ι E : Type*} [AddCommMonoid E] {P : (α → E) → Prop}
    (h0 : P (fun _ ↦ 0)) (hadd : ∀ {f g}, P f → P g → P (fun x ↦ f x + g x))
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, P (f i)) :
    P (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact hadd (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : α ↦ ∑ i ∈ s, f i x) :=
  pred_sum_finset (P := Continuous) continuous_const Continuous.add s hf

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ Integrable g μ) (integrable_zero α E μ) Integrable.add s hf

private lemma aestronglyMeasurable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  pred_sum_finset (P := fun g ↦ AEStronglyMeasurable g μ)
    aestronglyMeasurable_const AEStronglyMeasurable.add s hf

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma aestronglyMeasurable_pi_fin {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Finite ι] [NormedField 𝕜] {f : α → ι → 𝕜}
    (hf : ∀ i : ι, AEStronglyMeasurable (fun x ↦ f x i) μ) : AEStronglyMeasurable f μ := by
  classical
  have := Fintype.ofFinite ι
  rw [show f = fun x ↦ ∑ i : ι, Pi.single (M := fun _ : ι ↦ 𝕜) i (f x i) from
    funext fun x ↦ funext fun j ↦ by simp [Pi.single_apply]]
  refine aestronglyMeasurable_sum_finset Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (Pi.single (M := fun _ : ι ↦ 𝕜) i) :=
    continuous_pi fun j ↦ by
      by_cases hij : j = i
      · subst hij
        rw [show (fun a : 𝕜 ↦ Pi.single (M := fun _ : ι ↦ 𝕜) j a j) = id by ext a; simp]
        exact continuous_id
      · simpa [Pi.single_apply, hij] using continuous_const
  exact hcont.comp_aestronglyMeasurable (hf i)

private lemma coeFn_sum_finset_Lp {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ i ∈ s, g i)) =ᵐ[volume] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    rw [Finset.sum_empty, hx]; rfl
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ t, g i), ih] with x hx1 hx2
    simp only [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma continuous_vecNormSq {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNormSq : (ι → 𝕜) → ℝ) := by
  rw [show (vecNormSq : (ι → 𝕜) → ℝ) = fun v ↦ ∑ i : ι, ‖v i‖ ^ 2 from funext vecNormSq_def]
  exact continuous_sum_finset Finset.univ fun i _ ↦ (continuous_apply i).norm.pow 2

private lemma continuous_vecNorm {ι 𝕜 : Type*} [Fintype ι] [SeminormedAddCommGroup 𝕜] :
    Continuous (vecNorm : (ι → 𝕜) → ℝ) := by
  rw [show (vecNorm : (ι → 𝕜) → ℝ) = fun v ↦ Real.sqrt (vecNormSq v) from funext vecNorm_def]
  exact Real.continuous_sqrt.comp continuous_vecNormSq

private lemma vecNorm_add_le {ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜]
    (u v : ι → 𝕜) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  rw [← Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)), vecNorm_def]
  apply Real.sqrt_le_sqrt
  have hcs : ∑ i : ι, ‖u i‖ * ‖v i‖ ≤ vecNorm u * vecNorm v := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      vecNorm_def, vecNorm_def, ← Real.sqrt_mul (vecNormSq_nonneg u), vecNormSq_def, vecNormSq_def]
    exact Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))
  have hsq : vecNormSq (u + v) ≤ vecNormSq u + 2 * (∑ i : ι, ‖u i‖ * ‖v i‖) + vecNormSq v := by
    simp only [vecNormSq_def, Pi.add_apply]
    calc ∑ i : ι, ‖u i + v i‖ ^ 2
        ≤ ∑ i : ι, (‖u i‖ + ‖v i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ i : ι, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : ι, ‖u i‖ ^ 2) + 2 * (∑ i : ι, ‖u i‖ * ‖v i‖) + ∑ i : ι, ‖v i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [sq_vecNorm u, sq_vecNorm v]

private lemma vecNormSq_add_le {ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜]
    (u v : ι → 𝕜) : vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le u v) 2
  rw [sq_vecNorm] at h1
  nlinarith [sq_nonneg (vecNorm u - vecNorm v), sq_vecNorm u, sq_vecNorm v]

private lemma vecNormSq_sub_le {ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜]
    (u v : ι → 𝕜) : vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  rw [sub_eq_add_neg]
  have hneg : vecNormSq (-v) = vecNormSq v := by simp [vecNormSq_def]
  simpa [hneg] using vecNormSq_add_le u (-v)

private lemma vecNormSq_eq_zero_iff {ι 𝕜 : Type*} [Fintype ι] [NormedAddCommGroup 𝕜]
    {v : ι → 𝕜} : vecNormSq v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))),
    fun h ↦ by rw [h]; exact vecNormSq_zero⟩
  rw [← h, vecNormSq_def]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)

private lemma frobNorm_add_le {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [NormedDivisionRing 𝕜]
    (X Y : Matrix ι κ 𝕜) : frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
  rw [frobNorm_eq_vecNorm_vec, frobNorm_eq_vecNorm_vec, frobNorm_eq_vecNorm_vec, Matrix.vec_add]
  exact vecNorm_add_le X.vec Y.vec

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {φ ψ : ℝ → ℝ}
    (hφ0 : ∀ t, 0 ≤ φ t) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hφm : AEStronglyMeasurable φ μ) (hψm : AEStronglyMeasurable ψ μ)
    (hφ2 : Integrable (fun t ↦ φ t ^ 2) μ) (hψ2 : Integrable (fun t ↦ ψ t ^ 2) μ) :
    ∫ t, φ t * ψ t ∂μ ≤ Real.sqrt (∫ t, φ t ^ 2 ∂μ) * Real.sqrt (∫ t, ψ t ^ 2 ∂μ) := by
  have hφp : MemLp φ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hφm]
    exact hφ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hφ0 t)])
  have hψp : MemLp ψ (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, memLp_two_iff_integrable_sq_norm hψm]
    exact hψ2.congr (.of_forall fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hψ0 t)])
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two (.of_forall hφ0) (.of_forall hψ0) hφp hψp
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using h

private lemma vecNorm_integral_le {n : Type*} [Fintype n] {μ : Measure ℝ}
    {g : ℝ → n → ℝ} (hg : Integrable g μ) :
    vecNorm (∫ τ, g τ ∂μ) ≤ ∫ τ, vecNorm (g τ) ∂μ := by
  set w := ∫ τ, g τ ∂μ
  have hcoord : ∀ i : n, w i = ∫ τ, g τ i ∂μ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).integral_comp_comm hg).symm
  have hint_c : ∀ i : n, Integrable (fun τ ↦ w i * g τ i) μ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).integrable_comp hg).const_mul _
  have hint_v : Integrable (fun τ ↦ vecNorm (g τ)) μ := by
    refine (hg.norm.const_mul (Real.sqrt (Fintype.card n : ℝ))).mono'
      ((continuous_vecNorm (ι := n) (𝕜 := ℝ)).comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (vecNorm_nonneg _), vecNorm_def,
      ← Real.sqrt_sq (norm_nonneg (g τ)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [vecNormSq_def]
    calc ∑ i : n, ‖g τ i‖ ^ 2
        ≤ ∑ _i : n, ‖g τ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (g τ) i) 2
      _ = (Fintype.card n : ℝ) * ‖g τ‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsq : vecNormSq w ≤ vecNorm w * ∫ τ, vecNorm (g τ) ∂μ := by
    calc vecNormSq w
        = ∑ i : n, ∫ τ, w i * g τ i ∂μ := by
            rw [vecNormSq_def]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs, sq, hcoord i, integral_const_mul]
      _ = ∫ τ, ∑ i : n, w i * g τ i ∂μ :=
          (integral_sum_finset Finset.univ fun i _ ↦ hint_c i).symm
      _ ≤ ∫ τ, vecNorm w * vecNorm (g τ) ∂μ :=
          integral_mono (integrable_sum_finset Finset.univ fun i _ ↦ hint_c i)
            (hint_v.const_mul (vecNorm w)) fun τ ↦
            (le_abs_self _).trans (by
              simpa [dotProduct] using norm_dotProduct_le_vecNorm_mul_vecNorm w (g τ))
      _ = vecNorm w * ∫ τ, vecNorm (g τ) ∂μ := integral_const_mul _ _
  rw [← sq_vecNorm] at hsq
  by_cases hw : vecNorm w = 0
  · rw [hw]; exact integral_nonneg fun _ ↦ vecNorm_nonneg _
  · have hwpos : 0 < vecNorm w := lt_of_le_of_ne (vecNorm_nonneg w) (Ne.symm hw)
    nlinarith

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume := by
  rw [show (fun τ : ℝ ↦ t - τ) = (fun x : ℝ ↦ t + x) ∘ (fun τ : ℝ ↦ -τ) from
    funext fun τ ↦ sub_eq_add_neg t τ]
  exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)

private lemma quasiMeasurePreserving_sub_prod :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
  have hshear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) :=
      (measurable_fst.sub measurable_snd).prodMk measurable_snd
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
    refine lintegral_congr fun τ ↦ ?_
    exact (measurePreserving_sub_right volume τ).measure_preimage
      (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
  exact Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving

/-! ### 1. Resolvent and State Transfer Continuity and Boundedness on `iℝ` -/

/-- Continuity of the resolvent $\omega \mapsto (i\omega I - A)^{-1}$ on $\mathbb{R}$ for Hurwitz
$A$. -/
theorem continuous_resolventMat_imag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Continuous (fun ω : ℝ ↦ resolventMat A (Complex.I * (ω : ℂ))) := by
  obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hrew : (fun ω : ℝ ↦ resolventMat A (Complex.I * (ω : ℂ)) i j) =
      fun ω : ℝ ↦ ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) i j : ℝ) : ℂ) := funext fun ω ↦ by
    simpa [Matrix.of_apply] using
      (congr_fun (congr_fun (integral_exp_neg_imag_mul_exp_smul hA ω) i) j).symm
  rw [hrew]
  refine continuous_of_dominated (bound := fun t : ℝ ↦ K * Real.exp (-α * t))
    (fun ω ↦ ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_exp_smul_entry A i j))).aestronglyMeasurable)
    (fun ω ↦ ?_) ((integrableOn_exp_neg_mul_Ici hα).const_mul K)
    (.of_forall fun t ↦ (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg.mul continuous_const)).mul
      continuous_const)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real]
  have hre : (-(Complex.I * (ω : ℂ)) * (t : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]; exact hE t ht i j

/-- Continuity of the input-to-state transfer matrix $\omega \mapsto (i\omega I - A)^{-1} B$ on
$\mathbb{R}$ for Hurwitz $A$. -/
theorem continuous_stateTransferMat_imag {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    Continuous (fun ω : ℝ ↦ stateTransferMat A B (Complex.I * (ω : ℂ))) := by
  have hres := continuous_resolventMat_imag hA
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun ω : ℝ ↦ stateTransferMat A B (Complex.I * (ω : ℂ)) i j) =
      fun ω : ℝ ↦ ∑ k : n, resolventMat A (Complex.I * (ω : ℂ)) i k * (B k j : ℂ) from
      funext fun ω ↦ by simp [stateTransferMat_def, Matrix.mul_apply]]
  exact continuous_sum_finset Finset.univ fun k _ ↦
    (((continuous_apply k).comp ((continuous_apply i).comp hres)).mul continuous_const)

/-- Uniform Frobenius-norm bound for the resolvent $(i\omega I - A)^{-1}$ on $i\mathbb{R}$ when
$A$ is Hurwitz-stable. -/
theorem exists_bound_frobNorm_resolventMat_imag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, frobNorm (resolventMat A (Complex.I * (ω : ℂ))) ≤ C := by
  obtain ⟨K, α, hK, hα, hE⟩ := exists_exp_decay_entry hA
  set M : ℝ := ∫ t in Set.Ici (0 : ℝ), K * Real.exp (-α * t)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨(Fintype.card n : ℝ) * M, by positivity, fun ω ↦ ?_⟩
  have hentry : ∀ i j : n, ‖resolventMat A (Complex.I * (ω : ℂ)) i j‖ ≤ M := fun i j ↦ by
    rw [show resolventMat A (Complex.I * (ω : ℂ)) i j =
        ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
          ((NormedSpace.exp (t • A) i j : ℝ) : ℂ) by
      simpa [Matrix.of_apply] using
        (congr_fun (congr_fun (integral_exp_neg_imag_mul_exp_smul hA ω) i) j).symm]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hcont : Continuous (fun t : ℝ ↦ ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)‖) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (continuous_exp_smul_entry A i j))).norm
    have hbd : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ici (0 : ℝ)),
        ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
          ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)‖ ≤ K * Real.exp (-α * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-(Complex.I * (ω : ℂ)) * (t : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]; exact hE t ht i j
    exact integral_mono_ae (Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul K)
      hcont.aestronglyMeasurable
      (hbd.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)]))
      ((integrableOn_exp_neg_mul_Ici hα).const_mul K) hbd
  rw [frobNorm_def, ← Real.sqrt_sq (show 0 ≤ (Fintype.card n : ℝ) * M by positivity)]
  apply Real.sqrt_le_sqrt; rw [frobNormSq_def]
  calc ∑ i : n, ∑ j : n, ‖resolventMat A (Complex.I * (ω : ℂ)) i j‖ ^ 2
      ≤ ∑ _i : n, ∑ _j : n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
    _ = ((Fintype.card n : ℝ) * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform Frobenius-norm bound for the state transfer matrix $(i\omega I - A)^{-1} B$ on
$i\mathbb{R}$ when $A$ is Hurwitz-stable. -/
theorem exists_bound_frobNorm_stateTransferMat_imag {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, frobNorm (stateTransferMat A B (Complex.I * (ω : ℂ))) ≤ C := by
  obtain ⟨C₀, hC₀, hR⟩ := exists_bound_frobNorm_resolventMat_imag hA
  refine ⟨C₀ * frobNorm (B.map Complex.ofReal), mul_nonneg hC₀ (frobNorm_nonneg _), fun ω ↦ ?_⟩
  rw [stateTransferMat_def]
  exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hR ω) (frobNorm_nonneg _))

/-! ### 2. Vector-Space Closure and Triangle Inequality for `MemTimeL2` -/

/-- Sum of two `MemTimeL2` signals is `MemTimeL2`. -/
theorem MemTimeL2.add {d : Type*} [Fintype d] {f g : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hg : MemTimeL2 g) : MemTimeL2 (f + g) := by
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ by simp [hf.causal t ht, hg.causal t ht],
    hf.aestronglyMeasurable.add hg.aestronglyMeasurable,
    ((hf.integrableOn.const_mul 2).add (hg.integrableOn.const_mul 2)).mono'
      ((continuous_vecNormSq (ι := d) (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.add hg.aestronglyMeasurable).restrict)
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]; exact vecNormSq_add_le _ _)⟩

/-- Scalar multiple of a `MemTimeL2` signal is `MemTimeL2`. -/
theorem MemTimeL2.smul {d : Type*} [Fintype d] (c : ℝ) {f : ℝ → d → ℝ}
    (hf : MemTimeL2 f) : MemTimeL2 (c • f) := by
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ by simp [hf.causal t ht], hf.aestronglyMeasurable.const_smul c, ?_⟩
  rw [show (fun t : ℝ ↦ vecNormSq ((c • f) t)) = fun t : ℝ ↦ c ^ 2 * vecNormSq (f t) from
    funext fun t ↦ by
      simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]]
  exact hf.integrableOn.const_mul (c ^ 2)

/-- Difference of two `MemTimeL2` signals is `MemTimeL2`. -/
theorem MemTimeL2.sub {d : Type*} [Fintype d] {f g : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hg : MemTimeL2 g) : MemTimeL2 (f - g) := by
  rw [show f - g = f + (-1 : ℝ) • g by ext t i; simp [sub_eq_add_neg]]
  exact hf.add (hg.smul (-1))

/-- Left multiplication of a `MemTimeL2` signal by a constant matrix preserves `MemTimeL2`. -/
theorem MemTimeL2.mulVec {d p : Type*} [Fintype d] [Fintype p]
    (M : Matrix p d ℝ) {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    MemTimeL2 (fun t ↦ M *ᵥ f t) := by
  have hcont : Continuous (fun v : d → ℝ ↦ M *ᵥ v) :=
    continuous_pi fun i ↦ continuous_sum_finset Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ by simp [hf.causal t ht],
    hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable,
    (hf.integrableOn.const_mul (frobNormSq M)).mono'
      ((continuous_vecNormSq (ι := p) (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).restrict)
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
        exact vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq M (f t))⟩

/-- Triangle inequality for `timeL2Norm` on `MemTimeL2` signals (`Hil26.tex:437-440`). -/
theorem timeL2Norm_add_le {d : Type*} [Fintype d] {f g : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hg : MemTimeL2 g) :
    timeL2Norm (f + g) ≤ timeL2Norm f + timeL2Norm g := by
  rw [← Real.sqrt_sq (add_nonneg (timeL2Norm_nonneg f) (timeL2Norm_nonneg g)), timeL2Norm_def]
  apply Real.sqrt_le_sqrt
  have hf_v : AEStronglyMeasurable (fun t ↦ vecNorm (f t)) (volume.restrict (Set.Ici 0)) :=
    (continuous_vecNorm (ι := d) (𝕜 := ℝ)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable.restrict
  have hg_v : AEStronglyMeasurable (fun t ↦ vecNorm (g t)) (volume.restrict (Set.Ici 0)) :=
    (continuous_vecNorm (ι := d) (𝕜 := ℝ)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable.restrict
  have hf2 : Integrable (fun t ↦ vecNorm (f t) ^ 2) (volume.restrict (Set.Ici 0)) := by
    simpa only [sq_vecNorm] using (show Integrable _ _ from hf.integrableOn)
  have hg2 : Integrable (fun t ↦ vecNorm (g t) ^ 2) (volume.restrict (Set.Ici 0)) := by
    simpa only [sq_vecNorm] using (show Integrable _ _ from hg.integrableOn)
  have hprod : Integrable (fun t ↦ vecNorm (f t) * vecNorm (g t))
      (volume.restrict (Set.Ici 0)) := by
    refine ((hf.integrableOn.add hg.integrableOn).div_const 2).mono' (hf_v.mul hg_v)
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (vecNorm (f t) - vecNorm (g t)), sq_vecNorm (f t), sq_vecNorm (g t)]
  have hcs : ∫ t in Set.Ici (0 : ℝ), vecNorm (f t) * vecNorm (g t) ≤
      timeL2Norm f * timeL2Norm g := by
    simpa only [sq_vecNorm, timeL2Norm_def, timeL2NormSq_def] using
      integral_mul_le_sqrt_mul_sqrt (fun _ ↦ vecNorm_nonneg _) (fun _ ↦ vecNorm_nonneg _)
        hf_v hg_v hf2 hg2
  have hsq : timeL2NormSq (f + g) ≤
      timeL2NormSq f + 2 * (∫ t in Set.Ici (0 : ℝ), vecNorm (f t) * vecNorm (g t)) +
        timeL2NormSq g := by
    rw [timeL2NormSq_def, timeL2NormSq_def, timeL2NormSq_def]
    calc ∫ t in Set.Ici (0 : ℝ), vecNormSq ((f + g) t)
        ≤ ∫ t in Set.Ici (0 : ℝ),
            (vecNormSq (f t) + 2 * (vecNorm (f t) * vecNorm (g t)) + vecNormSq (g t)) := by
          refine integral_mono (hf.add hg).integrableOn
            ((hf.integrableOn.add (hprod.const_mul 2)).add hg.integrableOn) fun t ↦ ?_
          dsimp only [Pi.add_apply]
          have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le (f t) (g t)) 2
          rw [sq_vecNorm, add_sq, sq_vecNorm, sq_vecNorm] at h1; linarith
      _ = (∫ t in Set.Ici (0 : ℝ), vecNormSq (f t)) +
            2 * (∫ t in Set.Ici (0 : ℝ), vecNorm (f t) * vecNorm (g t)) +
            ∫ t in Set.Ici (0 : ℝ), vecNormSq (g t) := by
          have ha : Integrable (fun t ↦ vecNormSq (f t) + 2 * (vecNorm (f t) * vecNorm (g t)))
              (volume.restrict (Set.Ici 0)) := hf.integrableOn.add (hprod.const_mul 2)
          rw [integral_add ha hg.integrableOn, integral_add hf.integrableOn (hprod.const_mul 2),
            integral_const_mul]
  nlinarith [sq_timeL2Norm f, sq_timeL2Norm g]

/-! ### 3. Causal State Regularity ($L_\infty$, Pointwise Bound, and $L_2$ Young Bound) -/

private lemma continuous_frobNormSq_exp_smul_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous (fun τ : ℝ ↦ frobNormSq (NormedSpace.exp (τ • A) * B)) := by
  rw [show (fun τ : ℝ ↦ frobNormSq (NormedSpace.exp (τ • A) * B)) =
      fun τ ↦ ∑ i : n, ∑ j : m, ‖(NormedSpace.exp (τ • A) * B) i j‖ ^ 2 from
      funext fun _ ↦ frobNormSq_def _]
  refine continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have hc : Continuous (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) i j) := by
    simpa [Matrix.one_mul] using continuous_exp_smul_mul_entry A (1 : Matrix n n ℝ) B i j
  exact hc.norm.pow 2

private lemma continuous_frobNorm_exp_smul_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous (fun τ : ℝ ↦ frobNorm (NormedSpace.exp (τ • A) * B)) := by
  rw [show (fun τ : ℝ ↦ frobNorm (NormedSpace.exp (τ • A) * B)) =
      fun τ ↦ Real.sqrt (frobNormSq (NormedSpace.exp (τ • A) * B)) from
      funext fun _ ↦ frobNorm_def _]
  exact Real.continuous_sqrt.comp (continuous_frobNormSq_exp_smul_mul A B)

private lemma integrableOn_frobNorm_exp_smul_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    IntegrableOn (fun τ : ℝ ↦ frobNorm (NormedSpace.exp (τ • A) * B)) (Set.Ici 0) volume := by
  obtain ⟨K, α, _, hα, hF⟩ := exists_exp_decay_frobNorm_mul hA (1 : Matrix n n ℝ) B
  refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul K)
    (continuous_frobNorm_exp_smul_mul A B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_of_nonneg (frobNorm_nonneg _)]; simpa [Matrix.one_mul] using hF τ hτ

private lemma integrableOn_frobNormSq_exp_smul_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    IntegrableOn (fun τ : ℝ ↦ frobNormSq (NormedSpace.exp (τ • A) * B)) (Set.Ici 0) volume := by
  obtain ⟨K, α, _, hα, hF⟩ := exists_exp_decay_frobNorm_mul hA (1 : Matrix n n ℝ) B
  refine Integrable.mono'
    ((integrableOn_exp_neg_mul_Ici (show 0 < 2 * α by positivity)).const_mul (K ^ 2))
    (continuous_frobNormSq_exp_smul_mul A B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_of_nonneg (frobNormSq_nonneg _), ← sq_frobNorm]
  have hle : frobNorm (NormedSpace.exp (τ • A) * B) ≤ K * Real.exp (-α * τ) := by
    simpa [Matrix.one_mul] using hF τ hτ
  calc frobNorm (NormedSpace.exp (τ • A) * B) ^ 2
      ≤ (K * Real.exp (-α * τ)) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
    _ = K ^ 2 * Real.exp (-(2 * α) * τ) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma integrable_vecNormSq_of_memTimeL2 {d : Type*} [Fintype d]
    {u : ℝ → d → ℝ} (hu : MemTimeL2 u) : Integrable (fun t : ℝ ↦ vecNormSq (u t)) volume := by
  have hint := hu.integrableOn
  rw [← integrable_indicator_iff measurableSet_Ici] at hint
  refine hint.congr (.of_forall fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
  · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hu.causal t (lt_of_not_ge ht)]

private lemma integral_vecNormSq_eq_timeL2NormSq {d : Type*} [Fintype d]
    {u : ℝ → d → ℝ} (hu : MemTimeL2 u) : (∫ t : ℝ, vecNormSq (u t)) = timeL2NormSq u := by
  rw [timeL2NormSq_def, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
  · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hu.causal t (lt_of_not_ge ht)]

private lemma integrable_causalState_integrand_Ioc {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
      (Set.Ioc 0 t) volume := by
  obtain ⟨K, α, hK, _, hF⟩ := exists_exp_decay_frobNorm_mul hA (1 : Matrix n n ℝ) B
  have hmeas_u : AEStronglyMeasurable (fun τ : ℝ ↦ u (t - τ)) volume :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_sub_left_real t).quasiMeasurePreserving
  have hmeas_g : AEStronglyMeasurable (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
      (volume.restrict (Set.Ioc 0 t)) := by
    refine (aestronglyMeasurable_pi_fin fun i ↦ ?_).restrict
    simp only [Matrix.mulVec, dotProduct]
    refine aestronglyMeasurable_sum_finset Finset.univ fun j _ ↦ ?_
    have hc : Continuous (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) i j) := by
      simpa [Matrix.one_mul] using continuous_exp_smul_mul_entry A (1 : Matrix n n ℝ) B i j
    exact hc.aestronglyMeasurable.mul ((continuous_apply j).comp_aestronglyMeasurable hmeas_u)
  have hdom : IntegrableOn (fun τ : ℝ ↦ K * (1 + vecNormSq (u (t - τ)))) (Set.Ioc 0 t) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).add
      ((integrable_vecNormSq_of_memTimeL2 hu).comp_sub_left t).integrableOn).const_mul K
  refine hdom.mono' hmeas_g ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hnorm_le : ‖(NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)‖ ≤
      vecNorm ((NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) := by
    rw [pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)]
    intro i; rw [vecNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [vecNormSq_def]
    exact Finset.single_le_sum (f := fun k ↦ ‖((NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hKbound : frobNorm (NormedSpace.exp (τ • A) * B) ≤ K := by
    have h1 : frobNorm (NormedSpace.exp (τ • A) * B) ≤ K * Real.exp (-α * τ) := by
      simpa [Matrix.one_mul] using hF τ hτ.1.le
    have hexp : Real.exp (-α * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    nlinarith
  have hvec : vecNorm (u (t - τ)) ≤ 1 + vecNormSq (u (t - τ)) := by
    nlinarith [sq_nonneg (vecNorm (u (t - τ)) - 1), sq_vecNorm (u (t - τ)),
      vecNorm_nonneg (u (t - τ))]
  exact hnorm_le.trans ((vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _).trans
    (mul_le_mul hKbound hvec (vecNorm_nonneg _) hK.le))

private lemma causalState_integrand_indicator_ae {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u)
    (t : ℝ) :
    Set.indicator (Set.Ioc 0 t) (fun τ ↦ (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ)) =ᵐ[volume]
      fun τ ↦ (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ) := by
  have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with τ hτ0
  by_cases hpos : 0 < τ
  · by_cases hle : τ ≤ t
    · simp [Set.indicator_of_mem (show τ ∈ Set.Ioc 0 t from ⟨hpos, hle⟩), hpos.le]
    · simp [Set.indicator_of_notMem (show τ ∉ Set.Ioc 0 t from fun h ↦ hle h.2), hpos.le,
        hu.causal (t - τ) (by linarith)]
  · have hneg : ¬ (0 ≤ τ) := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hτ0))
    simp [Set.indicator_of_notMem (show τ ∉ Set.Ioc 0 t from fun h ↦ hpos h.1), hneg]

private lemma integrable_causalState_integrand_univ {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (t : ℝ) :
    Integrable (fun τ : ℝ ↦ (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ))
      volume := by
  have hIoc := integrable_causalState_integrand_Ioc hA B hu t
  rw [← integrable_indicator_iff measurableSet_Ioc] at hIoc
  exact hIoc.congr (causalState_integrand_indicator_ae A B hu t)

private lemma causalState_eq_integral_univ {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {u : ℝ → m → ℝ} (hu : MemTimeL2 u) (t : ℝ) :
    causalState A B u t =
      ∫ τ : ℝ, (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ) := by
  by_cases ht : 0 ≤ t
  · rw [causalState_of_nonneg A B u ht, intervalIntegral.integral_of_le ht,
      ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (causalState_integrand_indicator_ae A B hu t)
  · rw [causalState_of_neg A B u (lt_of_not_ge ht)]; symm
    refine integral_eq_zero_of_ae (.of_forall fun τ ↦ ?_)
    by_cases hτ : 0 ≤ τ
    · simp [hτ, hu.causal (t - τ) (by linarith)]
    · simp [hτ]

/-- **Pointwise $L_\infty$ bound on the causal state trajectory** (`Hil26.tex:42-47, 356-360`):
for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|x(t)\|_2 \le \sqrt{\int_0^\infty \|\mathrm{e}^{\tau A} B\|_F^2\,\mathrm{d}\tau} \cdot
  \|u\|_{L_2([0, \infty), \mathbb{R}^m)} \quad (t \ge 0).$$ -/
theorem vecNorm_causalState_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) {t : ℝ} (ht : 0 ≤ t) :
    vecNorm (causalState A B u t) ≤
      Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (NormedSpace.exp (τ • A) * B)) *
        timeL2Norm u := by
  rw [causalState_of_nonneg A B u ht, intervalIntegral.integral_of_le ht, timeL2Norm_def]
  have hg := integrable_causalState_integrand_Ioc hA B hu t
  have hmeas_u : AEStronglyMeasurable (fun τ : ℝ ↦ vecNorm (u (t - τ)))
      (volume.restrict (Set.Ioc 0 t)) :=
    ((continuous_vecNorm (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_left_real t).quasiMeasurePreserving)).restrict
  have hsub : Set.Ioc 0 t ⊆ Set.Ici (0 : ℝ) := fun _ h ↦ h.1.le
  have hf2 : Integrable (fun τ : ℝ ↦ frobNorm (NormedSpace.exp (τ • A) * B) ^ 2)
      (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [sq_frobNorm] using
      (show Integrable _ _ from (integrableOn_frobNormSq_exp_smul_mul hA B).mono_set hsub)
  have hu2 : Integrable (fun τ : ℝ ↦ vecNorm (u (t - τ)) ^ 2) (volume.restrict (Set.Ioc 0 t)) := by
    simpa only [sq_vecNorm] using (show Integrable _ _ from
      ((integrable_vecNormSq_of_memTimeL2 hu).comp_sub_left t).integrableOn)
  have hprod : Integrable (fun τ : ℝ ↦ frobNorm (NormedSpace.exp (τ • A) * B) *
      vecNorm (u (t - τ))) (volume.restrict (Set.Ioc 0 t)) := by
    refine ((hf2.add hu2).div_const 2).mono'
      ((continuous_frobNorm_exp_smul_mul A B).aestronglyMeasurable.mul hmeas_u)
      (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNorm_nonneg _) (vecNorm_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (frobNorm (NormedSpace.exp (τ • A) * B) - vecNorm (u (t - τ)))]
  have hint_vg := hprod.mono' ((continuous_vecNorm (ι := n) (𝕜 := ℝ)).comp_aestronglyMeasurable
    hg.aestronglyMeasurable) (.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
      exact vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _)
  have hcs := integral_mul_le_sqrt_mul_sqrt (fun _ ↦ frobNorm_nonneg _)
    (fun _ ↦ vecNorm_nonneg _) (continuous_frobNorm_exp_smul_mul A B).aestronglyMeasurable
    hmeas_u hf2 hu2
  have hKmono : ∫ τ in Set.Ioc 0 t, frobNormSq (NormedSpace.exp (τ • A) * B) ≤
      ∫ τ in Set.Ici (0 : ℝ), frobNormSq (NormedSpace.exp (τ • A) * B) :=
    setIntegral_mono_set (integrableOn_frobNormSq_exp_smul_mul hA B)
      (.of_forall fun _ ↦ frobNormSq_nonneg _) (.of_forall hsub)
  have humono : ∫ τ in Set.Ioc 0 t, vecNormSq (u (t - τ)) ≤ timeL2NormSq u := by
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun s ↦ vecNormSq (u s)) t, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht, timeL2NormSq_def]
    exact setIntegral_mono_set hu.integrableOn (.of_forall fun _ ↦ vecNormSq_nonneg _)
      (.of_forall hsub)
  calc vecNorm (∫ τ in Set.Ioc 0 t, (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ))
      ≤ ∫ τ in Set.Ioc 0 t, frobNorm (NormedSpace.exp (τ • A) * B) * vecNorm (u (t - τ)) :=
        (vecNorm_integral_le hg).trans
          (integral_mono hint_vg hprod fun τ ↦ vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _)
    _ ≤ Real.sqrt (∫ τ in Set.Ioc 0 t, frobNormSq (NormedSpace.exp (τ • A) * B)) *
          Real.sqrt (∫ τ in Set.Ioc 0 t, vecNormSq (u (t - τ))) := by
        simpa only [sq_frobNorm, sq_vecNorm] using hcs
    _ ≤ Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (NormedSpace.exp (τ • A) * B)) *
          Real.sqrt (timeL2NormSq u) :=
        mul_le_mul (Real.sqrt_le_sqrt hKmono) (Real.sqrt_le_sqrt humono)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Boundedness (`MemTimeLinf`) of the causal state trajectory for Hurwitz $A$ and
$u \in L_2([0, \infty), \mathbb{R}^m)$. -/
theorem causalState_memTimeLinf {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeLinf (causalState A B u) := by
  rw [memTimeLinf_iff]
  exact ⟨Real.sqrt (∫ τ in Set.Ici (0 : ℝ), frobNormSq (NormedSpace.exp (τ • A) * B)) *
      timeL2Norm u, fun _ ⟨_, ht, hr⟩ ↦ hr ▸ vecNorm_causalState_le hA B hu ht⟩

private lemma integrable_kernel_mul_vecNormSq_prod {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    Integrable (fun p : ℝ × ℝ ↦
      (if 0 ≤ p.2 then frobNorm (NormedSpace.exp (p.2 • A) * B) else 0) *
        vecNormSq (u (p.1 - p.2))) (volume.prod volume) := by
  let k : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then frobNorm (NormedSpace.exp (τ • A) * B) else 0
  have hk_int : Integrable k volume := by
    have h := integrableOn_frobNorm_exp_smul_mul hA B
    rw [← integrable_indicator_iff measurableSet_Ici] at h
    exact h.congr (.of_forall fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [k, hτ])
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ k p.2 * vecNormSq (u (p.1 - p.2)))
      (volume.prod volume) :=
    (hk_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (((continuous_vecNormSq (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
        hu.aestronglyMeasurable).comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod)
  rw [integrable_prod_iff' hmeas]
  refine ⟨.of_forall fun τ ↦ by
    simpa using ((integrable_vecNormSq_of_memTimeL2 hu).comp_sub_right τ).const_mul (k τ), ?_⟩
  have hnorm : (fun τ : ℝ ↦ ∫ t : ℝ, ‖k τ * vecNormSq (u (t - τ))‖) =
      fun τ : ℝ ↦ k τ * timeL2NormSq u := by
    ext τ
    have hk0 : 0 ≤ k τ := by by_cases hτ : 0 ≤ τ <;> simp [k, hτ]
    have hrew : (fun t : ℝ ↦ ‖k τ * vecNormSq (u (t - τ))‖) =
        fun t : ℝ ↦ k τ * vecNormSq (u (t - τ)) :=
      funext fun t ↦ Real.norm_of_nonneg (mul_nonneg hk0 (vecNormSq_nonneg _))
    rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun s : ℝ ↦ vecNormSq (u s)) τ,
      integral_vecNormSq_eq_timeL2NormSq hu]
  rw [hnorm]; exact hk_int.mul_const _

private lemma ae_vecNormSq_causalState_le_young {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    ∀ᵐ t : ℝ, vecNormSq (causalState A B u t) ≤
      (∫ τ in Set.Ici (0 : ℝ), frobNorm (NormedSpace.exp (τ • A) * B)) *
        ∫ τ : ℝ, (if 0 ≤ τ then frobNorm (NormedSpace.exp (τ • A) * B) else 0) *
          vecNormSq (u (t - τ)) := by
  let k : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then frobNorm (NormedSpace.exp (τ • A) * B) else 0
  have hk0 : ∀ τ : ℝ, 0 ≤ k τ := fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [k, hτ]
  have hk_int : Integrable k volume := by
    have h := integrableOn_frobNorm_exp_smul_mul hA B
    rw [← integrable_indicator_iff measurableSet_Ici] at h
    exact h.congr (.of_forall fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [k, hτ])
  have hk_eq : (∫ τ : ℝ, k τ) = ∫ τ in Set.Ici (0 : ℝ), frobNorm (NormedSpace.exp (τ • A) * B) := by
    rw [← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (.of_forall fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [k, hτ])
  have hprod := integrable_kernel_mul_vecNormSq_prod hA B hu
  filter_upwards [((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1] with t ht_int
  have hmeas_u : AEStronglyMeasurable (fun τ : ℝ ↦ vecNorm (u (t - τ))) volume :=
    (continuous_vecNorm (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_left_real t).quasiMeasurePreserving)
  have hφ2 : Integrable (fun τ : ℝ ↦ Real.sqrt (k τ) ^ 2) volume :=
    hk_int.congr (.of_forall fun τ ↦ (Real.sq_sqrt (hk0 τ)).symm)
  have hψ2 : Integrable (fun τ : ℝ ↦ (Real.sqrt (k τ) * vecNorm (u (t - τ))) ^ 2) volume :=
    ht_int.congr (.of_forall fun τ ↦ by
      dsimp only; rw [mul_pow, Real.sq_sqrt (hk0 τ), sq_vecNorm])
  have hku_int : Integrable (fun τ : ℝ ↦ k τ * vecNorm (u (t - τ))) volume := by
    refine ((hφ2.add hψ2).div_const 2).mono' (hk_int.aestronglyMeasurable.mul hmeas_u)
      (.of_forall fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hk0 τ) (vecNorm_nonneg _))]
    dsimp only [Pi.add_apply]
    rw [mul_pow, Real.sq_sqrt (hk0 τ)]
    nlinarith [sq_nonneg (1 - vecNorm (u (t - τ))), hk0 τ]
  have hvec_le : vecNorm (causalState A B u t) ≤ ∫ τ : ℝ, k τ * vecNorm (u (t - τ)) := by
    by_cases ht : 0 ≤ t
    · rw [causalState_eq_integral_univ A B hu t]
      have hg_int := integrable_causalState_integrand_univ hA B hu t
      have hvg_int : Integrable (fun τ : ℝ ↦
          vecNorm ((if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ))) volume :=
        hku_int.mono' ((continuous_vecNorm (ι := n) (𝕜 := ℝ)).comp_aestronglyMeasurable
          hg_int.aestronglyMeasurable) (.of_forall fun τ ↦ by
            rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
            by_cases hτ : 0 ≤ τ
            · simp only [k, hτ, ↓reduceIte]; exact vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _
            · simp [k, hτ])
      refine (vecNorm_integral_le hg_int).trans (integral_mono hvg_int hku_int fun τ ↦ ?_)
      by_cases hτ : 0 ≤ τ
      · simp only [k, hτ, ↓reduceIte]; exact vecNorm_mulVec_le_frobNorm_mul_vecNorm _ _
      · simp [k, hτ]
    · rw [causalState_of_neg A B u (lt_of_not_ge ht), vecNorm_zero]
      exact integral_nonneg fun τ ↦ mul_nonneg (hk0 τ) (vecNorm_nonneg _)
  have hcs := integral_mul_le_sqrt_mul_sqrt (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hk_int.aestronglyMeasurable)
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hk_int.aestronglyMeasurable).mul hmeas_u)
    hφ2 hψ2
  have hcs' : (∫ τ : ℝ, k τ * vecNorm (u (t - τ))) ≤
      Real.sqrt (∫ τ : ℝ, k τ) * Real.sqrt (∫ τ : ℝ, k τ * vecNormSq (u (t - τ))) := by
    rw [show (fun τ : ℝ ↦ k τ * vecNorm (u (t - τ))) =
        fun τ : ℝ ↦ Real.sqrt (k τ) * (Real.sqrt (k τ) * vecNorm (u (t - τ))) from
        funext fun τ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hk0 τ)]]
    refine hcs.trans_eq ?_
    congr 2
    · exact integral_congr_ae (.of_forall fun τ ↦ Real.sq_sqrt (hk0 τ))
    · exact integral_congr_ae (.of_forall fun τ ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hk0 τ), sq_vecNorm])
  rw [← sq_vecNorm, ← hk_eq]
  calc vecNorm (causalState A B u t) ^ 2
      ≤ (Real.sqrt (∫ τ : ℝ, k τ) * Real.sqrt (∫ τ : ℝ, k τ * vecNormSq (u (t - τ)))) ^ 2 :=
        pow_le_pow_left₀ (vecNorm_nonneg _) (hvec_le.trans hcs') 2
    _ = (∫ τ : ℝ, k τ) * ∫ τ : ℝ, k τ * vecNormSq (u (t - τ)) := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg hk0),
          Real.sq_sqrt (integral_nonneg fun τ ↦ mul_nonneg (hk0 τ) (vecNormSq_nonneg _))]

/-- Square-integrability (`MemTimeL2`) of the causal state trajectory for Hurwitz $A$ and
$u \in L_2([0, \infty), \mathbb{R}^m)$. -/
theorem causalState_memTimeL2 {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeL2 (causalState A B u) := by
  have hmeas_x : AEStronglyMeasurable (causalState A B u) volume := by
    have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (if 0 ≤ p.2 then NormedSpace.exp (p.2 • A) * B else 0) *ᵥ u (p.1 - p.2))
        (volume.prod volume) := by
      refine aestronglyMeasurable_pi_fin fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine aestronglyMeasurable_sum_finset Finset.univ fun j _ ↦ ?_
      have hK_m : AEStronglyMeasurable
          (fun τ : ℝ ↦ (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) i j) volume := by
        have hc : Continuous (fun τ : ℝ ↦ (NormedSpace.exp (τ • A) * B) i j) := by
          simpa [Matrix.one_mul] using continuous_exp_smul_mul_entry A (1 : Matrix n n ℝ) B i j
        refine (hc.aestronglyMeasurable.indicator (measurableSet_Ici (a := (0 : ℝ)))).congr
          (.of_forall fun τ ↦ ?_)
        by_cases hτ : 0 ≤ τ <;> simp [hτ]
      exact (hK_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (((continuous_apply j).comp_aestronglyMeasurable
          hu.aestronglyMeasurable).comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod)
    rw [show causalState A B u = fun t : ℝ ↦
      ∫ τ : ℝ, (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ) from
      funext fun t ↦ causalState_eq_integral_univ A B hu t]
    exact hprod_m.integral_prod_right'
  have hdom := (integrable_kernel_mul_vecNormSq_prod hA B hu).integral_prod_left.const_mul
    (∫ τ in Set.Ici (0 : ℝ), frobNorm (NormedSpace.exp (τ • A) * B))
  rw [memTimeL2_iff]
  refine ⟨fun t ht ↦ causalState_of_neg A B u ht, hmeas_x,
    hdom.integrableOn.mono'
      ((continuous_vecNormSq (ι := n) (𝕜 := ℝ)).comp_aestronglyMeasurable hmeas_x.restrict) ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_vecNormSq_causalState_le_young hA B hu)] with t ht
  rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]; exact ht

/-- **Quantitative $L_2$ Young convolution bound** for the causal state trajectory of a Hurwitz
system: there exists $C \ge 0$ such that $\|x\|_{L_2}^2 \le C \|u\|_{L_2}^2$ for all
$u \in L_2([0, \infty), \mathbb{R}^m)$. -/
theorem exists_bound_timeL2NormSq_causalState {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → m → ℝ, MemTimeL2 u →
      timeL2NormSq (causalState A B u) ≤ C * timeL2NormSq u := by
  set L : ℝ := ∫ τ in Set.Ici (0 : ℝ), frobNorm (NormedSpace.exp (τ • A) * B)
  refine ⟨L ^ 2, sq_nonneg L, fun u hu ↦ ?_⟩
  let k : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then frobNorm (NormedSpace.exp (τ • A) * B) else 0
  have hprod_int := integrable_kernel_mul_vecNormSq_prod hA B hu
  have hx := causalState_memTimeL2 hA B hu
  calc timeL2NormSq (causalState A B u)
      = ∫ t : ℝ, vecNormSq (causalState A B u t) := (integral_vecNormSq_eq_timeL2NormSq hx).symm
    _ ≤ ∫ t : ℝ, L * ∫ τ : ℝ, k τ * vecNormSq (u (t - τ)) :=
        integral_mono_ae (integrable_vecNormSq_of_memTimeL2 hx)
          (hprod_int.integral_prod_left.const_mul L) (ae_vecNormSq_causalState_le_young hA B hu)
    _ = L * ∫ τ : ℝ, ∫ t : ℝ, k τ * vecNormSq (u (t - τ)) := by
        rw [integral_const_mul, integral_integral_swap hprod_int]
    _ = L * ((∫ τ : ℝ, k τ) * timeL2NormSq u) := by
        rw [← integral_mul_const (timeL2NormSq u) k]; congr 1
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only
        rw [integral_const_mul, integral_sub_right_eq_self (fun s : ℝ ↦ vecNormSq (u s)) τ,
          integral_vecNormSq_eq_timeL2NormSq hu]
    _ = L ^ 2 * timeL2NormSq u := by
        have hkL : (∫ τ : ℝ, k τ) = L := by
          change (∫ τ : ℝ, k τ) = ∫ τ in Set.Ici (0 : ℝ), frobNorm (NormedSpace.exp (τ • A) * B)
          rw [← integral_indicator measurableSet_Ici]
          exact integral_congr_ae (.of_forall fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [k, hτ])
        rw [hkL]; ring

/-! ### 4. Frequency-Domain State Identity (`X(iω) = (iωI - A)^{-1} B U(iω)` a.e.) -/

private lemma integrable_causalL2Fourier_vecNormSq {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    Integrable (fun ω : ℝ ↦ vecNormSq (causalL2Fourier f hf (Complex.I * (ω : ℂ)))) volume := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [vecNormSq_def]
  refine integrable_sum_finset Finset.univ fun i _ ↦ ?_
  let g := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)
  have hg : Integrable (fun ω : ℝ ↦ ‖g ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (MeasureTheory.Lp.aestronglyMeasurable g)).mp
      (MeasureTheory.Lp.memLp g)
  refine (hg.const_mul (2 * Real.pi)).congr (.of_forall fun ω ↦ ?_)
  have him : (Complex.I * (ω : ℂ)).im = ω := by simp
  simp only [causalL2Fourier_def, him, g, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h2pi]

private lemma aestronglyMeasurable_causalL2Fourier {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    AEStronglyMeasurable (fun ω : ℝ ↦ causalL2Fourier f hf (Complex.I * (ω : ℂ))) volume := by
  refine aestronglyMeasurable_pi_fin fun i ↦ ?_
  rw [show (fun ω : ℝ ↦ causalL2Fourier f hf (Complex.I * (ω : ℂ)) i) =
      fun ω : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)) ω from
      funext fun ω ↦ by simp [causalL2Fourier_def]]
  exact (MeasureTheory.Lp.aestronglyMeasurable _).const_mul _

private lemma causalL2Fourier_add_ae {d : Type*} [Fintype d] {f g : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hg : MemTimeL2 g) :
    ∀ᵐ ω : ℝ, causalL2Fourier (f + g) (hf.add hg) (Complex.I * (ω : ℂ)) =
      causalL2Fourier f hf (Complex.I * (ω : ℂ)) +
        causalL2Fourier g hg (Complex.I * (ω : ℂ)) := by
  have hae : ∀ i : d, ∀ᵐ ω : ℝ,
      causalL2Fourier (f + g) (hf.add hg) (Complex.I * (ω : ℂ)) i =
        causalL2Fourier f hf (Complex.I * (ω : ℂ)) i +
          causalL2Fourier g hg (Complex.I * (ω : ℂ)) i := fun i ↦ by
    have htoLp : ((hf.add hg).memLp_coord i).toLp (fun t : ℝ ↦ (((f + g) t i : ℝ) : ℂ)) =
        (hf.memLp_coord i).toLp (fun t : ℝ ↦ (f t i : ℂ)) +
          (hg.memLp_coord i).toLp (fun t : ℝ ↦ (g t i : ℂ)) := by
      have hfn : (fun t : ℝ ↦ (((f + g) t i : ℝ) : ℂ)) =
          (fun t : ℝ ↦ (f t i : ℂ)) + (fun t : ℝ ↦ (g t i : ℂ)) := by ext t; simp
      simpa only [hfn] using MemLp.toLp_add (hf.memLp_coord i) (hg.memLp_coord i)
    have hmap : MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (((hf.add hg).memLp_coord i).toLp _) =
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _) +
          MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hg.memLp_coord i).toLp _) := by
      rw [htoLp, map_add]
    filter_upwards [Lp.coeFn_add
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _))
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hg.memLp_coord i).toLp _))] with ω hω
    have him : (Complex.I * (ω : ℂ)).im = ω := by simp
    simp only [causalL2Fourier_def, him, hmap]; rw [hω, Pi.add_apply, mul_add]
  filter_upwards [ae_all_iff.mpr hae] with ω hω; exact funext hω

private lemma causalL2Fourier_sub_ae {d : Type*} [Fintype d] {f g : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hg : MemTimeL2 g) :
    ∀ᵐ ω : ℝ, causalL2Fourier (f - g) (hf.sub hg) (Complex.I * (ω : ℂ)) =
      causalL2Fourier f hf (Complex.I * (ω : ℂ)) -
        causalL2Fourier g hg (Complex.I * (ω : ℂ)) := by
  have hae : ∀ i : d, ∀ᵐ ω : ℝ,
      causalL2Fourier (f - g) (hf.sub hg) (Complex.I * (ω : ℂ)) i =
        causalL2Fourier f hf (Complex.I * (ω : ℂ)) i -
          causalL2Fourier g hg (Complex.I * (ω : ℂ)) i := fun i ↦ by
    have htoLp : ((hf.sub hg).memLp_coord i).toLp (fun t : ℝ ↦ (((f - g) t i : ℝ) : ℂ)) =
        (hf.memLp_coord i).toLp (fun t : ℝ ↦ (f t i : ℂ)) -
          (hg.memLp_coord i).toLp (fun t : ℝ ↦ (g t i : ℂ)) := by
      have hfn : (fun t : ℝ ↦ (((f - g) t i : ℝ) : ℂ)) =
          (fun t : ℝ ↦ (f t i : ℂ)) - (fun t : ℝ ↦ (g t i : ℂ)) := by ext t; simp
      simpa only [hfn] using MemLp.toLp_sub (hf.memLp_coord i) (hg.memLp_coord i)
    have hmap : MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (((hf.sub hg).memLp_coord i).toLp _) =
        MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _) -
          MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hg.memLp_coord i).toLp _) := by
      rw [htoLp, map_sub]
    filter_upwards [Lp.coeFn_sub
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _))
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hg.memLp_coord i).toLp _))] with ω hω
    have him : (Complex.I * (ω : ℂ)).im = ω := by simp
    simp only [causalL2Fourier_def, him, hmap]; rw [hω, Pi.sub_apply, mul_sub]
  filter_upwards [ae_all_iff.mpr hae] with ω hω; exact funext hω

private lemma causalL2Fourier_mulVec_ae {d p : Type*} [Fintype d] [Fintype p]
    (M : Matrix p d ℝ) {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    ∀ᵐ ω : ℝ, causalL2Fourier (fun t ↦ M *ᵥ f t) (hf.mulVec M) (Complex.I * (ω : ℂ)) =
      M.map Complex.ofReal *ᵥ causalL2Fourier f hf (Complex.I * (ω : ℂ)) := by
  have hae : ∀ i : p, ∀ᵐ ω : ℝ,
      causalL2Fourier (fun t ↦ M *ᵥ f t) (hf.mulVec M) (Complex.I * (ω : ℂ)) i =
        (M.map Complex.ofReal *ᵥ causalL2Fourier f hf (Complex.I * (ω : ℂ))) i := fun i ↦ by
    have htoLp : ((hf.mulVec M).memLp_coord i).toLp (fun t : ℝ ↦ (((M *ᵥ f t) i : ℝ) : ℂ)) =
        ∑ j : d, (M i j : ℂ) • (hf.memLp_coord j).toLp (fun t : ℝ ↦ (f t j : ℂ)) := by
      apply Lp.ext
      have h2 : ∀ j : d, ∀ᵐ t : ℝ,
          ((M i j : ℂ) • (hf.memLp_coord j).toLp (fun t : ℝ ↦ (f t j : ℂ))) t =
            (M i j : ℂ) * (f t j : ℂ) := fun j ↦ by
        filter_upwards [Lp.coeFn_smul (M i j : ℂ)
          ((hf.memLp_coord j).toLp (fun t : ℝ ↦ (f t j : ℂ))),
          (hf.memLp_coord j).coeFn_toLp] with t ht1 ht2
        rw [ht1, Pi.smul_apply, smul_eq_mul, ht2]
      filter_upwards [((hf.mulVec M).memLp_coord i).coeFn_toLp,
        coeFn_sum_finset_Lp Finset.univ
          (fun j ↦ (M i j : ℂ) • (hf.memLp_coord j).toLp (fun t : ℝ ↦ (f t j : ℂ))),
        ae_all_iff.mpr h2] with t ht1 ht2 ht3
      rw [ht1, ht2]
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (ht3 j).symm
    have hmap : MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          (((hf.mulVec M).memLp_coord i).toLp _) =
        ∑ j : d, (M i j : ℂ) • MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          ((hf.memLp_coord j).toLp _) := by
      rw [htoLp, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    have h2 : ∀ j : d, ∀ᵐ ω : ℝ,
        ((M i j : ℂ) • MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
          ((hf.memLp_coord j).toLp _)) ω =
          (M i j : ℂ) * (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
            ((hf.memLp_coord j).toLp _)) ω := fun j ↦ Lp.coeFn_smul (M i j : ℂ) _
    filter_upwards [coeFn_sum_finset_Lp Finset.univ
      (fun j ↦ (M i j : ℂ) • MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
        ((hf.memLp_coord j).toLp _)), ae_all_iff.mpr h2] with ω hω1 hω2
    have him : (Complex.I * (ω : ℂ)).im = ω := by simp
    rw [causalL2Fourier_def]; dsimp only; rw [him, hmap, hω1, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, causalL2Fourier_def, him]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω2 j]; ring
  filter_upwards [ae_all_iff.mpr hae] with ω hω; exact funext hω

private lemma laplaceAxis_causalState_of_integrable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u)
    (huL1 : ∀ j : m, IntegrableOn (fun t : ℝ ↦ u t j) (Set.Ici 0) volume) (ω : ℝ) :
    (∀ i : n, IntegrableOn (fun t : ℝ ↦ causalState A B u t i) (Set.Ici 0) volume) ∧
      laplaceAxis (causalState A B u) (Complex.I * (ω : ℂ)) =
        stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ laplaceAxis u (Complex.I * (ω : ℂ)) := by
  let Ke : n → m → ℝ → ℝ := fun i j τ ↦ if 0 ≤ τ then (NormedSpace.exp (τ • A) * B) i j else 0
  have hKe_int : ∀ i j, Integrable (Ke i j) volume := fun i j ↦ by
    have h := integrableOn_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B i j
    rw [← integrable_indicator_iff measurableSet_Ici] at h
    exact h.congr (.of_forall fun τ ↦ by by_cases hτ : 0 ≤ τ <;> simp [Ke, hτ])
  have hu_int : ∀ j, Integrable (fun t : ℝ ↦ u t j) volume := fun j ↦ by
    have h := huL1 j; rw [← integrable_indicator_iff measurableSet_Ici] at h
    refine h.congr (.of_forall fun t ↦ ?_)
    by_cases ht : 0 ≤ t
    · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht),
        hu.causal t (lt_of_not_ge ht)]
  have hprod_ij : ∀ i j, Integrable (fun p : ℝ × ℝ ↦ Ke i j p.2 * u (p.1 - p.2) j)
      (volume.prod volume) := fun i j ↦ by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ke i j p.2 * u (p.1 - p.2) j)
        (volume.prod volume) :=
      ((hKe_int i j).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hu_int j).aestronglyMeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_sub_prod)
    rw [integrable_prod_iff' hmeas]
    refine ⟨.of_forall fun τ ↦ by
      simpa using ((hu_int j).comp_sub_right τ).const_mul (Ke i j τ), ?_⟩
    have hrew : (fun τ : ℝ ↦ ∫ t : ℝ, ‖Ke i j τ * u (t - τ) j‖) =
        fun τ : ℝ ↦ ‖Ke i j τ‖ * ∫ s : ℝ, ‖u s j‖ := by
      ext τ; simp_rw [norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun s : ℝ ↦ ‖u s j‖) τ]
    rw [hrew]; exact (hKe_int i j).norm.mul_const _
  have hx_coord : ∀ t : ℝ, ∀ i : n,
      causalState A B u t i = ∫ τ : ℝ, ∑ j : m, Ke i j τ * u (t - τ) j := fun t i ↦ by
    rw [causalState_eq_integral_univ A B hu t]
    by_cases ht : 0 ≤ t
    · have hint_K := integrable_causalState_integrand_univ hA B hu t
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).integral_comp_comm
        hint_K
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) _ = _
      rw [← hproj]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      by_cases hτ : 0 ≤ τ <;> simp [Ke, hτ, Matrix.mulVec, dotProduct]
    · have h0 : ∀ τ : ℝ, (if 0 ≤ τ then NormedSpace.exp (τ • A) * B else 0) *ᵥ u (t - τ) = 0 := by
        intro τ; by_cases hτ : 0 ≤ τ
        · simp [hτ, hu.causal (t - τ) (by linarith)]
        · simp [hτ]
      have h0' : ∀ τ : ℝ, ∑ j : m, Ke i j τ * u (t - τ) j = 0 := fun τ ↦ by
        by_cases hτ : 0 ≤ τ
        · simp [Ke, hτ, hu.causal (t - τ) (by linarith)]
        · simp [Ke, hτ]
      simp [h0, h0']
  have hxL1 : ∀ i : n, IntegrableOn (fun t : ℝ ↦ causalState A B u t i) (Set.Ici 0) volume :=
    fun i ↦ ((integrable_sum_finset Finset.univ fun j _ ↦ hprod_ij i j).integral_prod_left.congr
      (.of_forall fun t ↦ (hx_coord t i).symm)).integrableOn
  refine ⟨hxL1, funext fun i ↦ ?_⟩
  rw [laplaceAxis_eq_scalarFourierAxis_of_causal (fun t ht ↦ causalState_of_neg A B u ht),
    scalarFourierAxis_def]
  have hprod_c : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (p.1 : ℂ)) *
      ∑ j : m, (Ke i j p.2 : ℂ) * (u (p.1 - p.2) j : ℂ)) (volume.prod volume) := by
    simp_rw [Finset.mul_sum]
    refine integrable_sum_finset Finset.univ fun j _ ↦ ?_
    have hc : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (p.1 : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Ke i j p.2 : ℂ) * (u (p.1 - p.2) j : ℂ))
        (volume.prod volume) := by
      simpa only [← Complex.ofReal_mul] using
        Complex.continuous_ofReal.comp_aestronglyMeasurable (hprod_ij i j).aestronglyMeasurable
    refine (hprod_ij i j).norm.mono' (hc.aestronglyMeasurable.mul hm2) (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.norm_real]
    have hre : (-(Complex.I * (ω : ℂ)) * (p.1 : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  have h1 : (∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        (causalState A B u t i : ℂ)) =
      ∫ t : ℝ, ∫ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ∑ j : m, (Ke i j τ : ℂ) * (u (t - τ) j : ℂ) := by
    have hae_t : ∀ᵐ t : ℝ, ∀ j : m, Integrable (fun τ : ℝ ↦ Ke i j τ * u (t - τ) j) volume :=
      ae_all_iff.mpr fun j ↦ ((integrable_prod_iff (hprod_ij i j).aestronglyMeasurable).mp
        (hprod_ij i j)).1
    refine integral_congr_ae ?_
    filter_upwards [hae_t] with t ht
    have hc := Complex.ofRealCLM.integral_comp_comm
      (integrable_sum_finset Finset.univ fun j _ ↦ ht j)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_sum, Complex.ofReal_mul] at hc
    rw [hx_coord t i, ← hc, ← integral_const_mul]
  rw [h1, integral_integral_swap hprod_c]
  have hinner : ∀ τ : ℝ,
      (∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
          ∑ j : m, (Ke i j τ : ℂ) * (u (t - τ) j : ℂ)) =
        ∑ j : m, (Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (Ke i j τ : ℂ)) *
          laplaceAxis u (Complex.I * (ω : ℂ)) j := fun τ ↦ by
    have hsplit : (fun t : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
          ∑ j : m, (Ke i j τ : ℂ) * (u (t - τ) j : ℂ)) =
        fun t : ℝ ↦ ∑ j : m, (Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (Ke i j τ : ℂ)) *
          (Complex.exp (-(Complex.I * (ω : ℂ)) * ((t - τ : ℝ) : ℂ)) * (u (t - τ) j : ℂ)) := by
      ext t; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) =
          Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) *
            Complex.exp (-(Complex.I * (ω : ℂ)) * ((t - τ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hsplit]
    have hint_t : ∀ j : m, Integrable (fun t : ℝ ↦
        Complex.exp (-(Complex.I * (ω : ℂ)) * ((t - τ : ℝ) : ℂ)) * (u (t - τ) j : ℂ)) volume := by
      intro j
      refine ((hu_int j).comp_sub_right τ).norm.mono'
        ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((hu_int j).comp_sub_right τ).aestronglyMeasurable)) (.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-(Complex.I * (ω : ℂ)) * ((t - τ : ℝ) : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
    rw [integral_sum_finset Finset.univ fun j _ ↦ (hint_t j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun s : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (s : ℂ)) * (u s j : ℂ)) τ,
      laplaceAxis_eq_scalarFourierAxis_of_causal hu.causal, scalarFourierAxis_def]
  simp_rw [hinner]
  have hint_τ : ∀ j : m, Integrable (fun τ : ℝ ↦
      Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (Ke i j τ : ℂ)) volume := fun j ↦ by
    refine (hKe_int i j).norm.mono'
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hKe_int i j).aestronglyMeasurable))
      (.of_forall fun τ ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    have hre : (-(Complex.I * (ω : ℂ)) * (τ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  rw [integral_sum_finset Finset.univ fun j _ ↦ (hint_τ j).mul_const _]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]; congr 1
  have hKeq : (∫ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) * (Ke i j τ : ℂ)) =
      ∫ τ in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) *
        ((((1 : Matrix n n ℝ) * NormedSpace.exp (τ • A) * B) i j : ℝ) : ℂ) := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    by_cases hτ : 0 ≤ τ <;> simp [Ke, hτ]
  rw [hKeq, laplaceAxis_exp_smul_mul_entry hA (1 : Matrix n n ℝ) B ω i j]; simp

/-- **Frequency-domain state transfer identity** (`Hil26.tex:78, 110`): for Hurwitz $A$ and any
$u \in L_2([0, \infty), \mathbb{R}^m)$, the $L_2$-Fourier transform of the causal state
$x = \mathrm{causalState}\;A\;B\;u$ satisfies
$$X(i\omega) = (i\omega I - A)^{-1} B \, U(i\omega) \quad (\text{a.e. } \omega \in \mathbb{R}).$$
-/
theorem causalL2Fourier_causalState_ae {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    ∀ᵐ ω : ℝ, causalL2Fourier (causalState A B u) (causalState_memTimeL2 hA B hu)
        (Complex.I * (ω : ℂ)) =
      stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ
        causalL2Fourier u hu (Complex.I * (ω : ℂ)) := by
  let hx := causalState_memTimeL2 hA B hu
  let Δ : ℝ → n → ℂ := fun ω ↦
    causalL2Fourier (causalState A B u) hx (Complex.I * (ω : ℂ)) -
      stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ causalL2Fourier u hu (Complex.I * (ω : ℂ))
  obtain ⟨MG, _, hGbound⟩ := exists_bound_frobNorm_stateTransferMat_imag hA B
  obtain ⟨CY, _, hYoung⟩ := exists_bound_timeL2NormSq_causalState hA B
  have hGmul : ∀ (v : m → ℂ) (ω : ℝ),
      vecNormSq (stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ v) ≤ MG ^ 2 * vecNormSq v :=
    fun v ω ↦ (vecNormSq_mulVec_le_frobNormSq_mul_vecNormSq _ _).trans (by
      rw [← sq_frobNorm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (frobNorm_nonneg _) (hGbound ω) 2) (vecNormSq_nonneg _))
  have hΔ_int : Integrable (fun ω : ℝ ↦ vecNormSq (Δ ω)) volume := by
    have hmeas_GU : AEStronglyMeasurable (fun ω : ℝ ↦ stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ
        causalL2Fourier u hu (Complex.I * (ω : ℂ))) volume := by
      refine aestronglyMeasurable_pi_fin fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine aestronglyMeasurable_sum_finset Finset.univ fun j _ ↦ ?_
      have hc : Continuous (fun ω : ℝ ↦ stateTransferMat A B (Complex.I * (ω : ℂ)) i j) :=
        (continuous_apply j).comp
          ((continuous_apply i).comp (continuous_stateTransferMat_imag hA B))
      exact hc.aestronglyMeasurable.mul
        ((continuous_apply j).comp_aestronglyMeasurable (aestronglyMeasurable_causalL2Fourier hu))
    refine (((integrable_causalL2Fourier_vecNormSq hx).const_mul 2).add
      ((integrable_causalL2Fourier_vecNormSq hu).const_mul (2 * MG ^ 2))).mono'
      ((continuous_vecNormSq (ι := n) (𝕜 := ℂ)).comp_aestronglyMeasurable
        ((aestronglyMeasurable_causalL2Fourier hx).sub hmeas_GU)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [vecNormSq_sub_le (causalL2Fourier (causalState A B u) hx (Complex.I * (ω : ℂ)))
      (stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ causalL2Fourier u hu (Complex.I * (ω : ℂ))),
      hGmul (causalL2Fourier u hu (Complex.I * (ω : ℂ))) ω]
  let uN : ℕ → ℝ → m → ℝ := fun N t ↦ if t ≤ (N : ℝ) then u t else 0
  have huN_mem : ∀ N : ℕ, MemTimeL2 (uN N) := fun N ↦ by
    have hmeas : AEStronglyMeasurable (uN N) volume :=
      (hu.aestronglyMeasurable.indicator (measurableSet_Iic (a := (N : ℝ)))).congr
        (.of_forall fun t ↦ by by_cases ht : t ≤ (N : ℝ) <;> simp [uN, ht])
    rw [memTimeL2_iff]
    refine ⟨fun t ht ↦ by simp [uN, hu.causal t ht], hmeas,
      hu.integrableOn.mono' ((continuous_vecNormSq (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
        hmeas.restrict) (.of_forall fun t ↦ ?_)⟩
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    by_cases ht : t ≤ (N : ℝ) <;> simp [uN, ht]
  have huN_L1 : ∀ N : ℕ, ∀ j : m, IntegrableOn (fun t : ℝ ↦ uN N t j) (Set.Ici 0) volume := by
    intro N j
    have hIcc : IntegrableOn (fun t : ℝ ↦ u t j) (Set.Icc 0 (N : ℝ)) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
        (hu.integrableOn.mono_set Set.Icc_subset_Ici_self)).mono'
        (((continuous_apply j).comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict)
        (.of_forall fun t ↦ ?_)
      have hle : ‖u t j‖ ^ 2 ≤ vecNormSq (u t) := by
        rw [vecNormSq_def]
        exact Finset.single_le_sum (f := fun k ↦ ‖u t k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u t j‖ - 1), norm_nonneg (u t j)]
    rw [← integrable_indicator_iff measurableSet_Icc] at hIcc
    refine hIcc.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    by_cases hle : t ≤ (N : ℝ)
    · simp [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) (N : ℝ) from ⟨ht, hle⟩), uN, hle]
    · simp [uN, hle]
  have hboundN : ∀ N : ℕ, ∫ ω : ℝ, vecNormSq (Δ ω) ≤
      (4 * Real.pi * (CY + MG ^ 2)) * timeL2NormSq (u - uN N) := fun N ↦ by
    set rN := u - uN N
    have hrN : MemTimeL2 rN := hu.sub (huN_mem N)
    have hxuN := causalState_memTimeL2 hA B (huN_mem N)
    have hxrN := causalState_memTimeL2 hA B hrN
    have hx_sub : causalState A B rN = causalState A B u - causalState A B (uN N) := by
      ext t i; by_cases ht : 0 ≤ t
      · have heq : causalState A B rN t = causalState A B u t - causalState A B (uN N) t := by
          rw [causalState_of_nonneg A B rN ht, causalState_of_nonneg A B u ht,
            causalState_of_nonneg A B (uN N) ht, intervalIntegral.integral_of_le ht,
            intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
            ← integral_sub (integrable_causalState_integrand_Ioc hA B hu t)
              (integrable_causalState_integrand_Ioc hA B (huN_mem N) t)]
          exact integral_congr_ae (.of_forall fun τ ↦ by simp [rN, Matrix.mulVec_sub])
        simpa [Pi.sub_apply] using congr_fun heq i
      · simp [causalState_of_neg A B _ (lt_of_not_ge ht)]
    have hΔ_ae : ∀ᵐ ω : ℝ, Δ ω =
        causalL2Fourier (causalState A B rN) hxrN (Complex.I * (ω : ℂ)) -
          stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ
            causalL2Fourier rN hrN (Complex.I * (ω : ℂ)) := by
      filter_upwards [causalL2Fourier_sub_ae hu (huN_mem N), causalL2Fourier_sub_ae hx hxuN,
        causalL2Fourier_ae_eq_laplaceAxis (huN_mem N) (huN_L1 N),
        causalL2Fourier_ae_eq_laplaceAxis hxuN
          (laplaceAxis_causalState_of_integrable hA B (huN_mem N) (huN_L1 N) 0).1] with
        ω hω1 hω2 hω3 hω4
      have hlap := (laplaceAxis_causalState_of_integrable hA B (huN_mem N) (huN_L1 N) ω).2
      have hrew_x : causalL2Fourier (causalState A B rN) hxrN (Complex.I * (ω : ℂ)) =
          causalL2Fourier (causalState A B u - causalState A B (uN N)) (hx.sub hxuN)
            (Complex.I * (ω : ℂ)) := by congr 1
      rw [hrew_x, hω2, hω1, Matrix.mulVec_sub, hω4, hlap, ← hω3]; simp [Δ]
    have hle : ∫ ω : ℝ, vecNormSq (Δ ω) ≤
        ∫ ω : ℝ, (2 * vecNormSq (causalL2Fourier (causalState A B rN) hxrN (Complex.I * (ω : ℂ))) +
          (2 * MG ^ 2) * vecNormSq (causalL2Fourier rN hrN (Complex.I * (ω : ℂ)))) := by
      refine integral_mono_ae hΔ_int
        (((integrable_causalL2Fourier_vecNormSq hxrN).const_mul 2).add
          ((integrable_causalL2Fourier_vecNormSq hrN).const_mul (2 * MG ^ 2))) ?_
      filter_upwards [hΔ_ae] with ω hω
      rw [hω]
      nlinarith [vecNormSq_sub_le (causalL2Fourier (causalState A B rN) hxrN (Complex.I * (ω : ℂ)))
        (stateTransferMat A B (Complex.I * (ω : ℂ)) *ᵥ
          causalL2Fourier rN hrN (Complex.I * (ω : ℂ))),
        hGmul (causalL2Fourier rN hrN (Complex.I * (ω : ℂ))) ω]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hP1 : freqL2NormSq (causalL2Fourier (causalState A B rN) hxrN) =
        (2 * Real.pi) * timeL2NormSq (causalState A B rN) := by
      have h := timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hxrN
      field_simp [h2pi.ne'] at h ⊢; linarith
    have hP2 : freqL2NormSq (causalL2Fourier rN hrN) = (2 * Real.pi) * timeL2NormSq rN := by
      have h := timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hrN
      field_simp [h2pi.ne'] at h ⊢; linarith
    calc ∫ ω : ℝ, vecNormSq (Δ ω)
        ≤ 2 * freqL2NormSq (causalL2Fourier (causalState A B rN) hxrN) +
            (2 * MG ^ 2) * freqL2NormSq (causalL2Fourier rN hrN) := by
          refine hle.trans_eq ?_
          rw [integral_add ((integrable_causalL2Fourier_vecNormSq hxrN).const_mul 2)
            ((integrable_causalL2Fourier_vecNormSq hrN).const_mul (2 * MG ^ 2)),
            integral_const_mul, integral_const_mul, freqL2NormSq_def, freqL2NormSq_def]
      _ = 2 * ((2 * Real.pi) * timeL2NormSq (causalState A B rN)) +
            (2 * MG ^ 2) * ((2 * Real.pi) * timeL2NormSq rN) := by rw [hP1, hP2]
      _ ≤ (4 * Real.pi * (CY + MG ^ 2)) * timeL2NormSq rN := by
          have hY := hYoung rN hrN; nlinarith
  have htend : Tendsto (fun N : ℕ ↦ timeL2NormSq (u - uN N)) atTop (𝓝 0) := by
    rw [show (fun N : ℕ ↦ timeL2NormSq (u - uN N)) =
        fun N : ℕ ↦ ∫ t in Set.Ici (0 : ℝ), vecNormSq ((u - uN N) t) from
      funext fun _ ↦ timeL2NormSq_def _]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun (N : ℕ) (t : ℝ) ↦ vecNormSq ((u - uN N) t)) (f := fun _ : ℝ ↦ (0 : ℝ))
      (fun t : ℝ ↦ vecNormSq (u t))
      (fun N ↦ (continuous_vecNormSq (ι := m) (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hu.sub (huN_mem N)).aestronglyMeasurable.restrict) hu.integrableOn
      (fun N ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
        by_cases ht : t ≤ (N : ℝ) <;> simp [uN, ht])
      (.of_forall fun t ↦ by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge t
        exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ by
          have htN : t ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
          simp [uN, htN])
  have htend' : Tendsto (fun N : ℕ ↦ (4 * Real.pi * (CY + MG ^ 2)) * timeL2NormSq (u - uN N))
      atTop (𝓝 0) := by simpa [mul_zero] using htend.const_mul (4 * Real.pi * (CY + MG ^ 2))
  have hint_zero : ∫ ω : ℝ, vecNormSq (Δ ω) = 0 :=
    le_antisymm (ge_of_tendsto' htend' hboundN) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hae_zero :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ vecNormSq_nonneg _) hΔ_int).mp hint_zero
  filter_upwards [hae_zero] with ω hω
  exact sub_eq_zero.mp (vecNormSq_eq_zero_iff.mp hω)

/-! ### 5. LTI $\mathcal{H}_\infty$ Norm and `\eqref{eq:CD}` Gain Bound -/

/-- LTI transfer matrix $G(s) = C (s I - A)^{-1} B + D \in \mathbb{C}^{p \times m}$
(`Hil26.tex:415, 429, 449`). -/
noncomputable def ltiTransferMat {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (s : ℂ) : Matrix p m ℂ :=
  C.map Complex.ofReal * stateTransferMat A B s + D.map Complex.ofReal

/-- Definitional expansion of `ltiTransferMat`. -/
theorem ltiTransferMat_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) :
    ltiTransferMat A B C D s =
      C.map Complex.ofReal * stateTransferMat A B s + D.map Complex.ofReal := by rfl

/-- LTI $\mathcal{H}_\infty$ norm
$\|\Sigma_{\mathrm{LTI}}(A, B, C, D)\|_{\mathcal{H}_\infty} =
\sup_{\omega \in \mathbb{R}} \sigma_{\max}(C (i\omega I - A)^{-1} B + D)$
(`Hil26.tex:415, 429, 449`). -/
noncomputable def ltiHinfNorm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) : ℝ :=
  sSup (Set.range fun ω : ℝ ↦ maxSingVal (ltiTransferMat A B C D (Complex.I * (ω : ℂ))))

/-- Definitional expansion of `ltiHinfNorm`. -/
theorem ltiHinfNorm_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    ltiHinfNorm A B C D =
      sSup (Set.range fun ω : ℝ ↦ maxSingVal (ltiTransferMat A B C D (Complex.I * (ω : ℂ)))) := by
  rfl

/-- For Hurwitz $A$, the range of $\omega \mapsto \sigma_{\max}(G(i\omega))$ is bounded above. -/
theorem bddAbove_range_maxSingVal_ltiTransferMat {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    BddAbove (Set.range fun ω : ℝ ↦ maxSingVal (ltiTransferMat A B C D (Complex.I * (ω : ℂ)))) := by
  obtain ⟨CG, _, hG⟩ := exists_bound_frobNorm_stateTransferMat_imag hA B
  refine ⟨frobNorm (C.map Complex.ofReal) * CG + frobNorm (D.map Complex.ofReal), ?_⟩
  rintro r ⟨ω, rfl⟩
  change spectralNorm (ltiTransferMat A B C D (Complex.I * (ω : ℂ))) ≤ _
  rw [ltiTransferMat_def]
  linarith [spectralNorm_le_frobNorm
      (C.map Complex.ofReal * stateTransferMat A B (Complex.I * (ω : ℂ)) + D.map Complex.ofReal),
    frobNorm_add_le (C.map Complex.ofReal * stateTransferMat A B (Complex.I * (ω : ℂ)))
      (D.map Complex.ofReal),
    frobNorm_mul_le (C.map Complex.ofReal) (stateTransferMat A B (Complex.I * (ω : ℂ))),
    mul_le_mul_of_nonneg_left (hG ω) (frobNorm_nonneg (C.map Complex.ofReal))]

/-- Nonnegativity of `ltiHinfNorm`. -/
@[simp]
theorem ltiHinfNorm_nonneg {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) :
    0 ≤ ltiHinfNorm A B C D := by
  rw [ltiHinfNorm_def]
  by_cases hbdd : BddAbove
      (Set.range fun ω : ℝ ↦ maxSingVal (ltiTransferMat A B C D (Complex.I * (ω : ℂ))))
  · exact (spectralNorm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound
$\sigma_{\max}(G(i\omega)) \le \|\Sigma_{\mathrm{LTI}}(A,B,C,D)\|_{\mathcal{H}_\infty}$
for Hurwitz $A$. -/
theorem maxSingVal_ltiTransferMat_le_ltiHinfNorm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (ω : ℝ) :
    maxSingVal (ltiTransferMat A B C D (Complex.I * (ω : ℂ))) ≤ ltiHinfNorm A B C D :=
  le_csSup (bddAbove_range_maxSingVal_ltiTransferMat hA B C D) ⟨ω, rfl⟩

/-- Square-integrability (`MemTimeL2`) of the linear output `linOutput A B C D u` for Hurwitz $A$
and $u \in L_2([0, \infty), \mathbb{R}^m)$. -/
theorem linOutput_memTimeL2 {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeL2 (linOutput A B C D u) := by
  have hlin : linOutput A B C D u = (fun t ↦ C *ᵥ causalState A B u t) + (fun t ↦ D *ᵥ u t) :=
    funext fun t ↦ linOutput_def A B C D u t
  rw [hlin]; exact ((causalState_memTimeL2 hA B hu).mulVec C).add (hu.mulVec D)

/-- **LTI $\mathcal{H}_\infty$ gain bound (`\eqref{eq:CD}`, `Hil26.tex:415, 429, 448-450`)**:
for Hurwitz $A$ and any $u \in L_2([0, \infty), \mathbb{R}^m)$,
$$\|y_{\mathrm{lin}}\|_{L_2([0,\infty), \mathbb{R}^p)} \le
  \|\Sigma_{\mathrm{LTI}}(A, B, C, D)\|_{\mathcal{H}_\infty} \cdot
  \|u\|_{L_2([0,\infty), \mathbb{R}^m)}.$$ -/
theorem timeL2Norm_linOutput_le_ltiHinfNorm {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (linOutput A B C D u) ≤ ltiHinfNorm A B C D * timeL2Norm u := by
  let hx := causalState_memTimeL2 hA B hu
  let hy := linOutput_memTimeL2 hA B C D hu
  have hlin : linOutput A B C D u = (fun t ↦ C *ᵥ causalState A B u t) + (fun t ↦ D *ᵥ u t) :=
    funext fun t ↦ linOutput_def A B C D u t
  have hY_ae : ∀ᵐ ω : ℝ,
      causalL2Fourier (linOutput A B C D u) hy (Complex.I * (ω : ℂ)) =
        ltiTransferMat A B C D (Complex.I * (ω : ℂ)) *ᵥ
          causalL2Fourier u hu (Complex.I * (ω : ℂ)) := by
    filter_upwards [causalL2Fourier_add_ae (hx.mulVec C) (hu.mulVec D),
      causalL2Fourier_mulVec_ae C hx, causalL2Fourier_mulVec_ae D hu,
      causalL2Fourier_causalState_ae hA B hu] with ω hω1 hω2 hω3 hω4
    have hrew : causalL2Fourier (linOutput A B C D u) hy (Complex.I * (ω : ℂ)) =
        causalL2Fourier ((fun t ↦ C *ᵥ causalState A B u t) + (fun t ↦ D *ᵥ u t))
          ((hx.mulVec C).add (hu.mulVec D)) (Complex.I * (ω : ℂ)) := by congr 1
    rw [hrew, hω1, hω2, hω3, hω4, ltiTransferMat_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hfreq : freqL2NormSq (causalL2Fourier (linOutput A B C D u) hy) ≤
      ltiHinfNorm A B C D ^ 2 * freqL2NormSq (causalL2Fourier u hu) := by
    rw [freqL2NormSq_def, freqL2NormSq_def, ← integral_const_mul]
    refine integral_mono_ae (integrable_causalL2Fourier_vecNormSq hy)
      ((integrable_causalL2Fourier_vecNormSq hu).const_mul _) ?_
    filter_upwards [hY_ae] with ω hω
    rw [hω]
    exact (vecNormSq_mulVec_le_sq_spectralNorm_mul_vecNormSq _ _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spectralNorm_nonneg _)
        (maxSingVal_ltiTransferMat_le_ltiHinfNorm hA B C D ω) 2) (vecNormSq_nonneg _))
  have htime : timeL2NormSq (linOutput A B C D u) ≤
      ltiHinfNorm A B C D ^ 2 * timeL2NormSq u := by
    rw [timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hy,
      timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hu]
    have h2pi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  rw [timeL2Norm_def, timeL2Norm_def, ← Real.sqrt_sq (ltiHinfNorm_nonneg A B C D),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt htime

end Papers.arxiv_2607_00552
