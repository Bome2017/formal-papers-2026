module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Simplices
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Chronological Differentials and Bracket Integration by Parts (`arXiv:2610.10813`)

Formalization of `\label{eq:Second_order_differential}` (`simplex2_vfApply_eq`) and
`\label{eq:sdif}` (`simplex2_lieBracket_ibp`, `lam₀_simplex2_lieBracket_ibp`) from Section 2.2 of
*Strong Legendre regularity and short-time analysis of abnormal curves* (`arXiv:2610.10813`),
using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 2.2 (lines 494--541).
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

public section

/-! ### Private local helpers -/

section Helpers

private lemma integrableOn_coord {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hu : IntegrableOn u s) (i : Fin d) : IntegrableOn (fun τ ↦ u τ i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hu

private lemma integrableOn_smul_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → ℝ} {V : ℝ → F} {α β : ℝ} (ha : IntegrableOn a (Icc α β))
    (hV : ContinuousOn V (Icc α β)) : IntegrableOn (fun τ ↦ a τ • V τ) (Icc α β) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  refine (ha.norm.mul_const (max B 0)).mono'
    (ha.aestronglyMeasurable.smul (hV.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul (a τ) (V τ)).le.trans
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

private lemma integrableOn_sum_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} [Fintype ι] {c : ι → ℝ → ℝ} {V : ι → ℝ → F} {α β : ℝ}
    (hc : ∀ i, IntegrableOn (c i) (Icc α β)) (hV : ∀ i, ContinuousOn (V i) (Icc α β)) :
    IntegrableOn (fun τ ↦ ∑ i : ι, c i τ • V i τ) (Icc α β) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_smul_continuousOn (hc i) (hV i)

private lemma exists_ball_bound_of_continuousOn {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {t : ℝ} (ht : 0 ≤ t) {U : Set F} (hU : IsOpen U) {x₀ : F}
    (hx₀ : x₀ ∈ U) {g : ℝ × F → G} (hg : ContinuousOn g (Icc 0 t ×ˢ U)) :
    ∃ r > 0, ∃ B ≥ 0, ball x₀ r ⊆ U ∧ ∀ τ ∈ Icc 0 t, ∀ x ∈ ball x₀ r, ‖g (τ, x)‖ ≤ B := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcover : ∀ τ ∈ Icc (0 : ℝ) t, ∃ δ > 0, ∃ r > 0, r ≤ r₀ ∧ ∀ s ∈ Icc (0 : ℝ) t,
      |s - τ| < δ → ∀ x ∈ ball x₀ r, ‖g (s, x)‖ ≤ ‖g (τ, x₀)‖ + 1 := fun τ hτ ↦ by
    obtain ⟨η, hη, hηb⟩ := Metric.continuousWithinAt_iff.mp (hg (τ, x₀) ⟨hτ, hx₀⟩) 1 one_pos
    refine ⟨η, hη, min r₀ η, lt_min hr₀ hη, min_le_left _ _, fun s hs hst x hx ↦ ?_⟩
    have h1 := hηb (x := (s, x)) ⟨hs, hr₀U ((mem_ball.mp hx).trans_le (min_le_left _ _))⟩
      (by simpa only [Prod.dist_eq, Real.dist_eq] using
        max_lt hst ((mem_ball.mp hx).trans_le (min_le_right _ _)))
    rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le (g (s, x)) (g (τ, x₀))]
  choose δ hδ r_loc hr_loc hr_sub h_est using fun τ : Icc (0 : ℝ) t ↦ hcover τ.1 τ.2
  obtain ⟨s_fin, hs_fin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).elim_finite_subcover
    (fun τ : Icc (0 : ℝ) t ↦ ball τ.1 (δ τ)) (fun _ ↦ isOpen_ball)
    fun τ hτ ↦ mem_iUnion.mpr ⟨⟨τ, hτ⟩, mem_ball_self (hδ ⟨τ, hτ⟩)⟩
  obtain ⟨τ₀, hτ₀s, _⟩ := mem_iUnion₂.mp (hs_fin (left_mem_Icc.mpr ht))
  refine ⟨s_fin.inf' ⟨τ₀, hτ₀s⟩ r_loc, (Finset.lt_inf'_iff _).mpr fun τ _ ↦ hr_loc τ,
    s_fin.sup' ⟨τ₀, hτ₀s⟩ (fun τ ↦ ‖g (τ.1, x₀)‖ + 1),
    le_trans (by positivity) (Finset.le_sup' _ hτ₀s),
    (ball_subset_ball ((Finset.inf'_le (f := r_loc) hτ₀s).trans (hr_sub τ₀))).trans hr₀U,
    fun s hs x hx ↦ ?_⟩
  obtain ⟨τ, hτs, hτb⟩ := mem_iUnion₂.mp (hs_fin hs)
  exact (h_est τ s hs (by simpa only [Metric.mem_ball, Real.dist_eq] using hτb) x
    ((mem_ball.mp hx).trans_le (Finset.inf'_le (f := r_loc) hτs))).trans
    (Finset.le_sup' (fun τ : Icc (0 : ℝ) t ↦ ‖g (τ.1, x₀)‖ + 1) hτs)

private lemma contDiffOn_fderiv_of_isOpen {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {f : F → G}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ n (fderiv ℝ f) U :=
  ((by exact_mod_cast hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U)).fderiv_of_isOpen hU le_rfl

private lemma clm_intervalIntegrable_comp {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {g : ℝ → F} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun τ ↦ L (g τ)) volume a b :=
  ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩

private lemma integrableOn_prod_mul_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} {a b : ℝ → ℝ} (ha : IntegrableOn a (Icc 0 t))
    (hb : IntegrableOn b (Icc 0 t)) {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc 0 t ×ˢ Icc 0 t)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (a p.1 * b p.2) • H p) (Icc 0 t ×ˢ Icc 0 t) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hpr : (volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)) =
      volume.restrict (Icc 0 t ×ˢ Icc 0 t) := Measure.prod_restrict _ _
  rw [IntegrableOn, ← hpr]
  refine ((ha.norm.mul_prod hb.norm).mul_const (max C 0)).mono'
    (((ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).smul
      (hpr ▸ hH.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))) ?_
  rw [hpr]; filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC p hp).trans (le_max_left C 0)) (by positivity)

private lemma integrableOn_Icc_prod_swap {F : Type*} [NormedAddCommGroup F] {t : ℝ}
    {g : ℝ → ℝ → F} (hg : IntegrableOn (Function.uncurry g) (Icc 0 t ×ˢ Icc 0 t)) :
    IntegrableOn (Function.uncurry fun τ₁ τ₂ ↦ g τ₂ τ₁) (Icc 0 t ×ˢ Icc 0 t) := by
  have hmpr := (Measure.measurePreserving_swap : MeasurePreserving Prod.swap volume volume
    ).restrict_preimage (s := Icc 0 t ×ˢ Icc 0 t) (measurableSet_Icc.prod measurableSet_Icc)
  rw [show Prod.swap ⁻¹' (Icc 0 t ×ˢ Icc 0 t) = Icc 0 t ×ˢ Icc 0 t from
    Set.ext fun ⟨_, _⟩ ↦ by simp [and_comm]] at hmpr
  exact hmpr.integrable_comp_of_integrable hg

private lemma intervalIntegrable_Ioc_indicator_left {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ → H}
    (hF : IntegrableOn (Function.uncurry F) (Icc 0 t ×ˢ Icc 0 t)) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {G : ℝ → H}
    (hG : ∀ τ ∈ Ioc 0 t, G τ = ∫ y in Ioc 0 t, S.indicator (Function.uncurry F) (τ, y)) :
    IntervalIntegrable G volume 0 t := by
  have hint : Integrable (S.indicator (Function.uncurry F))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact (hF.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hS
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht, IntegrableOn,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hint.integral_prod_left.congr
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ ↦ (hG τ hτ).symm))

private lemma intervalIntegrable_simplex2_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ → F}
    (hg : IntegrableOn (Function.uncurry g) (Icc 0 t ×ˢ Icc 0 t)) :
    IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, g τ₂ τ₁) volume 0 t := by
  refine intervalIntegrable_Ioc_indicator_left ht (integrableOn_Icc_prod_swap hg)
    (measurableSet_le measurable_snd measurable_fst) fun τ₁ hτ₁ ↦ ?_
  rw [intervalIntegral.integral_of_le hτ₁.1.le, show (fun y ↦ ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
    (Function.uncurry fun a b ↦ g b a)) (τ₁, y)) = (Iic τ₁).indicator (fun τ₂ ↦ g τ₂ τ₁) from
    funext fun _ ↦ by simp [indicator], MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, show Iic τ₁ ∩ Ioc 0 t = Ioc 0 τ₁ from
    Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ₁.2⟩⟩]

private lemma intervalIntegrable_simplex2_upper {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ → F}
    (hg : IntegrableOn (Function.uncurry g) (Icc 0 t ×ˢ Icc 0 t)) :
    IntervalIntegrable (fun τ₂ ↦ ∫ τ₁ in τ₂..t, g τ₂ τ₁) volume 0 t := by
  refine intervalIntegrable_Ioc_indicator_left ht hg
    (measurableSet_le measurable_fst measurable_snd) fun τ₂ hτ₂ ↦ ?_
  rw [intervalIntegral.integral_of_le hτ₂.2, show (fun y ↦ ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator
    (Function.uncurry g)) (τ₂, y)) = (Ici τ₂).indicator (fun τ₁ ↦ g τ₂ τ₁) from
    funext fun _ ↦ by simp [indicator], MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, show Ici τ₂ ∩ Ioc 0 t = Icc τ₂ t from
    Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hτ₂.1.trans_le h1, h2⟩⟩,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

end Helpers

/-! ### 1. Second-order differential decomposition -/

section SecondOrderDifferential

/-- **Second-order differential bracket-operator splitting**: for `Z τ x = ∑ i, v τ i • Y i τ x` and
`W x = ∫ τ in 0..t, Z τ x`,
`2 • simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀)` equals
`simplex2Integral t (fun τ₂ τ₁ ↦ fderiv ℝ f x₀ [Z τ₂, Z τ₁](x₀)) + vfApply W (vfApply W f) x₀`. -/
theorem simplex2_vfApply_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {U : Set F} (hU : IsOpen U) {x₀ : F} (hx₀ : x₀ ∈ U) {Y : Fin d → ℝ → F → F}
    (hY_cont : ∀ i, ContinuousOn (fun p : ℝ × F ↦ Y i p.1 p.2) (Icc 0 t ×ˢ U))
    (hY_diff : ∀ i, ∀ τ ∈ Icc 0 t, DifferentiableOn ℝ (Y i τ) U)
    (hY_fderiv : ∀ i, ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (Y i p.1) p.2) (Icc 0 t ×ˢ U))
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t))
    {f : F → G} (hf : ContDiffOn ℝ 2 f U) :
    let Z : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, v τ i • Y i τ x
    let W : F → F := fun x ↦ ∫ τ in (0 : ℝ)..t, Z τ x
    2 • simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀) =
      simplex2Integral t
          (fun τ₂ τ₁ ↦ fderiv ℝ f x₀ (VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀)) +
        vfApply W (vfApply W f) x₀ := by
  intro Z W
  have hf_at := hf.contDiffAt (hU.mem_nhds hx₀)
  have hf2_at : ∀ x ∈ U, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := fun x hx ↦
    ((contDiffOn_fderiv_of_isOpen (n := 1) hU hf).contDiffAt (hU.mem_nhds hx) |>.differentiableAt
      one_ne_zero).hasFDerivAt
  have hZ_diffOn : ∀ τ ∈ Icc 0 t, ∀ x ∈ U, DifferentiableAt ℝ (Z τ) x := fun τ hτ x hx ↦
    .fun_sum fun i _ ↦ (((hY_diff i τ hτ) x hx).differentiableAt (hU.mem_nhds hx)).const_smul _
  have hY_x : ∀ i, ∀ x ∈ U, ContinuousOn (fun τ ↦ Y i τ x) (Icc 0 t) := fun i x hx ↦
    (hY_cont i).comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hx⟩
  have hZx_int : ∀ x ∈ U, IntervalIntegrable (fun τ ↦ Z τ x) volume 0 t := fun x hx ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (integrableOn_sum_smul_continuousOn (fun i ↦ integrableOn_coord hv i) fun i ↦ hY_x i x hx)
  have hvf_eq : ∀ x ∈ U, vfApply W f x = ∫ τ in (0 : ℝ)..t, vfApply (Z τ) f x := fun x hx ↦ by
    simpa only [vfApply_apply] using ((fderiv ℝ f x).intervalIntegral_comp_comm (hZx_int x hx)).symm
  have hfd_Z_eq : ∀ τ ∈ Icc 0 t, ∀ x ∈ U, fderiv ℝ (vfApply (Z τ) f) x =
      ∑ i : Fin d, v τ i • fderiv ℝ (vfApply (Y i τ) f) x := fun τ hτ x hx ↦ by
    rw [show vfApply (Z τ) f = fun y ↦ ∑ i : Fin d, v τ i • vfApply (Y i τ) f y from
      funext fun _ ↦ by simp only [Z, vfApply_sum_left]]
    refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).fderiv
    rw [vfApply_def]; exact ((hf2_at x hx).differentiableAt.clm_apply
      (((hY_diff i τ hτ) x hx).differentiableAt (hU.mem_nhds hx))).hasFDerivAt.const_smul _
  have hY_fder_cont (i : Fin d) :
      ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (vfApply (Y i p.1) f) p.2) (Icc 0 t ×ˢ U) := by
      have hc1 := (contDiffOn_fderiv_of_isOpen (n := 0) hU
        (contDiffOn_fderiv_of_isOpen (n := 1) hU hf)).continuousOn.comp
        continuousOn_snd fun _ (hp : _ ∈ Icc 0 t ×ˢ U) ↦ hp.2
      have hc2 := (contDiffOn_fderiv_of_isOpen (n := 0) hU
        (hf.of_le (by norm_num))).continuousOn.comp
        continuousOn_snd fun _ (hp : _ ∈ Icc 0 t ×ˢ U) ↦ hp.2
      refine ContinuousOn.congr ((((ContinuousLinearMap.flipₗᵢ ℝ F F G).continuous.continuousOn.comp
        hc1 (mapsTo_univ _ _)).clm_apply (hY_cont i)).add (((ContinuousLinearMap.compL ℝ F F
        G).continuous.continuousOn.comp hc2 (mapsTo_univ _ _)).clm_apply (hY_fderiv i)))
        (fun ⟨τ, x⟩ ⟨hτ, hx⟩ ↦ by
          dsimp only
          have hY_at := (((hY_diff i τ hτ) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
          rw [vfApply_def, ((hf2_at x hx).clm_apply hY_at).fderiv, add_comm] :
            EqOn (fun p : ℝ × F ↦ fderiv ℝ (vfApply (Y i p.1) f) p.2)
              (fun p : ℝ × F ↦ (fderiv ℝ (fderiv ℝ f) p.2).flip (Y i p.1 p.2) +
                (fderiv ℝ f p.2).comp (fderiv ℝ (Y i p.1) p.2)) (Icc 0 t ×ˢ U))
  choose r_i hr_i B_i _ _ h_bnd_i using
    fun i : Fin d ↦ exists_ball_bound_of_continuousOn ht hU hx₀ (hY_fder_cont i)
  let r_min : ℝ := if hd : 0 < d then Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ r_i else 1
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hr_pos : 0 < min r₀ r_min := lt_min hr₀ (by
    by_cases hd : 0 < d <;> simp only [r_min, hd, ↓reduceDIte]
    exacts [(Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_i i, one_pos])
  have hr_U : ball x₀ (min r₀ r_min) ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hr₀U
  have hvf_int : ∀ x ∈ U, IntegrableOn (fun τ ↦ vfApply (Z τ) f x) (Icc 0 t) := fun x hx ↦
    (integrableOn_sum_smul_continuousOn (fun i ↦ integrableOn_coord hv i) fun i ↦
      (fderiv ℝ f x).continuous.continuousOn.comp (hY_x i x hx) (mapsTo_univ _ _)).congr_fun
      (fun _ _ ↦ by simp [Z, vfApply_apply]) measurableSet_Icc
  have hfder_int : IntegrableOn (fun τ ↦ fderiv ℝ (vfApply (Z τ) f) x₀) (Icc 0 t) :=
    (integrableOn_sum_smul_continuousOn (fun i ↦ integrableOn_coord hv i) fun i ↦
      (hY_fder_cont i).comp (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hx₀⟩
      ).congr_fun (fun τ hτ ↦ (hfd_Z_eq τ hτ x₀ hx₀).symm) measurableSet_Icc
  have hW_fderiv_eq : fderiv ℝ (vfApply W f) x₀ =
      ∫ τ in (0 : ℝ)..t, fderiv ℝ (vfApply (Z τ) f) x₀ := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx₀) hvf_eq)]
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F' := fun x τ ↦ fderiv ℝ (vfApply (Z τ) f) x) (ball_mem_nhds x₀ hr_pos) ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hvf_int x₀ hx₀)) ?_ ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (integrable_finsetSum Finset.univ
        fun i _ ↦ (integrableOn_coord hv i).norm.mul_const (B_i i))) ?_).fderiv
    · filter_upwards [ball_mem_nhds x₀ hr_pos] with x hx
      exact uIoc_of_le ht ▸ (hvf_int x (hr_U hx)).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · exact uIoc_of_le ht ▸ hfder_int.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun τ hτ x hx ↦ ?_
      rw [uIoc_of_le ht] at hτ; rw [hfd_Z_eq τ (Ioc_subset_Icc_self hτ) x (hr_U hx)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h_bnd_i i τ (Ioc_subset_Icc_self hτ) x
        ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (by
          simp only [r_min, Fin.pos i, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ i)))))
        (abs_nonneg _)
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun τ hτ x hx ↦ ?_
      rw [uIoc_of_le ht] at hτ; rw [vfApply_def]
      exact ((hf2_at x (hr_U hx)).differentiableAt.clm_apply
        (hZ_diffOn τ (Ioc_subset_Icc_self hτ) x (hr_U hx))).hasFDerivAt
  have hfder_x₀_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hfder_int
  have hWW_eq : vfApply W (vfApply W f) x₀ =
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀ := by
    have h_ev := (ContinuousLinearMap.apply ℝ G (W x₀)).intervalIntegral_comp_comm hfder_x₀_int
    dsimp only [ContinuousLinearMap.apply_apply] at h_ev
    rw [vfApply_apply, hW_fderiv_eq, ← h_ev]
    exact intervalIntegral.integral_congr fun τ₁ _ ↦ by simpa only [vfApply_apply] using
      ((fderiv ℝ (vfApply (Z τ₁) f) x₀).intervalIntegral_comp_comm (hZx_int x₀ hx₀)).symm
  have h_prod_int : IntegrableOn (Function.uncurry
      (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀)) (Icc 0 t ×ˢ Icc 0 t) := by
    have hsum_int : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
        (v p.1 j * v p.2 i) • vfApply (Y j p.1) (vfApply (Y i p.2) f) x₀)
        (Icc 0 t ×ˢ Icc 0 t) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrableOn_prod_mul_smul_continuousOn (integrableOn_coord hv j)
          (integrableOn_coord hv i) (by
            simpa only [Function.comp_def, vfApply_apply] using
              ((hY_fder_cont i).comp (continuousOn_snd.prodMk continuousOn_const)
                fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ ⟨hp.2, hx₀⟩).clm_apply
                ((hY_cont j).comp (continuousOn_fst.prodMk continuousOn_const)
                  fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ ⟨hp.1, hx₀⟩))
    refine hsum_int.congr_fun (fun ⟨τ₂, τ₁⟩ ⟨_, hτ₁⟩ ↦ ?_)
      (measurableSet_Icc.prod measurableSet_Icc)
    simp only [Function.uncurry, vfApply_apply]; rw [hfd_Z_eq τ₁ hτ₁ x₀ hx₀]
    simp only [Z, sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have h_prod_int_sw := integrableOn_Icc_prod_swap h_prod_int
  have h_slice : ∀ τ₁ ∈ Icc 0 t,
      IntervalIntegrable (fun τ₂ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀) volume 0 t :=
    fun τ₁ _ ↦ by simpa only [vfApply_apply] using
      clm_intervalIntegrable_comp (fderiv ℝ (vfApply (Z τ₁) f) x₀) (hZx_int x₀ hx₀)
  have h_diff_eq : simplex2Integral t
      (fun τ₂ τ₁ ↦ fderiv ℝ f x₀ (VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀)) =
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀ -
        vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) := by
    simp only [simplex2Integral_apply]
    refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ intervalIntegral.integral_congr
      fun τ₂ hτ₂ ↦ ?_
    rw [uIcc_of_le ht] at hτ₁; rw [uIcc_of_le hτ₁.1] at hτ₂; rw [← vfApply_apply]
    exact (vfApply_sub_eq_lieBracket hf_at (hZ_diffOn τ₂ ⟨hτ₂.1, hτ₂.2.trans hτ₁.2⟩ x₀ hx₀)
      (hZ_diffOn τ₁ hτ₁ x₀ hx₀)).symm
  have h_split : simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀) =
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀ -
        vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) +
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) := by
    have h_diff_i := intervalIntegrable_simplex2_inner ht
      (g := fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀ -
        vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) (h_prod_int.sub h_prod_int_sw)
    rw [← simplex2Integral_add h_diff_i (intervalIntegrable_simplex2_inner ht h_prod_int_sw)
      fun τ₁ hτ₁ ↦ by
        rw [uIoc_of_le ht] at hτ₁
        have hsub := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht ▸ Ioc_subset_Icc_self hτ₁)
        have h2 : IntervalIntegrable (fun τ₂ ↦ vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) volume 0 τ₁ :=
          by simpa only [vfApply_apply, ContinuousLinearMap.apply_apply] using
            clm_intervalIntegrable_comp (ContinuousLinearMap.apply ℝ G (Z τ₁ x₀))
              (hfder_x₀_int.mono_set hsub)
        exact ⟨((h_slice τ₁ (Ioc_subset_Icc_self hτ₁)).mono_set hsub).sub h2, h2⟩]
    simp only [sub_add_cancel]
  have h_sum_WW : simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) x₀) +
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₁) (vfApply (Z τ₂) f) x₀) =
      vfApply W (vfApply W f) x₀ := by
    rw [hWW_eq, simplex2Integral_apply, simplex2Integral_swap ht h_prod_int_sw,
      ← intervalIntegral.integral_add (intervalIntegrable_simplex2_inner ht h_prod_int)
        (intervalIntegrable_simplex2_upper ht h_prod_int_sw)]
    exact intervalIntegral.integral_congr fun τ₁ hτ₁ ↦
      intervalIntegral.integral_add_adjacent_intervals
        ((h_slice τ₁ (uIcc_of_le ht ▸ hτ₁)).mono_set (uIcc_subset_uIcc left_mem_uIcc hτ₁))
        ((h_slice τ₁ (uIcc_of_le ht ▸ hτ₁)).mono_set (uIcc_subset_uIcc hτ₁ right_mem_uIcc))
  rw [two_nsmul, h_diff_eq, ← h_sum_WW]; (conv_lhs => lhs; rw [h_split]); abel

end SecondOrderDifferential

/-! ### 2. Second-order Lie-bracket integration by parts -/

section SecondOrderBracketIBP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma pair_vf_regularity {d : ℕ} {I_t : Set ℝ} (hI : IsOpen I_t) {U : Set F}
    (hU : IsOpen U) {Y dY : Fin d → ℝ → F → F}
    (hY : ∀ i, ContDiffOn ℝ 2 (uncurry (Y i)) (I_t ×ˢ U))
    (hdY : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, HasDerivAt (fun s ↦ Y i s x) (dY i τ x) τ) :
    (∀ i, ContinuousOn (uncurry (dY i)) (I_t ×ˢ U)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (Y i p.1) p.2) (I_t ×ˢ U)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (dY i p.1) p.2) (I_t ×ˢ U)) ∧
    (∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, DifferentiableAt ℝ (Y i τ) x) ∧
    (∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, DifferentiableAt ℝ (dY i τ) x) ∧
    (∀ i, ∀ τ ∈ I_t, ∀ x ∈ U,
      HasDerivAt (fun u ↦ fderiv ℝ (Y i u) x) (fderiv ℝ (dY i τ) x) τ) := by
  have hIU := hI.prod hU
  let φ : Fin d → ℝ × F → F := fun i p ↦ fderiv ℝ (uncurry (Y i)) p (1, 0)
  have hφ_cd : ∀ i, ContDiffOn ℝ 1 (φ i) (I_t ×ˢ U) := fun i ↦
    (contDiffOn_fderiv_of_isOpen (n := 1) hIU (hY i)).clm_apply contDiffOn_const
  have hdY_eq : ∀ i, ∀ p ∈ I_t ×ˢ U, uncurry (dY i) p = φ i p := fun i ⟨τ, x⟩ ⟨hτ, hx⟩ ↦
    (hdY i τ hτ x hx).unique ((((hY i).contDiffAt (hIU.mem_nhds ⟨hτ, hx⟩)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq τ
      (by simpa using ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const x τ)).hasDerivAt :
        HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : F)) τ) rfl)
  have hslice_fder {g : ℝ → F → F} {h : ℝ × F → F} (hh : ContDiffOn ℝ 1 h (I_t ×ˢ U))
      (hgh : ∀ p ∈ I_t ×ˢ U, uncurry g p = h p) :
      ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (g p.1) p.2) (I_t ×ˢ U) :=
    (((ContinuousLinearMap.compL ℝ F (ℝ × F) F).flip (ContinuousLinearMap.inr ℝ ℝ F)
      ).continuous.continuousOn.comp (contDiffOn_fderiv_of_isOpen (n := 0) hIU hh).continuousOn
      (mapsTo_univ _ _)).congr fun ⟨τ, x⟩ ⟨hτ, hx⟩ ↦ by
        have hev : g τ =ᶠ[𝓝 x] fun y ↦ h (τ, y) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hgh (τ, y) ⟨hτ, hy⟩
        rw [hev.fderiv_eq]; exact ((((hh.contDiffAt (hIU.mem_nhds ⟨hτ, hx⟩)).differentiableAt
          one_ne_zero).hasFDerivAt).comp x
          ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x))).fderiv
  refine ⟨fun i ↦ (hφ_cd i).continuousOn.congr (hdY_eq i),
    fun i ↦ hslice_fder ((hY i).of_le (by norm_num)) fun _ _ ↦ rfl,
    fun i ↦ hslice_fder (hφ_cd i) (hdY_eq i),
    fun i τ hτ x hx ↦ (((hY i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hy ↦ ⟨hτ, hy⟩).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx),
    fun i τ hτ x hx ↦ ((((hφ_cd i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hy ↦ ⟨hτ, hy⟩).congr fun y hy ↦ hdY_eq i (τ, y) ⟨hτ, hy⟩).differentiableOn
        one_ne_zero).differentiableAt (hU.mem_nhds hx), fun i τ hτ x hx ↦
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using
        (hY i).contDiffAt (hIU.mem_nhds ⟨hτ, hx⟩) : ContDiffAt ℝ (minSmoothness ℝ 2)
        (uncurry (Y i)) (τ, x)).hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hdY i τ hτ z hz)⟩

private lemma continuousOn_lieBracket_left {s : Set ℝ} {x₀ : F} {A : ℝ → F → F} (B : F → F)
    (hA : ContinuousOn (fun τ ↦ A τ x₀) s) (hAf : ContinuousOn (fun τ ↦ fderiv ℝ (A τ) x₀) s) :
    ContinuousOn (fun τ ↦ VectorField.lieBracket ℝ (A τ) B x₀) s :=
  ((fderiv ℝ B x₀).continuous.continuousOn.comp hA (mapsTo_univ _ _)).sub
    (hAf.clm_apply continuousOn_const)

private lemma integral_smul_hasDerivAt_eq_sub_integral [CompleteSpace F] {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ} (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hf_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b), HasDerivAt f (f' τ) τ)
    (hf'_int : IntegrableOn f' (Icc a b)) {g g' : ℝ → F} (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ τ ∈ Icc a b, HasDerivAt g (g' τ) τ) (hg'_cont : ContinuousOn g' (Icc a b)) :
    ∫ τ in a..b, f' τ • g τ = f b • g b - f a • g a - ∫ τ in a..b, f τ • g' τ := by
  have hg_ac := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (by rwa [uIcc_of_le hab]) countable_empty (fun τ hτ ↦ hg_deriv τ
      ⟨min_eq_left hab ▸ hτ.1.1.le, max_eq_right hab ▸ hτ.1.2.le⟩)
    (hg'_cont.intervalIntegrable_of_Icc hab)
  have hprod_ac := (hf_ac.prodMk hg_ac).comp_of_contDiffAt (φ := fun p : ℝ × F ↦ p.1 • p.2)
    fun _ _ ↦ contDiff_smul.contDiffAt
  have hprod_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ f r • g r) (f' τ • g τ + f τ • g' τ) τ := by
    filter_upwards [hf_deriv, ae_restrict_mem measurableSet_Icc] with τ hfd hτ
    exact (hfd.smul (hg_deriv τ hτ)).congr_deriv (add_comm _ _)
  have h1_int := integrableOn_smul_continuousOn hf'_int hg_cont
  have h2_int : IntegrableOn (fun τ ↦ f τ • g' τ) (Icc a b) :=
    ((uIcc_of_le hab ▸ hf_ac.continuousOn : ContinuousOn f (Icc a b)).smul
      hg'_cont).integrableOn_Icc
  have hres := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab (h1_int.add h2_int)).mp ⟨hprod_ac, hprod_deriv⟩) b (right_mem_Icc.mpr hab)
  simp only [Pi.add_apply, Function.comp_def] at hres
  rw [intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h1_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h2_int)] at hres
  rw [sub_sub, eq_sub_iff_add_eq, hres]; abel

private lemma lieBracket_finset_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (A : ι → F → F) (W : F → F) {x₀ : F} (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) x₀) :
    VectorField.lieBracket ℝ (fun x ↦ ∑ i ∈ s, c i • A i x) W x₀ =
      ∑ i ∈ s, c i • VectorField.lieBracket ℝ (A i) W x₀ := by
  have hfd : fderiv ℝ (fun x ↦ ∑ i ∈ s, c i • A i x) x₀ = ∑ i ∈ s, c i • fderiv ℝ (A i) x₀ :=
    (HasFDerivAt.fun_sum fun i hi ↦ (hA i hi).hasFDerivAt.const_smul (c i)).fderiv
  simp only [VectorField.lieBracket_eq, hfd, sum_apply, smul_apply, map_sum, map_smul,
    smul_sub, Finset.sum_sub_distrib]

private lemma lieBracket_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ)
    (b : κ → ℝ) (A : ι → F → F) (B : κ → F → F) {x₀ : F}
    (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) x₀) (hB : ∀ j ∈ t, DifferentiableAt ℝ (B j) x₀) :
    VectorField.lieBracket ℝ (fun x ↦ ∑ i ∈ s, a i • A i x)
        (fun x ↦ ∑ j ∈ t, b j • B j x) x₀ =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • VectorField.lieBracket ℝ (A i) (B j) x₀ := by
  rw [lieBracket_finset_sum_left s a A _ hA]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfdB : fderiv ℝ (fun x ↦ ∑ j ∈ t, b j • B j x) x₀ = ∑ j ∈ t, b j • fderiv ℝ (B j) x₀ :=
    (HasFDerivAt.fun_sum fun j hj ↦ (hB j hj).hasFDerivAt.const_smul (b j)).fderiv
  simp only [VectorField.lieBracket_eq, hfdB, sum_apply, smul_apply, map_sum, map_smul,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]

private lemma lieBracket_sum_prod_integrable {d : ℕ} {t : ℝ} {x₀ : F} {A B : Fin d → ℝ → F → F}
    (hA_c : ∀ i, ContinuousOn (fun τ ↦ A i τ x₀) (Icc 0 t))
    (hB_c : ∀ j, ContinuousOn (fun τ ↦ B j τ x₀) (Icc 0 t))
    (hA_f : ∀ i, ContinuousOn (fun τ ↦ fderiv ℝ (A i τ) x₀) (Icc 0 t))
    (hB_f : ∀ j, ContinuousOn (fun τ ↦ fderiv ℝ (B j τ) x₀) (Icc 0 t))
    (hA_d : ∀ i, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (A i τ) x₀)
    (hB_d : ∀ j, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (B j τ) x₀)
    {a b : Fin d → ℝ → ℝ} (ha : ∀ i, IntegrableOn (a i) (Icc 0 t))
    (hb : ∀ j, IntegrableOn (b j) (Icc 0 t)) :
    IntegrableOn (Function.uncurry fun τ₂ τ₁ ↦ VectorField.lieBracket ℝ
      (fun x ↦ ∑ i : Fin d, a i τ₂ • A i τ₂ x)
      (fun x ↦ ∑ j : Fin d, b j τ₁ • B j τ₁ x) x₀) (Icc 0 t ×ˢ Icc 0 t) := by
  have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
      (a i p.1 * b j p.2) • VectorField.lieBracket ℝ (A i p.1) (B j p.2) x₀)
      (Icc 0 t ×ˢ Icc 0 t) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_prod_mul_smul_continuousOn (ha i) (hb j)
        (((hB_f j).comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.2).clm_apply
          ((hA_c i).comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.1) |>.sub
          (((hA_f i).comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.1).clm_apply
            ((hB_c j).comp continuousOn_snd fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.2)))
  exact hsum.congr_fun (fun ⟨τ₂, τ₁⟩ ⟨hτ₂, hτ₁⟩ ↦ (lieBracket_sum_sum Finset.univ Finset.univ
    (fun i ↦ a i τ₂) (fun j ↦ b j τ₁) (fun i ↦ A i τ₂) (fun j ↦ B j τ₁)
    (fun i _ ↦ hA_d i τ₂ hτ₂) (fun j _ ↦ hB_d j τ₁ hτ₁)).symm)
    (measurableSet_Icc.prod measurableSet_Icc)

private lemma lieBracket_sum_diag_intervalIntegrable {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {x₀ : F}
    {A B : Fin d → ℝ → F → F}
    (hA_c : ∀ i, ContinuousOn (fun τ ↦ A i τ x₀) (Icc 0 t))
    (hB_c : ∀ j, ContinuousOn (fun τ ↦ B j τ x₀) (Icc 0 t))
    (hA_f : ∀ i, ContinuousOn (fun τ ↦ fderiv ℝ (A i τ) x₀) (Icc 0 t))
    (hB_f : ∀ j, ContinuousOn (fun τ ↦ fderiv ℝ (B j τ) x₀) (Icc 0 t))
    (hA_d : ∀ i, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (A i τ) x₀)
    (hB_d : ∀ j, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (B j τ) x₀)
    {a b : Fin d → ℝ → ℝ} (ha : ∀ i, ContinuousOn (a i) (Icc 0 t))
    (hb : ∀ j, IntegrableOn (b j) (Icc 0 t)) :
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ
      (fun x ↦ ∑ i : Fin d, a i τ • A i τ x)
      (fun x ↦ ∑ j : Fin d, b j τ • B j τ x) x₀) volume 0 t := by
  have hsum : IntervalIntegrable (fun τ ↦ ∑ i : Fin d, ∑ j : Fin d,
      (a i τ * b j τ) • VectorField.lieBracket ℝ (A i τ) (B j τ) x₀) volume 0 t := by
    have hii (i j : Fin d) : IntervalIntegrable (fun τ ↦
        (a i τ * b j τ) • VectorField.lieBracket ℝ (A i τ) (B j τ) x₀) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr <|
        (integrableOn_smul_continuousOn (hb j) ((ha i).smul (((hB_f j).clm_apply
          (hA_c i)).sub ((hA_f i).clm_apply (hB_c j))))).congr (Eventually.of_forall fun τ ↦ by
            change b j τ • (a i τ • VectorField.lieBracket ℝ (A i τ) (B j τ) x₀) = _
            rw [smul_smul, mul_comm])
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦
      IntervalIntegrable.sum Finset.univ fun j _ ↦ hii i j using 1
    ext τ; simp only [Finset.sum_apply]
  exact hsum.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
    Eventually.of_forall fun τ hτ ↦ by
      have hτ' := Ioc_subset_Icc_self (uIoc_of_le ht ▸ hτ)
      exact (lieBracket_sum_sum Finset.univ Finset.univ (fun i ↦ a i τ) (fun j ↦ b j τ)
        (fun i ↦ A i τ) (fun j ↦ B j τ) (fun i _ ↦ hA_d i τ hτ') (fun j _ ↦ hB_d j τ hτ')).symm

private lemma integral_lieBracket_sum_left_ibp [CompleteSpace F] {d : ℕ} {t α β : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ t) {x₀ : F} {Y dY : Fin d → ℝ → F → F}
    (hY_c : ∀ i, ContinuousOn (fun τ ↦ Y i τ x₀) (Icc 0 t))
    (hdY_c : ∀ i, ContinuousOn (fun τ ↦ dY i τ x₀) (Icc 0 t))
    (hY_f : ∀ i, ContinuousOn (fun τ ↦ fderiv ℝ (Y i τ) x₀) (Icc 0 t))
    (hdY_f : ∀ i, ContinuousOn (fun τ ↦ fderiv ℝ (dY i τ) x₀) (Icc 0 t))
    (hY_d : ∀ i, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (Y i τ) x₀)
    (hdY_d : ∀ i, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (dY i τ) x₀)
    (hY_fd : ∀ i, ∀ τ ∈ Icc α β,
      HasDerivAt (fun u ↦ fderiv ℝ (Y i u) x₀) (fderiv ℝ (dY i τ) x₀) τ)
    (hdY : ∀ i, ∀ τ ∈ Icc α β, HasDerivAt (fun s ↦ Y i s x₀) (dY i τ x₀) τ)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t))
    (hV_ac : ∀ i : Fin d, AbsolutelyContinuousOnInterval (fun τ ↦ primitive v τ i) 0 t ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), HasDerivAt (fun τ ↦ primitive v τ i) (v τ i) τ)
    (B : F → F) :
    let V := primitive v
    (∫ τ in α..β, VectorField.lieBracket ℝ (fun x ↦ ∑ i : Fin d, v τ i • Y i τ x) B x₀) =
      VectorField.lieBracket ℝ (fun x ↦ ∑ i : Fin d, V β i • Y i β x) B x₀ -
      VectorField.lieBracket ℝ (fun x ↦ ∑ i : Fin d, V α i • Y i α x) B x₀ -
      ∫ τ in α..β, VectorField.lieBracket ℝ (fun x ↦ ∑ i : Fin d, V τ i • dY i τ x) B x₀ := by
  intro V
  have hsub : Icc α β ⊆ Icc 0 t := Icc_subset_Icc hα hβ
  have hV_cont (i : Fin d) : ContinuousOn (fun τ ↦ V τ i) (Icc 0 t) :=
    uIcc_of_le ht ▸ (hV_ac i).1.continuousOn
  have hibp_i : ∀ i : Fin d, (∫ τ in α..β, v τ i • VectorField.lieBracket ℝ (Y i τ) B x₀) =
      V β i • VectorField.lieBracket ℝ (Y i β) B x₀ -
        V α i • VectorField.lieBracket ℝ (Y i α) B x₀ -
        ∫ τ in α..β, V τ i • VectorField.lieBracket ℝ (dY i τ) B x₀ := fun i ↦
    integral_smul_hasDerivAt_eq_sub_integral hαβ
      ((hV_ac i).1.mono (by rw [uIcc_of_le hαβ, uIcc_of_le ht]; exact hsub))
      (ae_restrict_of_ae_restrict_of_subset hsub (hV_ac i).2)
      ((integrableOn_coord hv i).mono_set hsub)
      ((continuousOn_lieBracket_left B (hY_c i) (hY_f i)).mono hsub)
      (fun τ hτ ↦ ((fderiv ℝ B x₀).hasFDerivAt.comp_hasDerivAt τ (hdY i τ hτ)).sub
        (((hY_fd i τ hτ).clm_apply (hasDerivAt_const τ (B x₀))).congr_deriv (by simp)))
      ((continuousOn_lieBracket_left B (hdY_c i) (hdY_f i)).mono hsub)
  have hsum_int : ∀ {c : Fin d → ℝ → ℝ} {A : Fin d → ℝ → F → F},
      (∀ i, IntegrableOn (c i) (Icc α β)) → (∀ i, ContinuousOn (fun τ ↦ A i τ x₀) (Icc 0 t)) →
      (∀ i, ContinuousOn (fun τ ↦ fderiv ℝ (A i τ) x₀) (Icc 0 t)) →
      (∀ i, ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ (A i τ) x₀) →
      (∫ τ in α..β, VectorField.lieBracket ℝ (fun x ↦ ∑ i : Fin d, c i τ • A i τ x) B x₀) =
        ∑ i : Fin d, ∫ τ in α..β, c i τ • VectorField.lieBracket ℝ (A i τ) B x₀ :=
    fun {c A} hc hAc hAf hAd ↦ by
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦
        (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).mpr (integrableOn_smul_continuousOn
          (hc i) ((continuousOn_lieBracket_left B (hAc i) (hAf i)).mono hsub))]
      exact intervalIntegral.integral_congr fun τ hτ ↦ lieBracket_finset_sum_left Finset.univ
        (fun i ↦ c i τ) (fun i ↦ A i τ) B fun i _ ↦ hAd i τ (hsub (uIcc_of_le hαβ ▸ hτ))
  rw [hsum_int (fun i ↦ (integrableOn_coord hv i).mono_set hsub) hY_c hY_f hY_d,
    hsum_int (fun i ↦ (hV_cont i).integrableOn_Icc.mono_set hsub) hdY_c hdY_f hdY_d,
    lieBracket_finset_sum_left Finset.univ (V β) (fun i ↦ Y i β) B
      fun i _ ↦ hY_d i β ⟨hα.trans hαβ, hβ⟩,
    lieBracket_finset_sum_left Finset.univ (V α) (fun i ↦ Y i α) B
      fun i _ ↦ hY_d i α ⟨hα, hαβ.trans hβ⟩]
  simp_rw [hibp_i, Finset.sum_sub_distrib]

private lemma lieBracket_add_integral_dZV_eq [CompleteSpace F] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {I_t : Set ℝ} (hI_sub : Icc 0 t ⊆ I_t) {U : Set F} (hU : IsOpen U) {x₀ : F} (hx₀ : x₀ ∈ U)
    {Y dY : Fin d → ℝ → F → F}
    (hdY_cont : ∀ i, ContinuousOn (uncurry (dY i)) (I_t ×ˢ U))
    (hdY_fder : ∀ i, ContinuousOn (fun p : ℝ × F ↦ fderiv ℝ (dY i p.1) p.2) (I_t ×ˢ U))
    (hY_diff : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, DifferentiableAt ℝ (Y i τ) x)
    (hdY_diff : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, DifferentiableAt ℝ (dY i τ) x)
    {V : ℝ → EuclideanSpace ℝ (Fin d)}
    (hV_coord_cont : ∀ i : Fin d, ContinuousOn (fun τ ↦ V τ i) (Icc 0 t)) :
    let ZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • Y i τ x
    let dZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • dY i τ x
    ∀ τ ∈ Icc 0 t,
      VectorField.lieBracket ℝ (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀ =
        VectorField.lieBracket ℝ (ZV t) (dZV τ) x₀ +
          ∫ θ in (0 : ℝ)..τ, VectorField.lieBracket ℝ (dZV θ) (dZV τ) x₀ := by
  intro ZV dZV τ hτ
  let W_τ : F → F := fun x ↦ ∫ θ in (0 : ℝ)..τ, dZV θ x
  have hsub : uIcc (0 : ℝ) τ ⊆ Icc 0 t := uIcc_of_le hτ.1 ▸ Icc_subset_Icc_right hτ.2
  have hVc : ∀ i : Fin d, ContinuousOn (fun p : F × ℝ ↦ V p.2 i) (U ×ˢ uIcc 0 τ) := fun i ↦
    (hV_coord_cont i).comp continuousOn_snd fun _ (hp : _ ∈ U ×ˢ uIcc 0 τ) ↦ hsub hp.2
  have hfd_dZV : ∀ θ ∈ uIcc (0 : ℝ) τ, ∀ x ∈ U,
      fderiv ℝ (dZV θ) x = ∑ i : Fin d, V θ i • fderiv ℝ (dY i θ) x := fun θ hθ x hx ↦
    (HasFDerivAt.fun_sum fun i _ ↦
      (hdY_diff i θ (hI_sub (hsub hθ)) x hx).hasFDerivAt.const_smul _).fderiv
  have h_val_cont : ContinuousOn (fun p : F × ℝ ↦ dZV p.2 p.1) (U ×ˢ uIcc 0 τ) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hVc i).smul ((hdY_cont i).comp
      (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ U ×ˢ uIcc 0 τ) ↦ ⟨hI_sub (hsub hp.2), hp.1⟩)
  have h_fd_cont : ContinuousOn (fun p : F × ℝ ↦ fderiv ℝ (dZV p.2) p.1) (U ×ˢ uIcc 0 τ) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ (hVc i).smul ((hdY_fder i).comp
      (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ U ×ˢ uIcc 0 τ) ↦ ⟨hI_sub (hsub hp.2), hp.1⟩)).congr
      fun ⟨x, θ⟩ ⟨hx, hθ⟩ ↦ hfd_dZV θ hθ x hx
  have hW_fd : HasFDerivAt W_τ (∫ θ in (0 : ℝ)..τ, fderiv ℝ (dZV θ) x₀) x₀ :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (hU.mem_nhds hx₀) h_val_cont
      (fun θ hθ x hx ↦ (DifferentiableAt.fun_sum fun i _ ↦
        (hdY_diff i θ (hI_sub (hsub hθ)) x hx).const_smul _).differentiableWithinAt) h_fd_cont
  have hZVt_diff : DifferentiableAt ℝ (ZV t) x₀ := DifferentiableAt.fun_sum fun i _ ↦
    (hY_diff i t (hI_sub (right_mem_Icc.mpr ht)) x₀ hx₀).const_smul _
  have hdZV_int : IntervalIntegrable (fun θ ↦ dZV θ x₀) volume 0 τ :=
    (h_val_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hθ ↦ ⟨hx₀, hθ⟩).intervalIntegrable
  have hdZV_fd_int : IntervalIntegrable (fun θ ↦ fderiv ℝ (dZV θ) x₀) volume 0 τ :=
    (h_fd_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hθ ↦ ⟨hx₀, hθ⟩).intervalIntegrable
  have hL1 := ((fderiv ℝ (dZV τ) x₀).intervalIntegral_comp_comm hdZV_int).symm
  have hL2 := ((ContinuousLinearMap.apply ℝ F (dZV τ x₀)).intervalIntegral_comp_comm
    hdZV_fd_int).symm
  have hsub_int := intervalIntegral.integral_sub
    (clm_intervalIntegrable_comp (fderiv ℝ (dZV τ) x₀) hdZV_int)
    (clm_intervalIntegrable_comp (ContinuousLinearMap.apply ℝ F (dZV τ x₀)) hdZV_fd_int)
  dsimp only [ContinuousLinearMap.apply_apply] at hL2 hsub_int
  have hW_br : VectorField.lieBracket ℝ W_τ (dZV τ) x₀ =
      ∫ θ in (0 : ℝ)..τ, VectorField.lieBracket ℝ (dZV θ) (dZV τ) x₀ := by
    rw [VectorField.lieBracket_eq]; dsimp only [W_τ]; rw [hW_fd.fderiv, hL1, hL2, ← hsub_int]; rfl
  rw [← hW_br, VectorField.lieBracket_eq, VectorField.lieBracket_eq, VectorField.lieBracket_eq]
  dsimp only; rw [(hZVt_diff.hasFDerivAt.fun_add hW_fd).fderiv, hW_fd.fderiv, map_add, add_apply]
  abel

private lemma simplex2_lieBracket_ibp_data [CompleteSpace F] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {I_t : Set ℝ} (hI : IsOpen I_t) (hI_sub : Icc 0 t ⊆ I_t) {U : Set F} (hU : IsOpen U)
    {x₀ : F} (hx₀ : x₀ ∈ U) {Y dY : Fin d → ℝ → F → F}
    (hY : ∀ i, ContDiffOn ℝ 2 (uncurry (Y i)) (I_t ×ˢ U))
    (hdY : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, HasDerivAt (fun s ↦ Y i s x) (dY i τ x) τ)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t)) :
    let V := primitive v
    let Z : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, v τ i • Y i τ x
    let ZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • Y i τ x
    let dZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • dY i τ x
    (simplex2Integral t (fun τ₂ τ₁ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) =
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (ZV τ) (Z τ) x₀) +
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (dZV τ) (ZV τ) x₀) +
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀)) ∧
    (∀ τ₁ ∈ Icc 0 t, IntervalIntegrable
      (fun τ₂ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) volume 0 τ₁) ∧
    IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁,
      VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) volume 0 t ∧
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ (ZV τ) (Z τ) x₀) volume 0 t ∧
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ (dZV τ) (ZV τ) x₀) volume 0 t ∧
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ
      (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀) volume 0 t := by
  intro V Z ZV dZV
  obtain ⟨hdY_cont, hY_fder, hdY_fder, hY_diff, hdY_diff, hY_fder_der⟩ :=
    pair_vf_regularity hI hU hY hdY
  let mk : ℝ → ℝ × F := fun τ ↦ (τ, x₀)
  have hmk : ContinuousOn mk (Icc 0 t) := continuousOn_id.prodMk continuousOn_const
  have hm_sub : ∀ τ ∈ Icc 0 t, mk τ ∈ I_t ×ˢ U := fun _ hτ ↦ ⟨hI_sub hτ, hx₀⟩
  have hY_c i := (hY i).continuousOn.comp hmk hm_sub; have hdY_c i := (hdY_cont i).comp hmk hm_sub
  have hY_f i := (hY_fder i).comp hmk hm_sub; have hdY_f i := (hdY_fder i).comp hmk hm_sub
  have hY_d i τ (hτ : τ ∈ Icc 0 t) := hY_diff i τ (hI_sub hτ) x₀ hx₀
  have hdY_d i τ (hτ : τ ∈ Icc 0 t) := hdY_diff i τ (hI_sub hτ) x₀ hx₀
  have hV_ac (i : Fin d) : AbsolutelyContinuousOnInterval (fun τ ↦ V τ i) 0 t ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), HasDerivAt (fun τ ↦ V τ i) (v τ i) τ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun τ ↦ V τ i) ht (integrableOn_coord hv i)).mpr fun τ hτ ↦ by
      dsimp only [V]; rw [primitive_zero, PiLp.zero_apply, zero_add, primitive_apply]
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (hv.mono_set (Icc_subset_Icc_right hτ.2)))).symm
  have hV_coord_cont (i : Fin d) : ContinuousOn (fun τ ↦ V τ i) (Icc 0 t) :=
    uIcc_of_le ht ▸ (hV_ac i).1.continuousOn
  have hV_coord_int : ∀ i, IntegrableOn (fun τ ↦ V τ i) (Icc 0 t) :=
    fun i ↦ (hV_coord_cont i).integrableOn_Icc
  have hZZ_joint := lieBracket_sum_prod_integrable hY_c hY_c hY_f hY_f hY_d hY_d
    (fun i ↦ integrableOn_coord hv i) (fun j ↦ integrableOn_coord hv j)
  have hdZZ_joint := lieBracket_sum_prod_integrable hdY_c hY_c hdY_f hY_f hdY_d hY_d
    hV_coord_int (fun j ↦ integrableOn_coord hv j)
  have hdd_joint := lieBracket_sum_prod_integrable hdY_c hdY_c hdY_f hdY_f hdY_d hdY_d
    hV_coord_int hV_coord_int
  have hZZ_in : ∀ τ₁ ∈ Icc 0 t, IntervalIntegrable
      (fun τ₂ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) volume 0 τ₁ := fun τ₁ hτ₁ ↦ by
    have hsub : Icc 0 τ₁ ⊆ Icc 0 t := Icc_subset_Icc_right hτ₁.2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1]
    exact (integrableOn_sum_smul_continuousOn (fun i ↦ (integrableOn_coord hv i).mono_set hsub)
      fun i ↦ (continuousOn_lieBracket_left (Z τ₁) (hY_c i) (hY_f i)).mono hsub).congr_fun
      (fun τ₂ hτ₂ ↦ (lieBracket_finset_sum_left Finset.univ (v τ₂) (fun i ↦ Y i τ₂) (Z τ₁)
        fun i _ ↦ hY_d i τ₂ (hsub hτ₂)).symm) measurableSet_Icc
  have hdZZ_out := intervalIntegrable_simplex2_inner ht hdZZ_joint
  have hdd_out := intervalIntegrable_simplex2_inner ht hdd_joint
  have hT1_int := lieBracket_sum_diag_intervalIntegrable ht hY_c hY_c hY_f hY_f hY_d hY_d
    hV_coord_cont (fun j ↦ integrableOn_coord hv j)
  have hT2_int := lieBracket_sum_diag_intervalIntegrable ht hdY_c hY_c hdY_f hY_f hdY_d hY_d
    hV_coord_cont hV_coord_int
  have hT3_int := lieBracket_sum_diag_intervalIntegrable ht (A := fun i _ ↦ Y i t)
    (fun _ ↦ continuousOn_const) hdY_c (fun _ ↦ continuousOn_const) hdY_f
    (fun j _ _ ↦ hY_d j t (right_mem_Icc.mpr ht)) hdY_d (a := fun i _ ↦ V t i)
    (fun _ ↦ continuousOn_const) hV_coord_int
  have hT34_int : IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ
      (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀) volume 0 t :=
    (hT3_int.add hdd_out).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Eventually.of_forall fun τ hτ ↦ (lieBracket_add_integral_dZV_eq ht hI_sub hU hx₀ hdY_cont
        hdY_fder hY_diff hdY_diff hV_coord_cont τ (Ioc_subset_Icc_self (uIoc_of_le ht ▸ hτ))).symm))
  refine ⟨?_, hZZ_in, intervalIntegrable_simplex2_inner ht hZZ_joint, hT1_int, hT2_int, hT34_int⟩
  have hibp1 : ∀ τ₁ ∈ Icc 0 t, (∫ τ₂ in (0 : ℝ)..τ₁, VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) =
      VectorField.lieBracket ℝ (ZV τ₁) (Z τ₁) x₀ -
        ∫ τ₂ in (0 : ℝ)..τ₁, VectorField.lieBracket ℝ (dZV τ₂) (Z τ₁) x₀ := fun τ₁ hτ₁ ↦ by
    have h := integral_lieBracket_sum_left_ibp ht le_rfl hτ₁.1 hτ₁.2 hY_c hdY_c hY_f hdY_f
      hY_d hdY_d (fun i τ hτ ↦ hY_fder_der i τ (hI_sub ⟨hτ.1, hτ.2.trans hτ₁.2⟩) x₀ hx₀)
      (fun i τ hτ ↦ hdY i τ (hI_sub ⟨hτ.1, hτ.2.trans hτ₁.2⟩) x₀ hx₀) hv hV_ac (Z τ₁)
    dsimp only at h; rwa [show (fun x ↦ ∑ i : Fin d, (primitive v 0).ofLp i • Y i 0 x) = 0 from
      funext fun _ ↦ by simp, VectorField.lieBracket_zero_left, Pi.zero_apply, sub_zero] at h
  have hsw : ∀ (α β : ℝ) (A B : ℝ → F → F), (∫ s in α..β, VectorField.lieBracket ℝ (A s) (B s) x₀) =
      -(∫ s in α..β, VectorField.lieBracket ℝ (B s) (A s) x₀) := fun _ _ _ _ ↦ by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ VectorField.lieBracket_swap
  have hibp2 : ∀ τ₂ ∈ Icc 0 t, (∫ τ₁ in τ₂..t, VectorField.lieBracket ℝ (dZV τ₂) (Z τ₁) x₀) =
      -(VectorField.lieBracket ℝ (ZV t) (dZV τ₂) x₀) -
        VectorField.lieBracket ℝ (dZV τ₂) (ZV τ₂) x₀ -
        ∫ τ₁ in τ₂..t, VectorField.lieBracket ℝ (dZV τ₂) (dZV τ₁) x₀ := fun τ₂ hτ₂ ↦ by
    have h := integral_lieBracket_sum_left_ibp ht hτ₂.1 hτ₂.2 le_rfl hY_c hdY_c hY_f hdY_f
      hY_d hdY_d (fun i τ hτ ↦ hY_fder_der i τ (hI_sub ⟨hτ₂.1.trans hτ.1, hτ.2⟩) x₀ hx₀)
      (fun i τ hτ ↦ hdY i τ (hI_sub ⟨hτ₂.1.trans hτ.1, hτ.2⟩) x₀ hx₀) hv hV_ac (dZV τ₂)
    dsimp only at h
    rw [hsw τ₂ t (fun _ ↦ dZV τ₂) Z, h, VectorField.lieBracket_swap (W := ZV τ₂),
      hsw τ₂ t dZV (fun _ ↦ dZV τ₂)]; abel
  have hT3_neg : IntervalIntegrable (fun τ ↦ -VectorField.lieBracket ℝ (ZV t) (dZV τ) x₀)
      volume 0 t := hT3_int.neg
  rw [simplex2Integral_apply,
    intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ hibp1 τ₁ (uIcc_of_le ht ▸ hτ₁),
    intervalIntegral.integral_sub hT1_int hdZZ_out, ← simplex2Integral_apply,
    simplex2Integral_swap ht hdZZ_joint,
    intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ hibp2 τ₂ (uIcc_of_le ht ▸ hτ₂),
    intervalIntegral.integral_sub (hT3_neg.sub hT2_int)
      (intervalIntegrable_simplex2_upper ht hdd_joint),
    intervalIntegral.integral_sub hT3_neg hT2_int, intervalIntegral.integral_neg,
    ← simplex2Integral_swap ht hdd_joint]
  conv_rhs => rhs; rw [intervalIntegral.integral_congr fun τ hτ ↦ lieBracket_add_integral_dZV_eq
    ht hI_sub hU hx₀ hdY_cont hdY_fder hY_diff hdY_diff hV_coord_cont τ (uIcc_of_le ht ▸ hτ),
    intervalIntegral.integral_add hT3_int hdd_out, ← simplex2Integral_apply]
  abel

/-- **Second-order Lie-bracket integration by parts** (`\label{eq:sdif}`, vector identity):
for `Z τ x = ∑ i, v τ i • Y i τ x`, `V := primitive v`, `ZV τ x := ∑ i, V τ i • Y i τ x`, and
`dZV τ x := ∑ i, V τ i • dY i τ x`,
`simplex2Integral t (fun τ₂ τ₁ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀)` equals the sum of
`∫ τ in 0..t, [ZV τ, Z τ](x₀)`, `∫ τ in 0..t, [dZV τ, ZV τ](x₀)`, and
`∫ τ in 0..t, [ZV t + ∫ θ in 0..τ, dZV θ, dZV τ](x₀)`. -/
theorem simplex2_lieBracket_ibp [CompleteSpace F] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {I_t : Set ℝ} (hI : IsOpen I_t) (hI_sub : Icc 0 t ⊆ I_t) {U : Set F} (hU : IsOpen U)
    {x₀ : F} (hx₀ : x₀ ∈ U) {Y dY : Fin d → ℝ → F → F}
    (hY : ∀ i, ContDiffOn ℝ 2 (uncurry (Y i)) (I_t ×ˢ U))
    (hdY : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, HasDerivAt (fun s ↦ Y i s x) (dY i τ x) τ)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t)) :
    let V := primitive v
    let Z : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, v τ i • Y i τ x
    let ZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • Y i τ x
    let dZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • dY i τ x
    simplex2Integral t (fun τ₂ τ₁ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀) =
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (ZV τ) (Z τ) x₀) +
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (dZV τ) (ZV τ) x₀) +
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀) :=
  (simplex2_lieBracket_ibp_data ht hI hI_sub hU hx₀ hY hdY hv).1

/-- Covector pairing of `simplex2_lieBracket_ibp` with `lam₀ : F →L[ℝ] ℝ`. -/
theorem lam₀_simplex2_lieBracket_ibp [CompleteSpace F] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {I_t : Set ℝ} (hI : IsOpen I_t) (hI_sub : Icc 0 t ⊆ I_t) {U : Set F} (hU : IsOpen U)
    {x₀ : F} (hx₀ : x₀ ∈ U) {Y dY : Fin d → ℝ → F → F}
    (hY : ∀ i, ContDiffOn ℝ 2 (uncurry (Y i)) (I_t ×ˢ U))
    (hdY : ∀ i, ∀ τ ∈ I_t, ∀ x ∈ U, HasDerivAt (fun s ↦ Y i s x) (dY i τ x) τ)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t)) (lam₀ : F →L[ℝ] ℝ) :
    let V := primitive v
    let Z : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, v τ i • Y i τ x
    let ZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • Y i τ x
    let dZV : ℝ → F → F := fun τ x ↦ ∑ i : Fin d, V τ i • dY i τ x
    simplex2Integral t (fun τ₂ τ₁ ↦ lam₀ (VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) x₀)) =
      (∫ τ in (0 : ℝ)..t, lam₀ (VectorField.lieBracket ℝ (ZV τ) (Z τ) x₀)) +
      (∫ τ in (0 : ℝ)..t, lam₀ (VectorField.lieBracket ℝ (dZV τ) (ZV τ) x₀)) +
      (∫ τ in (0 : ℝ)..t, lam₀ (VectorField.lieBracket ℝ
        (fun x ↦ ZV t x + ∫ θ in (0 : ℝ)..τ, dZV θ x) (dZV τ) x₀)) := by
  intro V Z ZV dZV
  obtain ⟨h_eq, hZZ_in, hZZ_out, hT1_int, hT2_int, hT34_int⟩ :=
    simplex2_lieBracket_ibp_data ht hI hI_sub hU hx₀ hY hdY hv
  have h_lam := congrArg lam₀ h_eq; dsimp only at h_lam
  rw [map_add, map_add, ← lam₀.intervalIntegral_comp_comm hT1_int,
    ← lam₀.intervalIntegral_comp_comm hT2_int, ← lam₀.intervalIntegral_comp_comm hT34_int] at h_lam
  rw [← h_lam, simplex2Integral_apply, simplex2Integral_apply]; dsimp only [Z]
  rw [← lam₀.intervalIntegral_comp_comm hZZ_out]
  exact intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ by
    simpa only [Z] using lam₀.intervalIntegral_comp_comm (hZZ_in τ₁ (uIcc_of_le ht ▸ hτ₁))

end SecondOrderBracketIBP

end

end Papers.arxiv_2610_10813
